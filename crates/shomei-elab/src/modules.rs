//! The modules of a snapshot's environment: the module each constant comes from, the modules each module imports and
//! how, and what each module's exported part shows, so that a declaration of module M can see what a build of M sees.
//!
//! `importModulesCore` loads private data throughout the import graph of a legacy file. A module-system file
//! sees an import's private declarations only through an uninterrupted chain of `import all` edges.
#![forbid(unsafe_code)]
use crate::env::{Const, Env, Kind};
use crate::name::{Name, NameDelta};
use rustc_hash::FxHashMap;

/// The modules a declaration sees, with private access and public re-export reachability tracked separately.
fn next_module_id() -> u64 {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
    NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}

#[derive(Clone, Debug)]
pub struct ModuleSet {
    /// Two bits per module: whether its data and its private part are visible.
    access: crate::shared::Shared<Vec<u64>>,
    /// Modules reached entirely through public imports, including the current module.
    exported: crate::shared::Shared<Vec<u64>>,
    id: u64,
}

impl PartialEq for ModuleSet {
    fn eq(&self, other: &Self) -> bool {
        self.access == other.access && self.exported == other.exported
    }
}

impl Eq for ModuleSet {}

impl ModuleSet {
    #[inline(always)]
    pub(crate) fn unique_id(&self) -> u64 { self.id }
    /// A fingerprint of the modules it holds and how: equal sets have equal identities.
    pub fn identity(&self) -> u64 {
        use std::hash::{Hash, Hasher};
        let mut hash = rustc_hash::FxHasher::default();
        let trim = |v: &[u64]| { let n = v.iter().rposition(|&w| w != 0).map_or(0, |i| i + 1); v[..n].to_vec() };
        (trim(&self.access), trim(&self.exported)).hash(&mut hash);
        hash.finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rustc_hash::FxHashSet;
    use crate::core::Core;
    use crate::env::Store;

    #[test]
    fn declaration_visibility_matches_effective_imports_on_branched_graphs() {
        for seed in 0..64u64 {
            let mut random = seed + 1;
            let mut next = || {
                random = random.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                random >> 32
            };
            let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
                is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), state_gen: next_module_id() };
            for m in 0..16u32 {
                let mut imports = Vec::new();
                for dep in 0..m {
                    let bits = next();
                    if bits & 3 == 0 { imports.push((dep, bits & 4 != 0, bits & 8 != 0, bits & 16 != 0)); }
                }
                modules.add_module(Name(m + 1), &imports, next() & 1 != 0);
            }
            let check = |modules: &Modules| {
                for m in 0..modules.names.len() as u32 {
                    let expected: FxHashMap<_, _> = modules.effective_imports(m).into_iter().map(|e| (e.module, e)).collect();
                    let visible = modules.visible(m);
                    for dep in 0..modules.names.len() as u32 {
                        let entry = expected.get(&dep);
                        let flags = (visible.contains(dep), visible.private(dep), visible.exports(dep));
                        let header = (entry.is_some_and(|e| e.has_data), entry.is_some_and(|e| e.has_data && e.import_all),
                            entry.is_some_and(|e| e.is_exported));
                        assert_eq!(flags, if dep == m { (true, true, true) } else { header }, "seed {seed}, root {m}, import {dep}");
                    }
                }
            };
            check(&modules);
            let saved = modules.clone();
            let replacement = modules.stand_in(5);
            check(&modules);
            check(&saved);
            for (before, after) in saved.imports.iter().zip(modules.imports.iter()) {
                if before.iter().any(|i| i.module == 5) {
                    assert!(!after.iter().any(|i| i.module == 5));
                    assert!(after.iter().any(|i| i.module == replacement));
                } else {
                    assert!(std::ptr::eq(&**before, &**after), "an unchanged import list stays shared");
                }
            }
        }
    }

    #[test]
    fn from_import_graph_matches_add_module_visibility() {
        let edges = vec![
            vec![],
            vec![(0, true, false, false)],
            vec![(1, false, true, false)],
            vec![(1, true, false, false), (2, true, false, false)],
        ];
        let is_mod = vec![true, true, true, false];
        let graph = Modules::from_import_graph(&edges, &is_mod);
        let mut st = Store::empty();
        let mut manual = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), state_gen: next_module_id() };
        for (k, (imps, &m)) in edges.iter().zip(&is_mod).enumerate() {
            manual.add_module(st.names.of(&format!("M{k}")), imps, m);
        }
        for m in 0..edges.len() as u32 {
            assert_eq!(graph.visible(m), manual.visible(m), "module {m}");
        }
    }

    #[test]
    fn imported_realization_scope_matches_its_module_instance_view() {
        use crate::{info::Info, meta::Meta};
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
        let class = m.st.names.of("Class");
        let global = m.st.names.of("global");
        let local = m.st.names.of("local");
        let sort = m.st.prop();
        let ty = m.st.cnst(class, &[]);
        for (name, ty) in [(class, sort), (global, ty), (local, ty)] {
            m.env.push(Const { name, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false });
        }
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), state_gen: next_module_id() };
        let dependency = modules.add_module(m.st.names.of("Dependency"), &[], true);
        let current = m.st.names.of("Current");
        modules.add_module(current, &[(dependency, true, false, false)], true);
        for (i, c) in m.env.since(&m.st, 0).enumerate() { modules.push_const(dependency, i, c, Exported::AsIs); }
        m.info.classes.insert(class, Default::default());
        let record = serde_json::json!({"instance": ["global"], "class": ["Class"], "priority": 1000,
            "synthOrder": [], "scope": null, "keys": ["const:Class:0"]});
        let r = crate::record::Record::from_value(&mut m.st.names, &record).expect("a record");
        m.info.add_record(&mut m.st.names, &r, dependency);
        m.modules = Some(modules);
        m.enter_module(current);
        m.set_scope(&[], &[(local, 1000)], &[]);
        assert_eq!(m.get_instances(ty).unwrap().len(), 2);
        let imported = m.realization_environment(true);
        let mut inner = m.fork_realization(&imported);
        assert_eq!(inner.get_instances(ty).unwrap().len(), 1);
        inner.set_scope(&[], &[], &[]);
        assert_eq!(inner.get_instances(ty).unwrap().len(), 1);
        inner.set_scope(&[], &[(local, 1000)], &[]);
        assert_eq!(inner.get_instances(ty).unwrap().len(), 2);
        inner.set_scope(&[], &[], &[]);
        assert_eq!(inner.get_instances(ty).unwrap().len(), 1);
        m.restore_realization(inner);
        assert_eq!(m.get_instances(ty).unwrap().len(), 2);
    }

    #[test]
    fn axiom_exports_share_dependencies_and_isolate_realization_branches() {
        let constant = |i| Const { name: Name(i), lparams: vec![Name(10)], ty: crate::expr::Expr(i),
            kind: Kind::Axiom, unsafe_: false };
        let current: Axioms = [(0, constant(0))].into_iter().collect::<FxHashMap<_, _>>().into();
        let saved = current.clone();
        let dependency = current.get(&0, &constant(0)).unwrap() as *const Const;
        let cached = current.get(&1, &constant(1)).unwrap() as *const Const;
        assert_eq!(saved.get(&0, &constant(0)).unwrap() as *const Const, dependency);
        assert_eq!(current.get(&0, &constant(0)).unwrap() as *const Const, dependency);
        assert_eq!(saved.get(&1, &constant(1)).unwrap() as *const Const, cached);
        assert_eq!(current.get(&1, &constant(1)).unwrap() as *const Const, cached);
        assert_eq!(current.keys().count(), 1);
        assert_eq!(saved.keys().count(), 1);
    }

    #[test]
    fn unread_dependency_axiom_views_are_shared_by_saved_branches() {
        let original = Const { name: Name(7), lparams: vec![Name(8)], ty: crate::expr::Expr(9),
            kind: Kind::Def { value: crate::expr::Expr(10), hints: crate::env::Hints::Opaque,
                all: crate::env::Block::Alone, partial: true }, unsafe_: false };
        let current = Axioms::from_indices([0]);
        let saved = current.clone();
        assert!(current.deferred.as_ref().unwrap().get(&0).unwrap().get().is_none());
        assert!(saved.deferred.as_ref().unwrap().get(&0).unwrap().get().is_none());
        let view = current.get(&0, &original).unwrap();
        assert!(matches!(view.kind, Kind::Axiom));
        assert_eq!((view.name, view.ty, &view.lparams), (original.name, original.ty, &original.lparams));
        assert!(view.unsafe_);
        assert!(std::ptr::eq(view, saved.get(&0, &original).unwrap()));
        assert!(matches!(original.kind, Kind::Def { partial: true, .. }));
        assert!(!original.unsafe_);

        let mut lane = Axioms::from_indices([0]);
        lane.layer_for_lane();
        let lane_view = lane.get(&0, &original).unwrap();
        assert!(matches!(lane_view.kind, Kind::Axiom));
        assert!(lane.deferred.as_ref().unwrap().get(&0).unwrap().get().is_none(), "lane axiom view must not write inherited OnceCell");
        assert!(std::ptr::eq(lane_view, lane.get(&0, &original).unwrap()));
    }

    #[test]
    fn stand_in_retains_unaffected_closures_across_bitset_growth() {
        let mut st = Store::empty();
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), state_gen: next_module_id() };
        let dependency = modules.add_module(st.names.of("Dependency"), &[], true);
        let source = modules.add_module(st.names.of("Source"), &[(dependency, true, true, false)], true);
        let importer = modules.add_module(st.names.of("Importer"), &[(source, true, false, false)], true);
        let unrelated = modules.add_module(st.names.of("Unrelated"), &[(dependency, false, true, false)], true);
        for i in 4..64 {
            modules.add_module(st.names.of(&format!("Padding{i}")), &[], true);
        }
        let dependency_view = modules.visible(dependency);
        let unrelated_view = modules.visible(unrelated);
        assert!(modules.visible(importer).contains(source));
        let saved = modules.clone();
        let saved_view = saved.visible(importer);
        let shared_view = saved_view.clone();
        assert_eq!(saved_view.access.as_ptr(), shared_view.access.as_ptr());
        let mut without_source = shared_view;
        without_source.remove(source);
        assert!(saved_view.contains(source));
        assert!(!without_source.contains(source));
        let replacement = modules.stand_in(source);
        assert_eq!(replacement, 64);
        {
            let cached = modules.closures.borrow();
            assert_eq!(cached.get(&(dependency, ImportAccess::All, true)), Some(&dependency_view));
            assert_eq!(cached.get(&(unrelated, ImportAccess::All, true)), Some(&unrelated_view));
            assert!(!cached.contains_key(&(importer, ImportAccess::All, true)));
        }
        let actual = [dependency, importer, unrelated, replacement].map(|m| modules.visible(m));
        assert!(actual[1].contains(replacement));
        assert!(!actual[1].contains(source));
        assert_eq!(saved.visible(importer), saved_view);
        assert!(!saved.visible(importer).contains(replacement));
        modules.closures.borrow_mut().clear();
        for (m, actual) in [dependency, importer, unrelated, replacement].into_iter().zip(actual) {
            let rebuilt = modules.visible(m);
            for i in 0..=replacement {
                assert_eq!((actual.contains(i), actual.private(i), has(&actual.exported, i)),
                    (rebuilt.contains(i), rebuilt.private(i), has(&rebuilt.exported, i)));
            }
        }
    }

    #[test]
    fn rollback_stand_in_restores_owner_imports_and_adoptions() {
        let mut st = Store::empty();
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), state_gen: next_module_id() };
        let dep = modules.add_module(st.names.of("Dep"), &[], true);
        let src_name = st.names.of("Src");
        let src = modules.add_module(src_name, &[(dep, true, true, false)], true);
        let imp = modules.add_module(st.names.of("Imp"), &[(src, true, false, false)], true);
        let dummy = Const { name: st.names.of("c0"), lparams: vec![], ty: st.prop(), kind: Kind::Axiom, unsafe_: false };
        modules.push_const(dep, 0, &dummy, Exported::AsIs);
        let start = modules.of_const.len();

        let stand_in = modules.stand_in(src);
        assert!(modules.is_stand_in(stand_in));
        assert_eq!(modules.index(src_name), Some(stand_in));
        assert!(modules.visible(imp).contains(stand_in));
        assert!(!modules.visible(imp).contains(src));

        modules.push_const(stand_in, start, &dummy, Exported::AsIs);
        modules.adopt(stand_in, 0, &dummy, Exported::Axiom);
        assert!(modules.adopted.contains_key(&0));

        modules.rollback_stand_in(stand_in, src, start);
        assert_eq!(modules.index(src_name), Some(src));
        assert!(!modules.is_stand_in(src));
        assert!(modules.visible(imp).contains(src));
        assert!(!modules.by_module.contains_key(&stand_in));
        assert!(!modules.adopted.contains_key(&0));
        assert_eq!(modules.of_const[start], crate::info::ALWAYS);
        assert_eq!(modules.form[start], Exported::Absent);
    }

    #[test]
    fn rollback_module_consts_clears_entries_and_adoptions() {
        let mut st = Store::empty();
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), state_gen: next_module_id() };
        let dep = modules.add_module(st.names.of("Dep"), &[], true);
        let target = modules.add_module(st.names.of("Target"), &[(dep, true, true, false)], true);
        let dummy = Const { name: st.names.of("c0"), lparams: vec![], ty: st.prop(), kind: Kind::Axiom, unsafe_: false };
        modules.push_const(dep, 0, &dummy, Exported::AsIs);
        let start = modules.of_const.len();
        modules.push_const(target, start, &dummy, Exported::AsIs);
        modules.adopt(target, 0, &dummy, Exported::Axiom);

        modules.rollback_module_consts(target, start);
        assert!(!modules.by_module.contains_key(&target));
        assert!(!modules.adopted.contains_key(&0));
        assert_eq!(modules.of_const[start], crate::info::ALWAYS);
        assert_eq!(modules.form[start], Exported::Absent);
        assert_eq!(modules.of_const[0], dep);
    }

    #[test]
    fn effective_imports_follow_lean_import_rules() {
        let mut st = Store::empty();
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), state_gen: next_module_id() };
        let dep = modules.add_module(st.names.of("Dep"), &[], true);
        let lib = modules.add_module(st.names.of("Lib"), &[(dep, false, false, false)], true);
        let tac = modules.add_module(st.names.of("Tac"), &[(dep, true, false, false)], true);
        let main = modules.add_module(st.names.of("Main"), &[(lib, true, false, false), (tac, true, false, true)], true);
        let flags = |e: &EffectiveImport| (e.module, e.is_exported, e.import_all, e.has_data, e.ir_phases);
        // `Lib`'s private import of `Dep` loads nothing; `meta import Tac` makes `Tac` and its closure compile-time.
        let got: Vec<_> = modules.effective_imports(main).iter().map(flags).collect();
        assert_eq!(got, vec![
            (lib, true, false, true, IrPhases::Runtime),
            (dep, true, false, true, IrPhases::Comptime),
            (tac, true, false, true, IrPhases::Comptime),
        ]);
        // `import all` of `Lib` loads its private import's IR; `Dep`, reached again through `Tac`'s public import,
        // gains its data and the IR of both phases.
        let user = modules.add_module(st.names.of("User"), &[(lib, false, true, false), (tac, true, false, true)], true);
        let got: Vec<_> = modules.effective_imports(user).iter().map(flags).collect();
        assert_eq!(got, vec![
            (dep, true, false, true, IrPhases::All),
            (lib, false, true, true, IrPhases::All),
            (tac, true, false, true, IrPhases::Comptime),
        ]);
    }

    #[test]
    fn a_module_reached_again_passes_on_its_own_import_flags() {
        let mut st = Store::empty();
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), state_gen: next_module_id() };
        let dep = modules.add_module(st.names.of("Dep"), &[], true);
        let mid = modules.add_module(st.names.of("Mid"), &[(dep, true, false, false)], true);
        // `public meta import Mid`, then `public import Mid`: `Dep` is needed at run time too.
        let root = modules.add_module(st.names.of("Root"), &[(mid, true, false, true), (mid, true, false, false)], true);
        let got: Vec<_> = modules.effective_imports(root).iter().map(|e| (e.module, e.ir_phases)).collect();
        assert_eq!(got, vec![(dep, IrPhases::All), (mid, IrPhases::All)]);
    }

    #[test]
    fn dep_visibility_and_prefix_match_visible_and_import_order() {
        let mut st = Store::empty();
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), state_gen: next_module_id() };
        let core_a = modules.add_module(st.names.of("CoreA"), &[], true);
        let core_b = modules.add_module(st.names.of("CoreB"), &[(core_a, true, false, false)], true);
        let core_c = modules.add_module(st.names.of("CoreC"), &[(core_a, false, false, false), (core_b, true, false, false)], true);
        let core_leg = modules.add_module(st.names.of("CoreLeg"), &[(core_c, true, false, false)], false);
        let limit = 4usize;
        let proj_1 = modules.add_module(st.names.of("Proj1"), &[(core_b, true, false, false)], false);
        let proj_2 = modules.add_module(st.names.of("Proj2"), &[(core_a, true, false, false), (proj_1, true, false, false), (core_c, true, false, false)], false);
        let proj_mod = modules.add_module(st.names.of("ProjMod"), &[(core_c, false, true, false), (proj_1, true, false, false)], true);
        let proj_pub = modules.add_module(st.names.of("ProjPub"), &[(core_c, true, false, false), (core_leg, false, false, true)], true);
        let all_targets = [core_a, core_b, core_c, core_leg, proj_1, proj_2, proj_mod, proj_pub];
        let dv = modules.dep_visibility(limit);
        let mut pcache = LegacyPrefixCache::new(all_targets.len(), limit);
        for &t in &all_targets {
            let slow = modules.visible_uncached(t);
            for x in 0..limit as u32 {
                assert_eq!(dv.contains(t, x), slow.contains(x), "contains mismatch target={t} x={x}");
                assert_eq!(
                    dv.contains(t, x) && (dv.private(t, x) || !modules.is_module(x)),
                    modules.sees_entry(&slow, x, || true),
                    "sees_entry mismatch target={t} x={x}"
                );
            }
            let slow_prefix: Vec<(Name, bool)> = modules.import_order(t, &slow).into_iter()
                .filter(|&(nm, _)| nm != modules.name(t))
                .map_while(|(nm, priv_)| {
                    let id = modules.index(nm)?;
                    ((id as usize) < limit && id != core_b).then_some((nm, priv_))
                })
                .collect();
            let fast_prefix: Vec<(Name, bool)> = modules.dep_import_prefix(t, &dv, limit, &|x| x != core_b, &mut pcache)
                .into_iter()
                .map(|(id, priv_)| (modules.name(id), priv_))
                .collect();
            assert_eq!(fast_prefix, slow_prefix, "prefix mismatch target={t}");
        }
    }

    #[test]
    fn import_order_and_rank_follow_the_modules_import_loads() {
        let mut st = Store::empty();
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), state_gen: next_module_id() };
        let dep = modules.add_module(st.names.of("Dep"), &[], true);
        let lib = modules.add_module(st.names.of("Lib"), &[(dep, false, false, false)], true);
        let other = modules.add_module(st.names.of("Other"), &[(dep, true, false, false)], true);
        let main = modules.add_module(st.names.of("Main"), &[(lib, true, false, false), (other, true, false, false)], true);
        // `Lib`'s private import loads nothing: `Dep` is loaded through `Other`, after `Lib`.
        let rank = modules.import_rank(main);
        assert_eq!([lib, dep, other, main].map(|m| rank[m as usize]), [0, 1, 2, 3]);
        let order: Vec<_> = modules.import_order(main, &modules.visible(main)).into_iter().map(|(n, _)| n).collect();
        assert_eq!(order, [lib, dep, other, main].map(|m| modules.name(m)));
    }

    #[test]
    fn access_levels_survive_word_boundaries_and_removal_of_the_root() {
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(),
            names: vec![].into(), by_name: Default::default(), imports: vec![].into(), is_module: vec![].into(),
            of_const: vec![].into(), form: vec![].into(), axioms: Default::default(), adopted: Default::default(), adopted_bits: Default::default(), state_gen: next_module_id() };
        for m in 0..96 { modules.add_module(Name(m + 1), &[], true); }
        let imports = [(31, true, false, false), (32, false, true, false), (64, true, true, false)];
        let root = modules.add_module(Name(97), &imports, true);
        let next = modules.add_module(Name(98), &imports, true);
        let mut view = modules.visible(root);
        for m in 0..=next {
            assert_eq!(view.contains(m), [31, 32, 64, root].contains(&m));
            assert_eq!(view.private(m), [32, 64, root].contains(&m));
            assert_eq!(view.exports(m), [31, 64, root].contains(&m));
        }
        view.remove(root);
        let mut later = modules.visible(next);
        later.remove(next);
        assert_eq!(view, later);
    }

    #[test]
    fn import_layers_match_record_replay_with_private_upgrades_and_replacements() {
        use crate::info::{Info, ALWAYS};
        let mut st = Store::empty();
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), state_gen: next_module_id() };
        let a = modules.add_module(st.names.of("A"), &[], true);
        let mut chain = a;
        let mut pads = Vec::new();
        // The chain crosses a project checkpoint before the private-import fork.
        for i in 0..300 {
            chain = modules.add_module(st.names.of(&format!("Pad{i}")), &[(chain, true, false, false)], true);
            pads.push(chain);
        }
        let b = modules.add_module(st.names.of("B"), &[(chain, true, false, false)], true);
        let c = modules.add_module(st.names.of("C"), &[(a, false, true, false), (b, true, false, false)], true);
        let cls = st.names.of("Cls");
        let instance_leaf = |info: &Info| {
            use crate::meta::discr::Key;
            info.inst_trie.child_vals(Key::Const(cls, 0)).into_iter()
                .filter(|&index| info.instance_visible(index))
                .map(|index| {
                    let instance = info.instances.at(index as usize);
                    (instance.name, instance.prio.to_vec())
                }).collect::<Vec<_>>()
        };
        let private = crate::info::name(&mut st.names, &serde_json::json!(["_private", "A", 0, "inst"]));
        let public = st.names.of("inst");
        let mut info = Info::default();
        let mut records = vec![
            (ALWAYS, serde_json::json!({"namespace": ["Builtin"]})),
            (ALWAYS, serde_json::json!({"reducibility": ["red"], "scope": null, "status": "implicitReducible"})),
            (a, serde_json::json!({"alias": ["x"], "target": ["a"]})),
            (a, serde_json::json!({"reducibility": ["red"], "scope": null, "status": "reducible"})),
            (a, serde_json::json!({"instance": ["_private", "A", 0, "inst"], "class": ["Cls"], "priority": 1000, "synthOrder": [], "scope": null, "keys": ["const:Cls:0"]})),
            (a, serde_json::json!({"instance": ["inst"], "class": ["Cls"], "priority": 900, "synthOrder": [], "scope": null, "keys": ["const:Cls:0"]})),
            (b, serde_json::json!({"alias": ["x"], "target": ["b"]})),
            (b, serde_json::json!({"reducibility": ["red"], "scope": null, "status": "irreducible"})),
            (b, serde_json::json!({"instance": ["inst"], "class": ["Cls"], "priority": 500, "synthOrder": [], "scope": null, "keys": ["const:Cls:0"]})),
        ];
        for (i, m) in pads.into_iter().enumerate() {
            records.push((m, serde_json::json!({"alias": ["x"], "target": [format!("pad{i}")]})));
        }
        for (m, v) in &records { let r = crate::record::Record::from_value(&mut st.names, &v).expect("a record"); info.add_record(&mut st.names, &r, *m); }
        let cache = std::env::temp_dir().join(format!("leap-view-layers-{}", std::process::id()));
        for run in 0..3 {
            if run > 0 {
                info = Info::default();
                for (m, v) in &records { let r = crate::record::Record::from_value(&mut st.names, &v).expect("a record"); info.add_record(&mut st.names, &r, *m); }
            }
            if run > 0 { info.cache_views(&cache); }
            if run == 2 { info.plan_views(&modules, [a, b, c]); }
            for m in [b, c, a, b, c] {
                if run > 0 { modules.current = Some(m); }
                let visible = modules.visible(m);
                info.module_view(&st.names, &modules, &visible);
                let mut replay = Info::default();
                for (m, v) in &records { let r = crate::record::Record::from_value(&mut st.names, &v).expect("a record"); replay.add_record(&mut st.names, &r, *m); }
                replay.view(&st.names, |m, private| m == ALWAYS || modules.sees_entry(&visible, m, || private));
                assert_eq!(info.aliases, replay.aliases);
                assert_eq!(info.namespaces, replay.namespaces);
                let red = st.names.of("red");
                assert_eq!(info.red.get(&red), replay.red.get(&red));
                assert!(info.red.get(&red).is_some());
                let actual = instance_leaf(&info);
                assert_eq!(actual, instance_leaf(&replay));
                assert_eq!(actual.iter().any(|&(name, _)| name == private), m != b);
                assert!(actual.iter().any(|&(name, _)| name == public));
            }
        }
        // Project sources arrive as the build proceeds; retiring cached prefixes must preserve their replay.
        let mut project = Info::default();
        let mut built_records = Vec::new();
        for (m, v) in records.iter().filter(|(m, _)| *m == ALWAYS) {
            let r = crate::record::Record::from_value(&mut st.names, &v).expect("a record");
            project.add_record(&mut st.names, &r, *m);
            built_records.push((*m, v.clone()));
        }
        project.cache_views(&cache);
        project.plan_views(&modules, a..=c);
        for m in a..=c {
            for (source, v) in records.iter().filter(|(source, _)| *source == m) {
                let r = crate::record::Record::from_value(&mut st.names, &v).expect("a record");
                project.add_record(&mut st.names, &r, *source);
                built_records.push((*source, v.clone()));
            }
            modules.current = Some(m);
            let visible = modules.visible(m);
            project.module_view(&st.names, &modules, &visible);
            let mut replay = Info::default();
            for (source, v) in &built_records { let r = crate::record::Record::from_value(&mut st.names, &v).expect("a record"); replay.add_record(&mut st.names, &r, *source); }
            replay.view(&st.names, |source, private| source == ALWAYS || modules.sees_entry(&visible, source, || private));
            assert_eq!(project.aliases, replay.aliases);
            assert_eq!(instance_leaf(&project), instance_leaf(&replay));
        }
        // A replacement is loaded after its importers but takes the replaced module's place in their import order:
        // equal-name entries follow the import order, the replacement's before its importers'.
        let replacement = modules.stand_in(a);
        records.push((replacement, serde_json::json!({"alias": ["x"], "target": ["replacement"]})));
        let (m, v) = records.last().unwrap();
        let r = crate::record::Record::from_value(&mut st.names, &v).expect("a record");
        info.add_record(&mut st.names, &r, *m);
        modules.current = Some(b);
        let visible = modules.visible(b);
        info.module_view(&st.names, &modules, &visible);
        let x = st.names.of("x");
        let targets = info.alias_targets(x);
        assert_eq!(targets[0], st.names.of("b"));
        assert_eq!(targets.last(), Some(&st.names.of("replacement")));
        std::fs::remove_dir_all(cache).unwrap();
    }

    #[test]
    fn realized_ownership_merges_visible_forms_across_import_paths() {
        let mut st = Store::empty();
        let origin = st.names.of("Origin");
        let realizing = st.names.of("Realizing");
        let importer = st.names.of("Importer");
        let only_origin = st.names.of("OnlyOrigin");
        let all_origin = st.names.of("AllOrigin");
        let c = Const { name: st.names.of("Origin.realized"), lparams: vec![], ty: st.prop(),
            kind: Kind::Thm { value: st.prop().into(), all: crate::env::Block::Alone }, unsafe_: false };
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), state_gen: next_module_id() };
        let a = modules.add_module(origin, &[], true);
        let b = modules.add_module(realizing, &[(a, true, false, false)], true);
        let d = modules.add_module(importer, &[(a, true, false, false), (b, true, false, false)], true);
        let e = modules.add_module(only_origin, &[(a, true, false, false)], true);
        let f = modules.add_module(all_origin, &[(a, true, true, false)], true);
        modules.push_const(a, 0, &c, Exported::Absent);
        modules.adopt(b, 0, &c, Exported::Axiom);
        // A module sees the original theorem it realizes, even when the first owner hides it.
        assert!(matches!(modules.as_seen(&modules.visible(b), 0, &c).unwrap().kind, Kind::Thm { .. }));
        // Ordinary import sees only the realizing module's axiom view; unrelated imports cannot see it.
        assert!(matches!(modules.as_seen(&modules.visible(d), 0, &c).unwrap().kind, Kind::Axiom));
        assert!(modules.as_seen(&modules.visible(e), 0, &c).is_none());
        assert!(matches!(modules.as_seen(&modules.visible(f), 0, &c).unwrap().kind, Kind::Thm { .. }));
        assert_eq!(modules.exported_form(a, 0), Some(Exported::Absent));
        assert_eq!(modules.exported_form(b, 0), Some(Exported::Axiom));
        // A weaker first import does not hide a full theorem independently exported by another owner.
        modules.form[0] = Exported::Axiom;
        modules.adopted.get_mut(&0).unwrap()[0].1 = Exported::AsIs;
        assert!(matches!(modules.as_seen(&modules.visible(d), 0, &c).unwrap().kind, Kind::Thm { .. }));
        assert!(matches!(c.kind, Kind::Thm { .. }));
    }

    #[test]
    fn exported_defeq_scopes_constant_views_and_reduction_caches() {
        use crate::{env::{Block, Hints}, meta::Meta};

        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let dependency_name = m.st.names.of("Dependency");
        let current_name = m.st.names.of("Current");
        let legacy_name = m.st.names.of("Legacy");
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(),
            names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(),
            axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), state_gen: next_module_id() };
        let dependency = modules.add_module(dependency_name, &[], true);
        let current = modules.add_module(current_name, &[(dependency, false, false, false)], true);
        modules.add_module(legacy_name, &[(current, true, true, false)], false);
        m.modules = Some(modules);
        let prop = m.st.prop();
        let one = m.st.lv.one();
        let ty = m.st.sort(one);
        let hidden = m.st.names.of("Current.hiddenBody");
        let exposed = m.st.names.of("Current.exposedBody");
        let helper = m.st.names.of("Current.pendingHelper");
        let private_import = m.st.names.of("Dependency.body");
        let definition = Const { name: hidden, lparams: vec![], ty, unsafe_: false,
            kind: Kind::Def { value: prop, hints: Hints::Abbrev, all: Block::Alone, partial: false } };
        m.enter_module(dependency_name);
        m.add_const(Const { name: private_import, ..definition.clone() }, Exported::AsIs);
        m.enter_module(current_name);
        m.add_const(definition.clone(), Exported::Axiom);
        m.add_const(Const { name: exposed, ..definition.clone() }, Exported::AsIs);
        m.aux.push(Const { name: helper, ..definition }, Exported::Axiom);
        let hidden = m.st.cnst(hidden, &[]);
        let exposed = m.st.cnst(exposed, &[]);
        let helper = m.st.cnst(helper, &[]);
        let private_import = m.st.cnst(private_import, &[]);

        for expr in [hidden, helper] {
            assert!(m.is_def_eq(expr, prop).unwrap());
            assert!(!m.is_def_eq_exported(expr, prop).unwrap());
            assert!(m.is_def_eq(expr, prop).unwrap());
        }
        assert!(m.is_def_eq(private_import, prop).unwrap());
        assert!(!m.is_def_eq_exported(private_import, prop).unwrap_or(false));
        assert!(m.is_def_eq_exported(exposed, prop).unwrap());
        m.with_zeta_delta(false, FxHashSet::default(), |m| {
            assert!(m.is_def_eq(hidden, prop).unwrap());
            assert!(!m.is_def_eq_exported(hidden, prop).unwrap());
        });
        m.enter_module(legacy_name);
        assert!(m.is_def_eq_exported(hidden, prop).unwrap());
    }

    #[test]
    fn realization_replay_replaces_only_its_owners_public_view() {
        let mut st = Store::empty();
        let c = Const { name: st.names.of("Origin.realized"), lparams: vec![], ty: st.prop(),
            kind: Kind::Thm { value: st.prop().into(), all: crate::env::Block::Alone }, unsafe_: false };
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), state_gen: next_module_id() };
        let origin = modules.add_module(st.names.of("Origin"), &[], true);
        let realizing = modules.add_module(st.names.of("Realizing"), &[], true);
        let only_origin = modules.add_module(st.names.of("OnlyOrigin"), &[(origin, true, false, false)], true);
        let both = modules.add_module(st.names.of("Both"), &[(origin, true, false, false), (realizing, true, false, false)], true);
        modules.push_const(origin, 0, &c, Exported::AsIs);
        modules.adopt(realizing, 0, &c, Exported::AsIs);
        modules.adopt(origin, 0, &c, Exported::Axiom);
        assert_eq!(modules.exported_form(origin, 0), Some(Exported::Axiom));
        assert_eq!(modules.exported_form(realizing, 0), Some(Exported::AsIs));
        assert!(matches!(modules.as_seen(&modules.visible(only_origin), 0, &c).unwrap().kind, Kind::Axiom));
        assert!(matches!(modules.as_seen(&modules.visible(both), 0, &c).unwrap().kind, Kind::Thm { .. }));
        modules.adopt(realizing, 0, &c, Exported::Axiom);
        assert_eq!(modules.adopted[&0].len(), 1);
        assert_eq!(modules.exported_form(realizing, 0), Some(Exported::Axiom));
        assert!(matches!(modules.as_seen(&modules.visible(both), 0, &c).unwrap().kind, Kind::Axiom));
        assert!(matches!(c.kind, Kind::Thm { .. }));
    }

    #[test]
    fn environment_rollback_releases_adopted_and_new_declarations() {
        use crate::{core::Core, meta::Meta};

        let mut meta = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let origin = meta.st.names.of("Origin");
        let current = meta.st.names.of("Current");
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(),
            by_name: FxHashMap::default().into(), imports: vec![].into(), is_module: vec![].into(), of_const: vec![].into(),
            form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), state_gen: next_module_id() };
        let origin_index = modules.add_module(origin, &[], true);
        modules.add_module(current, &[(origin_index, true, false, false)], true);
        meta.modules = Some(modules);
        let imported = meta.st.names.of("realized");
        let fresh = meta.st.names.of("temporary");
        let decl = Const { name: imported, lparams: vec![], ty: meta.st.prop(), kind: Kind::Axiom, unsafe_: false };

        meta.enter_module(origin);
        meta.add_const(decl.clone(), Exported::Absent);
        let imported_slot = meta.env.index_of(imported).unwrap();
        meta.enter_module(current);
        assert!(meta.find(imported).is_none());
        assert!(meta.adopt_const(&decl, Exported::AsIs));
        meta.add_const(Const { name: fresh, ..decl.clone() }, Exported::AsIs);
        let fresh_slot = meta.env.index_of(fresh).unwrap();
        assert!(meta.find(imported).is_some());
        assert!(meta.find(fresh).is_some());

        meta.forget_consts(&[imported, fresh]).unwrap();
        assert_eq!(meta.env.index_of(imported), Some(imported_slot));
        assert!(meta.find(imported).is_none());
        assert!(meta.env.get(&meta.st, fresh).is_none());
        assert!(meta.find(fresh).is_none());
        meta.enter_module(origin);
        assert!(meta.find(imported).is_some());

        meta.enter_module(current);
        assert!(meta.adopt_const(&decl, Exported::AsIs));
        meta.add_const(Const { name: fresh, ..decl }, Exported::AsIs);
        assert_eq!(meta.env.index_of(imported), Some(imported_slot));
        assert_ne!(meta.env.index_of(fresh).unwrap(), fresh_slot);
        assert!(meta.find(imported).is_some());
        assert!(meta.find(fresh).is_some());
    }

    #[test]
    fn unrelated_realizations_get_their_own_declaration_slots() {
        let mut meta = crate::meta::Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let first = meta.st.names.of("First");
        let second = meta.st.names.of("Second");
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(),
            by_name: FxHashMap::default().into(), imports: vec![].into(), is_module: vec![].into(),
            of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), state_gen: next_module_id() };
        modules.add_module(first, &[], true);
        modules.add_module(second, &[], true);
        meta.modules = Some(modules);
        let name = meta.st.names.of("realized");
        let declaration = Const { name, lparams: vec![], ty: meta.st.prop(), kind: Kind::Axiom, unsafe_: false };

        meta.enter_module(first);
        meta.add_const(declaration.clone(), Exported::AsIs);
        let original = meta.env.index_of(name).unwrap();
        meta.enter_module(second);
        assert!(!meta.adopt_const(&declaration, Exported::AsIs));
        meta.add_const(declaration, Exported::AsIs);
        let second_copy = meta.env.index_of(name).unwrap();
        assert_ne!(original, second_copy);
        meta.enter_module(first);
        assert_eq!(meta.env.index_of(name), Some(original));
        meta.enter_module(second);
        assert_eq!(meta.env.index_of(name), Some(second_copy));
    }

    /// A module whose environment has another's realization only through a private import of its import (Lean's
    /// import loads it, though names do not resolve to it) adopts that realization rather than declaring its own.
    #[test]
    fn realizations_behind_private_imports_are_adopted() {
        let mut meta = crate::meta::Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let first = meta.st.names.of("First");
        let middle = meta.st.names.of("Middle");
        let current = meta.st.names.of("Current");
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(),
            by_name: FxHashMap::default().into(), imports: vec![].into(), is_module: vec![].into(),
            of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), state_gen: next_module_id() };
        let f = modules.add_module(first, &[], true);
        let m = modules.add_module(middle, &[(f, false, false, false)], true);
        modules.add_module(current, &[(m, true, false, false)], true);
        meta.modules = Some(modules);
        let name = meta.st.names.of("realized");
        let declaration = Const { name, lparams: vec![], ty: meta.st.prop(), kind: Kind::Axiom, unsafe_: false };

        meta.enter_module(first);
        meta.add_const(declaration.clone(), Exported::AsIs);
        let original = meta.env.index_of(name).unwrap();
        meta.enter_module(current);
        assert!(!meta.sees_name(name));
        assert_eq!(meta.loaded_copy(name), Some(original));
        assert!(meta.adopt_const(&declaration, Exported::AsIs));
        assert_eq!(meta.env.index_of(name), Some(original));
        assert!(!meta.env.is_repeated(name));
    }

    /// A module holds the copy of a realization it adopted although its importer does not load the copy's own
    /// module (Lean's import merged two independent realizations): the importer finds the name in the adopter.
    #[test]
    fn adopters_of_unloaded_copies_hold_them() {
        use crate::core::Core;
        let mut meta = crate::meta::Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let origin = meta.st.names.of("Origin");
        let adopter = meta.st.names.of("Adopter");
        let importer = meta.st.names.of("Importer");
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(),
            by_name: FxHashMap::default().into(), imports: vec![].into(), is_module: vec![].into(),
            of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), state_gen: next_module_id() };
        modules.add_module(origin, &[], true);
        let a = modules.add_module(adopter, &[], true);
        modules.add_module(importer, &[(a, true, false, false)], true);
        meta.modules = Some(modules);
        let name = meta.st.names.of("realized");
        let declaration = Const { name, lparams: vec![], ty: meta.st.prop(), kind: Kind::Axiom, unsafe_: false };

        meta.enter_module(origin);
        meta.add_const(declaration.clone(), Exported::AsIs);
        let i = meta.env.index_of(name).unwrap();
        meta.modules.as_mut().unwrap().adopt(a, i, &declaration, Exported::AsIs);
        meta.enter_module(importer);
        assert_eq!(meta.module_holders(name), vec![adopter]);
    }

    #[test]
    fn first_holder_depends_on_the_imported_part() {
        use crate::core::Core;
        let mut meta = crate::meta::Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let first = meta.st.names.of("First");
        let second = meta.st.names.of("Second");
        let ordinary = meta.st.names.of("Ordinary");
        let all = meta.st.names.of("All");
        let mut modules = Modules::empty();
        let a = modules.add_module(first, &[], true);
        let b = modules.add_module(second, &[], true);
        modules.add_module(ordinary, &[(a, true, false, false), (b, true, false, false)], true);
        modules.add_module(all, &[(a, false, true, false), (b, true, false, false)], true);
        meta.modules = Some(modules);
        let name = meta.st.names.of("realized");
        let decl = Const { name, lparams: vec![], ty: meta.st.prop(), kind: Kind::Axiom, unsafe_: false };
        meta.enter_module(first);
        meta.add_const(decl.clone(), Exported::Absent);
        let i = meta.env.index_of(name).unwrap();
        meta.modules.as_mut().unwrap().adopt(b, i, &decl, Exported::Axiom);

        let positions = [(first, 0), (second, 1)].into_iter().collect();
        meta.enter_module(ordinary);
        assert_eq!(meta.module_holders(name), vec![second]);
        assert_eq!(meta.module_holder_pos(name, ordinary, &positions), Some(Some(1)));
        meta.enter_module(all);
        assert_eq!(meta.module_holders(name), vec![first, second]);
        assert_eq!(meta.module_holder_pos(name, all, &positions), Some(Some(0)));
    }

    /// A realization the module's environment has only behind a private import of its import is in no module of
    /// the module's `getModuleIdxFor?`: a constant's holders are the imports whose data the module loads.
    #[test]
    fn realizations_behind_private_imports_have_no_holders() {
        use crate::core::Core;
        let mut meta = crate::meta::Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let first = meta.st.names.of("First");
        let middle = meta.st.names.of("Middle");
        let current = meta.st.names.of("Current");
        let direct = meta.st.names.of("Direct");
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(),
            by_name: FxHashMap::default().into(), imports: vec![].into(), is_module: vec![].into(),
            of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), state_gen: next_module_id() };
        let f = modules.add_module(first, &[], true);
        let m = modules.add_module(middle, &[(f, false, false, false)], true);
        modules.add_module(current, &[(m, true, false, false)], true);
        modules.add_module(direct, &[(f, true, false, false)], true);
        meta.modules = Some(modules);
        let name = meta.st.names.of("realized");
        let declaration = Const { name, lparams: vec![], ty: meta.st.prop(), kind: Kind::Axiom, unsafe_: false };

        meta.enter_module(first);
        meta.add_const(declaration.clone(), Exported::AsIs);
        meta.enter_module(current);
        assert_eq!(meta.loaded_copy(name), meta.env.index_of(name));
        assert!(meta.module_holders(name).is_empty());
        meta.enter_module(direct);
        assert_eq!(meta.module_holders(name), vec![first]);
    }

    #[test]
    fn exposed_body_uses_public_paths_and_all_realizing_owners() {
        let mut st = Store::empty();
        let nat = st.names.of("Nat");
        let ty = st.cnst(nat, &[]);
        let c = Const { name: st.names.of("Origin.realized"), lparams: vec![], ty,
            kind: Kind::Def { value: st.nat_lit(0), hints: crate::env::Hints::Abbrev, all: crate::env::Block::Alone, partial: false }, unsafe_: false };
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), state_gen: next_module_id() };
        let origin = modules.add_module(st.names.of("Origin"), &[], true);
        let realizing = modules.add_module(st.names.of("Realizing"), &[], true);
        let public = modules.add_module(st.names.of("Public"), &[(origin, true, false, false)], true);
        let private = modules.add_module(st.names.of("Private"), &[(origin, false, false, false)], true);
        let private_all = modules.add_module(st.names.of("PrivateAll"), &[(origin, false, true, false)], true);
        let reexport = modules.add_module(st.names.of("Reexport"), &[(realizing, true, false, false)], true);
        let diamond = modules.add_module(st.names.of("Diamond"), &[(public, true, false, false), (private, true, false, false)], true);
        modules.push_const(origin, 0, &c, Exported::AsIs);
        assert!(modules.exposed(0, Some(&modules.visible(public))));
        assert!(modules.contains_public(0, Some(&modules.visible(public))));
        assert!(!modules.exposed(0, Some(&modules.visible(private))));
        assert!(!modules.contains_public(0, Some(&modules.visible(private))));
        assert!(!modules.exposed(0, Some(&modules.visible(private_all))));
        assert!(!modules.contains_public(0, Some(&modules.visible(private_all))));
        // A later public route upgrades a module first visited along a private route.
        assert!(modules.exposed(0, Some(&modules.visible(diamond))));
        assert!(modules.contains_public(0, Some(&modules.visible(diamond))));
        modules.form[0] = Exported::Absent;
        assert!(!modules.contains_public(0, Some(&modules.visible(public))));
        modules.adopt(realizing, 0, &c, Exported::AsIs);
        assert!(modules.exposed(0, Some(&modules.visible(reexport))));
        assert!(!modules.exposed(0, Some(&modules.visible(public))));
        modules.adopted.get_mut(&0).unwrap()[0].1 = Exported::Axiom;
        assert!(!modules.exposed(0, Some(&modules.visible(reexport))));
        assert!(modules.contains_public(0, Some(&modules.visible(reexport))));
    }

    /// A type that was not a class reads as one once its class record is in force in the same command, and not once a
    /// restored environment drops the record, whatever was asked of it before.
    #[test]
    fn a_class_recorded_mid_command_is_a_class_to_later_queries() {
        use crate::meta::Meta;
        let mut meta = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let current = meta.st.names.of("Current");
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(),
            by_name: FxHashMap::default().into(), imports: vec![].into(), is_module: vec![].into(), of_const: vec![].into(),
            form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), state_gen: next_module_id() };
        modules.add_module(current, &[], true);
        meta.modules = Some(modules);
        meta.enter_module(current);
        let foo = meta.st.names.of("Foo");
        let ty = meta.st.prop();
        meta.add_const(Const { name: foo, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false }, Exported::AsIs);
        let class = meta.st.cnst(foo, &[]);
        assert_eq!(meta.is_class(class).unwrap(), None);
        let before = meta.environment_checkpoint();
        meta.add_entry(&crate::record::Record::Class { name: foo, out_params: vec![], out_level_params: vec![] });
        assert_eq!(meta.is_class(class).unwrap(), Some(foo));
        meta.restore_environment(&before);
        assert_eq!(meta.is_class(class).unwrap(), None);
    }

    #[test]
    fn lazy_axiom_cache_handles_sibling_reuse_and_lane_isolation() {
        let mut st = Store::empty();
        let a_mod = st.names.of("ModA");
        let b_mod = st.names.of("ModB");
        let foo = st.names.of("foo");
        let bar = st.names.of("bar");
        let prop = st.prop();
        let ty_bar = crate::expr::Expr(99);
        let c_foo = Const { name: foo, lparams: vec![], ty: prop, kind: Kind::Def { value: prop, hints: crate::env::Hints::Abbrev, all: crate::env::Block::Alone, partial: true }, unsafe_: false };
        let c_bar = Const { name: bar, lparams: vec![], ty: ty_bar, kind: Kind::Def { value: prop, hints: crate::env::Hints::Opaque, all: crate::env::Block::Alone, partial: false }, unsafe_: false };

        let mut base = Modules {
            current: None, closures: Default::default(), headers: Default::default(), server: Default::default(),
            by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(),
            imports: vec![].into(), is_module: vec![].into(), of_const: vec![].into(),
            form: vec![].into(), axioms: Default::default(), adopted: FxHashMap::default().into(),
            adopted_bits: Vec::new().into(),
            state_gen: next_module_id(),
        };
        let ma = base.add_module(a_mod, &[], true);
        let mb = base.add_module(b_mod, &[(ma, true, false, false)], true);

        // Sibling clones push distinct constants at the same index 0.
        let mut left = base.clone();
        let mut right = base.clone();
        left.push_lazy_const(ma, 0, Exported::Axiom);
        right.push_lazy_const(ma, 0, Exported::Axiom);

        let view = left.visible(mb);
        let ax_foo = left.as_seen(&view, 0, &c_foo).expect("foo axiom");
        assert_eq!(ax_foo.name, foo);
        assert!(matches!(ax_foo.kind, Kind::Axiom));
        assert!(ax_foo.unsafe_, "partial def exported as unsafe axiom");

        let ax_bar = right.as_seen(&view, 0, &c_bar).expect("bar axiom");
        assert_eq!(ax_bar.name, bar);
        assert_eq!(ax_bar.ty, ty_bar);
        assert!(matches!(ax_bar.kind, Kind::Axiom));
        assert!(!ax_bar.unsafe_, "theorem exported as safe axiom");

        // Forked lane materializes new indices into `lane` without mutating inherited `cache`.
        let mut lane = left.clone();
        lane.layer_for_lane();
        lane.push_lazy_const(ma, 1, Exported::Axiom);
        let ax_lane = lane.as_seen(&view, 1, &c_bar).expect("lane axiom");
        assert_eq!(ax_lane.name, bar);
        assert!(left.axioms.cache.by_idx.borrow().get(&1).is_none());
    }
}

fn has(s: &[u64], m: u32) -> bool {
    s.get(m as usize / 64).is_some_and(|w| w >> (m % 64) & 1 != 0)
}

fn set(s: &mut [u64], m: u32) {
    s[m as usize / 64] |= 1 << (m % 64);
}

impl ModuleSet {
    pub(crate) fn remove(&mut self, m: u32) {
        for (bits, index, mask) in [
            (&mut self.access, m as usize / 32, 3 << (2 * (m % 32))),
            (&mut self.exported, m as usize / 64, 1 << (m % 64)),
        ] {
            if let Some(word) = bits.get_mut(index) {
                *word &= !mask;
                while bits.last() == Some(&0) { bits.pop(); }
            }
        }
    }
    #[inline]
    fn access(&self, m: u32) -> u64 {
        self.access.get(m as usize / 32).map_or(0, |w| (w >> (2 * (m % 32))) & 3)
    }
    /// Whether the declaration sees module `m`'s data.
    #[inline]
    pub fn contains(&self, m: u32) -> bool {
        self.access(m) != 0
    }
    /// Whether the declaration sees module `m`'s private part.
    #[inline]
    pub fn private(&self, m: u32) -> bool {
        self.access(m) & 2 != 0
    }
    /// Whether a public import path reaches `m`, including this closure's root.
    #[inline]
    pub fn exports(&self, m: u32) -> bool {
        has(&self.exported, m)
    }
}

/// Access to declarations along an import path. The root's private import level applies transitively.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum ImportAccess { Exported, All, Legacy }

impl ImportAccess {
    fn through(self, edge: &Import) -> Option<Self> {
        match self {
            Self::Legacy => Some(Self::Legacy),
            Self::All if edge.all => Some(Self::All),
            Self::All => Some(Self::Exported),
            Self::Exported => edge.public.then_some(Self::Exported),
        }
    }
}

/// An import: the imported module, whether it is public (re-exported), whether it is `import all` and whether it is
/// `meta`.
#[derive(Clone, Copy, serde::Serialize, serde::Deserialize)]
struct Import {
    module: u32,
    public: bool,
    all: bool,
    meta: bool,
}

/// A module's header as Lean's import makes it: whether it is a `module` file, its direct imports (module, public,
/// import all, meta) and the modules its import closure loads (`EnvironmentHeader.modules`), in Lean's order.
pub struct ModuleHeader {
    pub is_module: bool,
    pub imports: Vec<(Name, bool, bool, bool)>,
    pub modules: Vec<(Name, EffectiveImport)>,
}

/// The phases a module's IR is available for, as Lean's `IRPhases`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IrPhases {
    Runtime,
    Comptime,
    All,
}

/// A module as an import closure loads it, as Lean's `EffectiveImport`: the import that first reached it (its
/// `meta` flag) with the effective flags of every path reaching it.
#[derive(Clone, Copy, Debug)]
pub struct EffectiveImport {
    pub module: u32,
    pub import_all: bool,
    pub is_exported: bool,
    pub is_meta: bool,
    pub ir_phases: IrPhases,
    pub has_data: bool,
    pub needs_ir_trans: bool,
}

/// How a constant of a `module` file appears in its module's exported part, which importers that do not see the
/// module's private part see.
#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub enum Exported {
    AsIs,
    /// As an axiom: a definition whose body it does not expose, or a theorem.
    Axiom,
    /// Not at all: a private declaration.
    Absent,
}

/// Append-only cache of materialized axiom views. Entries are keyed by constant index; if sibling branches
/// reuse the same index for distinct constants, mismatches fall back to `overflow` rather than returning
/// another branch's axiom view.
#[derive(Default)]
struct AxiomCache {
    entries: crate::expr::ChunkedArena<Const, 8>,
    by_idx: std::cell::RefCell<FxHashMap<u32, usize>>,
    overflow: std::cell::RefCell<Vec<usize>>,
}

impl AxiomCache {
    #[inline]
    fn matches(cached: &Const, c: &Const) -> bool {
        cached.name == c.name && cached.ty == c.ty && cached.unsafe_ == c.exported_axiom_unsafe()
            && cached.lparams == c.lparams
    }
    #[inline]
    fn get_matching(&self, i: u32, c: &Const) -> Option<&Const> {
        if let Some(&slot) = self.by_idx.borrow().get(&i) {
            let entry = self.entries.get(slot);
            if Self::matches(entry, c) {
                return Some(entry);
            }
        }
        let slot = self.overflow.borrow().iter().copied().find(|&slot| Self::matches(self.entries.get(slot), c))?;
        Some(self.entries.get(slot))
    }
    fn get_or_insert(&self, i: u32, c: &Const) -> &Const {
        if let Some(entry) = self.get_matching(i, c) {
            return entry;
        }
        let slot = self.entries.push_shared(c.exported_axiom());
        let mut by_idx = self.by_idx.borrow_mut();
        match by_idx.entry(i) {
            std::collections::hash_map::Entry::Vacant(e) => {
                e.insert(slot);
            }
            std::collections::hash_map::Entry::Occupied(_) => {
                drop(by_idx);
                self.overflow.borrow_mut().push(slot);
            }
        }
        self.entries.get(slot)
    }
}

/// Axiom exports of the dependency snapshot and build modules, materialized on first read.
/// Dependency positions live in `deferred` (`AxiomViews`); build-module axiom exports are identified
/// by `Modules.form` / `Modules.adopted` and materialized lazily into `cache` (or `lane` after `fork()`).
#[derive(Clone, Default)]
struct Axioms {
    base: crate::shared::Shared<FxHashMap<u32, Const>>,
    deferred: Option<crate::shared::Shared<AxiomViews>>,
    cache: std::sync::Arc<AxiomCache>,
    /// Per-lane side cache for deferred axiom views so forked lanes do not write into inherited pages.
    lane: Option<std::sync::Arc<AxiomCache>>,
}

/// Dependency constant positions are dense; the index holds only positions exported as axioms.
#[derive(Default)]
struct AxiomViews {
    positions: Box<[u32]>,
    values: Box<[std::cell::OnceCell<Box<Const>>]>,
}

impl AxiomViews {
    fn from_indices(indices: impl IntoIterator<Item = u32>) -> Self {
        let indices: Vec<_> = indices.into_iter().collect();
        let len = indices.iter().max().map_or(0, |&i| i as usize + 1);
        let mut positions = vec![u32::MAX; len];
        let mut values = Vec::with_capacity(indices.len());
        for i in indices {
            if positions[i as usize] != u32::MAX { continue; }
            positions[i as usize] = values.len() as u32;
            values.push(std::cell::OnceCell::new());
        }
        Self { positions: positions.into_boxed_slice(), values: values.into_boxed_slice() }
    }
    #[inline]
    fn get(&self, i: &u32) -> Option<&std::cell::OnceCell<Box<Const>>> {
        let &position = self.positions.get(*i as usize)?;
        (position != u32::MAX).then(|| &self.values[position as usize])
    }
    fn contains_key(&self, i: &u32) -> bool {
        self.positions.get(*i as usize).is_some_and(|&position| position != u32::MAX)
    }
    fn keys(&self) -> impl Iterator<Item = u32> {
        self.positions.iter().enumerate().filter_map(|(i, &position)| (position != u32::MAX).then_some(i as u32))
    }
}

impl From<FxHashMap<u32, Const>> for Axioms {
    fn from(base: FxHashMap<u32, Const>) -> Self {
        Self { base: base.into(), deferred: None, cache: Default::default(), lane: None }
    }
}

impl Axioms {
    fn from_indices(indices: impl IntoIterator<Item = u32>) -> Self {
        Self { deferred: Some(AxiomViews::from_indices(indices).into()), ..Self::default() }
    }
    fn layer_for_lane(&mut self) {
        self.lane = Some(Default::default());
    }
    /// Return the cached axiom view of constant `i`, or materialize `c.exported_axiom()` lazily without
    /// mutating inherited zygote pages in a forked lane. Callers must already have confirmed `Exported::Axiom`.
    #[inline]
    fn get(&self, i: &u32, c: &Const) -> Option<&Const> {
        if let Some(v) = self.base.get(i) {
            return Some(v);
        }
        if let Some(cell) = self.deferred.as_ref().and_then(|views| views.get(i)) {
            return Some(match cell.get() {
                Some(view) => view.as_ref(),
                None => self.materialize_cell(*i, cell, c),
            });
        }
        Some(self.materialize_cached(*i, c))
    }
    #[cold]
    #[inline(never)]
    fn materialize_cell<'a>(&'a self, i: u32, cell: &'a std::cell::OnceCell<Box<Const>>, c: &Const) -> &'a Const {
        if self.lane.is_some() {
            return self.materialize_cached(i, c);
        }
        cell.get_or_init(|| Box::new(c.exported_axiom())).as_ref()
    }
    #[cold]
    #[inline(never)]
    fn materialize_cached(&self, i: u32, c: &Const) -> &Const {
        if let Some(lane) = &self.lane {
            if let Some(v) = self.cache.get_matching(i, c) {
                return v;
            }
            lane.get_or_insert(i, c)
        } else {
            self.cache.get_or_insert(i, c)
        }
    }
    fn keys(&self) -> impl Iterator<Item = u32> {
        self.base.keys().copied().chain(self.deferred.iter().flat_map(|views| views.keys()))
    }
}

fn build_adopted_bits(adopted: &FxHashMap<u32, Vec<(u32, Exported)>>) -> crate::shared::Shared<Vec<u64>> {
    let Some(&max_id) = adopted.keys().max() else {
        return Vec::new().into();
    };
    let mut bits = vec![0u64; (max_id as usize >> 6) + 1];
    for &id in adopted.keys() {
        bits[id as usize >> 6] |= 1u64 << (id & 63);
    }
    bits.into()
}

fn set_adopted_bit(bits: &mut Vec<u64>, i: usize) {
    let w = i >> 6;
    if w >= bits.len() {
        bits.resize(w + 1, 0);
    }
    bits[w] |= 1u64 << (i & 63);
}

fn clear_adopted_bit(bits: &mut Vec<u64>, i: usize) {
    let w = i >> 6;
    if let Some(slot) = bits.get_mut(w) {
        *slot &= !(1u64 << (i & 63));
    }
}

/// Per-module constant index: contiguous `[start, end)` ranges for immutable dependency modules plus an
/// `im::HashMap` overlay for newly built or mutated modules, avoiding per-module heap vectors at startup.
#[derive(Clone, Default)]
struct ModuleConstIndex {
    dep_ranges: crate::shared::Shared<Vec<Option<(u32, u32)>>>,
    extra: im::HashMap<u32, crate::shared::AppendVec<u32>, rustc_hash::FxBuildHasher>,
}

enum ModuleConstIter<'a> {
    Empty,
    Range(std::ops::Range<usize>),
    Append { vec: &'a crate::shared::AppendVec<u32>, pos: usize },
}

impl Iterator for ModuleConstIter<'_> {
    type Item = usize;
    #[inline]
    fn next(&mut self) -> Option<usize> {
        match self {
            Self::Empty => None,
            Self::Range(r) => r.next(),
            Self::Append { vec, pos } => {
                let v = vec.get(*pos).copied()?;
                *pos += 1;
                Some(v as usize)
            }
        }
    }
}

impl ModuleConstIndex {
    fn from_owners(owners: impl Iterator<Item = u32>, num_modules: usize) -> Self {
        let mut ranges: Vec<Option<(u32, u32)>> = vec![Some((0, 0)); num_modules];
        let mut extra = FxHashMap::<u32, Vec<u32>>::default();
        for (i, m) in owners.enumerate() {
            if m == crate::info::ALWAYS {
                continue;
            }
            let mi = m as usize;
            let iu = i as u32;
            if mi < ranges.len() {
                match ranges[mi] {
                    Some((0, 0)) => ranges[mi] = Some((iu, iu + 1)),
                    Some((s, e)) if e == iu => ranges[mi] = Some((s, iu + 1)),
                    Some((s, e)) => {
                        let v = extra.entry(m).or_default();
                        v.extend(s..e);
                        v.push(iu);
                        ranges[mi] = None;
                    }
                    None => extra.entry(m).or_default().push(iu),
                }
            } else {
                extra.entry(m).or_default().push(iu);
            }
        }
        Self {
            dep_ranges: ranges.into(),
            extra: extra.into_iter().map(|(m, v)| (m, v.into())).collect(),
        }
    }

    fn constants(&self, m: u32) -> ModuleConstIter<'_> {
        if let Some(indices) = self.extra.get(&m) {
            ModuleConstIter::Append { vec: indices, pos: 0 }
        } else if let Some(Some((s, e))) = self.dep_ranges.get(m as usize) {
            if s < e {
                ModuleConstIter::Range((*s as usize)..(*e as usize))
            } else {
                ModuleConstIter::Empty
            }
        } else {
            ModuleConstIter::Empty
        }
    }

    fn materialize(&mut self, m: u32) {
        if let Some(slot) = self.dep_ranges.get(m as usize).copied().flatten() {
            self.dep_ranges[m as usize] = None;
            if slot.0 < slot.1 {
                let mut v = crate::shared::AppendVec::default();
                for j in slot.0..slot.1 {
                    v.push(j);
                }
                self.extra.insert(m, v);
            }
        }
    }

    fn push(&mut self, m: u32, i: u32) {
        if (m as usize) < self.dep_ranges.len() {
            self.materialize(m);
        }
        self.extra.entry(m).or_default().push(i);
    }

    fn remove(&mut self, m: &u32) {
        if (*m as usize) < self.dep_ranges.len() && self.dep_ranges[*m as usize].is_some() {
            self.dep_ranges[*m as usize] = None;
        }
        self.extra.remove(m);
    }

    fn remove_const(&mut self, m: u32, old: usize) {
        if (m as usize) < self.dep_ranges.len() {
            self.materialize(m);
        }
        if let Some(existing) = self.extra.get(&m) {
            let mut kept = crate::shared::AppendVec::default();
            for &j in existing.iter().filter(|&&j| j as usize != old) {
                kept.push(j);
            }
            self.extra.insert(m, kept);
        }
    }

    #[cfg(test)]
    fn contains_key(&self, m: &u32) -> bool {
        self.extra.contains_key(m)
            || self.dep_ranges.get(*m as usize).copied().flatten().is_some_and(|(s, e)| s < e)
    }
}

#[derive(Clone)]
pub struct Modules {
    /// The module the current declarations are of (`Meta::enter_module`).
    pub current: Option<u32>,
    closures: std::sync::Arc<std::cell::RefCell<im::HashMap<(u32, ImportAccess, bool), ModuleSet, rustc_hash::FxBuildHasher>>>,
    /// The last module's `header_modules`: the ones before it are not kept, as each holds its import closure.
    headers: std::sync::Arc<std::cell::RefCell<Option<(u32, std::sync::Arc<[u32]>)>>>,
    /// The `module` files that import at the server level: `Elab.inServer` is set in their header-time options
    /// (`processHeaderCore`), or a program imports them at that level (`importModules (level := .server)`).
    server: crate::shared::Shared<rustc_hash::FxHashSet<u32>>,
    names: crate::shared::Shared<Vec<Name>>,
    by_name: crate::shared::Shared<FxHashMap<Name, u32>>,
    imports: crate::shared::Shared<Vec<crate::shared::Shared<Vec<Import>>>>,
    /// Whether each module is a `module` file (others export everything).
    is_module: crate::shared::Shared<Vec<bool>>,
    /// The module of each constant, in the environment's order.
    of_const: crate::shared::AppendVec<u32>,
    /// Constants by owning module, in environment order, shared across realization branches.
    by_module: ModuleConstIndex,
    form: crate::shared::AppendVec<Exported>,
    /// The axiom form of the constants exported as axioms.
    axioms: Axioms,
    /// Constants other modules took up as their own (`adopt`), by position: each taking module and how it exports
    /// the constant.
    adopted: crate::shared::Shared<FxHashMap<u32, Vec<(u32, Exported)>>>,
    adopted_bits: crate::shared::Shared<Vec<u64>>,
    /// Monotonic generation bumped on every constant/form/adoption mutation, for O(1) `seen_form` cache validation.
    state_gen: u64,
}

#[derive(serde::Serialize, serde::Deserialize)]
struct SavedModules {
    added_names: NameDelta,
    names: crate::shared::Shared<Vec<Name>>,
    imports: crate::shared::Shared<Vec<crate::shared::Shared<Vec<Import>>>>,
    is_module: crate::shared::Shared<Vec<bool>>,
    of_const: crate::shared::AppendVec<u32>,
    form: crate::shared::AppendVec<Exported>,
    axioms: Vec<u32>,
    adopted: crate::shared::Shared<FxHashMap<u32, Vec<(u32, Exported)>>>,
}

impl Modules {
    /// The modules of the environment `env` (Shomei's: an environment pack and the modules added to it): each row of
    /// its constant table is a constant of the row's module, shown to importers as the row says.  A constant that
    /// several modules hold has a row for each of them.
    pub fn from_store(env: &shomei_store::env::Env, extent: shomei_store::env::Extent) -> Modules {
        use shomei_store::env::{CONST_BODY_EXPORTED, CONST_EXPORTED, IMPORT_ALL, IMPORT_EXPORTED, IMPORT_META, MODULE_USES_MODULE_SYSTEM};
        let count = extent.modules;
        let rows: Vec<_> = (0..count).map(|m| env.module(m)).collect();
        let module_names: Vec<Name> = rows.iter().map(|r| r.name.into()).collect();
        let by_name = module_names.iter().enumerate().map(|(i, &m)| (m, i as u32)).collect();
        let imports: Vec<crate::shared::Shared<Vec<Import>>> = rows
            .iter()
            .map(|r| {
                env.list_items(r.imports)
                    .chunks_exact(2)
                    .map(|pair| Import {
                        module: pair[0],
                        public: pair[1] & IMPORT_EXPORTED != 0,
                        all: pair[1] & IMPORT_ALL != 0,
                        meta: pair[1] & IMPORT_META != 0,
                    })
                    .collect::<Vec<_>>()
                    .into()
            })
            .collect();
        let is_module: Vec<bool> = rows.iter().map(|r| r.flags & MODULE_USES_MODULE_SYSTEM != 0).collect();
        let consts = extent.consts;
        let mut of_const = Vec::with_capacity(consts as usize);
        let mut form = Vec::with_capacity(consts as usize);
        let mut axioms = Vec::new();
        for i in 0..consts {
            let row = env.const_row(i);
            of_const.push(row.module);
            form.push(if row.flags & CONST_EXPORTED == 0 {
                Exported::Absent
            } else if row.flags & CONST_BODY_EXPORTED == 0 {
                axioms.push(i);
                Exported::Axiom
            } else {
                Exported::AsIs
            });
        }
        let by_module = ModuleConstIndex::from_owners(of_const.iter().copied(), module_names.len());
        let adopted: FxHashMap<u32, Vec<(u32, Exported)>> = FxHashMap::default();
        Modules {
            current: None,
            closures: Default::default(),
            headers: Default::default(),
            server: Default::default(),
            names: module_names.into(),
            by_name,
            imports: imports.into(),
            is_module: is_module.into(),
            of_const: of_const.into(),
            by_module,
            form: form.into(),
            axioms: Axioms::from_indices(axioms),
            adopted_bits: build_adopted_bits(&adopted),
            adopted: adopted.into(),
            state_gen: next_module_id(),
        }
    }
    pub(crate) fn constants(&self, m: u32) -> impl Iterator<Item = usize> + '_ {
        self.by_module.constants(m)
    }
    /// The constants module `m` holds, as its `.olean` lists them: those it installed, then in index order those it
    /// adopted, an identical constant another module added that its own realization took up.
    pub(crate) fn held_constants(&self, m: u32) -> impl Iterator<Item = usize> + '_ {
        let mut adopted: Vec<usize> = self.adopted.iter()
            .filter(|(_, owners)| owners.iter().any(|&(a, _)| a == m))
            .map(|(&i, _)| i as usize).collect();
        adopted.sort_unstable();
        self.constants(m).chain(adopted)
    }
    /// Add a module after the snapshot's (one a file build makes): its name, its imports as (module, public, import
    /// all, meta), and whether it is a `module` file. Its index is returned.
    #[cfg(test)]
    pub(crate) fn empty() -> Self {
        Self {
            current: None,
            closures: Default::default(),
            headers: Default::default(),
            server: Default::default(),
            by_module: Default::default(),
            names: vec![].into(),
            by_name: FxHashMap::default().into(),
            imports: vec![].into(),
            is_module: vec![].into(),
            of_const: vec![].into(),
            form: vec![].into(),
            axioms: FxHashMap::default().into(),
            adopted: FxHashMap::default().into(),
            adopted_bits: Vec::new().into(),
            state_gen: next_module_id(),
        }
    }

    /// Build a minimal module graph (imports and `is_module` flags only) for visibility queries
    /// before the full dependency snapshot is loaded.
    pub fn from_import_graph(imports: &[Vec<(u32, bool, bool, bool)>], is_module: &[bool]) -> Self {
        assert_eq!(imports.len(), is_module.len(), "module import graph and flags length mismatch");
        let mut modules = Self {
            current: None,
            closures: Default::default(),
            headers: Default::default(),
            server: Default::default(),
            by_module: Default::default(),
            names: Vec::with_capacity(imports.len()).into(),
            by_name: FxHashMap::with_capacity_and_hasher(imports.len(), Default::default()).into(),
            imports: Vec::with_capacity(imports.len()).into(),
            is_module: Vec::with_capacity(imports.len()).into(),
            of_const: Vec::new().into(),
            form: Vec::new().into(),
            axioms: FxHashMap::default().into(),
            adopted: FxHashMap::default().into(),
            adopted_bits: Vec::new().into(),
            state_gen: next_module_id(),
        };
        for (k, (imps, &is_mod)) in imports.iter().zip(is_module).enumerate() {
            modules.add_module(Name(k as u32 + 1), imps, is_mod);
        }
        modules
    }

    pub fn add_module(&mut self, name: Name, imports: &[(u32, bool, bool, bool)], is_module: bool) -> u32 {
        std::sync::Arc::make_mut(&mut self.closures);
        self.headers = Default::default();
        let m = self.imports.len() as u32;
        assert!(self.by_name.insert(name, m).is_none(), "a second module of one name");
        self.names.push(name);
        self.imports.push(imports.iter().map(|&(module, public, all, meta)| Import { module, public, all, meta }).collect::<Vec<_>>().into());
        self.is_module.push(is_module);
        m
    }
    /// A module standing in for module `m`, of its name, imports and kind, which every import of `m` names from here
    /// on: `m`'s constants and entries stay `m`'s, and no importer sees them. Its index is returned.
    pub fn stand_in(&mut self, m: u32) -> u32 {
        std::sync::Arc::make_mut(&mut self.closures).get_mut().retain(|_, closure| !closure.contains(m));
        self.headers = Default::default();
        let n = self.imports.len() as u32;
        let name = self.names[m as usize];
        self.names.push(name);
        self.by_name.insert(name, n);
        let imports = self.imports[m as usize].clone();
        let is_module = self.is_module[m as usize];
        self.imports.push(imports);
        self.is_module.push(is_module);
        for imports in self.imports.iter_mut() {
            if !imports.iter().any(|i| i.module == m) { continue; }
            for i in imports.iter_mut() {
                if i.module == m { i.module = n; }
            }
        }
        n
    }
    /// Undo a failed [`Modules::stand_in`] created at `stand_in` for `ours`, discarding constants noted
    /// from `start` on and any adoptions made for `stand_in`, and restoring `ours` as owner and import target.
    pub fn rollback_stand_in(&mut self, stand_in: u32, ours: u32, start: usize) {
        assert_eq!(stand_in as usize + 1, self.imports.len(), "stand-in rollback must undo the latest stand-in");
        let name = self.names[stand_in as usize];
        self.by_module.remove(&stand_in);
        let mut emptied = Vec::new();
        for (&idx, owners) in self.adopted.iter_mut() {
            owners.retain(|(owner, _)| *owner != stand_in);
            if owners.is_empty() {
                emptied.push(idx);
            }
        }
        for idx in emptied {
            self.adopted.remove(&idx);
            clear_adopted_bit(&mut self.adopted_bits, idx as usize);
        }
        self.server.remove(&stand_in);
        for i in start..self.of_const.len() {
            if self.of_const[i] == stand_in {
                self.of_const[i] = crate::info::ALWAYS;
                self.form[i] = Exported::Absent;
            }
        }
        self.names.pop();
        self.imports.pop();
        self.is_module.pop();
        self.by_name.insert(name, ours);
        for imports in self.imports.iter_mut() {
            if !imports.iter().any(|i| i.module == stand_in) { continue; }
            for i in imports.iter_mut() {
                if i.module == stand_in { i.module = ours; }
            }
        }
        std::sync::Arc::make_mut(&mut self.closures).get_mut().retain(|_, closure| !closure.contains(stand_in));
        self.headers = Default::default();
        self.current = Some(ours);
        self.state_gen = next_module_id();
    }
    /// Roll back constants and adoptions added for module `m` from env index `start` onward.
    pub fn rollback_module_consts(&mut self, m: u32, start: usize) {
        self.by_module.remove(&m);
        let mut emptied = Vec::new();
        for (&idx, owners) in self.adopted.iter_mut() {
            owners.retain(|(owner, _)| *owner != m);
            if owners.is_empty() {
                emptied.push(idx);
            }
        }
        for idx in emptied {
            self.adopted.remove(&idx);
            clear_adopted_bit(&mut self.adopted_bits, idx as usize);
        }
        for i in start..self.of_const.len() {
            if self.of_const[i] == m {
                self.of_const[i] = crate::info::ALWAYS;
                self.form[i] = Exported::Absent;
            }
        }
        self.state_gen = next_module_id();
    }
    /// Whether module `m` stands in for an earlier module of its name (`stand_in`).
    pub fn is_stand_in(&self, m: u32) -> bool {
        self.names[..m as usize].contains(&self.names[m as usize])
    }
    /// Note the environment's `i`-th constant, `c`, just added, as a constant of module `m` that importers not
    /// seeing `m`'s private part see as `export` says.
    #[inline(always)]
    pub(crate) fn seen_stamp(&self) -> u64 {
        (self.state_gen << 24) ^ u64::from(self.current.unwrap_or(u32::MAX))
    }
    pub fn push_const(&mut self, m: u32, i: usize, _c: &Const, export: Exported) {
        assert!(i >= self.of_const.len(), "constants noted out of order");
        self.reserve_constants(i);
        self.of_const.push(m);
        self.by_module.push(m, i as u32);
        self.form.push(export);
        self.state_gen = next_module_id();
    }
    /// Note a lazy artifact-backed constant `i` of module `m` without decoding its `Const` (its axiom view is
    /// materialized on first read).
    pub(crate) fn push_lazy_const(&mut self, m: u32, i: usize, export: Exported) {
        assert!(i >= self.of_const.len(), "constants noted out of order");
        self.reserve_constants(i);
        self.of_const.push(m);
        self.by_module.push(m, i as u32);
        self.form.push(export);
        self.state_gen = next_module_id();
    }
    /// The environment's `i`-th constant, `c`, just added, is the `old`-th constant's module's in its place, exported
    /// as that one is: the `old`-th is none of the module's constants.
    pub fn replace_const(&mut self, old: usize, i: usize, c: &Const) {
        let m = self.of_const[old];
        let export = *self.form.get(old).expect("a noted constant");
        self.push_const(m, i, c, export);
        self.by_module.remove_const(m, old);
    }
    /// Slots allocated on other environment branches have no declaration in this branch.
    pub(crate) fn reserve_constants(&mut self, len: usize) {
        if self.of_const.len() < len {
            while self.of_const.len() < len {
                self.of_const.push(crate::info::ALWAYS);
                self.form.push(Exported::Absent);
            }
            self.state_gen = next_module_id();
        }
    }
    /// The name of module `m`.
    pub fn name(&self, m: u32) -> Name {
        self.names[m as usize]
    }
    /// Set module `m`'s export view of the environment's `i`-th constant, `c`. Realization replay updates that
    /// owner's view; independently realizing modules retain their own views, which import merges.
    pub fn adopt(&mut self, m: u32, i: usize, _c: &Const, export: Exported) {
        if self.of_const[i] == m {
            self.form[i] = export;
        } else {
            let owners = self.adopted.entry(i as u32).or_default();
            if let Some((_, form)) = owners.iter_mut().find(|(owner, _)| *owner == m) {
                *form = export;
            } else {
                owners.push((m, export));
            }
            set_adopted_bit(&mut self.adopted_bits, i);
        }
        self.state_gen = next_module_id();
    }
    /// Lazy variant of [`Modules::adopt`] that defers axiom-view creation until first read.
    pub(crate) fn adopt_lazy(&mut self, m: u32, i: usize, export: Exported) {
        if self.of_const[i] == m {
            self.form[i] = export;
        } else {
            let owners = self.adopted.entry(i as u32).or_default();
            if let Some((_, form)) = owners.iter_mut().find(|(owner, _)| *owner == m) {
                *form = export;
            } else {
                owners.push((m, export));
            }
            set_adopted_bit(&mut self.adopted_bits, i);
        }
        self.state_gen = next_module_id();
    }
    /// Remove module `m`'s adopted view of constant `i`, preserving the other owners' views.
    pub(crate) fn remove_adoption(&mut self, m: u32, i: usize) -> bool {
        let key = i as u32;
        let Some(owners) = self.adopted.get(&key) else { return false };
        let Some(position) = owners.iter().position(|(owner, _)| *owner == m) else { return false };
        if owners.len() == 1 {
            self.adopted.remove(&key);
            clear_adopted_bit(&mut self.adopted_bits, i);
        } else {
            self.adopted.get_mut(&key).unwrap().remove(position);
        }
        self.state_gen = next_module_id();
        true
    }

    /// Whether module `m` is a `module` file.
    pub fn is_module(&self, m: u32) -> bool {
        self.is_module[m as usize]
    }
    /// Module `m`'s direct imports, retaining their order and flags.
    /// Module `m`'s direct imports, by index.
    pub fn import_indices(&self, m: u32) -> Vec<u32> {
        self.imports[m as usize].iter().map(|i| i.module).collect()
    }
    pub fn direct_imports(&self, m: u32) -> (bool, Vec<(Name, bool, bool, bool)>) {
        (self.is_module[m as usize], self.imports[m as usize].iter().map(|i| (self.names[i.module as usize], i.public, i.all, i.meta)).collect())
    }
    /// Module `m`'s header (`ModuleHeader`).
    pub fn header(&self, m: u32) -> ModuleHeader {
        let (is_module, imports) = self.direct_imports(m);
        ModuleHeader {
            is_module,
            imports,
            modules: self.effective_imports(m).into_iter().map(|e| (self.names[e.module as usize], e)).collect(),
        }
    }
    /// Whether module `m` imports at the server level ([`Modules::set_server_level`]).
    pub fn server_level(&self, m: u32) -> bool {
        self.server.contains(&m)
    }
    /// Module `m` imports at the server level when `server` holds (see [`Modules::effective_imports`]).
    pub fn set_server_level(&mut self, m: u32, server: bool) {
        if self.server.contains(&m) == server { return; }
        if server { self.server.insert(m); } else { self.server.remove(&m); }
        self.headers = Default::default();
    }
    /// The modules Lean's `importModulesCore` loads for module `m`'s imports, at the level Lean's frontend imports
    /// at (`processHeaderCore`: private for a file that is not a `module`, else server when `Elab.inServer` is set,
    /// else exported), in the order it gives them (`header.modules`).
    pub fn effective_imports(&self, m: u32) -> Vec<EffectiveImport> {
        let private_level = !self.is_module[m as usize];
        let above_exported = private_level || self.server.contains(&m);
        let mut out: Vec<EffectiveImport> = Vec::new();
        // Imports use dense module numbers. Index directly as edges revisit the
        // same imports and upgrade their flags in the original traversal order.
        let mut at = vec![u32::MAX; self.imports.len()];
        self.import_go(m, true, !private_level, true, false, private_level, above_exported, &mut out, &mut at);
        out
    }
    /// `importModulesCore`'s `go` at a level that is the private one (`private_level`) or above the exported one
    /// (`above_exported`).
    #[allow(clippy::too_many_arguments)]
    fn import_go(&self, from: u32, import_all: bool, is_exported: bool, needs_data: bool, needs_ir_trans: bool,
        private_level: bool, above_exported: bool, out: &mut Vec<EffectiveImport>, at: &mut [u32]) {
        for &i in &self.imports[from as usize] {
            let needs_data = needs_data && (i.public || import_all);
            let import_all = private_level || import_all && i.all;
            let is_exported = is_exported && i.public;
            let needs_ir_trans = needs_ir_trans || needs_data && i.meta;
            let needs_ir = needs_ir_trans || import_all || above_exported;
            if !needs_data && !needs_ir {
                continue;
            }
            let ir_phases = if import_all {
                IrPhases::All
            } else if needs_ir_trans {
                IrPhases::Comptime
            } else {
                IrPhases::Runtime
            };
            let k = at[i.module as usize];
            if k != u32::MAX {
                let k = k as usize;
                // Already imported: bump its flags, and its closure's when they change.
                let e = out[k];
                let bumped = EffectiveImport {
                    import_all: import_all || e.import_all,
                    is_exported: is_exported || e.is_exported,
                    has_data: needs_data || e.has_data,
                    needs_ir_trans: needs_ir_trans || e.needs_ir_trans,
                    ir_phases: if ir_phases == e.ir_phases { ir_phases } else { IrPhases::All },
                    ..e
                };
                if (bumped.import_all, bumped.is_exported, bumped.needs_ir_trans, bumped.has_data, bumped.ir_phases)
                    != (e.import_all, e.is_exported, e.needs_ir_trans, e.has_data, e.ir_phases)
                {
                    out[k] = bumped;
                    // Lean's `goRec` closes over this import's own flags, not the bumped ones.
                    self.import_go(i.module, import_all, is_exported, needs_data, needs_ir_trans, private_level, above_exported, out, at);
                }
                continue;
            }
            let e = EffectiveImport { module: i.module, import_all, is_exported, is_meta: i.meta, ir_phases, has_data: needs_data, needs_ir_trans };
            // Its imports come first; Lean numbers a module after them.
            self.import_go(i.module, import_all, is_exported, needs_data, needs_ir_trans, private_level, above_exported, out, at);
            at[i.module as usize] = out.len() as u32;
            out.push(e);
        }
    }
    pub fn index(&self, module: Name) -> Option<u32> {
        self.by_name.get(&module).copied()
    }
    /// The modules whose data `v` sees, each with whether `v` sees its private part (always for a module that is not
    /// a `module` file, whose exported part is all of it).
    pub fn view(&self, v: &ModuleSet) -> Vec<(Name, bool)> {
        (0..self.names.len() as u32)
            .filter(|&m| v.contains(m))
            .map(|m| (self.names[m as usize], v.private(m) || !self.is_module[m as usize]))
            .collect()
    }
    /// The modules module `m`'s environment has, in the order Lean's import adds them and their entries
    /// (`importModulesCore`'s `header.modules`, `effective_imports`), `m` last.
    pub fn header_modules(&self, m: u32) -> std::sync::Arc<[u32]> {
        if let Some((last, order)) = &*self.headers.borrow() && *last == m {
            return order.clone();
        }
        let mut order: Vec<u32> = self.effective_imports(m).iter().map(|e| e.module).collect();
        order.push(m);
        let order: std::sync::Arc<[u32]> = order.into();
        *self.headers.borrow_mut() = Some((m, order.clone()));
        order
    }
    /// The modules of `v` in module `m`'s `header_modules` order, each with whether `v` sees its private part.
    pub fn import_order(&self, m: u32, v: &ModuleSet) -> Vec<(Name, bool)> {
        self.header_modules(m).iter().filter(|&&x| v.contains(x)).map(|&x| (self.names[x as usize], v.private(x) || !self.is_module[x as usize])).collect()
    }
    /// The position of each module in module `m`'s `header_modules` order, `u32::MAX` for a module `m`'s import does
    /// not load.
    pub fn import_rank(&self, m: u32) -> Vec<u32> {
        let mut rank = vec![u32::MAX; self.imports.len()];
        for (k, &x) in self.header_modules(m).iter().enumerate() {
            rank[x as usize] = k as u32;
        }
        rank
    }
    /// Whether a declaration seeing `v` sees an entry module `m` added; `private_only` says whether Lean exports the
    /// entry only at the private level, which takes `m`'s private part.
    #[inline]
    pub fn sees_entry(&self, v: &ModuleSet, m: u32, private_only: impl FnOnce() -> bool) -> bool {
        let access = v.access(m);
        access != 0 && (access & 2 != 0 || !self.is_module[m as usize] || !private_only())
    }
    /// Whether the constant has its original form in the current public environment. An independently
    /// realizing owner can expose it; private imports and `import all` do not re-export their declarations.
    pub fn exposed(&self, i: usize, view: Option<&ModuleSet>) -> bool {
        self.public_form(i, view) == Exported::AsIs
    }
    /// Whether the constant exists in the current public environment, including an axiom view.
    pub fn contains_public(&self, i: usize, view: Option<&ModuleSet>) -> bool {
        self.public_form(i, view) != Exported::Absent
    }

    #[inline(always)]
    fn has_adopted(&self, i: usize) -> bool {
        self.adopted_bits.get(i >> 6).is_some_and(|&w| (w & (1u64 << (i & 63))) != 0)
    }

    pub(crate) fn public_form(&self, i: usize, view: Option<&ModuleSet>) -> Exported {
        let public = |m: u32, f: Exported| {
            if m == crate::info::ALWAYS || view.is_some_and(|v| !has(&v.exported, m)) {
                Exported::Absent
            } else if self.is_module[m as usize] {
                f
            } else {
                Exported::AsIs
            }
        };
        let mut form = public(self.of_const[i], self.form[i]);
        if form != Exported::AsIs && self.has_adopted(i) {
            for &(m, exported) in self.adopted.get(&(i as u32)).into_iter().flatten() {
                match public(m, exported) {
                    Exported::AsIs => return Exported::AsIs,
                    Exported::Axiom => form = Exported::Axiom,
                    Exported::Absent => {}
                }
            }
        }
        form
    }
    /// The module of the `i`-th constant.
    #[inline]
    pub fn of_const(&self, i: usize) -> u32 {
        self.of_const[i]
    }
    /// The owner and adopters whose loaded module data contains constant `i`. A private
    /// realization contributes to `const2ModIdx` only when the import loads its private part.
    pub fn holders<'a>(&'a self, v: Option<&'a ModuleSet>, i: usize) -> impl Iterator<Item = u32> + 'a {
        let adopted = self.has_adopted(i).then(|| &self.adopted[&(i as u32)]);
        std::iter::once((self.of_const[i], self.form[i]))
            .chain(adopted.into_iter().flatten().copied())
            .filter_map(move |(m, form)| {
                let present = v.is_none_or(|v| v.contains(m)
                    && (form != Exported::Absent || v.private(m) || !self.is_module(m)));
                present.then_some(m)
            })
    }
    /// How module `m` exports constant `i`, including a constant it adopts from another module.
    pub fn exported_form(&self, m: u32, i: usize) -> Option<Exported> {
        let form = if self.of_const.get(i) == Some(&m) {
            self.form[i]
        } else {
            self.adopted.get(&(i as u32))?.iter().find(|(a, _)| *a == m)?.1
        };
        Some(if self.is_module[m as usize] { form } else { Exported::AsIs })
    }
    /// How module `m`'s `.olean` part of level `private` holds its `i`-th constant: itself at the private level
    /// (`Some(false)`); at an exported one, as the module exports it (`Some(true)` its axiom form, `None` nothing for a
    /// private declaration).
    pub fn part_form(&self, m: u32, i: usize, private: bool) -> Option<bool> {
        if private || !self.is_module[m as usize] { return Some(false); }
        match self.exported_form(m, i)? {
            Exported::AsIs => Some(false),
            Exported::Axiom => Some(true),
            Exported::Absent => None,
        }
    }
    /// Whether the `i`-th constant is already exported as `Exported::AsIs` (or by a non-`module` file) by any module
    /// in `loaded`. Used when validating duplicate theorem realizations behind private imports so an already-public
    /// realization can be adopted without leaking a module-private theorem body.
    pub fn exported_as_is_in(&self, loaded: &ModuleSet, i: usize) -> bool {
        let owner = self.of_const[i];
        if loaded.contains(owner) && (self.form[i] == Exported::AsIs || !self.is_module[owner as usize]) {
            return true;
        }
        if !self.has_adopted(i) {
            return false;
        }
        self.adopted.get(&(i as u32)).is_some_and(|adopters| {
            adopters
                .iter()
                .any(|&(m, form)| loaded.contains(m) && (form == Exported::AsIs || !self.is_module[m as usize]))
        })
    }

    /// The `i`-th constant `c` as a declaration seeing `v` sees it: itself, its axiom form, or nothing.
    #[inline]
    pub fn as_seen<'a>(&'a self, v: &ModuleSet, i: usize, c: &'a Const) -> Option<&'a Const> {
        let m = self.of_const[i];
        let seen = self.seen_through(v, m, || self.form[i], i, c);
        if !self.has_adopted(i) || seen.is_some_and(|k| !matches!(k.kind, Kind::Axiom)) {
            return seen;
        }
        self.seen_with_adopters(v, i, c, seen)
    }

    /// The form [`Modules::as_seen`] gives the `i`-th constant for a declaration seeing `v`, without the constant:
    /// `Some(false)` itself, `Some(true)` its axiom form, `None` not at all; `is_axiom` says whether the constant is an
    /// axiom, which `as_seen` reads to decide whether a form it found ends its search.
    pub fn seen_as(&self, v: &ModuleSet, i: usize, is_axiom: impl Fn() -> bool) -> Option<bool> {
        let through = |m: u32, form: Exported| match v.access(m) {
            0 => None,
            3 => Some(false),
            _ => match form {
                Exported::AsIs => Some(false),
                _ if !self.is_module[m as usize] => Some(false),
                Exported::Axiom => Some(true),
                Exported::Absent => None,
            },
        };
        let mut seen = through(self.of_const[i], self.form[i]);
        if !self.has_adopted(i) {
            return seen;
        }
        let Some(adopters) = self.adopted.get(&(i as u32)) else {
            return seen;
        };
        if seen == Some(false) && !is_axiom() {
            return seen;
        }
        for &(a, f) in adopters {
            if let Some(axiom) = through(a, f) {
                if !axiom && !is_axiom() {
                    return Some(false);
                }
                seen = Some(axiom);
            }
        }
        seen
    }
    /// The axiom form of the `i`-th constant, `c`, as [`Modules::as_seen`] gives it.
    pub(crate) fn axiom_form<'a>(&'a self, i: usize, c: &'a Const) -> Option<&'a Const> {
        self.axioms.get(&(i as u32), c)
    }
    fn seen_with_adopters<'a>(&'a self, v: &ModuleSet, i: usize, c: &'a Const, mut seen: Option<&'a Const>) -> Option<&'a Const> {
        for &(a, f) in self.adopted.get(&(i as u32)).into_iter().flatten() {
            if let Some(k) = self.seen_through(v, a, || f, i, c) {
                // An independent realization can make a declaration visible when its first owner hides it, or
                // retain its theorem form where another import has an axiom view (Lean's `subsumesInfo`).
                if !matches!(k.kind, Kind::Axiom) {
                    return Some(k);
                }
                seen = Some(k);
            }
        }
        seen
    }
    /// The `i`-th constant `c` as a declaration seeing `v` sees it through module `m`, which exports it as `form`.
    fn seen_through<'a>(&'a self, v: &ModuleSet, m: u32, form: impl FnOnce() -> Exported, i: usize, c: &'a Const) -> Option<&'a Const> {
        match v.access(m) {
            0 => return None,
            3 => return Some(c),
            _ => {}
        }
        match form() {
            Exported::AsIs => Some(c),
            _ if !self.is_module[m as usize] => Some(c),
            Exported::Axiom => Some(self.axioms.get(&(i as u32), c).expect("an axiom export's constant")),
            Exported::Absent => None,
        }
    }
    /// Number of cached import closures (diagnostic).
    pub fn closures_len(&self) -> usize { self.closures.borrow().len() }
    /// Drop cached import closures (for example after startup planning).
    pub fn clear_closures(&self) { self.closures.borrow_mut().clear(); }
    /// Isolate deferred axiom-view materialization and closure cache in a forked lane to avoid CoW.
    pub fn layer_for_lane(&mut self) {
        self.axioms.layer_for_lane();
        std::mem::forget(std::mem::take(&mut self.closures));
        std::mem::forget(std::mem::take(&mut self.headers));
    }
    /// The declaration view of a file, including the declarations added by the file itself.
    pub fn visible(&self, m: u32) -> ModuleSet {
        let access = if self.is_module(m) { ImportAccess::All } else { ImportAccess::Legacy };
        self.import_closure(m, access, true)
    }
    /// Like [`Modules::visible`], without retaining the result in `self.closures` (used during startup planning).
    pub fn visible_uncached(&self, m: u32) -> ModuleSet {
        let access = if self.is_module(m) { ImportAccess::All } else { ImportAccess::Legacy };
        if let Some(s) = self.closures.borrow().get(&(m, access, true)) { return s.clone(); }
        self.compute_closure(m, access, true)
    }
    /// The modules `m`'s environment has: its whole import closure, which Lean's import loads whatever each import's
    /// visibility, as the kernel's view of `m` does.
    pub fn loaded(&self, m: u32) -> ModuleSet {
        self.import_closure(m, ImportAccess::Legacy, false)
    }
    fn import_closure(&self, m: u32, level: ImportAccess, exported: bool) -> ModuleSet {
        const MAX_CLOSURES: usize = 256;
        let key = (m, level, exported);
        if let Some(s) = self.closures.borrow().get(&key) { return s.clone(); }
        let s = self.compute_closure(m, level, exported);
        let mut cache = self.closures.borrow_mut();
        if cache.len() >= MAX_CLOSURES { cache.clear(); }
        cache.insert(key, s.clone());
        s
    }
    fn compute_closure(&self, m: u32, level: ImportAccess, exported: bool) -> ModuleSet {
        #[inline]
        fn state_bit(lvl: ImportAccess, exp: bool) -> u8 {
            match (lvl, exp) {
                (ImportAccess::Exported, false) => 1 << 0,
                (ImportAccess::Exported, true) => 1 << 1,
                (ImportAccess::All, false) => 1 << 2,
                (ImportAccess::All, true) => 1 << 3,
                (ImportAccess::Legacy, false) => 1 << 4,
                (ImportAccess::Legacy, true) => 1 << 5,
            }
        }
        let n = self.imports.len();
        let mut seen = vec![0u8; n];
        let mut touched = Vec::new();
        let mut stack = Vec::new();
        let bit = state_bit(level, exported);
        seen[m as usize] = bit;
        touched.push(m);
        stack.push((m, level, exported));
        while let Some((u, lvl, exp)) = stack.pop() {
            for i in &self.imports[u as usize] {
                let Some(child_lvl) = lvl.through(i) else { continue };
                let child_exp = exp && lvl != ImportAccess::Legacy && i.public;
                let b = state_bit(child_lvl, child_exp);
                let slot = &mut seen[i.module as usize];
                if *slot & b != 0 { continue; }
                if *slot == 0 { touched.push(i.module); }
                *slot |= b;
                stack.push((i.module, child_lvl, child_exp));
            }
        }
        let max_u = touched.iter().copied().max().unwrap_or(m) as usize;
        let mut access = vec![0u64; max_u / 32 + 1];
        let mut public = Vec::new();
        if exported {
            let max_pub = touched.iter().copied()
                .filter(|&u| seen[u as usize] & ((1 << 1) | (1 << 3) | (1 << 5)) != 0)
                .max().unwrap_or(m) as usize;
            public.resize(max_pub / 64 + 1, 0);
        }
        for u in touched {
            let mask = seen[u as usize];
            let val: u64 = if mask & ((1 << 2) | (1 << 3) | (1 << 4) | (1 << 5)) != 0 { 3 } else { 1 };
            access[u as usize / 32] |= val << (2 * (u % 32));
            if exported && mask & ((1 << 1) | (1 << 3) | (1 << 5)) != 0 {
                set(&mut public, u);
            }
        }
        ModuleSet { access: access.into(), exported: public.into(), id: next_module_id() }
    }
}


/// Exact per-module visibility projections over a dependency prefix `0..limit`, computed once in one topological pass.
pub struct DepVisibility {
    limit: usize,
    words: usize,
    is_module: Vec<bool>,
    all_vis: Vec<u64>,
    all_priv: Vec<u64>,
    legacy_vis: Vec<u64>,
}

impl DepVisibility {
    /// `(visible_bits, private_bits)` slices over `0..limit` for module `m`, matching `Modules::visible(m)`.
    #[inline]
    pub fn slices(&self, m: u32) -> (&[u64], &[u64]) {
        let base = m as usize * self.words;
        let end = base + self.words;
        if self.is_module[m as usize] {
            (&self.all_vis[base..end], &self.all_priv[base..end])
        } else {
            (&self.legacy_vis[base..end], &self.legacy_vis[base..end])
        }
    }

    #[inline]
    pub fn contains(&self, m: u32, x: u32) -> bool {
        let idx = x as usize;
        if idx >= self.limit { return false; }
        let (vis, _) = self.slices(m);
        (vis[idx >> 6] & (1u64 << (idx & 63))) != 0
    }

    #[inline]
    pub fn private(&self, m: u32, x: u32) -> bool {
        let idx = x as usize;
        if idx >= self.limit { return false; }
        let (_, priv_bits) = self.slices(m);
        (priv_bits[idx >> 6] & (1u64 << (idx & 63))) != 0
    }
}

/// Memoized dependency-prefix order for legacy (`!is_module`) modules, matching `effective_imports` up to the first
/// non-image module.
pub struct LegacyPrefixCache {
    limit: usize,
    /// Full post-order DFS for dependency modules `< limit` whose entire closure is inside `is_image`.
    /// `None` if not yet computed; `Some((order, stopped))` where `stopped == true` means a non-image node was hit.
    entries: Vec<Option<(Vec<u32>, bool)>>,
}

impl LegacyPrefixCache {
    pub fn new(num_modules: usize, limit: usize) -> Self {
        Self { limit, entries: vec![None; num_modules] }
    }

    fn compute_or_get(&mut self, modules: &Modules, u: u32, is_image: &dyn Fn(u32) -> bool) -> &(Vec<u32>, bool) {
        if self.entries[u as usize].is_none() {
            let mut order = Vec::new();
            let mut seen = vec![0u64; self.limit.div_ceil(64)];
            let mut stopped = false;
            for &i in &modules.imports[u as usize] {
                let c = i.module;
                if (c as usize) < self.limit && (seen[c as usize >> 6] & (1u64 << (c & 63))) != 0 {
                    continue;
                }
                let (child_order, child_stopped) = {
                    let entry = self.compute_or_get(modules, c, is_image);
                    (entry.0.clone(), entry.1)
                };
                for x in child_order {
                    let xi = x as usize;
                    let mask = 1u64 << (xi & 63);
                    if seen[xi >> 6] & mask == 0 {
                        seen[xi >> 6] |= mask;
                        order.push(x);
                    }
                }
                if child_stopped {
                    stopped = true;
                    break;
                }
            }
            if !stopped {
                if (u as usize) < self.limit && is_image(u) {
                    let ui = u as usize;
                    let mask = 1u64 << (ui & 63);
                    if seen[ui >> 6] & mask == 0 {
                        order.push(u);
                    }
                } else {
                    stopped = true;
                }
            }
            self.entries[u as usize] = Some((order, stopped));
        }
        self.entries[u as usize].as_ref().expect("computed entry")
    }
}

impl Modules {
    /// Exact visibility projections over dependency modules `0..limit` for every module in `self`,
    /// computed in one topological pass (`O(E * ceil(limit / 64))`).
    pub fn len(&self) -> usize { self.imports.len() }

    pub fn dep_visibility(&self, limit: usize) -> DepVisibility {
        let n = self.imports.len();
        let limit = limit.min(n);
        let words = limit.div_ceil(64);
        let total = n * words;
        let mut exp_vis = vec![0u64; total];
        let mut all_vis = vec![0u64; total];
        let mut all_priv = vec![0u64; total];
        let mut legacy_vis = vec![0u64; total];
        // Post-order topological sort (iterative to avoid deep recursion on large graphs).
        let mut order = Vec::with_capacity(n);
        let mut state = vec![0u8; n];
        let mut stack = Vec::new();
        for start in 0..n {
            if state[start] != 0 { continue; }
            state[start] = 1;
            stack.push((start, 0usize));
            while let Some((u, idx)) = stack.last_mut() {
                let u = *u;
                if *idx < self.imports[u].len() {
                    let c = self.imports[u][*idx].module as usize;
                    *idx += 1;
                    if state[c] == 0 {
                        state[c] = 1;
                        stack.push((c, 0));
                    }
                } else {
                    state[u] = 2;
                    order.push(u);
                    stack.pop();
                }
            }
        }
        for u in order {
            let ub = u * words;
            if u < limit {
                let w = u >> 6;
                let bit = 1u64 << (u & 63);
                exp_vis[ub + w] |= bit;
                all_vis[ub + w] |= bit;
                all_priv[ub + w] |= bit;
                legacy_vis[ub + w] |= bit;
            }
            for imp in &self.imports[u] {
                let cb = imp.module as usize * words;
                if cb == ub { continue; }
                // Legacy traverses every edge.
                for k in 0..words {
                    legacy_vis[ub + k] |= legacy_vis[cb + k];
                }
                if imp.public {
                    for k in 0..words {
                        exp_vis[ub + k] |= exp_vis[cb + k];
                    }
                }
                if imp.all {
                    for k in 0..words {
                        all_vis[ub + k] |= all_vis[cb + k];
                        all_priv[ub + k] |= all_priv[cb + k];
                    }
                } else {
                    for k in 0..words {
                        all_vis[ub + k] |= exp_vis[cb + k];
                    }
                }
            }
        }
        DepVisibility {
            limit,
            words,
            is_module: self.is_module.iter().copied().collect(),
            all_vis,
            all_priv,
            legacy_vis,
        }
    }

    /// The leading prefix of `import_order(m, &visible(m))` (excluding `m` itself) consisting of modules `< limit`
    /// satisfying `is_image(x)`, returning `(x, private)` pairs. Exact match to `import_order` + `map_while`.
    pub fn dep_import_prefix(
        &self,
        m: u32,
        vis: &DepVisibility,
        limit: usize,
        is_image: &dyn Fn(u32) -> bool,
        cache: &mut LegacyPrefixCache,
    ) -> Vec<(u32, bool)> {
        if !self.is_module[m as usize] {
            let mut out = Vec::new();
            let mut seen = vec![0u64; limit.div_ceil(64)];
            for &i in &self.imports[m as usize] {
                let c = i.module;
                if (c as usize) < limit && (seen[c as usize >> 6] & (1u64 << (c & 63))) != 0 {
                    continue;
                }
                let (child_order, child_stopped) = {
                    let entry = cache.compute_or_get(self, c, is_image);
                    (entry.0.clone(), entry.1)
                };
                for x in child_order {
                    let xi = x as usize;
                    let mask = 1u64 << (xi & 63);
                    if seen[xi >> 6] & mask == 0 {
                        seen[xi >> 6] |= mask;
                        out.push((x, true));
                    }
                }
                if child_stopped {
                    break;
                }
            }
            out
        } else {
            self.effective_imports(m)
                .into_iter()
                .filter(|e| e.has_data && e.module != m)
                .map_while(|e| {
                    if (e.module as usize) < limit && is_image(e.module) {
                        Some((e.module, vis.private(m, e.module) || !self.is_module[e.module as usize]))
                    } else {
                        None
                    }
                })
                .collect()
        }
    }
}
