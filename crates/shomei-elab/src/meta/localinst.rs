//! The imported instance index and the current module's activations and local attribute operations.
use super::discr::{InstTrie, Key};
use super::{MKind, Meta, Transparency as T, R};
use crate::expr::E;
use crate::info::{Info, InstanceScope, InstanceScopeAction, InstanceScopeEvent, InstanceViewChange};
use crate::name::Name;
use rustc_hash::FxHashMap;
use std::sync::Arc;

type ScopedRegistrations = im::HashMap<Name, im::Vector<u32>, rustc_hash::FxBuildHasher>;
type InstanceOrder = (bool, u32, u32);

/// Memoized result of applying a prefix of `Open` events (before any module registrations or local/erase/view events)
/// over the module's imported instance trie, avoiding re-inserting thousands of scoped instances on rebuilds.
#[derive(Clone)]
struct OpenPrefixCache {
    opens: Vec<Name>,
    imported_records: usize,
    imports_nodes: usize,
    scoped: ScopedRegistrations,
    trie: InstTrie,
    order: im::HashMap<u32, InstanceOrder, rustc_hash::FxBuildHasher>,
    next: u32,
    active_ns: Vec<Name>,
}

#[derive(Clone, Default)]
pub struct LocalInsts {
    /// The number of the environment's instances. The local scope owns the suffix.
    pub(super) base: usize,
    /// The number of instances in the local suffix.
    pub(super) local_count: usize,
    pub(super) scope: InstanceScope,
    imports: InstTrie,
    scoped_imports: ScopedRegistrations,
    imported_records: usize,
    order: im::HashMap<u32, InstanceOrder, rustc_hash::FxBuildHasher>,
    next: u32,
    /// The current view's registrations made since importing.
    records: im::Vector<u32>,
    /// The keys and class of a constant as an instance, `None` when its type is not a class.
    keys: FxHashMap<Name, Option<(Vec<Key>, Name)>>,
    /// Cached result of the leading `Open`-only prefix of `scope`, shared across snapshots of the same module view.
    open_prefix: Arc<std::cell::RefCell<Option<OpenPrefixCache>>>,
}

impl Meta {
    pub(super) fn prepare_local_instances(&mut self, registered: usize) {
        self.local.base = registered;
    }

    pub(crate) fn initialize_instance_view(&mut self) {
        // The name and namespace indexes in XCache survive a view change. The mapped
        // prefix is immutable, whereas registrations in the tail may have been undone.
        let base = self.local.base.min(self.info.instances.base_len());
        self.local = LocalInsts { base, ..LocalInsts::imported(&self.info) };
        self.inst_trie = self.info.inst_trie.clone();
        self.active_ns.clear();
        self.local_insts.clear();
        self.erased_insts.clear();
        self.prepare_instance_indexes();
        self.invalidate_instance_scope();
    }

    pub(crate) fn set_instance_scope(&mut self, scope: &InstanceScope) {
        if self.local.scope == *scope {
            return;
        }
        self.promote_simp_only();
        // A scope that differs only in opening namespaces without scoped instances (a declaration's own namespace)
        // has the same instance index: the namespaces change, and the caches across declarations stay.
        let same_index = self.instance_index_events(scope) == self.instance_index_events(&self.local.scope);
        let prev_scope = std::mem::replace(&mut self.local.scope, scope.clone());
        if same_index {
            self.active_ns = scope_namespaces(scope);
            self.environment_generation += 1;
            self.synth.clear_scope_caches();
            return;
        }
        // Lean's activation of a namespace's scoped instances, and its end with the scope, change the instance extension
        // and so drop the persistent instance cache; a local instance or an erasure (`classical`) does not.
        let kept = |e: &&InstanceScopeEvent| matches!(e.action, InstanceScopeAction::View(_) | InstanceScopeAction::Open(_));
        let keep_xcache = scope.iter().filter(kept).eq(prev_scope.iter().filter(kept));
        self.rebuild_instance_view_inner(keep_xcache);
        self.synth.change_view(&**scope);
    }

    /// The events of `scope` the instance index depends on, with their positions: all but the opening of a
    /// namespace without scoped instances.
    fn instance_index_events<'a>(&self, scope: &'a InstanceScope) -> Vec<&'a InstanceScopeEvent> {
        scope.iter().filter(|event| match &event.action {
            InstanceScopeAction::Open(namespace) => self.local.scoped_imports.contains_key(namespace) || self.xcache.has_scoped(namespace),
            _ => true,
        }).collect()
    }

    pub(crate) fn enter_instance_view_change(&mut self, change: Arc<InstanceViewChange>) {
        self.promote_simp_only();
        let mut scope = self.local.scope.clone();
        Arc::make_mut(&mut scope).push(InstanceScopeEvent {
            after: self.info.instance_record_count(),
            action: InstanceScopeAction::View(change.clone()),
        });
        self.local.scope = scope;
        if self.local.local_count == 0 {
            self.local.base = self.info.instances.len();
        }
        self.apply_instance_view_change(&change);
        self.invalidate_instance_scope();
        self.synth.change_view(&**self.local.scope);
    }

    #[cfg(test)]
    pub(crate) fn set_scope(&mut self, active: &[Name], local: &[(Name, u32)], erased: &[Name]) {
        let after = self.info.instance_record_count();
        let effects = active.iter().copied().map(InstanceScopeAction::Open)
            .chain(local.iter().map(|&(name, prio)| InstanceScopeAction::Local(name, prio.into())))
            .chain(erased.iter().copied().map(InstanceScopeAction::Erase));
        let scope = Arc::new(effects.map(|action| InstanceScopeEvent { after, action }).collect());
        self.set_instance_scope(&scope);
    }

    pub(super) fn clear_local_instance_suffix(&mut self) {
        if self.local.local_count != 0 {
            self.info.instances.truncate(self.local.base);
            self.truncate_instance_lparams(self.local.base);
            self.local.local_count = 0;
        }
    }

    /// The instance view after registering the instance record `r`.
    pub(super) fn registered_view(&mut self, r: &crate::record::Record) {
        if let crate::record::Record::Instance { name, class, priority, synth_order, scope, keys } = r {
            self.synth.change_view((name, class, priority, synth_order, scope, keys));
        }
    }

    fn invalidate_instance_scope_inner(&mut self, clear_xcache: bool) {
        self.environment_generation += 1;
        self.entries_changed();
        self.synth.clear_scope_caches();
        if clear_xcache {
            self.xcache.clear_answers();
        }
        self.xcands.clear();
    }

    fn invalidate_instance_scope(&mut self) {
        self.invalidate_instance_scope_inner(true);
    }

    pub(super) fn index_instance_registration(&mut self, index: u32) {
        self.info.register_instance_in_view(index);
        self.local.records.push_back(index);
    }

    pub(super) fn extend_instance_view(&mut self, first: usize, rebuild: bool) {
        self.prepare_instance_indexes();
        if rebuild {
            self.rebuild_instance_view();
        } else {
            self.invalidate_instance_scope();
            for index in first..self.info.instances.len() {
                if self.info.instances.at(index).scope.is_none_or(|ns| self.active_ns.contains(&ns)) {
                    self.activate_instance(index as u32);
                }
            }
        }
    }

    pub(super) fn rebuild_instance_view(&mut self) {
        self.rebuild_instance_view_inner(false);
    }

    fn rebuild_instance_view_inner(&mut self, keep_xcache: bool) {
        self.invalidate_instance_scope_inner(!keep_xcache);
        self.clear_local_instance_suffix();
        self.local_insts.clear();
        self.erased_insts.clear();
        let mut scoped = self.local.scoped_imports.clone();
        let scope = self.local.scope.clone();
        let records = self.local.records.clone();
        let mut pending = records.into_iter().peekable();
        let first_pending = pending.peek().map(|&idx| idx as usize);
        let mut prefix_len = 0;
        while prefix_len < scope.len() {
            let e = &scope[prefix_len];
            if !matches!(e.action, InstanceScopeAction::Open(_)) { break; }
            if first_pending.is_some_and(|idx| idx < e.after) { break; }
            prefix_len += 1;
        }
        let imports_nodes = self.local.imports.node_count();
        let mut start = 0;
        if prefix_len > 0 {
            let hit = self.local.open_prefix.borrow().as_ref().and_then(|c| {
                let same = c.imported_records == self.local.imported_records
                    && c.imports_nodes == imports_nodes
                    && c.scoped.ptr_eq(&self.local.scoped_imports)
                    && c.opens.len() == prefix_len
                    && c.opens.iter().zip(&scope[..prefix_len]).all(|(&ns, e)| {
                        matches!(e.action, InstanceScopeAction::Open(n) if n == ns)
                    });
                same.then(|| (c.trie.clone(), c.order.clone(), c.next, c.active_ns.clone()))
            });
            if let Some((trie, order, next, active_ns)) = hit {
                self.inst_trie = trie;
                self.local.order = order;
                self.local.next = next;
                self.active_ns = active_ns;
                start = prefix_len;
            }
        }
        if start == 0 {
            self.inst_trie = self.local.imports.clone();
            self.local.order.clear();
            self.local.next = 0;
            self.active_ns.clear();
            if prefix_len > 0 {
                let mut opens = Vec::with_capacity(prefix_len);
                for event in &scope[..prefix_len] {
                    if let InstanceScopeAction::Open(namespace) = event.action {
                        opens.push(namespace);
                        if !self.active_ns.contains(&namespace) {
                            self.active_ns.push(namespace);
                            if let Some(entries) = scoped.get(&namespace) {
                                let mut entries: Vec<u32> = entries.iter().copied().collect();
                                entries.sort_by_key(|&index| {
                                    if index as usize >= self.local.imported_records { (true, 0, index) }
                                    else { import_order(&self.info, &self.import_rank, index) }
                                });
                                for index in entries {
                                    self.activate_instance(index);
                                }
                            }
                        }
                    }
                }
                *self.local.open_prefix.borrow_mut() = Some(OpenPrefixCache {
                    opens,
                    imported_records: self.local.imported_records,
                    imports_nodes,
                    scoped: self.local.scoped_imports.clone(),
                    trie: self.inst_trie.clone(),
                    order: self.local.order.clone(),
                    next: self.local.next,
                    active_ns: self.active_ns.clone(),
                });
                start = prefix_len;
            }
        }
        for event in &scope[start..] {
            while let Some(&index) = pending.peek() {
                if index as usize >= event.after { break; }
                self.apply_instance_registration(index, &mut scoped);
                pending.next();
            }
            match &event.action {
                InstanceScopeAction::Open(namespace) if !self.active_ns.contains(namespace) => {
                    self.active_ns.push(*namespace);
                    if let Some(entries) = scoped.get(namespace) {
                        let mut entries: Vec<u32> = entries.iter().copied().collect();
                        entries.sort_by_key(|&index| {
                            if index as usize >= self.local.imported_records { (true, 0, index) }
                            else { import_order(&self.info, &self.import_rank, index) }
                        });
                        for index in entries {
                            self.activate_instance(index);
                        }
                    }
                }
                InstanceScopeAction::Open(_) => {}
                InstanceScopeAction::Local(name, priority) => {
                    self.invalidate_instance_scope_inner(!keep_xcache);
                    self.local_insts.push((*name, priority.clone()));
                    self.push_local_instance_entry(*name, priority.clone());
                }
                InstanceScopeAction::Erase(name) => {
                    self.erased_insts.push(*name);
                }
                InstanceScopeAction::View(change) => self.apply_instance_view_change(change),
            }
        }
        for index in pending {
            self.apply_instance_registration(index, &mut scoped);
        }
        self.invalidate_instance_scope_inner(!keep_xcache);
    }

    fn apply_instance_view_change(&mut self, change: &InstanceViewChange) {
        self.active_ns.retain(|name| !change.closed.contains(name));
        for &namespace in &change.opened {
            if !self.active_ns.contains(&namespace) {
                self.active_ns.push(namespace);
            }
        }
        self.erased_insts.retain(|name| !change.restored.contains(name));
        for &name in &change.erased {
            if !self.erased_insts.contains(&name) {
                self.erased_insts.push(name);
            }
        }
        for leaf in &change.leaves {
            let keys: Vec<_> = leaf.keys.iter().map(|key| {
                super::discr::parse_key(&mut self.st.names, &mut self.info.big_lits, key)
            }).collect();
            let class = match keys.first() { Some(Key::Const(class, _)) => *class, _ => Name::ANON };
            let values = leaf.values.iter().map(|(name, prio, order)| {
                let index = self.allocate_instance(*name, class, prio.clone(), order.clone());
                let order = self.next_instance_order();
                self.local.order.insert(index, order);
                index
            }).collect();
            self.inst_trie.replace_leaf(&keys, values);
        }
    }

    fn apply_instance_registration(&mut self, index: u32, scoped: &mut ScopedRegistrations) {
        if let Some(namespace) = self.info.instances.at(index as usize).scope {
            scoped.entry(namespace).or_default().push_back(index);
            if !self.active_ns.contains(&namespace) { return; }
        }
        self.activate_instance(index);
    }

    fn activate_instance(&mut self, index: u32) {
        let keys = self.info.inst_keys(index as usize).to_vec();
        self.insert_active_instance(index, &keys);
    }

    fn insert_active_instance(&mut self, index: u32, keys: &[Key]) {
        let name = self.info.instances.at(index as usize).name;
        let order = &self.local.order;
        let info = &self.info;
        let rank = &self.import_rank;
        let first = self.inst_trie.edit_leaf(keys, |values| {
            let mut first = None;
            values.retain(|&old| {
                if info.instances.at(old as usize).name != name || !info.instance_visible(old) {
                    return true;
                }
                let position = order.get(&old).copied().unwrap_or_else(|| import_order(info, rank, old));
                first = Some(first.map_or(position, |earlier: InstanceOrder| earlier.min(position)));
                false
            });
            values.push(index);
            first
        });
        let position = first.unwrap_or_else(|| self.next_instance_order());
        self.local.order.insert(index, position);
        self.erased_insts.retain(|old| *old != name);
    }

    fn next_instance_order(&mut self) -> InstanceOrder {
        let sequence = self.local.next;
        self.local.next += 1;
        (true, 0, sequence)
    }

    pub(super) fn instance_order(&self, index: u32) -> InstanceOrder {
        self.local.order.get(&index).copied().unwrap_or_else(|| import_order(&self.info, &self.import_rank, index))
    }

    fn push_local_instance_entry(&mut self, name: Name, prio: crate::record::InstancePriority) {
        let Some((keys, class)) = self.local_instance_keys(name) else { return };
        if self.env.index_of(name).is_none() { return; }
        let order = self.new_depth(|m| m.scoped(|m| m.compute_synth_order(name, false, false)));
        let Ok(super::synth_order::SynthOrder::Ready { order, .. }) = order else { return };
        let index = self.allocate_instance(name, class, prio, order);
        self.insert_active_instance(index, &keys);
    }

    fn allocate_instance(&mut self, name: Name, class: Name, prio: crate::record::InstancePriority, order: Vec<u32>) -> u32 {
        let index = self.info.instances.len() as u32;
        self.info.instances.push(crate::info::InstEntry {
            name, class, prio, synth_order: Arc::new(order), scope: None, module: crate::info::ALWAYS,
        });
        self.push_instance_lparams(name);
        self.local.local_count += 1;
        self.note_instance_name(name);
        index
    }

    /// `mkInstanceKey`: the keys of `n`'s type with its binders as fresh metavariables, at reducible transparency.
    /// The metavariables are made and dropped here, with the epochs moved on, and no query is logged: the state the
    /// declaration sees is unchanged.
    fn local_instance_keys(&mut self, n: Name) -> Option<(Vec<Key>, Name)> {
        if let Some(k) = self.local.keys.get(&n) {
            return k.clone();
        }
        let ty = self.env.get(&self.st, n)?.ty;
        let (nm, nl, lctx) = (self.mvars.len(), self.lmvars.len(), self.lctx);
        let user_names = self.user_names.clone();
        let r = self.with_transparency(T::Reducible, |m| -> R<Option<(Vec<Key>, Name)>> {
            let mut t = ty;
            loop {
                if !matches!(m.st.get(t), E::Pi(..)) {
                    t = m.whnf(t)?;
                }
                let E::Pi(_, _, d, b) = m.st.get(t) else { break };
                let x = m.new_mvar_in(d, lctx, MKind::Natural, Name::ANON);
                t = m.st.instantiate1(b, x);
            }
            let class = crate::or_none!(m.is_class(t)?);
            Ok(Some((m.dt_path(t, false)?, class)))
        });
        // An instance whose keys fail is one Lean's `addInstance` refused when the attribute ran: it is in no scope.
        let r = r.ok().flatten();
        self.mvars.truncate(nm);
        self.user_names = user_names;
        self.massign.truncate(nm);
        self.lmvars.truncate(nl);
        if self.lassign.len() > nl {
            self.lassign.truncate(nl);
            self.assign_epoch += 1;
            self.last_lassign_change = self.assign_epoch;
        }
        self.undone.0.forget_from(nm as u32);
        self.undone.1.forget_from(nl as u32);
        self.bump_epoch();
        self.local.keys.insert(n, r.clone());
        r
    }
}


/// The namespaces open after `scope`'s events, as `Meta::rebuild_instance_view` opens them.
fn scope_namespaces(scope: &InstanceScope) -> Vec<Name> {
    let mut open: Vec<Name> = Vec::new();
    for event in scope.iter() {
        match &event.action {
            InstanceScopeAction::Open(namespace) if !open.contains(namespace) => open.push(*namespace),
            InstanceScopeAction::View(change) => {
                open.retain(|name| !change.closed.contains(name));
                for &namespace in &change.opened {
                    if !open.contains(&namespace) {
                        open.push(namespace);
                    }
                }
            }
            _ => {}
        }
    }
    open
}

fn import_order(info: &Info, ranks: &[u32], index: u32) -> InstanceOrder {
    let module = info.instances.at(index as usize).module;
    let rank = if module == crate::info::ALWAYS {
        0
    } else {
        ranks.get(module as usize).map_or(u32::MAX, |&rank| rank.saturating_add(1))
    };
    (false, rank, index)
}

impl LocalInsts {
    pub(super) fn imported(info: &Info) -> Self {
        Self {
            imports: info.inst_trie.clone(),
            scoped_imports: info.scoped_instances.clone(),
            imported_records: info.instance_record_count(),
            ..Self::default()
        }
    }

    pub(super) fn environment(&self) -> Self {
        Self {
            base: self.base, local_count: self.local_count, scope: self.scope.clone(),
            imports: self.imports.clone(), scoped_imports: self.scoped_imports.clone(),
            imported_records: self.imported_records, order: self.order.clone(), next: self.next,
            records: self.records.clone(), open_prefix: self.open_prefix.clone(), ..Self::default()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{env::{Const, Env, Kind, Store}, info::{ClassInfo, Info, ALWAYS}};

    fn test_class() -> (Meta, crate::expr::Expr, Name) {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
        let class = m.n("Class");
        let prop = m.st.prop();
        let ty = m.st.cnst(class, &[]);
        m.env.push(Const { name: class, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false });
        m.info.classes.insert(class, ClassInfo::default());
        (m, ty, class)
    }

    fn register(m: &mut Meta, class: Name, name: Name, prio: u32, scope: Option<Name>) {
        if m.env.index_of(name).is_none() {
            let ty = m.st.cnst(class, &[]);
            m.env.push(Const { name, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false });
        }
        let rebuild = m.local.local_count != 0;
        m.clear_local_instance_suffix();
        let index = m.info.instances.len();
        let record = crate::record::Record::Instance {
            name, class: Some(class), priority: prio.into(), scope, synth_order: vec![], keys: vec!["const:Class:0".into()],
        };
        assert!(m.info.add_record(&mut m.st.names, &record, ALWAYS));
        m.index_instance_registration(index as u32);
        m.extend_instance_view(index, rebuild);
        m.registered_view(&record);
    }

    fn chosen(m: &mut Meta, ty: crate::expr::Expr) -> Option<Name> {
        let term = m.synth_instance(ty).unwrap()?;
        m.st.const_name(term)
    }

    /// A declaration's own namespace, without scoped instances, leaves the instance index and the answers kept across
    /// declarations as they are; a namespace with scoped instances brings them into force.
    #[test]
    fn namespaces_without_scoped_instances_keep_the_index() {
        let (mut m, ty, class) = test_class();
        let plain = m.n("plain");
        let scoped = m.n("scoped");
        let scope_a = m.n("ScopeA");
        let elsewhere = m.n("Elsewhere");
        register(&mut m, class, plain, 1000, None);
        register(&mut m, class, scoped, 1100, Some(scope_a));
        m.initialize_instance_view();
        assert_eq!(chosen(&mut m, ty), Some(plain));
        let records = m.entries_version;
        m.set_scope(&[elsewhere], &[], &[]);
        assert_eq!(m.entries_version, records);
        assert_eq!(m.active_ns, vec![elsewhere]);
        assert_eq!(chosen(&mut m, ty), Some(plain));
        m.set_scope(&[elsewhere, scope_a], &[], &[]);
        assert_ne!(m.entries_version, records);
        assert_eq!(chosen(&mut m, ty), Some(scoped));
        m.set_scope(&[], &[], &[]);
        assert_eq!(chosen(&mut m, ty), Some(plain));
    }

    #[test]
    fn restored_instances_activate_when_entering_the_importing_module() {
        use crate::modules::{Exported, Modules};
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
        let provider = m.n("Provider");
        let consumer = m.n("Consumer");
        let mut modules = Modules::empty();
        let base = modules.add_module(provider, &[], true);
        modules.add_module(consumer, &[(base, true, false, false)], true);
        m.modules = Some(modules);
        m.enter_module_for_restore(provider, true);
        let class = m.n("Class");
        let prop = m.st.prop();
        m.add_const(Const { name: class, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false }, Exported::AsIs);
        m.info.classes.insert(class, ClassInfo::default());
        let ty = m.st.cnst(class, &[]);
        let plain = m.n("plain");
        let scoped = m.n("scoped");
        let ns = m.n("Scope");
        let before = m.inst_trie.node_count();
        for (name, priority, scope) in [(plain, 1000u32, None), (scoped, 1100, Some(ns))] {
            m.add_const(Const { name, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false }, Exported::AsIs);
            m.install_entry(&crate::record::Record::Instance {
                name, class: Some(class), priority: priority.into(), scope, synth_order: vec![], keys: vec!["const:Class:0".into()],
            });
        }
        assert_eq!(m.inst_trie.node_count(), before);
        assert!(m.info.inst_trie.node_count() > before);
        m.info.prepare_for_fork(&m.st.names);
        m.info.layer_for_lane();
        m.enter_module(consumer);
        assert_eq!(chosen(&mut m, ty), Some(plain));
        m.set_scope(&[ns], &[], &[]);
        assert_eq!(chosen(&mut m, ty), Some(scoped));
        m.set_scope(&[], &[], &[]);
        assert_eq!(chosen(&mut m, ty), Some(plain));
    }

    #[test]
    fn scoped_registrations_activate_in_scope_order() {
        let (mut m, ty, class) = test_class();
        let first = m.n("first");
        let second = m.n("second");
        let scope_a = m.n("ScopeA");
        let scope_b = m.n("ScopeB");
        let scope_c = m.n("ScopeC");
        register(&mut m, class, first, 1000, Some(scope_a));
        register(&mut m, class, second, 1000, Some(scope_b));
        register(&mut m, class, first, 1100, Some(scope_c));
        m.initialize_instance_view();

        m.set_scope(&[scope_c], &[], &[]);
        assert_eq!(chosen(&mut m, ty), Some(first));
        m.set_scope(&[scope_a, scope_b], &[], &[]);
        assert_eq!(chosen(&mut m, ty), Some(second));
        m.set_scope(&[scope_b, scope_a], &[], &[]);
        assert_eq!(chosen(&mut m, ty), Some(first));
        m.set_scope(&[scope_c, scope_b], &[(second, 1200)], &[]);
        let saved = m.save_entries();
        assert_eq!(chosen(&mut m, ty), Some(second));
        assert_eq!(m.get_instances(ty).unwrap().len(), 2);
        m.set_scope(&[scope_b, scope_c], &[], &[]);
        assert_eq!(chosen(&mut m, ty), Some(first));
        m.restore_entries(saved);
        assert_eq!(chosen(&mut m, ty), Some(second));
    }

    #[test]
    fn later_global_registration_follows_scope_activation_at_the_same_leaf() {
        let (mut m, ty, class) = test_class();
        let scoped = m.n("scoped");
        let global = m.n("global");
        let namespace = m.n("Scoped");
        register(&mut m, class, scoped, 1000, Some(namespace));
        m.initialize_instance_view();
        m.set_scope(&[namespace], &[], &[]);
        assert_eq!(chosen(&mut m, ty), Some(scoped));
        register(&mut m, class, global, 1000, None);
        assert_eq!(chosen(&mut m, ty), Some(global));

        let scope = m.local.scope.clone();
        m.set_scope(&[], &[], &[]);
        m.set_instance_scope(&scope);
        assert_eq!(chosen(&mut m, ty), Some(global));
    }

    #[test]
    fn callback_scope_replaces_and_restores_the_changed_leaf() {
        let (mut m, ty, class) = test_class();
        let first = m.n("first");
        let second = m.n("second");
        register(&mut m, class, first, 1000, None);
        register(&mut m, class, second, 1000, None);
        m.initialize_instance_view();
        assert_eq!(chosen(&mut m, ty), Some(second));
        let saved = m.save_entries();

        let leaf = crate::info::InstanceLeafChange {
            keys: vec!["const:Class:0".into()],
            values: vec![(second, 1000.into(), vec![]), (first, 1000.into(), vec![])],
        };
        m.enter_instance_view_change(Arc::new(InstanceViewChange {
            leaves: vec![leaf], opened: vec![], closed: vec![], erased: vec![], restored: vec![],
        }));
        assert_eq!(chosen(&mut m, ty), Some(first));
        m.restore_entries(saved);
        assert_eq!(chosen(&mut m, ty), Some(second));
    }

    #[test]
    fn an_instance_added_while_entered_is_gone_after_the_restore() {
        let (mut m, ty, class) = test_class();
        m.initialize_instance_view();
        assert_eq!(m.get_instances(ty).unwrap().len(), 0);
        let saved = m.save_entries();
        let entered = m.n("entered");
        register(&mut m, class, entered, 1000, None);
        assert_eq!(m.get_instances(ty).unwrap().len(), 1);
        m.restore_entries(saved);
        assert_eq!(m.get_instances(ty).unwrap().len(), 0);
        assert_eq!(m.info.instances.len(), 0);
    }

    #[test]
    fn restore_entries_unchanged_preserves_local_instance_lparams() {
        let (mut m, ty, class) = test_class();
        m.initialize_instance_view();
        let local = m.n("localInst");
        m.env.push(Const { name: local, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false });
        m.set_instance_scope(&Arc::new(vec![InstanceScopeEvent {
            after: m.info.instance_record_count(),
            action: InstanceScopeAction::Local(local, 1000.into()),
        }]));
        assert!(m.local.base < m.info.instances.len());
        let last = (m.info.instances.len() - 1) as u32;
        assert_eq!(m.instance_lparams(last), Some(0));
        let saved = m.save_entries();
        m.restore_entries(saved);
        assert_eq!(m.instance_lparams(last), Some(0));
    }

    #[test]
    fn local_instance_scope_keeps_xcache_and_distinguishes_order() {
        let (mut m, ty, class) = test_class();
        let scoped = m.n("scoped");
        let local = m.n("localInst");
        let ns = m.n("Scoped");
        register(&mut m, class, scoped, 1000, Some(ns));
        m.env.push(Const { name: local, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false });
        m.initialize_instance_view();
        let scoped_expr = m.st.cnst(scoped, &[]);
        let local_expr = m.st.cnst(local, &[]);

        // Seed xcache in empty scope, push and pop a Local instance (as `classical` does), and verify xcache survives.
        let k_empty = m.xkey(ty, &[], true).unwrap();
        m.xcache_put(k_empty, &Some(crate::meta::synth::Cached { expr: scoped_expr, num_mvars: 0, lparams: vec![] }));
        let before = m.local.scope.clone();
        let with_local = Arc::new(vec![InstanceScopeEvent {
            after: m.info.instance_record_count(),
            action: InstanceScopeAction::Local(local, 10.into()),
        }]);
        m.set_instance_scope(&with_local);
        let k_local = m.xkey(ty, &[], true).unwrap();
        assert!(m.xcache_get(&k_local).is_none());
        m.xcache_put(k_local, &Some(crate::meta::synth::Cached { expr: local_expr, num_mvars: 0, lparams: vec![] }));
        m.set_instance_scope(&before);
        let k_after = m.xkey(ty, &[], true).unwrap();
        assert_eq!(m.xcache_get(&k_after).flatten().unwrap().expr, scoped_expr);

        // `[Open(ns), Local(local, 1000)]` and `[Local(local, 1000), Open(ns)]` differ in priority tie-break order.
        let after = m.info.instance_record_count();
        let open_then_local = Arc::new(vec![
            InstanceScopeEvent { after, action: InstanceScopeAction::Open(ns) },
            InstanceScopeEvent { after, action: InstanceScopeAction::Local(local, 1000.into()) },
        ]);
        let local_then_open = Arc::new(vec![
            InstanceScopeEvent { after, action: InstanceScopeAction::Local(local, 1000.into()) },
            InstanceScopeEvent { after, action: InstanceScopeAction::Open(ns) },
        ]);
        m.set_instance_scope(&open_then_local);
        let k_ol = m.xkey(ty, &[], true).unwrap();
        m.xcache_put(k_ol, &Some(crate::meta::synth::Cached { expr: local_expr, num_mvars: 0, lparams: vec![] }));
        m.set_instance_scope(&local_then_open);
        let k_lo = m.xkey(ty, &[], true).unwrap();
        assert!(m.xcache_get(&k_lo).is_none());
    }
}

/// Pre-overlay state for a lightweight overlay that only touches simp/defeq, reducibility, and/or unification hints.
pub(crate) struct LightSaved {
    pub(crate) simp: Option<crate::info::SimpSaved>,
    pub(crate) red: Option<(crate::info::Reducibility, u64)>,
    pub(crate) hints: Option<Option<Arc<super::unification_hint::Overlay>>>,
    pub(crate) xcache: Option<super::xcache::XCache>,
}

/// State of an active top-level lightweight overlay: saved deltas until a non-overlay mutation promotes it to a
/// full pre-overlay snapshot.
pub(crate) enum SimpOnlyOverlay {
    Saved(LightSaved),
    Promoted(EntriesSnapshot, Option<Arc<super::unification_hint::Overlay>>, Option<super::xcache::XCache>),
}

/// The engine's environment entries `Meta::save_entries` saved: its records' effects on `Info` and the instance
/// index, with the local instances in force then.
#[derive(Clone)]
pub struct EntriesSnapshot {
    info: crate::info::Info,
    inst_trie: super::discr::InstTrie,
    local: LocalInsts,
    active: Vec<Name>,
    local_insts: Vec<(Name, crate::record::InstancePriority)>,
    erased: Vec<Name>,
    view: u64,
    generation: u64,
}

impl Meta {
    /// Promote an active top-level simp-only overlay to a full pre-overlay snapshot before any non-overlay mutation.
    #[inline]
    pub(crate) fn promote_simp_only(&mut self) {
        if matches!(self.simp_only_overlay, Some(SimpOnlyOverlay::Saved(_))) {
            self.promote_simp_only_slow();
        }
    }

    #[cold]
    #[inline(never)]
    fn promote_simp_only_slow(&mut self) {
        let Some(SimpOnlyOverlay::Saved(mut saved)) = self.simp_only_overlay.take() else { return };
        if let Some(simp) = &mut saved.simp {
            self.info.swap_simp_state(simp);
        }
        if let Some((red, view)) = &mut saved.red {
            std::mem::swap(&mut self.info.red, red);
            std::mem::swap(&mut self.synth.view, view);
        }
        if let Some(hints) = &mut saved.hints {
            std::mem::swap(&mut self.hint_overlay, hints);
        }
        let full = self.save_entries();
        let hints = self.hint_overlay.clone();
        if let Some(simp) = &mut saved.simp {
            self.info.swap_simp_state(simp);
        }
        if let Some((red, view)) = &mut saved.red {
            std::mem::swap(&mut self.info.red, red);
            std::mem::swap(&mut self.synth.view, view);
        }
        if let Some(hints) = &mut saved.hints {
            std::mem::swap(&mut self.hint_overlay, hints);
        }
        self.simp_only_overlay = Some(SimpOnlyOverlay::Promoted(full, hints, saved.xcache));
    }

    /// Save the environment's entries, before records that last only until `restore_entries`.
    pub fn save_entries(&mut self) -> EntriesSnapshot {
        EntriesSnapshot {
            info: self.info.clone(),
            inst_trie: self.inst_trie.clone(),
            local: self.local.environment(),
            active: self.active_ns.clone(),
            local_insts: self.local_insts.clone(),
            erased: self.erased_insts.clone(),
            view: self.synth.view,
            generation: self.environment_generation,
        }
    }

    /// Go back to the entries `save_entries` saved, its local instances in force again.
    pub fn restore_entries(&mut self, saved: EntriesSnapshot) {
        let xcache_unchanged = self.info.red.version() == saved.info.red.version()
            && self.info.instances.len() == saved.info.instances.len()
            && self.info.default_instance_record_count() == saved.info.default_instance_record_count()
            && self.info.unification_hints.version() == saved.info.unification_hints.version()
            && self.info.classes.len() == saved.info.classes.len()
            && self.local.scope.iter().filter(|e| matches!(e.action, InstanceScopeAction::View(_)))
                .eq(saved.local.scope.iter().filter(|e| matches!(e.action, InstanceScopeAction::View(_))));
        let inst_unchanged = xcache_unchanged
            && self.synth.view == saved.view
            && self.local.base == saved.local.base
            && self.local.local_count == saved.local.local_count
            && Arc::ptr_eq(&self.local.scope, &saved.local.scope)
            && self.active_ns == saved.active
            && self.local_insts == saved.local_insts
            && self.erased_insts == saved.erased;
        let gen_changed = self.environment_generation != saved.generation;
        self.entries_changed();
        self.info.restore(saved.info);
        self.inst_trie = saved.inst_trie;
        self.local = saved.local;
        self.active_ns = saved.active;
        self.local_insts = saved.local_insts;
        self.erased_insts = saved.erased;
        if !inst_unchanged {
            self.truncate_instance_lparams(self.local.base);
            self.prepare_instance_indexes();
            self.invalidate_instance_scope_inner(!xcache_unchanged);
        } else {
            self.prepare_instance_lparams();
            if gen_changed {
                self.environment_generation += 1;
            }
        }
        self.synth.view = saved.view;
    }
}
