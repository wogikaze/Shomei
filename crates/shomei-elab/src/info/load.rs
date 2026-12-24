//! Reading the elaboration data `TermElab.lean meta` wrote.
use super::*;
use crate::json::J;
use crate::record::{Record, Tag};

fn name(names: &mut Names, v: &J) -> Name {
    let mut n = Name::ANON;
    for c in v.as_array().expect("name") {
        n = match c {
            J::Str(s) => names.str(n, s),
            c => names.num(n, c.as_u64().expect("name component")),
        };
    }
    n
}

fn opt_name(names: &mut Names, v: &J) -> Option<Name> {
    if v.is_null() { None } else { Some(name(names, v)) }
}

fn u(v: &J) -> u32 {
    v.as_u64().expect("integer") as u32
}

impl Info {
    /// Apply one module's elaboration records (binary `LREC` or JSONL) for `module`.
    pub(crate) fn load_bytes(&mut self, names: &mut Names, bytes: &[u8], module: u32, label: &str) {
        if crate::record_bin::is_binary(bytes) {
            for r in crate::record_bin::decode(names, bytes).unwrap_or_else(|e| panic!("{label}: {e}")) {
                // An imported module's `extraModUses` entries are dropped on import (`addImportedFn _ := {}`).
                if !matches!(r, Record::ExtraModUse { .. }) {
                    self.apply_record(names, &r, module, None, false);
                }
            }
        } else {
            for line in std::str::from_utf8(bytes).unwrap_or_else(|e| panic!("{label}: {e}")).lines() {
                if line.is_empty() {
                    continue;
                }
                let v = J::parse(line);
                self.record(names, &v, module);
            }
        }
    }

    /// The data `TermElab.lean meta` wrote to `dir`: `head.jsonl`, then `i.jsonl` for each module in import order
    /// (`modules.txt`).
    pub fn load(names: &mut Names, dir: &std::path::Path) -> Info {
        let modules = std::fs::read_to_string(dir.join("modules.txt")).expect("modules.txt").lines().count();
        let files = std::iter::once("head.jsonl".to_string()).chain((0..modules).map(|i| format!("{i}.jsonl")));
        let mut info = Info::default();
        for (k, f) in files.enumerate() {
            // `head.jsonl` holds Lean's builtin entries, which every declaration sees.
            let module = if k == 0 { ALWAYS } else { k as u32 - 1 };
            let bytes = std::fs::read(dir.join(&f)).unwrap_or_else(|e| panic!("{f}: {e}"));
            info.load_bytes(names, &bytes, module, &f);
        }
        info.view(names, |_, _| true);
        info
    }
    /// Make the maps of entries modules add ([`Added`], instances) from those `sees` holds, in load order: what a
    /// declaration seeing them sees. `sees(m, private_name)` decides for an entry of module `m` whose declaration
    /// has a private name or not: Lean exports an instance on a private name only at the private level, and a default
    /// instance only when its constant is at the exported level, which an instance is when its name is not private.
    pub fn view(&mut self, names: &Names, sees: impl Fn(u32, bool) -> bool) {
        self.red.clear();
        self.default_instances.clear();
        self.custom_eliminators.clear();
        self.ext_theorems.clear();
        self.congr_thms.clear();
        self.refl_lemmas.clear();
        self.monotone_lemmas.clear();
        self.unification_hints = UnificationHints::default();
        self.match_patterns.clear();
        self.coes.clear();
        self.aliases.clear();
        self.namespaces.clear();
        for i in 0..self.added.len() {
            let (m, a) = self.added.get_owned(i);
            let private_name = match &a {
                Added::DefaultInstance { inst, .. } => names.is_private(*inst),
                _ => false,
            };
            if sees(m, private_name) {
                self.apply(m, a);
            }
        }
        self.set_instance_view(names, &sees);
        self.scoped_instances.clear();
        for index in 0..self.instances.len() {
            if self.instance_visible(index as u32) {
                self.register_instance_in_view(index as u32);
            }
        }
    }
    /// Incrementally extend an already full-view [`Info`] (such as one loaded by [`Info::read`]) with
    /// newly appended records `from_added..` and instances `from_inst..` before [`Info::save`].
    pub fn extend_full_view(&mut self, from_added: usize, from_inst: usize) {
        for i in from_added..self.added.len() {
            let (m, a) = self.added.get_owned(i);
            self.apply(m, a);
        }
        for index in from_inst..self.instances.len() {
            self.register_instance_in_view(index as u32);
        }
    }
    /// Take up an entry module `m` added into the maps a declaration seeing it consults.
    pub(super) fn apply(&mut self, m: u32, a: Added) {
        match a {
            Added::Red(n, r) => {
                self.red.insert(n, r);
            }
            Added::ScopedRed { name, status, scope } => self.red.add_extra(Some(scope), name, status),
            Added::DefaultInstance { class, inst, prio } => self.default_instances.entry(class).or_default().push((inst, prio, m)),
            Added::CustomEliminator(b) => {
                let (induction, types, elim) = *b;
                self.custom_eliminators.entry((induction, types)).or_default().push((m, elim));
            }
            Added::Ext(e) => self.ext_theorems.push_back((*e, m)),
            Added::Congr(b) => {
                let (fun, thm) = *b;
                self.congr_thms.entry(fun).or_default().push((thm, m));
            }
            Added::Refl(b) => {
                let (n, keys) = *b;
                self.refl_lemmas.push_back((n, keys, m));
            }
            Added::Monotone(b) => {
                let (n, keys) = *b;
                self.monotone_lemmas.push_back((n, keys, m));
            }
            Added::UnificationHint(entry) => self.unification_hints.push(*entry),
            Added::MatchPattern(n) => {
                self.match_patterns.insert(n);
            }
            Added::Coe { name: n, kind, num_args, coercee } => {
                self.coes.insert(n, CoeInfo { kind, num_args, coercee });
            }
            Added::Alias(a, t) => {
                // As Lean's `addAliasEntry`: a new target goes first.
                let ts = self.aliases.entry(a).or_default();
                if !ts.iter().any(|&(x, _)| x == t) {
                    ts.insert(0, (t, m));
                }
            }
            Added::Namespace(n) => {
                self.namespaces.insert(n);
            }
        }
    }
    /// `attribute [-simp]` in simp set `set` by module `module`: the declarations and directions `origins` erased
    /// (`SimpSetView::erase_origins`). Lean's `modifyState` changes the state of the current scope alone, which is
    /// not exported: the erasure is in force until the scope at `depth` ends.
    pub(crate) fn erase_simp(&mut self, set: Name, depth: usize, module: u32, origins: Vec<(Name, bool)>) {
        self.forget_entered_simp();
        let simp_sets = self.simp_sets.clone();
        let flat = simp_sets.get(&set);
        self.update_simp_set(set, Some(depth), origins, |s, os| {
            for o in os {
                s.erase(flat, o, module);
            }
        });
    }
    /// Lean's scoped extension applies a permanent entry to every state on the stack. A local
    /// entry reaches the states down to its delimiting scope. Save a set only when a local entry
    /// first changes it at that depth; imported flat sets remain mapped throughout.
    fn update_simp_set<T: Clone>(&mut self, name: Name, depth: Option<usize>, entry: T, mut apply: impl FnMut(&mut SimpSet, T)) {
        self.forget_entered_simp();
        if let Some(d) = depth {
            let start = self.saved_simp.partition_point(|s| s.depth < d);
            let end = self.saved_simp.partition_point(|s| s.depth <= d);
            if !self.saved_simp[start..end].iter().any(|s| s.name == name) {
                let previous = match self.saved_simp[end..].iter().find(|s| s.name == name) {
                    Some(inner) => inner.previous.clone(),
                    None => self.simp_data.get(&name).cloned(),
                };
                self.saved_simp.insert(end, SavedSimpSet { depth: d, name, previous });
            }
        }
        let start = depth.map_or(0, |d| self.saved_simp.partition_point(|s| s.depth <= d));
        if start < self.saved_simp.len() {
            for saved in &mut self.saved_simp[start..] {
                if saved.name == name {
                    apply(saved.previous.get_or_insert_with(Default::default), entry.clone());
                }
            }
        }
        apply(self.simp_data.entry(name).or_default(), entry);
    }

    /// The simp sets an earlier entry of Lean code's environment made by applying the simp set records `records`
    /// (theorems, declarations to unfold, their equation lemmas) to the module's current ones, taken as the module's:
    /// what applying them makes ([`Info::simp_entries`]). An entry is kept only where no local simp scope is open.
    pub(crate) fn entered_simp(&mut self, records: &std::sync::Arc<[Record]>, defeq_tags: &std::sync::Arc<[(bool, Name)]>) -> bool {
        if !self.saved_simp.is_empty() {
            return false;
        }
        let made = self.simp_entries.lock().unwrap().kept.iter()
            .find(|e| e.from.0.is(&self.simp_data) && e.from.1.is(&self.big_lits) && e.from.2.is(&self.simp_sets)
                && self.defeq.same_identity(&e.from.3) && self.backward_defeq.same_identity(&e.from.4)
                && (std::sync::Arc::ptr_eq(&e.records, records) || e.records.as_ref() == records.as_ref())
                && (std::sync::Arc::ptr_eq(&e.defeq_tags, defeq_tags) || e.defeq_tags.as_ref() == defeq_tags.as_ref()))
            .map(|e| e.to.clone());
        let Some((sets, big_lits, defeq, backward_defeq)) = made else { return false };
        self.simp_data = sets;
        self.big_lits = big_lits;
        self.defeq = defeq;
        self.backward_defeq = backward_defeq;
        true
    }

    /// The identity of the module's simp sets and defeq tag sets, for [`Info::keep_entered_simp`].
    pub(crate) fn simp_identity(&self) -> SimpIdentity {
        use crate::shared::Shared;
        SimpIdentity((
            Shared::identity(&self.simp_data), Shared::identity(&self.big_lits), Shared::identity(&self.simp_sets),
            self.defeq.identity(), self.backward_defeq.identity(),
        ))
    }

    /// The module's simp and defeq sets are what an entry applying `records` and `defeq_tags` made of `from`.
    pub(crate) fn keep_entered_simp(&self, from: SimpIdentity, records: std::sync::Arc<[Record]>, defeq_tags: std::sync::Arc<[(bool, Name)]>) {
        if !self.saved_simp.is_empty() {
            return;
        }
        let kept = &mut self.simp_entries.lock().unwrap().kept;
        if kept.len() == SIMP_ENTRIES { kept.remove(0); }
        kept.push(SimpEntry {
            from: from.0, records, defeq_tags,
            to: (self.simp_data.clone(), self.big_lits.clone(), self.defeq.clone(), self.backward_defeq.clone()),
        });
    }

    pub(crate) fn save_simp_state(&self) -> SimpSaved {
        SimpSaved {
            simp_data: self.simp_data.clone(),
            big_lits: self.big_lits.clone(),
            saved_simp: self.saved_simp.clone(),
            defeq: self.defeq.clone(),
            backward_defeq: self.backward_defeq.clone(),
        }
    }

    pub(crate) fn restore_simp_state(&mut self, saved: SimpSaved) {
        self.simp_data = saved.simp_data;
        self.big_lits = saved.big_lits;
        self.saved_simp = saved.saved_simp;
        self.defeq = saved.defeq;
        self.backward_defeq = saved.backward_defeq;
    }

    pub(crate) fn swap_simp_state(&mut self, saved: &mut SimpSaved) {
        std::mem::swap(&mut self.simp_data, &mut saved.simp_data);
        std::mem::swap(&mut self.big_lits, &mut saved.big_lits);
        std::mem::swap(&mut self.saved_simp, &mut saved.saved_simp);
        std::mem::swap(&mut self.defeq, &mut saved.defeq);
        std::mem::swap(&mut self.backward_defeq, &mut saved.backward_defeq);
    }

    pub(crate) fn added_len(&self) -> usize {
        self.added.len()
    }

    /// While `entering`, the simp set changes are an entry's ([`Info::simp_entries`]).
    pub(crate) fn enter_simp(&self, entering: bool) {
        self.simp_entries.lock().unwrap().entering = entering;
    }

    /// The module's own change to its simp sets ends the kept entries.
    pub(super) fn forget_entered_simp(&self) {
        let mut entries = self.simp_entries.lock().unwrap();
        if !entries.entering {
            entries.kept.clear();
        }
    }

    pub fn leave_local_simp_scope(&mut self, depth: usize) {
        while self.saved_simp.last().is_some_and(|s| s.depth >= depth) {
            let saved = self.saved_simp.pop().expect("a saved simp scope");
            if let Some(previous) = saved.previous {
                self.simp_data.insert(saved.name, previous);
            } else {
                self.simp_data.remove(&saved.name);
            }
        }
    }

    /// The simp set `n` as a declaration that sees the entries `sees` accepts sees it: the mapped set and what the run
    /// added to it.
    pub fn simp_set<'a>(&'a self, n: Name, sees: &'a dyn SeesEntry) -> Option<SimpSetView<'a>> {
        let (flat, added) = (self.simp_sets.get(&n), self.simp_data.get(&n));
        (flat.is_some() || added.is_some()).then_some(SimpSetView { flat, added: added.map(|s| &**s), sees })
    }
    pub(crate) fn instance_record_count(&self) -> usize {
        self.instance_records
    }
    pub(crate) fn default_instance_record_count(&self) -> usize {
        self.default_instance_records
    }

    /// The discrimination tree keys of the `i`-th instance (stored for scoped and live-module registrations).
    pub fn inst_keys(&self, i: usize) -> &[crate::meta::discr::Key] {
        self.inst_keys
            .get(&(i as u32))
            .map(Box::as_ref)
            .expect("instance keys stored for scoped or live-module instance")
    }
    /// Take up one record of `TermElab.lean meta` that module `module` adds while it is elaborated: as loading
    /// does, and into the maps at once (instances are left to the caller's instance index; simp theorems go after
    /// the mapped sets', see [`Info::simp_set`]). Whether it added instances is returned.
    pub fn add_record(&mut self, names: &mut Names, r: &Record, module: u32) -> bool {
        let (added, instances) = (self.added.len(), self.instances.len());
        self.apply_record(names, r, module, None, true);
        for i in added..self.added.len() {
            let (_, a) = self.added.get_owned(i);
            self.apply(module, a);
        }
        self.instances.len() > instances
    }
    fn record(&mut self, names: &mut Names, v: &J, module: u32) {
        // An imported module's `extraModUses` entries are dropped on import (`addImportedFn _ := {}`).
        if v.get("extraModUse").is_some() {
            return;
        }
        let r = Record::from_json(names, v).unwrap_or_else(|e| panic!("elaboration data: {e}"));
        self.apply_record(names, &r, module, None, false);
    }

    /// Take up record `r` of module `module`: into the maps, or into `added` for what applies in order.
    pub(crate) fn apply_record(
        &mut self,
        names: &mut Names,
        r: &Record,
        module: u32,
        local_depth: Option<usize>,
        store_unscoped_keys: bool,
    ) {
        if self.source_order.last() != Some(&module) && !self.source_order.contains(&module) {
            self.source_order.push(module);
        }
        let keys = |names: &mut Names, big_lits: &mut FxHashMap<num_bigint::BigUint, u32>, ks: &[String]| -> Vec<Key> {
            ks.iter().map(|k| crate::meta::discr::parse_key(names, big_lits, k)).collect()
        };
        match r {
            Record::Reducibility { name, status, scope } => {
                let status = Red::from_record(status);
                let added = match scope {
                    Some(scope) => Added::ScopedRed { name: *name, status, scope: *scope },
                    None => Added::Red(*name, status),
                };
                self.added.push((module, added));
            }
            Record::SimpThm { set, thm, proof, inv, keys: ks, priority, post, perm, rfl, scope, .. } => {
                let (Some(origin), Some(proof)) = (*thm, *proof) else { return };
                let thm = SimpThm {
                    origin, inv: *inv, proof, prio: *priority, post: *post, perm: *perm, rfl: *rfl, scope: *scope,
                    keys: keys(names, &mut self.big_lits, ks), module,
                };
                if local_depth.is_none() && let Some(delta) = &mut self.simp_restage_delta {
                    delta.push(SimpDelta::Thm(*set, thm.clone()));
                }
                let simp_sets = self.simp_sets.clone();
                let flat = simp_sets.get(set);
                self.update_simp_set(*set, local_depth, thm, |s, thm| s.add_thm(flat, thm));
            }
            Record::SimpUnfold { set, unfold, scope } => {
                // Lean's `addDeclToUnfoldCore`, resolved by `SimpSetView::unfold`.
                let entry = UnfoldEntry { name: *unfold, scope: *scope, module, erase: false };
                if local_depth.is_none() && let Some(delta) = &mut self.simp_restage_delta {
                    delta.push(SimpDelta::Unfold(*set, entry.clone()));
                }
                self.update_simp_set(*set, local_depth, entry, |s, u| s.unfold.push_back(u));
            }
            Record::SimpUnfoldThms { set, unfold, thms, .. } => {
                // Lean's `registerDeclToUnfoldThms`, resolved by `SimpSetView::unfold_thms`.
                if local_depth.is_none() && let Some(delta) = &mut self.simp_restage_delta {
                    delta.push(SimpDelta::UnfoldThms(*set, *unfold, thms.clone(), module));
                }
                self.update_simp_set(*set, local_depth, (thms.clone(), module), |s, entry| {
                    s.unfold_thms.entry(*unfold).or_default().push(entry);
                });
            }
            Record::Simproc { name, set, post, keys: ks, scope, .. } => {
                let keys = keys(names, &mut self.big_lits, ks);
                self.simprocs.push(SimprocEntry { name: *name, set: *set, post: *post, keys, scope: *scope, module });
            }
            Record::LibEntry { name, set, names: ns, nums, keys: ks, scope } => {
                let mut modes = Vec::new();
                let mut own: Vec<_> = Vec::with_capacity(ks.len());
                for k in ks {
                    let mode = match AsRef::<str>::as_ref(k) {
                        "@unindexed" => super::RuleIndex::Unindexed,
                        "@target" => super::RuleIndex::Target,
                        "@hyp" => super::RuleIndex::Hyp,
                        _ => {
                            if let Some((_, n)) = modes.last_mut() {
                                *n += 1;
                            }
                            own.push(k.clone());
                            continue;
                        }
                    };
                    modes.push((mode, 0));
                }
                let keys = keys(names, &mut self.big_lits, &own);
                self.lib_entries.push(LibEntry { name: *name, set: *set, names: ns.clone(), nums: nums.clone(), keys, modes, scope: *scope, module });
            }
            Record::Instance { name, class, priority, synth_order, scope, keys: ks } => {
                let e = InstEntry {
                    name: *name, class: class.unwrap_or(Name::ANON), prio: priority.clone(),
                    synth_order: std::sync::Arc::new(synth_order.clone()), scope: *scope, module,
                };
                let idx = self.instances.len() as u32;
                let keys = keys(names, &mut self.big_lits, ks);
                let store_keys = e.scope.is_some() || store_unscoped_keys;
                if e.scope.is_none() {
                    self.inst_trie.insert(&keys, idx);
                    if let Some(delta) = &mut self.inst_restage_delta {
                        delta.push((keys.clone().into_boxed_slice(), idx));
                    }
                }
                self.instances.push(e);
                self.instance_records += 1;
                if store_keys {
                    self.inst_keys.insert(idx, keys.into_boxed_slice());
                }
            }
            Record::DefaultInstance { name, class, priority } => {
                self.default_instance_records += 1;
                self.added.push((module, Added::DefaultInstance { class: *class, inst: *name, prio: *priority }));
            }
            Record::Class { name, out_params, out_level_params } => {
                self.classes.insert(*name, ClassInfo { out_params: out_params.clone(), out_level_params: out_level_params.clone() });
            }
            Record::Structure { name, field_names, fields, parents, resolution_order } => {
                let fields = fields.iter().map(|f| FieldInfo {
                    name: f.name,
                    proj_fn: f.proj_fn,
                    subobject: f.subobject,
                    bi: match f.binder_info.as_str() {
                        "implicit" => BI::Implicit,
                        "strictImplicit" => BI::StrictImplicit,
                        "instImplicit" => BI::Inst,
                        _ => BI::Default,
                    },
                }).collect();
                let parents = parents.iter().map(|p| ParentInfo { struct_name: p.struct_name, subobject: p.subobject, proj_fn: p.proj_fn }).collect();
                self.structures.insert(*name, StructInfo { field_names: field_names.clone(), fields, parents, resolution_order: resolution_order.clone() });
            }
            Record::AuxParentProjection { name, nparams, from_class } => {
                self.aux_parent_projections.insert(*name, (*nparams, *from_class));
            }
            Record::Projection { name, ctor, nparams, i, from_class } => {
                self.projections.insert(*name, ProjInfo { ctor: *ctor, nparams: *nparams, i: *i, from_class: *from_class });
            }
            Record::Matcher { name, num_params, num_discrs, alt_num_params, alt_infos, u_elim_pos, discr_infos, overlaps } => {
                let m = MatcherInfo {
                    num_params: *num_params,
                    num_discrs: *num_discrs,
                    alt_num_params: alt_num_params.clone(),
                    alt_infos: alt_infos.iter().map(|a| AltInfo { num_fields: a.num_fields, num_overlaps: a.num_overlaps, has_unit_thunk: a.has_unit_thunk }).collect(),
                    uelim_pos: *u_elim_pos,
                    discr_hnames: discr_infos.clone(),
                    overlaps: overlaps.clone(),
                };
                self.matchers.insert(*name, m);
            }
            Record::SparseCasesOn { name, ind_name, major_pos, arity, ctors } => {
                self.sparse_cases_on.insert(*name, SparseCasesOnInfo { ind: *ind_name, major_pos: *major_pos, arity: *arity, ctors: ctors.clone() });
            }
            Record::CustomEliminator { name, induction, type_names, scope } => {
                if scope.is_none() {
                    self.added.push((module, Added::CustomEliminator(Box::new((*induction, type_names.clone(), *name)))));
                }
            }
            Record::Ext { name, priority, keys: ks, scope } => {
                let keys = keys(names, &mut self.big_lits, ks);
                self.added.push((module, Added::Ext(Box::new(ExtEntry { name: *name, prio: *priority, keys, scope: *scope }))));
            }
            Record::Congr { name, fun, hyps, priority, scope } => {
                if scope.is_none() {
                    self.added.push((module, Added::Congr(Box::new((*fun, CongrThm { name: *name, hyps: hyps.clone(), prio: *priority })))));
                }
            }
            Record::Refl { name, keys: ks, scope } => {
                if scope.is_none() {
                    let keys = keys(names, &mut self.big_lits, ks);
                    self.added.push((module, Added::Refl(Box::new((*name, keys)))));
                }
            }
            Record::PartialFixpointMonotone { name, keys: ks, scope } => {
                if scope.is_none() {
                    let keys = keys(names, &mut self.big_lits, ks);
                    self.added.push((module, Added::Monotone(Box::new((*name, keys)))));
                }
            }
            Record::UnificationHint { name, keys: ks, scope } => {
                let keys = keys(names, &mut self.big_lits, ks);
                let entry = UnificationHintEntry { name: *name, scope: *scope, keys, module };
                self.added.push((module, Added::UnificationHint(Box::new(entry))));
            }
            Record::NoIndex { name, inv, keys: kss } => {
                let keys = kss.iter().map(|ks| keys(names, &mut self.big_lits, ks)).collect();
                self.no_index_keys.insert((*name, *inv), keys);
            }
            Record::NoConfusion { name, .. } => { self.no_confusion.insert(*name); }
            Record::Coe { name, ty, num_args, coercee, .. } => {
                let kind = match ty.as_str() {
                    "coeFun" => CoeKind::CoeFun,
                    "coeSort" => CoeKind::CoeSort,
                    _ => CoeKind::Coe,
                };
                self.added.push((module, Added::Coe { name: *name, kind, num_args: *num_args, coercee: *coercee }));
            }
            Record::Alias { name, target } => self.added.push((module, Added::Alias(*name, *target))),
            Record::ExtraModUse { module: dep, exported, meta } => { self.extra_mod_uses.insert((module, *dep, *exported, *meta), ()); }
            Record::IndirectModUse { name, kind } => { self.indirect_mod_uses.insert((module, *name, kind.clone()), ()); }
            Record::StructuralRec { name, rec_arg_pos } => { self.structural_rec.insert(*name, *rec_arg_pos); }
            Record::Tag(tag, name) => {
                let name = *name;
                match tag {
                    Tag::Recursive => { self.recursive.insert(name); }
                    Tag::WfRec => { self.wf_rec.insert(name); }
                    Tag::PartialFixpoint => { self.partial_fixpoint.insert(name); }
                    Tag::Defeq => { self.defeq.insert(name); }
                    Tag::BackwardDefeq => { self.backward_defeq.insert(name); }
                    Tag::MatchPattern => self.added.push((module, Added::MatchPattern(name))),
                    Tag::AuxRecursor => { self.aux_recursors.insert(name); }
                    Tag::ElabAsElim => { self.elab_as_elim.insert(name); }
                    Tag::ElabWithoutExpectedType => { self.elab_without_expected_type.insert(name); }
                    Tag::CoeDecl => { self.coe_decls.insert(name); }
                    Tag::Protected => { self.protected.insert(name); }
                    Tag::Namespace => self.added.push((module, Added::Namespace(name))),
                    Tag::Meta | Tag::Noncomputable | Tag::CtorElim | Tag::MatcherLike | Tag::CompletionBlackList => {}
                }
            }
            Record::CongrKinds { name, kinds } => {
                let kinds = kinds.iter().map(|k| CongrArgKind::parse(k).expect("congruence argument kind")).collect();
                self.congr_kinds.insert(*name, kinds);
            }
            Record::FunIndInfo { name, fun_name, level_mask, params } => {
                self.fun_inds.insert(*name, (*fun_name, level_mask.clone(), params.clone()));
            }
            Record::Macro { .. }
            | Record::TermElab { .. } | Record::DeprecatedArg { .. } | Record::DeclRanges { .. } => {}
            Record::GrindSymbolPrio { .. } | Record::GrindEmatch { .. } | Record::GrindExt { .. } | Record::GrindCases { .. }
            | Record::GrindInj { .. } | Record::GrindFunCC { .. } => self.grind.push(names, r, module),
        }
    }
}

impl SimpSet {
    /// The record with the same proof at the same keys in the same tree as `thm`, an added one's or else a mapped one
    /// of `flat`, by view index.
    fn find_equal(&self, flat: Option<FlatSet<'_>>, thm: &SimpThm) -> Option<u32> {
        let n = flat.map_or(0, |f| f.len());
        let trie = if thm.post { &self.post } else { &self.pre };
        let added = trie_leaf(trie, &thm.keys).and_then(|leaf| trie.vals(leaf).iter().copied().find(|&j| self.thms[j as usize].thm.proof == thm.proof));
        added.map(|j| n + j).or_else(|| flat.and_then(|f| f.find(thm.post, &thm.keys, thm.proof)))
    }
    /// Lean's `addSimpTheorem`, recorded: `thm` gets a record of its own in its tree, joined to the chain of the
    /// records with its proof at its keys (`insertVal`), and to the add events of its declaration when it has some or
    /// now has records in both directions (`eraseFwdIfBwd`).
    pub(crate) fn add_thm(&mut self, flat: Option<FlatSet<'_>>, thm: SimpThm) {
        let n = flat.map_or(0, |f| f.len());
        let j = self.thms.len() as u32;
        let chain = match self.find_equal(flat, &thm) {
            None => NO_LINK,
            Some(e) if e >= n => {
                let c = self.thms[(e - n) as usize].chain;
                if c != NO_LINK {
                    self.chains[c as usize].push(n + j);
                    c
                } else {
                    let c = self.chains.len() as u32;
                    self.chains.push_back(vec![e, n + j]);
                    self.thms[(e - n) as usize].chain = c;
                    c
                }
            }
            Some(e) => match self.flat_chains.get(&e) {
                Some(&c) => {
                    self.chains[c as usize].push(n + j);
                    c
                }
                None => {
                    let f = flat.expect("a mapped theorem");
                    let mut members = f.chain(e).map_or_else(|| vec![e], <[u32]>::to_vec);
                    let c = self.chains.len() as u32;
                    for &m in &members {
                        self.flat_chains.insert(m, c);
                    }
                    members.push(n + j);
                    self.chains.push_back(members);
                    c
                }
            },
        };
        let (origin, inv) = (thm.origin, thm.inv);
        let (prev, dirs) = self.last_of.get(&origin).copied().unwrap_or((NO_LINK, 0));
        let flat_dirs = flat.map_or(0, |f| f.records_of(origin).fold(0u8, |d, i| d | 1 << (f.thms[i as usize].flags & INV)));
        let has_events = self.events.contains_key(&origin) || flat.is_some_and(|f| f.events_of(origin).is_some());
        if has_events || (dirs | flat_dirs) & (1 << !inv as u8) != 0 {
            self.events_mut(flat, origin).push(DirEvent { module: thm.module, flags: inv as u32 * INV });
        }
        self.last_of.insert(origin, (j, dirs | 1 << inv as u8));
        if thm.post { self.post.insert(&thm.keys, j) } else { self.pre.insert(&thm.keys, j) }
        self.thms.push_back(SetSlot { thm, chain, prev });
    }
    /// The events of declaration `origin`, made from its records so far when it has none yet.
    fn events_mut(&mut self, flat: Option<FlatSet<'_>>, origin: Name) -> &mut Vec<DirEvent> {
        if !self.events.contains_key(&origin) {
            let mut events = match flat.and_then(|f| f.events_of(origin)) {
                Some(ev) => ev.to_vec(),
                None => flat.into_iter().flat_map(|f| f.records_of(origin).map(move |i| {
                    let t = &f.thms[i as usize];
                    DirEvent { module: t.module, flags: t.flags & INV }
                })).collect(),
            };
            let mut added = Vec::new();
            let mut j = self.last_of.get(&origin).map_or(NO_LINK, |l| l.0);
            while j != NO_LINK {
                let slot = &self.thms[j as usize];
                added.push(DirEvent { module: slot.thm.module, flags: slot.thm.inv as u32 * INV });
                j = slot.prev;
            }
            events.extend(added.into_iter().rev());
            self.events.insert(origin, events);
        }
        self.events.get_mut(&origin).expect("the events just made")
    }
    /// Lean's `eraseCore` of declaration `o.0` in direction `o.1` by module `module`: erased, and no longer unfolded.
    fn erase(&mut self, flat: Option<FlatSet<'_>>, o: (Name, bool), module: u32) {
        self.events_mut(flat, o.0).push(DirEvent { module, flags: ERASE | o.1 as u32 * INV });
        self.erase_events += 1;
        self.unfold.push_back(UnfoldEntry { name: o.0, scope: None, module, erase: true });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn never(_: Name) -> bool { false }
    /// No namespace active, no module elaborated.
    const NO_SCOPE: crate::info::SimpScope<'static> = crate::info::SimpScope { active: &never, current: None };

    /// The modules a declaration sees, in registration order.
    struct Sees(Vec<u32>);

    impl SeesEntry for Sees {
        fn sees_entry(&self, module: u32, _: Name) -> bool {
            module == ALWAYS || self.0.contains(&module)
        }
    }

    fn thm(keys: Vec<Key>, post: bool, prio: u32) -> SimpThm {
        SimpThm { origin: Name(1), proof: Name(2), inv: false, prio, post, perm: false,
            rfl: false, scope: None, keys, module: 0 }
    }

    /// The priorities at the post tree's leaf at `keys` in insertion order (across both mapped and added tries).
    fn leaf(info: &Info, set: Name, keys: &[Key], sees: &Sees) -> Vec<u32> {
        let view = info.simp_set(set, sees).expect("the set");
        let rank = |t: SetThm| Some(sees.0.iter().position(|&m| m == t.module).map_or(0, |i| i as u32 + 1));
        let mut found = Vec::new();
        if let Some(flat) = view.trie(true) && let Some(node) = trie_leaf(&flat, keys) {
            found.extend(flat.vals(node).iter().filter_map(|&j| view.matched(j, rank)));
        }
        if let Some(added) = view.added_trie(true) && let Some(node) = trie_leaf(added, keys) {
            found.extend(added.vals(node).iter().filter_map(|&j| view.matched(view.added_from() + j, rank)));
        }
        found.sort_by_key(|&(_, _, rank)| rank);
        found.into_iter().map(|(_, theorem, _)| theorem.prio).collect()
    }

    #[test]
    fn insertion_replaces_only_matching_proof_path_and_phase() {
        let mut info = Info::default();
        let set = Name(5);
        let keys = vec![Key::Const(Name(3), 1), Key::Star];
        let add = |s: &mut SimpSet, t| s.add_thm(None, t);
        info.update_simp_set(set, None, thm(keys.clone(), true, 10), add);
        info.update_simp_set(set, None, thm(vec![Key::Other], true, 20), add);
        info.update_simp_set(set, None, thm(keys.clone(), false, 30), add);
        let mut other = thm(keys.clone(), true, 40);
        other.proof = Name(4);
        info.update_simp_set(set, None, other, add);
        info.update_simp_set(set, None, thm(keys.clone(), true, 50), add);
        assert_eq!(leaf(&info, set, &keys, &Sees(vec![0])), vec![50, 40]);
    }

    #[test]
    fn invisible_registration_keeps_visible_original() {
        let mut info = Info::default();
        let set = Name(5);
        let keys = vec![Key::Star];
        let add = |s: &mut SimpSet, t| s.add_thm(None, t);
        let mut core = thm(keys.clone(), true, 10);
        core.module = ALWAYS;
        info.update_simp_set(set, None, core, add);
        let mut other = thm(keys.clone(), true, 15);
        other.proof = Name(6);
        other.module = ALWAYS;
        info.update_simp_set(set, None, other, add);
        let mut again = thm(keys.clone(), true, 20);
        again.module = 7;
        info.update_simp_set(set, None, again, add);
        // A module that does not see module 7 sees the original; one that does sees its content in the original's place.
        assert_eq!(leaf(&info, set, &keys, &Sees(vec![])), vec![10, 15]);
        assert_eq!(leaf(&info, set, &keys, &Sees(vec![7])), vec![20, 15]);
    }

    #[test]
    fn first_visible_registration_takes_the_place() {
        let mut info = Info::default();
        let set = Name(5);
        let keys = vec![Key::Star];
        let add = |s: &mut SimpSet, t| s.add_thm(None, t);
        let mut first = thm(keys.clone(), true, 10);
        first.module = 1;
        info.update_simp_set(set, None, first, add);
        let mut other = thm(keys.clone(), true, 15);
        other.proof = Name(6);
        info.update_simp_set(set, None, other, add);
        for (m, prio) in [(2, 20), (3, 30)] {
            let mut t = thm(keys.clone(), true, prio);
            t.module = m;
            info.update_simp_set(set, None, t, add);
        }
        assert_eq!(leaf(&info, set, &keys, &Sees(vec![1, 0, 2, 3])), vec![30, 15]);
        assert_eq!(leaf(&info, set, &keys, &Sees(vec![1, 0, 2])), vec![20, 15]);
        assert_eq!(leaf(&info, set, &keys, &Sees(vec![3, 0, 2, 1])), vec![10, 15]);
        assert_eq!(leaf(&info, set, &keys, &Sees(vec![0, 2])), vec![15, 20]);
        assert_eq!(leaf(&info, set, &keys, &Sees(vec![0])), vec![15]);
    }

    #[test]
    fn converse_erasure_follows_visible_adds() {
        let mut info = Info::default();
        let set = Name(5);
        let add = |s: &mut SimpSet, t| s.add_thm(None, t);
        let mut fwd = thm(vec![Key::Star], true, 10);
        fwd.module = 1;
        info.update_simp_set(set, None, fwd, add);
        let mut bwd = thm(vec![Key::Other], true, 10);
        (bwd.inv, bwd.proof, bwd.module) = (true, Name(6), 2);
        info.update_simp_set(set, None, bwd, add);
        let o = Name(1);
        let both = Sees(vec![1, 2]);
        let view = info.simp_set(set, &both).unwrap();
        assert!(view.erased(o, false, &NO_SCOPE) && !view.has_lemma(o, false, &NO_SCOPE) && view.has_lemma(o, true, &NO_SCOPE));
        let fwd_only = Sees(vec![1]);
        let view = info.simp_set(set, &fwd_only).unwrap();
        assert!(!view.erased(o, false, &NO_SCOPE) && view.has_lemma(o, false, &NO_SCOPE) && !view.has_lemma(o, true, &NO_SCOPE));
        // The forward theorem added again after the backward one erases the backward one, and stays erased itself.
        let mut fwd = thm(vec![Key::Star], true, 10);
        fwd.module = 3;
        info.update_simp_set(set, None, fwd, add);
        let all = Sees(vec![1, 2, 3]);
        let view = info.simp_set(set, &all).unwrap();
        assert!(view.erased(o, false, &NO_SCOPE) && view.erased(o, true, &NO_SCOPE) && view.has_lemma(o, false, &NO_SCOPE) && !view.has_lemma(o, true, &NO_SCOPE));
    }

    #[test]
    fn a_scoped_backward_add_erases_the_forward_lemma_only_where_its_namespace_is_active() {
        let mut info = Info::default();
        let set = Name(5);
        let add = |s: &mut SimpSet, t| s.add_thm(None, t);
        let mut fwd = thm(vec![Key::Star], true, 10);
        fwd.module = 1;
        info.update_simp_set(set, None, fwd, add);
        let (o, ns) = (Name(1), Name(7));
        let mut bwd = thm(vec![Key::Other], true, 10);
        (bwd.inv, bwd.proof, bwd.module, bwd.scope) = (true, Name(6), 2, Some(ns));
        info.update_simp_set(set, None, bwd, add);
        let sees = Sees(vec![1, 2, 3]);
        let view = info.simp_set(set, &sees).unwrap();
        assert!(!view.erased(o, false, &NO_SCOPE) && view.has_lemma(o, false, &NO_SCOPE) && !view.has_lemma(o, true, &NO_SCOPE));
        let open = |n: Name| n == ns;
        let opened = crate::info::SimpScope { active: &open, current: Some(3) };
        assert!(view.erased(o, false, &opened) && !view.has_lemma(o, false, &opened) && view.has_lemma(o, true, &opened));
        // A later import's global forward add: Lean takes the imported scoped add when the namespace opens, after it.
        let mut again = thm(vec![Key::Star], true, 10);
        again.module = 3;
        info.update_simp_set(set, None, again, add);
        let sees = Sees(vec![1, 2, 3, 4]);
        let view = info.simp_set(set, &sees).unwrap();
        let opened = crate::info::SimpScope { active: &open, current: Some(4) };
        assert!(view.erased(o, false, &opened) && view.has_lemma(o, true, &opened));
        assert!(!view.erased(o, false, &NO_SCOPE) && view.has_lemma(o, false, &NO_SCOPE));
    }

    #[test]
    fn erasure_ends_with_its_scope_and_module() {
        let mut info = Info::default();
        let set = Name(5);
        let add = |s: &mut SimpSet, t| s.add_thm(None, t);
        let mut t = thm(vec![Key::Star], true, 10);
        t.module = 1;
        info.update_simp_set(set, None, t, add);
        let o = Name(1);
        let sees = Sees(vec![1, 2]);
        let origins = info.simp_set(set, &sees).unwrap().erase_origins(o, &NO_SCOPE).expect("a lemma to erase");
        assert_eq!(origins, vec![(o, false)]);
        info.erase_simp(set, 1, 2, origins.clone());
        let view = info.simp_set(set, &sees).unwrap();
        assert!(view.erased(o, false, &NO_SCOPE) && !view.has_lemma(o, false, &NO_SCOPE));
        assert_eq!(view.erasures().collect::<Vec<_>>(), vec![(o, false)]);
        info.leave_local_simp_scope(1);
        let view = info.simp_set(set, &sees).unwrap();
        assert!(!view.erased(o, false, &NO_SCOPE) && view.has_lemma(o, false, &NO_SCOPE));
        // At the module's top level, until the module ends; its global registrations stay.
        info.erase_simp(set, 0, 2, origins);
        let mut later = thm(vec![Key::Other], true, 20);
        (later.proof, later.module) = (Name(6), 2);
        info.update_simp_set(set, None, later, add);
        assert!(info.simp_set(set, &sees).unwrap().erased(o, false, &NO_SCOPE));
        info.leave_local_simp_scope(0);
        let view = info.simp_set(set, &sees).unwrap();
        assert!(!view.erased(o, false, &NO_SCOPE) && view.has_lemma(o, false, &NO_SCOPE) && view.erasures().next().is_none());
        assert_eq!(leaf(&info, set, &[Key::Other], &sees), vec![20]);
    }

    #[test]
    fn local_simp_replacement_restores_imported_theorem() {
        let mut info = Info::default();
        let set = Name(5);
        let keys = vec![Key::Const(Name(3), 1), Key::Star];
        let mut imported = thm(keys.clone(), true, 60);
        imported.module = 4;
        let add = |s: &mut SimpSet, t| s.add_thm(None, t);
        info.update_simp_set(set, None, imported, add);
        info.update_simp_set(set, Some(1), thm(keys.clone(), true, 80), add);
        let sees = Sees(vec![4, 0]);
        assert_eq!(leaf(&info, set, &keys, &sees), vec![80]);
        info.leave_local_simp_scope(1);
        assert_eq!(leaf(&info, set, &keys, &sees), vec![60]);
    }

    #[test]
    fn local_simp_scope_keeps_later_global_registrations_in_order() {
        let mut info = Info::default();
        let set = Name(5);
        let keys = vec![Key::Star];
        let add = |s: &mut SimpSet, t| s.add_thm(None, t);
        info.update_simp_set(set, Some(1), thm(keys.clone(), true, 10), add);
        let mut other = thm(keys.clone(), true, 20);
        other.proof = Name(6);
        info.update_simp_set(set, None, other, add);
        info.update_simp_set(set, Some(2), thm(keys.clone(), true, 30), add);
        info.update_simp_set(set, None, thm(keys.clone(), true, 40), add);
        info.update_simp_set(set, Some(2), thm(keys.clone(), true, 50), add);
        let sees = Sees(vec![0]);
        info.leave_local_simp_scope(2);
        assert_eq!(leaf(&info, set, &keys, &sees), vec![40, 20]);
        info.leave_local_simp_scope(1);
        assert_eq!(leaf(&info, set, &keys, &sees), vec![20, 40]);
    }

    /// An environment entered again (the module's entries saved, its records applied, back to the saved entries)
    /// applies the same simp set records to the same sets: the second entry takes the sets the first made.
    #[test]
    fn an_entry_applying_the_same_simp_records_takes_the_sets_the_first_made() {
        let mut info = Info::default();
        let set = Name(5);
        let keys = vec![Key::Star];
        let add = |s: &mut SimpSet, t| s.add_thm(None, t);
        info.update_simp_set(set, None, thm(keys.clone(), true, 10), add);
        let records: std::sync::Arc<[Record]> = std::sync::Arc::from([Record::SimpUnfold { set, unfold: Name(8), scope: None }]);
        let saved = info.clone();
        let from = info.simp_identity();
        info.enter_simp(true);
        let mut second = thm(keys.clone(), true, 20);
        second.proof = Name(6);
        let mut fresh = saved.clone();
        fresh.update_simp_set(set, None, second.clone(), add);
        info.update_simp_set(set, None, second, add);
        let no_defeq: std::sync::Arc<[(bool, Name)]> = std::sync::Arc::from([]);
        info.keep_entered_simp(from, records.clone(), no_defeq.clone());
        info.enter_simp(false);
        let made = info.simp_data.clone();
        info.restore(saved.clone());
        assert!(info.entered_simp(&records, &no_defeq));
        assert!(crate::shared::Shared::ptr_eq(&info.simp_data, &made));
        assert_eq!(leaf(&info, set, &keys, &Sees(vec![0])), leaf(&fresh, set, &keys, &Sees(vec![0])));
        drop(fresh);
        // Other records, or sets the module changed since, are entered anew.
        info.restore(saved.clone());
        assert!(!info.entered_simp(&std::sync::Arc::from([Record::SimpUnfold { set, unfold: Name(9), scope: None }]), &no_defeq));
        drop(saved);
        info.update_simp_set(set, None, thm(keys.clone(), true, 30), add);
        assert!(info.simp_entries.lock().unwrap().kept.is_empty(), "the module's own addition drops the kept entries");
        assert!(!info.entered_simp(&records, &no_defeq));
    }

    #[test]
    fn unfold_entries_resolve_by_visibility_and_erasure() {
        let mut info = Info::default();
        let set = Name(5);
        let d = Name(8);
        let push = |s: &mut SimpSet, u| s.unfold.push_back(u);
        info.update_simp_set(set, None, UnfoldEntry { name: d, scope: None, module: 1, erase: false }, push);
        info.update_simp_set(set, None, (vec![Name(9)], 1), |s, e| s.unfold_thms.entry(d).or_default().push(e));
        info.update_simp_set(set, None, (vec![Name(10)], 2), |s, e| s.unfold_thms.entry(d).or_default().push(e));
        let (one, two) = (Sees(vec![1]), Sees(vec![1, 2]));
        assert_eq!(info.simp_set(set, &one).unwrap().unfold_thms(d), Some(&[Name(9)][..]));
        assert_eq!(info.simp_set(set, &two).unwrap().unfold_thms(d), Some(&[Name(10)][..]));
        assert_eq!(info.simp_set(set, &Sees(vec![])).unwrap().unfold().count(), 0);
        let origins = info.simp_set(set, &two).unwrap().erase_origins(d, &NO_SCOPE).expect("a declaration to unfold");
        assert_eq!(origins, vec![(d, false), (Name(10), false)]);
        info.erase_simp(set, 1, 2, origins);
        let view = info.simp_set(set, &two).unwrap();
        assert_eq!(view.unfold().count(), 0);
        assert!(view.erased(Name(10), false, &NO_SCOPE));
        info.leave_local_simp_scope(1);
        assert_eq!(info.simp_set(set, &two).unwrap().unfold().collect::<Vec<_>>(), vec![(d, None)]);
    }

    #[test]
    fn restage_simp_preserves_chains_events_unfold_and_tries() {
        let mut info = Info::default();
        let set = Name(7);
        let keys_a = vec![Key::Const(Name(10), 1), Key::Star];
        let keys_b = vec![Key::Const(Name(11), 0)];
        let mk = |origin, proof, inv, prio, post, keys: Vec<Key>, module| SimpThm {
            origin: Name(origin), inv, proof: Name(proof), prio, post, perm: false, rfl: false, scope: None, keys, module,
        };
        let add = |info: &mut Info, t: SimpThm| {
            let simp_sets = info.simp_sets.clone();
            let flat = simp_sets.get(&set);
            info.update_simp_set(set, None, t, |s, t| s.add_thm(flat, t));
        };
        // Round 1: initial entries before first restage (including a chain and a forward+backward pair).
        add(&mut info, mk(100, 200, false, 1000, true, keys_a.clone(), 1));
        add(&mut info, mk(101, 200, false, 900, true, keys_a.clone(), 2));
        add(&mut info, mk(102, 202, false, 1000, false, keys_b.clone(), 1));
        info.update_simp_set(set, None, UnfoldEntry { name: Name(300), scope: None, module: 1, erase: false }, |s, u| s.unfold.push_back(u));
        info.update_simp_set(set, None, (vec![Name(301)], 1), |s, e| s.unfold_thms.entry(Name(300)).or_default().push(e));

        let dir = std::env::temp_dir().join(format!("leap-restage-simp-{}", std::process::id()));
        let _ = std::fs::create_dir_all(&dir);
        let p1 = dir.join("simp-1.bin");
        let p2 = dir.join("simp-2.bin");

        let flushed1 = info.restage_simp(&p1).expect("first restage");
        assert_eq!(flushed1, 3);
        assert_eq!(info.added_simp_thms(), 0);

        // Round 2: extend the mapped chain (same proof 200 at keys_a), add backward direction for 102, and add unfold_thms.
        add(&mut info, mk(103, 200, false, 800, true, keys_a.clone(), 3));
        add(&mut info, mk(102, 203, true, 1000, false, keys_b.clone(), 3));
        info.update_simp_set(set, None, (vec![Name(302)], 3), |s, e| s.unfold_thms.entry(Name(300)).or_default().push(e));

        let sees123 = Sees(vec![1, 2, 3]);
        let sees1 = Sees(vec![1]);
        let before_chain_123 = leaf(&info, set, &keys_a, &sees123);
        let before_chain_1 = leaf(&info, set, &keys_a, &sees1);
        let before_fwd = info.simp_set(set, &sees123).unwrap().has_lemma(Name(102), false, &NO_SCOPE);
        let before_bwd = info.simp_set(set, &sees123).unwrap().has_lemma(Name(102), true, &NO_SCOPE);
        let before_ut_1 = info.simp_set(set, &sees1).unwrap().unfold_thms(Name(300)).unwrap().to_vec();
        let before_ut_123 = info.simp_set(set, &sees123).unwrap().unfold_thms(Name(300)).unwrap().to_vec();

        let flushed2 = info.restage_simp(&p2).expect("second restage");
        assert_eq!(flushed2, 2);
        assert_eq!(info.added_simp_thms(), 0);

        assert_eq!(leaf(&info, set, &keys_a, &sees123), before_chain_123);
        assert_eq!(leaf(&info, set, &keys_a, &sees1), before_chain_1);
        assert_eq!(info.simp_set(set, &sees123).unwrap().has_lemma(Name(102), false, &NO_SCOPE), before_fwd);
        assert_eq!(info.simp_set(set, &sees123).unwrap().has_lemma(Name(102), true, &NO_SCOPE), before_bwd);
        assert_eq!(info.simp_set(set, &sees1).unwrap().unfold_thms(Name(300)).unwrap(), before_ut_1.as_slice());
        assert_eq!(info.simp_set(set, &sees123).unwrap().unfold_thms(Name(300)).unwrap(), before_ut_123.as_slice());
        assert_eq!(info.simp_set(set, &sees123).unwrap().unfold().collect::<Vec<_>>(), vec![(Name(300), None)]);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn save_merged_stream_matches_in_memory_byte_for_byte() {
        fn ref_save_merged_bytes(base: Option<&SimpSets>, sets: &FxHashMap<Name, crate::shared::Shared<SimpSet>>, stamp: u64) -> Vec<u8> {
            let (mut recs, mut thms, mut keys, mut tries) = (Vec::new(), Vec::new(), Vec::new(), crate::meta::discr::FlatArrays::default());
            let (mut unfold, mut unfold_thms, mut unfold_names) = (Vec::new(), Vec::new(), Vec::new());
            let (mut chains, mut chain_members, mut origins, mut events, mut dir_events) = (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
            let mut all_names: Vec<Name> = sets.keys().copied().collect();
            if let Some(b) = base {
                for &name in b.sets.keys() {
                    if !sets.contains_key(&name) { all_names.push(name); }
                }
            }
            all_names.sort_unstable();
            for name in all_names {
                let flat = base.and_then(|b| b.get(&name));
                let added = sets.get(&name).map(|s| &**s);
                let flat_len = flat.map_or(0, |f| f.len());
                let chains_start = chains.len() as u32;
                let mut flat_chain_map: Vec<u32> = Vec::new();
                if let Some(f) = flat {
                    flat_chain_map.resize(f.chains.len(), NO_LINK);
                    for (ci, r) in f.chains.iter().enumerate() {
                        let members = &f.chain_members[r.start as usize..(r.start + r.len) as usize];
                        let extended = added.is_some_and(|s| members.first().is_some_and(|m| s.flat_chains.contains_key(m)));
                        if !extended {
                            let new_c = chains.len() as u32 - chains_start;
                            flat_chain_map[ci] = new_c;
                            chains.push(ChainRec { start: chain_members.len() as u32, len: members.len() as u32 });
                            chain_members.extend_from_slice(members);
                        }
                    }
                }
                let added_chain_base = chains.len() as u32 - chains_start;
                if let Some(s) = added {
                    for c in &s.chains {
                        chains.push(ChainRec { start: chain_members.len() as u32, len: c.len() as u32 });
                        chain_members.extend_from_slice(c);
                    }
                }
                let thms_start = thms.len() as u32;
                if let Some(f) = flat {
                    for (i, t) in f.thms.iter().enumerate() {
                        let keys_start = keys.len() as u32;
                        keys.extend_from_slice(&f.keys[t.keys_start as usize..(t.keys_start + t.keys_len) as usize]);
                        let chain = if let Some(&c) = added.and_then(|s| s.flat_chains.get(&(i as u32))) {
                            added_chain_base + c
                        } else if t.chain != NO_LINK {
                            flat_chain_map[t.chain as usize]
                        } else {
                            NO_LINK
                        };
                        thms.push(ThmRec { keys_start, chain, ..*t });
                    }
                }
                if let Some(s) = added {
                    for slot in &s.thms {
                        let t = &slot.thm;
                        let flags = (t.inv as u32 * INV) | (t.post as u32 * POST) | (t.perm as u32 * PERM) | (t.rfl as u32 * RFL);
                        let scope = t.scope.map_or(u32::MAX, |n| n.0);
                        let (keys_start, keys_len) = (keys.len() as u32, t.keys.len() as u32);
                        keys.extend(t.keys.iter().map(|k| k.rec()));
                        let chain = if slot.chain != NO_LINK { added_chain_base + slot.chain } else { NO_LINK };
                        thms.push(ThmRec { origin: t.origin.0, proof: t.proof.0, prio: t.prio, scope, keys_start, keys_len, flags, module: t.module, chain });
                    }
                }
                let total_thms = thms.len() as u32 - thms_start;
                let (p0, p1) = crate::meta::discr::flatten_merged(flat.map(|f| f.pre), added.map(|s| &s.pre), flat_len, &mut tries);
                let (q0, q1) = crate::meta::discr::flatten_merged(flat.map(|f| f.post), added.map(|s| &s.post), flat_len, &mut tries);
                let unfold_start = unfold.len() as u32;
                if let Some(f) = flat { unfold.extend_from_slice(f.unfold); }
                if let Some(s) = added {
                    unfold.extend(s.unfold.iter().map(|u| UnfoldRec { name: u.name, scope: u.scope.map_or(u32::MAX, |s| s.0), module: u.module }));
                }
                let ut_start = unfold_thms.len() as u32;
                let mut ut_entries: Vec<(Name, Vec<(&[Name], u32)>)> = Vec::new();
                if let Some(f) = flat {
                    for x in f.unfold_thms {
                        let slice = &f.unfold_names[x.start as usize..(x.start + x.len) as usize];
                        if let Some(last) = ut_entries.last_mut().filter(|(n, _)| *n == x.name) {
                            last.1.push((slice, x.module));
                        } else {
                            ut_entries.push((x.name, vec![(slice, x.module)]));
                        }
                    }
                }
                if let Some(s) = added && !s.unfold_thms.is_empty() {
                    let mut ut_map: FxHashMap<Name, Vec<(&[Name], u32)>> = ut_entries.into_iter().collect();
                    for (&n, regs) in &s.unfold_thms {
                        let list = ut_map.entry(n).or_default();
                        for (ns, module) in regs { list.push((ns.as_slice(), *module)); }
                    }
                    ut_entries = ut_map.into_iter().collect();
                    ut_entries.sort_unstable_by_key(|(n, _)| *n);
                }
                for (n, regs) in ut_entries {
                    for (ns, module) in regs {
                        unfold_thms.push(UnfoldThms { name: n, start: unfold_names.len() as u32, len: ns.len() as u32, module });
                        unfold_names.extend_from_slice(ns);
                    }
                }
                let origins_start = origins.len() as u32;
                if let Some(f) = flat { origins.extend_from_slice(f.origins); }
                if let Some(s) = added {
                    origins.extend(s.thms.iter().enumerate().map(|(j, slot)| OriginRec { origin: slot.thm.origin, thm: flat_len + j as u32 }));
                }
                origins[origins_start as usize..].sort_unstable_by_key(|r| (r.origin, r.thm));
                let events_start = events.len() as u32;
                let mut ev_list: Vec<(Name, &[DirEvent])> = Vec::new();
                if let Some(f) = flat {
                    for e in f.events {
                        if added.is_some_and(|s| s.events.contains_key(&e.origin)) { continue; }
                        ev_list.push((e.origin, &f.dir_events[e.start as usize..(e.start + e.len) as usize]));
                    }
                }
                if let Some(s) = added {
                    for (&origin, es) in &s.events { ev_list.push((origin, es.as_slice())); }
                }
                ev_list.sort_unstable_by_key(|(n, _)| *n);
                for (origin, es) in ev_list {
                    events.push(EventsRec { origin, start: dir_events.len() as u32, len: es.len() as u32 });
                    dir_events.extend_from_slice(es);
                }
                recs.push(SetRec {
                    name: name.0,
                    thms: [thms_start, total_thms],
                    pre: [p0, p1],
                    post: [q0, q1],
                    unfold: [unfold_start, unfold.len() as u32 - unfold_start],
                    unfold_thms: [ut_start, unfold_thms.len() as u32 - ut_start],
                    chains: [chains_start, chains.len() as u32 - chains_start],
                    origins: [origins_start, total_thms],
                    events: [events_start, events.len() as u32 - events_start],
                });
            }
            let arrays: [&[u8]; 15] = [
                bytemuck::cast_slice(&recs), bytemuck::cast_slice(&thms), bytemuck::cast_slice(&keys),
                bytemuck::cast_slice(&tries.nodes), bytemuck::cast_slice(&tries.vals), bytemuck::cast_slice(&tries.kids), bytemuck::cast_slice(&tries.table),
                bytemuck::cast_slice(&unfold), bytemuck::cast_slice(&unfold_thms), bytemuck::cast_slice(&unfold_names),
                bytemuck::cast_slice(&chains), bytemuck::cast_slice(&chain_members), bytemuck::cast_slice(&origins),
                bytemuck::cast_slice(&events), bytemuck::cast_slice(&dir_events),
            ];
            let mut out = Vec::new();
            out.extend_from_slice(&stamp.to_le_bytes());
            out.extend_from_slice(&SCHEMA.to_le_bytes());
            let mut at = 16 + 8 * arrays.len() as u32;
            for a in arrays {
                out.extend_from_slice(&at.to_le_bytes());
                out.extend_from_slice(&(a.len() as u32).to_le_bytes());
                at += a.len() as u32;
            }
            for a in arrays { out.extend_from_slice(a); }
            out
        }

        let dir = std::env::temp_dir().join(format!("leap-stream-simp-bytes-{}", std::process::id()));
        let _ = std::fs::create_dir_all(&dir);
        let p1 = dir.join("simp-1.bin");
        let p2 = dir.join("simp-2.bin");

        let (set_flat_only, set_merged, set_added_only) = (Name(3), Name(7), Name(11));
        let mk = |origin, proof, inv, prio, post, keys: Vec<Key>, module| SimpThm {
            origin: Name(origin), inv, proof: Name(proof), prio, post, perm: false, rfl: false, scope: None, keys, module,
        };
        let mut info = Info::default();
        let add = |info: &mut Info, set: Name, t: SimpThm| {
            let simp_sets = info.simp_sets.clone();
            let flat = simp_sets.get(&set);
            info.update_simp_set(set, None, t, |s, t| s.add_thm(flat, t));
        };

        // Round 1: populate set_flat_only and set_merged (with >= INDEX_MIN children to trigger hash tables).
        add(&mut info, set_flat_only, mk(50, 500, false, 1000, true, vec![Key::Const(Name(50), 0)], 1));
        for i in 0..24 {
            add(&mut info, set_merged, mk(100 + i, 200 + i, false, 1000, i % 2 == 0, vec![Key::Const(Name(1000 + i), 1), Key::Star], 1));
        }
        // Two chains in flat: one will stay unextended (proof 200), one will be extended (proof 201).
        add(&mut info, set_merged, mk(300, 200, false, 900, true, vec![Key::Const(Name(1000), 1), Key::Star], 2));
        add(&mut info, set_merged, mk(301, 201, false, 900, false, vec![Key::Const(Name(1001), 1), Key::Star], 2));
        // Forward+backward events on origin 105 (flat-only event) and 106 (will be overridden in round 2).
        add(&mut info, set_merged, mk(105, 405, true, 1000, true, vec![Key::Star, Key::Lit(5)], 2));
        add(&mut info, set_merged, mk(106, 406, true, 1000, true, vec![Key::Star, Key::Lit(6)], 2));
        info.update_simp_set(set_merged, None, UnfoldEntry { name: Name(700), scope: None, module: 1, erase: false }, |s, u| s.unfold.push_back(u));
        info.update_simp_set(set_merged, None, (vec![Name(701)], 1), |s, e| s.unfold_thms.entry(Name(700)).or_default().push(e));
        info.update_simp_set(set_merged, None, (vec![Name(702), Name(703)], 2), |s, e| s.unfold_thms.entry(Name(700)).or_default().push(e));
        info.update_simp_set(set_merged, None, (vec![Name(711)], 2), |s, e| s.unfold_thms.entry(Name(710)).or_default().push(e));

        let expected1 = ref_save_merged_bytes(None, &info.simp_data, 77);
        SimpSets::save_merged(None, &info.simp_data, &p1, 77).unwrap();
        assert_eq!(std::fs::read(&p1).unwrap(), expected1);
        info.simp_sets = SimpSets::map(&p1, 77).into();
        info.simp_data = Default::default();

        // Round 2: extend chain 201, add new chain, interleave origins/unfold_thms/events, and create set_added_only.
        add(&mut info, set_merged, mk(302, 201, false, 800, false, vec![Key::Const(Name(1001), 1), Key::Star], 3));
        add(&mut info, set_merged, mk(40, 900, false, 1000, true, vec![Key::Const(Name(1040), 1), Key::Star], 3));
        add(&mut info, set_merged, mk(41, 900, false, 850, true, vec![Key::Const(Name(1040), 1), Key::Star], 4));
        add(&mut info, set_merged, mk(106, 416, false, 1000, true, vec![Key::Star, Key::Lit(6)], 4));
        add(&mut info, set_merged, mk(104, 414, true, 1000, true, vec![Key::Star, Key::Lit(4)], 4));
        info.update_simp_set(set_merged, None, UnfoldEntry { name: Name(705), scope: Some(Name(9)), module: 3, erase: false }, |s, u| s.unfold.push_back(u));
        info.update_simp_set(set_merged, None, (vec![Name(691)], 3), |s, e| s.unfold_thms.entry(Name(690)).or_default().push(e));
        info.update_simp_set(set_merged, None, (vec![Name(704)], 3), |s, e| s.unfold_thms.entry(Name(700)).or_default().push(e));
        info.update_simp_set(set_merged, None, (vec![Name(721)], 4), |s, e| s.unfold_thms.entry(Name(720)).or_default().push(e));
        add(&mut info, set_added_only, mk(800, 801, false, 1000, false, vec![Key::Const(Name(800), 0)], 4));

        let expected2 = ref_save_merged_bytes(Some(&info.simp_sets), &info.simp_data, 77);
        SimpSets::save_merged(Some(&info.simp_sets), &info.simp_data, &p2, 77).unwrap();
        assert_eq!(std::fs::read(&p2).unwrap(), expected2);

        let _ = std::fs::remove_dir_all(&dir);
    }
}

impl Clone for Info {
    fn clone(&self) -> Self {
        Self {
            view: self.view,
            big_lits: self.big_lits.clone(),
            simp_sets: self.simp_sets.clone(),
            simp_data: self.simp_data.clone(),
            saved_simp: self.saved_simp.clone(),
            // Shared by the copies: an entry is found by the identity of the sets it was made from, which no other
            // sets have, whatever thread they are on.
            simp_entries: self.simp_entries.clone(),
            simp_restage_delta: None,
            inst_restage_delta: None,
            simprocs: self.simprocs.clone(),
            lib_entries: self.lib_entries.clone(),
            grind: self.grind.clone(),
            fun_inds: self.fun_inds.clone(),
            red: self.red.clone(),
            instances: self.instances.clone(),
            instance_records: self.instance_records,
            default_instance_records: self.default_instance_records,
            inst_keys: self.inst_keys.clone(),
            added: self.added.clone(),
            namespace_flat: self.namespace_flat.clone(),
            namespace_heads: self.namespace_heads.clone(),
            namespace_links: self.namespace_links.clone(),
            namespace_indexed: self.namespace_indexed,
            source_order: self.source_order.clone(),
            inst_trie: self.inst_trie.clone(),
            inst_view: self.inst_view.clone(),
            inst_private: self.inst_private.clone(),
            scoped_instances: self.scoped_instances.clone(),
            default_instances: self.default_instances.clone(),
            classes: self.classes.clone(),
            structures: self.structures.clone(),
            aux_parent_projections: self.aux_parent_projections.clone(),
            projections: self.projections.clone(),
            matchers: self.matchers.clone(),
            sparse_cases_on: self.sparse_cases_on.clone(),
            congr_kinds: self.congr_kinds.clone(),
            aux_recursors: self.aux_recursors.clone(),
            match_patterns: self.match_patterns.clone(),
            no_confusion: self.no_confusion.clone(),
            elab_as_elim: self.elab_as_elim.clone(),
            elab_without_expected_type: self.elab_without_expected_type.clone(),
            coes: self.coes.clone(),
            coe_decls: self.coe_decls.clone(),
            aliases: self.aliases.clone(),
            protected: self.protected.clone(),
            namespaces: self.namespaces.clone(),
            recursive: self.recursive.clone(),
            structural_rec: self.structural_rec.clone(),
            extra_mod_uses: self.extra_mod_uses.clone(),
            indirect_mod_uses: self.indirect_mod_uses.clone(),
            custom_eliminators: self.custom_eliminators.clone(),
            entry_rank: self.entry_rank.clone(),
            ext_theorems: self.ext_theorems.clone(),
            refl_lemmas: self.refl_lemmas.clone(),
            monotone_lemmas: self.monotone_lemmas.clone(),
            unification_hints: self.unification_hints.clone(),
            congr_thms: self.congr_thms.clone(),
            no_index_keys: self.no_index_keys.clone(),
            defeq: self.defeq.clone(),
            backward_defeq: self.backward_defeq.clone(),
            wf_rec: self.wf_rec.clone(),
            partial_fixpoint: self.partial_fixpoint.clone(),
            // The memo of module views belongs to the run, not to a saved environment.
            views: Default::default(),
            in_lane: self.in_lane,
        }
    }
}

impl Clone for SimpThm {
    fn clone(&self) -> Self {
        Self {
            origin: self.origin.clone(),
            inv: self.inv.clone(),
            proof: self.proof.clone(),
            prio: self.prio.clone(),
            post: self.post.clone(),
            perm: self.perm.clone(),
            rfl: self.rfl.clone(),
            scope: self.scope.clone(),
            keys: self.keys.clone(),
            module: self.module.clone(),
        }
    }
}

impl Clone for SimprocEntry {
    fn clone(&self) -> Self {
        Self {
            name: self.name.clone(),
            set: self.set.clone(),
            post: self.post.clone(),
            keys: self.keys.clone(),
            scope: self.scope.clone(),
            module: self.module.clone(),
        }
    }
}

impl Info {
    /// A declaration-time import view shares immutable metadata and borrows the module-view memo while it is
    /// constructed. The memo belongs to the run, rather than to any saved environment.
    pub(crate) fn clone_module_view(&mut self, names: &Names, modules: &crate::modules::Modules,
        visible: &crate::modules::ModuleSet, instances: usize) -> Self {
        let mut info = self.clone();
        if info.instances.len() > instances { info.instances.truncate(instances); }
        info.views = std::mem::take(&mut self.views);
        info.module_view(names, modules, visible);
        self.views = std::mem::take(&mut info.views);
        info
    }

    /// Go back to `saved`, a clone of this one, keeping the module views built since. `saved` must be a state of the
    /// view this one materializes: its view fields hold its own view's entries, and another view's would bring that
    /// view's instances, attributes and coercions into this one.
    pub(crate) fn restore(&mut self, saved: Self) {
        assert!(saved.view == self.view, "restoring the environment of another module view: entries saved under one view would come back into another");
        let views = std::mem::take(&mut self.views);
        *self = saved;
        self.views = views;
    }
}

#[cfg(test)]
mod lifetime_tests {
    use super::*;

    #[test]
    fn expired_dependency_views_preserve_saved_metadata() {
        let mut expired = View::default();
        expired.aliases.insert(Name(1), vec![(Name(2), 0)]);
        let saved = expired.aliases.clone();
        let mut live = View::default();
        live.aliases.insert(Name(1), vec![(Name(3), 0)]);
        let mut views = Views {
            layers: vec![Some(Box::default()), Some(Box::new(expired)), Some(Box::new(live)), Some(Box::default()), Some(Box::default())],
            bases: FxHashMap::from_iter([(37, 1), (41, 2), (43, 3), (47, 4)]),
            readers: FxHashMap::from_iter([(10, 1), (11, 2), (12, 3)]),
            dependency_chains: vec![(1, [43].into()), (2, [43, 37].into()), (3, [43, 47, 41].into())],
            ..Views::default()
        };
        views.advance(10);
        assert!(views.bases.contains_key(&43));
        assert!(views.layers[4].is_none());
        views.advance(11);
        assert!(views.layers[3].is_none());
        assert!(views.bases.contains_key(&37));
        views.advance(12);
        assert!(!views.bases.contains_key(&37));
        assert!(views.layers[1].is_none());
        assert_eq!(views.layers[views.bases[&41]].as_ref().unwrap().aliases[&Name(1)], vec![(Name(3), 0)]);
        assert_eq!(saved[&Name(1)], vec![(Name(2), 0)]);
    }
}
