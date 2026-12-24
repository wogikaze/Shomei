//! Per-module environments: a declaration of module M sees the constants and entries of M and its import closure,
//! what a build of M sees.
use super::Meta;
use crate::info::ALWAYS;
use crate::env::{Const, Kind, LazyExpr, NestedRecursors, RecRule};
use crate::expr::Expr;
use crate::modules::{Exported, ModuleSet};
use crate::name::Name;

impl crate::info::SeesEntry for Meta {
    fn sees_entry(&self, module: u32, origin: Name) -> bool {
        self.visible_entry(module, origin)
    }
}

impl Meta {
    /// Whether the current declaration sees entries module `m` added.
    #[inline]
    pub fn visible_module(&self, m: u32) -> bool {
        m == ALWAYS || self.visible.as_ref().is_none_or(|v| v.contains(m))
    }
    /// Whether the current declaration sees an entry module `m` added on declaration `n`, which Lean exports only
    /// at the private level when `n` is private (the simp extension's `exportEntry?`).
    #[inline]
    pub fn visible_entry(&self, m: u32, n: Name) -> bool {
        m == ALWAYS || self.visible.as_ref().is_none_or(|v| self.modules.as_ref().expect("modules").sees_entry(v, m, || self.st.names.is_private(n)))
    }
    /// Which constant named `n` the current declaration sees (with `--module-env`, as a build of its module does: maybe
    /// none, or its axiom form) and whether as its axiom form, without decoding it or noting the lookup as `find` does;
    /// a decision that needs the constant's kind reads it from its record.
    #[inline]
    pub(crate) fn seen_form<const KERNEL: bool>(&self, n: Name) -> Option<(usize, bool)> {
        if !KERNEL {
            return self.seen_form_with_kind::<false>(n).map(|(i, _, axiom)| (i, axiom));
        }
        self.seen_form_slow::<KERNEL>(n)
    }

    #[inline]
    pub(crate) fn seen_form_with_kind<const KERNEL: bool>(&self, n: Name) -> Option<(usize, u8, bool)> {
        if !KERNEL {
            let stamp = (
                self.env.revision(),
                self.env.len(),
                self.env.kernel_only_len(),
                self.modules.as_ref().map_or(0, |m| m.seen_stamp()),
                self.visible_constants.as_ref().map_or(0, |v| v.unique_id()),
                (self.exported_lookup as u8) | ((self.view as u8) << 1),
            );
            let mut epoch = self.seen_cache_gen.get();
            if self.seen_cache_stamp.get() != stamp {
                epoch = self.bump_seen_cache(stamp);
            }
            let idx = (n.0.wrapping_mul(0x9E37_79B9) >> 20) as usize;
            let slot = &self.seen_cache[idx];
            let word = slot.get();
            if (word as u32) == n.0 && ((word >> 56) as u8) == epoch {
                let payload = ((word >> 32) as u32) & 0x00FF_FFFF;
                return if payload == 0x00FF_FFFF {
                    None
                } else {
                    Some(((payload >> 4) as usize, ((payload >> 1) & 7) as u8, (payload & 1) != 0))
                };
            }
            return self.seen_form_miss(n, slot, epoch);
        }
        let (i, axiom) = self.seen_form_slow::<KERNEL>(n)?;
        let tag = if axiom { Kind::AXIOM } else { self.env.kind_tag(&self.st, i) };
        Some((i, tag, axiom))
    }

    #[cold]
    #[inline(never)]
    fn bump_seen_cache(&self, stamp: (usize, usize, usize, u64, u64, u8)) -> u8 {
        self.seen_cache_stamp.set(stamp);
        let mut epoch = self.seen_cache_gen.get().wrapping_add(1);
        if epoch == 0 {
            for slot in self.seen_cache.iter() {
                slot.set(0);
            }
            epoch = 1;
        }
        self.seen_cache_gen.set(epoch);
        epoch
    }

    #[inline(never)]
    fn seen_form_miss(&self, n: Name, slot: &std::cell::Cell<u64>, epoch: u8) -> Option<(usize, u8, bool)> {
        match self.seen_form_slow::<false>(n) {
            Some((i, axiom)) => {
                let tag = if axiom { Kind::AXIOM } else { self.env.kind_tag(&self.st, i) };
                if i < ((1 << 20) - 1) {
                    let payload = ((i as u32) << 4) | (((tag & 7) as u32) << 1) | (axiom as u32);
                    slot.set(u64::from(n.0) | (u64::from(payload) << 32) | (u64::from(epoch) << 56));
                }
                Some((i, tag, axiom))
            }
            None => {
                slot.set(u64::from(n.0) | (0x00FF_FFFFu64 << 32) | (u64::from(epoch) << 56));
                None
            }
        }
    }

    #[inline(never)]
    fn seen_form_slow<const KERNEL: bool>(&self, n: Name) -> Option<(usize, bool)> {
        let i = self.env.index_of(n)?;
        if self.is_kernel_only(i) {
            return KERNEL.then_some((i, false));
        }
        let modules = || self.modules.as_ref().expect("modules");
        if self.exported_lookup {
            return match modules().public_form(i, self.visible_constants.as_ref()) {
                Exported::AsIs => Some((i, false)),
                Exported::Axiom => Some((i, true)),
                Exported::Absent => None,
            };
        }
        let axiom = match &self.visible_constants {
            None => false,
            Some(v) => modules().seen_as(v, i, || self.env.kind_tag(&self.st, i) == Kind::AXIOM)?,
        };
        // A definition in the native public scope: its axiom when its module exports it as one.
        if self.view == super::View::Public && !axiom
            && modules().public_form(i, self.visible_constants.as_ref()) == Exported::Axiom
            && self.env.kind_tag(&self.st, i) == Kind::DEFINITION
        {
            return Some((i, true));
        }
        Some((i, axiom))
    }
    /// The `i`-th constant, or its axiom form.
    #[inline]
    pub(crate) fn materialized(&self, i: usize, axiom: bool) -> &crate::env::Const {
        let c = self.env.at(&self.st, i);
        if !axiom { return c; }
        self.modules.as_ref().expect("modules").axiom_form(i, c).expect("an axiom export's constant")
    }

    /// Mark the installation of the asynchronous theorem `n` as one whose `commitConst` was never reached.
    pub(crate) fn abandon_commit(&mut self, n: crate::name::Name) {
        let i = self.env.index_of(n).expect("the abandoned theorem's installation");
        self.env.mark_commit_abandoned(i);
    }
    /// Whether installation `i` is an asynchronous theorem whose `commitConst` was never reached.
    pub(crate) fn is_commit_abandoned(&self, i: usize) -> bool {
        self.env.is_commit_abandoned(i)
    }
    /// The declaring module adds only `Declaration.getNames` to its elaboration environment. After import, its
    /// private module data brings the other kernel constants into the elaboration environment as well.
    pub(crate) fn is_kernel_only(&self, i: usize) -> bool {
        self.env.is_kernel_only(i)
            && self.modules.as_ref().is_none_or(|modules| modules.current == Some(modules.of_const(i)))
    }
    /// The modules the current declaration sees (after `enter_module`), each with whether it sees the module's private
    /// part: Lean code run for it sees their entries at that level.
    pub fn module_view(&self) -> Vec<(Name, bool)> {
        self.modules.as_ref().expect("modules").view(self.visible.as_ref().expect("module_view before enter_module"))
    }
    /// [`Meta::module_view`] in the order of the current module's imports (`Modules::import_order`).
    pub fn module_import_order(&self) -> Vec<(Name, bool)> {
        let modules = self.modules.as_ref().expect("modules");
        modules.import_order(modules.current.expect("module_import_order before enter_module"), self.visible.as_ref().expect("module_import_order before enter_module"))
    }
    /// The well-founded-recursion equation information of function `n` (Lean's `WF.eqnInfoExt`), if it has some.
    pub fn wf_eqn_info(&self, n: Name) -> Option<&crate::env::WfEqnInfo> {
        self.env.wf_get(&self.st, n)
    }
    /// The structural-recursion equation information of function `n` (Lean's `Structural.eqnInfoExt`), if it has some.
    pub fn structural_eqn_info(&self, n: Name) -> Option<&crate::env::StructuralEqnInfo> {
        self.env.structural_get(&self.st, n)
    }
    /// Lean's `hasExposedBody`: whether `n` has its value in the current environment's public view.
    pub fn has_exposed_body(&self, n: Name) -> bool {
        if let Some(entry) = self.aux.entry(n) {
            self.find_aux(entry);
            return entry.get(self.is_export_module()).is_some_and(|c| c.has_value());
        }
        if self.modules.as_ref().is_some_and(|ms| ms.current.is_some_and(|c| !ms.is_module(c))) {
            return self.find(n).is_some_and(|c| c.has_value());
        }
        let Some((i, c)) = self.env.get_indexed(&self.st, n) else { return false };
        c.has_value() && self.modules.as_ref().expect("the snapshot's modules").exposed(i, self.visible_constants.as_ref())
    }
    /// Lean's `env.isExporting`, which only a `module` file's environment takes on (`setExporting`): its public scope
    /// sees the public environment.
    pub fn public_scope(&self) -> bool {
        self.exporting && self.is_export_module()
    }

    pub(super) fn is_export_module(&self) -> bool {
        self.modules.as_ref().is_some_and(|ms| ms.current.is_some_and(|c| ms.is_module(c)))
    }
    /// Lean's `getDefaultInstances`: the default instances of `class` with their priorities, oldest first; in the
    /// public scope only those the public environment has, so that a privately imported one does not leak into it.
    pub fn default_instances(&self, class: Name) -> Vec<(Name, u32)> {
        let defs = self.info.default_instances_of(class);
        if self.public_scope() {
            defs.into_iter().filter(|&(n, _)| self.contains_public(n)).collect()
        } else {
            defs
        }
    }
    /// Lean's `contains` in the public environment: an axiom export exists even without an exposed body. A
    /// constant the current declaration added (not indexed until it ends) is public unless private, as `addDecl`
    /// exports it.
    pub fn contains_public(&self, n: Name) -> bool {
        if !self.contains(n) {
            return false;
        }
        if let Some(entry) = self.aux.entry(n) {
            return entry.get(self.is_export_module()).is_some();
        }
        if self.modules.as_ref().is_some_and(|ms| ms.current.is_some_and(|c| !ms.is_module(c))) { return true; }
        let Some(i) = self.env.index_of(n) else { return !self.st.names.is_private(n) };
        self.modules.as_ref().expect("the snapshot's modules").contains_public(i, self.visible_constants.as_ref())
    }
    /// Add a constant the elaboration of a command made (Lean's `addDecl`), for the rest of the run: its terms are
    /// persisted, `find` sees it at once, and with the snapshot's modules it is a constant of the current module,
    /// which importers not seeing that module's private part see as `export` says.
    /// Lean's `addDecl` of an inductive block (its types and constructors, `Kind::Induct`'s flags placeholders): the
    /// kernel checks it at once, and its types with the kernel's flags, its constructors and the kernel's recursors
    /// (their binders named as Lean's kernel names them) are added as `add_const` adds constants. Errs without a
    /// kernel, and with the kernel's error.
    /// The module's constants before the block are declared first, as Lean's `addDecl` has checked them at their
    /// commands.
    pub fn declare_inductive(&mut self, block: &[Const], nested: NestedRecursors) -> Result<(), String> {
        let mut names = rustc_hash::FxHashSet::default();
        for c in block {
            if !names.insert(c.name) || self.find(c.name).is_some() {
                return Err(format!("(kernel) constant has already been declared '{}'", self.st.names.display(c.name)));
            }
        }
        self.select_kernel_branch();
        let Some(kernel) = self.kernel.as_mut() else {
            self.kernel_missed = true;
            return Err("no kernel".into());
        };
        let before: Vec<Const> = self.kernel_pending.iter().filter_map(|&n| self.env.get(&self.st, n).cloned()).collect();
        kernel.check(&self.st, &self.env, &before.iter().collect::<Vec<_>>())?;
        // Raw inductive blocks take addDecl’s synchronous path and retain their kernel form in the export.
        let mut checked = kernel.inductive(&mut self.st, &self.env, block)?;
        self.name_inductive_recursors(&mut checked)?;
        for c in checked {
            let kernel_only = nested == NestedRecursors::Kernel && matches!(c.kind, Kind::Rec { .. })
                && !block.iter().any(|decl| matches!(decl.kind, Kind::Induct { .. })
                    && self.st.names.find_str(decl.name, "rec") == Some(c.name));
            let i = self.env.len();
            self.add_const(c, if kernel_only { Exported::Absent } else { Exported::AsIs });
            if kernel_only {
                self.env.mark_kernel_only(i);
            }
        }
        self.kernel_pending.clear();
        Ok(())
    }
    pub fn add_const(&mut self, c: Const, export: Exported) {
        self.add_const_inner(c, export, None);
    }
    /// Add a refused preliminary constant for elaboration while recording `held` as the kernel's replacement axiom.
    pub fn add_const_with_held(&mut self, c: Const, export: Exported, held: Const) {
        self.add_const_inner(c, export, Some(held));
    }
    fn add_const_inner(&mut self, c: Const, export: Exported, held: Option<Const>) {
        self.environment_generation += 1;
        let kind = match c.kind {
            Kind::Def { value, hints, all, partial } => {
                let value = self.st.persist(value).expect("the persistent segment is full");
                Kind::Def { value, hints, all, partial }
            }
            Kind::Thm { value, all } => {
                let value = if let Some(e) = value.get_ready() {
                    LazyExpr::ready(self.st.persist(e).expect("the persistent segment is full"))
                } else {
                    value
                };
                Kind::Thm { value, all }
            }
            Kind::Opaque { value, all } => {
                let value = self.st.persist(value).expect("the persistent segment is full");
                Kind::Opaque { value, all }
            }
            Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } => {
                let rules = rules.into_iter().map(|r| RecRule { rhs: self.st.persist(r.rhs).expect("the persistent segment is full"), ..r }).collect();
                Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k }
            }
            k => k,
        };
        let ty = self.st.persist(c.ty).expect("the persistent segment is full");
        let c = Const { ty, kind, ..c };
        // A recursive function's provisional axiom lives in the declaration overlay. Publishing its
        // definition must replace that lookup too, while earlier checkpoints retain their axiom.
        if self.aux.entry(c.name).is_some() {
            self.aux.push(c.clone(), export);
        }
        if self.kernel.is_some() {
            self.kernel_pending.push(c.name);
        }
        // A name a module outside this one's import closure also defines (Lean allows that): both constants kept. So
        // too a constant of an environment the Lean code the engine works for went back from, which other environments
        // still have (`branch_view`).
        let i = match self.env.index_of(c.name) {
            Some(_) if self.branch_hides(c.name) => self.env.push_repeated(c.clone()),
            Some(j) if !self.sees_const(j) => {
                self.env.push_repeated(c.clone())
            }
            _ => self.env.push(c.clone()),
        };
        if self.environment_limit != usize::MAX { self.environment_limit = self.env.len(); }
        if let Some(modules) = &mut self.modules {
            let m = modules.current.expect("add_const outside a module");
            modules.push_const(m, i, &c, export);
        }
        self.branch_take_up(c.name);
        if let Some(kernel) = &mut self.kernel {
            match held {
                Some(mut axiom) => {
                    axiom.ty = self.st.persist(axiom.ty).expect("the persistent segment is full");
                    kernel.published_held(&self.st, &self.env, i, axiom);
                }
                None => kernel.published(&self.st, &self.env, i),
            }
        }
    }
    /// `c`, the module's checked constant of its name, in place of the installation the module's elaboration had
    /// (a refused declaration's preliminary constant): the modules after it see `c`.
    pub fn install_checked_const(&mut self, c: Const) {
        let old = self.env.index_of(c.name).expect("the module's constant of the name");
        let i = self.env.push_repeated(c.clone());
        self.env.unlist(c.name, |j| j != old);
        if let Some(modules) = &mut self.modules {
            modules.replace_const(old, i, &c);
        }
        self.environment_generation += 1;
    }
    /// Result of validating a stand-in module's adoption of an already-installed constant from its import closure.
    ///
    /// Separates duplicate realization identity (`Def`/`Opaque`/`Thm`), stock `subsumesInfo` (`(Axiom, Thm)` and
    /// `isPropCheap`-guarded `(Axiom, Axiom)`), and private/public view safety so an unchecked incoming proof/body is
    /// never serialized or installed and a private body is never exposed through a weaker export.
    pub(crate) fn check_stand_in_adoption(
        &self,
        m: u32,
        loaded: &ModuleSet,
        visible: &ModuleSet,
        c: &Const,
        export: Exported,
        replay: bool,
    ) -> Result<Option<StandInAdoption>, String> {
        let Some(i) = self.loaded_copy_in(m, loaded, visible, c.name) else {
            return Ok(None);
        };
        let modules = self.modules.as_ref().expect("check_stand_in_adoption requires modules");
        let name = self.st.names.display(c.name);
        let owner = modules.of_const(i);
        if owner == m {
            return Err(format!("stand-in declares duplicate constant '{name}'"));
        }
        let k = self.env.at(&self.st, i);
        let mut seen = rustc_hash::FxHashSet::default();
        if c.name != k.name || c.lparams != k.lparams || !alpha_eq(&self.st, c.ty, k.ty, &mut seen) {
            return Err(format!("stand-in adoption mismatch for '{name}': signature differs from imported declaration"));
        }
        let is_module = modules.is_module(m);
        let seen_in_m = modules.seen_as(visible, i, || matches!(k.kind, Kind::Axiom));
        let effective = match (&c.kind, &k.kind) {
            (
                Kind::Def { value: a, hints: h, all: x, partial: p },
                Kind::Def { value: b, hints: g, all: y, partial: q },
            ) => {
                if c.unsafe_ != k.unsafe_ || h != g || x != y || p != q || !alpha_eq(&self.st, *a, *b, &mut seen) {
                    return Err(format!("stand-in adoption mismatch for '{name}': definition differs from imported declaration"));
                }
                export
            }
            (Kind::Opaque { value: a, all: x }, Kind::Opaque { value: b, all: y }) => {
                if c.unsafe_ != k.unsafe_ || x != y || !alpha_eq(&self.st, *a, *b, &mut seen) {
                    return Err(format!("stand-in adoption mismatch for '{name}': opaque definition differs from imported declaration"));
                }
                export
            }
            (Kind::Thm { value: a, all: x }, Kind::Thm { value: b, all: y }) => {
                if c.unsafe_ != k.unsafe_ || x != y {
                    return Err(format!("stand-in adoption mismatch for '{name}': theorem block or safety differs from imported declaration"));
                }
                let already_exposed = seen_in_m == Some(false) || modules.exported_as_is_in(loaded, i);
                let needs_same_proof = replay || (is_module && export == Exported::AsIs && !already_exposed);
                if needs_same_proof {
                    let c_val = self.env.thm_value(&self.st, a);
                    let k_val = self.env.thm_value(&self.st, b);
                    if !alpha_eq(&self.st, c_val, k_val, &mut seen) {
                        return Err(format!(
                            "stand-in adoption mismatch for '{name}': cannot {} unverified theorem proof",
                            if replay { "replay" } else { "expose" }
                        ));
                    }
                }
                export
            }
            // Stock `subsumesInfo` (`Lean/Environment.lean:2639`): directional — installed `Thm` subsumes incoming
            // `Axiom` (`k.all == [c.name] && !c.unsafe_`), never the reverse. Clamp export to at most `Exported::Axiom`
            // so a weaker `Axiom` export can never expose `k`'s theorem body in a `module` file.
            (Kind::Axiom, Kind::Thm { .. }) => {
                if c.unsafe_ || k.unsafe_ || k.all() != [c.name] {
                    return Err(format!("stand-in adoption mismatch for '{name}': imported theorem does not subsume axiom"));
                }
                let eff = match export {
                    Exported::Absent => Exported::Absent,
                    Exported::Axiom | Exported::AsIs => Exported::Axiom,
                };
                if replay && is_module && eff != export {
                    return Err(format!("stand-in adoption mismatch for '{name}': stale axiom export would expose theorem body"));
                }
                eff
            }
            // Stock `subsumesInfo` (`Lean/Environment.lean:2640-2647`): merge `(Axiom, Axiom)` only for `isPropCheap`
            // types, never general non-Prop axiom pairs.
            (Kind::Axiom, Kind::Axiom) => {
                if c.unsafe_ != k.unsafe_ || !self.is_prop_cheap_in(m, loaded, visible, k.ty) {
                    return Err(format!("stand-in adoption mismatch for '{name}': non-Prop or mismatched axiom pair cannot be merged"));
                }
                export
            }
            _ => {
                return Err(format!("stand-in adoption mismatch for '{name}': incompatible declaration kinds"));
            }
        };
        Ok(Some(StandInAdoption { index: i, installed: k.clone(), export: effective }))
    }

    /// Validate and adopt an already-installed constant from the current module's import closure for a stand-in
    /// (`replay == false` at conversion, `replay == true` at artifact restore). Returns `Ok(None)` when no loaded
    /// import declares `c.name`, `Ok(Some(adoption))` when adopted cleanly, or `Err(reason)` with zero mutation.
    pub(crate) fn adopt_stand_in_const(&mut self, c: &Const, export: Exported, replay: bool) -> Result<Option<StandInAdoption>, String> {
        let Some(modules) = self.modules.as_ref() else { return Ok(None) };
        let m = modules.current.expect("adopt_stand_in_const outside a module");
        let loaded = self.loaded.clone().unwrap_or_else(|| modules.loaded(m));
        let visible = self.visible.clone().unwrap_or_else(|| modules.visible(m));
        let Some(adoption) = self.check_stand_in_adoption(m, &loaded, &visible, c, export, replay)? else {
            return Ok(None);
        };
        let modules = self.modules.as_mut().expect("modules");
        modules.adopt(m, adoption.index, &adoption.installed, adoption.export);
        self.env.point(adoption.index);
        self.environment_generation += 1;
        Ok(Some(adoption))
    }

    /// Whether `c` matches the loaded environment constant at index `i` closely enough to be adopted
    /// (`subsumesInfo`: same universe parameters, safety, kind, value, and alpha-equivalent type).
    pub fn can_adopt_const_at(&mut self, i: usize, c: &Const) -> bool {
        let k = self.env.at(&self.st, i).clone();
        let st = &mut self.st;
        let mut persist = |e: Expr| st.persist(e).expect("the persistent segment is full");
        let same_value = match (&c.kind, &k.kind) {
            (Kind::Thm { all: x, .. }, Kind::Thm { all: y, .. }) => x == y,
            (Kind::Axiom, Kind::Axiom) => true,
            (Kind::Def { value: a, hints: h, all: x, partial: p }, Kind::Def { value: b, hints: g, all: y, partial: q }) => h == g && x == y && p == q && persist(*a) == *b,
            (Kind::Opaque { value: a, all: x }, Kind::Opaque { value: b, all: y }) => x == y && persist(*a) == *b,
            _ => false,
        };
        // `subsumesInfo`: the types `==`, which is alpha equivalence (binder names aside).
        let ty = persist(c.ty);
        same_value && c.lparams == k.lparams && c.unsafe_ == k.unsafe_ && alpha_eq(&self.st, ty, k.ty, &mut rustc_hash::FxHashSet::default())
    }
    /// Take up `c`, a constant the current module realizes, as the environment's constant of its name when a module
    /// its environment has added an identical one (Lean merges such realizations on import), exported as `export`:
    /// whether it did. Identical as Lean's `subsumesInfo` has it: the same universe parameters and kind, types
    /// alpha-equivalent, and the same value but for a theorem's.
    pub fn adopt_const(&mut self, c: &Const, export: Exported) -> bool {
        let Some(i) = self.loaded_copy(c.name) else { return false };
        if !self.can_adopt_const_at(i, c) {
            return false;
        }
        let k = self.env.at(&self.st, i).clone();
        let Some(modules) = &mut self.modules else { return false };
        let m = modules.current.expect("adopt_const outside a module");
        modules.adopt(m, i, &k, export);
        self.env.point(i);
        self.environment_generation += 1;
        true
    }
    /// A file build's measurement on stand-ins: adopt the constant of `c`'s name that a stock stand-in module realized
    /// when `c` equals it up to binder names (universe parameters, safety and kind the same; the types, and the
    /// values but a theorem's, alpha-equivalent). False when no stand-in made it or they differ.
    pub fn adopt_stand_in_realization(&mut self, c: &Const, export: Exported) -> bool {
        let Some(i) = self.loaded_copy(c.name) else { return false };
        let k = self.env.at(&self.st, i).clone();
        let Some(modules) = &self.modules else { return false };
        if !modules.is_stand_in(modules.of_const(i)) || c.lparams != k.lparams || c.unsafe_ != k.unsafe_ {
            return false;
        }
        let mut seen = rustc_hash::FxHashSet::default();
        let ty = self.st.persist(c.ty).expect("the persistent segment is full");
        if !alpha_eq(&self.st, ty, k.ty, &mut seen) {
            return false;
        }
        let same = match (&c.kind, &k.kind) {
            (Kind::Thm { all: x, .. }, Kind::Thm { all: y, .. }) => x == y,
            (Kind::Axiom, Kind::Axiom) => true,
            (Kind::Def { value: a, hints: h, all: x, partial: p }, Kind::Def { value: b, hints: g, all: y, partial: q }) => {
                let a = self.st.persist(*a).expect("the persistent segment is full");
                h == g && x == y && p == q && alpha_eq(&self.st, a, *b, &mut seen)
            }
            _ => false,
        };
        if !same {
            return false;
        }
        let modules = self.modules.as_mut().expect("modules");
        let m = modules.current.expect("adopt outside a module");
        modules.adopt(m, i, &k, export);
        self.env.point(i);
        self.environment_generation += 1;
        true
    }
    /// Take up a record of `TermElab.lean meta` (an attribute, an instance, reducibility, …) that the current
    /// module adds (Lean's `modifyEnv` on an extension), for the rest of the run: in force at once, with the caches
    /// built on instances dropped.
    pub fn add_entry(&mut self, r: &crate::record::Record) {
        self.log_entry(r);
        self.add_logged_entry(self.record_layer, r);
    }
    /// Log record `r` for the meta layer's states of the current module (`crate::elab::lean_meta::log_record`) in
    /// the current layer, which has taken an entry once a Lean layer: Lean code sees its entries from now on, as
    /// Lean's `modifyEnv` on an extension puts them in the environment it makes.
    pub fn log_entry(&mut self, r: &crate::record::Record) -> crate::record::RecordLayer {
        let (names, modules) = (&self.st.names, self.modules.as_ref());
        crate::elab::lean_meta::log_record(|| {
            let modules = modules.expect("log_entry outside a module");
            names.display(modules.name(modules.current.expect("log_entry outside a module"))).to_string()
        }, r, self.record_layer);
        if self.record_layer != crate::record::MODULE_LAYER {
            self.layer_used = true;
        }
        self.record_layer
    }
    /// `add_entry` of a record `log_entry` logged: in force for the rest of the run.
    pub fn add_logged_entry(&mut self, layer: crate::record::RecordLayer, r: &crate::record::Record) {
        if let Some(added) = self.overlay_entries.last_mut() {
            added.push((layer, r.clone()));
        }
        self.take_entry(layer, r);
    }
    /// `add_entry` of a record whose entry Lean's extension state already holds (Lean code made it): in force
    /// natively, and not logged for the meta layer's states.
    pub fn add_held_entry(&mut self, r: &crate::record::Record) {
        self.take_entry(self.record_layer, r);
    }
    /// `add_held_entry` of a record of a finished module being installed. Its `extraModUses` entry is left out:
    /// only the module itself reads it while it is elaborated, as an import's state starts empty
    /// (`addImportedFn _ := {}`).
    pub fn install_entry(&mut self, r: &crate::record::Record) {
        if !matches!(r, crate::record::Record::ExtraModUse { .. }) {
            self.add_held_entry(r);
        }
    }
    /// Record `r` in force (`add_held_entry`), whatever layer takes it.
    pub(crate) fn apply_entry(&mut self, r: &crate::record::Record) {
        self.environment_generation += 1;
        let module = self.modules.as_ref().and_then(|m| m.current).expect("add_entry outside a module");
        crate::elab::lean_meta::note_record(&self.st.names, r);
        let rebuild = matches!(r, crate::record::Record::Instance { .. }) && self.local.local_count != 0;
        if rebuild {
            self.clear_local_instance_suffix();
        }
        let red_before = self.info.red.version();
        let first = self.info.instances.len();
        if self.info.add_record(&mut self.st.names, r, module) {
            if self.restore_view_only {
                self.prepare_instance_indexes();
            } else {
                for index in first..self.info.instances.len() {
                    self.index_instance_registration(index as u32);
                }
                self.extend_instance_view(first, rebuild);
            }
            self.registered_view(r);
        }
        // Instance answers and candidates kept across declarations were found under the reducibility settings in force.
        if let crate::record::Record::Reducibility { name, status, scope } = r {
            if scope.is_none() && crate::core::Core::module_of(self, *name).is_some() {
                self.info.red.add_extra(None, *name, crate::info::Red::from_record(status));
            }
            // An answer found before the constant existed is still valid; others may have unfolded it, or not.
            match self.env.index_of(*name) {
                Some(i) if self.xcache.red_version == red_before => self.xcache.keep_older_than(i),
                _ => self.xcache.clear_answers(),
            }
            self.xcache.red_version = self.info.red.version();
            self.xcands.clear();
            self.synth.clear_scope_caches();
            self.synth.change_view(self.info.red.version());
        }
        if matches!(r, crate::record::Record::UnificationHint { .. }) {
            self.unification_hints_changed();
        }
    }

    /// Apply the records of an entry of Lean code's environment (`enter_entries`): those that add to the simp sets as
    /// an earlier entry that added the same to the same sets made them (`Info::entered_simp`), the others one by one.
    pub(crate) fn apply_entered_records(
        &mut self,
        simp: &std::sync::Arc<[crate::record::Record]>,
        defeq_tags: &std::sync::Arc<[(bool, Name)]>,
        other: &[crate::record::Record],
    ) {
        if !simp.is_empty() || !defeq_tags.is_empty() {
            let from = self.info.simp_identity();
            let entered = self.info.entered_simp(simp, defeq_tags);
            self.info.enter_simp(true);
            if !entered {
                if !simp.is_empty() {
                    let module = self.modules.as_ref().and_then(|m| m.current).expect("add_entry outside a module");
                    for r in simp.iter() {
                        self.info.add_record(&mut self.st.names, r, module);
                    }
                }
                for &(backward, name) in defeq_tags.iter() {
                    if backward {
                        self.info.backward_defeq.insert(name);
                    } else {
                        self.info.defeq.insert(name);
                    }
                }
                self.info.keep_entered_simp(from, simp.clone(), defeq_tags.clone());
            }
            self.entries_changed();
            self.info.enter_simp(false);
        }
        for r in other {
            self.apply_entry(r);
        }
    }

    pub(crate) fn reducibility_view_changed(&mut self) {
        self.xcache.clear_answers();
        self.xcache.red_version = self.info.red.version();
        self.xcands.clear();
        self.synth.clear_scope_caches();
        self.synth.change_view(self.info.red.version());
    }
    /// The constant named `n` loaded in module `m`'s import closure `loaded` (preferring one visible whole in
    /// `visible`, then visible as axiom, then any loaded copy, breaking multi-copy ties by `m`'s import rank).
    pub(crate) fn loaded_copy_in(&self, m: u32, loaded: &ModuleSet, visible: &ModuleSet, n: Name) -> Option<usize> {
        let modules = self.modules.as_ref()?;
        let i = self.env.index_of(n)?;
        if let Some(copies) = self.env.copies(n) {
            let loaded_copies: Vec<usize> = copies.iter().map(|&j| j as usize)
                .filter(|&j| loaded.contains(modules.of_const(j)))
                .collect();
            if loaded_copies.len() <= 1 {
                return loaded_copies.into_iter().next();
            }
            let rank = modules.import_rank(m);
            let ranked = |j: usize| rank.get(modules.of_const(j) as usize).map_or(0, |&r| r.wrapping_add(1));
            let score = |j: usize| {
                let vis_tier = match modules.seen_as(visible, j, || false) {
                    Some(false) => 2u8,
                    Some(true) => 1u8,
                    None => 0u8,
                };
                (vis_tier, ranked(j))
            };
            loaded_copies.into_iter().max_by_key(|&j| score(j))
        } else if loaded.contains(modules.of_const(i)) {
            Some(i)
        } else {
            None
        }
    }

    /// The constant named `n` the current module's environment has, of a module in its whole import closure or the
    /// module itself (Lean's import loads them all, its realizations found there): the one it resolves `n` to when
    /// that one, else the one latest in its import order.
    pub fn loaded_copy(&self, n: Name) -> Option<usize> {
        let i = self.env.index_of(n)?;
        if self.loads_const(i) {
            return Some(i);
        }
        let ms = self.modules.as_ref();
        let ranked = |j: usize| ms.and_then(|ms| self.import_rank.get(ms.of_const(j) as usize)).map_or(0, |&r| r.wrapping_add(1));
        self.env.copies(n)?.iter().map(|&j| j as usize).filter(|&j| self.loads_const(j)).max_by_key(|&j| ranked(j))
    }
    /// Whether the module loads module `m`'s data.
    pub(crate) fn loads_module_data(&self, m: u32) -> bool {
        self.loaded.as_ref().is_none_or(|l| l.contains(m))
    }
    /// Whether `name` is currently installed as a declaration owned by the current module (as opposed to an
    /// imported constant adopted via [`Meta::adopt_const`] or [`Meta::adopt_stand_in_realization`]).
    pub(crate) fn is_own_const(&self, name: Name) -> bool {
        let Some(ms) = self.modules.as_ref() else { return true };
        let Some(cur) = ms.current else { return true };
        let Some(i) = self.env.index_of(name) else { return true };
        ms.of_const(i) == cur
    }
    /// Whether the current module's environment loads the environment's `i`-th constant (its module is in the
    /// module's import closure, or it is the module's own).
    pub(crate) fn loads_const(&self, i: usize) -> bool {
        match (&self.modules, &self.loaded) {
            (Some(ms), Some(l)) => l.contains(ms.of_const(i)),
            _ => true,
        }
    }
    /// Whether a constant named `n` is in the current module's import closure or the module itself.
    pub fn sees_name(&self, n: Name) -> bool {
        self.env.index_of(n).is_some_and(|i| self.sees_const(i))
    }
    /// Whether the current module sees the `i`-th constant's module (every constant without modules).
    fn sees_const(&self, i: usize) -> bool {
        match (&self.modules, &self.visible_constants) {
            (Some(ms), Some(v)) => v.contains(ms.of_const(i)),
            _ => true,
        }
    }

    /// Elaborate the following declarations as declarations of `module`: see only its import closure and itself.
    /// Cross-declaration results that depend on what is visible (instance answers and candidates) are dropped.
    pub fn enter_module(&mut self, module: Name) {
        // No environment layer of an earlier module can be selected again: its journals' entries, taken in that
        // module's view, are settled before the view changes.
        self.settle_record_layers();
        self.root_kernels.close();
        self.entries_changed();
        let modules = self.modules.as_mut().expect("enter_module without the snapshot's modules");
        let m = modules.index(module).unwrap_or_else(|| panic!("module {} not in the environment", self.st.names.display(module)));
        modules.current = Some(m);
        self.kernel_pending.clear();
        let rank = modules.import_rank(m);
        let visible = modules.visible(m);
        // Instance answers and candidates and constant instantiations start empty in each module: a module's count
        // depends on its own source and imports, not on the modules a lane elaborated before it (ideas/heartbeats.md,
        // rule 6).
        self.import_rank = rank.into();
        self.xcache.clear_answers();
        self.xcands.clear();
        self.lasting.begin_module();
        self.hb.units = crate::units::cost();
        self.hb.remainder = 0;
        // Each name more than one module defines: the constant this module sees, through its own module or a module
        // that adopted it (`Modules::seen_as`), never another module's. Lean's import adds the modules in import order
        // and a copy replaces an earlier one it subsumes: a copy seen whole replaces its axiom view (`subsumesInfo`),
        // and of equal forms the one latest in the import order stands, whatever order the build loaded them in.
        let ranked = |i: usize| self.import_rank.get(modules.of_const(i) as usize).map_or(0, |&r| r.wrapping_add(1));
        let repeated: Vec<usize> = self.env.repeated()
            .filter_map(|(_, is)| {
                let latest = |whole: bool| is.iter().map(|&i| i as usize)
                    .filter(|&i| modules.seen_as(&visible, i, || false).is_some_and(|axiom| !axiom || !whole))
                    .max_by_key(|&i| ranked(i));
                latest(true).or_else(|| latest(false))
            })
            .collect();
        for i in repeated {
            self.env.point(i);
        }
        self.import_revision = Some((self.env.revision(), self.env.len()));
        self.loaded = Some(modules.loaded(m));
        if !self.restore_view_only && self.visible.as_ref() == Some(&visible) {
            self.xcache.red_version = self.info.red.version();
            return;
        }
        self.restore_view_only = false;
        // The view is over the environment's instances: the scope's local ones go first, and the next declaration
        // sets its own.
        self.clear_local_instance_suffix();
        let modules = self.modules.as_ref().expect("modules");
        self.import_all_modules = modules.view(&visible).into_iter()
            .filter_map(|(n, _)| (n != module && visible.private(modules.index(n).expect("visible module"))).then_some(n)).collect();
        self.info.module_view_with_rank(&self.st.names, modules, &visible, Some(&self.import_rank), true);
        self.xcache.red_version = self.info.red.version();
        self.environment_generation += 1;
        self.visible_constants = Some(visible.clone());
        self.visible = Some(visible);
        self.initialize_instance_view();
        self.synth.view = 0;
        self.synth.change_view(m);
    }

    /// Lightweight `enter_module` for `.olean` stand-in conversion (`driver::enter_stand_in`): sets up module
    /// identity, visibility, import ranks, and repeated-constant pointers without building the full elaboration
    /// `info.views` / `inst_trie` / `synth` state. Call [`Self::ensure_stand_in_elaboration_view`] lazily only when
    /// a stand-in module actually runs `MetaM` (`no_index` simp keys) or realizes `sparse_cases_on`.
    pub fn enter_module_for_stand_in(&mut self, module: Name) {
        self.settle_record_layers();
        self.root_kernels.close();
        self.entries_changed();
        let modules = self.modules.as_mut().expect("enter_module_for_stand_in without the snapshot's modules");
        let m = modules.index(module).unwrap_or_else(|| panic!("module {} not in the environment", self.st.names.display(module)));
        modules.current = Some(m);
        self.kernel_pending.clear();
        let rank = modules.import_rank(m);
        let visible = modules.visible(m);
        self.import_rank = rank.into();
        self.xcache.clear_answers();
        self.xcands.clear();
        self.lasting.begin_module();
        self.hb.units = crate::units::cost();
        self.hb.remainder = 0;
        let ranked = |i: usize| self.import_rank.get(modules.of_const(i) as usize).map_or(0, |&r| r.wrapping_add(1));
        let repeated: Vec<usize> = self.env.repeated()
            .filter_map(|(_, is)| {
                let latest = |whole: bool| is.iter().map(|&i| i as usize)
                    .filter(|&i| modules.seen_as(&visible, i, || false).is_some_and(|axiom| !axiom || !whole))
                    .max_by_key(|&i| ranked(i));
                latest(true).or_else(|| latest(false))
            })
            .collect();
        for i in repeated {
            self.env.point(i);
        }
        self.import_revision = Some((self.env.revision(), self.env.len()));
        self.loaded = Some(modules.loaded(m));
        self.clear_local_instance_suffix();
        self.environment_generation += 1;
        self.visible_constants = Some(visible.clone());
        self.visible = Some(visible);
        self.restore_view_only = true;
    }

    /// Complete the elaboration view setup skipped by [`Self::enter_module_for_stand_in`] when a stand-in module
    /// needs `MetaM` (`no_index` simp keys) or `sparse_cases_on` realization.
    pub fn ensure_stand_in_elaboration_view(&mut self) {
        if !self.restore_view_only {
            return;
        }
        let Some((m, module, visible)) = self.modules.as_ref().and_then(|modules| {
            let m = modules.current?;
            let visible = self.visible.clone().unwrap_or_else(|| modules.visible(m));
            Some((m, modules.name(m), visible))
        }) else { return };
        self.restore_view_only = false;
        self.clear_local_instance_suffix();
        let modules = self.modules.as_ref().expect("modules");
        self.import_all_modules = modules.view(&visible).into_iter()
            .filter_map(|(n, _)| (n != module && visible.private(modules.index(n).expect("visible module"))).then_some(n)).collect();
        self.info.module_view_with_rank(&self.st.names, modules, &visible, Some(&self.import_rank), true);
        self.xcache.red_version = self.info.red.version();
        self.environment_generation += 1;
        self.visible_constants = Some(visible.clone());
        self.visible = Some(visible);
        self.initialize_instance_view();
        self.synth.view = 0;
        self.synth.change_view(m);
    }

    /// Lightweight `enter_module` used when the build zygote restores a finished artifact: updates
    /// `modules.current`, `loaded`, `visible`, and warms `info.views.project_views` for forked lanes,
    /// while skipping elaboration-only work (`import_rank`, repeated-constant resolution, `import_all_modules`,
    /// `set_instance_view`, `initialize_instance_view`, and `synth`).
    pub fn enter_module_for_restore(&mut self, module: Name, warm_views: bool) {
        self.settle_record_layers();
        self.root_kernels.close();
        self.entries_changed();
        let modules = self.modules.as_mut().expect("enter_module_for_restore without the snapshot's modules");
        let m = modules.index(module).unwrap_or_else(|| panic!("module {} not in the environment", self.st.names.display(module)));
        modules.current = Some(m);
        self.kernel_pending.clear();
        self.xcache.clear_answers();
        self.xcands.clear();
        self.lasting.begin_module();
        self.import_revision = Some((self.env.revision(), self.env.len()));
        self.clear_local_instance_suffix();
        self.environment_generation += 1;
        self.restore_view_only = true;
        if warm_views {
            let modules = self.modules.as_mut().expect("enter_module_for_restore without the snapshot's modules");
            let visible = modules.visible(m);
            self.loaded = Some(modules.loaded(m));
            let modules = self.modules.as_ref().expect("modules");
            self.info.module_view_with_rank(&self.st.names, modules, &visible, None, false);
            self.xcache.red_version = self.info.red.version();
            self.visible_constants = Some(visible.clone());
            self.visible = Some(visible);
        } else {
            self.loaded = None;
            self.visible_constants = None;
            self.visible = None;
        }
    }

    /// Populate `loaded` and `visible` lazily during a lightweight restore (`warm_views == false`)
    /// when a restored constant name already exists in `self.env`.
    pub(crate) fn ensure_restore_visibility(&mut self) {
        if self.loaded.is_some() && self.visible.is_some() {
            return;
        }
        let modules = self.modules.as_mut().expect("ensure_restore_visibility without the snapshot's modules");
        let m = modules.current.expect("ensure_restore_visibility outside a module");
        let visible = modules.visible(m);
        self.loaded = Some(modules.loaded(m));
        self.visible_constants = Some(visible.clone());
        self.visible = Some(visible);
    }

    /// The view of the current module's stand-in (`Modules::stand_in`, current), entered after its module: the module's
    /// view with the stand-in's own constants, which its lookups then find.
    pub fn enter_stand_in_view(&mut self) {
        let modules = self.modules.as_ref().expect("the build's modules");
        let visible = modules.visible(modules.current.expect("the stand-in module"));
        self.environment_generation += 1;
        self.visible_constants = Some(visible.clone());
        self.visible = Some(visible);
    }
}

impl Meta {
    /// Lean's refusal of the current module's imports (`importModules`' `throwAlreadyImported`): a name two modules of
    /// its import closure both declare, in the forms it sees them, where neither copy subsumes the other. Lean adds the
    /// closure's modules in import order and keeps a copy that subsumes the one before it; the message names the
    /// module whose copy was refused and the module that first declared the name.
    pub fn import_conflict(&self) -> Option<String> {
        let modules = self.modules.as_ref().expect("import_conflict without the snapshot's modules");
        let m = modules.current.expect("import_conflict before enter_module");
        let visible = self.visible.as_ref().expect("import_conflict before enter_module");
        let rank = &self.import_rank;
        let mut conflicts = Vec::new();
        for (name, is) in self.env.repeated() {
            let mut copies: Vec<(u32, u32, &Const)> = is.iter().filter_map(|&i| {
                // A constant no module owns (`ALWAYS`) is no import's declaration.
                let owner = modules.of_const(i as usize);
                let r = *rank.get(owner as usize)?;
                if owner == m || r == u32::MAX { return None; }
                modules.as_seen(visible, i as usize, self.env.at(&self.st, i as usize)).map(|c| (r, owner, c))
            }).collect();
            // One copy per module, its last: a module that declares a name again after the kernel refused it (or
            // independently realizes it twice) exports one constant of the name, as Lean's import sees it.
            copies.sort_by_key(|&(r, _, _)| r);
            copies.dedup_by(|later, earlier| {
                if later.1 == earlier.1 { std::mem::swap(later, earlier); true } else { false }
            });
            let Some(&(_, first, mut kept)) = copies.first() else { continue };
            for &(r, owner, c) in &copies[1..] {
                if self.subsumes(c, kept) {
                    kept = c;
                } else if !self.subsumes(kept, c) {
                    conflicts.push((r, owner, name, first));
                    break;
                }
            }
        }
        // Lean stops at the first module of the import order whose constant it refuses.
        let (_, owner, name, first) = conflicts.into_iter().min_by_key(|&(r, _, n, _)| (r, self.st.names.display(n)))?;
        let names = &self.st.names;
        Some(format!("import {} failed, environment already contains '{}' from {}",
            names.display(modules.name(owner)), names.display(name), names.display(modules.name(first))))
    }

    /// Lean's `subsumesInfo`: whether importing `a` over `b`, of one name, keeps `a` without a conflict.
    fn subsumes(&self, a: &Const, b: &Const) -> bool {
        a.name == b.name && a.lparams == b.lparams && alpha_eq(&self.st, a.ty, b.ty, &mut Default::default()) && match (&a.kind, &b.kind) {
            (Kind::Thm { .. }, Kind::Thm { .. }) => a.all() == b.all(),
            (Kind::Thm { .. }, Kind::Axiom) => a.all() == [b.name] && !b.unsafe_,
            (Kind::Axiom, Kind::Axiom) => a.unsafe_ == b.unsafe_ && self.is_prop_cheap(a.ty),
            _ => false,
        }
    }

    /// Lean's `isPropCheap`: whether `ty` is `∀ ..., p xs...` where `p`'s type is `∀ args..., Prop` with as many `args`
    /// as `xs`.
    fn is_prop_cheap(&self, ty: Expr) -> bool {
        if let (Some(ms), Some(loaded), Some(visible)) = (&self.modules, &self.loaded, &self.visible)
            && let Some(m) = ms.current
        {
            return self.is_prop_cheap_in(m, loaded, visible, ty);
        }
        self.is_prop_cheap_with(ty, |n| self.env.get(&self.st, n))
    }

    fn is_prop_cheap_in(&self, m: u32, loaded: &ModuleSet, visible: &ModuleSet, ty: Expr) -> bool {
        self.is_prop_cheap_with(ty, |n| self.loaded_copy_in(m, loaded, visible, n).map(|i| self.env.at(&self.st, i)))
    }

    fn is_prop_cheap_with<'a>(&'a self, mut ty: Expr, lookup: impl Fn(Name) -> Option<&'a Const>) -> bool {
        use crate::expr::E;
        while let E::Pi(_, _, _, body) = self.st.get(ty) { ty = body; }
        let mut args = 0;
        while let E::App(f, _) = self.st.get(ty) { ty = f; args += 1; }
        let E::Const(n, _) = self.st.get(ty) else { return false };
        let Some(decl) = lookup(n) else { return false };
        let mut p = decl.ty;
        for _ in 0..args {
            let E::Pi(_, _, _, body) = self.st.get(p) else { return false };
            p = body;
        }
        matches!(self.st.get(p), E::Sort(l) if self.st.lv.is_zero(l))
    }
}

/// Validated stand-in adoption of an already-installed constant from the module's import closure.
#[derive(Clone, Debug)]
pub(crate) struct StandInAdoption {
    pub index: usize,
    pub installed: Const,
    pub export: Exported,
}

/// Whether `a` and `b` are equal up to binder names and binder infos.
pub(crate) fn alpha_eq(st: &crate::env::Store, a: Expr, b: Expr, seen: &mut rustc_hash::FxHashSet<(Expr, Expr)>) -> bool {
    use crate::expr::E;
    if a == b || !seen.insert((a, b)) {
        return true;
    }
    match (st.get(a), st.get(b)) {
        (E::App(f, x), E::App(g, y)) => alpha_eq(st, f, g, seen) && alpha_eq(st, x, y, seen),
        (E::Lam(_, _, t, x), E::Lam(_, _, u, y)) | (E::Pi(_, _, t, x), E::Pi(_, _, u, y)) => alpha_eq(st, t, u, seen) && alpha_eq(st, x, y, seen),
        (E::Let(_, t, v, x, _), E::Let(_, u, w, y, _)) => alpha_eq(st, t, u, seen) && alpha_eq(st, v, w, seen) && alpha_eq(st, x, y, seen),
        (E::Proj(s, i, x), E::Proj(t, j, y)) => s == t && st.ex.proj_index_eq(i, j) && alpha_eq(st, x, y, seen),
        (E::MData(_, x), _) => alpha_eq(st, x, b, seen),
        (_, E::MData(_, y)) => alpha_eq(st, a, y, seen),
        (x, y) => st.same_leaf(x, y),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Env, Hints, Store};

    #[test]
    fn final_constant_supersedes_recursive_axiom_and_rolls_back() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let name = m.st.names.of("recursive");
        let value = m.st.prop();
        let one = m.st.lv.of_nat(1);
        let ty = m.st.sort(one);
        let prototype = Const { name, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false };
        m.aux.push(prototype.clone(), Exported::AsIs);
        let before = m.environment_checkpoint();
        m.add_const(Const { kind: Kind::Def { value, hints: Hints::Abbrev, all: crate::env::Block::Alone, partial: false }, ..prototype }, Exported::AsIs);
        assert!(matches!(m.find(name).unwrap().kind, Kind::Def { .. }));
        assert!(matches!(m.env.get(&m.st, name).unwrap().kind, Kind::Def { .. }));
        assert!(m.restore_environment(&before));
        assert!(m.env.get(&m.st, name).is_none());
        assert!(matches!(m.find(name).unwrap().kind, Kind::Axiom));
    }

    #[test]
    fn inductive_block_rejects_duplicate_names_before_kernel_transport() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let name = m.st.names.of("Duplicate");
        let ty = m.st.prop();
        let block = [
            Const { name, lparams: vec![], ty,
                kind: Kind::Induct { nparams: 0, nindices: 0, all: vec![name], ctors: vec![name],
                    is_rec: false, reflexive: false, nnested: 0 }, unsafe_: false },
            Const { name, lparams: vec![], ty,
                kind: Kind::Ctor { induct: name, cidx: 0, nparams: 0, nfields: 0 }, unsafe_: false },
        ];
        let err = m.declare_inductive(&block, NestedRecursors::Elaborator).unwrap_err();
        assert!(err.contains("constant has already been declared 'Duplicate'"));
    }

    // leap-elab makes closed terms in its lasting segment as it goes; Shomei promotes a declaration's terms when the declaration is kept.
    #[cfg(any())]
    #[test]
    fn stand_in_adoption_matching_mismatched_and_view_rules() {
        use crate::env::Block;
        use crate::modules::Modules;

        let mut meta = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let one_lv = meta.st.lv.of_nat(1);
        let type0 = meta.st.sort(one_lv);
        let prop = meta.st.prop();

        let base_m = meta.st.names.of("Base");
        let origin_m = meta.st.names.of("Origin");
        let mid_m = meta.st.names.of("Middle");
        let priv_stand_in_m = meta.st.names.of("PrivStandIn");
        let direct_stand_in_m = meta.st.names.of("DirectStandIn");
        let public_user_m = meta.st.names.of("PublicUser");

        let mut modules = Modules::empty();
        let base_id = modules.add_module(base_m, &[], true);
        let origin_id = modules.add_module(origin_m, &[(base_id, true, false, false)], true);
        let mid_id = modules.add_module(mid_m, &[(base_id, true, false, false), (origin_id, false, false, false)], true);
        modules.add_module(priv_stand_in_m, &[(base_id, true, false, false), (mid_id, true, false, false)], true);
        let direct_id = modules.add_module(direct_stand_in_m, &[(base_id, true, false, false), (origin_id, true, false, false)], true);
        modules.add_module(public_user_m, &[(base_id, true, false, false), (direct_id, true, false, false)], true);
        meta.modules = Some(modules);

        let my_prop_n = meta.st.names.of("Base.MyProp");
        let my_nat_n = meta.st.names.of("Base.MyNat");
        let zero_n = meta.st.names.of("Base.zero");
        let one_n = meta.st.names.of("Base.one");
        let pf1_n = meta.st.names.of("Base.pf1");
        let pf2_n = meta.st.names.of("Base.pf2");
        let my_prop = meta.st.cnst(my_prop_n, &[]);
        let my_nat = meta.st.cnst(my_nat_n, &[]);
        let zero = meta.st.cnst(zero_n, &[]);
        let one = meta.st.cnst(one_n, &[]);
        let pf1 = meta.st.cnst(pf1_n, &[]);
        let pf2 = meta.st.cnst(pf2_n, &[]);

        meta.enter_module(base_m);
        for (name, ty) in [
            (my_prop_n, prop),
            (my_nat_n, type0),
            (zero_n, my_nat),
            (one_n, my_nat),
            (pf1_n, my_prop),
            (pf2_n, my_prop),
        ] {
            meta.add_const(Const { name, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false }, Exported::AsIs);
        }

        let dup_def_n = meta.st.names.of("Origin.dup_def");
        let priv_def_n = meta.st.names.of("Origin.priv_def");
        let ax_def_n = meta.st.names.of("Origin.ax_def");
        let dup_opaque_n = meta.st.names.of("Origin.dup_opaque");
        let dup_thm_n = meta.st.names.of("Origin.dup_thm");
        let pub_realized_thm_n = meta.st.names.of("Origin.pub_realized_thm");
        let priv_thm_n = meta.st.names.of("Origin.priv_thm");
        let prop_ax_n = meta.st.names.of("Origin.prop_ax");
        let nat_ax_n = meta.st.names.of("Origin.nat_ax");
        let ind_n = meta.st.names.of("Origin.Ind");

        let mk_def = |name, value| Const {
            name,
            lparams: vec![],
            ty: my_nat,
            kind: Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: false },
            unsafe_: false,
        };
        let mk_opaque = |name, value| Const {
            name,
            lparams: vec![],
            ty: my_nat,
            kind: Kind::Opaque { value, all: Block::Alone },
            unsafe_: false,
        };
        let mk_thm = |name, value: Expr| Const {
            name,
            lparams: vec![],
            ty: my_prop,
            kind: Kind::Thm { value: value.into(), all: Block::Alone },
            unsafe_: false,
        };

        meta.enter_module(origin_m);
        meta.add_const(mk_def(dup_def_n, zero), Exported::AsIs);
        meta.add_const(mk_def(priv_def_n, zero), Exported::Absent);
        meta.add_const(mk_def(ax_def_n, zero), Exported::Axiom);
        meta.add_const(mk_opaque(dup_opaque_n, zero), Exported::AsIs);
        meta.add_const(mk_thm(dup_thm_n, pf1), Exported::Axiom);
        meta.add_const(mk_thm(pub_realized_thm_n, pf1), Exported::AsIs);
        meta.add_const(mk_thm(priv_thm_n, pf1), Exported::Absent);
        meta.add_const(Const { name: prop_ax_n, lparams: vec![], ty: my_prop, kind: Kind::Axiom, unsafe_: false }, Exported::AsIs);
        meta.add_const(Const { name: nat_ax_n, lparams: vec![], ty: my_nat, kind: Kind::Axiom, unsafe_: false }, Exported::AsIs);
        meta.add_const(Const {
            name: ind_n,
            lparams: vec![],
            ty: type0,
            kind: Kind::Induct { nparams: 0, nindices: 0, all: vec![ind_n], ctors: vec![], is_rec: false, reflexive: false, nnested: 0 },
            unsafe_: false,
        }, Exported::AsIs);

        // 1. Legitimate duplicate Def/Opaque realization behind a private import (`PrivStandIn`).
        meta.enter_module(priv_stand_in_m);
        assert!(!meta.sees_name(dup_def_n));
        let adopted_def = meta.adopt_stand_in_const(&mk_def(dup_def_n, zero), Exported::AsIs, false).unwrap().unwrap();
        assert!(matches!(adopted_def.installed.kind, Kind::Def { value, .. } if value == zero));
        assert_eq!(adopted_def.export, Exported::AsIs);
        let adopted_op = meta.adopt_stand_in_const(&mk_opaque(dup_opaque_n, zero), Exported::AsIs, false).unwrap().unwrap();
        assert!(matches!(adopted_op.installed.kind, Kind::Opaque { value, .. } if value == zero));
        // Duplicate realized theorem already exported `AsIs` by privately-imported `Origin` adopts installed `pf1`
        // (even when `PrivStandIn`'s stock proof `pf2` has different private auxiliaries), and replay still rejects `pf2`.
        assert!(!meta.sees_name(pub_realized_thm_n));
        let adopted_pub_thm = meta.adopt_stand_in_const(&mk_thm(pub_realized_thm_n, pf2), Exported::AsIs, false).unwrap().unwrap();
        assert_eq!(adopted_pub_thm.export, Exported::AsIs);
        match &adopted_pub_thm.installed.kind {
            Kind::Thm { value, .. } => assert_eq!(value.expect_ready(), pf1, "must serialize installed proof pf1, not unchecked pf2"),
            other => panic!("expected Thm, got {other:?}"),
        }
        assert!(meta.adopt_stand_in_const(&mk_thm(pub_realized_thm_n, pf2), Exported::AsIs, true).is_err(), "replay must reject unchecked pf2");
        assert!(meta.adopt_stand_in_const(&mk_thm(pub_realized_thm_n, pf1), Exported::AsIs, true).unwrap().is_some());

        // 2. Direct stand-in tests for matching/mismatched adoption & private/public view rules.
        meta.enter_module(direct_stand_in_m);

        // 2a. Matching `(Thm, Thm)` with different incoming proof `pf2` MUST return installed `k` (`pf1`),
        // NEVER serialize unchecked `pf2`, and replay MUST reject unchecked `pf2` while accepting `pf1`.
        let thm_pf2 = mk_thm(dup_thm_n, pf2);
        let thm_pf1 = mk_thm(dup_thm_n, pf1);
        let adopted_thm = meta.adopt_stand_in_const(&thm_pf2, Exported::Axiom, false).unwrap().unwrap();
        match &adopted_thm.installed.kind {
            Kind::Thm { value, .. } => assert_eq!(value.expect_ready(), pf1, "must serialize installed proof pf1, not unchecked pf2"),
            other => panic!("expected Thm, got {other:?}"),
        }
        assert!(meta.adopt_stand_in_const(&thm_pf2, Exported::Axiom, true).is_err(), "replay must reject unchecked proof pf2");
        assert!(meta.adopt_stand_in_const(&thm_pf1, Exported::Axiom, true).unwrap().is_some());

        // 2b. Attempting to expose hidden `priv_thm` as `Exported::AsIs` with unchecked different proof `pf2` MUST fail.
        assert!(meta.adopt_stand_in_const(&mk_thm(priv_thm_n, pf2), Exported::AsIs, false).is_err());

        // 2c. Directional `(Axiom, Thm)` subsumption clamps `Exported::AsIs` to `Exported::Axiom`,
        // preventing public exposure of `priv_thm`'s body through a weaker `Axiom` export!
        let ax_for_priv_thm = Const { name: priv_thm_n, lparams: vec![], ty: my_prop, kind: Kind::Axiom, unsafe_: false };
        let adopted_ax_thm = meta.adopt_stand_in_const(&ax_for_priv_thm, Exported::AsIs, false).unwrap().unwrap();
        assert_eq!(adopted_ax_thm.export, Exported::Axiom, "weaker Axiom export must clamp to Exported::Axiom");
        assert!(matches!(adopted_ax_thm.installed.kind, Kind::Thm { .. }));
        // Stale replay with `Exported::AsIs` on `(Axiom, Thm)` MUST be rejected.
        assert!(meta.adopt_stand_in_const(&ax_for_priv_thm, Exported::AsIs, true).is_err());

        // 2d. Reverse directional `(Thm, Axiom)` MUST be rejected (`Axiom` does not subsume `Thm`).
        assert!(meta.adopt_stand_in_const(&mk_thm(prop_ax_n, pf1), Exported::Axiom, false).is_err());

        // 2e. `(Axiom, Axiom)`: `isPropCheap` (`MyProp`) succeeds; general non-Prop (`MyNat`) MUST fail!
        let prop_ax = Const { name: prop_ax_n, lparams: vec![], ty: my_prop, kind: Kind::Axiom, unsafe_: false };
        let nat_ax = Const { name: nat_ax_n, lparams: vec![], ty: my_nat, kind: Kind::Axiom, unsafe_: false };
        assert!(meta.adopt_stand_in_const(&prop_ax, Exported::AsIs, false).unwrap().is_some());
        assert!(meta.adopt_stand_in_const(&nat_ax, Exported::AsIs, false).is_err(), "non-Prop axiom pair must be rejected");

        // 2f. Private body exposure attempts `(Axiom, Def)` / `(Axiom, Opaque)` MUST be rejected!
        let ax_over_ax_def = Const { name: ax_def_n, lparams: vec![], ty: my_nat, kind: Kind::Axiom, unsafe_: false };
        let ax_over_priv_def = Const { name: priv_def_n, lparams: vec![], ty: my_nat, kind: Kind::Axiom, unsafe_: false };
        assert!(meta.adopt_stand_in_const(&ax_over_ax_def, Exported::AsIs, false).is_err());
        assert!(meta.adopt_stand_in_const(&ax_over_priv_def, Exported::AsIs, false).is_err());

        // 2g. Mismatched Def body, Induct collision, and self-duplicate MUST all be rejected!
        assert!(meta.adopt_stand_in_const(&mk_def(dup_def_n, one), Exported::AsIs, false).is_err());
        let dup_ind = Const {
            name: ind_n,
            lparams: vec![],
            ty: type0,
            kind: Kind::Induct { nparams: 0, nindices: 0, all: vec![ind_n], ctors: vec![], is_rec: false, reflexive: false, nnested: 0 },
            unsafe_: false,
        };
        assert!(meta.adopt_stand_in_const(&dup_ind, Exported::AsIs, false).is_err());
        let own_n = meta.st.names.of("DirectStandIn.own");
        meta.add_const(mk_def(own_n, zero), Exported::AsIs);
        assert!(meta.adopt_stand_in_const(&mk_def(own_n, zero), Exported::AsIs, false).is_err(), "self-adoption must be rejected");

        // 3. Downstream `PublicUser` view check:
        // - `priv_thm` (adopted via clamped `(Axiom, Thm)`) is seen ONLY as `Kind::Axiom`, NOT `Kind::Thm`!
        // - `priv_def` remains completely hidden (`None`) and `ax_def` remains `Kind::Axiom`!
        meta.enter_module(public_user_m);
        let seen_priv_thm = meta.find(priv_thm_n).expect("PublicUser sees adopted priv_thm as Axiom");
        assert!(matches!(seen_priv_thm.kind, Kind::Axiom), "PublicUser must not see private theorem body, got {:?}", seen_priv_thm.kind);
        assert!(meta.find(priv_def_n).is_none(), "PublicUser must not see rejected private def");
        let seen_ax_def = meta.find(ax_def_n).expect("PublicUser sees ax_def as Axiom");
        assert!(matches!(seen_ax_def.kind, Kind::Axiom), "PublicUser must not see private def body, got {:?}", seen_ax_def.kind);
    }
}
