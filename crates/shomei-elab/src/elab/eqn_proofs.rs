//! Proofs of the lemmas Lean proves by tactics for equation lemmas, built directly (no comparison reads a theorem's
//! proof): the constants realized on demand (a matcher's equations and splitter, `match_N._arg_pusher`) as constants
//! of the module in a file build, and the push of matchers' extra arguments back into their alternatives that the
//! unfolding equation of a function by well-founded recursion needs (`WF.mkUnfoldProof`).
use super::Elab;
use crate::core::Core;
use crate::env::{Const, Block, Kind};
use crate::expr::{BI, E, Expr};
use crate::level::{Level, LevelStore};
use crate::meta::{R, Transparency, err};
use crate::modules::Exported;
use crate::name::Name;

impl<C: Core> Elab<C> {
    /// Whether `owner` has a realization context (`Environment.realizeValue`'s lookup): an imported constant always
    /// (`importRealizationCtx?`), a constant of the module once its elaborator or Lean code enabled realizations for it
    /// (`enableRealizationsForConst`), outside an inductive command's attribute frames that run before it does. Inside
    /// a realization, the environment is the one its owner's context holds, with the owner's own context added: an
    /// imported owner's, the environment after import, has no context of the module's constants; a module constant's,
    /// the one where it got its context, has the contexts of the constants that got theirs before it.
    pub(super) fn can_realize_for(&self, owner: Name) -> bool {
        if self.is_imported_const(owner) { return true; }
        let Some(&at) = self.realizations_enabled.get(&owner) else { return false };
        if self.realization_barriers.iter().any(|block| block.contains(&owner)) { return false; }
        match self.realizing.last() {
            None => true,
            Some(&running) => running == owner
                || !self.is_imported_const(running) && self.realizations_enabled.get(&running).is_some_and(|&r| at <= r),
        }
    }

    /// Give the module's constant `c` a realization context, where Lean's elaborators call `enableRealizationsForConst`:
    /// its realizations see the reducibility it has now.
    pub(in crate::elab) fn enable_realizations(&mut self, c: Name) {
        self.equation_views.enable(c, &self.m.info().red);
        self.enable_realization_context(c);
        let snap = (self.module_matchers.len(), self.module_aux_lemmas.len());
        self.realization_snap.entry(c).or_insert(snap);
    }

    /// [`Self::enable_realizations`] for Lean code's `enableRealizationsForConst`, whose environment has `c` at
    /// `status`: a status the code set is the engine's only once the code returns.
    pub(in crate::elab) fn enable_lean_realizations(&mut self, c: Name, status: crate::info::Red) {
        let red = &self.m.info().red;
        if red.get(&c).copied().unwrap_or(crate::info::Red::Semireducible) == status {
            return self.enable_realizations(c);
        }
        let mut red = red.clone();
        red.insert(c, status);
        self.equation_views.enable(c, &red);
        self.enable_realization_context(c);
    }

    /// Record that `c` has a realization context from now on, after those given before.
    pub(in crate::elab) fn enable_realization_context(&mut self, c: Name) {
        let next = self.realizations_enabled.len();
        self.realizations_enabled.entry(c).or_insert(next);
        if self.m.env().index_of(c).is_some() {
            let env_len = self.m.env().len();
            self.realization_env_len.entry(c).or_insert(env_len);
        }
    }

    /// Whether `n` was declared after the active `realizeConst` owner's realization context was enabled, so it is
    /// hidden from the realization environment.
    pub(in crate::elab) fn hidden_by_realization(&self, n: Name) -> bool {
        let Some(&for_const) = self.realizing.last() else { return false };
        let Some(&start_len) = self.realizing_env_len.last() else { return false };
        if self.is_imported_const(n)
            || self.realized_consts.contains(&n)
            || self.branch_realized.contains(&n)
            || self.async_realized.contains(&n)
        {
            return false;
        }
        let Some(idx) = self.m.env().index_of(n) else { return false };
        if idx >= start_len {
            return false;
        }
        let snap_len = if self.is_imported_const(for_const) {
            self.m.env().imported_len()
        } else if let Some(&len) = self.realization_env_len.get(&for_const) {
            len.max(self.m.env().index_of(for_const).map_or(0, |i| i + 1))
        } else {
            return false;
        };
        idx >= snap_len
    }

    /// Whether `n` is a constant of an imported module: of another module of the build, or of the dependencies'
    /// snapshot.
    pub(in crate::elab) fn is_imported_const(&self, n: Name) -> bool {
        self.m.module_of(n).is_some() || self.m.env().index_of(n).is_some_and(|i| i < self.m.env().imported_len())
    }

    pub(super) fn check_realization_owner(&self, owner: Name, const_name: Option<Name>) -> R<()> {
        if self.can_realize_for(owner) { return Ok(()); }
        let owner = self.m.st_ref().names.display(owner);
        match const_name {
            Some(c) => {
                let c = self.m.st_ref().names.display(c);
                err(format!("trying to realize `{c}` but `enableRealizationsForConst` must be called for `{owner}` first"))
            }
            None => err(format!("trying to realize `Lean.ConstantInfo` value but `enableRealizationsForConst` must be called for `{owner}` first")),
        }
    }

    /// A constant realized on demand: in a file build a constant of the module (one an imported module realized too
    /// is adopted, as Lean merges realizations on import; one that mentions the declaration's own auxiliary
    /// declarations is added with them), elsewhere visible for the rest of the declaration only. Its name's prefixes
    /// do not become namespaces: `realizeConst` keeps only the constants it adds.
    pub(in crate::elab) fn add_realized_const(&mut self, for_const: Name, c: Const) -> R<()> {
        self.warn_if_realization_uses_sorry(&c)?;
        self.add_realized_const_with_reservation(for_const, c, false, None)
    }

    /// Add a realization whose name may also be reserved by a Lean predicate.
    pub(in crate::elab) fn add_realized_const_with_reservation(&mut self, for_const: Name, c: Const, lean_reserved: bool, check_limit: Option<crate::kernel::worker::CheckLimit>) -> R<()> {
        self.check_realization_owner(for_const, Some(c.name))?;
        let name = c.name;
        self.note_realized(name);
        if !self.in_file {
            self.add_realized(c);
            self.note_realization_owner(name, for_const);
            return Ok(());
        }
        let exported = self.realized_export(for_const, &c, lean_reserved);
        let pending: Vec<Name> = self.aux_decls.iter().map(|d| d.name).collect();
        let value = self.m.const_value(&c);
        if self.mentions_any(c.ty, &pending) || value.is_some_and(|v| self.mentions_any(v, &pending)) {
            let (value, kind) = match c.kind {
                Kind::Thm { value, .. } => (self.m.thm_value(&value), super::decl::AuxKind::Thm),
                Kind::Def { value, hints, .. } => (value, super::decl::AuxKind::Def(hints)),
                _ => return err("a realized constant is a theorem or a definition"),
            };
            // `realizeConst` adds it in a context of its own: the declaration's name generator does not move.
            let idx = self.aux_name_idx;
            self.branch_decls.insert(name);
            self.push_aux_decl(super::decl::AuxDecl { name, lparams: c.lparams, ty: c.ty, value, kind, exported, unsafe_: c.unsafe_, partial: false, check_limit, kernel_replacement: None, all: crate::env::Block::Alone }, None, None);
            self.aux_name_idx = idx;
        } else {
            self.publish_realized_const(c, exported)?;
            self.apply_aux_limit(name, check_limit);
        }
        self.note_realization_owner(name, for_const);
        Ok(())
    }

    /// Publish a realization once its dependencies are in the environment, adopting an equivalent realization the
    /// module's environment has where available.
    pub(super) fn publish_realized_const(&mut self, c: Const, exported: Exported) -> R<()> {
        let name = c.name;
        // Our own modules' realizations are identical; a stock stand-in's is taken when ours equals it up to
        // binder names (a measurement on stand-ins).
        let own = c.clone();
        if self.m.branch_hides(name) || self.m.loaded_copy(name).is_none() {
            self.install_const(c, exported)?;
        } else if !self.m.adopt_const(&c, exported) && !self.m.adopt_stand_in_realization(&c, exported) {
            return err(format!("{} differs from the one another module realized", self.m.st_ref().names.display(name)));
        }
        let added = self.m.env_get(name).cloned().expect("a realized constant");
        // The environment holds an imported theorem without its proof: what is given to the kernel is this one, whose
        // terms have to outlive the command's as those of the environment do.
        let absent = matches!(added.kind, Kind::Thm { .. }) && added.value_if_ready().is_none();
        let given = match (own.value_if_ready(), &own.kind) {
            (Some(value), Kind::Thm { all, .. }) if absent => {
                let mut lasting = |e| self.m.st().persist(e).expect("the persistent segment is full");
                let (ty, value) = (lasting(own.ty), crate::env::LazyExpr::ready(lasting(value)));
                Const { ty, kind: Kind::Thm { value, all: all.clone() }, ..own }
            }
            _ => added,
        };
        self.effects.consts.push(given);
        Ok(())
    }

    /// Lean's `realizeConst` keyed on `n` realizes, rather than finding `n` on the branch, when `n` is missing or was
    /// realized only on an earlier declaration's asynchronous proof branch. Finding it replays the memoized
    /// realization: one a branch the environment left made is the module's again.
    /// The command's frontend linters begin: the realizations its asynchronous proofs made, logged since the last
    /// command's linters ran, are the ones they find (`linter_realized`). The set before, for `end_lint_realized`.
    pub(crate) fn take_lint_realized(&mut self) -> rustc_hash::FxHashSet<Name> {
        let made: rustc_hash::FxHashSet<Name> = self.async_log[self.async_linted..].iter().copied().collect();
        self.async_linted = self.async_log.len();
        made
    }

    pub(crate) fn begin_lint_realized(&mut self) -> rustc_hash::FxHashSet<Name> {
        let made = self.take_lint_realized();
        std::mem::replace(&mut self.linter_realized, made)
    }

    pub(crate) fn end_lint_realized(&mut self, outer: rustc_hash::FxHashSet<Name>) {
        self.linter_realized = outer;
    }

    pub(in crate::elab) fn realizes(&mut self, n: Name) -> bool {
        let realizes = !self.contains_on_branch(n);
        if !realizes && !self.held_realizations.is_empty() && let Some(made) = self.realization_of(n) {
            for &c in made.iter() {
                self.restore_held_realization(c);
            }
        }
        realizes
    }

    /// Lean's `Environment.contains n` (`skipRealize := true`): `n` is a constant of this branch, not one an earlier
    /// declaration's asynchronous proof realized only there (the command's frontend linters see those).
    pub(crate) fn contains_on_branch(&self, n: Name) -> bool {
        if self.in_imported_realization && self.m.module_of(n).is_none() && !self.realization_local_consts.contains(&n) {
            return false;
        }
        self.m.find(n).is_some() && !self.dropped_realized.contains(&n)
            && !(self.async_realized.contains(&n) && !self.branch_realized.contains(&n) && !self.linter_realized.contains(&n))
    }

    /// The constants of the memoized realization keyed on `n` that a request replays, as Lean's realization context
    /// hands back its first result to every branch: none when nothing realized `n` or a restore took the realization
    /// back with its records (`dropped_realized`).
    pub(in crate::elab) fn memoized_realization(&self, n: Name) -> Option<std::sync::Arc<[Name]>> {
        if self.dropped_realized.contains(&n) || self.m.find(n).is_none() { return None; }
        self.realized_by.get(&n).map(|r| r.consts.clone())
    }

    /// `Environment.realizeConst` merges the new constants of the realization, including
    /// nested realizations, into the caller's branch. Only the outer request forks its generator.
    pub(in crate::elab) fn merge_realized(&mut self, key: Name, made: &[Name]) {
        for &n in made {
            if n != key { self.note_realized(n); }
        }
        self.note_realized(key);
    }

    /// The constant `n`, which the environment has, is realized on no branch a later declaration is on.
    pub(crate) fn note_only_on_a_branch(&mut self, n: Name) {
        self.async_realized.insert(n);
    }

    pub(crate) fn note_on_the_main_branch(&mut self, n: Name) {
        self.async_realized.remove(&n);
    }

    /// `n` realized on the current branch.
    pub(in crate::elab) fn note_realized(&mut self, n: Name) {
        if self.in_imported_realization {
            self.realization_local_consts.insert(n);
        }
        self.dropped_realized.remove(&n);
        let old = (self.branch_realized.contains(&n), self.async_realized.contains(&n));
        let mut export = None;
        let mut proof_only = false;
        self.branch_realized.insert(n);
        if self.async_proof {
            self.async_realized.insert(n);
            self.async_log.push(n);
        } else if !self.in_example && self.async_realized.remove(&n).is_some() {
            proof_only = self.branch_only_realized.remove(&n).is_some();
            // Realized again on the main branch: its public view is this realization's (`asyncConstsMap.public`),
            // found before the asynchronous one's original info (`allRealizations`). Not in an `example`, whose
            // environment is discarded.
            if self.in_file
                && self.module_file
                && !self.m.st_ref().names.is_private(n)
                && let Some(c) = self.m.env_get(n).cloned()
                && matches!(c.kind, Kind::Thm { .. })
            {
                export = self.m.loaded_copy(n).and_then(|i| {
                    let modules = self.m.engine().modules.as_ref()?;
                    modules.exported_form(modules.current?, i)
                });
                self.m.adopt_const(&c, Exported::Axiom);
            }
        }
        if old != (self.branch_realized.contains(&n), self.async_realized.contains(&n)) {
            self.realized_undo.push(super::RealizationUndo {
                name: n, branch: old.0, asynchronous: old.1, proof_only, export,
            });
        }
    }

    /// Returning the command's original environment drops its main-branch view of theorems
    /// already realized in asynchronous proofs. Their original installations stay visible.
    pub(super) fn restore_async_views(&mut self, mark: usize) {
        for undo in self.realized_undo.iter().skip(mark).rev() {
            let n = undo.name;
            if !undo.asynchronous || self.async_realized.insert(n).is_some() { continue; }
            if !undo.branch { self.branch_realized.remove(&n); }
            if undo.proof_only { self.branch_only_realized.insert(n); }
            if let Some(export) = undo.export && let Some(c) = self.m.env_get(n).cloned() {
                self.m.adopt_const(&c, export);
            }
        }
    }

    /// Lean's `isFunInductName` through the well-founded recursion information of imported definitions
    /// (`WF.eqnInfoExt`), which the native reserved names, made from the build's own recursion metadata, leave out.
    fn wf_fun_ind_name(&self, n: Name) -> bool {
        let names = &self.m.st_ref().names;
        let Some(s) = names.last_str(n) else { return false };
        let p = names.prefix(n);
        if !self.m.find(p).is_some_and(|c| !c.unsafe_ && matches!(c.kind, Kind::Def { .. })) {
            return false;
        }
        let Some(decls) = self.m.wf_decl_names(p) else { return false };
        match s {
            "induct" | "induct_unfolding" => true,
            "mutual_induct" | "mutual_induct_unfolding" => decls.len() > 1 && decls[0] == p,
            _ => false,
        }
    }

    /// Nested realizations merge their public constant views. Private reserved names, which `addDecl` keeps out of
    /// the public view, and reserved names escaping an asynchronous theorem proof are found with their original info
    /// through `allRealizations`. Non-reserved realizations made in an asynchronous proof stay on that proof branch.
    pub(super) fn realized_export(&mut self, for_const: Name, c: &Const, lean_reserved: bool) -> Exported {
        if !self.module_file && !self.async_proof {
            return Exported::AsIs;
        }
        let action = self.reserved_name(c.name);
        let congr = matches!(action, Some(Reserved::CongrSimp(f) | Reserved::HCongr(f, _)) if f == for_const);
        let action = action.filter(|_| !congr);
        let wf_induct = action.is_none() && self.wf_fun_ind_name(c.name);
        let reserved = lean_reserved || action.is_some() || wf_induct
            || (congr && self.m.contains_public(for_const));
        let proof_local = self.async_proof && !reserved;
        if proof_local {
            // Congruence names under private parents are reserved in the private environment, where
            // map-declaration extensions export their entries even though the public constant is absent.
            if !(congr && self.m.find(for_const).is_some()) {
                self.branch_only_realized.insert(c.name);
            }
        }
        if !self.module_file {
            return Exported::AsIs;
        }
        let private = self.m.st_ref().names.is_private(c.name);
        let fun_principle = reserved && (matches!(action, Some(Reserved::FunInd(..) | Reserved::FunCases(..))) || wf_induct);
        // Under `Elab.async = false`, theorem proofs run synchronously (`self.async_proof == false`),
        // so non-exporting functional induction/cases realizations would weaken to `Axiom` whose
        // motive-returning conclusion fails `subsumesInfo`'s `isPropCheap` across diamond imports.
        let original_view = private || self.async_proof || (fun_principle && !self.m.opts().elab_async && !self.exporting());
        if proof_local {
            Exported::Absent
        } else if self.m.st_ref().names.is_private(for_const) && self.m.module_of(for_const).is_none() && self.m.contains_public(for_const) {
            // A private owner of the module that is public was added under `backward.privateInPublic`, which its
            // realization context keeps (`enableRealizationsForConst`'s options): `addDeclCore` exports the
            // realization as is.
            Exported::AsIs
        } else if fun_principle && !self.has_exposed_body(self.m.st_ref().names.prefix(c.name)) {
            // The public environment consults allRealizations only for names reserved
            // in that view. isFunInductName and isFunCasesName require a definition.
            Exported::Absent
        } else if original_view && reserved {
            if private {
                self.private_realizations.insert(c.name);
            }
            Exported::AsIs
        } else if private {
            Exported::Absent
        } else if matches!(c.kind, Kind::Thm { .. }) {
            Exported::Axiom
        } else if self.m.module_of(for_const).is_some() && matches!(c.kind, Kind::Def { .. } | Kind::Opaque { .. }) {
            // `addDeclCore` in the realization environment of an imported constant, the one just after importing,
            // which is not exporting: a definition is exported as an axiom.
            Exported::Axiom
        } else {
            Exported::AsIs
        }
    }

    /// A matcher's equation `name : ty` (`∀ xs, hs → m … = alt …`): in a file build a constant of the module proved as
    /// `proveCondEqThm` proves it, otherwise realized as its statement.
    pub(in crate::elab) fn add_match_eqn(&mut self, for_const: Name, name: Name, lparams: Vec<Name>, ty: Expr) -> R<()> {
        if !self.in_file {
            self.add_realized(Const { name, lparams, ty, kind: Kind::Axiom, unsafe_: false });
            return Ok(());
        }
        let value = self.prove_cond_eq_thm(for_const, ty, 0, 0)?;
        self.add_realized_const(for_const, Const { name, lparams, ty, kind: Kind::Thm { value: value.into(), all: Block::Alone }, unsafe_: false })?;
        self.fork_on_add(super::decl::AuxKind::Thm, false);
        Ok(())
    }

    /// `mkArrow`: its binder named by `mkFreshUserName`.
    pub(super) fn mk_arrow_fresh(&mut self, a: Expr, b: Expr) -> Expr {
        let x = self.fresh_size_of_name("x");
        let b = self.m.st().lift_loose(b, 0, 1);
        self.m.st().pi(x, BI::Default, a, b)
    }

    /// Lean's `mkMatchArgPusher`: `_private.….m._arg_pusher : ∀ params motive α β f rel discrs alts, m params (fun xs
    /// => ((y : α) → rel xs y → β y) → motive xs) discrs alts (fun y _ => f y) = m params motive discrs (fun zs => alt
    /// zs (fun y _ => f y)) …` for a matcher or a `casesOn` `m`, realized when missing.
    fn mk_match_arg_pusher(&mut self, matcher: &super::predef::MatcherApp) -> R<Name> {
        let m = matcher.matcher_name;
        let base = self.mk_private_name(m);
        let name = self.m.st().names.str(base, "_arg_pusher");
        if self.m.find(name).is_some() {
            return Ok(name);
        }
        // `realizeConst` gives the pusher its own branch. Matcher equations realized while proving it
        // escape through `allRealizations`, including when the enclosing definition is synchronous.
        let saved = self.async_branch;
        self.async_branch = true;
        let r = self.realize_const(m, name, |me| me.mk_match_arg_pusher_core(matcher, name));
        self.async_branch = saved;
        r
    }

    fn mk_match_arg_pusher_core(&mut self, matcher: &super::predef::MatcherApp, name: Name) -> R<Name> {
        let m = matcher.matcher_name;
        let Some(c) = self.m.find(m).cloned() else { return err("arg pusher: unknown matcher") };
        let (np, nd, na) = (matcher.num_params, matcher.num_discrs, matcher.alts.len());
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, _) = self.forall_bounded(c.ty, np + 1)?;
            let params = xs[..np].to_vec();
            let motive_p = xs[np];
            let (u, v) = (self.fresh_size_of_name("u"), self.fresh_size_of_name("v"));
            let (lu, lv) = (self.m.st().lv.param(u), self.m.st().lv.param(v));
            let alpha_ty = self.m.st().sort(lu);
            let an = self.m.n("α");
            let alpha = self.m.push_local(an, alpha_ty, None, BI::Default, false);
            let sv = self.m.st().sort(lv);
            let beta_ty = self.mk_arrow_fresh(alpha, sv);
            let bn = self.m.n("β");
            let beta = self.m.push_local(bn, beta_ty, None, BI::Default, false);
            let b0 = self.m.st().bvar(0);
            let beta_x = self.m.st().app(beta, b0);
            let xn = self.m.n("x");
            let f_ty = self.m.st().pi(xn, BI::Default, alpha, beta_x);
            let fname = self.m.n("f");
            let f = self.m.push_local(fname, f_ty, None, BI::Default, false);
            let motive_ty = self.m.infer(motive_p)?;
            let rel_ty = {
                let s = self.m.lctx();
                let (ys, _) = self.m.forall_telescope(motive_ty);
                let prop = self.m.st().sort(LevelStore::ZERO);
                let b = self.m.st().pi(xn, BI::Default, alpha, prop);
                let t = self.m.mk_forall(&ys, b);
                self.m.set_lctx(s);
                t?
            };
            let reln = self.m.n("rel");
            let rel = self.m.push_local(reln, rel_ty, None, BI::Default, false);
            let motive = {
                let s = self.m.lctx();
                let (ys, _) = self.m.forall_telescope(motive_ty);
                let body = self.m.st().apps(motive_p, &ys);
                let mut rel_args = ys.clone();
                rel_args.push(self.m.st().bvar(0));
                let h_dom = self.m.st().apps(rel, &rel_args);
                let b1 = self.m.st().bvar(1);
                let beta_y = self.m.st().app(beta, b1);
                let hn = self.m.n("h");
                let h_pi = self.m.st().pi(hn, BI::Default, h_dom, beta_y);
                let yn = self.m.n("y");
                let extra = self.m.st().pi(yn, BI::Default, alpha, h_pi);
                let body = self.mk_arrow_fresh(extra, body);
                let t = self.m.mk_lambda(&ys, body);
                self.m.set_lctx(s);
                t?
            };
            let u_elim = {
                let s = self.m.lctx();
                let (_, body) = self.lambda_bounded(motive, nd);
                let l = self.m.get_level(body);
                self.m.set_lctx(s);
                l?
            };
            let ms: Vec<Level> = c.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let mut lhs_levels = ms.clone();
            match matcher.uelim_pos {
                Some(pos) => lhs_levels[pos] = u_elim,
                None if u_elim != LevelStore::ZERO => return err("arg pusher: the matcher's motive is not a proposition"),
                None => {}
            }
            let lhs_c = self.m.st().cnst(m, &lhs_levels);
            let rhs_c = self.m.st().cnst(m, &ms);
            let lhs = self.m.st().apps(lhs_c, &params);
            let lhs = self.m.st().app(lhs, motive);
            let rhs = self.m.st().apps(rhs_c, &params);
            let rhs = self.m.st().app(rhs, motive_p);
            let lt = self.m.infer(lhs)?;
            let (discrs, _) = self.forall_bounded(lt, nd)?;
            let lhs = self.m.st().apps(lhs, &discrs);
            let mut rhs = self.m.st().apps(rhs, &discrs);
            let lt = self.m.infer(lhs)?;
            let (alts, _) = self.forall_bounded(lt, na)?;
            let lhs = self.m.st().apps(lhs, &alts);
            for (&alt, &anp) in alts.iter().zip(&matcher.alt_num_params) {
                let s = self.m.lctx();
                let alt2 = (|| {
                    let at = self.m.infer(alt)?;
                    let (ys, body_ty) = self.forall_bounded(at, anp)?;
                    let body_ty = self.m.whnf(body_ty)?;
                    let E::Pi(_, _, dom, _) = self.m.st_ref().get(body_ty) else { return err("arg pusher: an alternative without the extra argument") };
                    let s2 = self.m.lctx();
                    let (zs, _) = self.forall_bounded(dom, 2)?;
                    let fz = self.m.st().app(f, zs[0]);
                    let arg = self.m.mk_lambda(&zs, fz);
                    self.m.set_lctx(s2);
                    let mut args = ys.clone();
                    args.push(arg?);
                    let app = self.m.st().apps(alt, &args);
                    self.m.mk_lambda(&ys, app)
                })();
                self.m.set_lctx(s);
                rhs = self.m.st().app(rhs, alt2?);
            }
            let mut rel_args = discrs.clone();
            rel_args.push(self.m.st().bvar(0));
            let h_dom = self.m.st().apps(rel, &rel_args);
            let b1 = self.m.st().bvar(1);
            let fy = self.m.st().app(f, b1);
            let hn = self.m.n("h");
            let inner = self.m.st().lam(hn, BI::Default, h_dom, fy);
            let yn = self.m.n("y");
            let extra = self.m.st().lam(yn, BI::Default, alpha, inner);
            let lhs = self.m.st().app(lhs, extra);
            let goal = self.mk_eq(lhs, rhs)?;
            let ctx = self.m.lctx();
            let root = self.m.new_mvar(goal, crate::meta::MKind::SyntheticOpaque);
            let g = self.mvar_id(root);
            let mut cases = if self.m.info().matchers.contains_key(&m) {
                self.split_match(g, rhs)?
            } else {
                let major = self.m.fvar_id(*discrs.last().expect("casesOn has a major premise"));
                self.meta_cases(g, major, &[], false, None)?.into_iter().map(|c| c.g).collect()
            };
            while !cases.is_empty() {
                self.tac_eq_refl(&mut cases)?;
            }
            self.m.set_lctx(ctx);
            let proof = self.m.instantiate_mvars(root);
            let mut bs = params.clone();
            bs.extend([motive_p, alpha, beta, f, rel]);
            bs.extend(&discrs);
            bs.extend(&alts);
            let ty = self.m.mk_forall(&bs, goal)?;
            let value = self.m.mk_lambda(&bs, proof)?;
            let mut lparams = c.lparams.clone();
            lparams.extend([u, v]);
            Ok(Const { name, lparams, ty, kind: Kind::Thm { value: value.into(), all: Block::Alone }, unsafe_: false })
        })();
        self.m.set_lctx(saved);
        self.add_realized_const(m, r?)?;
        Ok(name)
    }

    /// `matcherPushArg` at `e`: the arg pusher's right side and the proof, with the matcher's further arguments.
    pub(super) fn push_matcher_arg_step(&mut self, e: Expr) -> R<Option<(Expr, Expr)>> {
        let Some(ma) = self.match_matcher_app(e, true) else { return Ok(None) };
        let Some(&farg) = ma.remaining.first() else { return Ok(None) };
        // `fun (y : α) _ => f y`, `f` mentioning neither binder.
        let E::Lam(_, _, _, b1) = self.m.st_ref().get(farg) else { return Ok(None) };
        let E::Lam(_, _, _, b2) = self.m.st_ref().get(b1) else { return Ok(None) };
        let E::App(fx, y) = self.m.st_ref().get(b2) else { return Ok(None) };
        if !matches!(self.m.st_ref().get(y), E::BVar(1)) || self.m.st_ref().has_loose_bvar(fx, 0) || self.m.st_ref().has_loose_bvar(fx, 1) {
            return Ok(None);
        }
        let f_expr = self.m.st().lower_loose(fx, 2, 2);
        let ft = self.m.infer(f_expr)?;
        let ft = self.m.with_transparency(crate::meta::Transparency::All, |m| m.whnf(ft))?;
        let E::Pi(bn, _, alpha, bb) = self.m.st_ref().get(ft) else { return Ok(None) };
        let beta = self.m.st().lam(bn, BI::Default, alpha, bb);
        // `isForallMotive`: the motive's body an arrow from the extra argument's type.
        let nd = ma.num_discrs;
        let s = self.m.lctx();
        let shapes = (|| {
            let (xs, t) = self.lambda_bounded(ma.motive, nd);
            let E::Pi(_, _, dom, body) = self.m.st_ref().get(t) else { return Ok(None) };
            if xs.len() != nd || self.m.st_ref().has_loose_bvar(body, 0) {
                return Ok(None);
            }
            let body = self.m.st().lower_loose(body, 1, 1);
            let motive2 = self.m.mk_lambda(&xs, body)?;
            let u_elim = self.m.get_level(body)?;
            let E::Pi(yn, _, ydom, hb) = self.m.st_ref().get(dom) else { return Ok(None) };
            let E::Pi(_, _, hdom, _) = self.m.st_ref().get(hb) else { return Ok(None) };
            let rel_body = self.m.st().lam(yn, BI::Default, ydom, hdom);
            let rel = self.m.mk_lambda(&xs, rel_body)?;
            Ok::<_, crate::meta::Ex>(Some((motive2, rel, u_elim)))
        })();
        self.m.set_lctx(s);
        let Some((motive2, rel, u_elim)) = shapes? else { return Ok(None) };
        let pusher = self.mk_match_arg_pusher(&ma)?;
        let mut levels = ma.matcher_levels.clone();
        if let Some(pos) = ma.uelim_pos {
            levels[pos] = u_elim;
        }
        let u = self.m.get_level(alpha)?;
        let v = {
            let s = self.m.lctx();
            let yn = self.m.n("y");
            let yv = self.m.push_local(yn, alpha, None, BI::Default, false);
            let by = self.m.st().app(beta, yv);
            let by = self.m.st().head_beta(by);
            let l = self.m.get_level(by);
            self.m.set_lctx(s);
            l?
        };
        levels.extend([u, v]);
        let pc = self.m.st().cnst(pusher, &levels);
        let mut proof = self.m.st().apps(pc, &ma.params);
        proof = self.m.st().apps(proof, &[motive2, alpha, beta, f_expr, rel]);
        proof = self.m.st().apps(proof, &ma.discrs);
        proof = self.m.st().apps(proof, &ma.alts);
        let pt = self.m.infer(proof)?;
        let pt = self.m.instantiate_mvars(pt);
        let Some((_, lhs, mut rhs)) = self.match_eq(pt)? else { return err("matcherPushArg: an equation expected") };
        let mut lhs = lhs;
        for &a in &ma.remaining[1..] {
            proof = self.congr_fun(lhs, rhs, proof, a)?;
            lhs = self.m.st().app(lhs, a);
            rhs = self.m.st().app(rhs, a);
        }
        Ok(Some((rhs, proof)))
    }

    /// `congrFun h a : f a = g a` for `h : f = g`.
    fn congr_fun(&mut self, f: Expr, g: Expr, h: Expr, a: Expr) -> R<Expr> {
        let ft = self.m.infer(f)?;
        let ft = self.m.whnf(ft)?;
        let E::Pi(x, _, d, b) = self.m.st_ref().get(ft) else { return err("congrFun: a function expected") };
        let beta = self.m.st().lam(x, BI::Default, d, b);
        let u = self.m.get_level(d)?;
        let s = self.m.lctx();
        let xv = self.m.push_local(x, d, None, BI::Default, false);
        let bx = self.m.st().instantiate1(b, xv);
        let v = self.m.get_level(bx);
        self.m.set_lctx(s);
        Ok(self.mk_const_app("congrFun", &[u, v?], &[d, beta, f, g, h, a]))
    }


}

impl<C: Core> Elab<C> {
    /// The proof of a structural unfolding equation `∀ xs, f xs = body` that one case split on the recursive
    /// argument (at `pos`) proves: its `casesOn`, each case by `Eq.refl` (the left side unrolls `brecOn` on the
    /// constructor, the right side reduces on it). `None` where a case is not definitional, or the argument's type
    /// has indices.
    /// Lean's structural `mkProof` of `c`'s unfolding equation `ty` (`∀ xs, c xs = body`): reflexivity, or `c`
    /// unfolded on the left, its `.brecOn` application rewritten once by `brecOn.eq`, and the goal that leaves proved
    /// by cases on the recursive argument.
    pub(in crate::elab) fn structural_unfold_proof(&mut self, c: Name, ty: Expr) -> R<Option<Expr>> {
        let saved = self.m.lctx();
        let exporting = self.replace_exporting(false);
        let zeta = self.m.enter_zeta_delta(true, Default::default());
        let r = self.structural_unfold_proof_core(c, ty);
        self.m.exit_zeta_delta(zeta);
        self.set_exporting(exporting);
        self.m.set_lctx(saved);
        r
    }

    fn structural_unfold_proof_core(&mut self, c: Name, ty: Expr) -> R<Option<Expr>> {
        let (xs, goal) = self.m.forall_telescope(ty);
        let Some((_, lhs, rhs)) = self.match_eq(goal)? else { return Ok(None) };
        // `deltaLHS`.
        let (f, args) = self.m.st_ref().app_args(lhs);
        let args = args.to_vec();
        let E::Const(n, us) = self.m.st_ref().get(f) else { return Ok(None) };
        if n != c {
            return Ok(None);
        }
        let Some(v) = self.m.instantiate_value(c, us) else { return Ok(None) };
        let lhs = self.m.st().beta(v, &args);
        // `findBRecOnLHS`: the `.brecOn` application under projections, with extra arguments.
        let Some((brec, wrap)) = self.find_brecon(lhs) else { return Ok(None) };
        let (bf, bargs) = self.m.st_ref().app_args(brec);
        let bargs = bargs.to_vec();
        let E::Const(bn, bus) = self.m.st_ref().get(bf) else { return Ok(None) };
        let eq_name = self.m.st().names.str(bn, "eq");
        if self.m.find(eq_name).is_none() {
            return Ok(None);
        }
        let thm = self.m.st().cnst_l(eq_name, bus);
        let thm_type = self.m.infer(thm)?;
        let tt = self.instantiate_forall(thm_type, &bargs)?;
        let thm = self.m.st().apps(thm, &bargs);
        let Some((bt, _, rw_rhs)) = self.match_eq(tt)? else { return Ok(None) };
        // The goal with the application rewritten, proved by cases; the original from it through `congrArg`.
        let new_lhs = self.rewrap(&wrap, rw_rhs);
        let new_goal = self.mk_eq(new_lhs, rhs)?;
        // `goUnfold` keeps the below dictionary let-bound, so rewriting the goal
        // cannot simplify away the recursive calls it shares with the right side.
        let E::App(rw_fn, rec_arg) = self.m.st_ref().get(rw_rhs) else { return Ok(None) };
        let rec_ty = self.m.infer(rec_arg)?;
        let r_name = self.m.n("r");
        let ctx = self.m.lctx();
        let r = self.m.push_local(r_name, rec_ty, Some(rec_arg), crate::expr::BI::Default, false);
        let goal_lhs = self.m.st().app(rw_fn, r);
        let goal_lhs = self.rewrap(&wrap, goal_lhs);
        let goal = self.mk_eq(goal_lhs, rhs)?;
        let rec_ctx = self.m.lctx();
        let saved = self.save_elab();
        let mv = self.m.new_mvar(goal, crate::meta::MKind::SyntheticOpaque);
        let g = self.mvar_id(mv);
        if let Some(failed) = self.eqn_proof_go(g, Some(c))? {
            let error = self.msg(crate::md!["no progress at goal\n", crate::meta::msg_data::MsgData::Goal(failed)]);
            self.restore_elab(&saved);
            return Err(crate::meta::Ex::error(error));
        }
        self.m.set_lctx(rec_ctx);
        let p2 = self.m.instantiate_mvars(mv);
        let p2 = self.m.mk_lambda(&[r], p2)?;
        self.m.set_lctx(ctx);
        let x = self.m.n("x");
        let xv = self.m.push_local(x, bt, None, crate::expr::BI::Default, false);
        let ctx_lhs = self.rewrap(&wrap, xv);
        let ctx_body = self.mk_eq(ctx_lhs, rhs)?;
        let ctx = self.m.mk_lambda(&[xv], ctx_body)?;
        let u = self.m.get_level(bt)?;
        let one = self.m.st().lv.succ(LevelStore::ZERO);
        let prop = self.m.st().sort(LevelStore::ZERO);
        let congr = self.mk_const_app("congrArg", &[u, one], &[bt, prop, brec, rw_rhs, ctx, thm]);
        let old_goal = self.mk_eq(lhs, rhs)?;
        let p = self.mk_const_app("Eq.mpr", &[LevelStore::ZERO], &[old_goal, new_goal, congr, p2]);
        Ok(Some(self.m.mk_lambda(&xs, p)?))
    }

    /// Lean's `isBRecOnRecursor`, including the recursors of nested inductive families.
    pub(in crate::elab) fn is_brec_on_recursor(&self, name: Name) -> bool {
        self.m.info().aux_recursors.contains(&name)
            && self.m.st_ref().names.last_str(name).is_some_and(|s| s == "brecOn" || s.starts_with("brecOn_"))
    }

    /// Lean's `findBRecOnLHS.go`: the `.brecOn` application `e` reaches through projections and applications, and
    /// the projections and extra arguments around it, innermost first.
    fn find_brecon(&mut self, e: Expr) -> Option<(Expr, Vec<(Option<(Name, crate::expr::ProjIndex)>, Vec<Expr>)>)> {
        let (f, xs) = self.m.st_ref().app_args(e);
        let xs = xs.to_vec();
        if let E::Proj(t, i, b) = self.m.st_ref().get(f) {
            let (brec, mut wrap) = self.find_brecon(b)?;
            wrap.push((Some((t, i)), xs));
            return Some((brec, wrap));
        }
        let E::Const(n, _) = self.m.st_ref().get(f) else { return None };
        if !self.is_brec_on_recursor(n) {
            return None;
        }
        let ft = self.m.infer(f).ok()?;
        let saved = self.m.lctx();
        let (ps, _) = self.m.forall_telescope(ft);
        self.m.set_lctx(saved);
        let arity = ps.len();
        if arity > xs.len() {
            return None;
        }
        let brec = self.m.st().apps(f, &xs[..arity]);
        Some((brec, vec![(None, xs[arity..].to_vec())]))
    }

    /// `x` put back in the projections and arguments `find_brecon` found around the `.brecOn` application.
    fn rewrap(&mut self, wrap: &[(Option<(Name, crate::expr::ProjIndex)>, Vec<Expr>)], x: Expr) -> Expr {
        let mut e = x;
        for (proj, args) in wrap {
            if let Some((t, i)) = proj {
                e = self.m.st().mk(E::Proj(*t, *i, e));
            }
            e = self.m.st().apps(e, args);
        }
        e
    }
}

/// Lean's reserved names: definition equations, matcher equations and splitters, and functional principles.
#[derive(Clone, Copy)]
pub(crate) enum Reserved {
    Eqn(Name),
    UnfoldEqn(Name),
    ConstUnfoldEqn(Name),
    MatchEqn(Name),
    MatchCongrEq(Name),
    FunInd(Name, bool),
    FunCases(Name, bool),
    /// A lattice-theoretic fixpoint's (co)induction principle: its function, whether the clique's, whether strong.
    FixpointInduct(Name, bool, bool),
    PartialCorrectness(Name, bool),
    /// A sparse `casesOn`'s `else_eq` (`SparseCasesOnEq.isName`).
    SparseCasesOnEq(Name),
    /// A spec theorem of an instance with `@[method_specs]` (`isSpecThmNameFor`).
    MethodSpec(Name),
    /// `f.congr_simp` of a constant `f` (`Meta/CongrTheorems`).
    CongrSimp(Name),
    /// `f.hcongr_N` of a constant `f`, at arity `N`.
    HCongr(Name, usize),
}

/// The arity of a `hcongr_N` suffix (`isHCongrReservedNameSuffix`): `N` a natural as `String.isNat` reads one,
/// digits with single `_` separators between them.
pub(in crate::elab) fn hcongr_suffix_arity(s: &str) -> Option<usize> {
    let digits = s.strip_prefix("hcongr_")?;
    let mut last_digit = false;
    let mut n: usize = 0;
    for b in digits.bytes() {
        if b == b'_' {
            if !last_digit { return None; }
            last_digit = false;
        } else if b.is_ascii_digit() {
            last_digit = true;
            n = n.saturating_mul(10).saturating_add((b - b'0') as usize);
        } else {
            return None;
        }
    }
    last_digit.then_some(n)
}

impl<C: Core> Elab<C> {
    /// `n` as a reserved name not yet realized: `f.eq_N` and `f.eq_def` exactly as `mkEqLikeNameFor` names them
    /// (`declFromEqLikeName`), `m.eq_N` and `m.splitter` of a matcher `m` (`isMatchEqName?`), a functional principle,
    /// or `f.congr_simp` and `f.hcongr_N` of any constant `f`.
    pub(crate) fn reserved_name(&mut self, n: Name) -> Option<Reserved> {
        if let Some(r) = self.reserved_fun_ind_name(n) {
            return Some(r);
        }
        if let Some((d, mutual, strong)) = self.reserved_fixpoint_induct_name(n) {
            return Some(Reserved::FixpointInduct(d, mutual, strong));
        }
        if let Some((d, mutual)) = self.reserved_partial_correctness_name(n) {
            return Some(Reserved::PartialCorrectness(d, mutual));
        }
        if let Some(i) = self.spec_theorem_instance(n) {
            return Some(Reserved::MethodSpec(i));
        }
        let names = &self.m.st_ref().names;
        let s = names.last_str(n)?.to_string();
        let p = names.prefix(n);
        if s == "congr_simp" {
            return self.m.find(p).is_some().then_some(Reserved::CongrSimp(p));
        }
        if let Some(arity) = hcongr_suffix_arity(&s) {
            return self.m.find(p).is_some().then_some(Reserved::HCongr(p, arity));
        }
        if s == "else_eq" {
            return self.m.info().sparse_cases_on.contains_key(&p).then_some(Reserved::SparseCasesOnEq(p));
        }
        if s.strip_prefix("congr_eq_").is_some_and(|k| !k.is_empty() && k.bytes().all(|b| b.is_ascii_digit())) {
            return self.m.info().matchers.contains_key(&p).then_some(Reserved::MatchCongrEq(p));
        }
        let eqn = s.strip_prefix("eq_").is_some_and(|idx| !idx.is_empty() && idx.bytes().all(|b| b.is_ascii_digit()));
        if !eqn && !matches!(s.as_str(), "eq_def" | "eq_unfold" | "splitter") {
            return None;
        }
        let user = self.private_to_user(p);
        if (eqn || s == "splitter") && p != user && self.m.info().matchers.contains_key(&user) {
            return Some(Reserved::MatchEqn(user));
        }
        if s == "splitter" { return None; }
        for d in [p, user] {
            // The body of an unexposed public definition is visible to the predicate.
            // Its equation theorem belongs to the module requesting it.
            let saved = self.replace_exporting(false);
            let safe = self.m.find(d).is_some_and(|k| !k.unsafe_ && matches!(k.kind, Kind::Def { .. }));
            self.set_exporting(saved);
            if safe && !self.m.info().matchers.contains_key(&d) && self.eq_like_name(d, &s) == n {
                return Some(match s.as_str() {
                    "eq_unfold" => Reserved::ConstUnfoldEqn(d),
                    "eq_def" => Reserved::UnfoldEqn(d),
                    _ => Reserved::Eqn(d),
                });
            }
        }
        None
    }

    /// Lean's `realizeConst` keyed on `n` when an earlier declaration's asynchronous proof realized it, off this
    /// branch: the realization context's result replayed into the branch, which makes no constant again.
    pub(in crate::elab) fn replay_found_realization(&mut self, n: Name) {
        self.replay_realization_of(n);
        if let Some(made) = self.realization_of(n) {
            for &c in made.iter() {
                self.note_realized(c);
                self.replayed.push(c);
            }
        }
        self.note_realized(n);
        self.aux_name_idx += 1;
    }

    /// Lean's reserved name actions for `n` when it is not a constant yet: realize the lemmas it names.
    pub(in crate::elab) fn realize_reserved(&mut self, n: Name) -> R<()> {
        if self.contains_on_branch(n) {
            self.replay_realization_of(n);
            return Ok(());
        }
        if self.m.find(n).is_some() {
            self.replay_found_realization(n);
            return Ok(());
        }
        match self.reserved_name(n) {
            Some(Reserved::Eqn(d)) => {
                self.eqns_for(d)?;
            }
            Some(Reserved::UnfoldEqn(d)) => {
                self.unfold_eqn_for(d, true)?;
            }
            Some(Reserved::ConstUnfoldEqn(d)) => {
                self.const_unfold_eqn_for(d)?;
            }
            Some(Reserved::MatchEqn(m)) => {
                self.match_eqns(m)?;
            }
            Some(Reserved::MatchCongrEq(m)) => {
                self.match_congr_eqns(m)?;
            }
            Some(Reserved::FunInd(d, unfolding)) => {
                self.derive_induction(unfolding, d)?;
            }
            Some(Reserved::FunCases(d, unfolding)) => {
                self.derive_cases(unfolding, d)?;
            }
            Some(Reserved::FixpointInduct(d, mutual, strong)) => {
                self.derive_fixpoint_induction(d, mutual, strong)?;
            }
            Some(Reserved::PartialCorrectness(d, mutual)) => {
                self.derive_partial_correctness(d, n, mutual)?;
            }
            Some(Reserved::SparseCasesOnEq(s)) => {
                // `getSparseCasesOnEq`'s `realizeConst`.
                self.realize_const(s, n, |me| {
                    let c = me.sparse_cases_on_eq_decl(s)?;
                    me.add_realized_const(s, c)
                })?;
            }
            Some(Reserved::MethodSpec(i)) => {
                self.gen_specs(i)?;
            }
            Some(Reserved::CongrSimp(f)) => {
                self.realize_congr_simp_const(f)?;
            }
            Some(Reserved::HCongr(f, arity)) => {
                self.realize_hcongr_const(f, n, arity)?;
            }
            None => {}
        }
        Ok(())
    }
}
