//! Lean's `axiom` (`elabAxiom`) and `example` declarations in a file build.
use super::{Elab, Postpone};
use crate::core::Core;
use crate::expr::Expr;
use crate::meta::R;
use crate::name::Name;
use crate::syntax::Syntax;

impl<C: Core> Elab<C> {
    /// `elabAxiom`: the type over its binders and the section variables it uses, its universe level metavariables
    /// made parameters, added as an axiom, then the declaration's attributes (hook in `file_declaration`).
    pub(super) fn file_axiom(&mut self, c: &Syntax) -> R<()> {
        let name = self.file_decl_name(c)?;
        self.with_aux_name_base(name, |me| me.with_core_messages(|me| me.file_axiom_named(c, name)))
    }

    fn file_axiom_named(&mut self, c: &Syntax, name: Name) -> R<()> {
        let mods = c.arg(0);
        let d = c.arg(1);
        let private = self.decl_private(&mods);
        self.reset();
        self.hide_existing_file_targets(&[name]);
        self.decl_name = name;
        self.set_exporting(!private);
        self.add_builtin_declaration_ranges(name, c);
        let decl_id = d.arg(1);
        let id = decl_id.arg(0).ident_name().unwrap_or(Name::ANON);
        let short = self.short_decl_name(&decl_id, id, mods.arg(3).has_atom("protected"))?;
        self.check_not_section_var(c, short)?;
        let mut user_univs = self.scope.univs.clone();
        if decl_id.arg(1).nargs() > 0 {
            user_univs.extend(decl_id.arg(1).arg(1).args().iter().filter_map(|u| u.ident_name()));
        }
        let saved_univs = std::mem::replace(&mut self.level_names, user_univs.clone());
        self.scope.sync(&mut self.m);
        let lctx = self.m.lctx();
        let before = self.aux_decls.len();
        let attrs = self.elab_attr_instances(mods.arg(1).arg(0).arg(1).args())?;
        // A public axiom's type is a signature: elaborated in the public scope, as stock's `withExporting`.
        let r = self.with_public_def_view(|me| me.axiom_type(&d.arg(2), short, &user_univs, &attrs));
        self.m.set_lctx(lctx);
        self.level_names = saved_univs;
        let (lparams, ty) = r?;
        self.commit_aux_since(before)?;
        let unsafe_ = mods.arg(5).nargs() > 0;
        let export = self.aux_export(name, super::decl::AuxKind::Axiom);
        let axiom = crate::env::Const { name, lparams, ty, kind: crate::env::Kind::Axiom, unsafe_ };
        // `elabAxiom`'s `addDecl`, at the command.
        self.warn_if_uses_sorry(c, &[&axiom])?;
        self.install_const(axiom, export)?;
        self.register_name_prefixes(name)?;
        let added = self.m.env_get(name).cloned().expect("a constant add_const added");
        self.effects.consts.push(added);
        self.m.set_hidden(&[]);
        let previous = std::mem::replace(&mut self.decl_attrs, true);
        let result = (|| {
            self.apply_decl_attrs_at(name, &attrs, false)?;
            if self.extern_decls.contains(&name) {
                self.compile_published(&[name])?;
            }
            let binders = self.decl_binders(c);
            self.add_doc(name, &mods, binders)?;
            self.apply_decl_attrs_at(name, &attrs, true)?;
            self.finish_predef_realizations(&[super::decl::PreDefRealization::Enable(name)])
        })();
        self.decl_attrs = previous;
        result?;
        self.add_decl_binder_info(&d.arg(1), name, true)
    }

    /// The axiom's type and universe parameters from its signature `sig` (`declSig`).
    /// The axiom's type, its own name `short` not bound implicitly in it (`withAutoBoundImplicitForbiddenPred`).
    fn axiom_type(&mut self, sig: &Syntax, short: Name, user_univs: &[Name], attrs: &[Syntax]) -> R<(Vec<Name>, Expr)> {
        let vars = self.scope.vars.clone();
        let (var_fvars, var_autos) = self.with_auto_bound(|me| {
            let mut xs = Vec::new();
            for v in &vars {
                let t = me.elab_type(&v.ty)?;
                me.synthesize(Postpone::Yes)?;
                let x = me.m.push_local(v.name, t, None, v.bi, false);
                me.section_fvars.push((v.uid, x));
                xs.push(x);
            }
            me.synthesize(Postpone::No)?;
            Ok(xs)
        })?;
        let var_fvars = self.add_auto_bound_inferring_names(var_autos, var_fvars, &mut [])?;
        self.decl_doc_lctx = Some((self.m.lctx(), self.reset_generation));
        // `scopeLevelNames`: those of the scope and the section variables, not the axiom's own.
        let explicit = &user_univs[self.scope.univs.len()..];
        let scope_univs: Vec<Name> = self.level_names.iter().copied().filter(|u| !explicit.contains(u)).collect();
        let binders: Vec<Syntax> = sig.arg(0).args().to_vec();
        let ty_stx = sig.arg(1).arg(1);
        let ((xs, ty), autos) = self.with_deprecation_attrs(attrs, |me| me.with_auto_bound_forbidding(&[short], |me| me.elab_binders_then(&binders, |me, xs| {
            let ty = me.elab_type(&ty_stx)?;
            me.synthesize(Postpone::No)?;
            Ok((xs, ty))
        })))?;
        let mut ty = ty;
        let xs = self.add_auto_bound(autos, xs, std::slice::from_mut(&mut ty))?;
        let ty = self.m.instantiate_mvars(ty);
        let ty = self.m.mk_forall(&xs, ty)?;
        let var_ids: Vec<u32> = var_fvars.iter().map(|&x| self.m.fvar_id(x)).collect();
        let ty = self.m.mk_binding(false, &var_ids, ty, true)?;
        let ty = self.level_mvar_to_param(ty, false);
        let ty = self.m.instantiate_mvars(ty);
        if self.m.st().ex.has_any_mvar(ty) {
            return self.throw_msg(crate::md!["don't know how to synthesize placeholder in the axiom's type: ", ty]);
        }
        let lparams = self.sort_level_params(&scope_univs, user_univs, &[ty])?;
        Ok((lparams, ty))
    }

    /// An `example`: elaborated as the definition `_example` Lean's `mkDefViewOfExample` makes of it, and nothing
    /// it adds kept (Lean elaborates it without modifying the environment) (hook in `file_declaration`).
    pub(super) fn file_example(&mut self, c: &Syntax) -> R<()> {
        let c = self.example_as_def(c);
        // `expandDeclId`'s `mkDeclName`: private in a module file unless `public` (`applyVisibility`).
        let name = self.file_decl_name_ex(&c, true)?;
        // `runTermElabM` elaborates the section variables before `elabMutualDef`'s `withoutModifyingEnv`, under
        // `elabDeclaration`'s `withExporting (isExporting := scope.isPublic)`: what they record is kept. An error is the
        // declaration's, reported where it elaborates them again.
        self.reset();
        let vars = self.scope.vars.clone();
        let lctx = self.m.lctx();
        let messages = self.messages.clone();
        // `runTermElabM`'s universe names: the scope's.
        let level_names = std::mem::replace(&mut self.level_names, self.scope.univs.clone());
        let saved = self.save_elab();
        let before = self.aux_decls.len();
        let var_res = self.with_command_aux_names(|me| {
            me.with_exporting(me.scope.public, |me| me.elab_section_vars(&vars, vars.len()))
        });
        if var_res.is_ok() {
            self.publish_aux_decls_from(before)?;
        } else {
            self.restore_elab(&saved);
            self.messages = messages;
        }
        self.level_names = level_names;
        self.m.set_lctx(lctx);
        self.reset();
        self.m.set_hidden(&[]);
        self.decl_name = name;
        let public = self.module_file && c.arg(0).arg(2).has_atom("public");
        self.with_example_env(|me| {
            me.set_exporting(public);
            let vars = me.scope.vars.clone();
            let r = me.elab_declaration(&c, &vars);
            me.file_declaration_add(std::slice::from_ref(&c), &[name], &[true], r)
                .map(|()| me.log_goals_accomplished_fork(std::slice::from_ref(&c), &[name], &[true]))
        })
    }

    /// `mkDefViewOfExample` on the `example` command `c`: the definition `_example`, its identifier at the `example`
    /// keyword (`mkIdentFrom stx[0]`).
    pub(super) fn example_as_def(&mut self, c: &Syntax) -> Syntax {
        let d = c.arg(1);
        let (null, decl_id, def) = (self.k.null, self.m.n("Lean.Parser.Command.declId"), self.k.definition);
        let mut ident = Syntax::ident(self.m.n("_example"));
        ident.1 = d.arg(0).1;
        let id = Syntax::node(decl_id, vec![ident, Syntax::node(null, Vec::new())]);
        let mut keyword = Syntax::atom("def");
        keyword.1 = d.arg(0).1;
        let as_def = Syntax::node(def, vec![keyword, id, d.arg(1), d.arg(2), Syntax::node(null, Vec::new())]);
        let mut args = c.args().to_vec();
        args[1] = as_def;
        Syntax::node(c.kind(), args)
    }

    /// `elabMutualDef`'s `withoutModifyingEnv` for a block with an example: `f` adds, gives attributes and compiles
    /// in a discarded environment branch; its messages (compiler traces) stay, its constants and code go with the
    /// branch.
    pub(super) fn with_example_env(&mut self, f: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        // The example's separate kernel queue can refer to declarations the enclosing command has published.
        self.m.submit_pending_kernel_declarations()?;
        self.set_exporting(false);
        self.with_discarded_environment(|me| {
            me.with_core_messages(|me| {
                me.in_example = true;
                let r = f(me).and_then(|()| me.after_compilation());
                // Check an elaborated example before discarding its environment. An example with its
                // own elaboration errors already has its diagnostic (and avoids surfacing unrelated
                // kernel refusals on error-recovered bodies, e.g. indexed projections in `invalidProjection`).
                let check = me.scope_option("debug.skipKernelTC").as_deref() != Some("true");
                r.and_then(|()| {
                    if !check || me.has_errors()? {
                        Ok(())
                    } else {
                        me.report_command_kernel_refusals(0)
                    }
                })
            })
        })
    }

    /// Run a branch whose native and Lean environments are discarded at its end. A result that refers to branch
    /// terms or Lean objects must be transported into an owned packet before `f` returns.
    pub(super) fn with_discarded_environment<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let entries = self.new_entries.len();
        let effects = std::mem::take(&mut self.effects);
        let realized = self.async_realized.clone();
        let branch_realized = self.branch_realized.clone();
        let simp_const_thms = self.simp_const_thms.clone();
        let rec_eqn_infos = self.rec_eqn_infos.clone();
        let realized_undo = self.realized_undo.len();
        let lean_environment = super::lean_meta::environment_checkpoint::<C>();
        let branch = self.enter_discarded_branch();
        let matchers = self.module_matchers.len();
        let aux_lemmas = self.module_aux_lemmas.len();
        let aux_restore = self.aux_restore.len();
        let marked_meta = self.marked_meta.len();
        let namespaces = self.new_namespaces.len();
        let scope = self.scope.clone();
        scope.sync(&mut self.m);
        // An example's constants, metadata and native caches live in a discarded environment branch.
        let env = self.m.realization_environment(false);
        let first_installation = self.m.env().len();
        let mut inner = self.m.fork_realization(&env);
        inner.replace_recursion_depth(self.m.recursion_depth());
        let parent = std::mem::replace(&mut self.m, inner);
        let diagnostics = std::mem::take(&mut self.pending_diagnostics);
        // Outside the header and body, on the command's name generator, whose forks outlast the environment.
        let outer = self.in_example;
        let r = f(self);
        let made: Vec<Name> = self.effects.consts.iter().map(|c| c.name).chain(self.aux_decls.iter().map(|d| d.name)).collect();
        // A replay can give the example effects for a constant already installed in its parent.
        let installed: Vec<Name> = made.iter().copied().filter(|&n| {
            self.m.env().index_of(n).is_some_and(|i| i >= first_installation)
        }).collect();
        self.m.retract_all_pending_decide();
        let retracted = self.m.retract_declarations(&installed);
        let retired = branch.map_or(Ok(()), |epoch| self.retire_discarded(&made, epoch));
        self.freeze_info_trees();
        self.freeze_diagnostics();
        self.pending_diagnostics = diagnostics;
        let inner = std::mem::replace(&mut self.m, parent);
        self.m.restore_realization(inner);
        super::lean_meta::restore_environment::<C>(&lean_environment, true);
        self.in_example = outer;
        if !super::lean_meta::in_forwarded_command::<C>() {
            self.freeze_diagnostics();
        }
        super::lean_meta::forget_terms::<C>();
        self.scope = scope;
        self.new_entries.truncate(entries);
        self.effects = effects;
        self.async_realized = realized;
        self.branch_realized = branch_realized;
        self.simp_const_thms = simp_const_thms;
        self.rec_eqn_infos = rec_eqn_infos;
        self.realized_undo.truncate(realized_undo);
        self.module_matchers.truncate(matchers);
        self.module_aux_lemmas.truncate(aux_lemmas);
        self.aux_restore.truncate(aux_restore);
        self.marked_meta.truncate(marked_meta);
        // The namespaces its auxiliary declarations registered go with it (those already exported stay visible).
        for ns in self.new_namespaces.drain(namespaces..) {
            self.file_namespaces.remove(&ns);
        }
        self.aux_decls.clear();
        r.and_then(|value| retracted.and(retired).map(|()| value))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::branch_terms::{BranchTerms, TermRoots};
    use crate::env::{Const, Env, Kind, Store};
    use crate::info::Info;
    use crate::meta::Meta;
    use crate::modules::Exported;

    #[test]
    fn discarded_environment_returns_an_owned_result_and_restores_constants() {
        let mut e = Elab::new(Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default()));
        let result = e.with_discarded_environment(|e| {
            let name = e.m.st.names.of("Proof.temporary");
            let ty = e.m.st.prop();
            e.m.add_const(Const { name, lparams: Vec::new(), ty, kind: Kind::Axiom, unsafe_: false }, Exported::AsIs);
            assert!(e.m.find(name).is_some());
            e.effects.consts.push(e.m.find(name).unwrap().clone());
            Ok(BranchTerms::capture(&e.m.st, &TermRoots { names: vec![name], levels: Vec::new(), exprs: vec![ty] }))
        }).unwrap();
        let roots = result.replay(&mut e.m.st);
        assert_eq!(e.m.st.names.display(roots.names[0]), "Proof.temporary");
        assert!(e.m.find(roots.names[0]).is_none());
        assert!(e.effects.consts.is_empty());
    }
}
