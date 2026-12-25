//! Lean's delta deriving (`processDefDeriving` of `Lean.Elab.Deriving.Basic`): an instance for a definition, found by
//! putting the definition's body where the class takes it, and stated for the definition.
use super::decl::{AuxDecl, AuxKind};
use super::instances::AttrKind;
use super::{err, Elab, Postpone, R};
use crate::core::Core;
use crate::env::Kind;
use crate::expr::{Expr, BI, E};
use crate::meta::{catch, Ex, MKind};
use crate::name::Name;
use crate::syntax::Syntax;

/// What deriving is asked for.
enum Target {
    /// The definition a `deriving` clause is on (its variables: `lambdaTelescope`).
    Clause(Name),
    /// What a `deriving instance … for` names.
    Named(Name),
    Term(Syntax),
}

impl<C: Core> Elab<C> {
    /// `elabMutualDef`'s `processDeriving`: the classes of the clause on the definition `decl`.
    pub(super) fn derive_for_definition(&mut self, decl: Name, classes: &[Syntax]) -> R<()> {
        self.delta_derive(vec![(Target::Clause(decl), None)], classes, false)
    }

    /// Lean's `elabDefDeriving`: `deriving instance classes for targets` where one of the targets is a definition or
    /// a term.
    pub(super) fn derive_for_terms(&mut self, targets: &[Syntax], classes: &[Syntax], noncomputable: bool) -> R<()> {
        let mut all = Vec::new();
        for t in targets {
            let target = if t.is_ident() {
                let name = self.resolve_deriving_ident(t)?;
                if !matches!(self.m.const_kind(name), Some(Kind::Def { .. })) {
                    return err(format!("Declaration `{}` is not a definition.", self.m.st_ref().names.display(name)));
                }
                Target::Named(name)
            } else {
                Target::Term(t.clone())
            };
            all.push((target, Some(t.clone())));
        }
        self.delta_derive(all, classes, noncomputable)
    }

    fn delta_derive(&mut self, targets: Vec<(Target, Option<Syntax>)>, classes: &[Syntax], noncomputable: bool) -> R<()> {
        for (target, reference) in targets {
            for class in classes {
                // `runTermElabM`: the section variables, and nothing left of the command before.
                self.reset();
                self.scope.sync(&mut self.m);
                let lctx = self.m.lctx();
                let level_names = std::mem::replace(&mut self.level_names, self.scope.univs.clone());
                let exporting = self.replace_exporting(false);
                let before = self.aux_decls.len();
                let reference = reference.clone().unwrap_or_else(|| self.get_ref().clone());
                let r = self.with_ref(&reference, |me| me.with_command_aux_names(|me| me.with_core_messages(|me| {
                    let vars = me.scope.vars.clone();
                    let (_, autos) = me.elab_section_vars(&vars, vars.len())?;
                    if !autos.is_empty() {
                        return Err(super::lean_meta::unsupported("deriving for a definition under variables that bind others"));
                    }
                    me.derive_from_body(&target, class, noncomputable)
                })));
                self.set_exporting(exporting);
                self.level_names = level_names;
                self.m.set_lctx(lctx);
                let instance = r?;
                self.publish_aux_decls_from(before)?;
                let name = instance.name;
                if instance.proposition {
                    self.add_instance(name, AttrKind::Global, 1000u32.into())?;
                } else {
                    self.register_instance(name, AttrKind::Global, 1000)?;
                }
                self.add_declaration_ranges(name, &reference, &reference);
            }
        }
        Ok(())
    }

    /// `processDefDeriving` up to the addition of the instance, which is queued.
    fn derive_from_body(&mut self, target: &Target, class: &Syntax, noncomputable: bool) -> R<Derived> {
        let of_params = |me: &mut Self, n: Name| -> R<Expr> {
            let Some(ps) = me.m.find(n).map(|c| c.lparams.clone()) else { return Err(Ex::error(me.unknown_constant(n))) };
            let us: Vec<crate::level::Level> = ps.iter().map(|&p| me.m.st().lv.param(p)).collect();
            Ok(me.m.st().cnst(n, &us))
        };
        let decl = match target {
            Target::Clause(n) => {
                let c = of_params(self, *n)?;
                let value = self.body_of(c)?;
                let (xs, _) = self.lambda_telescope(value);
                self.m.st().apps(c, &xs)
            }
            Target::Named(n) => of_params(self, *n)?,
            Target::Term(t) => {
                let e = self.with_synthesize(|me| me.elab_term(t, None, true, true))?;
                self.m.instantiate_mvars(e)
            }
        };
        let decl = self.m.whnf_core(decl)?;
        let (head, args) = self.m.st().app_args(decl);
        let E::Const(name, _) = self.m.st().get(head) else {
            return self.throw_msg(crate::md!["Failed to delta derive instance, expecting a term of the form `C ...` where `C` is a constant, given ", decl]);
        };
        let exposed = !self.module_file || self.m.has_exposed_body(name);
        self.with_exporting(exposed, |me| {
            let value = me.body_of(head)?;
            let mut value = me.m.st().beta(value, &args);
            // The value's variables, which the class cannot name.
            let mut xs = Vec::new();
            while let E::Lam(n, bi, d, b) = me.m.st().get(value) {
                let d = me.m.st().instantiate_rev(d, &xs);
                let n = me.inaccessible(n);
                xs.push(me.m.push_local(n, d, None, bi, false));
                value = b;
            }
            let value = me.m.st().instantiate_rev(value, &xs);
            let decl = me.m.st().apps(decl, &xs);
            me.without_err_to_sorry(|me| {
                let errors = me.own_error_count();
                let class = me.elab_term(&class.arg(1), None, true, true)?;
                me.synthesize(Postpone::Partial)?;
                if me.own_error_count() > errors {
                    return Err(Ex::abort_term());
                }
                let class = me.m.instantiate_mvars(class);
                let (_, class) = me.m.forall_telescope(class);
                let (ty, found) = me.instance_from_body(class, name, decl, value)?;
                let before = me.mk_value_type_closure(ty, found, true)?;
                // Named before `wrapInstance`, which names its auxiliary definitions after the instance.
                let ns = me.scope.ns;
                let base = me.base_name_with_suffix("inst", before.ty)?;
                let full = me.m.st().names.append_scoped(ns, base);
                let mut instance = me.unused_base_name(full)?;
                if me.m.st_ref().names.is_private(name) {
                    instance = me.mk_private_name(instance);
                }
                let meta = me.scope.meta || me.is_marked_meta(name)?;
                let wrapped = if me.m.opts().wrap_inferred_instances {
                    me.with_aux_name_base(instance, |me| me.with_new_mctx_depth(|me| {
                        let exposed = me.exporting();
                        let wrapped = me.wrap_instance(found, ty, meta, exposed)?;
                        Ok(me.m.instantiate_mvars(wrapped))
                    }))?
                } else {
                    found
                };
                let c = me.mk_value_type_closure(ty, wrapped, true)?;
                let proposition = me.m.is_prop(c.ty)?;
                let kind = if proposition { AuxKind::Thm } else { AuxKind::Def(me.regular_hints(c.value)) };
                let exported = me.aux_export(instance, kind);
                me.add_aux_decl(AuxDecl {
                    name: instance, lparams: c.level_params, ty: c.ty, value: c.value, kind, exported, unsafe_: false, partial: false,
                    check_limit: None, kernel_replacement: None, all: crate::env::Block::Alone,
                }, None, None)?;
                if meta {
                    me.mark_meta(instance);
                }
                if !proposition && (noncomputable || me.scope.noncomputable) {
                    me.mark_compute_kind(instance, super::predef::ComputeKind::Noncomputable);
                }
                Ok(Derived { name: instance, proposition })
            })
        })
    }

    /// The value of the definition `c` (a constant with its levels).
    fn body_of(&mut self, c: Expr) -> R<Expr> {
        let E::Const(n, us) = self.m.st().get(c) else { unreachable!("a constant") };
        let value = if matches!(self.m.const_kind(n), Some(Kind::Def { .. })) { self.m.instantiate_value(n, us) } else { None };
        match value {
            Some(v) => Ok(v),
            None => err(format!("Failed to delta derive instance, `{}` is not a definition.", self.m.st_ref().names.display(n))),
        }
    }

    /// Lean's `mkInst`: the instance type for `decl_val` and an instance found for `val`, the body of `decl`, put in
    /// the place of an explicit argument of `class` that is no output, the body unfolded further when none will do.
    fn instance_from_body(&mut self, class: Expr, decl: Name, decl_val: Expr, val: Expr) -> R<(Expr, Expr)> {
        let class = self.m.whnf_core(class)?;
        let (cls, given) = self.m.st().app_args(class);
        // `forallMetaTelescopeReducing`.
        let mut ty = self.m.infer(cls)?;
        let (mut xs, mut infos) = (Vec::new(), Vec::new());
        loop {
            let E::Pi(_, bi, d, b) = self.m.st().get(ty) else {
                let reduced = self.m.whnf(ty)?;
                if !matches!(self.m.st().get(reduced), E::Pi(..)) {
                    break;
                }
                ty = reduced;
                continue;
            };
            let x = self.m.new_mvar(d, MKind::Natural);
            xs.push(x);
            infos.push(bi);
            ty = self.m.st().instantiate1(b, x);
        }
        let ids: Vec<u32> = xs.iter().map(|&x| match self.m.st().get(x) {
            E::MVar(m) => m,
            _ => unreachable!("a metavariable"),
        }).collect();
        for (&m, &y) in ids.iter().zip(&given) {
            self.m.assign(m, y);
        }
        let applied = self.m.st().apps(cls, &xs);
        let shown = self.m.st_ref().names.display(decl).to_string();
        let instantiated = self.m.instantiate_mvars(applied);
        let Some(class_name) = self.m.is_class(instantiated)? else {
            return self.throw_msg(crate::md!["Failed to delta derive instance for `", crate::meta::msg_data::MsgData::Name(decl), "`, not a class: ", instantiated]);
        };
        let failure = format!("Failed to delta derive `{}` instance for `{shown}`", self.m.st_ref().names.display(class_name));
        let mut insts = Vec::new();
        for (&m, &bi) in ids.iter().zip(&infos) {
            if bi == BI::Inst && !self.m.is_assigned(m) {
                self.m.set_mvar_kind(m, MKind::Synthetic);
                insts.push(m);
            }
        }
        let found = self.m.new_mvar(applied, MKind::Synthetic);
        let E::MVar(found_id) = self.m.st().get(found) else { unreachable!("a metavariable") };
        insts.push(found_id);
        let mut val = val;
        loop {
            val = self.m.whnf_core(val)?;
            let state = self.save_elab();
            let val_ty = self.m.infer(val)?;
            let mut fits = false;
            for i in 0..xs.len() {
                if infos[i] != BI::Default {
                    continue;
                }
                let at = self.m.mdecl(ids[i]).ty;
                let out = { let k = self.m.k().out_param; matches!(self.m.st().app_args(at), (f, a) if a.len() == 1 && self.m.st_ref().is_const_of(f, k)) };
                if out {
                    continue;
                }
                // An argument given in the class, other than `_`, is not for the definition to fill.
                let x = self.m.instantiate_mvars(xs[i]);
                let x = self.m.whnf_r(x)?;
                let (head, _) = self.m.st().app_args(x);
                if !matches!(self.m.st().get(head), E::MVar(_)) {
                    continue;
                }
                if !(self.def_eq_guarded(at, val_ty) && self.def_eq_guarded(xs[i], val)) {
                    self.restore_elab(&state);
                    continue;
                }
                fits = true;
                let errors = self.own_error_count();
                let done = self.synth_app_inst_mvars(&insts, applied).and_then(|()| self.synthesize(Postpone::No)).map(|()| true);
                let done = catch(done, |_| Ok(false))?;
                if !done || self.own_error_count() > errors {
                    self.restore_elab(&state);
                    continue;
                }
                // The instance arguments of the definition itself, equal to those of its body.
                let mut stated = xs.clone();
                stated[i] = decl_val;
                for j in 0..xs.len() {
                    if infos[j] != BI::Inst {
                        continue;
                    }
                    let origin = self.m.instantiate_mvars(xs[j]);
                    let ty = self.m.infer(xs[j])?;
                    let ty = self.m.instantiate_mvars(ty);
                    let ty = self.m.st().replace(ty, &mut |_, e, _| (e == val).then_some(decl_val));
                    if let Some(own) = self.m.synth_instance(ty)? {
                        if !self.m.is_def_eq(origin, own)? {
                            return err(format!("{failure}, instance diamond: the instance for the target type is not definitionally equal to the instance for the underlying type"));
                        }
                        stated[j] = own;
                    }
                }
                let ty = self.m.st().apps(cls, &stated);
                return Ok((self.m.instantiate_mvars(ty), self.m.instantiate_mvars(found)));
            }
            match self.m.unfold_definition(val)? {
                Some(next) => val = next,
                None if fits => return err(format!("{failure}.")),
                None => return err(format!("{failure}, the class has no explicit non-out-param parameters where the definition can be inserted.")),
            }
        }
    }
}

/// The instance made: its name, and whether it is of a proposition.
struct Derived {
    name: Name,
    proposition: bool,
}
