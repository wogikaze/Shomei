//! The invariant and termination clauses of collection and unbounded loops (BuiltinDo.For).
use super::{DoCont, DoCtx, MutVar};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::log::Severity;
use crate::elab::stx_tmpl::Bind::One;
use crate::expr::{E, Expr};
use crate::meta::{R, err};
use crate::syntax::Syntax;

pub(super) struct ForInApp<'a> {
    pub(super) xs: Expr,
    pub(super) init: Expr,
    pub(super) body: Expr,
    pub(super) sigma: Expr,
    pub(super) muts: &'a [MutVar],
    pub(super) early_return: bool,
}

impl<C: Core> Elab<C> {
    pub(super) fn warn_intrinsic_syntax(&mut self, keyword: &Syntax, kind: &str) -> R<()> {
        if self.scope_option("experimental.intrinsic").as_deref() != Some("true") {
            let what = keyword.atom_val().unwrap_or_default();
            self.log_at(keyword, Severity::Warning, format!(
                "The `{what}` {kind} is part of the experimental intrinsic verification syntax; `set_option experimental.intrinsic true` acknowledges its experimental status and silences this warning."
            ).into())?;
        }
        Ok(())
    }

    fn assertion_language(&mut self, monad: Expr) -> R<Option<Expr>> {
        let name = self.n("Std.WP.WPMonad");
        if self.m.find(name).is_none() { return Ok(None); }
        let cls = self.const_fresh(name);
        let ty = self.m.infer(cls)?;
        let (args, _) = self.forall_meta_telescope(ty);
        let [m, pred, ..] = args.as_slice() else { return Ok(None) };
        if !self.m.is_def_eq(*m, monad)? { return Ok(None); }
        let ty = self.m.st().apps(cls, &args);
        match self.m.synth_instance(ty) {
            Ok(Some(_)) => {
                let pred = self.m.instantiate_mvars(*pred);
                Ok((!self.m.st_ref().has_mvar(pred)).then_some(pred))
            }
            Ok(None) => Ok(None),
            Err(ex) if ex.is_stuck() => Ok(None),
            Err(ex) => Err(ex),
        }
    }

    fn assertion_fun(&mut self, clause: &Syntax, what: &str, binders: &[Syntax], body: Syntax, pred: Option<Expr>) -> R<Syntax> {
        if binders.is_empty() { return Ok(body); }
        let f = self.ds_fun(binders.to_vec(), body);
        let Some(mut ty) = pred else { return Ok(f) };
        let mut domains = Vec::new();
        while let E::Pi(_, _, d, b) = self.m.st_ref().get(ty) {
            domains.push(d);
            ty = b;
        }
        if binders.len() > domains.len() {
            let takes = if domains.len() == 1 { "one argument".into() } else { format!("{} arguments", domains.len()) };
            let has = if binders.len() == 1 { "one binder".into() } else { format!("{} binders", binders.len()) };
            return self.with_ref(clause, |_| err(format!("The {what} of a loop in this monad takes {takes}, and this clause has {has}. The loop's mutable variables are named without binding them.")));
        }
        let mut expected = self.ds_hole();
        for &d in domains[..binders.len()].iter().rev() {
            let t = self.expr_to_syntax(d)?;
            expected = self.q_arrow(t, expected);
        }
        Ok(self.q_ascription(f, expected))
    }

    fn invariant_parts(&mut self, clause: &Syntax) -> R<(Vec<Syntax>, Syntax)> {
        let f = clause.arg(1);
        if f.kind() != self.k.basic_fun { return err("unsupported syntax"); }
        if let Some(spec) = f.arg(1).args().first() {
            return self.with_ref(&spec.arg(1), |_| err("The `invariant` clause takes no type ascription covering all its binders; ascribe the type on an individual binder, as in `invariant (pref : List α) suff => ...`."));
        }
        Ok((f.arg(0).args().to_vec(), f.arg(3)))
    }

    fn state_pattern(&mut self, g: &ForInApp<'_>) -> Syntax {
        let mut vars = Vec::new();
        if g.early_return { vars.push(self.ds_hole()); }
        vars.extend(g.muts.iter().map(|v| v.ident.clone()));
        if g.early_return && g.muts.is_empty() { vars.push(self.ds_hole()); }
        match vars.len() {
            0 => self.ds_hole(),
            1 => vars.pop().unwrap(),
            _ => {
                let vars = crate::elab::deriving_stx::sep(vars, ",");
                self.stx(r#"(Lean.Parser.Term.anonymousCtor "⟨" $xs "⟩")"#, &[("xs", One(self.null(vars)))])
            }
        }
    }

    fn loop_state_fun(&mut self, g: &ForInApp<'_>, mut binders: Vec<Syntax>, mut body: Syntax) -> Syntax {
        for var in g.muts.iter().filter(|v| v.erased) {
            let out = self.quoted_global("Erased.out");
            let val = self.ds_app(out, vec![var.ident.clone()]);
            let let_ = self.ds_let(var.ident.clone(), val, body);
            let cfg = self.stx(r#"(Lean.Parser.Term.letConfig (null (Lean.Parser.Term.letPosOpt "+" (Lean.Parser.Term.letOptZeta "zeta"))))"#, &[]);
            body = let_.set_arg(1, cfg);
        }
        binders.push(self.state_pattern(g));
        self.ds_fun(binders, body)
    }

    fn for_in_gadget(&mut self, ctx: &DoCtx<C>, g: &ForInApp<'_>, reference: &Syntax, name: &str, annotations: Vec<Syntax>) -> R<Expr> {
        let gadget = self.n(name);
        if self.m.find(gadget).is_none() {
            return self.with_ref(reference, |_| err("a loop annotation elaborates to a `vcgen` gadget; add `import Std.WP` to use it."));
        }
        let mut args = vec![self.expr_to_syntax(g.xs)?, self.expr_to_syntax(g.init)?, self.expr_to_syntax(g.body)?];
        args.extend(annotations);
        let call = self.ds_app(Syntax::ident(gadget), args);
        let ty = self.monad_app(ctx, g.sigma)?;
        self.elab_wp_gadget(call, ty)
    }

    pub(super) fn elab_do_assertion(&mut self, ctx: &DoCtx<C>, stx: &Syntax, dec: DoCont<C>) -> R<Expr> {
        let keyword = stx.arg(0);
        let assertion = stx.arg(1);
        let predicate = if assertion.kind() == self.k.basic_fun {
            Syntax::node(self.k.fun_, vec![Syntax::atom("fun"), assertion])
        } else {
            assertion
        };
        let gadget = self.n("Std.WP.Gadget.assertGadget");
        if self.m.find(gadget).is_none() {
            return self.with_ref(&keyword, |_| err("the `assert` element elaborates to a `vcgen` gadget; add `import Std.WP` to use it."));
        }
        self.warn_intrinsic_syntax(&keyword, "element")?;
        let dec = self.ensure_unit_at(ctx, dec, &keyword)?;
        let head = self.quoted_global("Std.WP.Gadget.assertGadget");
        let call = self.ds_app(head, vec![predicate]);
        let unit = self.punit(ctx);
        let ty = self.monad_app(ctx, unit)?;
        let action = self.elab_wp_gadget(call, ty)?;
        self.mk_bind_unless_pure(ctx, dec, action)
    }

    fn elab_wp_gadget(&mut self, call: Syntax, ty: Expr) -> R<Expr> {
        let scoped = self.stx(r#"(Lean.Parser.Term.open "open" (Lean.Parser.Command.openScoped "scoped" (null `Std.WP `Lean.Order)) "in" $call)"#, &[("call", One(call))]);
        self.elab_ensuring(&scoped, Some(ty))
    }

    fn collection_invariant(&mut self, ctx: &DoCtx<C>, g: &ForInApp<'_>, clause: &Syntax, alpha: Expr, membership: bool) -> R<Expr> {
        let (binders, body) = self.invariant_parts(clause)?;
        let name = self.n(if membership { "Std.Internal.PureForIn'" } else { "Std.Internal.PureForIn" });
        if self.m.find(name).is_some() {
            self.with_ref(clause, |me| {
                let xs_ty = me.m.infer(g.xs)?;
                let args = vec![me.expr_to_syntax(ctx.mi.m)?, me.expr_to_syntax(xs_ty)?, me.expr_to_syntax(alpha)?];
                let app = me.ds_app(Syntax::ident(name), args);
                let cls = me.elab_type(&app)?;
                let note = crate::meta::InstanceNote::Text("The `invariant` clause is stated over this class, which says that iterating the container produces its elements without effects.");
                me.mk_inst_mvar_with_note(cls, Some(note))?;
                Ok(())
            })?;
        }
        if binders.len() < 2 {
            return self.with_ref(clause, |_| err("The `invariant` clause takes at least two binders: the elements consumed so far and the elements remaining."));
        }
        let pred = self.assertion_language(ctx.mi.m)?;
        let body = self.assertion_fun(clause, "invariant", &binders[2..], body, pred)?;
        let body = self.loop_state_fun(g, Vec::new(), body);
        let inv = self.ds_fun(binders[..2].to_vec(), body);
        let name = if membership { "Std.WP.Gadget.forInPureWithInvariant'" } else { "Std.WP.Gadget.forInPureWithInvariant" };
        self.for_in_gadget(ctx, g, clause, name, vec![inv])
    }

    pub(super) fn annotated_for_in(&mut self, ctx: &DoCtx<C>, g: &ForInApp<'_>, rho: Expr, alpha: Expr, membership: bool, invariant: Option<&Syntax>, decreasing: Option<&Syntax>) -> R<Expr> {
        let rho = self.m.instantiate_mvars(rho);
        let loop_name = self.n("Lean.Loop");
        if !matches!(self.m.st_ref().get(rho), E::Const(n, _) if n == loop_name) {
            if let Some(clause) = decreasing {
                return self.with_ref(clause, |_| err("A `for` loop terminates with the collection it iterates; `decreasing` states the termination measure of a `repeat` or `while` loop."));
            }
            return self.collection_invariant(ctx, g, invariant.unwrap(), alpha, membership);
        }
        let pred = self.assertion_language(ctx.mi.m)?;
        let inv = invariant.map(|clause| -> R<_> {
            let (binders, body) = self.invariant_parts(clause)?;
            let Some((exit_pattern, rest)) = binders.split_first() else { return err("unsupported syntax") };
            let mut body = self.assertion_fun(clause, "invariant", rest, body, pred)?;
            let mut exit = Syntax::ident(self.fresh_user_name("__exit"));
            exit.1 = clause.synth_info();
            if exit_pattern.kind() != self.k.hole {
                body = self.ds_match(vec![exit.clone()], vec![(vec![exit_pattern.clone()], body)]);
            }
            let body = self.loop_state_fun(g, vec![exit], body);
            let mk = self.n("Std.WP.WhileInvariant.mk");
            Ok(self.ds_app(Syntax::ident(mk), vec![body]))
        }).transpose()?;
        let var = decreasing.map(|clause| -> R<_> {
            let mut body = clause.arg(1);
            if body.kind() == self.k.basic_fun {
                if body.arg(1).nargs() != 0 { return err("unsupported syntax"); }
                body = self.assertion_fun(clause, "measure", body.arg(0).args(), body.arg(3), pred)?;
            }
            Ok(self.loop_state_fun(g, Vec::new(), body))
        }).transpose()?;
        let (name, args) = match (inv, var) {
            (Some(i), Some(v)) => ("Std.WP.Gadget.forInLoopWithInvariantAndVariant", vec![i, v]),
            (Some(i), None) => ("Std.WP.Gadget.forInLoopWithInvariant", vec![i]),
            (None, Some(v)) => ("Std.WP.Gadget.forInLoopWithVariant", vec![v]),
            (None, None) => unreachable!("annotated_for_in requires a clause"),
        };
        self.for_in_gadget(ctx, g, invariant.or(decreasing).unwrap(), name, args)
    }
}
