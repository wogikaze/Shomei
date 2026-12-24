//! Mathlib's `push` (`Mathlib/Tactic/Push.lean`): `simp` with the `@[push]` lemmas of one head constant, before the
//! parts of a term, and for `Not` the steps that no lemma can say.
use super::norm_num::How;
use super::simp::{SRes, SimpCfg, SimpCtx, Step, ToolStep};
use super::tactic::Goals;
use super::Elab;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::R;
use super::lean_meta::unsupported;
use crate::name::Name;
use crate::syntax::Syntax;

const PUSH_EXT: &str = "Mathlib.Tactic.Push.pushExt";

/// `Push.Head`: what is pushed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(in crate::elab) enum Head {
    Const(Name),
    Lambda,
    Forall,
}

impl Head {
    pub(super) fn not<C: Core>(el: &mut Elab<C>) -> Head {
        Head::Const(el.m.n("Not"))
    }
}

/// The step of `push`: the head, and whether `¬ (p ∧ q)` becomes a disjunction.
#[derive(Clone, Copy)]
pub(super) struct PushStep {
    head: Head,
    distrib: bool,
}

impl<C: Core> Elab<C> {
    /// `Head.ofExpr?`.
    fn push_head_of(&self, e: Expr) -> Option<Head> {
        match self.m.st_ref().get(e) {
            E::App(f, _) => match self.m.st_ref().get(self.m.st_ref().app_fn(f)) {
                E::Const(c, _) => Some(Head::Const(c)),
                _ => None,
            },
            E::Lam(..) => Some(Head::Lambda),
            E::Pi(..) => Some(Head::Forall),
            _ => None,
        }
    }

    /// `pushStep`.
    pub(super) fn push_step(&mut self, ctx: &mut SimpCtx, step: PushStep, e: Expr) -> R<Step> {
        let whnf = self.m.whnf_r(e)?;
        if self.push_head_of(whnf) != Some(step.head) {
            return Ok(Step::Continue(None));
        }
        if let Some(r) = self.rewrite(ctx, e, true, false)? {
            return Ok(Step::Visit(r));
        }
        let not = self.m.n("Not");
        let Some(args) = self.match_app(whnf, not, 1) else { return Ok(Step::Continue(None)) };
        self.push_not_builtin(step.distrib, args[0])
    }

    /// `pushNegBuiltin` on `¬ e`.
    fn push_not_builtin(&mut self, distrib: bool, e: Expr) -> R<Step> {
        let e = self.m.instantiate_mvars(e);
        let e = self.cleanup_annotations(e);
        let and = self.m.n("And");
        let r = if let Some(args) = self.match_app(e, and, 2) {
            let (p, q) = (args[0], args[1]);
            let nq = self.mk_const_app("Not", &[], &[q]);
            if distrib {
                let np = self.mk_const_app("Not", &[], &[p]);
                SRes::new(self.mk_const_app("Or", &[], &[np, nq]), Some(self.mk_const_app("Mathlib.Tactic.Push.not_and_or_eq", &[], &[p, q])))
            } else {
                let x = self.m.n("_");
                let to = self.m.st().pi(x, BI::Default, p, nq);
                SRes::new(to, Some(self.mk_const_app("Mathlib.Tactic.Push.not_and_eq", &[], &[p, q])))
            }
        } else if let E::Pi(x, bi, ty, body) = self.m.st_ref().get(e) {
            let u = self.m.get_level(ty)?;
            let negated = self.mk_const_app("Not", &[], &[body]);
            let negated = self.m.st().lam(x, bi, ty, negated);
            let body = self.m.st().lam(x, bi, ty, body);
            SRes::new(self.mk_const_app("Exists", &[u], &[ty, negated]), Some(self.mk_const_app("Mathlib.Tactic.Push.not_forall_eq", &[u], &[ty, body])))
        } else {
            return Ok(Step::Continue(None));
        };
        Ok(Step::Continue(Some(r)))
    }

    /// `elabPushConfig`, with the option that says the same.
    pub(super) fn push_distrib(&mut self, cfg: &Syntax) -> R<bool> {
        let [distrib] = self.native_flags(cfg, "push", [("distrib", false)])?;
        Ok(distrib || self.scope.options.iter().rev().find(|(k, _)| k == "push_neg.use_distrib").is_some_and(|(_, v)| v == "true"))
    }

    /// `pushCore`.
    fn push_core(&mut self, step: PushStep, disch: Option<&Syntax>, e: Expr) -> R<SRes> {
        let set = self.m.n(PUSH_EXT);
        let mut ctx = SimpCtx::new(vec![set], SimpCfg { zeta: false, proj: false, ..SimpCfg::default() });
        ctx.set_tool(ToolStep::Push(step));
        ctx.simprocs = false;
        match disch {
            Some(d) => ctx.disch = Some(d.clone()),
            None => ctx.lean_disch_none = true,
        }
        self.simp_main(&mut ctx, e)
    }

    /// `push head` at the target of `g`, or at its hypothesis `x`, saying nothing when it changes nothing: the goal
    /// left.
    pub(super) fn push_at(&mut self, head: Head, distrib: bool, g: u32, x: Option<u32>) -> R<Option<u32>> {
        self.enter_goal(g);
        let how = How { what: "push", error_if_unchanged: false, close_from_hyp: false, nondep_props: false };
        let mut m = |me: &mut Self, _: Option<u32>, e: Expr| me.push_core(PushStep { head, distrib }, None, e);
        match x {
            Some(x) => self.transform_hyp(&how, g, x, &mut m),
            None => self.transform_target(&how, g, &mut m),
        }
    }

    /// `elabHead`: the constant, or the kind of term, that the argument of `push` names.
    fn elab_push_head(&mut self, stx: &Syntax) -> R<Head> {
        if let Some(n) = stx.ident_name() {
            let found = self.resolve_name(n, stx.pre(), &[])?;
            if let [(f, fields)] = found.as_slice()
                && fields.is_empty()
                && let E::Const(c, _) = self.m.st_ref().get(*f)
            {
                return Ok(Head::Const(c));
            }
            return crate::meta::err("could not resolve the argument of `push`");
        }
        let kind = self.m.st_ref().names.display(stx.kind()).to_string();
        let constant = match kind.as_str() {
            "Lean.Parser.Term.fun" => return Ok(Head::Lambda),
            "Lean.Parser.Term.forall" | "Lean.Parser.Term.arrow" => return Ok(Head::Forall),
            "term¬_" => "Not",
            "term_∈_" => "Membership.mem",
            _ => return Err(unsupported(format!("`push` with the notation `{kind}`"))),
        };
        Ok(Head::Const(self.m.n(constant)))
    }

    /// `push cfg (disch := …)? head loc`.
    pub(in crate::elab) fn tac_push(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let head = self.elab_push_head(&stx.arg(3))?;
        let disch = self.discharger(&stx.arg(2));
        self.push_with(&stx.arg(1), disch.as_ref(), head, &stx.arg(4), true, goals)
    }

    /// `push_neg cfg loc`, and with `error` off the `push Not` of `contrapose!` and of `by_cases!`.
    pub(in crate::elab) fn tac_push_neg(&mut self, cfg: &Syntax, loc: &Syntax, error: bool, goals: &mut Goals) -> R<()> {
        let head = Head::not(self);
        self.push_with(cfg, None, head, loc, error, goals)
    }

    /// `push cfg disch? head` on the term `e`; without a head, `Not`.
    pub(super) fn push_term(&mut self, cfg: &Syntax, disch: &Syntax, head: Option<&Syntax>, e: Expr) -> R<SRes> {
        let distrib = self.push_distrib(cfg)?;
        let disch = self.discharger(disch);
        let head = match head {
            Some(h) => self.elab_push_head(h)?,
            None => Head::not(self),
        };
        let e = self.m.instantiate_mvars(e);
        self.push_core(PushStep { head, distrib }, disch.as_ref(), e)
    }

    /// `pushCore head {} none e`.
    pub(super) fn push_plain(&mut self, head: Head, e: Expr) -> R<SRes> {
        self.push_core(PushStep { head, distrib: false }, None, e)
    }

    fn push_with(&mut self, cfg: &Syntax, disch: Option<&Syntax>, head: Head, loc: &Syntax, error: bool, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let step = PushStep { head, distrib: self.push_distrib(cfg)? };
        let how = How { what: "push", error_if_unchanged: error, close_from_hyp: false, nondep_props: false };
        self.transform_at_location(&how, loc, goals, &mut |me, _, e| me.push_core(step, disch, e))
    }

    /// The `push Not at h` of `by_cases!`, `h` an identifier.
    pub(in crate::elab) fn tac_push_not_hyp(&mut self, cfg: &Syntax, h: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let distrib = self.push_distrib(cfg)?;
        let x = self.location_fvar(h)?;
        let head = Head::not(self);
        let next = self.push_at(head, distrib, g, Some(x))?;
        goals.splice(0..1, next);
        Ok(())
    }
}
