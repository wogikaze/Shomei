//! `ring_nf` and `ring1_nf` (`Mathlib/Tactic/Ring/RingNF.lean`, `Mathlib/Util/AtomM/Recurse.lean`): the terms of a
//! commutative semiring in an expression, in the atoms too, brought to normal form by a run of `simp` whose first
//! step is the evaluation.

use super::{Atoms, Ring};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::atom_config::AtomConfig;
use crate::elab::lean_meta::LeanMethod;
use crate::elab::norm_num::{How, Ty};
use crate::elab::simp::{SRes, SimpCfg, SimpCtx, Step, ToolStep};
use crate::elab::tactic::Goals;
use crate::expr::{E, Expr};
use crate::meta::R;
use crate::syntax::Syntax;
use std::sync::Arc;

/// The runs of `simp` of one `ring_nf`: the traversal, and the one that makes the results readable.
#[derive(Clone)]
pub(super) struct NfConfig {
    main: Arc<SimpCtx>,
    /// None for `mode := .raw`.
    clean: Option<Arc<SimpCtx>>,
}

/// The step of the traversal of `parent`; `root` when it is the expression the tactic was given.
pub(in crate::elab) struct RingStep {
    atoms: Atoms,
    parent: Expr,
    root: bool,
}

impl<C: Core> Elab<C> {
    /// The context of `RecurseM.run`, for the traversal.
    pub(in crate::elab) fn recurse_context(&mut self, cfg: &AtomConfig) -> R<SimpCtx> {
        let prio = 1000;
        let mut main = SimpCtx::new(Vec::new(), SimpCfg { zeta_delta: cfg.zeta_delta, contextual: cfg.contextual, single_pass: true, ..SimpCfg::default() });
        main.only_base = true;
        main.simprocs = false;
        main.lean_dpre = LeanMethod::NoOp;
        main.lean_dpost = LeanMethod::DoneSame;
        main.lean_disch_none = true;
        let builtins: Vec<_> = ["eq_self", "iff_self"].iter().map(|n| (self.m.n(n), false, true, prio)).collect();
        self.add_local_thms(&mut main, &builtins)?;
        Ok(main)
    }

    /// The contexts of `RecurseM.run` and `cleanup`.
    fn nf_config(&mut self, cfg: &AtomConfig) -> R<NfConfig> {
        let prio = 1000;
        let main = self.recurse_context(cfg)?;
        if cfg.raw {
            return Ok(NfConfig { main: Arc::new(main), clean: None });
        }
        let mut clean = SimpCtx::new(Vec::new(), SimpCfg { zeta_delta: cfg.zeta_delta, ..SimpCfg::default() });
        clean.only_base = true;
        clean.simprocs = false;
        const NF: &str = "Mathlib.Tactic.RingNF.";
        let post = ["add_zero", "mul_one", "pow_one"].iter().map(|n| n.to_string()).chain(["mul_neg", "add_neg"].iter().map(|n| format!("{NF}{n}")));
        let pre = ["nat_rawCast_0", "nat_rawCast_1", "nat_rawCast_2", "int_rawCast_neg", "nnrat_rawCast", "rat_rawCast_neg", "add_assoc_rev", "mul_assoc_rev"];
        let mut lemmas: Vec<_> = post.map(|n| (self.m.n(&n), false, true, prio)).collect();
        for n in pre {
            lemmas.push((self.m.n(&format!("{NF}{n}")), false, false, prio));
        }
        self.add_local_thms(&mut clean, &lemmas)?;
        Ok(NfConfig { main: Arc::new(main), clean: Some(Arc::new(clean)) })
    }

    /// `evalAtom` of the context of `AtomM`: the atom, with the terms in it in normal form under `ring_nf`.
    pub(super) fn eval_atom(&mut self, s: &Atoms, e: Expr) -> R<(Expr, Option<Expr>)> {
        if s.recurse.is_none() {
            return Ok((e, None));
        }
        let r = self.on_subexpressions(s, e, false)?;
        Ok((r.expr, r.proof))
    }

    /// `onSubexpressions`.
    fn on_subexpressions(&mut self, s: &Atoms, parent: Expr, root: bool) -> R<SRes> {
        let Some(cfg) = &s.recurse else { return Ok(SRes::same(parent)) };
        let mut ctx = (*cfg.main).clone();
        ctx.tool = ToolStep::Ring(Arc::new(RingStep { atoms: s.clone(), parent, root }));
        self.simp_main(&mut ctx, parent)
    }

    /// The `pre` method of `onSubexpressions`.
    pub(in crate::elab) fn ring_step(&mut self, ctx: &SimpCtx, step: &RingStep, e: Expr) -> R<Step> {
        if !step.root && self.m.st_ref().expr_equal(step.parent, e, false) {
            return Ok(Step::Continue(None));
        }
        let (on, set) = self.caller_zeta(ctx);
        let zeta = self.m.enter_zeta_delta(on, set);
        let r = self.observing(|me| {
            let mut s = step.atoms.clone();
            let r = me.eval_expr(&mut s, e)?;
            let r = me.nf_cleanup(&s, r)?;
            if me.m.is_def_eq(r.expr, e)? { Ok(SRes::same(r.expr)) } else { Ok(r) }
        });
        self.m.exit_zeta_delta(zeta);
        Ok(match r? {
            Some(r) => Step::Done(r),
            None => Step::Continue(None),
        })
    }

    /// `cleanup`.
    fn nf_cleanup(&mut self, s: &Atoms, r: SRes) -> R<SRes> {
        let Some(clean) = s.recurse.as_ref().and_then(|cfg| cfg.clean.as_ref()) else { return Ok(r) };
        let mut ctx = (**clean).clone();
        let next = self.simp_main(&mut ctx, r.expr)?;
        self.trans(r, next)
    }

    /// `evalExpr`: `e` in normal form, a failure when there is nothing algebraic in it.
    fn eval_expr(&mut self, s: &mut Atoms, e: Expr) -> R<SRes> {
        let e = self.m.whnf_r(e)?;
        if !matches!(self.m.st_ref().get(e), E::App(..)) {
            return self.nn_fail();
        }
        let t = self.infer_ty(e)?;
        let Some(r) = self.ring_of(s, t)? else { return self.nn_fail() };
        let (a, p) = if self.is_ring_op(&r, e)? { self.ring_eval(s, &r, e)? } else { self.ring_derive(&r, e)? };
        Ok(SRes::new(a.e, Some(p)))
    }

    /// `mkCache` for the type `t`, if it is a commutative semiring.
    fn ring_of(&mut self, s: &Atoms, t: Ty) -> R<Option<Arc<Ring>>> {
        let known = s.rings.borrow().iter().find(|(ty, _)| *ty == t.ty).map(|(_, r)| r.clone());
        if let Some(r) = known {
            return Ok(r);
        }
        let goal = self.mk_const_app("CommSemiring", &[t.u], &[t.ty]);
        let r = match self.nn_synth_ty(goal)? {
            Some(cs) => Some(Arc::new(self.mk_ring(t, cs, Some(s.nat.clone()))?)),
            None => None,
        };
        s.rings.borrow_mut().push((t.ty, r.clone()));
        Ok(r)
    }

    /// Whether `isAtomOrDerivable` leaves `e` to `eval`.
    fn is_ring_op(&mut self, r: &Ring, e: Expr) -> R<bool> {
        let e = self.m.whnf_r(e)?;
        let st = self.m.st_ref();
        let Some(head) = st.const_name(st.app_args(e).0).map(|n| st.names.display(n).to_string()) else { return Ok(false) };
        Ok(match head.as_str() {
            "HAdd.hAdd" | "Add.add" | "HMul.hMul" | "Mul.mul" | "HSMul.hSMul" | "HPow.hPow" | "Pow.pow" => true,
            "Neg.neg" | "HSub.hSub" | "Sub.sub" => r.ring.is_some(),
            "Inv.inv" | "HDiv.hDiv" | "Div.div" => r.field.is_some(),
            _ => false,
        })
    }

    /// `RecurseM.run`'s state, for the options of the syntax.
    fn nf_atoms(&mut self, bang: bool, cfg: &Syntax) -> R<(Atoms, AtomConfig)> {
        let cfg = self.atom_config(cfg, "ring_nf", bang)?;
        let mut s = self.atoms(cfg.red)?;
        s.recurse = Some(self.nf_config(&cfg)?);
        Ok((s, cfg))
    }

    /// `ring_nf` and `ring_nf!`: `"ring_nf" "!"? cfg loc?`.
    pub(in crate::elab) fn tac_ring_nf(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let bang = stx.arg(1).nargs() > 0;
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let (s, cfg) = self.nf_atoms(bang, &stx.arg(2))?;
        let how = How { what: "ring_nf", error_if_unchanged: cfg.error_if_unchanged, close_from_hyp: false, nondep_props: false };
        self.transform_at_location(&how, &stx.arg(3), goals, &mut |me, _, e| {
            let zeta = me.m.enter_zeta_delta(cfg.zeta_delta, Default::default());
            let r = me.on_subexpressions(&s, e, true);
            me.m.exit_zeta_delta(zeta);
            r
        })
    }

    /// The conv tactic `ring_nf`.
    pub(in crate::elab) fn conv_ring_nf(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let bang = stx.arg(1).nargs() > 0;
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let (s, cfg) = self.nf_atoms(bang, &stx.arg(2))?;
        let (lhs, _) = self.conv_sides(g)?;
        let zeta = self.m.enter_zeta_delta(cfg.zeta_delta, Default::default());
        let r = self.on_subexpressions(&s, lhs, true);
        self.m.exit_zeta_delta(zeta);
        self.conv_apply_simp(r?, goals)
    }

    /// `ring1_nf` and `ring1_nf!`.
    pub(in crate::elab) fn tac_ring1_nf(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let bang = stx.arg(1).nargs() > 0;
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let (mut s, cfg) = self.nf_atoms(bang, &stx.arg(2))?;
        let zeta = self.m.enter_zeta_delta(cfg.zeta_delta, Default::default());
        let r = self.ring_prove_eq(&mut s, g);
        self.m.exit_zeta_delta(zeta);
        r?;
        goals.remove(0);
        Ok(())
    }
}
