//! Mathlib's `abel1` and `abel_nf` (`Mathlib/Tactic/Abel.lean`), as Shomei's own: terms of a commutative additive
//! monoid or group as sums of multiples of atoms, `term n x a` for `n • x + a`.

use super::Elab;
use super::atom_config::AtomConfig;
use super::norm_num::{How, Ty};
use super::ring::Atoms;
use super::simp::{SRes, SimpCfg, SimpCtx, Step, ToolStep};
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::Expr;
use crate::meta::{R, Transparency, err};
use crate::syntax::Syntax;
use num_bigint::BigInt;
use num_traits::{One, Zero};
use std::sync::Arc;

const NS: &str = "Mathlib.Tactic.Abel.";

/// `Abel.Context`.
#[derive(Clone, Copy)]
struct Place {
    t: Ty,
    zero: Expr,
    group: bool,
    /// `AddCommGroup α` or `AddCommMonoid α`.
    inst: Expr,
}

/// `NormalExpr`.
#[derive(Clone)]
enum Nf {
    Zero(Expr),
    Term { e: Expr, n: (Expr, BigInt), x: (usize, Expr), rest: Arc<Nf> },
}

impl Nf {
    fn e(&self) -> Expr {
        match self {
            Nf::Zero(e) | Nf::Term { e, .. } => *e,
        }
    }
}

/// What a term is to `eval`.
enum Shape {
    Add(Expr, Expr),
    Sub(Expr, Expr),
    Neg(Expr),
    Nsmul(Expr, Expr),
    Zsmul(Expr, Expr),
    /// By an integer (`true`) or a natural number.
    Smul(bool, Expr, Expr),
    Zero,
    Atom,
}

/// What a run of `abel_nf` keeps.
#[derive(Clone)]
struct NfRun {
    atoms: Atoms,
    main: Arc<SimpCtx>,
    /// None for `mode := .raw`.
    clean: Option<Arc<SimpCtx>>,
}

/// The step of the traversal of `parent`; `root` when it is the expression the tactic was given.
pub(in crate::elab) struct AbelStep {
    run: NfRun,
    parent: Expr,
    root: bool,
}

impl<C: Core> Elab<C> {
    /// `mkContext`.
    fn abel_place(&mut self, e: Expr) -> R<Place> {
        let t = self.infer_ty(e)?;
        let monoid = self.nn_synth("AddCommMonoid", t)?;
        let goal = self.mk_const_app("AddCommGroup", &[t.u], &[t.ty]);
        let group = self.nn_synth_ty(goal)?;
        let zero = self.numeral_at(t.ty, &BigInt::zero())?;
        Ok(Place { t, zero, group: group.is_some(), inst: group.unwrap_or(monoid) })
    }

    /// `Context.app`.
    fn abel_app(&mut self, c: &Place, name: &str, args: &[Expr]) -> Expr {
        let mut all = vec![c.t.ty, c.inst];
        all.extend(args);
        self.mk_const_app(&format!("{NS}{name}"), &[c.t.u], &all)
    }

    /// `iapp`.
    fn abel_iapp(&mut self, c: &Place, name: &str, args: &[Expr]) -> Expr {
        if c.group { self.abel_app(c, &format!("{name}g"), args) } else { self.abel_app(c, name, args) }
    }

    fn abel_term(&mut self, c: &Place, n: (Expr, BigInt), x: (usize, Expr), rest: Nf) -> Nf {
        let e = self.abel_iapp(c, "term", &[n.0, x.1, rest.e()]);
        Nf::Term { e, n, x, rest: Arc::new(rest) }
    }

    /// `NormNum.eval` of a term of numerals: the numeral, and its proof.
    fn abel_num(&mut self, e: Expr) -> R<(Expr, Expr)> {
        let r = self.nn_eval(e)?;
        Ok((r.expr, self.get_proof(r)?))
    }

    fn abel_add(&mut self, c: &Place, a: &Nf, b: &Nf) -> R<(Nf, Expr)> {
        self.with_inc_rec_depth(|me| {
            let (n1, x1, a1, n2, x2, a2) = match (a, b) {
                (Nf::Zero(_), _) => return Ok((b.clone(), me.mk_app_m("zero_add", &[b.e()])?)),
                (_, Nf::Zero(_)) => return Ok((a.clone(), me.mk_app_m("add_zero", &[a.e()])?)),
                (Nf::Term { n: n1, x: x1, rest: a1, .. }, Nf::Term { n: n2, x: x2, rest: a2, .. }) => (n1, x1, a1, n2, x2, a2),
            };
            if x1.0 == x2.0 {
                let sum = me.mk_app_m("HAdd.hAdd", &[n1.0, n2.0])?;
                let (n, pn) = me.abel_num(sum)?;
                let (rest, h) = me.abel_add(c, a1, a2)?;
                let k = &n1.1 + &n2.1;
                let p = me.abel_iapp(c, "term_add_term", &[n1.0, x1.1, a1.e(), n2.0, a2.e(), n, rest.e(), pn, h]);
                if k.is_zero() {
                    let q = me.abel_iapp(c, "zero_term", &[x1.1, rest.e()]);
                    let p = me.mk_eq_trans(p, q)?;
                    return Ok((rest, p));
                }
                Ok((me.abel_term(c, (n, k), *x1, rest), p))
            } else if x1.0 < x2.0 {
                let (rest, h) = me.abel_add(c, a1, b)?;
                let p = me.abel_iapp(c, "term_add_const", &[n1.0, x1.1, a1.e(), b.e(), rest.e(), h]);
                Ok((me.abel_term(c, n1.clone(), *x1, rest), p))
            } else {
                let (rest, h) = me.abel_add(c, a, a2)?;
                let p = me.abel_iapp(c, "const_add_term", &[a.e(), n2.0, x2.1, a2.e(), rest.e(), h]);
                Ok((me.abel_term(c, n2.clone(), *x2, rest), p))
            }
        })
    }

    fn abel_neg(&mut self, c: &Place, a: &Nf) -> R<(Nf, Expr)> {
        match a {
            Nf::Zero(_) => {
                let inst = self.nn_synth("NegZeroClass", c.t)?;
                let p = self.mk_const_app("neg_zero", &[c.t.u], &[c.t.ty, inst]);
                Ok((Nf::Zero(c.zero), p))
            }
            Nf::Term { n, x, rest, .. } => {
                let neg = self.mk_app_m("Neg.neg", &[n.0])?;
                let (n2, pn) = self.abel_num(neg)?;
                let (r, h) = self.abel_neg(c, rest)?;
                let p = self.abel_app(c, "term_neg", &[n.0, x.1, rest.e(), n2, r.e(), pn, h]);
                Ok((self.abel_term(c, (n2, -n.1.clone()), *x, r), p))
            }
        }
    }

    fn abel_smul(&mut self, c: &Place, k: &(Expr, BigInt), a: &Nf) -> R<(Nf, Expr)> {
        match a {
            Nf::Zero(_) => Ok((Nf::Zero(c.zero), self.abel_iapp(c, "zero_smul", &[k.0]))),
            Nf::Term { n, x, rest, .. } => {
                let mul = self.mk_app_m("HMul.hMul", &[k.0, n.0])?;
                let (n2, pn) = self.abel_num(mul)?;
                let (r, h) = self.abel_smul(c, k, rest)?;
                let p = self.abel_iapp(c, "term_smul", &[k.0, n.0, x.1, rest.e(), n2, r.e(), pn, h]);
                Ok((self.abel_term(c, (n2, &k.1 * &n.1), *x, r), p))
            }
        }
    }

    /// `evalAtom`.
    fn abel_atom(&mut self, s: &mut Atoms, run: Option<&NfRun>, c: &Place, e: Expr) -> R<(Nf, Expr)> {
        let r = match run {
            Some(run) => self.abel_subexpressions(run, e, false)?,
            None => SRes::same(e),
        };
        let x = self.add_atom(s, r.expr)?;
        let p = match r.proof {
            None => self.abel_iapp(c, "term_atom", &[e]),
            Some(p) => self.abel_iapp(c, "term_atom_pf", &[e, x.1, p]),
        };
        let coeff = self.mk_const_app(if c.group { "Int" } else { "Nat" }, &[], &[]);
        let one = self.numeral_at(coeff, &BigInt::one())?;
        Ok((self.abel_term(c, (one, BigInt::one()), x, Nf::Zero(c.zero)), p))
    }

    fn abel_shape(&self, e: Expr) -> Shape {
        let (head, a) = self.head_name_args(e);
        let scalar = |t: Expr| match self.head_name_args(t) {
            (h, a) if a.is_empty() && h == "Int" => Some(true),
            (h, a) if a.is_empty() && h == "Nat" => Some(false),
            _ => None,
        };
        match (head.as_str(), &a[..]) {
            ("HAdd.hAdd", &[_, _, _, _, a, b]) => Shape::Add(a, b),
            ("HSub.hSub", &[_, _, _, _, a, b]) => Shape::Sub(a, b),
            ("Neg.neg", &[_, _, a]) => Shape::Neg(a),
            ("NSMul.nsmul", &[_, _, n, a]) => Shape::Nsmul(n, a),
            ("ZSMul.zsmul", &[_, _, n, a]) => Shape::Zsmul(n, a),
            ("SMul.smul", &[k, _, _, n, a]) | ("HSMul.hSMul", &[k, _, _, _, n, a]) => match scalar(k) {
                Some(int) => Shape::Smul(int, n, a),
                None => Shape::Atom,
            },
            ("Mathlib.Tactic.Abel.smul", &[_, _, n, a]) => Shape::Smul(false, n, a),
            ("Mathlib.Tactic.Abel.smulg", &[_, _, n, a]) => Shape::Smul(true, n, a),
            ("OfNat.ofNat", &[_, n, _]) if self.raw_nat_lit(n).is_some_and(|n| n.is_zero()) => Shape::Zero,
            ("Zero.zero", &[_, _]) => Shape::Zero,
            _ => Shape::Atom,
        }
    }

    /// `eval`.
    fn abel_eval(&mut self, s: &mut Atoms, run: Option<&NfRun>, c: &Place, e: Expr) -> R<(Nf, Expr)> {
        if !self.m.tick() {
            return Err(self.m.limit_error("abel"));
        }
        self.with_inc_rec_depth(|me| match me.abel_shape(e) {
            Shape::Add(a, b) => {
                let (na, pa) = me.abel_eval(s, run, c, a)?;
                let (nb, pb) = me.abel_eval(s, run, c, b)?;
                let (r, p) = me.abel_add(c, &na, &nb)?;
                let p = me.abel_iapp(c, "subst_into_add", &[a, b, na.e(), nb.e(), r.e(), pa, pb, p]);
                Ok((r, p))
            }
            Shape::Sub(a, b) => {
                let neg = me.mk_app_m("Neg.neg", &[b])?;
                let sum = me.mk_app_m("HAdd.hAdd", &[a, neg])?;
                let (r, p) = me.abel_eval(s, run, c, sum)?;
                let inst = me.nn_synth("SubtractionMonoid", c.t)?;
                let p = me.mk_const_app(&format!("{NS}unfold_sub"), &[c.t.u], &[c.t.ty, inst, a, b, r.e(), p]);
                Ok((r, p))
            }
            Shape::Neg(a) => {
                let (na, pa) = me.abel_eval(s, run, c, a)?;
                let (r, p) = me.abel_neg(c, &na)?;
                let p = me.abel_iapp(c, "subst_into_neg", &[a, na.e(), r.e(), pa, p]);
                Ok((r, p))
            }
            Shape::Nsmul(n, a) => {
                let k = if c.group { me.mk_const_app("Int.ofNat", &[], &[n]) } else { n };
                let e = me.abel_iapp(c, "smul", &[k, a]);
                let (r, p) = me.abel_eval(s, run, c, e)?;
                let p = me.abel_iapp(c, "unfold_smul", &[n, a, r.e(), p]);
                Ok((r, p))
            }
            Shape::Zsmul(n, a) => {
                if !c.group {
                    return me.nn_fail();
                }
                let e = me.abel_iapp(c, "smul", &[n, a]);
                let (r, p) = me.abel_eval(s, run, c, e)?;
                let p = me.abel_app(c, "unfold_zsmul", &[n, a, r.e(), p]);
                Ok((r, p))
            }
            Shape::Smul(int, n, a) => me.abel_smul_term(s, run, c, int, [e, n, a]),
            Shape::Zero => {
                if me.m.is_def_eq(e, c.zero)? {
                    let p = me.mk_eq_refl(c.zero)?;
                    Ok((Nf::Zero(c.zero), p))
                } else {
                    me.abel_atom(s, run, c, e)
                }
            }
            Shape::Atom => me.abel_atom(s, run, c, e),
        })
    }

    /// `evalSMul'` of `e`, which is `n • a`.
    fn abel_smul_term(&mut self, s: &mut Atoms, run: Option<&NfRun>, c: &Place, int: bool, [e, n, a]: [Expr; 3]) -> R<(Nf, Expr)> {
        let (lit, pn) = match self.caught(|me| me.nn_eval(n))? {
            Some(r) => (r.expr, self.get_proof(r)?),
            None => (n, self.mk_eq_refl(n)?),
        };
        let Some(k) = self.numeral_int(lit) else { return self.abel_atom(s, run, c, e) };
        let (na, pa) = self.abel_eval(s, run, c, a)?;
        if c.group == int {
            let (r, p) = self.abel_smul(c, &(lit, k), &na)?;
            let p = self.abel_iapp(c, "subst_into_smul", &[n, a, lit, na.e(), r.e(), pn, pa, p]);
            return Ok((r, p));
        }
        if !c.group {
            return err("Doesn't make sense to us `smulg` in a monoid.");
        }
        let ints = self.mk_const_app("Int", &[], &[]);
        let z = self.numeral_at(ints, &k)?;
        let pz = self.mk_eq_refl(z)?;
        let (r, p) = self.abel_smul(c, &(z, k), &na)?;
        let p = self.abel_app(c, "subst_into_smul_upcast", &[n, a, lit, z, na.e(), r.e(), pn, pz, pa, p]);
        Ok((r, p))
    }

    /// `abel1` and `abel1 !`.
    pub(in crate::elab) fn tac_abel1(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let ty = self.enter_goal(g);
        let target = self.m.whnf_r(ty)?;
        let (head, args) = self.head_name_args(target);
        let ("Eq", &[_, a, b]) = (head.as_str(), &args[..]) else { return err("`abel1` requires an equality goal") };
        let c = self.abel_place(a)?;
        let mut s = self.atoms(if stx.arg(1).nargs() > 0 { Transparency::Default } else { Transparency::Reducible })?;
        let (na, pa) = self.abel_eval(&mut s, None, &c, a)?;
        let (nb, pb) = self.abel_eval(&mut s, None, &c, b)?;
        if !self.m.is_def_eq(na.e(), nb.e())? {
            return err("`abel1` found that the two sides were not equal");
        }
        let pb = self.mk_eq_symm(pb)?;
        let p = self.mk_eq_trans(pa, pb)?;
        // `mkAuxTheorem (zetaDelta := true) (kind? := `_abel)`, of the main goal's type.
        let p = self.m.instantiate_mvars(p);
        let base = self.aux_name_base;
        let p = self.mk_aux_theorem_kind(ty, p, true, "_abel", base, true)?;
        self.m.assign(g, p);
        goals.remove(0);
        Ok(())
    }

    /// `onSubexpressions`.
    fn abel_subexpressions(&mut self, run: &NfRun, parent: Expr, root: bool) -> R<SRes> {
        let mut ctx = (*run.main).clone();
        ctx.tool = ToolStep::Abel(Arc::new(AbelStep { run: run.clone(), parent, root }));
        self.simp_main(&mut ctx, parent)
    }

    /// The `pre` method of `onSubexpressions`.
    pub(in crate::elab) fn abel_step(&mut self, ctx: &SimpCtx, step: &AbelStep, e: Expr) -> R<Step> {
        if !step.root && self.m.st_ref().expr_equal(step.parent, e, false) {
            return Ok(Step::Continue(None));
        }
        let (on, set) = self.caller_zeta(ctx);
        let zeta = self.m.enter_zeta_delta(on, set);
        let r = self.observing(|me| {
            // `evalExpr`.
            let t = me.m.whnf_r(e)?;
            // A zero is no atom to `isAtom`'s caller either: it is not listed there.
            if matches!(me.abel_shape(t), Shape::Atom | Shape::Zero) {
                return me.nn_fail();
            }
            let c = me.abel_place(t)?;
            let mut s = step.run.atoms.clone();
            let (r, p) = me.abel_eval(&mut s, Some(&step.run), &c, t)?;
            let mut r = SRes::new(r.e(), Some(p));
            if let Some(clean) = &step.run.clean {
                let mut clean = (**clean).clone();
                let next = me.simp_main(&mut clean, r.expr)?;
                r = me.trans(r, next)?;
            }
            if me.m.is_def_eq(r.expr, e)? { Ok(SRes::same(r.expr)) } else { Ok(r) }
        });
        self.m.exit_zeta_delta(zeta);
        Ok(match r? {
            Some(r) => Step::Done(r),
            None => Step::Continue(None),
        })
    }

    /// The runs of `simp` of one `abel_nf`, for the options of the syntax.
    fn abel_nf_run(&mut self, stx: &Syntax) -> R<(NfRun, AtomConfig)> {
        let cfg = self.atom_config(&stx.arg(2), "abel_nf", stx.arg(1).nargs() > 0)?;
        let clean = if cfg.raw {
            None
        } else {
            let mut clean = SimpCtx::new(Vec::new(), SimpCfg { zeta_delta: cfg.zeta_delta, ..SimpCfg::default() });
            clean.only_base = true;
            let lemmas: Vec<_> = [&format!("{NS}term_eq"), &format!("{NS}termg_eq"), "add_zero", "one_nsmul", "one_zsmul", "zsmul_zero"]
                .iter()
                .map(|n| (self.m.n(n), false, true, 1000))
                .collect();
            self.add_local_thms(&mut clean, &lemmas)?;
            Some(Arc::new(clean))
        };
        Ok((NfRun { atoms: self.atoms(cfg.red)?, main: Arc::new(self.recurse_context(&cfg)?), clean }, cfg))
    }

    /// `abel_nf` and `abel_nf !`: `"abel_nf" "!"? cfg loc?`.
    pub(in crate::elab) fn tac_abel_nf(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let (run, cfg) = self.abel_nf_run(stx)?;
        let how = How { what: "abel_nf", error_if_unchanged: true, close_from_hyp: false, nondep_props: false };
        self.transform_at_location(&how, &stx.arg(3), goals, &mut |me, _, e| {
            let zeta = me.m.enter_zeta_delta(cfg.zeta_delta, Default::default());
            let r = me.abel_subexpressions(&run, e, true);
            me.m.exit_zeta_delta(zeta);
            r
        })
    }

    /// The conv tactic `abel_nf`.
    pub(in crate::elab) fn conv_abel_nf(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let (run, cfg) = self.abel_nf_run(stx)?;
        let (lhs, _) = self.conv_sides(g)?;
        let zeta = self.m.enter_zeta_delta(cfg.zeta_delta, Default::default());
        let r = self.abel_subexpressions(&run, lhs, true);
        self.m.exit_zeta_delta(zeta);
        self.conv_apply_simp(r?, goals)
    }
}
