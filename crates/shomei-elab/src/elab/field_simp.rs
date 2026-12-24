//! Mathlib's `field_simp` and `field` (`Mathlib/Tactic/{FieldSimp,Field}.lean`, `Mathlib/Tactic/FieldSimp/`), as
//! Shomei's own: a term of a commutative group with zero is brought to a product of powers of atoms, with the proof
//! that it is equal to it, and common factors that are not zero are cancelled from the sides of a relation.  The
//! steps, the order of the factors and the lemmas are those of Mathlib's code.

use super::Elab;
use super::lean_meta::{LeanMethod, unsupported};
use super::norm_num::{How, NRes, Ty};
use super::ring::Atoms;
use super::simp::{SRes, SimpCfg, SimpCtx, Step, ToolStep};
use super::simp_args::SimpKind;
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::level::{Level, LevelStore};
use crate::meta::{MKind, R, Transparency, err};
use crate::syntax::Syntax;
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use std::cell::RefCell;
use std::sync::Arc;

const NS: &str = "Mathlib.Tactic.FieldSimp.";
const CG: &str = "CommGroupWithZero";
const GZ: &str = "GroupWithZero";

/// `Sign`: `+`, or `-` with the field whose negation it is.
#[derive(Clone, Copy)]
enum Sign {
    Plus,
    Minus(Expr),
}

/// An entry of `qNF`: the atom `x`, of the number `i`, to the power `r`.
#[derive(Clone)]
struct Power {
    r: BigInt,
    x: Expr,
    i: usize,
}

/// `qNF`: the atoms in strictly decreasing order.
type Nf = Vec<Power>;

/// What `normalize` finds of `x`: `x = ± y` and `y = NF.eval l`, with their proofs.
struct Normal {
    y: Expr,
    g: Sign,
    sign: Expr,
    l: Nf,
    p: Expr,
}

/// `DenomCondition`: what a common factor has to be.
#[derive(Clone, Copy)]
enum Cond {
    None,
    Nonzero,
    /// `PartialOrder`, `PosMulStrictMono`, `PosMulReflectLT` and `ZeroLEOneClass`.
    Positive([Expr; 4]),
}

/// What `gcd` gives: the common factor, what is left of each side, and the proofs.
struct Gcd {
    l: Nf,
    l1: Nf,
    l2: Nf,
    p1: Expr,
    p2: Expr,
    p0: Option<Expr>,
}

/// A commutative group with zero, and its operations.
struct Field {
    t: Ty,
    cg: Expr,
    /// `GroupWithZero α`.
    gz: Expr,
    mul: Expr,
    div: Expr,
    zero: Expr,
    one: Expr,
    /// The same as Mathlib's code takes it for what it writes back, under `inferInstance`.
    shown: Option<Arc<Field>>,
}

/// How a side condition is proved.
#[derive(Clone)]
enum Disch {
    /// `FieldSimp.discharge`, with the simp arguments of the call.
    Default(Arc<SimpCtx>),
    /// The tactic given.
    Tactic(Arc<SimpCtx>),
}

/// The runs of `simp` of `field_simp`: the traversal, and the one after each step.
#[derive(Clone)]
struct Recurse {
    main: Arc<SimpCtx>,
    clean: Arc<SimpCtx>,
}

/// One call of the tactic.
#[derive(Clone)]
struct Run {
    atoms: Atoms,
    disch: Disch,
    recurse: Option<Recurse>,
    fields: Arc<RefCell<Vec<Arc<Field>>>>,
}

/// The step of the traversal of `parent`; `root` when it is the expression the tactic was given.
pub(super) struct FieldStep {
    run: Run,
    parent: Expr,
    root: bool,
}

/// A term as `normalize` reads it.
enum View {
    Mul(Expr, Expr),
    Div(Expr, Expr),
    Inv(Expr),
    ZPow(Expr, Expr),
    Pow(Expr, Expr),
    One,
    /// The instance and the operands.
    Add(Expr, Expr, Expr),
    Sub(Expr, Expr, Expr),
    Neg(Expr, Expr),
    Atom,
}

fn cons(r: BigInt, x: Expr, i: usize, l: &[Power]) -> Nf {
    let mut out = Vec::with_capacity(l.len() + 1);
    out.push(Power { r, x, i });
    out.extend_from_slice(l);
    out
}

fn on_exponent(l: &[Power], f: impl Fn(&BigInt) -> BigInt) -> Nf {
    l.iter().map(|p| Power { r: f(&p.r), x: p.x, i: p.i }).collect()
}

/// `qNF.mul`, or `qNF.div`.
fn combine(l1: &[Power], l2: &[Power], div: bool) -> Nf {
    let (mut a, mut b, mut out) = (l1, l2, Vec::with_capacity(l1.len() + l2.len()));
    let second = |p: &Power| Power { r: if div { -&p.r } else { p.r.clone() }, x: p.x, i: p.i };
    loop {
        match (a, b) {
            ([], rest) => {
                out.extend(rest.iter().map(second));
                return out;
            }
            (rest, []) => {
                out.extend_from_slice(rest);
                return out;
            }
            ([p, t1 @ ..], [q, t2 @ ..]) => {
                if p.i > q.i {
                    out.push(p.clone());
                    a = t1;
                } else if p.i == q.i {
                    out.push(Power { r: if div { &p.r - &q.r } else { &p.r + &q.r }, x: p.x, i: p.i });
                    (a, b) = (t1, t2);
                } else {
                    out.push(second(q));
                    b = t2;
                }
            }
        }
    }
}

impl<C: Core> Elab<C> {
    // Terms.

    fn sort_of(&mut self, t: Ty) -> Level {
        self.m.st().lv.succ(t.u)
    }

    fn fs_eq(&mut self, t: Ty, name: &str, args: &[Expr]) -> Expr {
        let s = self.sort_of(t);
        let mut all = vec![t.ty];
        all.extend(args);
        self.mk_const_app(name, &[s], &all)
    }

    /// `Eq.trans (p : a = b) (q : b = c)`.
    fn fs_trans(&mut self, f: &Field, [a, b, c]: [Expr; 3], p: Expr, q: Expr) -> Expr {
        self.fs_eq(f.t, "Eq.trans", &[a, b, c, p, q])
    }

    /// `congr_arg h (p : a = b)` for `h : α → α`.
    fn fs_congr(&mut self, f: &Field, h: Expr, a: Expr, b: Expr, p: Expr) -> Expr {
        let s = self.sort_of(f.t);
        self.mk_const_app("congrArg", &[s, s], &[f.t.ty, f.t.ty, a, b, h, p])
    }

    /// `congr_arg₂ op (p : a = a') (q : b = b')`.
    fn fs_congr2(&mut self, f: &Field, op: Expr, [a, a2, b, b2]: [Expr; 4], p: Expr, q: Expr) -> Expr {
        let s = self.sort_of(f.t);
        let ty = f.t.ty;
        self.mk_const_app("congr_arg₂", &[s, s, s], &[ty, ty, ty, op, a, a2, b, b2, p, q])
    }

    /// A lemma about commutative groups with zero, at `f`.
    fn fs_cg(&mut self, f: &Field, name: &str, args: &[Expr]) -> Expr {
        let mut all = vec![f.t.ty, f.cg];
        all.extend(args);
        self.mk_const_app(&format!("{NS}{name}"), &[f.t.u], &all)
    }

    /// A lemma, or a function, about groups with zero, at `f`.
    fn fs_gz(&mut self, f: &Field, name: &str, args: &[Expr]) -> Expr {
        let mut all = vec![f.t.ty, f.gz];
        all.extend(args);
        self.mk_const_app(&format!("{NS}{name}"), &[f.t.u], &all)
    }

    fn mk_field(&mut self, t: Ty, cg: Expr, shown: Option<Arc<Field>>) -> R<Field> {
        let us = [t.u];
        let gz = self.inst_path(t, CG, cg, GZ)?;
        let mul = self.hop(t, "HMul.hMul", "instHMul", "Mul", CG, cg)?;
        let div = self.hop(t, "HDiv.hDiv", "instHDiv", "Div", CG, cg)?;
        let mut numeral = |me: &mut Self, n: u64, class: &'static str, of: &str| -> R<Expr> {
            let i = me.inst_path(t, CG, cg, class)?;
            let lit = me.m.st().nat_lit(n);
            let i = me.mk_const_app(of, &us, &[t.ty, i]);
            Ok(me.mk_const_app("OfNat.ofNat", &us, &[t.ty, lit, i]))
        };
        let zero = numeral(self, 0, "Zero", "Zero.toOfNat0")?;
        let one = numeral(self, 1, "One", "One.toOfNat1")?;
        Ok(Field { t, cg, gz, mul, div, zero, one, shown })
    }

    /// `q(inferInstance)` for `inst : class α`.
    fn infer_instance(&mut self, t: Ty, class: &str, inst: Expr) -> Expr {
        let ty = self.mk_const_app(class, &[t.u], &[t.ty]);
        let s = self.sort_of(t);
        self.mk_const_app("inferInstance", &[s], &[ty, inst])
    }

    /// The type of `x` as a commutative group with zero.
    fn field_of(&mut self, run: &Run, x: Expr) -> R<Arc<Field>> {
        let t = self.infer_ty(x)?;
        let cg = self.nn_synth(CG, t)?;
        if let Some(f) = run.fields.borrow().iter().find(|f| f.cg == cg && f.t.ty == t.ty) {
            return Ok(f.clone());
        }
        let shown = self.infer_instance(t, CG, cg);
        let shown = Arc::new(self.mk_field(t, shown, None)?);
        let f = Arc::new(self.mk_field(t, cg, Some(shown))?);
        run.fields.borrow_mut().push(f.clone());
        Ok(f)
    }

    /// `x ^ s` for an exponent of the type `Nat` or `Int`, by the instance that `inst : class α` gives.
    fn fs_pow(&mut self, t: Ty, class: &'static str, inst: Expr, int: bool) -> R<Expr> {
        let (to, pow, exp) = if int { ("ZPow", "ZPow.toPow", "Int") } else { ("NPow", "NPow.toPow", "Nat") };
        let i = self.inst_path(t, class, inst, to)?;
        let i = self.mk_const_app(pow, &[t.u], &[t.ty, i]);
        let exp = self.mk_const_app(exp, &[], &[]);
        let i = self.mk_const_app("instHPow", &[t.u, LevelStore::ZERO], &[t.ty, exp, i]);
        Ok(self.mk_const_app("HPow.hPow", &[t.u, LevelStore::ZERO, t.u], &[t.ty, exp, t.ty, i]))
    }

    fn nat_numeral_expr(&mut self, n: &BigInt) -> Expr {
        let nat = self.mk_const_app("Nat", &[], &[]);
        let raw = self.m.mk_nat_big(n.magnitude().clone());
        let inst = self.mk_const_app("instOfNatNat", &[], &[raw]);
        self.mk_const_app("OfNat.ofNat", &[LevelStore::ZERO], &[nat, raw, inst])
    }

    /// `n ≠ 0` for a literal of `Nat` or `Int`, by `decide`; `n = 0` for `eq`.
    fn decide_exponent(&mut self, n: &BigInt, int: bool, eq: bool) -> R<Expr> {
        let zero = BigInt::zero();
        let (ty, a, b) = if int {
            (self.mk_const_app("Int", &[], &[]), self.int_lit_expr(n.clone()), self.int_lit_expr(zero))
        } else {
            (self.mk_const_app("Nat", &[], &[]), self.nat_numeral_expr(n), self.nat_numeral_expr(&zero))
        };
        let one = self.m.st().lv.succ(LevelStore::ZERO);
        let p = self.mk_const_app(if eq { "Eq" } else { "Ne" }, &[one], &[ty, a, b]);
        self.decide_proof(p)
    }

    fn pair(&mut self, f: &Field, r: &BigInt, x: Expr) -> Expr {
        let int = self.mk_const_app("Int", &[], &[]);
        let r = self.int_lit_expr(r.clone());
        self.mk_const_app("Prod.mk", &[LevelStore::ZERO, f.t.u], &[int, f.t.ty, r, x])
    }

    /// `qNF.toNF`.
    fn nf_expr(&mut self, f: &Field, l: &[Power]) -> Expr {
        let int = self.mk_const_app("Int", &[], &[]);
        let prod = self.mk_const_app("Prod", &[LevelStore::ZERO, f.t.u], &[int, f.t.ty]);
        let mut e = self.mk_const_app("List.nil", &[f.t.u], &[prod]);
        for p in l.iter().rev() {
            let pair = self.pair(f, &p.r, p.x);
            e = self.mk_const_app("Mathlib.Tactic.FieldSimp.NF.cons", &[f.t.u], &[f.t.ty, pair, e]);
        }
        e
    }

    /// `NF.eval` of it.
    fn nf_eval(&mut self, f: &Field, l: &[Power]) -> Expr {
        let l = self.nf_expr(f, l);
        self.fs_gz(f, "NF.eval", &[l])
    }

    fn nf_exprs<const N: usize>(&mut self, f: &Field, ls: [&[Power]; N]) -> [Expr; N] {
        ls.map(|l| self.nf_expr(f, l))
    }

    // Signs.

    fn neg_op(&mut self, f: &Field, field: Expr) -> R<Expr> {
        let i = self.inst_path(f.t, "Field", field, "Neg")?;
        Ok(self.mk_const_app("Neg.neg", &[f.t.u], &[f.t.ty, i]))
    }

    /// `Sign.expr`.
    fn sign_expr(&mut self, f: &Field, g: Sign, e: Expr) -> R<Expr> {
        match g {
            Sign::Plus => Ok(e),
            Sign::Minus(i) => {
                let neg = self.neg_op(f, i)?;
                Ok(self.m.st().app(neg, e))
            }
        }
    }

    /// `Sign.congr`: `± a = ± b` of `p : a = b`.
    fn sign_congr(&mut self, f: &Field, g: Sign, a: Expr, b: Expr, p: Expr) -> R<Expr> {
        match g {
            Sign::Plus => Ok(p),
            Sign::Minus(i) => {
                let neg = self.neg_op(f, i)?;
                Ok(self.fs_congr(f, neg, a, b, p))
            }
        }
    }

    /// A lemma on negation, whose instances are found here, from its explicit arguments: `Some` or none for each
    /// after the type and the two instances.
    fn sign_lemma(&mut self, f: &Field, name: &str, args: &[Option<Expr>]) -> R<Expr> {
        let c = self.m.n(name);
        let mut all = vec![Some(f.t.ty), None, None];
        all.extend(args);
        self.mk_app_opt_m(c, &all)
    }

    /// `Sign.mul` and `Sign.div`: the sign of the product or quotient of `± a` and `± b`, and the proof.
    fn sign_combine(&mut self, f: &Field, (a, g1): (Expr, Sign), (b, g2): (Expr, Sign), div: bool) -> R<(Sign, Expr)> {
        let args = [Some(a), Some(b)];
        Ok(match (g1, g2) {
            (Sign::Plus, Sign::Plus) => {
                let e = self.m.st().apps(if div { f.div } else { f.mul }, &[a, b]);
                (Sign::Plus, self.refl_at(f.t, e))
            }
            (Sign::Plus, Sign::Minus(i)) => {
                (Sign::Minus(i), if div { self.sign_lemma(f, "div_neg", &[Some(b), Some(a)])? } else { self.sign_lemma(f, "mul_neg", &args)? })
            }
            (Sign::Minus(i), Sign::Plus) => {
                (Sign::Minus(i), if div { self.sign_lemma(f, "neg_div", &[Some(b), Some(a)])? } else { self.sign_lemma(f, "neg_mul", &args)? })
            }
            (Sign::Minus(_), Sign::Minus(_)) => (Sign::Plus, self.sign_lemma(f, if div { "neg_div_neg_eq" } else { "neg_mul_neg" }, &args)?),
        })
    }

    /// `Sign.pow` and `Sign.zpow`: the sign of `(± y) ^ s`, and the proof.
    fn fs_sign_pow(&mut self, f: &Field, y: Expr, g: Sign, s: &BigInt, int: bool, power: Expr) -> R<(Sign, Expr)> {
        let Sign::Minus(i) = g else { return Ok((Sign::Plus, self.refl_at(f.t, power))) };
        let even = (s % 2u32).is_zero();
        let class = if even { "Even" } else { "Odd" };
        let n = if int { self.int_lit_expr(s.clone()) } else { self.nat_numeral_expr(s) };
        let c = self.m.n(class);
        let p = self.mk_app_m_of(c, &[n])?;
        let p = self.decide_proof(p)?;
        let lemma = format!("{class}.{}", if int { "neg_zpow" } else { "neg_pow" });
        let h = self.sign_lemma(f, &lemma, &[None, Some(p), Some(y)])?;
        Ok((if even { Sign::Plus } else { Sign::Minus(i) }, h))
    }

    /// `Sign.mkEqMul`: `a = c * ± e` of `a = ± b`, `b = c * d` and `d = e`.
    fn sign_eq_mul(&mut self, f: &Field, g: Sign, [a, b, c, d, e]: [Expr; 5], p1: Expr, p2: Expr, p3: Expr) -> R<Expr> {
        let cd = self.m.st().apps(f.mul, &[c, d]);
        let h2 = self.sign_congr(f, g, b, cd, p2)?;
        let (gb, gcd, gd, ge) = (self.sign_expr(f, g, b)?, self.sign_expr(f, g, cd)?, self.sign_expr(f, g, d)?, self.sign_expr(f, g, e)?);
        let h3 = match g {
            Sign::Plus => self.refl_at(f.t, cd),
            Sign::Minus(_) => {
                let h = self.sign_lemma(f, "mul_neg", &[Some(c), Some(d)])?;
                let cgd = self.m.st().apps(f.mul, &[c, gd]);
                self.fs_eq(f.t, "Eq.symm", &[cgd, gcd, h])
            }
        };
        let h4 = self.sign_congr(f, g, d, e, p3)?;
        let mul = self.inst_path(f.t, CG, f.cg, "Mul")?;
        Ok(self.mk_const_app(&format!("{NS}eq_mul_of_eq_eq_eq_mul"), &[f.t.u], &[f.t.ty, mul, a, gb, gcd, c, gd, ge, p1, h2, h3, h4]))
    }

    // Side conditions.

    /// The proof of `ty`, a failure when there is none.
    fn fs_disch(&mut self, run: &Run, ty: Expr) -> R<Expr> {
        let found = match &run.disch {
            Disch::Default(ctx) => self.at_transparency(Transparency::Reducible, |me| me.field_discharge(ctx, ty))?,
            Disch::Tactic(ctx) => {
                let mut ctx = (**ctx).clone();
                self.discharge_proof(&mut ctx, ty)?
            }
        };
        found.map_or_else(|| self.nn_fail(), Ok)
    }

    /// `FieldSimp.discharge`: an assumption, `norm_num`, `positivity`, or `simp` with this as its discharger.
    pub(super) fn field_discharge(&mut self, ctx: &SimpCtx, prop: Expr) -> R<Option<Expr>> {
        if !self.m.tick() {
            return Err(self.m.limit_error("field_simp"));
        }
        if let Some(h) = self.discharge_using_assumption(ctx, prop)? {
            return Ok(Some(h));
        }
        let prop = self.m.instantiate_mvars(prop);
        if self.ne_sides(prop).is_some() {
            let found = self.observing(|me| {
                let t = me.infer_ty(prop)?;
                me.nn_derive(t, prop)
            })?;
            if let Some(NRes::Bool(true, p)) = found {
                return Ok(Some(p));
            }
        }
        let mut passed = None;
        if let Some(p) = self.try_positivity(prop, &mut passed)? {
            return Ok(Some(p));
        }
        let mut inner = ctx.clone();
        if !inner.field_disch {
            const LEMMAS: [&str; 7] = ["two_ne_zero", "three_ne_zero", "four_ne_zero", "mul_ne_zero", "pow_ne_zero", "zpow_ne_zero", "Nat.cast_add_one_ne_zero"];
            let lemmas: Vec<_> = LEMMAS.iter().map(|n| (self.m.n(n), false, false, 1000)).collect();
            self.add_local_thms(&mut inner, &lemmas)?;
            inner.field_disch = true;
            inner.lean_well_behaved_discharge = false;
        }
        inner.discharge_depth += 1;
        let r = self.simp_main(&mut inner, prop)?;
        if self.is_true(r.expr) {
            let p = self.observing(|me| {
                let h = me.get_proof(r)?;
                me.mk_of_eq_true(h)
            })?;
            if p.is_some() {
                return Ok(p);
            }
        }
        match passed {
            Some(name) => Err(unsupported(format!("the positivity extension `{name}`"))),
            None => Ok(None),
        }
    }

    fn ne_zero(&mut self, f: &Field, e: Expr) -> Expr {
        self.fs_eq(f.t, "Ne", &[e, f.zero])
    }

    /// `x ≠ 0` proved.
    fn disch_ne(&mut self, run: &Run, f: &Field, e: Expr) -> R<Expr> {
        let p = self.ne_zero(f, e);
        self.fs_disch(run, p)
    }

    /// `mkDenomConditionProofSucc`, and with `ne` false `mkDenomConditionProofSucc'`: the proof of `e ≠ 0`, and that
    /// of the condition on `(r, e) :: l` from the one on `l`.
    #[allow(clippy::too_many_arguments)]
    fn cond_succ(&mut self, run: &Run, f: &Field, cond: Cond, l: &[Power], p0: Option<Expr>, e: Expr, r: &BigInt, ne: bool) -> R<(Option<Expr>, Option<Expr>)> {
        let (r, list) = (self.int_lit_expr(r.clone()), self.nf_expr(f, l));
        Ok(match (cond, p0) {
            (Cond::Nonzero, Some(p0)) => {
                let p = self.disch_ne(run, f, e)?;
                (Some(p), Some(self.fs_gz(f, "NF.cons_ne_zero", &[r, e, p, list, p0])))
            }
            (Cond::Positive([order, mono, reflect, one]), Some(p0)) => {
                let us = [f.t.u];
                let pre = self.mk_const_app("PartialOrder.toPreorder", &us, &[f.t.ty, order]);
                let lt = self.mk_const_app("Preorder.toLT", &us, &[f.t.ty, pre]);
                let p = self.mk_const_app("LT.lt", &us, &[f.t.ty, lt, f.zero, e]);
                let p = self.fs_disch(run, p)?;
                let ne = self.mk_const_app("LT.lt.ne'", &us, &[f.t.ty, pre, e, f.zero, p]);
                (Some(ne), Some(self.fs_gz(f, "NF.cons_pos", &[order, mono, reflect, one, r, e, p, list, p0])))
            }
            _ => (if ne { Some(self.disch_ne(run, f, e)?) } else { None }, None),
        })
    }

    /// `proofZero`.
    fn cond_zero(&mut self, f: &Field, cond: Cond) -> R<Option<Expr>> {
        let name = match cond {
            Cond::None => return Ok(None),
            Cond::Nonzero => "one_ne_zero",
            Cond::Positive(_) => "zero_lt_one",
        };
        let zero = self.inst_path(f.t, CG, f.cg, "Zero")?;
        let one = self.inst_path(f.t, CG, f.cg, "One")?;
        let mut args = vec![Some(f.t.ty), Some(zero), Some(one)];
        match cond {
            Cond::Positive([order, ..]) => args.extend([Some(order), None, None]),
            _ => args.push(None),
        }
        let c = self.m.n(name);
        Ok(Some(self.mk_app_opt_m(c, &args)?))
    }

    // Lists.

    /// `tryClearZero`: `(r, x) :: l` without its head if that is `x ^ 0` and `x` is not zero, and the proof.
    fn clear_zero(&mut self, run: &Run, f: &Field, r: &BigInt, x: Expr, i: usize, l: &[Power]) -> R<(Nf, Expr)> {
        let whole = cons(r.clone(), x, i, l);
        if r.is_zero() {
            let found = self.observing(|me| {
                let p = me.disch_ne(run, f, x)?;
                let hr = me.decide_exponent(r, true, true)?;
                let (r, list) = (me.int_lit_expr(r.clone()), me.nf_expr(f, l));
                Ok(me.fs_cg(f, "NF.eval_cons_of_pow_eq_zero", &[r, hr, x, p, list]))
            })?;
            if let Some(p) = found {
                return Ok((l.to_vec(), p));
            }
        }
        let e = self.nf_eval(f, &whole);
        Ok((whole, self.refl_at(f.t, e)))
    }

    /// `removeZeros`.
    fn remove_zeros(&mut self, run: &Run, f: &Field, l: &[Power]) -> R<(Nf, Expr)> {
        let [head, t @ ..] = l else {
            let e = self.nf_eval(f, &[]);
            return Ok((Vec::new(), self.refl_at(f.t, e)));
        };
        let (t2, p) = self.remove_zeros(run, f, t)?;
        let (l2, q) = self.clear_zero(run, f, &head.r, head.x, head.i, &t2)?;
        let [a, b, c] = self.nf_exprs(f, [t, &t2, &l2]);
        let r = self.int_lit_expr(head.r.clone());
        Ok((l2, self.fs_cg(f, "NF.eval_cons_eq_eval_of_eq_of_eq", &[r, head.x, a, b, c, p, q])))
    }

    /// `split`: the positive powers, the negations of the negative ones, and the proof.
    fn nf_split(&mut self, f: &Field, l: &[Power]) -> R<(Nf, Nf, Expr)> {
        let [head, t @ ..] = l else {
            let c = self.m.n("div_one");
            let p = self.mk_app_opt_m(c, &[Some(f.t.ty), None, Some(f.one)])?;
            let q = self.m.st().apps(f.div, &[f.one, f.one]);
            return Ok((Vec::new(), Vec::new(), self.fs_eq(f.t, "Eq.symm", &[q, f.one, p])));
        };
        let (n, d, p) = self.nf_split(f, t)?;
        let [te, ne, de] = self.nf_exprs(f, [t, &n, &d]);
        let one = BigInt::one();
        Ok(if head.r.is_positive() {
            let r = self.int_lit_expr(head.r.clone());
            let p = self.fs_cg(f, "NF.cons_eq_div_of_eq_div", &[r, head.x, te, ne, de, p]);
            (cons(head.r.clone(), head.x, head.i, &n), d, p)
        } else if head.r.is_zero() {
            let p = self.fs_cg(f, "NF.cons_zero_eq_div_of_eq_div", &[head.x, te, ne, de, p]);
            (cons(one.clone(), head.x, head.i, &n), cons(one, head.x, head.i, &d), p)
        } else {
            let r = -&head.r;
            let re = self.int_lit_expr(r.clone());
            let p = self.fs_cg(f, "NF.cons_eq_div_of_eq_div'", &[re, head.x, te, ne, de, p]);
            (n, cons(r, head.x, head.i, &d), p)
        })
    }

    /// `evalPrettyMonomial` at the group with zero `gz`: `x ^ r` as it is written, and the proof.
    fn pretty_power(&mut self, f: &Field, gz: Expr, r: &BigInt, x: Expr) -> R<(Expr, Expr)> {
        let lemma = |me: &mut Self, name: &str, args: &[Expr]| {
            let mut all = vec![f.t.ty, gz];
            all.extend(args);
            me.mk_const_app(&format!("{NS}{name}"), &[f.t.u], &all)
        };
        if r.is_zero() {
            let div = self.hop(f.t, "HDiv.hDiv", "instHDiv", "Div", GZ, gz)?;
            return Ok((self.m.st().apps(div, &[x, x]), lemma(self, "zpow'_zero_eq_div", &[x])));
        }
        if r.is_one() {
            return Ok((x, lemma(self, "zpow'_one", &[x])));
        }
        let int = r.is_negative();
        let pf = self.decide_exponent(r, int, false)?;
        let n = if int { self.int_lit_expr(r.clone()) } else { self.nat_numeral_expr(r) };
        let pow = self.fs_pow(f.t, GZ, gz, int)?;
        let e = self.m.st().apps(pow, &[x, n]);
        Ok((e, lemma(self, if int { "zpow'_of_ne_zero_right" } else { "zpow'_ofNat" }, &[x, n, pf])))
    }

    /// `evalPrettyAux`: the product of the powers, and the proof.
    fn pretty_product(&mut self, f: &Field, l: &[Power]) -> R<(Expr, Expr)> {
        let [head, t @ ..] = l else {
            return Ok((f.one, self.refl_at(f.t, f.one)));
        };
        let gz = self.infer_instance(f.t, GZ, f.gz);
        let (e, pe) = self.pretty_power(f, gz, &head.r, head.x)?;
        let r = self.int_lit_expr(head.r.clone());
        let power = self.mk_const_app(&format!("{NS}zpow'"), &[f.t.u], &[f.t.ty, gz, head.x, r]);
        let (pair, list) = (self.pair(f, &head.r, head.x), self.nf_expr(f, t));
        let step = self.fs_cg(f, "NF.eval_cons", &[pair, list]);
        let (whole, rest) = (self.nf_eval(f, l), self.nf_eval(f, t));
        let mid = self.m.st().apps(f.mul, &[rest, power]);
        if t.is_empty() {
            let class = self.inst_path(f.t, CG, f.cg, "MulOneClass")?;
            let one_mul = self.mk_const_app("one_mul", &[f.t.u], &[f.t.ty, class, power]);
            let p = self.fs_trans(f, [mid, power, e], one_mul, pe);
            return Ok((e, self.fs_trans(f, [whole, mid, e], step, p)));
        }
        let (t2, pt) = self.pretty_product(f, t)?;
        let out = self.m.st().apps(f.mul, &[t2, e]);
        let p = self.fs_congr2(f, f.mul, [rest, t2, power, e], pt, pe);
        Ok((out, self.fs_trans(f, [whole, mid, out], step, p)))
    }

    /// `evalPretty`: `numerator / denominator`, and the proof.
    fn pretty(&mut self, f: &Field, l: &[Power]) -> R<(Expr, Expr)> {
        let (n, d, p) = self.nf_split(f, l)?;
        let shown = f.shown.clone().expect("a field of the terms");
        let (num, pn) = self.pretty_product(&shown, &n)?;
        let (whole, ne) = (self.nf_eval(f, l), self.nf_eval(f, &n));
        if d.is_empty() {
            let class = self.nn_synth("DivInvOneMonoid", f.t)?;
            let args = [f.t.ty, class, whole, ne, num, p, pn];
            return Ok((num, self.mk_const_app(&format!("{NS}eq_div_of_eq_one_of_subst"), &[f.t.u], &args)));
        }
        let (den, pd) = self.pretty_product(&shown, &d)?;
        let de = self.nf_eval(f, &d);
        let class = self.inst_path(f.t, CG, f.cg, "Div")?;
        let args = [f.t.ty, class, whole, ne, de, num, den, p, pn, pd];
        let p = self.mk_const_app(&format!("{NS}eq_div_of_subst"), &[f.t.u], &args);
        Ok((self.m.st().apps(f.div, &[num, den]), p))
    }

    /// `mkMulProof` and `mkDivProof`.
    fn combine_proof(&mut self, f: &Field, l1: &[Power], l2: &[Power], div: bool) -> Expr {
        let op = if div { "div" } else { "mul" };
        match (l1, l2) {
            ([], l) => {
                if div {
                    let l = self.nf_expr(f, l);
                    return self.fs_cg(f, "NF.one_div_eq_eval", &[l]);
                }
                let e = self.nf_eval(f, l);
                self.unit_lemma(f, "one_mul", e)
            }
            (l, []) => {
                let e = self.nf_eval(f, l);
                self.unit_lemma(f, if div { "div_one" } else { "mul_one" }, e)
            }
            ([a, t1 @ ..], [b, t2 @ ..]) => {
                if a.i == b.i {
                    let h = self.combine_proof(f, t1, t2, div);
                    let l = combine(t1, t2, div);
                    let [x, y, z] = self.nf_exprs(f, [t1, t2, &l]);
                    let (r1, r2) = (self.int_lit_expr(a.r.clone()), self.int_lit_expr(b.r.clone()));
                    return self.fs_cg(f, &format!("NF.{op}_eq_eval₂"), &[r1, r2, a.x, x, y, z, h]);
                }
                let first = a.i > b.i;
                let (x, y) = if first { (t1, l2) } else { (l1, t2) };
                let h = self.combine_proof(f, x, y, div);
                let l = combine(x, y, div);
                let [x, y, z] = self.nf_exprs(f, [t1, t2, &l]);
                let (a, b) = (self.pair(f, &a.r, a.x), self.pair(f, &b.r, b.x));
                self.fs_cg(f, &format!("NF.{op}_eq_eval{}", if first { "₁" } else { "₃" }), &[a, b, x, y, z, h])
            }
        }
    }

    /// `one_mul`, `mul_one` or `div_one` at `e`.
    fn unit_lemma(&mut self, f: &Field, name: &str, e: Expr) -> Expr {
        let class = if name == "div_one" { self.nn_synth("DivInvOneMonoid", f.t) } else { self.inst_path(f.t, CG, f.cg, "MulOneClass") };
        let class = class.unwrap_or(f.cg);
        self.mk_const_app(name, &[f.t.u], &[f.t.ty, class, e])
    }

    /// `gcd`.
    fn nf_gcd(&mut self, run: &Run, f: &Field, l1: &[Power], l2: &[Power], cond: Cond) -> R<Gcd> {
        if !self.m.tick() {
            return Err(self.m.limit_error("field_simp"));
        }
        let flip = |g: Gcd| Gcd { l: g.l, l1: g.l2, l2: g.l1, p1: g.p2, p2: g.p1, p0: g.p0 };
        match (l1, l2) {
            ([], []) => {
                let e = self.nf_eval(f, &[]);
                let p = self.unit_lemma(f, "one_mul", e);
                Ok(Gcd { l: Vec::new(), l1: Vec::new(), l2: Vec::new(), p1: p, p2: p, p0: self.cond_zero(f, cond)? })
            }
            ([a, t @ ..], []) => self.gcd_absent(run, f, a, t, &[], cond),
            ([], [b, t @ ..]) => self.gcd_absent(run, f, b, t, &[], cond).map(flip),
            ([a, t1 @ ..], [b, t2 @ ..]) => {
                if a.i > b.i {
                    self.gcd_absent(run, f, a, t1, l2, cond)
                } else if a.i == b.i {
                    self.gcd_both(run, f, (a, t1), (b, t2), cond)
                } else {
                    self.gcd_absent(run, f, b, t2, l1, cond).map(flip)
                }
            }
        }
    }

    /// `eval_mul_eval_cons`: `l * ((n, e) :: k) = (n, e) :: whole`.
    fn gcd_keep(&mut self, f: &Field, a: &Power, l: &[Power], k: &[Power], whole: &[Power], p: Expr) -> Expr {
        let [l, k, w] = self.nf_exprs(f, [l, k, whole]);
        let n = self.int_lit_expr(a.r.clone());
        self.fs_cg(f, "NF.eval_mul_eval_cons", &[n, a.x, l, k, w, p])
    }

    /// `eval_cons_mul_eval`: `((n, e) :: l) * k = (n, e) :: whole`.
    fn gcd_pull(&mut self, f: &Field, n: &BigInt, e: Expr, l: &[Power], k: &[Power], whole: &[Power], p: Expr) -> Expr {
        let [l, k, w] = self.nf_exprs(f, [l, k, whole]);
        let n = self.int_lit_expr(n.clone());
        self.fs_cg(f, "NF.eval_cons_mul_eval", &[n, e, l, k, w, p])
    }

    /// The atom of `a` is in the first list, `a :: t`, but not in the second.
    fn gcd_absent(&mut self, run: &Run, f: &Field, a: &Power, t: &[Power], l2: &[Power], cond: Cond) -> R<Gcd> {
        let g = self.nf_gcd(run, f, t, l2, cond)?;
        if a.r.is_zero() {
            let (k, q) = self.clear_zero(run, f, &a.r, a.x, a.i, &g.l1)?;
            let [l, l1, w, k2] = self.nf_exprs(f, [&g.l, &g.l1, t, &k]);
            let p1 = self.fs_cg(f, "NF.eval_mul_eval_cons_zero", &[a.x, l, l1, w, k2, g.p1, q]);
            return Ok(Gcd { l1: k, p1, ..g });
        }
        if a.r.is_negative() {
            let found = self.observing(|me| me.cond_succ(run, f, cond, &g.l, g.p0, a.x, &a.r, true))?;
            if let Some((Some(ne), p0)) = found {
                let p1 = self.gcd_pull(f, &a.r, a.x, &g.l, &g.l1, t, g.p1);
                let [l, k, w] = self.nf_exprs(f, [&g.l, &g.l2, l2]);
                let n = self.int_lit_expr(a.r.clone());
                let p2 = self.fs_cg(f, "NF.eval_cons_mul_eval_cons_neg", &[n, a.x, ne, l, k, w, g.p2]);
                return Ok(Gcd { l: cons(a.r.clone(), a.x, a.i, &g.l), l1: g.l1, l2: cons(-&a.r, a.x, a.i, &g.l2), p1, p2, p0 });
            }
        }
        let p1 = self.gcd_keep(f, a, &g.l, &g.l1, t, g.p1);
        Ok(Gcd { l1: cons(a.r.clone(), a.x, a.i, &g.l1), p1, ..g })
    }

    /// The atom is in both.
    fn gcd_both(&mut self, run: &Run, f: &Field, (a, t1): (&Power, &[Power]), (b, t2): (&Power, &[Power]), cond: Cond) -> R<Gcd> {
        let g = self.nf_gcd(run, f, t1, t2, cond)?;
        let e = a.x;
        let least = if a.r < b.r { &a.r } else { &b.r };
        let found = self.observing(|me| me.cond_succ(run, f, cond, &g.l, g.p0, e, least, false))?;
        let Some((_, p0)) = found else {
            let p1 = self.gcd_keep(f, a, &g.l, &g.l1, t1, g.p1);
            let p2 = self.gcd_keep(f, b, &g.l, &g.l2, t2, g.p2);
            return Ok(Gcd { l: g.l, l1: cons(a.r.clone(), a.x, a.i, &g.l1), l2: cons(b.r.clone(), b.x, b.i, &g.l2), p1, p2, p0: g.p0 });
        };
        let mut side = |me: &mut Self, r: &BigInt, k: Nf, t: &[Power], p: Expr| {
            if r == least {
                let p = me.gcd_pull(f, r, e, &g.l, &k, t, p);
                return (k, p);
            }
            let more = r - least;
            let [l, k2, w] = me.nf_exprs(f, [&g.l, &k, t]);
            let (n, m) = (me.int_lit_expr(least.clone()), me.int_lit_expr(more.clone()));
            let p = me.fs_cg(f, "NF.mul_eq_eval₂", &[n, m, e, l, k2, w, p]);
            (cons(more, e, a.i, &k), p)
        };
        let (l1, p1) = side(self, &a.r, g.l1.clone(), t1, g.p1);
        let (l2, p2) = side(self, &b.r, g.l2.clone(), t2, g.p2);
        Ok(Gcd { l: cons(least.clone(), e, a.i, &g.l), l1, l2, p1, p2, p0 })
    }

    // Terms to lists.

    /// The match on `x` of `normalize`.
    fn field_view(&mut self, f: &Field, x: Expr) -> R<View> {
        const OPS: [&str; 8] = ["HMul.hMul", "HDiv.hDiv", "Inv.inv", "HPow.hPow", "OfNat.ofNat", "HAdd.hAdd", "HSub.hSub", "Neg.neg"];
        let head = self.head_name_args(x).0;
        let one = OPS.contains(&head.as_str());
        if !one {
            // Only what unfolds, or could be anything, can still be one of them.
            let y = self.m.whnf_r(x)?;
            let st = self.m.st_ref();
            if y == x && !matches!(st.get(st.app_fn(x)), E::MVar(_)) {
                return Ok(View::Atom);
            }
        }
        for op in OPS {
            if one && op != head {
                continue;
            }
            for int in if op == "HPow.hPow" { &[true, false][..] } else { &[false] } {
                let int = *int;
                let found = self.with_new_mctx_depth(|me| {
                    let t = f.t;
                    let var = |me: &mut Self, ty: Expr| me.m.new_mvar(ty, MKind::Natural);
                    let inst = |me: &mut Self, class: &str| {
                        let ty = me.mk_const_app(class, &[t.u], &[t.ty]);
                        me.m.new_mvar(ty, MKind::Natural)
                    };
                    let mut xs = Vec::new();
                    let pat = match op {
                        "HMul.hMul" | "HDiv.hDiv" => {
                            xs.extend([var(me, t.ty), var(me, t.ty)]);
                            me.m.st().apps(if op == "HMul.hMul" { f.mul } else { f.div }, &xs)
                        }
                        "Inv.inv" => {
                            xs.push(var(me, t.ty));
                            let inv = me.fs_inv(f)?;
                            me.m.st().app(inv, xs[0])
                        }
                        "HPow.hPow" => {
                            let exp = me.mk_const_app(if int { "Int" } else { "Nat" }, &[], &[]);
                            xs.extend([var(me, t.ty), var(me, exp)]);
                            let pow = me.fs_pow(t, CG, f.cg, int)?;
                            me.m.st().apps(pow, &xs)
                        }
                        "OfNat.ofNat" => f.one,
                        "HAdd.hAdd" | "HSub.hSub" => {
                            let add = op == "HAdd.hAdd";
                            let i = inst(me, if add { "Add" } else { "Sub" });
                            xs.extend([i, var(me, t.ty), var(me, t.ty)]);
                            let i = me.mk_const_app(if add { "instHAdd" } else { "instHSub" }, &[t.u], &[t.ty, i]);
                            me.mk_const_app(op, &[t.u; 3], &[t.ty, t.ty, t.ty, i, xs[1], xs[2]])
                        }
                        _ => {
                            let i = inst(me, "Neg");
                            xs.extend([i, var(me, t.ty)]);
                            me.mk_const_app(op, &[t.u], &[t.ty, xs[0], xs[1]])
                        }
                    };
                    if !me.at_transparency(Transparency::Reducible, |me| me.m.is_def_eq(pat, x))? {
                        return Ok(None);
                    }
                    Ok(Some(xs.into_iter().map(|x| me.m.instantiate_mvars(x)).collect::<Vec<_>>()))
                })?;
                let Some(a) = found else { continue };
                return Ok(match op {
                    "HMul.hMul" => View::Mul(a[0], a[1]),
                    "HDiv.hDiv" => View::Div(a[0], a[1]),
                    "Inv.inv" => View::Inv(a[0]),
                    "HPow.hPow" if int => View::ZPow(a[0], a[1]),
                    "HPow.hPow" => View::Pow(a[0], a[1]),
                    "OfNat.ofNat" => View::One,
                    "HAdd.hAdd" => View::Add(a[0], a[1], a[2]),
                    "HSub.hSub" => View::Sub(a[0], a[1], a[2]),
                    _ => View::Neg(a[0], a[1]),
                });
            }
        }
        Ok(View::Atom)
    }

    fn fs_inv(&mut self, f: &Field) -> R<Expr> {
        let i = self.inst_path(f.t, CG, f.cg, "Inv")?;
        Ok(self.mk_const_app("Inv.inv", &[f.t.u], &[f.t.ty, i]))
    }

    /// `baseCase`: `y` as an atom, normalized first if `eval`.
    fn field_atom(&mut self, run: &Run, f: &Field, y: Expr, eval: bool) -> R<(Nf, Expr)> {
        let mut run = run.clone();
        let (z, pz) = if eval && run.recurse.is_some() {
            let r = self.field_subexpressions(&run, y, false)?;
            (r.expr, r.proof)
        } else {
            (y, None)
        };
        let (i, x) = self.add_atom(&mut run.atoms, z)?;
        let p = self.fs_gz(f, "NF.atom_eq_eval", &[x]);
        let l = vec![Power { r: BigInt::one(), x, i }];
        let Some(pz) = pz else { return Ok((l, p)) };
        let e = self.nf_eval(f, &l);
        Ok((l, self.fs_trans(f, [y, z, e], pz, p)))
    }

    /// `normalize`.
    fn field_normalize(&mut self, run: &Run, f: &Field, x: Expr) -> R<Normal> {
        if !self.m.tick() {
            return Err(self.m.limit_error("field_simp"));
        }
        self.with_inc_rec_depth(|me| me.field_normalize_core(run, f, x))
    }

    /// `x` as an atom.
    fn normal_atom(&mut self, run: &Run, f: &Field, x: Expr) -> R<Normal> {
        let (l, p) = self.field_atom(run, f, x, true)?;
        Ok(Normal { y: x, g: Sign::Plus, sign: self.refl_at(f.t, x), l, p })
    }

    fn field_normalize_core(&mut self, run: &Run, f: &Field, x: Expr) -> R<Normal> {
        let or_atom = |me: &mut Self, r: Option<Normal>| match r {
            Some(r) => Ok(r),
            None => me.normal_atom(run, f, x),
        };
        match self.field_view(f, x)? {
            View::Atom => self.normal_atom(run, f, x),
            View::One => {
                let p = self.nf_one(f);
                Ok(Normal { y: f.one, g: Sign::Plus, sign: self.refl_at(f.t, f.one), l: Vec::new(), p })
            }
            View::Mul(a, b) => self.normal_product(run, f, x, a, b, false),
            View::Div(a, b) => self.normal_product(run, f, x, a, b, true),
            View::Inv(a) => {
                let n = self.field_normalize(run, f, a)?;
                let inv = self.fs_inv(f)?;
                let y = self.m.st().app(inv, n.y);
                let signed = self.sign_expr(f, n.g, n.y)?;
                let h = match n.g {
                    Sign::Plus => self.refl_at(f.t, y),
                    Sign::Minus(_) => self.sign_lemma(f, "inv_neg", &[Some(n.y)])?,
                };
                let c = self.fs_congr(f, inv, a, signed, n.sign);
                let (mid, to) = (self.m.st().app(inv, signed), self.sign_expr(f, n.g, y)?);
                let sign = self.fs_trans(f, [x, mid, to], c, h);
                let l = self.nf_expr(f, &n.l);
                let p = self.fs_cg(f, "NF.inv_eq_eval", &[l, n.y, n.p]);
                Ok(Normal { y, g: n.g, sign, l: on_exponent(&n.l, |r| -r), p })
            }
            View::ZPow(a, s) => self.normal_power(run, f, x, a, s, true),
            View::Pow(a, s) => self.normal_power(run, f, x, a, s, false),
            View::Add(i, a, b) => {
                let r = self.observing(|me| me.normal_sum(run, f, x, i, a, b, false))?;
                or_atom(self, r)
            }
            View::Sub(i, a, b) => {
                let r = self.observing(|me| me.normal_sum(run, f, x, i, a, b, true))?;
                or_atom(self, r)
            }
            View::Neg(i, a) => {
                let r = self.observing(|me| {
                    let field = me.nn_synth("Field", f.t)?;
                    let n = me.field_normalize(run, f, a)?;
                    let neg = me.mk_const_app("Neg.neg", &[f.t.u], &[f.t.ty, i]);
                    let signed = me.sign_expr(f, n.g, n.y)?;
                    let (g, h) = match n.g {
                        Sign::Plus => {
                            let e = me.m.st().app(neg, n.y);
                            (Sign::Minus(field), me.refl_at(f.t, e))
                        }
                        Sign::Minus(_) => {
                            let c = me.m.n("neg_neg");
                            (Sign::Plus, me.mk_app_opt_m(c, &[Some(f.t.ty), None, Some(n.y)])?)
                        }
                    };
                    let c = me.fs_congr(f, neg, a, signed, n.sign);
                    let (mid, to) = (me.m.st().app(neg, signed), me.sign_expr(f, g, n.y)?);
                    let sign = me.fs_trans(f, [x, mid, to], c, h);
                    Ok(Normal { y: n.y, g, sign, l: n.l, p: n.p })
                })?;
                or_atom(self, r)
            }
        }
    }

    /// `NF.one_eq_eval`.
    fn nf_one(&mut self, f: &Field) -> Expr {
        self.fs_gz(f, "NF.one_eq_eval", &[])
    }

    /// `a * b` or `a / b`.
    fn normal_product(&mut self, run: &Run, f: &Field, x: Expr, a: Expr, b: Expr, div: bool) -> R<Normal> {
        let n1 = self.field_normalize(run, f, a)?;
        let n2 = self.field_normalize(run, f, b)?;
        let op = if div { f.div } else { f.mul };
        let pl = self.combine_proof(f, &n1.l, &n2.l, div);
        let l = combine(&n1.l, &n2.l, div);
        let (g, h) = self.sign_combine(f, (n1.y, n1.g), (n2.y, n2.g), div)?;
        let y = self.m.st().apps(op, &[n1.y, n2.y]);
        let (s1, s2) = (self.sign_expr(f, n1.g, n1.y)?, self.sign_expr(f, n2.g, n2.y)?);
        let c = self.fs_congr2(f, op, [a, s1, b, s2], n1.sign, n2.sign);
        let (mid, to) = (self.m.st().apps(op, &[s1, s2]), self.sign_expr(f, g, y)?);
        let sign = self.fs_trans(f, [x, mid, to], c, h);
        let [e1, e2, e] = self.nf_exprs(f, [&n1.l, &n2.l, &l]);
        let p = self.fs_gz(f, if div { "NF.div_eq_eval" } else { "NF.mul_eq_eval" }, &[e1, e2, e, n1.y, n2.y, n1.p, n2.p, pl]);
        Ok(Normal { y, g, sign, l, p })
    }

    /// `a ^ s`.
    fn normal_power(&mut self, run: &Run, f: &Field, x: Expr, a: Expr, s: Expr, int: bool) -> R<Normal> {
        let value = if int { self.numeral_int(s) } else { self.numeral_nat(s).map(BigInt::from) };
        let Some(s) = value else { return self.normal_atom(run, f, x) };
        if s.is_zero() {
            let c = self.m.n(if int { "zpow_zero" } else { "pow_zero" });
            let sign = self.mk_app_opt_m(c, &[Some(f.t.ty), None, Some(a)])?;
            let p = self.nf_one(f);
            return Ok(Normal { y: f.one, g: Sign::Plus, sign, l: Vec::new(), p });
        }
        let n = self.field_normalize(run, f, a)?;
        let ps = self.decide_exponent(&s, int, false)?;
        let pow = self.fs_pow(f.t, CG, f.cg, int)?;
        let se = if int { self.int_lit_expr(s.clone()) } else { self.nat_numeral_expr(&s) };
        let y = self.m.st().apps(pow, &[n.y, se]);
        let (g, h) = self.fs_sign_pow(f, n.y, n.g, &s, int, y)?;
        let signed = self.sign_expr(f, n.g, n.y)?;
        let to_pow = {
            let v = self.m.st().bvar(0);
            let body = self.m.st().apps(pow, &[v, se]);
            let name = self.m.n("x");
            self.m.st().lam(name, BI::Default, f.t.ty, body)
        };
        let c = self.fs_congr(f, to_pow, a, signed, n.sign);
        let (mid, to) = (self.m.st().apps(pow, &[signed, se]), self.sign_expr(f, g, y)?);
        let sign = self.fs_trans(f, [x, mid, to], c, h);
        let l = self.nf_expr(f, &n.l);
        let p = self.fs_cg(f, if int { "NF.zpow_eq_eval" } else { "NF.pow_eq_eval" }, &[l, se, ps, n.y, n.p]);
        Ok(Normal { y, g, sign, l: on_exponent(&n.l, |r| &s * r), p })
    }

    /// A side of a sum or of a relation, `x = ± y` and `y = eval l`, written over the common factor `c`, of which
    /// `k` is left: what is written, `± e`, and the proof of `x = eval c * ± e`.
    fn cancelled(&mut self, f: &Field, x: Expr, n: &Normal, c: &[Power], k: &[Power], pk: Expr) -> R<(Expr, Expr)> {
        let (e, pe) = self.pretty(f, k)?;
        let (le, ce, ke) = (self.nf_eval(f, &n.l), self.nf_eval(f, c), self.nf_eval(f, k));
        let ck = self.m.st().apps(f.mul, &[ce, ke]);
        let back = self.fs_eq(f.t, "Eq.symm", &[ck, le, pk]);
        let p = self.fs_trans(f, [n.y, le, ck], n.p, back);
        let h = self.sign_eq_mul(f, n.g, [x, n.y, ce, ke, e], n.sign, p, pe)?;
        Ok((self.sign_expr(f, n.g, e)?, h))
    }

    /// `a + b` or `a - b`, whose instance is `i`.
    #[allow(clippy::too_many_arguments)]
    fn normal_sum(&mut self, run: &Run, f: &Field, x: Expr, i: Expr, a: Expr, b: Expr, sub: bool) -> R<Normal> {
        let from = if sub { "Field" } else { "Semifield" };
        let field = self.nn_synth(from, f.t)?;
        let n1 = self.field_normalize(run, f, a)?;
        let n2 = self.field_normalize(run, f, b)?;
        let g = self.nf_gcd(run, f, &n1.l, &n2.l, Cond::None)?;
        let (e1, p1) = self.cancelled(f, a, &n1, &g.l, &g.l1, g.p1)?;
        let (e2, p2) = self.cancelled(f, b, &n2, &g.l, &g.l2, g.p2)?;
        let (wrap, op) = if sub { ("instHSub", "HSub.hSub") } else { ("instHAdd", "HAdd.hAdd") };
        let us = [f.t.u];
        let ty = f.t.ty;
        let inst = self.mk_const_app(wrap, &us, &[ty, i]);
        let e = self.mk_const_app(op, &[f.t.u; 3], &[ty, ty, ty, inst, e1, e2]);
        let (atom, pa) = self.field_atom(run, f, e, false)?;
        let pm = self.combine_proof(f, &g.l, &atom, false);
        let l = combine(&g.l, &atom, false);
        let (ae, le, ce) = (self.nf_eval(f, &atom), self.nf_eval(f, &l), self.nf_eval(f, &g.l));
        let (class, lemma) = if sub { ("Ring", "subst_sub") } else { ("Semiring", "subst_add") };
        let ring = self.inst_path(f.t, from, field, class)?;
        let p = self.mk_const_app(&format!("{NS}{lemma}"), &us, &[ty, ring, a, b, e1, e2, ae, le, ce, p1, p2, pa, pm]);
        Ok(Normal { y: x, g: Sign::Plus, sign: self.refl_at(f.t, x), l, p })
    }

    // The steps.

    /// `reduceExpr`.
    fn field_reduce_expr(&mut self, run: &Run, x: Expr) -> R<SRes> {
        const OPS: [&str; 7] = ["HMul.hMul", "HDiv.hDiv", "Inv.inv", "HPow.hPow", "HAdd.hAdd", "HSub.hSub", "Neg.neg"];
        if !matches!(self.m.st_ref().get(x), E::App(..)) || !OPS.contains(&self.head_name_args(x).0.as_str()) {
            return self.nn_fail();
        }
        let f = self.field_of(run, x)?;
        let n = self.field_normalize(run, &f, x)?;
        let (l, p1) = self.remove_zeros(run, &f, &n.l)?;
        let (e, p2) = self.pretty(&f, &l)?;
        let (a, b) = (self.nf_eval(&f, &n.l), self.nf_eval(&f, &l));
        let p = self.fs_trans(&f, [n.y, a, b], n.p, p1);
        let p = self.fs_trans(&f, [n.y, b, e], p, p2);
        let p = self.sign_congr(&f, n.g, n.y, e, p)?;
        let (mid, out) = (self.sign_expr(&f, n.g, n.y)?, self.sign_expr(&f, n.g, e)?);
        let p = self.fs_trans(&f, [x, mid, out], n.sign, p);
        Ok(SRes::new(out, Some(p)))
    }

    /// `reduceProp`.
    fn field_reduce_prop(&mut self, run: &Run, t: Expr) -> R<SRes> {
        let t = self.m.instantiate_mvars(t);
        let t = self.m.whnf_r(t)?;
        let (head, args) = self.head_name_args(t);
        let (a, b) = match (head.as_str(), &args[..]) {
            ("Eq", &[_, a, b]) | ("LE.le" | "LT.lt", &[_, _, a, b]) => (a, b),
            _ => return self.nn_fail(),
        };
        let f = self.field_of(run, a)?;
        let (us, ty) = ([f.t.u], f.t.ty);
        let mul = self.inst_path(f.t, CG, f.cg, "Mul")?;
        let zero = self.inst_path(f.t, CG, f.cg, "Zero")?;
        let monoid = self.inst_path(f.t, CG, f.cg, "MonoidWithZero")?;
        // The condition on the common factor, and the instances that the lemma takes.
        let (cond, insts) = if head == "Eq" {
            let class = self.mk_const_app("IsLeftCancelMulZero", &us, &[ty, mul, zero]);
            let class = self.nn_synth_ty(class)?;
            (Cond::Nonzero, vec![Some(monoid), class])
        } else {
            let order = self.nn_synth("PartialOrder", f.t)?;
            let pre = self.mk_const_app("PartialOrder.toPreorder", &us, &[ty, order]);
            let mut synth = |me: &mut Self, class: &str| -> R<Expr> {
                let ty = me.mk_const_app(class, &us, &[ty, mul, zero, pre]);
                me.nn_synth_ty(ty)?.map_or_else(|| me.nn_fail(), Ok)
            };
            let strict = synth(self, "PosMulStrictMono")?;
            let reflect_le = if head == "LE.le" { Some(synth(self, "PosMulReflectLE")?) } else { None };
            let reflect = synth(self, "PosMulReflectLT")?;
            let mono = if head == "LE.le" { Some(synth(self, "PosMulMono")?) } else { None };
            let one = {
                let one = self.inst_path(f.t, CG, f.cg, "One")?;
                let le = self.mk_const_app("Preorder.toLE", &us, &[ty, pre]);
                let ty = self.mk_const_app("ZeroLEOneClass", &us, &[ty, zero, one, le]);
                self.nn_synth_ty(ty)?.map_or_else(|| self.nn_fail(), Ok)?
            };
            let insts = match (mono, reflect_le) {
                (Some(mono), Some(le)) => vec![Some(monoid), Some(order), Some(mono), Some(le)],
                _ => vec![Some(monoid), Some(order), Some(strict), Some(reflect)],
            };
            (Cond::Positive([order, strict, reflect, one]), insts)
        };
        let Some(insts) = insts.into_iter().collect::<Option<Vec<_>>>() else { return self.nn_fail() };
        let n1 = self.field_normalize(run, &f, a)?;
        let n2 = self.field_normalize(run, &f, b)?;
        let g = self.nf_gcd(run, &f, &n1.l, &n2.l, cond)?;
        let (e1, p1) = self.cancelled(&f, a, &n1, &g.l, &g.l1, g.p1)?;
        let (e2, p2) = self.cancelled(&f, b, &n2, &g.l, &g.l2, g.p2)?;
        let c = self.nf_eval(&f, &g.l);
        let Some(p0) = g.p0 else { return self.nn_fail() };
        let lemma = match head.as_str() {
            "Eq" => "eq_eq_cancel_eq",
            "LE.le" => "le_eq_cancel_le",
            _ => "lt_eq_cancel_lt",
        };
        let mut all = vec![ty];
        all.extend(insts);
        all.extend([a, b, e1, e2, c, p1, p2, p0]);
        let p = self.mk_const_app(&format!("{NS}{lemma}"), &us, &all);
        let out = self.mk_app_m(&head, &[e1, e2])?;
        Ok(SRes::new(out, Some(p)))
    }

    /// `AtomM.onSubexpressions`.
    fn field_subexpressions(&mut self, run: &Run, parent: Expr, root: bool) -> R<SRes> {
        let Some(cfg) = &run.recurse else { return Ok(SRes::same(parent)) };
        let mut ctx = (*cfg.main).clone();
        ctx.tool = ToolStep::Field(Arc::new(FieldStep { run: run.clone(), parent, root }));
        self.simp_main(&mut ctx, parent)
    }

    /// Its `pre` method.
    pub(super) fn field_step(&mut self, ctx: &SimpCtx, step: &FieldStep, e: Expr) -> R<Step> {
        if !step.root && self.m.st_ref().expr_equal(step.parent, e, false) {
            return Ok(Step::Continue(None));
        }
        let (on, set) = self.caller_zeta(ctx);
        let zeta = self.m.enter_zeta_delta(on, set);
        let r = self.observing(|me| {
            let r = match me.observing(|me| me.field_reduce_prop(&step.run, e))? {
                Some(r) => r,
                None => me.field_reduce_expr(&step.run, e)?,
            };
            let mut clean = (*step.run.recurse.as_ref().expect("a run on subexpressions").clean).clone();
            let next = me.simp_main(&mut clean, r.expr)?;
            let r = me.trans(r, next)?;
            if me.m.is_def_eq(r.expr, e)? { Ok(SRes::same(r.expr)) } else { Ok(r) }
        });
        self.m.exit_zeta_delta(zeta);
        Ok(match r? {
            Some(r) => Step::Done(r),
            None => Step::Continue(None),
        })
    }

    /// `parseDischarger`, and the state of `AtomM`.
    fn field_run(&mut self, disch: &Syntax, args: &Syntax, goals: &Goals) -> R<Run> {
        let null = Syntax::node(self.k.null, vec![]);
        let disch = if disch.nargs() > 0 {
            let mut ctx = SimpCtx::new(Vec::new(), SimpCfg::default());
            ctx.disch = self.discharger(disch);
            Disch::Tactic(Arc::new(ctx))
        } else {
            let simp = self.m.n("simp");
            let mut ctx = self.mk_simp_context(&null, false, args, SimpKind::Simp, simp, goals)?.ctx;
            ctx.cfg.contextual = true;
            Disch::Default(Arc::new(ctx))
        };
        Ok(Run { atoms: self.atoms(Transparency::Reducible)?, disch, recurse: None, fields: Default::default() })
    }

    /// `FieldSimp.proc`, the simprocs of the set `field`: the discharger has the lemmas of the running `simp`, and the
    /// default simprocs.
    pub(super) fn field_proc(&mut self, ctx: &SimpCtx, e: Expr) -> R<Step> {
        let mut inner = ctx.clone();
        inner.lean_simprocs = Default::default();
        inner.lean_simproc_pre = Default::default();
        inner.lean_simproc_post = Default::default();
        inner.simprocs = true;
        self.lean_meta_simprocs(&mut inner, false, &[], &[])?;
        let run = Run { atoms: self.atoms(Transparency::Reducible)?, disch: Disch::Default(Arc::new(inner)), recurse: None, fields: Default::default() };
        let r = self.observing(|me| {
            let r = me.field_reduce_prop(&run, e)?;
            let mut undo = SimpCtx::new(Vec::new(), SimpCfg::default());
            undo.only_base = true;
            undo.simprocs = false;
            let lemmas: Vec<_> = ["one_div", "mul_inv"].iter().map(|n| (me.m.n(n), false, true, 1000)).collect();
            me.add_local_thms(&mut undo, &lemmas)?;
            let next = me.simp_main(&mut undo, r.expr)?;
            me.trans(r, next)
        })?;
        Ok(r.map_or(Step::Continue(None), Step::Visit))
    }

    /// `field_simp disch? args? loc?`.
    pub(super) fn tac_field_simp(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let args = stx.arg(2);
        let args = if args.nargs() > 0 { args.arg(0) } else { args };
        let mut run = self.field_run(&stx.arg(1), &args, goals)?;
        let builtins: Vec<_> = ["eq_self", "iff_self"].iter().map(|n| (self.m.n(n), false, true, 1000)).collect();
        let mut main = SimpCtx::new(Vec::new(), SimpCfg { single_pass: true, contextual: true, ..SimpCfg::default() });
        main.only_base = true;
        main.simprocs = false;
        main.lean_dpre = LeanMethod::NoOp;
        main.lean_dpost = LeanMethod::DoneSame;
        main.lean_disch_none = true;
        main.lean_well_behaved_discharge = false;
        self.add_local_thms(&mut main, &builtins)?;
        let mut clean = SimpCtx::new(Vec::new(), SimpCfg::default());
        clean.only_base = true;
        clean.simprocs = false;
        self.add_local_thms(&mut clean, &builtins)?;
        run.recurse = Some(Recurse { main: Arc::new(main), clean: Arc::new(clean) });
        let how = How { what: "field_simp", error_if_unchanged: true, close_from_hyp: true, nondep_props: false };
        self.transform_at_location(&how, &stx.arg(3), goals, &mut |me, _, e| {
            let zeta = me.m.enter_zeta_delta(false, Default::default());
            let r = me.field_subexpressions(&run, e, true);
            me.m.exit_zeta_delta(zeta);
            r
        })
    }

    /// `field disch? args?`.
    pub(super) fn tac_field(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        // `(ppSpace discharger)?`: the space is a child of its own.
        let null = Syntax::node(self.k.null, vec![]);
        let part = |s: Syntax| s.args().iter().rfind(|s| s.nargs() > 0).cloned();
        let (disch, args) = (part(stx.arg(1)), part(stx.arg(2)));
        let as_opt = |s: &Option<Syntax>| s.clone().map_or(null.clone(), |s| Syntax::node(self.k.null, vec![s]));
        let opts = (as_opt(&disch), as_opt(&args));
        let run = self.field_run(&opts.0, args.as_ref().unwrap_or(&null), goals)?;
        let how = How { what: "field", error_if_unchanged: false, close_from_hyp: false, nondep_props: false };
        let mut ring = false;
        let tried = self.backtracking(goals, |me, goals| {
            let next = me.transform_target(&how, g, &mut |me, _, e| me.field_reduce_prop(&run, e))?;
            goals.splice(0..1, next);
            ring = true;
            me.tac_ring1(false, goals)
        })?;
        let Err(failure) = tried else { return Ok(()) };
        // Only where `ring1` failed does `field_simp` have its turn, and what it leaves stays.
        if ring {
            let kind = self.m.n("Mathlib.Tactic.FieldSimp.fieldSimp");
            let simp = Syntax::node(kind, vec![Syntax::atom("field_simp"), opts.0, opts.1, null]);
            if self.backtracking(goals, |me, goals| me.tac_field_simp(&simp, goals))?.is_ok() {
                return Ok(());
            }
        }
        Err(failure.raise())
    }
}
