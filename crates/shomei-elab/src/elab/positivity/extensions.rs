//! The extensions of `positivity`: those of `Mathlib/Tactic/Positivity/{Basic,Finset}.lean` and those that Mathlib's
//! theories bring for their own functions.

use super::{Kind, Place, Run, Sign};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::norm_num::{NRes, Rat};
use crate::expr::{BI, E, Expr};
use crate::meta::{R, err};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::One;
use std::cmp::Ordering;

use Kind::{Nonneg, Nonzero, Pos};

/// A lemma for each pair of signs that says something: `p`ositive, not `n`egative, not `z`ero.
type Pairs = &'static [(&'static str, Kind, &'static str)];

const ITE: Pairs = &[
    ("pp", Pos, "P.ite_pos"),
    ("pn", Nonneg, "P.ite_nonneg_of_pos_of_nonneg"),
    ("np", Nonneg, "P.ite_nonneg_of_nonneg_of_pos"),
    ("nn", Nonneg, "P.ite_nonneg"),
    ("pz", Nonzero, "P.ite_ne_zero_of_pos_of_ne_zero"),
    ("zp", Nonzero, "P.ite_ne_zero_of_ne_zero_of_pos"),
    ("zz", Nonzero, "P.ite_ne_zero"),
];
const MIN: Pairs = &[
    ("pp", Pos, "lt_min"),
    ("pn", Nonneg, "P.le_min_of_lt_of_le"),
    ("np", Nonneg, "P.le_min_of_le_of_lt"),
    ("nn", Nonneg, "le_min"),
    ("pz", Nonzero, "P.min_ne_of_lt_of_ne"),
    ("zp", Nonzero, "P.min_ne_of_ne_of_lt"),
    ("zz", Nonzero, "P.min_ne"),
];
const ADD: Pairs = &[
    ("pp", Pos, "add_pos'"),
    ("pn", Pos, "add_pos_of_pos_of_nonneg"),
    ("np", Pos, "Right.add_pos_of_nonneg_of_pos"),
    ("nn", Nonneg, "add_nonneg"),
];
const DIV: Pairs = &[
    ("pp", Pos, "div_pos"),
    ("pn", Nonneg, "P.div_nonneg_of_pos_of_nonneg"),
    ("np", Nonneg, "P.div_nonneg_of_nonneg_of_pos"),
    ("nn", Nonneg, "div_nonneg"),
    ("pz", Nonzero, "P.div_ne_zero_of_pos_of_ne_zero"),
    ("zp", Nonzero, "P.div_ne_zero_of_ne_zero_of_pos"),
    ("zz", Nonzero, "div_ne_zero"),
];
const INT_DIV: Pairs = &[
    ("pp", Nonneg, "P.int_div_nonneg_of_pos_of_pos"),
    ("pn", Nonneg, "P.int_div_nonneg_of_pos_of_nonneg"),
    ("np", Nonneg, "P.int_div_nonneg_of_nonneg_of_pos"),
    ("nn", Nonneg, "Int.ediv_nonneg"),
];
const SMUL: Pairs = &[
    ("pn", Nonneg, "P.smul_nonneg_of_pos_of_nonneg"),
    ("np", Nonneg, "P.smul_nonneg_of_nonneg_of_pos"),
    ("nn", Nonneg, "smul_nonneg"),
    ("pz", Nonzero, "P.smul_ne_zero_of_pos_of_ne_zero"),
    ("zp", Nonzero, "P.smul_ne_zero_of_ne_zero_of_pos"),
    ("zz", Nonzero, "smul_ne_zero"),
];

impl Sign {
    fn letter(self) -> char {
        match self {
            Sign::Pos(_) => 'p',
            Sign::Nonneg(_) => 'n',
            Sign::Nonzero(_) => 'z',
            Sign::None => '-',
        }
    }
    fn proof(self) -> Option<Expr> {
        match self {
            Sign::Pos(p) | Sign::Nonneg(p) | Sign::Nonzero(p) => Some(p),
            Sign::None => None,
        }
    }
}

impl<C: Core> Elab<C> {
    /// `sign_by` with `P.` for Mathlib's namespace of `positivity`.  Of `ne' lemma` and `le lemma` the lemma is for a
    /// term that is not zero, or not negative, and the proof says that it is positive; `mt lemma` is an equivalence
    /// of two equations to zero, for the proof that the one on the right does not hold.
    fn by(&mut self, pt: &Place, e: Expr, kind: Kind, name: &str, proofs: &[Expr]) -> R<Sign> {
        if let (Some(iff), &[p]) = (name.strip_prefix("mt "), proofs) {
            let iff = self.m.n(iff);
            let ty = self.m.infer(p)?;
            let Some((_, x, _)) = self.ne_sides(ty) else { return self.nn_fail() };
            let iff = self.mk_app_opt_m(iff, &[Some(x)])?;
            let not = self.mk_app_m("not_congr", &[iff])?;
            return Ok(kind.sign(self.mk_app_m("Iff.mpr", &[not, p])?));
        }
        for (prefix, weaken) in [("ne' ", "LT.lt.ne'"), ("le ", "le_of_lt")] {
            if let (Some(name), &[p]) = (name.strip_prefix(prefix), proofs) {
                let p = self.mk_app_m(weaken, &[p])?;
                return self.by(pt, e, kind, name, &[p]);
            }
        }
        match name.strip_prefix("P.") {
            Some(n) => self.sign_by(pt, e, kind, &format!("{}{n}", super::NS), proofs),
            None => self.sign_by(pt, e, kind, name, proofs),
        }
    }

    fn by_pair(&mut self, pt: &Place, e: Expr, a: Sign, b: Sign, pairs: Pairs) -> R<Sign> {
        let key: String = [a.letter(), b.letter()].iter().collect();
        let (Some(p), Some(q)) = (a.proof(), b.proof()) else { return Ok(Sign::None) };
        match pairs.iter().find(|(k, ..)| *k == key) {
            Some((_, kind, name)) => self.by(pt, e, *kind, name, &[p, q]),
            None => Ok(Sign::None),
        }
    }

    /// The arguments of `e`, `whnfR`ed, an application of `name` to `n` arguments.
    fn args_of(&mut self, e: Expr, name: &str, n: usize) -> R<Vec<Expr>> {
        let mut e = e;
        if self.head_name_args(e).0 != name {
            e = self.m.whnf_r(e)?;
        }
        let (head, a) = self.head_name_args(e);
        if head == name && a.len() == n { Ok(a) } else { err("not the function of the extension") }
    }

    /// The operands of a homogeneous binary operation, by its `H` form or the plain one.
    fn operands(&mut self, pt: &Place, e: Expr, heterogeneous: &str, plain: &str) -> R<(Expr, Expr)> {
        let (head, a) = self.head_name_args(e);
        match &a[..] {
            &[s, t, u, _, a, b] if head == heterogeneous => {
                for ty in [s, t, u] {
                    if ty != pt.t.ty && !self.m.is_def_eq(ty, pt.t.ty)? {
                        return self.nn_fail();
                    }
                }
                Ok((a, b))
            }
            &[_, _, a, b] if head == plain => Ok((a, b)),
            _ => self.nn_fail(),
        }
    }

    /// The base and the exponent of a power, whose exponent is of the type `ty`.
    fn power(&mut self, pt: &Place, e: Expr, ty: &str) -> R<(Expr, Expr)> {
        let (head, a) = self.head_name_args(e);
        let (base, exponent, x, n) = match &a[..] {
            &[s, t, _, _, x, n] if head == "HPow.hPow" => (s, t, x, n),
            &[s, t, _, x, n] if head == "Pow.pow" => (s, t, x, n),
            _ => return self.nn_fail(),
        };
        let exponent = self.m.whnf_r(exponent)?;
        if self.head_name_args(exponent).0 != ty || (base != pt.t.ty && !self.m.is_def_eq(base, pt.t.ty)?) {
            return self.nn_fail();
        }
        Ok((x, n))
    }

    /// `IsStrictOrderedRing` with the linear order it needs, or `IsOrderedRing`.
    fn ordered(&mut self, pt: &Place, semiring: &str, strict: bool) -> R<()> {
        let inst = self.nn_synth(semiring, pt.t)?;
        let inst = if semiring == "Semiring" { inst } else { self.inst_path(pt.t, if semiring == "Ring" { "Ring" } else if semiring == "Field" { "Field" } else { "Semifield" }, inst, "Semiring")? };
        if strict { self.nn_strict_ordered(pt.t, inst)? } else { self.nn_ordered(pt.t, inst)? };
        Ok(())
    }

    fn passed(&mut self, run: &mut Run, name: &str) -> R<Sign> {
        run.passed = Some(name.to_string());
        Ok(Sign::None)
    }

    /// What is known of `a`, as `sign_of`, or nothing.
    fn sign_maybe(&mut self, run: &mut Run, a: Expr) -> R<Sign> {
        self.sign_or_none(|me| me.sign_of(run, a))
    }

    /// A proof about `f x` for each `x : ty`, by `prove`.
    fn for_each(&mut self, ty: Expr, f: Expr, prove: impl FnOnce(&mut Self, Expr) -> R<Sign>) -> R<Sign> {
        let lctx = self.m.lctx();
        let name = self.m.n("i");
        let x = self.m.push_local(name, ty, None, BI::Default, false);
        let body = self.m.st().beta(f, &[x]);
        let r = prove(self, body).and_then(|r| {
            let Some(p) = r.proof() else { return Ok(r) };
            let p = self.m.instantiate_mvars(p);
            let p = self.m.mk_lambda(&[x], p)?;
            Ok(match r {
                Sign::Pos(_) => Sign::Pos(p),
                Sign::Nonneg(_) => Sign::Nonneg(p),
                _ => Sign::Nonzero(p),
            })
        });
        self.m.set_lctx(lctx);
        r
    }

    /// `eval` of the extension `name`.
    pub(super) fn sign_extension(&mut self, run: &mut Run, name: &str, pt: &Place, e: Expr) -> R<Sign> {
        let short = name.rsplit('.').next().unwrap_or(name);
        let ordered = pt.order.is_some();
        // Functions of one argument, whose sign gives that of the value: the function, its number of arguments, and
        // the lemmas for a positive, a nonnegative and a nonzero argument, or whatever is known of it.
        type Lemma = Option<(Kind, &'static str)>;
        let unary: Option<(&str, usize, [Lemma; 3], Lemma)> = match short {
            "evalNatSqrt" => Some(("Nat.sqrt", 1, [Some((Pos, "Nat.sqrt_pos.mpr")), None, None], None)),
            "evalNatTotient" => Some(("Nat.totient", 1, [Some((Pos, "Nat.totient_pos.mpr")), None, None], None)),
            "evalNatAbs" => Some(("Int.natAbs", 1, [Some((Pos, "P.int_natAbs_pos")), None, Some((Pos, "Int.natAbs_pos.mpr"))], None)),
            "evalNNRatNum" => Some(("NNRat.num", 1, [Some((Pos, "P.NNRat.num_pos_of_pos")), None, Some((Nonzero, "P.NNRat.num_ne_zero_of_ne_zero"))], None)),
            "evalRatNum" => Some(("Rat.num", 1, [Some((Pos, "P.num_pos_of_pos")), Some((Nonneg, "P.num_nonneg_of_nonneg")), Some((Nonzero, "P.num_ne_zero_of_ne_zero"))], None)),
            "evalSqrt" => Some(("Real.sqrt", 1, [Some((Pos, "Real.sqrt_pos_of_pos")), None, None], Some((Nonneg, "Real.sqrt_nonneg")))),
            "evalNNRealSqrt" => Some(("NNReal.sqrt", 1, [Some((Pos, "NNReal.sqrt_pos_of_pos")), None, None], None)),
            "evalGamma" => Some(("Real.Gamma", 1, [Some((Pos, "Real.Gamma_pos_of_pos")), Some((Nonneg, "Real.Gamma_nonneg_of_nonneg")), None], None)),
            "evalNNRealtoReal" => Some(("NNReal.toReal", 1, [Some((Pos, "P.nnreal_coe_pos")), None, None], Some((Nonneg, "NNReal.coe_nonneg")))),
            "evalRealToNNReal" => Some(("Real.toNNReal", 1, [Some((Pos, "Real.toNNReal_pos.mpr")), None, None], None)),
            "evalENNRealOfReal" => Some(("ENNReal.ofReal", 1, [Some((Pos, "ENNReal.ofReal_pos.mpr")), None, None], None)),
            "evalENNRealOfNNReal" => Some(("ENNReal.ofNNReal", 1, [Some((Pos, "ENNReal.coe_pos.mpr")), None, None], None)),
            "evalComplexOfReal" => Some(("Complex.ofReal", 1, [Some((Pos, "P.ofReal_pos")), Some((Nonneg, "P.ofReal_nonneg")), Some((Nonzero, "P.ofReal_ne_zero_of_ne_zero"))], None)),
            "evalRealArctan" => Some(("Real.arctan", 1, [Some((Pos, "Real.arctan_pos.mpr")), Some((Nonneg, "Real.arctan_nonneg.mpr")), Some((Nonzero, "mt Real.arctan_eq_zero_iff"))], None)),
            "evalRealSinArctan" => {
                let x = self.args_of(e, "Real.sin", 1)?[0];
                let x = self.args_of(x, "Real.arctan", 1)?[0];
                return match self.sign_maybe(run, x)? {
                    _ if !ordered => Ok(Sign::None),
                    Sign::Pos(p) => self.by(pt, e, Pos, "Real.sin_arctan_pos.mpr", &[p]),
                    Sign::Nonneg(p) => self.by(pt, e, Nonneg, "Real.sin_arctan_nonneg.mpr", &[p]),
                    Sign::Nonzero(p) => self.by(pt, e, Nonzero, "mt Real.sin_arctan_eq_zero", &[p]),
                    Sign::None => Ok(Sign::None),
                };
            }
            "evalSinh" => Some(("Real.sinh", 1, [Some((Pos, "P.sinh_pos_of_pos")), Some((Nonneg, "P.sinh_nonneg_of_nonneg")), Some((Nonzero, "P.sinh_ne_zero_of_ne_zero"))], None)),
            "evalDyckWordFirstReturn" => Some(("DyckWord.firstReturn", 1, [Some((Pos, "ne' DyckWord.firstReturn_pos")), None, Some((Pos, "DyckWord.firstReturn_pos"))], None)),
            "evalMersenne" => Some(("mersenne", 1, [Some((Pos, "P.mersenne_pos_of_pos")), None, None], Some((Nonneg, "Nat.zero_le")))),
            "evalArithmeticFunctionSigma" | "evalArithmeticFunctionZeta" if ordered => {
                let a = self.args_of(e, "DFunLike.coe", 6)?;
                let lemma = if short == "evalArithmeticFunctionSigma" { "ArithmeticFunction.sigma_pos_iff.mpr" } else { "ArithmeticFunction.zeta_pos.mpr" };
                return match self.sign_core(run, pt, a[5])? {
                    Sign::Pos(p) => self.by(pt, e, Pos, lemma, &[p]),
                    _ => self.by(pt, e, Nonneg, "Nat.zero_le", &[]),
                };
            }
            "evalRealNNAbs" => Some(("DFunLike.coe", 6, [Some((Pos, "ne' P.nnabs_pos_of_pos")), None, Some((Pos, "P.nnabs_pos_of_pos"))], None)),
            "evalRealToEReal" => Some(("Real.toEReal", 1, [Some((Pos, "EReal.coe_pos.mpr")), Some((Nonneg, "EReal.coe_nonneg.mpr")), Some((Nonzero, "EReal.coe_ne_zero.mpr"))], None)),
            "evalENNRealToEReal" => Some(("ENNReal.toEReal", 1, [Some((Pos, "EReal.coe_ennreal_pos.mpr")), None, Some((Pos, "EReal.coe_ennreal_pos_iff_ne_zero.mpr"))], Some((Nonneg, "EReal.coe_ennreal_nonneg")))),
            "evalERealToReal" => Some(("EReal.toReal", 1, [Some((Nonneg, "le EReal.toReal_nonneg")), Some((Nonneg, "EReal.toReal_nonneg")), None], None)),
            "evalERealToENNReal" => Some(("EReal.toENNReal", 1, [Some((Pos, "EReal.toENNReal_pos_iff.mpr")), None, None], Some((Nonneg, "zero_le")))),
            "evalERealInv" => Some(("Inv.inv", 3, [Some((Nonneg, "le EReal.inv_nonneg_of_nonneg")), Some((Nonneg, "EReal.inv_nonneg_of_nonneg")), None], None)),
            "evalIntFloor" => Some(("Int.floor", 5, [Some((Nonneg, "P.int_floor_nonneg_of_pos")), Some((Nonneg, "P.int_floor_nonneg")), None], None)),
            "evalIntCeil" => Some(("Int.ceil", 5, [Some((Pos, "P.int_ceil_pos")), Some((Nonneg, "Int.ceil_nonneg")), None], None)),
            "evalNatCeil" => Some(("Nat.ceil", 5, [Some((Pos, "P.nat_ceil_pos")), None, None], None)),
            _ => None,
        };
        if let Some((function, n, lemmas, any)) = unary {
            if !ordered {
                return Ok(Sign::None);
            }
            let a = *self.args_of(e, function, n)?.last().expect("an argument");
            let r = self.sign_maybe(run, a)?;
            let lemma = match r {
                Sign::Pos(_) => lemmas[0],
                Sign::Nonneg(_) => lemmas[1],
                Sign::Nonzero(_) => lemmas[2],
                Sign::None => None,
            };
            return match (lemma, r.proof(), any) {
                (Some((kind, lemma)), Some(p), _) => self.by(pt, e, kind, lemma, &[p]),
                (_, _, Some((kind, lemma))) => self.by(pt, e, kind, lemma, &[]),
                _ => Ok(Sign::None),
            };
        }
        // Functions whose values have a sign whatever the arguments are.
        let always: Option<(&str, usize, Kind, &str)> = match short {
            "evalNatSucc" => Some(("Nat.succ", 1, Pos, "Nat.succ_pos")),
            "evalPNatVal" => Some(("PNat.val", 1, Pos, "PNat.pos")),
            "evalFactorial" => Some(("Nat.factorial", 1, Pos, "Nat.factorial_pos")),
            "evalAscFactorial" => Some(("Nat.ascFactorial", 2, Pos, "Nat.ascFactorial_pos")),
            "evalNNRatDen" => Some(("NNRat.den", 1, Pos, "NNRat.den_pos")),
            "evalRatDen" => Some(("Rat.den", 1, Pos, "Rat.den_pos")),
            "evalNegPart" => Some(("NegPart.negPart", 3, Nonneg, "negPart_nonneg")),
            "evalExp" => Some(("Real.exp", 1, Pos, "Real.exp_pos")),
            "evalCosh" => Some(("Real.cosh", 1, Pos, "Real.cosh_pos")),
            "evalRealPi" => Some(("Real.pi", 0, Pos, "Real.pi_pos")),
            "evalENNRealtoReal" => Some(("ENNReal.toReal", 1, Nonneg, "ENNReal.toReal_nonneg")),
            "evalVonMangoldt" => Some(("DFunLike.coe", 6, Nonneg, "ArithmeticFunction.vonMangoldt_nonneg")),
            "evalDiam" => Some(("Metric.diam", 3, Nonneg, "Metric.diam_nonneg")),
            "evalDist" => Some(("Dist.dist", 4, Nonneg, "dist_nonneg")),
            "evalIntFract" => Some(("Int.fract", 5, Nonneg, "Int.fract_nonneg")),
            "evalLogNatCast" => Some(("Real.log", 1, Nonneg, "Real.log_natCast_nonneg")),
            "evalLogIntCast" => Some(("Real.log", 1, Nonneg, "Real.log_intCast_nonneg")),
            "evalTheta" => Some(("Chebyshev.theta", 1, Nonneg, "Chebyshev.theta_nonneg")),
            "evalPsi" => Some(("Chebyshev.psi", 1, Nonneg, "Chebyshev.psi_nonneg")),
            "evalDoubleFactorial" => Some(("Nat.doubleFactorial", 1, Pos, "Nat.doubleFactorial_pos")),
            "evalMultinomial" => Some(("Multiset.multinomial", 1, Pos, "Multiset.multinomial_pos")),
            "evalUpperHalfPlaneIm" => Some(("UpperHalfPlane.im", 1, Pos, "UpperHalfPlane.im_pos")),
            "evalUpperHalfPlaneCoe" => Some(("UpperHalfPlane.coe", 1, Nonzero, "UpperHalfPlane.ne_zero")),
            "evalInitialBound" => Some(("SzemerediRegularity.initialBound", 2, Pos, "SzemerediRegularity.initialBound_pos")),
            "evalBound" => Some(("SzemerediRegularity.bound", 2, Pos, "SzemerediRegularity.bound_pos")),
            "evalBoundingSieveWeights" => Some(("BoundingSieve.weights", 2, Nonneg, "BoundingSieve.weights_nonneg")),
            "evalRealCosArctan" => Some(("Real.cos", 1, Pos, "Real.cos_arctan_pos")),
            _ => None,
        };
        if let Some((function, n, kind, lemma)) = always {
            if !ordered {
                return Ok(Sign::None);
            }
            self.args_of(e, function, n)?;
            return self.by(pt, e, kind, lemma, &[]);
        }
        match short {
            "evalIte" => {
                let a = self.args_of(e, "ite", 5)?;
                let (ra, rb) = (self.sign_core(run, pt, a[3])?, self.sign_core(run, pt, a[4])?);
                self.by_pair(pt, e, ra, rb, ITE)
            }
            "evalMin" => {
                let a = self.args_of(e, "Min.min", 4)?;
                self.nn_synth("LinearOrder", pt.t)?;
                let (ra, rb) = (self.sign_core(run, pt, a[2])?, self.sign_core(run, pt, a[3])?);
                self.by_pair(pt, e, ra, rb, MIN)
            }
            "evalMax" => {
                let a = self.args_of(e, "Max.max", 4)?;
                self.nn_synth("LinearOrder", pt.t)?;
                let (x, y) = (a[2], a[3]);
                let r = self.sign_or_none(|me| match me.sign_core(run, pt, x)? {
                    Sign::Pos(p) => me.by(pt, e, Pos, "lt_max_of_lt_left", &[p]),
                    Sign::Nonneg(p) => me.by(pt, e, Nonneg, "le_max_of_le_left", &[p]),
                    _ => Ok(Sign::None),
                })?;
                self.sign_or_else(pt, e, r, |me| match me.sign_core(run, pt, y)? {
                    Sign::Pos(p) => me.by(pt, e, Pos, "lt_max_of_lt_right", &[p]),
                    Sign::Nonneg(p) => me.by(pt, e, Nonneg, "le_max_of_le_right", &[p]),
                    Sign::Nonzero(q) => match me.sign_core(run, pt, x)? {
                        Sign::Nonzero(p) => me.by(pt, e, Nonzero, "P.max_ne", &[p, q]),
                        _ => Ok(Sign::None),
                    },
                    Sign::None => Ok(Sign::None),
                })
            }
            "evalAdd" if ordered => {
                let (a, b) = self.operands(pt, e, "HAdd.hAdd", "Add.add")?;
                let (ra, rb) = (self.sign_core(run, pt, a)?, self.sign_core(run, pt, b)?);
                self.by_pair(pt, e, ra, rb, ADD)
            }
            "evalSub" => self.sign_sub(pt, e),
            "evalMul" => {
                let (a, b) = self.operands(pt, e, "HMul.hMul", "Mul.mul")?;
                let (ra, rb) = (self.sign_core(run, pt, a)?, self.sign_core(run, pt, b)?);
                let mut r = Sign::None;
                if ordered {
                    if let (Sign::Pos(p), Sign::Pos(q)) = (ra, rb) {
                        r = self.sign_or_else(pt, e, r, |me| me.by(pt, e, Pos, "mul_pos", &[p, q]))?;
                    }
                    r = self.sign_or_else(pt, e, r, |me| {
                        let (p, q) = (me.sign_to(pt, a, ra, Nonneg)?, me.sign_to(pt, b, rb, Nonneg)?);
                        me.by(pt, e, Nonneg, "mul_nonneg", &[p, q])
                    })?;
                }
                self.sign_or_else(pt, e, r, |me| {
                    let (p, q) = (me.sign_to(pt, a, ra, Nonzero)?, me.sign_to(pt, b, rb, Nonzero)?);
                    me.by(pt, e, Nonzero, "mul_ne_zero", &[p, q])
                })
            }
            "evalIntDiv" if ordered => {
                let (a, b) = self.operands(pt, e, "HDiv.hDiv", "Div.div")?;
                let (ra, rb) = (self.sign_core(run, pt, a)?, self.sign_core(run, pt, b)?);
                if let (Sign::Pos(p), Sign::Pos(_)) = (ra, rb)
                    && self.m.is_def_eq(a, b)?
                {
                    return self.by(pt, e, Pos, "P.int_div_self_pos", &[p]);
                }
                self.by_pair(pt, e, ra, rb, INT_DIV)
            }
            "evalDiv" => {
                let (a, b) = self.operands(pt, e, "HDiv.hDiv", "Div.div")?;
                self.nn_synth("Semifield", pt.t)?;
                if ordered {
                    self.sign_class("PosMulReflectLT", pt, 3)?;
                }
                let (ra, rb) = (self.sign_core(run, pt, a)?, self.sign_core(run, pt, b)?);
                self.by_pair(pt, e, ra, rb, DIV)
            }
            "evalInv" => {
                let a = self.args_of(e, "Inv.inv", 3)?[2];
                self.nn_synth("Semifield", pt.t)?;
                if ordered {
                    self.sign_class("PosMulReflectLT", pt, 3)?;
                }
                match self.sign_core(run, pt, a)? {
                    Sign::Pos(p) => self.by(pt, e, Pos, "inv_pos_of_pos", &[p]),
                    Sign::Nonneg(p) => self.by(pt, e, Nonneg, "inv_nonneg_of_nonneg", &[p]),
                    Sign::Nonzero(p) => self.by(pt, e, Nonzero, "inv_ne_zero", &[p]),
                    Sign::None => Ok(Sign::None),
                }
            }
            "evalPowZeroNat" => {
                self.power(pt, e, "Nat")?;
                if ordered { self.by(pt, e, Pos, "P.pow_zero_pos", &[]) } else { self.by(pt, e, Nonzero, "P.pow_zero_ne_zero", &[]) }
            }
            "evalPow" => self.sign_pow(run, pt, e),
            "evalPowZeroInt" if ordered => {
                self.power(pt, e, "Int")?;
                self.ordered(pt, "Semifield", true)?;
                self.by(pt, e, Pos, "P.zpow_zero_pos", &[])
            }
            "evalZPow" => self.sign_zpow(run, pt, e),
            "evalAbs" if ordered => {
                let a = *self.args_of(e, "abs", 4)?.last().expect("an argument");
                let r = self.sign_or_none(|me| match me.sign_core(run, pt, a)? {
                    Sign::Pos(p) => me.by(pt, e, Pos, "abs_pos_of_pos", &[p]),
                    Sign::Nonzero(p) => me.by(pt, e, Pos, "P.abs_pos_of_ne_zero", &[p]),
                    _ => Ok(Sign::None),
                })?;
                match r {
                    Sign::Pos(_) => Ok(r),
                    _ => self.by(pt, e, Nonneg, "abs_nonneg", &[]),
                }
            }
            "evalNatCast" => {
                let a = self.args_of(e, "Nat.cast", 3)?[2];
                if !ordered {
                    return match self.sign_maybe(run, a)? {
                        r @ (Sign::Nonzero(_) | Sign::Pos(_)) => {
                            let place = self.sign_place(run, a)?;
                            let p = self.sign_to(&place, a, r, Nonzero)?;
                            self.by(pt, e, Nonzero, "Nat.cast_ne_zero.mpr", &[p])
                        }
                        _ => Ok(Sign::None),
                    };
                }
                if let Sign::Pos(p) = self.sign_of(run, a)?
                    && let Some(r) = self.observing(|me| me.by(pt, e, Pos, "Nat.cast_pos'.mpr", &[p]))?
                {
                    return Ok(r);
                }
                self.by(pt, e, Nonneg, "Nat.cast_nonneg'", &[])
            }
            "evalIntCast" => {
                let a = self.args_of(e, "Int.cast", 3)?[2];
                match self.sign_of(run, a)? {
                    Sign::Pos(p) if ordered => {
                        self.ordered(pt, "Ring", false)?;
                        self.by(pt, e, Pos, "Int.cast_pos.mpr", &[p])
                    }
                    Sign::Nonneg(p) if ordered => {
                        self.ordered(pt, "Ring", false)?;
                        self.sign_class("Nontrivial", pt, 0)?;
                        self.by(pt, e, Nonneg, "Int.cast_nonneg", &[p])
                    }
                    Sign::Nonzero(p) => self.by(pt, e, Nonzero, "Int.cast_ne_zero.mpr", &[p]),
                    _ => Ok(Sign::None),
                }
            }
            "evalRatCast" => {
                let a = self.args_of(e, "Rat.cast", 3)?[2];
                let r = self.sign_of(run, a)?;
                match r {
                    Sign::Pos(p) if ordered => self.by(pt, e, Pos, "Rat.cast_pos.mpr", &[p]),
                    Sign::Nonneg(p) if ordered => self.by(pt, e, Nonneg, "Rat.cast_nonneg.mpr", &[p]),
                    Sign::Pos(_) | Sign::Nonzero(_) => {
                        let place = self.sign_place(run, a)?;
                        let p = self.sign_to(&place, a, r, Nonzero)?;
                        self.by(pt, e, Nonzero, "Rat.cast_ne_zero.mpr", &[p])
                    }
                    _ => Ok(Sign::None),
                }
            }
            "evalNNRatCast" if ordered => {
                let a = self.args_of(e, "NNRat.cast", 3)?[2];
                match self.sign_of(run, a)? {
                    Sign::Pos(p) => self.by(pt, e, Pos, "NNRat.cast_pos.mpr", &[p]),
                    _ => self.by(pt, e, Nonneg, "NNRat.cast_nonneg", &[]),
                }
            }
            "evalNatGCD" | "evalNatLCM" | "evalIntGCD" | "evalIntLCM" if ordered => {
                let (function, both, int) = match short {
                    "evalNatGCD" => ("Nat.gcd", false, false),
                    "evalNatLCM" => ("Nat.lcm", true, false),
                    "evalIntGCD" => ("Int.gcd", false, true),
                    _ => ("Int.lcm", true, true),
                };
                let a = self.args_of(e, function, 2)?;
                let kind = if int { Nonzero } else { Pos };
                let mut found = [None, None];
                for (i, &x) in a.iter().enumerate() {
                    let r = self.sign_maybe(run, x)?;
                    let place = self.sign_place(run, x)?;
                    found[i] = self.observing(|me| me.sign_to(&place, x, r, kind))?;
                    if let (Some(p), false) = (found[i], both) {
                        let lemma = match (int, i) {
                            (false, 0) => "Nat.gcd_pos_of_pos_left",
                            (false, _) => "Nat.gcd_pos_of_pos_right",
                            (true, 0) => "Int.gcd_pos_of_ne_zero_left",
                            (true, _) => "Int.gcd_pos_of_ne_zero_right",
                        };
                        return self.by(pt, e, Pos, lemma, &[p]);
                    }
                }
                match found {
                    [Some(p), Some(q)] if both => self.by(pt, e, Pos, if int { "Int.lcm_pos" } else { "Nat.lcm_pos" }, &[p, q]),
                    _ => Ok(Sign::None),
                }
            }
            "evalPosPart" if ordered => {
                let a = *self.args_of(e, "PosPart.posPart", 3)?.last().expect("an argument");
                match self.sign_or_none(|me| me.sign_core(run, pt, a))? {
                    Sign::Pos(p) => self.by(pt, e, Pos, "posPart_pos", &[p]),
                    _ => self.by(pt, e, Nonneg, "posPart_nonneg", &[]),
                }
            }
            "evalMap" if ordered => {
                let e2 = self.m.whnf_r(e)?;
                let (f, a) = match self.head_name_args(e2) {
                    (head, a) if head == "DFunLike.coe" && a.len() == 6 => (a[4], a[5]),
                    _ => return self.nn_fail(),
                };
                let n = self.m.n("apply_nonneg");
                let n = if self.m.find(n).is_some() { n } else { self.m.n("NonnegHomClass.apply_nonneg") };
                let ty = pt.t.ty;
                let old = self.m.transparency();
                self.m.set_transparency(crate::meta::Transparency::Default);
                let p = self.mk_app_opt_m(n, &[None, None, Some(ty), None, None, None, None, Some(f), Some(a)]);
                self.m.set_transparency(old);
                Ok(Sign::Nonneg(p?))
            }
            "evalAbv" if ordered => {
                let e2 = self.m.whnf_r(e)?;
                let E::App(f, _) = self.m.st_ref().get(e2) else { return self.nn_fail() };
                let head = self.m.st_ref().app_fn(f);
                if !matches!(self.m.st_ref().get(head), E::FVar(_)) {
                    return self.nn_fail();
                }
                self.by(pt, e, Nonneg, "IsAbsoluteValue.abv_nonneg", &[])
            }
            "evalSMul" if ordered => {
                let a = self.args_of(e, "HSMul.hSMul", 6)?;
                let (ra, rb) = (self.sign_of(run, a[4])?, self.sign_core(run, pt, a[5])?);
                if let (Sign::Pos(p), Sign::Pos(q)) = (ra, rb) {
                    if let Some(r) = self.observing(|me| me.by(pt, e, Pos, "smul_pos", &[p, q]))? {
                        return Ok(r);
                    }
                    return self.by(pt, e, Nonneg, "P.smul_nonneg_of_pos_of_pos", &[p, q]);
                }
                self.by_pair(pt, e, ra, rb, SMUL)
            }
            "evalAddNorm" | "evalMulNorm" if ordered => {
                let a = self.args_of(e, "Norm.norm", 3)?;
                let add = short == "evalAddNorm";
                let t = self.infer_ty(a[2])?;
                self.nn_synth(if add { "SeminormedAddGroup" } else { "SeminormedGroup" }, t)?;
                let goal = self.mk_const_app(if add { "NormedAddGroup" } else { "NormedGroup" }, &[t.u], &[t.ty]);
                if self.nn_synth_ty(goal)?.is_some() {
                    // `findLocalDeclWithTypeQ?`: a hypothesis `a ≠ 0` or `a ≠ 1`.
                    let class = if add { "Zero" } else { "One" };
                    let unit = self.nn_synth(class, t)?;
                    let lit = self.m.st().nat_lit(u64::from(!add));
                    let wrap = if add { "Zero.toOfNat0" } else { "One.toOfNat1" };
                    let inst = self.mk_const_app(wrap, &[t.u], &[t.ty, unit]);
                    let unit = self.mk_const_app("OfNat.ofNat", &[t.u], &[t.ty, lit, inst]);
                    let u = self.m.st().lv.succ(t.u);
                    let want = self.mk_const_app("Ne", &[u], &[t.ty, a[2], unit]);
                    for x in self.local_hyps() {
                        let ty = self.m.fdecl(x).ty;
                        let ty = self.m.instantiate_mvars(ty);
                        if self.ne_sides(ty).is_some() && self.m.is_def_eq(ty, want)? {
                            let x = self.m.st().fvar(x);
                            return self.by(pt, e, Pos, if add { "norm_pos_iff.mpr" } else { "norm_pos_iff'.mpr" }, &[x]);
                        }
                    }
                }
                self.by(pt, e, Nonneg, if add { "norm_nonneg" } else { "norm_nonneg'" }, &[])
            }
            "evalLogNatLit" if ordered => {
                let a = self.args_of(e, "Real.log", 1)?[0];
                let t = pt.t;
                let r = self.nn_derive(t, a)?;
                let yes = self.refl_bool(true);
                let one = BigInt::one();
                let minus = Rat::int(-BigInt::one());
                match r {
                    NRes::Nat { lit, p, .. } if BigInt::from(self.lit_of(lit)) > one => self.by(pt, e, Pos, "P.log_pos_of_isNat", &[p, yes]),
                    NRes::Nat { p, .. } => self.by(pt, e, Nonneg, "P.log_nonneg_of_isNat", &[p]),
                    NRes::NegNat { lit, p, .. } if BigInt::from(self.lit_of(lit)) > one => self.by(pt, e, Pos, "P.log_pos_of_isNegNat", &[p, yes]),
                    NRes::NegNat { p, .. } => self.by(pt, e, Nonneg, "P.log_nonneg_of_isNegNat", &[p]),
                    NRes::NNRat { ref q, p, .. } => match q.cmp(&Rat::int(one)) {
                        Ordering::Less => self.by(pt, e, Nonzero, "P.log_nz_of_isNNRat", &[p, yes, yes]),
                        _ => self.by(pt, e, Pos, "P.log_pos_of_isNNRat", &[p, yes]),
                    },
                    NRes::NegNNRat { ref q, p, .. } => match q.cmp(&minus) {
                        Ordering::Greater => self.by(pt, e, Nonzero, "P.log_nz_of_isRat_neg", &[p, yes, yes]),
                        _ => self.by(pt, e, Pos, "P.log_pos_of_isRat_neg", &[p, yes]),
                    },
                    NRes::Bool(..) => self.nn_fail(),
                }
            }
            "evalRpowZero" if ordered => self.by(pt, e, Pos, "Real.rpow_zero_pos", &[]),
            "evalRpow" if ordered => {
                let (a, _) = self.power(pt, e, "Real")?;
                match self.sign_core(run, pt, a)? {
                    Sign::Pos(p) => self.by(pt, e, Pos, "Real.rpow_pos_of_pos", &[p]),
                    Sign::Nonneg(p) => self.by(pt, e, Nonneg, "Real.rpow_nonneg", &[p]),
                    _ => Ok(Sign::None),
                }
            }
            "evalNNRealRpow" if ordered => {
                let (a, _) = self.power(pt, e, "Real")?;
                if let Some(r) = self.observing(|me| me.by(pt, e, Pos, "NNReal.rpow_zero_pos", &[]))? {
                    return Ok(r);
                }
                match self.sign_core(run, pt, a)? {
                    Sign::Pos(p) => self.by(pt, e, Pos, "NNReal.rpow_pos", &[p]),
                    _ => self.by(pt, e, Nonneg, "zero_le", &[]),
                }
            }
            "evalMeasureReal" if ordered => self.by(pt, e, Nonneg, "MeasureTheory.measureReal_nonneg", &[]),
            "evalIntegral" if ordered => {
                let a = self.args_of(e, "MeasureTheory.integral", 7)?;
                let (ty, f) = (a[0], a[6]);
                let r = self.for_each(ty, f, |me, body| {
                    let r = me.sign_core(run, pt, body)?;
                    Ok(Sign::Nonneg(me.sign_to(pt, body, r, Nonneg)?))
                })?;
                let Some(p) = r.proof() else { return self.nn_fail() };
                self.by(pt, e, Nonneg, "MeasureTheory.integral_nonneg", &[p])
            }
            "evalTsum" if ordered => {
                let a = self.args_of(e, "tsum", 6)?;
                let (ty, f) = (a[1], a[4]);
                let r = self.for_each(ty, f, |me, body| {
                    let r = me.sign_core(run, pt, body)?;
                    Ok(Sign::Nonneg(me.sign_to(pt, body, r, Nonneg)?))
                })?;
                let Some(p) = r.proof() else { return self.nn_fail() };
                self.by(pt, e, Nonneg, "tsum_nonneg", &[p])
            }
            "evalFintypeCard" if ordered => {
                self.args_of(e, "Fintype.card", 2)?;
                self.by(pt, e, Pos, "Fintype.card_pos", &[])
            }
            "evalFinsetCard" | "evalFinsetDens" if ordered => {
                let (function, lemma) = if short == "evalFinsetCard" { ("Finset.card", "Finset.Nonempty.card_pos") } else { ("Finset.dens", "Finset.Nonempty.dens_pos") };
                let (head, a) = self.head_name_args(e);
                let (Some(&s), true) = (a.last(), head == function) else { return self.nn_fail() };
                match self.prove_finset_nonempty(s)? {
                    Some(p) => self.by(pt, e, Pos, lemma, &[p]),
                    None => Ok(Sign::None),
                }
            }
            "evalRadical" => {
                self.args_of(e, "UniqueFactorizationMonoid.radical", 5)?;
                self.by(pt, e, Nonzero, "UniqueFactorizationMonoid.radical_ne_zero", &[])
            }
            "evalNonemptyIntervalLength" | "evalIntervalLength" if ordered => {
                let (function, lemma) = if short == "evalIntervalLength" {
                    ("Interval.length", "Interval.length_nonneg")
                } else {
                    ("NonemptyInterval.length", "NonemptyInterval.length_nonneg")
                };
                self.args_of(e, function, 4)?;
                self.by(pt, e, Nonneg, lemma, &[])
            }
            "evalERealDiv" if ordered => {
                let (a, b) = self.operands(pt, e, "HDiv.hDiv", "Div.div")?;
                let mut proofs = Vec::new();
                for x in [a, b] {
                    let r = self.sign_core(run, pt, x)?;
                    match r {
                        Sign::Pos(_) | Sign::Nonneg(_) => proofs.push(self.sign_to(pt, x, r, Nonneg)?),
                        _ => return Ok(Sign::None),
                    }
                }
                self.by(pt, e, Nonneg, "EReal.div_nonneg", &proofs)
            }
            "evalERealAdd" if ordered => {
                let (a, b) = self.operands(pt, e, "HAdd.hAdd", "Add.add")?;
                let ra = self.sign_core(run, pt, a)?;
                if !matches!(ra, Sign::Pos(_) | Sign::Nonneg(_)) {
                    return Ok(Sign::None);
                }
                let rb = self.sign_core(run, pt, b)?;
                match (ra, rb) {
                    (Sign::Pos(p), Sign::Pos(_) | Sign::Nonneg(_)) => {
                        let q = self.sign_to(pt, b, rb, Nonneg)?;
                        self.by(pt, e, Pos, "EReal.add_pos_of_pos_of_nonneg", &[p, q])
                    }
                    (Sign::Nonneg(p), Sign::Pos(q)) => self.by(pt, e, Pos, "Right.add_pos_of_nonneg_of_pos", &[p, q]),
                    (Sign::Nonneg(p), Sign::Nonneg(q)) => self.by(pt, e, Nonneg, "add_nonneg", &[p, q]),
                    _ => Ok(Sign::None),
                }
            }
            "evalERealMul" if ordered => {
                let (a, b) = self.operands(pt, e, "HMul.hMul", "Mul.mul")?;
                let (ra, rb) = (self.sign_core(run, pt, a)?, self.sign_core(run, pt, b)?);
                match (ra, rb) {
                    (Sign::Pos(p), Sign::Pos(q)) => self.by(pt, e, Pos, "EReal.mul_pos", &[p, q]),
                    (Sign::Pos(_) | Sign::Nonneg(_), Sign::Pos(_) | Sign::Nonneg(_)) => {
                        let (p, q) = (self.sign_to(pt, a, ra, Nonneg)?, self.sign_to(pt, b, rb, Nonneg)?);
                        self.by(pt, e, Nonneg, "EReal.mul_nonneg", &[p, q])
                    }
                    (Sign::Pos(_) | Sign::Nonzero(_), Sign::Pos(_) | Sign::Nonzero(_)) => {
                        let (p, q) = (self.sign_to(pt, a, ra, Nonzero)?, self.sign_to(pt, b, rb, Nonzero)?);
                        self.by(pt, e, Nonzero, "mul_ne_zero", &[p, q])
                    }
                    _ => Ok(Sign::None),
                }
            }
            "evalAlgebraMap" if ordered => {
                // `algebraMap α β a`: the ring homomorphism applied.
                let a = self.args_of(e, "DFunLike.coe", 6)?;
                let (head, map) = self.head_name_args(a[4]);
                if head != "Algebra.algebraMap" || map.len() != 5 {
                    return self.nn_fail();
                }
                let at = self.sign_place(run, a[5])?;
                if at.order.is_none() {
                    return Ok(Sign::None);
                }
                match self.sign_core(run, &at, a[5])? {
                    Sign::Pos(p) => {
                        if let Some(r) = self.observing(|me| me.by(pt, e, Pos, "algebraMap_pos", &[p]))? {
                            return Ok(r);
                        }
                        let p = self.sign_to(&at, a[5], Sign::Pos(p), Nonneg)?;
                        self.by(pt, e, Nonneg, "algebraMap_nonneg", &[p])
                    }
                    Sign::Nonneg(p) => self.by(pt, e, Nonneg, "algebraMap_nonneg", &[p]),
                    _ => Ok(Sign::None),
                }
            }
            "evalFinsetExpect" if ordered => {
                let a = self.args_of(e, "Finset.expect", 6)?;
                let (ty, s, f) = (a[0], a[4], a[5]);
                let mut strict = false;
                let r = self.for_each(ty, f, |me, body| {
                    let r = me.sign_core(run, pt, body)?;
                    strict = matches!(r, Sign::Pos(_));
                    if strict { Ok(r) } else { Ok(Sign::Nonneg(me.sign_to(pt, body, r, Nonneg)?)) }
                })?;
                let Some(mut p) = r.proof() else { return self.nn_fail() };
                if strict {
                    if let Some(ne) = self.prove_finset_nonempty(s)? {
                        let all = self.for_members(ty, s, p)?;
                        if let Some(r) = self.observing(|me| me.by(pt, e, Pos, "Finset.expect_pos", &[all, ne]))? {
                            return Ok(r);
                        }
                    }
                    let weak = self.for_each(ty, f, |me, body| {
                        let r = me.sign_core(run, pt, body)?;
                        Ok(Sign::Nonneg(me.sign_to(pt, body, r, Nonneg)?))
                    })?;
                    p = weak.proof().expect("a proof");
                }
                let all = self.for_members(ty, s, p)?;
                self.by(pt, e, Nonneg, "Finset.expect_nonneg", &[all])
            }
            "evalFinsetSum" if ordered => self.sign_sum(run, pt, e),
            "evalFinsetProd" => self.sign_prod(run, pt, e),
            _ => {
                if !ordered && short != "evalFinsetProd" {
                    return Ok(Sign::None);
                }
                self.passed(run, name)
            }
        }
    }

    /// `evalSub`: by the hypotheses.
    fn sign_sub(&mut self, pt: &Place, e: Expr) -> R<Sign> {
        let (a, b) = self.operands(pt, e, "HSub.hSub", "Sub.sub")?;
        let mut r = Sign::None;
        for x in self.local_hyps() {
            if let Sign::Pos(_) = r {
                break;
            }
            r = self.sign_or_else(pt, e, r, |me| {
                let p = me.m.st().fvar(x);
                let t = me.m.fdecl(x).ty;
                let t = me.m.instantiate_mvars(t);
                if let Some((ty, x, y)) = me.ne_sides(t) {
                    if !me.m.is_def_eq(pt.t.ty, ty)? {
                        return Ok(Sign::None);
                    }
                    if me.m.is_def_eq(a, x)? {
                        return if me.m.is_def_eq(b, y)? { me.by(pt, e, Nonzero, "sub_ne_zero_of_ne", &[p]) } else { Ok(Sign::None) };
                    }
                    if me.m.is_def_eq(a, y)? && me.m.is_def_eq(b, x)? {
                        let p = me.mk_app_m("Ne.symm", &[p])?;
                        return me.by(pt, e, Nonzero, "sub_ne_zero_of_ne", &[p]);
                    }
                    return Ok(Sign::None);
                }
                if pt.order.is_none() || !me.m.is_prop(t)? {
                    return Ok(Sign::None);
                }
                let t = me.m.whnf_r(t)?;
                let (head, args) = me.head_name_args(t);
                let (&[ty, _, lo, hi], "LE.le" | "LT.lt") = (&args[..], head.as_str()) else { return Ok(Sign::None) };
                if !me.m.is_def_eq(pt.t.ty, ty)? || !me.m.is_def_eq(a, hi)? || !me.m.is_def_eq(b, lo)? {
                    return Ok(Sign::None);
                }
                if head == "LE.le" { me.by(pt, e, Nonneg, "sub_nonneg_of_le", &[p]) } else { me.by(pt, e, Pos, "sub_pos_of_lt", &[p]) }
            })?;
        }
        Ok(r)
    }

    /// `evalPow`.
    fn sign_pow(&mut self, run: &mut Run, pt: &Place, e: Expr) -> R<Sign> {
        let (a, b) = self.power(pt, e, "Nat")?;
        if pt.order.is_none() {
            return match self.sign_core(run, pt, a)? {
                Sign::Nonzero(p) => self.by(pt, e, Nonzero, "pow_ne_zero", &[p]),
                _ => Ok(Sign::None),
            };
        }
        let r = self.sign_or_none(|me| {
            me.ordered(pt, "Ring", true)?;
            let n = match me.head_name_args(b) {
                (head, args) if head == "OfNat.ofNat" && args.len() == 3 => me.raw_nat_lit(args[1]),
                _ => None,
            };
            let Some(n) = n.filter(Integer::is_even) else { return me.nn_fail() };
            let m = me.m.mk_nat_big(n / 2u32);
            let even = me.mk_app_m("even_two_mul", &[m])?;
            me.by(pt, e, Nonneg, "Even.pow_nonneg", &[even])
        })?;
        self.sign_or_else(pt, e, r, |me| {
            let ra = me.sign_core(run, pt, a)?;
            if let Sign::Pos(p) = ra {
                let strict = me.observing(|me| {
                    let semiring = me.nn_synth("Semiring", pt.t)?;
                    let po = me.nn_synth("PartialOrder", pt.t)?;
                    let goal = me.mk_const_app("IsStrictOrderedRing", &[pt.t.u], &[pt.t.ty, semiring, po]);
                    if me.nn_synth_ty(goal)?.is_none() {
                        return me.nn_fail();
                    }
                    me.by(pt, e, Pos, "pow_pos", &[p])
                })?;
                if let Some(r) = strict {
                    return Ok(r);
                }
            }
            me.ordered(pt, "Semiring", false)?;
            let r = me.sign_or_none(|me| {
                let p = me.sign_to(pt, a, ra, Nonneg)?;
                me.by(pt, e, Nonneg, "pow_nonneg", &[p])
            })?;
            me.sign_or_else(pt, e, r, |me| {
                let p = me.sign_to(pt, a, ra, Nonzero)?;
                me.by(pt, e, Nonzero, "pow_ne_zero", &[p])
            })
        })
    }

    /// `evalZPow`.
    fn sign_zpow(&mut self, run: &mut Run, pt: &Place, e: Expr) -> R<Sign> {
        let (a, b) = self.power(pt, e, "Int")?;
        if pt.order.is_none() {
            return match self.sign_core(run, pt, a)? {
                Sign::Nonzero(p) => self.by(pt, e, Nonzero, "zpow_ne_zero", &[p]),
                _ => Ok(Sign::None),
            };
        }
        let r = self.sign_or_none(|me| {
            me.ordered(pt, "Field", true)?;
            let (negative, lit) = match me.head_name_args(b) {
                (head, args) if head == "Neg.neg" && args.len() == 3 => (true, args[2]),
                _ => (false, b),
            };
            let n = match me.head_name_args(lit) {
                (head, args) if head == "OfNat.ofNat" && args.len() == 3 => me.raw_nat_lit(args[1]),
                _ => None,
            };
            let Some(n) = n.filter(Integer::is_even) else { return me.nn_fail() };
            // `Even.add_self` of the half, with a sign when the exponent has one.
            let half = {
                let lit = me.m.mk_nat_big(n / 2u32);
                let inst = me.mk_const_app("instOfNat", &[], &[lit]);
                let int = me.mk_const_app("Int", &[], &[]);
                let half = me.mk_const_app("OfNat.ofNat", &[crate::level::LevelStore::ZERO], &[int, lit, inst]);
                if negative { me.mk_app_m("Neg.neg", &[half])? } else { half }
            };
            let even = me.mk_app_m("Even.add_self", &[half])?;
            me.by(pt, e, Nonneg, "Even.zpow_nonneg", &[even])
        })?;
        self.sign_or_else(pt, e, r, |me| {
            let ra = me.sign_core(run, pt, a)?;
            match ra {
                Sign::Pos(p) => {
                    me.ordered(pt, "Semifield", true)?;
                    me.by(pt, e, Pos, "zpow_pos", &[p])
                }
                Sign::Nonneg(p) => {
                    me.ordered(pt, "Semifield", true)?;
                    me.by(pt, e, Nonneg, "zpow_nonneg", &[p])
                }
                Sign::Nonzero(p) => me.by(pt, e, Nonzero, "zpow_ne_zero", &[p]),
                Sign::None => Ok(Sign::None),
            }
        })
    }

    /// The proof `fun i _ => p i` of a statement for the members of a finset, of `p` for all `i : ty`.
    fn for_members(&mut self, ty: Expr, s: Expr, p: Expr) -> R<Expr> {
        let lctx = self.m.lctx();
        let name = self.m.n("i");
        let i = self.m.push_local(name, ty, None, BI::Default, false);
        let r = self.mk_app_m("Membership.mem", &[s, i]).and_then(|mem| {
            let name = self.m.n("a");
            let h = self.m.push_local(name, mem, None, BI::Default, false);
            let body = self.m.st().beta(p, &[i]);
            self.m.mk_lambda(&[i, h], body)
        });
        self.m.set_lctx(lctx);
        r
    }

    /// `evalFinsetSum`.
    fn sign_sum(&mut self, run: &mut Run, pt: &Place, e: Expr) -> R<Sign> {
        let a = self.args_of(e, "Finset.sum", 5)?;
        let (ty, s, f) = (a[0], a[3], a[4]);
        let mut strict = false;
        let r = self.for_each(ty, f, |me, body| {
            let r = me.sign_core(run, pt, body)?;
            strict = matches!(r, Sign::Pos(_));
            Ok(if strict { r } else { Sign::Nonneg(me.sign_to(pt, body, r, Nonneg)?) })
        })?;
        let Some(p) = r.proof() else { return self.nn_fail() };
        if strict {
            if let Some(ne) = self.prove_finset_nonempty(s)? {
                let all = self.for_members(ty, s, p)?;
                if let Some(r) = self.observing(|me| me.by(pt, e, Pos, "Finset.sum_pos", &[all, ne]))? {
                    return Ok(r);
                }
            }
        }
        let weak = if strict {
            self.for_each(ty, f, |me, body| {
                let r = me.sign_core(run, pt, body)?;
                Ok(Sign::Nonneg(me.sign_to(pt, body, r, Nonneg)?))
            })?
        } else {
            r
        };
        let Some(p) = weak.proof() else { return self.nn_fail() };
        let all = self.for_members(ty, s, p)?;
        // A member whose term is positive.
        for x in self.local_hyps() {
            let t = self.m.fdecl(x).ty;
            let t = self.m.instantiate_mvars(t);
            let (head, args) = self.head_name_args(t);
            if head != "Membership.mem" || args.len() != 5 || !self.m.is_def_eq(args[3], s)? {
                continue;
            }
            let i = args[4];
            let term = self.m.st().beta(f, &[i]);
            let Sign::Pos(positive) = self.sign_or_none(|me| me.sign_core(run, pt, term))? else { continue };
            let h = self.m.st().fvar(x);
            let found = self.observing(|me| {
                let and = me.mk_app_m("And.intro", &[h, positive])?;
                // `⟨i, h, positive⟩`, the predicate being that of the lemma.
                let lctx = me.m.lctx();
                let name = me.m.n("i");
                let v = me.m.push_local(name, ty, None, BI::Default, false);
                let pred = (|| {
                    let mem = me.mk_app_m("Membership.mem", &[s, v])?;
                    let at = me.m.st().beta(f, &[v]);
                    let pos = me.sign_goal(pt, at, Pos)?;
                    let both = me.mk_const_app("And", &[], &[mem, pos]);
                    me.m.mk_lambda(&[v], both)
                })();
                me.m.set_lctx(lctx);
                let n = me.m.n("Exists.intro");
                let exists = me.mk_app_opt_m(n, &[None, Some(pred?), Some(i), Some(and)])?;
                me.by(pt, e, Pos, "Finset.sum_pos'", &[all, exists])
            })?;
            if let Some(r) = found {
                return Ok(r);
            }
        }
        self.by(pt, e, Nonneg, "Finset.sum_nonneg", &[all])
    }

    /// `evalFinsetProd`.
    fn sign_prod(&mut self, run: &mut Run, pt: &Place, e: Expr) -> R<Sign> {
        if pt.order.is_none() {
            return Ok(Sign::None);
        }
        let a = self.args_of(e, "Finset.prod", 5)?;
        let (ty, s, f) = (a[0], a[3], a[4]);
        for (kind, lemma) in [(Pos, "Finset.prod_pos"), (Nonneg, "Finset.prod_nonneg"), (Nonzero, "P.prod_ne_zero")] {
            let found = self.observing(|me| {
                let r = me.for_each(ty, f, |me, body| {
                    let r = me.sign_core(run, pt, body)?;
                    Ok(kind.sign(me.sign_to(pt, body, r, kind)?))
                })?;
                let Some(p) = r.proof() else { return me.nn_fail() };
                let all = me.for_members(ty, s, p)?;
                me.by(pt, e, kind, lemma, &[all])
            })?;
            if let Some(r) = found {
                return Ok(r);
            }
        }
        Ok(Sign::None)
    }
}
