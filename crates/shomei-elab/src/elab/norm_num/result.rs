//! `Mathlib.Meta.NormNum.Result` (`Mathlib/Tactic/NormNum/Result.lean`): what `norm_num` finds out about a term, with
//! its proof, and the conversions between the forms.  The proofs are the applications of Mathlib's lemmas that
//! Mathlib's own code makes, written out with their implicit arguments.

use crate::core::Core;
use crate::elab::Elab;
use crate::elab::simp::SRes;
use crate::expr::{E, Expr};
use crate::level::Level;
use crate::meta::{R, err};
use crate::name::Name;
use num_bigint::{BigInt, BigUint, Sign};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

/// A type `ty : Type u` and its universe.
#[derive(Clone, Copy, Debug)]
pub(in crate::elab) struct Ty {
    pub u: Level,
    pub ty: Expr,
}

/// A rational number in lowest terms.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(in crate::elab) struct Rat {
    pub num: BigInt,
    pub den: BigUint,
}

impl Rat {
    pub fn new(num: BigInt, den: BigUint) -> Rat {
        if den.is_zero() {
            return Rat { num: BigInt::zero(), den: BigUint::one() };
        }
        let g = num.magnitude().gcd(&den);
        if g.is_one() {
            return Rat { num, den };
        }
        let den = den / &g;
        Rat { num: num / BigInt::from(g), den }
    }
    pub fn int(num: BigInt) -> Rat {
        Rat { num, den: BigUint::one() }
    }
    pub fn add(&self, o: &Rat) -> Rat {
        Rat::new(&self.num * BigInt::from(o.den.clone()) + &o.num * BigInt::from(self.den.clone()), &self.den * &o.den)
    }
    pub fn neg(&self) -> Rat {
        Rat { num: -self.num.clone(), den: self.den.clone() }
    }
    pub fn sub(&self, o: &Rat) -> Rat {
        self.add(&o.neg())
    }
    pub fn mul(&self, o: &Rat) -> Rat {
        Rat::new(&self.num * &o.num, &self.den * &o.den)
    }
    pub fn inv(&self) -> Rat {
        if self.num.is_zero() {
            return self.clone();
        }
        Rat { num: BigInt::from_biguint(self.num.sign(), self.den.clone()), den: self.num.magnitude().clone() }
    }
    pub fn cmp(&self, o: &Rat) -> std::cmp::Ordering {
        (&self.num * BigInt::from(o.den.clone())).cmp(&(&o.num * BigInt::from(self.den.clone())))
    }
    pub fn is_int(&self) -> bool {
        self.den.is_one()
    }
}

/// `Result'`: the instance each form is about, the raw literals, and the proof (`IsNat`, `IsInt`, `IsNNRat`, `IsRat`).
#[derive(Clone, Debug)]
pub(in crate::elab) enum NRes {
    /// A proof of the proposition, or of its negation.
    Bool(bool, Expr),
    /// `AddMonoidWithOne`.
    Nat { inst: Expr, lit: Expr, p: Expr },
    /// `Ring`; the number is `-lit`.
    NegNat { inst: Expr, lit: Expr, p: Expr },
    /// `DivisionSemiring`; `d` is not 1 (but for what `OfScientific` gives).
    NNRat { inst: Expr, q: Rat, n: Expr, d: Expr, p: Expr },
    /// `DivisionRing`; the number is `-(n / d)`.
    NegNNRat { inst: Expr, q: Rat, n: Expr, d: Expr, p: Expr },
}

impl NRes {
    /// The class of the instance it carries.
    pub fn class(&self) -> Option<(&'static str, Expr)> {
        match self {
            NRes::Bool(..) => None,
            NRes::Nat { inst, .. } => Some(("AddMonoidWithOne", *inst)),
            NRes::NegNat { inst, .. } => Some(("Ring", *inst)),
            NRes::NNRat { inst, .. } => Some(("DivisionSemiring", *inst)),
            NRes::NegNNRat { inst, .. } => Some(("DivisionRing", *inst)),
        }
    }
}

/// The namespace of the lemmas.
pub(in crate::elab) const NN: &str = "Mathlib.Meta.NormNum.";

impl<C: Core> Elab<C> {
    /// A lemma of `Mathlib.Meta.NormNum` applied to all its arguments.
    pub(in crate::elab) fn nn(&mut self, name: &str, us: &[Level], args: &[Expr]) -> Expr {
        self.mk_const_app(&format!("{NN}{name}"), us, args)
    }

    /// The `failure` of Mathlib's code.
    pub(in crate::elab) fn nn_fail<T>(&self) -> R<T> {
        err("failed")
    }

    /// The value of a raw literal made here.
    pub(in crate::elab) fn lit_of(&self, e: Expr) -> BigUint {
        self.raw_nat_lit(e).unwrap_or_default()
    }

    /// `mkRawIntLit`.
    pub(in crate::elab) fn raw_int(&mut self, n: &BigInt) -> Expr {
        let lit = self.m.mk_nat_big(n.magnitude().clone());
        self.raw_int_of(n.sign() == Sign::Minus, lit)
    }

    /// `Int.ofNat lit`, or `Int.negOfNat lit`.
    pub(in crate::elab) fn raw_int_of(&mut self, negative: bool, lit: Expr) -> Expr {
        self.mk_const_app(if negative { "Int.negOfNat" } else { "Int.ofNat" }, &[], &[lit])
    }

    pub(super) fn app_last(&self, e: Expr) -> Expr {
        match self.m.st_ref().get(e) {
            E::App(_, a) => a,
            _ => e,
        }
    }

    /// The instance `inst : from α` as one of the class `to`, by the path that instance synthesis finds for a type
    /// that has nothing but it (what the quotations in Mathlib's code elaborate to).
    pub(in crate::elab) fn inst_path(&mut self, t: Ty, from: &'static str, inst: Expr, to: &'static str) -> R<Expr> {
        if from == to {
            return Ok(inst);
        }
        let path = match self.inst_paths.get(&(from, to)) {
            Some(path) => path.clone(),
            None => {
                let path: std::sync::Arc<[Name]> = self.find_inst_path(from, to)?.into();
                self.inst_paths.insert((from, to), path.clone());
                path
            }
        };
        Ok(path.iter().fold(inst, |i, &step| {
            let f = self.m.st().cnst(step, &[t.u]);
            self.m.st().apps(f, &[t.ty, i])
        }))
    }

    /// The projections and instances from `from α` to `to α`, each applied to `α` and the one before it.
    fn find_inst_path(&mut self, from: &str, to: &str) -> R<Vec<Name>> {
        let outer = self.m.lctx();
        self.m.set_lctx(crate::meta::Ctx(0));
        let r = (|| {
            let (u, alpha, i) = (self.m.n("u"), self.m.n("α"), self.m.n("i"));
            let u = self.m.st().lv.param(u);
            let sort = {
                let u = self.m.st().lv.succ(u);
                self.m.st().sort(u)
            };
            let alpha = self.m.push_local(alpha, sort, None, crate::expr::BI::Default, false);
            let ty = self.mk_const_app(from, &[u], &[alpha]);
            let i = self.m.push_local(i, ty, None, crate::expr::BI::Inst, false);
            let goal = self.mk_const_app(to, &[u], &[alpha]);
            let Some(found) = self.m.synth_instance(goal)? else { return err(format!("no path from `{from}` to `{to}`")) };
            let mut e = self.m.instantiate_mvars(found);
            let mut path = Vec::new();
            while e != i {
                let (f, args) = self.m.st_ref().app_args(e);
                match (self.m.st_ref().const_name(f), args.as_slice()) {
                    (Some(c), &[a, next]) if a == alpha => {
                        path.push(c);
                        e = next;
                    }
                    _ => return err(format!("the path from `{from}` to `{to}` is not a chain")),
                }
            }
            path.reverse();
            Ok(path)
        })();
        self.m.set_lctx(outer);
        r
    }

    /// `synthInstanceQ` of `class α`; none found is a failure.
    pub(in crate::elab) fn nn_synth(&mut self, class: &str, t: Ty) -> R<Expr> {
        let goal = self.mk_const_app(class, &[t.u], &[t.ty]);
        self.nn_synth_ty(goal)?.map_or_else(|| self.nn_fail(), Ok)
    }

    /// `trySynthInstanceQ`.
    pub(in crate::elab) fn nn_synth_ty(&mut self, goal: Expr) -> R<Option<Expr>> {
        match self.m.synth_instance(goal) {
            Ok(Some(e)) => Ok(Some(self.m.instantiate_mvars(e))),
            Ok(None) => Ok(None),
            Err(ex) => ex.into_caught().map(|_| None).map_err(crate::meta::Runtime::raise),
        }
    }

    /// `AddCommMonoidWithOne.toAddMonoidWithOne` at an instance of `Semiring`.
    pub(in crate::elab) fn semiring_amo(&mut self, t: Ty, semiring: Expr) -> Expr {
        ["Semiring.toNonAssocSemiring", "NonAssocSemiring.toAddCommMonoidWithOne", "AddCommMonoidWithOne.toAddMonoidWithOne"]
            .into_iter()
            .fold(semiring, |i, path| self.mk_const_app(path, &[t.u], &[t.ty, i]))
    }

    /// `CharZero α` for the numerals of `inst : class α`, if it has it.
    pub(in crate::elab) fn char_zero(&mut self, t: Ty, class: &'static str, inst: Expr) -> R<Option<Expr>> {
        let amo = self.inst_path(t, class, inst, "AddMonoidWithOne")?;
        let goal = self.mk_const_app("CharZero", &[t.u], &[t.ty, amo]);
        self.nn_synth_ty(goal)
    }

    /// `Eq.refl` at a type of `Type u`.
    pub(in crate::elab) fn refl_at(&mut self, t: Ty, e: Expr) -> Expr {
        let u = self.m.st().lv.succ(t.u);
        self.mk_const_app("Eq.refl", &[u], &[t.ty, e])
    }
    fn refl_in(&mut self, ty: &str, e: Expr) -> Expr {
        let ty = self.mk_const_app(ty, &[], &[]);
        self.refl_at(Ty { u: crate::level::LevelStore::ZERO, ty }, e)
    }
    pub(in crate::elab) fn refl_nat(&mut self, e: Expr) -> Expr {
        self.refl_in("Nat", e)
    }
    pub(in crate::elab) fn refl_int(&mut self, e: Expr) -> Expr {
        self.refl_in("Int", e)
    }
    pub(in crate::elab) fn refl_bool(&mut self, b: bool) -> Expr {
        let b = self.mk_const_app(if b { "Bool.true" } else { "Bool.false" }, &[], &[]);
        self.refl_in("Bool", b)
    }

    /// `f = f` for an operation `f : α → … → α` of `arity` arguments.
    pub(in crate::elab) fn refl_op(&mut self, t: Ty, arity: usize, f: Expr) -> Expr {
        let mut ty = t.ty;
        for _ in 0..arity {
            ty = self.m.st().pi(Name::ANON, crate::expr::BI::Default, t.ty, ty);
        }
        self.refl_at(Ty { u: t.u, ty }, f)
    }

    /// `Result.isInt`: `p : IsInt e z` with `z` the raw literal of `n`.
    pub(in crate::elab) fn res_int(&mut self, t: Ty, e: Expr, ring: Expr, z: Expr, n: &BigInt, p: Expr) -> NRes {
        let lit = self.app_last(z);
        if n.is_negative() {
            return NRes::NegNat { inst: ring, lit, p };
        }
        let inst = self.nn("instAddMonoidWithOne", &[t.u], &[t.ty, ring]);
        let p = self.nn("IsInt.to_isNat", &[t.u], &[t.ty, ring, e, lit, p]);
        NRes::Nat { inst, lit, p }
    }

    /// `Result.isNNRat'`: `p : IsNNRat e n d`.
    pub(in crate::elab) fn res_nnrat(&mut self, t: Ty, e: Expr, ds: Expr, q: Rat, n: Expr, d: Expr, p: Expr) -> R<NRes> {
        if !q.is_int() {
            return Ok(NRes::NNRat { inst: ds, q, n, d, p });
        }
        let semiring = self.inst_path(t, "DivisionSemiring", ds, "Semiring")?;
        let inst = self.nn("instAddMonoidWithOne'", &[t.u], &[t.ty, semiring]);
        let p = self.nn("IsNNRat.to_isNat", &[t.u], &[t.ty, semiring, e, n, p]);
        Ok(NRes::Nat { inst, lit: n, p })
    }

    /// `Result.isRat`: `p : IsRat e z d` with `z` the raw literal of `q`'s numerator.
    pub(in crate::elab) fn res_rat(&mut self, t: Ty, e: Expr, dr: Expr, q: Rat, z: Expr, d: Expr, p: Expr) -> R<NRes> {
        let ring = self.inst_path(t, "DivisionRing", dr, "Ring")?;
        if q.is_int() {
            let p = self.nn("IsRat.to_isInt", &[t.u], &[t.ty, ring, e, z, p]);
            return Ok(self.res_int(t, e, ring, z, &q.num, p));
        }
        let lit = self.app_last(z);
        if q.num.is_negative() {
            return Ok(NRes::NegNNRat { inst: dr, q, n: lit, d, p });
        }
        let inst = self.inst_path(t, "DivisionRing", dr, "DivisionSemiring")?;
        let p = self.nn("IsRat.to_isNNRat", &[t.u], &[t.ty, ring, e, lit, d, p]);
        Ok(NRes::NNRat { inst, q, n: lit, d, p })
    }

    /// `Result.toInt`: the number, its raw literal and `IsInt e lit`.
    pub(in crate::elab) fn to_int(&mut self, t: Ty, e: Expr, ring: Expr, r: &NRes) -> R<(BigInt, Expr, Expr)> {
        match *r {
            NRes::Nat { lit, p, .. } => {
                let z = self.raw_int_of(false, lit);
                let p = self.nn("IsNat.to_isInt", &[t.u], &[t.ty, ring, e, lit, p]);
                Ok((BigInt::from(self.lit_of(lit)), z, p))
            }
            NRes::NegNat { lit, p, .. } => Ok((-BigInt::from(self.lit_of(lit)), self.raw_int_of(true, lit), p)),
            _ => self.nn_fail(),
        }
    }

    /// `Result.toNNRat'`: the number, its numerator and denominator, and `IsNNRat e n d`.
    pub(in crate::elab) fn to_nnrat(&mut self, t: Ty, e: Expr, ds: Expr, r: &NRes) -> R<Option<(Rat, Expr, Expr, Expr)>> {
        Ok(match r {
            &NRes::Nat { lit, p, .. } => {
                let semiring = self.inst_path(t, "DivisionSemiring", ds, "Semiring")?;
                let one = self.m.st().nat_lit(1);
                let p = self.nn("IsNat.to_isNNRat", &[t.u], &[t.ty, semiring, e, lit, p]);
                Some((Rat::int(self.lit_of(lit).into()), lit, one, p))
            }
            NRes::NNRat { q, n, d, p, .. } => Some((q.clone(), *n, *d, *p)),
            _ => None,
        })
    }

    /// `Result.toRat'`: the number, the raw literals of its numerator and denominator, and `IsRat e n d`.
    pub(in crate::elab) fn to_rat(&mut self, t: Ty, e: Expr, dr: Expr, r: &NRes) -> R<(Rat, Expr, Expr, Expr)> {
        let ring = self.inst_path(t, "DivisionRing", dr, "Ring")?;
        let one = self.m.st().nat_lit(1);
        Ok(match r {
            NRes::Bool(..) => return self.nn_fail(),
            &NRes::Nat { lit, p, .. } => {
                let semiring = self.inst_path(t, "Ring", ring, "Semiring")?;
                let z = self.raw_int_of(false, lit);
                let p = self.nn("IsNat.to_isNNRat", &[t.u], &[t.ty, semiring, e, lit, p]);
                let p = self.nn("IsNNRat.to_isRat", &[t.u], &[t.ty, ring, e, lit, one, p]);
                (Rat::int(self.lit_of(lit).into()), z, one, p)
            }
            &NRes::NegNat { lit, p, .. } => {
                let z = self.raw_int_of(true, lit);
                let p = self.nn("IsInt.to_isRat", &[t.u], &[t.ty, ring, e, z, p]);
                (Rat::int(-BigInt::from(self.lit_of(lit))), z, one, p)
            }
            NRes::NNRat { q, n, d, p, .. } => {
                let z = self.raw_int_of(false, *n);
                let p = self.nn("IsNNRat.to_isRat", &[t.u], &[t.ty, ring, e, *n, *d, *p]);
                (q.clone(), z, *d, p)
            }
            NRes::NegNNRat { q, n, d, p, .. } => (q.clone(), self.raw_int_of(true, *n), *d, *p),
        })
    }

    /// `mkOfNat`: the numeral `lit` of `α` with its usual instance, and the proof that it is the cast of `lit`.
    pub(in crate::elab) fn mk_of_nat(&mut self, t: Ty, amo: Expr, lit: Expr) -> R<(Expr, Expr)> {
        let zero = crate::level::LevelStore::ZERO;
        let fixed = {
            let st = self.m.st_ref();
            st.const_name(t.ty).and_then(|c| match st.names.display(c).as_ref() {
                "Nat" => Some("instOfNatNat"),
                "Int" => Some("instOfNat"),
                "Rat" => Some("Rat.instOfNat"),
                _ => None,
            })
        };
        if let Some(inst) = fixed {
            let inst = self.mk_const_app(inst, &[], &[lit]);
            let a = self.mk_const_app("OfNat.ofNat", &[zero], &[t.ty, lit, inst]);
            let p = self.refl_at(t, a);
            return Ok((a, p));
        }
        let Some(n) = self.raw_nat_lit(lit) else { return self.nn_fail() };
        if n.is_zero() {
            let zero = self.inst_path(t, "AddMonoidWithOne", amo, "Zero")?;
            let inst = self.mk_const_app("Zero.toOfNat0", &[t.u], &[t.ty, zero]);
            let a = self.mk_const_app("OfNat.ofNat", &[t.u], &[t.ty, lit, inst]);
            return Ok((a, self.mk_const_app("Nat.cast_zero", &[t.u], &[t.ty, amo])));
        }
        if n.is_one() {
            let one = self.inst_path(t, "AddMonoidWithOne", amo, "One")?;
            let inst = self.mk_const_app("One.toOfNat1", &[t.u], &[t.ty, one]);
            let a = self.mk_const_app("OfNat.ofNat", &[t.u], &[t.ty, lit, inst]);
            return Ok((a, self.mk_const_app("Nat.cast_one", &[t.u], &[t.ty, amo])));
        }
        let cast = self.inst_path(t, "AddMonoidWithOne", amo, "NatCast")?;
        let k = self.m.mk_nat_big(n - 2u32);
        let two = self.nn("instAtLeastTwo", &[], &[k]);
        let inst = self.mk_const_app("instOfNatAtLeastTwo", &[t.u], &[t.ty, lit, cast, two]);
        let a = self.mk_const_app("OfNat.ofNat", &[t.u], &[t.ty, lit, inst]);
        let p = self.refl_at(t, a);
        Ok((a, p))
    }

    /// `Result.toSimpResult`: `e` rewritten to its number, or to `True` or `False`.
    pub(in crate::elab) fn to_simp_result(&mut self, t: Ty, e: Expr, r: &NRes) -> R<SRes> {
        let u = t.u;
        let (value, proof) = match *r {
            NRes::Bool(true, p) => (self.mk_const_app("True", &[], &[]), self.mk_const_app("eq_true", &[], &[e, p])),
            NRes::Bool(false, p) => (self.mk_const_app("False", &[], &[]), self.mk_const_app("eq_false", &[], &[e, p])),
            NRes::Nat { inst, lit, p } => {
                let (a, pa) = self.mk_of_nat(t, inst, lit)?;
                (a, self.nn("IsNat.to_eq", &[u], &[t.ty, inst, lit, e, a, p, pa]))
            }
            NRes::NegNat { inst, lit, p } => {
                let semiring = self.inst_path(t, "Ring", inst, "Semiring")?;
                let amo = self.semiring_amo(t, semiring);
                let (a, pa) = self.mk_of_nat(t, amo, lit)?;
                let neg = self.inst_path(t, "Ring", inst, "Neg")?;
                let v = self.mk_const_app("Neg.neg", &[u], &[t.ty, neg, a]);
                (v, self.nn("IsInt.neg_to_eq", &[u], &[t.ty, inst, lit, e, a, p, pa]))
            }
            NRes::NNRat { inst, n, d, p, .. } => {
                let semiring = self.inst_path(t, "DivisionSemiring", inst, "Semiring")?;
                let amo = self.semiring_amo(t, semiring);
                let ((n2, pn), (d2, pd)) = (self.mk_of_nat(t, amo, n)?, self.mk_of_nat(t, amo, d)?);
                let v = self.div_of(t, "DivisionSemiring", inst, n2, d2)?;
                (v, self.nn("IsNNRat.to_eq", &[u], &[t.ty, inst, n, d, e, n2, d2, p, pn, pd]))
            }
            NRes::NegNNRat { inst, n, d, p, .. } => {
                let ring = self.inst_path(t, "DivisionRing", inst, "Ring")?;
                let semiring = self.inst_path(t, "Ring", ring, "Semiring")?;
                let amo = self.semiring_amo(t, semiring);
                let ((n2, pn), (d2, pd)) = (self.mk_of_nat(t, amo, n)?, self.mk_of_nat(t, amo, d)?);
                let q = self.div_of(t, "DivisionRing", inst, n2, d2)?;
                let neg = self.inst_path(t, "DivisionRing", inst, "Neg")?;
                let v = self.mk_const_app("Neg.neg", &[u], &[t.ty, neg, q]);
                (v, self.nn("IsRat.neg_to_eq", &[u], &[t.ty, inst, n, d, e, n2, d2, p, pn, pd]))
            }
        };
        Ok(SRes::new(value, Some(proof)))
    }

    /// The homogeneous operation `op` (`HAdd.hAdd` by `Add`) of `inst : class α`, unapplied.
    pub(in crate::elab) fn hop(&mut self, t: Ty, op: &str, wrap: &str, of: &'static str, class: &'static str, inst: Expr) -> R<Expr> {
        let i = self.inst_path(t, class, inst, of)?;
        let i = self.mk_const_app(wrap, &[t.u], &[t.ty, i]);
        Ok(self.mk_const_app(op, &[t.u, t.u, t.u], &[t.ty, t.ty, t.ty, i]))
    }

    fn div_of(&mut self, t: Ty, class: &'static str, inst: Expr, a: Expr, b: Expr) -> R<Expr> {
        let f = self.hop(t, "HDiv.hDiv", "instHDiv", "Div", class, inst)?;
        Ok(self.m.st().apps(f, &[a, b]))
    }
}
