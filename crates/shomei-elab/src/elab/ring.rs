//! Mathlib's `ring1` and `ring_nf` (`Mathlib/Tactic/Ring/{Common,Basic,RingNF}.lean`), as Shomei's own: a term of a
//! commutative semiring is evaluated to a polynomial in normal form, with the proof that it is equal to it.  The
//! steps, the order of the monomials and the applications of Mathlib's lemmas are those of Mathlib's code; a proof
//! that is not right does not get past the kernel.

mod compare;
pub(in crate::elab) mod nf;

use super::Elab;
use super::lean_meta::unsupported;
use super::norm_num::{NRes, Op, Rat, Ty};
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::level::{Level, LevelStore};
use crate::meta::{R, Transparency, err};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use std::cell::RefCell;
use std::cmp::Ordering;
use std::sync::Arc;

/// `RatCoeff`: a coefficient, not zero, and that its denominator is not when it is no integer.  The term is a raw cast.
#[derive(Clone, Debug)]
struct Coeff {
    value: Rat,
    hyp: Option<Expr>,
}

/// `ExBase`: the base of a power.
#[derive(Clone, Debug)]
enum Base {
    Atom(usize, Expr),
    Sum(Sum),
}

/// `ExProd`: a monomial, `x ^ e * b` or a coefficient.
#[derive(Clone, Debug)]
struct Prod {
    e: Expr,
    k: Arc<ProdKind>,
}

#[derive(Debug)]
enum ProdKind {
    Const(Coeff),
    /// The base, the exponent (a monomial in `ℕ`), and the rest.
    Mul(Base, Prod, Prod),
}

/// `ExSum`: a polynomial, `a + b` or `0`.
#[derive(Clone, Debug)]
struct Sum {
    e: Expr,
    k: Arc<SumKind>,
}

#[derive(Debug)]
enum SumKind {
    Zero,
    Add(Prod, Sum),
}

impl Base {
    fn e(&self) -> Expr {
        match self {
            Base::Atom(_, e) => *e,
            Base::Sum(s) => s.e,
        }
    }
    fn same(&self, o: &Base) -> bool {
        match (self, o) {
            (Base::Atom(i, _), Base::Atom(j, _)) => i == j,
            (Base::Sum(a), Base::Sum(b)) => a.same(b),
            _ => false,
        }
    }
    fn cmp(&self, o: &Base) -> Ordering {
        match (self, o) {
            (Base::Atom(i, _), Base::Atom(j, _)) => i.cmp(j),
            (Base::Sum(a), Base::Sum(b)) => a.cmp(b),
            (Base::Atom(..), Base::Sum(_)) => Ordering::Less,
            (Base::Sum(_), Base::Atom(..)) => Ordering::Greater,
        }
    }
}

impl Prod {
    fn same(&self, o: &Prod) -> bool {
        match (&*self.k, &*o.k) {
            (ProdKind::Const(a), ProdKind::Const(b)) => a.value == b.value,
            (ProdKind::Mul(a1, a2, a3), ProdKind::Mul(b1, b2, b3)) => a1.same(b1) && a2.same(b2) && a3.same(b3),
            _ => false,
        }
    }
    fn cmp(&self, o: &Prod) -> Ordering {
        match (&*self.k, &*o.k) {
            (ProdKind::Const(a), ProdKind::Const(b)) => a.value.cmp(&b.value),
            (ProdKind::Mul(a1, a2, a3), ProdKind::Mul(b1, b2, b3)) => a1.cmp(b1).then_with(|| a2.cmp(b2)).then_with(|| a3.cmp(b3)),
            (ProdKind::Const(_), ProdKind::Mul(..)) => Ordering::Less,
            (ProdKind::Mul(..), ProdKind::Const(_)) => Ordering::Greater,
        }
    }
}

impl Sum {
    fn same(&self, o: &Sum) -> bool {
        let (mut a, mut b) = (self, o);
        loop {
            match (&*a.k, &*b.k) {
                (SumKind::Zero, SumKind::Zero) => return true,
                (SumKind::Add(a1, a2), SumKind::Add(b1, b2)) if a1.same(b1) => (a, b) = (a2, b2),
                _ => return false,
            }
        }
    }
    fn cmp(&self, o: &Sum) -> Ordering {
        let (mut a, mut b) = (self, o);
        loop {
            match (&*a.k, &*b.k) {
                (SumKind::Zero, SumKind::Zero) => return Ordering::Equal,
                (SumKind::Zero, _) => return Ordering::Less,
                (_, SumKind::Zero) => return Ordering::Greater,
                (SumKind::Add(a1, a2), SumKind::Add(b1, b2)) => match a1.cmp(b1) {
                    Ordering::Equal => (a, b) = (a2, b2),
                    other => return other,
                },
            }
        }
    }
}

/// What `evalAddOverlap` finds of two monomials that differ by a coefficient.
enum Overlap {
    /// The sum is zero.
    Zero(Expr),
    NonZero(Prod, Expr),
}

/// `Cache` and `RingCompute`: a commutative semiring, what else is known of it, and its operations.
pub(in crate::elab) struct Ring {
    t: Ty,
    /// `CommSemiring α`.
    cs: Expr,
    /// `CommRing α`.
    ring: Option<Expr>,
    /// `Semifield α`.
    field: Option<Expr>,
    /// `CharZero α`.
    cz: Option<Expr>,
    semiring: Expr,
    zero: Expr,
    /// `1`, as a raw cast.
    one: Expr,
    add: Expr,
    mul: Expr,
    pow: Expr,
    neg: Option<Expr>,
    sub: Option<Expr>,
    inv: Option<Expr>,
    div: Option<Expr>,
    /// The ring of the exponents; none for `ℕ`, whose exponents are its own.
    nat: Option<Arc<Ring>>,
}

impl Ring {
    fn nat(&self) -> &Ring {
        self.nat.as_deref().unwrap_or(self)
    }
}

/// `AtomM`: the atoms so far, and how they are compared and simplified.
#[derive(Clone)]
pub(in crate::elab) struct Atoms {
    red: Transparency,
    /// Shared by the runs of one tactic, which orders the atoms the same way in all of them.
    atoms: Arc<RefCell<Vec<Expr>>>,
    /// The commutative semirings met, by type.
    rings: Arc<RefCell<Vec<(Expr, Option<Arc<Ring>>)>>>,
    nat: Arc<Ring>,
    /// `evalAtom`: `ring_nf` in the atoms.
    recurse: Option<nf::NfConfig>,
}

impl<C: Core> Elab<C> {
    /// A lemma of `Mathlib.Tactic.Ring.Common`.
    fn rc(&mut self, name: &str, us: &[Level], args: &[Expr]) -> Expr {
        self.mk_const_app(&format!("Mathlib.Tactic.Ring.Common.{name}"), us, args)
    }

    /// One of its lemmas about commutative semirings, at `r`.
    fn rl(&mut self, r: &Ring, name: &str, args: &[Expr]) -> Expr {
        let mut all = vec![r.t.ty, r.cs];
        all.extend(args);
        self.rc(name, &[r.t.u], &all)
    }

    fn ring_tick(&mut self) -> R<()> {
        if self.m.tick() { Ok(()) } else { Err(self.m.limit_error("ring")) }
    }

    fn app2(&mut self, f: Expr, a: Expr, b: Expr) -> Expr {
        self.m.st().apps(f, &[a, b])
    }

    /// `mkCache` and the operations, for `cs : CommSemiring α`.
    fn mk_ring(&mut self, t: Ty, cs: Expr, nat: Option<Arc<Ring>>) -> R<Ring> {
        const CS: &str = "CommSemiring";
        let us = [t.u];
        let (ring, field, cz) = if nat.is_none() {
            (None, None, self.char_zero(t, CS, cs)?)
        } else {
            let goal = self.mk_const_app("CommRing", &us, &[t.ty]);
            let ring = self.nn_synth_ty(goal)?;
            let goal = self.mk_const_app("Semifield", &us, &[t.ty]);
            let field = self.nn_synth_ty(goal)?;
            (ring, field, self.char_zero(t, CS, cs)?)
        };
        let zero = {
            let inst = self.inst_path(t, CS, cs, "Zero")?;
            let lit = self.m.st().nat_lit(0);
            let inst = self.mk_const_app("Zero.toOfNat0", &us, &[t.ty, inst]);
            self.mk_const_app("OfNat.ofNat", &us, &[t.ty, lit, inst])
        };
        let one = {
            let inst = self.inst_path(t, CS, cs, "AddMonoidWithOne")?;
            let lit = self.m.st().nat_lit(1);
            self.mk_const_app("Nat.rawCast", &us, &[t.ty, inst, lit])
        };
        let semiring = self.inst_path(t, CS, cs, "Semiring")?;
        let pow = self.pow_op(t, semiring)?;
        let add = self.hop(t, "HAdd.hAdd", "instHAdd", "Add", CS, cs)?;
        let mul = self.hop(t, "HMul.hMul", "instHMul", "Mul", CS, cs)?;
        let (mut neg, mut sub, mut inv, mut div) = (None, None, None, None);
        if let Some(r) = ring {
            let i = self.inst_path(t, "CommRing", r, "Neg")?;
            neg = Some(self.mk_const_app("Neg.neg", &us, &[t.ty, i]));
            sub = Some(self.hop(t, "HSub.hSub", "instHSub", "Sub", "CommRing", r)?);
        }
        if let Some(f) = field {
            let i = self.inst_path(t, "Semifield", f, "Inv")?;
            inv = Some(self.mk_const_app("Inv.inv", &us, &[t.ty, i]));
            div = Some(self.hop(t, "HDiv.hDiv", "instHDiv", "Div", "Semifield", f)?);
        }
        Ok(Ring { t, cs, ring, field, cz, semiring, zero, one, add, mul, pow, neg, sub, inv, div, nat })
    }

    /// `AtomM.run`.
    pub(in crate::elab) fn atoms(&mut self, red: Transparency) -> R<Atoms> {
        let t = Ty { u: LevelStore::ZERO, ty: self.mk_const_app("Nat", &[], &[]) };
        let cs = self.mk_const_app("Nat.instCommSemiring", &[], &[]);
        let nat = Arc::new(self.mk_ring(t, cs, None)?);
        Ok(Atoms { red, atoms: Default::default(), rings: Default::default(), nat, recurse: None })
    }

    /// `addAtom`.
    pub(in crate::elab) fn add_atom(&mut self, s: &mut Atoms, e: Expr) -> R<(usize, Expr)> {
        let old = self.m.transparency();
        let known = s.atoms.borrow().clone();
        for (i, a) in known.into_iter().enumerate() {
            self.m.set_transparency(s.red);
            let same = self.m.is_def_eq(e, a);
            self.m.set_transparency(old);
            match same {
                Ok(true) => return Ok((i, a)),
                Ok(false) => {}
                // `isDefEqSafe`.
                Err(ex) => drop(ex.into_caught().map_err(crate::meta::Runtime::raise)?),
            }
        }
        let mut atoms = s.atoms.borrow_mut();
        atoms.push(e);
        Ok((atoms.len() - 1, e))
    }

    // The forms.

    fn ex_const(e: Expr, c: Coeff) -> Prod {
        Prod { e, k: Arc::new(ProdKind::Const(c)) }
    }

    /// `rc.one`.
    fn ex_one(r: &Ring) -> Prod {
        Self::ex_const(r.one, Coeff { value: Rat::int(BigInt::one()), hyp: None })
    }

    /// `x ^ e * b`.
    fn ex_mul(&mut self, r: &Ring, x: Base, e: Prod, b: Prod) -> Prod {
        let p = self.app2(r.pow, x.e(), e.e);
        let e2 = self.app2(r.mul, p, b.e);
        Prod { e: e2, k: Arc::new(ProdKind::Mul(x, e, b)) }
    }

    /// `ExBase.toProd`; the two terms are the same.
    fn ex_to_prod(&mut self, r: &Ring, x: Base, e: Prod) -> Prod {
        self.ex_mul(r, x, e, Self::ex_one(r))
    }

    fn ex_zero(r: &Ring) -> Sum {
        Sum { e: r.zero, k: Arc::new(SumKind::Zero) }
    }

    fn ex_add(&mut self, r: &Ring, a: Prod, b: Sum) -> Sum {
        let e = self.app2(r.add, a.e, b.e);
        Sum { e, k: Arc::new(SumKind::Add(a, b)) }
    }

    /// `ExProd.toSum`.
    fn ex_to_sum(&mut self, r: &Ring, a: Prod) -> Sum {
        self.ex_add(r, a, Self::ex_zero(r))
    }

    fn ring_refl(&mut self, r: &Ring, e: Expr) -> Expr {
        self.refl_at(r.t, e)
    }

    // Coefficients (`RingCompute`).

    /// `RatCoeff.toResult`.
    fn coeff_result(&mut self, r: &Ring, e: Expr, c: &Coeff) -> R<NRes> {
        let args = self.m.st_ref().app_args(e).1.to_vec();
        let us = [r.t.u];
        let ty = r.t.ty;
        let lit_of = |me: &Self, e: Expr| match me.m.st_ref().get(e) {
            E::App(_, a) => a,
            _ => e,
        };
        Ok(match (args.as_slice(), c.value.is_int(), c.value.num.is_negative()) {
            (&[_, inst, lit], true, false) => NRes::Nat { inst, lit, p: self.nn("IsNat.of_raw", &us, &[ty, inst, lit]) },
            (&[_, inst, z], true, true) => NRes::NegNat { inst, lit: lit_of(self, z), p: self.nn("IsInt.of_raw", &us, &[ty, inst, z]) },
            (&[_, inst, n, d], false, negative) => {
                let Some(h) = c.hyp else { return self.nn_fail() };
                let q = c.value.clone();
                if negative {
                    let p = self.nn("IsRat.of_raw", &us, &[ty, inst, n, d, h]);
                    NRes::NegNNRat { inst, q, n: lit_of(self, n), d, p }
                } else {
                    NRes::NNRat { inst, q, n, d, p: self.nn("IsNNRat.of_raw", &us, &[ty, inst, n, d, h]) }
                }
            }
            _ => return self.nn_fail(),
        })
    }

    /// `RatCoeff.ofResult` (`toRatNZ` and `toRawEq`): the raw cast that `a` is equal to, and the proof.
    fn coeff_of(&mut self, r: &Ring, a: Expr, res: &NRes) -> R<(Prod, Expr)> {
        let us = [r.t.u];
        let ty = r.t.ty;
        Ok(match *res {
            NRes::Bool(..) => return self.nn_fail(),
            NRes::Nat { inst, lit, p } => {
                let e = self.mk_const_app("Nat.rawCast", &us, &[ty, inst, lit]);
                let value = Rat::int(self.lit_of(lit).into());
                (Self::ex_const(e, Coeff { value, hyp: None }), self.nn("IsNat.to_raw_eq", &us, &[ty, a, lit, inst, p]))
            }
            NRes::NegNat { inst, lit, p } => {
                let z = self.raw_int_of(true, lit);
                let e = self.mk_const_app("Int.rawCast", &us, &[ty, inst, z]);
                let value = Rat::int(-BigInt::from(self.lit_of(lit)));
                (Self::ex_const(e, Coeff { value, hyp: None }), self.nn("IsInt.to_raw_eq", &us, &[ty, a, z, inst, p]))
            }
            NRes::NNRat { inst, ref q, n, d, p } => {
                let e = self.mk_const_app("NNRat.rawCast", &us, &[ty, inst, n, d]);
                let hyp = Some(self.nn("IsNNRat.den_nz", &us, &[ty, inst, a, n, d, p]));
                (Self::ex_const(e, Coeff { value: q.clone(), hyp }), self.nn("IsNNRat.to_raw_eq", &us, &[ty, n, d, inst, a, p]))
            }
            NRes::NegNNRat { inst, ref q, n, d, p } => {
                let z = self.raw_int_of(true, n);
                let e = self.mk_const_app("Rat.rawCast", &us, &[ty, inst, z, d]);
                let hyp = Some(self.nn("IsRat.den_nz", &us, &[ty, inst, a, z, d, p]));
                (Self::ex_const(e, Coeff { value: q.clone(), hyp }), self.nn("IsRat.to_raw_eq", &us, &[ty, z, d, inst, a, p]))
            }
        })
    }

    /// `rc.derive`: a number, as a polynomial.
    fn ring_derive(&mut self, r: &Ring, x: Expr) -> R<(Sum, Expr)> {
        let res = self.nn_derive(r.t, x)?;
        let us = [r.t.u];
        let ty = r.t.ty;
        let lemma = |name: &str| format!("Mathlib.Tactic.Ring.{name}");
        if let NRes::Nat { lit, p, .. } = res
            && self.lit_of(lit).is_zero()
        {
            return Ok((Self::ex_zero(r), self.mk_const_app(&lemma("cast_zero"), &us, &[ty, r.cs, x, p])));
        }
        let (c, _) = self.coeff_of(r, x, &res)?;
        let p = match res {
            NRes::Bool(..) => return self.nn_fail(),
            NRes::Nat { lit, p, .. } => self.mk_const_app(&lemma("cast_pos"), &us, &[ty, r.cs, x, lit, p]),
            NRes::NegNat { inst, lit, p } => self.mk_const_app(&lemma("cast_neg"), &us, &[lit, ty, inst, x, p]),
            NRes::NNRat { inst, n, d, p, .. } => self.mk_const_app(&lemma("cast_nnrat"), &us, &[n, d, ty, inst, x, p]),
            NRes::NegNNRat { inst, n, d, p, .. } => {
                let z = self.raw_int_of(true, n);
                self.mk_const_app(&lemma("cast_rat"), &us, &[z, d, ty, inst, x, p])
            }
        };
        Ok((self.ex_to_sum(r, c), p))
    }

    /// `rc.isOne`: `IsNat x 1`.
    fn ring_is_one(&mut self, x: &Prod) -> Option<Expr> {
        let ProdKind::Const(c) = &*x.k else { return None };
        if !(c.value.is_int() && c.value.num.is_one()) {
            return None;
        }
        let (f, args) = {
            let (f, args) = self.m.st_ref().app_args(x.e);
            (f, args.to_vec())
        };
        let E::Const(_, us) = self.m.st_ref().get(f) else { return None };
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        Some(self.nn("IsNat.of_raw", &us, &args))
    }

    /// `x ↦ none` for a failure of Mathlib's code.
    pub(in crate::elab) fn observing<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<Option<T>> {
        let saved = self.m.save();
        match f(self) {
            Ok(x) => Ok(Some(x)),
            Err(ex) => {
                ex.into_caught().map_err(crate::meta::Runtime::raise)?;
                self.m.restore(saved);
                Ok(None)
            }
        }
    }

    // Addition.

    /// `evalAddOverlap`.
    fn ring_overlap(&mut self, r: &Ring, a: &Prod, b: &Prod) -> R<Option<Overlap>> {
        self.ring_tick()?;
        match (&*a.k, &*b.k) {
            (ProdKind::Const(za), ProdKind::Const(zb)) => {
                let (ra, rb) = (self.coeff_result(r, a.e, za)?, self.coeff_result(r, b.e, zb)?);
                let res = self.nn_binary(Op::Add, r.t, r.add, (a.e, &ra), (b.e, &rb), None)?;
                if let NRes::Nat { lit, p, .. } = res
                    && self.lit_of(lit).is_zero()
                {
                    return Ok(Some(Overlap::Zero(p)));
                }
                let sum = self.app2(r.add, a.e, b.e);
                let (c, p) = self.coeff_of(r, sum, &res)?;
                Ok(Some(Overlap::NonZero(c, p)))
            }
            (ProdKind::Mul(a1, a2, a3), ProdKind::Mul(b1, b2, b3)) if a1.same(b1) && a2.same(b2) => Ok(match self.ring_overlap(r, a3, b3)? {
                None => None,
                Some(Overlap::Zero(p)) => Some(Overlap::Zero(self.rl(r, "add_overlap_pf_zero", &[a3.e, b3.e, a1.e(), a2.e, p]))),
                Some(Overlap::NonZero(c, p)) => {
                    let p = self.rl(r, "add_overlap_pf", &[a3.e, b3.e, c.e, a1.e(), a2.e, p]);
                    Some(Overlap::NonZero(self.ex_mul(r, a1.clone(), a2.clone(), c), p))
                }
            }),
            _ => Ok(None),
        }
    }

    /// `evalAdd`.
    fn ring_add(&mut self, r: &Ring, a: &Sum, b: &Sum) -> R<(Sum, Expr)> {
        self.ring_tick()?;
        let (SumKind::Add(a1, a2), SumKind::Add(b1, b2)) = (&*a.k, &*b.k) else {
            return Ok(if matches!(&*a.k, SumKind::Zero) {
                (b.clone(), self.rl(r, "add_pf_zero_add", &[b.e]))
            } else {
                (a.clone(), self.rl(r, "add_pf_add_zero", &[a.e]))
            });
        };
        match self.ring_overlap(r, a1, b1)? {
            Some(Overlap::NonZero(c1, p1)) => {
                let (c2, p2) = self.deep(|me| me.ring_add(r, a2, b2))?;
                let p = self.rl(r, "add_pf_add_overlap", &[a1.e, a2.e, b1.e, b2.e, c1.e, c2.e, p1, p2]);
                Ok((self.ex_add(r, c1, c2), p))
            }
            Some(Overlap::Zero(p1)) => {
                let (c2, p2) = self.deep(|me| me.ring_add(r, a2, b2))?;
                let p = self.rl(r, "add_pf_add_overlap_zero", &[a1.e, a2.e, b1.e, b2.e, c2.e, p1, p2]);
                Ok((c2, p))
            }
            None if a1.cmp(b1).is_lt() => {
                let (c, p) = self.deep(|me| me.ring_add(r, a2, b))?;
                let p = self.rl(r, "add_pf_add_lt", &[a2.e, b.e, c.e, a1.e, p]);
                Ok((self.ex_add(r, a1.clone(), c), p))
            }
            None => {
                let (c, p) = self.deep(|me| me.ring_add(r, a, b2))?;
                let p = self.rl(r, "add_pf_add_gt", &[a.e, b2.e, c.e, b1.e, p]);
                Ok((self.ex_add(r, b1.clone(), c), p))
            }
        }
    }

    // Multiplication.

    /// `evalMulProd`.
    fn ring_mul_prod(&mut self, r: &Ring, a: &Prod, b: &Prod) -> R<(Prod, Expr)> {
        self.ring_tick()?;
        let left = |me: &mut Self, a1: &Base, a2: &Prod, a3: &Prod| -> R<(Prod, Expr)> {
            let (c, p) = me.deep(|me| me.ring_mul_prod(r, a3, b))?;
            let p = me.rl(r, "mul_pf_left", &[a3.e, b.e, c.e, a1.e(), a2.e, p]);
            Ok((me.ex_mul(r, a1.clone(), a2.clone(), c), p))
        };
        let right = |me: &mut Self, b1: &Base, b2: &Prod, b3: &Prod| -> R<(Prod, Expr)> {
            let (c, p) = me.deep(|me| me.ring_mul_prod(r, a, b3))?;
            let p = me.rl(r, "mul_pf_right", &[a.e, b3.e, c.e, b1.e(), b2.e, p]);
            Ok((me.ex_mul(r, b1.clone(), b2.clone(), c), p))
        };
        match (&*a.k, &*b.k) {
            (ProdKind::Const(za), ProdKind::Const(zb)) => {
                let (ra, rb) = (self.coeff_result(r, a.e, za)?, self.coeff_result(r, b.e, zb)?);
                let res = self.nn_binary(Op::Mul, r.t, r.mul, (a.e, &ra), (b.e, &rb), Some(r.semiring))?;
                let product = self.app2(r.mul, a.e, b.e);
                self.coeff_of(r, product, &res)
            }
            (ProdKind::Mul(a1, a2, a3), ProdKind::Const(_)) => left(self, a1, a2, a3),
            (ProdKind::Const(_), ProdKind::Mul(b1, b2, b3)) => right(self, b1, b2, b3),
            (ProdKind::Mul(xa, ea, a2), ProdKind::Mul(xb, eb, b2)) => {
                if xa.same(xb)
                    && let Some(Overlap::NonZero(e, p1)) = self.ring_overlap(r.nat(), ea, eb)?
                {
                    let (c, p2) = self.deep(|me| me.ring_mul_prod(r, a2, b2))?;
                    let p = self.rl(r, "mul_pp_pf_overlap", &[a2.e, b2.e, c.e, ea.e, eb.e, e.e, xa.e(), p1, p2]);
                    return Ok((self.ex_mul(r, xa.clone(), e, c), p));
                }
                if xa.cmp(xb).then_with(|| ea.cmp(eb)).is_lt() { left(self, xa, ea, a2) } else { right(self, xb, eb, b2) }
            }
        }
    }

    /// `evalMul₁`.
    fn ring_mul_one(&mut self, r: &Ring, a: &Prod, b: &Sum) -> R<(Sum, Expr)> {
        let SumKind::Add(b1, b2) = &*b.k else { return Ok((Self::ex_zero(r), self.rl(r, "mul_zero", &[a.e]))) };
        let (c1, p1) = self.ring_mul_prod(r, a, b1)?;
        let (c2, p2) = self.deep(|me| me.ring_mul_one(r, a, b2))?;
        let c1e = c1.e;
        let s = self.ex_to_sum(r, c1);
        let (d, pd) = self.ring_add(r, &s, &c2)?;
        let p = self.rl(r, "mul_add", &[a.e, b1.e, b2.e, c1e, c2.e, d.e, p1, p2, pd]);
        Ok((d, p))
    }

    /// `evalMul`.
    fn ring_mul(&mut self, r: &Ring, a: &Sum, b: &Sum) -> R<(Sum, Expr)> {
        let SumKind::Add(a1, a2) = &*a.k else { return Ok((Self::ex_zero(r), self.rl(r, "zero_mul", &[b.e]))) };
        let (c1, p1) = self.ring_mul_one(r, a1, b)?;
        let (c2, p2) = self.deep(|me| me.ring_mul(r, a2, b))?;
        let (d, pd) = self.ring_add(r, &c1, &c2)?;
        let p = self.rl(r, "add_mul", &[a1.e, a2.e, b.e, c1.e, c2.e, d.e, p1, p2, pd]);
        Ok((d, p))
    }

    // Negation and subtraction.

    /// A lemma about commutative rings, or about semifields, by the instance `inst`.
    fn rs(&mut self, r: &Ring, inst: Expr, name: &str, args: &[Expr]) -> Expr {
        let mut all = vec![r.t.ty, inst];
        all.extend(args);
        self.rc(name, &[r.t.u], &all)
    }

    /// `evalNegProd`.
    fn ring_neg_prod(&mut self, r: &Ring, a: &Prod) -> R<(Prod, Expr)> {
        self.ring_tick()?;
        let (Some(ring), Some(neg)) = (r.ring, r.neg) else { return self.nn_fail() };
        match &*a.k {
            ProdKind::Const(za) => {
                let ra = self.coeff_result(r, a.e, za)?;
                let inst = self.inst_path(r.t, "CommRing", ring, "Ring")?;
                // `RatCoeff.neg` writes `q(inferInstance)`, and the wrapper stays in the result.
                let class = self.mk_const_app("Ring", &[r.t.u], &[r.t.ty]);
                let sort = self.m.st().lv.succ(r.t.u);
                let inst = self.mk_const_app("inferInstance", &[sort], &[class, inst]);
                let res = self.nn_neg(r.t, neg, a.e, &ra, inst)?;
                let e = self.m.st().app(neg, a.e);
                self.coeff_of(r, e, &res)
            }
            ProdKind::Mul(a1, a2, a3) => {
                let (b, p) = self.deep(|me| me.ring_neg_prod(r, a3))?;
                let p = self.rs(r, ring, "neg_mul", &[a1.e(), a2.e, a3.e, b.e, p]);
                Ok((self.ex_mul(r, a1.clone(), a2.clone(), b), p))
            }
        }
    }

    /// `evalNeg`.
    fn ring_neg(&mut self, r: &Ring, a: &Sum) -> R<(Sum, Expr)> {
        let Some(ring) = r.ring else { return self.nn_fail() };
        let SumKind::Add(a1, a2) = &*a.k else { return Ok((Self::ex_zero(r), self.rs(r, ring, "neg_zero", &[]))) };
        let (b1, p1) = self.ring_neg_prod(r, a1)?;
        let (b2, p2) = self.deep(|me| me.ring_neg(r, a2))?;
        let p = self.rs(r, ring, "neg_add", &[a1.e, a2.e, b1.e, b2.e, p1, p2]);
        Ok((self.ex_add(r, b1, b2), p))
    }

    /// `evalSub`.
    fn ring_sub(&mut self, r: &Ring, a: &Sum, b: &Sum) -> R<(Sum, Expr)> {
        let Some(ring) = r.ring else { return self.nn_fail() };
        let (c, pc) = self.ring_neg(r, b)?;
        let (d, pd) = self.ring_add(r, a, &c)?;
        let p = self.rs(r, ring, "sub_pf", &[a.e, b.e, c.e, d.e, pc, pd]);
        Ok((d, p))
    }

    // Powers.

    /// `evalPowAtom`.
    fn ring_pow_atom(&mut self, r: &Ring, a: Base, b: &Prod) -> (Sum, Expr) {
        let ae = a.e();
        let c = self.ex_to_prod(r, a, b.clone());
        let refl = self.ring_refl(r, c.e);
        let p = self.rl(r, "pow_atom", &[ae, b.e, c.e, refl]);
        (self.ex_to_sum(r, c), p)
    }

    /// `ExProdNat.evalPos`: `0 < a`.
    fn ring_pos(&mut self, a: &Prod) -> Option<Expr> {
        match &*a.k {
            ProdKind::Const(_) => {
                let lit = self.last_arg(a.e);
                let h = self.refl_bool(true);
                Some(self.rc("const_pos", &[], &[lit, h]))
            }
            ProdKind::Mul(x, e, b) => {
                let Base::Sum(s) = x else { return None };
                let p1 = self.ring_pos_sum(s)?;
                let p2 = self.ring_pos(b)?;
                Some(self.rc("mul_exp_pos", &[], &[s.e, b.e, e.e, p1, p2]))
            }
        }
    }

    /// `ExSumNat.evalPos`.
    fn ring_pos_sum(&mut self, a: &Sum) -> Option<Expr> {
        let SumKind::Add(a1, a2) = &*a.k else { return None };
        if let Some(p) = self.ring_pos(a1) {
            return Some(self.rc("add_pos_left", &[], &[a1.e, a2.e, p]));
        }
        let p = self.ring_pos_sum(a2)?;
        Some(self.rc("add_pos_right", &[], &[a2.e, a1.e, p]))
    }

    fn last_arg(&self, e: Expr) -> Expr {
        match self.m.st_ref().get(e) {
            E::App(_, a) => a,
            _ => e,
        }
    }

    /// `evalPowNat`: `a ^ n` for a raw literal `n` that is not zero.
    fn ring_pow_nat(&mut self, r: &Ring, a: &Sum, n: Expr) -> R<(Sum, Expr)> {
        self.ring_tick()?;
        let v = self.lit_of(n);
        if v.is_one() {
            return Ok((a.clone(), self.rl(r, "pow_one", &[a.e])));
        }
        let m = self.m.mk_nat_big(&v >> 1u32);
        let (b, pb) = self.ring_pow_nat(r, a, m)?;
        let (c, pc) = self.ring_mul(r, &b, &b)?;
        if !v.bit(0) {
            let p = self.rl(r, "pow_bit0", &[a.e, b.e, c.e, m, pb, pc]);
            return Ok((c, p));
        }
        let (d, pd) = self.ring_mul(r, &c, a)?;
        let p = self.rl(r, "pow_bit1", &[a.e, b.e, c.e, m, d.e, pb, pc, pd]);
        Ok((d, p))
    }

    /// `rc.pow`: a coefficient to a power that is a number.
    fn ring_pow_coeff(&mut self, r: &Ring, a: &Prod, za: &Coeff, b: &Prod) -> R<Option<(Prod, Expr)>> {
        if !matches!(&*b.k, ProdKind::Const(_)) {
            return Ok(None);
        }
        let lit = self.last_arg(b.e);
        self.observing(|me| {
            let ra = me.coeff_result(r, a.e, za)?;
            let refl = me.nn("IsNat.raw_refl", &[], &[lit]);
            let res = me.nn_pow_core(r.t, r.pow, (a.e, &ra), (lit, lit, refl), r.semiring)?;
            let e = me.app2(r.pow, a.e, lit);
            me.coeff_of(r, e, &res)
        })
    }

    /// `evalPowProd`.
    fn ring_pow_prod(&mut self, r: &Ring, a: &Prod, b: &Prod) -> R<(Prod, Expr)> {
        self.ring_tick()?;
        match &*a.k {
            ProdKind::Const(za) => {
                if let Some(p) = self.ring_is_one(a) {
                    return Ok((a.clone(), self.rl(r, "one_pow", &[a.e, b.e, p])));
                }
                if let Some(done) = self.ring_pow_coeff(r, a, za, b)? {
                    return Ok(done);
                }
                // `evalPowProdAtom`.
                let s = self.ex_to_sum(r, a.clone());
                let c = self.ex_to_prod(r, Base::Sum(s), b.clone());
                let refl = self.ring_refl(r, c.e);
                let p = self.rl(r, "pow_prod_atom", &[a.e, b.e, c.e, refl]);
                Ok((c, p))
            }
            ProdKind::Mul(x, ea, a2) => {
                let (c1, p1) = self.ring_mul_prod(r.nat(), ea, b)?;
                let (c2, p2) = self.deep(|me| me.ring_pow_prod(r, a2, b))?;
                let c1e = c1.e;
                let c3 = self.ex_to_prod(r, x.clone(), c1);
                let p3 = self.ring_refl(r, c3.e);
                let (d, pd) = self.ring_mul_prod(r, &c3, &c2)?;
                let p = self.rl(r, "mul_pow_mul", &[a2.e, c2.e, ea.e, b.e, c1e, x.e(), c3.e, d.e, p1, p2, p3, pd]);
                Ok((d, p))
            }
        }
    }

    /// `extractCoeff`: `k`, `a'` and the proof of `a = a' * k`, for a monomial in `ℕ`.
    fn ring_extract(&mut self, nat: &Ring, a: &Prod) -> (Expr, Prod, Expr) {
        match &*a.k {
            ProdKind::Const(_) => {
                let k = self.last_arg(a.e);
                let one = Self::ex_one(nat);
                let refl = self.ring_refl(nat, one.e);
                let p = self.rc("coeff_one", &[], &[k, one.e, refl]);
                (k, one, p)
            }
            ProdKind::Mul(a1, a2, a3) => {
                let (k, c, p) = self.ring_extract(nat, a3);
                let p = self.rc("coeff_mul", &[], &[a3.e, c.e, k, a1.e(), a2.e, p]);
                (k, self.ex_mul(nat, a1.clone(), a2.clone(), c), p)
            }
        }
    }

    /// `evalPow₁`.
    fn ring_pow_one(&mut self, r: &Ring, a: &Sum, b: &Prod) -> R<(Sum, Expr)> {
        if let Some(p) = self.ring_is_one(b) {
            return Ok((a.clone(), self.rl(r, "pow_one_cast_of_isNat", &[a.e, b.e, p])));
        }
        match &*a.k {
            SumKind::Zero => Ok(match self.ring_pos(b) {
                Some(p) => (Self::ex_zero(r), self.rl(r, "zero_pow", &[b.e, p])),
                None => self.ring_pow_atom(r, Base::Sum(a.clone()), b),
            }),
            SumKind::Add(a1, rest) if matches!(&*rest.k, SumKind::Zero) => {
                let (c, p) = self.ring_pow_prod(r, a1, b)?;
                let p = self.rl(r, "single_pow", &[a1.e, c.e, b.e, p]);
                Ok((self.ex_to_sum(r, c), p))
            }
            SumKind::Add(..) => {
                let (k, c, pc) = self.ring_extract(r.nat(), b);
                if self.lit_of(k) <= num_bigint::BigUint::one() {
                    return Ok(self.ring_pow_atom(r, Base::Sum(a.clone()), b));
                }
                let (d, pd) = self.ring_pow_one(r, a, &c)?;
                let (e, pe) = self.ring_pow_nat(r, &d, k)?;
                let p = self.rl(r, "pow_nat", &[a.e, b.e, c.e, k, d.e, e.e, pc, pd, pe]);
                Ok((e, p))
            }
        }
    }

    /// `evalPow`.
    fn ring_pow(&mut self, r: &Ring, a: &Sum, b: &Sum) -> R<(Sum, Expr)> {
        let SumKind::Add(b1, b2) = &*b.k else {
            let one = Self::ex_one(r);
            let refl = self.ring_refl(r, one.e);
            let p = self.rl(r, "pow_zero", &[a.e, one.e, refl]);
            return Ok((self.ex_to_sum(r, one), p));
        };
        let (c1, p1) = self.ring_pow_one(r, a, b1)?;
        let (c2, p2) = self.ring_pow(r, a, b2)?;
        let (d, pd) = self.ring_mul(r, &c1, &c2)?;
        let p = self.rl(r, "pow_add", &[a.e, c1.e, c2.e, b1.e, b2.e, d.e, p1, p2, pd]);
        Ok((d, p))
    }

    // Atoms and inverses.

    /// `evalAtom`.
    fn ring_atom(&mut self, s: &mut Atoms, r: &Ring, e: Expr) -> R<(Sum, Expr)> {
        let (e2, proof) = self.eval_atom(s, e)?;
        let (i, a) = self.add_atom(s, e2)?;
        let one = Self::ex_one(r.nat());
        let (one_e, hone) = (one.e, self.ring_refl(r.nat(), one.e));
        let b = self.ex_to_prod(r, Base::Atom(i, a), one);
        let hb = self.ring_refl(r, b.e);
        let p = match proof {
            None => self.rl(r, "atom_pf", &[b.e, e, one_e, hone, hb]),
            Some(p) => self.rl(r, "atom_pf'", &[e, a, b.e, p, one_e, hone, hb]),
        };
        Ok((self.ex_to_sum(r, b), p))
    }

    /// `evalInvAtom`: `a⁻¹` as an atom, and the proof that it is equal to it.
    fn ring_inv_atom(&mut self, s: &mut Atoms, r: &Ring, a: Expr) -> R<(Base, Expr)> {
        let Some(inv) = r.inv else { return self.nn_fail() };
        let e = self.m.st().app(inv, a);
        let (i, b) = self.add_atom(s, e)?;
        let p = self.ring_refl(r, b);
        Ok((Base::Atom(i, b), p))
    }

    /// `ExProd.evalInv`.
    fn ring_inv_prod(&mut self, s: &mut Atoms, r: &Ring, a: &Prod) -> R<(Prod, Expr)> {
        self.ring_tick()?;
        let (Some(field), Some(inv)) = (r.field, r.inv) else { return self.nn_fail() };
        match &*a.k {
            ProdKind::Const(za) => {
                let ds = self.inst_path(r.t, "Semifield", field, "DivisionSemiring")?;
                let ia = self.m.st().app(inv, a.e);
                let found = self.observing(|me| {
                    let ra = me.coeff_result(r, a.e, za)?;
                    me.nn_inv(r.t, inv, a.e, &ra, ds, r.cz)
                })?;
                if let Some(res) = found {
                    return self.coeff_of(r, ia, &res);
                }
                let (c, pc) = self.ring_inv_atom(s, r, a.e)?;
                let one = Self::ex_one(r.nat());
                let (one_e, hone) = (one.e, self.ring_refl(r.nat(), one.e));
                let ce = c.e();
                let c2 = self.ex_to_prod(r, c, one);
                Ok((c2, self.rl(r, "toProd_pf", &[ia, ce, pc, one_e, hone])))
            }
            ProdKind::Mul(a1, a2, a3) => {
                let (b1, p1) = self.ring_inv_atom(s, r, a1.e())?;
                let (b3, p3) = self.deep(|me| me.ring_inv_prod(s, r, a3))?;
                let b1e = b1.e();
                let b1p = self.ex_to_prod(r, b1, a2.clone());
                let (c, pc) = self.ring_mul_prod(r, &b3, &b1p)?;
                let p = self.rs(r, field, "inv_mul", &[a1.e(), a2.e, a3.e, b1e, b3.e, c.e, p1, p3, pc]);
                Ok((c, p))
            }
        }
    }

    /// `ExSum.evalInv`.
    fn ring_inv(&mut self, s: &mut Atoms, r: &Ring, a: &Sum) -> R<(Sum, Expr)> {
        let (Some(field), Some(inv)) = (r.field, r.inv) else { return self.nn_fail() };
        match &*a.k {
            SumKind::Zero => Ok((Self::ex_zero(r), self.rs(r, field, "inv_zero", &[]))),
            SumKind::Add(a1, rest) if matches!(&*rest.k, SumKind::Zero) => {
                let (b, p) = self.ring_inv_prod(s, r, a1)?;
                let p = self.rs(r, field, "inv_single", &[a1.e, b.e, p]);
                Ok((self.ex_to_sum(r, b), p))
            }
            SumKind::Add(..) => {
                let (b, pb) = self.ring_inv_atom(s, r, a.e)?;
                let one = Self::ex_one(r.nat());
                let (one_e, hone) = (one.e, self.ring_refl(r.nat(), one.e));
                let (ia, be) = (self.m.st().app(inv, a.e), b.e());
                let c = self.ex_to_prod(r, b, one);
                let hb = self.ring_refl(r, c.e);
                let p = self.rl(r, "atom_pf'", &[ia, be, c.e, pb, one_e, hone, hb]);
                Ok((self.ex_to_sum(r, c), p))
            }
        }
    }

    /// `evalDiv`.
    fn ring_div(&mut self, s: &mut Atoms, r: &Ring, a: &Sum, b: &Sum) -> R<(Sum, Expr)> {
        let Some(field) = r.field else { return self.nn_fail() };
        let (c, pc) = self.ring_inv(s, r, b)?;
        let (d, pd) = self.ring_mul(r, a, &c)?;
        let p = self.rs(r, field, "div_pf", &[a.e, b.e, c.e, d.e, pc, pd]);
        Ok((d, p))
    }

    // Scalar multiplication.

    /// `rc.cast`: `y`, and the proof of `∀ a, x • a = y * a`, for `x : β`.
    fn ring_cast(&mut self, s: &mut Atoms, r: &Ring, x: Expr) -> R<(Sum, Expr)> {
        let bt = self.infer_ty(x)?;
        let bcs = self.nn_synth("CommSemiring", bt)?;
        let b = self.mk_ring(bt, bcs, Some(s.nat.clone()))?;
        let (vx, px) = self.ring_eval(s, &b, x)?;
        let us = [r.t.u];
        if self.m.is_def_eq(r.cs, bcs)? {
            let mul = self.inst_path(r.t, "CommSemiring", r.cs, "Mul")?;
            let p = self.mk_const_app("Mathlib.Tactic.Ring.smul_eq_mul", &us, &[r.t.ty, mul, x, vx.e, px]);
            return Ok((vx, p));
        }
        let head = {
            let ty = self.m.whnf_r(bt.ty)?;
            let st = self.m.st_ref();
            st.const_name(ty).map(|n| st.names.display(n).to_string())
        };
        match (head.as_deref(), r.ring) {
            (Some("Nat"), _) => {
                let (y, py) = self.ring_cast_sum(s, r, &vx, None)?;
                Ok((y.clone(), self.mk_const_app("Mathlib.Tactic.Ring.Nat.smul_eq_mul", &us, &[r.t.ty, r.cs, vx.e, x, y.e, py, px])))
            }
            (Some("Int"), Some(ring)) => {
                let (y, py) = self.ring_cast_sum(s, r, &vx, Some(ring))?;
                Ok((y.clone(), self.mk_const_app("Mathlib.Tactic.Ring.Int.smul_eq_mul", &us, &[r.t.ty, vx.e, x, y.e, ring, py, px])))
            }
            _ => self.nn_fail(),
        }
    }

    /// `Nat.cast e`, or `Int.cast e` in a ring.
    fn ring_cast_term(&mut self, r: &Ring, e: Expr, ring: Option<Expr>) -> R<Expr> {
        let us = [r.t.u];
        Ok(match ring {
            None => {
                let i = self.inst_path(r.t, "CommSemiring", r.cs, "NatCast")?;
                self.mk_const_app("Nat.cast", &us, &[r.t.ty, i, e])
            }
            Some(ring) => {
                let i = self.inst_path(r.t, "CommRing", ring, "IntCast")?;
                self.mk_const_app("Int.cast", &us, &[r.t.ty, i, e])
            }
        })
    }

    /// The lemma `natCast_…` or `intCast_…`.
    fn ring_cast_lemma(&mut self, r: &Ring, ring: Option<Expr>, name: &str, args: &[Expr]) -> Expr {
        let mut all = vec![r.t.ty, ring.unwrap_or(r.cs)];
        all.extend(args);
        let kind = if ring.is_some() { "int" } else { "nat" };
        self.mk_const_app(&format!("Mathlib.Tactic.Ring.{kind}Cast_{name}"), &[r.t.u], &all)
    }

    /// `ExSum.evalNatCast` and `ExSum.evalIntCast`.
    fn ring_cast_sum(&mut self, s: &mut Atoms, r: &Ring, a: &Sum, ring: Option<Expr>) -> R<(Sum, Expr)> {
        let SumKind::Add(a1, a2) = &*a.k else { return Ok((Self::ex_zero(r), self.ring_cast_lemma(r, ring, "zero", &[]))) };
        let (b1, p1) = self.ring_cast_prod(s, r, a1, ring)?;
        let (b2, p2) = self.deep(|me| me.ring_cast_sum(s, r, a2, ring))?;
        let p = self.ring_cast_lemma(r, ring, "add", &[b1.e, b2.e, a1.e, a2.e, p1, p2]);
        Ok((self.ex_add(r, b1, b2), p))
    }

    /// `ExProd.evalNatCast` and `ExProd.evalIntCast`.
    fn ring_cast_prod(&mut self, s: &mut Atoms, r: &Ring, a: &Prod, ring: Option<Expr>) -> R<(Prod, Expr)> {
        match &*a.k {
            ProdKind::Const(c) => {
                let n = self.last_arg(a.e);
                let us = [r.t.u];
                if c.value.num.is_negative() {
                    let Some(ring) = ring else { return self.nn_fail() };
                    let inst = self.inst_path(r.t, "CommRing", ring, "Ring")?;
                    let e = self.mk_const_app("Int.rawCast", &us, &[r.t.ty, inst, n]);
                    let m = self.last_arg(n);
                    let p = self.mk_const_app("Mathlib.Tactic.Ring.intCast_negOfNat_Int", &us, &[r.t.ty, ring, m]);
                    return Ok((Self::ex_const(e, c.clone()), p));
                }
                let inst = self.inst_path(r.t, "CommSemiring", r.cs, "AddMonoidWithOne")?;
                let e = self.mk_const_app("Nat.rawCast", &us, &[r.t.ty, inst, n]);
                let p = match ring {
                    None => self.mk_const_app("Mathlib.Tactic.Ring.natCast_nat", &us, &[r.t.ty, r.cs, n]),
                    Some(ring) => self.mk_const_app("Mathlib.Tactic.Ring.natCast_int", &us, &[r.t.ty, ring, n]),
                };
                Ok((Self::ex_const(e, c.clone()), p))
            }
            ProdKind::Mul(x, e, a3) => {
                let (b1, p1) = match x {
                    Base::Atom(_, atom) => {
                        let e = self.ring_cast_term(r, *atom, ring)?;
                        let (i, b) = self.add_atom(s, e)?;
                        let p = self.ring_refl(r, b);
                        (Base::Atom(i, b), p)
                    }
                    Base::Sum(x) => {
                        let (b, p) = self.ring_cast_sum(s, r, x, ring)?;
                        (Base::Sum(b), p)
                    }
                };
                let (b3, p3) = self.deep(|me| me.ring_cast_prod(s, r, a3, ring))?;
                let p = self.ring_cast_lemma(r, ring, "mul", &[b1.e(), b3.e, x.e(), a3.e, e.e, p1, p3]);
                Ok((self.ex_mul(r, b1, e.clone(), b3), p))
            }
        }
    }

    // The evaluation.

    /// `eval`.
    fn ring_eval(&mut self, s: &mut Atoms, r: &Ring, e: Expr) -> R<(Sum, Expr)> {
        self.with_inc_rec_depth(|me| me.ring_eval_core(s, r, e))
    }

    fn ring_eval_core(&mut self, s: &mut Atoms, r: &Ring, e: Expr) -> R<(Sum, Expr)> {
        self.ring_tick()?;
        if let Some((op, args)) = self.ring_view(r, e)? {
            match (op, args) {
                ("add" | "mul" | "sub" | "div", [a, b]) => {
                    let (va, pa) = self.ring_eval(s, r, a)?;
                    let (vb, pb) = self.ring_eval(s, r, b)?;
                    let (inst, (c, p)) = match op {
                        "add" => (r.cs, self.ring_add(r, &va, &vb)?),
                        "mul" => (r.cs, self.ring_mul(r, &va, &vb)?),
                        "sub" => (r.ring.expect("a subtraction of a ring"), self.ring_sub(r, &va, &vb)?),
                        _ => (r.field.expect("a division of a semifield"), self.ring_div(s, r, &va, &vb)?),
                    };
                    let p = self.rs(r, inst, &format!("{op}_congr"), &[a, va.e, b, vb.e, c.e, pa, pb, p]);
                    return Ok((c, p));
                }
                ("pow", [a, b]) => {
                    let (va, pa) = self.ring_eval(s, r, a)?;
                    let nat = s.nat.clone();
                    let (vb, pb) = self.ring_eval(s, &nat, b)?;
                    let (c, p) = self.ring_pow(r, &va, &vb)?;
                    let p = self.rl(r, "pow_congr", &[a, va.e, c.e, b, vb.e, pa, pb, p]);
                    return Ok((c, p));
                }
                ("neg" | "inv", [_, a]) => {
                    let (va, pa) = self.ring_eval(s, r, a)?;
                    let (inst, (b, p)) = match op {
                        "neg" => (r.ring.expect("a negation of a ring"), self.ring_neg(r, &va)?),
                        _ => (r.field.expect("an inverse of a semifield"), self.ring_inv(s, r, &va)?),
                    };
                    let p = self.rs(r, inst, &format!("{op}_congr"), &[a, va.e, b.e, pa, p]);
                    return Ok((b, p));
                }
                (_, [x, a]) => {
                    let done = self.observing(|me| {
                        let (vb, pb) = me.ring_eval(s, r, a)?;
                        let (vt, pt) = me.ring_cast(s, r, x)?;
                        let (c, pc) = me.ring_mul(r, &vt, &vb)?;
                        let bt = me.infer_ty(x)?;
                        let smul = me.smul_inst(e)?;
                        let p = me.rc("smul_congr", &[bt.u, r.t.u], &[bt.ty, r.t.ty, r.cs, smul, x, a, vb.e, vt.e, c.e, pb, pt, pc]);
                        Ok((c, p))
                    })?;
                    if let Some(done) = done {
                        return Ok(done);
                    }
                }
            }
        }
        match self.observing(|me| me.ring_derive(r, e))? {
            Some(done) => Ok(done),
            None => self.ring_atom(s, r, e),
        }
    }

    /// The operation of the ring that `e` is an application of, with its arguments (the one of a unary operation
    /// second).
    fn ring_view(&mut self, r: &Ring, e: Expr) -> R<Option<(&'static str, [Expr; 2])>> {
        let e = self.m.whnf_r(e)?;
        let (f, args) = {
            let (f, args) = self.m.st_ref().app_args(e);
            (f, args.to_vec())
        };
        let head = {
            let st = self.m.st_ref();
            st.const_name(f).map(|n| st.names.display(n).to_string())
        };
        let (op, want, arity) = match head.as_deref() {
            Some("HAdd.hAdd" | "Add.add") => ("add", Some(r.add), 2),
            Some("HMul.hMul" | "Mul.mul") => ("mul", Some(r.mul), 2),
            Some("HPow.hPow" | "Pow.pow") => ("pow", Some(r.pow), 2),
            Some("HSMul.hSMul" | "SMul.smul") => ("smul", None, 2),
            Some("Neg.neg") if r.neg.is_some() => ("neg", r.neg, 1),
            Some("HSub.hSub" | "Sub.sub") if r.sub.is_some() => ("sub", r.sub, 2),
            Some("Inv.inv") if r.inv.is_some() => ("inv", r.inv, 1),
            Some("HDiv.hDiv" | "Div.div") if r.div.is_some() => ("div", r.div, 2),
            _ => return Ok(None),
        };
        if args.len() < arity {
            return Ok(None);
        }
        let k = args.len() - arity;
        let last = [args[args.len().saturating_sub(2)], args[args.len() - 1]];
        if let Some(want) = want {
            let f = self.m.st().apps(f, &args[..k]);
            if f != want && !self.with_new_mctx_depth(|me| me.m.is_def_eq(f, want))? {
                return Ok(None);
            }
        }
        Ok(Some((op, last)))
    }

    /// The instance of `SMul` of a scalar multiplication `HSMul.hSMul R α α (instHSMul R α inst) r a`.
    fn smul_inst(&mut self, e: Expr) -> R<Expr> {
        let e = self.m.whnf_r(e)?;
        let (f, args) = {
            let (f, args) = self.m.st_ref().app_args(e);
            (f, args.to_vec())
        };
        let head = {
            let st = self.m.st_ref();
            st.const_name(f).map(|n| st.names.display(n).to_string())
        };
        match (head.as_deref(), args.as_slice()) {
            (Some("SMul.smul"), &[_, _, inst, ..]) => Ok(inst),
            (Some("HSMul.hSMul"), &[_, _, _, inst, ..]) => {
                let inst = self.m.whnf_r(inst)?;
                let (f, args) = self.m.st_ref().app_args(inst);
                match (self.m.st_ref().const_name(f), args.last()) {
                    (Some(n), Some(&i)) if self.m.st_ref().names.display(n) == "instHSMul" => Ok(i),
                    _ => self.nn_fail(),
                }
            }
            _ => self.nn_fail(),
        }
    }

    /// A step of a recursion along a polynomial.
    fn deep<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        f(self)
    }

    /// `proveEq`: the goal `g`, an equation in a commutative semiring.
    pub(in crate::elab) fn ring_prove_eq(&mut self, s: &mut Atoms, g: u32) -> R<()> {
        let ty = self.m.mdecl(g).ty;
        let ty = self.m.instantiate_mvars(ty);
        let ty = self.m.whnf_r(ty)?;
        let args = {
            let st = self.m.st_ref();
            let (f, args) = st.app_args(ty);
            (st.const_name(f) == Some(self.m.k().eq)).then(|| args.to_vec())
        };
        let Some(&[alpha, a, b]) = args.as_deref() else { return err("ring failed: not an equality") };
        let sort = self.m.infer(alpha)?;
        let sort = self.m.whnf(sort)?;
        let E::Sort(l) = self.m.st_ref().get(sort) else { return self.nn_fail() };
        let l = self.m.instantiate_level(l);
        let Some(u) = self.level_dec(l) else { return err("not a type") };
        let t = Ty { u, ty: alpha };
        let goal = self.mk_const_app("CommSemiring", &[u], &[alpha]);
        let Some(cs) = self.nn_synth_ty(goal)? else {
            // `CSLift`: `ℕ+` through `ℕ`.
            let head = self.m.whnf_r(alpha)?;
            let st = self.m.st_ref();
            if st.const_name(head).is_some_and(|n| st.names.display(n) == "PNat") {
                return Err(unsupported("`ring` in a type that is lifted to a semiring".to_string()));
            }
            return err("failed to synthesize a commutative semiring");
        };
        let nat = s.nat.clone();
        let r = self.mk_ring(t, cs, Some(nat))?;
        let (va, pa) = self.ring_eval(s, &r, a)?;
        let (vb, pb) = self.ring_eval(s, &r, b)?;
        if !va.same(&vb) {
            return err("ring failed, ring expressions not equal");
        }
        let one = self.m.st().lv.succ(u);
        let p = self.mk_const_app("Mathlib.Tactic.Ring.of_eq", &[one], &[alpha, a, b, va.e, pa, pb]);
        self.m.assign(g, p);
        Ok(())
    }

    /// `ring1` and `ring1!`.
    pub(in crate::elab) fn tac_ring1(&mut self, bang: bool, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let mut s = self.atoms(if bang { Transparency::Default } else { Transparency::Reducible })?;
        self.ring_prove_eq(&mut s, g)?;
        goals.remove(0);
        Ok(())
    }
}
