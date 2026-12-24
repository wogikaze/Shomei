//! Mathlib's `match_scalars` and `module` (`Mathlib/Tactic/Module.lean`), as Shomei's own: the sides of an equation in
//! a module as sums of multiples of atoms, `NF.eval [(a, x), …]`, and an equation of scalars for each atom.

use super::Elab;
use super::norm_num::Ty;
use super::ring::Atoms;
use super::simp::{SimpCfg, SimpCtx};
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::level::LevelStore;
use crate::meta::{MKind, R, Transparency, err};
use num_bigint::BigInt;
use num_traits::One;

const ACM: &str = "AddCommMonoid";
const ACG: &str = "AddCommGroup";

/// The module: its type, and `AddCommMonoid M`.
#[derive(Clone, Copy)]
struct Space {
    t: Ty,
    acm: Expr,
}

/// A semiring of scalars: the type, `Semiring R` and `Module R M`.
#[derive(Clone, Copy)]
struct Scalars {
    t: Ty,
    semiring: Expr,
    module: Expr,
}

/// An entry of a `qNF`: the scalar, the atom and its index.
#[derive(Clone, Copy)]
struct Term {
    a: Expr,
    x: Expr,
    k: usize,
}

/// What `parse` makes of `x`: `x = NF.eval l`.
struct Parsed {
    r: Scalars,
    l: Vec<Term>,
    pf: Expr,
}

/// What `matchRings` lifts to the scalars `r`: the lists, each with the proof that its value is what it was, and the
/// scalar, with the proof that it acts as it did.
struct Lifted {
    r: Scalars,
    l1: (Vec<Term>, Expr),
    l2: (Vec<Term>, Expr),
    s: Option<(Expr, Expr)>,
}

/// What a term is to `parse`.
enum Shape {
    Add(Expr, Expr),
    Sub(Expr, Expr),
    Neg(Expr),
    /// The type of the scalar, the scalar and the vector.
    Smul(Ty, Expr, Expr),
    Zero,
    Atom,
}

impl<C: Core> Elab<C> {
    /// A lemma of `Mathlib.Tactic.Module.NF`, at the types `ts`.
    fn mo(&mut self, name: &str, ts: &[Ty], args: &[Expr]) -> Expr {
        let us: Vec<_> = ts.iter().map(|t| t.u).collect();
        let all: Vec<_> = ts.iter().map(|t| t.ty).chain(args.iter().copied()).collect();
        self.mk_const_app(&format!("Mathlib.Tactic.Module.NF.{name}"), &us, &all)
    }

    /// `Module R M`.
    fn mo_module_goal(&mut self, m: &Space, t: Ty, semiring: Expr) -> Expr {
        self.mk_const_app("Module", &[t.u, m.t.u], &[t.ty, m.t.ty, semiring, m.acm])
    }

    /// `synthInstanceQ`.
    fn mo_synth(&mut self, goal: Expr) -> R<Expr> {
        match self.nn_synth_ty(goal)? {
            Some(i) => Ok(i),
            None => err("failed to synthesize an instance"),
        }
    }

    /// `ℕ`, which every module is one over.
    fn mo_nat(&mut self, m: &Space) -> Scalars {
        let t = Ty { u: LevelStore::ZERO, ty: self.mk_const_app("Nat", &[], &[]) };
        let semiring = self.mk_const_app("Nat.instSemiring", &[], &[]);
        let module = self.mk_const_app("AddCommMonoid.toNatModule", &[m.t.u], &[m.t.ty, m.acm]);
        Scalars { t, semiring, module }
    }

    fn mo_int(&mut self, m: &Space) -> R<Scalars> {
        let t = Ty { u: LevelStore::ZERO, ty: self.mk_const_app("Int", &[], &[]) };
        let semiring = self.mk_const_app("Int.instSemiring", &[], &[]);
        let goal = self.mo_module_goal(m, t, semiring);
        Ok(Scalars { t, semiring, module: self.mo_synth(goal)? })
    }

    /// `DistribMulAction R M` of `Module R M`, with the monoids it is about.
    fn mo_action(&mut self, m: &Space, r: &Scalars) -> R<(Expr, Expr, Expr)> {
        let us = [r.t.u, m.t.u];
        let monoid = self.mk_const_app("Semiring.toMonoid", &[r.t.u], &[r.t.ty, r.semiring]);
        let am = self.inst_path(m.t, ACM, m.acm, "AddMonoid")?;
        Ok((monoid, am, self.mk_const_app("Module.toDistribMulAction", &us, &[r.t.ty, m.t.ty, r.semiring, m.acm, r.module])))
    }

    /// `SMul R M`.
    fn mo_smul(&mut self, m: &Space, r: &Scalars) -> R<Expr> {
        let us = [r.t.u, m.t.u];
        let (monoid, am, action) = self.mo_action(m, r)?;
        let (r, m) = (r.t.ty, m.t);
        let azc = self.inst_path(m, "AddMonoid", am, "AddZeroClass")?;
        let zero = self.inst_path(m, "AddMonoid", am, "Zero")?;
        let i = self.mk_const_app("DistribMulAction.toDistribSMul", &us, &[r, m.ty, monoid, am, action]);
        let i = self.mk_const_app("DistribSMul.toSMulZeroClass", &us, &[r, m.ty, azc, i]);
        Ok(self.mk_const_app("SMulZeroClass.toSMul", &us, &[r, m.ty, zero, i]))
    }

    /// `s • x` by `smul : SMul R M`.
    fn mo_smul_app(&mut self, m: &Space, t: Ty, smul: Expr, s: Expr, x: Expr) -> Expr {
        let i = self.mk_const_app("instHSMul", &[t.u, m.t.u], &[t.ty, m.t.ty, smul]);
        self.mk_const_app("HSMul.hSMul", &[t.u, m.t.u, m.t.u], &[t.ty, m.t.ty, m.t.ty, i, s, x])
    }

    fn mo_pair(&mut self, m: &Space, r: &Scalars, a: Expr, x: Expr) -> Expr {
        self.mk_const_app("Prod.mk", &[r.t.u, m.t.u], &[r.t.ty, m.t.ty, a, x])
    }

    /// `qNF.toNF`.
    fn mo_list(&mut self, m: &Space, r: &Scalars, l: &[Term]) -> Expr {
        let u = self.m.st().lv.max(r.t.u, m.t.u);
        let pair = self.mk_const_app("Prod", &[r.t.u, m.t.u], &[r.t.ty, m.t.ty]);
        let nil = self.mk_const_app("List.nil", &[u], &[pair]);
        l.iter().rev().fold(nil, |rest, t| {
            let p = self.mo_pair(m, r, t.a, t.x);
            self.mo("cons", &[r.t, m.t], &[p, rest])
        })
    }

    /// `NF.eval l`.
    fn mo_eval(&mut self, m: &Space, r: &Scalars, l: &[Term]) -> R<Expr> {
        let (add, zero) = (self.inst_path(m.t, ACM, m.acm, "Add")?, self.inst_path(m.t, ACM, m.acm, "Zero")?);
        let (smul, l) = (self.mo_smul(m, r)?, self.mo_list(m, r, l));
        Ok(self.mo("eval", &[r.t, m.t], &[add, zero, smul, l]))
    }

    fn mo_same(&mut self, m: &Space, r: &Scalars, l: Vec<Term>) -> R<(Vec<Term>, Expr)> {
        let e = self.mo_eval(m, r, &l)?;
        let p = self.mk_eq_refl(e)?;
        Ok((l, p))
    }

    /// `qNF.onScalar`.
    fn mo_on_scalar(&mut self, f: Expr, l: &[Term]) -> Vec<Term> {
        l.iter().map(|t| Term { a: self.m.st().app(f, t.a), ..*t }).collect()
    }

    /// `Neg.neg` of `Ring R`.
    fn mo_neg(&mut self, t: Ty, ring: Expr) -> R<Expr> {
        let i = self.inst_path(t, "Ring", ring, "Neg")?;
        Ok(self.mk_const_app("Neg.neg", &[t.u], &[t.ty, i]))
    }

    /// `(0 : R)` of `Semiring R`.
    fn mo_zero(&mut self, r: &Scalars) -> R<Expr> {
        let i = self.inst_path(r.t, "Semiring", r.semiring, "Zero")?;
        let lit = self.m.st().nat_lit(0);
        let i = self.mk_const_app("Zero.toOfNat0", &[r.t.u], &[r.t.ty, i]);
        Ok(self.mk_const_app("OfNat.ofNat", &[r.t.u], &[r.t.ty, lit, i]))
    }

    /// `qNF.add` and `qNF.mkAddProof`.
    fn mo_add(&mut self, m: &Space, r: &Scalars, l1: &[Term], l2: &[Term]) -> R<(Vec<Term>, Expr)> {
        self.with_inc_rec_depth(|me| {
            let ts = [r.t, m.t];
            let ((t1, s1), (t2, s2)) = match (l1.split_first(), l2.split_first()) {
                (None, _) | (_, None) => {
                    let (name, l) = if l1.is_empty() { ("zero_add", l2) } else { ("add_zero", l1) };
                    let e = me.mo_eval(m, r, l)?;
                    let i = me.inst_path(m.t, ACM, m.acm, "AddZeroClass")?;
                    return Ok((l.to_vec(), me.mk_const_app(name, &[m.t.u], &[m.t.ty, i, e])));
                }
                (Some(a), Some(b)) => (a, b),
            };
            let (first, name, lead, (rest, h), tails) = if t1.k < t2.k {
                let (am, smul) = (me.inst_path(m.t, ACM, m.acm, "AddMonoid")?, me.mo_smul(m, r)?);
                let (p1, p2) = (me.mo_pair(m, r, t1.a, t1.x), me.mo_pair(m, r, t2.a, t2.x));
                (*t1, "add_eq_eval₁", vec![am, smul, p1, p2], me.mo_add(m, r, s1, l2)?, (s1, s2))
            } else if t1.k == t2.k {
                let add = me.hop(r.t, "HAdd.hAdd", "instHAdd", "Add", "Semiring", r.semiring)?;
                let a = me.m.st().apps(add, &[t1.a, t2.a]);
                let lead = vec![r.semiring, m.acm, r.module, t1.a, t2.a, t1.x];
                (Term { a, ..*t1 }, "add_eq_eval₂", lead, me.mo_add(m, r, s1, s2)?, (s1, s2))
            } else {
                let (p1, p2) = (me.mo_pair(m, r, t1.a, t1.x), me.mo_pair(m, r, t2.a, t2.x));
                (*t2, "add_eq_eval₃", vec![r.semiring, m.acm, r.module, p1, p2], me.mo_add(m, r, l1, s2)?, (s1, s2))
            };
            Ok(me.mo_step(m, r, &ts, first, name, lead, (rest, h), tails))
        })
    }

    /// A step of `mkAddProof` and `mkSubProof`: `first` before what the rest gave.
    #[allow(clippy::too_many_arguments)]
    fn mo_step(&mut self, m: &Space, r: &Scalars, ts: &[Ty], first: Term, name: &str, lead: Vec<Expr>, (rest, h): (Vec<Term>, Expr), tails: (&[Term], &[Term])) -> (Vec<Term>, Expr) {
        let (a, b, c) = (self.mo_list(m, r, tails.0), self.mo_list(m, r, tails.1), self.mo_list(m, r, &rest));
        let args = [&lead[..], &[a, b, c, h]].concat();
        let p = self.mo(name, ts, &args);
        let mut l = Vec::with_capacity(rest.len() + 1);
        l.push(first);
        l.extend(rest);
        (l, p)
    }

    /// `qNF.sub` and `qNF.mkSubProof`, by `Ring R` and `AddCommGroup M`.
    fn mo_sub(&mut self, m: &Space, r: &Scalars, ring: Expr, acg: Expr, l1: &[Term], l2: &[Term]) -> R<(Vec<Term>, Expr)> {
        self.with_inc_rec_depth(|me| {
            let ts = [r.t, m.t];
            let ((t1, s1), (t2, s2)) = match (l1.split_first(), l2.split_first()) {
                (None, _) => {
                    let (neg, l) = (me.mo_neg(r.t, ring)?, me.mo_list(m, r, l2));
                    let p = me.mo("zero_sub_eq_eval", &ts, &[acg, ring, r.module, l]);
                    return Ok((me.mo_on_scalar(neg, l2), p));
                }
                (_, None) => {
                    let (e, i) = (me.mo_eval(m, r, l1)?, me.inst_path(m.t, ACG, acg, "SubNegZeroMonoid")?);
                    return Ok((l1.to_vec(), me.mk_const_app("sub_zero", &[m.t.u], &[m.t.ty, i, e])));
                }
                (Some(a), Some(b)) => (a, b),
            };
            let (first, name, lead, rest) = if t1.k < t2.k {
                let (ag, smul) = (me.inst_path(m.t, ACG, acg, "AddGroup")?, me.mo_smul(m, r)?);
                let (p1, p2) = (me.mo_pair(m, r, t1.a, t1.x), me.mo_pair(m, r, t2.a, t2.x));
                (*t1, "sub_eq_eval₁", vec![smul, ag, p1, p2], me.mo_sub(m, r, ring, acg, s1, l2)?)
            } else if t1.k == t2.k {
                let sub = me.hop(r.t, "HSub.hSub", "instHSub", "Sub", "Ring", ring)?;
                let a = me.m.st().apps(sub, &[t1.a, t2.a]);
                let lead = vec![ring, acg, r.module, t1.a, t2.a, t1.x];
                (Term { a, ..*t1 }, "sub_eq_eval₂", lead, me.mo_sub(m, r, ring, acg, s1, s2)?)
            } else {
                let neg = me.mo_neg(r.t, ring)?;
                let a = me.m.st().app(neg, t2.a);
                let (p1, p2) = (me.mo_pair(m, r, t1.a, t1.x), me.mo_pair(m, r, t2.a, t2.x));
                (Term { a, ..*t2 }, "sub_eq_eval₃", vec![ring, acg, r.module, p1, p2], me.mo_sub(m, r, ring, acg, l1, s2)?)
            };
            Ok(me.mo_step(m, r, &ts, first, name, lead, rest, (s1, s2)))
        })
    }

    /// `CommSemiring R`, `Algebra R S` and `IsScalarTower R S M`: `S` is an `R`-algebra.
    fn mo_algebra(&mut self, m: &Space, r: &Scalars, s: &Scalars) -> R<[Expr; 3]> {
        let comm = self.nn_synth("CommSemiring", r.t)?;
        let us = [r.t.u, s.t.u];
        let algebra = self.mk_const_app("Algebra", &us, &[r.t.ty, s.t.ty, comm, s.semiring]);
        let algebra = self.mo_synth(algebra)?;
        let rs = self.mk_const_app("Algebra.toSMul", &us, &[r.t.ty, s.t.ty, comm, s.semiring, algebra]);
        let (sm, rm) = (self.mo_smul(m, s)?, self.mo_smul(m, r)?);
        let tower = self.mk_const_app("IsScalarTower", &[r.t.u, s.t.u, m.t.u], &[r.t.ty, s.t.ty, m.t.ty, rs, sm, rm]);
        Ok([comm, algebra, self.mo_synth(tower)?])
    }

    /// `algebraMap R S`, as a function; `back` when `R` is the second ring of `matchRings`, whose quotations have the
    /// level of the first one first.
    fn mo_algebra_map(&mut self, r: &Scalars, s: &Scalars, back: bool, comm: Expr, algebra: Expr) -> R<Expr> {
        let us = [r.t.u, s.t.u];
        let (rt, st) = (r.t.ty, s.t.ty);
        let nr = self.inst_path(r.t, "CommSemiring", comm, "Semiring")?;
        let nr = self.mk_const_app("Semiring.toNonAssocSemiring", &[r.t.u], &[rt, nr]);
        let ns = self.mk_const_app("Semiring.toNonAssocSemiring", &[s.t.u], &[st, s.semiring]);
        let hom = self.mk_const_app("RingHom", &us, &[rt, st, nr, ns]);
        let f = self.mk_const_app("Algebra.algebraMap", &us, &[rt, st, comm, s.semiring, algebra]);
        let fun_like = self.mk_const_app("RingHom.instFunLike", &us, &[rt, st, nr, ns]);
        let x = self.m.n("x");
        let family = self.m.st().lam(x, crate::expr::BI::Default, rt, st);
        let (ur, us) = (self.m.st().lv.succ(r.t.u), self.m.st().lv.succ(s.t.u));
        let (u1, u2) = if back { (us, ur) } else { (ur, us) };
        // As it is written: `max 1 1` stays.
        let uh = self.m.st().lv.max_raw(u1, u2);
        Ok(self.mk_const_app("DFunLike.coe", &[uh, ur, us], &[hom, rt, family, fun_like, f]))
    }

    /// `l`, over `r`, with its scalars in the algebra `s`, and that its value is what it was.
    fn mo_lift(&mut self, m: &Space, r: &Scalars, s: &Scalars, l: &[Term], back: bool, [comm, algebra, tower]: [Expr; 3]) -> R<(Vec<Term>, Expr)> {
        let map = self.mo_algebra_map(r, s, back, comm, algebra)?;
        let new = self.mo_on_scalar(map, l);
        let (monoid, am, action) = self.mo_action(m, s)?;
        let action = self.mk_const_app("DistribMulAction.toMulAction", &[s.t.u, m.t.u], &[s.t.ty, m.t.ty, monoid, am, action]);
        let (smul, l) = (self.mo_smul(m, r)?, self.mo_list(m, r, l));
        let p = self.mo("eval_algebraMap", &[r.t, s.t, m.t], &[comm, s.semiring, algebra, am, smul, action, tower, l]);
        Ok((new, p))
    }

    /// `qNF.matchRings`: `l1` over `r1`, `l2` over `r2` and the scalar `s` of `r2` that acts on `s.1`, over the bigger
    /// of the two.
    fn mo_match(&mut self, m: &Space, r1: &Scalars, r2: &Scalars, l1: Vec<Term>, l2: Vec<Term>, s: Option<(Expr, Expr)>) -> R<Lifted> {
        let refl = |me: &mut Self, r: &Scalars| -> R<Option<(Expr, Expr)>> {
            let Some((a, x)) = s else { return Ok(None) };
            let smul = me.mo_smul(m, r)?;
            let e = me.mo_smul_app(m, r.t, smul, a, x);
            Ok(Some((a, me.mk_eq_refl(e)?)))
        };
        if self.at_transparency(Transparency::Reducible, |me| me.m.is_def_eq(r1.t.ty, r2.t.ty))? {
            let s = refl(self, r2)?;
            // The proofs are about the lists where they were.
            return Ok(Lifted { r: *r1, l1: self.mo_same(m, r1, l1)?, l2: self.mo_same(m, r2, l2)?, s });
        }
        if let Some(i) = self.caught(|me| me.mo_algebra(m, r1, r2))? {
            let s = refl(self, r2)?;
            return Ok(Lifted { r: *r2, l1: self.mo_lift(m, r1, r2, &l1, false, i)?, l2: self.mo_same(m, r2, l2)?, s });
        }
        let Some(i) = self.caught(|me| me.mo_algebra(m, r2, r1))? else {
            return err("match_scalars failed: neither of the scalar rings is an algebra over the other");
        };
        let s = match s {
            None => None,
            Some((a, x)) => {
                let [comm, algebra, tower] = i;
                let map = self.mo_algebra_map(r2, r1, true, comm, algebra)?;
                let (monoid, am, action) = self.mo_action(m, r1)?;
                let action = self.mk_const_app("DistribMulAction.toMulAction", &[r1.t.u, m.t.u], &[r1.t.ty, m.t.ty, monoid, am, action]);
                let smul = self.mo_smul(m, r2)?;
                let us = [r2.t.u, r1.t.u, m.t.u];
                let args = [r2.t.ty, r1.t.ty, m.t.ty, comm, r1.semiring, algebra, action, smul, tower, a, x];
                let p = self.mk_const_app("IsScalarTower.algebraMap_smul", &us, &args);
                Some((self.m.st().app(map, a), p))
            }
        };
        Ok(Lifted { r: *r1, l1: self.mo_same(m, r1, l1)?, l2: self.mo_lift(m, r2, r1, &l2, true, i)?, s })
    }

    /// `~q(pat) ← e`: up to reducible definitions.
    fn mo_unify(&mut self, pat: Expr, e: Expr) -> R<bool> {
        self.at_transparency(Transparency::Reducible, |me| me.m.is_def_eq(pat, e))
    }

    /// The patterns of `parse`, in its order.
    fn mo_shape(&mut self, m: &Space, e: Expr) -> R<Shape> {
        let (u, ty) = (m.t.u, m.t.ty);
        let (a, b) = (self.m.new_mvar(ty, MKind::Natural), self.m.new_mvar(ty, MKind::Natural));
        let add = self.hop(m.t, "HAdd.hAdd", "instHAdd", "Add", ACM, m.acm)?;
        let pat = self.m.st().apps(add, &[a, b]);
        if self.mo_unify(pat, e)? {
            return Ok(Shape::Add(self.m.instantiate_mvars(a), self.m.instantiate_mvars(b)));
        }
        let sub = self.mk_const_app("Sub", &[u], &[ty]);
        let i = self.m.new_mvar(sub, MKind::Natural);
        let i = self.mk_const_app("instHSub", &[u], &[ty, i]);
        let pat = self.mk_const_app("HSub.hSub", &[u, u, u], &[ty, ty, ty, i, a, b]);
        if self.mo_unify(pat, e)? {
            return Ok(Shape::Sub(self.m.instantiate_mvars(a), self.m.instantiate_mvars(b)));
        }
        let neg = self.mk_const_app("Neg", &[u], &[ty]);
        let i = self.m.new_mvar(neg, MKind::Natural);
        let pat = self.mk_const_app("Neg.neg", &[u], &[ty, i, a]);
        if self.mo_unify(pat, e)? {
            return Ok(Shape::Neg(self.m.instantiate_mvars(a)));
        }
        let us = self.m.new_lmvar();
        let sort = {
            let s = self.m.st().lv.succ(us);
            self.m.st().sort(s)
        };
        let s = self.m.new_mvar(sort, MKind::Natural);
        let smul = self.mk_const_app("SMul", &[us, u], &[s, ty]);
        let i = self.m.new_mvar(smul, MKind::Natural);
        let k = self.m.new_mvar(s, MKind::Natural);
        let i = self.mk_const_app("instHSMul", &[us, u], &[s, ty, i]);
        let pat = self.mk_const_app("HSMul.hSMul", &[us, u, u], &[s, ty, ty, i, k, a]);
        if self.mo_unify(pat, e)? {
            let t = Ty { u: self.m.instantiate_level(us), ty: self.m.instantiate_mvars(s) };
            return Ok(Shape::Smul(t, self.m.instantiate_mvars(k), self.m.instantiate_mvars(a)));
        }
        let i = self.inst_path(m.t, ACM, m.acm, "Zero")?;
        let i = self.mk_const_app("Zero.toOfNat0", &[u], &[ty, i]);
        let lit = self.m.st().nat_lit(0);
        let pat = self.mk_const_app("OfNat.ofNat", &[u], &[ty, lit, i]);
        Ok(if self.mo_unify(pat, e)? { Shape::Zero } else { Shape::Atom })
    }

    /// `parse`.
    fn mo_parse(&mut self, s: &mut Atoms, m: &Space, x: Expr) -> R<Parsed> {
        if !self.m.tick() {
            return Err(self.m.limit_error("match_scalars"));
        }
        self.with_inc_rec_depth(|me| match me.mo_shape(m, x)? {
            Shape::Add(x1, x2) => {
                let (p1, p2) = (me.mo_parse(s, m, x1)?, me.mo_parse(s, m, x2)?);
                let up = me.mo_match(m, &p1.r, &p2.r, p1.l.clone(), p2.l.clone(), None)?;
                let r = up.r;
                let (l, h) = me.mo_add(m, &r, &up.l1.0, &up.l2.0)?;
                let lists = [me.mo_list(m, &r, &up.l1.0), me.mo_list(m, &r, &up.l2.0), me.mo_list(m, &r, &l), me.mo_list(m, &p1.r, &p1.l), me.mo_list(m, &p2.r, &p2.l)];
                let insts = [m.acm, r.semiring, r.module, p1.r.semiring, p1.r.module, p2.r.semiring, p2.r.module];
                let args = [&insts[..], &lists, &[x1, x2, p1.pf, p2.pf, up.l1.1, up.l2.1, h]].concat();
                Ok(Parsed { r, l, pf: me.mo("add_eq_eval", &[r.t, m.t, p1.r.t, p2.r.t], &args) })
            }
            Shape::Sub(x1, x2) => {
                let (p1, p2) = (me.mo_parse(s, m, x1)?, me.mo_parse(s, m, x2)?);
                let z = me.mo_int(m)?;
                let q1 = me.mo_match(m, &p1.r, &z, p1.l.clone(), vec![], None)?;
                let q2 = me.mo_match(m, &p2.r, &z, p2.l.clone(), vec![], None)?;
                let up = me.mo_match(m, &q1.r, &q2.r, q1.l1.0.clone(), q2.l1.0.clone(), None)?;
                let r = up.r;
                let (ring, acg) = (me.nn_synth("Ring", r.t)?, me.nn_synth(ACG, m.t)?);
                let (l, h) = me.mo_sub(m, &r, ring, acg, &up.l1.0, &up.l2.0)?;
                let lists = [
                    me.mo_list(m, &r, &up.l1.0), me.mo_list(m, &r, &up.l2.0), me.mo_list(m, &r, &l),
                    me.mo_list(m, &q1.r, &q1.l1.0), me.mo_list(m, &q2.r, &q2.l1.0),
                    me.mo_list(m, &p1.r, &p1.l), me.mo_list(m, &p2.r, &p2.l),
                ];
                let mut args = vec![acg, ring, r.module];
                for r in [&q1.r, &q2.r, &p1.r, &p2.r] {
                    args.extend([r.semiring, r.module]);
                }
                args.extend(lists);
                args.extend([x1, x2, p1.pf, p2.pf, q1.l1.1, q2.l1.1, up.l1.1, up.l2.1, h]);
                Ok(Parsed { r, l, pf: me.mo("sub_eq_eval", &[r.t, m.t, q1.r.t, q2.r.t, p1.r.t, p2.r.t], &args) })
            }
            Shape::Neg(y) => {
                let p = me.mo_parse(s, m, y)?;
                let acg = me.nn_synth(ACG, m.t)?;
                let z = me.mo_int(m)?;
                let up = me.mo_match(m, &p.r, &z, p.l.clone(), vec![], None)?;
                let r = up.r;
                let ring = me.nn_synth("Ring", r.t)?;
                let neg = me.mo_neg(r.t, ring)?;
                let (l, l0) = (me.mo_list(m, &r, &up.l1.0), me.mo_list(m, &p.r, &p.l));
                let args = [acg, p.r.semiring, p.r.module, ring, r.module, l, l0, up.l1.1, y, p.pf];
                let pf = me.mo("neg_eq_eval", &[p.r.t, r.t, m.t], &args);
                Ok(Parsed { r, l: me.mo_on_scalar(neg, &up.l1.0), pf })
            }
            Shape::Smul(t, k, y) => {
                let p = me.mo_parse(s, m, y)?;
                let semiring = me.nn_synth("Semiring", t)?;
                let goal = me.mo_module_goal(m, t, semiring);
                let by = Scalars { t, semiring, module: me.mo_synth(goal)? };
                let up = me.mo_match(m, &p.r, &by, p.l.clone(), vec![], Some((k, y)))?;
                let r = up.r;
                let Some((c, hc)) = up.s else { return me.nn_fail() };
                let mul = me.hop(r.t, "HMul.hMul", "instHMul", "Mul", "Semiring", r.semiring)?;
                let mul = me.m.st().app(mul, c);
                let (l, l0) = (me.mo_list(m, &r, &up.l1.0), me.mo_list(m, &p.r, &p.l));
                let insts = [m.acm, r.semiring, r.module, p.r.semiring, p.r.module, semiring, by.module];
                let args = [&insts[..], &[l, l0, k, c, y, p.pf, up.l1.1, hc]].concat();
                let pf = me.mo("smul_eq_eval", &[t, r.t, m.t, p.r.t], &args);
                Ok(Parsed { r, l: me.mo_on_scalar(mul, &up.l1.0), pf })
            }
            Shape::Zero => {
                let am = me.inst_path(m.t, ACM, m.acm, "AddMonoid")?;
                Ok(Parsed { r: me.mo_nat(m), l: vec![], pf: me.mo("zero_eq_eval", &[m.t], &[am]) })
            }
            Shape::Atom => {
                let (k, x) = me.add_atom(s, x)?;
                let am = me.inst_path(m.t, ACM, m.acm, "AddMonoid")?;
                let r = me.mo_nat(m);
                let a = me.numeral_at(r.t.ty, &BigInt::one())?;
                Ok(Parsed { r, l: vec![Term { a, x, k }], pf: me.mo("atom_eq_eval", &[m.t], &[am, x]) })
            }
        })
    }

    /// `reduceCoefficientwise`: the goals go to `out`, the first atom's first.
    fn mo_reduce(&mut self, m: &Space, r: &Scalars, l1: &[Term], l2: &[Term], out: &mut Goals) -> R<Expr> {
        self.with_inc_rec_depth(|me| {
            let ts = [r.t, m.t];
            let left = match (l1.first(), l2.first()) {
                (None, None) => {
                    let e = me.mo_eval(m, r, l1)?;
                    return me.mk_eq_refl(e);
                }
                (Some(a), Some(b)) => a.k.cmp(&b.k),
                (Some(_), None) => std::cmp::Ordering::Less,
                (None, Some(_)) => std::cmp::Ordering::Greater,
            };
            let goal = |me: &mut Self, a: Expr, b: Expr, out: &mut Goals| {
                let u = me.m.st().lv.succ(r.t.u);
                let ty = me.mk_const_app("Eq", &[u], &[r.t.ty, a, b]);
                let g = me.m.new_mvar(ty, MKind::Natural);
                out.push(me.mvar_id(g));
                g
            };
            let head = [m.acm, r.semiring, r.module];
            Ok(match left {
                std::cmp::Ordering::Less => {
                    let (t, zero) = (l1[0], me.mo_zero(r)?);
                    let g = goal(me, t.a, zero, out);
                    let h = me.mo_reduce(m, r, &l1[1..], l2, out)?;
                    let (n, l) = (me.mo_eval(m, r, l2)?, me.mo_list(m, r, &l1[1..]));
                    me.mo("eq_cons_const", &ts, &[&head[..], &[t.a, t.x, n, l, g, h]].concat())
                }
                std::cmp::Ordering::Greater => {
                    let (t, zero) = (l2[0], me.mo_zero(r)?);
                    let g = goal(me, zero, t.a, out);
                    let h = me.mo_reduce(m, r, l1, &l2[1..], out)?;
                    let (n, l) = (me.mo_eval(m, r, l1)?, me.mo_list(m, r, &l2[1..]));
                    me.mo("eq_const_cons", &ts, &[&head[..], &[t.a, t.x, n, l, g, h]].concat())
                }
                std::cmp::Ordering::Equal => {
                    let (t1, t2) = (l1[0], l2[0]);
                    let g = goal(me, t1.a, t2.a, out);
                    let h = me.mo_reduce(m, r, &l1[1..], &l2[1..], out)?;
                    let (am, smul) = (me.inst_path(m.t, ACM, m.acm, "AddMonoid")?, me.mo_smul(m, r)?);
                    let (a, b) = (me.mo_list(m, r, &l1[1..]), me.mo_list(m, r, &l2[1..]));
                    me.mo("eq_cons_cons", &ts, &[am, smul, t1.a, t2.a, t1.x, a, b, g, h])
                }
            })
        })
    }

    /// `matchScalarsAux`.
    fn match_scalars_aux(&mut self, g: u32) -> R<Goals> {
        let target = self.enter_goal(g);
        let target = self.at_transparency(Transparency::Default, |me| me.m.whnf(target))?;
        let args = {
            let st = self.m.st_ref();
            let (f, args) = st.app_args(target);
            (st.const_name(f) == Some(self.m.k().eq)).then(|| args.to_vec())
        };
        let Some(&[ty, lhs, rhs]) = args.as_deref() else { return err("the goal is not an equality") };
        let sort = self.m.infer(ty)?;
        let sort = self.m.whnf(sort)?;
        let E::Sort(u) = self.m.st_ref().get(sort) else { return self.nn_fail() };
        let u = self.m.instantiate_level(u);
        let Some(u) = self.level_dec(u) else { return self.nn_fail() };
        let t = Ty { u, ty };
        let m = Space { t, acm: self.nn_synth(ACM, t)? };
        let mut s = self.atoms(Transparency::Instances)?;
        let side = |me: &mut Self, s: &mut Atoms, e: Expr| -> R<Parsed> {
            let mut p = me.mo_parse(s, &m, e)?;
            let goal = me.mo_module_goal(&m, p.r.t, p.r.semiring);
            p.r.module = me.mo_synth(goal)?;
            Ok(p)
        };
        let (p1, p2) = (side(self, &mut s, lhs)?, side(self, &mut s, rhs)?);
        let up = self.mo_match(&m, &p1.r, &p2.r, p1.l.clone(), p2.l.clone(), None)?;
        let r = up.r;
        let mut out = Vec::new();
        let h = self.mo_reduce(&m, &r, &up.l1.0, &up.l2.0, &mut out)?;
        let lists = [self.mo_list(&m, &r, &up.l1.0), self.mo_list(&m, &r, &up.l2.0), self.mo_list(&m, &p1.r, &p1.l), self.mo_list(&m, &p2.r, &p2.l)];
        let insts = [m.acm, r.semiring, r.module, p1.r.semiring, p1.r.module, p2.r.semiring, p2.r.module];
        let args = [&insts[..], &lists, &[lhs, rhs, p1.pf, p2.pf, up.l1.1, up.l2.1, h]].concat();
        let p = self.mo("eq_of_eval_eq_eval", &[r.t, m.t, p1.r.t, p2.r.t], &args);
        self.m.assign(g, p);
        Ok(out)
    }

    /// `postprocessCtx`.
    fn mo_post_context(&mut self) -> R<SimpCtx> {
        let push = self.m.n("push_cast");
        let mut ctx = SimpCtx::new(vec![push], SimpCfg { fail_if_unchanged: false, ..SimpCfg::default() });
        ctx.base = Some(push);
        ctx.simprocs = false;
        ctx.user_congr = false;
        self.add_set_state(&mut ctx, push);
        let lemmas: Vec<_> = ["eq_natCast", "eq_intCast", "eq_ratCast", "mul_one", "one_mul"].iter().map(|n| (self.m.n(n), false, true, 1000)).collect();
        self.add_local_thms(&mut ctx, &lemmas)?;
        Ok(ctx)
    }

    /// `matchScalars`.
    fn match_scalars(&mut self, g: u32) -> R<Goals> {
        let mut out = Vec::new();
        for g in self.match_scalars_aux(g)? {
            self.enter_goal(g);
            // `postprocess`.
            let mut ctx = self.mo_post_context()?;
            match self.simp_target(&mut ctx, g)? {
                Some(g) => out.push(g),
                None => return err("internal error in match_scalars tactic: postprocessing should not close goals"),
            }
        }
        Ok(out)
    }

    /// `match_scalars`.
    pub(super) fn tac_match_scalars(&mut self, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let new = self.match_scalars(g)?;
        goals.splice(0..1, new);
        Ok(())
    }

    /// `module`.
    pub(super) fn tac_module(&mut self, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        for g in self.match_scalars(g)? {
            self.enter_goal(g);
            let mut s = self.atoms(Transparency::Instances)?;
            self.ring_prove_eq(&mut s, g)?;
        }
        goals.remove(0);
        Ok(())
    }
}
