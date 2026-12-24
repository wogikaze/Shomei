//! Mathlib's `interval_cases` (`Mathlib/Tactic/IntervalCases.lean`).
use super::Elab;
use super::Postpone;
use super::goal::FVarSubst;
use super::norm_num::{NRes, Ty};
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::{MKind, R, Transparency as T, err};
use crate::name::Name;
use crate::syntax::Syntax;
use num_bigint::BigInt;

const NS: &str = "Mathlib.Tactic.IntervalCases.";

/// `Bound`, with its numeral and its proof: `n ≤ e` or `e ≤ n` when not `strict`, `¬e ≤ n` or `¬n ≤ e` when it is.
#[derive(Clone)]
struct Bound {
    strict: bool,
    value: BigInt,
    numeral: Expr,
    proof: Expr,
}

impl Bound {
    /// `Bound.asLower`.
    fn lower(&self) -> BigInt {
        &self.value + BigInt::from(self.strict as u32)
    }
    /// `Bound.asUpper`.
    fn upper(&self) -> BigInt {
        &self.value - BigInt::from(self.strict as u32)
    }
}

/// `natMethods` and `intMethods`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Of {
    Nat,
    Int,
}

/// `IntervalCasesSubgoal`.
struct Case {
    rhs: Expr,
    goal: Expr,
}

impl<C: Core> Elab<C> {
    /// `parseBound`: the lesser side and the greater, whether the inequality is strict, and whether it is not negated.
    fn parse_bound(&mut self, ty: Expr) -> R<(Expr, Expr, bool, bool)> {
        let sides = |me: &mut Self, ty: Expr| {
            let (f, args) = me.m.st_ref().app_args(ty);
            let name = me.m.st_ref().const_name(f)?;
            let name = me.m.st_ref().names.display(name).to_string();
            match (name.as_str(), args.as_slice()) {
                ("LT.lt", &[_, _, a, b]) => Some((a, b, true)),
                ("LE.le", &[_, _, a, b]) => Some((a, b, false)),
                _ => None,
            }
        };
        let ty = self.m.whnf_r(ty)?;
        let not = self.m.n("Not");
        let found = if self.m.st_ref().is_app_of(ty, not, 1) {
            let p = self.m.st_ref().app_arg(ty, 0);
            let p = self.m.whnf_r(p)?;
            sides(self, p).map(|(a, b, strict)| (b, a, !strict, false))
        } else {
            sides(self, ty).map(|(a, b, strict)| (a, b, strict, true))
        };
        found.map_or_else(|| err("failed"), Ok)
    }

    /// `Methods.eval`: the number `e` is, as a raw cast, and the proof that `e` is that.
    fn interval_eval(&mut self, e: Expr) -> R<(BigInt, Expr, Expr)> {
        let t: Ty = self.infer_ty(e)?;
        let r = self.nn_derive(t, e)?;
        Ok(match r {
            NRes::Nat { inst, lit, p } => {
                let v = self.mk_const_app("Nat.rawCast", &[t.u], &[t.ty, inst, lit]);
                (BigInt::from(self.lit_of(lit)), v, self.nn("IsNat.to_raw_eq", &[t.u], &[t.ty, e, lit, inst, p]))
            }
            NRes::NegNat { inst, lit, p } => {
                let z = self.raw_int_of(true, lit);
                let v = self.mk_const_app("Int.rawCast", &[t.u], &[t.ty, inst, z]);
                (-BigInt::from(self.lit_of(lit)), v, self.nn("IsInt.to_raw_eq", &[t.u], &[t.ty, e, z, inst, p]))
            }
            _ => return err("not an integer"),
        })
    }

    /// `Methods.getBound`: the bound on `e` that `proof` shows, a lower one when `lower`.
    fn interval_bound(&mut self, e: Expr, proof: Expr, lower: bool) -> R<Bound> {
        let ty = self.m.infer(proof)?;
        let (lo, hi, strict, positive) = self.parse_bound(ty)?;
        let (side, other) = if lower { (lo, hi) } else { (hi, lo) };
        let (value, numeral, eq) = self.interval_eval(side)?;
        let lemma = match (strict, positive, lower) {
            (false, false, false) => "of_not_lt_left",
            (false, false, true) => "of_not_lt_right",
            (false, true, false) => "of_le_right",
            (false, true, true) => "of_le_left",
            (true, false, false) => "of_not_le_left",
            (true, false, true) => "of_not_le_right",
            (true, true, false) => "of_lt_right",
            (true, true, true) => "of_lt_left",
        };
        let proof = self.mk_app_m(&format!("{NS}{lemma}"), &[proof, eq])?;
        if !self.same_reducibly(e, other)? {
            return err("a bound on something else");
        }
        Ok(Bound { strict, value, numeral, proof })
    }

    /// `withNewMCtxDepth <| withReducible <| isDefEq a b`.
    fn same_reducibly(&mut self, a: Expr, b: Expr) -> R<bool> {
        self.at_transparency(T::Reducible, |me| me.m.new_depth(|m| m.is_def_eq(a, b)))
    }

    /// `Methods.mkNumeral`.
    fn interval_numeral(&mut self, of: Of, n: &BigInt) -> R<Expr> {
        let negative = n.sign() == num_bigint::Sign::Minus;
        let lit = self.m.mk_nat_big(n.magnitude().clone());
        let zero = crate::level::LevelStore::ZERO;
        match of {
            Of::Nat if negative => err("a negative number is no `Nat`"),
            Of::Nat => {
                let inst = self.mk_const_app("instOfNatNat", &[], &[lit]);
                let ty = self.mk_const_app("Nat", &[], &[]);
                Ok(self.mk_const_app("OfNat.ofNat", &[zero], &[ty, lit, inst]))
            }
            Of::Int => {
                let inst = self.mk_const_app("instOfNat", &[], &[lit]);
                let ty = self.mk_const_app("Int", &[], &[]);
                let n = self.mk_const_app("OfNat.ofNat", &[zero], &[ty, lit, inst]);
                if !negative {
                    return Ok(n);
                }
                let neg = self.mk_const_app("Int.instNegInt", &[], &[]);
                Ok(self.mk_const_app("Neg.neg", &[zero], &[ty, neg, n]))
            }
        }
    }

    /// `Methods.proveLE` and `Methods.proveLT`: `a ≤ b`, or with `not`, `¬b ≤ a`.
    fn interval_prove(&mut self, of: Of, a: Expr, b: Expr, not: bool) -> R<Expr> {
        let (ty, inst) = match of {
            Of::Nat => ("Nat", "instLENat"),
            Of::Int => ("Int", "Int.instLEInt"),
        };
        let (ty, inst) = (self.mk_const_app(ty, &[], &[]), self.mk_const_app(inst, &[], &[]));
        let (a, b) = if not { (b, a) } else { (a, b) };
        let mut p = self.mk_const_app("LE.le", &[crate::level::LevelStore::ZERO], &[ty, inst, a, b]);
        if not {
            p = self.mk_const_app("Not", &[], &[p]);
        }
        self.decide_proof(p)
    }

    /// `Methods.roundUp`: `b' ≤ e` for the numeral `b'` after `b`, of `p : ¬e ≤ b`.
    fn round_up(&mut self, of: Of, b: Expr, e: Expr, p: Expr) -> Expr {
        match of {
            Of::Nat => self.mk_const_app("Nat.gt_of_not_le", &[], &[e, b, p]),
            Of::Int => self.mk_const_app("Int.add_one_le_of_not_le", &[], &[b, e, p]),
        }
    }

    /// `Methods.roundDown`: `e ≤ b'` for the numeral `b'` before `b`, of `p : ¬b ≤ e`.
    fn round_down(&mut self, of: Of, e: Expr, b: Expr, before: Expr, p: Expr) -> Expr {
        match of {
            Of::Nat => self.mk_const_app("Nat.ge_of_not_lt", &[], &[before, e, p]),
            Of::Int => self.mk_const_app("Int.le_sub_one_of_not_le", &[], &[e, b, p]),
        }
    }

    /// `Methods.inconsistentBounds`: `False` from bounds between which there is nothing.
    fn inconsistent_bounds(&mut self, of: Of, lo: &Bound, hi: &Bound, e: Expr) -> R<Expr> {
        let app = |me: &mut Self, f: Expr, a: Expr| me.m.st().app(f, a);
        match (lo.strict, hi.strict) {
            (false, true) => {
                let mut p = lo.proof;
                if lo.value != hi.value {
                    let le = self.interval_prove(of, hi.numeral, lo.numeral, false)?;
                    p = self.mk_app_m("le_trans", &[le, p])?;
                }
                Ok(app(self, hi.proof, p))
            }
            (true, false) => {
                let mut p = hi.proof;
                if lo.value != hi.value {
                    let le = self.interval_prove(of, hi.numeral, lo.numeral, false)?;
                    p = self.mk_app_m("le_trans", &[p, le])?;
                }
                Ok(app(self, lo.proof, p))
            }
            (false, false) => {
                let lt = self.interval_prove(of, hi.numeral, lo.numeral, true)?;
                let p = self.mk_app_m("le_trans", &[lo.proof, hi.proof])?;
                Ok(app(self, lt, p))
            }
            (true, true) if hi.value <= lo.value => {
                let le = self.interval_prove(of, hi.numeral, lo.numeral, false)?;
                let p = self.mk_app_m(&format!("{NS}le_of_not_le_of_le"), &[hi.proof, le])?;
                Ok(app(self, lo.proof, p))
            }
            (true, true) => {
                let before = self.interval_numeral(of, &(&hi.value - 1))?;
                let p = self.round_down(of, e, hi.numeral, before, hi.proof);
                let le = self.interval_prove(of, before, lo.numeral, false)?;
                let p = self.mk_app_m("le_trans", &[p, le])?;
                Ok(app(self, lo.proof, p))
            }
        }
    }

    /// `Methods.bisect`.
    fn interval_bisect(&mut self, of: Of, g: u32, cases: &[Case], lo: &Bound, hi: &Bound, e: Expr) -> R<()> {
        self.enter_goal(g);
        if let [case] = cases {
            let above = if lo.strict { self.round_up(of, lo.numeral, e, lo.proof) } else { lo.proof };
            let below = if hi.strict { self.round_down(of, e, hi.numeral, case.rhs, hi.proof) } else { hi.proof };
            let eq = self.mk_app_m("le_antisymm", &[below, above])?;
            let v = self.m.st().app(case.goal, eq);
            self.m.assign(g, v);
            return Ok(());
        }
        let target = self.m.mdecl(g).ty;
        let mid = cases.len() / 2;
        let value = lo.lower() + BigInt::from(mid);
        let numeral = self.interval_numeral(of, &value)?;
        let le = self.mk_app_m("LE.le", &[numeral, e])?;
        let not = self.mk_const_app("Not", &[], &[le]);
        let (below, above) = (self.mk_arrow(not, target)?, self.mk_arrow(le, target)?);
        let below = self.m.new_mvar(below, MKind::SyntheticOpaque);
        let above = self.m.new_mvar(above, MKind::SyntheticOpaque);
        let v = self.mk_app_m("dite", &[le, above, below])?;
        self.m.assign(g, v);
        for (goal, cases, strict) in [(below, &cases[..mid], true), (above, &cases[mid..], false)] {
            let goal = self.mvar_id(goal);
            let (x, goal) = self.intro_n(goal, 1, &[], false, false)?;
            let proof = self.m.st().fvar(x[0]);
            let bound = Bound { strict, value: value.clone(), numeral, proof };
            match strict {
                true => self.interval_bisect(of, goal, cases, lo, &bound, e)?,
                false => self.interval_bisect(of, goal, cases, &bound, hi, e)?,
            }
        }
        Ok(())
    }

    /// `intervalCases`: a goal `e = n → target` for each number `n` that `e` may be.
    fn interval_goals(&mut self, g: u32, e: Expr, lower: &[Expr], upper: &[Expr], must: bool) -> R<Vec<u32>> {
        self.enter_goal(g);
        let ty = self.m.infer(e)?;
        let ty = self.m.whnf_r(ty)?;
        let of = match self.m.st_ref().const_name(ty).map(|c| self.m.st_ref().names.display(c).to_string()).as_deref() {
            Some("Nat") => Of::Nat,
            Some("Int") => Of::Int,
            _ => return err("interval_cases failed: unsupported type"),
        };
        let mut lo: Option<Bound> = None;
        if of == Of::Nat {
            let numeral = self.interval_numeral(of, &BigInt::from(0))?;
            let proof = self.mk_const_app("Nat.zero_le", &[], &[e]);
            lo = Some(Bound { strict: false, value: BigInt::from(0), numeral, proof });
        }
        let mut hi: Option<Bound> = None;
        for (proofs, is_lower) in [(lower, true), (upper, false)] {
            for &p in proofs {
                match self.observing(|me| me.interval_bound(e, p, is_lower))? {
                    Some(b) if is_lower => {
                        if lo.as_ref().is_none_or(|lo| lo.lower() < b.lower()) {
                            lo = Some(b);
                        }
                    }
                    Some(b) => {
                        if hi.as_ref().is_none_or(|hi| hi.upper() > b.upper()) {
                            hi = Some(b);
                        }
                    }
                    None if must => return err("interval_cases failed: a bound provided cannot be evaluated"),
                    None => {}
                }
            }
        }
        let (lo, hi) = match (lo, hi) {
            (Some(lo), Some(hi)) => (lo, hi),
            (None, Some(_)) => return err("interval_cases failed: could not find lower bound"),
            (Some(_), None) => return err("interval_cases failed: could not find upper bound"),
            (None, None) => return err("interval_cases failed: could not find bounds"),
        };
        if lo.lower() > hi.upper() {
            let g = self.exfalso_goal(g)?;
            let p = self.inconsistent_bounds(of, &lo, &hi, e)?;
            self.m.assign(g, p);
            return Ok(Vec::new());
        }
        let target = self.m.mdecl(g).ty;
        let tag = self.m.mdecl(g).user_name;
        let mut cases = Vec::new();
        let mut value = lo.lower();
        while value <= hi.upper() {
            if !self.m.tick() {
                return Err(self.m.limit_error("interval_cases"));
            }
            let rhs = self.interval_numeral(of, &value)?;
            let eq = self.mk_eq(e, rhs)?;
            let ty = self.mk_arrow(eq, target)?;
            let name = {
                let names = &mut self.m.st().names;
                let suffix = names.str(Name::ANON, &value.to_string());
                super::hygiene::append_tag(names, tag, suffix)
            };
            cases.push(Case { rhs, goal: self.m.new_mvar_named(ty, MKind::SyntheticOpaque, name) });
            value += 1;
        }
        self.interval_bisect(of, g, &cases, &lo, &hi, e)?;
        Ok(cases.iter().map(|c| self.mvar_id(c.goal)).collect())
    }

    /// `MVarId.generalizeHyp`: `e` generalized to a new variable, with an equation of the name `h`, in the target and
    /// in the hypotheses `hyps`: what the hypotheses became, the new variables and the goal.
    fn generalize_hyp(&mut self, g: u32, e: Expr, h: Option<Name>, hyps: &[u32]) -> R<(FVarSubst, Vec<u32>, u32)> {
        self.enter_goal(g);
        let e = self.m.instantiate_mvars(e);
        let mut found = Vec::new();
        for &x in hyps {
            let t = self.m.fdecl(x).ty;
            let t = self.m.instantiate_mvars(t);
            let a = self.at_transparency(T::Instances, |me| me.m.kabstract(t, e, &crate::meta::kabstract::Occurrences::All))?;
            if self.m.st_ref().ex.lbr(a) > 0 {
                found.push(x);
            }
        }
        let lctx = self.m.lctx();
        let (reverted, g) = self.revert(g, &found, true)?;
        let (new, g) = self.generalize(g, &[(e, None, h)])?;
        let names: Vec<Name> = reverted.iter().map(|&x| self.m.local_name(lctx, x)).collect();
        let (back, g) = self.intro_n(g, reverted.len(), &names, false, true)?;
        let subst = reverted.iter().zip(back).map(|(&x, y)| (x, self.m.st().fvar(y))).collect();
        Ok((subst, new, g))
    }

    /// `interval_cases (h :)? e (using lb, ub)?`.
    pub(in crate::elab) fn tac_interval_cases(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let (scrutinee, using) = (stx.arg(1), stx.arg(2));
        let h = (scrutinee.nargs() > 0 && scrutinee.arg(0).nargs() > 0).then(|| scrutinee.arg(0).arg(0));
        let h = h.map(|h| if h.is_ident() { h.clone() } else { h.arg(0) });
        let h = h.map(|h| h.ident_name().unwrap_or_else(|| self.m.n("_")));
        let mut e = match scrutinee.nargs() {
            0 if using.nargs() == 0 => return err("unsupported syntax"),
            0 => {
                let ty = self.m.new_type_mvar();
                self.m.new_mvar(ty, MKind::Natural)
            }
            _ => self.elab_tactic_term(&scrutinee.arg(1), None, Postpone::No)?,
        };
        let hyps = self.local_hyps();
        let (mut lower, mut upper) = (Vec::new(), Vec::new());
        let must = using.nargs() > 0;
        if must {
            let lb = self.elab_tactic_term(&using.arg(1), None, Postpone::No)?;
            let ub = self.elab_tactic_term(&using.arg(3), None, Postpone::No)?;
            let (lt, ut) = (self.m.infer(lb)?, self.m.infer(ub)?);
            let (_, hi, ..) = self.parse_bound(lt)?;
            if !self.m.is_def_eq(e, hi)? {
                return err("expected a lower bound on the term");
            }
            let (lo, ..) = self.parse_bound(ut)?;
            if !self.m.is_def_eq(e, lo)? {
                return err("expected an upper bound on the term");
            }
            (lower, upper) = (vec![lb], vec![ub]);
        }
        let (subst, xs, g2) = self.generalize_hyp(g, e, h, &hyps)?;
        let g = g2;
        self.enter_goal(g);
        for p in lower.iter_mut().chain(&mut upper).chain([&mut e]) {
            *p = self.subst_locals(*p, &subst);
        }
        let x = self.m.st().fvar(xs[0]);
        if !must {
            let lctx = self.m.lctx();
            for y in self.m.ctx_fvars(lctx) {
                let ty = self.m.fdecl(y).ty;
                let side = self.observing(|me| {
                    let (lo, hi, ..) = me.parse_bound(ty)?;
                    if me.same_reducibly(x, lo)? {
                        Ok(false)
                    } else if me.same_reducibly(x, hi)? {
                        Ok(true)
                    } else {
                        err("no bound on the term")
                    }
                })?;
                let y = self.m.st().fvar(y);
                match side {
                    Some(true) => lower.push(y),
                    Some(false) => upper.push(y),
                    None => {}
                }
            }
        }
        let mut out = Vec::new();
        for goal in self.interval_goals(g, x, &lower, &upper, must)? {
            let (eq, goal) = self.intro_n(goal, 1, &[], false, false)?;
            let (_, goal) = self.subst_core(goal, eq[0], false, subst.clone(), false)?;
            out.push(goal);
        }
        goals.splice(0..1, out);
        Ok(())
    }

    fn subst_locals(&mut self, e: Expr, subst: &FVarSubst) -> Expr {
        let e = self.m.instantiate_mvars(e);
        self.m.st().replace(e, &mut |st, e, _| match st.get(e) {
            E::FVar(x) => subst.get(&x).copied(),
            _ => None,
        })
    }
}
