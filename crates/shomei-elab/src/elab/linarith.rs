//! Mathlib's `linarith` and `nlinarith` (`Mathlib/Tactic/Linarith/`), as Shomei's own: the hypotheses are brought to
//! the form `t R 0`, a combination of them that is `0 < 0` is looked for (`simplex`), and the proof is the sum of
//! them, whose left side `ring1` shows to be zero.  The preprocessing is Mathlib's, step by step, so that nothing is
//! proved that Lean's would not; what the search finds need not be the combination Lean's finds.

mod cancel;
mod simplex;

use super::{Elab, Postpone};
use super::lean_meta::unsupported;
use super::norm_num::{NRes, Ty};
use super::simp::SimpCtx;
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::{MKind, R, Transparency, err};
use crate::syntax::Syntax;
use num_bigint::BigInt;
use num_traits::{One, ToPrimitive, Zero};
use rustc_hash::FxHashSet;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

const NS: &str = "Mathlib.Tactic.Linarith";

/// `Mathlib.Ineq`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Ineq {
    Eq,
    Le,
    Lt,
}

/// A comparison: the relation, the type and the two sides.
pub(super) type Comparison = (Ineq, Expr, Expr, Expr);

/// `Monom`: the exponent of each atom, by atom.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
struct Monom(Vec<(usize, u64)>);

impl Ord for Monom {
    /// `Monom.lt`: by the atoms, then by the exponents.
    fn cmp(&self, o: &Monom) -> Ordering {
        self.0.iter().map(|x| x.0).cmp(o.0.iter().map(|x| x.0)).then_with(|| self.0.iter().map(|x| x.1).cmp(o.0.iter().map(|x| x.1)))
    }
}
impl PartialOrd for Monom {
    fn partial_cmp(&self, o: &Monom) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

impl Monom {
    fn mul(&self, o: &Monom) -> Monom {
        let mut out: BTreeMap<usize, u64> = self.0.iter().copied().collect();
        for &(x, n) in &o.0 {
            *out.entry(x).or_default() += n;
        }
        Monom(out.into_iter().collect())
    }
}

/// `Sum`: a polynomial, by monomial, without zeros.
#[derive(Clone, Debug, Default)]
struct Poly(BTreeMap<Monom, BigInt>);

impl Poly {
    fn scalar(n: BigInt) -> Poly {
        let mut p = Poly::default();
        p.add_term(Monom::default(), n);
        p
    }
    fn var(x: usize) -> Poly {
        Poly([(Monom(vec![(x, 1)]), BigInt::one())].into())
    }
    fn add_term(&mut self, m: Monom, c: BigInt) {
        let entry = self.0.entry(m);
        match entry {
            std::collections::btree_map::Entry::Vacant(e) => {
                if !c.is_zero() {
                    e.insert(c);
                }
            }
            std::collections::btree_map::Entry::Occupied(mut e) => {
                *e.get_mut() += c;
                if e.get().is_zero() {
                    e.remove();
                }
            }
        }
    }
    fn add(mut self, o: Poly) -> Poly {
        for (m, c) in o.0 {
            self.add_term(m, c);
        }
        self
    }
    fn neg(mut self) -> Poly {
        for c in self.0.values_mut() {
            *c = -std::mem::take(c);
        }
        self
    }
}

/// What a run of `linarith` was asked for.
struct Call {
    only: bool,
    /// The transparency at which atoms are compared, and `ring1!` instead of `ring1`.
    bang: bool,
    /// `nlinarithExtras`.
    products: bool,
}

impl<C: Core> Elab<C> {
    /// `linarith`, `nlinarith` and their forms with `!`.
    pub(in crate::elab) fn tac_linarith(&mut self, stx: &Syntax, products: bool, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let bang = stx.arg(1).nargs() > 0;
        let rest = stx.arg(2);
        let cfg = rest.arg(0);
        if cfg.nargs() > 0 && cfg.arg(0).nargs() > 0 {
            return Err(unsupported("a configuration of `linarith`".to_string()));
        }
        let only = rest.arg(1).nargs() > 0;
        let mut args = Vec::new();
        for t in rest.arg(2).arg(1).args().iter().filter(|a| a.atom_val().is_none()) {
            args.push(self.elab_without_new_mvars(t, g)?);
        }
        let call = Call { only, bang, products };
        self.linarith_goal(&call, &args, g)?;
        goals.remove(0);
        Ok(())
    }

    /// `elabTermWithoutNewMVars`.
    pub(super) fn elab_without_new_mvars(&mut self, t: &Syntax, g: u32) -> R<Expr> {
        let mark = self.m.num_mvars() as u32;
        let e = self.elab_tactic_term(t, None, Postpone::No)?;
        let parent = self.m.mdecl(g).user_name;
        let suffix = self.m.n("linarith");
        if !self.collect_goal_holes(e, mark, parent, suffix, false)?.is_empty() {
            return err("Argument passed to linarith has metavariables");
        }
        Ok(self.m.instantiate_mvars(e))
    }

    /// `Expr.ineq?`.
    pub(super) fn ineq(&mut self, e: Expr) -> R<Option<Comparison>> {
        let e = self.m.instantiate_mvars(e);
        let e = self.m.whnf_r(e)?;
        let st = self.m.st_ref();
        let (f, a) = st.app_args(e);
        let Some(c) = st.const_name(f) else { return Ok(None) };
        Ok(match (st.names.display(c).as_ref(), &a[..]) {
            ("Eq", &[t, x, y]) => Some((Ineq::Eq, t, x, y)),
            ("LE.le", &[t, _, x, y]) => Some((Ineq::Le, t, x, y)),
            ("LT.lt", &[t, _, x, y]) => Some((Ineq::Lt, t, x, y)),
            _ => None,
        })
    }

    /// `Expr.not?`.
    fn not_of(&self, e: Expr) -> Option<Expr> {
        let st = self.m.st_ref();
        let (f, a) = st.app_args(e);
        (a.len() == 1 && st.const_name(f).is_some_and(|c| st.names.display(c) == "Not")).then(|| a[0])
    }

    /// `Expr.ineqOrNotIneq?`.
    fn ineq_or_not(&mut self, e: Expr) -> R<Option<(bool, Comparison)>> {
        if let Some(c) = self.ineq(e)? {
            return Ok(Some((true, c)));
        }
        let Some(p) = self.not_of(e) else { return Ok(None) };
        Ok(self.ineq(p)?.map(|c| (false, c)))
    }

    /// The comparison a proof is of.
    fn ineq_of_proof(&mut self, h: Expr) -> R<Comparison> {
        let t = self.m.infer(h)?;
        self.ineq(t)?.map_or_else(|| err("Not a comparison"), Ok)
    }

    /// `parseCompAndExpr` of the type of `h`: the relation, the type, and `t` of `t R 0`.
    fn parse_comp(&mut self, h: Expr) -> R<(Ineq, Expr, Expr)> {
        let (r, ty, a, b) = self.ineq_of_proof(h)?;
        if self.numeral(b).is_some_and(|n| n.is_zero()) { Ok((r, ty, a)) } else { err("invalid comparison, rhs not zero") }
    }

    /// `Expr.numeral?`.
    fn numeral(&self, mut e: Expr) -> Option<BigInt> {
        if let Some(n) = self.raw_nat_lit(e) {
            return Some(n.into());
        }
        let st = self.m.st_ref();
        while let E::MData(_, inner) = st.get(e) {
            e = inner;
        }
        let (f, a) = st.app_args(e);
        let c = st.const_name(f)?;
        match (st.names.display(c).as_ref(), &a[..]) {
            ("Nat.succ", &[n]) => self.numeral(n).map(|n| n + 1),
            ("OfNat.ofNat", &[_, n, _]) => self.numeral(n),
            ("Nat.zero", &[]) => Some(BigInt::zero()),
            _ => None,
        }
    }

    /// The name of the constant `e` applies and its arguments.
    pub(in crate::elab) fn head_name_args(&self, e: Expr) -> (String, Vec<Expr>) {
        let st = self.m.st_ref();
        let (f, a) = st.app_args(e);
        (st.const_name(f).map(|c| st.names.display(c).to_string()).unwrap_or_default(), a.to_vec())
    }

    /// `Linarith.linarith` with nothing asked for.
    pub(in crate::elab) fn linarith_default(&mut self, g: u32) -> R<()> {
        self.linarith_goal(&Call { only: false, bang: false, products: false }, &[], g)
    }

    /// `linarithUsedHyps`: the goal `g` proved.
    fn linarith_goal(&mut self, call: &Call, args: &[Expr], g: u32) -> R<()> {
        let target = self.enter_goal(g);
        let head = self.m.whnf_r(target)?;
        if self.head_name_args(head).0 == "Eq" {
            let both = self.observing(|me| {
                let mut gs = vec![g];
                let c = me.m.n(&format!("{NS}.eq_of_not_lt_of_not_gt"));
                me.apply_const_pub(c, &mut gs)?;
                if gs.len() == 2 { Ok(gs) } else { me.nn_fail() }
            })?;
            if let Some(both) = both {
                for g in both {
                    self.linarith_goal(call, args, g)?;
                }
                return Ok(());
            }
            self.enter_goal(g);
        }
        // `applyContrLemma`.
        let contr = self.observing(|me| {
            let Some((positive, (r, ty, _, _))) = me.ineq_or_not(head)? else { return me.nn_fail() };
            let lemma = match (positive, r) {
                (true, Ineq::Lt) => "lt_of_not_ge",
                (true, Ineq::Le) => "le_of_not_gt",
                (true, Ineq::Eq) => return me.nn_fail(),
                (false, _) => "Not.intro",
            };
            let mut gs = vec![g];
            let c = me.m.n(lemma);
            me.apply_const_pub(c, &mut gs)?;
            let &[g] = &gs[..] else { return me.nn_fail() };
            let (xs, g) = me.intro_n(g, 1, &[], false, true)?;
            Ok((ty, xs[0], g))
        })?;
        let (g, preferred, new) = match contr {
            Some((ty, x, g)) => (g, Some(ty), Some(x)),
            None => {
                self.enter_goal(g);
                (self.exfalso_goal(g)?, None, None)
            }
        };
        self.enter_goal(g);
        let xs = if call.only { new.into_iter().collect() } else { self.local_hyps() };
        let mut hyps: Vec<Expr> = xs.into_iter().map(|x| self.m.st().fvar(x)).collect();
        hyps.extend(args);
        let hyps = self.linarith_preprocess(call, hyps)?;
        let proof = self.linarith_run(call, preferred, &hyps)?;
        let proof = self.m.instantiate_mvars(proof);
        if self.m.st_ref().has_mvar(proof) {
            return err("linarith: the proof has metavariables");
        }
        self.m.assign(g, proof);
        Ok(())
    }

    // `Preprocessing.lean`.

    fn linarith_preprocess(&mut self, call: &Call, hyps: Vec<Expr>) -> R<Vec<Expr>> {
        let mut l = Vec::new();
        for h in hyps {
            self.split_conjunctions(h, &mut l)?;
        }
        let mut next = Vec::new();
        for h in l {
            next.extend(self.filter_comparison(h)?);
        }
        let l = self.nnreal_to_real(next)?;
        let mut l = self.nat_to_int(l)?;
        for h in &mut l {
            *h = self.strengthen_int(*h)?;
        }
        let l = self.compare_with_zero(l)?;
        let mut l = l.into_iter().map(|h| self.cancel_denoms(h)).collect::<R<Vec<_>>>()?;
        if call.products {
            let mut all = self.square_proofs(&l)?;
            all.append(&mut l);
            let products = self.product_proofs(&all)?;
            all.extend(products);
            l = all;
        }
        Ok(l)
    }

    fn split_conjunctions(&mut self, h: Expr, out: &mut Vec<Expr>) -> R<()> {
        let t = self.m.infer(h)?;
        let t = self.m.instantiate_mvars(t);
        let (head, args) = self.head_name_args(t);
        if head == "And" && args.len() == 2 {
            for side in ["And.left", "And.right"] {
                let h = self.mk_const_app(side, &[], &[args[0], args[1], h]);
                self.split_conjunctions(h, out)?;
            }
        } else {
            out.push(h);
        }
        Ok(())
    }

    fn filter_comparison(&mut self, h: Expr) -> R<Option<Expr>> {
        let t = self.m.infer(h)?;
        let t = self.m.instantiate_mvars(t);
        if let Some(p) = self.not_of(t) {
            let found = self.observing(|me| match me.ineq(p)? {
                Some((Ineq::Le, ..)) => me.mk_app_m("lt_of_not_ge", &[h]).map(Some),
                Some((Ineq::Lt, ..)) => me.mk_app_m("le_of_not_gt", &[h]).map(Some),
                _ => Ok(None),
            })?;
            return Ok(found.flatten());
        }
        Ok(self.observing(|me| me.ineq(t))?.flatten().map(|_| h))
    }

    /// Whether `t` compares terms of the type `name`.
    fn compares(&mut self, t: Expr, name: &str) -> R<bool> {
        let Some((_, (_, ty, _, _))) = self.ineq_or_not(t)? else { return Ok(false) };
        let st = self.m.st_ref();
        Ok(matches!(st.get(ty), E::Const(..)) && st.const_name(ty).is_some_and(|c| st.names.display(c) == name))
    }

    /// `simp only [sets]` as the preprocessing uses it.
    fn cast_context(&mut self, sets: &[&str], goals: &[u32]) -> R<SimpCtx> {
        let null = self.k.null;
        let none = Syntax::node(null, vec![]);
        let mut items = Vec::new();
        for set in sets {
            let id = Syntax::ident(self.m.n(set));
            items.push(Syntax::node(self.k.simp_lemma, vec![none.clone(), none.clone(), id]));
            items.push(Syntax::atom(","));
        }
        items.pop();
        let args = Syntax::node(null, vec![Syntax::atom("["), Syntax::node(null, items), Syntax::atom("]")]);
        self.simp_ctx(true, &none, &args, super::simp_args::SimpKind::Simp, goals)
    }

    /// `applySimpResultToProp'` of what `simp` makes of the type `t` of `h`: the proof and its type.
    fn cast_proof(&mut self, ctx: &mut SimpCtx, h: Expr, t: Expr) -> R<(Expr, Expr)> {
        let r = self.simp_main(ctx, t)?;
        let new = r.expr;
        let zero = crate::level::LevelStore::ZERO;
        let h = match r.proof {
            Some(p) => self.mk_const_app("Eq.mp", &[zero], &[t, new, p, h]),
            None if new == t => return Ok((h, new)),
            None => h,
        };
        Ok((self.mk_const_app("id", &[zero], &[new, h]), new))
    }

    /// `nnrealToReal`, which is there when `NNRealPreprocessor` is imported.
    fn nnreal_to_real(&mut self, mut l: Vec<Expr>) -> R<Vec<Expr>> {
        let there = self.m.n(&format!("{NS}.isNNRealProp"));
        if self.m.find(there).is_none() {
            return Ok(l);
        }
        let mut ctx = None;
        for h in &mut l {
            let t = self.m.infer(*h)?;
            let t = self.m.instantiate_mvars(t);
            let t = self.m.whnf_r(t)?;
            if !self.compares(t, "NNReal")? {
                continue;
            }
            if ctx.is_none() {
                ctx = Some(self.cast_context(&["zify_simps", "qify_simps", "rify_simps", "push_cast"], &[])?);
            }
            *h = self.cast_proof(ctx.as_mut().unwrap(), *h, t)?.0;
        }
        let mut atoms = self.atoms(Transparency::Reducible)?;
        let mut found = Vec::new();
        for &h in &l {
            let (_, _, a, b) = self.ineq_of_proof(h)?;
            let mut coes = Vec::new();
            self.casts_in(a, true, &mut coes);
            self.casts_in(b, true, &mut coes);
            for (x, _) in coes {
                let (i, x) = self.add_atom(&mut atoms, x)?;
                if i == found.len() {
                    found.push(x);
                }
            }
        }
        let mut out = Vec::new();
        for x in found {
            out.extend(self.observing(|me| me.mk_app_m("NNReal.coe_nonneg", &[x]))?);
        }
        out.extend(l);
        Ok(out)
    }

    /// `getNatComparisons` and `getNNRealCoes`: what is cast in the sums and products of `e`, and to what type.
    fn casts_in(&self, e: Expr, nnreal: bool, out: &mut Vec<(Expr, Expr)>) {
        let (head, a) = self.head_name_args(e);
        match (head.as_str(), &a[..]) {
            ("NNReal.toReal", &[x]) if nnreal => out.push((x, x)),
            ("Nat.cast", &[target, _, n]) if !nnreal => out.push((n, target)),
            ("HAdd.hAdd" | "HMul.hMul" | "HSub.hSub", &[_, _, _, _, a, b]) => {
                self.casts_in(a, nnreal, out);
                self.casts_in(b, nnreal, out);
            }
            ("HDiv.hDiv", &[_, _, _, _, a, _]) if nnreal => self.casts_in(a, nnreal, out),
            ("Neg.neg", &[_, _, a]) => self.casts_in(a, nnreal, out),
            _ => {}
        }
    }

    /// `natToInt`.
    fn nat_to_int(&mut self, mut l: Vec<Expr>) -> R<Vec<Expr>> {
        let mut ctx = None;
        for h in &mut l {
            let t = self.m.infer(*h)?;
            let t = self.m.instantiate_mvars(t);
            let t = self.m.whnf_r(t)?;
            if !self.compares(t, "Nat")? {
                continue;
            }
            if ctx.is_none() {
                ctx = Some(self.cast_context(&["zify_simps", "push_cast"], &[])?);
            }
            let (h2, t2) = self.cast_proof(ctx.as_mut().unwrap(), *h, t)?;
            if self.observing(|me| me.ineq_or_not(t2))?.flatten().is_some() {
                *h = h2;
            }
        }
        let mut atoms = None;
        let mut found: Vec<Expr> = Vec::new();
        let mut nonneg = BTreeSet::new();
        for &h in &l {
            let Some((_, _, a, b)) = self.observing(|me| me.ineq_of_proof(h))? else { continue };
            let mut casts = Vec::new();
            self.casts_in(a, false, &mut casts);
            self.casts_in(b, false, &mut casts);
            for (n, target) in casts {
                if atoms.is_none() {
                    atoms = Some(self.atoms(Transparency::Reducible)?);
                }
                let mut pair = [0, 0];
                for (k, x) in [n, target].into_iter().enumerate() {
                    let (i, x) = self.add_atom(atoms.as_mut().unwrap(), x)?;
                    if i == found.len() {
                        found.push(x);
                    }
                    pair[k] = i;
                }
                nonneg.insert(pair);
            }
        }
        let mut out = Vec::new();
        for [n, target] in nonneg {
            let (n, target) = (found[n], found[target]);
            out.extend(self.observing(|me| me.mk_app_m(&format!("{NS}.natCast_nonneg"), &[target, n]))?);
        }
        out.extend(l);
        Ok(out)
    }

    /// `mkNonstrictIntProof?`: `a + 1 ≤ b` of `a < b` in `ℤ`.
    fn strengthen_int(&mut self, h: Expr) -> R<Expr> {
        let t = self.m.infer(h)?;
        let Some((positive, (r, ty, a, b))) = self.ineq_or_not(t)? else { return err("Not a comparison") };
        if self.head_name_args(ty) != ("Int".to_string(), Vec::new()) {
            return Ok(h);
        }
        let (a, b, h) = match (positive, r) {
            (true, Ineq::Lt) => (a, b, h),
            (false, Ineq::Le) => (b, a, self.mk_app_m("lt_of_not_ge", &[h])?),
            _ => return Ok(h),
        };
        let n = self.m.n("Int.add_one_le_iff");
        let iff = self.mk_app_opt_m(n, &[Some(a), Some(b)])?;
        let mpr = self.mk_app_m("Iff.mpr", &[iff])?;
        Ok(self.m.st().app(mpr, h))
    }

    /// `compWithZero`: `a - b R 0` of `a R b`.
    fn compare_with_zero(&mut self, l: Vec<Expr>) -> R<Vec<Expr>> {
        let mut out = Vec::with_capacity(l.len());
        for h in l {
            let lemma = match self.ineq_of_proof(h)?.0 {
                Ineq::Le => "Mathlib.Tactic.Linarith.sub_nonpos_of_le",
                Ineq::Lt => "Mathlib.Tactic.Linarith.sub_neg_of_lt",
                Ineq::Eq => "sub_eq_zero_of_eq",
            };
            out.extend(self.observing(|me| me.mk_app_m(lemma, &[h]))?);
        }
        Ok(out)
    }

    /// `findSquares`, whose atoms and squares only grow: a term is looked at once.
    fn find_squares(&mut self, s: &mut super::ring::Atoms, found: &mut Vec<Expr>, squares: &mut BTreeSet<(usize, bool)>, seen: &mut FxHashSet<Expr>, e: Expr) -> R<()> {
        if !seen.insert(e) || self.m.st_ref().has_loose_bvar_below(e, 0) {
            return Ok(());
        }
        let (head, a) = self.head_name_args(e);
        let mut atom = |me: &mut Self, x: Expr| -> R<usize> {
            let (i, x) = me.add_atom(s, x)?;
            if i == found.len() {
                found.push(x);
            }
            Ok(i)
        };
        match (head.as_str(), &a[..]) {
            ("HPow.hPow", &[_, _, _, _, a, b]) if self.numeral(b).is_some_and(|n| n == BigInt::from(2)) => {
                self.find_squares(s, found, squares, seen, a)?;
                let (i, x) = self.add_atom(s, a)?;
                if i == found.len() {
                    found.push(x);
                }
                squares.insert((i, true));
                return Ok(());
            }
            ("HMul.hMul", &[_, _, _, _, a, b]) => {
                let (i, j) = (atom(self, a)?, atom(self, b)?);
                if i == j {
                    self.find_squares(s, found, squares, seen, a)?;
                    squares.insert((i, false));
                    return Ok(());
                }
            }
            _ => {}
        }
        let children = match self.m.st_ref().get(e) {
            E::App(f, a) => vec![f, a],
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => vec![t, b],
            E::Let(_, t, v, b, _) => vec![t, v, b],
            E::MData(_, e) | E::Proj(_, _, e) => vec![e],
            _ => Vec::new(),
        };
        for c in children {
            self.find_squares(s, found, squares, seen, c)?;
        }
        Ok(())
    }

    /// `nlinarithGetSquareProofs`.
    fn square_proofs(&mut self, l: &[Expr]) -> R<Vec<Expr>> {
        let mut atoms = self.atoms(Transparency::Reducible)?;
        let (mut found, mut squares, mut seen) = (Vec::new(), BTreeSet::new(), FxHashSet::default());
        for &h in l.iter().rev() {
            let t = self.m.infer(h)?;
            let t = self.m.instantiate_mvars(t);
            self.find_squares(&mut atoms, &mut found, &mut squares, &mut seen, t)?;
        }
        let mut out = Vec::new();
        for (i, power) in squares {
            let lemma = if power { "sq_nonneg" } else { "mul_self_nonneg" };
            let x = found[i];
            out.extend(self.observing(|me| me.mk_app_m(lemma, &[x]))?);
        }
        self.compare_with_zero(out)
    }

    /// `nlinarithGetProductsProofs`.
    fn product_proofs(&mut self, l: &[Expr]) -> R<Vec<Expr>> {
        let mut with = Vec::with_capacity(l.len());
        for &h in l {
            let parsed = self.observing(|me| me.parse_comp(h))?;
            with.push(match parsed {
                Some((r, ty, _)) => (r, Some(ty), h),
                None => (Ineq::Lt, None, h),
            });
        }
        let mut out = Vec::new();
        for (i, &(ra, ta, a)) in with.iter().enumerate() {
            for &(rb, tb, b) in &with[i..] {
                if !self.m.tick() {
                    return Err(self.m.limit_error("nlinarith"));
                }
                // Terms of two types have no product.
                if let (Some(ta), Some(tb)) = (ta, tb)
                    && ta != tb
                    && !self.with_new_mctx_depth(|me| me.m.is_def_eq(ta, tb))?
                {
                    continue;
                }
                out.extend(self.observing(|me| {
                    let weak = |me: &mut Self, r: Ineq, h: Expr| if r == Ineq::Lt { me.mk_app_m("le_of_lt", &[h]) } else { Ok(h) };
                    match (ra, rb) {
                        (Ineq::Eq, _) => me.mk_app_m("Mathlib.Tactic.Linarith.zero_mul_eq", &[a, b]),
                        (_, Ineq::Eq) => me.mk_app_m("Mathlib.Tactic.Linarith.mul_zero_eq", &[a, b]),
                        (Ineq::Lt, Ineq::Lt) => me.mk_app_m("mul_pos_of_neg_of_neg", &[a, b]),
                        _ => {
                            let (a, b) = (weak(me, ra, a)?, weak(me, rb, b)?);
                            me.mk_app_m("mul_nonneg_of_nonpos_of_nonpos", &[a, b])
                        }
                    }
                })?);
            }
        }
        self.compare_with_zero(out)
    }

    // `Frontend.lean`: `runLinarith`.

    fn linarith_run(&mut self, call: &Call, preferred: Option<Expr>, hyps: &[Expr]) -> R<Expr> {
        // `partitionByTypeIdx`.
        let mut sets: Vec<(Expr, Vec<Expr>)> = Vec::new();
        for &h in hyps {
            let ty = self.ineq_of_proof(h)?.1;
            let mut place = None;
            for (i, (known, _)) in sets.iter().enumerate() {
                if *known == ty || self.m.is_def_eq(*known, ty)? {
                    place = Some(i);
                    break;
                }
            }
            match place {
                Some(i) => sets[i].1.insert(0, h),
                None => sets.push((ty, vec![h])),
            }
        }
        if let Some(ty) = preferred {
            let mut place = None;
            for (i, (known, _)) in sets.iter().enumerate() {
                if *known == ty || self.m.is_def_eq(*known, ty)? {
                    place = Some(i);
                    break;
                }
            }
            if let Some(i) = place {
                let (_, l) = sets.remove(i);
                if let Some(p) = self.observing(|me| me.prove_false(call, &l))? {
                    return Ok(p);
                }
            }
        }
        for (_, l) in sets {
            if let Some(p) = self.observing(|me| me.prove_false(call, &l))? {
                return Ok(p);
            }
        }
        err("linarith failed to find a contradiction")
    }

    // `Parsing.lean`.

    /// `linearFormOfAtom`.
    fn linear_atom(&mut self, red: Transparency, atoms: &mut Vec<Expr>, e: Expr) -> R<Poly> {
        if let Some(i) = atoms.iter().position(|&a| a == e) {
            return Ok(Poly::var(i + 1));
        }
        for i in (0..atoms.len()).rev() {
            let a = atoms[i];
            if self.observing(|me| me.m.with_transparency(red, |m| m.is_def_eq(e, a)))? == Some(true) {
                return Ok(Poly::var(i + 1));
            }
        }
        atoms.push(e);
        Ok(Poly::var(atoms.len()))
    }

    /// `linearFormOfExpr`.
    fn linear_form(&mut self, red: Transparency, atoms: &mut Vec<Expr>, e: Expr) -> R<Poly> {
        let e = self.m.whnf_r(e)?;
        if let Some(n) = self.numeral(e) {
            return Ok(Poly::scalar(n));
        }
        let (head, a) = self.head_name_args(e);
        match (head.as_str(), &a[..]) {
            ("HMul.hMul", &[_, _, _, _, a, b]) => {
                let (a, b) = (self.linear_form(red, atoms, a)?, self.linear_form(red, atoms, b)?);
                self.poly_mul(&a, &b)
            }
            ("HAdd.hAdd", &[_, _, _, _, a, b]) => {
                let a = self.linear_form(red, atoms, a)?;
                Ok(a.add(self.linear_form(red, atoms, b)?))
            }
            ("HSub.hSub", &[_, _, _, _, a, b]) => {
                let a = self.linear_form(red, atoms, a)?;
                Ok(a.add(self.linear_form(red, atoms, b)?.neg()))
            }
            ("Neg.neg", &[_, _, a]) => Ok(self.linear_form(red, atoms, a)?.neg()),
            ("HPow.hPow", &[_, _, _, _, a, n]) => match self.numeral(n) {
                Some(n) => {
                    let a = self.linear_form(red, atoms, a)?;
                    let Some(n) = n.to_u32() else { return self.nn_fail() };
                    self.poly_pow(&a, n)
                }
                None => self.linear_atom(red, atoms, e),
            },
            _ => self.linear_atom(red, atoms, e),
        }
    }

    fn poly_mul(&mut self, a: &Poly, b: &Poly) -> R<Poly> {
        let mut out = Poly::default();
        for (m, c) in &a.0 {
            if !self.m.tick() {
                return Err(self.m.limit_error("linarith"));
            }
            for (n, d) in &b.0 {
                out.add_term(m.mul(n), c * d);
            }
        }
        Ok(out)
    }

    fn poly_pow(&mut self, a: &Poly, n: u32) -> R<Poly> {
        match n {
            0 => Ok(Poly::scalar(BigInt::one())),
            1 => Ok(a.clone()),
            _ => {
                let half = self.poly_pow(a, n / 2)?;
                let square = self.poly_mul(&half, &half)?;
                if n % 2 == 0 { Ok(square) } else { self.poly_mul(&square, a) }
            }
        }
    }

    // `Verification.lean`.

    /// `Expr.ofNat`.
    pub(super) fn numeral_at(&mut self, ty: Expr, n: &BigInt) -> R<Expr> {
        let lit = self.m.mk_nat_big(n.magnitude().clone());
        let of_nat = self.m.k().of_nat;
        self.mk_app_opt_m(of_nat, &[Some(ty), Some(lit), None])
    }

    /// The proof `norm_num` gives of `p`.
    fn prove_by_norm_num(&mut self, p: Expr) -> R<Expr> {
        let prop = self.m.infer(p)?;
        let t = Ty { u: crate::level::LevelStore::ZERO, ty: prop };
        match self.nn_derive(t, p)? {
            NRes::Bool(true, h) => Ok(h),
            _ => self.nn_fail(),
        }
    }

    /// `mkSingleCompZeroOf`: `c * t R 0` of `h : t R 0`.
    fn scale(&mut self, c: &BigInt, h: Expr) -> R<(Ineq, Expr)> {
        let (r, ty, _) = self.parse_comp(h)?;
        if c.is_one() {
            return Ok((r, h));
        }
        let (n, zero) = (self.numeral_at(ty, c)?, self.numeral_at(ty, &BigInt::zero())?);
        let positive = self.mk_app_m("LT.lt", &[zero, n])?;
        let positive = self.prove_by_norm_num(positive)?;
        let lemma = match r {
            Ineq::Lt => "mul_neg",
            Ineq::Le => "mul_nonpos",
            Ineq::Eq => "mul_eq",
        };
        Ok((r, self.mk_app_m(&format!("{NS}.{lemma}"), &[h, positive])?))
    }

    /// `proveFalseByLinarith`.
    fn prove_false(&mut self, call: &Call, l: &[Expr]) -> R<Expr> {
        let Some(&first) = l.first() else { return err("no args to linarith") };
        let ty = self.ineq_of_proof(first)?.1;
        let one = self.m.n(&format!("{NS}.zero_lt_one"));
        let one = self.mk_app_opt_m(one, &[Some(ty), None, None, None])?;
        let mut inputs = vec![self.mk_app_m("neg_neg_of_pos", &[one])?];
        // `addNegEqProofs`, in reverse.
        let mut with = Vec::new();
        for &h in l {
            let (r, _, t) = self.parse_comp(h)?;
            with.push(h);
            if r == Ineq::Eq {
                let n = self.m.n("neg_eq_zero");
                let iff = self.mk_app_opt_m(n, &[None, None, Some(t)])?;
                let mpr = self.mk_app_m("Iff.mpr", &[iff])?;
                with.push(self.m.st().app(mpr, h));
            }
        }
        inputs.extend(with.into_iter().rev());
        // `linearFormsAndMaxVar`.
        let red = if call.bang { Transparency::Default } else { Transparency::Reducible };
        let mut atoms = Vec::new();
        let mut monomials: BTreeMap<Monom, usize> = BTreeMap::new();
        let mut forms = Vec::with_capacity(inputs.len());
        for &h in &inputs {
            let (r, _, t) = self.parse_comp(h)?;
            let p = self.linear_form(red, &mut atoms, t)?;
            let mut form = BTreeMap::new();
            for (m, c) in p.0.into_iter().rev() {
                let next = monomials.len();
                form.insert(*monomials.entry(m).or_insert(next), c);
            }
            forms.push((form, r == Ineq::Lt));
        }
        let found = simplex::certificate(&forms, monomials.len(), &mut || self.m.tick());
        let Ok(found) = found else { return Err(self.m.limit_error("linarith")) };
        let Some(counts) = found else { return err("linarith failed to find a contradiction") };
        // `mkLTZeroProof`.
        let mut sum: Option<(Ineq, Expr)> = None;
        for (&h, c) in inputs.iter().zip(&counts).filter(|(_, c)| !c.is_zero()) {
            let (r, h) = self.scale(c, h)?;
            sum = Some(match sum {
                None => (r, h),
                Some((s, p)) => {
                    let (lemma, next) = match (s, r) {
                        (Ineq::Eq, Ineq::Eq) => ("eq_of_eq_of_eq", Ineq::Eq),
                        (Ineq::Eq, Ineq::Le) => ("le_of_eq_of_le", Ineq::Le),
                        (Ineq::Eq, Ineq::Lt) => ("lt_of_eq_of_lt", Ineq::Lt),
                        (Ineq::Le, Ineq::Eq) => ("le_of_le_of_eq", Ineq::Le),
                        (Ineq::Le, Ineq::Le) => ("add_nonpos", Ineq::Le),
                        (Ineq::Le, Ineq::Lt) => ("add_lt_of_le_of_neg", Ineq::Lt),
                        (Ineq::Lt, Ineq::Eq) => ("lt_of_lt_of_eq", Ineq::Lt),
                        (Ineq::Lt, Ineq::Le) => ("add_lt_of_neg_of_le", Ineq::Lt),
                        (Ineq::Lt, Ineq::Lt) => ("add_neg", Ineq::Lt),
                    };
                    (next, self.mk_app_m(&format!("{NS}.{lemma}"), &[p, h])?)
                }
            });
        }
        let Some((Ineq::Lt, sum)) = sum else { return err("linarith: no strict comparison") };
        // The sum is zero, by `ring1`.
        let (_, _, left, zero) = self.ineq_of_proof(sum)?;
        let eq = self.mk_app_m("Eq", &[left, zero])?;
        let goal = self.m.new_mvar(eq, MKind::SyntheticOpaque);
        let mut ring_atoms = self.atoms(red)?;
        let id = self.mvar_id(goal);
        self.ring_prove_eq(&mut ring_atoms, id)?;
        let eq_proof = self.m.instantiate_mvars(goal);
        let zero_lt = self.replace_left(sum, zero, eq_proof)?;
        self.mk_app_m(&format!("{NS}.lt_irrefl"), &[zero_lt])
    }

    /// `h : l R z` as a proof of `new R z`, by `p : l = new`.
    fn replace_left(&mut self, h: Expr, new: Expr, p: Expr) -> R<Expr> {
        let t = self.m.infer(h)?;
        let t = self.m.instantiate_mvars(t);
        let t = self.m.whnf_r(t)?;
        let E::App(rel, z) = self.m.st_ref().get(t) else { return self.nn_fail() };
        let E::App(rel, left) = self.m.st_ref().get(rel) else { return self.nn_fail() };
        let ty = self.m.infer(left)?;
        // `fun x => x R z`; `R` and `z` have no loose variables.
        let x = self.m.st().bvar(0);
        let body = self.m.st().apps(rel, &[x, z]);
        let name = self.m.n("x");
        let f = self.m.st().lam(name, crate::expr::BI::Default, ty, body);
        let eq = self.mk_congr_arg(f, p)?;
        let new_ty = self.m.st().apps(rel, &[new, z]);
        let zero = crate::level::LevelStore::ZERO;
        Ok(self.mk_const_app("Eq.mp", &[zero], &[t, new_ty, eq, h]))
    }
}
