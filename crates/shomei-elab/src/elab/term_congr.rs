//! Mathlib's `congr(…)` (`Mathlib/Tactic/TermCongr.lean`): the pattern elaborated once with the left-hand sides and
//! once with the right-hand sides of the proofs quoted in it, and a congruence between the two terms.
use super::Elab;
use super::Postpone;
use crate::info::CongrArgKind;
use super::lean_meta::unsupported;
use super::stx_tmpl::Bind;
use crate::core::Core;
use crate::expr::{BI, E, Expr, KVal};
use crate::meta::{Ex, MKind, R, Transparency as T, err};
use crate::syntax::{Node, Syntax};
use rustc_hash::FxHashMap;
use std::sync::Arc;

/// The mark of a hole's annotation, and the scope counter's value when the hole was made.
const FOR_LHS: &str = "congrHoleForLhs";
const INDEX: &str = "congrHoleIndex";

/// `CongrResult`: the two sides and, unless they are the same by definition, how to prove them equal.
#[derive(Clone)]
struct Congruence {
    lhs: Expr,
    rhs: Expr,
    proof: Option<Arc<How>>,
}

enum How {
    /// A proof of an `Iff`, `Eq` or `HEq` whose sides are to be the ones given.
    Proof { lhs: Expr, rhs: Expr, proof: Expr },
    Trans(Congruence, Congruence),
}

/// The state of `mkCongrOf`: the results so far, and the oldest hole that is this quotation's.
struct Walk {
    done: FxHashMap<(Expr, Expr), Congruence>,
    since: u64,
}

/// The function of an application on both sides after the arguments `at` so far, and the proof that they are equal.
#[derive(Clone, Copy)]
struct Heads {
    at: usize,
    f: Expr,
    g: Expr,
    proof: Expr,
}

impl<C: Core> Elab<C> {
    /// `Expr.sides?`: the types and the sides of an `Iff`, `Eq` or `HEq`.
    fn relation_sides(&mut self, e: Expr) -> Option<[Expr; 4]> {
        let iff = self.m.n("Iff");
        if let Some(a) = self.match_app(e, iff, 2) {
            let prop = self.m.st().prop();
            return Some([prop, a[0], prop, a[1]]);
        }
        let (eq, heq) = (self.m.k().eq, self.m.k().heq);
        if let Some(a) = self.match_app(e, eq, 3) {
            return Some([a[0], a[1], a[0], a[2]]);
        }
        self.match_app(e, heq, 4).map(|a| [a[0], a[1], a[2], a[3]])
    }

    fn type_whnf(&mut self, e: Expr) -> R<Expr> {
        let ty = self.m.infer(e)?;
        let ty = self.m.whnf(ty)?;
        Ok(self.m.instantiate_mvars(ty))
    }

    /// `cHole% lhs h` and `cHole% rhs h` (`elabCHole`).
    pub(super) fn elab_congr_hole(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let for_lhs = stx.arg(1).atom_val().is_some_and(|a| &*a == "lhs");
        let pf = self.elab(&stx.arg(2), None)?;
        let pf_ty = self.m.infer(pf)?;
        let sort = self.m.infer(pf_ty)?;
        let prop = self.m.st().prop();
        if !self.m.is_def_eq(sort, prop)? {
            return err("Hole is expected to be a proof");
        }
        let ty = self.m.whnf(pf_ty)?;
        let ty = self.m.instantiate_mvars(ty);
        let val = match self.relation_sides(ty) {
            Some([_, lhs, _, rhs]) => {
                let val = if for_lhs { lhs } else { rhs };
                if let Some(expected) = expected {
                    let val_ty = self.m.infer(val)?;
                    self.m.is_def_eq(expected, val_ty)?;
                }
                val
            }
            None => {
                let ty = match expected {
                    Some(t) => t,
                    None => {
                        let u = self.m.new_lmvar();
                        let sort = self.m.st().sort(u);
                        self.m.new_mvar(sort, MKind::Natural)
                    }
                };
                self.m.new_mvar(ty, MKind::Natural)
            }
        };
        let hole = self.mk_app_m("Mathlib.Tactic.TermCongr.cHole", &[val, pf])?;
        let index = self.fresh_macro_scope();
        let (lhs_key, index_key) = (self.m.n(FOR_LHS), self.m.n(INDEX));
        let kv = self.m.st().kv(&[(lhs_key, KVal::Bool(for_lhs)), (index_key, KVal::Nat(index.into()))]);
        Ok(self.m.st().mdata(kv, hole))
    }

    /// `cHole?`: whether a hole is the left-hand side's, its value and its proof.
    fn congr_hole(&mut self, e: Expr, since: Option<u64>) -> Option<(bool, Expr, Expr)> {
        let E::MData(kv, inner) = self.m.st_ref().get(e) else { return None };
        let (lhs_key, index_key) = (self.m.n(FOR_LHS), self.m.n(INDEX));
        let st = self.m.st_ref();
        let Some(&KVal::Bool(for_lhs)) = st.kv_get(kv, lhs_key) else { return None };
        let Some(KVal::Nat(index)) = st.kv_get(kv, index_key) else { return None };
        if since.is_some_and(|s| *index < s.into()) {
            return None;
        }
        match self.m.st_ref().app_args(inner).1[..] {
            [_, val, _, pf] => Some((for_lhs, val, pf)),
            _ => None,
        }
    }

    fn has_congr_hole(&mut self, e: Expr, since: u64) -> bool {
        let mut seen = rustc_hash::FxHashSet::default();
        let mut todo = vec![e];
        while let Some(e) = todo.pop() {
            if !seen.insert(e) {
                continue;
            }
            if self.congr_hole(e, Some(since)).is_some() {
                return true;
            }
            match self.m.st_ref().get(e) {
                E::App(a, b) | E::Lam(_, _, a, b) | E::Pi(_, _, a, b) => todo.extend([a, b]),
                E::Let(_, a, b, c, _) => todo.extend([a, b, c]),
                E::MData(_, a) | E::Proj(_, _, a) => todo.push(a),
                _ => {}
            }
        }
        false
    }

    /// `removeCHoles`: the holes replaced by their values.
    fn without_congr_holes(&mut self, e: Expr) -> Expr {
        let (lhs_key, index_key) = (self.m.n(FOR_LHS), self.m.n(INDEX));
        self.m.st().replace(e, &mut |st, e, _| {
            let E::MData(kv, inner) = st.get(e) else { return None };
            st.kv_get(kv, lhs_key)?;
            st.kv_get(kv, index_key)?;
            match st.app_args(inner).1[..] {
                [_, val, _, _] => Some(val),
                _ => None,
            }
        })
    }

    /// `processAntiquot`: the pattern with the term antiquotations made holes.
    fn congr_pattern(&mut self, t: &Syntax, side: &'static str) -> R<Syntax> {
        let Node::Node(kind, args) = &*t.0 else { return Ok(t.clone()) };
        let name = self.m.st_ref().names.display(*kind).to_string();
        let alternatives = if name == "choice" { args.first().cloned() } else { None };
        let quoted = alternatives.as_ref().unwrap_or(t);
        let quoted_kind = self.m.st_ref().names.display(quoted.kind()).to_string();
        if let Some(category) = quoted_kind.strip_suffix(".antiquot") {
            if category.strip_suffix(".pseudo").unwrap_or(category) != "term" {
                return err("Expecting term");
            }
            let inner = quoted.arg(2);
            let h = if inner.ident_name().is_some() {
                inner
            } else if inner.atom_val().is_some() {
                self.stx("(Lean.Parser.Term.hole \"_\")", &[])
            } else {
                inner.arg(1)
            };
            let template = if side == "lhs" {
                "(Mathlib.Tactic.TermCongr.cHoleExpand \"cHole%\" \"lhs\" $h)"
            } else {
                "(Mathlib.Tactic.TermCongr.cHoleExpand \"cHole%\" \"rhs\" $h)"
            };
            return Ok(self.stx(template, &[("h", Bind::One(h))]));
        }
        if quoted_kind.contains(".antiquot") || quoted_kind.contains("antiquot_") {
            return Err(unsupported("a splice in `congr(…)`"));
        }
        let args = args.iter().map(|a| self.congr_pattern(a, side)).collect::<R<Vec<_>>>()?;
        Ok(Syntax::with_info(Node::Node(*kind, args), t.1))
    }

    /// `elaboratePattern`.
    fn elab_congr_side(&mut self, t: &Syntax, expected: Option<Expr>, side: &'static str) -> R<Expr> {
        let t = self.congr_pattern(t, side)?;
        self.without_err_to_sorry(|me| {
            let e = me.elab(&t, expected)?;
            me.with_ref(&t, |me| me.ensure_has_type(expected, e))
        })
    }

    /// `congr(t)` (`elabTermCongr`).
    pub(super) fn elab_term_congr(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let t = stx.arg(1);
        let since = self.fresh_macro_scope();
        let mut walk = Walk { done: FxHashMap::default(), since };
        if let Some(expected) = expected {
            let goal = self.m.whnf(expected)?;
            let goal = self.m.instantiate_mvars(goal);
            if let Some([lt, l, rt, r]) = self.relation_sides(goal) {
                let lhs = self.elab_congr_side(&t, Some(lt), "lhs")?;
                let rhs = self.elab_congr_side(&t, Some(rt), "rhs")?;
                if !self.m.is_def_eq(l, lhs)? {
                    return err("Left-hand side of elaborated pattern is not definitionally equal to left-hand side of expected type");
                }
                if !self.m.is_def_eq(r, rhs)? {
                    return err("Right-hand side of elaborated pattern is not definitionally equal to right-hand side of expected type");
                }
                self.synthesize(Postpone::Yes)?;
                let res = self.congruence(&mut walk, 0, lhs, rhs)?;
                let (iff, heq) = (self.m.n("Iff"), self.m.k().heq);
                let head = self.m.st_ref().app_fn(goal);
                let proof = if self.m.st_ref().is_const_of(head, iff) {
                    if !self.m.is_prop(res.lhs)? {
                        return err("Expecting a proposition");
                    }
                    let eq = self.congruence_eq(&res)?;
                    self.mk_const_app("iff_of_eq", &[], &[res.lhs, res.rhs, eq])
                } else if self.m.st_ref().is_const_of(head, heq) {
                    self.congruence_heq(&res)?
                } else {
                    self.congruence_eq(&res)?
                };
                return self.mk_expected_type_hint(proof, expected);
            }
        }
        let lhs = self.elab_congr_side(&t, None, "lhs")?;
        let rhs = self.elab_congr_side(&t, None, "rhs")?;
        self.synthesize(Postpone::Yes)?;
        let res = self.congruence(&mut walk, 0, lhs, rhs)?;
        let proof = self.congruence_eq(&res)?;
        let ty = self.mk_eq(res.lhs, res.rhs)?;
        self.mk_expected_type_hint(proof, ty)
    }

    // `CongrResult`.

    /// `CongrResult.mk'`.
    fn congruence_by(&mut self, lhs: Expr, rhs: Expr, proof: Expr) -> Congruence {
        let refl = self.is_eq_refl(proof);
        Congruence { lhs, rhs, proof: (!refl).then(|| Arc::new(How::Proof { lhs, rhs, proof })) }
    }

    fn is_eq_refl(&mut self, e: Expr) -> bool {
        let refl = self.m.n("Eq.refl");
        self.match_app(e, refl, 2).is_some()
    }

    fn congruence_eq(&mut self, c: &Congruence) -> R<Expr> {
        let (lt, rt) = (self.m.infer(c.lhs)?, self.m.infer(c.rhs)?);
        if !self.m.is_def_eq(lt, rt)? {
            return err("Expecting the two sides to have definitionally equal types.");
        }
        match c.proof.as_deref() {
            None => self.mk_eq_refl(c.lhs),
            Some(how) => self.prove_congruence(how, false),
        }
    }

    fn congruence_heq(&mut self, c: &Congruence) -> R<Expr> {
        match c.proof.as_deref() {
            None => self.mk_heq_refl(c.lhs),
            Some(how) => self.prove_congruence(how, true),
        }
    }

    fn prove_congruence(&mut self, how: &How, heq: bool) -> R<Expr> {
        match how {
            How::Trans(a, b) if heq => {
                let (a, b) = (self.congruence_heq(a)?, self.congruence_heq(b)?);
                self.mk_app_m("HEq.trans", &[a, b])
            }
            How::Trans(a, b) => {
                let (a, b) = (self.congruence_eq(a)?, self.congruence_eq(b)?);
                self.mk_eq_trans(a, b)
            }
            How::Proof { lhs, rhs, proof } => {
                let proof = if heq { self.to_heq_proof(*lhs, *rhs, *proof)? } else { self.to_eq_proof(*lhs, *proof)? };
                let ty = self.type_whnf(proof)?;
                let Some([_, l, _, r]) = self.relation_sides(ty) else { return err("not an eq or heq") };
                if !self.m.is_def_eq(*lhs, l)? {
                    return err("the left-hand side of a congruence hole is not definitionally equal to the expected value");
                }
                if !self.m.is_def_eq(*rhs, r)? {
                    return err("the right-hand side of a congruence hole is not definitionally equal to the expected value");
                }
                Ok(proof)
            }
        }
    }

    /// `toEqPf`.
    fn to_eq_proof(&mut self, lhs: Expr, proof: Expr) -> R<Expr> {
        let ty = self.type_whnf(proof)?;
        let (iff, eq, heq) = (self.m.n("Iff"), self.m.k().eq, self.m.k().heq);
        if self.match_app(ty, iff, 2).is_some() {
            return self.mk_app_m("propext", &[proof]);
        }
        if self.match_app(ty, eq, 3).is_some() {
            return Ok(proof);
        }
        if let Some(a) = self.match_app(ty, heq, 4) {
            if !self.m.is_def_eq(a[0], a[2])? {
                return err("Cannot turn HEq proof into an equality proof.");
            }
            return self.mk_app_m("eq_of_heq", &[proof]);
        }
        let given = self.m.infer(proof)?;
        if self.m.is_prop(lhs)? {
            let prop = self.m.st().prop();
            let (a, b) = (self.m.new_mvar(prop, MKind::Natural), self.m.new_mvar(prop, MKind::Natural));
            let iff = self.mk_const_app("Iff", &[], &[a, b]);
            if !self.m.is_def_eq(given, iff)? {
                return err("Type is expected to be an `Iff`.");
            }
            return self.mk_app_m("propext", &[proof]);
        }
        let u = self.m.new_lmvar();
        let sort = self.m.st().sort(u);
        let t = self.m.new_mvar(sort, MKind::Natural);
        let (a, b) = (self.m.new_mvar(t, MKind::Natural), self.m.new_mvar(t, MKind::Natural));
        let eq = self.mk_const_app("Eq", &[u], &[t, a, b]);
        if !self.m.is_def_eq(given, eq)? {
            return err("Type is expected to be an equality.");
        }
        Ok(proof)
    }

    /// `toHEqPf`.
    fn to_heq_proof(&mut self, lhs: Expr, rhs: Expr, proof: Expr) -> R<Expr> {
        let ty = self.type_whnf(proof)?;
        let (iff, eq, heq) = (self.m.n("Iff"), self.m.k().eq, self.m.k().heq);
        if self.match_app(ty, iff, 2).is_some() {
            let p = self.mk_app_m("propext", &[proof])?;
            return self.mk_app_m("heq_of_eq", &[p]);
        }
        if self.match_app(ty, eq, 3).is_some() {
            return self.mk_app_m("heq_of_eq", &[proof]);
        }
        if self.match_app(ty, heq, 4).is_some() {
            return Ok(proof);
        }
        let (lt, rt) = (self.m.infer(lhs)?, self.m.infer(rhs)?);
        if self.m.new_depth(|m| m.is_def_eq(lt, rt))? {
            let p = self.to_eq_proof(lhs, proof)?;
            return self.mk_app_m("heq_of_eq", &[p]);
        }
        let u = self.m.new_lmvar();
        let sort = self.m.st().sort(u);
        let (s, t) = (self.m.new_mvar(sort, MKind::Natural), self.m.new_mvar(sort, MKind::Natural));
        let (a, b) = (self.m.new_mvar(s, MKind::Natural), self.m.new_mvar(t, MKind::Natural));
        let heq = self.mk_const_app("HEq", &[u], &[s, a, t, b]);
        let given = self.m.infer(proof)?;
        if !self.m.is_def_eq(given, heq)? {
            return err("Type is expected to be a `HEq`.");
        }
        Ok(proof)
    }

    /// `CongrResult.defeq`.
    fn congruence_is_defeq(&mut self, c: &Congruence) -> R<()> {
        if c.proof.is_none() {
            return Ok(());
        }
        if !self.m.is_def_eq(c.lhs, c.rhs)? {
            return err("Cannot generate congruence because the two sides need to be definitionally equal");
        }
        self.congruence_eq(c)?;
        Ok(())
    }

    /// `CongrResult.mkDefault`.
    fn default_congruence(&mut self, lhs: Expr, rhs: Expr) -> R<Congruence> {
        if self.m.is_def_eq(lhs, rhs)? {
            return Ok(Congruence { lhs, rhs, proof: None });
        }
        for lemma in ["Subsingleton.elim", "proof_irrel_heq"] {
            if let Some(p) = self.observing(|me| me.mk_app_m(lemma, &[lhs, rhs]))? {
                return Ok(self.congruence_by(lhs, rhs, p));
            }
        }
        err("Could not generate congruence")
    }

    /// `CongrResult.mkDefault'`.
    fn default_congruence_no_holes(&mut self, walk: &Walk, lhs: Expr, rhs: Expr) -> R<Congruence> {
        if self.has_congr_hole(lhs, walk.since) || self.has_congr_hole(rhs, walk.since) {
            return err("a side still has a congruence hole");
        }
        self.default_congruence(lhs, rhs)
    }

    /// `mkCongrOfCHole?`.
    fn congruence_of_holes(&mut self, walk: &Walk, lhs: Expr, rhs: Expr) -> R<Option<Congruence>> {
        let (l, r) = (self.congr_hole(lhs, Some(walk.since)), self.congr_hole(rhs, Some(walk.since)));
        let ((l_is_lhs, val1, pf1), (r_is_lhs, val2, pf2)) = match (l, r) {
            (Some(l), Some(r)) => (l, r),
            (None, None) => return Ok(None),
            _ => return err("congr(...) failed: a side lost its congruence hole annotation."),
        };
        if !l_is_lhs || r_is_lhs {
            return err("congr(...) failed: a congruence hole leaked into the other side");
        }
        let (t1, t2) = (self.m.infer(pf1)?, self.m.infer(pf2)?);
        if !self.m.is_def_eq(t1, t2)? {
            return err("congr(...) failed: Elaborated types of congruence holes are not defeq.");
        }
        let ty = self.m.whnf(t1)?;
        let ty = self.m.instantiate_mvars(ty);
        if let Some([_, l, _, r]) = self.relation_sides(ty)
            && !(self.m.is_def_eq(val1, l)? && self.m.is_def_eq(val2, r)?)
        {
            return err("a side of the congruence hole is not the expected one");
        }
        Ok(Some(self.congruence_by(val1, val2, pf1)))
    }

    /// `mkCongrOfAux`.
    fn congruence(&mut self, walk: &mut Walk, depth: u32, lhs: Expr, rhs: Expr) -> R<Congruence> {
        if depth > 1000 {
            return err("congr(...) internal error: out of gas");
        }
        let (lhs, rhs) = (self.m.instantiate_mvars(lhs), self.m.instantiate_mvars(rhs));
        if let Some(c) = walk.done.get(&(lhs, rhs)) {
            return Ok(c.clone());
        }
        let c = self.with_inc_rec_depth(|me| me.congruence_step(walk, depth, lhs, rhs))?;
        walk.done.insert((lhs, rhs), c.clone());
        Ok(c)
    }

    fn congruence_step(&mut self, walk: &mut Walk, depth: u32, lhs: Expr, rhs: Expr) -> R<Congruence> {
        if let Some(c) = self.congruence_of_holes(walk, lhs, rhs)? {
            return Ok(c);
        }
        if self.m.st_ref().expr_eqv(lhs, rhs) {
            return Ok(Congruence { lhs: self.without_congr_holes(lhs), rhs: self.without_congr_holes(rhs), proof: None });
        }
        if !self.has_congr_hole(lhs, walk.since) && !self.has_congr_hole(rhs, walk.since) && self.m.is_def_eq(lhs, rhs)? {
            return Ok(Congruence { lhs, rhs, proof: None });
        }
        if self.m.is_proof(lhs)? || self.m.is_proof(rhs)? {
            return self.default_congruence(lhs, rhs);
        }
        let depth = depth + 1;
        match (self.m.st_ref().get(lhs), self.m.st_ref().get(rhs)) {
            (E::App(..), E::App(..)) => self.congruence_of_apps(walk, depth - 1, lhs, rhs),
            (E::Lam(x, bi, ld, lb), E::Lam(_, _, rd, rb)) => {
                self.congruence_under(walk, depth, (x, bi), (ld, rd), (lb, rb), "funext")
            }
            (E::Pi(x, bi, ld, lb), E::Pi(y, bi2, rd, rb)) => {
                if self.m.st_ref().has_loose_bvar(lb, 0) || self.m.st_ref().has_loose_bvar(rb, 0) {
                    return self.congruence_under(walk, depth, (x, bi), (ld, rd), (lb, rb), "pi_congr");
                }
                let dom = self.congruence(walk, depth, ld, rd)?;
                let body = self.congruence(walk, depth, lb, rb)?;
                let lhs = self.m.st().mk(E::Pi(x, bi, dom.lhs, body.lhs));
                let rhs = self.m.st().mk(E::Pi(y, bi2, dom.rhs, body.rhs));
                if dom.proof.is_none() && body.proof.is_none() {
                    return Ok(Congruence { lhs, rhs, proof: None });
                }
                let (p, q) = (self.congruence_eq(&dom)?, self.congruence_eq(&body)?);
                let p = self.mk_app_m("implies_congr", &[p, q])?;
                Ok(self.congruence_by(lhs, rhs, p))
            }
            (E::Let(_, _, lv, lb, _), E::Let(_, _, rv, rb, _)) => {
                let l = self.m.st().instantiate1(lb, lv);
                let r = self.m.st().instantiate1(rb, rv);
                self.congruence(walk, depth, l, r)
            }
            (E::MData(lk, l), E::MData(rk, r)) => {
                let c = self.congruence(walk, depth, l, r)?;
                Ok(Congruence { lhs: self.m.st().mdata(lk, c.lhs), rhs: self.m.st().mdata(rk, c.rhs), proof: c.proof })
            }
            (E::Proj(n1, i1, l), E::Proj(n2, i2, r)) => {
                if n1 != n2 || i1 != i2 {
                    return err("congr(...) failed: Incompatible primitive projections");
                }
                let c = self.congruence(walk, depth, l, r)?;
                self.congruence_is_defeq(&c)?;
                let lhs = self.m.st().mk(E::Proj(n1, i1, c.lhs));
                let rhs = self.m.st().mk(E::Proj(n2, i2, c.rhs));
                Ok(Congruence { lhs, rhs, proof: None })
            }
            _ => self.default_congruence_no_holes(walk, lhs, rhs),
        }
    }

    /// Two functions or two dependent function types with the same domain: `funext` or `pi_congr`, by `lemma`.
    fn congruence_under(
        &mut self,
        walk: &mut Walk,
        depth: u32,
        (x, bi): (crate::name::Name, BI),
        (ld, rd): (Expr, Expr),
        (lb, rb): (Expr, Expr),
        lemma: &str,
    ) -> R<Congruence> {
        let dom = self.congruence(walk, depth, ld, rd)?;
        self.congruence_is_defeq(&dom)?;
        let saved = self.m.lctx();
        let x = self.m.push_local(x, dom.lhs, None, bi, false);
        let r = (|| {
            let l = self.m.st().instantiate1(lb, x);
            let r = self.m.st().instantiate1(rb, x);
            let body = self.congruence(walk, depth, l, r)?;
            let (lhs, rhs) = if lemma == "funext" {
                (self.m.mk_lambda(&[x], body.lhs)?, self.m.mk_lambda(&[x], body.rhs)?)
            } else {
                (self.m.mk_forall(&[x], body.lhs)?, self.m.mk_forall(&[x], body.rhs)?)
            };
            if body.proof.is_none() {
                return Ok(Congruence { lhs, rhs, proof: None });
            }
            let p = self.congruence_eq(&body)?;
            let p = self.m.mk_lambda(&[x], p)?;
            let p = self.mk_app_m(lemma, &[p])?;
            Ok(self.congruence_by(lhs, rhs, p))
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `mkCongrOfApp`.
    fn congruence_of_apps(&mut self, walk: &mut Walk, depth: u32, lhs: Expr, rhs: Expr) -> R<Congruence> {
        let (largs, rargs) = (self.m.st_ref().app_args(lhs).1.to_vec(), self.m.st_ref().app_args(rhs).1.to_vec());
        if largs.len() != rargs.len() {
            return self.default_congruence_no_holes(walk, lhs, rhs);
        }
        // `getJointAppFns`: the longest common prefix, when the functions are the same.
        let (mut f, mut g, mut arity) = (lhs, rhs, 0);
        while !self.m.st_ref().expr_eqv(f, g) {
            let (E::App(f1, _), E::App(g1, _)) = (self.m.st_ref().get(f), self.m.st_ref().get(g)) else { break };
            (f, g) = (f1, g1);
            arity += 1;
        }
        if !self.m.st_ref().expr_eqv(f, g) {
            let (ft, gt) = (self.m.infer(f)?, self.m.infer(g)?);
            if !self.m.is_def_eq(ft, gt)? {
                return self.default_congruence_no_holes(walk, lhs, rhs);
            }
        }
        let skip = largs.len() - arity;
        let (largs, rargs) = (largs[skip..].to_vec(), rargs[skip..].to_vec());
        let head = self.congruence(walk, depth + 1, f, g)?;
        let proof = self.congruence_eq(&head)?;
        self.congruence_of_args(walk, depth, &largs, &rargs, Heads { at: 0, f: head.lhs, g: head.rhs, proof })
    }

    /// `mkCongrOfApp.go`: the arguments from `heads.at` on.
    fn congruence_of_args(&mut self, walk: &mut Walk, depth: u32, largs: &[Expr], rargs: &[Expr], heads: Heads) -> R<Congruence> {
        let arity = largs.len();
        let Heads { mut at, mut f, mut g, mut proof } = heads;
        let mut info = self.param_deps(f, arity - at)?;
        let mut info_at = at;
        while at < arity {
            if at - info_at >= info.len() {
                info = self.param_deps(f, arity - at)?;
                info_at = at;
                if info.is_empty() {
                    return err("congr(...) failed: function expected");
                }
            }
            let fwd = info[at - info_at].fwd;
            let arg = self.congruence(walk, depth + 1, largs[at], rargs[at])?;
            if arg.proof.is_none() {
                proof = self.mk_congr_fun(proof, arg.lhs)?;
            } else if !fwd {
                let eq = self.congruence_eq(&arg)?;
                proof = self.mk_congr(proof, eq)?;
            } else if !self.is_eq_refl(proof) {
                // The rest needs a lemma for one function: the two functions on the first arguments, then the second.
                let (mut l, mut r, mut p) = (f, g, proof);
                for &a in &largs[at..] {
                    let a = self.without_congr_holes(a);
                    p = self.mk_congr_fun(p, a)?;
                    l = self.m.st().app(l, a);
                    r = self.m.st().app(r, a);
                }
                let one = self.congruence_by(l, r, p);
                let refl = self.mk_eq_refl(g)?;
                let two = self.congruence_of_args(walk, depth, largs, rargs, Heads { at, f: g, g, proof: refl })?;
                let (lhs, rhs) = (one.lhs, two.rhs);
                let proof = match (&one.proof, &two.proof) {
                    (None, p) | (p, None) => p.clone(),
                    _ => Some(Arc::new(How::Trans(one, two))),
                };
                return Ok(Congruence { lhs, rhs, proof });
            } else {
                let n = self.param_deps(f, arity - at)?.len();
                let c = self.congruence_by_hcongr(walk, depth, (f, g), &largs[at..at + n], &rargs[at..at + n])?;
                if at + n >= arity {
                    return Ok(c);
                }
                proof = self.congruence_eq(&c)?;
                (f, g) = (c.lhs, c.rhs);
                at += n;
                info = self.param_deps(f, arity - at)?;
                info_at = at;
                continue;
            }
            f = self.m.st().app(f, arg.lhs);
            g = self.m.st().app(g, arg.rhs);
            at += 1;
        }
        Ok(self.congruence_by(f, g, proof))
    }

    /// `f` and `g`, the same function by definition, applied to arguments that others depend on: by `mkHCongrWithArity'`,
    /// whose equations that follow from those before them are proved, not asked for.
    fn congruence_by_hcongr(&mut self, walk: &mut Walk, depth: u32, (f, g): (Expr, Expr), largs: &[Expr], rargs: &[Expr]) -> R<Congruence> {
        let thm = self.mk_hcongr(f, largs.len())?;
        // For each equation, its proof from the parameters before it, if there is one.
        let saved = self.m.lctx();
        let mut solved = Vec::new();
        let r = (|| {
            let (mut ty, mut params) = (thm.ty, Vec::new());
            for _ in largs {
                for _ in 0..2 {
                    let E::Pi(x, _, d, b) = self.m.st_ref().get(ty) else { return err("hcongr: unexpected theorem type") };
                    let x = self.m.push_local(x, d, None, BI::Default, false);
                    params.push(x);
                    ty = self.m.st().instantiate1(b, x);
                }
                let E::Pi(e, _, d, b) = self.m.st_ref().get(ty) else { return err("hcongr: unexpected theorem type") };
                let proof = self.solve_congr(d, true)?;
                solved.push(match proof {
                    Some(p) => Some(self.m.mk_lambda(&params, p)?),
                    None => None,
                });
                let e = self.m.push_local(e, d, None, BI::Default, false);
                params.push(e);
                ty = self.m.st().instantiate1(b, e);
            }
            Ok(())
        })();
        self.m.set_lctx(saved);
        r?;
        let (mut args, mut ls, mut rs) = (Vec::new(), Vec::new(), Vec::new());
        for (i, solved) in solved.into_iter().enumerate() {
            let (l, r, e) = match solved {
                Some(p) => {
                    let (l, r) = (self.without_congr_holes(largs[i]), self.without_congr_holes(rargs[i]));
                    args.extend([l, r]);
                    let e = self.m.st().apps(p, &args);
                    args.truncate(args.len() - 2);
                    (l, r, e)
                }
                None => {
                    let c = self.congruence(walk, depth + 1, largs[i], rargs[i])?;
                    let e = match thm.kinds[i] {
                        CongrArgKind::HEq => self.congruence_heq(&c)?,
                        _ => self.congruence_eq(&c)?,
                    };
                    (c.lhs, c.rhs, e)
                }
            };
            args.extend([l, r, e]);
            ls.push(l);
            rs.push(r);
        }
        let (l, r) = (self.m.st().apps(f, &ls), self.m.st().apps(g, &rs));
        let proof = self.m.st().apps(thm.proof, &args);
        Ok(self.congruence_by(l, r, proof))
    }
}
