//! Mathlib's `positivity` (`Mathlib/Tactic/Positivity/Core.lean`), as Shomei's own: whether a term is positive, not
//! negative or not zero, by the extensions (`@[positivity]`) whose patterns match, by `norm_num`, by the canonical
//! order and by the hypotheses.
//!
//! As with `norm_num`, the extensions are those the environment records.  Where one that Shomei has no version of
//! could have said more, what is found is used, and a proof that is not found is left to the host.

mod extensions;

use super::Elab;
use super::lean_meta::unsupported;
use super::norm_num::{NRes, POSITIVITY_EXT, Ty};
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{MKind, R, Transparency, err};
use crate::syntax::Syntax;
use num_traits::Zero;

/// `Strictness`: what is known of a term, with its proof.
#[derive(Clone, Copy, Debug)]
pub(super) enum Sign {
    /// `0 < e`.
    Pos(Expr),
    /// `0 ≤ e`.
    Nonneg(Expr),
    /// `e ≠ 0`.
    Nonzero(Expr),
    None,
}

/// Which of the three a statement is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Kind {
    Pos,
    Nonneg,
    Nonzero,
}

/// A type with the zero and the order that the statements are about.
#[derive(Clone, Copy, Debug)]
pub(super) struct Place {
    t: Ty,
    /// `Zero α`.
    zero: Expr,
    /// `PartialOrder α`, if it has one.
    order: Option<Expr>,
}

/// A run: the places met, by type, and whether something was passed by that could have said more.
#[derive(Default)]
pub(super) struct Run {
    places: Vec<(Expr, Place)>,
    passed: Option<String>,
}

const NS: &str = "Mathlib.Meta.Positivity.";

impl<C: Core> Elab<C> {
    /// `positivity`.
    pub(in crate::elab) fn tac_positivity(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        if stx.arg(1).nargs() > 0 {
            return Err(unsupported("`positivity` with terms".to_string()));
        }
        let g = self.main_goal(goals)?;
        let target = self.enter_goal(g);
        let target = self.m.whnf_r(target)?;
        let mut run = Run::default();
        let found = self.observing(|me| me.positivity_solve(&mut run, target))?;
        let Some(p) = found else {
            if let Some(name) = run.passed {
                return Err(unsupported(format!("the positivity extension `{name}`")));
            }
            return err("failed to prove positivity/nonnegativity/nonzeroness");
        };
        let p = self.m.instantiate_mvars(p);
        self.m.assign(g, p);
        goals.remove(0);
        Ok(())
    }

    /// `solve` where a failure is nothing; `passed` is an extension left out that could have said more.
    pub(super) fn try_positivity(&mut self, target: Expr, passed: &mut Option<String>) -> R<Option<Expr>> {
        let mut run = Run::default();
        let found = self.observing(|me| me.positivity_solve(&mut run, target))?;
        if found.is_none() {
            *passed = run.passed;
        }
        Ok(found)
    }

    /// `bestResult`: whether `e` is positive, or only not negative, with the proof.
    pub(super) fn best_sign(&mut self, e: Expr) -> R<(bool, Expr)> {
        let mut run = Run::default();
        let pt = self.sign_place(&mut run, e)?;
        let found = self.caught(|me| me.sign_core(&mut run, &pt, e))?;
        match (found, run.passed) {
            (Some(Sign::Pos(p)), _) => Ok((true, p)),
            (_, Some(name)) => Err(unsupported(format!("the positivity extension `{name}`"))),
            (Some(Sign::Nonneg(p)), None) => Ok((false, p)),
            _ => err("could not establish the nonnegativity"),
        }
    }

    /// `solve`.
    fn positivity_solve(&mut self, run: &mut Run, target: Expr) -> R<Expr> {
        let (head, a) = self.head_name_args(target);
        let (kind, z, e, flip) = match (head.as_str(), &a[..]) {
            ("LE.le", &[_, _, z, e]) => (Kind::Nonneg, z, e, false),
            ("LT.lt", &[_, _, z, e]) => (Kind::Pos, z, e, false),
            _ => {
                let Some((_, a, b)) = self.ne_sides(target) else { return err("not a positivity goal") };
                let pt = self.sign_place(run, a)?;
                let zero = self.zero_of(&pt);
                if self.m.is_def_eq(b, zero)? { (Kind::Nonzero, b, a, false) } else { (Kind::Nonzero, a, b, true) }
            }
        };
        let pt = self.sign_place(run, e)?;
        let zero = self.zero_of(&pt);
        if !self.m.is_def_eq(z, zero)? {
            return err("not a positivity goal");
        }
        let r = self.sign_or_none(|me| me.sign_core(run, &pt, e))?;
        let p = self.sign_to(&pt, e, r, kind)?;
        if flip { self.mk_app_m("Ne.symm", &[p]) } else { Ok(p) }
    }

    /// `a` and `b` of `a ≠ b`, however it is written.
    pub(super) fn ne_sides(&mut self, t: Expr) -> Option<(Expr, Expr, Expr)> {
        let (head, a) = self.head_name_args(t);
        match (head.as_str(), &a[..]) {
            ("Ne", &[t, a, b]) => Some((t, a, b)),
            ("Not", &[p]) => match self.head_name_args(p) {
                (head, a) if head == "Eq" && a.len() == 3 => Some((a[0], a[1], a[2])),
                _ => None,
            },
            _ => None,
        }
    }

    // Statements.

    fn zero_of(&mut self, pt: &Place) -> Expr {
        let us = [pt.t.u];
        let lit = self.m.st().nat_lit(0);
        let inst = self.mk_const_app("Zero.toOfNat0", &us, &[pt.t.ty, pt.zero]);
        self.mk_const_app("OfNat.ofNat", &us, &[pt.t.ty, lit, inst])
    }

    /// `0 < e`, `0 ≤ e` or `e ≠ 0`; the first two are of a type with an order.
    fn sign_goal(&mut self, pt: &Place, e: Expr, kind: Kind) -> R<Expr> {
        let us = [pt.t.u];
        let ty = pt.t.ty;
        let zero = self.zero_of(pt);
        if kind == Kind::Nonzero {
            let u = self.m.st().lv.succ(pt.t.u);
            return Ok(self.mk_const_app("Ne", &[u], &[ty, e, zero]));
        }
        let Some(order) = pt.order else { return self.nn_fail() };
        let pre = self.mk_const_app("PartialOrder.toPreorder", &us, &[ty, order]);
        let (class, rel) = if kind == Kind::Pos { ("Preorder.toLT", "LT.lt") } else { ("Preorder.toLE", "LE.le") };
        let inst = self.mk_const_app(class, &us, &[ty, pre]);
        Ok(self.mk_const_app(rel, &us, &[ty, inst, zero, e]))
    }

    /// The lemma `name`, whose explicit proofs are `proofs`, as a proof that `e` is `kind`.
    fn sign_by(&mut self, pt: &Place, e: Expr, kind: Kind, name: &str, proofs: &[Expr]) -> R<Sign> {
        let goal = self.sign_goal(pt, e, kind)?;
        let p = self.lemma_for(name, goal, proofs)?;
        Ok(kind.sign(p))
    }

    /// The lemma `name` at `goal`: what the goal does not determine is determined by `proofs`, its explicit arguments
    /// that are left, and by instances.  Of a name `iff.mpr` the lemma is an equivalence, taken from right to left.
    fn lemma_for(&mut self, name: &str, goal: Expr, proofs: &[Expr]) -> R<Expr> {
        let old = self.m.transparency();
        self.m.set_transparency(Transparency::Default);
        let r = self.with_new_mctx_depth(|me| me.lemma_for_core(name, goal, proofs));
        self.m.set_transparency(old);
        r
    }

    fn lemma_for_core(&mut self, name: &str, goal: Expr, proofs: &[Expr]) -> R<Expr> {
        let (name, mpr) = name.strip_suffix(".mpr").map_or((name, false), |n| (n, true));
        let c = self.m.n(name);
        let (mut f, mut ty) = self.app_builder_const(c)?;
        let (mut explicit, mut insts) = (Vec::new(), Vec::new());
        while let E::Pi(n, bi, d, b) = self.m.st_ref().get(ty) {
            let m = self.m.new_mvar_named(d, if bi == BI::Inst { MKind::Synthetic } else { MKind::Natural }, n);
            match bi {
                BI::Default => explicit.push(m),
                BI::Inst => insts.push(m),
                _ => {}
            }
            f = self.m.st().app(f, m);
            ty = self.m.st().instantiate1(b, m);
        }
        let mut proofs = proofs.iter().copied();
        if mpr {
            let (head, a) = self.head_name_args(ty);
            let (&[p, q], true) = (&a[..], head == "Iff") else { return self.nn_fail() };
            let m = self.m.new_mvar_named(q, MKind::Natural, crate::name::Name::ANON);
            f = self.mk_const_app("Iff.mpr", &[], &[p, q, f, m]);
            explicit.push(m);
            ty = p;
        }
        if !self.m.is_def_eq(ty, goal)? {
            return err("the lemma does not apply");
        }
        for m in explicit {
            if self.m.is_assigned(self.mvar_id(m)) {
                continue;
            }
            let Some(p) = proofs.next() else { return self.nn_fail() };
            let (want, have) = (self.m.infer(m)?, self.m.infer(p)?);
            if !self.m.is_def_eq(want, have)? || !self.m.is_def_eq(m, p)? {
                return err("the lemma's hypothesis does not match");
            }
        }
        for m in insts {
            let ty = self.m.infer(m)?;
            let ty = self.m.instantiate_mvars(ty);
            let Some(v) = self.m.synth_instance(ty)? else { return err("failed to synthesize an instance") };
            if !self.m.is_def_eq(m, v)? {
                return err("an instance is not the one found");
            }
        }
        let f = self.m.instantiate_mvars(f);
        if self.m.st_ref().has_mvar(f) { self.nn_fail() } else { Ok(f) }
    }

    /// `r` as a proof that `e` is `kind`, where it says that much.
    fn sign_to(&mut self, pt: &Place, e: Expr, r: Sign, kind: Kind) -> R<Expr> {
        match (kind, r) {
            (Kind::Pos, Sign::Pos(p)) | (Kind::Nonneg, Sign::Nonneg(p)) | (Kind::Nonzero, Sign::Nonzero(p)) => Ok(p),
            (Kind::Nonneg, Sign::Pos(p)) => {
                let goal = self.sign_goal(pt, e, kind)?;
                self.lemma_for("le_of_lt", goal, &[p])
            }
            (Kind::Nonzero, Sign::Pos(p)) => {
                let goal = self.sign_goal(pt, e, kind)?;
                self.lemma_for("ne_of_gt", goal, &[p])
            }
            _ => self.nn_fail(),
        }
    }

    // The search.

    /// `catchNone`.
    fn sign_or_none(&mut self, f: impl FnOnce(&mut Self) -> R<Sign>) -> R<Sign> {
        Ok(self.observing(f)?.unwrap_or(Sign::None))
    }

    /// `orElse`: `r`, with what `f` adds to it.
    fn sign_or_else(&mut self, pt: &Place, e: Expr, r: Sign, f: impl FnOnce(&mut Self) -> R<Sign>) -> R<Sign> {
        if let Sign::Pos(_) = r {
            return Ok(r);
        }
        let more = self.sign_or_none(f)?;
        match (r, more) {
            (_, Sign::Pos(_)) | (Sign::None, _) => Ok(more),
            (Sign::Nonneg(p), Sign::Nonzero(q)) | (Sign::Nonzero(q), Sign::Nonneg(p)) => self.sign_by(pt, e, Kind::Pos, "lt_of_le_of_ne'", &[p, q]),
            _ => Ok(r),
        }
    }

    /// The type of `e` with the instances found for it.
    fn sign_place(&mut self, run: &mut Run, e: Expr) -> R<Place> {
        let t = self.infer_ty(e)?;
        if let Some((_, pt)) = run.places.iter().find(|(ty, _)| *ty == t.ty) {
            return Ok(*pt);
        }
        let zero = self.nn_synth("Zero", t)?;
        let goal = self.mk_const_app("PartialOrder", &[t.u], &[t.ty]);
        let order = self.nn_synth_ty(goal)?;
        let pt = Place { t, zero, order };
        run.places.push((t.ty, pt));
        Ok(pt)
    }

    /// `core` of a term of any type.
    fn sign_of(&mut self, run: &mut Run, e: Expr) -> R<Sign> {
        let pt = self.sign_place(run, e)?;
        self.sign_core(run, &pt, e)
    }

    /// `core`: a failure when nothing is found.
    fn sign_core(&mut self, run: &mut Run, pt: &Place, e: Expr) -> R<Sign> {
        let old = self.m.transparency();
        self.m.set_transparency(Transparency::Reducible);
        let r = self.with_inc_rec_depth(|me| me.sign_core_reducible(run, pt, e));
        self.m.set_transparency(old);
        match r? {
            Sign::None => err("nothing is known of the sign"),
            r => Ok(r),
        }
    }

    fn sign_core_reducible(&mut self, run: &mut Run, pt: &Place, e: Expr) -> R<Sign> {
        if !self.m.tick() {
            return Err(self.m.limit_error("positivity"));
        }
        let mut r = Sign::None;
        let table = self.ext_table(POSITIVITY_EXT);
        for i in self.m.dt_get_match(&table.tree, e)? {
            if let Sign::Pos(_) = r {
                break;
            }
            let declared = table.names[i as usize];
            let name = self.m.st_ref().names.display(declared).to_string();
            if !self.m.st_ref().names.builtin_in_force(declared) {
                run.passed = Some(name);
                continue;
            }
            // The extensions match up to unfolding: a redex is taken as what it reduces to.
            let reduced = self.m.st().head_beta(e);
            r = self.sign_or_else(pt, e, r, |me| me.sign_extension(run, &name, pt, reduced))?;
        }
        if pt.order.is_some() {
            r = self.sign_or_else(pt, e, r, |me| me.sign_by_norm_num(pt, e))?;
            r = self.sign_or_else(pt, e, r, |me| {
                me.sign_class("AddMonoid", pt, 0)?;
                me.sign_class("CanonicallyOrderedAdd", pt, 2)?;
                me.sign_by(pt, e, Kind::Nonneg, "zero_le", &[])
            })?;
        }
        for x in self.local_hyps() {
            match r {
                Sign::Pos(_) => break,
                Sign::Nonzero(_) if pt.order.is_none() => break,
                _ => {}
            }
            r = self.sign_or_else(pt, e, r, |me| me.sign_by_hyp(pt, e, x))?;
        }
        Ok(r)
    }

    /// `synthInstanceQ` of the class `name` at the type, `insts` the number of its instance arguments.
    fn sign_class(&mut self, name: &str, pt: &Place, insts: usize) -> R<Expr> {
        let c = self.m.n(name);
        let mut args = vec![Some(pt.t.ty)];
        args.resize(insts + 1, None);
        let old = self.m.transparency();
        self.m.set_transparency(Transparency::Default);
        let goal = self.mk_app_opt_m(c, &args);
        self.m.set_transparency(old);
        self.nn_synth_ty(goal?)?.map_or_else(|| self.nn_fail(), Ok)
    }

    /// `normNumPositivity`.
    fn sign_by_norm_num(&mut self, pt: &Place, e: Expr) -> R<Sign> {
        let yes = self.refl_bool(true);
        let by = |me: &mut Self, kind, lemma: &str, proofs: &[Expr]| me.sign_by(pt, e, kind, &format!("{NS}{lemma}"), proofs);
        match self.nn_derive(pt.t, e)? {
            NRes::Bool(..) => self.nn_fail(),
            NRes::Nat { lit, p, .. } => {
                let (kind, lemma, proofs) = if self.lit_of(lit).is_zero() { (Kind::Nonneg, "nonneg_of_isNat", vec![p]) } else { (Kind::Pos, "pos_of_isNat", vec![p, yes]) };
                if let Some(r) = self.observing(|me| by(me, kind, lemma, &proofs))? {
                    return Ok(r);
                }
                by(self, kind, &format!("{lemma}'"), &proofs)
            }
            NRes::NegNat { p, .. } => by(self, Kind::Nonzero, "nz_of_isNegNat", &[p, yes]),
            NRes::NNRat { p, .. } => by(self, Kind::Pos, "pos_of_isNNRat", &[p, yes]),
            NRes::NegNNRat { p, .. } => by(self, Kind::Nonzero, "nz_of_isRat", &[p, yes]),
        }
    }

    /// `compareHyp` and `compareHypNonzero`: what the hypothesis `x` says of `e`.
    fn sign_by_hyp(&mut self, pt: &Place, e: Expr, x: u32) -> R<Sign> {
        let p = self.m.st().fvar(x);
        let t = self.m.fdecl(x).ty;
        let t = self.m.instantiate_mvars(t);
        if !self.m.is_prop(t)? {
            return Ok(Sign::None);
        }
        let zero = self.zero_of(pt);
        let of_type = |me: &mut Self, ty: Expr| if ty == pt.t.ty { Ok(true) } else { me.m.is_def_eq(pt.t.ty, ty) };
        if let Some((ty, a, b)) = self.ne_sides(t) {
            if !of_type(self, ty)? {
                return Ok(Sign::None);
            }
            if self.m.is_def_eq(a, zero)? {
                return if self.m.is_def_eq(e, b)? { Ok(Sign::Nonzero(self.mk_app_m("Ne.symm", &[p])?)) } else { Ok(Sign::None) };
            }
            let ours = self.m.is_def_eq(b, zero)? && self.m.is_def_eq(e, a)?;
            return Ok(if ours { Sign::Nonzero(p) } else { Sign::None });
        }
        if pt.order.is_none() {
            return Ok(Sign::None);
        }
        let t = self.m.whnf_r(t)?;
        let (head, a) = self.head_name_args(t);
        let (ty, lo, hi) = match (head.as_str(), &a[..]) {
            ("LE.le" | "LT.lt", &[ty, _, lo, hi]) | ("Eq", &[ty, lo, hi]) => (ty, lo, hi),
            _ => return Ok(Sign::None),
        };
        if !of_type(self, ty)? {
            return Ok(Sign::None);
        }
        // What bounds `e`, and the proof that way round.
        let (lo, p, flipped) = if self.m.is_def_eq(e, hi)? {
            (lo, p, false)
        } else if head == "Eq" && self.m.is_def_eq(e, lo)? {
            (hi, p, true)
        } else {
            return Ok(Sign::None);
        };
        if self.m.is_def_eq(lo, zero)? {
            return match head.as_str() {
                "LE.le" => Ok(Sign::Nonneg(p)),
                "LT.lt" => Ok(Sign::Pos(p)),
                _ => self.sign_by(pt, e, Kind::Nonneg, if flipped { "ge_of_eq" } else { "le_of_eq" }, &[p]),
            };
        }
        let p = if flipped { self.mk_app_m("Eq.symm", &[p])? } else { p };
        let bound = self.sign_or_none(|me| me.sign_by_norm_num(pt, lo))?;
        let (kind, lemma, q) = match (head.as_str(), bound) {
            ("LE.le", Sign::Pos(q)) => (Kind::Pos, "lt_of_lt_of_le", q),
            ("LE.le", Sign::Nonneg(q)) => (Kind::Nonneg, "le_trans", q),
            ("LT.lt", Sign::Pos(q)) => (Kind::Pos, "lt_trans", q),
            ("LT.lt", Sign::Nonneg(q)) => (Kind::Pos, "lt_of_le_of_lt", q),
            ("Eq", Sign::Pos(q)) => (Kind::Pos, "lt_of_lt_of_eq", q),
            ("Eq", Sign::Nonneg(q)) => (Kind::Nonneg, "le_of_le_of_eq", q),
            ("Eq", Sign::Nonzero(q)) => (Kind::Nonzero, "ne_of_ne_of_eq'", q),
            _ => return Ok(Sign::None),
        };
        self.sign_by(pt, e, kind, lemma, &[q, p])
    }
}

impl Kind {
    fn sign(self, p: Expr) -> Sign {
        match self {
            Kind::Pos => Sign::Pos(p),
            Kind::Nonneg => Sign::Nonneg(p),
            Kind::Nonzero => Sign::Nonzero(p),
        }
    }
}
