//! Mathlib's simproc `cancelIso` (`Mathlib/Tactic/CategoryTheory/CancelIso.lean`): `f ≫ g` and `f ≫ g ≫ h` with `g`
//! the inverse of `f`.
use super::Elab;
use super::push::Head;
use super::simp::{SRes, Step};
use crate::core::Core;
use crate::expr::Expr;
use crate::meta::R;

const NS: &str = "Mathlib.Tactic.CategoryTheory.CancelIso.";

impl<C: Core> Elab<C> {
    /// `tryCancelPair`: a proof of `inv f = g`, for `f : x ⟶ y` and `g : y ⟶ z`.
    fn try_cancel_pair(&mut self, [c, x, y, z, f, g]: [Expr; 6]) -> R<Option<Expr>> {
        if !self.m.new_depth(|m| m.is_def_eq(z, x))? {
            return Ok(None);
        }
        let inv = self.m.n("CategoryTheory.inv");
        let Some(inv_f) = self.caught(|me| me.mk_app_opt_m(inv, &[Some(c), None, Some(x), Some(y), Some(f), None]))? else { return Ok(None) };
        let left = self.push_plain(Head::Const(inv), inv_f)?;
        let right = self.push_plain(Head::Const(inv), g)?;
        if !self.m.new_depth(|m| m.is_def_eq(left.expr, right.expr))? {
            return Ok(None);
        }
        let p = match left.proof {
            Some(p) => p,
            None => self.mk_eq_refl(inv_f)?,
        };
        let q = match right.proof {
            Some(q) => self.mk_eq_symm(q)?,
            None => self.mk_eq_refl(g)?,
        };
        self.mk_eq_trans(p, q).map(Some)
    }

    /// `cancelIsoSimproc`.
    pub(super) fn cancel_iso(&mut self, e: Expr) -> R<Step> {
        let pass = Ok(Step::Continue(None));
        let (comp, id) = (self.m.n("CategoryTheory.CategoryStruct.comp"), self.m.n("CategoryTheory.CategoryStruct.id"));
        // `let_expr` and `match_expr`: up to instantiated variables and annotations.
        let e = self.m.instantiate_mvars(e);
        let e = self.cleanup_annotations(e);
        let Some(&[c, cat, x, y, t, f, g]) = self.match_app(e, comp, 7).as_deref() else { return pass };
        let clean = self.m.instantiate_mvars(g);
        let clean = self.cleanup_annotations(clean);
        if let Some(&[_, _, _, z, _, g, h]) = self.match_app(clean, comp, 7).as_deref() {
            let Some(p) = self.try_cancel_pair([c, x, y, z, f, g])? else { return pass };
            let lemma = self.m.n(&format!("{NS}hom_inv_id_of_eq_assoc"));
            let p = self.mk_app_opt_m(lemma, &[Some(c), None, Some(x), Some(y), Some(f), None, Some(g), Some(p), None, Some(h)])?;
            return Ok(Step::Done(SRes::new(h, Some(p))));
        }
        let Some(p) = self.try_cancel_pair([c, x, y, t, f, g])? else { return pass };
        let lemma = self.m.n(&format!("{NS}hom_inv_id_of_eq"));
        let p = self.mk_app_opt_m(lemma, &[Some(c), None, Some(x), Some(y), Some(f), None, Some(g), Some(p)])?;
        let one = self.mk_app_opt_m(id, &[Some(c), Some(cat), Some(x)])?;
        Ok(Step::Done(SRes::new(one, Some(p))))
    }
}
