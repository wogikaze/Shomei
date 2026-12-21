//! Lean's `addSmartUnfoldingDef`: `f._sunfold`, the recursive pre-definition with the matches on the recursion
//! argument marked, which `whnf` unfolds instead of `f`'s `.brecOn` value.
use super::super::Elab;
use super::PreDef;
use crate::core::Core;
use crate::expr::{E, Expr, KVal};
use crate::meta::{R, err};
use crate::name::Name;

impl<C: Core> Elab<C> {
    /// Lean's `mkAnnotation kind e`.
    fn annotate(&mut self, kind: &str, e: Expr) -> Expr {
        let k = self.m.n(kind);
        let kv = self.m.st().kv(&[(k, KVal::Bool(true))]);
        self.m.st().mdata(kv, e)
    }

    /// Lean's `addSmartUnfoldingDefAux`: the `_sunfold` pre-definition of `p`.
    pub(super) fn smart_unfolding_pre_def(&mut self, p: &PreDef, rec_fns: &[(Name, usize)]) -> R<PreDef> {
        let name = self.m.st().names.str(p.name, "_sunfold");
        let value = self.sunfold_visit(rec_fns, p.value)?;
        Ok(PreDef { name, value, modifiers: super::Modifiers::default(), ..p.clone() })
    }

    fn sunfold_visit(&mut self, rec_fns: &[(Name, usize)], e: Expr) -> R<Expr> {
        match self.m.st_ref().get(e) {
            E::Lam(..) => {
                let saved = self.m.lctx();
                let r = (|| {
                    let (xs, b) = self.lambda_telescope(e);
                    let b = self.sunfold_visit(rec_fns, b)?;
                    self.m.mk_lambda(&xs, b)
                })();
                self.m.set_lctx(saved);
                r
            }
            E::Pi(..) => {
                let saved = self.m.lctx();
                let r = (|| {
                    let (xs, b) = self.m.forall_telescope(e);
                    let b = self.sunfold_visit(rec_fns, b)?;
                    self.m.mk_forall(&xs, b)
                })();
                self.m.set_lctx(saved);
                r
            }
            E::Let(x, t, v, b, nd) => {
                let v = self.sunfold_visit(rec_fns, v)?;
                let saved = self.m.lctx();
                let r = (|| {
                    let y = self.m.push_local(x, t, Some(v), crate::expr::BI::Default, nd);
                    let b = self.m.st().instantiate1(b, y);
                    let b = self.sunfold_visit(rec_fns, b)?;
                    self.let_close(y, b, true)
                })();
                self.m.set_lctx(saved);
                r
            }
            E::MData(kv, b) => {
                let b = self.sunfold_visit(rec_fns, b)?;
                Ok(self.m.st().mdata(kv, b))
            }
            E::Proj(s, i, b) => {
                let b = self.sunfold_visit(rec_fns, b)?;
                Ok(self.m.st().mk(E::Proj(s, i, b)))
            }
            E::App(..) => {
                if let Some(mut ma) = self.match_matcher_app(e, false)
                    && rec_fns.iter().any(|&(f, pos)| self.rec_arg_has_loose_bvars_at(f, pos, e))
                {
                    for k in 0..ma.alts.len() {
                        let n = ma.alt_num_params[k];
                        let saved = self.m.lctx();
                        let r = (|| {
                            let (xs, body) = self.lambda_bounded(ma.alts[k], n);
                            if xs.len() != n {
                                return err("unexpected matcher application alternative");
                            }
                            let body = self.sunfold_visit(rec_fns, body)?;
                            let body = if self.has_annotation(body, "sunfoldMatch") { body } else { self.annotate("sunfoldMatchAlt", body) };
                            self.m.mk_lambda(&xs, body)
                        })();
                        self.m.set_lctx(saved);
                        ma.alts[k] = r?;
                    }
                    let m = self.matcher_app_to_expr(&ma);
                    return Ok(self.annotate("sunfoldMatch", m));
                }
                let (g, args) = self.m.st_ref().app_args(e);
                let g = self.sunfold_visit(rec_fns, g)?;
                let mut out = Vec::new();
                for &a in args.iter() {
                    out.push(self.sunfold_visit(rec_fns, a)?);
                }
                Ok(self.m.st().apps(g, &out))
            }
            _ => Ok(e),
        }
    }

    /// Whether `e` contains an annotation `kind`.
    fn has_annotation(&self, e: Expr, kind: &str) -> bool {
        let st = self.m.st_ref();
        let mut seen = rustc_hash::FxHashSet::default();
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            match st.get(e) {
                E::MData(kv, x) => {
                    if st.annotation_key(kv) == Some(kind) {
                        return true;
                    }
                    stack.push(x)
                }
                E::App(f, a) => stack.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::Proj(_, _, x) => stack.push(x),
                _ => {}
            }
        }
        false
    }
}
