//! Preprocessing: `grind`'s normalizer, then the marks and forms the core works on (Lean's `Grind/Simp.lean`,
//! `SimpUtil.lean`'s context, `MarkNestedSubsingletons.lean`, `MatchDiscrOnly.lean`, `Util.lean`).
#![forbid(unsafe_code)]
use super::Grind;
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::simp::{SRes, SimpCfg, SimpCtx};
use crate::expr::{E, Expr};
use crate::level::LevelStore;
use crate::meta::R;
use crate::meta::infer::LB3;
use crate::name::Name;
use rustc_hash::FxHashMap;

/// `QuickResult`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Quick {
    No,
    Proof,
    Decidable,
    Undef,
}

impl<C: Core> Elab<C> {
    /// `Grind.getSimpContext` with `Grind.getSimprocs`.
    pub(super) fn gr_simp_ctx(&mut self, cfg: &super::Config) -> R<SimpCtx> {
        let set = self.m.n("Lean.Meta.Grind.normExt");
        let mut ctx = SimpCtx::new(
            vec![set],
            SimpCfg {
                arith: true,
                zeta: cfg.zeta,
                zeta_delta: cfg.zeta_delta,
                bit_vec_of_nat: false,
                catch_runtime: false,
                warn_exponents: false,
                implicit_def_eq_proofs: false,
                ..SimpCfg::default()
            },
        );
        ctx.base = Some(set);
        self.add_set_state(&mut ctx, set);
        for n in ["GE.ge", "GT.gt", "Nat.cast", "Bool.xor", "Ne"] {
            let n = self.m.n(n);
            if self.m.find(n).is_some() {
                ctx.unfold.insert(n);
            }
        }
        for n in ["List.reduceReplicate", "reduceCtorEq", "BitVec.reduceShiftLeftShiftLeft", "BitVec.reduceShiftRightShiftRight"] {
            let n = self.m.n(n);
            ctx.erased_simprocs.insert(n);
        }
        // Lean's own simprocs are recorded under `simp`: all are in `seval` too, but the two of nested shifts erased above.
        let sets = [self.m.n("simp"), self.m.n("seval"), self.m.n("sevalprocAttr")];
        self.lean_meta_simprocs(&mut ctx, true, &sets, &[])?;
        let names = super::names::GNames::new(&mut self.m.st().names);
        let sym = self.sym_new(Default::default());
        ctx.grind = Some(std::sync::Arc::new((names, sym)));
        Ok(ctx)
    }

    /// `simpCore`.
    pub(super) fn gr_simp(&mut self, g: &mut Grind, e: Expr) -> R<SRes> {
        let mut ctx = std::mem::take(&mut g.simp);
        let r = self.simp_catching_runtime(&mut ctx, e);
        g.simp = ctx;
        r
    }

    /// `preprocessImpl`.
    pub(super) fn gr_preprocess(&mut self, g: &mut Grind, e: Expr) -> R<SRes> {
        let e = self.m.instantiate_mvars(e);
        let mut r = self.gr_simp(g, e)?;
        let mut e = self.m.instantiate_mvars(r.expr);
        e = self.sym_unfold_reducible(e)?;
        // `abstractNestedProofs` makes lemmas of the proofs in `e`, which stay as they are here.
        e = self.gr_mark_nested(g, e)?;
        e = self.gr_erase_mdata(e);
        e = self.sym_fold_projs(e)?;
        e = self.sym_normalize_levels(e);
        r.expr = e;
        // `eraseSimpMatchDiscrsOnly` and `replacePreMatchCond`.
        for (from, n, to) in [(g.n.simp_match_discrs_only, 2, None), (g.n.pre_match_cond, 1, Some(g.n.match_cond))] {
            let new = self.gr_unmark(r.expr, from, n, to, &mut FxHashMap::default());
            if new != r.expr {
                let eq = self.mk_app_m("Eq", &[r.expr, new])?;
                let refl = self.mk_eq_refl(new)?;
                let h = self.mk_const_app("id", &[LevelStore::ZERO], &[eq, refl]);
                r = self.trans(r, SRes::new(new, Some(h)))?;
            }
        }
        let e = self.gr_canon(g, r.expr)?;
        r.expr = self.gr_share(g, e)?;
        Ok(r)
    }

    /// `preprocessLight`.
    pub(super) fn gr_preprocess_light(&mut self, g: &mut Grind, e: Expr) -> R<Expr> {
        let e = self.m.instantiate_mvars(e);
        let e = self.sym_unfold_reducible(e)?;
        let e = self.gr_mark_nested(g, e)?;
        let e = self.gr_erase_mdata(e);
        let e = self.sym_fold_projs(e)?;
        let e = self.sym_normalize_levels(e);
        let e = self.gr_canon(g, e)?;
        self.gr_share(g, e)
    }

    /// `eraseIrrelevantMData`: annotations outside functions and `let`s.
    pub(super) fn gr_erase_mdata(&mut self, e: Expr) -> Expr {
        self.gr_erase_mdata_go(e, &mut FxHashMap::default())
    }

    fn gr_erase_mdata_go(&mut self, e: Expr, cache: &mut FxHashMap<Expr, Expr>) -> Expr {
        match self.m.st_ref().get(e) {
            E::MData(_, b) => return self.gr_erase_mdata_go(b, cache),
            E::App(..) | E::Pi(..) | E::Proj(..) => {}
            _ => return e,
        }
        if let Some(&r) = cache.get(&e) {
            return r;
        }
        let r = self.gr_map_parts(e, &mut |me, x| me.gr_erase_mdata_go(x, cache));
        cache.insert(e, r);
        r
    }

    /// `eraseSimpMatchDiscrsOnly` and `replacePreMatchCond`: applications of `from` to `n` arguments replaced by the
    /// last one, or by `to` of it.
    fn gr_unmark(&mut self, e: Expr, from: Name, n: usize, to: Option<Name>, cache: &mut FxHashMap<Expr, Expr>) -> Expr {
        if let Some(&r) = cache.get(&e) {
            return r;
        }
        let marked = self.gr_args(e, from, n).map(|a| a[n - 1]);
        let x = match (marked, to) {
            (Some(a), Some(c)) => {
                let c = self.m.st().cnst(c, &[]);
                self.m.st().app(c, a)
            }
            (Some(a), None) => a,
            (None, _) => e,
        };
        let r = self.gr_map_parts(x, &mut |me, x| me.gr_unmark(x, from, n, to, cache));
        cache.insert(e, r);
        r
    }

    /// `e` with `f` of each of its parts.
    pub(super) fn gr_map_parts(&mut self, e: Expr, f: &mut dyn FnMut(&mut Self, Expr) -> Expr) -> Expr {
        match self.m.st_ref().get(e) {
            E::App(..) => {
                let (h, args) = self.m.st_ref().app_args(e);
                let h = f(self, h);
                let args: Vec<Expr> = args.iter().map(|&a| f(self, a)).collect();
                self.m.st().apps(h, &args)
            }
            E::Lam(n, bi, d, b) => {
                let (d, b) = (f(self, d), f(self, b));
                self.m.st().lam(n, bi, d, b)
            }
            E::Pi(n, bi, d, b) => {
                let (d, b) = (f(self, d), f(self, b));
                self.m.st().pi(n, bi, d, b)
            }
            E::Let(n, t, v, b, nd) => {
                let (t, v, b) = (f(self, t), f(self, v), f(self, b));
                self.m.st().mk(E::Let(n, t, v, b, nd))
            }
            E::Proj(n, i, b) => {
                let b = f(self, b);
                self.m.st().mk(E::Proj(n, i, b))
            }
            E::MData(k, b) => {
                let b = f(self, b);
                self.m.st().mdata(k, b)
            }
            _ => e,
        }
    }

    // Nested proofs and decidability instances.

    fn mk_quick_result(&mut self, g: &Grind, t: Expr) -> Quick {
        if self.m.st_ref().head_const(t) == Some(g.n.decidable) {
            return Quick::Decidable;
        }
        match self.m.engine().is_prop_quick(t) {
            LB3::True => Quick::Proof,
            LB3::Undef => Quick::Undef,
            LB3::False => match self.m.st_ref().get(t) {
                E::Sort(_) | E::Pi(..) => Quick::No,
                _ => match self.m.st_ref().head_const(t).and_then(|c| self.m.const_kind(c)) {
                    Some(crate::env::Kind::Induct { .. }) => Quick::No,
                    _ => Quick::Undef,
                },
            },
        }
    }

    /// `classifyArrow`.
    fn mk_quick_arrow(&mut self, g: &Grind, head: Expr, args: &[Expr]) -> Quick {
        let (mut t, mut i) = (head, 0);
        while i < args.len() {
            t = match self.m.st_ref().get(t) {
                E::Pi(_, _, _, b) => {
                    i += 1;
                    b
                }
                E::MData(_, b) => b,
                _ => return Quick::Undef,
            };
        }
        if let E::BVar(k) = self.m.st_ref().get(t) {
            let k = k as usize;
            return if k < i { self.mk_quick_result(g, args[i - 1 - k]) } else { Quick::Undef };
        }
        self.mk_quick_result(g, t)
    }

    /// `isProofOrDecidableQuick`.
    fn mk_quick(&mut self, g: &Grind, e: Expr) -> Quick {
        match self.m.st_ref().get(e) {
            E::Nat(_) | E::BigNat(_) | E::Str(_) | E::Sort(_) | E::Pi(..) => Quick::No,
            E::BVar(_) | E::MVar(_) | E::Proj(..) => Quick::Undef,
            E::MData(_, b) | E::Let(_, _, _, b, _) => self.mk_quick(g, b),
            E::Lam(_, _, _, b) => match self.mk_quick(g, b) {
                Quick::Decidable => Quick::No,
                q => q,
            },
            E::FVar(_) | E::Const(..) | E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(e);
                let head = match self.m.st_ref().get(f) {
                    E::FVar(x) => self.m.fdecl(x).ty,
                    E::Const(c, us) => {
                        let Some(d) = self.m.find(c) else { return Quick::Undef };
                        let (ty, ps) = (d.ty, d.lparams.clone());
                        let us = self.m.st_ref().lv.list_get(us).to_vec();
                        self.m.st().instantiate_lparams(ty, &ps, &us)
                    }
                    _ => return Quick::Undef,
                };
                self.mk_quick_arrow(g, head, &args)
            }
        }
    }

    /// `isProofOrDecidable`: the proposition `e` proves, or (`true`) the one it decides.
    fn mk_subsingleton(&mut self, g: &Grind, e: Expr) -> R<Option<(Expr, bool)>> {
        match self.mk_quick(g, e) {
            Quick::No => return Ok(None),
            Quick::Proof => return Ok(Some((self.m.infer(e)?, false))),
            Quick::Decidable | Quick::Undef => {}
        }
        let t = self.m.infer(e)?;
        if self.m.is_prop(t)? {
            return Ok(Some((t, false)));
        }
        let t = self.m.whnf_core(t)?;
        Ok(self.gr_args(t, g.n.decidable, 1).map(|a| (a[0], true)))
    }

    /// `markNestedSubsingletons`.
    pub(super) fn gr_mark_nested(&mut self, g: &Grind, e: Expr) -> R<Expr> {
        self.mk_visit(g, e, &mut FxHashMap::default())
    }

    /// `markProof`.
    pub(super) fn gr_mark_proof(&mut self, g: &Grind, e: Expr) -> R<Expr> {
        if self.m.st_ref().head_const(e) == Some(g.n.nested_proof) {
            return Ok(e);
        }
        let p = self.m.infer(e)?;
        let p = self.mk_preprocess(g, p, &mut FxHashMap::default())?;
        Ok(self.mk_const_app("Lean.Grind.nestedProof", &[], &[p, e]))
    }

    /// `markNestedSubsingletons.preprocess`.
    fn mk_preprocess(&mut self, g: &Grind, e: Expr, cache: &mut FxHashMap<Expr, Expr>) -> R<Expr> {
        let e = self.m.instantiate_mvars(e);
        let e = self.sym_beta_reduce_all(e);
        let e = self.sym_unfold_reducible(e)?;
        let e = self.mk_visit(g, e, cache)?;
        let e = self.gr_erase_mdata(e);
        let e = self.sym_fold_projs(e)?;
        Ok(self.sym_normalize_levels(e))
    }

    fn mk_visit(&mut self, g: &Grind, e: Expr, cache: &mut FxHashMap<Expr, Expr>) -> R<Expr> {
        let (f, args) = self.m.st_ref().app_args(e);
        if args.len() == 2
            && self.m.st_ref().const_name(f).is_some_and(|c| c == g.n.nested_proof || c == g.n.nested_decidable)
        {
            return Ok(e);
        }
        if let Some(&r) = cache.get(&e) {
            return Ok(r);
        }
        if let Some((p, dec)) = self.mk_subsingleton(g, e)? {
            let p = self.with_inc_rec_depth(|me| me.mk_preprocess(g, p, cache))?;
            let r = self.mk_const_app(if dec { "Lean.Grind.nestedDecidable" } else { "Lean.Grind.nestedProof" }, &[], &[p, e]);
            cache.insert(e, r);
            return Ok(r);
        }
        let r = match self.m.st_ref().get(e) {
            E::App(..) => {
                let mut new = args.to_vec();
                for a in &mut new {
                    *a = self.with_inc_rec_depth(|me| me.mk_visit(g, *a, cache))?;
                }
                if new[..] == args[..] { e } else { self.m.st().apps(f, &new) }
            }
            E::Proj(n, i, b) => {
                let b = self.mk_visit(g, b, cache)?;
                self.m.st().mk(E::Proj(n, i, b))
            }
            E::MData(k, b) => {
                let b = self.mk_visit(g, b, cache)?;
                self.m.st().mdata(k, b)
            }
            E::Pi(..) | E::Lam(..) => {
                let saved = self.m.lctx();
                let r = self.mk_visit_binders(g, e, cache);
                self.m.set_lctx(saved);
                r?
            }
            _ => return Ok(e),
        };
        cache.insert(e, r);
        Ok(r)
    }

    fn mk_visit_binders(&mut self, g: &Grind, e: Expr, cache: &mut FxHashMap<Expr, Expr>) -> R<Expr> {
        let forall = matches!(self.m.st_ref().get(e), E::Pi(..));
        let mut xs = Vec::new();
        let mut modified = false;
        let mut b = e;
        loop {
            let (n, bi, d, body) = match self.m.st_ref().get(b) {
                E::Pi(n, bi, d, body) if forall => (n, bi, d, body),
                E::Lam(n, bi, d, body) if !forall => (n, bi, d, body),
                _ => break,
            };
            let d = self.m.st().instantiate_rev(d, &xs);
            let d2 = self.with_inc_rec_depth(|me| me.mk_visit(g, d, cache))?;
            modified |= d != d2;
            xs.push(self.m.push_local(n, d2, None, bi, false));
            b = body;
        }
        let b = self.m.st().instantiate_rev(b, &xs);
        let b2 = self.with_inc_rec_depth(|me| me.mk_visit(g, b, cache))?;
        if !modified && b == b2 {
            return Ok(e);
        }
        if forall { self.m.mk_forall(&xs, b2) } else { self.m.mk_lambda(&xs, b2) }
    }
}
