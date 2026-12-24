//! Cbv's control-flow simprocs (`Cbv/ControlFlow`, `Sym/Simp/ControlFlow`'s `simpCond`) and its other built-in cbv
//! simprocs (`BuiltinCbvSimprocs`): `ite`, `dite`, `decide` and `cond` take a branch once the condition evaluates (by
//! the `Decidable` instance's `decide` field when it does not reduce to `True` or `False`); `Or` and `And`
//! short-circuit; literal arrays and strings compute.
use super::{Builtin, Cbv};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::sym::simp::{SimpCx, SymRes};
use crate::expr::{BI, E, Expr};
use crate::level::Level;
use crate::meta::{R, Transparency as T};
use crate::name::Name;

/// Which control-flow construct a shared helper handles.
#[derive(Clone, Copy, PartialEq)]
enum Ite {
    Ite,
    DIte,
}

impl<C: Core> Elab<C> {
    fn levels_of(&self, f: Expr) -> Vec<Level> {
        match self.m.st_ref().get(f) {
            E::Const(_, us) => self.m.st_ref().lv.list_get(us).to_vec(),
            _ => Vec::new(),
        }
    }

    fn cnst_app(&mut self, n: &str, us: &[Level], args: &[Expr]) -> Expr {
        let c = self.m.n(n);
        let c = self.m.st().cnst(c, us);
        self.m.st().apps(c, args)
    }

    /// Lean's `Expr.replaceFn`: `e`'s head constant replaced by `n` (same universe levels).
    fn replace_fn(&mut self, e: Expr, n: &str) -> Expr {
        let (f, args) = self.m.st_ref().app_args(e);
        let us = self.levels_of(f);
        self.cnst_app(n, &us, &args)
    }

    /// Lean's `getBoundedAppFn k`: `e` without its last `k` arguments.
    fn bounded_app_fn(&self, mut e: Expr, k: usize) -> Expr {
        for _ in 0..k {
            if let E::App(f, _) = self.m.st_ref().get(e) {
                e = f;
            }
        }
        e
    }

    /// Lean's `rewriteDecidableInstance`: for `inst : Decidable p`, the arguments of the instance's function that `p`
    /// mentions simplified, the result for `p = p'` and the instance for `p'`.
    fn rewrite_decidable_instance(&mut self, cx: &mut SimpCx<'_, C>, inst: Expr) -> R<(SymRes, Expr)> {
        let (f, args) = self.m.st_ref().app_args(inst);
        if args.is_empty() {
            return Ok((SymRes::RFL, inst));
        }
        let ty = self.m.infer(f)?;
        let saved = self.m.lctx();
        let (vars, body) = self.m.forall_telescope_reducing(ty)?;
        let body = self.m.whnf(body)?;
        let dec = cx.sym.ns.decidable;
        let p = match self.match_app(body, dec, 1) {
            Some(a) if vars.len() == args.len() => Some(self.m.mk_lambda(&vars, a[0])),
            _ => None,
        };
        self.m.set_lctx(saved);
        let Some(p) = p else { return Ok((SymRes::RFL, inst)) };
        let p = self.sym_share(cx.sym, p?)?;
        let pa = self.sym_apps(cx.sym, p, &args)?;
        let res = self.sym_simp_app_arg_range(cx, pa, 0, args.len())?;
        match res {
            SymRes::Rfl { .. } => Ok((res, inst)),
            SymRes::Step { e: e2, proof, done, cd } => {
                let (_, args2) = self.m.st_ref().app_args(e2);
                let b = self.m.st().beta(p, &args2);
                let b = self.sym_share_inc(cx.sym, b)?;
                let inst2 = self.m.st().apps(f, &args2);
                Ok((SymRes::Step { e: b, proof, done, cd }, inst2))
            }
        }
    }

    /// The `Decidable.intro _ b h` fields `(b, h)` of an instance.
    fn decidable_intro(&mut self, ns_intro: Name, inst: Expr) -> Option<(Expr, Expr)> {
        let a = self.match_app(inst, ns_intro, 3)?;
        Some((a[1], a[2]))
    }

    /// Lean's `matchIteDecidable`/`matchDIteDecidable`: the branch of an instance `Decidable.intro _ b h` with `b` a
    /// literal.
    fn match_ite_decidable(&mut self, cx: &mut SimpCx<'_, C>, which: Ite, f: Expr, args: [Expr; 5], inst_to_match: Expr) -> R<Option<SymRes>> {
        let [alpha, c, inst, a, b] = args;
        let ns = cx.sym.ns.clone();
        let Some((bv, hp)) = self.decidable_intro(ns.decidable_intro, inst_to_match) else { return Ok(None) };
        let us = self.levels_of(f);
        let is_true = self.match_app(bv, ns.bool_true, 0).is_some();
        let is_false = self.match_app(bv, ns.bool_false, 0).is_some();
        if !is_true && !is_false {
            return Ok(None);
        }
        Ok(Some(match (which, is_true) {
            (Ite::Ite, true) => SymRes::step(a, self.cnst_app("Lean.Sym.ite_true", &us, &[alpha, c, inst, a, b, hp])),
            (Ite::Ite, false) => SymRes::step(b, self.cnst_app("Lean.Sym.ite_false", &us, &[alpha, c, inst, a, b, hp])),
            (Ite::DIte, true) => {
                let a2 = self.m.st().beta(a, &[hp]);
                let a2 = self.sym_share_inc(cx.sym, a2)?;
                SymRes::step(a2, self.cnst_app("Lean.Sym.dite_true", &us, &[alpha, c, inst, a, b, hp]))
            }
            (Ite::DIte, false) => {
                let b2 = self.m.st().beta(b, &[hp]);
                let b2 = self.sym_share_inc(cx.sym, b2)?;
                SymRes::step(b2, self.cnst_app("Lean.Sym.dite_false", &us, &[alpha, c, inst, a, b, hp]))
            }
        }))
    }

    /// Lean's `matchIteDecidableCongr`/`matchDIteDecidableCongr`: as `match_ite_decidable`, the condition simplified
    /// to `c'` by `h`.
    #[allow(clippy::too_many_arguments)]
    fn match_ite_decidable_congr(&mut self, cx: &mut SimpCx<'_, C>, which: Ite, f: Expr, args: [Expr; 5], c2: Expr, h: Expr, inst2: Expr) -> R<Option<SymRes>> {
        let [alpha, c, inst, a, b] = args;
        let ns = cx.sym.ns.clone();
        let Some((bv, hp)) = self.decidable_intro(ns.decidable_intro, inst2) else { return Ok(None) };
        let us = self.levels_of(f);
        let is_true = self.match_app(bv, ns.bool_true, 0).is_some();
        let is_false = self.match_app(bv, ns.bool_false, 0).is_some();
        if !is_true && !is_false {
            return Ok(None);
        }
        Ok(Some(match (which, is_true) {
            (Ite::Ite, true) => SymRes::step(a, self.cnst_app("Lean.Sym.ite_true_congr", &us, &[alpha, c, inst, a, b, c2, h, hp])),
            (Ite::Ite, false) => SymRes::step(b, self.cnst_app("Lean.Sym.ite_false_congr", &us, &[alpha, c, inst, a, b, c2, h, hp])),
            (Ite::DIte, true) => {
                let hp2 = self.cnst_app("Eq.mpr_prop", &[], &[c, c2, h, hp]);
                let a2 = self.m.st().beta(a, &[hp2]);
                let a2 = self.sym_share_inc(cx.sym, a2)?;
                SymRes::step(a2, self.cnst_app("Lean.Sym.dite_true_congr", &us, &[alpha, c, inst, a, b, c2, h, hp]))
            }
            (Ite::DIte, false) => {
                let hp2 = self.cnst_app("Eq.mpr_not", &[], &[c, c2, h, hp]);
                let b2 = self.m.st().beta(b, &[hp2]);
                let b2 = self.sym_share_inc(cx.sym, b2)?;
                SymRes::step(b2, self.cnst_app("Lean.Sym.dite_false_congr", &us, &[alpha, c, inst, a, b, c2, h, hp]))
            }
        }))
    }

    /// `decide c` evaluated through the instance's `decide` field (Lean's `project? inst 0` under the opaque guard at
    /// implicit transparency): the result's Boolean and its proof, `None` when the instance does not reduce to a
    /// constructor.
    fn decide_by_field(&mut self, cbv: &Cbv, cx: &mut SimpCx<'_, C>, c: Expr, inst: Expr) -> R<Option<(Expr, Expr, bool)>> {
        let reduced = self.with_cbv_guard(cbv, T::Implicit, |me| {
            let w = me.m.whnf(inst)?;
            me.m.project_core(w, 0)
        })?;
        let Some(reduced) = reduced else { return Ok(None) };
        let ns = cx.sym.ns.clone();
        let decide = self.m.st().cnst(ns.decide, &[]);
        let decide = self.m.st().apps(decide, &[c, inst]);
        let reduced = self.sym_share_inc(cx.sym, reduced)?;
        let one = self.m.st().lv.one();
        let bool_t = self.m.st().cnst(ns.bool, &[]);
        let er = self.m.st().cnst(ns.eq_refl, &[one]);
        let refl = self.m.st().apps(er, &[bool_t, reduced]);
        let r = self.sym_simp(cx, reduced)?;
        let r = self.sym_eq_trans_result(cx.sym, decide, reduced, refl, r, false)?;
        let SymRes::Step { e: bv, proof: hb, cd, .. } = r else { unreachable!("an `Eq.trans` result is a step") };
        Ok(Some((bv, hb, cd)))
    }

    /// Lean's `simpAndMatchIteDecidable`/`simpAndMatchDIteDecidable`.
    fn simp_and_match_ite(&mut self, cbv: &Cbv, cx: &mut SimpCx<'_, C>, which: Ite, f: Expr, args: [Expr; 5], fallback: SymRes) -> R<SymRes> {
        let [alpha, c, inst, a, b] = args;
        let us = self.levels_of(f);
        if let Some((bv, hb, cd)) = self.decide_by_field(cbv, cx, c, inst)? {
            if cx.sym.is_btrue(bv) {
                return Ok(match which {
                    Ite::Ite => SymRes::step_cd(a, self.cnst_app("Lean.Sym.ite_of_decide_eq_true", &us, &[alpha, c, inst, a, b, hb]), cd),
                    Ite::DIte => {
                        let h = self.cnst_app("of_decide_eq_true", &[], &[c, inst, hb]);
                        let h = self.sym_share(cx.sym, h)?;
                        let a2 = self.m.st().beta(a, &[h]);
                        let a2 = self.sym_share_inc(cx.sym, a2)?;
                        SymRes::step_cd(a2, self.cnst_app("Lean.Sym.dite_true", &us, &[alpha, c, inst, a, b, h]), cd)
                    }
                });
            }
            if cx.sym.is_bfalse(bv) {
                return Ok(match which {
                    Ite::Ite => SymRes::step_cd(b, self.cnst_app("Lean.Sym.ite_of_decide_eq_false", &us, &[alpha, c, inst, a, b, hb]), cd),
                    Ite::DIte => {
                        let h = self.cnst_app("of_decide_eq_false", &[], &[c, inst, hb]);
                        let h = self.sym_share(cx.sym, h)?;
                        let b2 = self.m.st().beta(b, &[h]);
                        let b2 = self.sym_share_inc(cx.sym, b2)?;
                        SymRes::step_cd(b2, self.cnst_app("Lean.Sym.dite_false", &us, &[alpha, c, inst, a, b, h]), cd)
                    }
                });
            }
            return Ok(fallback);
        }
        let ri = self.sym_simp(cx, inst)?;
        let (target, cd) = match ri {
            SymRes::Rfl { cd, .. } => (inst, cd),
            SymRes::Step { e, cd, .. } => (e, cd),
        };
        let r = self.match_ite_decidable(cx, which, f, args, target)?.unwrap_or(fallback);
        Ok(r.or_cd(cd))
    }

    /// Lean's `simpAndMatchIteDecidableCongr`/`simpAndMatchDIteDecidableCongr`.
    #[allow(clippy::too_many_arguments)]
    fn simp_and_match_ite_congr(&mut self, cbv: &Cbv, cx: &mut SimpCx<'_, C>, which: Ite, f: Expr, args: [Expr; 5], c2: Expr, h: Expr, inst2: Expr, fallback: &mut dyn FnMut(&mut Self, &mut SimpCx<'_, C>) -> R<SymRes>) -> R<SymRes> {
        let [alpha, c, inst, a, b] = args;
        let us = self.levels_of(f);
        if let Some((bv, hb, cd)) = self.decide_by_field(cbv, cx, c2, inst2)? {
            if cx.sym.is_btrue(bv) {
                return Ok(match which {
                    Ite::Ite => SymRes::step_cd(a, self.cnst_app("Lean.Sym.ite_of_decide_eq_true_congr", &us, &[alpha, c, inst, a, b, c2, h, inst2, hb]), cd),
                    Ite::DIte => {
                        let hc2 = self.cnst_app("of_decide_eq_true", &[], &[c2, inst2, hb]);
                        let hc2 = self.sym_share(cx.sym, hc2)?;
                        let hc = self.cnst_app("Eq.mpr_prop", &[], &[c, c2, h, hc2]);
                        let a2 = self.m.st().beta(a, &[hc]);
                        let a2 = self.sym_share_inc(cx.sym, a2)?;
                        SymRes::step_cd(a2, self.cnst_app("Lean.Sym.dite_true_congr", &us, &[alpha, c, inst, a, b, c2, h, hc2]), cd)
                    }
                });
            }
            if cx.sym.is_bfalse(bv) {
                return Ok(match which {
                    Ite::Ite => SymRes::step_cd(b, self.cnst_app("Lean.Sym.ite_of_decide_eq_false_congr", &us, &[alpha, c, inst, a, b, c2, h, inst2, hb]), cd),
                    Ite::DIte => {
                        let hc2 = self.cnst_app("of_decide_eq_false", &[], &[c2, inst2, hb]);
                        let hc2 = self.sym_share(cx.sym, hc2)?;
                        let hc = self.cnst_app("Eq.mpr_not", &[], &[c, c2, h, hc2]);
                        let b2 = self.m.st().beta(b, &[hc]);
                        let b2 = self.sym_share_inc(cx.sym, b2)?;
                        SymRes::step_cd(b2, self.cnst_app("Lean.Sym.dite_false_congr", &us, &[alpha, c, inst, a, b, c2, h, hc2]), cd)
                    }
                });
            }
            return fallback(self, cx);
        }
        let ri = self.sym_simp(cx, inst2)?;
        let (target, cd) = match ri {
            SymRes::Rfl { cd, .. } => (inst2, cd),
            SymRes::Step { e, cd, .. } => (e, cd),
        };
        let r = match self.match_ite_decidable_congr(cx, which, f, args, c2, h, target)? {
            Some(r) => r,
            None => fallback(self, cx)?,
        };
        Ok(r.or_cd(cd))
    }

    /// Lean's `simpIteCbv` and `simpDIteCbv`.
    fn cbv_simp_ite_core(&mut self, cbv: &Cbv, cx: &mut SimpCx<'_, C>, which: Ite, e: Expr) -> R<SymRes> {
        let n = self.m.st_ref().app_nargs(e);
        if n < 5 {
            return Ok(SymRes::rfl(true, false));
        }
        self.sym_propagate_over_applied(cx, e, n - 5, &mut |me, cx, e| me.cbv_simp_ite_go(cbv, cx, which, e))
    }

    fn cbv_simp_ite_go(&mut self, cbv: &Cbv, cx: &mut SimpCx<'_, C>, which: Ite, e: Expr) -> R<SymRes> {
        let ns = cx.sym.ns.clone();
        let head = if which == Ite::Ite { ns.ite } else { ns.dite };
        let e = self.sym_cleanup_annotations(e);
        let Some(xs) = self.match_app(e, head, 5) else { return Ok(SymRes::RFL) };
        let f = self.m.st_ref().app_fn(e);
        let args = [xs[0], xs[1], xs[2], xs[3], xs[4]];
        let [alpha, c, inst, a, b] = args;
        let us = self.levels_of(f);
        match self.sym_simp(cx, c)? {
            SymRes::Rfl { cd, .. } => {
                if cx.sym.is_true(c) {
                    return Ok(match which {
                        Ite::Ite => SymRes::step_cd(a, self.cnst_app("ite_true", &us, &[alpha, inst, a, b]), cd),
                        Ite::DIte => {
                            let ti = self.m.st().cnst(ns.true_intro, &[]);
                            let a2 = self.m.st().beta(a, &[ti]);
                            let a2 = self.sym_share_inc(cx.sym, a2)?;
                            SymRes::step_cd(a2, self.cnst_app("dite_true", &us, &[alpha, inst, a, b]), cd)
                        }
                    });
                }
                if cx.sym.is_false(c) {
                    return Ok(match which {
                        Ite::Ite => SymRes::step_cd(b, self.cnst_app("ite_false", &us, &[alpha, inst, a, b]), cd),
                        Ite::DIte => {
                            let nf = self.m.st().cnst(ns.not_false, &[]);
                            let b2 = self.m.st().beta(b, &[nf]);
                            let b2 = self.sym_share_inc(cx.sym, b2)?;
                            SymRes::step_cd(b2, self.cnst_app("dite_false", &us, &[alpha, inst, a, b]), cd)
                        }
                    });
                }
                self.simp_and_match_ite(cbv, cx, which, f, args, SymRes::rfl(true, cd))
            }
            SymRes::Step { e: c2, proof: h, cd, .. } => {
                if cx.sym.is_true(c2) {
                    return Ok(match which {
                        Ite::Ite => {
                            let p = self.replace_fn(e, "ite_eq_left_of_eq_true");
                            SymRes::step_cd(a, self.m.st().app(p, h), cd)
                        }
                        Ite::DIte => {
                            let hh = self.of_eq_true_core(c, h, ns.eq_true, ns.of_eq_true);
                            let hh = self.sym_share(cx.sym, hh)?;
                            let a2 = self.m.st().beta(a, &[hh]);
                            let a2 = self.sym_share_inc(cx.sym, a2)?;
                            let p = self.replace_fn(e, "dite_eq_left_of_eq_true");
                            SymRes::step_cd(a2, self.m.st().app(p, h), cd)
                        }
                    });
                }
                if cx.sym.is_false(c2) {
                    return Ok(match which {
                        Ite::Ite => {
                            let p = self.replace_fn(e, "ite_eq_right_of_eq_false");
                            SymRes::step_cd(b, self.m.st().app(p, h), cd)
                        }
                        Ite::DIte => {
                            let hh = self.of_eq_true_core(c, h, ns.eq_false, ns.of_eq_false);
                            let hh = self.sym_share(cx.sym, hh)?;
                            let b2 = self.m.st().beta(b, &[hh]);
                            let b2 = self.sym_share_inc(cx.sym, b2)?;
                            let p = self.replace_fn(e, "dite_eq_right_of_eq_false");
                            SymRes::step_cd(b2, self.m.st().app(p, h), cd)
                        }
                    });
                }
                let (cond_res, inst2) = self.rewrite_decidable_instance(cx, inst)?;
                match cond_res {
                    SymRes::Rfl { cd, .. } => self.simp_and_match_ite(cbv, cx, which, f, args, SymRes::rfl(true, cd)),
                    SymRes::Step { e: c2, proof: h, cd, .. } => {
                        let mut fallback = |me: &mut Self, cx: &mut SimpCx<'_, C>| -> R<SymRes> {
                            let e2 = me.bounded_app_fn(e, 4);
                            match which {
                                Ite::Ite => {
                                    let ne = me.sym_apps(cx.sym, e2, &[c2, inst2, a, b])?;
                                    let p = me.replace_fn(e, "Lean.Sym.ite_cond_congr");
                                    let hh = me.m.st().apps(p, &[c2, inst2, h]);
                                    Ok(SymRes::Step { e: ne, proof: hh, done: true, cd })
                                }
                                Ite::DIte => {
                                    let h = me.sym_share(cx.sym, h)?;
                                    let hn = me.m.n("h");
                                    let b0 = me.m.st().bvar(0);
                                    let mpr = me.cnst_app("Eq.mpr_prop", &[], &[c, c2, h, b0]);
                                    let ab = me.m.st().beta(a, &[mpr]);
                                    let la = me.m.st().lam(hn, BI::Default, c2, ab);
                                    let la = me.sym_share_inc(cx.sym, la)?;
                                    let notc = me.cnst_app("Not", &[], &[c2]);
                                    let mpn = me.cnst_app("Eq.mpr_not", &[], &[c, c2, h, b0]);
                                    let bb = me.m.st().beta(b, &[mpn]);
                                    let lb = me.m.st().lam(hn, BI::Default, notc, bb);
                                    let lb = me.sym_share_inc(cx.sym, lb)?;
                                    let ne = me.sym_apps(cx.sym, e2, &[c2, inst2, la, lb])?;
                                    let p = me.replace_fn(e, "Lean.Sym.dite_cond_congr");
                                    let hh = me.m.st().apps(p, &[c2, inst2, h]);
                                    Ok(SymRes::Step { e: ne, proof: hh, done: true, cd })
                                }
                            }
                        };
                        self.simp_and_match_ite_congr(cbv, cx, which, f, args, c2, h, inst2, &mut fallback)
                    }
                }
            }
        }
    }

    /// Lean's `mkOfEqTrueCore`/`mkOfEqFalseCore`: `p` of `eq_true p` (`eq_false p`), else `of_eq_true c h`.
    fn of_eq_true_core(&mut self, c: Expr, h: Expr, intro: Name, elim: Name) -> Expr {
        if let Some(a) = self.match_app(h, intro, 2) {
            return a[1];
        }
        let f = self.m.st().cnst(elim, &[]);
        self.m.st().apps(f, &[c, h])
    }

    pub(super) fn cbv_simp_ite(&mut self, cbv: &Cbv, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        self.cbv_simp_ite_core(cbv, cx, Ite::Ite, e)
    }

    pub(super) fn cbv_simp_dite(&mut self, cbv: &Cbv, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        self.cbv_simp_ite_core(cbv, cx, Ite::DIte, e)
    }

    /// Lean's `simpDecideCbv`.
    pub(super) fn cbv_simp_decide(&mut self, cbv: &Cbv, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let n = self.m.st_ref().app_nargs(e);
        if n < 2 {
            return Ok(SymRes::rfl(true, false));
        }
        self.sym_propagate_over_applied(cx, e, n - 2, &mut |me, cx, e| me.cbv_simp_decide_go(cbv, cx, e))
    }

    fn cbv_simp_decide_go(&mut self, cbv: &Cbv, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let ns = cx.sym.ns.clone();
        let Some(xs) = self.match_app(e, ns.decide, 2) else { return Ok(SymRes::RFL) };
        let (p, inst) = (xs[0], xs[1]);
        let (bt, bf) = (cx.sym.shared.btrue, cx.sym.shared.bfalse);
        match self.sym_simp(cx, p)? {
            SymRes::Rfl { cd, .. } => {
                if cx.sym.is_true(p) {
                    return Ok(SymRes::step_cd(bt, self.cnst_app("decide_true", &[], &[inst]), cd));
                }
                if cx.sym.is_false(p) {
                    return Ok(SymRes::step_cd(bf, self.cnst_app("decide_false", &[], &[inst]), cd));
                }
                self.simp_and_match_decide(cbv, cx, p, inst, SymRes::rfl(true, cd))
            }
            SymRes::Step { e: p2, proof: hp, cd, .. } => {
                if cx.sym.is_true(p2) {
                    return Ok(SymRes::step_cd(bt, self.cnst_app("Lean.Sym.decide_prop_eq_true", &[], &[p, inst, hp]), cd));
                }
                if cx.sym.is_false(p2) {
                    return Ok(SymRes::step_cd(bf, self.cnst_app("Lean.Sym.decide_prop_eq_false", &[], &[p, inst, hp]), cd));
                }
                let (cond_res, inst2) = self.rewrite_decidable_instance(cx, inst)?;
                match cond_res {
                    SymRes::Rfl { cd, .. } => self.simp_and_match_decide(cbv, cx, p, inst, SymRes::rfl(true, cd)),
                    SymRes::Step { e: p2, proof: hp, cd, .. } => self.simp_and_match_decide_congr(cbv, cx, p, p2, hp, inst, inst2, cd),
                }
            }
        }
    }

    /// Lean's `matchDecideDecidable` (with `simp`'s result of the instance as `inst_to_match`).
    fn match_decide(&mut self, cx: &mut SimpCx<'_, C>, p: Expr, inst: Expr, inst_to_match: Expr, congr: Option<(Expr, Expr)>) -> Option<SymRes> {
        let ns = cx.sym.ns.clone();
        let (bv, hp) = self.decidable_intro(ns.decidable_intro, inst_to_match)?;
        let (bt, bf) = (cx.sym.shared.btrue, cx.sym.shared.bfalse);
        let is_true = self.match_app(bv, ns.bool_true, 0).is_some();
        let is_false = self.match_app(bv, ns.bool_false, 0).is_some();
        match (is_true, is_false, congr) {
            (true, _, None) => Some(SymRes::step(bt, self.cnst_app("Lean.Sym.decide_isTrue", &[], &[p, inst, hp]))),
            (_, true, None) => Some(SymRes::step(bf, self.cnst_app("Lean.Sym.decide_isFalse", &[], &[p, inst, hp]))),
            (true, _, Some((p2, h))) => Some(SymRes::step(bt, self.cnst_app("Lean.Sym.decide_isTrue_congr", &[], &[p, p2, h, inst, hp]))),
            (_, true, Some((p2, h))) => Some(SymRes::step(bf, self.cnst_app("Lean.Sym.decide_isFalse_congr", &[], &[p, p2, h, inst, hp]))),
            _ => None,
        }
    }

    /// Lean's `simpAndMatchDecideDecidable`.
    fn simp_and_match_decide(&mut self, cbv: &Cbv, cx: &mut SimpCx<'_, C>, p: Expr, inst: Expr, fallback: SymRes) -> R<SymRes> {
        let reduced = self.with_cbv_guard(cbv, T::Implicit, |me| {
            let w = me.m.whnf(inst)?;
            me.m.project_core(w, 0)
        })?;
        if let Some(r) = reduced {
            let r = self.sym_share_inc(cx.sym, r)?;
            let one = self.m.st().lv.one();
            let bool_t = self.m.st().cnst(cx.sym.ns.bool, &[]);
            let er = self.m.st().cnst(cx.sym.ns.eq_refl, &[one]);
            let refl = self.m.st().apps(er, &[bool_t, r]);
            return Ok(SymRes::step(r, refl));
        }
        let ri = self.sym_simp(cx, inst)?;
        let (target, cd) = match ri {
            SymRes::Rfl { cd, .. } => (inst, cd),
            SymRes::Step { e, cd, .. } => (e, cd),
        };
        let r = self.match_decide(cx, p, inst, target, None).unwrap_or(fallback);
        Ok(r.or_cd(cd))
    }

    /// Lean's `simpAndMatchDecideDecidableCongr` with its fallback (`decide p'` rebuilt).
    #[allow(clippy::too_many_arguments)]
    fn simp_and_match_decide_congr(&mut self, cbv: &Cbv, cx: &mut SimpCx<'_, C>, p: Expr, p2: Expr, h: Expr, inst: Expr, inst2: Expr, cd0: bool) -> R<SymRes> {
        let reduced = self.with_cbv_guard(cbv, T::Implicit, |me| {
            let w = me.m.whnf(inst2)?;
            me.m.project_core(w, 0)
        })?;
        if let Some(r) = reduced {
            let r = self.sym_share_inc(cx.sym, r)?;
            let one = self.m.st().lv.one();
            let bool_t = self.m.st().cnst(cx.sym.ns.bool, &[]);
            let er = self.m.st().cnst(cx.sym.ns.eq_refl, &[one]);
            let refl = self.m.st().apps(er, &[bool_t, r]);
            let pr = self.cnst_app("Lean.Sym.decide_eq_congr", &[], &[p, p2, h, inst, inst2, r, refl]);
            return Ok(SymRes::step(r, pr));
        }
        let ri = self.sym_simp(cx, inst2)?;
        let (target, cd) = match ri {
            SymRes::Rfl { cd, .. } => (inst2, cd),
            SymRes::Step { e, cd, .. } => (e, cd),
        };
        let r = match self.match_decide(cx, p, inst, target, Some((p2, h))) {
            Some(r) => r,
            None => {
                let d = self.m.st().cnst(cx.sym.ns.decide, &[]);
                let d = self.sym_share(cx.sym, d)?;
                let ne = self.sym_apps(cx.sym, d, &[p2, inst2])?;
                let pr = self.cnst_app("Decidable.decide.congr_simp", &[], &[p, p2, h, inst, inst2]);
                SymRes::Step { e: ne, proof: pr, done: true, cd: cd0 }
            }
        };
        Ok(r.or_cd(cd))
    }

    /// Lean's `simpCond`.
    pub(super) fn cbv_simp_cond(&mut self, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let n = self.m.st_ref().app_nargs(e);
        if n < 4 {
            return Ok(SymRes::rfl(true, false));
        }
        self.sym_propagate_over_applied(cx, e, n - 4, &mut |me, cx, e| me.cbv_simp_cond_go(cx, e))
    }

    fn cbv_simp_cond_go(&mut self, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let ns = cx.sym.ns.clone();
        let e = self.sym_cleanup_annotations(e);
        let Some(xs) = self.match_app(e, ns.cond, 4) else { return Ok(SymRes::RFL) };
        let f = self.m.st_ref().app_fn(e);
        let us = self.levels_of(f);
        let (alpha, c, a, b) = (xs[0], xs[1], xs[2], xs[3]);
        match self.sym_simp(cx, c)? {
            SymRes::Rfl { cd, .. } => {
                if cx.sym.is_btrue(c) {
                    Ok(SymRes::step_cd(a, self.cnst_app("cond_true", &us, &[alpha, a, b]), cd))
                } else if cx.sym.is_bfalse(c) {
                    Ok(SymRes::step_cd(b, self.cnst_app("cond_false", &us, &[alpha, a, b]), cd))
                } else {
                    Ok(SymRes::rfl(true, cd))
                }
            }
            SymRes::Step { e: c2, proof: h, cd, .. } => {
                if cx.sym.is_btrue(c2) {
                    let p = self.replace_fn(e, "Lean.Sym.cond_cond_eq_true");
                    Ok(SymRes::step_cd(a, self.m.st().app(p, h), cd))
                } else if cx.sym.is_bfalse(c2) {
                    let p = self.replace_fn(e, "Lean.Sym.cond_cond_eq_false");
                    Ok(SymRes::step_cd(b, self.m.st().app(p, h), cd))
                } else {
                    let e2 = self.bounded_app_fn(e, 3);
                    let ne = self.sym_apps(cx.sym, e2, &[c2, a, b])?;
                    let p = self.replace_fn(e, "Lean.Sym.cond_cond_congr");
                    let hh = self.m.st().apps(p, &[c2, h]);
                    Ok(SymRes::Step { e: ne, proof: hh, done: true, cd })
                }
            }
        }
    }

    /// Lean's `simpOr`.
    pub(super) fn cbv_simp_or(&mut self, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let or = self.m.n("Or");
        let Some(xs) = self.match_app(e, or, 2) else { return Ok(SymRes::RFL) };
        let (a, b) = (xs[0], xs[1]);
        let t = cx.sym.shared.true_;
        let e = self.sym_cleanup_annotations(e);
        match self.sym_simp(cx, a)? {
            SymRes::Rfl { .. } => {
                if cx.sym.is_true(a) {
                    Ok(SymRes::Step { e: t, proof: self.cnst_app("true_or", &[], &[b]), done: true, cd: false })
                } else if cx.sym.is_false(a) {
                    Ok(SymRes::step(b, self.cnst_app("false_or", &[], &[b])))
                } else {
                    Ok(SymRes::RFL)
                }
            }
            SymRes::Step { e: a2, proof: ha, .. } => {
                if cx.sym.is_true(a2) {
                    let p = self.replace_fn(e, "Lean.Sym.or_eq_true_left");
                    Ok(SymRes::Step { e: t, proof: self.m.st().app(p, ha), done: true, cd: false })
                } else if cx.sym.is_false(a2) {
                    let p = self.replace_fn(e, "Lean.Sym.or_eq_right");
                    Ok(SymRes::step(b, self.m.st().app(p, ha)))
                } else {
                    Ok(SymRes::RFL)
                }
            }
        }
    }

    /// Lean's `simpAnd`.
    pub(super) fn cbv_simp_and(&mut self, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let and = self.m.n("And");
        let Some(xs) = self.match_app(e, and, 2) else { return Ok(SymRes::RFL) };
        let (a, b) = (xs[0], xs[1]);
        let fl = cx.sym.shared.false_;
        let e = self.sym_cleanup_annotations(e);
        match self.sym_simp(cx, a)? {
            SymRes::Rfl { .. } => {
                if cx.sym.is_false(a) {
                    Ok(SymRes::Step { e: fl, proof: self.cnst_app("false_and", &[], &[b]), done: true, cd: false })
                } else if cx.sym.is_true(a) {
                    Ok(SymRes::step(b, self.cnst_app("true_and", &[], &[b])))
                } else {
                    Ok(SymRes::RFL)
                }
            }
            SymRes::Step { e: a2, proof: ha, .. } => {
                if cx.sym.is_false(a2) {
                    let p = self.replace_fn(e, "Lean.Sym.and_eq_false_left");
                    Ok(SymRes::Step { e: fl, proof: self.m.st().app(p, ha), done: true, cd: false })
                } else if cx.sym.is_true(a2) {
                    let p = self.replace_fn(e, "Lean.Sym.and_eq_left");
                    Ok(SymRes::step(b, self.m.st().app(p, ha)))
                } else {
                    Ok(SymRes::RFL)
                }
            }
        }
    }

    /// Cbv's `getListLitElems`.
    fn list_lit_elems(&mut self, cx: &SimpCx<'_, C>, mut e: Expr) -> Option<Vec<Expr>> {
        let ns = cx.sym.ns.clone();
        let mut out = Vec::new();
        loop {
            if self.match_app(e, ns.list_nil, 1).is_some() {
                return Some(out);
            }
            let a = self.match_app(e, ns.list_cons, 3)?;
            out.push(a[1]);
            e = a[2];
        }
    }

    /// Cbv's `getArrayLitElems?`.
    fn array_lit_elems(&mut self, cx: &SimpCx<'_, C>, e: Expr) -> Option<Vec<Expr>> {
        let mk = self.m.n("Array.mk");
        let a = self.match_app(e, mk, 2)?;
        self.list_lit_elems(cx, a[1])
    }

    /// Lean's `simpArrayGetElem`.
    pub(super) fn cbv_simp_array_get_elem(&mut self, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let ge = self.m.n("GetElem.getElem");
        let Some(xs) = self.match_app(e, ge, 8) else { return Ok(SymRes::RFL) };
        let Some(elems) = self.array_lit_elems(cx, xs[5]) else { return Ok(SymRes::RFL) };
        let Some(idx) = self.sym_nat_value(cx.sym, xs[6]) else { return Ok(SymRes::RFL) };
        let Some(r) = usize::try_from(idx).ok().and_then(|i| elems.get(i).copied()) else { return Ok(SymRes::RFL) };
        let h = self.sym_eq_refl(cx.sym, r)?;
        Ok(SymRes::step(r, h))
    }

    /// Lean's `simpArrayGetElem?`.
    pub(super) fn cbv_simp_array_get_elem_opt(&mut self, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let ge = self.m.n("GetElem?.getElem?");
        let Some(xs) = self.match_app(e, ge, 7) else { return Ok(SymRes::RFL) };
        let alpha = xs[2];
        let Some(elems) = self.array_lit_elems(cx, xs[5]) else { return Ok(SymRes::RFL) };
        let Some(idx) = self.sym_nat_value(cx.sym, xs[6]) else { return Ok(SymRes::RFL) };
        let sl = self.sym_level(cx.sym, alpha)?;
        let crate::level::LNode::Succ(u) = self.m.st_ref().lv.get(sl) else { return Ok(SymRes::RFL) };
        let r = match usize::try_from(idx).ok().and_then(|i| elems.get(i).copied()) {
            Some(x) => self.cnst_app("Option.some", &[u], &[alpha, x]),
            None => self.cnst_app("Option.none", &[u], &[alpha]),
        };
        let r = self.sym_share_inc(cx.sym, r)?;
        let h = self.sym_eq_refl(cx.sym, r)?;
        Ok(SymRes::step(r, h))
    }

    pub(in crate::elab) fn mk_str_lit(&mut self, s: &str) -> Expr {
        let i = self.m.st().ex.strs.intern(s.into());
        self.m.st().mk(E::Str(i))
    }

    fn mk_char(&mut self, c: u32) -> Expr {
        let n = self.m.st().nat_lit(c as u64);
        self.cnst_app("Char.ofNat", &[], &[n])
    }

    /// Lean's string simprocs (`simpStringAppend`, `simpStringPush`, `simpStringSingleton`, `simpStringOfList`,
    /// `simpStringToList`).
    pub(super) fn cbv_simp_string(&mut self, cx: &mut SimpCx<'_, C>, which: Builtin, e: Expr) -> R<SymRes> {
        let E::App(f, last) = self.m.st_ref().get(e) else { return Ok(SymRes::RFL) };
        let prev = match self.m.st_ref().get(f) {
            E::App(_, a) => Some(a),
            _ => None,
        };
        let ch = |me: &mut Self, cx: &SimpCx<'_, C>, x: Expr| me.sym_char_value(cx.sym, x).and_then(char::from_u32);
        let r = match which {
            Builtin::StringAppend => {
                let (Some(a), Some(b)) = (prev.and_then(|p| self.sym_string_value(p)), self.sym_string_value(last)) else { return Ok(SymRes::RFL) };
                self.mk_str_lit(&(a + &b))
            }
            Builtin::StringPush => {
                let Some(mut s) = prev.and_then(|p| self.sym_string_value(p)) else { return Ok(SymRes::RFL) };
                let Some(c) = ch(self, cx, last) else { return Ok(SymRes::RFL) };
                s.push(c);
                self.mk_str_lit(&s)
            }
            Builtin::StringSingleton => {
                let Some(c) = ch(self, cx, last) else { return Ok(SymRes::RFL) };
                self.mk_str_lit(&c.to_string())
            }
            Builtin::StringOfList => {
                let Some(elems) = self.list_lit_elems(cx, last) else { return Ok(SymRes::RFL) };
                let mut s = String::new();
                for x in elems {
                    let Some(c) = ch(self, cx, x) else { return Ok(SymRes::RFL) };
                    s.push(c);
                }
                self.mk_str_lit(&s)
            }
            _ => {
                let Some(s) = self.sym_string_value(last) else { return Ok(SymRes::RFL) };
                let char_t = self.cnst_app("Char", &[], &[]);
                let zero = Level(0);
                let mut l = self.cnst_app("List.nil", &[zero], &[char_t]);
                for c in s.chars().rev() {
                    let x = self.mk_char(c as u32);
                    l = self.cnst_app("List.cons", &[zero], &[char_t, x, l]);
                }
                l
            }
        };
        let r = self.sym_share_inc(cx.sym, r)?;
        let h = self.sym_eq_refl(cx.sym, r)?;
        Ok(SymRes::step(r, h))
    }

    /// Lean's `toBetaApp`: a telescope of non-dependent `let`s as a beta-application of the body abstracted over the
    /// values (each over the earlier variables it mentions), with its `Eq.refl` proof.
    pub(in crate::elab) fn sym_to_beta_app(&mut self, s: &mut crate::elab::sym::SymState, have: Expr) -> R<(Expr, Expr)> {
        let saved = self.m.lctx();
        let r = (|| {
            let mut e = have;
            let mut xs: Vec<Expr> = Vec::new();
            let mut xs2: Vec<Expr> = Vec::new();
            let mut args: Vec<Expr> = Vec::new();
            let mut subst: Vec<Expr> = Vec::new();
            let mut types: Vec<Expr> = Vec::new();
            while let E::Let(n, t, v, b, true) = self.m.st_ref().get(e) {
                let t = self.m.st().instantiate_rev(t, &xs);
                let v = self.m.st().instantiate_rev(v, &xs);
                let x = self.m.push_local(n, t, None, BI::Default, false);
                // The earlier variables `v` mentions, in telescope order.
                let mut ys: Vec<Expr> = Vec::new();
                for &y in &xs {
                    let yid = self.m.fvar_id(y);
                    if self.m.st().contains_fvar(v, yid) {
                        ys.push(y);
                    }
                }
                let arg = self.m.mk_lambda(&ys, v)?;
                let t2 = self.m.mk_forall(&ys, t)?;
                let t2 = self.sym_share_inc(s, t2)?;
                let x2 = self.m.push_local(n, t2, None, BI::Default, false);
                let args2: Vec<Expr> = ys.iter().map(|&y| subst[xs.iter().position(|&z| z == y).expect("an earlier variable")]).collect();
                let v2 = self.m.st().apps(x2, &args2);
                let v2 = self.sym_share_inc(s, v2)?;
                xs.push(x);
                xs2.push(x2);
                args.push(arg);
                subst.push(v2);
                types.push(t2);
                e = b;
            }
            let body = self.m.st().instantiate_rev(e, &subst);
            let body = self.sym_share_inc(s, body)?;
            let alpha = self.sym_infer(s, body)?;
            let u = self.sym_level(s, alpha)?;
            let lam = self.m.mk_lambda(&xs2, body)?;
            let lam = self.sym_share_inc(s, lam)?;
            let app = self.m.st().apps(lam, &args);
            let app = self.sym_share_inc(s, app)?;
            let eq = self.m.st().cnst(s.ns.eq, &[u]);
            let eq = self.m.st().apps(eq, &[alpha, have, app]);
            let er = self.m.st().cnst(s.ns.eq_refl, &[u]);
            let h = self.m.st().apps(er, &[alpha, have]);
            let id = self.m.n("id");
            let id = self.m.st().cnst(id, &[Level(0)]);
            let h = self.m.st().apps(id, &[eq, h]);
            Ok((app, h))
        })();
        self.m.set_lctx(saved);
        r
    }
}
