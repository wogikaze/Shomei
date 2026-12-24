//! Mathlib's `rewrite!` and `rw!` (`Mathlib/Tactic/DepRewrite.lean`): rewriting that inserts casts where a type depends
//! on what is rewritten.
use super::Elab;
use super::Postpone;
use super::lean_meta::unsupported;
use super::tactic::{Goals, RewriteConfig};
use super::tactic_config::CfgVal;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::kabstract::Occurrences;
use crate::meta::{Ex, R, Transparency as T, err};
use crate::syntax::Syntax;
use rustc_hash::FxHashMap;

/// `DepRewrite.Config`.
pub(super) struct DepRewriteConfig {
    rw: RewriteConfig,
    /// `castMode := .all`: casts of data too, not of proofs alone.
    cast_all: bool,
    cast_transparency: T,
}

/// The context and the state of `DepRewrite.M`.
struct Abstracting<'a> {
    cfg: &'a DepRewriteConfig,
    p: Expr,
    x: Expr,
    h: Expr,
    /// `Δ`: the binders without a value that were passed, each with the motive that casts it.
    binders: Vec<(u32, Expr)>,
    /// `δ`: the `let`s whose values depend on what is generalized.
    lets: Vec<u32>,
    /// The number of the next occurrence of the pattern, from one.
    next: u64,
    cache: FxHashMap<Expr, (Expr, u64, u64)>,
}

fn contains(occs: &Occurrences, i: u64) -> bool {
    match occs {
        Occurrences::All => true,
        Occurrences::Pos(l) => l.contains(&i),
        Occurrences::Neg(l) => !l.contains(&i),
    }
}

/// `canUseCache`.
fn can_use_cache(cached: u64, length: u64, now: u64, occs: &Occurrences) -> bool {
    let (Occurrences::Pos(l) | Occurrences::Neg(l)) = occs else { return true };
    let mut l = l.clone();
    l.sort_unstable();
    let from = |start: u64| -> Vec<u64> { l.iter().filter(|&&p| start <= p && p < start + length).map(|p| p - start).collect() };
    from(cached) == from(now)
}

impl<C: Core> Elab<C> {
    fn dep_rewrite_config(&mut self, stx: &Syntax) -> R<DepRewriteConfig> {
        let defaults = || DepRewriteConfig { rw: RewriteConfig { transparency: T::Reducible, ..RewriteConfig::default() }, cast_all: false, cast_transparency: T::Default };
        let mut cfg = defaults();
        for item in self.config_items(stx, "rw!")? {
            let Some((field, value)) = item else {
                cfg = defaults();
                continue;
            };
            match (field.as_str(), &value) {
                ("castMode", CfgVal::Ctor(mode, arguments)) if arguments.is_empty() && (mode == "all" || mode == "proofs") => cfg.cast_all = mode == "all",
                ("castTransparency", _) => {
                    let mut of = RewriteConfig::default();
                    Self::rw_setting(&mut of, "transparency", &value)?;
                    cfg.cast_transparency = of.transparency;
                }
                ("transparency" | "occs", _) => Self::rw_setting(&mut cfg.rw, &field, &value)?,
                _ => return Err(unsupported("a setting of `rw!` that is not read here")),
            }
        }
        Ok(cfg)
    }

    fn dr_at_least_default<A>(&mut self, f: impl FnOnce(&mut Self) -> R<A>) -> R<A> {
        let t = self.m.transparency().max(T::Default);
        self.with_transparency(t, f)
    }

    /// `withAtLeastTransparency .default <| withNewMCtxDepth <| isDefEq a b`.
    fn dr_same(&mut self, a: Expr, b: Expr) -> R<bool> {
        self.dr_at_least_default(|me| me.m.new_depth(|m| m.is_def_eq(a, b)))
    }

    /// `castMData`.
    fn dr_mark(&mut self, e: Expr) -> Expr {
        let kind = self.m.n("depRewrite");
        self.mk_annotation(kind, e)
    }

    fn dr_eq_trans(&mut self, p: Expr, q: Expr) -> R<Expr> {
        let refl = self.m.n("Eq.refl");
        if self.m.st_ref().head_const(p) == Some(refl) {
            return Ok(q);
        }
        if self.m.st_ref().head_const(q) == Some(refl) {
            return Ok(p);
        }
        self.mk_eq_trans(p, q)
    }

    /// Whether `te` has one of the variables generalized or the binders passed in it.
    fn dr_mentions(&mut self, st: &Abstracting<'_>, te: Expr) -> bool {
        let mut xs = vec![self.m.fvar_id(st.x), self.m.fvar_id(st.h)];
        xs.extend(st.binders.iter().map(|b| b.0));
        xs.extend(&st.lets);
        xs.into_iter().any(|x| self.m.st().contains_fvar(te, x))
    }

    /// `zetaDelta e δ`.
    fn dr_zeta_delta(&mut self, st: &Abstracting<'_>, e: Expr) -> R<Expr> {
        let mut e = e;
        for &x in st.lets.iter().rev() {
            let Some(v) = self.m.fdecl(x).val else { return err("rewrite!: a `let` without a value") };
            let b = self.m.st().abstract_fvars(e, &[x]);
            e = self.m.st().instantiate1(b, v);
        }
        Ok(e)
    }

    /// The motive of a cast: `fun x' (h' : lhs = x') => te` with `x` as `x'`, `h` as the proof `own h'` makes, and
    /// the binders passed cast along the proof `binder h'` makes.
    fn dr_motive(&mut self, st: &Abstracting<'_>, te: Expr, back: bool) -> R<Expr> {
        let lctx = self.m.lctx();
        let mut run = || -> R<Expr> {
            let ty = self.m.infer(st.x)?;
            let (xn, hn) = (self.m.n("x'"), self.m.n("h'"));
            let x2 = self.m.push_local(xn, ty, None, BI::Default, false);
            let eq = self.mk_eq(if back { st.x } else { st.p }, x2)?;
            let h2 = self.m.push_local(hn, eq, None, BI::Default, false);
            let te = self.dr_zeta_delta(st, te)?;
            let mut fs = vec![self.m.fvar_id(st.x), self.m.fvar_id(st.h)];
            let own = if back { self.dr_eq_trans(st.h, h2)? } else { h2 };
            let mut es = vec![x2, own];
            for &(f, motive) in &st.binders {
                let along = if back {
                    h2
                } else {
                    let symm = self.mk_eq_symm(st.h)?;
                    self.dr_eq_trans(symm, h2)?
                };
                fs.push(f);
                let f = self.m.st().fvar(f);
                let cast = self.mk_eq_rec(motive, f, along)?;
                es.push(self.dr_mark(cast));
            }
            let te = self.m.st().abstract_fvars(te, &fs);
            let te = self.m.st().instantiate_rev(te, &es);
            self.m.mk_lambda(&[x2, h2], te)
        };
        let r = run();
        self.m.set_lctx(lctx);
        r
    }

    /// `castBack?`.
    fn dr_cast_back(&mut self, st: &Abstracting<'_>, e: Expr, te: Expr) -> R<Option<Expr>> {
        if !self.dr_mentions(st, te) {
            return Ok(None);
        }
        let motive = self.dr_motive(st, te, true)?;
        let symm = self.mk_eq_symm(st.h)?;
        let cast = self.mk_eq_rec(motive, e, symm)?;
        Ok(Some(self.dr_mark(cast)))
    }

    /// `castFwd`.
    fn dr_cast_forward(&mut self, st: &Abstracting<'_>, e: Expr, te: Expr) -> R<Expr> {
        if !self.dr_mentions(st, te) {
            return Ok(e);
        }
        let motive = self.dr_motive(st, te, false)?;
        let cast = self.mk_eq_rec(motive, e, st.h)?;
        Ok(self.dr_mark(cast))
    }

    /// `checkCastAllowed`.
    fn dr_check_cast(&mut self, cfg: &DepRewriteConfig, te: Expr) -> R<()> {
        if !cfg.cast_all && !self.m.is_prop(te)? {
            return err("Will not cast in cast mode 'proofs'. If inserting more casts is acceptable, use `rw! (castMode := .all)`.");
        }
        Ok(())
    }

    /// `visitAndCast`.
    fn dr_visit_cast(&mut self, st: &mut Abstracting<'_>, e: Expr, et: Option<Expr>) -> R<Expr> {
        let e = self.dr_visit(st, e, et)?;
        let Some(et) = et else { return Ok(e) };
        let te = self.m.infer(e)?;
        if self.dr_same(te, et)? {
            return Ok(e);
        }
        self.dr_check_cast(st.cfg, te)?;
        let e = match self.dr_cast_back(st, e, te)? {
            Some(back) => {
                let te = self.m.infer(back)?;
                if self.dr_same(te, et)? {
                    return Ok(back);
                }
                back
            }
            None => e,
        };
        self.dr_cast_forward(st, e, et)
    }

    /// `visit`.
    fn dr_visit(&mut self, st: &mut Abstracting<'_>, e: Expr, et: Option<Expr>) -> R<Expr> {
        if let Some(&(r, start, length)) = st.cache.get(&e)
            && can_use_cache(start, length, st.next, &st.cfg.rw.occurrences)
        {
            st.next += length;
            return Ok(r);
        }
        let start = st.next;
        let r = self.with_inc_rec_depth(|me| me.dr_visit_inner(st, e, et))?;
        st.cache.insert(e, (r, start, st.next - start));
        Ok(r)
    }

    /// The body `b` visited under the binder `n : t`.
    fn dr_visit_binder(&mut self, st: &mut Abstracting<'_>, x: Expr, t: Expr, b: Expr, et: Option<Expr>, cast: bool) -> R<Expr> {
        let id = self.m.fvar_id(x);
        let motive = self.dr_motive(st, t, true)?;
        st.binders.push((id, motive));
        let b = self.m.st().instantiate1(b, x);
        let r = if cast { self.dr_visit_cast(st, b, et) } else { self.dr_visit(st, b, et) };
        st.binders.pop();
        Ok(self.m.st().abstract_fvars(r?, &[id]))
    }

    fn dr_domain(&mut self, ty: Expr) -> R<Option<Expr>> {
        let ty = if matches!(self.m.st_ref().get(ty), E::Pi(..)) { ty } else { self.dr_at_least_default(|me| me.m.whnf(ty))? };
        Ok(match self.m.st_ref().get(ty) {
            E::Pi(_, _, d, _) => Some(d),
            _ => None,
        })
    }

    /// `visitInner`.
    fn dr_visit_inner(&mut self, st: &mut Abstracting<'_>, e: Expr, et: Option<Expr>) -> R<Expr> {
        if self.m.same_head_index(e, st.p) {
            let saved = self.m.save();
            let (p, t) = (st.p, st.cfg.rw.transparency);
            if self.with_transparency(t, |me| me.m.is_def_eq(e, p))? {
                let i = st.next;
                st.next += 1;
                if contains(&st.cfg.rw.occurrences, i) {
                    return Ok(st.x);
                }
                self.m.restore(saved);
            }
        }
        let lctx = self.m.lctx();
        match self.m.st_ref().get(e) {
            E::MData(d, b) => {
                let b = self.dr_visit_cast(st, b, et)?;
                Ok(self.m.st().mk(E::MData(d, b)))
            }
            E::App(f, a) => {
                let mut f = self.dr_visit(st, f, None)?;
                let tf = self.m.infer(f)?;
                let domain = match self.dr_domain(tf)? {
                    Some(d) => d,
                    None => {
                        let Some(back) = self.dr_cast_back(st, f, tf)? else { return err("internal error: unexpected castBack failure") };
                        let tf = self.m.infer(back)?;
                        let Some(d) = self.dr_domain(tf)? else { return err("internal error: function expected") };
                        f = back;
                        d
                    }
                };
                let a = self.dr_visit_cast(st, a, Some(domain))?;
                Ok(self.m.st().app(f, a))
            }
            E::Proj(s, i, b) => {
                let b = self.dr_visit(st, b, None)?;
                let tb = self.m.infer(b)?;
                let w = self.dr_at_least_default(|me| me.m.whnf(tb))?;
                if self.m.st_ref().head_const(w) == Some(s) {
                    return Ok(self.m.st().mk(E::Proj(s, i, b)));
                }
                let Some(b) = self.dr_cast_back(st, b, tb)? else { return err("internal error: could not cast back") };
                Ok(self.m.st().mk(E::Proj(s, i, b)))
            }
            E::Let(n, t, v, b, nondep) => {
                let t = self.dr_visit(st, t, None)?;
                let v = self.dr_visit_cast(st, v, Some(t))?;
                let plain = nondep || !self.dr_mentions(st, v);
                let x = self.m.push_local(n, t, Some(v), BI::Default, nondep);
                let r = if plain {
                    self.dr_visit_binder(st, x, t, b, et, true)
                } else {
                    let id = self.m.fvar_id(x);
                    st.lets.push(id);
                    let b = self.m.st().instantiate1(b, x);
                    let r = self.dr_visit_cast(st, b, et);
                    st.lets.pop();
                    r.map(|r| self.m.st().abstract_fvars(r, &[id]))
                };
                self.m.set_lctx(lctx);
                let b = r?;
                Ok(self.m.st().mk(E::Let(n, t, v, b, nondep)))
            }
            node @ (E::Lam(n, bi, t, b) | E::Pi(n, bi, t, b)) => {
                let t = self.dr_visit(st, t, None)?;
                let x = self.m.push_local(n, t, None, bi, false);
                let r = self.dr_visit_binder(st, x, t, b, None, false);
                self.m.set_lctx(lctx);
                let b = r?;
                Ok(if matches!(node, E::Lam(..)) { self.m.st().lam(n, bi, t, b) } else { self.m.st().pi(n, bi, t, b) })
            }
            _ => Ok(e),
        }
    }

    /// `dabstract`: `fun x (h : p = x) => e'`.
    fn dr_abstract(&mut self, e: Expr, p: Expr, cfg: &DepRewriteConfig) -> R<Expr> {
        let e = self.m.instantiate_mvars(e);
        let tp = self.m.infer(p)?;
        let lctx = self.m.lctx();
        let mut run = || -> R<Expr> {
            let (xn, hn) = (self.m.n("x"), self.m.n("h"));
            let x = self.m.push_local(xn, tp, None, BI::Default, false);
            let eq = self.mk_eq(p, x)?;
            let h = self.m.push_local(hn, eq, None, BI::Default, false);
            let mut st = Abstracting { cfg, p, x, h, binders: Vec::new(), lets: Vec::new(), next: 1, cache: FxHashMap::default() };
            let e = self.dr_visit(&mut st, e, None)?;
            self.m.mk_lambda(&[x, h], e)
        };
        let r = run();
        self.m.set_lctx(lctx);
        r
    }

    /// `Lean.MVarId.depRewrite`: the term rewritten, the proof that it equals `e`, and the goals of the rule.
    fn dep_rewrite(&mut self, g: u32, e: Expr, heq_in: Expr, symm: bool, cfg: &DepRewriteConfig) -> R<(Expr, Expr, Goals)> {
        self.enter_goal(g);
        if self.m.is_assigned(g) {
            return err("Tactic `depRewrite` failed: the goal has already been assigned");
        }
        let ht = self.m.infer(heq_in)?;
        let ht = self.m.instantiate_mvars(ht);
        let (ms, bis, mut ht) = self.meta_telescope(ht, usize::MAX)?;
        let mut heq = self.m.st().apps(heq_in, &ms);
        let (f, args) = self.m.st_ref().app_args(ht);
        let (iff, heq_name) = (self.m.n("Iff"), self.m.n("HEq"));
        if self.m.st_ref().is_const_of(f, iff) && args.len() == 2 {
            heq = self.mk_const_app("propext", &[], &[args[0], args[1], heq]);
            ht = self.mk_eq(args[0], args[1])?;
        } else if self.m.st_ref().is_const_of(f, heq_name) && args.len() == 4 {
            let lemma = self.m.n(if symm { "Mathlib.Tactic.DepRewrite.heqR" } else { "Mathlib.Tactic.DepRewrite.heqL" });
            heq = self.mk_app_opt_m(lemma, &[Some(args[0]), Some(args[2]), Some(args[1]), Some(args[3]), Some(heq)])?;
            ht = self.m.infer(heq)?;
        }
        let Some((alpha, mut lhs, mut rhs)) = self.match_eq(ht)? else { return err("Tactic `depRewrite` failed: equality or iff proof expected") };
        if symm {
            heq = self.mk_eq_symm(heq)?;
            std::mem::swap(&mut lhs, &mut rhs);
        }
        let head = self.m.st_ref().app_fn(lhs);
        if matches!(self.m.st_ref().get(head), E::MVar(_)) {
            return err("Tactic `depRewrite` failed: pattern is a metavariable");
        }
        let e = self.m.instantiate_mvars(e);
        let abst = self.with_transparency(cfg.rw.transparency, |me| me.dr_abstract(e, lhs, cfg))?;
        let E::Lam(_, _, _, inner) = self.m.st_ref().get(abst) else { return err("internal error: output of dabstract is not a lambda") };
        let E::Lam(_, _, _, body) = self.m.st_ref().get(inner) else { return err("internal error: output of dabstract is not a lambda") };
        if self.m.st_ref().ex.lbr(body) == 0 {
            return err("Tactic `depRewrite` failed: did not find instance of the pattern in the target expression");
        }
        self.with_transparency(T::All, |me| me.m.check(abst))?;
        let ety = self.m.infer(e)?;
        let mut new = self.m.st().instantiate_rev(body, &[rhs, heq]);
        let tn = self.m.infer(new)?;
        let dependent = !self.m.new_depth(|m| m.is_def_eq(tn, ety))?;
        let (u1, u2) = (self.m.get_level(alpha)?, self.m.get_level(ety)?);
        let lctx = self.m.lctx();
        let mut run = || -> R<Expr> {
            let (xs, body) = self.lambda_bounded(abst, 2);
            let [x, h] = xs[..] else { return err("internal error: expected 2 arguments") };
            let ty = self.m.infer(body)?;
            let motive = self.m.mk_lambda(&xs, ty)?;
            if dependent {
                self.dr_check_cast(cfg, ty)?;
                let st = Abstracting { cfg, p: lhs, x, h, binders: Vec::new(), lets: Vec::new(), next: 1, cache: FxHashMap::default() };
                let Some(body) = self.dr_cast_back(&st, body, ty)? else { return err("internal error: the body should mention what is generalized") };
                let ids = [self.m.fvar_id(x), self.m.fvar_id(h)];
                let body = self.m.st().abstract_fvars(body, &ids);
                new = self.m.st().instantiate_rev(body, &[rhs, heq]);
                Ok(self.mk_const_app("Mathlib.Tactic.DepRewrite.dcongrArg", &[u1, u2], &[alpha, lhs, rhs, motive, heq, abst]))
            } else {
                let prf = self.mk_const_app("Mathlib.Tactic.DepRewrite.hdcongrArg", &[u1, u2], &[alpha, lhs, rhs, motive, heq, abst]);
                Ok(self.mk_const_app("Mathlib.Tactic.DepRewrite.eq_of_heq", &[u2], &[ety, e, new, prf]))
            }
        };
        let prf = run();
        self.m.set_lctx(lctx);
        let prf = prf?;
        self.synth_app_instances(&ms, &bis, !self.m.opts().skip_assigned_instances, false, |_| Ex::error("Tactic `depRewrite` failed: failed to assign synthesized instance"))?;
        self.append_parent_tag(g, &ms, &bis);
        let mut goals: Goals = ms.iter().map(|&m| self.mvar_id(m)).filter(|&m| !self.m.is_assigned(m)).collect();
        for m in self.mvars_no_delayed(heq_in) {
            if !goals.contains(&m) {
                goals.push(m);
            }
        }
        Ok((new, prf, goals))
    }

    /// The rule elaborated and `e` rewritten with it.
    fn elab_dep_rewrite(&mut self, g: u32, e: Expr, rule: &Syntax, symm: bool, cfg: &DepRewriteConfig) -> R<(Expr, Expr, Goals)> {
        let term = self.elab_tactic_term(rule, None, Postpone::Yes)?;
        if self.has_synthetic_sorry(term) {
            return Err(Ex::abort_tactic());
        }
        self.dep_rewrite(g, e, term, symm, cfg)
    }

    /// `cleanupCasts`.
    fn dr_cleanup(&mut self, e: Expr) -> R<Expr> {
        let mut cache = FxHashMap::default();
        self.dr_cleanup_go(e, &mut cache)
    }

    fn dr_cleanup_go(&mut self, e: Expr, cache: &mut FxHashMap<Expr, Expr>) -> R<Expr> {
        if let Some(&r) = cache.get(&e) {
            return Ok(r);
        }
        let r = self.with_inc_rec_depth(|me| {
            let lctx = me.m.lctx();
            match me.m.st_ref().get(e) {
                E::MData(d, b) => {
                    let cast = me.m.st_ref().annotation_key(d) == Some("depRewrite");
                    if cast {
                        let rec = me.m.n("Eq.rec");
                        if !me.m.st_ref().is_app_of(b, rec, 6) {
                            return me.dr_cleanup_go(b, cache);
                        }
                        let (_, args) = me.m.st_ref().app_args(b);
                        let (lhs, refl, rhs) = (args[1], args[3], args[4]);
                        if me.m.new_depth(|m| m.is_def_eq(lhs, rhs))? && me.m.new_depth(|m| m.is_def_eq(b, refl))? {
                            return me.dr_cleanup_go(refl, cache);
                        }
                    }
                    let b = me.dr_cleanup_go(b, cache)?;
                    Ok(me.m.st().mk(E::MData(d, b)))
                }
                E::App(..) => {
                    let (f, args) = me.m.st_ref().app_args(e);
                    let f = me.dr_cleanup_go(f, cache)?;
                    let args = args.iter().map(|&a| me.dr_cleanup_go(a, cache)).collect::<R<Vec<_>>>()?;
                    Ok(me.m.st().apps(f, &args))
                }
                E::Proj(s, i, b) => {
                    let b = me.dr_cleanup_go(b, cache)?;
                    Ok(me.m.st().mk(E::Proj(s, i, b)))
                }
                node @ (E::Lam(n, bi, t, b) | E::Pi(n, bi, t, b)) => {
                    let t = me.dr_cleanup_go(t, cache)?;
                    let x = me.m.push_local(n, t, None, bi, false);
                    let id = me.m.fvar_id(x);
                    let b = me.m.st().instantiate1(b, x);
                    let r = me.dr_cleanup_go(b, cache);
                    me.m.set_lctx(lctx);
                    let b = me.m.st().abstract_fvars(r?, &[id]);
                    Ok(if matches!(node, E::Lam(..)) { me.m.st().lam(n, bi, t, b) } else { me.m.st().pi(n, bi, t, b) })
                }
                E::Let(n, t, v, b, nondep) => {
                    let t = me.dr_cleanup_go(t, cache)?;
                    let v = me.dr_cleanup_go(v, cache)?;
                    let x = me.m.push_local(n, t, Some(v), BI::Default, nondep);
                    let id = me.m.fvar_id(x);
                    let b = me.m.st().instantiate1(b, x);
                    let r = me.dr_cleanup_go(b, cache);
                    me.m.set_lctx(lctx);
                    let b = me.m.st().abstract_fvars(r?, &[id]);
                    Ok(me.m.st().mk(E::Let(n, t, v, b, nondep)))
                }
                _ => Ok(e),
            }
        })?;
        cache.insert(e, r);
        Ok(r)
    }

    /// `rewrite! cfg [rules] (at loc)?`, and `rw!` when `clean`.
    pub(super) fn tac_dep_rewrite(&mut self, stx: &Syntax, clean: bool, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let cfg = self.dep_rewrite_config(&stx.arg(1))?;
        let loc = self.expand_location(&stx.arg(3));
        self.with_rw_rules(stx, &stx.arg(2), goals, |me, rule, symm, goals| {
            me.with_location(
                &loc,
                goals,
                |me, x, goals| {
                    let g = me.main_goal(goals)?;
                    let mut e = me.enter_goal(g);
                    if let Some(x) = x {
                        e = me.m.fdecl(x).ty;
                    }
                    let (new, prf, others) = me.with_synthesize(|me| me.elab_dep_rewrite(g, e, rule, symm, &cfg))?;
                    match x {
                        Some(x) => {
                            let y = me.replace_hyp_eq(g, x, new, prf, others, goals)?;
                            if clean {
                                me.enter_goal(goals[0]);
                                let ty = me.m.fdecl(y).ty;
                                let ty = me.with_transparency(cfg.cast_transparency, |me| me.dr_cleanup(ty))?;
                                goals[0] = me.change_local_decl(goals[0], y, ty)?;
                            }
                        }
                        None => {
                            me.replace_target_eq(g, new, prf, others, goals)?;
                            if clean {
                                let ty = me.raw_goal_type(goals[0]);
                                let ty = me.with_transparency(cfg.cast_transparency, |me| me.dr_cleanup(ty))?;
                                goals[0] = me.replace_target_def_eq(goals[0], ty)?;
                            }
                        }
                    }
                    Ok(())
                },
                |_, _| err("Tactic `depRewrite` failed: did not find instance of the pattern in the current goal"),
            )
        })
    }

    /// `rewrite! cfg [rules]` as a conv tactic, and `rw!` when `clean`.
    pub(super) fn conv_dep_rewrite(&mut self, stx: &Syntax, clean: bool, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let cfg = self.dep_rewrite_config(&stx.arg(1))?;
        self.with_rw_rules(stx, &stx.arg(2), goals, |me, rule, symm, goals| {
            let g = me.main_goal(goals)?;
            let (lhs, _) = me.conv_sides(g)?;
            let (new, prf, others) = me.with_synthesize(|me| me.elab_dep_rewrite(g, lhs, rule, symm, &cfg))?;
            me.conv_update_lhs(new, prf, goals)?;
            if clean {
                me.enter_goal(goals[0]);
                let (lhs, _) = me.conv_sides(goals[0])?;
                let lhs = me.with_transparency(cfg.cast_transparency, |me| me.dr_cleanup(lhs))?;
                me.conv_change_lhs(lhs, goals)?;
            }
            goals.splice(1..1, others);
            Ok(())
        })
    }
}
