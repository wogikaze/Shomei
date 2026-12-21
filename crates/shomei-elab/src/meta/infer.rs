//! Type inference (Lean's `InferType.lean`).
use super::{Ex, Meta, R, err};
use crate::env::{Kind, TCache};
use crate::expr::{E, Expr, BI};
use crate::level::{Level, LNode};
use crate::name::Name;
use smallvec::SmallVec;

impl Meta {
    /// `instantiateBetaRevRange`: instantiate loose bvars with `args`
    /// (`#0` is the last), beta-reducing applications whose head is a
    /// substituted variable.
    pub fn instantiate_beta_rev(&mut self, e: Expr, args: &[Expr]) -> Expr {
        if args.is_empty() || self.st.ex.closed(e) {
            return e;
        }
        if !args.iter().any(|&a| self.st.is_beta_fn(a)) {
            return self.st.instantiate_rev(e, args);
        }
        let mut cache = self.st.pool.take();
        let r = self.ibr(e, 0, args, &mut cache);
        self.st.pool.give(cache);
        r
    }
    fn ibr(&mut self, e: Expr, off: u32, args: &[Expr], cache: &mut TCache) -> Expr {
        if self.st.ex.lbr(e) <= off {
            return e;
        }
        let n = args.len() as u32;
        if let E::BVar(i) = self.st.get(e) {
            return if i < off + n {
                let v = args[(n - 1 - (i - off)) as usize];
                self.st.lift_loose(v, 0, off)
            } else {
                self.st.bvar(i - n)
            };
        }
        if let Some(r) = cache.get(e, off) {
            return r;
        }
        let r = match self.st.get(e) {
            E::App(af, aa) => {
                if matches!(self.st.get(self.st.app_fn(e)), E::BVar(_)) {
                    let (f, xs) = self.st.app_args(e);
                    let f2 = self.ibr(f, off, args, cache);
                    let xs2: smallvec::SmallVec<[Expr; 8]> = xs.iter().map(|&x| self.ibr(x, off, args, cache)).collect();
                    self.st.beta(f2, &xs2)
                } else {
                    let f2 = self.ibr(af, off, args, cache);
                    let a2 = self.ibr(aa, off, args, cache);
                    if f2 == af && a2 == aa { e } else { self.st.app(f2, a2) }
                }
            }
            E::Lam(x, bi, t, b) => {
                let t2 = self.ibr(t, off, args, cache);
                let b2 = self.ibr(b, off + 1, args, cache);
                if t2 == t && b2 == b { e } else { self.st.lam(x, bi, t2, b2) }
            }
            E::Pi(x, bi, t, b) => {
                let t2 = self.ibr(t, off, args, cache);
                let b2 = self.ibr(b, off + 1, args, cache);
                if t2 == t && b2 == b { e } else { self.st.pi(x, bi, t2, b2) }
            }
            E::Let(x, t, v, b, nd) => {
                let t2 = self.ibr(t, off, args, cache);
                let v2 = self.ibr(v, off, args, cache);
                let b2 = self.ibr(b, off + 1, args, cache);
                if t2 == t && v2 == v && b2 == b { e } else { self.st.mk(E::Let(x, t2, v2, b2, nd)) }
            }
            E::Proj(s, i, x) => {
                let x2 = self.ibr(x, off, args, cache);
                if x2 == x { e } else { self.st.mk(E::Proj(s, i, x2)) }
            }
            E::MData(kv, x) => {
                let x2 = self.ibr(x, off, args, cache);
                if x2 == x { e } else { self.st.mdata(kv, x2) }
            }
            _ => e,
        };
        cache.put(e, off, r);
        r
    }

    /// `instantiate_beta_rev` and `instantiate_lparams` in one pass, avoiding intermediate `Expr`
    /// allocation when `infer_app` peels raw `Pi` binders off a polymorphic constant type.
    pub fn instantiate_beta_rev_lparams(&mut self, e: Expr, args: &[Expr], ps: &[Name], us: &[Level]) -> Expr {
        if ps.is_empty() || !self.st.ex.has_lparam(e) {
            return self.instantiate_beta_rev(e, args);
        }
        if args.is_empty() || self.st.ex.closed(e) {
            return self.st.instantiate_lparams(e, ps, us);
        }
        if !args.iter().any(|&a| self.st.is_beta_fn(a)) {
            return self.st.instantiate_rev_lparams(e, args, ps, us);
        }
        let mut cache = self.st.pool.take();
        let r = self.ibr_lparams(e, 0, args, ps, us, &mut cache);
        self.st.pool.give(cache);
        r
    }

    fn ibr_lparams(&mut self, e: Expr, off: u32, args: &[Expr], ps: &[Name], us: &[Level], cache: &mut TCache) -> Expr {
        let has_bvar = self.st.ex.lbr(e) > off;
        let has_lp = self.st.ex.has_lparam(e);
        if !has_bvar {
            return if has_lp { self.st.instantiate_lparams(e, ps, us) } else { e };
        }
        if !has_lp {
            return self.ibr(e, off, args, cache);
        }
        let n = args.len() as u32;
        if let E::BVar(i) = self.st.get(e) {
            return if i < off + n {
                let v = args[(n - 1 - (i - off)) as usize];
                self.st.lift_loose(v, 0, off)
            } else {
                self.st.bvar(i - n)
            };
        }
        if let Some(r) = cache.get(e, off) {
            return r;
        }
        let r = match self.st.get(e) {
            E::App(af, aa) => {
                if matches!(self.st.get(self.st.app_fn(e)), E::BVar(_)) {
                    let (f, xs) = self.st.app_args(e);
                    let f2 = self.ibr_lparams(f, off, args, ps, us, cache);
                    let xs2: SmallVec<[Expr; 8]> = xs.iter().map(|&x| self.ibr_lparams(x, off, args, ps, us, cache)).collect();
                    self.st.beta(f2, &xs2)
                } else {
                    let f2 = self.ibr_lparams(af, off, args, ps, us, cache);
                    let a2 = self.ibr_lparams(aa, off, args, ps, us, cache);
                    if f2 == af && a2 == aa { e } else { self.st.app(f2, a2) }
                }
            }
            E::Lam(x, bi, t, b) => {
                let t2 = self.ibr_lparams(t, off, args, ps, us, cache);
                let b2 = self.ibr_lparams(b, off + 1, args, ps, us, cache);
                if t2 == t && b2 == b { e } else { self.st.lam(x, bi, t2, b2) }
            }
            E::Pi(x, bi, t, b) => {
                let t2 = self.ibr_lparams(t, off, args, ps, us, cache);
                let b2 = self.ibr_lparams(b, off + 1, args, ps, us, cache);
                if t2 == t && b2 == b { e } else { self.st.pi(x, bi, t2, b2) }
            }
            E::Let(x, t, v, b, nd) => {
                let t2 = self.ibr_lparams(t, off, args, ps, us, cache);
                let v2 = self.ibr_lparams(v, off, args, ps, us, cache);
                let b2 = self.ibr_lparams(b, off + 1, args, ps, us, cache);
                if t2 == t && v2 == v && b2 == b { e } else { self.st.mk(E::Let(x, t2, v2, b2, nd)) }
            }
            E::Proj(s, i, x) => {
                let x2 = self.ibr_lparams(x, off, args, ps, us, cache);
                if x2 == x { e } else { self.st.mk(E::Proj(s, i, x2)) }
            }
            E::MData(kv, x) => {
                let x2 = self.ibr_lparams(x, off, args, ps, us, cache);
                if x2 == x { e } else { self.st.mdata(kv, x2) }
            }
            _ => e,
        };
        cache.put(e, off, r);
        r
    }

    pub fn infer(&mut self, e: Expr) -> R<Expr> {
        #[cfg(feature = "meta-profile")]
        let _scope = super::profile::enter("infer");
        // `inferType`'s `withIncRecDepth`.
        self.with_inc_rec_depth(|me| me.infer_go(e))
    }

    fn infer_go(&mut self, e: Expr) -> R<Expr> {
        crate::units::unit(crate::units::Path::Infer);
        match self.st.get(e) {
            E::BVar(_) => err("unexpected bound variable"),
            // `inferFVarType`: the declaration of the Lean free variable in the current local context.
            E::FVar(x) => match self.local_fvar(self.lctx, x) {
                Some(y) => {
                    let ty = self.fvars[y as usize].ty;
                    if self.st.ex.has_any_mvar(ty) {
                        self.infer_dep_mvar = true;
                    }
                    if !self.st.aliased_roots.is_empty() && self.st.aliased_roots.contains_key(&self.st.fvar_root(x)) {
                        self.infer_dep_alias = true;
                    }
                    Ok(ty)
                }
                None => err(format!("unknown free variable `{}`", self.st.names.display(self.fvars[x as usize].name))),
            },
            E::MVar(m) if !self.mvars[m as usize].declared() => {
                err(format!("unknown metavariable '?{}'", self.st.names.display(self.mvars[m as usize].user_name)))
            }
            E::MVar(m) => {
                self.infer_dep_mvar = true;
                Ok(self.mvar_ty(m))
            }
            E::Sort(l) => {
                let l2 = self.st.lv.succ(l);
                Ok(self.st.sort(l2))
            }
            E::Nat(_) | E::BigNat(_) => {
                let n = self.k.nat;
                Ok(self.st.cnst(n, &[]))
            }
            E::Str(_) => {
                let n = self.k.string;
                Ok(self.st.cnst(n, &[]))
            }
            E::Const(c, us) => match self.instantiate_type(c, us) {
                Some(t) => Ok(t),
                None => err(format!("unknown constant {}", self.st.names.display(c))),
            },
            _ => {
                let has_mvar = self.st.ex.has_any_mvar(e);
                let has_fvar = self.st.ex.has_fvar(e);
                let cache_closed = !has_mvar && !has_fvar;
                let cache_fvar = !has_mvar && has_fvar && self.zeta_delta_set.is_empty();
                // Keyed by the configuration `withInferTypeConfig` puts in force, as Lean's `mkExprConfigCacheKey`:
                // its transparency is at least `default`, so `all` is what tells the results apart.
                let all = self.transparency == super::Transparency::All;
                // Inference unfolds as reducibility has it: a status changed since clears the caches.
                self.sync_reducibility();
                if cache_closed {
                    if let Some(&t) = self.caches.infer.get(&(e, all)) {
                        return Ok(t);
                    }
                    if !self.eta_struct && self.config_stashable()
                        && let Some((c, _)) = &self.config_stash[Self::config_slot(true, self.zeta_delta, self.smart_unfolding)]
                        && let Some(&t) = c.infer.get(&(e, all))
                    {
                        return Ok(t);
                    }
                } else if cache_fvar {
                    let ver = self.st.fvar_alias_ver;
                    let fkey = (e, self.lctx, all);
                    if let Some(&(t, v)) = self.caches.infer_fvar.get(&fkey) && v == ver {
                        return Ok(t);
                    }
                    if !self.eta_struct && self.config_stashable()
                        && let Some((c, _)) = &self.config_stash[Self::config_slot(true, self.zeta_delta, self.smart_unfolding)]
                        && let Some(&(t, v)) = c.infer_fvar.get(&fkey)
                        && v == ver
                    {
                        return Ok(t);
                    }
                    if let Some((t, state)) = self.infer_memo.get(e.0 as u64 | (all as u64) << 32) && state == self.state_id() {
                        self.infer_dep_mvar = true;
                        return Ok(Expr(t));
                    }
                } else {
                    if let Some((t, state)) = self.infer_memo.get(e.0 as u64 | (all as u64) << 32) && state == self.state_id() {
                        return Ok(Expr(t));
                    }
                }
                let outer_mvar = std::mem::replace(&mut self.infer_dep_mvar, false);
                let outer_alias = std::mem::replace(&mut self.infer_dep_alias, false);
                let res = self.with_infer_type_config(|m| m.infer_core(e));
                let dep_mvar = self.infer_dep_mvar;
                let dep_alias = self.infer_dep_alias;
                self.infer_dep_mvar = outer_mvar | dep_mvar;
                self.infer_dep_alias = outer_alias | dep_alias;
                let t = res?;
                if cache_closed && !self.st.ex.has_any_mvar(t) && !self.st.ex.has_fvar(t) {
                    self.caches.infer.insert((e, all), t);
                } else if cache_fvar && !dep_mvar && !dep_alias && !self.st.ex.has_any_mvar(t) {
                    let ver = self.st.fvar_alias_ver;
                    self.caches.infer_fvar.insert((e, self.lctx, all), (t, ver));
                } else {
                    self.infer_memo.put(e.0 as u64 | (all as u64) << 32, (t.0, self.state_id()));
                }
                Ok(t)
            }
        }
    }

    fn infer_core(&mut self, e: Expr) -> R<Expr> {
        match self.st.get(e) {
            E::App(..) => {
                let (f, args) = self.st.app_args(e);
                self.infer_app(f, &args)
            }
            E::Pi(..) => self.infer_pi(e),
            E::Lam(..) | E::Let(..) => self.infer_lambda(e),
            E::Proj(s, i, x) => self.infer_proj(s, i, x),
            E::MData(_, x) => self.infer(x),
            _ => unreachable!(),
        }
    }

    pub fn infer_app(&mut self, f: Expr, args: &[Expr]) -> R<Expr> {
        // When `f` is a polymorphic constant whose instantiated type is not cached, peel `Pi` binders
        // directly off the raw `c.ty` so discarded binder domains never run `instantiate_lparams`.
        let mut ps: SmallVec<[Name; 8]> = SmallVec::new();
        let mut usv: SmallVec<[Level; 8]> = SmallVec::new();
        let mut ft = if let E::Const(c, us) = self.st.get(f) {
            if let Some(&cached) = self.syntactic.const_type.get(&(c, us)) {
                cached
            } else if let Some(ci) = self.find(c) {
                let raw_ty = ci.ty;
                if ci.lparams.is_empty() {
                    raw_ty
                } else {
                    let lv_list = self.st.lv.list_get(us);
                    if ci.lparams.len() == lv_list.len() {
                        ps.extend_from_slice(&ci.lparams);
                        usv.extend_from_slice(lv_list);
                        raw_ty
                    } else {
                        self.infer(f)?
                    }
                }
            } else {
                self.infer(f)?
            }
        } else {
            self.infer(f)?
        };
        let mut j = 0;
        for i in 0..args.len() {
            match self.st.get(ft) {
                E::Pi(_, _, _, b) => ft = b,
                _ => {
                    let t = if ps.is_empty() {
                        self.instantiate_beta_rev(ft, &args[j..i])
                    } else {
                        let t = self.instantiate_beta_rev_lparams(ft, &args[j..i], &ps, &usv);
                        ps.clear();
                        usv.clear();
                        t
                    };
                    let t = self.whnf(t)?;
                    match self.st.get(t) {
                        E::Pi(_, _, _, b) => {
                            j = i;
                            ft = b;
                        }
                        // `throwFunctionExpected (mkAppRange f 0 (i+1) args)`.
                        _ => {
                            let fa = self.st.apps(f, &args[..=i]);
                            let text = super::msg_data::MsgData::Text("function expected".into());
                            return Err(Ex::error(self.message_from_parts(vec![text, super::msg_data::MsgData::Indent(fa)])));
                        }
                    }
                }
            }
        }
        Ok(if ps.is_empty() {
            self.instantiate_beta_rev(ft, &args[j..])
        } else {
            self.instantiate_beta_rev_lparams(ft, &args[j..], &ps, &usv)
        })
    }

    pub(crate) fn infer_pi(&mut self, e: Expr) -> R<Expr> {
        let saved = self.lctx;
        let r = (|| {
            let mut lvls = Vec::new();
            let mut xs: Vec<Expr> = Vec::new();
            let mut body = e;
            while let E::Pi(x, bi, d, b) = self.st.get(body) {
                crate::units::unit(crate::units::Path::Infer);
                let d = self.st.instantiate_rev(d, &xs);
                let l = self.get_level(d)?;
                lvls.push(l);
                let h = self.push_local_raw(x, d, None, bi);
                xs.push(h);
                body = b;
            }
            let t = self.st.instantiate_rev(body, &xs);
            let mut l = self.get_level(t)?;
            for &u in lvls.iter().rev() {
                l = self.st.lv.imax(u, l);
            }
            // `inferForallType` normalizes the level expression before substituting level assignments.
            let (lmvars, names) = (&self.lmvars, &self.st.names);
            let l = self.st.lv.normalize(names, &|a, b| super::lmvar_lt(names, lmvars, a, b), l);
            Ok(self.st.sort(l))
        })();
        self.lctx = saved;
        r
    }

    pub(crate) fn infer_lambda(&mut self, e: Expr) -> R<Expr> {
        let saved = self.lctx;
        let mvars_before = self.mvars.len();
        let postponed_before = self.postponed.clone();
        let xs_start = self.lazy_let_xs.len();
        let mut xs: Vec<Expr> = Vec::new();
        let mut ids: Vec<u32> = Vec::new();
        let mut binders: Vec<(bool, Name, BI, bool, Expr, Expr)> = Vec::new();
        let r = (|| {
            let mut body = e;
            loop {
                match self.st.get(body) {
                    E::Lam(x, bi, orig_d, b) => {
                        crate::units::unit(crate::units::Path::Infer);
                        let d = self.st.instantiate_rev(orig_d, &xs);
                        let h = self.push_local_raw(x, d, None, bi);
                        let id = self.fvar_id(h);
                        ids.push(id);
                        xs.push(h);
                        self.lazy_let_xs.push(h);
                        binders.push((false, x, bi, false, orig_d, Expr(0)));
                        body = b;
                    }
                    E::Let(x, orig_ty, orig_v, b, nd) => {
                        let ty = self.st.instantiate_rev(orig_ty, &xs);
                        let lazy = !xs.is_empty() && self.st.ex.lbr(orig_v) > 0;
                        let init_v = if lazy { super::LAZY_LET_VAL } else { orig_v };
                        let h = self.push_local(x, ty, Some(init_v), BI::Default, nd);
                        let id = self.fvar_id(h);
                        if lazy {
                            self.lazy_lets.insert(id, (orig_v, xs_start, xs.len()));
                        }
                        ids.push(id);
                        xs.push(h);
                        self.lazy_let_xs.push(h);
                        binders.push((true, x, BI::Default, nd, orig_ty, orig_v));
                        body = b;
                    }
                    _ => break,
                }
            }
            let t = self.st.instantiate_rev(body, &xs);
            let ty = self.infer(t)?;
            if ids.is_empty() {
                return Ok(ty);
            }
            let mut cache = self.take_map();
            let res = (|| {
                let mut r = self.elim(&ids, ty, &mut cache)?;
                r = self.abstract_fvars_newer(r, &ids);
                let mut dropped: u32 = 0;
                for i in (0..ids.len()).rev() {
                    let (is_let, name, bi, nd, orig_ty, orig_v) = binders[i];
                    let id = ids[i];
                    if is_let {
                        if !self.st.has_loose_bvar(r, dropped) {
                            dropped += 1;
                            continue;
                        }
                        if dropped != 0 {
                            r = self.st.lower_loose(r, dropped, dropped);
                            dropped = 0;
                        }
                        let t = if !self.st.ex.has_mvar(orig_ty) && self.st.ex.lbr(orig_ty) <= i as u32 {
                            orig_ty
                        } else {
                            if !cache.is_empty() { cache.clear(); }
                            let dt = self.fvars[id as usize].ty;
                            let dt = self.elim(&ids, dt, &mut cache)?;
                            self.abstract_fvars_newer(dt, &ids[..i])
                        };
                        let v = if !self.st.ex.has_mvar(orig_v) && self.st.ex.lbr(orig_v) <= i as u32 {
                            orig_v
                        } else {
                            if !cache.is_empty() { cache.clear(); }
                            let dv = self.fvar_val(id).expect("let value");
                            let dv = self.elim(&ids, dv, &mut cache)?;
                            self.abstract_fvars_newer(dv, &ids[..i])
                        };
                        r = self.st.mk(E::Let(name, t, v, r, nd));
                    } else {
                        if dropped != 0 {
                            r = self.st.lower_loose(r, dropped, dropped);
                            dropped = 0;
                        }
                        let t = if !self.st.ex.has_mvar(orig_ty) && self.st.ex.lbr(orig_ty) <= i as u32 {
                            self.st.head_beta(orig_ty)
                        } else {
                            if !cache.is_empty() { cache.clear(); }
                            let dt = self.st.head_beta(self.fvars[id as usize].ty);
                            let dt = self.elim(&ids, dt, &mut cache)?;
                            self.abstract_fvars_newer(dt, &ids[..i])
                        };
                        r = self.st.pi(name, bi, t, r);
                    }
                }
                if dropped != 0 {
                    r = self.st.lower_loose(r, dropped, dropped);
                }
                Ok(r)
            })();
            self.give_map(cache);
            res
        })();
        let escaped = r.is_err() || self.mvars.len() > mvars_before || !self.postponed.ptr_eq(&postponed_before);
        for &id in &ids {
            if self.fvars[id as usize].val == Some(super::LAZY_LET_VAL) {
                if escaped {
                    self.materialize_fvar_val(id);
                } else {
                    self.lazy_lets.remove(&id);
                    self.fvars[id as usize].val = None;
                }
            }
        }
        self.lazy_let_xs.truncate(xs_start);
        self.lctx = saved;
        r
    }

    fn infer_proj(&mut self, s: Name, i: crate::expr::ProjIndex, x: Expr) -> R<Expr> {
        let t = self.infer(x)?;
        let t = self.whnf(t)?;
        let (tf, targs) = self.st.app_args(t);
        let invalid = |me: &mut Self| {
            use super::msg_data::MsgData::{Indent, Text};
            let projection = me.st.mk(E::Proj(s, i, x));
            let parts = vec![Text("invalid projection".into()), Indent(projection), Text("\nfrom type".into()), Indent(t)];
            Ex::error(me.message_from_parts(parts))
        };
        let Some(i) = i.small() else { return Err(invalid(self)) };
        let E::Const(c, us) = self.st.get(tf) else { return Err(invalid(self)) };
        let Some(Kind::Induct { nparams, nindices, .. }) = self.const_kind(c) else { return Err(invalid(self)) };
        if s != c || targs.len() != *nparams as usize + *nindices as usize {
            return Err(invalid(self));
        }
        let Some((ctor, nparams, _)) = self.one_ctor_induct(c) else { return Err(invalid(self)) };
        // The constructor's type starts with a binder for each parameter, so this is substitution alone.
        let mut ct = match self.caches.ctor_type.get(&t) {
            Some(&ct) => ct,
            None => {
                let cf = self.st.cnst_l(ctor, us);
                let ct = self.infer_app(cf, &targs[..nparams as usize])?;
                self.caches.ctor_type.insert(t, ct);
                ct
            }
        };
        let mut projs: smallvec::SmallVec<[Expr; 8]> = smallvec::SmallVec::new();
        let mut k = 0u32;
        while k < i {
            if let E::Pi(_, _, _, b) = self.st.get(ct) {
                if self.st.ex.closed(b) {
                    projs.clear();
                } else {
                    projs.push(self.st.proj(s, k, x));
                }
                ct = b;
                k += 1;
            } else {
                if !projs.is_empty() {
                    ct = self.st.instantiate_rev(ct, &projs);
                    projs.clear();
                }
                ct = self.whnf(ct)?;
                if !matches!(self.st.get(ct), E::Pi(..)) {
                    return Err(invalid(self));
                }
            }
        }
        if !projs.is_empty() {
            ct = self.st.instantiate_rev(ct, &projs);
        }
        ct = self.whnf(ct)?;
        let E::Pi(_, _, d, _) = self.st.get(ct) else { return Err(invalid(self)) };
        Ok(self.consume_type_annotations(d))
    }

    /// Lean's `cleanupAnnotations`: `e` without metadata and type annotations at the root.
    pub fn cleanup_annotations(&self, mut e: Expr) -> Expr {
        loop {
            let mut e2 = e;
            while let E::MData(_, x) = self.st.get(e2) {
                e2 = x;
            }
            let e2 = self.consume_type_annotations(e2);
            if e2 == e {
                return e;
            }
            e = e2;
        }
    }

    /// Strip `optParam`, `autoParam`, `outParam` and `semiOutParam`.
    pub fn consume_type_annotations(&self, mut e: Expr) -> Expr {
        loop {
            let Some(c) = self.st.const_name(self.st.app_fn(e)) else { return e };
            let arity = if c == self.k.opt_param || c == self.k.auto_param {
                2
            } else if c == self.k.out_param || c == self.k.semi_out_param {
                1
            } else {
                return e;
            };
            if self.st.app_nargs(e) != arity { return e; }
            e = self.st.app_arg(e, 0);
        }
    }

    /// The universe of a type.
    pub fn get_level(&mut self, ty: Expr) -> R<Level> {
        let tt = self.infer(ty)?;
        let tt = self.whnf_d(tt)?;
        match self.st.get(tt) {
            E::Sort(l) => Ok(l),
            E::MVar(m) if self.is_assignable(m) && self.mvars[m as usize].kind != super::MKind::SyntheticOpaque => {
                let l = self.new_lmvar();
                let s = self.st.sort(l);
                self.assign(m, s);
                Ok(l)
            }
            _ => Err(Ex::error("type expected")),
        }
    }

    pub fn is_always_zero(&mut self, l: Level) -> bool {
        let l = self.instantiate_level(l);
        fn go(m: &Meta, l: Level) -> bool {
            match m.st.lv.get(l) {
                LNode::Zero => true,
                LNode::Max(a, b) => go(m, a) && go(m, b),
                LNode::IMax(_, b) => go(m, b),
                _ => false,
            }
        }
        go(self, l)
    }

    /// Whether `e` is a proposition (`isProp`); an error inferring its type is the answer's.
    pub fn is_prop(&mut self, e: Expr) -> R<bool> {
        match self.is_prop_quick(e) {
            LB3::True => return Ok(true),
            LB3::False => return Ok(false),
            LB3::Undef => {}
        }
        let t = self.infer(e)?;
        let t = self.whnf_d(t)?;
        Ok(match self.st.get(t) {
            E::Sort(l) => self.is_always_zero(l),
            _ => false,
        })
    }
    /// Whether `e` is a proof.
    pub fn is_proof(&mut self, e: Expr) -> R<bool> {
        match self.is_proof_quick(e) {
            LB3::True => return Ok(true),
            LB3::False => return Ok(false),
            LB3::Undef => {}
        }
        let t = self.infer(e)?;
        self.is_prop(t)
    }

    /// The type of an application head that `isProofQuick`/`isPropQuick` inspect, with the universe substitution
    /// still to be applied to it.
    fn quick_head_type(&mut self, e: Expr) -> Option<(Expr, LSub)> {
        match self.st.get(e) {
            E::Const(c, us) => {
                let ci = self.find(c)?;
                let (ty, ps) = (ci.ty, SmallVec::from_slice(&ci.lparams));
                let us = SmallVec::from_slice(self.st.lv.list_get(us));
                (ps.len() == us.len()).then_some((ty, LSub(ps, us)))
            }
            E::FVar(x) if self.fvars[x as usize].home != super::UNDECLARED => Some((self.fvars[x as usize].ty, LSub::default())),
            E::MVar(m) if self.mvars[m as usize].declared() => Some((self.mvar_ty(m), LSub::default())),
            _ => None,
        }
    }
    fn sub_level(&mut self, l: Level, sub: &LSub) -> Level {
        if sub.0.is_empty() { l } else { self.st.lv.instantiate(l, &sub.0, &sub.1) }
    }
    /// The head of `e` with `sub` applied to the universe levels of a constant head.
    fn sub_head(&mut self, e: Expr, sub: &LSub) -> Expr {
        match self.st.get(e) {
            E::Const(c, us) if !sub.0.is_empty() => {
                let mut v: SmallVec<[Level; 8]> = SmallVec::from_slice(self.st.lv.list_get(us));
                for l in &mut v {
                    *l = self.st.lv.instantiate(*l, &sub.0, &sub.1);
                }
                self.st.cnst(c, &v)
            }
            _ => e,
        }
    }
    /// Lean's `isArrowProp`: whether `t` is `A₁ → … → Aₙ → Prop`.
    fn is_arrow_prop(&mut self, t: Expr, n: u32, sub: &LSub) -> LB3 {
        match self.st.get(t) {
            E::Sort(l) if n == 0 => {
                let l = self.sub_level(l, sub);
                if self.is_always_zero(l) { LB3::True } else { LB3::False }
            }
            E::Pi(..) if n == 0 => LB3::False,
            E::Pi(_, _, _, b) => self.is_arrow_prop(b, n - 1, sub),
            E::Let(_, _, _, b, _) => self.is_arrow_prop(b, n, sub),
            E::MData(_, x) => self.is_arrow_prop(x, n, sub),
            _ => LB3::Undef,
        }
    }
    pub(crate) fn is_prop_quick_app(&mut self, f: Expr, n: u32, sub: &LSub) -> LB3 {
        match self.st.get(f) {
            E::Const(..) | E::FVar(_) | E::MVar(_) => {
                let f = self.sub_head(f, sub);
                match self.quick_head_type(f) {
                    Some((t, s2)) => self.is_arrow_prop(t, n, &s2),
                    None => LB3::Undef,
                }
            }
            E::App(g, _) => self.is_prop_quick_app(g, n + 1, sub),
            E::Let(_, _, _, b, _) => self.is_prop_quick_app(b, n, sub),
            E::Lam(..) if n == 0 => LB3::False,
            E::Lam(_, _, _, b) => self.is_prop_quick_app(b, n - 1, sub),
            E::MData(_, x) => self.is_prop_quick_app(x, n, sub),
            _ => LB3::Undef,
        }
    }
    /// Lean's `isPropQuick`.
    pub fn is_prop_quick(&mut self, e: Expr) -> LB3 {
        self.is_prop_quick_sub(e, &LSub::default())
    }
    fn is_prop_quick_sub(&mut self, e: Expr, sub: &LSub) -> LB3 {
        match self.st.get(e) {
            E::Nat(_) | E::BigNat(_) | E::Str(_) | E::Sort(_) | E::Lam(..) => LB3::False,
            E::Let(_, _, _, b, _) | E::Pi(_, _, _, b) => self.is_prop_quick_sub(b, sub),
            E::Const(..) | E::FVar(_) | E::MVar(_) => {
                let e = self.sub_head(e, sub);
                match self.quick_head_type(e) {
                    Some((t, s2)) => self.is_arrow_prop(t, 0, &s2),
                    None => LB3::Undef,
                }
            }
            E::App(f, _) => self.is_prop_quick_app(f, 1, sub),
            E::MData(_, x) => self.is_prop_quick_sub(x, sub),
            E::BVar(_) | E::Proj(..) => LB3::Undef,
        }
    }
    /// Lean's `isArrowProposition'`: `Ok(r)`, or `Err((i, num_args))` for a result `x a_1 ... a_num_args`
    /// whose head `x` is the `i`-th enclosing binder.
    fn is_arrow_proposition(&mut self, t: Expr, n: u32, sub: &LSub) -> Result<LB3, (u32, u32)> {
        let r = match self.st.get(t) {
            E::Pi(_, _, d, b) if n > 0 => (self.is_arrow_proposition(b, n - 1, sub), d),
            E::Let(_, d, _, b, _) => (self.is_arrow_proposition(b, n, sub), d),
            E::MData(_, x) => return self.is_arrow_proposition(x, n, sub),
            E::BVar(i) if n == 0 => return Err((i, 0)),
            _ if n == 0 => {
                let mut f = t;
                let mut num_args = 0u32;
                while let E::App(fun, _) = self.st.get(f) {
                    f = fun;
                    num_args += 1;
                }
                if let E::BVar(i) = self.st.get(f) {
                    return Err((i, num_args));
                }
                return Ok(self.is_prop_quick_sub(t, sub));
            }
            _ => return Ok(LB3::Undef),
        };
        match r {
            (Err((0, num_args)), d) => Ok(self.check_prop(d, num_args, sub)),
            (Err((i, num_args)), _) => Err((i - 1, num_args)),
            (r, _) => r,
        }
    }
    fn check_prop(&mut self, e: Expr, num_args: u32, sub: &LSub) -> LB3 {
        match self.st.get(e) {
            E::Sort(l) if num_args == 0 => {
                let l = self.sub_level(l, sub);
                if self.st.lv.is_never_zero(l) {
                    LB3::False
                } else if self.st.lv.is_zero(l) {
                    LB3::True
                } else {
                    LB3::Undef
                }
            }
            E::Pi(_, _, _, b) if num_args > 0 => self.check_prop(b, num_args - 1, sub),
            E::MData(_, x) => self.check_prop(x, num_args, sub),
            E::App(f, a) if self.st.is_const_of(f, self.k.out_param) => self.check_prop(a, num_args, sub),
            _ => LB3::Undef,
        }
    }
    pub(crate) fn is_proof_quick_app(&mut self, f: Expr, n: u32) -> LB3 {
        match self.st.get(f) {
            E::Const(..) | E::FVar(_) | E::MVar(_) => match self.quick_head_type(f) {
                Some((t, s2)) => self.is_arrow_proposition(t, n, &s2).unwrap_or(LB3::Undef),
                None => LB3::Undef,
            },
            E::App(g, _) => self.is_proof_quick_app(g, n + 1),
            E::Let(_, _, _, b, _) => self.is_proof_quick_app(b, n),
            E::Lam(_, _, _, b) if n == 0 => self.is_proof_quick(b),
            E::Lam(_, _, _, b) => self.is_proof_quick_app(b, n - 1),
            E::MData(_, x) => self.is_proof_quick_app(x, n),
            _ => LB3::Undef,
        }
    }
    /// Lean's `isProofQuick`.
    pub fn is_proof_quick(&mut self, e: Expr) -> LB3 {
        match self.st.get(e) {
            E::BVar(_) | E::Proj(..) => LB3::Undef,
            E::Nat(_) | E::BigNat(_) | E::Str(_) | E::Sort(_) | E::Pi(..) => LB3::False,
            E::Lam(_, _, _, b) | E::Let(_, _, _, b, _) => self.is_proof_quick(b),
            E::Const(..) | E::FVar(_) | E::MVar(_) => match self.quick_head_type(e) {
                Some((t, s2)) => self.is_arrow_proposition(t, 0, &s2).unwrap_or(LB3::Undef),
                None => LB3::Undef,
            },
            E::App(f, _) => self.is_proof_quick_app(f, 1),
            E::MData(_, x) => self.is_proof_quick(x),
        }
    }
    /// Whether `e` is a type (its type is a sort).
    pub fn is_type(&mut self, e: Expr) -> R<bool> {
        let t = self.infer(e)?;
        let t = self.whnf_d(t)?;
        Ok(matches!(self.st.get(t), E::Sort(_)))
    }

    /// The class at the head of `ty` (after binders), if any (Lean's `isClass?`): an error finding it means none, and
    /// only a runtime error goes through, as `try … catch` lets it.
    pub fn is_class(&mut self, ty: Expr) -> R<Option<Name>> {
        super::none_on_error(self.is_class_imp(ty))
    }

    /// Lean's `isClassImp?`.
    fn is_class_imp(&mut self, ty: Expr) -> R<Option<Name>> {
        let has_mvar = self.st.ex.has_mvar(ty);
        if !has_mvar && let Some(&(generation, r)) = self.caches.is_class.get(&ty) && generation == self.environment_generation {
            return Ok(r);
        }
        // `isClassQuick?` can look under binders without introducing locals. Reduction, on the other
        // hand, must see the entire telescope so its body is instantiated before we normalize it.
        let mut e = ty;
        let r = loop {
            match self.st.get(e) {
                E::Pi(_, _, _, b) | E::MData(_, b) => e = b,
                E::MVar(m) => e = crate::or_none!(self.assignment(m)),
                E::Let(..) | E::Proj(..) => break self.is_class_reducing(ty)?,
                E::Const(..) | E::App(..) => {
                    let head = self.st.app_fn(e);
                    let head = match self.st.get(head) {
                        E::MVar(m) => {
                            let val = crate::or_none!(self.assignment(m));
                            let h = self.st.app_fn(val);
                            if self.st.const_name(h).is_none() { break self.is_class_reducing(ty)?; }
                            h
                        }
                        E::Lam(..) => break self.is_class_reducing(ty)?,
                        _ => head,
                    };
                    let Some(c) = self.st.const_name(head) else { break None };
                    if self.info.is_class(c) { break Some(c); }
                    if self.const_kind_tag(c) == Some(Kind::DEFINITION) {
                        // The quick test of a definition depends on transparency.
                        if self.info.red(c) == crate::info::Red::Reducible {
                            break self.is_class_reducing(ty)?;
                        }
                        if self.transparency < super::Transparency::Default {
                            return Ok(None);
                        }
                        // The expensive test runs at reducible transparency. Opening a telescope
                        // substitutes the arguments but cannot change a rigid definition head.
                        // Keep the full reduction for special head rules and observable callbacks.
                        if self.st.head_const(e) == Some(c)
                            && self.st.names.prefix(c) != self.k.nat
                            && !self.info.matchers.contains_key(&c)
                            && !self.info.aux_recursors.contains(&c)
                            && !self.at_matcher && self.can_unfold_custom.is_none()
                            && !self.opts.diagnostics && self.zeta_tracked.is_none()
                        {
                            break None;
                        }
                        let result = self.is_class_reducing(ty)?;
                        if result.is_some() { return Ok(result); }
                        break None;
                    }
                    break None;
                }
                _ => break None,
            }
        };
        if !has_mvar {
            self.caches.is_class.insert(ty, (self.environment_generation, r));
        }
        Ok(r)
    }

    /// Lean's `isClassExpensive?`: reduce at reducible transparency under the binders of the original type.
    fn is_class_reducing(&mut self, ty: Expr) -> R<Option<Name>> {
        self.with_transparency(super::Transparency::Reducible, |m| {
            let saved = m.lctx;
            let r = m.forall_telescope_reducing(ty).and_then(|(_, body)| m.whnf(body));
            m.lctx = saved;
            let body = r?;
            Ok(m.st.const_name(m.st.app_fn(body)).filter(|&c| m.info.is_class(c)))
        })
    }

    /// A local declaration that is not registered as a local instance.
    pub fn push_local_raw(&mut self, name: Name, ty: Expr, val: Option<Expr>, bi: BI) -> Expr {
        let id = self.fvars.len() as u32;
        self.fvars.push(super::FVarDecl { name, ty, val, bi, nondep: false, home: super::Ctx(0), inst: false, kind: super::LocalKind::Default });
        let c = self.push_node_pub(self.lctx, id);
        self.fvars[id as usize].home = c;
        self.lctx = c;
        self.st.fvar(id)
    }

    /// The type of a constant, if it is one.
    pub fn const_kind(&self, n: Name) -> Option<&Kind> {
        self.find(n).map(|c| &c.kind)
    }
}

/// A three-valued answer of the quick checks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LB3 {
    True,
    False,
    Undef,
}

/// A universe substitution (parameters, levels) still to be applied to a constant's type.
#[derive(Default)]
pub struct LSub(SmallVec<[Name; 4]>, SmallVec<[Level; 4]>);


#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Const, Env, Store};
    use crate::info::ClassInfo;

    #[test]
    fn inferred_motive_beta_reduces_an_annotated_lambda_in_function_position() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let ty = m.st.prop();
        let var = m.st.bvar(0);
        let id = m.st.lam(Name::ANON, BI::Default, ty, var);
        let annotation = m.st.kv(&[]);
        let motive = m.st.mdata(annotation, id);
        let x = m.st.fvar(0);
        let body = m.st.apps(var, &[id, x]);
        let expected = m.st.app(id, x);
        assert_eq!(m.instantiate_beta_rev(body, &[motive]), expected);
        assert_eq!(m.instantiate_beta_rev(var, &[motive]), motive);
    }

    #[test]
    fn class_test_only_opens_a_telescope_for_an_unfoldable_alias() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let class = m.n("C");
        let ty = m.st.prop();
        let pred = m.st.pi(Name::ANON, BI::Default, ty, ty);
        m.env.push(Const { name: class, lparams: vec![], ty: pred, kind: Kind::Axiom, unsafe_: false });
        m.info.classes.insert(class, ClassInfo::default());
        let value = m.st.cnst(class, &[]);
        for (alias, red, expected) in [
            ("P", crate::info::Red::Semireducible, None),
            ("Q", crate::info::Red::Reducible, Some(class)),
        ] {
            let name = m.n(alias);
            let kind = Kind::Def { value, hints: crate::env::Hints::Regular(1), all: crate::env::Block::Alone, partial: false };
            m.env.push(Const { name, lparams: vec![], ty: pred, kind, unsafe_: false });
            m.info.red.insert(name, red);
            let head = m.st.cnst(name, &[]);
            let arg = m.st.bvar(0);
            let body = m.st.app(head, arg);
            let telescope = m.st.pi(Name::ANON, BI::Default, ty, body);
            let before = m.fvars.len();
            assert_eq!(m.is_class(telescope).unwrap(), expected);
            if expected.is_none() {
                assert_eq!(m.fvars.len(), before);
            }
        }
    }

    #[test]
    fn local_instance_type_can_reduce_to_a_class_under_a_binder() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let class = m.n("C");
        let level = m.st.lv.succ(Level(0));
        let ty = m.st.sort(level);
        let prop = m.st.prop();
        let class_ty = m.st.pi(Name::ANON, BI::Default, ty, prop);
        m.env.push(Const { name: class, lparams: vec![], ty: class_ty, kind: Kind::Axiom, unsafe_: false });
        m.info.classes.insert(class, ClassInfo::default());
        let cls = m.st.cnst(class, &[]);
        let f = m.st.bvar(0);
        let arg = m.st.bvar(1);
        let body = m.st.app(f, arg);
        let body = m.st.mk(E::Let(Name::ANON, class_ty, cls, body, false));
        let instance_ty = m.st.pi(Name::ANON, BI::Default, ty, body);
        let ctx = m.lctx;
        assert_eq!(m.is_class(instance_ty).unwrap(), Some(class));
        assert_eq!(m.lctx, ctx);
        let instance = m.push_local(Name::ANON, instance_ty, None, BI::Default, false);
        assert_eq!(m.ctx_insts(m.lctx), vec![m.fvar_id(instance)]);
    }
}


#[cfg(test)]
mod lazy_let_tests {
    use super::*;
    use crate::env::{Const, Env, Kind, Store};
    use crate::expr::{BI, E};

    fn meta_with_nat() -> Meta {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let one = m.st.lv.one();
        let ty = m.st.sort(one);
        m.env.push(Const { name: m.k.nat, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false });
        let f_name = m.n("f");
        let nat = m.st.cnst(m.k.nat, &[]);
        let nat_nat = m.st.pi(Name::ANON, BI::Default, nat, nat);
        m.env.push(Const { name: f_name, lparams: vec![], ty: nat_nat, kind: Kind::Axiom, unsafe_: false });
        let p_name = m.n("P");
        let p_ty = m.st.pi(Name::ANON, BI::Default, nat, ty);
        m.env.push(Const { name: p_name, lparams: vec![], ty: p_ty, kind: Kind::Axiom, unsafe_: false });
        let mkp = m.n("mkP");
        let p_c = m.st.cnst(p_name, &[]);
        let b0 = m.st.bvar(0);
        let p_b0 = m.st.app(p_c, b0);
        let mkp_ty = m.st.pi(Name::ANON, BI::Default, nat, p_b0);
        m.env.push(Const { name: mkp, lparams: vec![], ty: mkp_ty, kind: Kind::Axiom, unsafe_: false });
        m
    }

    #[test]
    fn infer_lambda_lazy_let_dropped_kept_and_unfolded() {
        let mut m = meta_with_nat();
        let nat = m.st.cnst(m.k.nat, &[]);
        let f_n = m.n("f");
        let mkp_n = m.n("mkP");
        let p_n = m.n("P");
        let f = m.st.cnst(f_n, &[]);
        let mkp = m.st.cnst(mkp_n, &[]);
        let p = m.st.cnst(p_n, &[]);
        let b0 = m.st.bvar(0);
        let b1 = m.st.bvar(1);
        let x_n = m.n("x");
        let y_n = m.n("y");
        let z_n = m.n("z");

        // 1. Unused let dropped by used_let_only, lazy value never materialized:
        let f_b0 = m.st.app(f, b0);
        let let_unused = m.st.mk(E::Let(y_n, nat, f_b0, b1, false));
        let lam1 = m.st.lam(x_n, BI::Default, nat, let_unused);
        let ty1 = m.infer(lam1).unwrap();
        let exp1 = m.st.pi(x_n, BI::Default, nat, nat);
        assert_eq!(ty1, exp1);
        assert!(m.lazy_lets.is_empty());
        assert!(m.lazy_let_xs.is_empty());

        // 2. Used let kept in result type without re-abstracting lazy value:
        let mkp_b0 = m.st.app(mkp, b0);
        let let_used = m.st.mk(E::Let(y_n, nat, f_b0, mkp_b0, false));
        let lam2 = m.st.lam(x_n, BI::Default, nat, let_used);
        let ty2 = m.infer(lam2).unwrap();
        let p_b0 = m.st.app(p, b0);
        let exp2_let = m.st.mk(E::Let(y_n, nat, f_b0, p_b0, false));
        let exp2 = m.st.pi(x_n, BI::Default, nat, exp2_let);
        assert_eq!(ty2, exp2);
        assert!(m.lazy_lets.is_empty());

        // 3. Lazy let unfolded by whnf/defeq during infer (type-level let):
        let one = m.st.lv.one();
        let sort1 = m.st.sort(one);
        let inner_lam = m.st.lam(z_n, BI::Default, b0, b0);
        let let_ty = m.st.mk(E::Let(y_n, sort1, p_b0, inner_lam, false));
        let lam3 = m.st.lam(x_n, BI::Default, nat, let_ty);
        let ty3 = m.infer(lam3).unwrap();
        let inner_pi = m.st.pi(z_n, BI::Default, b0, b1);
        let exp3_let = m.st.mk(E::Let(y_n, sort1, p_b0, inner_pi, false));
        let exp3 = m.st.pi(x_n, BI::Default, nat, exp3_let);
        assert_eq!(ty3, exp3);
        assert!(m.lazy_lets.is_empty());

        // 4. Nested infer_lambda inside infer_lambda:
        let w_n = m.n("w");
        let f_b1 = m.st.app(f, b1);
        let inner_let = m.st.mk(E::Let(w_n, nat, f_b1, mkp_b0, false));
        let inner = m.st.lam(z_n, BI::Default, nat, inner_let);
        let outer_let = m.st.mk(E::Let(y_n, nat, f_b0, inner, false));
        let outer = m.st.lam(x_n, BI::Default, nat, outer_let);
        let ty4 = m.infer(outer).unwrap();
        let exp4_w = m.st.mk(E::Let(w_n, nat, f_b1, p_b0, false));
        let exp4_z = m.st.pi(z_n, BI::Default, nat, exp4_w);
        let exp4_y = m.st.mk(E::Let(y_n, nat, f_b0, exp4_z, false));
        let exp4 = m.st.pi(x_n, BI::Default, nat, exp4_y);
        assert_eq!(ty4, exp4);
        assert!(m.lazy_lets.is_empty());
        assert!(m.lazy_let_xs.is_empty());

        // 5. Lazy let materialized cleanly when unfolded via whnf inside infer_app:
        let p_fx = m.st.app(p, f_b1);
        let id_pfx = m.st.lam(z_n, BI::Default, p_fx, b0);
        let app_ok = m.st.app(id_pfx, mkp_b0);
        let lam5_let = m.st.mk(E::Let(y_n, nat, f_b0, app_ok, false));
        let lam5 = m.st.lam(x_n, BI::Default, nat, lam5_let);
        let ty5 = m.infer(lam5).unwrap();
        let p_fb0 = m.st.app(p, f_b0);
        let exp5 = m.st.pi(x_n, BI::Default, nat, p_fb0);
        assert_eq!(ty5, exp5);
        assert!(m.lazy_lets.is_empty());
        assert!(m.lazy_let_xs.is_empty());
    }
}
