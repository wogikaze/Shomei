//! Proving an equality on the side, from what the goal knows (Lean's `Grind/ProveEq.lean`).
#![forbid(unsafe_code)]
use super::Grind;
use crate::core::Core;
use crate::elab::Elab;
use crate::expr::{BI, E, Expr};
use crate::meta::{MKind, R};
use rustc_hash::FxHashMap;

#[derive(Default)]
struct Abstract {
    cache: FxHashMap<(Expr, Expr), Expr>,
    types: Vec<Expr>,
    lhss: Vec<Expr>,
    rhss: Vec<Expr>,
}

impl<C: Core> Elab<C> {
    /// `ensureInternalized`.
    pub(super) fn gr_ensure(&mut self, g: &mut Grind, e: Expr) -> R<Expr> {
        if g.g.has(e) {
            return Ok(e);
        }
        let e = self.gr_preprocess_light(g, e)?;
        self.gr_internalize(g, e, 0, None)?;
        Ok(e)
    }

    /// `withoutModifyingState`.
    pub(super) fn gr_aside<T>(&mut self, g: &mut Grind, f: impl FnOnce(&mut Self, &mut Grind) -> R<T>) -> R<T> {
        let saved = g.g.clone();
        g.g.todo.clear();
        // Lean drops what closes the goal here with the metavariable context it saved: the goal of the trial is its own.
        let goal = self.m.mdecl(saved.mvar);
        let (ty, lctx) = (goal.ty, goal.lctx);
        let outer = self.m.lctx();
        self.m.set_lctx(lctx);
        let trial = self.m.new_mvar(ty, MKind::SyntheticOpaque);
        self.m.set_lctx(outer);
        g.g.mvar = self.mvar_id(trial);
        let r = f(self, g);
        g.g = saved;
        r
    }

    /// `proveEq?`.
    pub(super) fn gr_prove_eq(&mut self, g: &mut Grind, l: Expr, r: Expr, abstracted: bool) -> R<Option<Expr>> {
        if !self.gr_same_type(g, l, r)? {
            return Ok(None);
        }
        if g.g.has(l) && g.g.has(r) {
            if g.g.eqv(l, r) {
                return self.gr_eq_proof(g, l, r).map(Some);
            }
            if !abstracted {
                return Ok(None);
            }
            return self.gr_aside(g, |me, g| me.gr_try_abstract(g, l, r));
        }
        self.gr_aside(g, |me, g| {
            let (l, r) = (me.gr_ensure(g, l)?, me.gr_ensure(g, r)?);
            me.gr_process(g)?;
            if g.g.eqv(l, r) {
                me.gr_eq_proof(g, l, r).map(Some)
            } else if abstracted {
                me.gr_try_abstract(g, l, r)
            } else {
                Ok(None)
            }
        })
    }

    /// `proveHEq?`.
    pub(super) fn gr_prove_heq(&mut self, g: &mut Grind, l: Expr, r: Expr) -> R<Option<Expr>> {
        if g.g.has(l) && g.g.has(r) {
            return if g.g.eqv(l, r) { self.gr_heq_proof(g, l, r).map(Some) } else { Ok(None) };
        }
        self.gr_aside(g, |me, g| {
            let (l, r) = (me.gr_ensure(g, l)?, me.gr_ensure(g, r)?);
            me.gr_process(g)?;
            if g.g.eqv(l, r) { me.gr_heq_proof(g, l, r).map(Some) } else { Ok(None) }
        })
    }

    fn gr_try_abstract(&mut self, g: &mut Grind, l: Expr, r: Expr) -> R<Option<Expr>> {
        let Some((l, r)) = self.gr_abstract_mismatches(g, l, r)? else { return Ok(None) };
        let (l, r) = (self.gr_ensure(g, l)?, self.gr_ensure(g, r)?);
        self.gr_process(g)?;
        if g.g.eqv(l, r) { self.gr_eq_proof(g, l, r).map(Some) } else { Ok(None) }
    }

    /// `abstractGroundMismatches?`: both sides as one function applied to the closed parts, under binders, that differ
    /// and are equal in the goal.
    fn gr_abstract_mismatches(&mut self, g: &mut Grind, l: Expr, r: Expr) -> R<Option<(Expr, Expr)>> {
        let (l, r) = (self.gr_share(g, l)?, self.gr_share(g, r)?);
        let mut s = Abstract::default();
        let Some(mut f) = self.gr_abs_go(g, &mut s, l, r, 0)? else { return Ok(None) };
        if s.lhss.is_empty() {
            return Ok(None);
        }
        let x = self.m.n("_x");
        for &t in &s.types {
            f = self.m.st().lam(x, BI::Default, t, f);
        }
        let ty = self.m.infer(f)?;
        let u = self.m.get_level(ty)?;
        let f = self.mk_const_app("Lean.Grind.abstractFn", &[u], &[ty, f]);
        Ok(Some((self.m.st().apps(f, &s.lhss), self.m.st().apps(f, &s.rhss))))
    }

    fn gr_abs_go(&mut self, g: &mut Grind, s: &mut Abstract, l: Expr, r: Expr, off: u32) -> R<Option<Expr>> {
        if l == r {
            return Ok(Some(l));
        }
        if let Some(&e) = s.cache.get(&(l, r)) {
            return Ok(Some(e));
        }
        let e = self.gr_abs_core(g, s, l, r, off)?;
        if let Some(e) = e {
            s.cache.insert((l, r), e);
        }
        Ok(e)
    }

    fn gr_abs_core(&mut self, g: &mut Grind, s: &mut Abstract, l: Expr, r: Expr, off: u32) -> R<Option<Expr>> {
        if off > 0 && !self.has_loose(l) && !self.has_loose(r) {
            let (a, b) = (self.gr_ensure(g, l)?, self.gr_ensure(g, r)?);
            self.gr_process(g)?;
            if g.g.eqv(a, b) && self.gr_same_type(g, a, b)? {
                let t = self.m.infer(a)?;
                let i = s.types.len() as u32 + off;
                s.types.push(t);
                s.lhss.push(a);
                s.rhss.push(b);
                return Ok(Some(self.m.st().bvar(i)));
            }
        }
        macro_rules! go {
            ($a:expr, $b:expr, $o:expr) => {
                match self.gr_abs_go(g, s, $a, $b, $o)? {
                    Some(e) => e,
                    None => return Ok(None),
                }
            };
        }
        Ok(Some(match (self.m.st_ref().get(l), self.m.st_ref().get(r)) {
            (E::MData(k, a), E::MData(_, b)) => {
                let a = go!(a, b, off);
                self.m.st().mdata(k, a)
            }
            (E::Proj(n, i, a), E::Proj(m, j, b)) if n == m && i == j => {
                let a = go!(a, b, off);
                self.m.st().mk(E::Proj(n, i, a))
            }
            (E::App(f, a), E::App(h, b)) => {
                let f = go!(f, h, off);
                let a = go!(a, b, off);
                self.m.st().app(f, a)
            }
            (E::Pi(n, bi, d, b), E::Pi(_, _, d2, b2)) => {
                let d = go!(d, d2, off);
                let b = go!(b, b2, off + 1);
                self.m.st().pi(n, bi, d, b)
            }
            (E::Lam(n, bi, d, b), E::Lam(_, _, d2, b2)) => {
                let d = go!(d, d2, off);
                let b = go!(b, b2, off + 1);
                self.m.st().lam(n, bi, d, b)
            }
            (E::Let(n, t, v, b, nd), E::Let(_, t2, v2, b2, _)) => {
                let t = go!(t, t2, off);
                let v = go!(v, v2, off);
                let b = go!(b, b2, off + 1);
                self.m.st().mk(E::Let(n, t, v, b, nd))
            }
            _ => return Ok(None),
        }))
    }
}
