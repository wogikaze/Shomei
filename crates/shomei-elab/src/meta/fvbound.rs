//! Abstraction that skips subterms older than the abstracted free variables. Instantiating a delayed
//! assignment abstracts its pending value over the assignment's free variables; for nested ones, as `obtain`
//! and `intro` make, every level walks the whole value again, though most of it mentions only older free
//! variables (the declaration's parameters). An upper bound on the newest free-variable expression ID in each
//! subterm is remembered for the declaration, and any subterm whose bound is below the abstracted variables'
//! lower bound is left as is.
use super::Meta;
use crate::env::TCache;
use crate::expr::{E, Expr};

/// Upper bound on `Expr.0` of every `E::FVar` subterm occurring in an expression with free variables,
/// in an exact entry-bounded map so hits never depend on hash collisions (ideas/heartbeats.md, rule 6).
#[derive(Default)]
pub struct FvBound {
    map: rustc_hash::FxHashMap<Expr, u32>,
}

const MAX_ENTRIES: usize = 1 << 17;

impl FvBound {
    pub fn clear(&mut self) {
        crate::shared::clear_map(&mut self.map);
    }
    #[inline]
    pub(crate) fn get(&self, e: Expr) -> Option<u32> {
        self.map.get(&e).copied()
    }
    #[inline]
    fn put(&mut self, e: Expr, b: u32) {
        if self.map.len() >= MAX_ENTRIES {
            self.map.clear();
        }
        self.map.insert(e, b);
    }
}

impl Meta {
    /// Cached upper bound on `Expr.0` of every `E::FVar` subterm in `e`, if known.
    #[inline(always)]
    pub(crate) fn fvbound_get(&self, e: Expr) -> Option<u32> {
        self.fvbound.get(e)
    }

    /// `abstract_fvars`, leaving alone the subterms whose free variables are all older than `xs`.
    #[inline]
    pub(crate) fn abstract_fvars_newer(&mut self, e: Expr, xs: &[u32]) -> Expr {
        self.abstract_fvars_newer_at(e, 0, xs)
    }

    /// `abstract_fvars_at`, leaving alone the subterms whose free variables are all older than `xs`.
    #[inline(never)]
    pub(crate) fn abstract_fvars_newer_at(&mut self, e: Expr, off: u32, xs: &[u32]) -> Expr {
        if xs.is_empty() || !self.st.ex.has_fvar(e) {
            return e;
        }
        let lower_bound = xs.iter().map(|&x| self.st.fvar_lower_bound(x)).min().unwrap_or(u32::MAX);
        if e.0 < lower_bound {
            return e;
        }
        if let Some(b) = self.fvbound.get(e) && b < lower_bound {
            return e;
        }
        let mut cache = self.st.pool.take();
        let r = self.absn_go(e, off, xs, lower_bound, &mut cache).0;
        self.st.pool.give(cache);
        r
    }

    /// `abstract_fvars_newer_at` with caller-precomputed `lower_bound` and a reusable traversal cache.
    #[inline]
    pub(crate) fn abstract_fvars_with_cache(
        &mut self, e: Expr, off: u32, xs: &[u32], lower_bound: u32, cache: &mut Option<Box<TCache>>,
    ) -> Expr {
        if e.0 < lower_bound || !self.st.ex.has_fvar(e) {
            return e;
        }
        if let Some(b) = self.fvbound.get(e) && b < lower_bound {
            return e;
        }
        let mut c = match cache.take() {
            Some(c) => c,
            None => self.st.pool.take(),
        };
        let r = self.absn_go(e, off, xs, lower_bound, &mut c).0;
        *cache = Some(c);
        r
    }

    /// The abstraction of `e` and an upper bound on `Expr.0` of every `E::FVar` subterm in `e`
    /// (0 when `e` contains no free variables).
    fn absn_go(&mut self, e: Expr, off: u32, xs: &[u32], lower_bound: u32, cache: &mut TCache) -> (Expr, u32) {
        if !self.st.ex.has_fvar(e) {
            return (e, 0);
        }
        if e.0 < lower_bound {
            return (e, e.0);
        }
        if let E::FVar(x) = self.st.get(e) {
            return match self.st.fvar_pos(xs, x) {
                Some(j) => (self.st.bvar(off + (xs.len() - 1 - j) as u32), e.0),
                None => (e, e.0),
            };
        }
        let cached = self.fvbound.get(e);
        if let Some(b) = cached {
            if b < lower_bound {
                return (e, b);
            }
            if let Some(r) = cache.get(e, off) {
                return (r, b);
            }
        } else if let Some(r) = cache.get(e, off) {
            return (r, e.0);
        }
        let (r, b) = match self.st.get(e) {
            E::App(f, a) => {
                let (f2, bf) = self.absn_go(f, off, xs, lower_bound, cache);
                let (a2, ba) = self.absn_go(a, off, xs, lower_bound, cache);
                let r = if f2 == f && a2 == a { e } else { self.st.app(f2, a2) };
                (r, bf.max(ba))
            }
            E::Lam(x, bi, t, b) => {
                let (t2, bt) = self.absn_go(t, off, xs, lower_bound, cache);
                let (b2, bb) = self.absn_go(b, off + 1, xs, lower_bound, cache);
                let r = if t2 == t && b2 == b { e } else { self.st.lam(x, bi, t2, b2) };
                (r, bt.max(bb))
            }
            E::Pi(x, bi, t, b) => {
                let (t2, bt) = self.absn_go(t, off, xs, lower_bound, cache);
                let (b2, bb) = self.absn_go(b, off + 1, xs, lower_bound, cache);
                let r = if t2 == t && b2 == b { e } else { self.st.pi(x, bi, t2, b2) };
                (r, bt.max(bb))
            }
            E::Let(x, t, v, b, nd) => {
                let (t2, bt) = self.absn_go(t, off, xs, lower_bound, cache);
                let (v2, bv) = self.absn_go(v, off, xs, lower_bound, cache);
                let (b2, bb) = self.absn_go(b, off + 1, xs, lower_bound, cache);
                let r = if t2 == t && v2 == v && b2 == b { e } else { self.st.mk(E::Let(x, t2, v2, b2, nd)) };
                (r, bt.max(bv).max(bb))
            }
            E::Proj(n, i, x) => {
                let (x2, bx) = self.absn_go(x, off, xs, lower_bound, cache);
                let r = if x2 == x { e } else { self.st.mk(E::Proj(n, i, x2)) };
                (r, bx)
            }
            E::MData(kv, x) => {
                let (x2, bx) = self.absn_go(x, off, xs, lower_bound, cache);
                let r = if x2 == x { e } else { self.st.mk(E::MData(kv, x2)) };
                (r, bx)
            }
            _ => (e, 0),
        };
        if cached.is_none_or(|old| b < old) {
            self.fvbound.put(e, b);
        }
        if b >= lower_bound {
            cache.put(e, off, r);
        }
        (r, b)
    }
}
