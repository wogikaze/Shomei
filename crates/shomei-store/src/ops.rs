//! Substitution and abstraction on terms.
//!
//! The semantics follow Lean's `instantiate`, `abstract`, `liftLooseBVars`
//! and `lowerLooseBVars` (`kernel/instantiate.cpp`, `kernel/abstract.cpp`).
//! Every traversal skips subterms that the cached node data shows to be
//! unaffected, and visits a shared subterm once.

use crate::{
    expr::{E, ExprId, FVarId, Node},
    level::LevelId,
    name::NameId,
    store::Terms,
};
use rustc_hash::{FxHashMap, FxHashSet};

type Memo = FxHashMap<(ExprId, u32), ExprId>;

impl Terms<'_> {
    /// Rebuild `node` (the node of `e`) with the children mapped by `f`,
    /// which receives the child and the number of binders crossed to reach it.
    #[inline]
    fn map_children(
        &mut self,
        e: ExprId,
        node: &Node,
        mut f: impl FnMut(&mut Self, ExprId, u32) -> ExprId,
    ) -> ExprId {
        match node.view() {
            E::App(g, x) => {
                let (g2, x2) = (f(self, g, 0), f(self, x, 0));
                if g2 == g && x2 == x { e } else { self.app(g2, x2) }
            }
            E::Lam(n, bi, t, b) => {
                let (t2, b2) = (f(self, t, 0), f(self, b, 1));
                if t2 == t && b2 == b { e } else { self.lam(n, bi, t2, b2) }
            }
            E::Pi(n, bi, t, b) => {
                let (t2, b2) = (f(self, t, 0), f(self, b, 1));
                if t2 == t && b2 == b { e } else { self.pi(n, bi, t2, b2) }
            }
            E::Let(n, t, v, b, nondep) => {
                let (t2, v2, b2) = (f(self, t, 0), f(self, v, 0), f(self, b, 1));
                if t2 == t && v2 == v && b2 == b { e } else { self.let_(n, t2, v2, b2, nondep) }
            }
            E::MData(kv, x) => {
                let x2 = f(self, x, 0);
                if x2 == x { e } else { self.mdata(kv, x2) }
            }
            E::Proj(s, i, x) => {
                let x2 = f(self, x, 0);
                if x2 == x { e } else { self.proj(s, i, x2) }
            }
            _ => e,
        }
    }

    /// `e.liftLooseBVars start by`: add `by` to the loose bound variables
    /// with index at least `start`.
    pub fn lift_loose_bvars(&mut self, e: ExprId, start: u32, by: u32) -> ExprId {
        if by == 0 || self.node(e).lbr <= start {
            return e;
        }
        self.lift_go(e, start, by, &mut Memo::default())
    }

    fn lift_go(&mut self, e: ExprId, start: u32, by: u32, memo: &mut Memo) -> ExprId {
        let node = *self.node(e);
        if node.lbr <= start {
            return e;
        }
        if let E::BVar(i) = node.view() {
            return self.bvar(i + by);
        }
        if let Some(&done) = memo.get(&(e, start)) {
            return done;
        }
        let r = self.map_children(e, &node, |t, c, binders| t.lift_go(c, start + binders, by, memo));
        memo.insert((e, start), r);
        r
    }

    /// `e.lowerLooseBVars start by`: subtract `by` from the loose bound
    /// variables with index at least `start` (which must be at least `by`).
    pub fn lower_loose_bvars(&mut self, e: ExprId, start: u32, by: u32) -> ExprId {
        if by == 0 || self.node(e).lbr <= start {
            return e;
        }
        assert!(start >= by);
        self.lower_go(e, start, by, &mut Memo::default())
    }

    fn lower_go(&mut self, e: ExprId, start: u32, by: u32, memo: &mut Memo) -> ExprId {
        let node = *self.node(e);
        if node.lbr <= start {
            return e;
        }
        if let E::BVar(i) = node.view() {
            return self.bvar(i - by);
        }
        if let Some(&done) = memo.get(&(e, start)) {
            return done;
        }
        let r = self.map_children(e, &node, |t, c, binders| t.lower_go(c, start + binders, by, memo));
        memo.insert((e, start), r);
        r
    }

    /// `e.instantiate subst`: replace the loose bound variable `i` by
    /// `subst[i]`, and lower the loose bound variables beyond `subst`.
    pub fn instantiate(&mut self, e: ExprId, subst: &[ExprId]) -> ExprId {
        if subst.is_empty() || !self.node(e).has_loose_bvars() {
            return e;
        }
        self.inst_go(e, 0, subst, false, &mut Memo::default())
    }

    /// `e.instantiateRev subst`: replace the loose bound variable `i` by
    /// `subst[subst.len() - 1 - i]`.
    pub fn instantiate_rev(&mut self, e: ExprId, subst: &[ExprId]) -> ExprId {
        if subst.is_empty() || !self.node(e).has_loose_bvars() {
            return e;
        }
        self.inst_go(e, 0, subst, true, &mut Memo::default())
    }

    /// `e.instantiate1 a`: replace the loose bound variable 0 by `a`.
    pub fn instantiate1(&mut self, e: ExprId, a: ExprId) -> ExprId {
        self.instantiate(e, &[a])
    }

    fn inst_go(&mut self, e: ExprId, offset: u32, subst: &[ExprId], rev: bool, memo: &mut Memo) -> ExprId {
        let node = *self.node(e);
        if node.lbr <= offset {
            return e;
        }
        if let E::BVar(i) = node.view() {
            let k = (i - offset) as usize;
            return if k < subst.len() {
                let s = if rev { subst[subst.len() - 1 - k] } else { subst[k] };
                self.lift_loose_bvars(s, 0, offset)
            } else {
                self.bvar(i - subst.len() as u32)
            };
        }
        if let Some(&done) = memo.get(&(e, offset)) {
            return done;
        }
        let r = self.map_children(e, &node, |t, c, binders| t.inst_go(c, offset + binders, subst, rev, memo));
        memo.insert((e, offset), r);
        r
    }

    /// `e.abstract xs`: replace the free variable `xs[i]` by the loose bound
    /// variable `xs.len() - 1 - i`.
    pub fn abstract_fvars(&mut self, e: ExprId, xs: &[FVarId]) -> ExprId {
        if xs.is_empty() || !self.node(e).has_fvar() {
            return e;
        }
        self.abstract_go(e, 0, xs, &mut Memo::default())
    }

    fn abstract_go(&mut self, e: ExprId, offset: u32, xs: &[FVarId], memo: &mut Memo) -> ExprId {
        let node = *self.node(e);
        if !node.has_fvar() {
            return e;
        }
        if let E::FVar(f) = node.view() {
            return match xs.iter().rposition(|&x| x == f) {
                Some(i) => self.bvar(offset + (xs.len() - 1 - i) as u32),
                None => e,
            };
        }
        if let Some(&done) = memo.get(&(e, offset)) {
            return done;
        }
        let r = self.map_children(e, &node, |t, c, binders| t.abstract_go(c, offset + binders, xs, memo));
        memo.insert((e, offset), r);
        r
    }

    /// Replace the free variables `xs` by the terms `vs`.
    pub fn replace_fvars(&mut self, e: ExprId, xs: &[FVarId], vs: &[ExprId]) -> ExprId {
        assert_eq!(xs.len(), vs.len());
        let abstracted = self.abstract_fvars(e, xs);
        self.instantiate_rev(abstracted, vs)
    }

    /// Whether the loose bound variable `index` occurs in `e`.
    pub fn has_loose_bvar(&self, e: ExprId, index: u32) -> bool {
        if self.node(e).lbr <= index {
            return false;
        }
        self.has_loose_go(e, index, &mut FxHashSet::default())
    }

    fn has_loose_go(&self, e: ExprId, index: u32, seen: &mut FxHashSet<(ExprId, u32)>) -> bool {
        let node = self.node(e);
        if node.lbr <= index {
            return false;
        }
        match node.view() {
            E::BVar(i) => i == index,
            E::App(f, x) => {
                seen.insert((e, index))
                    && (self.has_loose_go(f, index, seen) || self.has_loose_go(x, index, seen))
            }
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                seen.insert((e, index))
                    && (self.has_loose_go(t, index, seen) || self.has_loose_go(b, index + 1, seen))
            }
            E::Let(_, t, v, b, _) => {
                seen.insert((e, index))
                    && (self.has_loose_go(t, index, seen)
                        || self.has_loose_go(v, index, seen)
                        || self.has_loose_go(b, index + 1, seen))
            }
            E::MData(_, x) | E::Proj(_, _, x) => self.has_loose_go(x, index, seen),
            _ => false,
        }
    }

    /// Whether the free variable `x` occurs in `e`.
    pub fn has_fvar(&self, e: ExprId, x: FVarId) -> bool {
        self.any_fvar(e, &mut |f| f == x)
    }

    /// Whether a free variable satisfying `pred` occurs in `e`.
    pub fn any_fvar(&self, e: ExprId, pred: &mut impl FnMut(FVarId) -> bool) -> bool {
        self.node(e).has_fvar() && self.any_fvar_go(e, pred, &mut FxHashSet::default())
    }

    fn any_fvar_go(
        &self,
        e: ExprId,
        pred: &mut impl FnMut(FVarId) -> bool,
        seen: &mut FxHashSet<ExprId>,
    ) -> bool {
        let node = self.node(e);
        if !node.has_fvar() {
            return false;
        }
        if let E::FVar(f) = node.view() {
            return pred(f);
        }
        if !seen.insert(e) {
            return false;
        }
        let (children, n) = node.children();
        children[..n].iter().any(|&c| self.any_fvar_go(c, pred, seen))
    }

    /// `e.instantiateLevelParams params levels`.
    pub fn instantiate_lparams(&mut self, e: ExprId, params: &[NameId], levels: &[LevelId]) -> ExprId {
        if params.is_empty() || !self.node(e).has_level_param() {
            return e;
        }
        self.lparams_go(e, params, levels, &mut FxHashMap::default())
    }

    fn lparams_go(
        &mut self,
        e: ExprId,
        params: &[NameId],
        levels: &[LevelId],
        memo: &mut FxHashMap<ExprId, ExprId>,
    ) -> ExprId {
        let node = *self.node(e);
        if !node.has_level_param() {
            return e;
        }
        let store = self.store;
        match node.view() {
            E::Sort(u) => {
                let u2 = store.levels.instantiate_params(&store.names, u, params, levels);
                return self.sort(u2);
            }
            E::Const(n, us) => {
                let us2: Vec<LevelId> = store
                    .levels
                    .list_items(us)
                    .iter()
                    .map(|&u| store.levels.instantiate_params(&store.names, u, params, levels))
                    .collect();
                return self.const_with(n, &us2);
            }
            _ => {}
        }
        if let Some(&done) = memo.get(&e) {
            return done;
        }
        let r = self.map_children(e, &node, |t, c, _| t.lparams_go(c, params, levels, memo));
        memo.insert(e, r);
        r
    }

    /// `f.beta args`: apply `f` to `args`, contracting the leading lambdas of `f`.
    pub fn beta(&mut self, f: ExprId, args: &[ExprId]) -> ExprId {
        let mut body = f;
        let mut taken = 0;
        while taken < args.len() {
            match self.view(body) {
                E::Lam(_, _, _, b) => {
                    body = b;
                    taken += 1;
                }
                _ => break,
            }
        }
        if taken == 0 {
            return self.apps(f, args);
        }
        let head = self.instantiate_rev(body, &args[..taken]);
        self.apps(head, &args[taken..])
    }

    /// `e.headBeta`: contract the head redex of an application spine.
    pub fn head_beta(&mut self, e: ExprId) -> ExprId {
        let f = self.app_fn(e);
        if f == e || !matches!(self.view(f), E::Lam(..)) {
            return e;
        }
        let mut args = Vec::new();
        self.unapp(e, &mut args);
        self.beta(f, &args)
    }

    /// The number of leading `∀` binders.
    pub fn pi_arity(&self, mut e: ExprId) -> usize {
        let mut n = 0;
        while let E::Pi(_, _, _, b) = self.view(e) {
            n += 1;
            e = b;
        }
        n
    }
}
