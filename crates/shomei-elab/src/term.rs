//! Term construction and the substitution operations on the store.
use crate::env::{Store, TCache};
use crate::expr::{E, Expr, KVal, KV, Node, BI, F_FVAR, F_LPARAM, F_MDATA, F_MVAR, T_APP, T_BVAR, T_FVAR, T_LAM, T_LET, T_MDATA, T_PI, T_PROJ, ProjIndex};
use crate::level::{Level, Levels};
use crate::name::Name;
use num_traits::ToPrimitive;
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;

pub type Args = SmallVec<[Expr; 16]>;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum BetaMode {
    Default,
    Zeta,
    PreserveMData,
}

impl Store {
    /// The first projection whose index exceeds the kernel's field-index type.
    pub(crate) fn wide_projection(&self, e: Expr) -> Option<Expr> {
        if !self.ex.has_wide_projection(e) {
            return None;
        }
        let mut pending = vec![e];
        let mut seen = FxHashSet::default();
        while let Some(e) = pending.pop() {
            if !self.ex.has_wide_projection(e) || !seen.insert(e) {
                continue;
            }
            match self.get(e) {
                E::Proj(_, ProjIndex::Big(_), _) => return Some(e),
                E::App(f, a) => pending.extend([a, f]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => pending.extend([b, t]),
                E::Let(_, t, v, b, _) => pending.extend([b, v, t]),
                E::Proj(_, _, e) | E::MData(_, e) => pending.push(e),
                _ => {}
            }
        }
        None
    }

    /// Whether `e` structurally contains the free variable `x`, without following metavariable assignments.
    pub fn contains_fvar(&mut self, e: Expr, x: u32) -> bool {
        if !self.ex.has_fvar(e) { return false; }
        let lower_bound = self.fvar_lower_bound(x);
        // Free variables cannot be persisted. A local node precedes every local node containing it.
        if e.0 < lower_bound { return false; }
        let target = self.ex.find_fvar(x);
        if target == Some(e) { return true; }
        let mut seen = self.pool.take();
        let mut todo = vec![e];
        let mut found = false;
        while let Some(e) = todo.pop() {
            if e.0 < lower_bound || !self.ex.has_fvar(e) { continue; }
            if target == Some(e) { found = true; break; }
            let node = self.ex.node(e);
            if node.tag == T_FVAR {
                if self.same_fvar(x, node.a) { found = true; break; }
                continue;
            }
            if seen.get(e, 0).is_some() { continue; }
            seen.put(e, 0, e);
            match self.get(e) {
                E::App(f, a) => todo.extend([a, f]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([b, t]),
                E::Let(_, t, v, b, _) => todo.extend([b, v, t]),
                E::Proj(_, _, a) | E::MData(_, a) => todo.push(a),
                _ => {}
            }
        }
        self.pool.give(seen);
        found
    }

    /// `e` copied into the persistent segment, with its levels, big numbers and strings: the result stays valid
    /// for the rest of the process, and interning a term equal to it gives it back. `None` when the segment is
    /// full. Terms with free variables, metavariables or universe metavariables are per-declaration and must not
    /// be persisted; loose bound variables are fine. A term made in the current declaration keeps its own id
    /// until the declaration ends, so `==` with the persisted copy holds only for terms interned after it: a
    /// cache that keeps results for later declarations persists them when its declaration ends, before `rewind`.
    ///
    /// What is cached on persisted terms is cached for an environment: a cache kept across declarations must be
    /// keyed by, or cleared on, every change to the environment it depends on.
    pub fn persist(&mut self, e: Expr) -> Option<Expr> {
        assert!(!self.ex.has_fvar(e) && !self.ex.has_any_mvar(e), "persisting a term of the declaration");
        if self.ex.is_lasting(e) {
            return Some(e);
        }
        // The store copies the term into its persistent tier, where terms
        // made by other declarations with the same structure already are.
        Some(self.ex.promote(e))
    }

    #[inline(always)]
    pub fn mk(&mut self, e: E) -> Expr {
        self.ex.intern(&self.lv, Node::of(e))
    }
    #[inline]
    pub fn proj(&mut self, structure: Name, index: u32, operand: Expr) -> Expr {
        self.mk(E::Proj(structure, ProjIndex::Small(index), operand))
    }
    #[inline(always)]
    pub fn get(&self, e: Expr) -> E {
        self.ex.get(e)
    }
    #[inline(always)]
    pub fn bvar(&mut self, i: u32) -> Expr {
        self.mk(E::BVar(i))
    }
    #[inline(always)]
    pub fn fvar(&mut self, i: u32) -> Expr {
        self.mk(E::FVar(i))
    }
    #[inline(always)]
    pub fn mvar(&mut self, i: u32) -> Expr {
        self.mk(E::MVar(i))
    }
    #[inline(always)]
    pub fn sort(&mut self, l: Level) -> Expr {
        self.mk(E::Sort(l))
    }
    pub fn prop(&mut self) -> Expr {
        self.sort(Level(0))
    }
    pub fn cnst(&mut self, n: Name, us: &[Level]) -> Expr {
        let us = self.lv.list(us);
        self.mk(E::Const(n, us))
    }
    pub fn cnst_l(&mut self, n: Name, us: Levels) -> Expr {
        self.mk(E::Const(n, us))
    }
    #[inline]
    pub fn app(&mut self, f: Expr, a: Expr) -> Expr {
        self.ex.intern(&self.lv, Node { tag: T_APP, a: f.0, b: a.0, c: 0, d: 0 })
    }
    pub fn apps(&mut self, mut f: Expr, args: &[Expr]) -> Expr {
        for &a in args {
            f = self.app(f, a);
        }
        f
    }
    pub fn lam(&mut self, x: Name, bi: BI, t: Expr, b: Expr) -> Expr {
        self.mk(E::Lam(x, bi, t, b))
    }
    pub fn pi(&mut self, x: Name, bi: BI, t: Expr, b: Expr) -> Expr {
        self.mk(E::Pi(x, bi, t, b))
    }
    pub fn nat_lit(&mut self, k: u64) -> Expr {
        self.mk(E::Nat(k))
    }
    /// The metadata map with these entries, in this order.
    pub fn kv(&mut self, entries: &[(Name, KVal)]) -> KV {
        self.ex.kv(entries)
    }
    /// The entries of a metadata map, in their order.
    pub fn kv_entries(&self, kv: KV) -> &[(Name, KVal)] {
        self.ex.kv_entries(kv)
    }
    /// The value of the first entry of `kv` with key `k`, as Lean's `KVMap.find`.
    pub fn kv_get(&self, kv: KV, k: Name) -> Option<&KVal> {
        self.kv_entries(kv).iter().find(|(x, _)| *x == k).map(|(_, v)| v)
    }
    /// The atomic key of a singleton true-valued annotation.
    pub fn annotation_key(&self, kv: KV) -> Option<&str> {
        match self.kv_entries(kv) {
            [(key, KVal::Bool(true))] if self.names.prefix(*key).is_anon() => self.names.last_str(*key),
            _ => None,
        }
    }
    pub fn is_exported_mdata(&self, kv: KV) -> bool {
        matches!(self.annotation_key(kv), Some("borrowed" | "noindex" | "sunfoldMatch" | "sunfoldMatchAlt" | "_inaccessible"))
    }
    /// Whether `kv` is the compiler's `borrowed` annotation (`@&`), as Lean's `isMarkedBorrowed` reads it.
    pub fn is_borrowed(&self, kv: KV) -> bool {
        self.annotation_key(kv) == Some("borrowed")
    }
    /// `e` with the compiler's `borrowed` annotation (Lean's `markBorrowed`).
    pub fn mark_borrowed(&mut self, e: Expr) -> Expr {
        let k = self.names.of("borrowed");
        let kv = self.kv(&[(k, KVal::Bool(true))]);
        self.mdata(kv, e)
    }
    /// `e` annotated with the metadata `kv`.
    pub fn mdata(&mut self, kv: KV, e: Expr) -> Expr {
        self.mk(E::MData(kv, e))
    }
    /// `e` with every metadata node replaced by the term it annotates, as lean4export writes terms.
    pub fn strip_mdata(&mut self, e: Expr) -> Expr {
        self.strip_mdata_if(e, &|_, _| true)
    }
    /// Remove matching metadata wrappers while preserving every other annotation.
    pub fn strip_mdata_if(&mut self, e: Expr, remove: &impl Fn(&Store, KV) -> bool) -> Expr {
        if self.ex.flags(e) & F_MDATA == 0 {
            return e;
        }
        self.replace(e, &mut |st, x, _| {
            if st.ex.flags(x) & F_MDATA == 0 {
                return Some(x);
            }
            match st.get(x) {
                E::MData(kv, y) if remove(st, kv) => Some(st.strip_mdata_if(y, remove)),
                _ => None,
            }
        })
    }
    /// Move a recursive application annotation across arguments subsequently supplied to the call.
    /// The recursion compiler can then inspect the entire call, including applications made by tactics.
    pub(crate) fn hoist_app_annotation(&mut self, e: Expr, marker: Name) -> Expr {
        fn visit(st: &mut Store, e: Expr, marker: Name, cache: &mut TCache) -> Expr {
            if st.ex.flags(e) & F_MDATA == 0 {
                return e;
            }
            if let Some(result) = cache.get(e, 0) {
                return result;
            }
            let node = st.get(e);
            let result = match node {
                E::App(f, a) => {
                    let f = visit(st, f, marker, cache);
                    let a = visit(st, a, marker, cache);
                    if let E::MData(kv, head) = st.get(f)
                        && st.kv_get(kv, marker).is_some()
                    {
                        let app = st.app(head, a);
                        let result = st.mdata(kv, app);
                        cache.put(e, 0, result);
                        return result;
                    }
                    E::App(f, a)
                }
                E::Lam(n, bi, t, b) => E::Lam(n, bi, visit(st, t, marker, cache), visit(st, b, marker, cache)),
                E::Pi(n, bi, t, b) => E::Pi(n, bi, visit(st, t, marker, cache), visit(st, b, marker, cache)),
                E::Let(n, t, v, b, nd) => E::Let(n, visit(st, t, marker, cache), visit(st, v, marker, cache),
                    visit(st, b, marker, cache), nd),
                E::Proj(n, i, a) => E::Proj(n, i, visit(st, a, marker, cache)),
                E::MData(kv, a) => E::MData(kv, visit(st, a, marker, cache)),
                _ => node,
            };
            let result = if result == node { e } else { st.mk(result) };
            cache.put(e, 0, result);
            result
        }
        let mut cache = self.pool.take();
        let result = visit(self, e, marker, &mut cache);
        self.pool.give(cache);
        result
    }

    /// Compare expression leaves by their Lean values, independently of storage promotion.
    pub(crate) fn same_leaf(&self, a: E, b: E) -> bool {
        match (a, b) {
            (E::BVar(a), E::BVar(b)) | (E::MVar(a), E::MVar(b)) => a == b,
            (E::FVar(a), E::FVar(b)) => self.same_fvar(a, b),
            (E::Sort(a), E::Sort(b)) => self.lv.same_level(a, b),
            (E::Const(a, us), E::Const(b, vs)) => a == b && self.lv.same_levels(us, vs),
            (E::Nat(a), E::Nat(b)) => a == b,
            (E::BigNat(a), E::BigNat(b)) => a == b || self.ex.bignat(a) == self.ex.bignat(b),
            (E::Nat(a), E::BigNat(b)) | (E::BigNat(b), E::Nat(a)) => self.ex.bignat(b).to_u64() == Some(a),
            (E::Str(a), E::Str(b)) => a == b,
            _ => false,
        }
    }

    /// Lean's `Expr.eqv`: compare the tree up to binder names and binder annotations.
    pub(crate) fn expr_eqv(&self, a: Expr, b: Expr) -> bool {
        self.expr_equal(a, b, false)
    }

    /// Compare the Lean expressions, including binder names and annotations when requested. Each pair of nodes it visits
    /// is a unit.
    pub(crate) fn expr_equal(&self, a: Expr, b: Expr, binders: bool) -> bool {
        if a == b {
            return true;
        }
        let mut todo = SmallVec::<[(Expr, Expr); 8]>::new();
        let mut seen = FxHashSet::default();
        todo.push((a, b));
        while let Some((a, b)) = todo.pop() {
            if a == b {
                continue;
            }
            crate::units::unit(crate::units::Path::Eqv);
            if !seen.insert((a, b)) {
                continue;
            }
            match (self.get(a), self.get(b)) {
                (E::App(f, x), E::App(g, y)) => todo.extend([(x, y), (f, g)]),
                (E::Lam(n, bi, t, x), E::Lam(m, bj, u, y))
                | (E::Pi(n, bi, t, x), E::Pi(m, bj, u, y)) if !binders || n == m && bi == bj => {
                    todo.extend([(x, y), (t, u)]);
                }
                (E::Let(n, t, v, x, nd), E::Let(m, u, w, y, ne)) if nd == ne && (!binders || n == m) => {
                    todo.extend([(x, y), (v, w), (t, u)]);
                }
                (E::MData(k, x), E::MData(l, y)) if self.mdata_eqv(k, l) => todo.push((x, y)),
                (E::Proj(n, i, x), E::Proj(m, j, y)) if n == m && self.ex.proj_index_eq(i, j) => todo.push((x, y)),
                (x, y) if self.same_leaf(x, y) => {}
                _ => return false,
            }
        }
        true
    }

    /// Stock's `mdata_data(a) == mdata_data(b)` (`expr_eq_fn`): the entries pairwise in order, syntax values by
    /// `Syntax.structEq`.
    pub(crate) fn mdata_eqv(&self, a: KV, b: KV) -> bool {
        let (x, y) = (self.kv_entries(a), self.kv_entries(b));
        a == b || x.len() == y.len() && x.iter().zip(y).all(|((k, v), (l, w))| k == l && v == w)
    }

    pub fn is_app(&self, e: Expr) -> bool {
        matches!(self.get(e), E::App(..))
    }
    /// The head of `e` and its number of arguments: a node read for terms made after the environment.
    pub fn app_head(&self, e: Expr) -> (Expr, u32) {
        self.ex.app_head(e)
    }
    pub fn app_fn(&self, e: Expr) -> Expr {
        self.ex.app_head(e).0
    }
    pub fn app_nargs(&self, e: Expr) -> usize {
        self.ex.app_head(e).1 as usize
    }
    /// Head and arguments of an application.
    pub fn app_args(&self, mut e: Expr) -> (Expr, Args) {
        let Some((fun, arg)) = self.ex.app_children(e) else {
            return (e, Args::new());
        };
        // Walk towards the head and fill the inline arguments from the end.
        let mut inline = [Expr(0); 16];
        inline[15] = arg;
        e = fun;
        let mut begin = 15;
        loop {
            let Some((fun, arg)) = self.ex.app_children(e) else {
                return (e, Args::from_slice(&inline[begin..]));
            };
            if begin == 0 { break; }
            begin -= 1;
            inline[begin] = arg;
            e = fun;
        }
        let (head, rem) = self.ex.app_head(e);
        let rem = rem as usize;
        let mut out = Args::from_elem(Expr(0), rem + 16);
        out[rem..].copy_from_slice(&inline);
        let mut idx = rem;
        while idx > 0 {
            let Some((fun, arg)) = self.ex.app_children(e) else { unreachable!("app_head arity") };
            idx -= 1;
            out[idx] = arg;
            e = fun;
        }
        (head, out)
    }
    pub fn const_name(&self, e: Expr) -> Option<Name> {
        match self.get(e) {
            E::Const(n, _) => Some(n),
            _ => None,
        }
    }
    /// The constant at the head of an application.
    pub fn head_const(&self, e: Expr) -> Option<Name> {
        self.const_name(self.app_fn(e))
    }
    pub fn is_const_of(&self, e: Expr, n: Name) -> bool {
        self.const_name(e) == Some(n)
    }
    pub fn is_app_of(&self, e: Expr, n: Name, nargs: usize) -> bool {
        self.head_const(e) == Some(n) && self.app_nargs(e) == nargs
    }
    pub fn app_arg(&self, e: Expr, i: usize) -> Expr {
        self.app_arg_rev(e, self.app_nargs(e) - 1 - i)
    }
    /// Argument counted from the outermost application, with zero selecting its argument.
    pub fn app_arg_rev(&self, mut e: Expr, i: usize) -> Expr {
        for _ in 0..i {
            let E::App(f, _) = self.get(e) else { unreachable!("argument outside application") };
            e = f;
        }
        let E::App(_, a) = self.get(e) else { unreachable!("argument outside application") };
        a
    }

    /// Replace loose bound variables: `#i` (at binder depth 0) becomes
    /// `subst[subst.len() - 1 - i]` (Lean's `instantiateRev`).
    pub fn instantiate_rev(&mut self, e: Expr, subst: &[Expr]) -> Expr {
        let Some(&last) = subst.last() else { return e };
        let range = self.ex.lbr(e);
        if range == 0 { return e; }
        // When only #0 occurs, all longer substitutions share this one-variable result.
        if subst.len() == 1 || range == 1 {
            return self.instantiate1_open(e, last);
        }
        self.inst_root(e, subst)
    }
    /// Replace `#0` by `v`.
    pub fn instantiate1(&mut self, e: Expr, v: Expr) -> Expr {
        if self.ex.lbr(e) == 0 {
            return e;
        }
        self.instantiate1_open(e, v)
    }
    fn instantiate1_open(&mut self, e: Expr, v: Expr) -> Expr {
        if let Some(r) = self.ex.inst1_get(e, v) {
            return r;
        }
        let r = self.inst_root(e, &[v]);
        self.ex.inst1_put(e, v, r);
        r
    }
    /// The root is known to contain a loose variable and occurs only once in its traversal.
    fn inst_root(&mut self, e: Expr, subst: &[Expr]) -> Expr {
        let node = self.ex.node(e);
        if node.tag == T_BVAR {
            let index = node.a as usize;
            return if index < subst.len() { subst[subst.len() - 1 - index] }
                else { self.bvar(node.a - subst.len() as u32) };
        }
        let mut cache = self.pool.take();
        let result = self.inst_children(e, node, 0, subst, &mut cache);
        self.pool.give(cache);
        result
    }

    #[inline(always)]
    fn inst_go(&mut self, e: Expr, off: u32, subst: &[Expr], cache: &mut TCache) -> Expr {
        if self.ex.lbr(e) <= off {
            return e;
        }
        self.inst_open(e, off, subst, cache)
    }

    #[inline(never)]
    fn inst_open(&mut self, e: Expr, off: u32, subst: &[Expr], cache: &mut TCache) -> Expr {
        let node = self.ex.node(e);
        // Substitute variable leaves without a traversal-cache lookup.
        if node.tag == T_BVAR {
            let n = subst.len() as u32;
            let j = node.a - off;
            return if j < n {
                self.lift_loose(subst[(n - 1 - j) as usize], 0, off)
            } else {
                self.bvar(node.a - n)
            };
        }
        if let Some(r) = cache.get(e, off) {
            return r;
        }
        let r = self.inst_children(e, node, off, subst, cache);
        cache.put(e, off, r);
        r
    }

    #[inline(always)]
    fn inst_children(&mut self, e: Expr, mut node: Node, off: u32, subst: &[Expr], cache: &mut TCache) -> Expr {
        match node.tag & 0xff {
            T_APP => {
                let f = self.inst_go(Expr(node.a), off, subst, cache);
                let a = self.inst_go(Expr(node.b), off, subst, cache);
                return self.ex.intern(&self.lv, Node { tag: T_APP, a: f.0, b: a.0, c: 0, d: 0 });
            }
            T_LAM | T_PI => {
                node.b = self.inst_go(Expr(node.b), off, subst, cache).0;
                node.c = self.inst_go(Expr(node.c), off + 1, subst, cache).0;
            }
            T_LET => {
                node.b = self.inst_go(Expr(node.b), off, subst, cache).0;
                node.c = self.inst_go(Expr(node.c), off, subst, cache).0;
                node.d = self.inst_go(Expr(node.d), off + 1, subst, cache).0;
            }
            T_PROJ => node.c = self.inst_go(Expr(node.c), off, subst, cache).0,
            T_MDATA => node.b = self.inst_go(Expr(node.b), off, subst, cache).0,
            _ => return e,
        }
        self.ex.intern(&self.lv, node)
    }
    /// Add `k` to loose bound variables at index `>= s`.
    pub fn lift_loose(&mut self, e: Expr, s: u32, k: u32) -> Expr {
        if k == 0 || self.ex.lbr(e) <= s {
            return e;
        }
        let mut cache = self.pool.take();
        let r = self.lift_go(e, s, k, &mut cache);
        self.pool.give(cache);
        r
    }
    fn lift_go(&mut self, e: Expr, s: u32, k: u32, cache: &mut TCache) -> Expr {
        if self.ex.lbr(e) <= s {
            return e;
        }
        if let Some(r) = cache.get(e, s) {
            return r;
        }
        let r = match self.get(e) {
            E::BVar(i) => self.bvar(i + k),
            E::App(f, a) => {
                let f2 = self.lift_go(f, s, k, cache);
                let a2 = self.lift_go(a, s, k, cache);
                self.app(f2, a2)
            }
            E::Lam(x, bi, t, b) => {
                let t2 = self.lift_go(t, s, k, cache);
                let b2 = self.lift_go(b, s + 1, k, cache);
                self.lam(x, bi, t2, b2)
            }
            E::Pi(x, bi, t, b) => {
                let t2 = self.lift_go(t, s, k, cache);
                let b2 = self.lift_go(b, s + 1, k, cache);
                self.pi(x, bi, t2, b2)
            }
            E::Let(x, t, v, b, nd) => {
                let t2 = self.lift_go(t, s, k, cache);
                let v2 = self.lift_go(v, s, k, cache);
                let b2 = self.lift_go(b, s + 1, k, cache);
                self.mk(E::Let(x, t2, v2, b2, nd))
            }
            E::Proj(n, i, x) => {
                let x2 = self.lift_go(x, s, k, cache);
                self.mk(E::Proj(n, i, x2))
            }
            E::MData(kv, x) => {
                let x2 = self.lift_go(x, s, k, cache);
                self.mk(E::MData(kv, x2))
            }
            _ => e,
        };
        cache.put(e, s, r);
        r
    }
    /// Subtract `k` from loose bound variables at index `>= s` (which must be `>= s + k`).
    pub fn lower_loose(&mut self, e: Expr, s: u32, k: u32) -> Expr {
        if k == 0 || self.ex.lbr(e) <= s {
            return e;
        }
        let mut cache = self.pool.take();
        let r = self.lower_go(e, s, k, &mut cache);
        self.pool.give(cache);
        r
    }
    fn lower_go(&mut self, e: Expr, s: u32, k: u32, cache: &mut TCache) -> Expr {
        if self.ex.lbr(e) <= s {
            return e;
        }
        if let Some(r) = cache.get(e, s) {
            return r;
        }
        let r = match self.get(e) {
            E::BVar(i) => self.bvar(i - k),
            E::App(f, a) => {
                let f2 = self.lower_go(f, s, k, cache);
                let a2 = self.lower_go(a, s, k, cache);
                self.app(f2, a2)
            }
            E::Lam(x, bi, t, b) => {
                let t2 = self.lower_go(t, s, k, cache);
                let b2 = self.lower_go(b, s + 1, k, cache);
                self.lam(x, bi, t2, b2)
            }
            E::Pi(x, bi, t, b) => {
                let t2 = self.lower_go(t, s, k, cache);
                let b2 = self.lower_go(b, s + 1, k, cache);
                self.pi(x, bi, t2, b2)
            }
            E::Let(x, t, v, b, nd) => {
                let t2 = self.lower_go(t, s, k, cache);
                let v2 = self.lower_go(v, s, k, cache);
                let b2 = self.lower_go(b, s + 1, k, cache);
                self.mk(E::Let(x, t2, v2, b2, nd))
            }
            E::Proj(n, i, x) => {
                let x2 = self.lower_go(x, s, k, cache);
                self.mk(E::Proj(n, i, x2))
            }
            E::MData(kv, x) => {
                let x2 = self.lower_go(x, s, k, cache);
                self.mk(E::MData(kv, x2))
            }
            _ => e,
        };
        cache.put(e, s, r);
        r
    }
    /// Whether `e` has a loose bound variable with index below `d`. The variables `e`'s own binders bind are not loose.
    pub fn has_loose_bvar_below(&self, e: Expr, d: u32) -> bool {
        self.has_loose_bvar_in(e, 0, d)
    }
    /// Whether `e`, under `lo` binders of its own, has a bound variable with index in `lo..hi`.
    /// Uses cached exact `looseBVarRange` for O(1) pruning/hits and memoizes `(Expr, lo)` over shared DAGs
    /// (matching stock Lean's `for_each` traversal).
    fn has_loose_bvar_in(&self, e: Expr, lo: u32, hi: u32) -> bool {
        if hi <= lo {
            return false;
        }
        let span = hi - lo;
        let lbr = self.ex.lbr(e);
        if lbr < crate::expr::LBR_SATURATED {
            if lbr <= lo {
                return false;
            }
            if lbr <= hi {
                return true;
            }
        }
        let mut stack: SmallVec<[(Expr, u32); 32]> = smallvec::smallvec![(e, lo)];
        let mut visited: Option<rustc_hash::FxHashSet<(Expr, u32)>> = None;
        let mut steps: u32 = 0;
        while let Some((x, cur_lo)) = stack.pop() {
            let cur_hi = cur_lo.saturating_add(span);
            let xlbr = self.ex.lbr(x);
            if xlbr < crate::expr::LBR_SATURATED {
                if xlbr <= cur_lo {
                    continue;
                }
                if xlbr <= cur_hi {
                    return true;
                }
            }
            if let Some(seen) = visited.as_mut() {
                if !seen.insert((x, cur_lo)) {
                    continue;
                }
            } else {
                steps += 1;
                if steps >= 32 {
                    let mut seen = rustc_hash::FxHashSet::default();
                    seen.insert((x, cur_lo));
                    visited = Some(seen);
                }
            }
            match self.get(x) {
                E::BVar(j) => {
                    if cur_lo <= j && j < cur_hi {
                        return true;
                    }
                }
                E::App(f, a) => {
                    stack.push((a, cur_lo));
                    stack.push((f, cur_lo));
                }
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                    if let Some(next_lo) = cur_lo.checked_add(1) {
                        stack.push((b, next_lo));
                    }
                    stack.push((t, cur_lo));
                }
                E::Let(_, t, v, b, _) => {
                    if let Some(next_lo) = cur_lo.checked_add(1) {
                        stack.push((b, next_lo));
                    }
                    stack.push((v, cur_lo));
                    stack.push((t, cur_lo));
                }
                E::Proj(_, _, y) | E::MData(_, y) => {
                    stack.push((y, cur_lo));
                }
                _ => {}
            }
        }
        false
    }
    /// Whether `e` has loose bound variable `i`.
    /// Uses cached exact `looseBVarRange` for O(1) pruning/hits and memoizes `(Expr, i)` over shared DAGs
    /// (matching stock Lean's `has_loose_bvar` via `for_each`).
    pub fn has_loose_bvar(&self, e: Expr, i: u32) -> bool {
        let lbr = self.ex.lbr(e);
        if lbr < crate::expr::LBR_SATURATED {
            if lbr <= i {
                return false;
            }
            if lbr == i.saturating_add(1) {
                return true;
            }
        }
        let mut stack: SmallVec<[(Expr, u32); 32]> = smallvec::smallvec![(e, i)];
        let mut visited: Option<rustc_hash::FxHashSet<(Expr, u32)>> = None;
        let mut steps: u32 = 0;
        while let Some((x, k)) = stack.pop() {
            let xlbr = self.ex.lbr(x);
            if xlbr < crate::expr::LBR_SATURATED {
                if xlbr <= k {
                    continue;
                }
                if xlbr == k.saturating_add(1) {
                    return true;
                }
            }
            if let Some(seen) = visited.as_mut() {
                if !seen.insert((x, k)) {
                    continue;
                }
            } else {
                steps += 1;
                if steps >= 32 {
                    let mut seen = rustc_hash::FxHashSet::default();
                    seen.insert((x, k));
                    visited = Some(seen);
                }
            }
            match self.get(x) {
                E::BVar(j) => {
                    if j == k {
                        return true;
                    }
                }
                E::App(f, a) => {
                    stack.push((a, k));
                    stack.push((f, k));
                }
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                    if let Some(k1) = k.checked_add(1) {
                        stack.push((b, k1));
                    }
                    stack.push((t, k));
                }
                E::Let(_, t, v, b, _) => {
                    if let Some(k1) = k.checked_add(1) {
                        stack.push((b, k1));
                    }
                    stack.push((v, k));
                    stack.push((t, k));
                }
                E::Proj(_, _, y) | E::MData(_, y) => {
                    stack.push((y, k));
                }
                _ => {}
            }
        }
        false
    }
    /// Abstract the free variables `xs`: `xs[j]` becomes `#(n - 1 - j)`
    /// at binder depth 0.
    pub fn abstract_fvars(&mut self, e: Expr, xs: &[u32]) -> Expr {
        self.abstract_fvars_at(e, 0, xs)
    }
    /// Abstract the free variables `xs` under `off` enclosing binders: `xs[j]` becomes `#(off + n - 1 - j)`.
    pub fn abstract_fvars_at(&mut self, e: Expr, off: u32, xs: &[u32]) -> Expr {
        if xs.is_empty() || !self.ex.has_fvar(e) {
            return e;
        }
        let lower_bound = xs.iter().map(|&x| self.fvar_lower_bound(x)).min().unwrap_or(u32::MAX);
        if e.0 < lower_bound {
            return e;
        }
        let mut cache = self.pool.take();
        let r = self.abs_go(e, off, xs, lower_bound, &mut cache);
        self.pool.give(cache);
        r
    }
    #[inline(always)]
    fn abs_go(&mut self, e: Expr, off: u32, xs: &[u32], lower_bound: u32, cache: &mut TCache) -> Expr {
        if e.0 < lower_bound || !self.ex.has_fvar(e) {
            return e;
        }
        self.abs_open(e, off, xs, lower_bound, cache)
    }

    #[inline(never)]
    fn abs_open(&mut self, e: Expr, off: u32, xs: &[u32], lower_bound: u32, cache: &mut TCache) -> Expr {
        let mut node = self.ex.node(e);
        if node.tag == T_FVAR {
            return match self.fvar_pos(xs, node.a) {
                Some(j) => self.bvar(off + (xs.len() - 1 - j) as u32),
                None => e,
            };
        }
        if let Some(r) = cache.get(e, off) {
            return r;
        }
        let r = match node.tag & 0xff {
            T_APP => {
                let f2 = self.abs_go(Expr(node.a), off, xs, lower_bound, cache).0;
                let a2 = self.abs_go(Expr(node.b), off, xs, lower_bound, cache).0;
                if f2 == node.a && a2 == node.b { e } else { self.ex.intern(&self.lv, Node { tag: T_APP, a: f2, b: a2, c: 0, d: 0 }) }
            }
            T_LAM | T_PI => {
                let t2 = self.abs_go(Expr(node.b), off, xs, lower_bound, cache).0;
                let b2 = self.abs_go(Expr(node.c), off + 1, xs, lower_bound, cache).0;
                if t2 == node.b && b2 == node.c { e } else { node.b = t2; node.c = b2; self.ex.intern(&self.lv, node) }
            }
            T_LET => {
                let t2 = self.abs_go(Expr(node.b), off, xs, lower_bound, cache).0;
                let v2 = self.abs_go(Expr(node.c), off, xs, lower_bound, cache).0;
                let b2 = self.abs_go(Expr(node.d), off + 1, xs, lower_bound, cache).0;
                if t2 == node.b && v2 == node.c && b2 == node.d { e } else { node.b = t2; node.c = v2; node.d = b2; self.ex.intern(&self.lv, node) }
            }
            T_PROJ => {
                let x2 = self.abs_go(Expr(node.c), off, xs, lower_bound, cache).0;
                if x2 == node.c { e } else { node.c = x2; self.ex.intern(&self.lv, node) }
            }
            T_MDATA => {
                let x2 = self.abs_go(Expr(node.b), off, xs, lower_bound, cache).0;
                if x2 == node.b { e } else { node.b = x2; self.ex.intern(&self.lv, node) }
            }
            _ => e,
        };
        cache.put(e, off, r);
        r
    }
    /// Replace every subterm for which `f` returns `Some`, top-down, with
    /// the binder depth passed to `f`; results are cached per `(term, depth)`.
    pub fn replace(&mut self, e: Expr, f: &mut dyn FnMut(&mut Store, Expr, u32) -> Option<Expr>) -> Expr {
        let mut cache = FxHashMap::default();
        self.replace_go(e, 0, f, &mut cache)
    }

    /// Read free variables using the declarations for their Lean IDs in another local context.
    pub(crate) fn remap_fvars(&mut self, e: Expr, locals: &FxHashMap<u32, u32>) -> Expr {
        if locals.is_empty() || !self.has_fvar(e) {
            return e;
        }
        let lower_bound = locals.keys().map(|&r| self.fvar_lower_bound(r)).min().unwrap_or(u32::MAX);
        if e.0 < lower_bound {
            return e;
        }
        let mut cache = self.pool.take();
        let result = self.remap_fvars_in(e, locals, 0, lower_bound, &mut cache);
        self.pool.give(cache);
        result
    }

    #[inline(always)]
    pub(crate) fn remap_fvars_in(&mut self, e: Expr, locals: &FxHashMap<u32, u32>, context: u32, lower_bound: u32, cache: &mut TCache) -> Expr {
        self.remap_fvars_with(e, &|r| locals.get(&r).copied(), context, lower_bound, cache)
    }

    #[inline(always)]
    pub(crate) fn remap_fvars_with<F: Fn(u32) -> Option<u32>>(&mut self, e: Expr, lookup: &F, context: u32, lower_bound: u32, cache: &mut TCache) -> Expr {
        if e.0 < lower_bound || !self.ex.has_fvar(e) {
            return e;
        }
        self.remap_fvars_open(e, lookup, context, lower_bound, cache)
    }

    fn remap_fvars_open<F: Fn(u32) -> Option<u32>>(&mut self, e: Expr, lookup: &F, context: u32, lower_bound: u32, cache: &mut TCache) -> Expr {
        let node = self.ex.node(e);
        if node.tag == T_FVAR {
            let mapped = lookup(self.fvar_root(node.a)).unwrap_or(node.a);
            return if mapped == node.a {
                e
            } else {
                let mut updated = node;
                updated.a = mapped;
                self.ex.intern(&self.lv, updated)
            };
        }
        if let Some(result) = cache.get(e, context) {
            return result;
        }
        let mut updated = node;
        let mut visit = |child| self.remap_fvars_with(Expr(child), lookup, context, lower_bound, cache).0;
        match node.tag & 0xff {
            T_APP => {
                updated.a = visit(node.a);
                updated.b = visit(node.b);
            }
            T_LAM | T_PI => {
                updated.b = visit(node.b);
                updated.c = visit(node.c);
            }
            T_LET => {
                updated.b = visit(node.b);
                updated.c = visit(node.c);
                updated.d = visit(node.d);
            }
            T_PROJ => updated.c = visit(node.c),
            T_MDATA => updated.b = visit(node.b),
            _ => unreachable!("a term containing a free variable"),
        }
        let result = if updated == node {
            e
        } else {
            if node.tag == T_APP {
                self.ex.intern(&self.lv, updated)
            } else {
                self.ex.intern(&self.lv, updated)
            }
        };
        cache.put(e, context, result);
        result
    }

    fn replace_go(
        &mut self,
        e: Expr,
        off: u32,
        f: &mut dyn FnMut(&mut Store, Expr, u32) -> Option<Expr>,
        cache: &mut FxHashMap<(Expr, u32), Expr>,
    ) -> Expr {
        if let Some(&r) = cache.get(&(e, off)) {
            return r;
        }
        let r = if let Some(r) = f(self, e, off) {
            r
        } else {
            match self.get(e) {
                E::App(g, a) => {
                    let g2 = self.replace_go(g, off, f, cache);
                    let a2 = self.replace_go(a, off, f, cache);
                    self.app(g2, a2)
                }
                E::Lam(x, bi, t, b) => {
                    let t2 = self.replace_go(t, off, f, cache);
                    let b2 = self.replace_go(b, off + 1, f, cache);
                    self.lam(x, bi, t2, b2)
                }
                E::Pi(x, bi, t, b) => {
                    let t2 = self.replace_go(t, off, f, cache);
                    let b2 = self.replace_go(b, off + 1, f, cache);
                    self.pi(x, bi, t2, b2)
                }
                E::Let(x, t, v, b, nd) => {
                    let t2 = self.replace_go(t, off, f, cache);
                    let v2 = self.replace_go(v, off, f, cache);
                    let b2 = self.replace_go(b, off + 1, f, cache);
                    self.mk(E::Let(x, t2, v2, b2, nd))
                }
                E::Proj(n, i, x) => {
                    let x2 = self.replace_go(x, off, f, cache);
                    self.mk(E::Proj(n, i, x2))
                }
                E::MData(kv, x) => {
                    let x2 = self.replace_go(x, off, f, cache);
                    self.mk(E::MData(kv, x2))
                }
                _ => e,
            }
        };
        cache.insert((e, off), r);
        r
    }
    /// Substitute universe parameters.
    pub fn instantiate_lparams(&mut self, e: Expr, ps: &[Name], us: &[Level]) -> Expr {
        if ps.is_empty() || !self.ex.has_lparam(e) {
            return e;
        }
        let mut cache = self.pool.take();
        let r = self.ilp_go(e, ps, us, &mut cache);
        self.pool.give(cache);
        r
    }
    #[inline(always)]
    fn ilp_go(&mut self, e: Expr, ps: &[Name], us: &[Level], cache: &mut TCache) -> Expr {
        if self.ex.flags(e) & F_LPARAM == 0 {
            return e;
        }
        self.ilp_open(e, ps, us, cache)
    }

    #[inline(never)]
    fn ilp_open(&mut self, e: Expr, ps: &[Name], us: &[Level], cache: &mut TCache) -> Expr {
        let mut node = self.ex.node(e);
        if node.tag & 0xff == 3 {
            let l = Level(node.a);
            let l2 = self.lv.instantiate(l, ps, us);
            return if l2 == l { e } else { node.a = l2.0; self.ex.intern(&self.lv, node) };
        }
        if let Some(r) = cache.get(e, 0) {
            return r;
        }
        let r = match node.tag & 0xff {
            4 => {
                let ls = Levels(node.b);
                let ls2 = match cache.lists.iter().find(|(a, _)| *a == ls.0) {
                    Some(&(_, b)) => Levels(b),
                    None => {
                        let slice = self.lv.list_get(ls);
                        let ls2 = if slice.len() == 1 {
                            let l0 = slice[0];
                            let l1 = self.lv.instantiate(l0, ps, us);
                            if l1 == l0 { ls } else { self.lv.list(&[l1]) }
                        } else {
                            let mut v: SmallVec<[Level; 4]> = SmallVec::from_slice(slice);
                            let mut changed = false;
                            for l in v.iter_mut() {
                                let nl = self.lv.instantiate(*l, ps, us);
                                if nl != *l { *l = nl; changed = true; }
                            }
                            if !changed { ls } else { self.lv.list(&v) }
                        };
                        cache.lists.push((ls.0, ls2.0));
                        ls2
                    }
                };
                if ls2 == ls { e } else { node.b = ls2.0; self.ex.intern(&self.lv, node) }
            }
            T_APP => {
                let f2 = self.ilp_go(Expr(node.a), ps, us, cache).0;
                let a2 = self.ilp_go(Expr(node.b), ps, us, cache).0;
                if f2 == node.a && a2 == node.b { e } else { node.a = f2; node.b = a2; node.c = 0; node.d = 0; self.ex.intern(&self.lv, node) }
            }
            T_LAM | T_PI => {
                let t2 = self.ilp_go(Expr(node.b), ps, us, cache).0;
                let b2 = self.ilp_go(Expr(node.c), ps, us, cache).0;
                if t2 == node.b && b2 == node.c { e } else { node.b = t2; node.c = b2; self.ex.intern(&self.lv, node) }
            }
            T_LET => {
                let t2 = self.ilp_go(Expr(node.b), ps, us, cache).0;
                let v2 = self.ilp_go(Expr(node.c), ps, us, cache).0;
                let b2 = self.ilp_go(Expr(node.d), ps, us, cache).0;
                if t2 == node.b && v2 == node.c && b2 == node.d { e } else { node.b = t2; node.c = v2; node.d = b2; self.ex.intern(&self.lv, node) }
            }
            T_PROJ => {
                let x2 = self.ilp_go(Expr(node.c), ps, us, cache).0;
                if x2 == node.c { e } else { node.c = x2; self.ex.intern(&self.lv, node) }
            }
            T_MDATA => {
                let x2 = self.ilp_go(Expr(node.b), ps, us, cache).0;
                if x2 == node.b { e } else { node.b = x2; self.ex.intern(&self.lv, node) }
            }
            _ => e,
        };
        cache.put(e, 0, r);
        r
    }
    /// `instantiate_rev` and `instantiate_lparams` in one traversal.
    pub fn instantiate_rev_lparams(&mut self, e: Expr, subst: &[Expr], ps: &[Name], us: &[Level]) -> Expr {
        if ps.is_empty() {
            return self.instantiate_rev(e, subst);
        }
        let mut cache = self.pool.take();
        let r = self.irl_go(e, 0, subst, ps, us, &mut cache);
        self.pool.give(cache);
        r
    }
    /// `instantiate_rev_lparams`, with `lists` the level lists already instantiated by `ps := us`, kept by the
    /// caller across calls with the same `ps` and `us`.
    pub fn instantiate_rev_lparams_with(&mut self, e: Expr, subst: &[Expr], ps: &[Name], us: &[Level], lists: &mut Vec<(u32, u32)>) -> Expr {
        if ps.is_empty() || !self.ex.has_lparam(e) {
            return self.instantiate_rev(e, subst);
        }
        let mut cache = self.pool.take();
        std::mem::swap(&mut cache.lists, lists);
        let r = self.irl_go(e, 0, subst, ps, us, &mut cache);
        std::mem::swap(&mut cache.lists, lists);
        self.pool.give(cache);
        r
    }
    #[inline(always)]
    fn irl_go(&mut self, e: Expr, off: u32, subst: &[Expr], ps: &[Name], us: &[Level], cache: &mut TCache) -> Expr {
        if self.ex.lbr(e) <= off || subst.is_empty() {
            return self.ilp_go(e, ps, us, cache);
        }
        self.irl_open(e, off, subst, ps, us, cache)
    }

    #[inline(never)]
    fn irl_open(&mut self, e: Expr, off: u32, subst: &[Expr], ps: &[Name], us: &[Level], cache: &mut TCache) -> Expr {
        let mut node = self.ex.node(e);
        if node.tag & 0xff == T_BVAR {
            let n = subst.len() as u32;
            let j = node.a - off;
            return if j < n {
                let v = subst[(n - 1 - j) as usize];
                self.lift_loose(v, 0, off)
            } else {
                self.bvar(node.a - n)
            };
        }
        if let Some(r) = cache.get(e, off | 1 << 31) {
            return r;
        }
        let r = match node.tag & 0xff {
            T_APP => {
                let f2 = self.irl_go(Expr(node.a), off, subst, ps, us, cache).0;
                let a2 = self.irl_go(Expr(node.b), off, subst, ps, us, cache).0;
                if f2 == node.a && a2 == node.b { e } else { self.ex.intern(&self.lv, Node { tag: T_APP, a: f2, b: a2, c: 0, d: 0 }) }
            }
            T_LAM | T_PI => {
                let t2 = self.irl_go(Expr(node.b), off, subst, ps, us, cache).0;
                let b2 = self.irl_go(Expr(node.c), off + 1, subst, ps, us, cache).0;
                if t2 == node.b && b2 == node.c { e } else { node.b = t2; node.c = b2; self.ex.intern(&self.lv, node) }
            }
            T_LET => {
                let t2 = self.irl_go(Expr(node.b), off, subst, ps, us, cache).0;
                let v2 = self.irl_go(Expr(node.c), off, subst, ps, us, cache).0;
                let b2 = self.irl_go(Expr(node.d), off + 1, subst, ps, us, cache).0;
                if t2 == node.b && v2 == node.c && b2 == node.d { e } else { node.b = t2; node.c = v2; node.d = b2; self.ex.intern(&self.lv, node) }
            }
            T_PROJ => {
                let x2 = self.irl_go(Expr(node.c), off, subst, ps, us, cache).0;
                if x2 == node.c { e } else { node.c = x2; self.ex.intern(&self.lv, node) }
            }
            T_MDATA => {
                let x2 = self.irl_go(Expr(node.b), off, subst, ps, us, cache).0;
                if x2 == node.b { e } else { node.b = x2; self.ex.intern(&self.lv, node) }
            }
            _ => e,
        };
        cache.put(e, off | 1 << 31, r);
        r
    }
    /// Lean's `Expr.betaRev` reads the original function spine until the arguments run out.
    /// A lambda exposed by substituting an argument stays in the resulting application.
    #[inline]
    fn beta_prefix(&mut self, mut body: Expr, arity: usize, mode: BetaMode) -> (Expr, usize) {
        let mut used = 0;
        while used < arity {
            let n = self.ex.node(body);
            match n.tag & 0xff {
                T_LAM => {
                    body = Expr(n.c);
                    used += 1;
                }
                T_MDATA if mode != BetaMode::PreserveMData => body = Expr(n.b),
                T_LET if mode == BetaMode::Zeta => body = self.instantiate1(Expr(n.d), Expr(n.c)),
                _ => break,
            }
        }
        (body, used)
    }

    /// Instantiate the definition's universes and its consumed binder prefix together.
    pub fn beta_lparams(&mut self, f: Expr, args: &[Expr], ps: &[Name], us: &[Level]) -> Expr {
        let (body, used) = self.beta_prefix(f, args.len(), BetaMode::Default);
        let body = self.instantiate_rev_lparams(body, &args[..used], ps, us);
        self.apps(body, &args[used..])
    }

    pub(crate) fn beta_with(&mut self, f: Expr, args: &[Expr], mode: BetaMode) -> Expr {
        let (body, used) = self.beta_prefix(f, args.len(), mode);
        let body = self.instantiate_rev(body, &args[..used]);
        self.apps(body, &args[used..])
    }

    pub fn beta(&mut self, f: Expr, args: &[Expr]) -> Expr {
        self.beta_with(f, args, BetaMode::Default)
    }
    pub fn beta_zeta(&mut self, f: Expr, args: &[Expr]) -> Expr {
        self.beta_with(f, args, BetaMode::Zeta)
    }

    /// `isHeadBetaTargetFn false`: metadata can surround the lambda.
    pub fn is_beta_fn(&self, mut f: Expr) -> bool {
        loop {
            let n = self.ex.node(f);
            match n.tag & 0xff {
                T_LAM => return true,
                T_MDATA => f = Expr(n.b),
                _ => return false,
            }
        }
    }
    pub fn is_head_beta_target(&self, e: Expr) -> bool {
        let (f, nargs) = self.app_head(e);
        nargs != 0 && self.is_beta_fn(f)
    }
    pub fn head_beta(&mut self, e: Expr) -> Expr {
        if !self.is_head_beta_target(e) { return e; }
        let (f, args) = self.app_args(e);
        self.beta(f, &args)
    }
    /// Lean's `Expr.collectMVars`. A shared subtree contributes its expression
    /// metavariables once, in source traversal order.
    pub fn expr_mvars(&self, roots: impl IntoIterator<Item = Expr>) -> Vec<u32> {
        let mut ids = Vec::new();
        let mut seen = rustc_hash::FxHashSet::default();
        let mut stack = Vec::new();
        for root in roots {
            if !self.has_mvar(root) { continue; }
            stack.push(root);
            while let Some(e) = stack.pop() {
                if !self.has_mvar(e) || !seen.insert(e) { continue; }
                match self.get(e) {
                    E::MVar(id) => ids.push(id),
                    E::App(f, a) => stack.extend([a, f]),
                    E::Pi(_, _, t, b) | E::Lam(_, _, t, b) => stack.extend([b, t]),
                    E::Let(_, t, v, b, _) => stack.extend([b, v, t]),
                    E::MData(_, e) | E::Proj(_, _, e) => stack.push(e),
                    _ => {}
                }
            }
        }
        ids
    }

    /// Whether `e` mentions an expression metavariable (and so might change).
    pub fn has_mvar(&self, e: Expr) -> bool {
        self.ex.flags(e) & F_MVAR != 0
    }
    pub fn has_fvar(&self, e: Expr) -> bool {
        self.ex.flags(e) & F_FVAR != 0
    }
    /// Whether some constant satisfying `p` occurs.
    pub fn find_const(&self, e: Expr, p: &mut dyn FnMut(Name) -> bool) -> Option<Name> {
        let mut seen = rustc_hash::FxHashSet::default();
        let mut todo = vec![e];
        while let Some(e) = todo.pop() {
            if !seen.insert(e) {
                continue;
            }
            match self.get(e) {
                E::Const(n, _) => {
                    if p(n) {
                        return Some(n);
                    }
                }
                E::App(f, a) => {
                    todo.push(f);
                    todo.push(a)
                }
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                    todo.push(t);
                    todo.push(b)
                }
                E::Let(_, t, v, b, _) => {
                    todo.push(t);
                    todo.push(v);
                    todo.push(b)
                }
                E::Proj(_, _, x) | E::MData(_, x) => todo.push(x),
                _ => {}
            }
        }
        None
    }
}

// leap-elab's tests of this file build their own stores; they wait for a port.
#[cfg(any())]
mod tests {
    use crate::env::{MapPool, Store};
    use crate::expr::{BI, Base, E, Exprs, KVal};
    use crate::level::{Level, LevelStore};
    use crate::name::{Name, Names};
    use num_bigint::BigUint;

    fn store() -> Store {
        let base = Base::default();
        let mut st = Store { names: Names::new(), lv: LevelStore::new(), ex: Exprs::new(base, Vec::new(), Vec::new(), Vec::new()), pool: MapPool::default(), fvar_alias: Default::default(), aliased_roots: Default::default(), fvar_alias_ver: 0, aliased_root_events: Vec::new() };
        st.set_checkpoint();
        st
    }

    #[test]
    fn expression_equality_survives_persistence() {
        let mut st = store();
        let name = st.names.of("x");
        let key = st.names.of("annotation");
        let u_name = st.names.of("u");
        let u = st.lv.mk(crate::level::LNode::Param(u_name));
        let ty = st.sort(u);
        let value = st.ex.strs.intern("literal".into());
        let literal = st.mk(E::Str(value));
        let annotation = st.kv(&[(key, KVal::Bool(true))]);
        let body = st.mdata(annotation, literal);
        let original = st.lam(name, BI::Default, ty, body);
        let persisted = st.persist(original).unwrap();
        assert_eq!(original, persisted, "a closed term is made persisted");
        assert!(st.expr_equal(original, persisted, true));
        let renamed = st.lam(Name::ANON, BI::Implicit, ty, body);
        assert!(st.expr_eqv(renamed, persisted));
        assert!(!st.expr_equal(renamed, persisted, true));
    }

    /// Metadata compares as stock's `expr_eq_fn` compares it: the entries pairwise in order, values included.
    #[test]
    fn metadata_equality_compares_entries_in_order() {
        let mut st = store();
        let (pos, app) = (st.names.of("_recAppPos"), st.names.of("_recApp"));
        let value = st.ex.strs.intern("body".into());
        let body = st.mk(E::Str(value));
        let at = |st: &mut Store, entries: &[(Name, KVal)]| { let kv = st.kv(entries); st.mdata(kv, body) };
        let first = at(&mut st, &[(pos, KVal::Nat(BigUint::from(17u32))), (app, KVal::Bool(true))]);
        let same = at(&mut st, &[(pos, KVal::Nat(BigUint::from(17u32))), (app, KVal::Bool(true))]);
        let moved = at(&mut st, &[(pos, KVal::Nat(BigUint::from(20u32))), (app, KVal::Bool(true))]);
        let swapped = at(&mut st, &[(app, KVal::Bool(true)), (pos, KVal::Nat(BigUint::from(17u32)))]);
        assert!(st.expr_eqv(first, same));
        assert!(!st.expr_eqv(first, moved));
        assert!(!st.expr_eqv(first, swapped));
    }

    /// A binder's own variable is not loose: `fun g => g` has none, `fun g => #1` has `#0` outside it.
    #[test]
    fn loose_bvars_below_skip_the_terms_own_binders() {
        let mut st = store();
        let p = st.prop();
        let (zero, one, three) = (st.bvar(0), st.bvar(1), st.bvar(3));
        let identity = st.lam(Name::ANON, BI::Default, p, zero);
        let outer = st.lam(Name::ANON, BI::Default, p, one);
        let far = st.lam(Name::ANON, BI::Default, p, three);
        assert!(!st.has_loose_bvar_below(identity, 1));
        assert!(!st.has_loose_bvar_below(identity, u32::MAX));
        assert!(st.has_loose_bvar_below(outer, 1));
        assert!(st.has_loose_bvar_below(outer, u32::MAX));
        assert!(!st.has_loose_bvar_below(far, 2));
        assert!(st.has_loose_bvar_below(far, 3));
    }

    #[test]
    fn has_loose_bvar_memoizes_shared_dag_and_keeps_saturation_sticky() {
        let mut st = store();
        let p = st.prop();
        // Shared binary DAG of depth 60 (2^60 paths) with only loose #1 (`lbr == 2`).
        let mut dag = st.bvar(1);
        for _ in 0..60 {
            dag = st.app(dag, dag);
        }
        assert!(!st.has_loose_bvar(dag, 0));
        assert!(st.has_loose_bvar(dag, 1));
        assert!(!st.has_loose_bvar(dag, 2));
        assert!(!st.has_loose_bvar_below(dag, 1));
        assert!(st.has_loose_bvar_below(dag, 2));
        // Sticky saturation under binders: `lbr` stays saturated instead of falsely claiming `LBR_SATURATED - 2`.
        let huge = st.bvar(crate::expr::LBR_SATURATED + 5);
        let wrapped = st.lam(Name::ANON, BI::Default, p, huge);
        assert_eq!(st.ex.lbr(wrapped), crate::expr::LBR_SATURATED);
        assert!(!st.has_loose_bvar(wrapped, crate::expr::LBR_SATURATED - 2));
        assert!(st.has_loose_bvar(wrapped, crate::expr::LBR_SATURATED + 4));
    }

    #[test]
    fn beta_instantiates_the_original_lambda_prefix() {
        let mut st = store();
        let p = st.prop();
        let x = st.fvar(0);
        let zero = st.bvar(0);
        let one = st.bvar(1);
        let identity = st.lam(crate::name::Name::ANON, BI::Default, p, zero);
        let args: Vec<_> = (0..24).map(|i| [p, x, zero, one, identity][i % 5]).collect();
        for depth in 1..20 {
            let mut body = st.bvar(depth - 1);
            for i in 0..depth {
                let v = st.bvar(i);
                body = st.app(body, v);
            }
            let mut terms = vec![body, zero, identity];
            for term in &mut terms {
                for _ in 0..depth { *term = st.lam(crate::name::Name::ANON, BI::Default, p, *term); }
            }
            for f in terms {
                for n in 0..=args.len() {
                    let mut spine = f;
                    let mut expected = f;
                    let mut used = 0;
                    while used < n {
                        let E::Lam(_, _, _, next) = st.get(spine) else { break; };
                        spine = next;
                        let E::Lam(_, _, _, body) = st.get(expected) else { unreachable!() };
                        expected = st.instantiate1(body, args[used]);
                        used += 1;
                    }
                    expected = st.apps(expected, &args[used..n]);
                    assert_eq!(st.beta(f, &args[..n]), expected, "{depth} {n}");
                }
            }
        }
    }

    #[test]
    fn beta_stops_at_a_substituted_lambda_and_at_the_last_argument() {
        let mut st = store();
        let ty = st.prop();
        let var = st.bvar(0);
        let id = st.lam(Name::ANON, BI::Default, ty, var);
        let arg = st.fvar(0);
        let app = st.app(id, arg);
        assert_eq!(st.beta(id, &[id, arg]), app);
        assert_eq!(st.beta_zeta(id, &[id, arg]), app);

        let param = st.names.of("u");
        let level = st.lv.param(param);
        let level_ty = st.sort(level);
        let polymorphic_id = st.lam(Name::ANON, BI::Default, level_ty, var);
        let applied = st.app(polymorphic_id, level_ty);
        assert_eq!(st.beta_lparams(polymorphic_id, &[polymorphic_id, level_ty], &[param], &[Level(0)]), applied);

        let mark = st.kv(&[]);
        let inner = st.mdata(mark, id);
        let wrapped = st.mdata(mark, inner);
        let outer = st.lam(Name::ANON, BI::Default, ty, wrapped);
        assert_eq!(st.beta(wrapped, &[]), wrapped);
        assert_eq!(st.beta(outer, &[arg]), wrapped);
        assert_eq!(st.beta(outer, &[arg, arg]), arg);
        let app = st.app(wrapped, arg);
        assert_eq!(st.head_beta(app), arg);
        assert_eq!(st.beta_with(outer, &[arg, arg], super::BetaMode::PreserveMData), app);
        let marked_var = st.mdata(mark, arg);
        let neutral = st.app(marked_var, ty);
        assert_eq!(st.head_beta(neutral), neutral);
        let plain = st.app(arg, ty);
        assert_eq!(st.beta(marked_var, &[ty]), plain);

        // The let value refers to the enclosing lambda. Zeta substitutes it under that binder.
        let let_id = st.mk(E::Let(Name::ANON, ty, var, id, false));
        let let_arg = st.mk(E::Let(Name::ANON, ty, var, var, false));
        let f = st.lam(Name::ANON, BI::Default, ty, let_arg);
        let app = st.app(id, arg);
        assert_eq!(st.beta_zeta(f, &[id, arg]), app);
        assert_eq!(st.beta_zeta(let_id, &[arg]), arg);
    }

    #[test]
    fn argument_order_across_inline_and_spilled_spines() {
        let mut st = store();
        let head = st.fvar(7);
        let mut e = head;
        let mut args = Vec::new();
        for i in 0..32 {
            let (found, actual) = st.app_args(e);
            assert_eq!(found, head);
            assert_eq!(&actual[..], &args);
            for (index, &arg) in args.iter().enumerate() {
                assert_eq!(st.app_arg(e, index), arg);
            }
            let arg = st.nat_lit(i);
            args.push(arg);
            e = st.app(e, arg);
        }
    }

    #[test]
    fn instantiation_preserves_binder_depth_and_replacements() {
        let mut st = store();
        let p = st.prop();
        let (zero, one) = (st.bvar(0), st.bvar(1));
        let pair = st.app(one, zero);
        let binder = st.lam(crate::name::Name::ANON, BI::Default, p, pair);
        let body = st.app(binder, pair);
        for i in [1, 2, 1] {
            let v = st.fvar(i);
            let under = st.app(v, zero);
            let binder = st.lam(crate::name::Name::ANON, BI::Default, p, under);
            let outside = st.app(zero, v);
            let expected = st.app(binder, outside);
            assert_eq!(st.instantiate1(body, v), expected);
        }
    }

    #[test]
    fn instantiation_cache_forgets_reused_term_ids() {
        let mut st = store();
        let (zero, one) = (st.bvar(0), st.bvar(1));
        let pair = st.app(one, zero);
        let body = st.app(pair, pair);
        let body = st.persist(body).unwrap();
        st.ex.rewind();
        let a = st.fvar(1);
        let old = st.instantiate1(body, a);
        st.ex.rewind();
        let b = st.fvar(2);
        assert_eq!(a, b);
        let zero = st.bvar(0);
        let pair = st.app(zero, b);
        let expected = st.app(pair, pair);
        assert_eq!(st.instantiate1(body, b), expected);
        assert_eq!(old, expected);
    }

    #[test]
    fn persisted_terms_outlive_the_declaration() {
        let mut st = store();
        let (c, x, u) = (st.names.of("c"), st.names.of("x"), st.names.of("u"));
        let lu = st.lv.param(u);
        let l1 = st.lv.succ(lu);
        let k = st.cnst(c, &[l1]);
        let sort = st.sort(l1);
        let b = st.bvar(0);
        let body = st.app(k, b);
        let lam = st.lam(x, BI::Implicit, sort, body);
        let big = st.ex.bignats.intern(BigUint::from(1u32) << 100);
        let n = st.mk(E::BigNat(big));
        let s = st.ex.strs.intern("s".into());
        let sv = st.mk(E::Str(s));
        let t = st.apps(lam, &[n, sv]);
        let p = st.persist(t).unwrap();
        assert_eq!(st.persist(p), Some(p));
        assert_eq!(st.ex.persisted_len(), 9);
        st.ex.rewind();
        st.lv.rewind();
        // The copy is intact, and the same term built again interns to it.
        let E::App(f, sv2) = st.get(p) else { panic!() };
        let E::Str(si) = st.get(sv2) else { panic!() };
        assert_eq!(&*st.ex.strs[si as usize], "s");
        let E::App(lam2, n2) = st.get(f) else { panic!() };
        let E::BigNat(bi) = st.get(n2) else { panic!() };
        assert_eq!(st.ex.bignats[bi as usize], BigUint::from(1u32) << 100);
        let lu = st.lv.param(u);
        let l1 = st.lv.succ(lu);
        let k = st.cnst(c, &[l1]);
        let sort = st.sort(l1);
        let b = st.bvar(0);
        let body = st.app(k, b);
        assert_eq!(st.lam(x, BI::Implicit, sort, body), lam2);
        assert_eq!(st.app(lam2, n2), f);
    }

    /// A closed term (no free variable or metavariable) is made persisted with its levels and literals, so a decode into
    /// the persistent segment during the declaration (`Env::at`) gives the declaration's own id; a term with a free
    /// variable is the declaration's.
    #[test]
    fn closed_terms_have_one_id_with_their_persisted_decode() {
        let mut st = store();
        let (c, u) = (st.names.of("c"), st.names.of("u"));
        let lu = st.lv.param(u);
        let one = st.lv.succ(crate::level::LevelStore::ZERO);
        let l = st.lv.max(lu, one);
        assert!(st.lv.is_lasting(l));
        let k = st.cnst(c, &[l]);
        let s = st.ex.strs.intern("s".into());
        let lit = st.mk(E::Str(s));
        let t = st.app(k, lit);
        assert!(st.ex.is_lasting(t));
        let x = st.fvar(7);
        let open = st.app(t, x);
        assert!(!st.ex.is_lasting(open));
        let node = crate::expr::Node::of(st.get(t));
        assert_eq!(st.ex.intern_persisted_shared(&st.lv, node), Some(t));
        let mut sink = crate::build::const_section::SharedStoreSink { st: &st };
        use crate::build::const_section::InternSink;
        assert_eq!(sink.intern_level_list(&[l]), st.lv.list(&[l]));
        assert_eq!(st.persist(t), Some(t));
        st.ex.rewind();
        st.lv.rewind();
        let k = st.cnst(c, &[l]);
        let s = st.ex.strs.intern("s".into());
        let lit = st.mk(E::Str(s));
        assert_eq!(st.app(k, lit), t);
    }

    #[test]
    fn deep_terms_are_persisted() {
        let mut st = store();
        let (f, x) = (st.names.of("f"), st.names.of("x"));
        let f = st.cnst(f, &[]);
        let mut t = st.cnst(x, &[]);
        for _ in 0..100_000 {
            t = st.app(f, t);
        }
        let p = st.persist(t).unwrap();
        assert_eq!(st.ex.persisted_len(), 100_002);
        st.ex.rewind();
        let mut d = 0;
        let mut y = p;
        while let E::App(_, a) = st.get(y) {
            y = a;
            d += 1;
        }
        assert_eq!(d, 100_000);
    }

    #[test]
    fn equal_literals_are_one_term() {
        let mut st = store();
        let big = |st: &mut Store| {
            let i = st.ex.bignats.intern(BigUint::from(3u32) << 70);
            st.mk(E::BigNat(i))
        };
        let s = |st: &mut Store| {
            let i = st.ex.strs.intern("range".into());
            st.mk(E::Str(i))
        };
        let (b1, s1) = (big(&mut st), s(&mut st));
        assert_eq!((big(&mut st), s(&mut st)), (b1, s1));
        let p = st.persist(b1).unwrap();
        st.ex.rewind();
        // After the declaration, the value is the persisted literal.
        assert_eq!(big(&mut st), p);
        let s2 = s(&mut st);
        assert_eq!(s(&mut st), s2);
    }

    #[test]
    fn metadata_maps_are_interned_persisted_and_stripped() {
        let mut st = store();
        let (k1, k2) = (st.names.of("noImplicitLambda"), st.names.of("inaccessible"));
        let entries = [(k1, KVal::Bool(true)), (k2, KVal::Nat(BigUint::from(7u32)))];
        let kv = st.kv(&entries);
        assert_eq!(st.kv(&entries), kv);
        // The order of the entries is kept, and `kv_get` finds the first.
        assert_ne!(st.kv(&[entries[1].clone(), entries[0].clone()]), kv);
        assert_eq!(st.kv_entries(kv), &entries);
        assert_eq!(st.kv_get(kv, k2), Some(&KVal::Nat(BigUint::from(7u32))));
        let x = st.nat_lit(1);
        let m = st.mdata(kv, x);
        let f = st.cnst(k1, &[]);
        let e = st.app(f, m);
        let plain = st.app(f, x);
        assert_eq!(st.strip_mdata(e), plain);
        assert_eq!(st.strip_mdata(plain), plain);
        let p = st.persist(e).unwrap();
        st.ex.rewind();
        // After the declaration, the same term is the persisted one.
        let kv = st.kv(&entries);
        let (x, f) = (st.nat_lit(1), st.cnst(k1, &[]));
        let m = st.mdata(kv, x);
        assert_eq!(st.app(f, m), p);
    }

    #[test]
    fn beta_preserves_open_arguments_through_partial_applications() {
        let mut st = store();
        let (x, y, z, pair) = (st.names.of("x"), st.names.of("y"), st.names.of("z"), st.names.of("pair"));
        let pair = st.cnst(pair, &[]);
        let ty = st.prop();
        let (zero, one, two, three) = (st.bvar(0), st.bvar(1), st.bvar(2), st.bvar(3));
        let yz = st.apps(pair, &[one, zero]);
        let body = st.apps(pair, &[two, yz]);
        let zlam = st.lam(z, BI::Default, ty, body);
        let ylam = st.lam(y, BI::Default, ty, zlam);
        let f = st.lam(x, BI::Default, ty, ylam);
        let yz = st.apps(pair, &[two, zero]);
        let body = st.apps(pair, &[one, yz]);
        let partial = st.lam(z, BI::Default, ty, body);
        assert_eq!(st.beta(f, &[zero, one]), partial);
        let yz = st.apps(pair, &[one, three]);
        let result = st.apps(pair, &[zero, yz]);
        assert_eq!(st.beta(partial, &[three]), result);
        assert_eq!(st.beta(f, &[zero, one, three]), result);
        let extra = st.app(result, two);
        assert_eq!(st.beta(f, &[zero, one, three, two]), extra);
        // An argument substituted into a binder's type remains free in the resulting abstraction.
        let identity = st.lam(y, BI::Default, zero, zero);
        let dependent = st.lam(x, BI::Default, ty, identity);
        let free = st.fvar(7);
        let expected = st.lam(y, BI::Default, free, zero);
        assert_eq!(st.beta(dependent, &[free]), expected);
    }

    #[test]
    #[should_panic]
    fn free_variables_are_not_persisted() {
        let mut st = store();
        let v = st.fvar(0);
        st.persist(v);
    }
}
