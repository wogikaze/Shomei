//! Metavariable instantiation and abstraction over free variables
//! (Lean's `instantiateMVars` and `MetavarContext.mkBinding`).
use super::{Ctx, MKind, Meta, R};
use crate::env::TCache;
use crate::expr::{E, Expr, BI};
use crate::level::{Level, Levels};
use crate::name::Name;
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;

/// Environment-dependent caches whose results are purely syntactic and independent of
/// `eta_struct`, `zeta_delta`, `smart_unfolding`, `can_unfold`, and reducibility settings.
#[derive(Clone)]
pub struct RecDispatch {
    pub major_pos: usize,
    pub arity: usize,
    pub nparams: usize,
    pub structure_like: bool,
    pub k: bool,
    pub rec_name: Name,
    pub induct: Name,
    /// `(ctor_name, nfields, minor_arg_pos)`.
    pub ctors: smallvec::SmallVec<[(Name, usize, usize); 8]>,
}

#[derive(Default)]
pub struct SyntacticCaches {
    pub const_type: FxHashMap<(Name, Levels), Expr>,
    pub const_value: FxHashMap<(Name, Levels), Expr>,
    /// The inductive head of the major binder in a recursor telescope.
    pub rec_major: FxHashMap<(Expr, usize), Name>,
    /// Recursor rules' right sides with the recursor's universe parameters instantiated, by right side and levels.
    pub rec_rhs: FxHashMap<(Expr, Levels), Expr>,
    pub delta: FxHashMap<(Name, Expr), Expr>,
    pub sunfold: FxHashMap<Name, Option<Name>>,
    /// The values of `_sunfold` definitions at given levels with their marks ([`Meta::sunfold_value`]).
    pub sunfold_marked: FxHashMap<(Name, Levels), Expr>,
    pub rec_dispatch: FxHashMap<Name, Option<RecDispatch>>,
}

impl SyntacticCaches {
    pub fn clear(&mut self) {
        crate::shared::clear_map(&mut self.const_type);
        crate::shared::clear_map(&mut self.const_value);
        crate::shared::clear_map(&mut self.rec_major);
        crate::shared::clear_map(&mut self.rec_rhs);
        crate::shared::clear_map(&mut self.delta);
        crate::shared::clear_map(&mut self.sunfold);
        crate::shared::clear_map(&mut self.sunfold_marked);
        crate::shared::clear_map(&mut self.rec_dispatch);
    }
}

pub struct Caches {
    pub whnf: super::termcache::TermCache<Expr>,
    pub diagnostic_whnf: super::termcache::DiagnosticWhnf,
    /// Inferred types by term and whether `inferType`'s transparency is `all` (at least `default` otherwise).
    pub infer: FxHashMap<(Expr, bool), Expr>,
    /// Inferred types for metavariable-free terms with free variables whose inference depended on neither
    /// metavariables nor aliased locals, tagged with `Store::fvar_alias_ver`.
    pub infer_fvar: FxHashMap<(Expr, super::Ctx, bool), (Expr, u64)>,
    pub unfold: super::termcache::TermCache<Option<Expr>>,
    /// The alternative taken by a matcher's application to its parameters, motive and discriminants, and its
    /// arguments, by that application and transparency.
    pub matcher: super::termcache::MatcherCache,
    /// `is_class` answers, with the `environment_generation` they were found in: a class or reducibility record,
    /// or a restored environment, changes them.
    pub is_class: FxHashMap<Expr, (u64, Option<Name>)>,
    /// Lean's `defEqPerm`: results of problems without metavariables, reset by every top-level `is_def_eq`.
    pub defeq: FxHashMap<super::defeq::DefEqKey, bool>,
    pub defeq_local: super::defeq::LocalDefEqCache,
    /// Results of problems without free variables or metavariables, which no local context can change: kept across
    /// `is_def_eq` calls while the environment, its auxiliary declarations, exporting view and reducibility statuses are those of
    /// `closed_stamp`.
    pub defeq_closed: FxHashMap<super::defeq::DefEqKey, bool>,
    pub closed_stamp: (u64, u64, bool),
    /// Binder comparisons in their local context and configuration, valid while assignments are unchanged.
    pub binding: FxHashMap<(Expr, Expr, super::Ctx, u64, u32, u32), (u64, bool, bool)>,
    /// Instantiated universe-level lists while assignments are unchanged.
    pub inst_levels: FxHashMap<Levels, (u64, Levels)>,
    pub inst_pos: FxHashMap<Expr, Vec<u32>>,
    /// Discrimination-tree keys and arguments of metavariable-free terms, by term, root position, match mode,
    /// transparency and configuration.
    pub dt_key: FxHashMap<(Expr, u32), (super::discr::Key, Vec<Expr>)>,
    /// Lazy per-node subtree visibility caches for shared discrimination tries (`InstTrie`, `SimpMatchTree`).
    pub flat_vis: super::discr::TrieVisCaches,
    /// The constructor's type instantiated with the parameters, by structure type (of a projected term).
    pub ctor_type: FxHashMap<Expr, Expr>,
    /// Reusable scratch buffers for `DelayedPass2`.
    pass2: Pass2Buffers,
    /// Counter for periodic system checks; it does not limit engine steps.
    pub ticks: u64,
}

impl Caches {
    /// Forget the declaration's entries, retaining ordinary scratch-table capacity.
    pub fn clear(&mut self) {
        self.whnf.clear();
        self.diagnostic_whnf.clear();
        crate::shared::clear_map(&mut self.infer);
        crate::shared::clear_map(&mut self.infer_fvar);
        self.unfold.clear();
        self.matcher.clear();
        crate::shared::clear_map(&mut self.is_class);
        self.clear_defeq_per_call();
        crate::shared::clear_map(&mut self.defeq_closed);
        crate::shared::clear_map(&mut self.binding);
        crate::shared::clear_map(&mut self.inst_pos);
        crate::shared::clear_map(&mut self.inst_levels);
        crate::shared::clear_map(&mut self.dt_key);
        self.flat_vis.clear();
        crate::shared::clear_map(&mut self.ctor_type);
        self.pass2.clear();
        self.ticks = 0;
    }
}

impl Default for Caches {
    fn default() -> Self {
        Caches {
            whnf: Default::default(),
            diagnostic_whnf: Default::default(),
            infer: FxHashMap::default(),
            infer_fvar: FxHashMap::default(),
            unfold: Default::default(),
            matcher: Default::default(),
            is_class: FxHashMap::default(),
            defeq: FxHashMap::default(),
            defeq_local: Default::default(),
            defeq_closed: FxHashMap::default(),
            closed_stamp: (0, 0, false),
            binding: FxHashMap::default(),
            inst_pos: FxHashMap::default(),
            inst_levels: FxHashMap::default(),
            dt_key: FxHashMap::default(),
            flat_vis: super::discr::TrieVisCaches::default(),
            ctor_type: FxHashMap::default(),
            pass2: Pass2Buffers::default(),
            ticks: 0,
        }
    }
}

impl Meta {
    pub fn instantiate_mvars(&mut self, e: Expr) -> Expr {
        #[cfg(feature = "meta-profile")]
        let _scope = super::profile::enter("instantiate_mvars");
        self.instantiate_mvars_in(self.lctx, e)
    }

    /// An assignment is stored in its goal's context. Substituting it into a term
    /// reads its free variables in the receiving telescope, also on cache hits.
    pub(super) fn instantiate_mvars_in(&mut self, ctx: super::Ctx, e: Expr) -> Expr {
        let value = self.instantiate_raw(e);
        if value == e { value } else { self.fvars_in_context(ctx, value) }
    }

    fn instantiate_raw(&mut self, e: Expr) -> Expr {
        if !self.st.ex.has_any_mvar(e) {
            return e;
        }
        // A new assignment can expose a lambda at a substitution boundary. Restart from the original
        // expression: instantiating an earlier result may contract a redex that Lean retains.
        if let Some((v, ep, uep, _)) = self.imv_memo.get(e.0)
            && ((uep == self.undo_epoch && (ep == self.assign_epoch || !self.st.ex.has_any_mvar(Expr(v))))
                || (ep >= self.last_lassign_change && !self.st.ex.has_mvar(e)))
        {
            return Expr(v);
        }
        if self.dassign.is_empty() && self.imv_memo.len() < 262_144 {
            return self.imv_direct_uncached_in::<false>(e);
        }
        // Two-pass instantiation (Lean's `src/library/instantiate_mvars.cpp`):
        // Pass 1 normalizes direct assignments and level metavariables with write-back while leaving
        // delayed-assigned metavariables unexpanded (pre-normalizing their pending goals).
        // Pass 2 runs only when pass 1 encountered a delayed-assigned metavariable with an assigned
        // pending goal, resolving resolvable delayed subtrees in inner mode (no write-back) and
        // normalizing non-resolvable delayed pending goals in outer mode (with write-back).
        let mut cache = self.st.pool.take();
        let mut already_norm: FxHashMap<u32, (Expr, bool)> = FxHashMap::default();
        let (e1, has_updateable_delayed) = self.imv_pass1_uncached_in::<false>(e, &mut cache, &mut already_norm);
        self.st.pool.give(cache);
        if !has_updateable_delayed {
            return e1;
        }
        let e2 = self.instantiate_delayed_pass2(e1);
        self.imv_memo.put(e.0, e2.0, self.assign_epoch, self.undo_epoch, true);
        e2
    }
    #[inline]
    fn imv_direct(&mut self, e: Expr) -> Expr {
        self.imv_direct_in::<false>(e)
    }
    fn imv_direct_in<const NON_MVAR_HEAD: bool>(&mut self, e: Expr) -> Expr {
        if !self.st.ex.has_any_mvar(e) {
            return e;
        }
        if let Some((v, epoch, undo, false)) = self.imv_memo.get(e.0)
            && ((undo == self.undo_epoch && (epoch == self.assign_epoch || !self.st.ex.has_any_mvar(Expr(v))))
                || (epoch >= self.last_lassign_change && !self.st.ex.has_mvar(e)))
        {
            return Expr(v);
        }
        if self.imv_memo.len() >= 500_000 {
            let mut cache = self.st.pool.take();
            let mut already_norm = FxHashMap::default();
            let r = self.imv_pass1_uncached_in::<NON_MVAR_HEAD>(e, &mut cache, &mut already_norm).0;
            self.st.pool.give(cache);
            return r;
        }
        self.imv_direct_uncached_in::<NON_MVAR_HEAD>(e)
    }
    fn instantiate_assignment_direct(&mut self, m: u32, v: Expr) -> Expr {
        let value = self.imv_direct(v);
        if value == v { return v; }
        let value = self.fvars_in_context(self.mdecl(m).lctx, value);
        self.reassign_pub(m, value);
        value
    }
    /// Fast pass-1 traversal when `self.dassign.is_empty()` (no delayed assignments exist).
    fn imv_direct_uncached_in<const NON_MVAR_HEAD: bool>(&mut self, e: Expr) -> Expr {
        crate::units::unit(crate::units::Path::Traverse);
        let r = match self.st.get(e) {
            E::Sort(l) => {
                let l2 = self.instantiate_level(l);
                if l2 == l { e } else { self.st.sort(l2) }
            }
            E::Const(c, us) => {
                let us2 = self.instantiate_levels(us);
                if us2 == us { e } else { self.st.cnst_l(c, us2) }
            }
            E::MVar(m) => match self.assignment(m) {
                Some(v) => self.instantiate_assignment_direct(m, v),
                None => e,
            },
            E::App(f, a) if NON_MVAR_HEAD || !self.st.ex.has_mvar(f) || !matches!(self.st.get(self.st.app_fn(f)), E::MVar(_)) => {
                let f2 = self.imv_direct_in::<true>(f);
                let a2 = self.imv_direct(a);
                if f2 == f && a2 == a { e } else { self.st.app(f2, a2) }
            }
            E::App(..) => {
                let (f, mut args) = self.st.app_args(e);
                match self.st.get(f) {
                    E::MVar(m) => {
                        let mut changed = false;
                        for arg in &mut args {
                            let value = self.imv_direct(*arg);
                            changed |= *arg != value;
                            *arg = value;
                        }
                        if let Some(v) = self.assignment(m) {
                            let v2 = self.instantiate_assignment_direct(m, v);
                            let r = self.st.beta_zeta(v2, &args);
                            if self.st.ex.has_any_mvar(r) { self.imv_direct(r) } else { r }
                        } else if changed {
                            self.st.apps(f, &args)
                        } else {
                            e
                        }
                    }
                    _ => {
                        let f2 = self.imv_direct(f);
                        let args2: crate::term::Args = args.iter().map(|&a| self.imv_direct(a)).collect();
                        if f2 == f && args2 == args {
                            e
                        } else {
                            self.st.apps(f2, &args2)
                        }
                    }
                }
            }
            E::Lam(x, bi, t, b) => {
                let t2 = self.imv_direct(t);
                let b2 = self.imv_direct(b);
                if t2 == t && b2 == b { e } else { self.st.lam(x, bi, t2, b2) }
            }
            E::Pi(x, bi, t, b) => {
                let t2 = self.imv_direct(t);
                let b2 = self.imv_direct(b);
                if t2 == t && b2 == b { e } else { self.st.pi(x, bi, t2, b2) }
            }
            E::Let(x, t, v, b, nd) => {
                let t2 = self.imv_direct(t);
                let v2 = self.imv_direct(v);
                let b2 = self.imv_direct(b);
                if t2 == t && v2 == v && b2 == b { e } else { self.st.mk(E::Let(x, t2, v2, b2, nd)) }
            }
            E::Proj(s, i, x) => {
                let x2 = self.imv_direct(x);
                if x2 == x { e } else { self.st.mk(E::Proj(s, i, x2)) }
            }
            E::MData(kv, x) => {
                let x2 = self.imv_direct(x);
                if x2 == x { e } else { self.st.mk(E::MData(kv, x2)) }
            }
            _ => e,
        };
        self.imv_memo.put(e.0, r.0, self.assign_epoch, self.undo_epoch, false);
        if r != e && self.st.ex.has_any_mvar(r) {
            self.imv_memo.put(r.0, r.0, self.assign_epoch, self.undo_epoch, false);
        }
        r
    }
    /// Expand and normalize a direct assignment in its declaration's local context (pass 1).
    /// Leaves delayed-assigned metavariables unexpanded while pre-normalizing their pending goals.
    fn get_assignment_pass1(
        &mut self,
        m: u32,
        v: Expr,
        cache: &mut TCache,
        already_norm: &mut FxHashMap<u32, (Expr, bool)>,
    ) -> (Expr, bool) {
        if !self.st.ex.has_any_mvar(v) {
            return (v, false);
        }
        if let Some(&res) = already_norm.get(&m) {
            return res;
        }
        already_norm.insert(m, (v, false));
        let (a_new, has_del) = self.imv_pass1(v, cache, already_norm);
        let a_new = if a_new != v {
            let a_new = self.fvars_in_context(self.mdecl(m).lctx, a_new);
            self.reassign_pub(m, a_new);
            a_new
        } else {
            v
        };
        already_norm.insert(m, (a_new, has_del));
        (a_new, has_del)
    }

    pub fn instantiate_levels(&mut self, us: Levels) -> Levels {
        if self.st.lv.list_flags(us) & crate::level::HAS_MVAR == 0 {
            return us;
        }
        let lepoch = self.last_lassign_change;
        if let Some(&(epoch, r)) = self.caches.inst_levels.get(&us)
            && epoch == lepoch
        {
            return r;
        }
        let slice = self.st.lv.list_get(us);
        let r = if slice.len() == 1 {
            let l = slice[0];
            let l2 = self.instantiate_level(l);
            if l2 == l { us } else { self.st.lv.list(&[l2]) }
        } else {
            let mut w: SmallVec<[Level; 8]> = SmallVec::from_slice(slice);
            let mut changed = false;
            for l in &mut w {
                let l2 = self.instantiate_level(*l);
                if l2 != *l {
                    *l = l2;
                    changed = true;
                }
            }
            if !changed { us } else { self.st.lv.list(&w) }
        };
        self.caches.inst_levels.insert(us, (lepoch, r));
        r
    }
    #[inline]
    fn imv_pass1(&mut self, e: Expr, cache: &mut TCache, already_norm: &mut FxHashMap<u32, (Expr, bool)>) -> (Expr, bool) {
        self.imv_pass1_in::<false>(e, cache, already_norm)
    }
    fn imv_pass1_in<const NON_MVAR_HEAD: bool>(
        &mut self,
        e: Expr,
        cache: &mut TCache,
        already_norm: &mut FxHashMap<u32, (Expr, bool)>,
    ) -> (Expr, bool) {
        if !self.st.ex.has_any_mvar(e) {
            return (e, false);
        }
        if let Some(packed) = cache.get(e, 0) {
            return (Expr(packed.0 & 0x7fff_ffff), (packed.0 >> 31) != 0);
        }
        // Only reuse epoch-memo entries that had no updateable delayed assignments (pass 1 == pass 1+2).
        if let Some((v, epoch, undo, false)) = self.imv_memo.get(e.0)
            && ((undo == self.undo_epoch && (epoch == self.assign_epoch || !self.st.ex.has_any_mvar(Expr(v))))
                || (epoch >= self.last_lassign_change && !self.st.ex.has_mvar(e)))
        {
            let r = Expr(v);
            debug_assert!(r.0 < 0x8000_0000);
            cache.put(e, 0, r);
            return (r, false);
        }
        let (r, has_del) = self.imv_pass1_uncached_in::<NON_MVAR_HEAD>(e, cache, already_norm);
        debug_assert!(r.0 < 0x8000_0000);
        cache.put(e, 0, Expr(r.0 | ((has_del as u32) << 31)));
        (r, has_del)
    }
    /// Pass 1 (`instantiate_direct_fn`): normalize direct assignments and level metavariables with
    /// write-back; pre-normalize delayed assignments' pending goals and report whether any updateable
    /// delayed assignment was reached.
    fn imv_pass1_uncached_in<const NON_MVAR_HEAD: bool>(
        &mut self,
        e: Expr,
        cache: &mut TCache,
        already_norm: &mut FxHashMap<u32, (Expr, bool)>,
    ) -> (Expr, bool) {
        let (r, has_del) = match self.st.get(e) {
            E::Sort(l) => {
                let l2 = self.instantiate_level(l);
                (if l2 == l { e } else { self.st.sort(l2) }, false)
            }
            E::Const(c, us) => {
                let us2 = self.instantiate_levels(us);
                (if us2 == us { e } else { self.st.cnst_l(c, us2) }, false)
            }
            E::MVar(m) => {
                if let Some(v) = self.assignment(m) {
                    self.get_assignment_pass1(m, v, cache, already_norm)
                } else if let Some(pending) = self.dassign.get(&m).map(|d| d.pending) {
                    if let Some(pv) = self.assignment(pending) {
                        let _ = self.get_assignment_pass1(pending, pv, cache, already_norm);
                        (e, true)
                    } else {
                        (e, false)
                    }
                } else {
                    (e, false)
                }
            }
            // These heads cannot become lambdas. Walking the shared prefixes keeps the same left-to-right
            // instantiation order while memoizing each prefix instead of flattening it at every occurrence.
            E::App(f, a) if NON_MVAR_HEAD || !self.st.ex.has_mvar(f) || !matches!(self.st.get(self.st.app_fn(f)), E::MVar(_)) => {
                let (f2, df) = self.imv_pass1_in::<true>(f, cache, already_norm);
                let (a2, da) = self.imv_pass1(a, cache, already_norm);
                (if f2 == f && a2 == a { e } else { self.st.app(f2, a2) }, df | da)
            }
            E::App(..) => {
                let (f, mut args) = self.st.app_args(e);
                match self.st.get(f) {
                    E::MVar(m) => {
                        if let Some(v) = self.assignment(m) {
                            let (v2, dv) = self.get_assignment_pass1(m, v, cache, already_norm);
                            let mut d_args = false;
                            for arg in &mut args {
                                let (value, da) = self.imv_pass1(*arg, cache, already_norm);
                                d_args |= da;
                                *arg = value;
                            }
                            // `betaRev (useZeta := true)`.
                            let r = self.st.beta_zeta(v2, &args);
                            // Beta may expose new assigned direct or delayed heads.
                            let (r, dr) = if self.st.ex.has_any_mvar(r) {
                                self.imv_pass1(r, cache, already_norm)
                            } else {
                                (r, false)
                            };
                            (r, dv | d_args | dr)
                        } else {
                            let mut has_del = false;
                            if let Some(pending) = self.dassign.get(&m).map(|d| d.pending)
                                && let Some(pv) = self.assignment(pending)
                            {
                                let _ = self.get_assignment_pass1(pending, pv, cache, already_norm);
                                has_del = true;
                            }
                            let mut changed = false;
                            for arg in &mut args {
                                let (value, da) = self.imv_pass1(*arg, cache, already_norm);
                                changed |= *arg != value;
                                has_del |= da;
                                *arg = value;
                            }
                            (if changed { self.st.apps(f, &args) } else { e }, has_del)
                        }
                    }
                    // Lean's `instantiateMVars` beta-reduces only an application whose head was a metavariable.
                    // Where Lean builds `?new v` and we build `(fun h => ?g) v` directly (`MVarId.assert` with
                    // `intro`, `replaceLocalDecl`), our construction site must beta-reduce (`st.beta`).
                    _ => {
                        let (f2, df) = self.imv_pass1(f, cache, already_norm);
                        let mut da = false;
                        let args2: crate::term::Args = args
                            .iter()
                            .map(|&a| {
                                let (v, d) = self.imv_pass1(a, cache, already_norm);
                                da |= d;
                                v
                            })
                            .collect();
                        (if f2 == f && args2 == args { e } else { self.st.apps(f2, &args2) }, df | da)
                    }
                }
            }
            E::Lam(x, bi, t, b) => {
                let (t2, dt) = self.imv_pass1(t, cache, already_norm);
                let (b2, db) = self.imv_pass1(b, cache, already_norm);
                (if t2 == t && b2 == b { e } else { self.st.lam(x, bi, t2, b2) }, dt | db)
            }
            E::Pi(x, bi, t, b) => {
                let (t2, dt) = self.imv_pass1(t, cache, already_norm);
                let (b2, db) = self.imv_pass1(b, cache, already_norm);
                (if t2 == t && b2 == b { e } else { self.st.pi(x, bi, t2, b2) }, dt | db)
            }
            E::Let(x, t, v, b, nd) => {
                let (t2, dt) = self.imv_pass1(t, cache, already_norm);
                let (v2, dv) = self.imv_pass1(v, cache, already_norm);
                let (b2, db) = self.imv_pass1(b, cache, already_norm);
                (if t2 == t && v2 == v && b2 == b { e } else { self.st.mk(E::Let(x, t2, v2, b2, nd)) }, dt | dv | db)
            }
            E::Proj(s, i, x) => {
                let (x2, dx) = self.imv_pass1(x, cache, already_norm);
                (if x2 == x { e } else { self.st.mk(E::Proj(s, i, x2)) }, dx)
            }
            E::MData(kv, x) => {
                let (x2, dx) = self.imv_pass1(x, cache, already_norm);
                (if x2 == x { e } else { self.st.mk(E::MData(kv, x2)) }, dx)
            }
            _ => (e, false),
        };
        if !has_del {
            self.imv_memo.put(e.0, r.0, self.assign_epoch, self.undo_epoch, false);
            // `r` is instantiated as of this epoch, and so is every subterm of it later put to `instantiate_mvars`.
            if r != e && self.st.ex.has_any_mvar(r) {
                self.imv_memo.put(r.0, r.0, self.assign_epoch, self.undo_epoch, false);
            }
        }
        (r, has_del)
    }

    /// Pass 2 (`instantiate_delayed_fn`): resolve delayed-assigned metavariables with fused fvar substitution.
    fn instantiate_delayed_pass2(&mut self, e: Expr) -> Expr {
        let mut buf = std::mem::take(&mut self.caches.pass2);
        let r = {
            let mut p2 = DelayedPass2::new(self, &mut buf);
            p2.visit(e)
        };
        buf.clear();
        self.caches.pass2 = buf;
        r
    }

    /// Whether `e` mentions an unassigned (and not delayed-instantiable) metavariable.
    pub fn has_unassigned_mvar(&mut self, e: Expr) -> bool {
        let e = self.instantiate_mvars(e);
        self.st.ex.has_any_mvar(e)
    }

    /// Lean's `Meta.getMVars`: collect the instantiated expression's own metavariables in
    /// occurrence order, then visit each delayed assignment's pending expression.
    pub fn get_mvars(&mut self, e: Expr) -> Vec<u32> {
        if !self.st.has_mvar(e) { return Vec::new(); }
        let mut seen = self.take_set();
        let mut result = Vec::new();
        let mut pending: smallvec::SmallVec<[Expr; 8]> = smallvec::smallvec![e];
        let mut terms: smallvec::SmallVec<[Expr; 32]> = smallvec::SmallVec::new();
        while let Some(root) = pending.pop() {
            let start = result.len();
            terms.push(self.instantiate_mvars(root));
            while let Some(e) = terms.pop() {
                if !self.st.has_mvar(e) || !seen.insert(e) { continue; }
                crate::units::unit(crate::units::Path::Traverse);
                match self.st.get(e) {
                    E::MVar(m) => result.push(m),
                    E::App(f, a) => terms.extend([a, f]),
                    E::Pi(_, _, t, b) | E::Lam(_, _, t, b) => terms.extend([b, t]),
                    E::Let(_, t, v, b, _) => terms.extend([b, v, t]),
                    E::Proj(_, _, x) | E::MData(_, x) => terms.push(x),
                    _ => {}
                }
            }
            for m in result[start..].iter().rev() {
                if let Some(d) = self.dassign.get(m) {
                    pending.push(self.st.mvar(d.pending));
                }
            }
        }
        self.give_set(seen);
        result
    }

    /// Unassigned metavariables reachable through the expression, their types and delayed assignments.
    pub fn collect_mvars(&mut self, e: Expr) -> Vec<u32> {
        let e = self.instantiate_mvars(e);
        let mut out = Vec::new();
        let mut seen = self.take_set();
        self.collect_mvars_go(e, &mut out, &mut seen);
        self.give_set(seen);
        out
    }
    fn collect_mvars_go(&mut self, e: Expr, out: &mut Vec<u32>, seen: &mut super::mpool::ExprSet) {
        if !self.st.has_mvar(e) || !seen.insert(e) {
            return;
        }
        crate::units::unit(crate::units::Path::Traverse);
        match self.st.get(e) {
            E::MVar(m) => {
                if !out.contains(&m) {
                    // Delayed-assigned metavariables stand for their pending one, instantiated (`collectMVars`).
                    if let Some(d) = self.dassign.get(&m) {
                        let pm = self.st.mvar(d.pending);
                        let pm = self.instantiate_mvars(pm);
                        self.collect_mvars_go(pm, out, seen);
                    }
                    out.push(m);
                }
                let t = self.mvar_ty(m);
                let t = self.instantiate_mvars(t);
                self.collect_mvars_go(t, out, seen);
            }
            E::App(f, a) => {
                self.collect_mvars_go(f, out, seen);
                self.collect_mvars_go(a, out, seen);
            }
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                self.collect_mvars_go(t, out, seen);
                self.collect_mvars_go(b, out, seen);
            }
            E::Let(_, t, v, b, _) => {
                self.collect_mvars_go(t, out, seen);
                self.collect_mvars_go(v, out, seen);
                self.collect_mvars_go(b, out, seen);
            }
            E::Proj(_, _, x) | E::MData(_, x) => self.collect_mvars_go(x, out, seen),
            _ => {}
        }
    }

    // mkBinding with elimination of metavariable dependencies.

    /// `fun xs => e` (or `∀ xs, e`), eliminating metavariables of `e` whose
    /// context contains some of `xs`.
    pub fn mk_binding(&mut self, lambda: bool, xs: &[u32], e: Expr, used_only: bool) -> R<Expr> {
        self.mk_binding_ext(lambda, xs, e, used_only, true, true)
    }
    /// `mkBinding`; with `generalize_nondep`, nondependent let variables become binders; with `used_let_only`, a let
    /// variable `e` does not use is left out (`usedLetOnly`).
    pub fn mk_binding_ext(&mut self, lambda: bool, xs: &[u32], e: Expr, used_only: bool, used_let_only: bool, generalize_nondep: bool) -> R<Expr> {
        if xs.is_empty() {
            return Ok(e);
        }
        let xs: SmallVec<[super::binding::Bound; 8]> = xs.iter().map(|&x| super::binding::Bound::FVar(x)).collect();
        let o = super::binding::BindingOpts { lambda, used_only, used_let_only, eta_reduce: false, generalize_nondep, mvar_bi: BI::Implicit };
        self.mk_binding_vars(&xs, e, o, &[])
    }
    pub fn mk_lambda(&mut self, xs: &[Expr], e: Expr) -> R<Expr> {
        if xs.is_empty() {
            return Ok(e);
        }
        let bounds: SmallVec<[super::binding::Bound; 8]> = xs.iter().map(|&x| super::binding::Bound::FVar(self.fvar_id(x))).collect();
        let o = super::binding::BindingOpts { lambda: true, used_only: false, used_let_only: true, eta_reduce: false, generalize_nondep: true, mvar_bi: BI::Implicit };
        self.mk_binding_vars(&bounds, e, o, &[])
    }
    pub fn mk_forall(&mut self, xs: &[Expr], e: Expr) -> R<Expr> {
        if xs.is_empty() {
            return Ok(e);
        }
        let bounds: SmallVec<[super::binding::Bound; 8]> = xs.iter().map(|&x| super::binding::Bound::FVar(self.fvar_id(x))).collect();
        let o = super::binding::BindingOpts { lambda: false, used_only: false, used_let_only: true, eta_reduce: false, generalize_nondep: true, mvar_bi: BI::Implicit };
        self.mk_binding_vars(&bounds, e, o, &[])
    }

    /// Eliminate dependencies of metavariables of `e` on `xs` (`elimMVarDeps`).
    pub fn elim_mvar_deps(&mut self, xs: &[u32], e: Expr) -> R<Expr> {
        let mut cache = self.take_map();
        let r = self.elim(xs, e, &mut cache);
        self.give_map(cache);
        r
    }
    pub(super) fn elim(&mut self, xs: &[u32], e: Expr, cache: &mut FxHashMap<Expr, Expr>) -> R<Expr> {
        if !self.st.has_mvar(e) {
            return Ok(e);
        }
        if let Some(&r) = cache.get(&e) {
            return Ok(r);
        }
        let r = match self.st.get(e) {
            E::Proj(s, i, x) => {
                let x2 = self.elim(xs, x, cache)?;
                self.st.mk(E::Proj(s, i, x2))
            }
            E::MData(kv, x) => {
                let x2 = self.elim(xs, x, cache)?;
                self.st.mk(E::MData(kv, x2))
            }
            E::Pi(x, bi, t, b) => {
                let t2 = self.elim(xs, t, cache)?;
                let b2 = self.elim(xs, b, cache)?;
                self.st.pi(x, bi, t2, b2)
            }
            E::Lam(x, bi, t, b) => {
                let t2 = self.elim(xs, t, cache)?;
                let b2 = self.elim(xs, b, cache)?;
                self.st.lam(x, bi, t2, b2)
            }
            E::Let(x, t, v, b, nd) => {
                let t2 = self.elim(xs, t, cache)?;
                let v2 = self.elim(xs, v, cache)?;
                let b2 = self.elim(xs, b, cache)?;
                self.st.mk(E::Let(x, t2, v2, b2, nd))
            }
            E::App(f, a) if !matches!(self.st.get(self.st.app_fn(e)), E::MVar(_)) => {
                // Only a metavariable head needs its arguments together for reversion. Visit the other
                // spines as shared subterms, so their prefixes use the traversal cache too.
                let f2 = self.elim(xs, f, cache)?;
                let a2 = self.elim(xs, a, cache)?;
                if f2 == f && a2 == a { e } else { self.st.app(f2, a2) }
            }
            E::App(..) | E::MVar(_) => {
                let (f, args) = self.st.app_args(e);
                self.elim_app(xs, f, &args, cache)?
            }
            _ => e,
        };
        cache.insert(e, r);
        Ok(r)
    }

    fn elim_app(&mut self, xs: &[u32], f: Expr, args: &[Expr], cache: &mut FxHashMap<Expr, Expr>) -> R<Expr> {
        if let E::MVar(m) = self.st.get(f) {
            if let Some(v) = self.assignment(m) {
                if matches!(self.st.get(v), E::Lam(..)) {
                    let args2: Vec<Expr> = args.iter().map(|&a| self.elim(xs, a, cache)).collect::<R<_>>()?;
                    let b = self.st.beta(v, &args2);
                    return self.elim(xs, b, cache);
                }
                // An assigned application is visited before applying the caller's arguments.
                return self.elim_app(xs, v, args, cache);
            }
            // A metavariable `mk_binding_vars` binds stays, to be abstracted.
            if self.mvars_to_abstract.contains(&m) {
                let args2: Vec<Expr> = args.iter().map(|&a| self.elim(xs, a, cache)).collect::<R<_>>()?;
                return Ok(self.st.apps(f, &args2));
            }
            return self.elim_mvar(xs, m, args, cache);
        }
        let f2 = self.elim(xs, f, cache)?;
        let args2: Vec<Expr> = args.iter().map(|&a| self.elim(xs, a, cache)).collect::<R<_>>()?;
        Ok(self.st.apps(f2, &args2))
    }

    fn elim_mvar(&mut self, xs: &[u32], m: u32, args: &[Expr], cache: &mut FxHashMap<Expr, Expr>) -> R<Expr> {
        let decl = self.mvars[m as usize].clone();
        let to_revert: Vec<u32> = xs.iter().filter_map(|&x| self.local_fvar(decl.lctx, x)).collect();
        let args2: Vec<Expr> = args.iter().map(|&a| self.elim(xs, a, cache)).collect::<R<_>>()?;
        let mv = self.st.mvar(m);
        if to_revert.is_empty() {
            return Ok(self.st.apps(mv, &args2));
        }
        let new_kind = if !self.is_assignable(m) { MKind::SyntheticOpaque } else { decl.kind };
        let to_revert = self.collect_forward_deps(decl.lctx, &to_revert);
        let new_lctx = self.ctx_erase(decl.lctx, &to_revert);
        // The new metavariable's type abstracts the reverted variables.
        let mut fresh = FxHashMap::default();
        let ty = self.elim(&to_revert, decl.ty, &mut fresh)?;
        let mut t = self.abstract_fvars_newer(ty, &to_revert);
        for i in (0..to_revert.len()).rev() {
            let vid = to_revert[i];
            let d = self.fvars[vid as usize].clone();
            let dt = self.st.head_beta(d.ty);
            let dt = self.elim(&to_revert, dt, &mut fresh)?;
            let dt = self.abstract_fvars_newer(dt, &to_revert[..i]);
            match d.val {
                // A `let` variable enters the type only when the type uses it (`usedLetOnly`).
                Some(_) if !d.nondep => {
                    if self.st.has_loose_bvar(t, 0) {
                        let v = self.fvar_val(vid).expect("let value");
                        let vv = self.elim(&to_revert, v, &mut fresh)?;
                        let vv = self.abstract_fvars_newer(vv, &to_revert[..i]);
                        let l = self.st.mk(E::Let(d.name, dt, vv, t, false));
                        t = if new_kind == MKind::SyntheticOpaque {
                            let l2 = self.st.lift_loose(l, 0, 1);
                            self.st.pi(d.name, BI::Default, dt, l2)
                        } else {
                            l
                        };
                    } else if new_kind == MKind::SyntheticOpaque {
                        t = self.st.pi(d.name, BI::Default, dt, t);
                    } else {
                        t = self.st.lower_loose(t, 1, 1);
                    }
                }
                Some(_) => t = self.st.pi(d.name, BI::Default, dt, t),
                None => t = self.st.pi(d.name, d.bi, dt, t),
            }
        }
        let nm = self.new_mvar_in(t, new_lctx, new_kind, Name::ANON);
        let n_id = match self.st.get(nm) {
            E::MVar(i) => i,
            _ => unreachable!(),
        };
        let mut result = nm;
        for &x in &to_revert {
            let d = &self.fvars[x as usize];
            if new_kind == MKind::SyntheticOpaque || d.val.is_none() || d.nondep {
                let fx = self.st.fvar(x);
                result = self.st.app(result, fx);
            }
        }
        let nscope = decl.num_scope_args + self.st.app_nargs(result) as u32;
        self.mvars[n_id as usize].num_scope_args = nscope;
        if decl.kind != MKind::SyntheticOpaque {
            self.assign(m, result);
        } else {
            let (pending, nested) = match self.dassign.get(&m) {
                Some(d) => (d.pending, d.fvars.clone()),
                None => (m, Vec::new()),
            };
            let mut fv = to_revert.clone();
            fv.extend(nested);
            self.assign_delayed(n_id, fv, pending);
        }
        Ok(self.st.apps(result, &args2))
    }

    /// `to_revert` extended by the later variables of `lctx` that depend on it.
    fn collect_forward_deps(&mut self, lctx: Ctx, to_revert: &[u32]) -> Vec<u32> {
        let all = self.ctx_fvars(lctx);
        let Some(start) = all.iter().position(|x| to_revert.contains(x)) else { return to_revert.to_vec() };
        let mut out: Vec<u32> = Vec::new();
        for &x in &all[start..] {
            if to_revert.contains(&x) {
                out.push(x);
                continue;
            }
            let d_ty = self.fvars[x as usize].ty;
            let mut dep = self.depends_on_any(d_ty, &out);
            if !dep && let Some(v) = self.fvar_val(x) {
                dep = self.depends_on_any(v, &out);
            }
            if dep {
                out.push(x);
            }
        }
        out
    }

    /// Whether `e` (with metavariables instantiated) mentions one of `xs`,
    /// directly or through an unassigned metavariable whose context has it.
    pub fn depends_on_any(&mut self, e: Expr, xs: &[u32]) -> bool {
        if xs.is_empty() {
            return false;
        }
        let e = self.instantiate_mvars(e);
        if !self.st.has_fvar(e) && !self.st.has_mvar(e) {
            return false;
        }
        let mut seen = self.take_set();
        let mut todo: smallvec::SmallVec<[Expr; 32]> = smallvec::smallvec![e];
        let mut found = false;
        while let Some(e) = todo.pop() {
            if (!self.st.has_fvar(e) && !self.st.has_mvar(e)) || !seen.insert(e) {
                continue;
            }
            match self.st.get(e) {
                E::FVar(x) => {
                    if self.st.fvar_pos(xs, x).is_some() {
                        found = true;
                        break;
                    }
                }
                E::MVar(m) => {
                    let c = self.mvars[m as usize].lctx;
                    if xs.iter().any(|&x| self.local_fvar(c, x).is_some()) {
                        return true;
                    }
                }
                E::App(f, a) => {
                    todo.push(f);
                    todo.push(a);
                }
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                    todo.push(t);
                    todo.push(b);
                }
                E::Let(_, t, v, b, _) => {
                    todo.push(t);
                    todo.push(v);
                    todo.push(b);
                }
                E::Proj(_, _, x) | E::MData(_, x) => todo.push(x),
                _ => {}
            }
        }
        self.give_set(seen);
        found
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Env, Store};
    use crate::level::LNode;

    #[test]
    fn instantiated_level_lists_follow_assignment_rollback() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let u = m.new_lmvar();
        let LNode::MVar(id) = m.st.lv.get(u) else { unreachable!() };
        let us = m.st.lv.list(&[u, u]);
        assert_eq!(m.instantiate_levels(us), us);
        let zero = crate::level::LevelStore::ZERO;
        let one = m.st.lv.succ(zero);
        for value in [zero, one] {
            let saved = m.save();
            m.lassign_set(id, value);
            let expected = m.st.lv.list(&[value, value]);
            assert_eq!(m.instantiate_levels(us), expected);
            assert_eq!(m.instantiate_levels(us), expected);
            m.restore(saved);
            assert_eq!(m.instantiate_levels(us), us);
        }
    }
}

/// Scope-aware cache for Pass 2 (`src/library/scope_cache.h`): caches `(Expr, depth) -> Expr`
/// across nested delayed-assignment substitutions, lazily rewinding popped or re-entered scopes
/// and tracking the maximum contributing scope (`result_scope`).
struct ScopeCache {
    /// Active (top-of-stack) entry per `(e, depth)`, kept flat (24 bytes) for the common single-scope case.
    map: FxHashMap<(Expr, u32), ScopeEntry>,
    /// Lower stack entries for keys visited across multiple nested scopes simultaneously.
    overflow: FxHashMap<(Expr, u32), Vec<ScopeEntry>>,
    /// Persistent parent-linked generation nodes: `(gen, parent_idx)` with `u32::MAX` for root.
    gen_arena: Vec<(u32, u32)>,
    /// Active generation index at each scope level `0..=scope`, for O(1) ancestor checks.
    active_gens: Vec<u32>,
    /// Minimum `fvar_lower_bound` of fvars added at each scope level `0..=scope` (`u32::MAX` at level 0).
    scope_min_fvar: Vec<u32>,
    cur_gen_idx: u32,
    gen_counter: u32,
    scope: u32,
}

#[derive(Clone, Copy)]
struct ScopeEntry {
    result: Expr,
    scope_level: u32,
    gen_idx: u32,
    result_scope: u32,
}

impl Default for ScopeCache {
    fn default() -> Self {
        Self::new()
    }
}

impl ScopeCache {
    fn new() -> Self {
        ScopeCache {
            map: FxHashMap::default(),
            overflow: FxHashMap::default(),
            gen_arena: vec![(0, u32::MAX)],
            active_gens: vec![0],
            scope_min_fvar: vec![u32::MAX],
            cur_gen_idx: 0,
            gen_counter: 0,
            scope: 0,
        }
    }
    fn clear(&mut self) {
        crate::shared::clear_map(&mut self.map);
        crate::shared::clear_map(&mut self.overflow);
        self.gen_arena.clear();
        self.gen_arena.push((0, u32::MAX));
        self.active_gens.clear();
        self.active_gens.push(0);
        self.scope_min_fvar.clear();
        self.scope_min_fvar.push(u32::MAX);
        self.cur_gen_idx = 0;
        self.gen_counter = 0;
        self.scope = 0;
    }
    #[inline(always)]
    fn scope(&self) -> u32 {
        self.scope
    }
    fn push(&mut self) {
        self.scope += 1;
        self.gen_counter += 1;
        let idx = self.gen_arena.len() as u32;
        self.gen_arena.push((self.gen_counter, self.cur_gen_idx));
        self.active_gens.push(idx);
        self.scope_min_fvar.push(u32::MAX);
        self.cur_gen_idx = idx;
    }
    #[inline(always)]
    fn record_scope_fvar_bound(&mut self, bound: u32) {
        let slot = &mut self.scope_min_fvar[self.scope as usize];
        if bound < *slot {
            *slot = bound;
        }
    }
    fn pop(&mut self) {
        self.scope -= 1;
        self.active_gens.pop();
        self.scope_min_fvar.pop();
        self.cur_gen_idx = self.gen_arena[self.cur_gen_idx as usize].1;
    }
    /// Rewind a single entry to the current scope lineage; returns `false` if the entry is stale.
    fn rewind_entry(gen_arena: &[(u32, u32)], active_gens: &[u32], scope: u32, top: &mut ScopeEntry) -> bool {
        if top.result_scope > scope {
            return false;
        }
        while top.scope_level > scope {
            top.gen_idx = gen_arena[top.gen_idx as usize].1;
            top.scope_level -= 1;
        }
        if top.gen_idx == active_gens[top.scope_level as usize] {
            return true;
        }
        let mut entry_node = top.gen_idx;
        let mut level = top.scope_level;
        while level > top.result_scope {
            entry_node = gen_arena[entry_node as usize].1;
            level -= 1;
            if entry_node == active_gens[level as usize] {
                top.scope_level = level;
                top.gen_idx = entry_node;
                return true;
            }
        }
        false
    }
    #[inline]
    fn no_fvar_added_after(scope_min_fvar: &[u32], scope: u32, level: u32, e_bound: u32) -> bool {
        let slice = &scope_min_fvar[(level as usize + 1)..=scope as usize];
        for &b in slice.iter().rev() {
            if b <= e_bound {
                return false;
            }
        }
        true
    }
    #[inline]
    fn lookup(&mut self, key: (Expr, u32), result_scope: &mut u32, can_inherit: bool, e_bound: u32) -> Option<Expr> {
        let top = self.map.get_mut(&key)?;
        if top.gen_idx == self.cur_gen_idx {
            *result_scope = (*result_scope).max(top.result_scope);
            return Some(top.result);
        }
        if top.scope_level < self.scope {
            if can_inherit
                && top.gen_idx == self.active_gens[top.scope_level as usize]
                && Self::no_fvar_added_after(&self.scope_min_fvar, self.scope, top.scope_level, e_bound)
            {
                *result_scope = (*result_scope).max(top.result_scope);
                return Some(top.result);
            }
            return None;
        }
        if Self::rewind_entry(&self.gen_arena, &self.active_gens, self.scope, top) {
            return (top.scope_level == self.scope).then(|| {
                *result_scope = (*result_scope).max(top.result_scope);
                top.result
            });
        }
        self.lookup_pop_overflow(key, result_scope)
    }
    #[cold]
    fn lookup_pop_overflow(&mut self, key: (Expr, u32), result_scope: &mut u32) -> Option<Expr> {
        if let Some(rest) = self.overflow.get_mut(&key) {
            while let Some(mut cand) = rest.pop() {
                if Self::rewind_entry(&self.gen_arena, &self.active_gens, self.scope, &mut cand) {
                    if rest.is_empty() {
                        self.overflow.remove(&key);
                    }
                    let hit = (cand.scope_level == self.scope).then(|| {
                        *result_scope = (*result_scope).max(cand.result_scope);
                        cand.result
                    });
                    self.map.insert(key, cand);
                    return hit;
                }
            }
            self.overflow.remove(&key);
        }
        self.map.remove(&key);
        None
    }
    #[inline]
    fn insert(&mut self, key: (Expr, u32), result: Expr, result_scope: u32) -> Expr {
        use std::collections::hash_map::Entry;
        match self.map.entry(key) {
            Entry::Vacant(v) => {
                v.insert(ScopeEntry {
                    result,
                    scope_level: self.scope,
                    gen_idx: self.cur_gen_idx,
                    result_scope,
                });
                result
            }
            Entry::Occupied(mut o) => Self::insert_occupied(
                &self.gen_arena, &self.active_gens, self.cur_gen_idx, self.scope, &mut self.overflow,
                key, o.get_mut(), result, result_scope,
            ),
        }
    }
    #[cold]
    #[allow(clippy::too_many_arguments)]
    fn insert_occupied(
        gen_arena: &[(u32, u32)], active_gens: &[u32], cur_gen_idx: u32, scope: u32,
        overflow: &mut FxHashMap<(Expr, u32), Vec<ScopeEntry>>,
        key: (Expr, u32), top: &mut ScopeEntry, result: Expr, result_scope: u32,
    ) -> Expr {
        let mut alive = top.gen_idx == cur_gen_idx
            || Self::rewind_entry(gen_arena, active_gens, scope, top);
        if !alive {
            if let Some(rest) = overflow.get_mut(&key) {
                while let Some(mut cand) = rest.pop() {
                    if Self::rewind_entry(gen_arena, active_gens, scope, &mut cand) {
                        *top = cand;
                        alive = true;
                        break;
                    }
                }
                if rest.is_empty() {
                    overflow.remove(&key);
                }
            }
        }
        let shared = if alive && top.result_scope == result_scope { top.result } else { result };
        let new_entry = ScopeEntry {
            result: shared,
            scope_level: scope,
            gen_idx: cur_gen_idx,
            result_scope,
        };
        if !alive || top.scope_level >= result_scope {
            if let Some(rest) = overflow.get_mut(&key) {
                while rest.last().is_some_and(|e| e.scope_level >= result_scope) {
                    rest.pop();
                }
                if rest.is_empty() {
                    overflow.remove(&key);
                }
            }
            *top = new_entry;
        } else {
            let prev = *top;
            *top = new_entry;
            overflow.entry(key).or_default().push(prev);
        }
        shared
    }
}

/// Pass-lifetime lift cache with origin redirect (`lift_fn` in `src/library/instantiate_mvars.cpp`).
#[derive(Default)]
struct LiftCache {
    cache: FxHashMap<(Expr, u32, u32), Expr>,
    origin: FxHashMap<Expr, (Expr, u32)>,
}

impl LiftCache {
    fn clear(&mut self) {
        crate::shared::clear_map(&mut self.cache);
        crate::shared::clear_map(&mut self.origin);
    }
    fn lift(&mut self, st: &mut crate::env::Store, e: Expr, amount: u32) -> Expr {
        if amount == 0 {
            return e;
        }
        self.apply(st, e, 0, amount)
    }
    fn apply(&mut self, st: &mut crate::env::Store, e: Expr, cutoff: u32, amount: u32) -> Expr {
        if cutoff >= st.ex.lbr(e) {
            return e;
        }
        if let E::BVar(i) = st.get(e) {
            return st.bvar(i + amount);
        }
        if let Some(&(orig, orig_amt)) = self.origin.get(&e)
            && cutoff <= orig_amt
        {
            return self.apply(st, orig, 0, orig_amt + amount);
        }
        let key = (e, cutoff, amount);
        if let Some(&r) = self.cache.get(&key) {
            return r;
        }
        let r = match st.get(e) {
            E::MData(kv, x) => {
                let x2 = self.apply(st, x, cutoff, amount);
                if x2 == x { e } else { st.mk(E::MData(kv, x2)) }
            }
            E::Proj(s, i, x) => {
                let x2 = self.apply(st, x, cutoff, amount);
                if x2 == x { e } else { st.mk(E::Proj(s, i, x2)) }
            }
            E::App(f, a) => {
                let f2 = self.apply(st, f, cutoff, amount);
                let a2 = self.apply(st, a, cutoff, amount);
                if f2 == f && a2 == a { e } else { st.app(f2, a2) }
            }
            E::Lam(x, bi, t, b) => {
                let t2 = self.apply(st, t, cutoff, amount);
                let b2 = self.apply(st, b, cutoff + 1, amount);
                if t2 == t && b2 == b { e } else { st.lam(x, bi, t2, b2) }
            }
            E::Pi(x, bi, t, b) => {
                let t2 = self.apply(st, t, cutoff, amount);
                let b2 = self.apply(st, b, cutoff + 1, amount);
                if t2 == t && b2 == b { e } else { st.pi(x, bi, t2, b2) }
            }
            E::Let(x, t, v, b, nd) => {
                let t2 = self.apply(st, t, cutoff, amount);
                let v2 = self.apply(st, v, cutoff, amount);
                let b2 = self.apply(st, b, cutoff + 1, amount);
                if t2 == t && v2 == v && b2 == b { e } else { st.mk(E::Let(x, t2, v2, b2, nd)) }
            }
            _ => e,
        };
        self.cache.insert(key, r);
        if cutoff == 0 {
            self.origin.insert(r, (e, amount));
        }
        r
    }
}

#[derive(Clone, Copy)]
struct FVarSubstEntry {
    depth: u32,
    scope: u32,
    value: Expr,
}

#[derive(Default)]
struct Pass2Buffers {
    fvar_subst: FxHashMap<u32, FVarSubstEntry>,
    outer_cache: FxHashMap<Expr, Expr>,
    cache: ScopeCache,
    lift: LiftCache,
    already_normalized: FxHashSet<u32>,
    resolvable_expr: FxHashMap<Expr, bool>,
    /// `0` = in-progress (cycle guard), `1` = resolvable, `2` = not resolvable.
    resolvable_pending: FxHashMap<u32, u8>,
}

impl Pass2Buffers {
    fn clear(&mut self) {
        crate::shared::clear_map(&mut self.fvar_subst);
        crate::shared::clear_map(&mut self.outer_cache);
        self.cache.clear();
        self.lift.clear();
        crate::shared::clear_set(&mut self.already_normalized);
        crate::shared::clear_map(&mut self.resolvable_expr);
        crate::shared::clear_map(&mut self.resolvable_pending);
    }
}

struct DelayedPass2<'a> {
    m: &'a mut Meta,
    buf: &'a mut Pass2Buffers,
    /// Number of active `fvar_subst` entries whose replacement value contains loose bound variables (`lbr > 0`).
    /// When `0`, `lookup_fvar` never lifts, so inner-mode results are independent of `self.depth`.
    open_subst_count: u32,
    /// Lower bound on `Expr.0` of every FVar currently in `fvar_subst` (valid when `fvar_alias` is empty).
    min_fvar_bound: u32,
    depth: u32,
    result_scope: u32,
}

impl<'a> DelayedPass2<'a> {
    fn new(m: &'a mut Meta, buf: &'a mut Pass2Buffers) -> Self {
        DelayedPass2 {
            m,
            buf,
            open_subst_count: 0,
            min_fvar_bound: u32::MAX,
            depth: 0,
            result_scope: 0,
        }
    }
    #[inline]
    fn in_outer_mode(&self) -> bool {
        self.buf.fvar_subst.is_empty()
    }
    #[inline]
    fn fvar_key(&self, x: u32) -> u32 {
        if self.m.st.fvar_alias.is_empty() { x } else { self.m.st.fvar_root(x) }
    }
    fn is_resolvable_pending(&mut self, pending: u32) -> bool {
        if let Some(&st) = self.buf.resolvable_pending.get(&pending) {
            return st == 1;
        }
        self.buf.resolvable_pending.insert(pending, 0);
        let Some(v) = self.m.assignment(pending) else {
            self.buf.resolvable_pending.insert(pending, 2);
            return false;
        };
        let ok = self.is_resolvable_expr(v);
        self.buf.resolvable_pending.insert(pending, if ok { 1 } else { 2 });
        ok
    }
    fn is_resolvable_expr(&mut self, e: Expr) -> bool {
        if !self.m.st.ex.has_mvar(e) {
            return true;
        }
        crate::units::unit(crate::units::Path::Traverse);
        if let Some(&r) = self.buf.resolvable_expr.get(&e) {
            return r;
        }
        let r = self.is_resolvable_expr_core(e);
        self.buf.resolvable_expr.insert(e, r);
        r
    }
    fn is_resolvable_expr_core(&mut self, e: Expr) -> bool {
        match self.m.st.get(e) {
            E::MVar(_) => false,
            E::App(f, a) => {
                let head = self.m.st.app_fn(e);
                if let E::MVar(mid) = self.m.st.get(head) {
                    let Some((fvars_len, pending)) = self.m.dassign.get(&mid).map(|d| (d.fvars.len(), d.pending)) else {
                        return false;
                    };
                    let (_, args) = self.m.st.app_args(e);
                    if fvars_len > args.len() {
                        return false;
                    }
                    if !self.is_resolvable_pending(pending) {
                        return false;
                    }
                    for arg in args {
                        if !self.is_resolvable_expr(arg) {
                            return false;
                        }
                    }
                    return true;
                }
                self.is_resolvable_expr(f) && self.is_resolvable_expr(a)
            }
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => self.is_resolvable_expr(t) && self.is_resolvable_expr(b),
            E::Let(_, t, v, b, _) => {
                self.is_resolvable_expr(t) && self.is_resolvable_expr(v) && self.is_resolvable_expr(b)
            }
            E::MData(_, x) | E::Proj(_, _, x) => self.is_resolvable_expr(x),
            _ => true,
        }
    }
    fn lookup_fvar(&mut self, x: u32) -> Option<Expr> {
        let key = self.fvar_key(x);
        let entry = *self.buf.fvar_subst.get(&key)?;
        self.result_scope = self.result_scope.max(entry.scope);
        let d = self.depth - entry.depth;
        if d == 0 {
            Some(entry.value)
        } else {
            Some(self.buf.lift.lift(&mut self.m.st, entry.value, d))
        }
    }
    /// Outer mode: normalize and write back direct MVar assignments (so downstream code like
    /// `MutualDef.mkInitialUsedFVarsMap` observes resolved inner delayed MVars on stored
    /// assignments of non-resolvable outer delayed MVars).
    /// Inner mode: no write-back (results contain fvar-substituted terms).
    fn get_assignment(&mut self, mid: u32) -> Option<Expr> {
        let a = self.m.assignment(mid)?;
        if self.in_outer_mode() {
            if !self.buf.already_normalized.insert(mid) {
                return Some(a);
            }
            let a_new = self.visit(a);
            if a_new != a {
                let a_new = self.m.fvars_in_context(self.m.mdecl(mid).lctx, a_new);
                self.m.reassign_pub(mid, a_new);
                return Some(a_new);
            }
            Some(a)
        } else {
            Some(self.visit(a))
        }
    }
    fn visit_delayed(&mut self, fvars: &[u32], pending: u32, args: &[Expr]) -> Expr {
        let visited_args: SmallVec<[Expr; 8]> = args.iter().map(|&a| self.visit(a)).collect();
        let fvar_count = fvars.len();

        let mut pushed_scope = false;
        let saved_min_fvar_bound = self.min_fvar_bound;
        let saved_open_subst_count = self.open_subst_count;
        let mut saved_entries: SmallVec<[(u32, Option<FVarSubstEntry>); 8]> = SmallVec::new();
        let no_alias = self.m.st.fvar_alias.is_empty();
        for (i, &fv) in fvars.iter().enumerate() {
            let key = if no_alias { fv } else { self.m.st.fvar_root(fv) };
            let val = visited_args[i];
            match self.buf.fvar_subst.get(&key) {
                None => {
                    if no_alias && matches!(self.m.st.get(val), E::FVar(v) if v == fv) {
                        continue;
                    }
                }
                Some(&prev) => {
                    if prev.value == val && (self.m.st.ex.lbr(val) == 0 || prev.depth == self.depth) {
                        continue;
                    }
                }
            }
            if !pushed_scope {
                self.buf.cache.push();
                pushed_scope = true;
            }
            let cur_scope = self.buf.cache.scope();
            let b = self.m.st.fvar_lower_bound(key);
            let b_eff = if b == u32::MAX { 0 } else { b };
            self.min_fvar_bound = self.min_fvar_bound.min(b_eff);
            self.buf.cache.record_scope_fvar_bound(b_eff);
            let new_open = self.m.st.ex.lbr(val) > 0;
            let old = self.buf.fvar_subst.insert(key, FVarSubstEntry { depth: self.depth, scope: cur_scope, value: val });
            let old_open = old.is_some_and(|prev| self.m.st.ex.lbr(prev.value) > 0);
            if new_open && !old_open {
                self.open_subst_count += 1;
            } else if !new_open && old_open {
                self.open_subst_count -= 1;
            }
            saved_entries.push((key, old));
        }

        // Read `pending`'s direct assignment without write-back (inner mode).
        let pending_val = self.m.assignment(pending).expect("resolvable pending mvar must be assigned");
        let val_new = self.visit(pending_val);

        if pushed_scope {
            self.buf.cache.pop();
            self.min_fvar_bound = saved_min_fvar_bound;
            self.open_subst_count = saved_open_subst_count;
            self.result_scope = self.result_scope.min(self.buf.cache.scope());

            for (key, old) in saved_entries.into_iter().rev() {
                match old {
                    Some(prev) => { self.buf.fvar_subst.insert(key, prev); }
                    None => { self.buf.fvar_subst.remove(&key); }
                }
            }
        }

        if visited_args.len() > fvar_count {
            self.m.st.beta_zeta(val_new, &visited_args[fvar_count..])
        } else {
            val_new
        }
    }
    #[inline(always)]
    fn can_prune(&self, e: Expr) -> bool {
        if self.m.st.ex.has_mvar(e) {
            return false;
        }
        if self.in_outer_mode() || !self.m.st.ex.has_fvar(e) {
            return true;
        }
        if self.m.st.fvar_alias.is_empty() {
            if e.0 < self.min_fvar_bound {
                return true;
            }
            if let Some(b) = self.m.fvbound.get(e) && b < self.min_fvar_bound {
                return true;
            }
        }
        false
    }
    fn visit_app(&mut self, e: Expr, f: Expr, a: Expr) -> Expr {
        let head = self.m.st.app_fn(e);
        if let E::MVar(mid) = self.m.st.get(head)
            && let Some(d) = self.m.dassign.get(&mid).cloned()
        {
            let (_, args) = self.m.st.app_args(e);
            if d.fvars.len() <= args.len() {
                if self.is_resolvable_pending(d.pending) {
                    return self.visit_delayed(&d.fvars, d.pending, &args);
                }
                // Non-resolvable delayed MVar (outer mode): normalize pending value with write-back.
                debug_assert!(self.in_outer_mode());
                let _ = self.get_assignment(d.pending);
            }
        }
        let new_f = self.visit_in::<true>(f);
        let new_a = self.visit_in::<false>(a);
        if new_f == f && new_a == a { e } else { self.m.st.app(new_f, new_a) }
    }
    #[inline]
    fn visit(&mut self, e: Expr) -> Expr {
        self.visit_in::<false>(e)
    }
    fn visit_in<const NON_MVAR_HEAD: bool>(&mut self, e: Expr) -> Expr {
        if self.can_prune(e) {
            return e;
        }
        crate::units::unit(crate::units::Path::Traverse);
        let outer = self.in_outer_mode();
        let cache_depth = if self.open_subst_count == 0 { 0 } else { self.depth };
        if outer {
            if let Some(&r) = self.buf.outer_cache.get(&e) {
                return r;
            }
            if let Some((v, ep, uep, _)) = self.m.imv_memo.get(e.0)
                && uep == self.m.undo_epoch
                && (ep == self.m.assign_epoch || !self.m.st.ex.has_any_mvar(Expr(v)))
            {
                let r = Expr(v);
                self.buf.outer_cache.insert(e, r);
                return r;
            }
        } else {
            if self.m.st.ex.has_mvar(e)
                && let Some((v, ep, uep, _)) = self.m.imv_memo.get(e.0)
                && uep == self.m.undo_epoch
                && (ep == self.m.assign_epoch || !self.m.st.ex.has_any_mvar(Expr(v)))
                && !self.m.st.ex.has_mvar(Expr(v))
            {
                return self.visit_in::<false>(Expr(v));
            }
            let can_inherit = !self.m.st.ex.has_mvar(e) && self.m.st.fvar_alias.is_empty();
            let e_bound = if can_inherit {
                self.m.fvbound.get(e).map_or(e.0, |b| b.min(e.0))
            } else {
                u32::MAX
            };
            if let Some(r) = self.buf.cache.lookup((e, cache_depth), &mut self.result_scope, can_inherit, e_bound) {
                return r;
            }
        }
        let saved_result_scope = self.result_scope;
        self.result_scope = 0;

        let r = match self.m.st.get(e) {
            E::FVar(x) => {
                let r = self.lookup_fvar(x).unwrap_or(e);
                self.result_scope = saved_result_scope.max(self.result_scope);
                return r;
            }
            E::MVar(_) => {
                self.result_scope = saved_result_scope.max(self.result_scope);
                return e;
            }
            E::MData(kv, x) => {
                let x2 = self.visit(x);
                if x2 == x { e } else { self.m.st.mk(E::MData(kv, x2)) }
            }
            E::Proj(s, i, x) => {
                let x2 = self.visit(x);
                if x2 == x { e } else { self.m.st.mk(E::Proj(s, i, x2)) }
            }
            E::App(f, a) if NON_MVAR_HEAD || !self.m.st.ex.has_mvar(f) => {
                let new_f = self.visit_in::<true>(f);
                let new_a = self.visit_in::<false>(a);
                if new_f == f && new_a == a { e } else { self.m.st.app(new_f, new_a) }
            }
            E::App(f, a) => self.visit_app(e, f, a),
            E::Lam(x, bi, t, b) => {
                let t2 = self.visit(t);
                self.depth += 1;
                let b2 = self.visit(b);
                self.depth -= 1;
                if t2 == t && b2 == b { e } else { self.m.st.lam(x, bi, t2, b2) }
            }
            E::Pi(x, bi, t, b) => {
                let t2 = self.visit(t);
                self.depth += 1;
                let b2 = self.visit(b);
                self.depth -= 1;
                if t2 == t && b2 == b { e } else { self.m.st.pi(x, bi, t2, b2) }
            }
            E::Let(x, t, v, b, nd) => {
                let t2 = self.visit(t);
                let v2 = self.visit(v);
                self.depth += 1;
                let b2 = self.visit(b);
                self.depth -= 1;
                if t2 == t && v2 == v && b2 == b { e } else { self.m.st.mk(E::Let(x, t2, v2, b2, nd)) }
            }
            _ => e,
        };
        if outer {
            self.buf.outer_cache.insert(e, r);
            self.m.imv_memo.put(e.0, r.0, self.m.assign_epoch, self.m.undo_epoch, true);
            self.result_scope = saved_result_scope;
            r
        } else {
            if self.result_scope == 0 && self.m.st.ex.has_mvar(e) {
                self.buf.outer_cache.insert(e, r);
                self.m.imv_memo.put(e.0, r.0, self.m.assign_epoch, self.m.undo_epoch, true);
            }
            let r = self.buf.cache.insert((e, cache_depth), r, self.result_scope);
            self.result_scope = saved_result_scope.max(self.result_scope);
            r
        }
    }
}
