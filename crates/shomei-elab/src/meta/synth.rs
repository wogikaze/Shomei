//! Type class instance synthesis by tabled resolution (Lean's `SynthInstance.lean`).
use super::{Ex, MKind, Meta, R, Saved, Snap, Transparency as T, msg_data::MsgData, trace::Class};
use crate::expr::{E, Expr, BI};
use crate::level::{LNode, Level};
use crate::name::Name;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;
use std::sync::Arc;


#[derive(Clone)]
pub struct Cached {
    pub expr: Expr,
    pub num_mvars: u32,
    pub lparams: Vec<Name>,
}

/// Key shared by `synthInstance` and cross-search canonical subgoal caches.
pub type SynthKey = (u64, Vec<u32>, Expr, u32, u64);

/// `synthInstance` answers (Lean's `SynthInstanceCache`).
pub type Answers = FxHashMap<SynthKey, Option<Cached>>;

#[derive(Default)]
pub struct State {
    /// Declaration-local answers keyed by the instance view, goal, context, options, and export visibility.
    pub cache: Answers,
    /// Declaration-local canonical answers for mvar-free tabled subgoals reused across searches.
    subgoal_cache: FxHashMap<SynthKey, CachedSubgoal>,
    /// The instance view answers are found in: the module's, then each change of its instances, their reducibility or
    /// the instance scope, chained (`change_view`). Going back to an earlier view (`restore_entries`) finds its
    /// answers again, and an instance Lean code adds is a view of its own, as Lean's `modifyEnv` drops the
    /// `synthInstance` cache.
    pub view: u64,
    pub pending_depth: u32,
    /// Searches started (`synth_core` calls), counted to tell whether a search ran others inside it.
    searches: u64,
    alpha_keys: super::termcache::ShapeKeys<true>,
    has_binder: FxHashMap<Expr, bool>,
    /// The candidate caches of one instance scope, one per environment view (index: `Meta::exporting`), so
    /// switching the view and back keeps both.
    scopes: [ScopeCaches; 2],
}

#[derive(Default)]
struct ScopeCaches {
    /// The global candidates of a class applied to unassigned metavariables only (every instance of the class, in
    /// trying order), by class and number of arguments.
    star_insts: FxHashMap<((Name, usize), bool), Arc<(Vec<Cand>, bool)>>,
    /// The global candidates of an instantiated goal, by the goal and the reduction settings retrieval reduces it
    /// under (`defeq_config_key`, smart unfolding): instance search treats metavariables as wildcards, and whether a
    /// let-bound free variable unfolds depends on `zetaDelta`.
    goal_insts: FxHashMap<(Expr, bool, u64, bool), Arc<(Vec<Cand>, bool)>>,
}

impl State {
    /// Clear declaration-local synthesis and subgoal answer caches.
    pub fn clear_answers(&mut self) {
        self.cache.clear();
        self.subgoal_cache.clear();
    }

    /// A new instance scope: both views' candidate caches cleared.
    pub fn clear_scope_caches(&mut self) {
        for scope in &mut self.scopes {
            scope.star_insts.clear();
            scope.goal_insts.clear();
        }
    }

    /// The caches of the environment view `exporting`.
    fn scope(&mut self, exporting: bool) -> &mut ScopeCaches {
        &mut self.scopes[exporting as usize]
    }
    /// The instance view after `change` to the current one.
    pub fn change_view(&mut self, change: impl std::hash::Hash) {
        use std::hash::{Hash, Hasher};
        let mut h = std::hash::DefaultHasher::new();
        (self.view, change).hash(&mut h);
        self.view = h.finish();
    }
}

#[derive(Clone)]
pub(crate) struct Cand {
    pub(crate) val: CandVal,
    pub(crate) synth_order: SmallVec<[u32; 6]>,
}

/// An instance candidate: a constant (with its number of universe parameters) or a local instance.
#[derive(Clone, Copy)]
pub(crate) enum CandVal {
    Const(Name, usize),
    FVar(u32),
}

struct CandList {
    globals: Arc<(Vec<Cand>, bool)>,
    global_len: usize,
    locals: SmallVec<[Cand; 4]>,
}

impl CandList {
    #[inline]
    fn is_empty(&self) -> bool {
        self.locals.is_empty() && self.global_len == 0
    }
    #[inline]
    fn len(&self) -> usize {
        self.global_len + self.locals.len()
    }
    #[inline]
    fn pop(&mut self) -> Option<Cand> {
        if let Some(c) = self.locals.pop() {
            return Some(c);
        }
        if self.global_len > 0 {
            self.global_len -= 1;
            return Some(self.globals.0[self.global_len].clone());
        }
        None
    }
    fn iter(&self) -> impl Iterator<Item = &Cand> {
        self.globals.0[..self.global_len].iter().chain(self.locals.iter())
    }
    fn into_vec(self) -> Vec<Cand> {
        let mut out = self.globals.0[..self.global_len].to_vec();
        out.extend(self.locals);
        out
    }
}

struct GNode {
    mvar: Expr,
    key: Expr,
    snap: Snap,
    insts: CandList,
    /// Pre-allocated universe metavariables when tracing is enabled; empty when allocated lazily in `tc_generate`.
    levels: Vec<SmallVec<[Level; 8]>>,
    type_has_mvars: bool,
    /// The generators with no instances left directly below this one, which Lean keeps on its stack until it pops
    /// each in a step of its own: only their number is kept.
    pops_below: u32,
}

#[derive(Clone)]
struct CNode {
    mvar: Expr,
    key: Expr,
    snap: Snap,
    subgoals: Vec<Expr>,
    size: u32,
}

enum Waiter {
    Root,
    Consumer(CNode),
}

#[derive(Clone)]
struct Answer {
    res: Cached,
    ty: Expr,
    /// `ty` up to binder names and annotations (Lean's `Expr` equality), which `isNewAnswer` compares.
    key: Expr,
    size: u32,
}

#[derive(Clone)]
struct CachedSubgoal {
    ans: Option<Arc<Answer>>,
    /// Exact table keys touched strictly inside this goal's subtree, when at most 4 and safe for subgoal reuse.
    touched: Option<SmallVec<[Expr; 4]>>,
    /// Canonical class-head bitmask of table keys touched strictly inside this goal's subtree, or `u64::MAX` when
    /// the entry is valid only for top-level searches (multi-answer subtree, live child generator, or pending resumes).
    subtree_classes: u64,
}

struct RootSummary {
    ans: Option<Arc<Answer>>,
    size: u32,
    touched: Option<SmallVec<[Expr; 4]>>,
    subtree_classes: u64,
}

impl RootSummary {
    fn top_level_only(size: u32) -> Self {
        Self { ans: None, size, touched: None, subtree_classes: u64::MAX }
    }
}

struct Entry {
    waiters: Vec<Waiter>,
    answers: Vec<Arc<Answer>>,
    subgoal_cache_key: Option<SynthKey>,
    subgoal_xkey: Option<super::xcache::XKey>,
    parent: Option<Expr>,
    gstack_base: usize,
    tainted: bool,
    had_multi_answer: bool,
    touched: SmallVec<[Expr; 4]>,
    touched_overflow: bool,
    subtree_classes: u64,
}

impl Entry {
    fn open(
        waiter: Waiter,
        subgoal_cache_key: Option<SynthKey>,
        subgoal_xkey: Option<super::xcache::XKey>,
        parent: Option<Expr>,
        gstack_base: usize,
    ) -> Self {
        Self {
            waiters: vec![waiter],
            answers: Vec::new(),
            subgoal_cache_key,
            subgoal_xkey,
            parent,
            gstack_base,
            tainted: false,
            had_multi_answer: false,
            touched: SmallVec::new(),
            touched_overflow: false,
            subtree_classes: 0,
        }
    }

    fn cached(
        waiter: Waiter,
        ans: Option<Arc<Answer>>,
        parent: Option<Expr>,
        gstack_base: usize,
        touched: Option<SmallVec<[Expr; 4]>>,
        subtree_classes: u64,
    ) -> Self {
        let touched_overflow = touched.is_none() && subtree_classes != 0;
        Self {
            waiters: vec![waiter],
            answers: ans.into_iter().collect(),
            subgoal_cache_key: None,
            subgoal_xkey: None,
            parent,
            gstack_base,
            tainted: false,
            had_multi_answer: false,
            touched: touched.unwrap_or_default(),
            touched_overflow,
            subtree_classes,
        }
    }
}

struct Search {
    base: Saved,
    base_fvars: usize,
    start_searches: u64,
    hit_max_size: bool,
    result: Option<Cached>,
    result_summary: RootSummary,
    gstack: Vec<GNode>,
    /// The generators with no instances left above the top of `gstack` (see [`GNode::pops_below`]).
    pops_top: u32,
    rstack: Vec<(CNode, Arc<Answer>)>,
    table: FxHashMap<Expr, Entry>,
    table_classes: u64,
}

/// Placeholder free variables `_tc.i` in table keys.
pub(crate) const TC_FVAR_BASE: u32 = 0xF000_0000;

fn trace_result(result: Option<Expr>) -> MsgData {
    result.map_or_else(|| "<not-available>".into(), MsgData::Expr)
}

impl Meta {
    /// `synthInstance?`: an instance of the class `ty`, if one is found.
    pub fn synth_instance(&mut self, ty: Expr) -> R<Option<Expr>> {
        let _clock = crate::clock::enter(crate::clock::Work::Instances);
        self.sync_reducibility();
        let eta_saved = (!self.eta_struct).then(|| self.enter_eta_struct(true));
        let zeta_saved = (!self.zeta_delta).then(|| {
            let set = self.zeta_delta_set.clone();
            self.enter_zeta_delta(true, set)
        });
        let old_cfg = std::mem::replace(&mut self.cfg, super::defeq::Cfg {
            stuck_ex: true,
            fo_approx: true,
            ctx_approx: true,
            const_approx: false,
            univ_approx: false,
            in_tc: true,
            ..Default::default()
        });
        let old_t = std::mem::replace(&mut self.transparency, T::Instances);
        let i0 = if self.trace_tc_stats { crate::instr::count() } else { 0 };
        let r = self.trace_action(Class::Synth, |me| me.synth_core(ty), |me, result| {
            (me.instantiate_mvars(ty).into(), matches!(result, Ok(Some(_))))
        });
        if self.trace_tc_stats {
            let ok = matches!(r, Ok(Some(_)));
            eprintln!("TCSTAT {} {} {} {}", self.depth, crate::instr::count() - i0, ok, crate::pp::pp(self, ty, 4).chars().take(200).collect::<String>().replace('\n', " "));
        }
        self.cfg = old_cfg;
        self.transparency = old_t;
        if let Some(s) = zeta_saved { self.exit_zeta_delta(s); }
        if let Some(s) = eta_saved { self.exit_eta_struct(s); }
        r
    }

    /// The options and export visibility an answer depends on, and the `zetaDeltaSet` it was found under: Lean runs
    /// a nonempty set on fresh caches (`withFreshCache`), whose answers stay inside. The set enters as a hash of its
    /// sorted variables, above the flags' bits.
    pub(crate) fn synth_cache_flags(&self) -> u64 {
        let flags = u64::from(self.opts.synth_options_key()) << 1 | u64::from(self.public_scope());
        if self.zeta_delta_set.is_empty() {
            return flags;
        }
        let mut set: Vec<u32> = self.zeta_delta_set.iter().copied().collect();
        set.sort_unstable();
        let mut h = rustc_hash::FxHasher::default();
        std::hash::Hash::hash(&set, &mut h);
        flags | (std::hash::Hasher::finish(&h) | 1) << 17
    }

    fn synth_core(&mut self, ty: Expr) -> R<Option<Expr>> {
        self.synth.searches += 1;
        let ty = self.instantiate_mvars(ty);
        let (ty, key_ty, has_outs) = self.tc_preprocess(ty)?;
        // The read set: the class asked for, whether the answer is searched for or taken from an earlier search.
        {
            let mut head = key_ty;
            while let E::Pi(_, _, _, b) | E::Let(_, _, _, b, _) | E::MData(_, b) = self.st.get(head) {
                head = b;
            }
            if let Some(class) = self.st.const_name(self.st.app_fn(head)) {
                crate::reads::class(class);
            }
        }
        let insts = self.ctx_insts(self.lctx);
        // The local instances by FVarId, the same for each declaration a context gives one (`cleanupAnnotations`).
        let (key_insts, own_insts) = if self.st.fvar_alias.is_empty() {
            (insts, None)
        } else {
            (insts.iter().map(|&x| self.st.fvar_root(x)).collect(), Some(insts))
        };
        let key = (self.synth.view, key_insts, self.synth_alpha_key(key_ty), self.synth.pending_depth, self.synth_cache_flags());
        if let Some(c) = self.synth.cache.get(&key).cloned() {
            return self.trace_cached(ty, c);
        }
        let subgoal_eligible = !has_outs && !self.opts.trace_meta.any_enabled() && !self.opts.trace_profiler
            && self.opts.canon_instances && self.cache_settings().is_some()
            && !self.st.ex.has_any_mvar(key_ty)
            && !self.expr_has_binder(key_ty);
        if subgoal_eligible
            && let Some(sc) = self.synth.subgoal_cache.get(&(key.0, key.1.clone(), key_ty, key.3, key.4)).cloned()
        {
            crate::reads::class_bits(sc.subtree_classes);
            match sc.ans {
                None => {
                    self.synth.cache.insert(key, None);
                    return self.trace_cached(ty, None);
                }
                Some(ans) => {
                    let expr = self.fvars_in_context(self.lctx, ans.res.expr);
                    if self.all_fvars_in_ctx(expr, self.lctx) {
                        let c = Some(Cached { expr, num_mvars: 0, lparams: Vec::new() });
                        self.synth.cache.insert(key, c.clone());
                        return self.trace_cached(ty, c);
                    }
                }
            }
        }
        // An answer stands for a search under the same trace classes (the key has them), as stock's persistent tier
        // serves its entries while tracing. A scope on fresh caches (zeta tracking, a `zetaDeltaSet`) answers for itself
        // alone.
        let xk = if self.opts.trace_profiler || self.cache_settings().is_none() {
            None
        } else {
            self.xkey(key_ty, own_insts.as_deref().unwrap_or(&key.1), !self.st.ex.has_any_mvar(ty))
        };
        if let Some(k) = &xk
            && let Some(c) = self.xcache_get(k)
            && self.answer_levels_in_goal(&c, ty)
        {
            self.synth.cache.insert(key, c.clone());
            let plain = matches!(&c, Some(a) if a.num_mvars == 0 && a.lparams.is_empty());
            let result = self.trace_cached(ty, c)?;
            // The answer stands for the search another declaration made, whose `applyAbstractResult?` checked it:
            // that assigns the universe metavariables of the local instances' types the result fixes.
            if plain
                && let Some(res) = result
                && self.instance_check_may_assign(res)
            {
                self.check(res)?;
            }
            return Ok(result);
        }
        self.trace_leaf(Class::Cache, |_| crate::md!["new: ", ty]);
        let searches = self.synth.searches;
        let saved = self.save();
        let saved_lazy = self.lazy_mvar_tys.mark();
        // Instance search raises the expression depth but inherits Lean's level assignment boundary.
        let level_assign_depth = self.level_assign_depth;
        self.depth += 1;

        let outer_hidden = self.searched_hidden.replace(false);
        self.searching += 1;
        let mut goal_eq_ty = false;
        let r = (|| {
            let goal = if has_outs || !self.st.ex.has_any_mvar(ty) { self.preprocess_out_param(ty)? } else { ty };
            goal_eq_ty = goal == ty;
            self.tc_main_budgeted(goal)
        })();
        self.searching -= 1;
        let searched_hidden = self.searched_hidden.replace(outer_hidden || self.searched_hidden.get());
        self.depth -= 1;
        self.level_assign_depth = level_assign_depth;
        self.restore(saved);
        self.lazy_mvar_tys.truncate(saved_lazy);
        let (abst, summary) = r?;
        let result = match &abst {
            None => None,
            Some(c) => self.apply_abstract(ty, c)?,
        };
        let cache_val = match (&abst, result) {
            (None, _) => Some(None),
            (Some(c), Some(res)) if c.num_mvars == 0 && c.lparams.is_empty() && !has_outs => {
                Some(Some(Cached { expr: res, num_mvars: 0, lparams: Vec::new() }))
            }
            (Some(c), None) if c.num_mvars == 0 && c.lparams.is_empty() && !has_outs => Some(None),
            (Some(c), _) => Some(Some(c.clone())),
        };
        // A search that ran others inside it (`synthPending` while unifying) read or filled this declaration's cache,
        // whose answers later searches here reuse up to binder names: replaying its answer elsewhere would skip that.
        let nested = self.synth.searches != searches;
        if let Some(v) = cache_val {
            let subgoal_ok = goal_eq_ty && !has_outs && (abst.is_none() || result.is_some());
            let (sc_touched, sc_classes) = if subgoal_ok {
                (summary.touched, summary.subtree_classes)
            } else {
                (None, u64::MAX)
            };
            if subgoal_eligible && (sc_classes != u64::MAX || sc_touched.is_some()) {
                let skey = (key.0, key.1.clone(), key_ty, key.3, key.4);
                if abst.is_none() {
                    self.synth.subgoal_cache.insert(skey, CachedSubgoal {
                        ans: None,
                        touched: sc_touched,
                        subtree_classes: sc_classes,
                    });
                } else if let (Some(res), Some(ans)) = (result, summary.ans)
                    && ans.res.expr == res
                    && ans.res.num_mvars == 0
                    && ans.res.lparams.is_empty()
                {
                    self.synth.subgoal_cache.insert(skey, CachedSubgoal {
                        ans: Some(ans),
                        touched: sc_touched,
                        subtree_classes: sc_classes,
                    });
                }
            }
            if let Some(k) = xk
                && !searched_hidden
                && (k.alpha || !nested)
            {
                self.xcache_put_sized(k, &v, summary.size, sc_classes);
            }
            self.synth.cache.insert(key, v);
        }
        self.trace_leaf(Class::Synth, |_| crate::md!["result ", trace_result(result)]);
        Ok(result)
    }

    /// Whether an answer's universe parameters all occur in its goal (or stand for the answer's own universes). A
    /// search may fix a universe metavariable of its goal (`allowLevelAssignments`) to a parameter of its context: the
    /// answer then holds for that context alone, not for a goal of the same shape with a universe metavariable there.
    fn answer_levels_in_goal(&mut self, answer: &Option<Cached>, goal: Expr) -> bool {
        let Some(c) = answer else { return true };
        if !self.st.ex.has_lparam(c.expr) {
            return true;
        }
        let goal = self.instantiate_mvars(goal);
        let (mut in_goal, mut in_answer) = (Vec::new(), Vec::new());
        self.level_params_into(goal, &mut in_goal);
        self.level_params_into(c.expr, &mut in_answer);
        in_answer.iter().all(|n| in_goal.contains(n) || c.lparams.contains(n))
    }

    /// The universe parameters `e` mentions, each once, into `out`.
    fn level_params_into(&self, e: Expr, out: &mut Vec<Name>) {
        let mut seen = rustc_hash::FxHashSet::default();
        let mut todo = vec![e];
        while let Some(e) = todo.pop() {
            if !self.st.ex.has_lparam(e) || !seen.insert(e) {
                continue;
            }
            match self.st.get(e) {
                E::Sort(l) => self.level_params_of(l, out),
                E::Const(_, us) => {
                    for &l in self.st.lv.list_get(us) {
                        self.level_params_of(l, out);
                    }
                }
                E::App(f, a) => todo.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([t, b]),
                E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
                E::Proj(_, _, x) | E::MData(_, x) => todo.push(x),
                _ => {}
            }
        }
    }

    fn level_params_of(&self, l: Level, out: &mut Vec<Name>) {
        match self.st.lv.get(l) {
            crate::level::LNode::Param(n) => {
                if !out.contains(&n) {
                    out.push(n);
                }
            }
            crate::level::LNode::Succ(a) => self.level_params_of(a, out),
            crate::level::LNode::Max(a, b) | crate::level::LNode::IMax(a, b) => {
                self.level_params_of(a, out);
                self.level_params_of(b, out);
            }
            _ => {}
        }
    }

    fn trace_cached(&mut self, ty: Expr, answer: Option<Cached>) -> R<Option<Expr>> {
        self.trace_leaf(Class::Cache, |_| crate::md!["cached: ", ty]);
        let result = self.use_cached(ty, answer)?;
        self.trace_leaf(Class::Synth, |_| crate::md!["result ", trace_result(result), " (cached)"]);
        Ok(result)
    }

    fn use_cached(&mut self, ty: Expr, c: Option<Cached>) -> R<Option<Expr>> {
        match c {
            None => Ok(None),
            Some(mut c) => {
                // An answer found under another declaration of the same FVarIds, in this context's declarations.
                c.expr = self.fvars_in_context(self.lctx, c.expr);
                if c.num_mvars == 0 && c.lparams.is_empty() {
                    if self.assign_out_params(ty, c.expr)? { Ok(Some(c.expr)) } else { Ok(None) }
                } else {
                    self.apply_abstract(ty, &c)
                }
            }
        }
    }

    /// `preprocess`: the goal with its binders' body in whnf, the type used
    /// in the cache key (out-params replaced by a wildcard), and whether the
    /// class has out-params and the goal has metavariables.
    fn tc_preprocess(&mut self, ty: Expr) -> R<(Expr, Expr, bool)> {
        let saved = self.lctx;
        let r = (|| {
            let (xs, body) = self.forall_telescope_reducing(ty)?;
            let body = self.whnf(body)?;
            let ty2 = self.mk_forall(&xs, body)?;
            if !self.st.ex.has_any_mvar(ty2) {
                return Ok((ty2, ty2, false));
            }
            // `ToLevel`-like classes without parameters: no output parameters.
            if matches!(self.st.get(body), E::Const(..)) {
                return Ok((ty2, ty2, false));
            }
            let (f, mut nargs) = self.st.app_args(body);
            let E::Const(c, us) = self.st.get(f) else { return Ok((ty2, ty2, false)) };
            let Some(outs) = self.info.classes.get(&c).map(|ci| ci.out_params.to_vec()) else { return Ok((ty2, ty2, false)) };
            let out_levels = self.out_level_params(c);
            if outs.is_empty() && out_levels.is_empty() {
                return Ok((ty2, ty2, false));
            }
            let wild = self.st.fvar(TC_FVAR_BASE - 1);
            for &i in &outs {
                if (i as usize) < nargs.len() {
                    nargs[i as usize] = wild;
                }
            }
            let us = if out_levels.is_empty() {
                us
            } else {
                let wild_name = self.st.names.of("__wild__");
                let wild_level = self.st.lv.param(wild_name);
                let mut ls: SmallVec<[Level; 8]> = SmallVec::from_slice(self.st.lv.list_get(us));
                for &k in &out_levels {
                    ls[k] = wild_level;
                }
                self.st.lv.list(&ls)
            };
            let f2 = self.st.cnst_l(c, us);
            let body2 = self.st.apps(f2, &nargs);
            let key = self.mk_forall(&xs, body2)?;
            Ok((ty2, key, true))
        })();
        self.lctx = saved;
        r
    }

    fn preprocess_out_param(&mut self, ty: Expr) -> R<Expr> {
        let saved = self.lctx;
        let r = (|| {
            let (xs, body) = self.forall_telescope(ty);
            if matches!(self.st.get(body), E::Const(..)) {
                return Ok(ty);
            }
            let (f, mut nargs) = self.st.app_args(body);
            let E::Const(c, us) = self.st.get(f) else { return Ok(ty) };
            let Some(outs) = self.info.classes.get(&c).map(|ci| ci.out_params.to_vec()) else { return Ok(ty) };
            let out_levels = self.out_level_params(c);
            if outs.is_empty() && out_levels.is_empty() {
                return Ok(ty);
            }
            // The universe parameters only output parameters mention, as fresh universe metavariables.
            let f = if out_levels.is_empty() {
                f
            } else {
                let mut ls: SmallVec<[Level; 8]> = SmallVec::from_slice(self.st.lv.list_get(us));
                for &k in &out_levels {
                    ls[k] = self.new_lmvar();
                }
                self.st.cnst(c, &ls)
            };
            let mut ct = self.infer(f)?;
            for i in 0..nargs.len() {
                ct = self.whnf(ct)?;
                let E::Pi(_, _, d, b) = self.st.get(ct) else { return Err(Ex::error("type class resolution failed, insufficient number of arguments")) };
                if outs.contains(&(i as u32)) {
                    nargs[i] = self.new_mvar(d, MKind::Natural);
                }
                ct = self.st.instantiate1(b, nargs[i]);
            }
            let body2 = self.st.apps(f, &nargs);
            self.mk_forall(&xs, body2)
        })();
        self.lctx = saved;
        r
    }

    /// Lean's `getOutLevelParamPositions?`: the positions of the class `c`'s universe output parameters.
    fn out_level_params(&self, c: Name) -> Vec<usize> {
        self.info.classes.get(&c).map(|ci| ci.out_level_params.iter().map(|&k| k as usize).collect()).unwrap_or_default()
    }

    /// Lean's `assignOutParams`, under `synthInstanceCore?`'s configuration (stuck problems throw).
    fn assign_out_params(&mut self, ty: Expr, result: Expr) -> R<bool> {
        let rt = self.infer(result)?;
        let old_cfg = self.cfg;
        self.cfg.assign_synthetic_opaque = true;
        let r = self.with_transparency(T::Default, |m| m.is_def_eq(ty, rt));
        self.cfg = old_cfg;
        if matches!(r, Ok(false)) {
            self.trace_leaf(Class::Synth, |_| crate::md![
                "❌️ result type", MsgData::Indent(rt), MsgData::Line,
                "is not definitionally equal to", MsgData::Indent(ty),
            ]);
        }
        r
    }

    /// Lean's `applyAbstractResult?`: `check` (at `.all`) propagates the universe constraints the result implies,
    /// and its failure is an error.
    fn apply_abstract(&mut self, ty: Expr, c: &Cached) -> R<Option<Expr>> {
        let res = self.open_abstract(c);
        if !self.assign_out_params(ty, res)? {
            return Ok(None);
        }
        let res = self.instantiate_mvars(res);
        if self.instance_check_may_assign(res) {
            self.check(res)?;
        }
        Ok(Some(res))
    }

    /// Lean's `checkMayHaveSideEffects`. Instance search can assign universe metavariables in
    /// the types of local instances. Its snapshot restores those assignments, so the result
    /// needs rechecking when such metavariables remain reachable through local declarations.
    fn instance_check_may_assign(&mut self, e: Expr) -> bool {
        if self.st.ex.has_any_mvar(e) {
            return true;
        }
        if !self.st.ex.has_fvar(e) {
            return false;
        }
        let mut seen = self.take_set();
        let mut todo: smallvec::SmallVec<[Expr; 32]> = smallvec::smallvec![e];
        let mut found = false;
        while let Some(e) = todo.pop() {
            if self.st.ex.has_any_mvar(e) {
                found = true;
                break;
            }
            if !self.st.ex.has_fvar(e) || !seen.insert(e) {
                continue;
            }
            match self.st.get(e) {
                E::FVar(x) => {
                    let ty = self.fdecl(x).ty;
                    let val = self.fvar_let_val(x);
                    todo.push(self.instantiate_mvars(ty));
                    if let Some(v) = val {
                        todo.push(self.instantiate_mvars(v));
                    }
                }
                E::App(f, a) => todo.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([t, b]),
                E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
                E::Proj(_, _, x) | E::MData(_, x) => todo.push(x),
                _ => {}
            }
        }
        self.give_set(seen);
        found
    }

    pub(crate) fn open_abstract(&mut self, c: &Cached) -> Expr {
        let us: Vec<Level> = c.lparams.iter().map(|_| self.new_lmvar()).collect();
        let mut e = self.st.instantiate_lparams(c.expr, &c.lparams, &us);
        for _ in 0..c.num_mvars {
            let E::Lam(x, _, d, b) = self.st.get(e) else { break };
            let mv = self.new_mvar_in(d, self.lctx, MKind::Natural, x);
            e = self.st.instantiate1(b, mv);
        }
        e
    }

    /// Abstract the metavariables of the current depth in `e`.
    pub(crate) fn abstract_mvars(&mut self, e: Expr) -> R<Cached> {
        let e = self.instantiate_mvars(e);
        if !self.st.ex.has_any_mvar(e) {
            return Ok(Cached { expr: e, num_mvars: 0, lparams: Vec::new() });
        }
        let mut emap: FxHashMap<u32, Expr> = FxHashMap::default();
        let mut lmap: FxHashMap<u32, Level> = FxHashMap::default();
        let mut fvars: Vec<Expr> = Vec::new();
        let mut lparams: Vec<Name> = Vec::new();
        let saved = self.lctx;
        // A shared subterm keeps the placeholders assigned on its first visit.
        let mut seen = self.st.pool.take();
        let r = self.abst_go(e, &mut emap, &mut lmap, &mut fvars, &mut lparams, &mut seen);
        self.st.pool.give(seen);
        let r = r.and_then(|body| self.mk_lambda(&fvars, body));
        self.lctx = saved;
        Ok(Cached { expr: r?, num_mvars: fvars.len() as u32, lparams })
    }
    fn abst_level(&mut self, l: Level, lmap: &mut FxHashMap<u32, Level>, lparams: &mut Vec<Name>) -> Level {
        let l = self.instantiate_level(l);
        if !self.st.lv.has_mvar(l) {
            return l;
        }
        let mut cache = FxHashMap::default();
        self.abst_level_go(l, lmap, lparams, &mut cache)
    }
    fn abst_level_go(&mut self, l: Level, lmap: &mut FxHashMap<u32, Level>, lparams: &mut Vec<Name>, c: &mut FxHashMap<Level, Level>) -> Level {
        if !self.st.lv.has_mvar(l) {
            return l;
        }
        if let Some(&r) = c.get(&l) {
            return r;
        }
        let r = match self.st.lv.get(l) {
            LNode::MVar(m) => {
                if self.lmvars[m as usize].depth != self.depth {
                    l
                } else if let Some(&p) = lmap.get(&m) {
                    p
                } else {
                    // Lean numbers the parameters per call, so equal answers abstract to equal types.
                    let base = self.st.names.of("_abstMVar");
                    let n = self.st.names.num(base, lparams.len() as u64);
                    lparams.push(n);
                    let p = self.st.lv.param(n);
                    lmap.insert(m, p);
                    p
                }
            }
            LNode::Succ(a) => {
                let a = self.abst_level_go(a, lmap, lparams, c);
                self.st.lv.succ(a)
            }
            LNode::Max(a, b) => {
                let a = self.abst_level_go(a, lmap, lparams, c);
                let b = self.abst_level_go(b, lmap, lparams, c);
                self.st.lv.max(a, b)
            }
            LNode::IMax(a, b) => {
                let a = self.abst_level_go(a, lmap, lparams, c);
                let b = self.abst_level_go(b, lmap, lparams, c);
                self.st.lv.imax(a, b)
            }
            _ => l,
        };
        c.insert(l, r);
        r
    }
    fn abst_go(
        &mut self,
        e: Expr,
        emap: &mut FxHashMap<u32, Expr>,
        lmap: &mut FxHashMap<u32, Level>,
        fvars: &mut Vec<Expr>,
        lparams: &mut Vec<Name>,
        seen: &mut crate::env::TCache,
    ) -> R<Expr> {
        if !self.st.ex.has_any_mvar(e) {
            return Ok(e);
        }
        if let Some(r) = seen.get(e, 0) {
            return Ok(r);
        }
        let r = match self.st.get(e) {
            E::Sort(l) => {
                let l = self.abst_level(l, lmap, lparams);
                self.st.sort(l)
            }
            E::Const(c, us) => {
                let mut v: SmallVec<[Level; 8]> = SmallVec::from_slice(self.st.lv.list_get(us));
                for l in &mut v {
                    *l = self.abst_level(*l, lmap, lparams);
                }
                self.st.cnst(c, &v)
            }
            E::MVar(m) => {
                if let Some(v) = self.assignment(m) {
                    return self.abst_go(v, emap, lmap, fvars, lparams, seen);
                }
                if self.mvars[m as usize].depth != self.depth {
                    return Ok(e);
                }
                if let Some(&x) = emap.get(&m) {
                    return Ok(x);
                }
                let t = self.mvar_ty(m);
                let t = self.instantiate_mvars(t);
                let t = self.abst_go(t, emap, lmap, fvars, lparams, seen)?;
                let n = self.mvars[m as usize].user_name;
                let x = self.push_local_raw(n, t, None, BI::Default);
                fvars.push(x);
                emap.insert(m, x);
                x
            }
            E::App(f, a) => {
                let f = self.abst_go(f, emap, lmap, fvars, lparams, seen)?;
                let a = self.abst_go(a, emap, lmap, fvars, lparams, seen)?;
                self.st.app(f, a)
            }
            E::Lam(x, bi, t, b) => {
                let t = self.abst_go(t, emap, lmap, fvars, lparams, seen)?;
                let b = self.abst_go(b, emap, lmap, fvars, lparams, seen)?;
                self.st.lam(x, bi, t, b)
            }
            E::Pi(x, bi, t, b) => {
                let t = self.abst_go(t, emap, lmap, fvars, lparams, seen)?;
                let b = self.abst_go(b, emap, lmap, fvars, lparams, seen)?;
                self.st.pi(x, bi, t, b)
            }
            E::Let(x, t, v, b, nd) => {
                let t = self.abst_go(t, emap, lmap, fvars, lparams, seen)?;
                let v = self.abst_go(v, emap, lmap, fvars, lparams, seen)?;
                let b = self.abst_go(b, emap, lmap, fvars, lparams, seen)?;
                self.st.mk(E::Let(x, t, v, b, nd))
            }
            E::Proj(s, i, x) => {
                let x = self.abst_go(x, emap, lmap, fvars, lparams, seen)?;
                self.st.mk(E::Proj(s, i, x))
            }
            E::MData(kv, x) => {
                let x = self.abst_go(x, emap, lmap, fvars, lparams, seen)?;
                self.st.mdata(kv, x)
            }
            _ => e,
        };
        seen.put(e, 0, r);
        Ok(r)
    }

    fn synth_alpha_key(&mut self, e: Expr) -> Expr {
        self.synth.alpha_keys.key(&self.st, e)
    }

    /// `mkTableKey`: assignable metavariables become `_tc` placeholders.
    pub(crate) fn table_key(&mut self, ty: Expr) -> Expr {
        let goal = self.table_goal(ty);
        self.synth_alpha_key(goal)
    }

    fn table_goal(&mut self, ty: Expr) -> Expr {
        let ty = self.instantiate_mvars(ty);
        if !self.st.ex.has_any_mvar(ty) {
            return ty;
        }
        let mut next = 0u32;
        let mut emap: FxHashMap<u32, Expr> = FxHashMap::default();
        let mut lmap: FxHashMap<u32, Level> = FxHashMap::default();
        // A subterm met again normalizes as it did the first time: its metavariables are numbered by then.
        let mut seen = self.st.pool.take();
        let r = self.tk_go(ty, &mut next, &mut emap, &mut lmap, &mut seen);
        self.st.pool.give(seen);
        r
    }
    fn tk_level(&mut self, l: Level, next: &mut u32, lmap: &mut FxHashMap<u32, Level>) -> Level {
        if !self.st.lv.has_mvar(l) {
            return l;
        }
        match self.st.lv.get(l) {
            LNode::MVar(m) => {
                if self.lmvars[m as usize].depth != self.depth {
                    return l;
                }
                if let Some(&p) = lmap.get(&m) {
                    return p;
                }
                let n = self.k.tc_param;
                let n = self.st.names.num(n, *next as u64);
                *next += 1;
                let p = self.st.lv.param(n);
                lmap.insert(m, p);
                p
            }
            LNode::Succ(a) => {
                let a = self.tk_level(a, next, lmap);
                self.st.lv.succ(a)
            }
            LNode::Max(a, b) => {
                let a = self.tk_level(a, next, lmap);
                let b = self.tk_level(b, next, lmap);
                self.st.lv.max(a, b)
            }
            LNode::IMax(a, b) => {
                let a = self.tk_level(a, next, lmap);
                let b = self.tk_level(b, next, lmap);
                self.st.lv.imax(a, b)
            }
            _ => l,
        }
    }
    fn tk_go(
        &mut self,
        e: Expr,
        next: &mut u32,
        emap: &mut FxHashMap<u32, Expr>,
        lmap: &mut FxHashMap<u32, Level>,
        seen: &mut crate::env::TCache,
    ) -> Expr {
        if !self.st.ex.has_any_mvar(e) {
            return e;
        }
        if let Some(r) = seen.get(e, 0) {
            return r;
        }
        let r = match self.st.get(e) {
            E::Sort(l) => {
                let l2 = self.tk_level(l, next, lmap);
                if l2 == l { e } else { self.st.sort(l2) }
            }
            E::Const(c, us) => {
                let v: smallvec::SmallVec<[Level; 4]> = smallvec::SmallVec::from_slice(self.st.lv.list_get(us));
                let w: smallvec::SmallVec<[Level; 4]> = v.iter().map(|&l| self.tk_level(l, next, lmap)).collect();
                if w == v { e } else { self.st.cnst(c, &w) }
            }
            E::MVar(m) => {
                if !self.is_assignable(m) || self.mvars[m as usize].kind == MKind::SyntheticOpaque {
                    return e;
                }
                if let Some(&x) = emap.get(&m) {
                    return x;
                }
                let x = self.st.fvar(TC_FVAR_BASE + *next);
                *next += 1;
                emap.insert(m, x);
                x
            }
            E::App(f, a) => {
                let f2 = self.tk_go(f, next, emap, lmap, seen);
                let a2 = self.tk_go(a, next, emap, lmap, seen);
                if f2 == f && a2 == a { e } else { self.st.app(f2, a2) }
            }
            E::Lam(x, bi, t, b) => {
                let t2 = self.tk_go(t, next, emap, lmap, seen);
                let b2 = self.tk_go(b, next, emap, lmap, seen);
                if t2 == t && b2 == b { e } else { self.st.lam(x, bi, t2, b2) }
            }
            E::Pi(x, bi, t, b) => {
                let t2 = self.tk_go(t, next, emap, lmap, seen);
                let b2 = self.tk_go(b, next, emap, lmap, seen);
                if t2 == t && b2 == b { e } else { self.st.pi(x, bi, t2, b2) }
            }
            E::Let(x, t, v, b, nd) => {
                let t2 = self.tk_go(t, next, emap, lmap, seen);
                let v2 = self.tk_go(v, next, emap, lmap, seen);
                let b2 = self.tk_go(b, next, emap, lmap, seen);
                if t2 == t && v2 == v && b2 == b { e } else { self.st.mk(E::Let(x, t2, v2, b2, nd)) }
            }
            E::Proj(s, i, x) => {
                let x2 = self.tk_go(x, next, emap, lmap, seen);
                if x2 == x { e } else { self.st.mk(E::Proj(s, i, x2)) }
            }
            E::MData(kv, x) => {
                let x2 = self.tk_go(x, next, emap, lmap, seen);
                if x2 == x { e } else { self.st.mdata(kv, x2) }
            }
            _ => e,
        };
        seen.put(e, 0, r);
        r
    }

    /// Introduce the binders of `t` (reducing to expose them) as locals.
    pub fn forall_telescope_reducing(&mut self, t: Expr) -> R<(Vec<Expr>, Expr)> {
        let mut xs = Vec::new();
        let mut t = t;
        loop {
            t = self.telescope_run(t, &mut xs, true);
            let t2 = self.whnf(t)?;
            if !matches!(self.st.get(t2), E::Pi(..)) {
                return Ok((xs, t));
            }
            t = t2;
        }
    }
    pub fn forall_telescope(&mut self, t: Expr) -> (Vec<Expr>, Expr) {
        let mut xs = Vec::new();
        let t = self.telescope_run(t, &mut xs, true);
        (xs, t)
    }
    /// Introduce the consecutive binders at the head of `t`, instantiating
    /// each domain with the variables before it and the body once.
    pub fn telescope_run(&mut self, t: Expr, xs: &mut Vec<Expr>, inst: bool) -> Expr {
        let start = xs.len();
        let mut body = t;
        while let E::Pi(x, bi, d, b) = self.st.get(body) {
            let d = self.st.instantiate_rev(d, &xs[start..]);
            let h = if inst { self.push_local(x, d, None, bi, false) } else { self.push_local_raw(x, d, None, bi) };
            xs.push(h);
            body = b;
        }
        self.st.instantiate_rev(body, &xs[start..])
    }
    /// Positions of the instance-implicit binders of `t` (whnf-ing to expose binders).
    pub fn inst_binder_positions(&mut self, t: Expr) -> R<Vec<u32>> {
        if let Some(v) = self.caches.inst_pos.get(&t) {
            return Ok(v.clone());
        }
        let saved = self.lctx;
        let mut out = Vec::new();
        let mut xs = Vec::new();
        let mut cur = t;
        loop {
            let start = xs.len();
            let mut body = cur;
            while let E::Pi(_, bi, _, b) = self.st.get(body) {
                if bi == BI::Inst {
                    out.push(xs.len() as u32);
                }
                let n = Name::ANON;
                let h = self.push_local_raw(n, body, None, bi);
                xs.push(h);
                body = b;
            }
            if xs.len() == start {
                let w = self.whnf(cur)?;
                if !matches!(self.st.get(w), E::Pi(..)) {
                    break;
                }
                cur = w;
                continue;
            }
            let rest = self.st.instantiate_rev(body, &xs[start..]);
            let w = self.whnf(rest)?;
            if !matches!(self.st.get(w), E::Pi(..)) {
                break;
            }
            cur = w;
        }
        self.lctx = saved;
        self.caches.inst_pos.insert(t, out.clone());
        Ok(out)
    }

    /// `(class, number of arguments)` when every argument of `body` is an unassigned metavariable.
    fn star_key(&mut self, body: Expr) -> Option<(Name, usize)> {
        let b = self.instantiate_mvars(body);
        let (f, args) = self.st.app_args(b);
        let c = self.st.const_name(f)?;
        args.iter().all(|&a| matches!(self.st.get(a), E::MVar(_))).then_some((c, args.len()))
    }

    /// The global instances that may unify with `body`, in trying order, and whether one of them was left out
    /// for being hidden.
    fn global_candidates(&mut self, body: Expr) -> R<(Vec<Cand>, bool)> {
        let trie = self.inst_trie.clone();
        let found = self.inst_unify(&trie, body);
        let found = found?;
        let maybe_hidden = self.hidden_may_be_instance();
        // `getInstances`: in the public scope, an instance not in the public environment does not leak into it.
        let public = self.public_scope();
        let mut out = Vec::with_capacity(found.len());
        let mut hid = false;
        for &i in found.iter() {
            let e = self.info.instances.at(i as usize);
            let (name, scope) = (e.name, e.scope);
            if (maybe_hidden && self.is_hidden(name)) || self.hidden_instances.contains(&name) {
                hid = true;
                continue;
            }
            if self.erased_insts.contains(&name) || scope.is_some_and(|ns| !self.active_ns.contains(&ns)) {
                continue;
            }
            if public && !self.contains_public(name) {
                continue;
            }
            let synth_order = SmallVec::from_slice(e.synth_order);
            let Some(nl) = self.instance_lparams(i) else { continue };
            out.push(Cand { val: CandVal::Const(name, nl), synth_order });
        }
        Ok((out, hid))
    }

    /// Notes that the search under way would have had the hidden target, so that what it finds is not shared:
    /// outside this declaration it would see the target.
    fn hidden_candidate(&self) {
        if self.searching > 0 {
            self.searched_hidden.set(true);
        }
    }

    pub(crate) fn get_instances(&mut self, ty: Expr) -> R<Vec<Cand>> {
        self.get_instances_list(ty).map(CandList::into_vec)
    }

    fn get_instances_list(&mut self, ty: Expr) -> R<CandList> {
        let saved = self.lctx;
        let lctx = self.lctx;
        let r = (|| {
            let (_, body) = self.forall_telescope_reducing(ty)?;
            let Some(class) = self.is_class(body)? else {
                return Err(Ex::error("type class instance expected"));
            };
            crate::reads::class(class);
            let reducible_class_field = self.opts.reducible_class_field;
            let cands = match self.star_key(body).map(|key| (key, reducible_class_field)) {
                Some(k) => match self.synth.scope(self.exporting).star_insts.get(&k) {
                    Some(c) => c.clone(),
                    None => {
                        let c = Arc::new(self.global_candidates(body)?);
                        self.synth.scope(self.exporting).star_insts.insert(k, c.clone());
                        c
                    }
                },
                None => {
                    debug_assert!(self.cfg.stuck_ex);
                    let body = self.instantiate_mvars(body);
                    // Zeta tracking, a custom unfolding predicate or a `zetaDeltaSet` make retrieval's reductions
                    // the scope's own, so its candidates are not kept.
                    match self.cache_settings() {
                        None => Arc::new(self.global_candidates(body)?),
                        Some(_) => {
                            let key = (body, reducible_class_field, self.defeq_config_key(), self.smart_unfolding);
                            match self.synth.scope(self.exporting).goal_insts.get(&key) {
                                Some(c) => c.clone(),
                                None => {
                                    let c = Arc::new(self.global_candidates(body)?);
                                    self.synth.scope(self.exporting).goal_insts.insert(key, c.clone());
                                    c
                                }
                            }
                        }
                    }
                }
            };
            if cands.1 {
                self.hidden_candidate();
            }
            let global_len = cands.0.len();
            let mut local_cands: SmallVec<[Cand; 4]> = SmallVec::new();
            let mut locals = self.ctx_insts(lctx);
            locals.reverse();
            for x in locals {
                let xt = self.fvars[x as usize].ty;
                if self.is_class(xt)? != Some(class) {
                    continue;
                }
                let order = self.inst_binder_positions(xt)?;
                local_cands.push(Cand { val: CandVal::FVar(x), synth_order: SmallVec::from_vec(order) });
            }
            Ok(CandList { globals: cands, global_len, locals: local_cands })
        })();
        self.lctx = saved;
        r
    }

    /// `SynthInstance.main`: the search under `withCurrHeartbeats`, the core budget and the typeclass one counted from
    /// its start, a runtime error inside it (a spent budget, the recursion limit) reported as Lean does.
    fn tc_main_budgeted(&mut self, ty: Expr) -> R<(Option<Cached>, RootSummary)> {
        let now = self.heartbeats();
        let core_init = std::mem::replace(&mut self.hb.core_init, now);
        let synth_init = self.hb.synth_init.replace(now);
        let timeout = self.hb.timeout.take();
        let r = self.tc_main(ty);
        // A runtime error (`tryCatchRuntimeEx`) is reported as Lean's `throwError`, an ordinary error: an enclosing
        // search rethrows it as it is, and the spent budget it reported is no longer pending. So is an error a spent
        // budget ended, which a step that cannot fail (`whnf`) met first.
        let r = match r {
            Err(ex) => match ex.into_caught() {
                Err(runtime) => match runtime.catch_runtime() {
                    Ok(caught) => {
                        let text = caught.message().native_text().to_owned();
                        Err(self.failed_to_synthesize(ty, &text))
                    }
                    Err(interrupt) => Err(interrupt.raise()),
                },
                Ok(super::Caught::Error(m)) if self.hb.timeout.is_some() && !m.native_text().starts_with("failed to synthesize") => {
                    Err(self.failed_to_synthesize(ty, m.native_text()))
                }
                Ok(caught) => Err(caught.raise()),
            },
            r => r,
        };
        self.hb.core_init = core_init;
        self.hb.synth_init = synth_init;
        self.hb.timeout = self.hb.timeout.or(timeout);
        r
    }

    /// `throwError "failed to synthesize{indentExpr type}\n{ex.toMessageData}{useDiagnosticMsg}"`.
    fn failed_to_synthesize(&mut self, ty: Expr, text: &str) -> Ex {
        let tail = format!("\n{text}\n\nHint: Additional diagnostic information may be available using the `set_option diagnostics true` command.");
        self.hb.timeout = None;
        Ex::error(self.message_from_parts(vec![MsgData::Text("failed to synthesize".into()), MsgData::Indent(ty), MsgData::Text(tail)]))
    }

    pub(super) fn expr_has_binder(&mut self, e: Expr) -> bool {
        if let Some(&b) = self.synth.has_binder.get(&e) {
            return b;
        }
        let mut stack: SmallVec<[(Expr, bool); 16]> = SmallVec::new();
        stack.push((e, false));
        while let Some((cur, done)) = stack.pop() {
            if self.synth.has_binder.contains_key(&cur) {
                continue;
            }
            if !done {
                match self.st.get(cur) {
                    E::Lam(..) | E::Pi(..) | E::Let(..) => {
                        self.synth.has_binder.insert(cur, true);
                    }
                    E::App(f, a) => {
                        let fb = self.synth.has_binder.get(&f).copied();
                        let ab = self.synth.has_binder.get(&a).copied();
                        match (fb, ab) {
                            (Some(true), _) | (_, Some(true)) => {
                                self.synth.has_binder.insert(cur, true);
                            }
                            (Some(false), Some(false)) => {
                                self.synth.has_binder.insert(cur, false);
                            }
                            _ => {
                                stack.push((cur, true));
                                if ab.is_none() { stack.push((a, false)); }
                                if fb.is_none() { stack.push((f, false)); }
                            }
                        }
                    }
                    E::Proj(_, _, x) | E::MData(_, x) => {
                        if let Some(&xb) = self.synth.has_binder.get(&x) {
                            self.synth.has_binder.insert(cur, xb);
                        } else {
                            stack.push((cur, true));
                            stack.push((x, false));
                        }
                    }
                    _ => {
                        self.synth.has_binder.insert(cur, false);
                    }
                }
            } else {
                let b = match self.st.get(cur) {
                    E::App(f, a) => self.synth.has_binder[&f] || self.synth.has_binder[&a],
                    E::Proj(_, _, x) | E::MData(_, x) => self.synth.has_binder[&x],
                    _ => false,
                };
                self.synth.has_binder.insert(cur, b);
            }
        }
        self.synth.has_binder[&e]
    }

    fn all_fvars_below(&self, e: Expr, limit: usize) -> bool {
        if !self.st.has_fvar(e) {
            return true;
        }
        let mut stack: SmallVec<[Expr; 16]> = SmallVec::new();
        let mut seen: rustc_hash::FxHashSet<Expr> = Default::default();
        stack.push(e);
        while let Some(cur) = stack.pop() {
            if !self.st.has_fvar(cur) || !seen.insert(cur) {
                continue;
            }
            match self.st.get(cur) {
                E::FVar(x) => {
                    if x as usize >= limit {
                        return false;
                    }
                }
                E::App(f, a) | E::Lam(_, _, f, a) | E::Pi(_, _, f, a) => {
                    stack.push(f);
                    stack.push(a);
                }
                E::Let(_, t, v, b, _) => {
                    stack.push(t);
                    stack.push(v);
                    stack.push(b);
                }
                E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
        true
    }

    fn all_fvars_in_ctx(&self, e: Expr, lctx: super::Ctx) -> bool {
        if !self.st.has_fvar(e) {
            return true;
        }
        let mut stack: SmallVec<[Expr; 16]> = SmallVec::new();
        let mut seen: rustc_hash::FxHashSet<Expr> = Default::default();
        stack.push(e);
        while let Some(cur) = stack.pop() {
            if !self.st.has_fvar(cur) || !seen.insert(cur) {
                continue;
            }
            match self.st.get(cur) {
                E::FVar(x) => {
                    if !self.ctx_contains(lctx, x) {
                        return false;
                    }
                }
                E::App(f, a) | E::Lam(_, _, f, a) | E::Pi(_, _, f, a) => {
                    stack.push(f);
                    stack.push(a);
                }
                E::Let(_, t, v, b, _) => {
                    stack.push(t);
                    stack.push(v);
                    stack.push(b);
                }
                E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
        true
    }

    /// Canonical 2-bit bloom mask of a table key's head constant, independent of interning ids.
    #[inline]
    fn key_class_bit(&self, mut key: Expr) -> u64 {
        loop {
            match self.st.get(key) {
                E::Pi(_, _, _, b) | E::Let(_, _, _, b, _) | E::MData(_, b) => key = b,
                _ => break,
            }
        }
        let h = match self.st.const_name(self.st.app_fn(key)) {
            Some(n) => self.st.names.lean_hash(n).wrapping_mul(0x9e37_79b9_7f4a_7c15),
            None => 0x517c_c1b7_2722_0a95,
        };
        (1u64 << (h >> 58)) | (1u64 << ((h >> 52) & 63))
    }

    /// Every update of an entry's `subtree_classes` and `touched` goes on to its ancestors, so an ancestor holds what its
    /// descendants hold: the walks stop at the first entry that already holds what they add, which keeps a deep chain of
    /// goals (Lean's `elab_fail/tcloop`) at a step each.
    fn record_touched_key(s: &mut Search, mut cur: Option<Expr>, touched_key: Expr, bit: u64) {
        while let Some(k) = cur {
            let Some(e) = s.table.get_mut(&k) else { break };
            if e.subtree_classes & bit == bit && (e.touched_overflow || e.touched.contains(&touched_key)) {
                break;
            }
            e.subtree_classes |= bit;
            if !e.touched_overflow && !e.touched.contains(&touched_key) {
                if e.touched.len() < 4 {
                    e.touched.push(touched_key);
                } else {
                    e.touched_overflow = true;
                }
            }
            cur = e.parent;
        }
    }

    fn record_touched_subtree(s: &mut Search, mut cur: Option<Expr>, touched: Option<&[Expr]>, subtree_classes: u64) {
        if subtree_classes == 0 && touched.is_none_or(|ts| ts.is_empty()) {
            return;
        }
        while let Some(k) = cur {
            let Some(e) = s.table.get_mut(&k) else { break };
            let holds = e.subtree_classes & subtree_classes == subtree_classes && (e.touched_overflow || match touched {
                Some(ts) => ts.iter().all(|tk| e.touched.contains(tk)),
                None => subtree_classes == 0,
            });
            if holds {
                break;
            }
            e.subtree_classes |= subtree_classes;
            match touched {
                Some(ts) => {
                    for &tk in ts {
                        if !e.touched_overflow && !e.touched.contains(&tk) {
                            if e.touched.len() < 4 {
                                e.touched.push(tk);
                            } else {
                                e.touched_overflow = true;
                            }
                        }
                    }
                }
                None if subtree_classes != 0 => {
                    e.touched_overflow = true;
                }
                None => {}
            }
            cur = e.parent;
        }
    }

    fn taint_ancestors(s: &mut Search, mut cur: Option<Expr>) {
        while let Some(k) = cur {
            let Some(e) = s.table.get_mut(&k) else { break };
            if e.tainted {
                break;
            }
            e.tainted = true;
            e.subgoal_cache_key = None;
            e.subgoal_xkey = None;
            cur = e.parent;
        }
    }

    fn mark_multi_answer(s: &mut Search, mut cur: Option<Expr>) {
        while let Some(k) = cur {
            let Some(e) = s.table.get_mut(&k) else { break };
            if e.had_multi_answer {
                break;
            }
            e.had_multi_answer = true;
            cur = e.parent;
        }
    }

    /// Record that `consumer_key` hit an already-tabled `target_key`. Every ancestor of `consumer_key` that does not
    /// contain `target_key` in its own subtree observed external table state (cycle or earlier sibling) and cannot be
    /// cached as a standalone answer.
    fn on_existing_table_hit(s: &mut Search, consumer_key: Expr, target_key: Expr) {
        let mut target_ancestors: rustc_hash::FxHashSet<Expr> = Default::default();
        let mut cur = Some(target_key);
        while let Some(k) = cur {
            target_ancestors.insert(k);
            cur = s.table.get(&k).and_then(|e| e.parent);
        }
        let mut cur = Some(consumer_key);
        while let Some(k) = cur {
            if target_ancestors.contains(&k) {
                break;
            }
            let Some(e) = s.table.get_mut(&k) else { break };
            e.tainted = true;
            e.subgoal_cache_key = None;
            e.subgoal_xkey = None;
            cur = e.parent;
        }
    }

    fn tc_main(&mut self, ty: Expr) -> R<(Option<Cached>, RootSummary)> {
        let base_fvars = self.fvars.len();
        let start_searches = self.synth.searches;
        let mvar = self.new_mvar(ty, MKind::Natural);
        let root_key = self.table_key(ty);
        let base = self.save();
        let mut s = Search {
            base,
            base_fvars,
            start_searches,
            hit_max_size: false,
            result: None,
            result_summary: RootSummary::top_level_only(1),
            gstack: Vec::new(),
            pops_top: 0,
            rstack: Vec::new(),
            table: FxHashMap::default(),
            table_classes: 0,
        };
        let snap = Snap::default();
        self.new_subgoal(&mut s, snap, root_key, mvar, Waiter::Root)?;
        loop {
            crate::units::unit(crate::units::Path::Synth);
            // `checkSystem`: the typeclass budget, checked between steps.
            if self.over_synth_budget() {
                return Err(self.limit_error("typeclass"));
            }
            if !crate::stack::ok() {
                return Err(self.limit_error("typeclass"));
            }
            if let Some((cn, ans)) = s.rstack.pop() {
                self.tc_resume(&mut s, cn, ans)?;
            } else if s.pops_top > 0 || !s.gstack.is_empty() {
                self.tc_generate(&mut s)?;
            } else {
                if !s.hit_max_size {
                    let can_x = !self.searched_hidden.get() && self.synth.searches == s.start_searches;
                    for entry in s.table.values_mut() {
                        if entry.answers.is_empty() && !entry.tainted {
                            let (touched, subtree_classes) = if !entry.had_multi_answer {
                                ((!entry.touched_overflow).then(|| entry.touched.clone()), entry.subtree_classes)
                            } else {
                                (None, u64::MAX)
                            };
                            if let Some(skey) = entry.subgoal_cache_key.take() {
                                self.synth.subgoal_cache.insert(skey, CachedSubgoal {
                                    ans: None,
                                    touched,
                                    subtree_classes,
                                });
                            }
                            if can_x && self.xcache_len() < 16384
                                && let Some(xk) = entry.subgoal_xkey.take()
                            {
                                self.xcache_put_sized(xk, &None, 1, subtree_classes);
                            }
                        }
                    }
                }
                let summary = match s.table.get(&root_key) {
                    None => RootSummary { ans: None, size: 1, touched: Some(SmallVec::new()), subtree_classes: 0 },
                    Some(root) if !s.hit_max_size && !root.tainted && !root.had_multi_answer => RootSummary {
                        ans: None,
                        size: 1,
                        touched: (!root.touched_overflow).then(|| root.touched.clone()),
                        subtree_classes: root.subtree_classes,
                    },
                    Some(_) => RootSummary::top_level_only(1),
                };
                return Ok((None, summary));
            }
            if let Some(r) = s.result.take() {
                return Ok((Some(r), s.result_summary));
            }
        }
    }

    fn new_subgoal(&mut self, s: &mut Search, snap: Snap, key: Expr, mvar: Expr, w: Waiter) -> R<()> {
        self.goto(&s.base, &snap);
        let parent = match &w {
            Waiter::Root => None,
            Waiter::Consumer(cn) => Some(cn.key),
        };
        let key_bit = self.key_class_bit(key);
        Self::record_touched_key(s, parent, key, key_bit);
        let E::MVar(m) = self.st.get(mvar) else { unreachable!() };
        let mt = self.mvar_ty(m);
        let mt = self.instantiate_mvars(mt);
        let saved = self.lctx;
        self.lctx = self.mvars[m as usize].lctx;
        let has = self.st.ex.has_any_mvar(mt);
        let mut subgoal_cache_key: Option<SynthKey> = None;
        let mut subgoal_xkey: Option<super::xcache::XKey> = None;
        if !matches!(w, Waiter::Root)
            && !has
            && self.opts.canon_instances
            && !self.opts.trace_meta.any_enabled()
            && !self.opts.trace_profiler
            && self.cache_settings().is_some()
        {
            let insts_ctx = self.ctx_insts(self.lctx);
            let (key_insts, own_insts) = if self.st.fvar_alias.is_empty() {
                (insts_ctx, None)
            } else {
                (insts_ctx.iter().map(|&x| self.st.fvar_root(x)).collect(), Some(insts_ctx))
            };
            let skey: SynthKey = (
                self.synth.view,
                key_insts,
                mt,
                self.synth.pending_depth,
                self.synth_cache_flags(),
            );
            if let Some(hit) = self.synth.subgoal_cache.get(&skey).cloned() {
                let disjoint = (hit.subtree_classes != u64::MAX && (s.table_classes & hit.subtree_classes) == 0)
                    || hit.touched.as_ref().is_some_and(|ts| ts.iter().all(|k| !s.table.contains_key(k)));
                if disjoint {
                    match hit.ans {
                        None => {
                            self.lctx = saved;
                            Self::record_touched_subtree(s, parent, hit.touched.as_deref(), hit.subtree_classes);
                            s.table_classes |= key_bit;
                            s.table.insert(key, Entry::cached(w, None, parent, s.gstack.len(), hit.touched, hit.subtree_classes));
                            return Ok(());
                        }
                        Some(cached_ans) => {
                            let expr = self.fvars_in_context(self.lctx, cached_ans.res.expr);
                            if self.all_fvars_in_ctx(expr, self.lctx) {
                                let ans = if expr == cached_ans.res.expr {
                                    cached_ans
                                } else {
                                    Arc::new(Answer {
                                        res: Cached { expr, num_mvars: 0, lparams: Vec::new() },
                                        ty: cached_ans.ty,
                                        key: cached_ans.key,
                                        size: cached_ans.size,
                                    })
                                };
                                self.lctx = saved;
                                Self::record_touched_subtree(s, parent, hit.touched.as_deref(), hit.subtree_classes);
                                if let Waiter::Consumer(cn) = &w {
                                    s.rstack.push((cn.clone(), ans.clone()));
                                }
                                s.table_classes |= key_bit;
                                s.table.insert(key, Entry::cached(w, Some(ans), parent, s.gstack.len(), hit.touched, hit.subtree_classes));
                                return Ok(());
                            }
                        }
                    }
                }
            } else {
                if !self.expr_has_binder(mt) {
                    let xk = self.xkey(mt, own_insts.as_deref().unwrap_or(&skey.1), false);
                    let mut xcache_present = false;
                    if let Some(k) = &xk
                        && let Some((xc, xc_classes)) = self.xcache_get_sized(k)
                    {
                        xcache_present = true;
                        if xc_classes != u64::MAX && (s.table_classes & xc_classes) == 0 {
                            let xc_touched = (xc_classes == 0).then(SmallVec::new);
                            match xc {
                                None => {
                                    self.synth.subgoal_cache.insert(skey, CachedSubgoal {
                                        ans: None,
                                        touched: xc_touched.clone(),
                                        subtree_classes: xc_classes,
                                    });
                                    self.lctx = saved;
                                    Self::record_touched_subtree(s, parent, xc_touched.as_deref(), xc_classes);
                                    s.table_classes |= key_bit;
                                    s.table.insert(key, Entry::cached(w, None, parent, s.gstack.len(), xc_touched, xc_classes));
                                    return Ok(());
                                }
                                Some((c, size)) if c.num_mvars == 0 && c.lparams.is_empty() => {
                                    let expr = self.fvars_in_context(self.lctx, c.expr);
                                    if self.all_fvars_in_ctx(expr, self.lctx) && !self.instance_check_may_assign(expr) {
                                        let ty = self.infer(expr)?;
                                        let akey = self.synth_alpha_key(ty);
                                        let ans = Arc::new(Answer {
                                            res: Cached { expr, num_mvars: 0, lparams: Vec::new() },
                                            ty,
                                            key: akey,
                                            size,
                                        });
                                        self.synth.subgoal_cache.insert(skey, CachedSubgoal {
                                            ans: Some(ans.clone()),
                                            touched: xc_touched.clone(),
                                            subtree_classes: xc_classes,
                                        });
                                        self.lctx = saved;
                                        Self::record_touched_subtree(s, parent, xc_touched.as_deref(), xc_classes);
                                        if let Waiter::Consumer(cn) = &w {
                                            s.rstack.push((cn.clone(), ans.clone()));
                                        }
                                        s.table_classes |= key_bit;
                                        s.table.insert(key, Entry::cached(w, Some(ans), parent, s.gstack.len(), xc_touched, xc_classes));
                                        return Ok(());
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    if !xcache_present {
                        subgoal_xkey = xk;
                    }
                }
                subgoal_cache_key = Some(skey);
            }
        }
        let candidates = self.trace_action(Class::Synth, |me| {
            let insts = me.get_instances_list(mt)?;
            let levels: Vec<SmallVec<[Level; 8]>> = if me.opts.trace_meta.any_enabled() {
                let lv: Vec<SmallVec<[Level; 8]>> = insts.iter().map(|c| match c.val {
                    CandVal::Const(_, nl) => (0..nl).map(|_| me.new_lmvar()).collect(),
                    CandVal::FVar(_) => SmallVec::new(),
                }).collect();
                me.trace_leaf(Class::Instances, |me| {
                    MsgData::ExprArray(insts.iter().zip(&lv).map(|(inst, levels)| me.candidate_expr(inst, levels)).collect())
                });
                lv
            } else {
                Vec::new()
            };
            Ok((insts, levels))
        }, |me, result| {
            let found = result.as_ref().is_ok_and(|(insts, _)| !insts.is_empty());
            let goal = me.table_goal(mt);
            (crate::md![if found { "new goal " } else { "no instances for " }, goal], true)
        });
        self.lctx = saved;
        let (insts, levels) = candidates?;
        if insts.is_empty() {
            if let Some(skey) = subgoal_cache_key {
                self.synth.subgoal_cache.insert(skey, CachedSubgoal {
                    ans: None,
                    touched: Some(SmallVec::new()),
                    subtree_classes: 0,
                });
            }
            if !self.searched_hidden.get() && self.synth.searches == s.start_searches && self.xcache_len() < 16384
                && let Some(xk) = subgoal_xkey
            {
                self.xcache_put_sized(xk, &None, 1, 0);
            }
            return Ok(());
        }
        let snap = self.snapshot(&s.base);
        if self.trace_tc {
            eprintln!("TC new goal [{}] {} ({} instances)", s.table.len(), crate::pp::pp(self, mt, 5), insts.len());
        }
        let gstack_base = s.gstack.len();
        s.gstack.push(GNode { mvar, key, snap, insts, levels, type_has_mvars: has, pops_below: std::mem::take(&mut s.pops_top) });
        s.table_classes |= key_bit;
        s.table.insert(key, Entry::open(w, subgoal_cache_key, subgoal_xkey, parent, gstack_base));
        Ok(())
    }

    fn candidate_expr(&mut self, candidate: &Cand, levels: &[Level]) -> Expr {
        match candidate.val {
            CandVal::Const(n, _) => self.st.cnst(n, levels),
            CandVal::FVar(x) => self.st.fvar(x),
        }
    }

    fn tc_generate(&mut self, s: &mut Search) -> R<()> {
        // Lean's step popping a generator with no instances left.
        if s.pops_top > 0 {
            s.pops_top -= 1;
            return Ok(());
        }
        let top = s.gstack.len() - 1;
        if s.gstack[top].insts.is_empty() {
            s.pops_top = s.gstack.pop().expect("the top generator").pops_below;
            return Ok(());
        }
        let key = s.gstack[top].key;
        if self.opts.canon_instances && !s.gstack[top].type_has_mvars
            && let Some(e) = s.table.get(&key)
            && e.answers.iter().any(|a| a.res.num_mvars == 0)
        {
            s.pops_top = s.gstack.pop().expect("the top generator").pops_below;
            return Ok(());
        }
        let inst = s.gstack[top].insts.pop().unwrap();
        let pre_us = s.gstack[top].levels.pop();
        let mvar = s.gstack[top].mvar;
        // A generator whose last instance is taken is dropped, its later pop step counted in `pops_top`: the search holds
        // only the generators with instances left, not one for every goal of a deep chain.
        let snap = if s.gstack[top].insts.is_empty() {
            let g = s.gstack.pop().expect("the top generator");
            s.pops_top = 1 + g.pops_below;
            g.snap
        } else {
            s.gstack[top].snap.clone()
        };
        self.goto(&s.base, &snap);
        let us: SmallVec<[Level; 8]> = match pre_us {
            Some(u) => u,
            None => match inst.val {
                CandVal::Const(_, nl) => (0..nl).map(|_| self.new_lmvar()).collect(),
                CandVal::FVar(_) => SmallVec::new(),
            },
        };
        if self.trace_tc {
            let v = match inst.val {
                CandVal::Const(n, _) => self.st.cnst(n, &[]),
                CandVal::FVar(x) => self.st.fvar(x),
            };
            eprintln!("TC try {}", crate::pp::pp(self, v, 2));
        }
        let E::MVar(m) = self.st.get(mvar) else { unreachable!() };
        let r = self.trace_action(Class::Apply, |me| {
            let Some(subgoals) = me.try_resolve(mvar, &inst, &us)? else { return Ok(false) };
            let snap = me.snapshot(&s.base);
            me.consume(s, CNode { mvar, key, snap, subgoals, size: 0 })?;
            Ok(true)
        }, |me, result| {
            let value = me.candidate_expr(&inst, &us);
            let mty = me.mvar_ty(m);
            let ty = me.instantiate_mvars(mty);
            (crate::md!["apply ", value, " to ", ty], matches!(result, Ok(true)))
        });
        r.map(drop)
    }

    fn try_resolve(&mut self, mvar: Expr, inst: &Cand, us: &[Level]) -> R<Option<Vec<Expr>>> {
        if let CandVal::Const(name, _) = inst.val {
            self.record_instance(name);
        }
        let E::MVar(m) = self.st.get(mvar) else { unreachable!() };
        let mt = self.mvar_ty(m);
        let saved = self.lctx;
        let lazy_mark = self.lazy_mvar_tys.mark();
        self.lctx = self.mvars[m as usize].lctx;
        let r = (|| {
            let lctx = self.lctx;
            let (xs, body) = if matches!(self.st.get(mt), E::App(..) | E::Const(..))
                && let Some(n) = self.st.const_name(self.st.app_fn(mt))
                && self.const_kind_tag(n) == Some(crate::env::Kind::INDUCT)
            {
                (Vec::new(), mt)
            } else {
                self.forall_telescope_reducing(mt)?
            };
            // getSubgoals
            // The instance's type with its universe parameters `ps` still to be replaced by `us`.
            let (mut cur, mut ps, us): (Expr, SmallVec<[Name; 8]>, &[Level]) = match inst.val {
                CandVal::Const(n, _) => {
                    let c = self.find(n).expect("instance constant");
                    (c.ty, SmallVec::from_slice(&c.lparams), us)
                }
                CandVal::FVar(x) => (self.fvars[x as usize].ty, SmallVec::new(), &[]),
            };
            let mut mvars: SmallVec<[Expr; 16]> = SmallVec::new();
            // The binders of `cur` refer to `apps[start..]`, which are substituted lazily.
            let mut apps: SmallVec<[Expr; 16]> = SmallVec::new();
            let mut start = 0;
            let mut lists = Vec::new();
            let use_lazy = xs.is_empty() && !self.opts.trace_meta.any_enabled() && !self.opts.trace_profiler;
            let (mut lparams_start, mut lparams_len) = if use_lazy && !ps.is_empty() {
                self.lazy_mvar_tys.push_lparams(&ps, us)
            } else {
                (0, 0)
            };
            let ity = loop {
                if let E::Pi(_, _, d, b) = self.st.get(cur) {
                    let dt = if use_lazy {
                        let slice = &apps[start..];
                        let has_bvar = self.st.ex.lbr(d) > 0;
                        let has_lp = lparams_len > 0 && (self.st.ex.flags(d) & crate::expr::F_LPARAM) != 0;
                        if !has_bvar && !has_lp {
                            d
                        } else {
                            let next_mvar = self.mvars.len() as u32;
                            self.lazy_mvar_tys.push_entry(
                                next_mvar,
                                d,
                                if has_bvar { slice } else { &[] },
                                if has_lp { lparams_start } else { 0 },
                                if has_lp { lparams_len } else { 0 },
                            )
                        }
                    } else {
                        let d = self.st.instantiate_rev_lparams_with(d, &apps[start..], &ps, us, &mut lists);
                        if xs.is_empty() { d } else { self.mk_forall(&xs, d)? }
                    };
                    let mv = self.new_mvar_in(dt, lctx, MKind::Natural, Name::ANON);
                    let app = if xs.is_empty() { mv } else { self.st.apps(mv, &xs) };
                    apps.push(app);
                    mvars.push(mv);
                    cur = b;
                    continue;
                }
                let t = self.st.instantiate_rev_lparams_with(cur, &apps[start..], &ps, us, &mut lists);
                // An application of an inductive type, as a class is, is its own weak head normal form.
                let h = self.st.app_fn(t);
                if let Some(n) = self.st.const_name(h)
                    && self.const_kind_tag(n) == Some(crate::env::Kind::INDUCT)
                {
                    break t;
                }
                // `instTypeBody` is the type in weak head normal form.
                let t2 = self.whnf(t)?;
                if !matches!(self.st.get(t2), E::Pi(..)) {
                    break t2;
                }
                cur = t2;
                start = apps.len();
                ps.clear();
                lparams_start = 0;
                lparams_len = 0;
            };
            for &i in inst.synth_order.iter() {
                if let Some(&g) = mvars.get(i as usize) {
                    let E::MVar(gm) = self.st.get(g) else { unreachable!() };
                    self.mvars[gm as usize].instance_typed = true;
                }
            }
            let i0 = if self.trace_tc { crate::instr::count() } else { 0 };
            self.trace_action(Class::TryResolve, |me| {
                let ok = me.is_def_eq(body, ity);
                if me.trace_tc {
                    let di = crate::instr::count() - i0;
                    eprintln!("TC   [{}K] {} =?= {} : {:?}", di / 1000, crate::pp::pp(me, body, 6), crate::pp::pp(me, ity, 6), ok);
                }
                if !ok? {
                    return Ok(None);
                }
                let head = match inst.val {
                    CandVal::Const(n, _) => me.st.cnst(n, us),
                    CandVal::FVar(x) => me.st.fvar(x),
                };
                let val = me.st.apps(head, &apps);
                let lam = if xs.is_empty() { val } else { me.mk_lambda_eta_pub(&xs, val)? };
                let body_i = me.instantiate_mvars(body);
                if !me.st.has_mvar(body_i) {
                    if !me.is_assigned(m) {
                        me.assign(m, lam);
                    }
                } else if !me.is_def_eq(mvar, lam)? {
                    return Ok(None);
                }
                let subgoals: Vec<Expr> = inst.synth_order.iter().filter_map(|&i| mvars.get(i as usize).copied()).collect();
                Ok(Some(subgoals))
            }, |me, result| {
                let lhs = me.instantiate_mvars(body);
                let rhs = me.instantiate_mvars(ity);
                (crate::md![lhs, " ≟ ", rhs], matches!(result, Ok(Some(_))))
            })
        })();
        self.lctx = saved;
        if !matches!(r, Ok(Some(_))) {
            self.lazy_mvar_tys.truncate(lazy_mark);
        }
        r
    }

    fn consume(&mut self, s: &mut Search, mut cn: CNode) -> R<()> {
        self.goto(&s.base, &cn.snap);
        cn.subgoals.retain(|&g| match self.st.get(g) {
            E::MVar(m) => !self.is_assigned(m),
            _ => true,
        });
        let Some(&g) = cn.subgoals.first() else {
            return self.add_answer(s, cn);
        };
        let E::MVar(gm) = self.st.get(g) else { unreachable!() };
        let gt = self.mvar_ty(gm);
        let key = self.table_key(gt);
        if s.table.contains_key(&key) {
            Self::on_existing_table_hit(s, cn.key, key);
            let entry = s.table.get_mut(&key).unwrap();
            for a in entry.answers.clone() {
                s.rstack.push((cn.clone(), a));
            }
            entry.waiters.push(Waiter::Consumer(cn));
            return Ok(());
        }
        if let Some((ty2, transformer)) = self.remove_unused_arguments(g)? {
            let key2 = self.table_key(ty2);
            if s.table.contains_key(&key2) {
                Self::on_existing_table_hit(s, cn.key, key2);
                let answers: Vec<Arc<Answer>> = s.table.get(&key2).unwrap().answers.clone();
                let mut transformed = Vec::new();
                for a in answers {
                    let v = self.instantiate_mvars(a.res.expr);
                    let tr = self.st.beta(transformer, &[v]);
                    let ty = self.infer(tr)?;
                    let key = self.synth_alpha_key(ty);
                    transformed.push(Arc::new(Answer { res: Cached { expr: tr, num_mvars: a.res.num_mvars, lparams: a.res.lparams.clone() }, ty, key, size: a.size }));
                }
                for a in transformed {
                    s.rstack.push((cn.clone(), a));
                }
                s.table.get_mut(&key2).unwrap().waiters.push(Waiter::Consumer(cn));
                return Ok(());
            }
            let lctx = self.mvars[gm as usize].lctx;
            let g2 = self.new_mvar_in(ty2, lctx, MKind::Natural, Name::ANON);
            let snap = self.snapshot(&s.base);
            let mut subgoals = vec![g2];
            subgoals.extend(cn.subgoals.iter().copied());
            let cn2 = CNode { mvar: cn.mvar, key: cn.key, snap: snap.clone(), subgoals, size: cn.size };
            return self.new_subgoal(s, snap, key2, g2, Waiter::Consumer(cn2));
        }
        let snap = cn.snap.clone();
        self.new_subgoal(s, snap, key, g, Waiter::Consumer(cn))
    }

    /// `removeUnusedArguments?`: the goal type without the binders its body
    /// does not use, and the function turning a solution of it into one of the goal.
    pub(crate) fn remove_unused_arguments(&mut self, g: Expr) -> R<Option<(Expr, Expr)>> {
        let E::MVar(gm) = self.st.get(g) else { return Ok(None) };
        let t = self.mvar_ty(gm);
        let t = self.instantiate_mvars(t);
        let mut unused = false;
        let mut b = t;
        while let E::Pi(_, _, _, body) = self.st.get(b) {
            if !self.st.has_loose_bvar(body, 0) {
                unused = true;
                break;
            }
            b = body;
        }
        if !unused {
            return Ok(None);
        }
        let saved = self.lctx;
        self.lctx = self.mvars[gm as usize].lctx;
        let r = (|| {
            let (xs, body) = self.forall_telescope(t);
            let mut ys: Vec<Expr> = Vec::new();
            for &x in xs.iter().rev() {
                let xid = self.fvar_id(x);
                let used = self.depends_on_fvar(body, xid) || ys.iter().any(|&y| {
                    let yt = self.fvars[self.fvar_id(y) as usize].ty;
                    self.depends_on_fvar(yt, xid)
                });
                if used {
                    ys.insert(0, x);
                }
            }
            let ty2 = self.mk_forall(&ys, body)?;
            let fname = self.st.names.of("redf");
            let f = self.push_local_raw(fname, ty2, None, BI::Default);
            let fys = self.st.apps(f, &ys);
            let inner = self.mk_lambda_eta_pub(&xs, fys)?;
            let tr = self.mk_lambda_eta_pub(&[f], inner)?;
            self.trace_leaf(Class::UnusedArgs, |_| crate::md![t, "\nhas unused arguments, reduced type",
                MsgData::Indent(ty2), "\nTransformer", MsgData::Indent(tr)]);
            Ok(Some((ty2, tr)))
        })();
        self.lctx = saved;
        r
    }
    pub(crate) fn depends_on_fvar(&mut self, e: Expr, x: u32) -> bool {
        let e = self.instantiate_mvars(e);
        self.mentions_fvar_pub(e, x)
    }

    fn add_answer(&mut self, s: &mut Search, cn: CNode) -> R<()> {
        self.goto(&s.base, &cn.snap);
        let E::MVar(id) = self.st.get(cn.mvar) else { unreachable!() };
        let ty = self.mvar_ty(id);
        if cn.size as u64 >= self.opts.synth_max_size {
            s.hit_max_size = true;
            Self::taint_ancestors(s, Some(cn.key));
            self.trace_leaf(Class::Answer, |me| {
                crate::md!["❌️ ", me.instantiate_mvars(ty), MsgData::Line,
                    format!("(size: {} ≥ {})", cn.size, me.opts.synth_max_size)]
            });
            return Ok(());
        }
        self.trace_action(Class::Answer, |me| me.insert_answer(s, cn), |me, _| {
            (me.instantiate_mvars(ty).into(), true)
        })
    }

    fn insert_answer(&mut self, s: &mut Search, cn: CNode) -> R<()> {
        let v = self.instantiate_mvars(cn.mvar);
        self.trace_leaf(Class::NewAnswer, |_| crate::md![format!("size: {}, val: ", cn.size), v]);
        let res = self.abstract_mvars(v)?;
        let ty = self.infer(res.expr)?;
        let key = self.synth_alpha_key(ty);
        let ans = Arc::new(Answer { res, ty, key, size: cn.size + 1 });
        let rstack_empty = s.rstack.is_empty();
        let (is_multi, root_hit, cache_keys, meta) = {
            let Some(entry) = s.table.get_mut(&cn.key) else { return Ok(()) };
            if entry.answers.iter().any(|a| a.key == ans.key) {
                return Ok(());
            }
            entry.answers.push(ans.clone());
            let is_multi = entry.answers.len() > 1;
            let ground_first = !is_multi && ans.res.num_mvars == 0 && ans.res.lparams.is_empty() && !entry.tainted && !s.hit_max_size;
            let cache_keys = if ground_first {
                (entry.subgoal_cache_key.take(), entry.subgoal_xkey.take())
            } else {
                (None, None)
            };
            let mut root_hit = false;
            let n = entry.waiters.len();
            for i in 0..n {
                match &entry.waiters[i] {
                    Waiter::Root => {
                        if ans.res.num_mvars == 0 {
                            s.result = Some(ans.res.clone());
                            root_hit = true;
                        } else {
                            self.trace_leaf(Class::Synth, |me| {
                                let value = me.open_abstract(&ans.res);
                                crate::md!["skip answer containing metavariables ", value]
                            });
                        }
                    }
                    Waiter::Consumer(c) => s.rstack.push((c.clone(), ans.clone())),
                }
            }
            let meta = if ground_first && (root_hit || cache_keys.0.is_some() || cache_keys.1.is_some()) {
                Some((
                    entry.gstack_base,
                    entry.had_multi_answer,
                    (!entry.touched_overflow).then(|| entry.touched.clone()),
                    entry.subtree_classes,
                ))
            } else {
                None
            };
            (is_multi, root_hit, cache_keys, meta)
        };
        if is_multi {
            Self::mark_multi_answer(s, Some(cn.key));
        }
        let reuse = meta.map(|(gstack_base, had_multi_answer, entry_touched, entry_classes)| {
            let has_live_child_gen = s.gstack.get(gstack_base..).is_some_and(|slice| {
                slice.iter().any(|g| {
                    g.key != cn.key
                        && !g.insts.is_empty()
                        && !(self.opts.canon_instances
                            && !g.type_has_mvars
                            && s.table.get(&g.key).is_some_and(|e| e.answers.iter().any(|a| a.res.num_mvars == 0)))
                })
            });
            if !had_multi_answer && rstack_empty && !has_live_child_gen {
                (entry_touched, entry_classes)
            } else {
                (None, u64::MAX)
            }
        });
        if root_hit {
            s.result_summary = match &reuse {
                Some((touched, subtree_classes)) => RootSummary {
                    ans: Some(ans.clone()),
                    size: ans.size,
                    touched: touched.clone(),
                    subtree_classes: *subtree_classes,
                },
                None => RootSummary::top_level_only(ans.size),
            };
        }
        if (cache_keys.0.is_some() || cache_keys.1.is_some()) && self.all_fvars_below(ans.res.expr, s.base_fvars) {
            let (touched, subtree_classes) = reuse.unwrap_or((None, u64::MAX));
            if let Some(skey) = cache_keys.0 {
                self.synth.subgoal_cache.insert(skey, CachedSubgoal {
                    ans: Some(ans.clone()),
                    touched,
                    subtree_classes,
                });
            }
            if !self.searched_hidden.get() && self.synth.searches == s.start_searches && self.xcache_len() < 16384
                && let Some(xk) = cache_keys.1
            {
                self.xcache_put_sized(xk, &Some(ans.res.clone()), ans.size, subtree_classes);
            }
        }
        Ok(())
    }

    fn tc_resume(&mut self, s: &mut Search, cn: CNode, ans: Arc<Answer>) -> R<()> {
        let g = cn.subgoals[0];
        self.goto(&s.base, &cn.snap);
        let E::MVar(gm) = self.st.get(g) else { unreachable!() };
        let saved = self.lctx;
        self.lctx = self.mvars[gm as usize].lctx;
        let val = self.open_abstract(&ans.res);
        self.lctx = saved;
        if !self.is_def_eq(g, val)? {
            return Ok(());
        }
        let E::MVar(parent) = self.st.get(cn.mvar) else { unreachable!() };
        let (goal, subgoal) = if self.trace_enabled(Class::Resume) || self.opts.trace_profiler {
            let after = self.snapshot(&s.base);
            self.goto(&s.base, &cn.snap);
            let pty = self.mvar_ty(parent);
            let gty = self.mvar_ty(gm);
            let goal = self.instantiate_mvars(pty);
            let subgoal = self.instantiate_mvars(gty);
            self.goto(&s.base, &after);
            (goal, subgoal)
        } else {
            (Expr(0), Expr(0))
        };
        let size = cn.size + ans.size;
        let cnode = CNode {
            mvar: cn.mvar, key: cn.key, snap: self.snapshot(&s.base),
            subgoals: cn.subgoals[1..].to_vec(), size,
        };
        self.trace_action(Class::Resume, |me| {
            me.trace_leaf(Class::Resume, |_| format!("size: {size}").into());
            me.consume(s, cnode)
        }, |me, _| {
            let answer = me.instantiate_mvars(ans.ty);
            let msg = crate::md!["propagating ", answer, " to subgoal ", subgoal, " of ", goal];
            (msg, true)
        })
    }

    /// Lean's `mkLambdaFVars xs v (etaReduce := true)`: `v`'s metavariables instantiated, and each binder, from the
    /// innermost out, dropped when its body is `f x` with `f` not mentioning `x` (`mkLambda'`).
    pub fn mk_lambda_eta_pub(&mut self, xs: &[Expr], v: Expr) -> R<Expr> {
        if xs.is_empty() {
            return Ok(v);
        }
        let v = self.instantiate_mvars(v);
        let r = self.mk_lambda(xs, v)?;
        Ok(self.eta_binders(r, xs.len()))
    }

    fn eta_binders(&mut self, e: Expr, n: usize) -> Expr {
        if n == 0 {
            return e;
        }
        let E::Lam(x, bi, t, old_body) = self.st.get(e) else { return e };
        let b = self.eta_binders(old_body, n - 1);
        if let E::App(f, a) = self.st.get(b)
            && matches!(self.st.get(a), E::BVar(0))
            && !self.st.has_loose_bvar(f, 0)
        {
            return self.st.lower_loose(f, 0, 1);
        }
        if b == old_body { e } else { self.st.lam(x, bi, t, b) }
    }

    /// Lean's `synthPending`: try to synthesize the instance metavariable `m` now.
    pub fn synth_pending(&mut self, m: u32) -> R<bool> {
        let (kind, lctx) = {
            let d = &self.mvars[m as usize];
            (d.kind, d.lctx)
        };
        if kind == MKind::SyntheticOpaque || self.is_assigned(m) {
            return Ok(false);
        }
        let ty = self.mvar_ty(m);
        let saved = std::mem::replace(&mut self.lctx, lctx);
        let class = self.is_class(ty);
        if !matches!(class, Ok(Some(_))) {
            self.lctx = saved;
            return class.map(|_| false);
        }
        if self.synth.pending_depth > self.opts.max_synth_pending_depth {
            self.trace_leaf(Class::Pending, |_| "too many nested synthPending invocations".into());
            self.record_synth_pending_failure(ty);
            self.lctx = saved;
            return Ok(false);
        }
        self.synth.pending_depth += 1;
        self.trace_leaf(Class::Pending, |me| crate::md!["synthPending ", me.st.mvar(m)]);
        let r = self.synth_instance(ty);
        self.lctx = saved;
        self.synth.pending_depth -= 1;
        match r {
            Ok(Some(v)) => {
                if self.is_assigned(m) {
                    return Ok(false);
                }
                self.assign(m, v);
                Ok(true)
            }
            Ok(None) => Ok(false),
            Err(ex) if ex.is_stuck() => Ok(false),
            Err(e) => Err(e),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Env, Store};

    /// An answer found where a search fixed its goal's universe metavariable to a parameter answers a goal with that
    /// parameter, not one of the same shape with a fresh universe metavariable (Mathlib's `Ordinal.isClosedBelow_iff`:
    /// `Set.instMembership.{u+1} Ordinal.{u}` for `Membership _ (Set Ordinal.{?u})` gave the theorem universe `u`).
    #[test]
    fn cached_answer_universes_occur_in_the_goal() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let (class, instance) = (m.n("Class"), m.n("instance"));
        let name = m.n("u");
        let u = m.st.lv.param(name);
        let answer = Some(Cached { expr: m.st.cnst(instance, &[u]), num_mvars: 0, lparams: Vec::new() });
        let fresh = m.new_lmvar();
        let open = m.st.cnst(class, &[fresh]);
        assert!(!m.answer_levels_in_goal(&answer, open));
        let fixed = m.st.cnst(class, &[u]);
        assert!(m.answer_levels_in_goal(&answer, fixed));
        let ground = Some(Cached { expr: m.st.cnst(instance, &[]), num_mvars: 0, lparams: Vec::new() });
        assert!(m.answer_levels_in_goal(&ground, open));
    }

    // leap-elab makes closed terms in its lasting segment as it goes; Shomei promotes a declaration's terms when the declaration is kept.
    #[cfg(any())]
    #[test]
    fn synthesis_key_survives_persisting_the_type() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let class = m.st.names.of("PersistentClass");
        let level = m.st.lv.param(m.st.names.of("u"));
        let class = m.st.cnst(class, &[level]);
        let value = m.st.nat_lit(37);
        let ty = m.st.app(class, value);
        let before = m.synth_alpha_key(ty);
        let persisted = m.st.persist(ty).unwrap();
        assert_eq!(ty, persisted, "a closed term is made persisted");
        assert_eq!(before, m.synth_alpha_key(persisted));
        let rebuilt = m.st.app(class, value);
        assert_eq!(before, m.synth_alpha_key(rebuilt));
    }

    #[test]
    fn cached_instance_retains_the_first_alpha_equivalent_type() {
        use crate::{env::{Const, Kind}, info::ClassInfo};
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let prop = m.st.prop();
        let function = m.st.pi(Name::ANON, BI::Default, prop, prop);
        let class = m.n("Class");
        let class_type = m.st.pi(Name::ANON, BI::Default, function, prop);
        m.env.push(Const { name: class, lparams: vec![], ty: class_type, kind: Kind::Axiom, unsafe_: false });
        m.info.classes.insert(class, ClassInfo::default());
        let class_expr = m.st.cnst(class, &[]);
        let body = m.st.bvar(0);
        let x = m.n("first");
        let y = m.n("second");
        let first = m.st.lam(x, BI::Default, prop, body);
        let second = m.st.lam(y, BI::Implicit, prop, body);
        let first_type = m.st.app(class_expr, first);
        let second_type = m.st.app(class_expr, second);
        let instance = m.n("instance");
        m.env.push(Const { name: instance, lparams: vec![], ty: first_type, kind: Kind::Axiom, unsafe_: false });
        let value = m.st.cnst(instance, &[]);
        let first_key = m.synth_alpha_key(first_type);
        m.synth.cache.insert((m.synth.view, vec![], first_key, 0, m.synth_cache_flags()), Some(Cached { expr: value, num_mvars: 0, lparams: vec![] }));
        assert_eq!(m.synth_instance(second_type).unwrap(), Some(value));
        assert_eq!(m.table_key(first_type), m.table_key(second_type));
        let different = m.st.lam(y, BI::Default, prop, prop);
        let different = m.st.app(class_expr, different);
        assert_ne!(m.table_key(first_type), m.table_key(different));
    }

    /// Lean runs a nonempty `zetaDeltaSet` and zeta tracking on fresh caches (`withFreshCache`): instance answers
    /// found under a set are keyed by it, and those found under tracking leave with it.
    #[test]
    fn instance_answers_stay_in_a_scope_on_fresh_caches() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let outside = m.synth_cache_flags();
        let saved = m.enter_zeta_delta(false, std::iter::once(0).collect());
        let first = m.synth_cache_flags();
        m.exit_zeta_delta(saved);
        let saved = m.enter_zeta_delta(false, [0, 1].into_iter().collect());
        let second = m.synth_cache_flags();
        m.exit_zeta_delta(saved);
        assert!(outside != first && outside != second && first != second);
        assert_eq!(outside, m.synth_cache_flags());
        let prop = m.st.prop();
        let outer = (m.synth.view, vec![], prop, 0, outside);
        m.synth.cache.insert(outer.clone(), None);
        let saved = m.enter_zeta_tracking();
        assert!(m.synth.cache.is_empty());
        let bvar = m.st.bvar(0);
        let inner = (m.synth.view, vec![], bvar, 0, outside);
        m.synth.cache.insert(inner.clone(), None);
        m.exit_zeta_tracking(saved);
        assert!(m.synth.cache.contains_key(&outer) && !m.synth.cache.contains_key(&inner));
    }

    #[test]
    fn abstract_shared_dependent_metavariables_preserves_binder_order() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let u = m.new_lmvar();
        let sort = m.st.sort(u);
        let a = m.new_mvar(sort, MKind::Natural);
        let b = m.new_mvar(a, MKind::Natural);
        let eq = m.st.cnst(m.k.eq, &[u]);
        let mut body = m.st.apps(eq, &[a, b, b]);
        let and = m.n("And");
        let and = m.st.cnst(and, &[]);
        for _ in 0..18 {
            body = m.st.apps(and, &[body, body]);
        }
        let ctx = m.lctx;
        let result = m.abstract_mvars(body).unwrap();
        assert_eq!(m.lctx, ctx);
        assert_eq!(result.num_mvars, 2);
        assert_eq!(result.lparams.len(), 1);
        let u = m.st.lv.param(result.lparams[0]);
        let sort = m.st.sort(u);
        let a = m.st.bvar(1);
        let b = m.st.bvar(0);
        let eq = m.st.cnst(m.k.eq, &[u]);
        let mut expected = m.st.apps(eq, &[a, b, b]);
        for _ in 0..18 {
            expected = m.st.apps(and, &[expected, expected]);
        }
        let inner = m.st.lam(Name::ANON, BI::Default, b, expected);
        let expected = m.st.lam(Name::ANON, BI::Default, sort, inner);
        assert_eq!(result.expr, expected);
    }

    #[test]
    fn abstracting_equal_answers_gives_equal_results() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let abstract_sort = |m: &mut Meta| {
            let u = m.new_lmvar();
            let sort = m.st.sort(u);
            m.abstract_mvars(sort).unwrap()
        };
        let first = abstract_sort(&mut m);
        let second = abstract_sort(&mut m);
        assert_eq!(first.lparams, second.lparams);
        assert_eq!(first.expr, second.expr);
    }

    fn add_test_class(m: &mut Meta, name: &str, ty: Expr) -> (Name, Expr) {
        use crate::{env::{Const, Kind}, info::ClassInfo};
        let n = m.n(name);
        m.env.push(Const { name: n, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false });
        m.info.classes.insert(n, ClassInfo::default());
        (n, m.st.cnst(n, &[]))
    }

    fn add_test_inst(
        m: &mut Meta,
        name: &str,
        class: Name,
        ty: Expr,
        prio: u32,
        synth_order: Vec<u32>,
        keys: Vec<String>,
    ) -> Expr {
        use crate::{env::{Const, Kind}, info::ALWAYS, record::Record};
        let n = m.n(name);
        m.env.push(Const { name: n, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false });
        let index = m.info.instances.len();
        let record = Record::Instance {
            name: n,
            class: Some(class),
            priority: prio.into(),
            scope: None,
            synth_order,
            keys,
        };
        assert!(m.info.add_record(&mut m.st.names, &record, ALWAYS));
        m.index_instance_registration(index as u32);
        m.extend_instance_view(index, false);
        m.st.cnst(n, &[])
    }

    #[test]
    fn cycle_tainted_subgoal_is_not_cached() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let prop = m.st.prop();
        let (ca, a) = add_test_class(&mut m, "CycleA", prop);
        let (cb, b) = add_test_class(&mut m, "CycleB", prop);
        let b_to_a = m.st.pi(Name::ANON, BI::Inst, b, a);
        let a_to_b = m.st.pi(Name::ANON, BI::Inst, a, b);
        let a_from_b = add_test_inst(&mut m, "a_from_b", ca, b_to_a, 1000, vec![0], vec!["const:CycleA:0".into()]);
        let b_from_a = add_test_inst(&mut m, "b_from_a", cb, a_to_b, 1000, vec![0], vec!["const:CycleB:0".into()]);
        let b_fallback = add_test_inst(&mut m, "b_fallback", cb, b, 500, vec![], vec!["const:CycleB:0".into()]);
        let a_direct = add_test_inst(&mut m, "a_direct", ca, a, 500, vec![], vec!["const:CycleA:0".into()]);
        m.prepare_instance_indexes();

        let expected_a = m.st.app(a_from_b, b_fallback);
        let expected_b = m.st.app(b_from_a, a_direct);
        assert_eq!(m.synth_instance(a).unwrap(), Some(expected_a));
        assert_eq!(m.synth_instance(b).unwrap(), Some(expected_b));
        m.synth.clear_answers();
        assert_eq!(m.synth_instance(b).unwrap(), Some(expected_b));
    }

    #[test]
    fn cached_subgoal_skipped_when_subtree_collides_with_table() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let prop = m.st.prop();
        let (ce, e) = add_test_class(&mut m, "CollE", prop);
        let (cr, r) = add_test_class(&mut m, "CollR", prop);
        let e_to_r = m.st.pi(Name::ANON, BI::Inst, e, r);
        let r_to_e = m.st.pi(Name::ANON, BI::Inst, r, e);
        let _r_from_e = add_test_inst(&mut m, "r_from_e", cr, e_to_r, 1000, vec![0], vec!["const:CollR:0".into()]);
        let r_fallback = add_test_inst(&mut m, "r_fallback", cr, r, 500, vec![], vec!["const:CollR:0".into()]);
        let e_from_r = add_test_inst(&mut m, "e_from_r", ce, r_to_e, 1000, vec![0], vec!["const:CollE:0".into()]);
        m.prepare_instance_indexes();

        let expected_e = m.st.app(e_from_r, r_fallback);
        assert_eq!(m.synth_instance(e).unwrap(), Some(expected_e));
        assert_eq!(m.synth_instance(r).unwrap(), Some(r_fallback));
        // Clear declaration-local caches so only xcache retains `E`.
        m.synth.clear_answers();
        assert_eq!(m.synth_instance(r).unwrap(), Some(r_fallback));
    }

    #[test]
    fn multi_answer_subgoal_matches_cold_search_order() {
        use crate::env::{Const, Kind};
        let build = || {
            let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
            let prop = m.st.prop();
            let t_name = m.n("Tag");
            m.env.push(Const { name: t_name, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false });
            let t = m.st.cnst(t_name, &[]);
            let t1_name = m.n("t1");
            let t2_name = m.n("t2");
            m.env.push(Const { name: t1_name, lparams: vec![], ty: t, kind: Kind::Axiom, unsafe_: false });
            m.env.push(Const { name: t2_name, lparams: vec![], ty: t, kind: Kind::Axiom, unsafe_: false });
            let t1 = m.st.cnst(t1_name, &[]);
            let t2 = m.st.cnst(t2_name, &[]);
            let t_to_prop = m.st.pi(Name::ANON, BI::Default, t, prop);
            let (cm, m_cls) = add_test_class(&mut m, "MultiM", t_to_prop);
            let (cp, p_cls) = add_test_class(&mut m, "MultiP", t_to_prop);
            let (ca, a_cls) = add_test_class(&mut m, "MultiA", prop);
            let (cb, b_cls) = add_test_class(&mut m, "MultiB", prop);
            let (ctop, top_cls) = add_test_class(&mut m, "MultiTop", prop);

            let m_t1 = m.st.app(m_cls, t1);
            let m_t2 = m.st.app(m_cls, t2);
            let p_t1 = m.st.app(p_cls, t1);
            let m1 = add_test_inst(&mut m, "m1", cm, m_t1, 500, vec![], vec!["const:MultiM:1".into(), "const:t1:0".into()]);
            let m2 = add_test_inst(&mut m, "m2", cm, m_t2, 1000, vec![], vec!["const:MultiM:1".into(), "const:t2:0".into()]);
            let p1 = add_test_inst(&mut m, "p1", cp, p_t1, 1000, vec![], vec!["const:MultiP:1".into(), "const:t1:0".into()]);

            // a_inst : (x : Tag) -> [MultiM x] -> [MultiP x] -> MultiA
            let x = m.n("x");
            let b0 = m.st.bvar(0);
            let b1 = m.st.bvar(1);
            let m_x = m.st.app(m_cls, b0);
            let p_x = m.st.app(p_cls, b1);
            let a_ty = m.st.pi(Name::ANON, BI::Inst, p_x, a_cls);
            let a_ty = m.st.pi(Name::ANON, BI::Inst, m_x, a_ty);
            let a_ty = m.st.pi(x, BI::Implicit, t, a_ty);
            let a_inst = add_test_inst(&mut m, "a_inst", ca, a_ty, 1000, vec![1, 2], vec!["const:MultiA:0".into()]);

            // b_inst : (x : Tag) -> [MultiM x] -> MultiB
            let b_ty = m.st.pi(Name::ANON, BI::Inst, m_x, b_cls);
            let b_ty = m.st.pi(x, BI::Implicit, t, b_ty);
            let b_inst = add_test_inst(&mut m, "b_inst", cb, b_ty, 1000, vec![1], vec!["const:MultiB:0".into()]);

            // top_inst : [MultiA] -> [MultiB] -> MultiTop
            let top_ty = m.st.pi(Name::ANON, BI::Inst, b_cls, top_cls);
            let top_ty = m.st.pi(Name::ANON, BI::Inst, a_cls, top_ty);
            let top_inst = add_test_inst(&mut m, "top_inst", ctop, top_ty, 1000, vec![0, 1], vec!["const:MultiTop:0".into()]);
            m.prepare_instance_indexes();
            let a_ans = m.st.apps(a_inst, &[t1, m1, p1]);
            let b_t1 = m.st.apps(b_inst, &[t1, m1]);
            let b_t2 = m.st.apps(b_inst, &[t2, m2]);
            let top_t1 = m.st.apps(top_inst, &[a_ans, b_t1]);
            (m, a_cls, b_cls, top_cls, a_ans, b_t2, top_t1)
        };

        // Cold search produces `top_inst (a_inst t1 m1 p1) (b_inst t1 m1)` because `M ?x` has `[m2, m1]` in table.
        let (mut cold, _, _, top_cls, _, _, expected_top) = build();
        assert_eq!(cold.synth_instance(top_cls).unwrap(), Some(expected_top));

        // Warm search (both `subgoal_cache` and `xcache` populated by standalone `A` and `B`) must match cold.
        let (mut warm, a_cls, b_cls, top_cls, expected_a, expected_b_standalone, expected_top) = build();
        assert_eq!(warm.synth_instance(a_cls).unwrap(), Some(expected_a));
        assert_eq!(warm.synth_instance(b_cls).unwrap(), Some(expected_b_standalone));
        assert_eq!(warm.synth_instance(top_cls).unwrap(), Some(expected_top));

        // Also test when only `xcache` is warm.
        warm.synth.clear_answers();
        assert_eq!(warm.synth_instance(top_cls).unwrap(), Some(expected_top));
    }

    #[test]
    fn profiler_threshold_zero_keeps_synthesized_mvar_types_materialized() {
        use crate::env::{Const, Kind};
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let prop = m.st.prop();
        let one = m.st.lv.one();
        let type0 = m.st.sort(one);
        let tag = m.n("Tag");
        m.env.push(Const { name: tag, lparams: vec![], ty: type0, kind: Kind::Axiom, unsafe_: false });
        let tag_e = m.st.cnst(tag, &[]);
        let t1 = m.n("t1");
        m.env.push(Const { name: t1, lparams: vec![], ty: tag_e, kind: Kind::Axiom, unsafe_: false });
        let t1_e = m.st.cnst(t1, &[]);

        let cls = m.n("ProfCls");
        let cls_ty = m.st.pi(Name::ANON, BI::Default, tag_e, prop);
        m.env.push(Const { name: cls, lparams: vec![], ty: cls_ty, kind: Kind::Axiom, unsafe_: false });
        m.info.classes.insert(cls, crate::info::ClassInfo::default());
        let cls_e = m.st.cnst(cls, &[]);

        let sub = m.n("ProfSub");
        m.env.push(Const { name: sub, lparams: vec![], ty: cls_ty, kind: Kind::Axiom, unsafe_: false });
        m.info.classes.insert(sub, crate::info::ClassInfo::default());
        let sub_e = m.st.cnst(sub, &[]);

        // inst : (x : Tag) -> [ProfSub x] -> ProfCls x (dependent binder so lazy_mvar_tys would fire)
        let x = m.n("x");
        let b0 = m.st.bvar(0);
        let b1 = m.st.bvar(1);
        let sub_b0 = m.st.app(sub_e, b0);
        let cls_b1 = m.st.app(cls_e, b1);
        let inner = m.st.pi(Name::ANON, BI::Inst, sub_b0, cls_b1);
        let inst_ty = m.st.pi(x, BI::Implicit, tag_e, inner);
        add_test_inst(&mut m, "prof_inst", cls, inst_ty, 1000, vec![1], vec!["const:ProfCls:1".into(), "*".into()]);
        m.prepare_instance_indexes();

        // Enable profiler with threshold 0 and no trace.Meta.* classes: synthesis fails and truncates lazy_mvar_tys,
        // while trace_journal retains captured tryResolve events referencing candidate metavariables.
        m.opts.trace_profiler = true;
        m.opts.trace_profiler_heartbeats = true;
        m.opts.trace_profiler_threshold = 0;

        let goal = m.st.app(cls_e, t1_e);
        assert_eq!(m.synth_instance(goal).unwrap(), None);
        assert!(m.lazy_mvar_tys.entries.is_empty());

        let events = m.trace_journal.take();
        assert!(!events.is_empty(), "profiler threshold 0 should record trace events");
        for i in 0..m.mvars.len() {
            let ty = m.mvar_ty(i as u32);
            assert!(ty.0 < super::super::LAZY_TY_BASE, "mvar {i} still had unmaterialized lazy type");
        }
    }
}
