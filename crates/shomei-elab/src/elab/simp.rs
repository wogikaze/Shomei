//! The simplifier (Lean's `Meta.Tactic.Simp`): rewriting with simp sets, congruence and
//! discharging, over any core.
//!
//! `simp e` returns `e'` and a proof of `e = e'` (none when they are definitionally equal by
//! reduction or `rfl` lemmas). As in Lean, a term is first given to the `pre` procedures (rewriting
//! with `↓` lemmas and pre simprocs), then reduced (beta, projections, matchers, `let`, unfolding),
//! then its parts are simplified (congruence), then the `post` procedures run (rewriting with
//! lemmas and post simprocs), and the result is simplified again until nothing changes.
#![forbid(unsafe_code)]
use super::Elab;
use super::congr_simp::SimpCongrTheorem;
use super::lean_meta::traces::Part as TracePart;
use crate::meta::trace::Class as TraceClass;
use crate::syntax::Syntax;
use crate::core::Core;
use crate::expr::{BI, E, Expr, ProjIndex};
use crate::level::{Level, Levels};
use crate::meta::defeq::Cfg;
use crate::meta::discr::{SimpMatch, SimpMatchTree, Trie};
use crate::meta::{Ex, R, Transparency as T, err};
use crate::name::Name;
use rustc_hash::{FxHashMap, FxHashSet};

const GROUND_TRACE: &str = "Meta.Tactic.simp.ground";

/// A simplification result: the new term and a proof of `e = expr`, if not by reflexivity.
#[derive(Clone, Copy, Debug)]
pub struct SRes {
    pub expr: Expr,
    pub proof: Option<Expr>,
    /// Whether the result can be memoized for this expression.
    pub cache: bool,
}

impl SRes {
    pub fn new(expr: Expr, proof: Option<Expr>) -> SRes {
        SRes { expr, proof, cache: true }
    }

    pub fn same(e: Expr) -> SRes {
        SRes::new(e, None)
    }
}

/// `simpHaveTelescopeAux`'s result (Lean's `SimpHaveResult`): the simplified term and the original one in
/// `(fun x => b) v` form, their type, the simplified term in `have` form, and the proof `init = expr`.
struct HaveRes {
    expr: Expr,
    ty: Expr,
    init: Expr,
    result: Expr,
    proof: Expr,
    modified: bool,
}

pub(crate) enum Step {
    Done(SRes),
    Visit(SRes),
    Continue(Option<SRes>),
}

#[derive(Clone, Copy)]
pub struct SimpCfg {
    pub max_steps: u32,
    pub single_pass: bool,
    pub max_discharge_depth: u32,
    pub dsimp: bool,
    pub instances: bool,
    pub fail_if_unchanged: bool,
    pub zeta_delta: bool,
    pub zeta_unused: bool,
    pub zeta: bool,
    pub zeta_have: bool,
    pub let_to_have: bool,
    pub beta: bool,
    pub eta: bool,
    /// Lean's `EtaStructMode`: all, notClasses, or none.
    pub eta_struct: u8,
    pub proj: bool,
    pub memoize: bool,
    pub catch_runtime: bool,
    pub bit_vec_of_nat: bool,
    pub warn_exponents: bool,
    pub ground: bool,
    pub index: bool,
    pub suggestions: bool,
    pub max_suggestions: Option<u32>,
    pub locals: bool,
    /// Matcher and recursor applications reduced or rewritten by their equations (`simpMatch`).
    pub iota: bool,
    /// The hypotheses of an implication, and binders that are proofs, become local theorems for
    /// what is under them (`withNewLemmas`).
    pub contextual: bool,
    /// Definitions to unfold are unfolded also when partially applied.
    pub unfold_partial_app: bool,
    /// Unfold recursive definitions and matches that reduce on their discriminants.
    pub auto_unfold: bool,
    /// Closed propositions are decided (`simpUsingDecide`).
    pub decide: bool,
    /// Linear arithmetic normalization (`simpArith`).
    pub arith: bool,
    /// A `rfl` theorem's rewrite leaves its proof implicit (`implicitDefEqProofs`).
    pub implicit_def_eq_proofs: bool,
    /// Congruence through the `f.congr_simp` theorems, realized when missing (`congrConsts`).
    pub congr_consts: bool,
}

impl Default for SimpCfg {
    fn default() -> Self {
        SimpCfg {
            max_steps: 100_000,
            single_pass: false,
            max_discharge_depth: 2,
            dsimp: true,
            instances: false,
            fail_if_unchanged: true,
            zeta_delta: false,
            zeta_unused: true,
            zeta: true,
            zeta_have: true,
            let_to_have: true,
            beta: true,
            eta: true,
            eta_struct: 0,
            proj: true,
            memoize: true,
            catch_runtime: true,
            bit_vec_of_nat: true,
            warn_exponents: true,
            ground: false,
            index: true,
            suggestions: false,
            max_suggestions: None,
            locals: false,
            iota: true,
            contextual: false,
            unfold_partial_app: false,
            auto_unfold: false,
            decide: false,
            arith: false,
            implicit_def_eq_proofs: true,
            congr_consts: true,
        }
    }
}

impl SimpCfg {
    /// The reduction settings for a global simp theorem's keys (Lean's `simpGlobalConfig`).
    pub(super) fn global_index() -> Self {
        Self { iota: false, ..Self::default() }
    }

    pub fn neutral() -> Self {
        Self {
            zeta: false, beta: false, eta: false, iota: false, proj: false,
            zeta_unused: false, let_to_have: false, ..Default::default()
        }
    }

    fn default_defeq_reductions(self) -> bool {
        self.beta && self.iota && self.zeta && self.zeta_have && self.zeta_unused && self.proj
            && !self.zeta_delta && self.eta_struct == 0
    }
}

/// The steps of `norm_cast`'s `derive` that use their own `post` method and no `pre` method.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum NormCastStep {
    /// Numerals `(n : α)` become `((n : ℕ) : α)`.
    Numerals,
    /// Casts move up by the `up` set (hypotheses discharging side conditions) and the splitting
    /// procedure.
    Up,
}

/// Lean's `Meta.unfold` and `zetaDeltaTarget`: with an unfold equation, simp's `pre` method
/// rewrites an occurrence by it, the result (with a matcher application reduced) final; otherwise
/// the whole term is transformed at once.
#[derive(Clone, Copy)]
pub enum UnfoldPre {
    EqDef { decl: Name, eq_def: Name, arity: usize },
    /// `deltaExpand`: every occurrence, applied or not, the result revisited; no proof.
    Delta(Name),
    /// `zetaDeltaFVars`: every occurrence of the `let` variable; no proof.
    Local(u32),
    /// `Split.simpMatch` visits every matcher in the target.
    Matchers,
    /// SplitIf reduces a conditional before visiting its branches.
    Conditionals { use_decide: bool },
    /// `split`'s `simpMatchCore`: an application of the matcher reduced, or else rewritten by its equation.
    Match { matcher: Name, eqn: Name, arity: usize },
    /// `WF.mkUnfoldProof`'s `matcherPushArg`, a pre simproc of the default methods (after `rewritePre` and
    /// `simpMatch`): an extra argument moved into the matcher's alternatives.
    MatcherPushArg,
}

/// The proof of a local theorem: a constant (instantiated with fresh universe levels at each
/// use) or a term.
/// A theorem a constant gives: its proof, keys, and whether it is a permutation.
pub type ConstThm = (LocalProof, Vec<crate::meta::discr::Key>, bool);

/// The local theorems a list of declarations (name, `←`, post, priority) gives a context without local theorems: the
/// constants' theorems they were made of (`simp_const_thms` entries) and the auxiliary lemmas of their preprocessed
/// forms in the context (`private`) they were made in, to check that those still hold.
pub struct LocalBlock {
    consts: Vec<std::sync::Arc<Vec<ConstThm>>>,
    aux: Vec<Name>,
    private: bool,
    local: Vec<LocalThm>,
    pre: Trie,
    post: Trie,
}

#[derive(Clone, Copy)]
pub enum LocalProof {
    Const(Name),
    /// The `i`-th equation `preprocess` makes of a constant (reversed when the flag is set).
    ConstPre(Name, u32, bool),
    /// The equation theorem `f.eq_1 : ∀ xs, f xs = body` of a non-recursive definition.
    Eqn1(Name),
    /// A term over the universe parameters given (`SimpTheorem.levelParams`), instantiated with fresh
    /// universe levels at each use.
    Term(Expr, Levels),
}

/// A theorem given to `simp` as an argument or hypothesis.
/// Lean's default simp theorem priority (`eval_prio default`).
pub(crate) const DEFAULT_PRIO: u32 = 1000;

#[derive(Clone)]
pub struct LocalThm {
    pub proof: LocalProof,
    pub post: bool,
    pub perm: bool,
    pub rfl: bool,
    /// `SimpTheorem.backwardRfl`: a proof by `rfl` at default transparency only (an application of a
    /// `@[backward_defeq]` theorem), which `dsimp` uses under `backward.defeqAttrib.useBackward`. A constant proof's
    /// tag decides it where the theorem is used.
    pub backward_rfl: bool,
    /// What it came from (Lean's `SimpTheorem.origin`): its identity in the statistics and for erasure.
    pub origin: super::simp_stats::Origin,
    /// The discrimination tree path of the left side.
    pub keys: Vec<crate::meta::discr::Key>,
    /// Its priority among the candidates of a rewrite.
    pub prio: u32,
}

#[derive(Clone, Copy)]
enum RewriteArity {
    Extra(u32),
    Root(u32),
    /// `Simp.tryTheorem?` tries the whole application, then its prefix of the equation's arity.
    TryExtra(Name),
}

struct RewriteCandidate {
    set: Option<Name>,
    index: u32,
    extra: u32,
    priority: u32,
    leaf: usize,
    rank: u32,
}

/// Lean's `Simp.Cache`, an `SExprMap`: a hash map, and once switched to its second stage (`withPreservedCache`), a
/// persistent map that takes the new entries and is found first.
#[derive(Clone)]
struct SimpCache {
    map1: FxHashMap<Expr, SRes>,
    map2: im::HashMap<Expr, SRes, std::hash::BuildHasherDefault<rustc_hash::FxHasher>>,
    stage1: bool,
}

impl Default for SimpCache {
    fn default() -> Self {
        SimpCache { map1: FxHashMap::default(), map2: Default::default(), stage1: true }
    }
}

impl SimpCache {
    fn get(&self, e: &Expr) -> Option<&SRes> {
        if self.stage1 { self.map1.get(e) } else { self.map2.get(e).or_else(|| self.map1.get(e)) }
    }
    fn insert(&mut self, e: Expr, r: SRes) {
        if self.stage1 { self.map1.insert(e, r); } else { self.map2.insert(e, r); }
    }
    fn clear(&mut self) {
        *self = SimpCache::default();
    }
}

/// The step that a tactic of Mathlib adds to `simp`'s, or takes in place of them.
#[derive(Clone, Default)]
pub(super) enum ToolStep {
    #[default]
    None,
    /// `norm_num`'s evaluation, after simp's steps of both phases (`true`) or alone (`norm_num1`).
    NormNum(bool),
    /// `ring_nf`'s evaluation in place of simp's steps before the parts.
    Ring(std::sync::Arc<super::ring::nf::RingStep>),
    /// `push`'s step, in place of all of simp's.
    Push(super::push::PushStep),
    /// `field_simp`'s step in place of simp's steps before the parts.
    Field(std::sync::Arc<super::field_simp::FieldStep>),
    /// `reduce_mod_char`'s evaluation, after simp's steps before the parts; `true` for `reduce_mod_char!`.
    ModChar(bool),
    /// `abel_nf`'s evaluation, likewise.
    Abel(std::sync::Arc<super::abel::AbelStep>),
    /// `aesop`'s unfolding, in place of all of simp's: the definitions with the theorems that unfold them.
    Unfold(std::sync::Arc<FxHashMap<Name, Option<Name>>>),
    /// The search of the conv tactic `pattern`, in place of all of simp's.
    Pattern(std::sync::Arc<std::cell::RefCell<super::conv::PatternSearch>>),
}

/// What `simp` rewrites with, and its state during one call.
#[derive(Clone)]
pub struct SimpCtx {
    /// `grind`'s normalizer (its simprocs and discharger), and the names and settings it runs with.
    pub(super) grind: Option<std::sync::Arc<(super::grind::names::GNames, super::sym::SymState)>>,
    /// Simp sets, in order (`@[simp]` first unless `only`).
    pub sets: Vec<Name>,
    /// The call's first theorem set's simp set (Lean's `thmsArray[0]`, which also holds the arguments): `@[simp]`
    /// unless `only`.
    pub base: Option<Name>,
    /// Whether `thmsArray[0]` holds the arguments alone (a `simp only` call's, `{}` with its arguments added): then
    /// every set in `sets` is a theorem set of its own after it, tried later. Otherwise the arguments share `sets[0]`.
    pub only_base: bool,
    /// The origins the call's first theorem set erased (Lean's `SimpTheorems.erased`): a declaration in one direction,
    /// a hypothesis, a term argument.
    pub erased: FxHashSet<super::simp_stats::OriginId>,
    /// The origins added to the call's first theorem set and not erased since (`SimpTheorems.lemmaNames`, beyond the
    /// base set's).
    pub lemma_names: FxHashSet<super::simp_stats::OriginId>,
    /// Declarations to unfold.
    pub unfold: FxHashSet<Name>,
    /// `let` variables to unfold (`addLetDeclToUnfold`).
    pub unfold_fvars: FxHashSet<u32>,
    /// The same variables by Lean free-variable identity; a copied local declaration has another engine ID.
    pub(crate) unfold_fvar_roots: FxHashMap<u32, u32>,
    /// The local let arguments, in the caller's `zetaDeltaSet` order, and those used to build its simp context.
    pub(crate) zeta_delta_args: Vec<u32>,
    pub(crate) init_used_zeta_delta: FxHashSet<u32>,
    /// The caller's `zetaDelta` and `zetaDeltaSet` where the run's first `simp` or `dsimp` started. Lean's `withSimpContext` keeps the caller's
    /// configuration, which simp's own (`withSimpMetaConfig`) replaces only for its reductions and unifications.
    pub caller_zeta: Option<(bool, FxHashSet<u32>)>,
    pub local: Vec<LocalThm>,
    pub local_pre: Trie,
    pub local_post: Trie,
    /// Prefix of `local` owned by an outer contextual-simp scope, which an inner `with_new_lemmas`
    /// scope must not mutate in place before truncating back to `local_scope_start`.
    pub(crate) local_scope_start: usize,
    pub cfg: SimpCfg,
    pub(super) user_config: Option<super::lean_meta::LeanSimpOptions>,
    /// The ground evaluator unfolds closed definitions after its own rewrites and simprocs.
    seval: bool,
    ground_trace: Option<bool>,
    /// Whether the rewrite, unification and discharge traces are enabled, read at the run's first theorem.
    theorem_traces: Option<TheoremTraces>,
    /// Whether the default simprocs run.
    pub simprocs: bool,
    /// The simprocs given as arguments, which run when the default ones do not.
    pub listed_simprocs: FxHashSet<Name>,
    /// The phases (`post`) the run's simproc sets and arguments give the native `reduceIte`, `reduceDIte` and
    /// `reduceCtorEq`; a run without them gives each its builtin phase.
    pub native_phases: FxHashSet<(Name, bool)>,
    pub erased_simprocs: FxHashSet<Name>,
    pub unfold_pre: Option<UnfoldPre>,
    /// A step of `norm_cast`'s `derive`, whose `post` method replaces simp's rewriting.
    pub norm_cast: Option<NormCastStep>,
    /// `ac_rfl`'s `rewriteUnnormalized`, whose `post` method normalizes operator applications.
    pub ac: bool,
    /// The let-variables the arguments' theorems are indexed through (`toZetaDeltaSet`).
    pub index_zeta_set: FxHashSet<u32>,
    /// The application, binder or congruence target whose parts simp visits (`Simp.Context.parent?`).
    pub parent: Option<Expr>,
    /// The only simproc that runs, when set.
    pub simproc_only: Option<&'static str>,
    /// The tactic of `(disch := tac)`, which discharges side conditions instead of simp.
    pub disch: Option<Syntax>,
    /// `SplitIf.discharge?` with the hypotheses it uses, and whether it discharges `True` too (`split_ifs`'s).
    pub split_disch: Option<(Vec<u32>, bool)>,
    /// Whether `split_disch` is simp's discharger (the `backward.split` semantics' `mkDischarge?`), which Lean's
    /// `simpCore` marks not well behaved, rather than the conditional simprocs' alone.
    pub split_disch_discharges: bool,
    /// Whether simplifying a goal's target to `True` or a hypothesis to `False` closes the goal (`mayCloseGoal`).
    pub may_close_goal: bool,
    /// Custom `Simp.Methods` (`pre`, `post`, `dpre`, `dpost`) when Lean code calls `Simp.mainCore` with methods other than `mkMethods`.
    pub lean_pre: super::lean_meta::LeanMethod,
    pub lean_post: super::lean_meta::LeanMethod,
    pub lean_dpre: super::lean_meta::LeanMethod,
    pub lean_dpost: super::lean_meta::LeanMethod,
    /// The step of a tactic of Mathlib that runs `simp` with methods of its own.
    pub(super) tool: ToolStep,
    /// Whether `Simp.Methods.discharge?` is proven to always return `none`.
    pub lean_disch_none: bool,
    /// Whether the discharger is `field_simp`'s.
    pub(super) field_disch: bool,
    /// The discharger of Lean code that calls `Simp.main` (`lean_meta`), which replaces the default one.
    pub lean_disch: Option<super::lean_meta::LeanDisch>,
    /// `Simp.Methods.wellBehavedDischarge` of the Lean code's methods that calls `Simp.main` (`lean_meta`): whether its
    /// discharger leaves alone the local declarations simp introduces; true for a native simp tactic's run.
    pub lean_well_behaved_discharge: bool,
    /// The context of the `mainCore` call the run stands for, where its Lean simprocs and discharger run; none for a
    /// native simp tactic's run.
    pub lean_env: Option<super::lean_meta::LeanEnv>,
    /// The run's theorems as Lean code it calls back reads them, made at the first callback and kept while the
    /// overlay they were made at is current.
    pub lean_thms: Option<super::lean_meta::LeanThms>,
    /// Changes with every change of the overlay of local theorems, erasures and declarations to unfold (`local`,
    /// `erased`, `unfold`, `unfold_fvars`), which `lean_thms` was made at.
    pub overlay_version: u32,
    /// The simprocs of the run's tables, which `lean_simproc_pre`/`post` index by their keys: those leap-elab does not
    /// implement run from IR after the native ones, and the native and erased ones only take part in the match. A
    /// context shares the table of the simprocs it took first.
    pub lean_simprocs: std::sync::Arc<Vec<super::lean_meta::LeanSimproc>>,
    pub lean_simproc_pre: Trie,
    pub lean_simproc_post: Trie,
    /// `WF.preprocess`'s dsimprocs `paramMatcher`, `paramProj` and `paramLet` on `wfParam` markers.
    pub wf_param: bool,
    /// Whether the `@[congr]` theorems apply (Lean's `Simp.Context.congrTheorems`, empty in `WF.preprocess`).
    pub user_congr: bool,
    /// The selected congruence extension view, including local and activated scoped entries.
    pub(crate) congr_view: Option<super::lean_meta::CongrView>,
    pub(crate) discharge_depth: u32,
    /// The reader's mode while `dsimp` visits a term, including in its Lean callbacks.
    pub(super) in_dsimp: bool,
    /// Simp's cache, keyed as Lean's `SExprMap` is, by `Expr.eqv` (up to binder names and annotations): the terms
    /// with their binders anonymous and default (`alpha_keys`).
    cache: SimpCache,
    /// `Simp.State.dsimpCache`: structural transformation results shared by this simp run.
    dsimp_cache: FxHashMap<Expr, Expr>,
    /// Simp's automatically generated congruence theorems, keyed by their function.
    congr_cache: FxHashMap<Expr, Option<std::sync::Arc<SimpCongrTheorem>>>,
    /// Each term's key in `cache`, invariant across mid-declaration persistent promotion.
    alpha_keys: crate::meta::termcache::ShapeKeys<true>,
    /// The number of local declarations when the current run started (Lean's `Context.lctxInitIndices`, which
    /// `SimpM.run` sets): without `contextual`, the default discharger uses none introduced since.
    pub(super) lctx_init: usize,
    pub(super) steps: u32,
    /// The run's statistics (Lean's `Simp.State.usedTheorems` and `diag`), handed in and out by the entry points.
    pub stats: super::simp_stats::SimpStats,
}

/// What a run's `Simp.State` caches: its `cache` (with the keys of its terms), `dsimpCache` and `congrCache`.
#[derive(Default)]
pub(crate) struct SimpCaches {
    cache: SimpCache,
    dsimp_cache: FxHashMap<Expr, Expr>,
    congr_cache: FxHashMap<Expr, Option<std::sync::Arc<SimpCongrTheorem>>>,
    alpha_keys: crate::meta::termcache::ShapeKeys<true>,
}

/// An empty context, which stands in for a run's while the run hands it over (a Lean callback's run).
impl Default for SimpCtx {
    fn default() -> SimpCtx {
        SimpCtx::new(Vec::new(), SimpCfg::default())
    }
}

impl SimpCtx {
    /// The run's caches, which it leaves empty.
    pub(crate) fn take_caches(&mut self) -> SimpCaches {
        SimpCaches {
            cache: std::mem::take(&mut self.cache),
            dsimp_cache: std::mem::take(&mut self.dsimp_cache),
            congr_cache: std::mem::take(&mut self.congr_cache),
            alpha_keys: std::mem::take(&mut self.alpha_keys),
        }
    }
    /// Run with the caches `c` (an earlier run's, of the state it continues).
    pub(crate) fn set_caches(&mut self, c: SimpCaches) {
        self.cache = c.cache;
        self.dsimp_cache = c.dsimp_cache;
        self.congr_cache = c.congr_cache;
        self.alpha_keys = c.alpha_keys;
    }
    /// Lean's `withPreservedCache`: `f` sees the cache, and what it adds leaves when it returns.
    fn with_preserved_cache<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let (map2, stage1) = (self.cache.map2.clone(), self.cache.stage1);
        self.cache.stage1 = false;
        let r = f(self);
        self.cache.map2 = map2;
        self.cache.stage1 = stage1;
        r
    }
    /// `Simp.Methods.wellBehavedDischarge`: false for a tactic discharger (`simpLocation`'s discharger), for the
    /// `backward.split` semantics' `SplitIf` discharger, and as the methods of the Lean code that calls `Simp.main` say.
    fn well_behaved_discharge(&self) -> bool {
        self.disch.is_none() && !self.split_disch_discharges && self.lean_well_behaved_discharge
    }

    pub fn add_lean_simproc(&mut self, sp: super::lean_meta::LeanSimproc) {
        let i = self.lean_simprocs.len() as u32;
        if sp.post { self.lean_simproc_post.insert(&sp.keys, i) } else { self.lean_simproc_pre.insert(&sp.keys, i) }
        std::sync::Arc::make_mut(&mut self.lean_simprocs).push(sp);
    }

    /// `NormNum.methods`: evaluation in both phases, `dsimp`'s methods Lean's defaults, which change nothing.
    pub(super) fn set_norm_num(&mut self, use_simp: bool) {
        self.set_tool(ToolStep::NormNum(use_simp));
    }

    /// The step of a tactic whose methods leave `dsimp` alone.
    pub(super) fn set_tool(&mut self, tool: ToolStep) {
        self.tool = tool;
        self.lean_dpre = super::lean_meta::LeanMethod::NoOp;
        self.lean_dpost = super::lean_meta::LeanMethod::DoneSame;
    }

    pub(crate) fn add_unfold_fvar(&mut self, id: u32, root: u32) {
        self.unfold_fvars.insert(id);
        self.unfold_fvar_roots.insert(root, id);
    }

    pub fn new(sets: Vec<Name>, cfg: SimpCfg) -> SimpCtx {
        SimpCtx {
            grind: None,
            sets,
            base: None,
            only_base: false,
            erased: FxHashSet::default(),
            lemma_names: FxHashSet::default(),
            unfold: FxHashSet::default(),
            unfold_fvars: FxHashSet::default(),
            unfold_fvar_roots: FxHashMap::default(),
            zeta_delta_args: Vec::new(),
            init_used_zeta_delta: FxHashSet::default(),
            caller_zeta: None,
            local: Vec::new(),
            local_pre: Trie::new(),
            local_post: Trie::new(),
            local_scope_start: 0,
            cfg,
            user_config: None,
            seval: false,
            ground_trace: None,
            theorem_traces: None,
            simprocs: true,
            listed_simprocs: FxHashSet::default(),
            native_phases: FxHashSet::default(),
            erased_simprocs: FxHashSet::default(),
            unfold_pre: None,
            norm_cast: None,
            ac: false,
            index_zeta_set: FxHashSet::default(),
            parent: None,
            simproc_only: None,
            disch: None,
            split_disch: None,
            split_disch_discharges: false,
            may_close_goal: true,
            lean_pre: super::lean_meta::LeanMethod::Default,
            lean_post: super::lean_meta::LeanMethod::Default,
            lean_dpre: super::lean_meta::LeanMethod::Default,
            lean_dpost: super::lean_meta::LeanMethod::Default,
            tool: ToolStep::None,
            lean_disch_none: false,
            field_disch: false,
            lean_disch: None,
            lean_well_behaved_discharge: true,
            lean_env: None,
            lean_thms: None,
            overlay_version: 0,
            lean_simprocs: Default::default(),
            lean_simproc_pre: Trie::new(),
            lean_simproc_post: Trie::new(),
            wf_param: false,
            user_congr: true,
            congr_view: None,
            discharge_depth: 0,
            in_dsimp: false,
            cache: SimpCache::default(),
            dsimp_cache: FxHashMap::default(),
            congr_cache: FxHashMap::default(),
            alpha_keys: Default::default(),
            steps: 0,
            lctx_init: 0,
            stats: Default::default(),
        }
    }
}

impl<C: Core> Elab<C> {
    // Proof terms.

    pub(super) fn eq_parts(&mut self, t: Expr) -> R<Option<(Expr, Expr, Expr, crate::level::Levels)>> {
        let t = self.m.whnf_r(t)?;
        let (f, args) = self.m.st_ref().app_args(t);
        let E::Const(c, us) = self.m.st_ref().get(f) else { return Ok(None) };
        Ok((c == self.m.k().eq && args.len() == 3).then(|| (args[0], args[1], args[2], us)))
    }
    /// `infer h` of `Lean/Meta/AppBuilder.lean`, read as an equality: the type of a proof, unfolded until it is one.
    fn proof_eq_parts(&mut self, h: Expr) -> R<Option<(Expr, Expr, Expr, crate::level::Levels)>> {
        let t = self.m.infer(h)?;
        if let Some(parts) = self.eq_parts(t)? {
            return Ok(Some(parts));
        }
        let t = self.whnf_d(t)?;
        self.eq_parts(t)
    }
    pub(super) fn mk_const_app(&mut self, n: &str, us: &[Level], args: &[Expr]) -> Expr {
        let c = self.m.n(n);
        let c = self.m.st().cnst(c, us);
        self.m.st().apps(c, args)
    }
    fn mk_refl(&mut self, e: Expr) -> R<Expr> {
        let t = self.m.infer(e)?;
        let u = self.m.get_level(t)?;
        Ok(self.mk_const_app("Eq.refl", &[u], &[t, e]))
    }
    pub(super) fn get_proof(&mut self, r: SRes) -> R<Expr> {
        match r.proof {
            Some(p) => Ok(p),
            None => self.mk_refl(r.expr),
        }
    }
    /// Lean's `mkOfEqTrue`: `h` of `eq_true h`, else `of_eq_true h` at the left-hand side of `h`'s type.
    pub(super) fn mk_of_eq_true(&mut self, h: Expr) -> R<Expr> {
        let (f, args) = self.m.st_ref().app_args(h);
        if args.len() == 2 && matches!(self.m.st_ref().get(f), E::Const(n, _) if self.m.st_ref().names.display(n) == "eq_true") {
            return Ok(args[1]);
        }
        let Some((_, p, _, _)) = self.proof_eq_parts(h)? else { return err("of_eq_true: equality expected") };
        let p = self.m.instantiate_mvars(p);
        Ok(self.mk_const_app("of_eq_true", &[], &[p, h]))
    }
    pub(super) fn mk_eq_trans(&mut self, p1: Expr, p2: Expr) -> R<Expr> {
        let (Some((a, x, y, us)), Some((_, _, z, _))) = (self.proof_eq_parts(p1)?, self.proof_eq_parts(p2)?) else { return err("Eq.trans: equalities expected") };
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        Ok(self.mk_const_app("Eq.trans", &us, &[a, x, y, z, p1, p2]))
    }
    /// `r₁` then `r₂` (`Result.mkEqTrans`).
    pub(super) fn trans(&mut self, r1: SRes, r2: SRes) -> R<SRes> {
        let proof = match (r1.proof, r2.proof) {
            (None, p) => p,
            (Some(p), None) => Some(p),
            (Some(p), Some(q)) => Some(self.mk_eq_trans(p, q)?),
        };
        Ok(SRes { expr: r2.expr, proof, cache: r1.cache && r2.cache })
    }
    /// `mkEqTransResultStep`.
    fn trans_step(&mut self, r: SRes, step: Step) -> R<Step> {
        Ok(match step {
            Step::Done(r2) => Step::Done(self.trans(r, r2)?),
            Step::Visit(r2) => Step::Visit(self.trans(r, r2)?),
            Step::Continue(None) => Step::Continue(Some(r)),
            Step::Continue(Some(r2)) => Step::Continue(Some(self.trans(r, r2)?)),
        })
    }
    /// `isRefl?`: `a` of `@Eq.refl α a`.
    fn is_refl(&mut self, e: Expr) -> Option<Expr> {
        let refl = self.m.n("Eq.refl");
        let (f, args) = self.m.st_ref().app_args(e);
        (args.len() == 2 && self.m.st_ref().const_name(f) == Some(refl)).then(|| args[1])
    }

    /// `congrArg?`: `α`, `f` and `h` of `@congrArg α β a b f h`, or of a `congrFun` read as one.
    fn congr_arg_parts(&mut self, e: Expr) -> Option<(Expr, Expr, Expr)> {
        let (head, args) = self.m.st_ref().app_args(e);
        let name = self.m.st_ref().const_name(head)?;
        if args.len() != 6 {
            return None;
        }
        if name == self.m.n("congrArg") {
            return Some((args[0], args[4], args[5]));
        }
        if name == self.m.n("congrFun") {
            let (alpha, beta, h, a) = (args[0], args[1], args[4], args[5]);
            let x = self.m.n("x");
            let b0 = self.m.st().bvar(0);
            let body = self.m.st().beta(beta, &[b0]);
            let alpha2 = self.m.st().pi(x, BI::Default, alpha, body);
            let f = self.m.n("f");
            let b0 = self.m.st().bvar(0);
            let app = self.m.st().app(b0, a);
            let f2 = self.m.st().lam(f, BI::Default, alpha2, app);
            return Some((alpha2, f2, h));
        }
        None
    }

    /// `Meta.mkCongrArg`: `f a = f b` from `h : a = b`, a reflexivity when `h` is one, nested `congrArg`s fused.
    pub(super) fn mk_congr_arg(&mut self, f: Expr, h: Expr) -> R<Expr> {
        if let Some(a) = self.is_refl(h) {
            let fa = self.m.st().app(f, a);
            return self.mk_eq_refl(fa);
        }
        if let Some((alpha, f1, h1)) = self.congr_arg_parts(h) {
            let b0 = self.m.st().bvar(0);
            let inner = self.m.st().beta(f1, &[b0]);
            let body = self.m.st().beta(f, &[inner]);
            let x = self.m.n("x");
            let f2 = self.m.st().lam(x, BI::Default, alpha, body);
            return self.mk_congr_arg(f2, h1);
        }
        let Some((a, x, y, _)) = self.proof_eq_parts(h)? else { return err("congrArg: equality expected") };
        let fx = self.m.st().app(f, x);
        let b = self.m.infer(fx)?;
        let u = self.m.get_level(a)?;
        let v = self.m.get_level(b)?;
        Ok(self.mk_const_app("congrArg", &[u, v], &[a, b, x, y, f, h]))
    }
    /// `Meta.mkCongrFun`: `f a = g a` from `h : f = g`, a reflexivity when `h` is one, a `congrArg` fused.
    pub(super) fn mk_congr_fun(&mut self, h: Expr, a: Expr) -> R<Expr> {
        if let Some(f) = self.is_refl(h) {
            let fa = self.m.st().app(f, a);
            return self.mk_eq_refl(fa);
        }
        if let Some((alpha, f1, h1)) = self.congr_arg_parts(h) {
            let b0 = self.m.st().bvar(0);
            let body = self.m.st().beta(f1, &[b0, a]);
            let x = self.m.n("x");
            let f2 = self.m.st().lam(x, BI::Default, alpha, body);
            return self.mk_congr_arg(f2, h1);
        }
        let Some((ft, f, g, _)) = self.proof_eq_parts(h)? else { return err("congrFun: equality expected") };
        let ft = self.whnf_d(ft)?;
        let E::Pi(x, _, d, b) = self.m.st_ref().get(ft) else { return err("congrFun: function expected") };
        let beta = self.m.st().lam(x, BI::Default, d, b);
        let u = self.m.get_level(d)?;
        let fa = self.m.st().app(f, a);
        let ty = self.m.infer(fa)?;
        let v = self.m.get_level(ty)?;
        Ok(self.mk_const_app("congrFun", &[u, v], &[d, beta, f, g, h, a]))
    }
    /// `Meta.mkCongr`: `f a = g b`, a `congrArg` or `congrFun` when one side is a reflexivity.
    pub(super) fn mk_congr(&mut self, h1: Expr, h2: Expr) -> R<Expr> {
        let refl = self.m.n("Eq.refl");
        let is_refl_app = |me: &Self, e: Expr| me.m.st_ref().const_name(me.m.st_ref().app_fn(e)) == Some(refl);
        // `appArg!`: the last argument.
        if is_refl_app(self, h1) && let E::App(_, f) = self.m.st_ref().get(h1) {
            return self.mk_congr_arg(f, h2);
        }
        if is_refl_app(self, h2) && let E::App(_, a) = self.m.st_ref().get(h2) {
            return self.mk_congr_fun(h1, a);
        }
        let (Some((_, f, g, _)), Some((a, x, y, _))) = (self.proof_eq_parts(h1)?, self.proof_eq_parts(h2)?) else { return err("congr: equalities expected") };
        let fx = self.m.st().app(f, x);
        let b = self.m.infer(fx)?;
        let u = self.m.get_level(a)?;
        let v = self.m.get_level(b)?;
        Ok(self.mk_const_app("congr", &[u, v], &[a, b, f, g, x, y, h1, h2]))
    }
    /// `f a` from results for `f` and `a` (`mkCongr`).
    pub(super) fn congr_app(&mut self, rf: SRes, ra: SRes) -> R<SRes> {
        let e = self.m.st().app(rf.expr, ra.expr);
        let proof = match (rf.proof, ra.proof) {
            (None, None) => None,
            (Some(h), None) => Some(self.mk_congr_fun(h, ra.expr)?),
            (None, Some(h)) => Some(self.mk_congr_arg(rf.expr, h)?),
            (Some(h1), Some(h2)) => Some(self.mk_congr(h1, h2)?),
        };
        Ok(SRes::new(e, proof))
    }
    pub(super) fn congr_fun_res(&mut self, rf: SRes, a: Expr) -> R<SRes> {
        let e = self.m.st().app(rf.expr, a);
        let proof = match rf.proof {
            None => None,
            Some(h) => Some(self.mk_congr_fun(h, a)?),
        };
        Ok(SRes::new(e, proof))
    }

    // The main loop.

    /// Lean's `Simp.main`: one run of the simplifier on `e` from a fresh state (no steps taken, empty caches); the
    /// context's statistics accumulate across runs.
    pub fn simp_main(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<SRes> {
        let _clock = crate::clock::enter(crate::clock::Work::Simp);
        ctx.steps = 0;
        ctx.cache.clear();
        ctx.dsimp_cache.clear();
        ctx.congr_cache.clear();
        let r = self.simp_catching_runtime(ctx, e)?;
        self.record_simp_uses(ctx)?;
        Ok(r)
    }

    /// Lean's `recordSimpUses` after a run (`mainCore`): the declarations the statistics say were used, Lean's builtin
    /// simprocs aside, recorded as dependencies, since `rfl` theorems and simprocs may leave no reference in the proof.
    pub(crate) fn record_simp_uses(&mut self, ctx: &SimpCtx) -> R<()> {
        for name in self.simp_use_decls(&ctx.stats.used.to_array())? {
            if !self.is_builtin_simproc(name) {
                self.record_extra_mod_use_from_decl(name, false)?;
            }
        }
        Ok(())
    }

    /// Lean's `isBuiltinSimproc`: a simproc Lean registers itself, a `builtin_simproc_decl` among them.
    fn is_builtin_simproc(&mut self, c: Name) -> bool {
        if let Some(&b) = self.builtin_simprocs.get(&c) {
            return b;
        }
        let b = self.lean_builtin_simproc(c);
        self.builtin_simprocs.insert(c, b);
        b
    }

    pub(crate) fn simp_catching_runtime(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<SRes> {
        // `SimpM.run`'s `setLctxInitIndices`.
        ctx.lctx_init = self.m.ctx_len(self.m.lctx()) as usize;
        let tracking = (!ctx.zeta_delta_args.is_empty()).then(|| self.m.enter_zeta_tracking());
        let result = self.simp(ctx, e);
        if let Some(tracking) = tracking {
            let used = self.m.exit_zeta_tracking(tracking);
            if result.is_ok() {
                use super::simp_stats::Origin;
                // `updateUsedSimpsWithZetaDelta` appends argument-construction uses before uses within the run.
                for set in [&ctx.init_used_zeta_delta, &used] {
                    for var in ctx.zeta_delta_args.iter().copied().filter(|x| set.contains(x)) {
                        ctx.stats.used.insert(Origin::Fvar(var));
                    }
                }
            }
        }
        // `withCatchingRuntimeEx`: a failure reports the diagnostics; a runtime one is nested in a `simp` error.
        match result {
            Err(ex) if ctx.cfg.catch_runtime && !crate::stack::exceeded() => match ex.into_caught() {
                Ok(caught) => {
                    self.report_simp_diag(&ctx.stats.diag)?;
                    Err(caught.raise())
                }
                Err(runtime) => {
                    use crate::meta::{msg_data::MsgData, RuntimeLimit};
                    let caught = runtime.catch_runtime().map_err(crate::meta::Runtime::raise)?;
                    self.report_simp_diag(&ctx.stats.diag)?;
                    let tag = match caught.kind() {
                        RuntimeLimit::RecDepth => "nested.runtime.maxRecDepth",
                        RuntimeLimit::Heartbeats => "nested.runtime.maxHeartbeats",
                        RuntimeLimit::Interrupt => unreachable!("an interrupt is not caught"),
                    };
                    let tag = self.m.n(tag);
                    let m = caught.message().clone();
                    let message = crate::md!["Tactic `simp` failed with a nested error:\n", MsgData::Captured(m)];
                    // `throwNestedTacticEx`: the nested limit's kind tags the message, which keeps the exception a
                    // runtime one (`Exception.isRuntime` strips nested tags).
                    let nested = self.msg(MsgData::Tagged(tag, Box::new(message)));
                    Err(crate::meta::Runtime::limit(caught.kind(), nested).raise())
                }
            },
            r => r,
        }
    }

    /// Lean's `withIncRecDepth`.
    pub(crate) fn with_inc_rec_depth<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.m.inc_rec_depth()?;
        let r = f(self);
        self.m.dec_rec_depth();
        r
    }

    /// Lean's `Simp.simp` within a run, under simp's `Meta` configuration (`withSimpContext`'s `mkMetaConfig`):
    /// reducible transparency, `zetaDelta` as configured, the let variables given as arguments unfolding regardless.
    pub fn simp(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<SRes> {
        // `simpImpl`'s `withIncRecDepth`.
        self.with_inc_rec_depth(|me| me.simp_impl(ctx, e))
    }

    fn simp_impl(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<SRes> {
        if ctx.cfg.memoize {
            let key = ctx.alpha_keys.key(self.m.st_ref(), e);
            if let Some(&r) = ctx.cache.get(&key) {
                crate::units::unit(crate::units::Path::Traverse);
                return Ok(r);
            }
        }
        if self.m.is_proof(e)? {
            return Ok(SRes::same(e));
        }
        if ctx.caller_zeta.is_none() {
            ctx.caller_zeta = Some(self.m.zeta_delta_config());
        }
        let set = self.simp_zeta_set(ctx);
        let saved = self.m.enter_zeta_delta(ctx.cfg.zeta_delta, set);
        let old_eta_not_classes = self.m.cfg_mut().eta_not_classes;
        self.m.cfg_mut().eta_not_classes = ctx.cfg.eta_struct == 1;
        let eta = self.m.enter_eta_struct(ctx.cfg.eta_struct != 2);
        let t = self.m.transparency();
        self.m.set_transparency(T::Reducible);
        let r = self.simp_loop(ctx, e);
        self.m.set_transparency(t);
        self.m.exit_eta_struct(eta);
        self.m.cfg_mut().eta_not_classes = old_eta_not_classes;
        self.m.exit_zeta_delta(saved);
        r
    }

    /// Lean's `simpLoop`, under `withIncRecDepth`.
    fn simp_loop(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<SRes> {
        self.with_inc_rec_depth(|me| me.simp_loop_core(ctx, e))
    }

    fn simp_loop_core(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<SRes> {
        crate::units::unit(crate::units::Path::Traverse);
        if self.trace_simp {
            eprintln!("simp {}", self.show(e));
        }
        let key = ctx.cfg.memoize.then(|| ctx.alpha_keys.key(self.m.st_ref(), e));
        if let Some(&r) = key.as_ref().and_then(|key| ctx.cache.get(key)) {
            return Ok(r);
        }
        if ctx.steps > ctx.cfg.max_steps {
            return err("`simp` failed: maximum number of steps exceeded");
        }
        if !self.m.tick() {
            return Err(self.m.limit_error("simp"));
        }
        ctx.steps += 1;
        let r = match self.simp_pre(ctx, e)? {
            Step::Done(r) => r,
            Step::Visit(r) => {
                let r2 = self.simp_loop(ctx, r.expr)?;
                self.trans(r, r2)?
            }
            Step::Continue(r) => self.visit_pre_continue(ctx, e, r.unwrap_or(SRes::same(e)))?,
        };
        if self.trace_simp
            && let Some(p) = r.proof
            && !self.m.is_type_correct(p)
        {
            let bad = self.smallest_ill_typed(p);
            eprintln!("ILL-TYPED proof for {} => {}: smallest {}", self.show(e), self.show(r.expr), self.show(bad));
        }
        if r.cache && let Some(key) = key {
            ctx.cache.insert(key, r);
        }
        Ok(r)
    }

    /// Lean's `zetaDeltaFVars e #[x]`: each application of `x` replaced by its value applied to the arguments,
    /// beta-reduced, and visited again.
    pub(super) fn zeta_delta_fvar(&mut self, e: Expr, x: u32, v: Expr, cache: &mut FxHashMap<Expr, Expr>) -> Expr {
        if !self.m.st_ref().has_fvar(e) {
            return e;
        }
        crate::units::unit(crate::units::Path::Traverse);
        if let Some(&r) = cache.get(&e) {
            return r;
        }
        let (f, args) = self.m.st_ref().app_args(e);
        let r = if self.m.st_ref().get(f) == E::FVar(x) {
            let b = self.m.st().beta(v, &args);
            self.zeta_delta_fvar(b, x, v, cache)
        } else {
            match self.m.st_ref().get(e) {
                E::App(g, a) => {
                    let (g, a) = (self.zeta_delta_fvar(g, x, v, cache), self.zeta_delta_fvar(a, x, v, cache));
                    self.m.st().app(g, a)
                }
                E::Lam(n, bi, t, b) => {
                    let (t, b) = (self.zeta_delta_fvar(t, x, v, cache), self.zeta_delta_fvar(b, x, v, cache));
                    self.m.st().lam(n, bi, t, b)
                }
                E::Pi(n, bi, t, b) => {
                    let (t, b) = (self.zeta_delta_fvar(t, x, v, cache), self.zeta_delta_fvar(b, x, v, cache));
                    self.m.st().pi(n, bi, t, b)
                }
                E::Let(n, t, val, b, nd) => {
                    let (t, val, b) = (self.zeta_delta_fvar(t, x, v, cache), self.zeta_delta_fvar(val, x, v, cache), self.zeta_delta_fvar(b, x, v, cache));
                    self.m.st().mk(E::Let(n, t, val, b, nd))
                }
                E::Proj(n, i, s) => {
                    let s = self.zeta_delta_fvar(s, x, v, cache);
                    self.m.st().mk(E::Proj(n, i, s))
                }
                E::MData(k, s) => {
                    let s = self.zeta_delta_fvar(s, x, v, cache);
                    self.m.st().mk(E::MData(k, s))
                }
                _ => e,
            }
        };
        cache.insert(e, r);
        r
    }

    /// Lean's `==` on `Expr` (`Expr.eqv`): equal up to binder names and annotations, invariant across
    /// mid-declaration promotion of closed terms to persistent storage.
    pub(super) fn eqv(&mut self, ctx: &mut SimpCtx, a: Expr, b: Expr) -> bool {
        let st = self.m.st_ref();
        a == b || ctx.alpha_keys.key(st, a) == ctx.alpha_keys.key(st, b)
    }

    fn visit_pre_continue(&mut self, ctx: &mut SimpCtx, e: Expr, r: SRes) -> R<SRes> {
        let e_new = self.reduce_step(ctx, r.expr)?;
        if !self.eqv(ctx, e_new, r.expr) {
            let r = SRes { expr: e_new, ..r };
            let r2 = self.simp_loop(ctx, e_new)?;
            return self.trans(r, r2);
        }
        let s = self.simp_step(ctx, r.expr)?;
        let r = self.trans(r, s)?;
        let r = match self.simp_post(ctx, r.expr)? {
            Step::Done(r2) => return self.trans(r, r2),
            Step::Continue(None) => r,
            Step::Visit(r2) | Step::Continue(Some(r2)) => self.trans(r, r2)?,
        };
        if !ctx.cfg.single_pass && !self.eqv(ctx, e, r.expr) {
            let r2 = self.simp_loop(ctx, r.expr)?;
            return self.trans(r, r2);
        }
        Ok(r)
    }

    pub(crate) fn simp_pre(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Step> {
        match &ctx.tool {
            ToolStep::None => self.simp_pre_core(ctx, e),
            ToolStep::Ring(step) => {
                let step = step.clone();
                self.ring_step(ctx, &step, e)
            }
            ToolStep::Field(step) => {
                let step = step.clone();
                self.field_step(ctx, &step, e)
            }
            ToolStep::Abel(step) => {
                let step = step.clone();
                self.abel_step(ctx, &step, e)
            }
            ToolStep::Unfold(rules) => {
                let rules = rules.clone();
                self.aesop_unfold_step(ctx, &rules, e)
            }
            &ToolStep::Push(step) => self.push_step(ctx, step, e),
            ToolStep::Pattern(search) => {
                let search = search.clone();
                self.conv_pattern_step(&search, e)
            }
            &ToolStep::ModChar(expensive) => match self.simp_pre_core(ctx, e)? {
                Step::Continue(None) => self.mod_char_step(ctx, expensive, e),
                Step::Continue(Some(r)) => {
                    let next = self.mod_char_step(ctx, expensive, r.expr)?;
                    self.trans_step(r, next)
                }
                step => Ok(step),
            },
            ToolStep::NormNum(false) => self.try_norm_num(ctx, e),
            // `andThen`.
            ToolStep::NormNum(true) => match self.simp_pre_core(ctx, e)? {
                Step::Continue(None) => self.try_norm_num(ctx, e),
                Step::Continue(Some(r)) => {
                    let next = self.try_norm_num(ctx, r.expr)?;
                    self.trans_step(r, next)
                }
                step => Ok(step),
            },
        }
    }

    /// The step before the parts of `unfoldManyCore` (`Aesop/Util/Unfold.lean`).
    fn aesop_unfold_step(&mut self, ctx: &mut SimpCtx, rules: &FxHashMap<Name, Option<Name>>, e: Expr) -> R<Step> {
        let mut head = e;
        loop {
            head = match self.m.st_ref().get(head) {
                E::App(f, _) => f,
                E::MData(_, f) => f,
                _ => break,
            };
        }
        let Some(decl) = self.m.st_ref().const_name(head) else { return Ok(Step::Continue(None)) };
        match rules.get(&decl) {
            None => Ok(Step::Continue(None)),
            Some(None) => {
                let new = self.delta_head(e, decl)?;
                Ok(new.map_or(Step::Continue(None), |e| Step::Done(SRes::same(e))))
            }
            Some(&Some(thm)) => {
                let label = ThmLabel::decl(thm);
                let found = self.at_transparency(T::Reducible, |me| me.try_theorem_pub(ctx, e, LocalProof::Const(thm), false, &label))?;
                let Some(r) = found else { return Ok(Step::Continue(None)) };
                Ok(Step::Done(match self.m.reduce_matcher(r.expr)? {
                    crate::meta::whnf::Matcher::Reduced(expr) => SRes { expr, ..r },
                    _ => r,
                }))
            }
        }
    }

    /// `delta?` for the constant `decl` at the head of `e`.
    fn delta_head(&mut self, e: Expr, decl: Name) -> R<Option<Expr>> {
        let e = self.m.st().strip_mdata(e);
        let (f, args) = self.m.st_ref().app_args(e);
        let E::Const(_, us) = self.m.st_ref().get(f) else { return Ok(None) };
        let Some(c) = self.m.find(decl).cloned() else { return Ok(None) };
        let Some(v) = self.m.const_value(&c) else { return Ok(None) };
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        let args = args.to_vec();
        let v = self.m.st().instantiate_lparams(v, &c.lparams, &us);
        Ok(Some(self.m.st().beta(v, &args)))
    }

    fn simp_pre_core(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Step> {
        match ctx.lean_pre.clone() {
            super::lean_meta::LeanMethod::Default => {}
            super::lean_meta::LeanMethod::NoOp => return Ok(Step::Continue(None)),
            super::lean_meta::LeanMethod::DoneSame => return Ok(Step::Done(SRes::same(e))),
            super::lean_meta::LeanMethod::Custom(f) => return self.lean_meta_method(&f, ctx, e, false),
        }
        if ctx.norm_cast.is_some() {
            return Ok(Step::Continue(None));
        }
        // `matcherPushArg` is a pre simproc of the default methods, after `rewritePre` and `simpMatch`.
        if let Some(u) = ctx.unfold_pre.filter(|u| !matches!(u, UnfoldPre::MatcherPushArg)) {
            match u {
                UnfoldPre::Delta(c) => {
                    let mut cache = FxHashMap::default();
                    return Ok(Step::Done(SRes::same(self.delta_expand(e, &[c], &mut cache))));
                }
                UnfoldPre::Local(x) => {
                    let d = self.m.fdecl(x);
                    let r = match d.val.filter(|_| !d.nondep) {
                        Some(v) => {
                            let v = self.m.instantiate_mvars(v);
                            self.zeta_delta_fvar(e, x, v, &mut FxHashMap::default())
                        }
                        None => e,
                    };
                    return Ok(Step::Done(SRes::same(r)));
                }
                UnfoldPre::Conditionals { use_decide } => return self.split_conditional_pre(ctx, e, use_decide),
                UnfoldPre::MatcherPushArg => unreachable!("a pre simproc of the default methods"),
                UnfoldPre::Matchers => {
                    let Some(app) = self.match_matcher_app(e, false) else { return Ok(Step::Continue(None)) };
                    if let crate::meta::whnf::Matcher::Reduced(r) = self.m.reduce_matcher(e)? {
                        return Ok(Step::Done(SRes::same(r)));
                    }
                    return Ok(match self.try_match_equations(ctx, e, app.matcher_name, app.remaining.len())? {
                        Some(r) => Step::Done(r),
                        None => Step::Continue(None),
                    });
                }
                UnfoldPre::Match { matcher, eqn, arity } => {
                    let f = self.m.st_ref().app_fn(e);
                    if self.m.st_ref().const_name(f) != Some(matcher) {
                        return Ok(Step::Continue(None));
                    }
                    // `reduceRecMatcher?`, then the equation at reducible transparency.
                    if let crate::meta::whnf::Matcher::Reduced(r) = self.m.reduce_matcher(e)? {
                        return Ok(Step::Done(SRes::same(r)));
                    }
                    let old = self.m.transparency();
                    self.m.set_transparency(T::Reducible);
                    let extra = self.m.st_ref().app_args(e).1.len().saturating_sub(arity);
                    let r = self.try_match_equation(ctx, e, eqn, extra);
                    self.m.set_transparency(old);
                    return Ok(match r? {
                        Some(r) => Step::Done(r),
                        None => Step::Continue(None),
                    });
                }
                UnfoldPre::EqDef { .. } => {}
            }
            return Ok(match self.unfold_step(ctx, u, e)? {
                Some(r) => {
                    let reduced = match self.m.reduce_matcher(r.expr)? {
                        crate::meta::whnf::Matcher::Reduced(e) => e,
                        _ => r.expr,
                    };
                    Step::Done(SRes { expr: reduced, ..r })
                }
                None => Step::Continue(None),
            });
        }
        if let Some(r) = self.rewrite(ctx, e, false, false)? {
            return Ok(Step::Visit(r));
        }
        if let Some(r) = self.simp_match(ctx, e)? {
            return Ok(Step::Visit(r));
        }
        if matches!(ctx.unfold_pre, Some(UnfoldPre::MatcherPushArg)) {
            let head_beta = self.m.st().head_beta(e);
            if let Some((expr, proof)) = self.push_matcher_arg_step(head_beta)? {
                return Ok(Step::Continue(Some(SRes::new(expr, Some(proof)))));
            }
        }
        if ctx.wf_param
            && let Some(x) = self.wf_param_pre(e)?
        {
            return Ok(Step::Continue(Some(SRes::same(x))));
        }
        let found = self.simproc_candidates(ctx, e, false)?;
        if let Some(s) = self.native_simproc(ctx, e, false)? {
            return Ok(s);
        }
        if let Some(s) = self.lean_simproc(ctx, e, false, found)? {
            return Ok(s);
        }
        if let Some(s) = self.simp_using_decide(ctx, e)? {
            return Ok(s);
        }
        Ok(Step::Continue(None))
    }

    /// Lean's `simpMatch`: a matcher or recursor application reduced (`reduceRecMatcher?`), else a matcher
    /// application with its discriminants simplified (`simpMatchDiscrs?`), else rewritten by one of the matcher's
    /// equations at reducible transparency (`simpMatchCore`).
    fn simp_match(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Option<SRes>> {
        if !ctx.cfg.iota || !matches!(self.m.st_ref().get(e), E::App(..)) {
            return Ok(None);
        }
        if let Some(r) = self.with_simp_reductions(ctx.cfg, false, |me| me.m.reduce_rec_matcher(e))? {
            return Ok(Some(SRes::same(r)));
        }
        let (f, args) = self.m.st_ref().app_args(e);
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(None) };
        let Some(mi) = self.m.info().matchers.get(&c).map(|m| m.to_owned()) else { return Ok(None) };
        let arity = mi.num_params as usize + 1 + mi.num_discrs as usize + mi.alt_num_params.len();
        if args.len() < arity {
            return Ok(None);
        }
        if let Some(r) = self.simp_match_discrs(ctx, &mi, e)? {
            return Ok(Some(r));
        }
        self.try_match_equations(ctx, e, c, args.len() - arity)
    }

    fn try_match_equations(&mut self, ctx: &mut SimpCtx, e: Expr, c: Name, extra: usize) -> R<Option<SRes>> {
        let eqns = self.match_eqns(c)?.eqn_names;
        let old = self.m.transparency();
        self.m.set_transparency(T::Reducible);
        let mut out = None;
        for eqn in eqns {
            match self.try_match_equation(ctx, e, eqn, extra) {
                Ok(None) => {}
                r => {
                    out = Some(r);
                    break;
                }
            }
        }
        self.m.set_transparency(old);
        out.transpose().map(Option::flatten)
    }

    /// `Simp.tryTheorem?` first matches the entire application, then the matcher without its trailing arguments.
    fn try_match_equation(&mut self, ctx: &mut SimpCtx, e: Expr, eqn: Name, extra: usize) -> R<Option<SRes>> {
        let proof = LocalProof::Const(eqn);
        let rfl = self.rfl_or_backward(self.m.info().defeq.contains(&eqn), false, proof);
        let label = ThmLabel::decl(eqn);
        let result = self.try_theorem(ctx, e, proof, false, rfl, 0, &label)?;
        if result.is_some() || extra == 0 {
            return Ok(result);
        }
        self.try_theorem(ctx, e, proof, false, rfl, extra as u32, &label)
    }

    /// Lean's `simpMatchDiscrs?`: the matcher application with each discriminant simplified, or `dsimp`ed when later
    /// arguments depend on it; none when no discriminant changes.
    pub(super) fn simp_match_discrs(&mut self, ctx: &mut SimpCtx, mi: &crate::info::MatcherInfo, e: Expr) -> R<Option<SRes>> {
        let (head, args) = self.m.st_ref().app_args(e);
        let args = args.to_vec();
        let prefix = mi.num_params as usize + 1;
        let n = args.len() - prefix;
        let f = self.m.st().apps(head, &args[..prefix]);
        let infos = self.param_deps(f, n)?;
        let mut r = SRes::same(f);
        let mut modified = false;
        for i in 0..mi.num_discrs as usize {
            let arg = args[prefix + i];
            let simp_it = if i < infos.len() && !infos[i].fwd {
                true
            } else {
                let t = self.m.infer(r.expr)?;
                let t = self.m.with_transparency(T::Default, |m| m.whnf(t))?;
                matches!(self.m.st_ref().get(t), E::Pi(_, _, _, b) if !self.m.st_ref().has_loose_bvar(b, 0))
            };
            if simp_it {
                let a = self.simp(ctx, arg)?;
                modified |= a.expr != arg;
                r = self.congr_app(r, a)?;
            } else {
                let a = self.dsimp(ctx, arg)?;
                modified |= a != arg;
                r = self.congr_fun_res(r, a)?;
            }
        }
        if !modified {
            return Ok(None);
        }
        for &a in &args[prefix + mi.num_discrs as usize..] {
            r = self.congr_fun_res(r, a)?;
        }
        Ok(Some(r))
    }

    /// Lean's `simpUsingDecide` (with `decide := true`): a closed proposition `decide` evaluates to `true` or
    /// `false` becomes `True` or `False`.
    fn simp_using_decide(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Option<Step>> {
        if !ctx.cfg.decide || self.m.st_ref().has_fvar(e) || self.m.st_ref().ex.has_any_mvar(e) || self.is_true(e) || self.is_false(e) {
            return Ok(None);
        }
        let dec = self.mk_const_app("Decidable", &[], &[e]);
        let s = self.m.save();
        let inst = match self.m.synth_instance(dec) {
            Ok(Some(i)) => i,
            _ => {
                self.m.restore(s);
                return Ok(None);
            }
        };
        let d = self.mk_const_app("Decidable.decide", &[], &[e, inst]);
        let r = self.m.with_transparency(T::Default, |m| m.whnf(d))?;
        let one = self.m.st().lv.one();
        let bool_ty = self.mk_const_app("Bool", &[], &[]);
        for (lit, prop, thm) in [("Bool.true", "True", "eq_true_of_decide"), ("Bool.false", "False", "eq_false_of_decide")] {
            let l = self.mk_const_app(lit, &[], &[]);
            if r == l {
                let rfl = self.mk_const_app("Eq.refl", &[one], &[bool_ty, l]);
                let p = self.mk_const_app(thm, &[], &[e, inst, rfl]);
                let t = self.mk_const_app(prop, &[], &[]);
                return Ok(Some(Step::Done(SRes::new(t, Some(p)))));
            }
        }
        Ok(None)
    }

    pub(crate) fn simp_post(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Step> {
        match &ctx.tool {
            ToolStep::Push(_) => Ok(Step::Continue(None)),
            ToolStep::Unfold(_) | ToolStep::Pattern(_) => Ok(Step::Done(SRes::same(e))),
            ToolStep::None | ToolStep::Ring(_) | ToolStep::Field(_) | ToolStep::Abel(_) | ToolStep::ModChar(_) => self.simp_post_core(ctx, e),
            ToolStep::NormNum(false) => self.try_norm_num(ctx, e),
            // `andThen`.
            ToolStep::NormNum(true) => match self.simp_post_core(ctx, e)? {
                Step::Continue(None) => self.try_norm_num(ctx, e),
                Step::Continue(Some(r)) => {
                    let next = self.try_norm_num(ctx, r.expr)?;
                    self.trans_step(r, next)
                }
                step => Ok(step),
            },
        }
    }

    fn simp_post_core(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Step> {
        match ctx.lean_post.clone() {
            super::lean_meta::LeanMethod::Default => {}
            super::lean_meta::LeanMethod::NoOp => return Ok(Step::Continue(None)),
            super::lean_meta::LeanMethod::DoneSame => return Ok(Step::Done(SRes::same(e))),
            super::lean_meta::LeanMethod::Custom(f) => return self.lean_meta_method(&f, ctx, e, false),
        }
        if let Some(step) = ctx.norm_cast {
            return self.norm_cast_post(ctx, step, e);
        }
        if ctx.ac {
            return self.ac_post(ctx, e);
        }
        // `Meta.unfold` gives `Simp.main` a `pre` method only; `Methods.post` defaults to `done`.
        if ctx.unfold_pre.is_some_and(|u| !matches!(u, UnfoldPre::MatcherPushArg)) {
            return Ok(Step::Done(SRes::same(e)));
        }
        if let Some(r) = self.rewrite(ctx, e, true, false)? {
            return Ok(Step::Visit(r));
        }
        if ctx.wf_param
            && let Some((x, done)) = self.wf_param_post(e)?
        {
            return Ok(if done { Step::Done(SRes::same(x)) } else { Step::Continue(Some(SRes::same(x))) });
        }
        let found = self.simproc_candidates(ctx, e, true)?;
        if let Some(s) = self.native_simproc(ctx, e, true)? {
            return Ok(s);
        }
        if let Some(s) = self.lean_simproc(ctx, e, true, found)? {
            return Ok(s);
        }
        if ctx.seval {
            return self.seval_unfold(ctx, e);
        }
        if ctx.cfg.ground && self.simp_ground_head(ctx, e).is_some() {
            let enabled = match ctx.ground_trace {
                Some(enabled) => enabled,
                None => {
                    let enabled = self.trace_enabled(GROUND_TRACE)?;
                    ctx.ground_trace = Some(enabled);
                    enabled
                }
            };
            return self.with_trace_node(GROUND_TRACE, enabled, |me| me.simp_ground(ctx, e), |me, node, result| {
                let mut parts = vec![TracePart::Text("seval: "), TracePart::Expr(e), TracePart::Text(" => ")];
                parts.push(match result {
                    Ok(r) => TracePart::Expr(r.expr),
                    Err(ex) => TracePart::Exception(ex),
                });
                node.emit(me, &parts, None)
            }).map(Step::Done);
        }
        if let Some(s) = self.simp_arith(ctx, e)? {
            return Ok(s);
        }
        if let Some(s) = self.simp_using_decide(ctx, e)? {
            return Ok(s);
        }
        // Lean's `postDefault` continues when nothing applies, so a term the step changed is
        // simplified again (`visitPostContinue`).
        Ok(Step::Continue(None))
    }

    fn simp_ground_head(&self, ctx: &SimpCtx, e: Expr) -> Option<(Name, Levels)> {
        let st = self.m.st_ref();
        if st.has_fvar(e) || st.has_mvar(e) {
            return None;
        }
        let E::Const(c, levels) = st.get(st.app_fn(e)) else { return None };
        (!ctx.erased.contains(&super::simp_stats::OriginId::Decl(c, false))
            && !self.m.info().matchers.contains_key(&c)).then_some((c, levels))
    }

    /// Lean's `seval`: use the symbolic-evaluation extensions and localize the simplification cache
    /// and used-theorem set while sharing the step budget and diagnostics.
    fn simp_ground(&mut self, outer: &mut SimpCtx, e: Expr) -> R<SRes> {
        let set = self.m.n("seval");
        let mut ctx = SimpCtx::new(vec![set], SimpCfg { ground: true, ..Default::default() });
        ctx.base = Some(set);
        ctx.seval = true;
        ctx.ground_trace = outer.ground_trace;
        ctx.simprocs = false;
        self.add_set_state(&mut ctx, set);
        self.lean_meta_simprocs(&mut ctx, true, &[set], &[])?;
        ctx.steps = outer.steps;
        ctx.stats.diag = std::mem::take(&mut outer.stats.diag);
        let result = self.simp(&mut ctx, e);
        outer.steps = ctx.steps;
        outer.stats.diag = ctx.stats.diag;
        result
    }

    fn seval_unfold(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Step> {
        let Some((c, levels)) = self.simp_ground_head(ctx, e) else { return Ok(Step::Continue(None)); };
        let saved = self.m.transparency();
        self.m.set_transparency(T::Default);
        let equations = self.eqns_for(c);
        self.m.set_transparency(saved);
        if let Some(eqns) = equations? {
            for eqn in eqns {
                let proof = LocalProof::Const(eqn);
                let rfl = self.rfl_or_backward(self.m.info().defeq.contains(&eqn), false, proof);
                if let Some(result) = self.try_theorem_with_arity(ctx, e, proof, false, rfl, RewriteArity::TryExtra(eqn), &ThmLabel::decl(eqn))? {
                    if ctx.ground_trace == Some(true) {
                        self.capture_trace(GROUND_TRACE, &[TracePart::Text("unfolded, "), TracePart::Expr(e),
                            TracePart::Text(" => "), TracePart::Expr(result.expr)])?;
                    }
                    return Ok(Step::Visit(result));
                }
            }
            return Ok(Step::Continue(None));
        }
        let (_, args) = self.m.st_ref().app_args(e);
        if args.is_empty() {
            let ty = self.m.infer(e)?;
            let ty = self.m.with_transparency(T::Default, |m| m.whnf(ty))?;
            if matches!(self.m.st_ref().get(ty), E::Pi(..)) {
                return Ok(Step::Continue(None));
            }
        }
        if self.m.find(c).is_some_and(|ci| matches!(ci.kind, crate::env::Kind::Def { .. }))
            && let Some(value) = self.m.instantiate_value(c, levels)
        {
            let unfolded = self.m.st().beta_zeta(value, &args);
            if ctx.ground_trace == Some(true) {
                self.capture_trace(GROUND_TRACE, &[TracePart::Text("delta, "), TracePart::Expr(e),
                    TracePart::Text(" => "), TracePart::Expr(unfolded)])?;
            }
            return Ok(Step::Visit(SRes::same(unfolded)));
        }
        Ok(Step::Continue(None))
    }

    /// Lean's `Simp.unfold?` with `autoUnfold`: a smart-unfolding definition or a match whose branch is known.
    fn simp_auto_unfold(&mut self, ctx: &SimpCtx, c: Name, e: Expr) -> R<Option<Expr>> {
        if ctx.erased.contains(&super::simp_stats::OriginId::Decl(c, false)) || self.m.info().projections.contains_key(&c) || self.m.info().red(c) == crate::info::Red::Irreducible {
            return Ok(None);
        }
        let sunfold = self.m.st().names.str(c, "_sunfold");
        if self.m.find(sunfold).is_some() {
            return self.m.with_transparency(T::Reducible, |m| m.unfold_definition_any(e));
        }
        let crate::env::Kind::Def { mut value, .. } = crate::or_none!(self.m.find(c)).kind else { return Ok(None) };
        let st = self.m.st_ref();
        while let E::Lam(_, _, _, body) = st.get(value) {
            value = body;
        }
        let matcher = crate::or_none!(st.const_name(st.app_fn(value)));
        if !self.m.info().matchers.contains_key(&matcher) {
            return Ok(None);
        }
        self.m.with_transparency(T::Reducible, |m| {
            let value = crate::or_none!(m.unfold_definition_any(e)?);
            Ok(match m.reduce_matcher(value)? {
                crate::meta::whnf::Matcher::Reduced(result) => Some(result),
                _ => None,
            })
        })
    }

    /// Lean's `reduceStep`: beta, projections, matchers and recursors, `let`, unfolding of the
    /// declarations to unfold, and orphan raw literals as `OfNat.ofNat`.
    fn reduce_step(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Expr> {
        self.with_simp_reductions(ctx.cfg, false, |me| me.reduce_step_core(ctx, e))
    }

    /// Lean's `Simp.reduce`: `reduceStep` at the root until it changes nothing, each step one recursion level deeper.
    fn reduce(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Expr> {
        self.with_inc_rec_depth(|me| {
            let e2 = me.reduce_step(ctx, e)?;
            if e2 == e { Ok(e2) } else { me.reduce(ctx, e2) }
        })
    }

    /// Lean's `reduceProjFn?`: unfold the projection function, then reduce the resulting kernel projection.
    fn simp_reduce_proj_fn(&mut self, ctx: &mut SimpCtx, e: Expr, c: Name, args: &[Expr], proj: crate::info::ProjInfo) -> R<Option<Expr>> {
        let unfolded = if proj.from_class {
            if ctx.unfold.contains(&c) {
                let r = self.m.with_transparency(T::Instances, |m| m.unfold_definition(e))?;
                if r.is_some() {
                    self.record_simp_theorem(ctx, super::simp_stats::Origin::decl(c));
                }
                return Ok(r);
            }
            let Some(&major) = args.get(proj.nparams as usize) else { return Ok(None) };
            if self.m.is_constructor_app(major).is_none() || self.m.info().red(c) == crate::info::Red::Irreducible {
                return Ok(None);
            }
            let r = self.m.unfold_definition_any(e)?;
            // With reducible class fields, unfolding can already consume the projection node.
            if self.m.opts().reducible_class_field {
                return Ok(r);
            }
            r
        } else {
            let nparams = proj.nparams as usize;
            if let Some(&major) = args.get(nparams)
                && let Some(ci) = self.m.find(c)
                && let Some(mut body) = self.m.const_value(ci)
            {
                let mut ok = true;
                for _ in 0..=nparams {
                    while let E::MData(_, x) = self.m.st_ref().get(body) { body = x; }
                    let E::Lam(_, _, _, b) = self.m.st_ref().get(body) else { ok = false; break; };
                    body = b;
                }
                if ok
                    && let E::Proj(_, ProjIndex::Small(i), x) = self.m.st_ref().get(body)
                    && matches!(self.m.st_ref().get(x), E::BVar(0))
                {
                    if self.m.project(major, i)?.is_none() {
                        return Ok(None);
                    }
                }
            }
            self.m.unfold_definition(e)?
        };
        let Some(unfolded) = unfolded else { return Ok(None) };
        let (f, args) = self.m.st_ref().app_args(unfolded);
        let E::Proj(_, ProjIndex::Small(i), major) = self.m.st_ref().get(f) else { return Ok(None) };
        let v = self.m.project(major, i)?;
        Ok(v.map(|v| self.m.st().apps(v, &args)))
    }

    fn reduce_step_core(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Expr> {
        let (f, args) = self.m.st_ref().app_args(e);
        if matches!(self.m.st_ref().get(f), E::MVar(_)) { return Ok(self.m.instantiate_mvars(e)); }
        if ctx.cfg.beta && !args.is_empty() && self.m.st_ref().is_beta_fn(f) { return Ok(self.m.st().beta(f, &args)); }
        if ctx.cfg.proj && let E::Proj(_, ProjIndex::Small(i), s) = self.m.st_ref().get(e) {
            if let Some(v) = self.m.project(s, i)? {
                return Ok(v);
            }
        }
        if ctx.cfg.proj && let E::Const(c, _) = self.m.st_ref().get(f)
            && let Some(proj) = self.m.info().projections.get(&c)
            && let Some(r) = self.simp_reduce_proj_fn(ctx, e, c, &args, proj)?
        {
            return Ok(r);
        }
        if ctx.cfg.iota && let Some(r) = self.m.reduce_rec_matcher(e)? {
            return Ok(r);
        }
        if let E::Const(c, _) = self.m.st_ref().get(f) {
            if ctx.cfg.auto_unfold {
                if let Some(r) = self.simp_auto_unfold(ctx, c, e)? {
                    self.trace_unfold(ctx, c, e, r)?;
                    self.record_simp_theorem(ctx, super::simp_stats::Origin::decl(c));
                    return Ok(r);
                }
            } else if ctx.unfold.contains(&c) && !self.m.info().projections.contains_key(&c) {
                // `unfoldDefinitionAny?`, not for partial applications.
                if let Some(ci) = self.m.find(c)
                    && let crate::env::Kind::Def { value, .. } = ci.kind
                {
                    let mut arity = 0;
                    let mut v = value;
                    while let E::Lam(_, _, _, b) = self.m.st_ref().get(v) {
                        arity += 1;
                        v = b;
                    }
                    // Lean's issue #2042 rule: partial applications only with `unfoldPartialApp` or smart unfolding.
                    let sunfold = self.m.st().names.str(c, "_sunfold");
                    let partial_ok = ctx.cfg.unfold_partial_app || self.m.find(sunfold).is_some();
                    if (partial_ok || arity <= args.len()) && self.m.info().red(c) != crate::info::Red::Irreducible {
                        if let Some(r) = self.m.unfold_definition_any(e)? {
                            self.trace_unfold(ctx, c, e, r)?;
                            self.record_simp_theorem(ctx, super::simp_stats::Origin::decl(c));
                            return Ok(r);
                        }
                    }
                }
            }
        }
        if let E::Let(_, _, v, b, nondep) = self.m.st_ref().get(e) {
            if ctx.cfg.zeta && (!nondep || ctx.cfg.zeta_have) {
                return Ok(self.expand_simp_let(b, v, ctx.cfg.zeta_have));
            }
            if ctx.cfg.zeta_unused && self.m.st_ref().ex.lbr(b) == 0 {
                let mut body = b;
                while let E::Let(_, _, _, next, false) = self.m.st_ref().get(body)
                    && self.m.st_ref().ex.lbr(next) == 0
                {
                    body = next;
                }
                return Ok(body);
            }
        }
        match self.m.st_ref().get(e) {
            E::Nat(n) if !ctx.unfold.contains(&self.m.k().of_nat) => return Ok(self.mk_nat_lit_expr(n)),
            E::BigNat(i) if !ctx.unfold.contains(&self.m.k().of_nat) => {
                let n = self.m.st_ref().ex.bignats[i as usize].clone();
                return Ok(self.nat_expr(n));
            }
            _ => {}
        }
        Ok(e)
    }

    /// Lean's `expandLet` substitutes consecutive binders in one traversal.
    fn expand_simp_let(&mut self, mut body: Expr, value: Expr, zeta_have: bool) -> Expr {
        let mut values = vec![value];
        while let E::Let(_, _, value, rest, nondep) = self.m.st_ref().get(body) {
            if nondep && !zeta_have {
                break;
            }
            values.push(self.m.st().instantiate_rev(value, &values));
            body = rest;
        }
        self.m.st().instantiate_rev(body, &values)
    }

    fn unfold_step(&mut self, ctx: &mut SimpCtx, u: UnfoldPre, e: Expr) -> R<Option<SRes>> {
        let UnfoldPre::EqDef { decl, eq_def, arity } = u else { return Ok(None) };
        let (f, args) = self.m.st_ref().app_args(e);
        if self.m.st_ref().const_name(f) != Some(decl) || args.len() < arity {
            return Ok(None);
        }
        let extra = (args.len() - arity) as u32;
        let old = self.m.transparency();
        self.m.set_transparency(T::Reducible);
        let r = self.try_theorem(ctx, e, LocalProof::Const(eq_def), false, false, extra, &ThmLabel::decl(eq_def));
        self.m.set_transparency(old);
        r
    }

    /// Lean's `deltaExpand`: unfold every occurrence of the constants `cs` (`delta?`, `betaRev (useZeta := true)`
    /// with the arguments), revisiting the result.
    pub(super) fn delta_expand(&mut self, e: Expr, cs: &[Name], cache: &mut FxHashMap<Expr, Expr>) -> Expr {
        crate::units::unit(crate::units::Path::Traverse);
        if let Some(&r) = cache.get(&e) {
            return r;
        }
        let (f, args) = self.m.st_ref().app_args(e);
        let r = if let E::Const(d, us) = self.m.st_ref().get(f)
            && cs.contains(&d)
            && let Some(v) = self.m.instantiate_value(d, us)
        {
            let b = self.m.st().beta_zeta(v, &args);
            self.delta_expand(b, cs, cache)
        } else {
            match self.m.st_ref().get(e) {
                E::App(g, a) => {
                    let g2 = self.delta_expand(g, cs, cache);
                    let a2 = self.delta_expand(a, cs, cache);
                    self.m.st().app(g2, a2)
                }
                E::Lam(n, bi, t, b) => {
                    let t2 = self.delta_expand(t, cs, cache);
                    let b2 = self.delta_expand(b, cs, cache);
                    self.m.st().lam(n, bi, t2, b2)
                }
                E::Pi(n, bi, t, b) => {
                    let t2 = self.delta_expand(t, cs, cache);
                    let b2 = self.delta_expand(b, cs, cache);
                    self.m.st().pi(n, bi, t2, b2)
                }
                E::Let(n, t, v, b, nd) => {
                    let t2 = self.delta_expand(t, cs, cache);
                    let v2 = self.delta_expand(v, cs, cache);
                    let b2 = self.delta_expand(b, cs, cache);
                    self.m.st().mk(E::Let(n, t2, v2, b2, nd))
                }
                E::Proj(sn, i, x) => {
                    let x2 = self.delta_expand(x, cs, cache);
                    self.m.st().mk(E::Proj(sn, i, x2))
                }
                E::MData(kv, x) => {
                    let x2 = self.delta_expand(x, cs, cache);
                    self.m.st().mdata(kv, x2)
                }
                _ => e,
            }
        };
        cache.insert(e, r);
        r
    }

    /// `OfNat.ofNat Nat lit (instOfNatNat lit)` for a raw `Nat` literal (`E::Nat` or `E::BigNat`).
    pub(super) fn mk_nat_of_raw_lit(&mut self, lit: Expr) -> Expr {
        let nat = self.m.k().nat;
        let nat = self.m.st().cnst(nat, &[]);
        let inst = self.mk_const_app("instOfNatNat", &[], &[lit]);
        self.mk_const_app("OfNat.ofNat", &[crate::level::LevelStore::ZERO], &[nat, lit, inst])
    }

    /// `OfNat.ofNat Nat n (instOfNatNat n)`.
    pub(super) fn mk_nat_lit_expr(&mut self, n: u64) -> Expr {
        let lit = self.m.st().nat_lit(n);
        self.mk_nat_of_raw_lit(lit)
    }

    /// Whether `c` names a simproc (Lean's `Simp.isSimproc`/`isBuiltinSimproc`).
    pub(super) fn is_simproc(&self, c: Name) -> bool {
        self.m.info().simprocs.iter().any(|s| s.name == c && self.m.visible_module(s.module))
    }

    /// Lean's `getOfNatValue? e ty`: `n` of `OfNat.ofNat ty n _` with `n` a raw literal.
    fn of_nat_value(&self, e: Expr, ty: &str) -> Option<u64> {
        let st = self.m.st_ref();
        let (f, args) = st.app_args(e);
        if st.const_name(f) != Some(self.m.k().of_nat) || args.len() != 3 || st.head_const(args[0]).map(|c| st.names.display(c).to_string()).as_deref() != Some(ty) {
            return None;
        }
        match st.get(args[1]) {
            E::Nat(n) => Some(n),
            _ => None,
        }
    }

    /// Lean's literal applications whose raw numeric arguments are kept intact by simp.
    fn simp_literal_head(&self, e: Expr) -> Option<Name> {
        let st = self.m.st_ref();
        if !matches!(st.get(e), E::App(..)) {
            return None;
        }
        let (head, args) = st.app_args(e);
        let name = st.const_name(head)?;
        let raw_nat = |expr| matches!(st.get(expr), E::Nat(_) | E::BigNat(_));
        let known = self.m.k();
        let literal = if name == known.of_nat {
            args.len() >= 3 && raw_nat(args[1])
        } else if name == known.of_scientific {
            args.len() == 5 && raw_nat(args[2]) && raw_nat(args[4])
        } else if name == known.char_of_nat {
            args.len() == 1 && raw_nat(args[0])
        } else {
            false
        };
        literal.then_some(name)
    }

    fn simp_step(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<SRes> {
        match self.m.st_ref().get(e) {
            E::App(..) => {
                if self.simp_literal_head(e).is_some() {
                    return Ok(SRes::same(e));
                }
                // Lean's `Simp.congr`: the user congruence theorems of the head first.
                if ctx.user_congr
                    && let Some(r) = self.user_congr(ctx, e)?
                {
                    return Ok(r);
                }
                self.simp_app(ctx, e)
            }
            E::Lam(..) => self.with_parent(ctx, e, |me, ctx| me.simp_lambda(ctx, e)),
            E::Pi(..) => self.with_parent(ctx, e, |me, ctx| me.simp_forall(ctx, e)),
            E::Proj(..) => self.simp_proj(ctx, e),
            E::Let(..) => self.simp_let(ctx, e),
            // `simpConst`.
            E::Const(..) => Ok(SRes::same(self.reduce(ctx, e)?)),
            E::MVar(_) => Ok(SRes::same(self.m.instantiate_mvars(e))),
            E::MData(kv, x) => {
                let r = self.simp(ctx, x)?;
                Ok(SRes { expr: self.m.st().mdata(kv, r.expr), ..r })
            }
            E::FVar(x) => Ok(SRes::same(self.reduce_fvar(ctx, e, x))),
            _ => Ok(SRes::same(e)),
        }
    }

    /// Lean's `simpProj`: a projection of a constructor reduced, else its structure simplified when the
    /// projection's type does not depend on it (the proof by `Eq.ndrec` on `fun s => e = s.i`), else `dsimp`.
    fn simp_proj(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<SRes> {
        let E::Proj(sn, i, s) = self.m.st_ref().get(e) else { unreachable!() };
        let c = self.m.with_transparency(T::Reducible, |m| m.whnf(s))?;
        if let Some(i) = i.small()
            && let Some(v) = self.m.project_core(c, i)?
        {
            return Ok(SRes::same(v));
        }
        // The motive is built and checked outside `withSimpMetaConfig`: in the caller's `zetaDelta` (`caller_zeta`).
        let (on, set) = self.caller_zeta(ctx);
        let zeta = self.m.enter_zeta_delta(on, set);
        let st = self.m.infer(s);
        let saved = self.m.lctx();
        let motive = st.and_then(|st| {
            let xn = self.m.n("s");
            let x = self.m.push_local(xn, st, None, BI::Default, false);
            let p = self.m.st().mk(E::Proj(sn, i, x));
            let pt = self.m.infer(p)?;
            let xi = self.m.fvar_id(x);
            if self.m.st().contains_fvar(pt, xi) {
                return Ok(None);
            }
            let eq = self.mk_eq(e, p)?;
            let motive = self.m.mk_lambda(&[x], eq)?;
            Ok(self.m.is_type_correct(motive).then_some((st, motive)))
        });
        self.m.set_lctx(saved);
        self.m.exit_zeta_delta(zeta);
        let Some((st, motive)) = motive? else { return Ok(SRes::same(self.dsimp(ctx, e)?)) };
        let r = self.simp(ctx, s)?;
        let e_new = self.m.st().mk(E::Proj(sn, i, r.expr));
        let Some(h) = r.proof else { return Ok(SRes::same(e_new)) };
        let refl = self.mk_eq_refl(e)?;
        let u = self.m.get_level(st)?;
        let h_new = self.mk_const_app("Eq.ndrec", &[crate::level::LevelStore::ZERO, u], &[st, s, motive, refl, r.expr, h]);
        Ok(SRes::new(e_new, Some(h_new)))
    }

    /// The first `@[congr]` theorem for `e`'s head constant that rewrites a part of `e`.
    fn user_congr(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Option<SRes>> {
        let f = self.m.st_ref().app_fn(e);
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(None) };
        let thms = match &ctx.congr_view {
            Some(view) => view.get(&c).cloned(),
            None => self.m.info().congr_theorems(c).map(std::sync::Arc::<[_]>::from),
        };
        let Some(thms) = thms else { return Ok(None) };
        for t in thms.iter() {
            let r = self.with_new_mctx_depth(|me| me.with_parent(ctx, e, |me, ctx| me.try_simp_congr(ctx, e, t)))?;
            if r.is_some() {
                return Ok(r);
            }
        }
        Ok(None)
    }

    /// Lean's `trySimpCongrTheorem?`: the theorem's left side unifies with `e` (less extra
    /// arguments), each hypothesis `∀ zs, lhs = ?rhs zs` is solved by simplifying `lhs`, and at
    /// least one of them changes something.
    fn try_simp_congr(&mut self, ctx: &mut SimpCtx, e: Expr, t: &crate::info::CongrThm) -> R<Option<SRes>> {
        if self.m.find(t.name).is_none() {
            return Ok(None);
        }
        self.record_congr_theorem(ctx, t.name);
        let thm = self.const_fresh(t.name);
        let ty = self.m.infer(thm)?;
        let hint = self.m.n("binderNameHint");
        let has_binder_name_hint = self.mentions_any(ty, &[hint]);
        let (xs, bis, ty) = self.meta_telescope(ty, usize::MAX)?;
        if t.hyps.iter().any(|&i| i as usize >= xs.len()) {
            return Ok(None);
        }
        let ty = self.m.instantiate_mvars(ty);
        let (head, targs) = self.m.st_ref().app_args(ty);
        let is_iff = self.m.st_ref().const_name(head) == Some(self.m.n("Iff"));
        if targs.len() < 2 {
            return Ok(None);
        }
        let (lhs, rhs) = (targs[targs.len() - 2], targs[targs.len() - 1]);
        let num = self.m.st_ref().app_args(lhs).1.len();
        let (f, args) = self.m.st_ref().app_args(e);
        let (core, extra) = if args.len() > num {
            (self.m.st().apps(f, &args[..num]), &args[num..])
        } else {
            (e, &[][..])
        };
        if !self.simp_def_eq(&ctx.cfg, lhs, core)? {
            return Ok(None);
        }
        let mut modified = false;
        for &i in &t.hyps {
            let h = xs[i as usize];
            let ht = self.m.infer(h)?;
            let ht = self.m.instantiate_mvars(ht);
            let ht = if has_binder_name_hint { self.resolve_binder_name_hint(ht) } else { ht };
            match self.process_congr_hyp(ctx, h, ht) {
                Ok(true) => modified = true,
                Ok(false) => {}
                Err(ex) if ex.is_runtime() => return Err(ex),
                Err(_) => return Ok(None),
            }
        }
        if !modified || !self.synthesize_args(ctx, &xs, &bis, &ThmLabel::decl(t.name))? {
            return Ok(None);
        }
        let e_new = self.m.instantiate_mvars(rhs);
        let p = self.m.st().apps(thm, &xs);
        let mut proof = self.m.instantiate_mvars(p);
        if is_iff {
            let l = self.m.instantiate_mvars(lhs);
            proof = self.mk_const_app("propext", &[], &[l, e_new, proof]);
        }
        if self.m.has_assignable_mvar(proof) || self.m.has_assignable_mvar(e_new) {
            return Ok(None);
        }
        // `congrArgs` with the extra arguments.
        self.simp_congr_args(ctx, SRes::new(e_new, Some(proof)), extra).map(Some)
    }

    /// Lean's `congrArgs`: simplify the arguments left over after a congruence theorem applies.
    fn simp_congr_args(&mut self, ctx: &mut SimpCtx, mut r: SRes, args: &[Expr]) -> R<SRes> {
        if args.is_empty() {
            return Ok(r);
        }
        let infos = self.param_deps(r.expr, args.len())?;
        for (i, &arg) in args.iter().enumerate() {
            let info = infos.get(i);
            if info.is_some_and(|p| p.inst) && (!ctx.cfg.instances || ctx.cfg.ground) {
                r = self.congr_fun_res(r, arg)?;
                continue;
            }
            let mut independent = info.is_some_and(|p| !p.fwd);
            if !independent {
                let ty = self.m.infer(r.expr)?;
                let ty = self.m.with_transparency(T::Default, |m| m.whnf(ty))?;
                independent = matches!(self.m.st_ref().get(ty), E::Pi(_, _, _, b) if !self.m.st_ref().has_loose_bvar(b, 0));
            }
            r = if independent {
                let result = self.simp(ctx, arg)?;
                self.congr_app(r, result)?
            } else {
                let arg = self.dsimp(ctx, arg)?;
                self.congr_fun_res(r, arg)?
            };
        }
        Ok(r)
    }

    /// Lean's `processCongrHypothesis`: for `h : ∀ xs, lhs = ?m zs`, `lhs` simplified, `?m` assigned
    /// `fun zs => lhs'` and `h` the proof; whether that changed something.
    fn process_congr_hyp(&mut self, ctx: &mut SimpCtx, h: Expr, ht: Expr) -> R<bool> {
        let saved = self.m.lctx();
        let r = (|| {
            let mut t = ht;
            let mut locals = Vec::new();
            loop {
                if !matches!(self.m.st_ref().get(t), E::Pi(..)) {
                    let w = self.m.whnf(t)?;
                    if !matches!(self.m.st_ref().get(w), E::Pi(..)) {
                        break;
                    }
                    t = w;
                }
                let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) else { break };
                let l = self.m.push_local(x, d, None, bi, false);
                locals.push(l);
                t = self.m.st().instantiate1(b, l);
            }
            let (head, args) = self.m.st_ref().app_args(t);
            if args.len() < 2 {
                return err("congr: hypothesis is not an equation");
            }
            let is_iff = self.m.st_ref().const_name(head) == Some(self.m.n("Iff"));
            let lhs = self.m.instantiate_mvars(args[args.len() - 2]);
            let r = self.with_new_lemmas(ctx, &locals, |me, ctx| me.simp(ctx, lhs))?;
            let (m, zs) = self.m.st_ref().app_args(args[args.len() - 1]);
            let val = self.m.mk_lambda(&zs, r.expr)?;
            if !self.simp_def_eq(&ctx.cfg, m, val)? {
                return err("congr: hypothesis failed");
            }
            let mut proof = self.get_proof(r)?;
            if is_iff {
                // `mkIffOfEq`: `h` of `propext h`, else `Iff.of_eq` at the sides of `h`'s type (`mkAppM`), which
                // for a proof-free step are both `r.expr`, not `lhs`.
                let (f, pargs) = self.m.st_ref().app_args(proof);
                proof = if self.m.st_ref().const_name(f) == Some(self.m.n("propext")) && pargs.len() == 3 {
                    pargs[2]
                } else {
                    let pt = self.m.infer(proof)?;
                    let pt = self.m.instantiate_mvars(pt);
                    let Some((_, a, b, _)) = self.eq_parts(pt)? else { return err("congr: hypothesis failed") };
                    self.mk_const_app("Iff.of_eq", &[], &[a, b, proof])
                };
            }
            let pl = self.m.mk_lambda(&locals, proof)?;
            if !self.m.is_def_eq(h, pl)? {
                return err("congr: hypothesis failed");
            }
            Ok(r.proof.is_some() || (!locals.is_empty() && !self.eqv(ctx, lhs, r.expr)))
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Drop the unification failures, parameter information and constants' theorems found under other reducibility
    /// statuses (as the
    /// meta layer's reduction caches do, `Meta::sync_reducibility`).
    fn sync_simp_reducibility(&mut self) {
        let v = self.m.info().red.version();
        if v != self.simp_red {
            self.simp_red = v;
            self.simp_unify_failed.clear();
            self.simp_param_deps.clear();
            // Their keys are discrimination tree paths at reducible transparency.
            self.simp_const_thms.clear();
            self.simp_const_thms_decl.clear();
        }
    }

    /// The parameters of `f` applied to `n` arguments (Lean's `FunInfo`). A constant's is the environment's
    /// (`realizeValue`), made in a fresh `Meta.Context`: at default transparency, without the caller's unfolding
    /// predicate.
    pub(super) fn param_deps(&mut self, f: Expr, n: usize) -> R<std::sync::Arc<Vec<ParamDeps>>> {
        if self.m.st_ref().ex.has_any_mvar(f) {
            return Ok(self.param_deps_core(f, n)?.into());
        }
        let constant = matches!(self.m.st_ref().get(f), E::Const(..));
        let transparency = if constant { T::Default } else { self.m.transparency().max(T::Default) };
        let key = (f, n, transparency);
        self.sync_simp_reducibility();
        if let Some(r) = self.simp_param_deps.get(&key) {
            return Ok(r.clone());
        }
        let r: std::sync::Arc<Vec<ParamDeps>> = if constant {
            let outer = self.m.transparency();
            self.m.set_transparency(T::Default);
            let suspended = self.m.suspend_can_unfold();
            let r = self.param_deps_core(f, n);
            self.m.resume_can_unfold(suspended);
            self.m.set_transparency(outer);
            r?.into()
        } else {
            self.param_deps_core(f, n)?.into()
        };
        self.simp_param_deps.insert(key, r.clone());
        Ok(r)
    }
    fn param_deps_core(&mut self, f: Expr, n: usize) -> R<Vec<ParamDeps>> {
        let saved = self.m.lctx();
        let transparency = self.m.transparency();
        self.m.set_transparency(transparency.max(T::Default));
        let r = (|| -> R<Vec<ParamDeps>> {
            let ft = self.m.infer(f)?;
            // Lean's `getClassSubobjectMask?`: class constructor subobjects are eligible for congruence.
            let class_ctor = self.m.st_ref().const_name(f).and_then(|ctor| match self.m.const_kind(ctor) {
                Some(crate::env::Kind::Ctor { induct, nparams, .. }) if self.m.info().classes.contains_key(induct) => {
                    Some((*induct, *nparams as usize))
                }
                _ => None,
            });
            let mut t = ft;
            let mut xs: Vec<Expr> = Vec::new();
            let mut start = 0usize;
            let mut doms = Vec::new();
            let mut out = Vec::new();
            while xs.len() < n {
                // `forallBoundedTelescope`: the type reduced only to expose a further binder; without one, the
                // result type is the unreduced one.
                let (x, bi, d, b) = if let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) {
                    (x, bi, self.m.st().instantiate_rev(d, &xs[start..]), b)
                } else {
                    if start < xs.len() {
                        t = self.m.st().instantiate_rev(t, &xs[start..]);
                        start = xs.len();
                    }
                    let pi = self.m.whnf(t)?;
                    let E::Pi(x, bi, d, b) = self.m.st_ref().get(pi) else { break };
                    (x, bi, d, b)
                };
                let is_prop = self.m.is_prop(d)?;
                let is_dec = {
                    // Lean's `isDecInst` opens all binders: predicate and relation decisions
                    // are functions returning `Decidable`, which can be resynthesized too.
                    let lctx = self.m.lctx();
                    let transparency = self.m.transparency().max(T::Default);
                    let h = self.m.with_transparency(transparency, |m| {
                        let (_, body) = m.forall_telescope_reducing(d)?;
                        m.whnf(body)
                    });
                    self.m.set_lctx(lctx);
                    let hf = self.m.st_ref().app_fn(h?);
                    self.m.st_ref().const_name(hf).is_some_and(|c| self.m.st_ref().names.display(c) == "Decidable")
                };
                let back: Vec<usize> = (0..xs.len()).filter(|&j| {
                    let xj = self.m.fvar_id(xs[j]);
                    self.mentions(d, xj)
                }).collect();
                let xe = self.m.push_local(x, d, None, bi, false);
                let inst = bi != BI::Default && self.m.is_class(d)?.is_some();
                let subobject = class_ctor.is_some_and(|(induct, nparams)| {
                    xs.len() >= nparams && self.m.info().structures.get(&induct)
                        .and_then(|info| info.field(x)).is_some_and(|field| field.subobject.is_some())
                });
                out.push(ParamDeps { inst, subobject, explicit: bi == BI::Default, fwd: false, res_dep: false, is_prop, is_dec, back });
                doms.push(d);
                xs.push(xe);
                t = b;
            }
            let res = if start < xs.len() { self.m.st().instantiate_rev(t, &xs[start..]) } else { t };
            for i in 0..out.len() {
                let xi = self.m.fvar_id(xs[i]);
                out[i].res_dep = self.mentions(res, xi);
                // Lean's `hasFwdDeps`: a later parameter's type or the result type depends on it.
                out[i].fwd = out[i].res_dep || doms[i + 1..].iter().any(|&d| self.mentions(d, xi));
            }
            Ok(out)
        })();
        self.m.set_lctx(saved);
        self.m.set_transparency(transparency);
        r
    }

    /// Which arguments of `f`'s parameters, all of them, its simp congruence lemma rewrites (`.eq` among
    /// `mkCongrSimp?`'s kinds).
    pub(super) fn congr_simp_eq_args(&mut self, f: Expr) -> R<Vec<bool>> {
        let infos = self.param_deps(f, usize::MAX)?;
        Ok(Self::congr_kinds(&infos).into_iter().map(|k| k == Kind::Eq).collect())
    }

    /// Lean's `getCongrSimpKinds` with `fixKindsForDependencies`.
    pub(super) fn congr_kinds(infos: &[ParamDeps]) -> Vec<Kind> {
        let mut kinds: Vec<Kind> = Vec::with_capacity(infos.len());
        for p in infos {
            let k = if p.res_dep {
                Kind::Fixed
            } else if p.is_prop {
                Kind::Cast
            } else if p.inst && !p.subobject {
                if p.is_dec && p.back.iter().any(|&j| kinds[j] == Kind::Eq) { Kind::Subsingleton } else { Kind::Fixed }
            } else {
                Kind::Eq
            };
            kinds.push(k);
        }
        for i in 0..infos.len() {
            if (i + 1..infos.len()).any(|j| infos[j].back.contains(&i) && matches!(kinds[j], Kind::Eq | Kind::Fixed)) {
                kinds[i] = Kind::Fixed;
            }
        }
        kinds
    }

    fn mentions(&mut self, e: Expr, x: u32) -> bool {
        self.m.st().contains_fvar(e, x)
    }

    /// Lean's `congrDefault`: try an automatic congruence theorem, then simplify its
    /// resulting application head. Without a theorem, simplify the application spine.
    fn simp_app(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<SRes> {
        let (f, args) = self.m.st_ref().app_args(e);
        let theorem = if let Some(thm) = ctx.congr_cache.get(&f) {
            thm.clone()
        } else {
            let thm = self.simp_congr_theorem(f, ctx.cfg.congr_consts)?.map(std::sync::Arc::new);
            ctx.congr_cache.insert(f, thm.clone());
            thm
        };
        if let Some(thm) = theorem
            && thm.kinds.len() == args.len()
            && let Some(result) = self.simp_app_auto(ctx, e, f, &args, &thm)?
        {
            let (f, args) = self.m.st_ref().app_args(result.expr);
            let mut head = self.simp(ctx, f)?;
            if self.eqv(ctx, head.expr, f) {
                return Ok(result);
            }
            for &arg in &args {
                head = self.congr_fun_res(head, arg)?;
            }
            return self.trans(result, head);
        }
        let infos = self.param_deps(f, args.len())?;
        self.with_parent(ctx, e, |me, ctx| me.simp_app_using_congr(ctx, e, f, &args, &infos))
    }

    /// `simpAppUsingCongr`: the function and the arguments simplified, combined by `congrArg`, `congrFun`,
    /// `congrFun'` and `congr` stated at the original application's function and arguments.
    fn simp_app_using_congr(&mut self, ctx: &mut SimpCtx, orig: Expr, f: Expr, args: &[Expr], infos: &[ParamDeps]) -> R<SRes> {
        let mut spine: smallvec::SmallVec<[Expr; 8]> = smallvec::SmallVec::with_capacity(args.len() + 1);
        let mut cur = orig;
        spine.push(cur);
        for _ in 0..args.len() {
            let E::App(g, _) = self.m.st_ref().get(cur) else { unreachable!("an application") };
            cur = g;
            spine.push(cur);
        }
        spine.reverse();
        let mut r = self.simp(ctx, f)?;
        let fty_arrow = |el: &mut Self, ctx: &SimpCtx, f: Expr| -> R<bool> {
            let t = el.congr_fn_type(ctx, f)?;
            Ok(matches!(el.m.st_ref().get(t), E::Pi(_, _, _, b) if el.m.st_ref().ex.lbr(b) == 0))
        };
        for (i, &a) in args.iter().enumerate() {
            let fe = spine[i];
            let e = spine[i + 1];
            let simp_arg = if i < infos.len() {
                let (inst, fwd) = (infos[i].inst, infos[i].fwd);
                if inst && (!ctx.cfg.instances || ctx.cfg.ground) {
                    None
                } else {
                    Some(!fwd || fty_arrow(self, ctx, fe)?)
                }
            } else {
                Some(fty_arrow(self, ctx, fe)?)
            };
            r = match simp_arg {
                None => self.congr_fun_at(ctx, e, r, a)?,
                Some(true) => {
                    let ra = self.simp(ctx, a)?;
                    self.congr_at(e, r, ra)?
                }
                Some(false) => {
                    let a2 = self.dsimp(ctx, a)?;
                    self.congr_fun_at(ctx, e, r, a2)?
                }
            };
        }
        Ok(r)
    }

    /// `whnfD (inferType f)` of `simpAppUsingCongr` and its `mkCongrFun'`, which Lean runs outside
    /// `withSimpMetaConfig`: in the caller's `zetaDelta` (`caller_zeta`), where a function's type headed by a let
    /// variable unfolds. A run whose configuration unfolds no let variable its caller's does not reduces a function type
    /// to the caller's when it reduces it to a `∀`; any other result is reduced again in the caller's configuration.
    fn congr_fn_type(&mut self, ctx: &SimpCtx, f: Expr) -> R<Expr> {
        let t = self.m.infer(f)?;
        let ty = self.m.with_transparency(T::Default, |m| m.whnf(t))?;
        if !ctx.cfg.zeta_delta && matches!(self.m.st_ref().get(ty), E::Pi(..)) {
            return Ok(ty);
        }
        let (on, set) = self.caller_zeta(ctx);
        let zeta = self.m.enter_zeta_delta(on, set);
        if zeta.is_none() {
            return Ok(ty);
        }
        let ty = self.m.with_transparency(T::Default, |m| m.whnf(t));
        self.m.exit_zeta_delta(zeta);
        ty
    }

    /// `mkCongrFun'` of `simpAppUsingCongr`: `e`'s function rewritten by `r`, applied to `a`, by `congrFun` at `e`'s
    /// function.
    fn congr_fun_at(&mut self, ctx: &SimpCtx, e: Expr, r: SRes, a: Expr) -> R<SRes> {
        let E::App(f, orig_a) = self.m.st_ref().get(e) else { unreachable!("an application") };
        let e2 = if r.expr == f && a == orig_a { e } else { self.m.st().app(r.expr, a) };
        let Some(hf) = r.proof else { return Ok(SRes::same(e2)) };
        let alpha = self.m.infer(a)?;
        let u = self.m.get_level(alpha)?;
        let et = self.m.infer(e)?;
        let v = self.m.get_level(et)?;
        let ft = self.congr_fn_type(ctx, f)?;
        let E::Pi(x, _, _, bx) = self.m.st_ref().get(ft) else {
            return self.throw_msg(crate::md!["failed to build congruence proof, function expected", crate::meta::msg_data::MsgData::Indent(f)]);
        };
        let beta = self.m.st().lam(x, BI::Default, alpha, bx);
        let proof = self.mk_const_app("congrFun", &[u, v], &[alpha, beta, f, r.expr, hf, a]);
        Ok(SRes::new(e2, Some(proof)))
    }

    /// `mkCongr'` of `simpAppUsingCongr`: `e`'s function and argument rewritten by `rf` and `ra`, by `congrFun'`,
    /// `congrArg` or `congr` at `e`'s function and argument.
    fn congr_at(&mut self, e: Expr, rf: SRes, ra: SRes) -> R<SRes> {
        let E::App(f, a) = self.m.st_ref().get(e) else { unreachable!("an application") };
        let e2 = if rf.expr == f && ra.expr == a { e } else { self.m.st().app(rf.expr, ra.expr) };
        if rf.proof.is_none() && ra.proof.is_none() {
            return Ok(SRes::same(e2));
        }
        let alpha = self.m.infer(a)?;
        let u = self.m.get_level(alpha)?;
        let beta = self.m.infer(e)?;
        let v = self.m.get_level(beta)?;
        let proof = match (rf.proof, ra.proof) {
            (Some(hf), None) => self.mk_const_app("congrFun'", &[u, v], &[alpha, beta, f, rf.expr, hf, ra.expr]),
            (None, Some(ha)) => self.mk_const_app("congrArg", &[u, v], &[alpha, beta, a, ra.expr, rf.expr, ha]),
            (Some(hf), Some(ha)) => self.mk_const_app("congr", &[u, v], &[alpha, beta, f, rf.expr, a, ra.expr, hf, ha]),
            (None, None) => unreachable!(),
        };
        Ok(SRes::new(e2, Some(proof)))
    }

    /// Lean's `tryAutoCongrTheorem?`: simplify the arguments and instantiate the theorem's
    /// right-hand side, including its casts and any resynthesized instances.
    fn simp_app_auto(&mut self, ctx: &mut SimpCtx, e: Expr, f: Expr, args: &[Expr], thm: &SimpCongrTheorem) -> R<Option<SRes>> {
        let mut results = Vec::with_capacity(args.len());
        let mut simplified = false;
        let mut has_proof = false;
        let mut has_cast = false;
        let infos = if ctx.cfg.ground { Some(self.param_deps(f, args.len())?) } else { None };
        for (i, (&arg, &kind)) in args.iter().zip(&thm.kinds).enumerate() {
            if infos.as_ref().and_then(|infos| infos.get(i)).is_some_and(|info| info.inst) {
                results.push(SRes::same(arg));
                continue;
            }
            let result = match kind {
                Kind::Fixed => SRes::same(self.dsimp(ctx, arg)?),
                Kind::Eq => self.simp(ctx, arg)?,
                Kind::Cast => {
                    has_cast = true;
                    SRes::same(arg)
                }
                Kind::Subsingleton => SRes::same(arg),
            };
            simplified |= !self.eqv(ctx, result.expr, arg);
            has_proof |= result.proof.is_some();
            results.push(result);
        }
        if !simplified {
            return Ok(Some(SRes::same(e)));
        }
        if !has_proof && !has_cast {
            let new_args: Vec<_> = results.iter().map(|r| r.expr).collect();
            return Ok(Some(SRes::same(self.m.st().apps(f, &new_args))));
        }

        let mut proof = thm.proof;
        let mut ty = thm.ty;
        let mut subst = Vec::new();
        for ((&arg, &result), &kind) in args.iter().zip(&results).zip(&thm.kinds) {
            proof = self.m.st().app(proof, arg);
            ty = self.binding_body(ty)?;
            match kind {
                Kind::Fixed => subst.push(result.expr),
                Kind::Cast => subst.push(arg),
                Kind::Eq => {
                    let eq = self.simp_argument_proof(arg, result)?;
                    proof = self.m.st().apps(proof, &[result.expr, eq]);
                    subst.extend([arg, result.expr, eq]);
                    ty = self.binding_body(ty)?;
                    ty = self.binding_body(ty)?;
                }
                Kind::Subsingleton => {
                    subst.push(arg);
                    let domain = self.binding_domain(ty)?;
                    let cls = self.m.st().instantiate_rev(domain, &subst);
                    let arg_ty = self.m.infer(arg)?;
                    // Outside `withSimpMetaConfig`: in the caller's `zetaDelta` (`caller_zeta`).
                    let (on, set) = self.caller_zeta(ctx);
                    let found = self.m.with_zeta_delta(on, set, |m| {
                        if m.is_def_eq(arg_ty, cls)? {
                            return Ok(Some(arg));
                        }
                        match m.synth_instance(cls) {
                            Ok(v) => Ok(v),
                            Err(ex) if ex.is_stuck() => Ok(None),
                            Err(e) => Err(e),
                        }
                    })?;
                    let Some(instance) = found else { return Ok(None) };
                    proof = self.m.st().app(proof, instance);
                    subst.push(instance);
                    ty = self.binding_body(ty)?;
                }
            }
        }
        let eq = self.m.st().instantiate_rev(ty, &subst);
        let Some((_, _, rhs, _)) = self.eq_parts(eq)? else { return err("simp: congruence theorem must conclude an equality") };
        let expr = if has_cast { self.remove_unnecessary_casts(rhs) } else { rhs };
        Ok(Some(SRes::new(expr, has_proof.then_some(proof))))
    }

    /// Lean's `Result.getProof'`: preserve the expected type of a reflexivity
    /// proof when the two expressions require stronger transparency to unify.
    fn simp_argument_proof(&mut self, source: Expr, result: SRes) -> R<Expr> {
        if let Some(proof) = result.proof {
            return Ok(proof);
        }
        let refl = self.mk_refl(result.expr)?;
        if self.m.with_transparency(T::Reducible, |m| m.is_def_eq(source, result.expr))? {
            return Ok(refl);
        }
        let ty = self.mk_eq(source, result.expr)?;
        Ok(self.mk_const_app("id", &[crate::level::LevelStore::ZERO], &[ty, refl]))
    }

    /// The congruence step of the conv tactics `arg` and `congr` (Lean's `mkCongrArgZeroThm` and
    /// `mkCongrThm`): `f args = f args'` by the proof of `mkCongrSimpCore?`'s congruence theorem applied to the
    /// arguments, where each selected argument `args[i]` becomes a new `?rᵢ` with a new goal `?gᵢ : args[i] = ?rᵢ`.
    /// `arg_zero` selects the first argument with the kinds of `getCongrSimpKindsForArgZero` (the arguments past the
    /// function's arity by `mkCongrFun`); otherwise the explicit arguments the congruence kinds equate (those past
    /// the arity by a congruence step of their own). `arg` preserves `tag`; `congr` appends each argument binder
    /// name. Returns the proof of the step and the new goals; `tactic` names the conv tactic in errors.
    pub(super) fn conv_congr(&mut self, tactic: &str, f: Expr, args: &[Expr], arg_zero: bool, tag: Name) -> R<(Expr, Vec<Expr>)> {
        let infos = self.param_deps(f, args.len())?;
        let fail_msg = if arg_zero { format!("`{tactic}` conv tactic failed to create congruence theorem") } else { "'congr' conv tactic failed to create congruence theorem".to_string() };
        let fail = || err(fail_msg.clone());
        let cannot_select = || err(format!("`{tactic}` conv tactic failed, cannot select argument"));
        let mut kinds = if arg_zero {
            let mut kinds: Vec<Kind> = Vec::with_capacity(infos.len());
            for (i, p) in infos.iter().enumerate() {
                let k = if p.res_dep {
                    Kind::Fixed
                } else if i == 0 {
                    Kind::Eq
                } else if p.is_prop {
                    Kind::Cast
                } else if p.inst && p.is_dec && p.back.iter().any(|&j| kinds[j] == Kind::Eq) {
                    Kind::Subsingleton
                } else {
                    Kind::Fixed
                };
                kinds.push(k);
            }
            for i in 0..infos.len() {
                if (i + 1..infos.len()).any(|j| infos[j].back.contains(&i) && matches!(kinds[j], Kind::Eq | Kind::Fixed)) {
                    kinds[i] = Kind::Fixed;
                }
            }
            kinds
        } else {
            Self::congr_kinds(&infos)
        };
        // `mkCongrSimpCore? (subsingletonInstImplicitRhs := false)`, cast-like kinds fixed when the theorem fails.
        let backs: Vec<Vec<usize>> = infos.iter().map(|p| p.back.clone()).collect();
        let saved = self.m.lctx();
        let mut thm = self.mk_congr_simp(f, &backs, &kinds, BI::Implicit);
        if matches!(thm, Ok(None)) && kinds.iter().any(|k| matches!(k, Kind::Cast | Kind::Subsingleton)) {
            kinds = kinds.iter().map(|&k| if matches!(k, Kind::Cast | Kind::Subsingleton) { Kind::Fixed } else { k }).collect();
            thm = self.mk_congr_simp(f, &backs, &kinds, BI::Implicit);
        }
        self.m.set_lctx(saved);
        let Some((_, mut proof)) = thm? else { return fail() };
        if arg_zero && kinds.first() != Some(&Kind::Eq) {
            return cannot_select();
        }
        let mut e_new = f;
        let mut goals = Vec::new();
        let mut insts = Vec::new();
        for (i, &kind) in kinds.iter().enumerate() {
            let arg = args[i];
            match kind {
                Kind::Fixed | Kind::Cast => {
                    e_new = self.m.st().app(e_new, arg);
                    proof = self.m.st().app(proof, arg);
                }
                Kind::Eq if arg_zero || infos[i].explicit => {
                    if arg_zero && !goals.is_empty() {
                        return cannot_select();
                    }
                    let tag = if arg_zero {
                        tag
                    } else {
                        let pt = self.m.infer(proof)?;
                        let pt = self.m.whnf(pt)?;
                        let E::Pi(name, ..) = self.m.st_ref().get(pt) else { return fail() };
                        super::hygiene::append_tag(&mut self.m.st().names, tag, name)
                    };
                    let (rhs, h) = self.conv_goal_for_tagged(arg, tag)?;
                    e_new = self.m.st().app(e_new, rhs);
                    proof = self.m.st().apps(proof, &[arg, rhs, h]);
                    goals.push(h);
                }
                Kind::Eq => {
                    let refl = self.mk_eq_refl(arg)?;
                    e_new = self.m.st().app(e_new, arg);
                    proof = self.m.st().apps(proof, &[arg, arg, refl]);
                }
                Kind::Subsingleton => {
                    proof = self.m.st().app(proof, arg);
                    let pt = self.m.infer(proof)?;
                    let pt = self.m.whnf(pt)?;
                    let E::Pi(_, _, d, _) = self.m.st_ref().get(pt) else { return fail() };
                    let rhs = self.m.new_mvar(d, crate::meta::MKind::Natural);
                    e_new = self.m.st().app(e_new, rhs);
                    proof = self.m.st().app(proof, rhs);
                    insts.push(rhs);
                }
            }
        }
        let rest = &args[kinds.len()..];
        if arg_zero {
            for &a in rest {
                proof = self.mk_congr_fun(proof, a)?;
            }
        } else if !rest.is_empty() {
            if kinds.is_empty() {
                return fail();
            }
            let (p2, more) = self.conv_congr(tactic, e_new, rest, false, tag)?;
            for &a in rest {
                proof = self.mk_congr_fun(proof, a)?;
            }
            proof = self.mk_eq_trans(proof, p2)?;
            goals.extend(more);
        }
        goals.extend(insts);
        Ok((proof, goals))
    }

    /// Lean's `mkConvGoalFor arg tag`: a new `?r` of `arg`'s type and the goal `?g : arg = ?r` (annotated as a
    /// conversion goal), tagged `tag`.
    fn conv_goal_for_tagged(&mut self, arg: Expr, tag: Name) -> R<(Expr, Expr)> {
        let ty = self.m.infer(arg)?;
        let r = self.m.new_mvar(ty, crate::meta::MKind::Natural);
        let eq = self.mk_eq(arg, r)?;
        let annotation = self.m.n("_lhsGoal");
        let eq = self.mk_annotation(annotation, eq);
        let h = self.m.new_mvar_named(eq, crate::meta::MKind::SyntheticOpaque, tag);
        Ok((r, h))
    }

    fn simp_lambda(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<SRes> {
        let saved = self.m.lctx();
        let r = (|| {
            let mut xs = Vec::new();
            let mut b = e;
            let mut dom_changed = false;
            while let E::Lam(x, bi, d, body) = self.m.st_ref().get(b) {
                let d0 = self.m.st().instantiate_rev(d, &xs);
                let d = self.dsimp(ctx, d0)?;
                dom_changed |= d != d0;
                let xv = self.m.push_local(x, d, None, bi, false);
                xs.push(xv);
                b = body;
            }
            let body = self.m.st().instantiate_rev(b, &xs);
            let r = self.with_new_lemmas(ctx, &xs, |me, ctx| me.simp(ctx, body))?;
            if !dom_changed && r.expr == body && r.proof.is_none() {
                return Ok(SRes::same(e));
            }
            let e_new = self.m.mk_lambda(&xs, r.expr)?;
            let proof = match r.proof {
                None => None,
                Some(h) => {
                    let mut p = h;
                    for &x in xs.iter().rev() {
                        let lam = self.m.mk_lambda(&[x], p)?;
                        p = self.mk_funext(lam)?;
                    }
                    Some(p)
                }
            };
            Ok(SRes::new(e_new, proof))
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `simpLet`: a `have` telescope simplified by `simp_have_telescope`; a `let` made a `have` where its
    /// body does not depend on its value (`letToHave`), else only `dsimp`ed.
    fn simp_let(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<SRes> {
        if let E::Let(_, _, _, _, true) = self.m.st_ref().get(e) {
            return self.simp_have_telescope(ctx, e);
        }
        let e2 = if ctx.cfg.let_to_have { self.m.let_to_have(e)? } else { e };
        if let E::Let(_, _, _, _, true) = self.m.st_ref().get(e2) {
            return self.simp_have_telescope(ctx, e2);
        }
        Ok(SRes::same(self.dsimp(ctx, e2)?))
    }

    /// Lean's `simpHaveTelescope`: the values of the `have`s of `e` simplified (only `dsimp`ed for those the body's
    /// type mentions), then the body; unused `have`s dropped in the same pass when unused `let`s are zeta-reduced.
    /// The proof is in Lean's `(fun x => b) v` form, with type hints back to the `have` form.
    fn simp_have_telescope(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<SRes> {
        let saved = self.m.lctx();
        let r = (|| {
            let mut xs: Vec<Expr> = Vec::new();
            let mut decls: Vec<(Name, Expr, Expr, crate::level::Level)> = Vec::new();
            let mut cur = e;
            while let E::Let(n, t, v, b, true) = self.m.st_ref().get(cur) {
                let t = self.m.st().instantiate_rev(t, &xs);
                let v = self.m.st().instantiate_rev(v, &xs);
                let lvl = self.m.get_level(t)?;
                decls.push((n, t, v, lvl));
                xs.push(self.m.push_local(n, t, Some(v), BI::Default, true));
                cur = b;
            }
            let body = self.m.st().instantiate_rev(cur, &xs);
            let body_ty = self.m.infer(body)?;
            let u = self.m.get_level(body_ty)?;
            let indices: FxHashMap<u32, usize> = xs.iter().enumerate().map(|(i, &x)| (self.m.fvar_id(x), i)).collect();
            let deps = |me: &mut Self, e| me.fvars_of(e).into_iter().filter_map(|x| indices.get(&x).copied());
            let mut fixed = vec![false; xs.len()];
            for i in deps(self, body_ty) {
                fixed[i] = true;
            }
            let mut used = vec![!ctx.cfg.zeta_unused; xs.len()];
            if ctx.cfg.zeta_unused {
                for i in deps(self, body) {
                    used[i] = true;
                }
            }
            // `computeFixedUsed`: the type of the result depends on the values of its fixed binders too.
            // Propagate both sets through each binder's type and value, back through the telescope.
            for i in (0..xs.len()).rev() {
                let (is_fixed, track_used) = (fixed[i], ctx.cfg.zeta_unused && used[i]);
                if is_fixed || track_used {
                    let (_, t, v, _) = decls[i];
                    for j in deps(self, t).chain(deps(self, v)) {
                        fixed[j] |= is_fixed;
                        used[j] |= track_used;
                    }
                }
            }
            // Restore `saved` before descending so each `have` value is simplified in its own
            // outer context without itself or later telescope binders in scope (Lean's `simpHaveTelescopeAux`).
            self.m.set_lctx(saved);
            let r = self.simp_have_aux(ctx, &xs, &decls, &fixed, &used, body, body_ty, u, 0)?;
            if !r.modified {
                return Ok(SRes::same(e));
            }
            let eq_init = self.mk_const_app("Eq", &[u], &[r.ty, r.init, r.expr]);
            let zero = crate::level::LevelStore::ZERO;
            let inner = self.mk_const_app("id", &[zero], &[eq_init, r.proof]);
            let eq_res = self.mk_const_app("Eq", &[u], &[r.ty, e, r.result]);
            let proof = self.mk_const_app("id", &[zero], &[eq_res, inner]);
            Ok(SRes::new(r.result, Some(proof)))
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `simpHaveTelescopeAux` from `have` `i` on: terms over the locals of the earlier `have`s.
    #[allow(clippy::too_many_arguments)]
    fn simp_have_aux(
        &mut self,
        ctx: &mut SimpCtx,
        xs: &[Expr],
        decls: &[(Name, Expr, Expr, crate::level::Level)],
        fixed: &[bool],
        used: &[bool],
        body: Expr,
        body_ty: Expr,
        u: crate::level::Level,
        i: usize,
    ) -> R<HaveRes> {
        if i == xs.len() {
            let r = self.simp(ctx, body)?;
            if self.eqv(ctx, r.expr, body) {
                let proof = self.mk_const_app("Eq.refl", &[u], &[body_ty, body]);
                return Ok(HaveRes { expr: body, ty: body_ty, init: body, result: body, proof, modified: false });
            }
            let proof = match r.proof {
                Some(p) => p,
                None => self.mk_const_app("Eq.refl", &[u], &[body_ty, r.expr]),
            };
            return Ok(HaveRes { expr: r.expr, ty: body_ty, init: body, result: r.expr, proof, modified: true });
        }
        let x = xs[i];
        let (n, t, v, lt) = decls[i];
        let lam = |me: &mut Self, b: Expr| {
            let id = me.m.fvar_id(x);
            let b = me.m.st().abstract_fvars(b, &[id]);
            me.m.st().lam(n, BI::Default, t, b)
        };
        let have = |me: &mut Self, v: Expr, b: Expr| {
            let id = me.m.fvar_id(x);
            let b = me.m.st().abstract_fvars(b, &[id]);
            me.m.st().mk(E::Let(n, t, v, b, true))
        };
        let us = [lt, u];
        if !used[i] {
            let rb = self.simp_have_aux(ctx, xs, decls, fixed, used, body, body_ty, u, i + 1)?;
            let init_l = lam(self, rb.init);
            let init = self.m.st().app(init_l, v);
            let proof = if rb.modified {
                let pl = lam(self, rb.proof);
                self.mk_const_app("have_unused_dep'", &us, &[t, rb.ty, v, init_l, rb.expr, pl])
            } else {
                let refl = self.mk_const_app("Eq.refl", &[u], &[rb.ty, rb.expr]);
                self.mk_const_app("have_unused'", &us, &[t, rb.ty, v, rb.expr, rb.expr, refl])
            };
            return Ok(HaveRes { expr: rb.expr, ty: rb.ty, init, result: rb.result, proof, modified: true });
        }
        if fixed[i] {
            let v2 = self.dsimp(ctx, v)?;
            let prev_lctx = self.m.push_existing_local(self.m.fvar_id(x));
            let rb = self.with_new_lemmas(ctx, &[x], |me, ctx| me.simp_have_aux(ctx, xs, decls, fixed, used, body, body_ty, u, i + 1));
            self.m.set_lctx(prev_lctx);
            let rb = rb?;
            let (el, tl, il) = (lam(self, rb.expr), lam(self, rb.ty), lam(self, rb.init));
            let expr = self.m.st().app(el, v2);
            let ty = self.m.st().app(tl, v2);
            let init = self.m.st().app(il, v);
            let result = have(self, v2, rb.result);
            if rb.modified {
                let pl = lam(self, rb.proof);
                let proof = self.mk_const_app("have_body_congr_dep'", &us, &[t, tl, v2, il, el, pl]);
                return Ok(HaveRes { expr, ty, init, result, proof, modified: true });
            }
            let proof = self.mk_const_app("Eq.refl", &[u], &[ty, expr]);
            return Ok(HaveRes { expr, ty, init, result, proof, modified: v2 != v });
        }
        let rv = self.simp(ctx, v)?;
        let val_modified = rv.expr != v;
        let v2 = rv.expr;
        let vproof = match rv.proof {
            Some(p) => p,
            None => self.mk_const_app("Eq.refl", &[lt], &[t, v2]),
        };
        let prev_lctx = self.m.push_existing_local(self.m.fvar_id(x));
        let rb = self.with_new_lemmas(ctx, &[x], |me, ctx| me.simp_have_aux(ctx, xs, decls, fixed, used, body, body_ty, u, i + 1));
        self.m.set_lctx(prev_lctx);
        let rb = rb?;
        let (el, il) = (lam(self, rb.expr), lam(self, rb.init));
        let expr = self.m.st().app(el, v2);
        let ty = rb.ty;
        let init = self.m.st().app(il, v);
        let result = have(self, v2, rb.result);
        let (proof, modified) = match (val_modified, rb.modified) {
            (false, false) => (self.mk_const_app("Eq.refl", &[u], &[ty, expr]), false),
            (true, false) => (self.mk_const_app("have_val_congr'", &us, &[t, ty, v, v2, il, vproof]), true),
            (false, true) => {
                let pl = lam(self, rb.proof);
                (self.mk_const_app("have_body_congr'", &us, &[t, ty, v, il, el, pl]), true)
            }
            (true, true) => {
                let pl = lam(self, rb.proof);
                (self.mk_const_app("have_congr'", &us, &[t, ty, v, v2, il, el, vproof, pl]), true)
            }
        };
        Ok(HaveRes { expr, ty, init, result, proof, modified })
    }

    /// Lean's `withNewLemmas`: under `contextual`, `f` with the proofs among `xs` added as local
    /// theorems and a fresh cache (`withFreshCache`, the dsimp cache kept), both restored after; otherwise a fresh
    /// cache when the discharger is not well behaved (`Methods.wellBehavedDischarge`: it may use the new variables).
    fn with_new_lemmas<T>(&mut self, ctx: &mut SimpCtx, xs: &[Expr], f: impl FnOnce(&mut Self, &mut SimpCtx) -> R<T>) -> R<T> {
        if !ctx.cfg.contextual {
            if ctx.well_behaved_discharge() {
                return f(self, ctx);
            }
            let cache = std::mem::take(&mut ctx.cache);
            let out = f(self, ctx);
            ctx.cache = cache;
            return out;
        }
        let start = ctx.local.len();
        let saved_scope = std::mem::replace(&mut ctx.local_scope_start, start);
        let cache = std::mem::take(&mut ctx.cache);
        let mut r = Ok(());
        for &x in xs {
            if self.m.is_proof(x)? {
                let origin = super::simp_stats::Origin::Fvar(self.m.fvar_id(x));
                r = self.add_hyp_thm_as(ctx, x, false, false, origin, DEFAULT_PRIO);
                if r.is_err() {
                    break;
                }
            }
        }
        let out = r.and_then(|()| f(self, ctx));
        for i in (start..ctx.local.len()).rev() {
            let keys = ctx.local[i].keys.clone();
            ctx.local_post.pop(&keys, i as u32);
        }
        ctx.local.truncate(start);
        ctx.local_scope_start = saved_scope;
        ctx.overlay_version += 1;
        ctx.cache = cache;
        out
    }

    /// The left-hand side of the equation `h` proves: what `mkAppM` assigns to a congruence lemma's `p₁` from `h`.
    fn proof_lhs(&mut self, h: Expr) -> R<Expr> {
        let ht = self.m.infer(h)?;
        let ht = self.m.instantiate_mvars(ht);
        let Some((_, lhs, _, _)) = self.eq_parts(ht)? else { return err("congruence: equality proof expected") };
        Ok(lhs)
    }
    /// `Simp.mkImpCongr`: `p' → q'` from results for `p` and `q`, by `implies_congr` stated at the proofs' sides.
    fn mk_imp_congr(&mut self, x: Name, bi: BI, rp: SRes, rq: SRes) -> R<SRes> {
        let e_new = self.m.st().pi(x, bi, rp.expr, rq.expr);
        if rp.proof.is_none() && rq.proof.is_none() {
            return Ok(SRes::same(e_new));
        }
        let (p2, q2) = (rp.expr, rq.expr);
        let hp = self.get_proof(rp)?;
        let hq = self.get_proof(rq)?;
        let p1 = self.proof_lhs(hp)?;
        let q1 = self.proof_lhs(hq)?;
        let u = self.m.get_level(p1)?;
        let v = self.m.get_level(q1)?;
        let proof = self.mk_const_app("implies_congr", &[u, v], &[p1, p2, q1, q2, hp, hq]);
        Ok(SRes::new(e_new, Some(proof)))
    }
    /// Lean's `simpArrow` under `contextual`: `q` simplified with `h : p'` as a local theorem, by
    /// `implies_congr_ctx`, or `implies_dep_congr_ctx` when the result mentions `h`, both stated at the proofs' sides.
    fn simp_arrow_ctx(&mut self, ctx: &mut SimpCtx, x: Name, bi: BI, q: Expr, rp: SRes) -> R<SRes> {
        let saved = self.m.lctx();
        let r = (|| {
            let h = self.m.push_local(x, rp.expr, None, BI::Default, false);
            let rq = self.with_new_lemmas(ctx, &[h], |me, ctx| me.simp(ctx, q))?;
            let Some(hq) = rq.proof else { return self.mk_imp_congr(x, bi, rp, rq) };
            let q1 = self.proof_lhs(hq)?;
            let p2 = rp.expr;
            let hp = self.get_proof(rp)?;
            let p1 = self.proof_lhs(hp)?;
            let hq = self.m.mk_lambda(&[h], hq)?;
            let hid = self.m.fvar_id(h);
            if self.depends_on(rq.expr, hid) {
                let e_new = self.m.mk_forall(&[h], rq.expr)?;
                let q2 = self.m.mk_lambda(&[h], rq.expr)?;
                let proof = self.mk_const_app("implies_dep_congr_ctx", &[], &[p1, p2, q1, hp, q2, hq]);
                Ok(SRes::new(e_new, Some(proof)))
            } else {
                let e_new = self.m.st().pi(x, bi, p2, rq.expr);
                let proof = self.mk_const_app("implies_congr_ctx", &[], &[p1, p2, q1, rq.expr, hp, hq]);
                Ok(SRes::new(e_new, Some(proof)))
            }
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `funext (fun x => h)` for `h : f x = g x` (`mkFunExt`, which is `mkAppM`: `β`, `f` and `g` are assigned by
    /// unifying with `funext`'s `∀ x, f x = g x`, as functions of its binder `x`).
    fn mk_funext(&mut self, lam: Expr) -> R<Expr> {
        let E::Lam(x, bi, d, hb) = self.m.st_ref().get(lam) else { return err("funext: lambda expected") };
        let saved = self.m.lctx();
        let xv = self.m.push_local(x, d, None, bi, false);
        let h = self.m.st().instantiate1(hb, xv);
        let Some((bt, fx, gx, _)) = self.proof_eq_parts(h)? else { return err("funext: equality expected") };
        let lemma_x = self.m.n("x");
        let motive = |me: &mut Self, e: Expr| -> R<Expr> {
            let l = me.m.mk_lambda(&[xv], e)?;
            let E::Lam(_, _, t, b) = me.m.st_ref().get(l) else { unreachable!("a lambda") };
            Ok(me.m.st().lam(lemma_x, BI::Default, t, b))
        };
        let f = motive(self, fx)?;
        let g = motive(self, gx)?;
        let beta = motive(self, bt)?;
        self.m.set_lctx(saved);
        let u = self.m.get_level(d)?;
        let saved = self.m.lctx();
        let xv = self.m.push_local(x, d, None, bi, false);
        let bb = match self.m.st_ref().get(beta) {
            E::Lam(_, _, _, b) => b,
            _ => beta,
        };
        let btx = self.m.st().instantiate1(bb, xv);
        let v = self.m.get_level(btx)?;
        self.m.set_lctx(saved);
        Ok(self.mk_const_app("funext", &[u, v], &[d, beta, f, g, lam]))
    }

    fn simp_forall(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<SRes> {
        let E::Pi(x, bi, d, b) = self.m.st_ref().get(e) else { unreachable!() };
        if self.m.st_ref().ex.lbr(b) == 0 {
            // `p → q`.
            let rp = self.simp(ctx, d)?;
            if ctx.cfg.contextual && self.m.is_prop(d)? && self.m.is_prop(b)? {
                return self.simp_arrow_ctx(ctx, x, bi, b, rp);
            }
            let rq = self.simp(ctx, b)?;
            return self.mk_imp_congr(x, bi, rp, rq);
        }
        if !self.m.is_prop(e)? {
            return Ok(SRes::same(self.dsimp(ctx, e)?));
        }
        // A proposition's domain that simplifies: `forall_prop_domain_congr`, the body taking the new binder through
        // `h₁.substr`.
        if self.m.is_prop(d)? {
            let rd = self.simp(ctx, d)?;
            if let Some(h1) = rd.proof {
                let (p1, p2) = (d, rd.expr);
                let q1 = self.m.st().lam(x, bi, p1, b);
                let saved = self.m.lctx();
                let r = (|| {
                    let a = self.m.push_local(x, p2, None, bi, false);
                    let prop = self.m.st().prop();
                    let one = self.m.st().lv.one();
                    let v = self.m.st().bvar(0);
                    let xn = self.m.n("x");
                    let motive = self.m.st().lam(xn, BI::Default, prop, v);
                    let substr = self.mk_const_app("Eq.substr", &[one], &[prop, motive, p2, p1, h1, a]);
                    let q = self.m.st().instantiate1(b, substr);
                    let rb = self.with_new_lemmas(ctx, &[a], |me, ctx| me.simp(ctx, q))?;
                    let rb_expr = rb.expr;
                    let hb = self.get_proof(rb)?;
                    let h2 = self.m.mk_lambda(&[a], hb)?;
                    let q2 = self.m.mk_lambda(&[a], rb_expr)?;
                    let result = self.m.mk_forall(&[a], rb_expr)?;
                    let proof = self.mk_const_app("forall_prop_domain_congr", &[], &[p1, p2, q1, q2, h1, h2]);
                    Ok(SRes::new(result, Some(proof)))
                })();
                self.m.set_lctx(saved);
                return r;
            }
        }
        let d2 = self.dsimp(ctx, d)?;
        let saved = self.m.lctx();
        let r = (|| {
            let xv = self.m.push_local(x, d2, None, bi, false);
            let body = self.m.st().instantiate1(b, xv);
            let rb = self.with_new_lemmas(ctx, &[xv], |me, ctx| me.simp(ctx, body))?;
            if d2 == d && rb.expr == body && rb.proof.is_none() {
                return Ok(SRes::same(e));
            }
            let e_new = self.m.mk_forall(&[xv], rb.expr)?;
            match rb.proof {
                None => Ok(SRes::same(e_new)),
                Some(h) => {
                    // `mkForallCongr` is `mkAppM`: `p` and `q` are assigned by unifying with `forall_congr`'s
                    // `∀ a, p a = q a`, as functions of its binder `a`.
                    let a = self.m.n("a");
                    let motive = |me: &mut Self, e: Expr| -> R<Expr> {
                        let l = me.m.mk_lambda(&[xv], e)?;
                        let E::Lam(_, _, t, b) = me.m.st_ref().get(l) else { unreachable!("a lambda") };
                        Ok(me.m.st().lam(a, BI::Default, t, b))
                    };
                    let ht = self.m.infer(h)?;
                    let ht = self.m.instantiate_mvars(ht);
                    let Some((_, lhs, rhs)) = self.match_eq(ht)? else { return err("forall congruence: equality proof expected") };
                    let p = motive(self, lhs)?;
                    let q = motive(self, rhs)?;
                    let hl = self.m.mk_lambda(&[xv], h)?;
                    let u = self.m.get_level(d)?;
                    Ok(SRes::new(e_new, Some(self.mk_const_app("forall_congr", &[u], &[d, p, q, hl]))))
                }
            }
        })();
        self.m.set_lctx(saved);
        r
    }

    // Rewriting.

    /// `rewrite?` with the pre or post theorems of every set, then the local ones: the first that
    /// applies, by priority.
    pub(super) fn rewrite(&mut self, ctx: &mut SimpCtx, e: Expr, post: bool, rfl_only: bool) -> R<Option<SRes>> {
        // Lean's `simpTheorems` array, tried in order: the first set and the arguments share one tree (under `only`
        // the arguments alone), the other sets follow.
        let sets: Vec<Option<Name>> = if ctx.only_base {
            std::iter::once(None).chain(ctx.sets.iter().copied().map(Some)).collect()
        } else if ctx.sets.is_empty() {
            vec![None]
        } else {
            ctx.sets.iter().copied().map(Some).collect()
        };
        let active = self.scope.active.shared().clone();
        let scope_hash = {
            use std::hash::{Hash, Hasher};
            let mut h = rustc_hash::FxHasher::default();
            active.as_slice().hash(&mut h);
            h.finish()
        };
        for gi in 0..sets.len() {
            let set = sets[gi];
            let simp_sets = self.m.info().simp_sets.clone();
            let flat = set.and_then(|set| simp_sets.get(&set));
            let added_set = set.and_then(|set| self.m.info().simp_data.get(&set).cloned());
            let added_nonempty = added_set.as_deref().filter(|s| !(if post { &s.post } else { &s.pre }).is_empty());
            let local = (gi == 0).then(|| if post { &ctx.local_post } else { &ctx.local_pre }).filter(|t| !t.is_empty());
            if flat.is_none() && added_nonempty.is_none() && local.is_none() {
                continue;
            }
            let tree = SimpMatchTree {
                mapped: flat,
                added: added_nonempty,
                local,
                post,
                active: &active,
                scope_hash,
            };
            let found = self.simp_matches(ctx, &tree, e)?;
            if self.trace_simp {
                let count = found.iter().filter(|((m, _), _)| matches!(m, SimpMatch::Local(_))).count();
                if count != 0 {
                    eprintln!("  local candidates {} for {}", count, self.show(e));
                }
            }
            let engine = self.m.engine();
            let view = set.and_then(|set| engine.simp_set(set));
            let current = engine.modules.as_ref().and_then(|m| m.current);
            // Imported entries are registered in the caller's header order, independent of the snapshot's order.
            let rank = |t: crate::info::SetThm| {
                if let Some(ns) = t.scope {
                    return self.scope.active.contains(&ns).then_some(u32::MAX - 1);
                }
                if Some(t.module) == current {
                    return Some(u32::MAX - 1);
                }
                Some(engine.import_rank.get(t.module as usize).map_or(0, |&r| r.saturating_add(1)))
            };
            let mut cands: Vec<RewriteCandidate> = Vec::new();
            for ((matched, leaf), extra) in found {
                match matched {
                    SimpMatch::Set(i) => {
                        let s = view.expect("the set");
                        if let Some((index, theorem, rank)) = s.matched(i, rank) {
                            cands.push(RewriteCandidate {
                                set, index, extra, priority: theorem.prio, leaf, rank,
                            });
                        }
                    }
                    SimpMatch::Local(i) => {
                        let l = &ctx.local[i as usize];
                        // `insertVal` replaces a theorem with the same proof at the same leaf.
                        let same = match (view, l.proof) {
                            (Some(s), LocalProof::Const(p)) => cands.iter().position(|c| {
                                c.set.is_some() && c.extra == extra && c.leaf == leaf && s.thm(c.index).proof == p
                            }),
                            _ => None,
                        };
                        match same {
                            Some(k) => {
                                cands[k].set = None;
                                cands[k].index = i;
                                cands[k].priority = l.prio;
                            }
                            None => cands.push(RewriteCandidate {
                                set: None, index: i, extra, priority: l.prio, leaf, rank: u32::MAX,
                            }),
                        }
                    }
                }
            }
            // Lean sorts stably by priority after the lookup. Import order changes the order within each leaf.
            cands.sort_by_key(|c| (std::cmp::Reverse(c.priority), c.extra, c.leaf, c.rank));
            for RewriteCandidate { set, index: i, extra: args, .. } in cands {
                crate::units::unit(crate::units::Path::Traverse);
                let arity = if ctx.cfg.index { RewriteArity::Extra(args) } else { RewriteArity::Root(args) };
                if let Some(set) = set {
                    let (origin, inv, proof, perm, rfl, erased) = {
                        let s = self.m.simp_set(set).expect("the set");
                        let t = s.thm(i);
                        (t.origin, t.inv, t.proof, t.perm, t.rfl, self.with_simp_scope(|scope| s.erased(t.origin, t.inv, scope)))
                    };
                    let backward_only = rfl_only && !rfl;
                    let rfl = self.rfl_or_backward(rfl, false, LocalProof::Const(proof));
                    // The call's erasures are the first theorem set's, which holds the base simp set.
                    let erased = erased || (ctx.base == Some(set) && ctx.erased.contains(&super::simp_stats::OriginId::Decl(origin, inv)));
                    if erased || (rfl_only && !rfl) {
                        continue;
                    }
                    if self.m.find(proof).is_none() {
                        continue;
                    }
                    let key = (proof, args, e);
                    let mvar_free = ctx.cfg.index && ctx.cfg.default_defeq_reductions() && ctx.unfold_fvars.is_empty() && !self.m.st_ref().ex.has_any_mvar(e);
                    self.sync_simp_reducibility();
                    if mvar_free && self.simp_unify_failed.contains(&key) && !self.simp_theorem_traces(ctx)?.unify {
                        continue;
                    }
                    self.simp_last_unify_failed = false;
                    let o = super::simp_stats::Origin::Decl { name: origin, post, inv };
                    self.record_tried_simp_theorem(ctx, &o);
                    let label = ThmLabel { origin: o.clone(), prio: self.m.simp_set(set).expect("the set").thm(i).prio };
                    if let Some(r) = self.try_theorem_with_arity(ctx, e, LocalProof::Const(proof), perm, rfl, arity, &label)? {
                        if backward_only { self.trace_backward_defeq(&o, e)?; }
                        self.record_unindexed_match(ctx, e, post, Some(set), i, &o, LocalProof::Const(proof))?;
                        return Ok(Some(r));
                    }
                    if mvar_free && self.simp_last_unify_failed {
                        self.simp_unify_failed.insert(key);
                    }
                } else {
                    let (proof, perm, rfl, backward_rfl, origin, prio) = {
                        let t = &ctx.local[i as usize];
                        (t.proof, t.perm, t.rfl, t.backward_rfl, t.origin.clone(), t.prio)
                    };
                    let backward_only = rfl_only && !rfl;
                    let rfl = self.rfl_or_backward(rfl, backward_rfl, proof);
                    if rfl_only && !rfl || self.origin_erased(ctx, &origin) {
                        continue;
                    }
                    self.record_tried_simp_theorem(ctx, &origin);
                    let label = ThmLabel { origin: origin.clone(), prio };
                    if let Some(r) = self.try_theorem_with_arity(ctx, e, proof, perm, rfl, arity, &label)? {
                        if backward_only { self.trace_backward_defeq(&origin, e)?; }
                        self.record_unindexed_match(ctx, e, post, None, i, &origin, proof)?;
                        return Ok(Some(r));
                    }
                }
            }
        }
        Ok(None)
    }

    fn trace_backward_defeq(&mut self, origin: &super::simp_stats::Origin, e: Expr) -> R<()> {
        use super::lean_meta::traces::Part;
        use super::simp_stats::Origin;
        const CLASS: &str = "Meta.Tactic.simp.backwardDefEq";
        if !self.trace_enabled(CLASS)? {
            return Ok(());
        }
        let (phase, inverse, theorem) = match *origin {
            Origin::Decl { name, post, inv } =>
                (if post { "" } else { "↓ " }, if inv { "← " } else { "" }, Part::ConstName(name)),
            Origin::Fvar(var) => ("", "", Part::Expr(self.m.st().fvar(var))),
            Origin::Stx { ref stx, .. } => ("", "", Part::Syntax(stx)),
            Origin::Other(name) => ("", "", Part::Name(name)),
        };
        self.capture_trace(CLASS, &[Part::Text("used `[backward_defeq]` theorem "), Part::Text(phase),
            Part::Text(inverse), theorem, Part::Text(" to rewrite"), Part::Indent(e)])
    }

    fn simp_matches<T: crate::meta::discr::MatchTree>(&mut self, ctx: &SimpCtx, trie: &T, e: Expr) -> R<Vec<(T::Value, u32)>> {
        self.with_simp_reductions(ctx.cfg, true, |me| {
            if ctx.cfg.index {
                me.m.dt_get_match_with_extra(trie, e)
            } else {
                me.m.dt_get_match_liberal(trie, e)
            }
        })
    }

    fn record_unindexed_match(&mut self, ctx: &mut SimpCtx, e: Expr, post: bool, set: Option<Name>, id: u32,
        origin: &super::simp_stats::Origin, proof: LocalProof) -> R<()> {
        if ctx.cfg.index || !self.m.opts().diagnostics {
            return Ok(());
        }
        let keys = match set {
            Some(set) => self.m.simp_set(set).expect("the matched set").keys(id),
            None => ctx.local[id as usize].keys.clone(),
        };
        if ctx.stats.diag.bad_keys.iter().any(|(o, k, _)| o.id() == origin.id() && *k == keys) {
            return Ok(());
        }
        let active = self.scope.active.shared().clone();
        let scope_hash = {
            use std::hash::{Hash, Hasher};
            let mut h = rustc_hash::FxHasher::default();
            active.as_slice().hash(&mut h);
            h.finish()
        };
        let found = self.with_simp_reductions(ctx.cfg, true, |me| {
            if let Some(set) = set {
                let simp_sets = me.m.info().simp_sets.clone();
                let flat = simp_sets.get(&set);
                let added = me.m.info().simp_data.get(&set).cloned();
                let tree = SimpMatchTree {
                    mapped: flat,
                    added: added.as_deref(),
                    local: None,
                    post,
                    active: &active,
                    scope_hash,
                };
                Ok(me.m.dt_get_match_with_extra(&tree, e)?.iter().any(|&((m, _), _)| matches!(m, SimpMatch::Set(i) if i == id)))
            } else {
                let trie = if post { &ctx.local_post } else { &ctx.local_pre };
                Ok(me.m.dt_get_match_with_extra(trie, e)?.iter().any(|&(i, _)| i == id))
            }
        })?;
        if !found {
            let value = match proof {
                LocalProof::Const(c) => self.m.st().cnst(c, &[]),
                LocalProof::Term(value, _) => value,
                other => self.local_proof(other)?,
            };
            ctx.stats.diag.bad_keys.push((origin.clone(), keys, value));
        }
        Ok(())
    }

    /// Lean's `SimpTheorems.isErased`: an erased declaration (an equation theorem with its definition), hypothesis
    /// or other origin.
    fn origin_erased(&self, ctx: &SimpCtx, o: &super::simp_stats::Origin) -> bool {
        ctx.erased.contains(&o.id())
    }

    /// `thm.rfl || (backward.defeqAttrib.useBackward && thm.backwardRfl)`, which decides both whether `dsimp` may
    /// use a theorem and whether its proof is left implicit (`useImplicitDefEqProof`); a theorem with a constant
    /// proof is `backwardRfl` when that constant has the `backward_defeq` tag (`isBackwardRflProof`).
    fn rfl_or_backward(&self, rfl: bool, backward_rfl: bool, proof: LocalProof) -> bool {
        rfl || (self.m.opts().defeq_use_backward
            && (backward_rfl || matches!(proof, LocalProof::Const(n) if self.m.info().backward_defeq.contains(&n))))
    }

    /// Lean's `tryTheoremWithExtraArgs?`: unify the theorem's left side with `e` (less `extra`
    /// trailing arguments) at reducible transparency, synthesize and discharge its hypotheses.
    fn try_theorem(&mut self, ctx: &mut SimpCtx, e: Expr, proof: LocalProof, perm: bool, rfl: bool, extra: u32, label: &ThmLabel) -> R<Option<SRes>> {
        self.try_theorem_with_arity(ctx, e, proof, perm, rfl, RewriteArity::Extra(extra), label)
    }

    fn try_theorem_with_arity(&mut self, ctx: &mut SimpCtx, e: Expr, proof: LocalProof, perm: bool, rfl: bool, arity: RewriteArity, label: &ThmLabel) -> R<Option<SRes>> {
        let result = self.with_new_mctx_depth(|me| {
            let val = me.local_proof(proof)?;
            me.try_theorem_core(ctx, e, val, perm, rfl, arity, label)
        })?;
        let Some((mut r, extra_args)) = result else { return Ok(None) };
        for a in extra_args {
            r = self.congr_fun_res(r, a)?;
        }
        Ok(Some(r))
    }

    /// `withSimpMetaConfig` at the simplifier's matching points. Synthesis and dischargers
    /// outside the comparison use their enclosing configuration.
    fn simp_def_eq(&mut self, cfg: &SimpCfg, lhs: Expr, rhs: Expr) -> R<bool> {
        self.with_simp_reductions(*cfg, false, |me| me.m.is_def_eq(lhs, rhs))
    }

    /// The simp reader's Meta configuration, with projections disabled for indexing.
    fn with_simp_reductions<U>(&mut self, cfg: SimpCfg, index: bool, f: impl FnOnce(&mut Self) -> R<U>) -> R<U> {
        let old = *self.m.cfg_mut();
        let c = self.m.cfg_mut();
        c.no_beta = !cfg.beta;
        c.no_iota = !cfg.iota;
        c.no_zeta = !cfg.zeta;
        c.no_zeta_have = !cfg.zeta_have;
        c.no_zeta_unused = !cfg.zeta_unused;
        c.proj_none = index || !cfg.proj;
        c.proj_i = false;
        c.proj_yes = false;
        c.eta_not_classes = cfg.eta_struct == 1;
        let eta = self.m.enter_eta_struct(cfg.eta_struct != 2);
        let transparency = self.m.transparency();
        self.m.set_transparency(T::Reducible);
        let result = f(self);
        self.m.set_transparency(transparency);
        self.m.exit_eta_struct(eta);
        *self.m.cfg_mut() = old;
        result
    }

    fn try_theorem_core(&mut self, ctx: &mut SimpCtx, e: Expr, val: Expr, perm: bool, rfl: bool, arity: RewriteArity, label: &ThmLabel) -> R<Option<(SRes, Vec<Expr>)>> {
        let traces = self.simp_theorem_traces(ctx)?;
        // A constant at fresh universe levels over an inductive conclusion: its type's levels and binders are
        // substituted together.
        let raw = match self.m.st_ref().get(val) {
            E::Const(c, us) => self.m.find(c).filter(|ci| !ci.lparams.is_empty()).map(|ci| (ci.ty, ci.lparams.clone(), us)),
            _ => None,
        };
        let raw = raw.and_then(|(t, ps, us)| self.binders_over_inductive(t).map(|n| (t, ps, us, n)));
        let (ms, bis, ty) = match raw {
            Some((t, ps, us, n)) => {
                let us: Vec<Level> = self.m.st_ref().lv.list_get(us).to_vec();
                self.meta_telescope_lparams(t, n, &ps, &us)
            }
            None => {
                let ty = self.m.infer(val)?;
                let ty = self.m.instantiate_mvars(ty);
                let n = self.expected_num_args(ty)?.0;
                self.meta_telescope(ty, n)?
            }
        };
        let ty = self.m.instantiate_mvars(ty);
        let ty = self.m.whnf(ty)?;
        let Some((_, lhs, rhs0, _)) = self.eq_parts(ty)? else { return Ok(None) };
        let mut attempt = |me: &mut Self, extra: usize| -> R<Option<(SRes, Vec<Expr>)>> {
            if let RewriteArity::TryExtra(name) = arity {
                me.record_tried_simp_theorem(ctx, &super::simp_stats::Origin::decl(name));
            }
            let (e, extra_args) = if extra == 0 {
                (e, Vec::new())
            } else {
                let (f, args) = me.m.st_ref().app_args(e);
                let Some(split) = args.len().checked_sub(extra) else { return Ok(None) };
                (me.m.st().apps(f, &args[..split]), args[split..].to_vec())
            };
            let ok = me.simp_def_eq(&ctx.cfg, lhs, e)?;
            if me.trace_simp {
                eprintln!("  try {} =?= {} : {}", me.show(lhs), me.show(e), ok);
            }
            if !ok {
                me.simp_last_unify_failed = true;
                // Not reported when `lhs` is a metavariable.
                if traces.unify && !matches!(me.m.st_ref().get(lhs), E::MVar(_)) {
                    me.trace_simp_theorem(label, perm, UNIFY_TRACE, vec![TracePart::Text(", failed to unify"), TracePart::Indent(lhs),
                        TracePart::Text("\nwith"), TracePart::Indent(e)])?;
                }
                return Ok(None);
            }
            let args_ok = me.synthesize_args(ctx, &ms, &bis, label)?;
            // Discharging may have run simp again, which sets the flag for its own theorems.
            me.simp_last_unify_failed = false;
            if !args_ok {
                return Ok(None);
            }
            // `useImplicitDefEqProof`.
            let proof = if rfl && ctx.cfg.implicit_def_eq_proofs {
                None
            } else {
                let p = me.m.st().apps(val, &ms);
                let p = me.m.instantiate_mvars(p);
                if me.m.has_assignable_mvar(p) {
                    if traces.rewrite {
                        me.trace_simp_theorem(label, perm, REWRITE_TRACE, vec![TracePart::Text(", has unassigned metavariables after unification")])?;
                    }
                    return Ok(None);
                }
                Some(p)
            };
            let rhs = me.m.instantiate_mvars(rhs0);
            let e_i = me.m.instantiate_mvars(e);
            // Lean's `==` (`Expr.eqv`): declarations for the same Lean free variable are equal, as the assignment is
            // read in the metavariable's context and `e` in the one that made it.
            if me.m.st_ref().expr_eqv(e_i, rhs) {
                return Ok(None);
            }
            if perm && !me.ac_lt(rhs, e)? {
                if traces.rewrite {
                    me.trace_simp_theorem(label, perm, REWRITE_TRACE, vec![TracePart::Text(", perm rejected "), TracePart::Expr(e),
                        TracePart::Text(" ==> "), TracePart::Expr(rhs)])?;
                }
                return Ok(None);
            }
            if traces.rewrite {
                me.trace_simp_theorem(label, perm, REWRITE_TRACE, vec![TracePart::Text(":"), TracePart::Indent(e), TracePart::Text("\n==>"),
                    TracePart::Indent(rhs)])?;
            }
            // `Simp.tryTheoremCore`: a theorem's `binderNameHint`s resolved in its instance.
            let hint = me.m.n("binderNameHint");
            let rhs = if me.mentions_any(ty, &[hint]) { me.resolve_binder_name_hint(rhs) } else { rhs };
            // `tryTheoremCore.go`'s `recordSimpTheorem`: the theorem counts as used once it matched, before the caller
            // rejects a result with unassigned metavariables (a rule matched by proof irrelevance, say).
            me.record_simp_theorem(ctx, label.origin.clone());
            if me.m.has_assignable_mvar(rhs) {
                if traces.rewrite {
                    me.trace_simp_theorem(label, perm, REWRITE_TRACE, vec![TracePart::Text(", resulting expression has unassigned metavariables")])?;
                }
                return Ok(None);
            }
            Ok(Some((SRes::new(rhs, proof), extra_args)))
        };
        let extra = match arity {
            RewriteArity::Extra(argc) => argc as usize,
            RewriteArity::Root(argc) => (argc as usize).saturating_sub(self.m.st_ref().app_args(lhs).1.len()),
            RewriteArity::TryExtra(_) => {
                let result = attempt(self, 0)?;
                if result.is_some() { return Ok(result); }
                let st = self.m.st_ref();
                let extra = st.app_args(e).1.len().saturating_sub(st.app_args(lhs).1.len());
                if extra == 0 { return Ok(None); }
                extra
            }
        };
        attempt(self, extra)
    }

    fn smallest_ill_typed(&mut self, p: Expr) -> Expr {
        let (f, args) = self.m.st_ref().app_args(p);
        for &a in &args {
            if self.m.st_ref().ex.lbr(a) == 0 && !self.m.is_type_correct(a) {
                return self.smallest_ill_typed(a);
            }
        }
        let _ = f;
        p
    }

    pub(super) fn local_proof(&mut self, p: LocalProof) -> R<Expr> {
        Ok(match p {
            LocalProof::Term(e, ps) => {
                let ps: Vec<Name> = self.m.st_ref().lv.list_get(ps).iter().map(|&p| match self.m.st_ref().lv.get(p) {
                    crate::level::LNode::Param(n) => n,
                    _ => unreachable!("a local theorem's universe parameters are parameters"),
                }).collect();
                if ps.is_empty() {
                    e
                } else {
                    let us: Vec<Level> = ps.iter().map(|_| self.m.new_lmvar()).collect();
                    self.m.st().instantiate_lparams(e, &ps, &us)
                }
            }
            LocalProof::Const(c) => self.const_fresh_levels(c),
            LocalProof::ConstPre(c, i, inv) => {
                let e = self.const_fresh_levels(c);
                let ps = self.preprocess(e, inv, true)?;
                ps[i as usize].0
            }
            LocalProof::Eqn1(c) => self.simple_eq_thm(c)?,
        })
    }

    /// Lean's `mkSimpleEqThm`: `f.eq_1 : ∀ xs, f xs = body`, proved by `rfl`, at fresh universe
    /// levels, as the type hint `@id (∀ xs, f xs = body) (fun xs => Eq.refl (f xs))`.
    fn simple_eq_thm(&mut self, c: Name) -> R<Expr> {
        let f = self.const_fresh_levels(c);
        let E::Const(_, us) = self.m.st_ref().get(f) else { unreachable!() };
        let Some(v) = self.m.instantiate_value(c, us) else { return err("simp: a definition without a value") };
        let saved = self.m.lctx();
        let r = (|| {
            let mut xs = Vec::new();
            let mut b = v;
            while let E::Lam(x, bi, d, body) = self.m.st_ref().get(b) {
                let d = self.m.st().instantiate_rev(d, &xs);
                xs.push(self.m.push_local(x, d, None, bi, false));
                b = body;
            }
            let body = self.m.st().instantiate_rev(b, &xs);
            let lhs = self.m.st().apps(f, &xs);
            let eq = self.mk_eq(lhs, body)?;
            let refl = self.mk_eq_refl(lhs)?;
            let ty = self.m.mk_forall(&xs, eq)?;
            let pf = self.m.mk_lambda(&xs, refl)?;
            Ok(self.mk_const_app("id", &[crate::level::LevelStore::ZERO], &[ty, pf]))
        })();
        self.m.set_lctx(saved);
        r
    }

    fn const_fresh_levels(&mut self, c: Name) -> Expr {
        let n = self.m.find(c).map_or(0, |ci| ci.lparams.len());
        let us: Vec<Level> = (0..n).map(|_| self.m.new_lmvar()).collect();
        self.m.st().cnst(c, &us)
    }

    /// Lean's `preprocess` of a simp lemma: the proofs of equations a proof `h` stands for, under
    /// its binders: an equation itself (reversed when `inv`), `p ↔ q` as `p = q`, `a ≠ b` and `¬p`
    /// as equations with `False`, a conjunction as its two parts, any other proposition `p` as
    /// `p = True`. Each proof is paired with the normalized statement used for the auxiliary lemma. `←` is an error
    /// on anything but an equation or `↔` (a conjunction's parts are each checked); a global theorem's (`global`, a
    /// constant's) equations are checked by `checkBadRewrite`.
    pub(super) fn preprocess(&mut self, h: Expr, inv: bool, global: bool) -> R<Vec<(Expr, Expr)>> {
        let saved = self.m.lctx();
        // At reducible transparency throughout (`withReducible` / `withSimpGlobalConfig`): `¬p` stays a negation,
        // under binders too.
        let t = self.m.transparency();
        self.m.set_transparency(T::Reducible);
        let r = (|| {
            // `preprocessProof` leaves `inferType h` uninstantiated so `¬ ?m` becomes `eq_false` rather than
            // `Bool.of_not_eq_true`; `whnf_r` in `preprocess_go` instantiates an outer metavariable, and `thm_keys`
            // instantiates the resulting equation before indexing.
            let t = self.m.infer(h)?;
            if !self.m.is_prop(t)? {
                return self.throw_msg(crate::md![
                    "Invalid simp theorem: Expected a proposition, but found",
                    crate::meta::msg_data::MsgData::Indent(t),
                ]);
            }
            let mut out = Vec::new();
            self.preprocess_go(h, t, inv, global, &mut out)?;
            Ok(out)
        })();
        self.m.set_transparency(t);
        self.m.set_lctx(saved);
        r
    }

    /// `preprocess.go`: the proofs and statements of `e : t`, under its binders.
    fn preprocess_go(&mut self, e: Expr, t: Expr, inv: bool, global: bool, out: &mut Vec<(Expr, Expr)>) -> R<()> {
        use crate::meta::msg_data::MsgData;
        // `t` as stated: `mkEqTrue e`'s proposition is `e`'s type, which the rewrite reads back as its left side.
        let stated = t;
        let t = self.m.whnf_r(t)?;
        if matches!(self.m.st_ref().get(t), E::Pi(..)) {
            let saved = self.m.lctx();
            let (xs, body) = self.m.forall_telescope_reducing(t)?;
            let ex = self.m.st().apps(e, &xs);
            let mut inner = Vec::new();
            let r = self.preprocess_go(ex, body, inv, global, &mut inner);
            let r = r.and_then(|()| inner.into_iter().map(|(p, t)| Ok((self.m.mk_lambda(&xs, p)?, self.m.mk_forall(&xs, t)?))).collect::<R<Vec<_>>>());
            self.m.set_lctx(saved);
            out.extend(r?);
            return Ok(());
        }
        let (f, args) = self.m.st_ref().app_args(t);
        let name = self.m.st_ref().const_name(f).map(|c| self.m.st_ref().names.display(c)).unwrap_or_default();
        let false_ = self.m.n("False");
        let p = match (name.as_str(), args.len()) {
            ("Eq", 3) => {
                if global {
                    self.check_bad_rewrite(args[1], args[2])?;
                }
                if !inv {
                    out.push((e, t));
                    return Ok(());
                }
                // `mkEq rhs lhs`: at the type and the level of the right side, not those the statement was written with.
                let turned = self.mk_eq(args[2], args[1])?;
                let p = self.mk_eq_symm(e)?;
                out.push((p, turned));
                return Ok(());
            }
            ("Iff", 2) => {
                if global {
                    self.check_bad_rewrite(args[0], args[1])?;
                }
                let ext = self.mk_const_app("propext", &[], &[args[0], args[1], e]);
                if inv { self.mk_eq_symm(ext)? } else { ext }
            }
            ("Ne", 3) => {
                if inv {
                    let eq = self.mk_eq(args[1], args[2])?;
                    return self.throw_msg(crate::md![
                        "Invalid `←` modifier: Cannot be applied to simp theorems of the form `a ≠ b`",
                        MsgData::note(crate::md!["This simp theorem will rewrite", MsgData::InlineExpr(eq), "to `", MsgData::ConstName(false_), "`, which should not be applied in the reverse direction"]),
                    ]);
                }
                match self.bool_not_eq(args[1], args[2], e) {
                    Some(p) => p,
                    None => {
                        let eq = self.mk_eq(args[1], args[2])?;
                        self.mk_const_app("eq_false", &[], &[eq, e])
                    }
                }
            }
            ("Not", 1) => {
                if inv {
                    return self.throw_msg(crate::md![
                        "Invalid `←` modifier: Cannot be applied to simp theorems of the form `¬ P`",
                        MsgData::note(crate::md!["This simp theorem will rewrite", MsgData::InlineExpr(args[0]), "to `", MsgData::ConstName(false_), "`, which should not be applied in the reverse direction"]),
                    ]);
                }
                let (f, xs) = self.m.st_ref().app_args(args[0]);
                let eq = self.m.st_ref().is_const_of(f, self.m.k().eq) && xs.len() == 3;
                match eq.then(|| self.bool_not_eq(xs[1], xs[2], e)).flatten() {
                    Some(p) => p,
                    None => self.mk_const_app("eq_false", &[], &[args[0], e]),
                }
            }
            ("And", 2) => {
                let and = self.m.n("And");
                let l = self.m.st().proj(and, 0, e);
                let r = self.m.st().proj(and, 1, e);
                self.preprocess_go(l, args[0], inv, global, out)?;
                return self.preprocess_go(r, args[1], inv, global, out);
            }
            _ => {
                if inv {
                    return self.throw_msg(crate::md![
                        "Invalid `←` modifier: Cannot be applied to a rule that rewrites to `True`",
                        MsgData::note(crate::md!["This simp theorem will rewrite", MsgData::InlineExpr(t), "to `True`, which should not be applied in the reverse direction"]),
                    ]);
                }
                self.mk_const_app("eq_true", &[], &[stated, e])
            }
        };
        let ty = self.m.infer(p)?;
        out.push((p, ty));
        Ok(())
    }

    /// Lean's `checkBadRewrite`: an equation whose left side reduces (`DiscrTree.reduceDT` at the root) to the
    /// local variable that is its right side.
    fn check_bad_rewrite(&mut self, lhs: Expr, rhs: Expr) -> R<()> {
        // Under `withSimpGlobalConfig`, as the theorem's keys are computed.
        let lhs = self.with_simp_reductions(SimpCfg::global_index(), true, |me| Ok(me.m.dt_reduce(lhs, true)?))?;
        if lhs == rhs && matches!(self.m.st_ref().get(lhs), E::FVar(_)) {
            let eq = self.mk_eq(lhs, rhs)?;
            return self.throw_msg(crate::md!["Invalid simp theorem: Equation is equivalent to", crate::meta::msg_data::MsgData::Indent(eq)]);
        }
        Ok(())
    }

    /// Lean's `shouldPreprocess`: whether the statement `ty` does not conclude in an equation (checking an equation
    /// with `checkBadRewrite`).
    pub(super) fn should_preprocess(&mut self, ty: Expr) -> R<bool> {
        let saved = self.m.lctx();
        let t = self.m.transparency();
        self.m.set_transparency(T::Reducible);
        let r = (|| {
            let (_, body) = self.m.forall_telescope_reducing(ty)?;
            let (f, args) = self.m.st_ref().app_args(body);
            if self.m.st_ref().is_const_of(f, self.m.k().eq) && args.len() == 3 {
                self.check_bad_rewrite(args[1], args[2])?;
                return Ok(false);
            }
            Ok(true)
        })();
        self.m.set_transparency(t);
        self.m.set_lctx(saved);
        r
    }

    /// `¬(b = true)` as `b = false` (`Bool.of_not_eq_true`), and `¬(b = false)` as `b = true`.
    fn bool_not_eq(&mut self, b: Expr, rhs: Expr, e: Expr) -> Option<Expr> {
        let (t, f) = (self.m.n("Bool.true"), self.m.n("Bool.false"));
        if self.m.st_ref().is_const_of(rhs, t) {
            Some(self.mk_const_app("Bool.of_not_eq_true", &[], &[b, e]))
        } else if self.m.st_ref().is_const_of(rhs, f) {
            Some(self.mk_const_app("Bool.of_not_eq_false", &[], &[b, e]))
        } else {
            None
        }
    }

    /// Lean's `synthesizeArgs`: instances synthesized, propositions discharged. A hypothesis is discharged at its type
    /// as `inferType` gives it, the metavariables of the arguments unified before it not instantiated: `simpUsingDecide`
    /// takes no term with metavariables, so the discharger decides its parts once its visit instantiated them.
    fn synthesize_args(&mut self, ctx: &mut SimpCtx, ms: &[Expr], bis: &[BI], label: &ThmLabel) -> R<bool> {
        let skip_assigned_instances = self.m.opts().skip_assigned_instances;
        for (&x, &bi) in ms.iter().zip(bis) {
            let ty = self.m.infer(x)?;
            if !skip_assigned_instances && bi == BI::Inst && !self.synth_arg_traced(ctx, x, ty, label)? {
                return Ok(false);
            }
            let xi = self.m.instantiate_mvars(x);
            if matches!(self.m.st_ref().get(xi), E::MVar(_)) {
                if self.m.is_class(ty)?.is_some() && self.synth_arg_traced(ctx, x, ty, label)? {
                    continue;
                }
                if self.m.is_prop(ty)? && !self.discharge(ctx, x, ty, &label.origin)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// `synthesizeArgs.synthesizeInstance`: `synth_arg` with its discharge traces.
    fn synth_arg_traced(&mut self, ctx: &mut SimpCtx, x: Expr, ty: Expr, label: &ThmLabel) -> R<bool> {
        if !self.simp_theorem_traces(ctx)?.discharge {
            return self.synth_arg(ctx, x, ty);
        }
        let (on, set) = self.caller_zeta(ctx);
        let found = self.m.with_zeta_delta(on, set, |m| match m.synth_instance(ty) {
            Ok(v) => Ok(v),
            Err(ex) if ex.is_stuck() => Ok(None),
            Err(e) => Err(e),
        })?;
        let origin = self.origin_parts(&label.origin);
        match found {
            Some(v) => {
                if self.m.with_transparency(T::Instances, |m| m.is_def_eq(x, v))? {
                    return Ok(true);
                }
                let mut parts = origin;
                parts.extend([TracePart::Text(", failed to assign instance"), TracePart::Indent(ty), TracePart::Text("\nsynthesized value"),
                    TracePart::Indent(v), TracePart::Text("\nis not definitionally equal to"), TracePart::Indent(x)]);
                self.capture_trace(DISCHARGE_TRACE, &parts)?;
            }
            None => {
                let mut parts = origin;
                parts.extend([TracePart::Text(", failed to synthesize instance"), TracePart::Indent(ty)]);
                self.capture_trace(DISCHARGE_TRACE, &parts)?;
            }
        }
        Ok(false)
    }
    /// The caller's `zetaDelta`, with the run's let variables as its `zetaDeltaSet` (`withTrackingZetaDeltaSet`):
    /// what Lean's simp runs in outside the steps it gives its own configuration (`withSimpMetaConfig`), instance
    /// synthesis and simprocs among them. A rewrite outside `simp`'s and `dsimp`'s entries runs in the caller's.
    pub(super) fn caller_zeta(&mut self, ctx: &SimpCtx) -> (bool, FxHashSet<u32>) {
        let (on, caller_set) = ctx.caller_zeta.clone().unwrap_or_else(|| self.m.zeta_delta_config());
        let set = if on { Default::default() } else if ctx.unfold_fvars.is_empty() { caller_set } else { ctx.unfold_fvars.clone() };
        (on, set)
    }

    /// The `zetaDeltaSet` `simp` and `dsimp` run their steps in (`withSimpContext`'s `withTrackingZetaDeltaSet`): the
    /// run's let variables, or the caller's set when the run names none. A nested `simp` keeps the let variables its
    /// caller's arguments name, as one elaborated within another `simp`'s arguments does.
    fn simp_zeta_set(&self, ctx: &SimpCtx) -> FxHashSet<u32> {
        if ctx.cfg.zeta_delta {
            Default::default()
        } else if ctx.unfold_fvars.is_empty() {
            ctx.caller_zeta.as_ref().map(|(_, set)| set.clone()).unwrap_or_default()
        } else {
            ctx.unfold_fvars.clone()
        }
    }

    /// `synthesizeInstance` in the caller's `zetaDelta` (`caller_zeta`).
    fn synth_arg(&mut self, ctx: &SimpCtx, x: Expr, ty: Expr) -> R<bool> {
        let (on, set) = self.caller_zeta(ctx);
        self.m.with_zeta_delta(on, set, |m| match m.synth_instance(ty) {
            Ok(Some(v)) => m.with_transparency(T::Instances, |m| m.is_def_eq(x, v)),
            Ok(None) => Ok(false),
            Err(ex) if ex.is_stuck() => Ok(false),
            Err(e) => Err(e),
        })
    }

    /// Lean's `discharge?'`: the run's discharger on the hypothesis `ty` of the theorem from `origin`, its proof
    /// assigned to `x`, in a `Meta.Tactic.simp.discharge` trace node.
    fn discharge(&mut self, ctx: &mut SimpCtx, x: Expr, ty: Expr, origin: &super::simp_stats::Origin) -> R<bool> {
        #[derive(PartialEq)]
        enum Discharged { Proved, NotProved, MaxDepth, FailedAssign }
        let enabled = self.simp_theorem_traces(ctx)?.discharge;
        let r = self.with_trace_node(DISCHARGE_TRACE, enabled, |me| {
            if ctx.discharge_depth >= ctx.cfg.max_discharge_depth {
                return Ok(Discharged::MaxDepth);
            }
            // The theorems a failed discharge used are not the run's; what it cached leaves with it
            // (`withPreservedCache`).
            let used = ctx.stats.used.clone();
            ctx.discharge_depth += 1;
            let proof = ctx.with_preserved_cache(|ctx| me.discharge_proof(ctx, ty));
            ctx.discharge_depth -= 1;
            let r = match proof? {
                Some(p) => if me.m.is_def_eq(x, p)? { Discharged::Proved } else { Discharged::FailedAssign },
                None => Discharged::NotProved,
            };
            if r != Discharged::Proved {
                ctx.stats.used = used;
            }
            Ok(r)
        }, |me, node, result| {
            let mut parts = me.origin_parts(origin);
            parts.push(TracePart::Text(" discharge "));
            match result {
                Ok(Discharged::Proved) => parts.push(TracePart::Text("✅️")),
                Ok(Discharged::NotProved) => parts.push(TracePart::Text("❌️")),
                Ok(Discharged::MaxDepth) => parts.push(TracePart::Text("❌️ max depth")),
                Ok(Discharged::FailedAssign) => parts.push(TracePart::Text("❌️ failed to assign proof")),
                Err(_) => parts.push(TracePart::Text("❌️")),
            }
            parts.push(TracePart::Indent(ty));
            if let Err(ex) = result {
                parts.push(TracePart::Exception(ex));
            }
            node.emit(me, &parts, None)
        })?;
        Ok(r == Discharged::Proved)
    }

    /// `reduceStep`'s trace of an unfolding (`unfold?`) of `c`'s application `e` to `r`.
    fn trace_unfold(&mut self, ctx: &mut SimpCtx, c: Name, e: Expr, r: Expr) -> R<()> {
        if !self.simp_theorem_traces(ctx)?.rewrite {
            return Ok(());
        }
        self.capture_trace(REWRITE_TRACE, &[TracePart::Text("unfold "), TracePart::ConstName(c), TracePart::Text(", "), TracePart::Expr(e),
            TracePart::Text(" ==> "), TracePart::Expr(r)])
    }

    /// Lean's `reduceFVar`: the value of the let variable `x` (`e`) under `zetaDelta`, when it is one to unfold, or
    /// when it is an implementation detail; one unfolded because it was given is recorded as used.
    fn reduce_fvar(&mut self, ctx: &mut SimpCtx, e: Expr, x: u32) -> Expr {
        let lctx = self.m.lctx();
        let local = if self.m.st_ref().fvar_alias.is_empty() { x } else { self.m.local_fvar(lctx, x).unwrap_or(x) };
        let root = self.m.st_ref().fvar_root(local);
        let given = ctx.unfold_fvar_roots.get(&root).copied();
        let d = self.m.fdecl(local);
        if !(ctx.cfg.zeta_delta || given.is_some() || d.is_implementation_detail()) {
            return e;
        }
        // `getValue?`: not the value of a nondependent `let` (`have`).
        let v = d.val.filter(|_| !d.nondep);
        if !ctx.cfg.zeta_delta {
            if let Some(id) = given {
                self.record_simp_theorem(ctx, super::simp_stats::Origin::Fvar(id));
            }
        }
        v.map(|v| self.m.fvars_in_context(lctx, v)).unwrap_or(e)
    }

    /// The run's theorem traces (rewrite, unify, discharge), read once.
    fn simp_theorem_traces(&mut self, ctx: &mut SimpCtx) -> R<TheoremTraces> {
        if let Some(t) = ctx.theorem_traces {
            return Ok(t);
        }
        let t = TheoremTraces {
            rewrite: self.trace_enabled(REWRITE_TRACE)?,
            unify: self.trace_enabled(UNIFY_TRACE)?,
            discharge: self.trace_enabled(DISCHARGE_TRACE)?,
        };
        ctx.theorem_traces = Some(t);
        Ok(t)
    }

    /// Lean's `ppOrigin`.
    fn origin_parts<'a>(&mut self, origin: &'a super::simp_stats::Origin) -> Vec<TracePart<'a>> {
        use super::simp_stats::Origin;
        match *origin {
            Origin::Decl { name, post, inv } => {
                let mut parts = Vec::new();
                if !post { parts.push(TracePart::Text("↓ ")); }
                if inv { parts.push(TracePart::Text("← ")); }
                parts.push(TracePart::ConstName(name));
                parts
            }
            Origin::Fvar(var) => vec![TracePart::Expr(self.m.st().fvar(var))],
            Origin::Stx { ref stx, .. } => vec![TracePart::Syntax(stx)],
            Origin::Other(name) => vec![TracePart::Name(name)],
        }
    }

    /// A `class` trace led by Lean's `ppSimpTheorem` of the theorem (`origin:prio`, `:perm` when permutative).
    fn trace_simp_theorem<'a>(&mut self, label: &'a ThmLabel, perm: bool, class: &str, rest: Vec<TracePart<'a>>) -> R<()> {
        let prio = format!(":{}{}", label.prio, if perm { ":perm" } else { "" });
        let mut parts = self.origin_parts(&label.origin);
        parts.push(TracePart::Text(&prio));
        parts.extend(rest);
        self.capture_trace(class, &parts)
    }

    /// The run's discharger (`Simp.Methods.discharge?`) on the hypothesis `ty`: a proof, in the run's state (its
    /// caches and discharge depth as they are).
    pub(crate) fn discharge_proof(&mut self, ctx: &mut SimpCtx, ty: Expr) -> R<Option<Expr>> {
        if ctx.lean_disch_none {
            return Ok(None);
        }
        if ctx.field_disch {
            return self.field_discharge(ctx, ty);
        }
        if let Some(h) = ctx.lean_disch.clone() {
            return self.lean_meta_discharge(&h, ctx, ty);
        }
        if ctx.grind.is_some() {
            // `grind`'s `discharge?`.
            let ty = self.cleanup_annotations(ty);
            let r = self.simp(ctx, ty)?;
            if let Some(p) = self.discharge_rfl(&ctx.cfg.clone(), r.expr)? {
                let e = r.expr;
                let h = self.get_proof(r)?;
                return Ok(Some(self.mk_const_app("Eq.mpr", &[crate::level::LevelStore::ZERO], &[ty, e, h, p])));
            }
            if !self.is_true(r.expr) {
                return Ok(None);
            }
            let proof = self.get_proof(r)?;
            return Ok(Some(self.mk_of_eq_true(proof)?));
        }
        if matches!(ctx.tool, ToolStep::ModChar(_)) {
            return Err(super::lean_meta::unsupported("a hypothesis of a theorem of `reduce_mod_char`"));
        }
        // `dischargeGround`.
        if ctx.seval || matches!(ctx.tool, ToolStep::NormNum(_)) {
            let r = self.simp(ctx, ty)?;
            return if self.is_true(r.expr) {
                let proof = self.get_proof(r)?;
                Ok(self.mk_of_eq_true(proof).ok())
            } else { Ok(None) };
        }
        if let Some((hs, use_true)) = &ctx.split_disch {
            // `SplitIf.discharge?`: a hypothesis of the type, or `¬¬a` by one of type `a`; `True` for `split_ifs`.
            let prop = self.m.instantiate_mvars(ty);
            let (nf, na) = self.m.st_ref().app_args(prop);
            let not = self.m.n("Not");
            let not_not = (self.m.st_ref().const_name(nf) == Some(not) && na.len() == 1)
                .then(|| na[0])
                .and_then(|inner| {
                    let (f2, a2) = self.m.st_ref().app_args(inner);
                    (self.m.st_ref().const_name(f2) == Some(not) && a2.len() == 1).then(|| a2[0])
                });
            if self.m.opts().trace_meta.enabled(TraceClass::SplitIf) {
                let arg = not_not.map_or(TracePart::Text("<not-available>"), TracePart::Expr);
                self.capture_trace("Meta.Tactic.splitIf", &[
                    TracePart::Text("discharge? "), TracePart::Expr(prop), TracePart::Text(", "), arg,
                ])?;
            }
            // Its unifications are not simp's (`withSimpMetaConfig`): they run in the caller's `zetaDelta`, so a
            // hypothesis about a let variable proves the condition about its value.
            let (on, set) = self.caller_zeta(ctx);
            // `split_ifs` makes the discharger anew each time: the variables simp has introduced count.
            let hs = if *use_true { self.m.ctx_fvars(self.m.lctx()) } else { hs.clone() };
            let use_true = *use_true;
            for &x in hs.iter().rev() {
                let decl = self.m.fdecl(x);
                if matches!(decl.kind, crate::meta::LocalKind::AuxDecl(_)) {
                    continue;
                }
                let xt = decl.ty;
                if self.m.with_zeta_delta(on, set.clone(), |m| m.is_def_eq(prop, xt))? {
                    return Ok(Some(self.m.st().fvar(x)));
                }
                if let Some(a) = not_not
                    && self.m.with_zeta_delta(on, set.clone(), |m| m.is_def_eq(a, xt))?
                {
                    let xe = self.m.st().fvar(x);
                    return Ok(Some(self.mk_const_app("not_not_intro", &[], &[a, xe])));
                }
            }
            if use_true && self.is_true(prop) {
                return Ok(Some(self.mk_const_app("True.intro", &[], &[])));
            }
            return Ok(None);
        }
        if let Some(tac) = ctx.disch.clone() {
            // Lean's `tacticToDischarge`: the tactic on a goal of the side condition, in the caller's `zetaDelta`
            // (`caller_zeta`), as simp gives only its own steps its configuration.
            let tag = self.m.n("simp.discharger");
            let g = self.m.new_mvar_named(ty, crate::meta::MKind::SyntheticOpaque, tag);
            let id = self.mvar_id(g);
            let (on, set) = self.caller_zeta(ctx);
            let zeta = self.m.enter_zeta_delta(on, set);
            // `Term.runTactic`'s `withInfoHole`: the run's info trees are the goal's hole's, which no tree has, so that
            // what the discharger's tactics record (their unused simp arguments, say) is not the command's; its
            // messages are.
            let result = self.without_modifying_elab_meta_state_with_info(|me| {
                me.with_synthesize(|me| me.with_unreferenced_info_hole(|me| {
                    me.run_tactic(id, &tac, super::tactic::TacticKind::Term, false)
                }))?;
                let proof = me.m.instantiate_mvars(g);
                Ok((!me.m.st_ref().has_mvar(proof)).then_some(proof))
            });
            self.m.exit_zeta_delta(zeta);
            return match result {
                Ok(proof) => Ok(proof),
                Err(ex) => {
                    ex.into_caught().map_err(crate::meta::Runtime::raise)?;
                    Ok(None)
                }
            };
        }
        if ctx.norm_cast == Some(NormCastStep::Up) {
            // `NormCast.prove`: a hypothesis of the type.
            return self.local_of_type(ty);
        }
        // `dischargeDefault?`: the hypothesis of an equation lemma that a case does not apply, by a local of its type
        // (`dischargeUsingAssumption?`) or by unifying its equations (`dischargeEqnThmHypothesis?`); else what simp
        // to `True` finds through `of_eq_true`.
        let e = self.cleanup_annotations(ty);
        if self.is_eqn_thm_hypothesis(e)? {
            let (on, set) = self.caller_zeta(ctx);
            let zeta = self.m.enter_zeta_delta(on, set);
            let h = match self.discharge_using_assumption(ctx, e) {
                Ok(Some(h)) => Ok(Some(h)),
                Ok(None) => self.discharge_eqn_thm_hypothesis(e),
                Err(err) => Err(err),
            };
            self.m.exit_zeta_delta(zeta);
            if let Some(h) = h? {
                return Ok(Some(h));
            }
        }
        let r = self.simp(ctx, e)?;
        if let Some(proof) = self.discharge_rfl(&ctx.cfg, r.expr)? {
            let h = self.get_proof(r)?;
            return Ok(Some(self.mk_const_app("Eq.mpr", &[crate::level::LevelStore::ZERO], &[e, r.expr, h, proof])));
        }
        if self.is_true(r.expr) {
            let h = self.get_proof(r)?;
            return Ok(Some(self.mk_of_eq_true(h)?));
        }
        Ok(None)
    }

    /// Lean's `dischargeUsingAssumption?`: the latest local declaration of type `ty`, not an implementation detail,
    /// and without `contextual` none the run introduced (whose index is `lctxInitIndices` or later).
    pub(super) fn discharge_using_assumption(&mut self, ctx: &SimpCtx, ty: Expr) -> R<Option<Expr>> {
        let xs = self.m.ctx_fvars(self.m.lctx());
        for (i, &x) in xs.iter().enumerate().rev() {
            let d = self.m.fdecl(x);
            if d.is_implementation_detail() || (!ctx.cfg.contextual && i >= ctx.lctx_init) {
                continue;
            }
            let xt = d.ty;
            let s = self.m.save();
            if self.m.is_def_eq(ty, xt)? {
                return Ok(Some(self.m.st().fvar(x)));
            }
            self.m.restore(s);
        }
        Ok(None)
    }

    /// Lean's `dischargeRfl`: the conclusion of a quantified premise can determine
    /// a higher-order parameter absent from the left-hand side of the simp lemma.
    fn discharge_rfl(&mut self, cfg: &SimpCfg, ty: Expr) -> R<Option<Expr>> {
        if !self.m.st_ref().has_mvar(ty) {
            return Ok(None);
        }
        let saved = self.m.lctx();
        let (xs, body) = self.m.forall_telescope(ty);
        let result = (|| {
            let st = self.m.st_ref();
            let (f, args) = st.app_args(body);
            let &[t, lhs, rhs] = args.as_slice() else { return Ok(None) };
            if !st.is_const_of(f, self.m.k().eq)
                || ![lhs, rhs].iter().any(|&a| matches!(st.get(st.app_fn(a)), E::MVar(_)))
            {
                return Ok(None);
            }
            if !self.simp_def_eq(cfg, lhs, rhs)? {
                return Ok(None);
            }
            let u = self.m.get_level(t)?;
            let refl = self.mk_const_app("rfl", &[u], &[t, lhs]);
            Ok(Some(self.m.mk_lambda(&xs, refl)?))
        })();
        self.m.set_lctx(saved);
        result
    }

    /// Lean's `dischargeEqnThmHypothesis?`: `∀ xs, eqs → False` proved by introducing its binders and solving each
    /// equation by `unifyEq?` until one closes the goal.
    fn discharge_eqn_thm_hypothesis(&mut self, e: Expr) -> R<Option<Expr>> {
        // `withCanUnfoldAtMatcherPred`.
        let at_matcher = self.m.set_at_matcher(true);
        let r = self.discharge_eqn_thm_hypothesis_go(e);
        self.m.set_at_matcher(at_matcher);
        r
    }

    fn discharge_eqn_thm_hypothesis_go(&mut self, e: Expr) -> R<Option<Expr>> {
        let mv = self.m.new_mvar(e, crate::meta::MKind::SyntheticOpaque);
        let saved = self.m.save();
        let lctx = self.m.lctx();
        let mut g = self.mvar_id(mv);
        let closed = loop {
            let Ok((xs, g2)) = self.intro_n(g, 1, &[], false, false) else { break false };
            let ty = self.m.fdecl(xs[0]).ty;
            let (f, args) = self.m.st_ref().app_args(ty);
            let is_eq = match self.m.st_ref().const_name(f) {
                Some(c) => (c == self.m.k().eq && args.len() == 3) || (self.m.st_ref().names.display(c) == "HEq" && args.len() == 4),
                None => false,
            };
            if !is_eq {
                g = g2;
                continue;
            }
            match self.unify_eq_pub(g2, xs[0]) {
                Ok(None) => break true,
                Ok(Some(g3)) => g = g3,
                Err(_) => break false,
            }
        };
        self.m.set_lctx(lctx);
        if !closed {
            self.m.restore(saved);
            return Ok(None);
        }
        Ok(Some(self.m.instantiate_mvars(mv)))
    }

    /// Lean's `acLt rhs e .reduceSimpleOnly`: an AC-compatible term order for permutation lemmas, each compared
    /// term first reduced by `DiscrTree.reduce` under the configuration `{ transparency := .reducible, iota := false,
    /// proj := .no }`. That configuration replaces simp's, so whnf has Lean's defaults otherwise: it unfolds let
    /// variables (`zetaDelta`), `let`s and beta-redexes, with structure eta.
    pub(crate) fn ac_lt(&mut self, a: Expr, b: Expr) -> R<bool> {
        let t = self.m.transparency();
        self.m.set_transparency(T::Reducible);
        let cfg = *self.m.cfg_mut();
        *self.m.cfg_mut() = Cfg {
            proj_none: true,
            no_iota: true,
            proj_i: false,
            proj_yes: false,
            no_beta: false,
            no_zeta: false,
            no_zeta_have: false,
            no_zeta_unused: false,
            eta_not_classes: false,
            ..cfg
        };
        let zeta = self.m.enter_zeta_delta(true, Default::default());
        let eta = self.m.enter_eta_struct(true);
        let r = self.lpo_lt(a, b, true);
        self.m.exit_eta_struct(eta);
        self.m.exit_zeta_delta(zeta);
        *self.m.cfg_mut() = cfg;
        self.m.set_transparency(t);
        r
    }
    /// Lean's `acLt a b` (`ReduceMode.none`): the same order on the terms as they are.
    pub(super) fn ac_lt_unreduced(&mut self, a: Expr, b: Expr) -> R<bool> {
        self.lpo_lt(a, b, false)
    }
    /// `ACLt.reduce` (`DiscrTree.reduce`): terms under binders stay as they are.
    fn ac_reduce(&mut self, e: Expr) -> R<Expr> {
        if self.m.st_ref().ex.lbr(e) > 0 {
            return Ok(e);
        }
        let mut e = e;
        loop {
            let e1 = self.m.whnf_core(e)?;
            if let Some(e2) = self.m.unfold_definition(e1)? {
                e = e2;
            } else if let Some(e2) = super::instances::eta_expanded_strict(self.m.st_ref(), e1) {
                e = e2;
            } else {
                return Ok(e1);
            }
        }
    }
    fn ctor_weight(&self, e: Expr) -> u8 {
        match self.m.st_ref().get(e) {
            E::BVar(_) => 0,
            E::FVar(_) => 1,
            E::MVar(_) => 2,
            E::Sort(_) => 3,
            E::Const(..) => 4,
            E::Nat(_) | E::BigNat(_) | E::Str(_) => 5,
            E::MData(..) => 6,
            E::Proj(..) => 7,
            E::App(..) => 8,
            E::Lam(..) => 9,
            E::Pi(..) => 10,
            E::Let(..) => 11,
        }
    }
    fn lpo_lt(&mut self, a: Expr, b: Expr, reduce: bool) -> R<bool> {
        if a == b {
            return Ok(false);
        }
        // Metadata is ignored.
        if let E::MData(_, x) = self.m.st_ref().get(a) {
            return self.lpo_lt(x, b, reduce);
        }
        if let E::MData(_, y) = self.m.st_ref().get(b) {
            return self.lpo_lt(a, y, reduce);
        }
        let (a, b) = if reduce { (self.ac_reduce(a)?, self.ac_reduce(b)?) } else { (a, b) };
        // `lpo`'s `checkSystem "Lean.Meta.acLt"`.
        crate::units::unit(crate::units::Path::Order);
        if !self.m.tick() {
            return Err(self.m.limit_error("«Lean.Meta.acLt»"));
        }
        if !self.all_children_lt(b, a, reduce)? {
            return Ok(true);
        }
        let (wa, wb) = (self.ctor_weight(a), self.ctor_weight(b));
        if wa > wb {
            return Ok(false);
        }
        if !self.all_children_lt(a, b, reduce)? {
            return Ok(false);
        }
        if wa < wb {
            return Ok(true);
        }
        self.lex_same_ctor(a, b, reduce)
    }
    fn inst_params(&mut self, f: Expr, n: usize) -> R<Vec<bool>> {
        if self.m.st_ref().ex.lbr(f) > 0 {
            return Ok(Vec::new());
        }
        Ok(self.m.fun_info(f, n)?.iter().map(|p| p.is_inst).collect())
    }
    fn all_children_lt(&mut self, a: Expr, b: Expr, reduce: bool) -> R<bool> {
        match self.m.st_ref().get(a) {
            E::Proj(_, _, x) => self.lpo_lt(x, b, reduce),
            E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(a);
                let infos = self.inst_params(f, args.len())?;
                for (i, &x) in args.iter().enumerate() {
                    if infos.get(i).copied().unwrap_or(false) {
                        continue;
                    }
                    if !self.lpo_lt(x, b, reduce)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            E::Lam(_, _, d, e) | E::Pi(_, _, d, e) => Ok(self.lpo_lt(d, b, reduce)? && self.lpo_lt(e, b, reduce)?),
            E::Let(_, _, v, e, _) => Ok(self.lpo_lt(v, b, reduce)? && self.lpo_lt(e, b, reduce)?),
            _ => Ok(true),
        }
    }
    fn lt_pair(&mut self, a1: Expr, a2: Expr, b1: Expr, b2: Expr, reduce: bool) -> R<bool> {
        if self.lpo_lt(a1, b1, reduce)? {
            return Ok(true);
        }
        if self.lpo_lt(b1, a1, reduce)? {
            return Ok(false);
        }
        self.lpo_lt(a2, b2, reduce)
    }
    fn lex_same_ctor(&mut self, a: Expr, b: Expr, reduce: bool) -> R<bool> {
        let st = self.m.st_ref();
        Ok(match (st.get(a), st.get(b)) {
            (E::BVar(i), E::BVar(j)) => i < j,
            // Lean sorts free variables by declaration order (`LocalDecl.index`), which is not the order the
            // engine first met them in for variables Lean code declared. A variable outside the context has
            // `findDecl?.get!`'s default declaration, index 0.
            (E::FVar(i), E::FVar(j)) => {
                let lctx = self.m.lctx();
                self.m.local_index(lctx, i).unwrap_or(0) < self.m.local_index(lctx, j).unwrap_or(0)
            }
            (E::MVar(i), E::MVar(j)) => i < j,
            // An assigned universe metavariable is compared as it is, not as its assignment: a term with one and its
            // instantiation are ordered apart.
            (E::Sort(u), E::Sort(v)) => self.m.level_norm_lt(u, v),
            (E::Const(c, _), E::Const(d, _)) => crate::level::name_lt(&st.names, c, d),
            (E::Nat(x), E::Nat(y)) => x < y,
            (E::Nat(_) | E::BigNat(_), E::Str(_)) => true,
            (E::Proj(_, i, x), E::Proj(_, j, y)) => match self.m.st_ref().ex.proj_index_cmp(i, j) {
                std::cmp::Ordering::Equal => return self.lpo_lt(x, y, reduce),
                order => order.is_lt(),
            },
            (E::App(..), E::App(..)) => return self.lt_app(a, b, reduce),
            (E::Lam(_, _, d1, e1), E::Lam(_, _, d2, e2)) | (E::Pi(_, _, d1, e1), E::Pi(_, _, d2, e2)) => return self.lt_pair(d1, e1, d2, e2, reduce),
            (E::Let(_, _, v1, e1, _), E::Let(_, _, v2, e2, _)) => return self.lt_pair(v1, e1, v2, e2, reduce),
            _ => false,
        })
    }
    fn lt_app(&mut self, a: Expr, b: Expr, reduce: bool) -> R<bool> {
        let (af, aa) = self.m.st_ref().app_args(a);
        let (bf, ba) = self.m.st_ref().app_args(b);
        if self.lpo_lt(af, bf, reduce)? {
            return Ok(true);
        }
        if self.lpo_lt(bf, af, reduce)? {
            return Ok(false);
        }
        if aa.len() != ba.len() {
            return Ok(aa.len() < ba.len());
        }
        let infos = self.inst_params(af, aa.len())?;
        for i in 0..aa.len() {
            if infos.get(i).copied().unwrap_or(false) {
                continue;
            }
            if self.lpo_lt(aa[i], ba[i], reduce)? {
                return Ok(true);
            }
            if self.lpo_lt(ba[i], aa[i], reduce)? {
                return Ok(false);
            }
        }
        Ok(false)
    }

    // Definitional simplification.

    /// Lean's `dsimp` on a term: `rfl` lemmas and reductions, bottom-up, proofs and literals left
    /// alone.
    pub fn dsimp(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Expr> {
        let _clock = crate::clock::enter(crate::clock::Work::Simp);
        if !ctx.cfg.dsimp {
            return Ok(e);
        }
        if ctx.caller_zeta.is_none() {
            ctx.caller_zeta = Some(self.m.zeta_delta_config());
        }
        let set = self.simp_zeta_set(ctx);
        let saved = self.m.enter_zeta_delta(ctx.cfg.zeta_delta, set);
        let t = self.m.transparency();
        self.m.set_transparency(T::Reducible);
        let mut cache = std::mem::take(&mut ctx.dsimp_cache);
        let in_dsimp = std::mem::replace(&mut ctx.in_dsimp, true);
        let r = self.dsimp_go(ctx, e, 0, &mut cache);
        ctx.in_dsimp = in_dsimp;
        ctx.dsimp_cache = cache;
        self.m.set_transparency(t);
        self.m.exit_zeta_delta(saved);
        r
    }
    /// Cached by term (`Meta.transformWithCache`): binders add fresh variables, so their open bodies have
    /// distinct keys even when the transformation cache is shared by successive `dsimp` calls.
    fn dsimp_go(&mut self, ctx: &mut SimpCtx, e: Expr, depth: u32, cache: &mut FxHashMap<Expr, Expr>) -> R<Expr> {
        crate::units::unit(crate::units::Path::Traverse);
        if let Some(&r) = cache.get(&e) {
            return Ok(r);
        }
        let r = self.dsimp_visit(ctx, e, depth, cache)?;
        cache.insert(e, r);
        Ok(r)
    }
    fn dsimp_visit(&mut self, ctx: &mut SimpCtx, e: Expr, depth: u32, cache: &mut FxHashMap<Expr, Expr>) -> R<Expr> {
        if depth > 512 || !self.m.tick() {
            return err("dsimp: maximum recursion depth");
        }
        // pre (`dpreDefault` or custom `Simp.Methods.dpre`).
        let e = match ctx.lean_dpre.clone() {
            super::lean_meta::LeanMethod::Default => {
                if let Some(r) = self.rewrite(ctx, e, false, true)? {
                    return self.dsimp_go(ctx, r.expr, depth + 1, cache);
                }
                let found = self.simproc_candidates(ctx, e, false)?;
                match self.native_dsimproc_pre(ctx, e)? {
                    Some(Step::Done(r)) => return Ok(r.expr),
                    Some(Step::Visit(r)) => return self.dsimp_go(ctx, r.expr, depth + 1, cache),
                    _ => {}
                }
                match self.lean_dsimproc(ctx, e, false, found)? {
                    Some(Step::Done(r)) => return Ok(r.expr),
                    Some(Step::Visit(r)) => return self.dsimp_go(ctx, r.expr, depth + 1, cache),
                    Some(Step::Continue(Some(r))) => r.expr,
                    Some(Step::Continue(None)) | None => e,
                }
            }
            super::lean_meta::LeanMethod::NoOp => e,
            super::lean_meta::LeanMethod::DoneSame => return Ok(e),
            super::lean_meta::LeanMethod::Custom(f) => match self.lean_meta_method(&f, ctx, e, true)? {
                Step::Done(r) => return Ok(r.expr),
                Step::Visit(r) => return self.dsimp_go(ctx, r.expr, depth + 1, cache),
                Step::Continue(Some(r)) => r.expr,
                Step::Continue(None) => e,
            },
        };
        let e = if ctx.wf_param && let Some(x) = self.wf_param_pre(e)? { x } else { e };
        // `doNotVisit` still runs the post procedures on the whole literal.
        let e = if self.simp_literal_head(e).is_some_and(|head| !ctx.unfold.contains(&head)) {
            match self.dsimp_post(ctx, e)? {
                Step::Done(r) => return Ok(r.expr),
                Step::Visit(r) => return self.dsimp_go(ctx, r.expr, depth + 1, cache),
                Step::Continue(Some(r)) => r.expr,
                Step::Continue(None) => return Ok(e),
            }
        } else {
            e
        };
        if self.m.is_proof(e)? {
            return Ok(e);
        }
        let e1 = match self.m.st_ref().get(e) {
            E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(e);
                let infos = if ctx.cfg.instances { Vec::new() } else { self.inst_params(f, args.len())? };
                let f2 = self.dsimp_go(ctx, f, depth + 1, cache)?;
                let mut changed = f2 != f;
                let mut a2 = Vec::with_capacity(args.len());
                for (i, &a) in args.iter().enumerate() {
                    let na = if infos.get(i).copied().unwrap_or(false) {
                        a
                    } else {
                        self.dsimp_go(ctx, a, depth + 1, cache)?
                    };
                    changed |= na != a;
                    a2.push(na);
                }
                if changed { self.m.st().apps(f2, &a2) } else { e }
            }
            E::Lam(..) | E::Pi(..) => {
                let saved = self.m.lctx();
                let r = (|| {
                    let lam = matches!(self.m.st_ref().get(e), E::Lam(..));
                    let mut xs = Vec::new();
                    let mut b = e;
                    let mut dom_changed = false;
                    loop {
                        let (x, bi, d, body) = match self.m.st_ref().get(b) {
                            E::Lam(x, bi, d, body) if lam => (x, bi, d, body),
                            E::Pi(x, bi, d, body) if !lam => (x, bi, d, body),
                            _ => break,
                        };
                        let d0 = self.m.st().instantiate_rev(d, &xs);
                        let d = self.dsimp_go(ctx, d0, depth + 1, cache)?;
                        dom_changed |= d != d0;
                        xs.push(self.m.push_local(x, d, None, bi, false));
                        b = body;
                    }
                    let body0 = self.m.st().instantiate_rev(b, &xs);
                    let body = self.dsimp_go(ctx, body0, depth + 1, cache)?;
                    if !dom_changed && body == body0 {
                        return Ok(e);
                    }
                    if lam { self.m.mk_lambda(&xs, body) } else { self.m.mk_forall(&xs, body) }
                })();
                self.m.set_lctx(saved);
                r?
            }
            // `Meta.transform`'s `let`: its type, value and body visited (the body with the variable as a `let`),
            // rebuilt keeping it only if used (`usedLetOnly`); `zeta` in `post` then substitutes the visited value.
            E::Let(n, t, v, b, nd) => {
                let saved = self.m.lctx();
                let r = (|| {
                    let t2 = self.dsimp_go(ctx, t, depth + 1, cache)?;
                    let v2 = self.dsimp_go(ctx, v, depth + 1, cache)?;
                    let x = self.m.push_local(n, t2, Some(v2), BI::Default, nd);
                    let body0 = self.m.st().instantiate1(b, x);
                    let body = self.dsimp_go(ctx, body0, depth + 1, cache)?;
                    if t2 == t && v2 == v && body == body0 && (!ctx.cfg.zeta_unused || self.m.st_ref().has_loose_bvar(b, 0)) {
                        return Ok(e);
                    }
                    let id = self.m.fvar_id(x);
                    self.m.mk_let_fvars(&[id], body, ctx.cfg.zeta_unused)
                })();
                self.m.set_lctx(saved);
                r?
            }
            E::Proj(sn, i, x) => {
                let x2 = self.dsimp_go(ctx, x, depth + 1, cache)?;
                if x2 == x { e } else { self.m.st().mk(E::Proj(sn, i, x2)) }
            }
            E::MData(kv, x) => {
                let x2 = self.dsimp_go(ctx, x, depth + 1, cache)?;
                if x2 == x { e } else { self.m.st().mdata(kv, x2) }
            }
            E::FVar(x) => {
                let v = self.reduce_fvar(ctx, e, x);
                if v != e {
                    return self.dsimp_go(ctx, v, depth + 1, cache);
                }
                e
            }
            _ => e,
        };
        let e1 = match self.dsimp_post(ctx, e1)? {
            Step::Done(r) => return Ok(r.expr),
            Step::Visit(r) => return self.dsimp_go(ctx, r.expr, depth + 1, cache),
            Step::Continue(Some(r)) => r.expr,
            Step::Continue(None) => e1,
        };
        // `dsimpReduce`.
        let e2 = self.reduce(ctx, e1)?;
        if e2 != e1 {
            return self.dsimp_go(ctx, e2, depth + 1, cache);
        }
        Ok(e1)
    }

    /// `dpostDefault`: reflexive rewrites and post dsimprocs, the native one that applies recorded as used as
    /// `simp`'s are (`native_simproc`).
    fn dsimp_post(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Step> {
        match ctx.lean_dpost.clone() {
            super::lean_meta::LeanMethod::Default => {}
            super::lean_meta::LeanMethod::NoOp => return Ok(Step::Continue(None)),
            super::lean_meta::LeanMethod::DoneSame => return Ok(Step::Done(SRes::same(e))),
            super::lean_meta::LeanMethod::Custom(f) => return self.lean_meta_method(&f, ctx, e, true),
        }
        if let Some(r) = self.rewrite(ctx, e, true, true)? {
            return Ok(Step::Visit(r));
        }
        let found = self.simproc_candidates(ctx, e, true)?;
        let outer = self.simproc_fired.take();
        let v = self.lit_dsimproc(ctx, e).or_else(|| self.text_dsimproc(ctx, e)).or_else(|| self.reduce_ctor_idx(ctx, e));
        let v = match v {
            Some(v) => Some(v),
            None => match self.width_literal_dsimproc(ctx, e)? {
                Some(Step::Done(r)) => Some(r.expr),
                _ => None,
            },
        };
        let fired = self.simproc_fired.replace(outer);
        if let Some(v) = v {
            if let Some(n) = fired {
                let name = self.m.n(&n);
                self.record_simp_theorem(ctx, super::simp_stats::Origin::Decl { name, post: true, inv: false });
            }
            return Ok(Step::Done(SRes::same(v)));
        }
        if ctx.wf_param
            && let Some((x, done)) = self.wf_param_post(e)?
        {
            if done {
                return Ok(Step::Done(SRes::same(x)));
            }
            let found = self.simproc_candidates(ctx, x, true)?;
            return Ok(self.lean_dsimproc(ctx, x, true, found)?.unwrap_or_else(|| Step::Continue(Some(SRes::same(x)))));
        }
        Ok(self.lean_dsimproc(ctx, e, true, found)?.unwrap_or(Step::Continue(None)))
    }

    // Simprocs.

    /// Whether the native simproc `n` (`reduceIte`, `reduceDIte` or `reduceCtorEq`) runs in this phase: as an entry
    /// of the run's simproc sets or arguments has it (`Simprocs.addCore` puts an entry in the `pre` or `post` tree by
    /// its `post` flag), else at its builtin phase.
    fn native_on(&self, ctx: &SimpCtx, n: &str, post: bool) -> bool {
        let names = &self.m.st_ref().names;
        let mut entries = ctx.native_phases.iter().filter(|&&(x, _)| names.display(x) == n).peekable();
        let phase = if entries.peek().is_some() { entries.any(|&(_, p)| p == post) } else { post == (n == "reduceCtorEq") };
        phase && self.simproc_on(ctx, n)
    }

    pub(super) fn simproc_on(&self, ctx: &SimpCtx, n: &str) -> bool {
        let names = &self.m.st_ref().names;
        let on = self.m.opts().simprocs && (ctx.simprocs || ctx.listed_simprocs.iter().any(|&x| names.display(x) == n))
            && ctx.simproc_only.is_none_or(|o| o == n)
            && !ctx.erased_simprocs.iter().any(|&x| names.display(x) == n);
        if on {
            *self.simproc_fired.borrow_mut() = Some(n.to_string());
        }
        on
    }

    /// The native simprocs on `e` (`simproc`), the one that applies recorded as used (`recordSimpTheorem (.decl
    /// declName post)`).
    fn native_simproc(&mut self, ctx: &mut SimpCtx, e: Expr, post: bool) -> R<Option<Step>> {
        let outer = self.simproc_fired.take();
        // Lean's simprocs run in the caller's `zetaDelta` (`caller_zeta`).
        let (on, set) = self.caller_zeta(ctx);
        let zeta = self.m.enter_zeta_delta(on, set);
        let r = self.simproc(ctx, e, post);
        self.m.exit_zeta_delta(zeta);
        let fired = self.simproc_fired.replace(outer);
        let r = r?;
        if r.is_some()
            && let Some(n) = fired
        {
            let name = self.m.n(&n);
            self.record_simp_theorem(ctx, super::simp_stats::Origin::Decl { name, post, inv: false });
        }
        Ok(r)
    }

    /// The simprocs of `ctx` (post or pre) whose keys match `e` or a prefix of it, in discrimination tree order, with
    /// the number of arguments beyond the prefix (Lean's `simprocCore`'s `getMatchWithExtra`): matched before any
    /// simproc runs, native ones included, as Lean matches its table's tree first. Matching reduces `e`'s arguments
    /// along the keys, which unfolds the let variables of the run's `zetaDeltaSet` it meets: their use.
    /// `userPreSimprocs`/`userPostSimprocs`: none with `simprocs` off.
    fn simproc_candidates(&mut self, ctx: &mut SimpCtx, e: Expr, post: bool) -> R<Vec<(u32, u32)>> {
        if ctx.lean_simprocs.is_empty() || !self.m.opts().simprocs {
            return Ok(Vec::new());
        }
        self.with_simp_reductions(ctx.cfg, true, |me| me.m.dt_get_match_with_extra(if post { &ctx.lean_simproc_post } else { &ctx.lean_simproc_pre }, e))
    }

    /// The Lean simprocs among `found` ([`simproc_candidates`] of `e`), in order, up to the first that applies (Lean's
    /// `simprocCore`); one matching a prefix runs on it, and the result takes the remaining arguments again
    /// (`SimprocEntry.try`, `Step.addExtraArgs`). Simprocs run in the caller's `zetaDelta` (`caller_zeta`).
    fn lean_simproc(&mut self, ctx: &mut SimpCtx, e: Expr, post: bool, found: Vec<(u32, u32)>) -> R<Option<Step>> {
        for (i, extra) in found {
            let h = ctx.lean_simprocs[i as usize].clone();
            if h.native || ctx.erased_simprocs.contains(&h.name) {
                continue;
            }
            let (p, rest) = self.peel(e, extra);
            let (on, set) = self.caller_zeta(ctx);
            let zeta = self.m.enter_zeta_delta(on, set);
            let s = self.lean_meta_simproc(&h, ctx, p);
            self.m.exit_zeta_delta(zeta);
            let s = s?;
            let add = |me: &mut Self, r: SRes| -> R<SRes> { rest.iter().try_fold(r, |r, &a| me.congr_fun_res(r, a)) };
            if !matches!(s, Step::Continue(None)) {
                self.record_simp_theorem(ctx, super::simp_stats::Origin::Decl { name: h.name, post, inv: false });
            }
            match s {
                Step::Continue(None) => {}
                Step::Done(r) => return Ok(Some(Step::Done(add(self, r)?))),
                Step::Visit(r) => return Ok(Some(Step::Visit(add(self, r)?))),
                Step::Continue(Some(r)) => return Ok(Some(Step::Continue(Some(add(self, r)?)))),
            }
        }
        Ok(None)
    }

    /// `e` without its last `extra` arguments, and those arguments.
    fn peel(&mut self, e: Expr, extra: u32) -> (Expr, Vec<Expr>) {
        let (f, args) = self.m.st_ref().app_args(e);
        let k = args.len() - extra as usize;
        let p = self.m.st().apps(f, &args[..k]);
        (p, args[k..].to_vec())
    }

    /// The Lean `dsimproc`s among `found` ([`simproc_candidates`] of `e`), up to the first that applies (Lean's
    /// `dsimprocCore`), the remaining arguments applied again.
    fn lean_dsimproc(&mut self, ctx: &mut SimpCtx, e: Expr, post: bool, found: Vec<(u32, u32)>) -> R<Option<Step>> {
        for (i, extra) in found {
            let h = ctx.lean_simprocs[i as usize].clone();
            if !h.dsimp || h.native || ctx.erased_simprocs.contains(&h.name) {
                continue;
            }
            let (p, rest) = self.peel(e, extra);
            let add = |me: &mut Self, r: SRes| SRes::same(me.m.st().apps(r.expr, &rest));
            let (on, set) = self.caller_zeta(ctx);
            let zeta = self.m.enter_zeta_delta(on, set);
            let s = self.lean_meta_dsimproc(&h, ctx, p);
            self.m.exit_zeta_delta(zeta);
            let s = s?;
            if !matches!(s, Step::Continue(None)) {
                self.record_simp_theorem(ctx, super::simp_stats::Origin::Decl { name: h.name, post, inv: false });
            }
            match s {
                Step::Continue(None) => {}
                Step::Done(r) => return Ok(Some(Step::Done(add(self, r)))),
                Step::Visit(r) => return Ok(Some(Step::Visit(add(self, r)))),
                Step::Continue(Some(r)) => return Ok(Some(Step::Continue(Some(add(self, r))))),
            }
        }
        Ok(None)
    }

    /// The `dsimproc`s that run before the parts of `e` are simplified, in `dsimp`: `Char.isValue`, and `dreduceIte`
    /// and `dreduceDIte`, which take the branch of a conditional whose condition `simp` settles and whose instance
    /// evaluates to the same.
    fn native_dsimproc_pre(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Option<Step>> {
        if ctx.grind.is_some()
            && let Some(r) = self.grind_dsimproc_pre(ctx, e)?
        {
            return Ok(Some(r));
        }
        let (f, args) = {
            let (f, args) = self.m.st_ref().app_args(e);
            (f, args.to_vec())
        };
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(None) };
        if args.len() == 1 && self.lit_char(e).is_some() && self.native_on(ctx, "Char.isValue", false) {
            return Ok(Some(Step::Done(SRes::same(e))));
        }
        let (ite, dite) = (self.m.k().ite, self.m.k().dite);
        if args.len() != 5 || !((c == ite && self.native_on(ctx, "dreduceIte", false)) || (c == dite && self.native_on(ctx, "dreduceDIte", false))) {
            return Ok(None);
        }
        let (cond, inst, t, el) = (args[1], args[2], args[3], args[4]);
        let rc = self.simp(ctx, cond)?;
        if !self.is_true(rc.expr) && !self.is_false(rc.expr) {
            return Ok(None);
        }
        // `decide` is the first projection of the instance.
        let decidable = self.m.n("Decidable");
        let decide = self.m.st().proj(decidable, 0, inst);
        let value = self.m.with_transparency(T::Default, |m| m.whnf(decide))?;
        let taken = match self.m.st_ref().const_name(value).map(|c| self.m.st_ref().names.display(c).to_string()).as_deref() {
            Some("Bool.true") => true,
            Some("Bool.false") => false,
            _ => return Ok(None),
        };
        let branch = if taken { t } else { el };
        if c == ite {
            return Ok(Some(Step::Visit(SRes::same(branch))));
        }
        // `mkExpectedPropHint (.proj ``Decidable 1 i) c`: the proof the instance holds, at the condition or its negation.
        let proof = self.m.st().proj(decidable, 1, inst);
        let prop = if taken { cond } else { self.mk_const_app("Not", &[], &[cond]) };
        let hint = self.mk_const_app("id", &[crate::level::LevelStore::ZERO], &[prop, proof]);
        let r = self.m.st().app(branch, hint);
        let r = self.m.st().head_beta(r);
        Ok(Some(Step::Visit(SRes::same(r))))
    }

    /// The default simprocs leap-elab implements, by Lean's names.
    fn simproc(&mut self, ctx: &mut SimpCtx, e: Expr, post: bool) -> R<Option<Step>> {
        if ctx.grind.is_some() {
            let r = if post { self.grind_simproc_post(ctx, e)? } else { self.grind_simproc_pre(ctx, e)? };
            if r.is_some() {
                return Ok(r);
            }
        }
        let (f, args) = self.m.st_ref().app_args(e);
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(None) };
        let (ite, dite) = (self.m.k().ite, self.m.k().dite);
        {
            // `reduceIte`, `reduceDIte`: a condition that simplifies to `True` or `False`; on an application with
            // further arguments, the `ite` prefix, the result taking them again (`Step.addExtraArgs`).
            if (c == ite && args.len() >= 5 && self.native_on(ctx, "reduceIte", post)) || (c == dite && args.len() >= 5 && self.native_on(ctx, "reduceDIte", post)) {
                let cond = args[1];
                let rc = self.simp(ctx, cond)?;
                let is_true = self.is_true(rc.expr);
                let is_false = self.is_false(rc.expr);
                if !is_true && !is_false {
                    return Ok(None);
                }
                let us = match self.m.st_ref().get(f) {
                    E::Const(_, us) => self.m.st_ref().lv.list_get(us).to_vec(),
                    _ => unreachable!(),
                };
                let h = self.get_proof(rc)?;
                let (alpha, inst, t, el) = (args[0], args[2], args[3], args[4]);
                let (res, lemma) = if c == ite {
                    if is_true { (t, "ite_eq_left_of_eq_true") } else { (el, "ite_eq_right_of_eq_false") }
                } else {
                    // `dite c t e` is `t h` or `e h`, with `h` from `of_eq_true`/`of_eq_false`.
                    let hp = if is_true { self.mk_const_app("of_eq_true", &[], &[cond, h]) } else { self.mk_const_app("of_eq_false", &[], &[cond, h]) };
                    let br = if is_true { t } else { el };
                    let r = self.m.st().app(br, hp);
                    let r = self.m.st().head_beta(r);
                    (r, if is_true { "dite_eq_left_of_eq_true" } else { "dite_eq_right_of_eq_false" })
                };
                let proof = self.mk_const_app(lemma, &us, &[alpha, cond, inst, t, el, h]);
                let r = args[5..].iter().try_fold(SRes::new(res, Some(proof)), |r, &a| self.congr_fun_res(r, a))?;
                return Ok(Some(Step::Visit(r)));
            }
        }
        if !post {
            if c == self.m.k().eq && args.len() == 3 && self.native_on(ctx, "reduceCtorEq", false)
                && let Some(r) = self.reduce_ctor_eq(e, args[1], args[2])?
            {
                return Ok(Some(Step::Done(r)));
            }
            // `Char.isValue`: a character literal is done; the number in it stays the raw literal it is.
            if args.len() == 1 && self.lit_char(e).is_some() && self.native_on(ctx, "Char.isValue", false) {
                return Ok(Some(Step::Done(SRes::same(e))));
            }
            return Ok(None);
        }
        // The `Nat` and `Int` literal simprocs.
        if let Some(v) = self.lit_dsimproc(ctx, e) {
            return Ok(Some(Step::Done(SRes::same(v))));
        }
        if let Some(r) = self.lit_simproc(ctx, e)? {
            return Ok(Some(Step::Done(r)));
        }
        // Those of `Char` and `String` literals, and of `Nat` on a literal added to a term.
        if let Some(v) = self.text_dsimproc(ctx, e) {
            return Ok(Some(Step::Done(SRes::same(v))));
        }
        if let Some(r) = self.text_simproc(ctx, e)? {
            return Ok(Some(Step::Done(r)));
        }
        if let Some(step) = self.nat_offset_simproc(ctx, e)? {
            return Ok(Some(step));
        }
        if let Some(step) = self.width_literal_dsimproc(ctx, e)? {
            return Ok(Some(step));
        }
        // `USize.reduceToNat`: `USize.toNat n` is `n` for a literal `n < 2^32`.
        if c == self.m.n("USize.toNat") && args.len() == 1 && self.simproc_on(ctx, "USize.reduceToNat")
            && let Some(n) = self.of_nat_value(args[0], "USize")
            && n < 1 << 32
        {
            let r = self.mk_nat_lit_expr(n);
            let nat = self.m.n("Nat");
            let nat = self.m.st().cnst(nat, &[]);
            let inst = self.mk_const_app("instLTNat", &[], &[]);
            let bound = self.mk_nat_lit_expr(1 << 32);
            let lt = self.mk_const_app("LT.lt", &[crate::level::LevelStore::ZERO], &[nat, inst, r, bound]);
            let h = self.decide_proof(lt)?;
            let proof = self.mk_const_app("USize.toNat_ofNat_of_lt_32", &[], &[r, h]);
            return Ok(Some(Step::Done(SRes::new(r, Some(proof)))));
        }
        // `reduceCtorEq`: an equation between applications of different constructors is `False`.
        if c == self.m.k().eq && args.len() == 3 && self.native_on(ctx, "reduceCtorEq", true)
            && let Some(r) = self.reduce_ctor_eq(e, args[1], args[2])?
        {
            return Ok(Some(Step::Done(r)));
        }
        if let Some(v) = self.reduce_ctor_idx(ctx, e) {
            return Ok(Some(Step::Done(SRes::same(v))));
        }
        // `reduceBEq`, `reduceOrd`: by an instance's `@[method_specs]` theorems.
        if args.len() == 4 && c == self.m.n("BEq.beq") && self.simproc_listed(ctx, "reduceBEq") {
            return self.reduce_method(ctx, e, "beq");
        }
        if args.len() == 4 && c == self.m.n("Ord.compare") && self.simproc_listed(ctx, "reduceOrd") {
            return self.reduce_method(ctx, e, "compare");
        }
        Ok(None)
    }

    /// Whether the simproc `n`, not a default one, is given as an argument and not erased.
    fn simproc_listed(&self, ctx: &SimpCtx, n: &str) -> bool {
        let names = &self.m.st_ref().names;
        let on = self.m.opts().simprocs && ctx.listed_simprocs.iter().any(|&x| names.display(x) == n) && ctx.simproc_only.is_none_or(|o| o == n)
            && !ctx.erased_simprocs.iter().any(|&x| names.display(x) == n);
        if on {
            *self.simproc_fired.borrow_mut() = Some(n.to_string());
        }
        on
    }

    /// `reduceCtorIdx`: `T.ctorIdx ps is (T.c …)` is the constructor index of `T.c`.
    fn reduce_ctor_idx(&mut self, ctx: &SimpCtx, e: Expr) -> Option<Expr> {
        if !self.simproc_listed(ctx, "reduceCtorIdx") {
            return None;
        }
        let (f, args) = self.m.st_ref().app_args(e);
        let c = self.m.st_ref().const_name(f)?;
        if self.m.st_ref().names.last_str(c) != Some("ctorIdx") {
            return None;
        }
        let ind = self.m.st_ref().names.prefix(c);
        let Some(crate::env::Kind::Induct { nparams, nindices, .. }) = self.m.find(ind).map(|i| &i.kind) else { return None };
        if args.len() != (nparams + nindices + 1) as usize {
            return None;
        }
        let ctor = self.m.is_constructor_app(*args.last()?)?;
        let Some(crate::env::Kind::Ctor { cidx, .. }) = self.m.find(ctor).map(|i| &i.kind) else { return None };
        let cidx = *cidx;
        Some(self.m.st().nat_lit(cidx as u64))
    }

    /// `Simp.tryTheorem? e thm` of the theorem `proof` stands for.
    pub(super) fn try_theorem_pub(&mut self, ctx: &mut SimpCtx, e: Expr, proof: LocalProof, perm: bool, label: &ThmLabel) -> R<Option<SRes>> {
        self.try_theorem(ctx, e, proof, perm, false, 0, label)
    }

    /// `a = b ↦ False` by `eq_false' (fun h => noConfusion h)` when `a` and `b` are, at instances
    /// transparency, applications of different constructors.
    fn reduce_ctor_eq(&mut self, e: Expr, a: Expr, b: Expr) -> R<Option<SRes>> {
        // `withReducibleAndInstances`, each side by `constructorApp'?`.
        let old = self.m.transparency();
        self.m.set_transparency(T::Instances);
        let r = self.ctor_args(a).and_then(|ac| Ok((ac, self.ctor_args(b)?)));
        self.m.set_transparency(old);
        let (ac, bc) = r?;
        let (Some((ac, _)), Some((bc, _))) = (ac, bc) else { return Ok(None) };
        if ac == bc {
            return Ok(None);
        }
        let fls = self.mk_const_app("False", &[], &[]);
        let saved = self.m.lctx();
        let hn = self.m.n("h");
        let h = self.m.push_local(hn, e, None, BI::Default, false);
        // `withDefault <| mkEqFalse' (… mkNoConfusion …)`.
        let old = self.m.transparency();
        self.m.set_transparency(T::Default);
        let lam = self.mk_no_confusion(fls, h).and_then(|val| self.m.mk_lambda(&[h], val));
        self.m.set_transparency(old);
        self.m.set_lctx(saved);
        let proof = self.mk_const_app("eq_false'", &[], &[e, lam?]);
        // Lean's names drawn for it: `h`'s `FVarId` and `mkAppM`'s metavariable for `eq_false'`'s `{p}`.
        self.m.draw_lean_fresh(2);
        Ok(Some(SRes::new(fls, Some(proof))))
    }

    // Front end.

    /// Lean's `simpTarget`/`simpGoal` on the main goal's target: the goal is closed when it becomes
    /// `True`, replaced otherwise.
    pub fn simp_target(&mut self, ctx: &mut SimpCtx, g: u32) -> R<Option<u32>> {
        let _clock = crate::clock::enter(crate::clock::Work::Simp);
        let d = self.m.mdecl(g);
        let (t, lctx) = (d.ty, d.lctx);
        self.m.set_lctx(lctx);
        let t = self.m.instantiate_mvars(t);
        let r = self.simp_main(ctx, t)?;
        self.apply_simp_to_target(ctx, g, t, r)
    }

    pub(super) fn apply_simp_to_target(&mut self, ctx: &mut SimpCtx, g: u32, t: Expr, r: SRes) -> R<Option<u32>> {
        // `simpTargetCore`: a target simplified to `True` closes the goal, changed or not.
        if ctx.may_close_goal && self.is_true(r.expr) {
            let v = match r.proof {
                Some(h) => self.mk_of_eq_true(h)?,
                None => self.mk_const_app("True.intro", &[], &[]),
            };
            self.m.assign(g, v);
            return Ok(None);
        }
        // `applySimpResultToTarget`: an unchanged target without a proof leaves the goal as it is.
        if self.eqv(ctx, r.expr, t) && r.proof.is_none() {
            return Ok(Some(g));
        }
        let ng = self.new_goal_of(g, r.expr);
        // `replaceTargetEq` and `replaceTargetDefEq` build on the goal's type as stored (`getType`).
        let target = self.m.mdecl(g).ty;
        let u = self.m.get_level(target)?;
        let v = match r.proof {
            // `replaceTargetDefEq`: the new goal under `mkExpectedTypeHint` for the old target.
            None => self.mk_const_app("id", &[u], &[target, ng]),
            Some(h) => self.eq_mpr_hinted(target, r.expr, h, ng)?,
        };
        self.m.assign(g, v);
        Ok(Some(self.mvar_id(ng)))
    }
}

// The `simp` family of tactics.
impl<C: Core> Elab<C> {
    /// Lean's `mkSimpContext` and `elabSimpArgs`: the simp sets (`@[simp]` unless `only`, which
    /// starts from `eq_self` and `iff_self`) and the arguments: lemmas (`←` reversed), definitions to
    /// unfold, simp sets, hypotheses (`*`), erasures (`-x`).
    pub(super) fn simp_ctx(&mut self, only: bool, config: &Syntax, args: &Syntax, kind: super::simp_args::SimpKind, goals: &[u32]) -> R<SimpCtx> {
        let _clock = crate::clock::enter(crate::clock::Work::Simp);
        let simp = self.m.n("simp");
        Ok(self.mk_simp_context(config, only, args, kind, simp, goals)?.ctx)
    }

    /// Lean's `mkSimpContext`: the base simp set (`set` unless `only`, which starts from `eq_self` and `iff_self`)
    /// with the scope's erasures, the arguments (`elabSimpArgs`; `simp_all` erases hypotheses and ignores `*`), and the
    /// Lean simprocs of the call.
    pub(super) fn mk_simp_context(&mut self, config: &Syntax, only: bool, args: &Syntax, kind: super::simp_args::SimpKind,
        set: Name, goals: &[u32]) -> R<super::simp_args::MkSimpContextResult> {
        use super::simp_args::SimpKind;
        let (cfg, user_config) = self.elab_simp_config(config, goals, kind)?;
        let base = (!only).then_some(set);
        let mut ctx = SimpCtx::new(base.into_iter().collect(), cfg);
        ctx.base = base;
        ctx.only_base = only;
        ctx.user_config = user_config;
        // `mkSimpContext`: the default simprocs unless `only`; the `simprocs` option decides when they run.
        ctx.simprocs = !only;
        for set in ctx.sets.clone() {
            self.add_set_state(&mut ctx, set);
        }
        if only {
            for n in ["eq_self", "iff_self"] {
                let c = self.m.n(n);
                self.add_local_thm(&mut ctx, c, false, false, DEFAULT_PRIO)?;
            }
        } else if !self.in_file {
            // Prefix elaboration overlays erasures on the simprocs read from the module environment.
            ctx.erased_simprocs.extend(self.scope.erased_simprocs());
        }
        if ctx.cfg.locals {
            self.add_simp_locals(&mut ctx, kind == SimpKind::DSimp);
        }
        let (mut lean_sets, mut lean_listed) = (Vec::new(), Vec::new());
        if args.nargs() == 0 {
            self.lean_meta_simprocs(&mut ctx, only, &lean_sets, &lean_listed)?;
            return Ok(super::simp_args::MkSimpContextResult { ctx, args: Vec::new() });
        }
        let items: Vec<Syntax> = args.arg(1).args().iter().filter(|a| a.atom_val().is_none()).cloned().collect();
        let simp_all = kind == SimpKind::SimpAll;
        let parsed = self.elab_simp_args(&mut ctx, &items, simp_all, kind, simp_all, &mut lean_sets, &mut lean_listed)?;
        self.lean_meta_simprocs(&mut ctx, only, &lean_sets, &lean_listed)?;
        Ok(super::simp_args::MkSimpContextResult { ctx, args: parsed })
    }

    /// Lean's `elabCDotFunctionAlias?`: for a `·` function, expanded to `fun xs => f args`, the constant `f` when the
    /// arguments are the binders in some order (or `f`'s operands of `binop%`, `binrel%` and their kin, `unop%`).
    pub(super) fn cdot_function_alias(&mut self, stx: &Syntax) -> Option<Name> {
        // `expandCDotArg?`, then `expandMacros`.
        let f = if stx.kind() == self.k.paren {
            let info = self.hygiene_info_of(&stx.arg(0));
            self.expand_cdot(&stx.arg(1), info)
        } else {
            self.expand_cdot(stx, None)
        };
        let Ok(Some(f)) = f else { return None };
        let stx = &self.expand_term_macros(&f).ok()?;
        if stx.kind() != self.k.fun_ || stx.arg(1).kind() != self.k.basic_fun {
            return None;
        }
        let bf = stx.arg(1);
        let binders: Vec<Name> = bf.arg(0).args().iter().filter_map(|b| b.ident_name()).collect();
        if binders.len() != bf.arg(0).nargs() || bf.arg(1).nargs() > 0 {
            return None;
        }
        let body = bf.arg(3);
        let k = body.kind();
        let kk = &self.k;
        let (f, args): (Syntax, Vec<Syntax>) = if k == kk.app {
            (body.arg(0), body.arg(1).args().to_vec())
        } else if [kk.binop, kk.binop_lazy, kk.binrel, kk.binrel_no_prop].contains(&k) || ["Lean.Parser.Term.leftact", "Lean.Parser.Term.rightact"].contains(&self.m.st_ref().names.display(k).as_str()) {
            (body.arg(1), vec![body.arg(2), body.arg(3)])
        } else if k == kk.unop {
            (body.arg(1), vec![body.arg(2)])
        } else {
            return None;
        };
        let arg_names: Vec<Name> = args.iter().filter_map(|a| a.ident_name()).collect();
        if arg_names.len() != args.len() || arg_names.len() != binders.len() || !binders.iter().all(|b| arg_names.contains(b)) {
            return None;
        }
        let n = f.ident_name()?;
        let cs = self.resolve_name(n, f.pre(), &[]).ok()?;
        match cs.as_slice() {
            [(e, fs)] if fs.is_empty() => self.m.st_ref().const_name(*e),
            _ => None,
        }
    }

    /// What simp set `set` brings to `ctx` besides its theorems: the declarations it unfolds (Lean's
    /// `SimpTheorems.toUnfold`, `@[simp]` on a definition), those of inactive scopes left out, and when it is the
    /// call's first theorem set, the module's erasures from it (`attribute [-simp]`, in its `erased`).
    pub(crate) fn add_set_state(&mut self, ctx: &mut SimpCtx, set: Name) {
        let Some(s) = self.m.simp_set(set) else { return };
        let active = &self.scope.active;
        ctx.unfold.extend(s.unfold().filter(|&(_, scope)| scope.is_none_or(|ns| active.contains(&ns))).map(|(n, _)| n));
        if ctx.base == Some(set) {
            ctx.erased.extend(s.erasures().map(|(n, inv)| super::simp_stats::OriginId::Decl(n, inv)));
        }
    }

    pub(super) fn add_local_thm_pub(&mut self, ctx: &mut SimpCtx, c: Name) -> R<()> {
        self.add_local_thm(ctx, c, false, false, DEFAULT_PRIO)
    }

    /// `add_local_thm` of each declaration of `decls` (name, `←`, post, priority), as its own origin. Into a context
    /// without local theorems, the resulting index is cached by `decls` (Lean code's simp calls give the same
    /// additions to a base set call after call) while the constants' theorems it was made of stay in
    /// `simp_const_thms` and the auxiliary lemmas of their preprocessed forms are still the ones `mkAuxLemma` gives
    /// (the module's, in the same private or public context).
    pub(crate) fn add_local_thms(&mut self, ctx: &mut SimpCtx, decls: &[(Name, bool, bool, u32)]) -> R<()> {
        self.sync_simp_reducibility();
        let fresh = ctx.local.is_empty();
        let private = !(self.module_file && self.exporting());
        let current = self.current_found();
        if fresh
            && let Some(b) = self.simp_local_blocks.get(decls)
            && b.private == private
            && decls.iter().zip(&b.consts).all(|(&(c, inv, _, _), t)| {
                self.simp_const_thms.get(&(c, inv)).is_some_and(|(t2, found)| std::sync::Arc::ptr_eq(t, t2) && self.const_thms_readable(found, &current))
                    || self.simp_const_thms_decl.get(&(c, inv)).is_some_and(|t2| std::sync::Arc::ptr_eq(t, t2))
            })
            && b.aux.iter().all(|&n| self.module_aux_lemmas.iter().any(|l| l.name == n) && self.m.find(n).is_some())
        {
            ctx.local = b.local.clone();
            ctx.overlay_version += 1;
            ctx.local_pre = b.pre.clone();
            ctx.local_post = b.post.clone();
            for &(c, inv, post, _) in decls {
                self.note_added_origin(ctx, &super::simp_stats::Origin::Decl { name: c, post, inv });
            }
            return Ok(());
        }
        for &(c, inv, post, prio) in decls {
            self.add_local_thm(ctx, c, inv, !post, prio)?;
        }
        if !fresh {
            return Ok(());
        }
        let mut consts = Vec::with_capacity(decls.len());
        for &(c, inv, _, _) in decls {
            match self.simp_const_thms.get(&(c, inv)).map(|(t, _)| t).or_else(|| self.simp_const_thms_decl.get(&(c, inv))) {
                Some(t) => consts.push(t.clone()),
                None => return Ok(()),
            }
        }
        let names: FxHashSet<Name> = decls.iter().map(|d| d.0).collect();
        let aux: Vec<Name> = ctx.local.iter().filter_map(|l| match l.proof {
            LocalProof::Const(n) if !names.contains(&n) => Some(n),
            _ => None,
        }).collect();
        if self.simp_local_blocks.len() >= 256 {
            self.simp_local_blocks.clear();
        }
        let block = LocalBlock { consts, aux, private, local: ctx.local.clone(), pre: ctx.local_pre.clone(), post: ctx.local_post.clone() };
        self.simp_local_blocks.insert(decls.to_vec(), block);
        Ok(())
    }

    /// The theorems of constant `c` (in direction `inv`) this declaration may read: shared ones, or its own.
    fn cached_const_thms(&mut self, c: Name, inv: bool) -> Option<std::sync::Arc<Vec<ConstThm>>> {
        self.sync_simp_reducibility();
        let current = self.current_found();
        match self.simp_const_thms.get(&(c, inv)) {
            Some((t, found)) if self.const_thms_readable(found, &current) => Some(t.clone()),
            _ => self.simp_const_thms_decl.get(&(c, inv)).cloned(),
        }
    }

    /// The record a result computed now would be shared under (`None` when this declaration looked up the hidden
    /// target outside one).
    fn current_found(&mut self) -> Option<crate::meta::Found> {
        let mark = self.m.shared_begin();
        self.m.shared_end(mark)
    }

    /// Whether a constant's theorems shared under `found` may be used: the ones this declaration made (`current`),
    /// which depend on the constant's type only, or ones of another declaration that looked up no constant hidden
    /// here. Their computation read no auxiliary declaration of the declaration that made them (it would not have
    /// shared them), so one that declaration read later does not matter.
    fn const_thms_readable(&self, found: &crate::meta::Found, current: &Option<crate::meta::Found>) -> bool {
        current.as_ref().is_some_and(|c| std::sync::Arc::ptr_eq(c, found)) || self.m.shared_readable_without_aux(found)
    }

    /// The theorems of constant `c` added to `ctx` (`uneraseSimpEntry`, `addSimpEntry`).
    pub(crate) fn add_local_thm(&mut self, ctx: &mut SimpCtx, c: Name, inv: bool, pre: bool, prio: u32) -> R<()> {
        for thm in self.mk_simp_theorems_from_const(c, !pre, inv, prio)? {
            self.apply_simp_entry(ctx, super::simp_args::SimpEntry::Thm(thm));
        }
        Ok(())
    }

    /// Lean's `mkSimpTheoremsFromConst c post inv prio`: the theorems of constant `c`, of origin `.decl c post inv`.
    pub(crate) fn mk_simp_theorems_from_const(&mut self, c: Name, post: bool, inv: bool, prio: u32) -> R<Vec<LocalThm>> {
        let origin = super::simp_stats::Origin::Decl { name: c, post, inv };
        // A constant's theorems depend on the environment only, so they are shared with later declarations.
        let thms = match self.cached_const_thms(c, inv) {
            Some(t) => t,
            None => {
                let mark = self.m.shared_begin();
                let t = self.const_thms(c, inv);
                let found = self.m.shared_end(mark);
                let t = std::sync::Arc::new(t?);
                if let Some(found) = found {
                    self.simp_const_thms.insert((c, inv), (t.clone(), found));
                } else {
                    self.simp_const_thms_decl.insert((c, inv), t.clone());
                }
                t
            }
        };
        // Lean's `mkSimpTheoremFromConst`: a preprocessed form is an auxiliary lemma `_simp_i` of the declaration.
        let tagged = self.m.info().defeq.contains(&c);
        let aux = if thms.iter().any(|(p, _, _)| matches!(p, LocalProof::ConstPre(..))) { self.simp_aux_lemmas(c, inv, tagged)? } else { Vec::new() };
        let mut out = Vec::with_capacity(thms.len());
        for (proof, keys, perm) in thms.iter() {
            let proof = match *proof {
                LocalProof::ConstPre(_, j, _) => LocalProof::Const(aux[j as usize]),
                p => p,
            };
            // Lean's `isRflTheorem`: the theorem's `@[defeq]` tag.
            let rfl = match proof {
                LocalProof::Const(n) => self.m.info().defeq.contains(&n),
                _ => false,
            };
            if let LocalProof::Const(n) = proof
                && rfl && self.m.opts().simp_rfl_check_transparency
            {
                self.check_const_simp_rfl(c, n)?;
            }
            out.push(LocalThm { proof, post, perm: *perm, rfl, backward_rfl: false, origin: origin.clone(), keys: keys.clone(), prio });
        }
        Ok(out)
    }

    /// The auxiliary lemmas `mkSimpTheoremFromConst` makes of `c`'s preprocessed forms: over `c`'s universe
    /// parameters, `@[defeq]` for the `←` form of a `defeq` theorem or as `inferDefEqAttr` gives it.
    fn simp_aux_lemmas(&mut self, c: Name, inv: bool, tagged: bool) -> R<Vec<Name>> {
        let lparams = self.m.find(c).expect("a simp argument's constant").lparams.clone();
        let us: Vec<Level> = lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let val = self.m.st().cnst(c, &us);
        let mut out = Vec::new();
        for (p, t) in self.preprocess(val, inv, true)? {
            let t = self.m.instantiate_mvars(t);
            out.push(self.mk_aux_lemma_kind(lparams.clone(), t, p, "_simp", true, true, inv && tagged)?);
        }
        Ok(out)
    }

    /// The theorems `preprocess` makes of the constant `c`, with their keys and whether they are permutations.
    pub(super) fn const_thms(&mut self, c: Name, inv: bool) -> R<Vec<ConstThm>> {
        let s = self.m.save();
        let saved_level_depth = self.m.enter_depth();
        let val = self.const_fresh_levels(c);
        let ps = self.preprocess(val, inv, true);
        // Lean's `shouldPreprocess`: a statement concluding in an equation is the constant itself.
        let eq = self.m.infer(val).and_then(|t| self.should_preprocess(t)).map(|p| !p);
        self.m.exit_depth(saved_level_depth);
        self.m.restore(s);
        let ps = ps?;
        let plain = !inv && eq?;
        // The path is computed in the current environment, including reducibility attributes installed after the
        // theorem was declared.  The type of a library's theorem has lost its `no_index` annotations, though (the
        // kernel export drops them): for one that had any the host recorded the keys.
        let recorded = self.m.info().no_index_keys.get(&(c, inv));
        if recorded.as_ref().is_some_and(|keys| keys.len() != ps.len()) {
            return Err(super::lean_meta::unsupported("a theorem with `no_index` whose keys were recorded otherwise"));
        }
        let mut out = Vec::new();
        for i in 0..ps.len() {
            let proof = if plain { LocalProof::Const(c) } else { LocalProof::ConstPre(c, i as u32, inv) };
            if let Some((mut keys, perm)) = self.local_proof_keys_val(proof)? {
                if let Some(recorded) = &recorded {
                    keys.clone_from(&recorded[i]);
                }
                out.push((proof, keys, perm));
            }
        }
        Ok(out)
    }

    /// The keys of a local theorem, its proof instantiated in a fresh metavariable depth.
    fn local_proof_keys_val(&mut self, p: LocalProof) -> R<Option<(Vec<crate::meta::discr::Key>, bool)>> {
        let s = self.m.save();
        let saved_level_depth = self.m.enter_depth();
        let r = self.local_proof(p).and_then(|v| self.thm_keys(v, SimpCfg::global_index(), FxHashSet::default(), false));
        self.m.exit_depth(saved_level_depth);
        self.m.restore(s);
        r
    }

    /// Lean's `abstractMVars` on a simp term argument: its unassigned metavariables become the
    /// binders of `fun xs => e`, each after those its type mentions, and its universe metavariables
    /// the universe parameters returned.
    pub(super) fn abstract_term_mvars(&mut self, e: Expr) -> R<(Expr, Levels)> {
        let e = self.abstract_expr_mvars(e)?;
        let mut lms = Vec::new();
        self.collect_level_mvars(e, &mut lms, &mut FxHashSet::default());
        let mut map: FxHashMap<u32, Level> = FxHashMap::default();
        for &m in &lms {
            let n = self.m.fresh_name("u");
            map.insert(m, self.m.st().lv.param(n));
        }
        let e = if map.is_empty() {
            e
        } else {
            self.m.st().replace(e, &mut |st, sub, _| {
                if !st.ex.has_lmvar(sub) {
                    return Some(sub);
                }
                match st.get(sub) {
                    E::Sort(l) => {
                        let l = subst_level_mvars(&mut st.lv, l, &map);
                        Some(st.sort(l))
                    }
                    E::Const(c, us) => {
                        let us: Vec<Level> = st.lv.list_get(us).to_vec();
                        let us: Vec<Level> = us.into_iter().map(|u| subst_level_mvars(&mut st.lv, u, &map)).collect();
                        Some(st.cnst(c, &us))
                    }
                    _ => None,
                }
            })
        };
        let ps: Vec<Level> = lms.iter().map(|m| map[m]).collect();
        Ok((e, self.m.st().lv.list(&ps)))
    }

    /// Lean's `abstractMVars`: the unassigned metavariables of `e` as the binders of `fun xs => e`, each after
    /// those its type mentions; `e` itself when there are none.
    pub(super) fn abstract_expr_mvars(&mut self, e: Expr) -> R<Expr> {
        let saved = self.m.lctx();
        let (body, _, xs) = self.mvars_to_locals(e)?;
        let xs: Vec<Expr> = xs.into_iter().map(|x| self.m.st().fvar(x)).collect();
        let r = self.m.mk_lambda(&xs, body);
        self.m.set_lctx(saved);
        r
    }

    /// `e` with its unassigned metavariables, which are returned, replaced by new variables of the local context.
    pub(super) fn mvars_to_locals(&mut self, e: Expr) -> R<(Expr, Vec<Expr>, Vec<u32>)> {
        let e = self.m.instantiate_mvars(e);
        let ms = self.occurring_mvars(e);
        if ms.is_empty() {
            return Ok((e, Vec::new(), Vec::new()));
        }
        let mut map: FxHashMap<u32, Expr> = FxHashMap::default();
        let (mut xs, mut mvars) = (Vec::new(), Vec::new());
        let mut todo: Vec<(u32, bool)> = ms.iter().rev().map(|&m| (m, false)).collect();
        while let Some((m, ready)) = todo.pop() {
            if map.contains_key(&m) {
                continue;
            }
            let ty = self.m.mdecl(m).ty;
            let ty = self.m.instantiate_mvars(ty);
            if !ready {
                todo.push((m, true));
                for d in self.occurring_mvars(ty).into_iter().rev() {
                    if !map.contains_key(&d) {
                        todo.push((d, false));
                    }
                }
                continue;
            }
            let ty = self.replace_mvars(ty, &map);
            // `AbstractMVars`: the metavariable's user name, else `x` with the number of variables so far.
            let user = self.m.mdecl(m).user_name;
            let xn = if user.is_anon() { self.m.n(&format!("x_{}", xs.len())) } else { user };
            let x = self.m.push_local(xn, ty, None, BI::Default, false);
            map.insert(m, x);
            let E::FVar(x) = self.m.st_ref().get(x) else { unreachable!("a variable") };
            xs.push(x);
            mvars.push(self.m.st().mvar(m));
        }
        Ok((self.replace_mvars(e, &map), mvars, xs))
    }

    /// The metavariables occurring in the instantiated `e`, left to right. A delayed-assigned one whose pending
    /// value is not complete occurs as itself: `AbstractMVars` abstracts it rather than what it waits for.
    fn occurring_mvars(&mut self, e: Expr) -> Vec<u32> {
        let e = self.m.instantiate_mvars(e);
        let st = self.m.st_ref();
        let (mut out, mut seen, mut todo) = (Vec::new(), FxHashSet::default(), vec![e]);
        while let Some(x) = todo.pop() {
            if !st.has_mvar(x) || !seen.insert(x) {
                continue;
            }
            match st.get(x) {
                E::MVar(m) => {
                    if !out.contains(&m) {
                        out.push(m);
                    }
                }
                E::App(f, a) => todo.extend([a, f]),
                E::Pi(_, _, t, b) | E::Lam(_, _, t, b) => todo.extend([b, t]),
                E::Let(_, t, v, b, _) => todo.extend([b, v, t]),
                E::Proj(_, _, y) | E::MData(_, y) => todo.push(y),
                _ => {}
            }
        }
        out
    }

    /// `withParent`: `f` with `e` as the term whose parts simp visits.
    fn with_parent<T>(&mut self, ctx: &mut SimpCtx, e: Expr, f: impl FnOnce(&mut Self, &mut SimpCtx) -> R<T>) -> R<T> {
        let outer = ctx.parent.replace(e);
        let r = f(self, ctx);
        ctx.parent = outer;
        r
    }

    /// `e` with the metavariables of `map` replaced.
    fn replace_mvars(&mut self, e: Expr, map: &FxHashMap<u32, Expr>) -> Expr {
        let ids: FxHashMap<Expr, Expr> = map.iter().map(|(&m, &x)| (self.m.st().mvar(m), x)).collect();
        self.m.st().replace(e, &mut |st, sub, _| match st.get(sub) {
            E::MVar(_) => ids.get(&sub).copied(),
            _ => None,
        })
    }

    fn add_hyp_thm(&mut self, ctx: &mut SimpCtx, h: Expr, inv: bool, pre: bool) -> R<()> {
        let origin = match self.m.st_ref().get(h) {
            E::FVar(x) => super::simp_stats::Origin::Fvar(x),
            _ => super::simp_stats::Origin::Other(Name::ANON),
        };
        self.add_hyp_thm_as(ctx, h, inv, pre, origin, DEFAULT_PRIO)
    }

    /// A hypothesis `h` as a simp lemma, left to right, post.
    pub(crate) fn add_hyp_thm_pub(&mut self, ctx: &mut SimpCtx, h: Expr) -> R<()> {
        self.add_hyp_thm(ctx, h, false, false)
    }

    pub(crate) fn add_hyp_thm_as(&mut self, ctx: &mut SimpCtx, h: Expr, inv: bool, pre: bool, origin: super::simp_stats::Origin, prio: u32) -> R<()> {
        let ps = self.m.st().lv.list(&[]);
        self.add_term_thm(ctx, h, ps, inv, pre, origin, prio)
    }

    /// The theorems of the term `h` over the universe parameters `ps` added to `ctx`.
    fn add_term_thm(&mut self, ctx: &mut SimpCtx, h: Expr, ps: Levels, inv: bool, pre: bool, origin: super::simp_stats::Origin, prio: u32) -> R<()> {
        for thm in self.mk_simp_theorems_from_expr(ctx, origin, h, ps, !pre, inv, prio)? {
            self.apply_simp_entry(ctx, super::simp_args::SimpEntry::Thm(thm));
        }
        Ok(())
    }

    /// Lean's `mkSimpTheoremFromExpr origin ps h inv`: the theorems of the term `h` over the universe parameters `ps`,
    /// indexed under `ctx`'s index configuration. A constant (`@thm`, its universes abstracted) is the declaration's
    /// theorems (`mkSimpTheoremFromConst`), of the declaration's origin.
    pub(crate) fn mk_simp_theorems_from_expr(&mut self, ctx: &SimpCtx, origin: super::simp_stats::Origin, h: Expr, ps: Levels, post: bool, inv: bool, prio: u32) -> R<Vec<LocalThm>> {
        if let E::Const(c, _) = self.m.st_ref().get(h) {
            return self.mk_simp_theorems_from_const(c, post, inv, prio);
        }
        let mut out = Vec::new();
        // `withConfigWithKey config`: the statements come from `ctx`'s index configuration, which unfolds a let-variable
        // only with `zetaDelta` or when the arguments name it, so that a hypothesis `p x` about a let-bound `p` rewrites
        // the occurrences of `p x`.
        let delta = self.m.enter_zeta_delta(ctx.cfg.zeta_delta, ctx.index_zeta_set.clone());
        let preprocessed = self.preprocess(h, inv, false);
        self.m.exit_zeta_delta(delta);
        for (p, _) in preprocessed? {
            let Some((keys, perm)) = self.thm_keys(p, ctx.cfg, ctx.index_zeta_set.clone(), true)? else { continue };
            // `mkSimpTheoremCore`'s `isRflProof` and `isBackwardRflProof`.
            let ty = self.m.infer(p)?;
            let rfl = self.is_rfl_proof(ty, p, false);
            let backward_rfl = self.is_rfl_proof(ty, p, true);
            if rfl && self.m.opts().simp_rfl_check_transparency {
                let name = match origin {
                    super::simp_stats::Origin::Decl { name, .. }
                    | super::simp_stats::Origin::Stx { id: name, .. }
                    | super::simp_stats::Origin::Other(name) => name,
                    super::simp_stats::Origin::Fvar(x) => self.lean_simp_fvar_name(x),
                };
                self.check_simp_rfl(name, ty, ctx.cfg, ctx.index_zeta_set.clone())?;
            }
            out.push(LocalThm { proof: LocalProof::Term(p, ps), post, perm, rfl, backward_rfl, origin: origin.clone(), keys, prio });
        }
        Ok(out)
    }

    pub(super) fn check_const_simp_rfl(&mut self, origin: Name, proof: Name) -> R<()> {
        let ty = self.m.find(proof).expect("the simp theorem").ty;
        let cfg = SimpCfg { proj: false, ..SimpCfg::global_index() };
        if origin == proof {
            self.with_exporting(false, |me| me.check_simp_rfl(origin, ty, cfg, FxHashSet::default()))
        } else {
            self.check_simp_rfl(origin, ty, cfg, FxHashSet::default())
        }
    }

    /// `mkSimpTheoremCore` checks tagged reflexivity lemmas at implicit transparency with projection reduction.
    fn check_simp_rfl(&mut self, origin: Name, ty: Expr, cfg: SimpCfg, zeta_set: FxHashSet<u32>) -> R<()> {
        use crate::meta::msg_data::MsgData;

        let lctx = self.m.lctx();
        let zeta = self.m.enter_zeta_delta(cfg.zeta_delta, zeta_set);
        let result = self.with_simp_reductions(cfg, false, |me| {
            let ty = me.m.instantiate_mvars(ty);
            let (_, conclusion) = me.m.forall_telescope_reducing(ty)?;
            let (head, args) = me.m.st_ref().app_args(conclusion);
            let name = me.m.st_ref().const_name(head);
            let eq = me.m.k().eq;
            let iff = me.m.n("Iff");
            let (lhs, rhs) = match args.as_slice() {
                [_, lhs, rhs] if name == Some(eq) => (*lhs, *rhs),
                [lhs, rhs] if name == Some(iff) => (*lhs, *rhs),
                _ => {
                    let msg = me.msg(crate::md![
                        "'", MsgData::Name(origin), "' is a 'rfl' simp theorem, unexpected resulting type",
                        MsgData::indent_expr(conclusion),
                    ]);
                    let reference = me.get_ref().clone();
                    return me.log_at(&reference, super::log::Severity::Warning, msg);
                }
            };
            me.m.cfg_mut().proj_none = false;
            if me.m.with_transparency(T::Implicit, |m| m.is_def_eq(lhs, rhs))? {
                return Ok(());
            }
            let msg = me.msg(crate::md![
                "`", MsgData::Name(origin), "` is a `[defeq]` simp theorem, but its left-hand side",
                MsgData::indent_expr(lhs),
                "\nis not definitionally equal to the right-hand side",
                MsgData::indent_expr(rhs),
                "\nat `.implicit` transparency. Possible solutions:\n1- use `(rfl)` as the proof\n\
                 2- mark constants occurring in the lhs and rhs as `[implicit_reducible]`",
            ]);
            let reference = me.get_ref().clone();
            me.log_at(&reference, super::log::Severity::Warning, msg)
        });
        self.m.exit_zeta_delta(zeta);
        self.m.set_lctx(lctx);
        result
    }

    /// The discrimination tree path of an equation's left side under its index configuration and unfolded lets.
    pub(super) fn thm_keys(&mut self, val: Expr, cfg: SimpCfg, zeta_set: FxHashSet<u32>, no_index_at_args: bool) -> R<Option<(Vec<crate::meta::discr::Key>, bool)>> {
        let p = self.m.point();
        let saved_level_depth = self.m.enter_depth();
        let r = (|| {
            let t = self.m.infer(val)?;
            let t = self.m.instantiate_mvars(t);
            let n = self.expected_num_args(t)?.0;
            let (_, _, ty) = self.meta_telescope(t, n)?;
            let ty = self.m.whnf(ty)?;
            let Some((_, lhs, rhs, _)) = self.eq_parts(ty)? else { return Ok(None) };
            let lhs = self.m.instantiate_mvars(lhs);
            let rhs = self.m.instantiate_mvars(rhs);
            let perm = self.is_perm(lhs, rhs, &mut FxHashMap::default());
            let keys = self.with_simp_reductions(cfg, true, |me| {
                me.m.with_zeta_delta(cfg.zeta_delta, zeta_set, |m| m.dt_path(lhs, no_index_at_args))
            })?;
            if self.trace_simp {
                eprintln!("  keys of {}: {:?}", self.show(lhs), keys);
            }
            Ok(Some((keys, perm)))
        })();
        self.m.exit_depth(saved_level_depth);
        // `mkSimpTheoremKeys`'s depth scope preserves the zeta-delta reductions observed during indexing.
        if r.is_ok() {
            self.m.restore_point_preserving_zeta(p);
        } else {
            self.m.restore_point(p);
        }
        r
    }

    /// Lean's `isPerm`: the two sides are equal up to a renaming of metavariables.
    fn is_perm(&mut self, a: Expr, b: Expr, map: &mut FxHashMap<u32, u32>) -> bool {
        let st = self.m.st_ref();
        match (st.get(a), st.get(b)) {
            (E::App(f1, a1), E::App(f2, a2)) => self.is_perm(f1, f2, map) && self.is_perm(a1, a2, map),
            (E::MVar(x), E::MVar(y)) => match map.get(&x) {
                Some(&z) => z == y,
                None => {
                    map.insert(x, y);
                    true
                }
            },
            (E::Pi(_, _, d1, b1), E::Pi(_, _, d2, b2)) | (E::Lam(_, _, d1, b1), E::Lam(_, _, d2, b2)) => self.is_perm(d1, d2, map) && self.is_perm(b1, b2, map),
            (E::Proj(_, i, x), E::Proj(_, j, y)) => i == j && self.is_perm(x, y, map),
            (E::MData(_, x), _) => self.is_perm(x, b, map),
            (_, E::MData(_, y)) => self.is_perm(a, y, map),
            _ => a == b,
        }
    }

    /// Lean's `withLoopChecking`: test each explicit theorem's right-hand side with fresh simp state.
    fn with_simp_loop_check<T>(
        &mut self,
        ctx: &mut SimpCtx,
        args: &[(Syntax, super::simp_args::SimpArgResult)],
        run: impl FnOnce(&mut Self, &mut SimpCtx) -> R<T>,
    ) -> R<T> {
        use super::simp_args::{SimpArgResult, SimpEntry};
        let thms = args.iter().flat_map(|(reference, arg)| {
            let entries = match arg {
                SimpArgResult::AddEntries(entries) => entries.as_slice(),
                _ => &[],
            };
            entries.iter().filter_map(move |entry| match entry {
                SimpEntry::Thm(thm) => Some((reference, thm)),
                SimpEntry::ToUnfold(_) => None,
            })
        });
        if ctx.cfg.single_pass || thms.clone().next().is_none() {
            return run(self, ctx);
        }
        let mut probe = ctx.clone();
        // Loop protection always uses the default methods, without the tactic's discharger.
        probe.disch = None;
        let lctx = self.m.lctx();
        let result = run(self, ctx);
        // `withLoopChecking`: `e.isMaxRecDepth || e.toMessageData.hasTag (· = `nested.runtime.maxRecDepth)`.
        let forced = match result.as_ref().err() {
            Some(ex) if ex.runtime_kind() == Some(crate::meta::RuntimeLimit::RecDepth) => true,
            Some(ex) => match ex.error_msg() {
                Some(msg) => self.message_has_tag(msg, "nested.runtime.maxRecDepth")?,
                None => false,
            },
            None => false,
        };
        if crate::stack::exceeded() || (!forced && (result.is_err() || !self.simp_loop_linter_enabled()?)) {
            return result;
        }
        let current = self.m.lctx();
        self.m.set_lctx(lctx);
        let checked = (|| {
            for (reference, thm) in thms {
                self.with_ref(reference, |me| me.check_simp_theorem_loop(&mut probe, thm, forced))?;
            }
            Ok(())
        })();
        self.m.set_lctx(current);
        checked.and(result)
    }

    fn check_simp_theorem_loop(&mut self, ctx: &mut SimpCtx, thm: &LocalThm, forced: bool) -> R<()> {
        if matches!(thm.proof, LocalProof::Term(e, _) if self.m.st_ref().has_fvar(e)) {
            return Ok(());
        }
        let saved = self.m.save();
        let lctx = self.m.lctx();
        let result = (|| {
            let proof = self.local_proof(thm.proof)?;
            let ty = self.m.infer(proof)?;
            let (_, ty) = self.m.forall_telescope_reducing(ty)?;
            let ty = self.m.whnf_r(ty)?;
            let E::App(_, rhs) = self.m.st_ref().get(ty) else {
                return err("simp theorem is missing its right-hand side");
            };
            ctx.steps = 0;
            ctx.stats = Default::default();
            ctx.cache.clear();
            ctx.dsimp_cache.clear();
            ctx.alpha_keys.clear();
            let telescope = self.m.lctx();
            if let Err(ex) = self.simp(ctx, rhs) {
                self.m.set_lctx(telescope);
                if crate::stack::exceeded() {
                    return Err(ex);
                }
                // `tryCatchRuntimeEx`: a runtime limit is the loop's sign too; an interrupt goes on.
                let ex = ex.catch_runtime()?.report().raise();
                let used = ctx.stats.used.to_array();
                self.warn_simp_loop(&thm.origin, &used, forced, &ex)?;
            }
            Ok(())
        })();
        self.m.restore(saved);
        self.m.set_lctx(lctx);
        result
    }

    /// `simp … at loc` on the main goal (Lean's `simpLocation`).
    pub(super) fn tac_simp(&mut self, stx: &Syntax, goals: &mut Vec<u32>) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        let only = stx.arg(3).nargs() > 0;
        let simp = self.m.n("simp");
        let super::simp_args::MkSimpContextResult { mut ctx, args } = self.mk_simp_context(&stx.arg(1), only, &stx.arg(4), super::simp_args::SimpKind::Simp, simp, goals)?;
        if ctx.cfg.suggestions {
            return err("+suggestions requires using simp? instead of simp");
        }
        ctx.disch = self.discharger(&stx.arg(2));
        let loc = stx.arg(5);
        let stats = self.with_simp_loop_check(&mut ctx, &args, |me, ctx| me.simp_location(ctx, &loc, goals))?;
        if self.m.opts().simp_trace {
            self.trace_simp_call(stx, &stats.used)?;
        } else if self.unused_simp_args_linter() {
            self.warn_unused_simp_args(stx, &args, &stats.used);
        }
        self.report_simp_diag(&stats.diag)
    }

    /// Lean's `simpLocation`: `simpGoal` on the main goal at the location's hypotheses (at `*`, the nondependent
    /// propositional ones) and its target; the main goal replaced by the result. The run's statistics.
    pub(crate) fn simp_location(&mut self, ctx: &mut SimpCtx, loc: &Syntax, goals: &mut Vec<u32>) -> R<super::simp_stats::SimpStats> {
        let _clock = crate::clock::enter(crate::clock::Work::Simp);
        let g = self.main_goal_pub(goals)?;
        let (hyps, target) = self.simp_location_targets(&self.expand_location(loc), g)?;
        let (r, stats) = self.with_goal_type_check_note(g, |me| me.simp_goal(ctx, g, target, &hyps, Default::default()))?;
        match r {
            Some((_, ng)) => goals[0] = ng,
            None => { goals.remove(0); }
        }
        Ok(stats)
    }

    /// `withInstancesTypeCheckNote`: on failure check the original goal lazily in its own local context.
    fn with_goal_type_check_note<T>(&mut self, g: u32, run: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let goal = self.m.mdecl(g);
        let (target, lctx) = (goal.ty, goal.lctx);
        match run(self) {
            Err(ex) if ex.is_error() => {
                let Ok(msg) = ex.into_error() else { unreachable!("an error") };
                let outer = self.m.lctx();
                self.m.set_lctx(lctx);
                let msg = self.with_rewrite_diagnostic(msg, "Leap.withInstancesNote", &[target]);
                self.m.set_lctx(outer);
                Err(Ex::error(msg))
            }
            result => result,
        }
    }

    /// Lean's `simpGoal`: the hypotheses `hyps` and (when `target`) the target of `g` simplified, the statistics
    /// `stats` extended. `None` when the goal closed, else the hypotheses asserted anew and the new goal.
    pub(crate) fn simp_goal(&mut self, ctx: &mut SimpCtx, g: u32, target: bool, hyps: &[u32], stats: super::simp_stats::SimpStats)
        -> R<(Option<(Vec<u32>, u32)>, super::simp_stats::SimpStats)> {
        let _clock = crate::clock::enter(crate::clock::Work::Simp);
        ctx.stats = stats;
        let r = self.simp_goal_core(ctx, g, hyps, target);
        let stats = std::mem::take(&mut ctx.stats);
        Ok((r?, stats))
    }

    fn simp_goal_core(&mut self, ctx: &mut SimpCtx, g: u32, hyps: &[u32], target: bool) -> R<Option<(Vec<u32>, u32)>> {
        let lctx = self.m.mdecl(g).lctx;
        // Every hypothesis simplified in `g`'s context; one with a proof asserted afterwards (`assertHypotheses`, the
        // old ones cleared by `tryClearMany`), one without replaced in place (`replaceLocalDeclDefEq`), here by new
        // variables, `sub` mapping `g`'s variables to `cur`'s.
        let mut cur = g;
        let mut asserted = Vec::new();
        let mut sub = super::goal::FVarSubst::default();
        let mut to_assert: Vec<(Name, Expr, Expr)> = Vec::new();
        let mut replaced = Vec::new();
        for &x in hyps {
            self.m.set_lctx(lctx);
            let name = self.m.local_name(lctx, x);
            let ty = self.m.fdecl(x).ty;
            let ty = self.m.instantiate_mvars(ty);
            // A hypothesis is simplified without itself as a theorem (`eraseTheorem (.fvar fvarId)`).
            let fresh = ctx.erased.insert(super::simp_stats::OriginId::Fvar(x));
            ctx.overlay_version += 1;
            let r = self.simp_main(ctx, ty);
            if fresh {
                ctx.erased.remove(&super::simp_stats::OriginId::Fvar(x));
            }
            ctx.overlay_version += 1;
            let r = r?;
            let xe = self.m.st().fvar(x);
            match r.proof {
                Some(p) => {
                    let u = self.m.get_level(ty)?;
                    let hv = self.mk_const_app("Eq.mp", &[u], &[ty, r.expr, p, xe]);
                    if ctx.may_close_goal && self.is_false(r.expr) {
                        self.close_false(cur, &sub, hv)?;
                        return Ok(None);
                    }
                    to_assert.push((name, r.expr, hv));
                }
                None => {
                    if self.is_false(r.expr) {
                        self.close_false(cur, &sub, xe)?;
                        return Ok(None);
                    }
                    let x2 = self.fsub_apply(&sub, xe);
                    let x2 = self.m.fvar_id(x2);
                    let t = self.m.instantiate_mvars(r.expr);
                    let t = self.fsub_apply(&sub, t);
                    // `replaceLocalDeclDefEq`'s `Expr.equal`.
                    let old = self.m.fdecl(x2).ty;
                    if !self.m.st_ref().expr_equal(t, old, true) {
                        self.goal_type(cur);
                        let (s2, g2) = self.replace_local_defeq(cur, x2, t)?;
                        for v in sub.values_mut() {
                            *v = self.fsub_apply(&s2, *v);
                        }
                        // A local theorem proved by a replaced hypothesis is that hypothesis in Lean, the same
                        // `FVarId` with its new type: its proof is the new variable here (its keys stay).
                        for i in 0..ctx.local.len() {
                            if let LocalProof::Term(e, ps) = ctx.local[i].proof {
                                let e2 = self.fsub_apply(&s2, e);
                                if e2 != e {
                                    ctx.local[i].proof = LocalProof::Term(e2, ps);
                                    ctx.overlay_version += 1;
                                }
                            }
                        }
                        for (k, v) in s2 {
                            sub.entry(k).or_insert(v);
                        }
                        cur = g2;
                    }
                    replaced.push(x);
                }
            }
        }
        if target {
            match self.simp_target(ctx, cur)? {
                None => {
                    return Ok(None);
                }
                Some(ng) => cur = ng,
            }
        }
        if !to_assert.is_empty() {
            // `assertHypotheses`: `?new : (h₁ : T₁) → … → target`, `cur := ?new v₁ … vₙ`, then `introNP`.
            let target = self.goal_type(cur);
            let hs: Vec<(Name, Expr, Expr)> = to_assert.into_iter().map(|(n, t, v)| (n, self.fsub_apply(&sub, t), self.fsub_apply(&sub, v))).collect();
            let mut t = target;
            for (i, &(n, ty, _)) in hs.iter().enumerate().rev() {
                let ty = self.m.st().lift_loose(ty, 0, i as u32);
                t = self.m.st().pi(n, BI::Default, ty, t);
            }
            let ng = self.new_goal_of(cur, t);
            let vals: Vec<Expr> = hs.iter().map(|h| h.2).collect();
            let v = self.m.st().apps(ng, &vals);
            self.m.assign(cur, v);
            let ng = self.mvar_id(ng);
            let names: Vec<Name> = hs.iter().map(|h| h.0).collect();
            let (xs, ng) = self.intro_n(ng, hs.len(), &names, false, true)?;
            asserted = xs;
            cur = ng;
        }
        // `tryClearMany`: the hypotheses not replaced, last first.
        for &x in hyps.iter().rev() {
            if replaced.contains(&x) {
                continue;
            }
            let xe = self.m.st().fvar(x);
            let x2 = self.fsub_apply(&sub, xe);
            let x2 = self.m.fvar_id(x2);
            self.goal_type(cur);
            cur = self.try_clear(cur, x2);
        }
        if ctx.cfg.fail_if_unchanged && cur == g {
            return err("`simp` made no progress");
        }
        Ok(Some((asserted, cur)))
    }

    /// `mkFalseElim`: goal `g` closed by `h : False`, a term over the variables `sub` maps to `g`'s.
    fn close_false(&mut self, g: u32, sub: &super::goal::FVarSubst, h: Expr) -> R<()> {
        let target = self.goal_type(g);
        let h = self.fsub_apply(sub, h);
        let u = self.m.get_level(target)?;
        let v = self.mk_const_app("False.elim", &[u], &[target, h]);
        self.m.assign(g, v);
        Ok(())
    }

    /// Simplify hypothesis `x` of goal `g`: `False` closes the goal, otherwise the goal continues
    /// with the new hypothesis (`Eq.mp`).
    /// `simpLocalDecl`: the goal with the hypothesis `x` simplified, `None` when it closed.
    pub(super) fn simp_hyp_open(&mut self, ctx: &mut SimpCtx, g: u32, x: u32) -> R<Option<u32>> {
        let _clock = crate::clock::enter(crate::clock::Work::Simp);
        Ok(match self.simp_hyp(ctx, g, x)? {
            HypResult::Closed => None,
            HypResult::Same => Some(g),
            HypResult::New(ng) => Some(ng),
        })
    }

    fn simp_hyp(&mut self, ctx: &mut SimpCtx, g: u32, x: u32) -> R<HypResult> {
        let d = self.m.mdecl(g);
        let (target, lctx) = (d.ty, d.lctx);
        self.m.set_lctx(lctx);
        let stored_ty = self.m.fdecl(x).ty;
        let ty = self.m.instantiate_mvars(stored_ty);
        let r = self.simp_main(ctx, ty)?;
        if self.eqv(ctx, r.expr, ty) && r.proof.is_none() && self.m.st_ref().expr_equal(r.expr, stored_ty, true) {
            return Ok(HypResult::Same);
        }
        let xe = self.m.st().fvar(x);
        let hv = match r.proof {
            None => xe,
            Some(p) => {
                let u = self.m.get_level(ty)?;
                self.mk_const_app("Eq.mp", &[u], &[ty, r.expr, p, xe])
            }
        };
        if ctx.may_close_goal && self.is_false(r.expr) {
            let u = self.m.get_level(target)?;
            let v = self.mk_const_app("False.elim", &[u], &[target, hv]);
            self.m.assign(g, v);
            return Ok(HypResult::Closed);
        }
        Ok(HypResult::New(self.replace_hyp_simp_result(g, x, r.expr, hv)?))
    }

    /// Lean's `applySimpResultToLocalDeclCore` with a new type: hypothesis `x` of goal `g` asserted anew as `hv :
    /// new_ty` at the end of the context (`assert`, `intro1P`), the old one cleared unless something depends on it
    /// (`tryClear`); the other hypotheses keep their variables. The new goal is returned.
    pub(super) fn replace_hyp_simp_result(&mut self, g: u32, x: u32, new_ty: Expr, hv: Expr) -> R<u32> {
        let d = self.m.mdecl(g);
        let (target, lctx) = (d.ty, d.lctx);
        let name = self.m.local_name(lctx, x);
        let target = self.m.instantiate_mvars(target);
        // `tryClear` of the old hypothesis fails when the target, another hypothesis or the new type (a simp
        // argument's proof may mention it) depends on it.
        let new_inst = self.m.instantiate_mvars(new_ty);
        let depends = self.mentions(target, x) || self.mentions(new_inst, x) || self.m.ctx_fvars(lctx).into_iter().any(|y| y != x && {
            // Through the metavariables assigned since the declaration (a `by` proof in its type).
            let t = self.m.fdecl(y).ty;
            let t = self.m.instantiate_mvars(t);
            self.mentions(t, x)
        });
        let c = if depends { lctx } else { self.m.ctx_erase(lctx, &[x]) };
        self.m.set_lctx(c);
        // `replaceLocalDecl`'s `assert` and `intro`: `?new hv`, `?new := fun h => ?ng`, the application beta-reduced
        // when instantiated, once `?ng` is solved.
        let tag = self.m.mdecl(g).user_name;
        let arrow_ty = {
            let b = self.m.st().lift_loose(target, 0, 1);
            self.m.st().pi(name, BI::Default, new_ty, b)
        };
        let new = self.m.new_mvar_named(arrow_ty, crate::meta::MKind::SyntheticOpaque, tag);
        let h = self.m.push_local(name, new_ty, None, BI::Default, false);
        let ng = self.new_goal_of(g, target);
        let lam = self.m.mk_lambda(&[h], ng)?;
        self.m.set_lctx(lctx);
        let E::MVar(nid) = self.m.st_ref().get(new) else { unreachable!("a fresh metavariable") };
        self.m.assign(nid, lam);
        let v = self.m.st().app(new, hv);
        self.m.assign(g, v);
        Ok(self.mvar_id(ng))
    }

    /// `simp_all [args]` (Lean's `SimpAll.main`): every propositional hypothesis is a simp theorem;
    /// each hypothesis no other declaration or the target depends on is simplified by the others
    /// until nothing changes, then the target. The changed hypotheses (and those after the first
    /// changed one) are asserted anew and the old ones cleared where possible.
    pub(super) fn tac_simp_all(&mut self, stx: &Syntax, goals: &mut Vec<u32>) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        self.with_goal_type_check_note(g, |me| me.tac_simp_all_at(stx, g, goals))
    }

    fn tac_simp_all_at(&mut self, stx: &Syntax, g: u32, goals: &mut Vec<u32>) -> R<()> {
        let only = stx.arg(3).nargs() > 0;
        if stx.arg(2).nargs() > 0 {
            return err("Tactic `simp_all` does not support the `discharger` option");
        }
        let simp = self.m.n("simp");
        let super::simp_args::MkSimpContextResult { mut ctx, args } = self.mk_simp_context(&stx.arg(1), only, &stx.arg(4), super::simp_args::SimpKind::SimpAll, simp, goals)?;
        if ctx.cfg.suggestions {
            return err("+suggestions requires using simp_all? instead of simp_all");
        }
        let (r, stats) = self.with_simp_loop_check(&mut ctx, &args, |me, ctx| me.simp_all(ctx, g, Default::default()))?;
        match r {
            None => {
                goals.remove(0);
            }
            Some(ng) => goals[0] = ng,
        }
        if self.m.opts().simp_trace {
            self.trace_simp_call(stx, &stats.used)?;
        } else if self.unused_simp_args_linter() {
            self.warn_unused_simp_args(stx, &args, &stats.used);
        }
        self.report_simp_diag(&stats.diag)
    }

    /// Lean's `simpAll`: the goal `g`'s propositional hypotheses as theorems, each nondependent one simplified by the
    /// others until nothing changes, then the target; the changed hypotheses (and those after the first changed one)
    /// asserted anew and the old ones cleared where possible. `None` when the goal closed; the statistics `stats`
    /// extended.
    pub(crate) fn simp_all(&mut self, ctx: &mut SimpCtx, g: u32, stats: super::simp_stats::SimpStats)
        -> R<(Option<u32>, super::simp_stats::SimpStats)> {
        let _clock = crate::clock::enter(crate::clock::Work::Simp);
        ctx.stats = stats;
        let r = self.simp_all_core(ctx, g);
        let stats = std::mem::take(&mut ctx.stats);
        Ok((r?, stats))
    }

    fn simp_all_core(&mut self, ctx: &mut SimpCtx, g: u32) -> R<Option<u32>> {
        struct Entry {
            fvar: u32,
            name: Name,
            id: super::simp_stats::Origin,
            orig: Expr,
            ty: Expr,
            proof: Expr,
        }
        let fail = ctx.cfg.fail_if_unchanged;
        let nondep: FxHashSet<u32> = self.nondep_prop_hyps(g)?.into_iter().collect();
        let id_base = self.m.n("_simp_all");
        let mut next_id = 0u64;
        let mut entries = Vec::new();
        for x in self.local_hyps() {
            let ty = self.m.fdecl(x).ty;
            let name = self.m.local_name(self.m.lctx(), x);
            if ctx.erased.contains(&super::simp_stats::OriginId::Fvar(x)) || !self.m.is_prop(ty)? {
                continue;
            }
            let h = self.m.st().fvar(x);
            let id = super::simp_stats::Origin::Fvar(x);
            self.add_hyp_thm_as(ctx, h, false, false, id.clone(), DEFAULT_PRIO)?;
            if nondep.contains(&x) {
                let ty = self.m.instantiate_mvars(ty);
                entries.push(Entry { fvar: x, name, id, orig: ty, ty, proof: h });
            }
        }
        let mut cur = g;
        let closed = 'run: loop {
            let mut modified = false;
            for i in 0..entries.len() {
                let (ty, proof) = (entries[i].ty, entries[i].proof);
                // The entry is not a theorem while it is simplified (`eraseTheorem entry.id`).
                let fresh = ctx.erase_origin(&entries[i].id);
                self.goal_type(cur);
                let r = self.simp_main(ctx, ty);
                if fresh {
                    ctx.unerase_origin(&entries[i].id);
                }
                let r = r?;
                let proof2 = match r.proof {
                    None => proof,
                    Some(p) => self.mk_const_app("Eq.mp", &[crate::level::LevelStore::ZERO], &[ty, r.expr, p, proof]),
                };
                if self.is_false(r.expr) {
                    let t = self.goal_type(cur);
                    let u = self.m.get_level(t)?;
                    let v = self.mk_const_app("False.elim", &[u], &[t, proof2]);
                    self.m.assign(cur, v);
                    break 'run true;
                }
                if !self.eqv(ctx, r.expr, ty) {
                    // `applySimpResult`: a change without a proof is a type hint.
                    let proof2 = if r.proof.is_none() { self.mk_const_app("id", &[crate::level::LevelStore::ZERO], &[r.expr, proof2]) } else { proof2 };
                    // The hypothesis as it was is no longer a theorem (`eraseTheorem (.fvar entry.fvarId)`); its new
                    // form is, by a new id (`.other (← mkFreshId)`).
                    ctx.erased.insert(super::simp_stats::OriginId::Fvar(entries[i].fvar));
                    ctx.overlay_version += 1;
                    let id2 = super::simp_stats::Origin::Other(self.m.st().names.num(id_base, next_id));
                    next_id += 1;
                    let hint = self.mk_const_app("id", &[crate::level::LevelStore::ZERO], &[r.expr, proof2]);
                    self.add_hyp_thm_as(ctx, hint, false, false, id2.clone(), DEFAULT_PRIO)?;
                    entries[i].ty = r.expr;
                    entries[i].proof = proof2;
                    entries[i].id = id2;
                    modified = true;
                }
            }
            let before = self.m.mdecl(cur).ty;
            match self.simp_target(ctx, cur)? {
                None => break true,
                Some(ng) => {
                    if ng != cur || self.m.mdecl(ng).ty != before {
                        modified = true;
                    }
                    cur = ng;
                }
            }
            if !modified {
                break false;
            }
        };
        if closed {
            return Ok(None);
        }
        // `assertHypotheses` then `tryClearMany`.
        let mut assert = Vec::new();
        let mut clear = Vec::new();
        let mut changed = false;
        for e in &entries {
            if self.is_true(e.ty) {
                clear.push(e.fvar);
            } else if changed || e.ty != e.orig {
                clear.push(e.fvar);
                assert.push((e.name, e.ty, e.proof));
                changed = true;
            }
        }
        if !assert.is_empty() {
            let target = self.goal_type(cur);
            let saved = self.m.lctx();
            let mut hs = Vec::new();
            for &(name, ty, _) in &assert {
                hs.push(self.m.push_local(name, ty, None, BI::Default, false));
            }
            let next = self.new_goal_of(cur, target);
            let lam = self.m.mk_lambda(&hs, next);
            self.m.set_lctx(saved);
            let proofs: Vec<Expr> = assert.iter().map(|a| a.2).collect();
            let value = self.m.st().beta(lam?, &proofs);
            self.m.assign(cur, value);
            cur = self.mvar_id(next);
        }
        let mut out = cur;
        for x in clear.into_iter().rev() {
            out = self.try_clear(out, x);
        }
        if fail && out == g {
            return err("simp_all made no progress");
        }
        Ok(Some(out))
    }

    /// Lean's `evalUnfold`: unfold each name at the selected locations.
    pub(super) fn tac_unfold(&mut self, stx: &Syntax, goals: &mut Vec<u32>) -> R<()> {
        use crate::meta::msg_data::MsgData;
        let location = self.expand_location(&stx.arg(2));
        for id in stx.arg(1).args() {
            self.with_ref(id, |el| {
                let goal = el.main_goal_pub(goals)?;
                el.enter_goal(goal);
                let (expr, mut ctx) = el.unfold_subject(id, Some(goal))?;
                let (subject, name) = match el.m.st_ref().get(expr) {
                    E::Const(name, _) => (MsgData::ConstName(name), MsgData::Name(name)),
                    _ => (MsgData::Expr(expr), MsgData::Expr(expr)),
                };
                el.with_location(&location, goals, |el, hyp, goals| {
                    let goal = el.main_goal_pub(goals)?;
                    let ty = match hyp {
                        Some(hyp) => el.m.fdecl(hyp).ty,
                        None => el.m.mdecl(goal).ty,
                    };
                    let instantiated = el.m.instantiate_mvars(ty);
                    let result = el.simp_main(&mut ctx, instantiated)?;
                    let unchanged = el.m.st_ref().expr_equal(result.expr, if hyp.is_some() { ty } else { instantiated }, true);
                    if unchanged {
                        return el.throw_msg(crate::md![
                            "Tactic `unfold` failed to unfold `", subject.clone(), "` in",
                            MsgData::indent_expr(instantiated),
                        ]);
                    }
                    goals[0] = match hyp {
                        Some(hyp) if result.proof.is_none() => el.replace_local_defeq(goal, hyp, result.expr)?.1,
                        Some(hyp) => {
                            let universe = el.m.get_level(instantiated)?;
                            let arg = el.m.st().fvar(hyp);
                            let proof = el.mk_const_app("Eq.mp", &[universe], &[
                                instantiated, result.expr, result.proof.expect("a non-reflexive rewrite"), arg,
                            ]);
                            el.replace_hyp_simp_result(goal, hyp, result.expr, proof)?
                        }
                        None => el.apply_simp_to_target(&mut ctx, goal, instantiated, result)?.expect("unfold leaves the goal open"),
                    };
                    Ok(())
                }, |el, goal| el.throw_tactic_ex("unfold", goal, crate::md!["did not unfold '", name, "'"]))
            })?;
        }
        Ok(())
    }

    /// Resolve an unfold subject and select its equation, delta expansion, or local definition.
    pub(super) fn unfold_subject(&mut self, id: &Syntax, goal: Option<u32>) -> R<(Expr, SimpCtx)> {
        use crate::meta::msg_data::MsgData;
        let expr = self.without_recover(|el| el.elab_term_for_apply(id, super::Postpone::No))?;
        let pre = match self.m.st_ref().get(expr) {
            E::FVar(local) => {
                let decl = self.m.fdecl(local);
                if decl.val.is_none() || decl.nondep {
                    let prefix = if goal.is_some() { "Tactic `unfold` failed: Local" } else { "conv tactic `unfold` failed, local" };
                    return self.throw_msg(crate::md![prefix, " variable `", expr, "` has no definition"]);
                }
                UnfoldPre::Local(local)
            }
            E::Const(decl, _) => {
                if let Some(eq_def) = self.unfold_eqn_for(decl, false)? {
                    let mut arity = 0;
                    let mut ty = self.m.find(eq_def).expect("an unfolding equation").ty;
                    while let E::Pi(_, _, _, body) = self.m.st_ref().get(ty) {
                        arity += 1;
                        ty = body;
                    }
                    UnfoldPre::EqDef { decl, eq_def, arity }
                } else {
                    UnfoldPre::Delta(decl)
                }
            }
            _ => {
                let msg = crate::md!["expression ", MsgData::Expr(expr), " is not a global or local constant"];
                if let Some(goal) = goal {
                    return self.throw_tactic_ex("unfold", goal, msg);
                }
                return self.throw_msg(crate::md!["conv tactic `unfold` failed, ", msg]);
            }
        };
        let cfg = SimpCfg { let_to_have: true, ..SimpCfg::neutral() };
        let mut ctx = SimpCtx::new(Vec::new(), cfg);
        ctx.simprocs = false;
        ctx.may_close_goal = false;
        ctx.unfold_pre = Some(pre);
        Ok((expr, ctx))
    }

    /// `tacticToDischarge` wraps the sequence in `try (tac)`. Like a `by` block, `runTactic`
    /// takes its second argument as the body, so the parentheses run even on a failed attempt.
    pub(super) fn discharger(&self, opt: &Syntax) -> Option<Syntax> {
        (opt.nargs() > 0).then(|| {
            let body = Syntax::node(self.k.tactic_paren, vec![Syntax::atom("("), opt.arg(0).arg(3), Syntax::atom(")")]);
            Syntax::node(self.k.tactic_try, vec![Syntax::atom("try"), body])
        })
    }


    /// `dsimp (only)? [args] (at loc)?` on the target.
    /// Lean's `dsimpGoal` at a location: each hypothesis's type dsimplified, the goal closed when
    /// one becomes `False`, a hypothesis cleared when it becomes `True`, its type replaced otherwise;
    /// then the target as `dsimp` does it.
    fn dsimp_at(&mut self, ctx: &mut SimpCtx, loc: &Syntax, goals: &mut Vec<u32>) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        let (xs, target) = self.simp_location_targets(&self.expand_location(loc), g)?;
        self.with_goal_type_check_note(g, |me| me.dsimp_at_core(ctx, g, &xs, target, goals))
    }

    fn dsimp_at_core(&mut self, ctx: &mut SimpCtx, mut g: u32, xs: &[u32], target: bool, goals: &mut Vec<u32>) -> R<()> {
        // `dsimpGoal`: the hypotheses by their place in the context, which `replace_local_defeq` keeps.
        let order = self.m.ctx_fvars(self.m.lctx());
        let places: Vec<usize> = xs.iter().filter_map(|x| order.iter().position(|y| y == x)).collect();
        let mut progress = false;
        for i in places {
            self.goal_type(g);
            let x = self.m.ctx_fvars(self.m.lctx())[i];
            let t = self.m.fdecl(x).ty;
            let t = self.m.instantiate_mvars(t);
            let t2 = self.dsimp(ctx, t)?;
            // `dsimpMainCore`'s `recordSimpUses`.
            self.record_simp_uses(ctx)?;
            if self.is_false(t2) {
                let target = self.goal_type(g);
                let u = self.m.get_level(target)?;
                let xe = self.m.st().fvar(x);
                let v = self.mk_const_app("False.elim", &[u], &[target, xe]);
                self.m.assign(g, v);
                goals.remove(0);
                return Ok(());
            }
            // Lean's `typeNew != type`: `Expr.eqv`, which binder names and annotations do not change.
            if !self.m.st_ref().expr_eqv(t2, t) {
                progress = true;
                g = self.replace_local_defeq(g, x, t2)?.1;
            }
        }
        goals[0] = g;
        if target {
            progress |= self.dsimp_target(ctx, goals)?;
        }
        if !progress && ctx.cfg.fail_if_unchanged {
            return err("`dsimp` made no progress");
        }
        Ok(())
    }

    /// Lean's `dsimpGoal` on the main goal's target: closed when it becomes `True` or an equation
    /// whose sides are defeq at reducible transparency, else replaced. Whether the goal changed.
    /// The target is taken as stored, its assigned metavariables uninstantiated: an applied one's head reduces to its
    /// value after `dsimp` visits it, so a lambda assigned to it has its binder domain visited before its body.
    fn dsimp_target(&mut self, ctx: &mut SimpCtx, goals: &mut Vec<u32>) -> R<bool> {
        let g = goals[0];
        let d = self.m.mdecl(g);
        let (t, lctx) = (d.ty, d.lctx);
        self.m.set_lctx(lctx);
        let t2 = self.dsimp(ctx, t)?;
        // `dsimpMainCore`'s `recordSimpUses`.
        self.record_simp_uses(ctx)?;
        if self.is_true(t2) {
            let v = self.mk_const_app("True.intro", &[], &[]);
            self.m.assign(g, v);
            goals.remove(0);
            return Ok(true);
        }
        let mut target = t2;
        while let E::MData(_, inner) = self.m.st_ref().get(target) {
            target = inner;
        }
        let (f, args) = self.m.st_ref().app_args(target);
        if self.m.st_ref().is_const_of(f, self.m.k().eq) && args.len() == 3 && self.m.with_transparency(T::Reducible, |m| m.is_def_eq(args[1], args[2]))? {
            let v = self.mk_eq_refl(args[1])?;
            self.m.assign(g, v);
            goals.remove(0);
            return Ok(true);
        }
        // Lean's `target != targetNew`: `Expr.eqv`.
        if self.m.st_ref().expr_eqv(t2, t) {
            return Ok(false);
        }
        // `replaceTargetDefEq` keeps the goal when the targets agree once instantiated: assigned metavariables that
        // `dsimp` instantiated are no progress.
        let ng = self.replace_target_def_eq(g, t2)?;
        goals[0] = ng;
        Ok(ng != g)
    }

    pub(super) fn tac_dsimp(&mut self, stx: &Syntax, goals: &mut Vec<u32>) -> R<()> {
        self.main_goal_pub(goals)?;
        let only = stx.arg(3).nargs() > 0;
        if stx.arg(2).nargs() > 0 {
            return err("Tactic `dsimp` does not support the `discharger` option");
        }
        let mut ctx = self.simp_ctx(only, &stx.arg(1), &stx.arg(4), super::simp_args::SimpKind::DSimp, goals)?;
        self.dsimp_at(&mut ctx, &stx.arg(5), goals)?;
        if self.m.opts().simp_trace {
            self.trace_simp_call(stx, &ctx.stats.used)?;
        }
        Ok(())
    }
}

enum HypResult {
    Closed,
    Same,
    New(u32),
}

#[derive(Clone, Default, Debug)]
pub struct ParamDeps {
    pub(super) inst: bool,
    subobject: bool,
    pub(super) explicit: bool,
    pub(super) fwd: bool,
    res_dep: bool,
    pub(super) is_prop: bool,
    is_dec: bool,
    /// The earlier parameters this one's type mentions.
    pub(super) back: Vec<usize>,
}

/// A simp theorem as Lean's traces name it (`ppSimpTheorem`): its origin and priority.
pub(super) struct ThmLabel {
    pub origin: super::simp_stats::Origin,
    pub prio: u32,
}

impl ThmLabel {
    /// A declaration's theorem at the default priority (`mkSimpTheoremFromConst`).
    fn decl(name: Name) -> ThmLabel {
        ThmLabel { origin: super::simp_stats::Origin::decl(name), prio: 1000 }
    }
}

#[derive(Clone, Copy)]
struct TheoremTraces {
    rewrite: bool,
    unify: bool,
    discharge: bool,
}

const REWRITE_TRACE: &str = "Meta.Tactic.simp.rewrite";
const UNIFY_TRACE: &str = "Meta.Tactic.simp.unify";
const DISCHARGE_TRACE: &str = "Meta.Tactic.simp.discharge";

/// Lean's `CongrArgKind`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Kind {
    Fixed,
    Eq,
    Cast,
    Subsingleton,
}

/// `l` with the universe metavariables of `map` replaced.
fn subst_level_mvars(lv: &mut crate::level::LevelStore, l: Level, map: &FxHashMap<u32, Level>) -> Level {
    use crate::level::LNode;
    if !lv.has_mvar(l) {
        return l;
    }
    match lv.get(l) {
        LNode::MVar(m) => map.get(&m).copied().unwrap_or(l),
        LNode::Succ(a) => {
            let a = subst_level_mvars(lv, a, map);
            lv.succ(a)
        }
        LNode::Max(a, b) => {
            let (a, b) = (subst_level_mvars(lv, a, map), subst_level_mvars(lv, b, map));
            lv.max_raw(a, b)
        }
        LNode::IMax(a, b) => {
            let (a, b) = (subst_level_mvars(lv, a, map), subst_level_mvars(lv, b, map));
            lv.imax_raw(a, b)
        }
        _ => l,
    }
}

#[cfg(test)]
mod rewrite_tests {
    use super::*;
    use crate::{env::{Const, Env, Kind, Store}, level::Levels, meta::Meta};

    /// A result `Expr.eqv` to the term is no rewrite, also when it names another declaration for one of the term's
    /// free variables: an assignment is read in its metavariable's context, which holds the other declaration.
    #[test]
    fn a_result_naming_another_declaration_of_a_variable_of_the_term_is_no_rewrite() {
        // Eq.{u} : {α : Sort u} → α → α → Prop
        let mut st = Store::empty();
        let (eq_name, u_name, alpha) = (st.names.of("Eq"), st.names.of("u"), st.names.of("α"));
        let u = st.lv.param(u_name);
        let sort_u = st.sort(u);
        let (b0, b1, prop) = (st.bvar(0), st.bvar(1), st.prop());
        let rel = st.pi(Name::ANON, BI::Default, b1, prop);
        let rel = st.pi(Name::ANON, BI::Default, b0, rel);
        let eq_ty = st.pi(alpha, BI::Implicit, sort_u, rel);
        let eq_decl = Const { name: eq_name, lparams: vec![u_name], ty: eq_ty, kind: Kind::Axiom, unsafe_: false };
        let mut el = Elab::new(Meta::new(st, Env::from_consts(vec![eq_decl]), Default::default()));
        let one = el.m.st.lv.one();
        let two = el.m.st.lv.succ(one);
        let ty = el.m.st.sort(one);
        let (c_name, f_name, i_name, j_name, h_name) = (el.m.n("C"), el.m.n("F"), el.m.n("i"), el.m.n("j"), el.m.n("h"));
        let c = el.m.push_local(c_name, ty, None, BI::Default, false);
        let family = el.m.st.pi(Name::ANON, BI::Default, c, ty);
        let f = el.m.push_local(f_name, family, None, BI::Default, false);
        let i = el.m.push_local(i_name, c, None, BI::Default, false);
        let original = el.m.lctx();
        let id = el.m.fvar_id(i);
        el.m.set_lctx(crate::meta::Ctx(0));
        let alias = el.m.push_local_alias(original, id, c, None, false);
        el.m.set_lctx(original);
        // h : ∀ j : C, (fun j => F j) j = F j
        let j = el.m.st.bvar(0);
        let f_j = el.m.st.app(f, j);
        let lam = el.m.st.lam(j_name, BI::Default, c, f_j);
        let redex = el.m.st.app(lam, j);
        let eq = el.m.st.cnst(el.m.k().eq, &[two]);
        let statement = el.m.st.apps(eq, &[ty, redex, f_j]);
        let all = el.m.st.pi(j_name, BI::Default, c, statement);
        let h = el.m.push_local(h_name, all, None, BI::Default, false);
        let label = ThmLabel::decl(h_name);
        let mut ctx = SimpCtx::new(Vec::new(), SimpCfg::default());
        let term = el.m.st.app(f, alias);
        let r = el.try_theorem(&mut ctx, term, LocalProof::Term(h, Levels(0)), false, false, 0, &label).unwrap();
        assert!(r.is_none());
        let unreduced = el.m.st.app(lam, alias);
        let r = el.try_theorem(&mut ctx, unreduced, LocalProof::Term(h, Levels(0)), false, false, 0, &label).unwrap();
        assert!(r.is_some_and(|r| el.m.st_ref().expr_eqv(r.expr, term)));
    }
}

#[cfg(test)]
mod order_unit_tests {
    use super::*;
    use crate::{env::{Const, Env, Kind, Store}, meta::Meta, units::{Path, by_path}};

    /// G4 of ideas/heartbeats.md for the term order: comparing two terms that differ only at the bottom of a spine
    /// of `n` applications takes at least a step at each level (Lean's `lpo` takes many more on such spines).
    #[test]
    fn term_order_units_grow_with_the_levels_compared() {
        for n in [3u32, 6] {
            let mut st = Store::empty();
            let (nat, f) = (st.names.of("Nat"), st.names.of("f"));
            let one = st.lv.one();
            let ty = st.sort(one);
            let nat_e = st.cnst(nat, &[]);
            let nat_nat = st.pi(Name::ANON, BI::Default, nat_e, nat_e);
            let f_ty = st.pi(Name::ANON, BI::Default, nat_e, nat_nat);
            let decls = vec![
                Const { name: nat, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false },
                Const { name: f, lparams: vec![], ty: f_ty, kind: Kind::Axiom, unsafe_: false },
            ];
            let mut el = Elab::new(Meta::new(st, Env::from_consts(decls), Default::default()));
            el.m.opts.max_heartbeats = 0;
            let f = el.m.st.cnst(f, &[]);
            let c = el.m.st.nat_lit(7);
            let spine = |el: &mut Elab<Meta>, leaf: u64| {
                let x = el.m.st.nat_lit(leaf);
                (0..n).fold(x, |e, _| el.m.st.apps(f, &[c, e]))
            };
            let (a, b) = (spine(&mut el, 1), spine(&mut el, 2));
            let before = by_path()[Path::Order as usize];
            el.ac_lt(a, b).unwrap();
            let spent = by_path()[Path::Order as usize] - before;
            assert!(spent >= n as u64, "{n}: {spent}");
        }
    }
}
