//! Lean's `grind` (`Lean.Meta.Tactic.Grind`) as Shomei's own: congruence closure over shared terms ([`core`],
//! [`internalize`], [`proof`]), propagation ([`propagate`], [`ctor`]), normalization ([`norm`], [`canon`]),
//! E-matching ([`pattern`], [`ematch`]), case splits ([`search`]) and the solvers. The steps and limits
//! are Lean's, so what this proves Lean's proves too; what is not ported is refused.
#![forbid(unsafe_code)]
pub(super) mod attr;
pub(super) mod ac;
pub(super) mod ac_proof;
pub(super) mod arith;
pub(super) mod canon;
pub(super) mod core;
pub(super) mod ctor;
pub(super) mod homo;
pub(super) mod internalize;
pub(super) mod match_cond;
pub(super) mod ematch;
pub(super) mod mbtc;
pub(super) mod names;
pub(super) mod norm;
pub(super) mod order;
pub(super) mod pattern;
pub(super) mod proof;
pub(super) mod propagate;
pub(super) mod prove_eq;
pub(super) mod run;
pub(super) mod search;
pub(super) mod simprocs;
pub(super) mod solvers;
pub(super) mod store;

use super::Elab;
use super::congr::HCongr;
use super::simp::SimpCtx;
use super::sym::SymState;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::level::Level;
use crate::meta::R;
use crate::name::Name;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::VecDeque;
use std::sync::Arc;

/// Lean's `Grind.Config` (`Init/Grind/Config.lean`), the settings a proof depends on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Config {
    pub splits: u32,
    pub ematch: u32,
    pub gen_: u32,
    pub gen_local: u32,
    pub instances: u32,
    pub match_eqs: bool,
    pub split_match: bool,
    pub split_ite: bool,
    pub split_ind_pred: bool,
    pub split_imp: bool,
    pub ext: bool,
    pub ext_all: bool,
    pub eta_struct: bool,
    pub funext: bool,
    pub lookahead: bool,
    pub clean: bool,
    pub qlia: bool,
    pub mbtc: bool,
    pub zeta_delta: bool,
    pub zeta: bool,
    pub ring: bool,
    pub ring_steps: u32,
    pub ring_max_degree: u32,
    pub linarith: bool,
    pub lia: bool,
    pub lia_steps: u32,
    pub hom: bool,
    pub ac: bool,
    pub ac_steps: u32,
    pub exp: u32,
    pub inj: bool,
    pub order: bool,
    pub revert: bool,
    pub fun_cc: bool,
    pub reducible: bool,
}

impl Default for Config {
    fn default() -> Config {
        Config {
            splits: 9,
            ematch: 5,
            gen_: 8,
            gen_local: 8,
            instances: 1000,
            match_eqs: true,
            split_match: true,
            split_ite: true,
            split_ind_pred: false,
            split_imp: false,
            ext: true,
            ext_all: false,
            eta_struct: true,
            funext: true,
            lookahead: true,
            clean: true,
            qlia: false,
            mbtc: true,
            zeta_delta: true,
            zeta: true,
            ring: true,
            ring_steps: 100_000,
            ring_max_degree: 1024,
            linarith: true,
            lia: true,
            lia_steps: 10_000,
            hom: true,
            ac: true,
            ac_steps: 1000,
            exp: 1 << 20,
            inj: true,
            order: true,
            revert: false,
            fun_cc: true,
            reducible: true,
        }
    }
}

impl Config {
    /// `NoopConfig`: every module off.
    pub fn noop() -> Config {
        Config {
            splits: 0,
            ematch: 0,
            ext: false,
            ext_all: false,
            eta_struct: false,
            funext: false,
            fun_cc: false,
            ring: false,
            linarith: false,
            lia: false,
            ac: false,
            order: false,
            mbtc: false,
            ..Config::default()
        }
    }

    /// `CutsatConfig` (`lia`).
    pub fn cutsat() -> Config {
        Config { lia: true, splits: 9, ematch: 5, gen_local: 0, ..Config::noop() }
    }
}

/// The solvers, by the order in which Lean registers them (`registerSolverExtension`).
#[derive(Clone, Copy, PartialEq, Eq, Debug, PartialOrd, Ord)]
pub(super) enum Solver {
    Ring,
    Cutsat,
    Linear,
    Ac,
    Order,
    Hom,
}

pub(super) const SOLVERS: [Solver; 6] = [Solver::Ring, Solver::Cutsat, Solver::Linear, Solver::Ac, Solver::Order, Solver::Hom];

/// Where a theorem is from (Lean's `Origin`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum Origin {
    Decl(Name),
    FVar(u32),
    /// A term argument.
    Stx(u32),
    /// A fact found on the way.
    Local(u32),
}

/// Lean's `HeadIndex`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum Head {
    FVar(u32),
    MVar(u32),
    Const(Name),
    Proj(Name, Expr),
    Lit(Expr),
    Sort,
    Lam,
    Pi,
}

/// How a proof stored with a node is made: the placeholders of congruences, made when needed, or a proof, of a
/// heterogeneous equality when the flag is set.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Prf {
    Congr,
    EqCongrSymm,
    Term(Expr, bool),
}

/// Lean's `ENode`: a term's place in its equivalence class.
#[derive(Clone, Copy, Debug)]
pub(super) struct Node {
    pub this: Expr,
    pub next: Expr,
    pub root: Expr,
    pub congr: Expr,
    pub target: Option<(Expr, Prf)>,
    pub flipped: bool,
    pub size: u32,
    pub interpreted: bool,
    pub ctor: bool,
    pub has_lambdas: bool,
    pub heq_proofs: bool,
    pub idx: u32,
    pub generation: u32,
    pub mt: u32,
    pub terms: [Option<Expr>; SOLVERS.len()],
    pub fun_cc: bool,
}

/// Lean's `ToProcessElement`.
#[derive(Clone, Copy, Debug)]
pub(super) enum Todo {
    Eq { lhs: Expr, rhs: Expr, proof: Prf, heq: bool },
    Fact { prop: Expr, proof: Expr, generation: u32 },
    PropagateUp(Expr),
    SolverEq(Solver, Expr, Expr),
    SolverDiseq(Solver, Expr, Expr),
}

/// What the congruence table is keyed by: the roots of the parts that congruence compares (`CongrKey`'s equality).
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(super) enum CKey {
    Arrow(Expr, Expr),
    Proof(Expr),
    Decidable(Expr),
    Eq(Expr, Expr),
    /// One application of a function treated as a term itself.
    FunCC(Expr, Expr),
    App(Box<[Expr]>),
    Leaf(Expr),
}

/// Lean's `NewRawFact`.
#[derive(Clone, Copy, Debug)]
pub(super) struct NewFact {
    pub proof: Expr,
    pub prop: Expr,
    pub generation: u32,
}

/// Lean's `EMatchTheoremConstraint`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Cnstr {
    /// The pattern variable, and a term with metavariables: of universes, by the parameters that stand for them, and
    /// others, by their number.
    NotDefEq(u32, crate::level::Levels, u32, Expr),
    DefEq(u32, crate::level::Levels, u32, Expr),
    SizeLt(u32, u32),
    DepthLt(u32, u32),
    GenLt(u32),
    IsGround(u32),
    IsValue(u32, bool),
    NotValue(u32, bool),
    MaxInsts(u32),
    Check(Expr),
    Guard(Expr),
}

/// Lean's `EMatchTheorem`.
#[derive(Clone, Debug)]
pub(super) struct Thm {
    pub level_params: Vec<Name>,
    pub proof: Expr,
    pub num_params: u32,
    pub patterns: Vec<Expr>,
    pub symbols: Vec<Head>,
    pub origin: Origin,
    pub min_indexable: bool,
    pub gen_kind: bool,
    pub cnstrs: Vec<Cnstr>,
}

/// Lean's `InjectiveTheorem`.
#[derive(Clone, Debug)]
pub(super) struct InjThm {
    pub level_params: Vec<Name>,
    pub proof: Expr,
    pub symbols: Vec<Name>,
    pub origin: Origin,
}

/// Lean's `DelayedTheoremInstance`.
#[derive(Clone, Debug)]
pub(super) struct Delayed {
    pub thm: Arc<Thm>,
    pub proof: Expr,
    pub prop: Expr,
    pub generation: u32,
    pub guards: Vec<(Expr, bool)>,
}

/// Lean's `TheoremsArray`: the theorems not active yet, by the first of their symbols: those of the attributes, which the
/// branches share, without the symbols met already, and those put back for their next symbol (the newest last).
#[derive(Clone, Debug, Default)]
pub(super) struct ThmMap {
    pub base: Arc<store::ThmStore>,
    pub taken: FxHashSet<Name>,
    pub taken_inj: FxHashSet<Name>,
    pub extra: FxHashMap<Name, Vec<Arc<Thm>>>,
    pub extra_inj: FxHashMap<Name, Vec<Arc<InjThm>>>,
    pub erased: FxHashSet<Name>,
}

#[derive(Clone, Debug, Default)]
pub(super) struct EMatchState {
    pub map: ThmMap,
    pub gmt: u32,
    pub thms: Vec<Arc<Thm>>,
    pub new_thms: Vec<Arc<Thm>>,
    pub num_instances: u32,
    pub num_delayed: u32,
    pub num: u32,
    pub pre_instances: FxHashSet<(Expr, Box<[Expr]>)>,
    pub next_thm: u32,
    pub match_eq_names: FxHashSet<Name>,
    pub delayed: FxHashMap<Expr, Vec<Delayed>>,
}

/// Lean's `SplitInfo`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum SplitInfo {
    Default(Expr),
    Imp(Expr),
    Arg { a: Expr, b: Expr, i: u32, eq: Expr },
}

/// Lean's `SplitArg`.
#[derive(Clone, Copy, Debug)]
pub(super) struct SplitArg {
    pub arg: Expr,
    pub ty: Expr,
    pub app: Expr,
}

#[derive(Clone, Debug, Default)]
pub(super) struct SplitState {
    pub num: u32,
    /// The newest last (Lean's list has it first).
    pub candidates: Vec<SplitInfo>,
    pub added: FxHashSet<SplitInfo>,
    pub resolved: FxHashSet<Expr>,
    pub lookaheads: Vec<SplitInfo>,
    pub arg_pos: FxHashMap<(Expr, Expr), Vec<u32>>,
    pub args_at: FxHashMap<(Expr, u32), Vec<SplitArg>>,
}

/// Lean's `InjectiveInfo`.
#[derive(Clone, Debug)]
pub(super) struct InjInfo {
    pub us: Vec<Level>,
    pub alpha: Expr,
    pub beta: Expr,
    pub h: Expr,
    pub inv: Option<(Expr, Expr)>,
}

/// Lean's `Goal`: what is known on one branch of the search.
#[derive(Clone, Debug, Default)]
pub(super) struct Goal {
    pub mvar: u32,
    pub next_decl: u32,
    pub nodes: FxHashMap<Expr, Node>,
    pub exprs: Vec<Expr>,
    pub parents: FxHashMap<Expr, Arc<Vec<Expr>>>,
    pub congr: FxHashMap<CKey, Expr>,
    /// The applications of each head, the newest last (Lean's lists have it first).
    pub apps: FxHashMap<Head, Arc<Vec<Expr>>>,
    pub indices: FxHashSet<Head>,
    pub todo: Vec<Todo>,
    pub inconsistent: bool,
    pub new_facts: VecDeque<NewFact>,
    pub ext_thms: FxHashMap<Expr, Arc<Vec<Name>>>,
    pub ematch: EMatchState,
    pub inj_fns: FxHashMap<Expr, InjInfo>,
    pub split: SplitState,
    pub ring: arith::ring::RingState,
    pub linear: arith::linear::LinState,
    pub cutsat: arith::cutsat::CutsatState,
    pub ac: ac::AcState,
    pub order: order::OrderState,
    pub hom: homo::HomoState,
}

/// The attributes' state that a run reads (Lean's `ExtensionStateArray`).
#[derive(Clone, Debug, Default)]
pub(in crate::elab) struct Exts {
    pub cases: FxHashSet<Name>,
    pub cases_eager: FxHashSet<Name>,
    pub ext: FxHashSet<Name>,
    pub fun_cc: FxHashSet<Name>,
    pub prios: FxHashMap<Name, u32>,
}

/// What a function of `useFunCongrAtFn` was found to be, and the other answers a run keeps.
#[derive(Default)]
pub(super) struct Memo {
    pub hcongr: FxHashMap<(Expr, u32), Arc<HCongr>>,
    pub fun_cc: FxHashMap<Name, bool>,
    pub refl_cmp: FxHashMap<Expr, Option<Expr>>,
    pub lawful_eq_cmp: FxHashMap<Expr, Option<Expr>>,
    pub canon: FxHashMap<Expr, Expr>,
    pub canon_type: FxHashMap<Expr, Expr>,
    pub thm_counts: FxHashMap<Origin, u32>,
    pub same_type: FxHashMap<(Expr, Expr), bool>,
    pub hom: Option<Arc<homo::HomoRules>>,
}

/// One run (Lean's `GrindM` and `GoalM` state): what all the branches share, and the branch being worked on.
pub(super) struct Grind {
    pub cfg: Config,
    pub n: names::GNames,
    pub sym: SymState,
    pub simp: SimpCtx,
    pub exts: Arc<Exts>,
    pub cheap_cases: bool,
    pub memo: Memo,
    /// What is known of the types' algebra (`Sym.Arith.State`).
    pub arith: arith::alg::ArithState,
    pub g: Goal,
}

impl Goal {
    pub fn node(&self, e: Expr) -> Option<&Node> {
        self.nodes.get(&e)
    }
    /// `getENode` of a term known to be internalized.
    pub fn n(&self, e: Expr) -> Node {
        match self.nodes.get(&e) {
            Some(n) => *n,
            None => Node::new(e, 0, 0),
        }
    }
    pub fn has(&self, e: Expr) -> bool {
        self.nodes.contains_key(&e)
    }
    pub fn root_opt(&self, e: Expr) -> Option<Expr> {
        self.nodes.get(&e).map(|n| n.root)
    }
    /// The root of `e`, or `e` itself when it is not internalized (`hashRoot`).
    pub fn root(&self, e: Expr) -> Expr {
        self.root_opt(e).unwrap_or(e)
    }
    pub fn root_node(&self, e: Expr) -> Node {
        self.n(self.root(e))
    }
    pub fn generation(&self, e: Expr) -> u32 {
        self.nodes.get(&e).map_or(0, |n| n.generation)
    }
    /// `isEqv`.
    pub fn eqv(&self, a: Expr, b: Expr) -> bool {
        a == b || matches!((self.root_opt(a), self.root_opt(b)), (Some(x), Some(y)) if x == y)
    }
    /// The class of `e`, from `e` on.
    pub fn eqc(&self, e: Expr) -> Vec<Expr> {
        let mut r = vec![e];
        let mut cur = self.n(e).next;
        while cur != e {
            r.push(cur);
            cur = self.n(cur).next;
        }
        r
    }
    pub fn parents_of(&self, root: Expr) -> Arc<Vec<Expr>> {
        self.parents.get(&root).cloned().unwrap_or_default()
    }
    /// The applications of `h`, the newest first.
    pub fn apps_of(&self, h: Head) -> Arc<Vec<Expr>> {
        self.apps.get(&h).cloned().unwrap_or_default()
    }
    pub fn is_congr_root(&self, e: Expr) -> bool {
        self.n(e).congr == e
    }
}

impl Node {
    pub fn new(e: Expr, generation: u32, idx: u32) -> Node {
        Node {
            this: e,
            next: e,
            root: e,
            congr: e,
            target: None,
            flipped: false,
            size: 1,
            interpreted: false,
            ctor: false,
            has_lambdas: false,
            heq_proofs: false,
            idx,
            generation,
            mt: 0,
            terms: [None; SOLVERS.len()],
            fun_cc: false,
        }
    }
    pub fn is_root(&self) -> bool {
        self.this == self.root
    }
}

impl<C: Core> Elab<C> {
    // Terms.

    /// `isSameExpr` is equality of shared terms (`shareCommon`).
    pub(super) fn gr_share(&mut self, g: &mut Grind, e: Expr) -> R<Expr> {
        self.sym_share(&mut g.sym, e)
    }

    pub(super) fn gr_infer(&mut self, g: &mut Grind, e: Expr) -> R<Expr> {
        self.sym_infer(&mut g.sym, e)
    }

    /// The universe `u` of a term's type `Sort u`.
    pub(super) fn gr_level(&mut self, g: &mut Grind, ty: Expr) -> R<Level> {
        self.sym_level(&mut g.sym, ty)
    }

    /// `mkEq a b`, shared.
    pub(super) fn gr_eq(&mut self, g: &mut Grind, a: Expr, b: Expr) -> R<Expr> {
        let t = self.gr_infer(g, a)?;
        let u = self.gr_level(g, t)?;
        let e = self.mk_const_app("Eq", &[u], &[t, a, b]);
        self.gr_share(g, e)
    }

    pub(super) fn gr_heq(&mut self, g: &mut Grind, a: Expr, b: Expr) -> R<Expr> {
        let (t, s) = (self.gr_infer(g, a)?, self.gr_infer(g, b)?);
        let u = self.gr_level(g, t)?;
        let e = self.mk_const_app("HEq", &[u], &[t, a, s, b]);
        self.gr_share(g, e)
    }

    /// `hasSameType`: the types equal at the default transparency.
    pub(super) fn gr_same_type(&mut self, g: &mut Grind, a: Expr, b: Expr) -> R<bool> {
        let (t, s) = (self.gr_infer(g, a)?, self.gr_infer(g, b)?);
        self.gr_def_eq_d(g, t, s)
    }

    /// `isDefEqD` of types.
    pub(super) fn gr_def_eq_d(&mut self, g: &mut Grind, t: Expr, s: Expr) -> R<bool> {
        if t == s {
            return Ok(true);
        }
        let key = if t.0 < s.0 { (t, s) } else { (s, t) };
        if let Some(&r) = g.memo.same_type.get(&key) {
            return Ok(r);
        }
        let r = self.is_def_eq_d(t, s)?;
        g.memo.same_type.insert(key, r);
        Ok(r)
    }

    pub(super) fn is_def_eq_d(&mut self, t: Expr, s: Expr) -> R<bool> {
        self.m.with_transparency(crate::meta::Transparency::Default, |m| m.is_def_eq(t, s))
    }

    /// The arguments of `e`, an application of the constant `c` to exactly `n` of them (`match_expr`).
    pub(super) fn gr_args(&self, e: Expr, c: Name, n: usize) -> Option<crate::term::Args> {
        let st = self.m.st_ref();
        let (h, k) = st.app_head(e);
        (k as usize == n && st.is_const_of(h, c)).then(|| st.app_args(e).1)
    }

    /// The sides of `e : @Eq α a b`.
    pub(super) fn gr_eq_args(&self, e: Expr) -> Option<(Expr, Expr, Expr)> {
        self.eq_args(e)
    }

    pub(super) fn gr_head(&mut self, e: Expr) -> Head {
        let h = self.m.st_ref().app_fn(e);
        match self.m.st_ref().get(h) {
            E::FVar(x) => Head::FVar(x),
            E::MVar(x) => Head::MVar(x),
            E::Const(c, _) => Head::Const(c),
            E::Proj(n, i, _) => {
                let i = self.m.st().nat_lit(i.small().unwrap_or(u32::MAX) as u64);
                Head::Proj(n, i)
            }
            E::Nat(_) | E::BigNat(_) | E::Str(_) => Head::Lit(h),
            E::Sort(_) => Head::Sort,
            E::Lam(..) => Head::Lam,
            E::Pi(..) => Head::Pi,
            E::MData(_, b) => self.gr_head(b),
            E::BVar(_) | E::Let(..) | E::App(..) => Head::Sort,
        }
    }

    pub(super) fn has_loose(&self, e: Expr) -> bool {
        self.m.st_ref().ex.lbr(e) > 0
    }

    /// `f` in the transparency of `withGTransparency`.
    pub(super) fn with_g<T>(&mut self, g: &Grind, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let t = if g.cfg.reducible { crate::meta::Transparency::Reducible } else { crate::meta::Transparency::Default };
        self.at_transparency(t, f)
    }

    /// `synthInstance?` as `Sym` calls it.
    pub(super) fn gr_synth(&mut self, g: &mut Grind, ty: Expr) -> R<Option<Expr>> {
        if let Some(&i) = g.arith.instances.get(&ty) {
            return Ok(Some(i));
        }
        self.gr_synth_meta(ty)
    }
}
