//! `aesop` (`Aesop`): its rule sets, as the environment records them and as a call changes them, and the tactic. The
//! search is in `search`, what the rules do in `rules`, forward reasoning in `forward`.

mod forward;
mod rules;
mod search;

use super::{Elab, Postpone};
use super::simp::SimpCtx;
use super::simp_args::SimpKind;
use super::lean_meta::unsupported;
use super::tactic::Goals;
use super::stx_tmpl::Bind::{Many, One};
use super::tactic_config::CfgVal;
use crate::core::Core;
use crate::env::Kind;
use crate::expr::{BI, E, Expr};
use crate::info::RuleIndex;
use crate::meta::discr::{Key, Trie};
use crate::meta::{R, Transparency as T, err};
use crate::name::Name;
use crate::syntax::Syntax;
use forward::ForwardRule;
use rustc_hash::FxHashMap;
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

/// `PhaseName`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum Phase {
    Norm,
    Safe,
    Unsafe,
}

/// `BuilderName`, in its order.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum Builder {
    Apply,
    Cases,
    Constructors,
    Destruct,
    Forward,
    Simp,
    Tactic,
    Unfold,
}

const BUILDERS: [Builder; 8] = [
    Builder::Apply,
    Builder::Cases,
    Builder::Constructors,
    Builder::Destruct,
    Builder::Forward,
    Builder::Simp,
    Builder::Tactic,
    Builder::Unfold,
];

/// `RuleName`.
#[derive(Clone, PartialEq, Debug)]
pub(super) struct RuleName {
    pub name: Name,
    pub builder: Builder,
    pub phase: Phase,
    pub local: bool,
}

/// The penalty of a `norm` or `safe` rule, or the success probability of an `unsafe` one.
#[derive(Clone, Copy, PartialEq, Debug)]
pub(super) enum Prio {
    Penalty(i64),
    Percent(f64),
}

/// `RuleTerm`.
#[derive(Clone)]
pub(super) enum Term {
    Const(Name),
    Stx(Syntax),
}

/// `RuleTacDescr`.
#[derive(Clone)]
enum Tac {
    Apply(Term, T),
    Constructors(Vec<Name>, T),
    Cases { ind: Name, md: T, rec: bool },
    /// A tactic by the name of the declaration that holds it.
    Decl(Name),
    /// A tactic that the environment keeps as syntax, by its text.
    Text(Name),
    Stx(Syntax),
    /// What `forward` found (`forwardMatches`).
    Matches(Vec<Arc<forward::FMatch>>),
    Preprocess,
    /// One the host does not describe, or a pattern Shomei does not match.
    Unknown,
}

pub(super) struct Rule {
    name: RuleName,
    prio: Prio,
    tac: Tac,
}

/// `Index`: places among the rules of the set.
#[derive(Clone)]
struct Index {
    target: Trie,
    hyp: Trie,
    unindexed: Vec<usize>,
}

/// `LocalRuleSet`.
#[derive(Clone)]
pub(super) struct RuleSet {
    rules: Vec<Arc<Rule>>,
    erased: Vec<bool>,
    index: [Index; 3],
    unfold: Arc<FxHashMap<Name, Option<Name>>>,
    forward: Vec<Arc<ForwardRule>>,
    forward_tree: Trie,
    /// What the values of `forward_tree` are: a rule and one of its premises.
    forward_places: Vec<(usize, usize)>,
    forward_erased: Vec<bool>,
    /// The enabled rule sets, in Aesop's order: the simp sets of each follow `simp`.
    names: Vec<Name>,
    /// Constants and terms that the call gives to `simp`.
    simp: Vec<(Term, Syntax)>,
    simp_erased: Vec<Name>,
}

impl RuleSet {
    fn new(names: Vec<Name>) -> RuleSet {
        let index = || Index { target: Trie::new(), hyp: Trie::new(), unindexed: Vec::new() };
        RuleSet {
            rules: Vec::new(),
            erased: Vec::new(),
            index: [index(), index(), index()],
            unfold: Arc::default(),
            forward: Vec::new(),
            forward_tree: Trie::new(),
            forward_places: Vec::new(),
            forward_erased: Vec::new(),
            names,
            simp: Vec::new(),
            simp_erased: Vec::new(),
        }
    }

    /// `BaseRuleSet.add`; of two rules of one name the later one is used.
    fn add(&mut self, rule: Rule, modes: &[(RuleIndex, Vec<Key>)]) {
        for (old, erased) in self.rules.iter().zip(&mut self.erased) {
            *erased |= old.name == rule.name;
        }
        let at = self.rules.len();
        let index = &mut self.index[rule.name.phase as usize];
        for (mode, keys) in modes {
            match mode {
                RuleIndex::Unindexed => index.unindexed.push(at),
                RuleIndex::Target => index.target.insert(keys, at as u32),
                RuleIndex::Hyp => index.hyp.insert(keys, at as u32),
            }
        }
        self.rules.push(Arc::new(rule));
        self.erased.push(false);
    }

    fn add_forward(&mut self, rule: ForwardRule) {
        for (old, erased) in self.forward.iter().zip(&mut self.forward_erased) {
            *erased |= old.name == rule.name;
        }
        let at = self.forward.len();
        for (premise, keys) in &rule.keys {
            self.forward_tree.insert(keys, self.forward_places.len() as u32);
            self.forward_places.push((at, *premise));
        }
        self.forward.push(Arc::new(rule));
        self.forward_erased.push(false);
    }
}

/// `Aesop.Options`.
struct Options {
    max_depth: u32,
    max_rapps: usize,
    max_goals: usize,
    max_norm: usize,
    max_prefix: usize,
    apply_hyps: T,
    assumption: T,
    destruct: T,
    intros: Option<T>,
    terminal: bool,
    simp: bool,
    simp_all: bool,
    unfold: bool,
    /// `useDefaultSimpSet`.
    default_simp: bool,
}

impl Default for Options {
    fn default() -> Options {
        Options {
            max_depth: 30,
            max_rapps: 200,
            max_goals: 0,
            max_norm: 100,
            max_prefix: 50,
            apply_hyps: T::Default,
            assumption: T::Default,
            destruct: T::Reducible,
            intros: None,
            terminal: false,
            simp: true,
            simp_all: true,
            unfold: true,
            default_simp: true,
        }
    }
}

fn transparency_of(n: u32) -> T {
    match n {
        0 => T::All,
        1 => T::Default,
        2 => T::Reducible,
        3 => T::Instances,
        _ => T::None,
    }
}

/// `RuleConfig`, a branch of a rule expression.
#[derive(Clone, Default)]
struct RuleConfig {
    term: Option<Syntax>,
    phase: Option<Phase>,
    prio: Option<Prio>,
    /// `default` is no builder in the first.
    builder: Option<Option<Builder>>,
    immediate: Option<Vec<Name>>,
    transparency: Option<(T, bool)>,
}

/// `Percent`'s `==`.
fn same_percent(a: f64, b: f64) -> bool {
    (a - b).abs() < 0.00001
}

/// `Percent`'s `compare`.
fn compare_percent(a: f64, b: f64) -> Ordering {
    if same_percent(a, b) {
        Ordering::Equal
    } else if a < b {
        Ordering::Less
    } else {
        Ordering::Greater
    }
}

/// A rule set of the environment, kept for as long as its entries are the same.
pub(super) type RuleSets = FxHashMap<u64, Arc<RuleSet>>;

impl<C: Core> Elab<C> {
    /// `RuleName.compare`.
    fn compare_rule_names(&self, a: &RuleName, b: &RuleName) -> Ordering {
        (a.builder, a.phase, a.local)
            .cmp(&(b.builder, b.phase, b.local))
            .then_with(|| crate::level::name_cmp(&self.m.st_ref().names, a.name, b.name))
    }

    /// `compareByPriorityThenName`.
    fn compare_rules(&self, a: (&Prio, &RuleName), b: (&Prio, &RuleName)) -> Ordering {
        let by_prio = match (a.0, b.0) {
            (Prio::Penalty(x), Prio::Penalty(y)) => x.cmp(y),
            (Prio::Percent(x), Prio::Percent(y)) => compare_percent(*y, *x),
            (Prio::Penalty(_), Prio::Percent(_)) => Ordering::Less,
            (Prio::Percent(_), Prio::Penalty(_)) => Ordering::Greater,
        };
        by_prio.then_with(|| self.compare_rule_names(a.1, b.1))
    }

    // The rule sets of the environment.

    /// `mkLocalRuleSet` of the rule sets `names`.
    fn aesop_rule_set(&mut self, names: Vec<Name>, g: u32) -> R<Arc<RuleSet>> {
        let sets: Vec<Name> = names.iter().map(|&n| {
            let text = self.m.st_ref().names.display(n).to_string();
            self.m.n(&format!("Aesop.ruleSet.{text}"))
        }).collect();
        let mut entries: Vec<usize> = Vec::new();
        for &set in &sets {
            let active = &self.scope.active;
            let here = self.m.info().lib_entries.iter().enumerate().filter(|(_, s)| {
                s.set == set && self.m.visible_module(s.module) && s.scope.is_none_or(|ns| active.contains(&ns))
            });
            entries.extend(here.map(|(i, _)| i));
        }
        let mut hasher = rustc_hash::FxHasher::default();
        (&sets, &entries).hash(&mut hasher);
        let key = hasher.finish();
        if let Some(set) = self.aesop_sets.get(&key) {
            return Ok(set.clone());
        }
        let mut set = RuleSet::new(names);
        for i in entries {
            let entry = self.m.info().lib_entries[i].clone();
            self.add_recorded_rule(&mut set, &entry, g)?;
        }
        let set = Arc::new(set);
        self.aesop_sets.insert(key, set.clone());
        Ok(set)
    }

    /// A rule as the host records it (`AesopRule.ofMember` of `ElabMeta.lean`).
    fn add_recorded_rule(&mut self, set: &mut RuleSet, entry: &crate::info::LibEntry, g: u32) -> R<()> {
        let nums = &entry.nums;
        let phase = match nums.first() {
            Some(0) => Phase::Norm,
            Some(1) => Phase::Safe,
            Some(2) => Phase::Unsafe,
            _ => {
                Arc::make_mut(&mut set.unfold).insert(entry.name, entry.names.first().copied());
                return Ok(());
            }
        };
        let &[_, builder, prio, _, pattern, kind, ref rest @ ..] = &nums[..] else {
            return Err(unsupported("a rule of `aesop` that is not recorded in full"));
        };
        let prio = match phase {
            Phase::Unsafe => Prio::Percent(f64::from(prio) / 100.0),
            _ if prio % 2 == 0 => Prio::Penalty(i64::from(prio / 2)),
            _ => Prio::Penalty(-i64::from(prio.div_ceil(2))),
        };
        let name = RuleName { name: entry.name, builder: BUILDERS[builder as usize % 8], phase, local: false };
        let md = transparency_of(rest.first().copied().unwrap_or(1));
        let decl = entry.names.first().copied().unwrap_or(entry.name);
        let tac = match kind {
            _ if pattern == 1 => Tac::Unknown,
            0 => Tac::Apply(Term::Const(decl), md),
            1 => Tac::Constructors(entry.names.clone(), md),
            2 => {
                let immediate: Vec<usize> = rest.iter().skip(1).map(|&i| i as usize).collect();
                let rule = self.forward_rule(g, name, prio, Term::Const(decl), rest.first() == Some(&1), &immediate)?;
                set.add_forward(rule);
                return Ok(());
            }
            3 => Tac::Cases { ind: decl, md, rec: rest.get(1) == Some(&1) },
            4..=7 => Tac::Decl(decl),
            8 => Tac::Text(decl),
            _ => Tac::Unknown,
        };
        if matches!(tac, Tac::Unknown) && matches!(name.builder, Builder::Forward | Builder::Destruct) {
            return Err(unsupported("a forward rule of `aesop` with a pattern"));
        }
        set.add(Rule { name, prio, tac }, &entry.modes());
        Ok(())
    }

    // The tactic.

    /// `evalAesop`.
    pub(super) fn tac_aesop(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let clauses = stx.arg(1).args().to_vec();
        self.aesop_with(&clauses, None, goals)
    }

    /// `bound`: `aesop (rule_sets := [Bound, -default]) (config := Bound.boundConfig)`, after a `have` for each term
    /// given.
    pub(super) fn tac_bound(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        for have in self.unnamed_haves(&stx.arg(1).arg(1)) {
            self.eval_tactic(&have, goals)?;
        }
        let g = self.main_goal(goals)?;
        let options = Options { simp: false, terminal: true, ..Options::default() };
        let mut here = vec![g];
        self.aesop_with(&[], Some(options), &mut here)?;
        goals.splice(0..1, here);
        Ok(())
    }

    /// `have := t` for each of the terms.
    fn unnamed_haves(&mut self, terms: &Syntax) -> Vec<Syntax> {
        terms.args().iter().filter(|a| a.atom_val().is_none()).map(|t| {
            self.stx(
                r#"(Lean.Parser.Tactic.tacticHave__ "have" (Lean.Parser.Term.letConfig (null)) (Lean.Parser.Term.letDecl (Lean.Parser.Term.letIdDecl (Lean.Parser.Term.letId (hygieneInfo `[anonymous])) (null) (null) ":=" $t)))"#,
                &[("t", One(t.clone()))],
            )
        }).collect()
    }

    /// `measurability` and `continuity`: `aesop (config := { terminal := true }) (rule_sets := [set])`.
    pub(super) fn tac_aesop_in(&mut self, set: &str, goals: &mut Goals) -> R<()> {
        let set = Syntax::ident(self.m.n(set));
        let stx = self.stx(
            r#"(Aesop.Frontend.Parser.aesopTactic "aesop" (null (Aesop.Frontend.Parser.«tactic_clause(Config:=_)» "(" "config" ":=" (Lean.Parser.Term.structInst "{" (null) (Lean.Parser.Term.structInstFields (null (Lean.Parser.Term.structInstField (Lean.Parser.Term.structInstLVal `terminal (null)) (null (null) (null) (Lean.Parser.Term.structInstFieldDef ":=" (null) `true))))) (Lean.Parser.Term.optEllipsis (null)) (null) "}") ")") (Aesop.Frontend.Parser.«tactic_clause(Rule_sets:=[_])» "(" "rule_sets" ":=" "[" (null (Aesop.Frontend.Parser.ruleSetSpec (null) $set)) "]" ")")))"#,
            &[("set", One(set))],
        );
        self.eval_tactic(&stx, goals)
    }

    /// Mathlib's `aesop_cat`: `first | sorry_if_sorry | rfl_cat | aesop …` with the rule set `CategoryTheory`, the
    /// goal closed or the tactic failing.
    pub(super) fn tac_aesop_cat(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let clauses = stx.arg(1).args().to_vec();
        self.aesop_cat_with(clauses, goals)
    }

    fn aesop_cat_with(&mut self, clauses: Vec<Syntax>, goals: &mut Goals) -> R<()> {
        let stx = self.stx(
            r#"(Lean.Parser.Tactic.first "first" (null
                (group "|" (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null (CategoryTheory.sorryIfSorry "sorry_if_sorry")))))
                (group "|" (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null (CategoryTheory.rfl_cat "rfl_cat")))))
                (group "|" (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null (Aesop.Frontend.Parser.aesopTactic "aesop" (null $clauses* (Aesop.Frontend.Parser.«tactic_clause(Config:=_)» "(" "config" ":=" (Lean.Parser.Term.structInst "{" (null) (Lean.Parser.Term.structInstFields (null (Lean.Parser.Term.structInstField (Lean.Parser.Term.structInstLVal `introsTransparency? (null)) (null (null) (null) (Lean.Parser.Term.structInstFieldDef ":=" (null) (Lean.Parser.Term.app `some (null (Lean.Parser.Term.dotIdent "." `default)))))) "," (Lean.Parser.Term.structInstField (Lean.Parser.Term.structInstLVal `terminal (null)) (null (null) (null) (Lean.Parser.Term.structInstFieldDef ":=" (null) `true))))) (Lean.Parser.Term.optEllipsis (null)) (null) "}") ")") (Aesop.Frontend.Parser.«tactic_clause(Rule_sets:=[_])» "(" "rule_sets" ":=" "[" (null (Aesop.Frontend.Parser.ruleSetSpec (null) `CategoryTheory)) "]" ")")))))))))"#,
            &[("clauses", Many(clauses))],
        );
        self.eval_tactic(&stx, goals)
    }

    /// Mathlib's `cat_disch`: `aesop_cat`, unless an option asks for `grind`.
    pub(super) fn tac_cat_disch(&mut self, goals: &mut Goals) -> R<()> {
        if self.scope_option("mathlib.tactic.category.grind").as_deref() == Some("true") {
            return Err(unsupported("`cat_disch` by `grind`"));
        }
        self.aesop_cat_with(Vec::new(), goals)
    }

    /// Mathlib's `sorry_if_sorry`.
    pub(super) fn tac_sorry_if_sorry(&mut self, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let target = self.goal_type(g);
        let target = self.m.instantiate_mvars(target);
        if self.has_sorry(target) {
            return Err(unsupported("`sorry_if_sorry` on a goal with a `sorry`"));
        }
        err("The goal does not contain `sorry`")
    }

    /// `finiteness`, `finiteness?` and `finiteness_nonterminal`.
    pub(super) fn tac_finiteness(&mut self, stx: &Syntax, terminal: bool, goals: &mut Goals) -> R<()> {
        let clauses = stx.arg(1).args().to_vec();
        if stx.arg(2).nargs() > 0 {
            let mut haves = Vec::new();
            for have in self.unnamed_haves(&stx.arg(2).arg(1)) {
                if !haves.is_empty() {
                    haves.push(Syntax::atom(";"));
                }
                haves.push(have);
            }
            let rest = Syntax::node(stx.kind(), vec![stx.arg(0), stx.arg(1), Syntax::node(self.k.null, vec![])]);
            let stx = self.stx(
                r#"(Lean.cdot (Lean.cdotTk "·") (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null (Lean.Parser.Tactic.paren "(" (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null $haves*))) ")") ";" $rest))))"#,
                &[("haves", Many(haves)), ("rest", One(rest))],
            );
            return self.eval_tactic(&stx, goals);
        }
        let terminal = Syntax::ident(self.m.n(if terminal { "true" } else { "false" }));
        let stx = self.stx(
            r#"(Lean.Parser.Tactic.classical "classical" (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null (Aesop.Frontend.Parser.aesopTactic "aesop" (null $clauses* (Aesop.Frontend.Parser.«tactic_clause(Config:=_)» "(" "config" ":=" (Lean.Parser.Term.structInst "{" (null) (Lean.Parser.Term.structInstFields (null (Lean.Parser.Term.structInstField (Lean.Parser.Term.structInstLVal `introsTransparency? (null)) (null (null) (null) (Lean.Parser.Term.structInstFieldDef ":=" (null) (Lean.Parser.Term.app `some (null (Lean.Parser.Term.dotIdent "." `reducible)))))) "," (Lean.Parser.Term.structInstField (Lean.Parser.Term.structInstLVal `terminal (null)) (null (null) (null) (Lean.Parser.Term.structInstFieldDef ":=" (null) $terminal))) "," (Lean.Parser.Term.structInstField (Lean.Parser.Term.structInstLVal `enableSimp (null)) (null (null) (null) (Lean.Parser.Term.structInstFieldDef ":=" (null) `false))))) (Lean.Parser.Term.optEllipsis (null)) (null) "}") ")") (Aesop.Frontend.Parser.«tactic_clause(Rule_sets:=[_])» "(" "rule_sets" ":=" "[" (null (Aesop.Frontend.Parser.ruleSetSpec (null) `finiteness) "," (Aesop.Frontend.Parser.ruleSetSpec (null "-") `default) "," (Aesop.Frontend.Parser.ruleSetSpec (null "-") `builtin)) "]" ")")))))))"#,
            &[("clauses", Many(clauses)), ("terminal", One(terminal))],
        );
        self.eval_tactic(&stx, goals)
    }

    fn aesop_with(&mut self, clauses: &[Syntax], bound: Option<Options>, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        // `TacticConfig.parse`.
        let mut enabled = crate::lean_map::LeanMap::default();
        for n in ["default", "builtin", "finsetNonempty", "SetLike"] {
            let key = self.set_key(n);
            enabled.insert(key, ());
        }
        if bound.is_some() {
            let (on, off) = (self.set_key("Bound"), self.set_key("default"));
            enabled.insert(on, ());
            enabled.remove(&off);
        }
        let mut options = bound.unwrap_or_default();
        let mut simp_config: Option<CfgVal> = None;
        let (mut added, mut erased) = (Vec::new(), Vec::new());
        for clause in clauses {
            let word = clause.arg(1).atom_val().unwrap_or_default().to_string();
            match word.as_str() {
                "add" | "erase" => {
                    let out = if word == "add" { &mut added } else { &mut erased };
                    for rule in clause.arg(2).args().iter().filter(|a| a.atom_val().is_none()) {
                        self.rule_branches(rule, RuleConfig::default(), out)?;
                    }
                }
                "rule_sets" => {
                    for spec in clause.arg(4).args().iter().filter(|a| a.atom_val().is_none()) {
                        let Some(n) = spec.arg(1).ident_name() else { return err("aesop: a rule set without a name") };
                        let names = &self.m.st_ref().names;
                        let n = names.display(names.erase_macro_scopes(n)).to_string();
                        let key = self.set_key(&n);
                        let off = spec.arg(0).nargs() > 0;
                        if off != enabled.contains(&key) {
                            let state = if off { "not active" } else { "already active" };
                            return err(format!("aesop: the rule set '{n}' is {state}"));
                        }
                        if off { enabled.remove(&key) } else { enabled.insert(key, ()) };
                    }
                }
                "config" => options = self.aesop_options(&clause.arg(3))?,
                "simp_config" => simp_config = Some(self.config_literal(&clause.arg(3), "Lean.Meta.Simp.Config")?),
                _ => return Err(unsupported("a clause of `aesop`")),
            }
        }
        let names = enabled.iter().map(|(k, _)| k.0).collect();
        let mut set = self.aesop_rule_set(names, g)?;
        if !added.is_empty() || !erased.is_empty() {
            let mut own = (*set).clone();
            for (i, rule) in added.iter().enumerate() {
                self.enter_goal(g);
                self.add_local_rule(&mut own, rule, i, g)?;
            }
            for rule in &erased {
                self.enter_goal(g);
                self.erase_rule(&mut own, rule)?;
            }
            set = Arc::new(own);
        }
        if options.destruct != T::Reducible {
            return Err(unsupported("`aesop` with `destructProductsTransparency`"));
        }
        let simp = if options.simp { Some(self.aesop_simp_ctx(&set, &options, simp_config, g)?) } else { None };
        let messages = self.messages.clone();
        let info = std::mem::replace(&mut self.info.enabled, false);
        let found = self.aesop_search(g, &set, &options, simp);
        // The search's states are Aesop's own, their messages and the steps of its tactics with them.
        self.info.enabled = info;
        self.messages = messages;
        goals.splice(0..1, found?);
        Ok(())
    }

    /// `Mathlib.Meta.proveFinsetNonempty`: a proof of `s.Nonempty` by the rules of `builtin` and `finsetNonempty`.
    pub(super) fn prove_finset_nonempty(&mut self, s: Expr) -> R<Option<Expr>> {
        let goal = self.mk_app_m("Finset.Nonempty", &[s])?;
        let messages = self.messages.clone();
        let info = std::mem::replace(&mut self.info.enabled, false);
        let lctx = self.m.lctx();
        let found = self.observing(|me| {
            let e = me.m.new_mvar(goal, crate::meta::MKind::Natural);
            let g = me.mvar_id(e);
            let mut enabled = crate::lean_map::LeanMap::default();
            for n in ["builtin", "finsetNonempty"] {
                let key = me.set_key(n);
                enabled.insert(key, ());
            }
            let set = me.aesop_rule_set(enabled.iter().map(|(k, _)| k.0).collect(), g)?;
            let options = Options { terminal: true, default_simp: false, ..Options::default() };
            let simp = Some(me.aesop_simp_ctx(&set, &options, None, g)?);
            if !me.aesop_search(g, &set, &options, simp)?.is_empty() {
                return err("aesop left goals");
            }
            Ok(me.m.instantiate_mvars(e))
        });
        self.m.set_lctx(lctx);
        self.info.enabled = info;
        self.messages = messages;
        found
    }

    fn set_key(&mut self, n: &str) -> SetName {
        let name = self.m.n(n);
        SetName(name, self.m.st_ref().names.lean_hash(name))
    }

    /// A configuration given as a term, when it is a literal.
    fn config_literal(&mut self, stx: &Syntax, of: &str) -> R<CfgVal> {
        // `{}` is also the empty set.
        let choice = self.m.n("choice");
        let stx = if stx.kind() == choice { stx.args().iter().find(|a| a.kind() == self.k.struct_inst).cloned() } else { Some(stx.clone()) };
        stx.and_then(|stx| self.config_value(&stx)).ok_or_else(|| unsupported(format!("a `{of}` that is not a literal")))
    }

    /// `elabOptions`.
    fn aesop_options(&mut self, stx: &Syntax) -> R<Options> {
        let refuse = || unsupported("an `Aesop.Options` that is not a literal");
        let CfgVal::Struct(fields) = self.config_literal(stx, "Aesop.Options")? else { return Err(refuse()) };
        let mut o = Options::default();
        let md = |v: &CfgVal| match v {
            CfgVal::Ctor(n, args) if args.is_empty() => match n.as_str() {
                "all" => Some(T::All),
                "default" => Some(T::Default),
                "reducible" => Some(T::Reducible),
                "instances" => Some(T::Instances),
                "none" => Some(T::None),
                _ => None,
            },
            _ => None,
        };
        for (field, value) in &fields {
            let known = match (field.as_str(), value) {
                ("maxRuleApplicationDepth", CfgVal::Nat(n)) => u32::try_from(*n).ok().map(|n| o.max_depth = n),
                ("maxRuleApplications", CfgVal::Nat(n)) => Some(o.max_rapps = *n as usize),
                ("maxGoals", CfgVal::Nat(n)) => Some(o.max_goals = *n as usize),
                ("maxNormIterations", CfgVal::Nat(n)) => Some(o.max_norm = *n as usize),
                ("maxSafePrefixRuleApplications", CfgVal::Nat(n)) => Some(o.max_prefix = *n as usize),
                ("applyHypsTransparency", v) => md(v).map(|t| o.apply_hyps = t),
                ("assumptionTransparency", v) => md(v).map(|t| o.assumption = t),
                ("destructProductsTransparency", v) => md(v).map(|t| o.destruct = t),
                ("introsTransparency?", CfgVal::Ctor(n, args)) => match (n.as_str(), &args[..]) {
                    ("none", []) => Some(o.intros = None),
                    ("some", [v]) => md(v).map(|t| o.intros = Some(t)),
                    _ => None,
                },
                ("terminal", CfgVal::Bool(b)) => Some(o.terminal = *b),
                ("warnOnNonterminal" | "traceScript", CfgVal::Bool(_)) => Some(()),
                ("enableSimp", CfgVal::Bool(b)) => Some(o.simp = *b),
                ("useSimpAll", CfgVal::Bool(b)) => Some(o.simp_all = *b),
                ("enableUnfold", CfgVal::Bool(b)) => Some(o.unfold = *b),
                ("useDefaultSimpSet", CfgVal::Bool(b)) => Some(o.default_simp = *b),
                ("strategy", CfgVal::Ctor(n, _)) if n == "bestFirst" => Some(()),
                _ => None,
            };
            if known.is_none() {
                return Err(unsupported(format!("the setting `{field}` of `aesop`")));
            }
        }
        Ok(o)
    }

    /// The context of the normalisation's `simp`: the default simp set and those of the rule sets.
    fn aesop_simp_ctx(&mut self, set: &RuleSet, options: &Options, config: Option<CfgVal>, g: u32) -> R<SimpCtx> {
        let null = Syntax::node(self.k.null, vec![]);
        let simp = self.m.n("simp");
        let kind = if options.simp_all { SimpKind::SimpAll } else { SimpKind::Simp };
        let mut ctx = if options.default_simp {
            self.mk_simp_context(&null, false, &null, kind, simp, &[g])?.ctx
        } else {
            let mut ctx = SimpCtx::new(Vec::new(), self.native_simp_config(&null, kind)?);
            ctx.only_base = true;
            ctx.simprocs = false;
            ctx
        };
        if let Some(CfgVal::Struct(fields)) = config {
            for (field, value) in &fields {
                if Self::set_simp_field(&mut ctx.cfg, field, value).is_none() {
                    return Err(unsupported(format!("the setting `{field}` of `aesop`'s `simp_config`")));
                }
            }
        } else if config.is_some() {
            return Err(unsupported("`aesop`'s `simp_config`"));
        }
        ctx.cfg.fail_if_unchanged = false;
        let mut procs = Vec::new();
        for &n in &set.names {
            let text = self.m.st_ref().names.display(n).to_string();
            let sets = self.m.n(&format!("aesop_{text}"));
            ctx.sets.push(sets);
            self.add_set_state(&mut ctx, sets);
            procs.push(self.m.n(&format!("aesop_{text}_proc")));
        }
        self.lean_meta_simprocs(&mut ctx, true, &procs, &[])?;
        for (term, stx) in &set.simp {
            if matches!(term, Term::Const(_)) {
                self.enter_goal(g);
                self.add_simp_term(&mut ctx, stx, options)?;
            }
        }
        ctx.erased.extend(set.simp_erased.iter().map(|&n| super::simp_stats::OriginId::Decl(n, false)));
        Ok(ctx)
    }

    /// `elabRuleTermForSimpMetaM`.
    fn add_simp_term(&mut self, ctx: &mut SimpCtx, term: &Syntax, options: &Options) -> R<()> {
        let kind = if options.simp_all { SimpKind::SimpAll } else { SimpKind::Simp };
        let lemma = self.stx(r#"(Lean.Parser.Tactic.simpLemma (null) (null) $t)"#, &[("t", One(term.clone()))]);
        let (mut sets, mut listed) = (Vec::new(), Vec::new());
        self.isolated(false, |me| {
            me.with_err_to_sorry(false, |me| me.with_synthesize(|me| me.elab_simp_args(ctx, &[lemma], true, kind, false, &mut sets, &mut listed)))
        })?;
        self.lean_meta_simprocs(ctx, true, &sets, &listed)
    }

    // The rules a call adds and erases.

    /// `RuleExpr.elab` and `foldBranches`.
    fn rule_branches(&mut self, stx: &Syntax, mut config: RuleConfig, out: &mut Vec<RuleConfig>) -> R<()> {
        self.rule_feature(&stx.arg(0), &mut config)?;
        match stx.nargs() {
            1 => out.push(config),
            2 => self.rule_branches(&stx.arg(1), config, out)?,
            _ => {
                for rule in stx.arg(2).args().iter().filter(|a| a.atom_val().is_none()) {
                    self.rule_branches(rule, config.clone(), out)?;
                }
            }
        }
        Ok(())
    }

    /// `Feature.elab` and `addFeature`.
    fn rule_feature(&mut self, stx: &Syntax, config: &mut RuleConfig) -> R<()> {
        let refuse = || unsupported("a feature of a rule of `aesop`");
        let kind = |me: &Self, stx: &Syntax| {
            let kind = me.m.st_ref().names.display(stx.kind()).to_string();
            kind.rsplit("Aesop.Frontend.Parser.").next().unwrap_or_default().replace(['«', '»'], "")
        };
        let stx = if kind(self, stx) == "choice" {
            // A word of the rule language is also an identifier.
            let words: Vec<&Syntax> = stx.args().iter().filter(|a| kind(self, a) != "featIdent").collect();
            let [word] = words[..] else { return Err(refuse()) };
            word.clone()
        } else {
            stx.clone()
        };
        let inner = stx.arg(0);
        match kind(self, &stx).as_str() {
            "featIdent" | "feature(_)" => {
                if config.term.is_some() {
                    return err("aesop: duplicate rule");
                }
                config.term = Some(if stx.nargs() == 1 { inner } else { stx.arg(1) });
            }
            _ => match kind(self, &inner).as_str() {
                "phaseSafe" => config.phase = Some(Phase::Safe),
                "phaseNorm" => config.phase = Some(Phase::Norm),
                "phaseUnsafe" => config.phase = Some(Phase::Unsafe),
                "priority_%" => {
                    let n = self.number(&inner.arg(0)).ok_or_else(refuse)?;
                    if n > 100 {
                        return err("aesop: a percentage is not between 0 and 100");
                    }
                    config.prio = Some(Prio::Percent(n as f64 / 100.0));
                }
                "priority-_" => {
                    let n = self.number(&inner.arg(1)).ok_or_else(refuse)?;
                    config.prio = Some(Prio::Penalty(if inner.arg(0).nargs() > 0 { -(n as i64) } else { n as i64 }));
                }
                "ruleSetsFeature" => {}
                "builder_option(Immediate:=[_])" => {
                    config.immediate = Some(inner.arg(4).args().iter().filter_map(|a| a.ident_name()).collect());
                }
                option @ ("builder_option(Transparency:=_)" | "builder_option(Transparency!:=_)") => {
                    let word = inner.arg(3);
                    let word = word.arg(0).arg(0);
                    let md = match word.atom_val().unwrap_or_default() {
                        "all" => T::All,
                        "default" => T::Default,
                        "reducible" => T::Reducible,
                        "instances" => T::Instances,
                        _ => return Err(refuse()),
                    };
                    config.transparency = Some((md, option.contains('!')));
                }
                word => {
                    let Some(builder) = word.strip_prefix("builder_name") else { return Err(refuse()) };
                    config.builder = Some(match builder {
                        "Default" => None,
                        _ => {
                            let builder = BUILDERS.iter().find(|b| format!("{b:?}") == builder);
                            Some(*builder.ok_or_else(refuse)?)
                        }
                    });
                }
            },
        }
        Ok(())
    }

    fn number(&self, stx: &Syntax) -> Option<u64> {
        super::syntax_cmds::decode_nat_lit(stx.arg(0).atom_val()?)
    }

    /// `elabGlobalRuleIdent?`.
    fn global_rule_ident(&mut self, stx: &Syntax) -> R<Option<Name>> {
        let Some(n) = stx.ident_name() else { return Ok(None) };
        let found = self.caught(|me| me.resolve_name(n, stx.pre(), &[]))?.unwrap_or_default();
        Ok(match &found[..] {
            [(e, fields)] if fields.is_empty() => self.m.st_ref().const_name(*e),
            _ => None,
        })
    }

    /// `elabInductiveRuleIdent?`: the inductive type that `stx` names or that what it names unfolds to.
    fn inductive_rule_ident(&mut self, stx: &Syntax, md: T) -> R<Option<(Name, Name)>> {
        let Some(decl) = self.global_rule_ident(stx)? else { return Ok(None) };
        let is_inductive = |me: &Self, n: Name| matches!(me.m.find(n).map(|c| &c.kind), Some(Kind::Induct { .. }));
        if is_inductive(self, decl) {
            return Ok(Some((decl, decl)));
        }
        let saved = self.m.save();
        let lctx = self.m.lctx();
        let found = self.at_transparency(md, |me| {
            let c = me.const_fresh(decl);
            let mut ty = me.m.infer(c)?;
            let mut app = c;
            loop {
                ty = me.m.whnf(ty)?;
                let E::Pi(n, bi, d, b) = me.m.st_ref().get(ty) else { break };
                let x = me.m.push_local(n, d, None, bi, false);
                ty = me.m.st().instantiate1(b, x);
                app = me.m.st().app(app, x);
            }
            let app = me.m.whnf(app)?;
            Ok(me.m.st_ref().head_const(app))
        });
        self.m.set_lctx(lctx);
        self.m.restore(saved);
        Ok(found?.filter(|&n| is_inductive(self, n)).map(|n| (decl, n)))
    }

    /// `validateForAdditionalRules`, `buildLocalRule` and `LocalRuleSet.add`.
    fn add_local_rule(&mut self, set: &mut RuleSet, config: &RuleConfig, place: usize, g: u32) -> R<()> {
        let Some(term) = &config.term else { return err("aesop: missing rule") };
        let simp = config.builder == Some(Some(Builder::Simp));
        let (phase, prio) = match (config.phase, config.prio) {
            (Some(phase), Some(prio)) => (phase, prio),
            (None, prio) if simp => (Phase::Norm, prio.unwrap_or(Prio::Penalty(1000))),
            (Some(phase), None) if simp => (phase, Prio::Penalty(1000)),
            (Some(Phase::Unsafe), None) => (Phase::Unsafe, Prio::Percent(0.5)),
            (Some(phase), None) => (phase, Prio::Penalty(1)),
            (None, Some(prio @ Prio::Percent(_))) => (Phase::Unsafe, prio),
            (None, _) => return err("aesop: phase (safe/unsafe/norm) not specified."),
        };
        if (phase == Phase::Unsafe) != matches!(prio, Prio::Percent(_)) {
            return err("aesop: a priority that the phase does not take");
        }
        let build = Build { term, phase, prio, config, place, g };
        if let Some(Some(builder)) = config.builder {
            return self.build_rule(set, &build, builder);
        }
        // `RuleBuilder.default`: the first that takes the term.
        let builders: &[Builder] = match phase {
            Phase::Norm => &[Builder::Constructors, Builder::Tactic, Builder::Simp, Builder::Apply],
            _ => &[Builder::Constructors, Builder::Tactic, Builder::Apply],
        };
        for &builder in builders {
            if self.observing(|me| me.build_rule(set, &build, builder))?.is_some() {
                return Ok(());
            }
        }
        err("aesop: unable to interpret a term as a rule")
    }

    fn build_rule(&mut self, set: &mut RuleSet, b: &Build, builder: Builder) -> R<()> {
        let option = |known: bool| if known { Ok(()) } else { Err(unsupported("an option of a rule builder of `aesop`")) };
        option(b.config.immediate.is_none() || matches!(builder, Builder::Forward | Builder::Destruct))?;
        option(b.config.transparency.is_none() || matches!(builder, Builder::Apply | Builder::Constructors | Builder::Cases))?;
        let index_md = b.config.transparency.filter(|t| t.1).map_or(T::Reducible, |t| t.0);
        let given = b.config.transparency.map(|t| t.0);
        // `mkFreshId`, after the names it gave the environment's rules.
        let fresh = |me: &mut Self| {
            let base = me.m.n("_uniq");
            me.m.st().names.num(base, 1_000_000_000 + b.place as u64)
        };
        let null_modes = |modes: Vec<(RuleIndex, Vec<Key>)>| if index_md == T::Reducible { modes } else { vec![(RuleIndex::Unindexed, Vec::new())] };
        match builder {
            Builder::Constructors => {
                let Some((_, ind)) = self.inductive_rule_ident(b.term, T::Default)? else { return err("aesop: not an inductive type") };
                let Some(Kind::Induct { ctors, .. }) = self.m.find(ind).map(|c| c.kind.clone()) else { return err("aesop: not an inductive type") };
                let mut modes = Vec::new();
                for &c in &ctors {
                    let e = self.const_fresh(c);
                    let ty = self.m.infer(e)?;
                    modes.push((RuleIndex::Target, self.conclusion_keys(ty)?));
                }
                let name = RuleName { name: ind, builder, phase: b.phase, local: false };
                let tac = Tac::Constructors(ctors, given.unwrap_or(T::Default));
                set.add(Rule { name, prio: b.prio, tac }, &null_modes(modes));
            }
            Builder::Cases => {
                if b.phase == Phase::Norm {
                    return err("aesop: cases builder cannot currently be used for norm rules.");
                }
                let md = given.unwrap_or(T::Reducible);
                let Some((decl, ind)) = self.inductive_rule_ident(b.term, md)? else { return err("aesop: not an inductive type") };
                if decl != ind {
                    return Err(unsupported("a `cases` rule of `aesop` for a synonym of an inductive type"));
                }
                let rec = matches!(self.m.find(ind).map(|c| &c.kind), Some(Kind::Induct { is_rec: true, .. }));
                let c = self.const_fresh(ind);
                let ty = self.m.infer(c)?;
                let (ms, _, _) = self.at_transparency(T::Reducible, |me| me.open_premises(ty))?;
                let app = self.m.st().apps(c, &ms);
                let keys = self.m.dt_path(app, false)?;
                let name = RuleName { name: decl, builder, phase: b.phase, local: false };
                set.add(Rule { name, prio: b.prio, tac: Tac::Cases { ind, md, rec } }, &null_modes(vec![(RuleIndex::Hyp, keys)]));
            }
            Builder::Tactic => {
                if b.term.ident_name().is_some() {
                    let Some(c) = self.global_rule_ident(b.term)? else { return err("aesop: tactic builder: not a constant") };
                    let ty = self.m.find(c).map(|c| c.ty);
                    let head = ty.and_then(|t| self.m.st_ref().head_const(t)).map(|n| self.m.st_ref().names.display(n).to_string());
                    if head.is_some_and(|h| h.starts_with("Lean.") || h.starts_with("Aesop.")) {
                        return Err(unsupported("a tactic of the environment as a rule of `aesop`"));
                    }
                    return err("aesop: tactic builder: not a tactic");
                }
                if b.term.kind() != self.m.n("Lean.Parser.Term.byTactic") {
                    return err("aesop: tactic builder: not a tactic");
                }
                let name = RuleName { name: fresh(self), builder, phase: b.phase, local: false };
                set.add(Rule { name, prio: b.prio, tac: Tac::Stx(b.term.arg(1)) }, &[(RuleIndex::Unindexed, Vec::new())]);
            }
            Builder::Simp => {
                if b.phase != Phase::Norm {
                    return err("aesop: simp builder can only construct 'norm' rules");
                }
                match self.global_rule_ident(b.term)? {
                    Some(c) => {
                        if b.prio != Prio::Penalty(1000) {
                            return Err(unsupported("a priority of a `simp` rule of `aesop`"));
                        }
                        set.simp.push((Term::Const(c), b.term.clone()));
                    }
                    None => {
                        self.aesop_term(b.g, b.term)?;
                        set.simp.push((Term::Stx(b.term.clone()), b.term.clone()));
                    }
                }
            }
            Builder::Unfold => {
                let Some(c) = self.global_rule_ident(b.term)? else { return err("aesop: unfold builder: not a constant") };
                let thm = self.unfold_eqn_for(c, false)?;
                Arc::make_mut(&mut set.unfold).insert(c, thm);
            }
            Builder::Apply | Builder::Forward | Builder::Destruct => {
                let e = self.aesop_term(b.g, b.term)?;
                let (name, term, local) = match self.m.st_ref().get(e) {
                    E::Const(c, _) => (c, Term::Const(c), false),
                    E::FVar(x) => (self.m.local_name(self.m.lctx(), x), Term::Stx(b.term.clone()), true),
                    _ => (fresh(self), Term::Stx(b.term.clone()), true),
                };
                let name = RuleName { name, builder, phase: b.phase, local };
                let ty = self.m.infer(e)?;
                if builder == Builder::Apply {
                    let modes = vec![(RuleIndex::Target, self.conclusion_keys(ty)?)];
                    set.add(Rule { name, prio: b.prio, tac: Tac::Apply(term, given.unwrap_or(T::Default)) }, &null_modes(modes));
                } else {
                    let immediate = self.immediate_premises(ty, b.config.immediate.as_deref())?;
                    let rule = self.forward_rule(b.g, name, b.prio, term, builder == Builder::Destruct, &immediate)?;
                    set.add_forward(rule);
                }
            }
        }
        Ok(())
    }

    /// `getConclusionDiscrTreeKeys`.
    fn conclusion_keys(&mut self, ty: Expr) -> R<Vec<Key>> {
        let ty = self.m.instantiate_mvars(ty);
        let (_, _, end) = self.open_premises(ty)?;
        self.m.dt_path(end, false)
    }

    /// `getImmediatePremises`: the premises named, or those that no later one depends on.
    fn immediate_premises(&mut self, ty: Expr, given: Option<&[Name]>) -> R<Vec<usize>> {
        let ty = self.m.instantiate_mvars(ty);
        let mut names = Vec::new();
        let mut t = ty;
        while let E::Pi(n, _, _, b) = self.m.st_ref().get(t) {
            names.push(n);
            t = b;
        }
        if let Some(given) = given {
            if !given.iter().all(|n| names.contains(n)) {
                return err("aesop: forward builder: function does not have arguments with these names");
            }
            return Ok((0..names.len()).filter(|&i| given.contains(&names[i])).collect());
        }
        let (ms, bis, _) = self.open_premises(ty)?;
        let ids: Vec<u32> = ms.iter().map(|&m| self.mvar_id(m)).collect();
        let mut out = Vec::new();
        for i in 0..ids.len() {
            if bis[i] == BI::Inst {
                continue;
            }
            let used = (i + 1..ids.len()).any(|j| {
                let t = self.m.mdecl(ids[j]).ty;
                bis[j] != BI::Inst && self.m.get_mvars(t).contains(&ids[i])
            });
            if !used {
                out.push(i);
            }
        }
        Ok(out)
    }

    /// `toRuleFilter` and `LocalRuleSet.erase`.
    fn erase_rule(&mut self, set: &mut RuleSet, config: &RuleConfig) -> R<()> {
        let Some(term) = config.term.as_ref().filter(|t| t.ident_name().is_some()) else {
            return err("aesop: erase rule must be a name, not a composite term");
        };
        let found = self.resolve_name(term.ident_name().unwrap_or(Name::ANON), term.pre(), &[])?;
        let [(e, fields)] = &found[..] else { return err("aesop: unknown identifier") };
        let (name, local) = match self.m.st_ref().get(*e) {
            _ if !fields.is_empty() => return err("aesop: unknown identifier"),
            E::Const(c, _) => (c, false),
            E::FVar(x) => (self.m.local_name(self.m.lctx(), x), true),
            _ => return err("aesop: unknown identifier"),
        };
        let builder = match config.builder {
            Some(None) => return err("aesop: default cannot be used when erasing rules."),
            b => b.flatten(),
        };
        let takes = |b: Builder| builder.is_none_or(|x| x == b);
        let matches = |n: &RuleName| {
            n.name == name && n.local == local && takes(n.builder) && config.phase.is_none_or(|p| p == n.phase)
        };
        let mut any = false;
        for (rule, erased) in set.rules.iter().zip(&mut set.erased) {
            if !*erased && matches(&rule.name) {
                (*erased, any) = (true, true);
            }
        }
        for (rule, erased) in set.forward.iter().zip(&mut set.forward_erased) {
            if !*erased && matches(&rule.name) {
                (*erased, any) = (true, true);
            }
        }
        let norm = config.phase.is_none_or(|p| p == Phase::Norm);
        if !local && norm && takes(Builder::Unfold) && set.unfold.contains_key(&name) {
            Arc::make_mut(&mut set.unfold).remove(&name);
            any = true;
        }
        if takes(Builder::Simp) {
            if set.simp.iter().any(|(t, _)| matches!(t, Term::Const(c) if *c == name)) {
                return Err(unsupported("a rule that a call of `aesop` adds and erases"));
            }
            if !local {
                let simp = self.m.n("simp");
                if self.in_simp_set(simp, name) {
                    set.simp_erased.push(name);
                    any = true;
                }
                for n in set.names.clone() {
                    let text = self.m.st_ref().names.display(n).to_string();
                    let own = self.m.n(&format!("aesop_{text}"));
                    if self.in_simp_set(own, name) {
                        return Err(unsupported("a `simp` rule of a rule set erased from `aesop`"));
                    }
                }
            }
        }
        if any { Ok(()) } else { err("aesop: a rule to erase is not registered in any rule set.") }
    }

    /// `SimpTheorems.containsDecl`.
    fn in_simp_set(&self, set: Name, decl: Name) -> bool {
        self.with_simp_scope(|scope| {
            self.m.simp_set(set).is_some_and(|s| s.has_lemma(decl, false, scope) || s.unfolds(decl) || s.unfold_thms(decl).is_some())
        })
    }

    // Running tactics and terms as Aesop does, each in an elaborator state of its own.

    /// `TermElabM.run'`: `f` with nothing pending, what it leaves pending dropped.
    fn isolated<X>(&mut self, recover: bool, f: impl FnOnce(&mut Self) -> R<X>) -> R<X> {
        let lctx = self.m.lctx();
        let pending = std::mem::take(&mut self.pending);
        let (synth, refs) = (self.synth.clone(), self.synth_refs.clone());
        let (levels, errors) = (self.level_errors.clone(), self.mvar_errors.clone());
        let run = std::mem::replace(&mut self.run_tactics, false);
        let old = std::mem::replace(&mut self.tactic_recover, recover);
        let r = self.with_tactic_context(lctx, f);
        self.tactic_recover = old;
        self.run_tactics = run;
        self.pending = pending;
        (self.synth, self.synth_refs) = (synth, refs);
        (self.level_errors, self.mvar_errors) = (levels, errors);
        self.m.set_lctx(lctx);
        r
    }

    /// `Elab.Tactic.run g tac |>.run'`.
    fn isolated_tactic(&mut self, g: u32, recover: bool, f: impl FnOnce(&mut Self, &mut Goals) -> R<()>) -> R<Goals> {
        self.enter_goal(g);
        let mut goals = vec![g];
        let r = self.isolated(recover, |me| {
            me.with_err_to_sorry(recover, |me| {
                f(me, &mut goals)?;
                me.synthesize(Postpone::No)
            })
        });
        match r {
            Err(ex) if !ex.is_abort_tactic() => Err(ex),
            _ => {
                self.prune(&mut goals);
                Ok(goals)
            }
        }
    }

    /// `elabRuleTermForApplyLikeMetaM`.
    fn aesop_term(&mut self, g: u32, stx: &Syntax) -> R<Expr> {
        self.enter_goal(g);
        let e = self.isolated(true, |me| {
            me.with_err_to_sorry(false, |me| me.with_synthesize(|me| me.elab_term_for_apply(stx, Postpone::No)))
        })?;
        Ok(self.m.instantiate_mvars(e))
    }
}

/// What `build_rule` makes a rule of.
struct Build<'a> {
    term: &'a Syntax,
    phase: Phase,
    prio: Prio,
    config: &'a RuleConfig,
    place: usize,
    g: u32,
}

/// The name of a rule set, with Lean's hash of it.
#[derive(PartialEq, Eq, Clone, Copy)]
struct SetName(Name, u64);

impl crate::lean_map::LeanHash for SetName {
    fn lean_hash(&self) -> u64 {
        self.1
    }
}
