//! Aesop's search: the tree of goals and rule applications (`Aesop/Tree`), the queue, normalisation, and what is taken
//! over from the tree at the end.
//!
//! A node keeps the state of the metavariables after it as a point; a rule runs at the point of the node before it.

use super::forward::{FMatch, ForwardState, add_matches, cluster};
use super::rules::{Application, Subgoal};
use super::{Options, Phase, Prio, Rule, RuleSet, Tac, compare_percent};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::simp::SimpCtx;
use crate::expr::Expr;
use crate::level::Level;
use crate::meta::{R, err};
use rustc_hash::{FxHashMap, FxHashSet};
use std::cmp::Ordering;
use std::collections::VecDeque;
use std::sync::Arc;

#[derive(Clone, Copy, PartialEq)]
enum State {
    Unknown,
    Proven,
    Unprovable,
}

/// `NormalizationState`.
enum Normal<P> {
    Not,
    Goal(u32, P),
    Proven(P),
}

struct Goal<P> {
    id: usize,
    original: usize,
    parent: usize,
    children: Vec<usize>,
    depth: u32,
    state: State,
    irrelevant: bool,
    forced: bool,
    pre: u32,
    normal: Normal<P>,
    mvars: Vec<u32>,
    forward: ForwardState,
    matches: Vec<Arc<FMatch>>,
    prob: f64,
    added: usize,
    /// 0 when it was not expanded yet.
    expanded: usize,
    selected: bool,
    queue: VecDeque<Queued<P>>,
}

impl<P> Goal<P> {
    /// `currentGoal`.
    fn current(&self) -> u32 {
        match self.normal {
            Normal::Goal(g, _) => g,
            _ => self.pre,
        }
    }
}

struct Rapp<P> {
    parent: usize,
    children: Vec<usize>,
    state: State,
    irrelevant: bool,
    safe: bool,
    preprocess: bool,
    point: P,
    introduced: Vec<u32>,
    assigned: Vec<u32>,
}

struct Cluster {
    parent: Option<usize>,
    goals: Vec<usize>,
    state: State,
    irrelevant: bool,
}

/// A rule selected for a goal, with the hypotheses it was found by.
#[derive(Clone)]
struct Selected {
    rule: Arc<Rule>,
    hyps: Vec<u32>,
}

/// `UnsafeQueueEntry`.
enum Queued<P> {
    Rule(Selected),
    Postponed(Arc<Rule>, Vec<Application<P>>),
}

/// `postponedSafeRuleSuccessProbability`.
const POSTPONED: f64 = 0.9;

/// `unificationGoalPenalty`.
const PENALTY: f64 = 0.8;

struct Tree<P> {
    goals: Vec<Goal<P>>,
    rapps: Vec<Rapp<P>>,
    clusters: Vec<Cluster>,
    root: P,
    ids: usize,
    introduced: FxHashSet<u32>,
    iteration: usize,
    queue: Heap,
}

// `Batteries.BinomialHeap`: which of two goals that `le` does not tell apart comes first is what its shape says.

#[derive(Clone, Copy)]
struct Active {
    goal: usize,
    priority: f64,
    expanded: usize,
    added: usize,
}

impl Active {
    fn le(&self, h: &Active) -> bool {
        match compare_percent(self.priority, h.priority) {
            Ordering::Greater => true,
            Ordering::Less => false,
            Ordering::Equal => self.expanded <= h.expanded || (self.expanded == h.expanded && self.added <= h.added),
        }
    }
}

/// A tree of the forest: its root and its children, those of the highest rank first.
struct Node {
    a: Active,
    children: Vec<Node>,
}

/// The trees by increasing rank.
#[derive(Default)]
struct Heap(VecDeque<Node>);

impl Node {
    fn rank(&self) -> usize {
        self.children.len()
    }

    fn combine(self, o: Node) -> Node {
        let (mut root, child) = if self.a.le(&o.a) { (self, o) } else { (o, self) };
        root.children.insert(0, child);
        root
    }
}

impl Heap {
    fn insert(&mut self, a: Active) {
        let rest = std::mem::take(&mut self.0);
        self.0 = Heap::merge(VecDeque::from([Node { a, children: Vec::new() }]), rest);
    }

    fn merge(mut s: VecDeque<Node>, mut t: VecDeque<Node>) -> VecDeque<Node> {
        let mut out = VecDeque::new();
        loop {
            let (Some(x), Some(y)) = (s.front(), t.front()) else {
                out.extend(s);
                out.extend(t);
                return out;
            };
            let (r, q) = (x.rank(), y.rank());
            if r != q {
                let from = if r < q { &mut s } else { &mut t };
                out.extend(from.pop_front());
                continue;
            }
            let (Some(x), Some(y)) = (s.pop_front(), t.pop_front()) else { return out };
            let node = x.combine(y);
            let beyond = |h: &VecDeque<Node>| h.front().is_none_or(|n| n.rank() > r + 1);
            match (beyond(&s), beyond(&t)) {
                (true, false) => s.push_front(node),
                (false, true) => t.push_front(node),
                _ => out.push_back(node),
            }
        }
    }

    fn pop(&mut self) -> Option<Active> {
        let mut min = 0;
        for i in 1..self.0.len() {
            if !self.0[min].a.le(&self.0[i].a) {
                min = i;
            }
        }
        let node = self.0.remove(min)?;
        let rest = std::mem::take(&mut self.0);
        self.0 = Heap::merge(node.children.into_iter().rev().collect(), rest);
        Some(node.a)
    }
}

/// A place in the tree.
#[derive(Clone, Copy)]
enum At {
    Goal(usize),
    Rapp(usize),
    Cluster(usize),
}

impl<P: Clone> Tree<P> {
    fn has_safe_rapp(&self, g: usize) -> bool {
        self.goals[g].children.iter().any(|&r| self.rapps[r].safe)
    }

    /// `isExhausted`.
    fn exhausted(&self, g: usize) -> bool {
        (self.goals[g].selected && self.goals[g].queue.is_empty()) || self.has_safe_rapp(g)
    }

    fn active(&self, g: usize) -> bool {
        !(self.goals[g].irrelevant || self.exhausted(g))
    }

    fn enqueue(&mut self, g: usize) {
        let goal = &self.goals[g];
        let priority = goal.prob * PENALTY.powi(goal.mvars.len() as i32);
        self.queue.insert(Active { goal: g, priority, expanded: goal.expanded, added: goal.added });
    }

    fn mark_irrelevant(&mut self, at: At) {
        let mut todo = vec![at];
        while let Some(at) = todo.pop() {
            let (flag, children): (&mut bool, Vec<At>) = match at {
                At::Goal(i) => {
                    let g = &mut self.goals[i];
                    (&mut g.irrelevant, g.children.iter().map(|&r| At::Rapp(r)).collect())
                }
                At::Rapp(i) => {
                    let r = &mut self.rapps[i];
                    (&mut r.irrelevant, r.children.iter().map(|&c| At::Cluster(c)).collect())
                }
                At::Cluster(i) => {
                    let c = &mut self.clusters[i];
                    (&mut c.irrelevant, c.goals.iter().map(|&g| At::Goal(g)).collect())
                }
            };
            if !std::mem::replace(flag, true) {
                todo.extend(children);
            }
        }
    }

    /// `markProvenCore`.
    fn mark_proven(&mut self, at: At) {
        let mut next = Some(at);
        while let Some(at) = next {
            match at {
                At::Goal(i) => {
                    let g = &mut self.goals[i];
                    (g.state, g.irrelevant) = (State::Proven, true);
                    next = Some(At::Cluster(g.parent));
                    for r in g.children.clone() {
                        self.mark_irrelevant(At::Rapp(r));
                    }
                }
                At::Rapp(i) => {
                    if !self.rapps[i].children.iter().all(|&c| self.clusters[c].state == State::Proven) {
                        return;
                    }
                    let r = &mut self.rapps[i];
                    (r.state, r.irrelevant) = (State::Proven, true);
                    next = Some(At::Goal(r.parent));
                }
                At::Cluster(i) => {
                    let c = &mut self.clusters[i];
                    (c.state, c.irrelevant) = (State::Proven, true);
                    next = c.parent.map(At::Rapp);
                    for g in c.goals.clone() {
                        self.mark_irrelevant(At::Goal(g));
                    }
                }
            }
        }
    }

    /// `Goal.isUnprovableNoCache`.
    fn unprovable(&self, g: usize) -> bool {
        self.goals[g].forced
            || (self.exhausted(g) && self.goals[g].children.iter().all(|&r| self.rapps[r].state == State::Unprovable))
    }

    /// `GoalRef.markUnprovable`.
    fn mark_unprovable(&mut self, g: usize) {
        let goal = &mut self.goals[g];
        (goal.state, goal.irrelevant) = (State::Unprovable, true);
        let mut next = Some(At::Cluster(goal.parent));
        for r in goal.children.clone() {
            self.mark_irrelevant(At::Rapp(r));
        }
        while let Some(at) = next {
            match at {
                At::Goal(i) => {
                    if !self.unprovable(i) {
                        return;
                    }
                    let g = &mut self.goals[i];
                    (g.state, g.irrelevant) = (State::Unprovable, true);
                    next = Some(At::Cluster(g.parent));
                }
                At::Rapp(i) => {
                    let r = &mut self.rapps[i];
                    (r.state, r.irrelevant) = (State::Unprovable, true);
                    next = Some(At::Goal(r.parent));
                    for c in r.children.clone() {
                        self.mark_irrelevant(At::Cluster(c));
                    }
                }
                At::Cluster(i) => {
                    if !self.clusters[i].goals.iter().all(|&g| self.goals[g].state == State::Unprovable) {
                        return;
                    }
                    let c = &mut self.clusters[i];
                    (c.state, c.irrelevant) = (State::Unprovable, true);
                    next = c.parent.map(At::Rapp);
                }
            }
        }
    }

    /// `getGoalsToCopy`.
    fn goals_to_copy(&self, assigned: &[u32], start: usize) -> R<Vec<usize>> {
        if assigned.is_empty() {
            return Ok(Vec::new());
        }
        let mut unseen = assigned.to_vec();
        let (mut path, mut ids) = (Vec::new(), Vec::new());
        let mut g = start;
        loop {
            ids.push(self.goals[g].original);
            let Some(r) = self.clusters[self.goals[g].parent].parent else { break };
            path.push(r);
            unseen.retain(|m| !self.rapps[r].introduced.contains(m));
            if unseen.is_empty() {
                break;
            }
            g = self.rapps[r].parent;
        }
        if unseen.iter().any(|m| !self.goals[0].mvars.contains(m)) {
            return err("aesop: internal error: introducing rapps not found for some mvars");
        }
        let mut out: Vec<usize> = Vec::new();
        for r in path {
            for &g in self.rapps[r].children.iter().flat_map(|&c| &self.clusters[c].goals) {
                let id = self.goals[g].original;
                if !ids.contains(&id) && self.goals[g].mvars.iter().any(|m| assigned.contains(m)) {
                    ids.push(id);
                    out.push(g);
                }
            }
        }
        Ok(out)
    }

    /// `treeHasProgress`.
    fn has_progress(&self) -> bool {
        let mut todo = vec![0];
        while let Some(g) = todo.pop() {
            let goal = &self.goals[g];
            if matches!(goal.normal, Normal::Goal(post, _) if post != goal.pre) {
                return true;
            }
            for r in goal.children.iter().map(|&r| &self.rapps[r]) {
                if r.preprocess {
                    todo.extend(r.children.iter().flat_map(|&c| &self.clusters[c].goals));
                } else if r.safe {
                    return true;
                }
            }
        }
        false
    }
}

/// What the search works with.
pub(super) struct Call<'a> {
    pub set: &'a RuleSet,
    pub options: &'a Options,
    pub simp: Option<SimpCtx>,
}

/// `NormSeqResult`.
enum Step {
    Proven,
    Changed(u32),
    Unchanged,
}

/// The state of `NormM`.
struct NormState {
    forward: ForwardState,
    matches: Vec<Arc<FMatch>>,
}

/// What `copyExprMVar` takes over.
enum Copied {
    Value(Expr),
    Delayed(Vec<u32>, u32),
}

/// `extractProof` and `extractSafePrefix`.
#[derive(Default)]
struct Extraction {
    declared: FxHashSet<u32>,
    copied: FxHashMap<u32, Copied>,
    order: Vec<u32>,
    levels: Vec<(u32, Level)>,
    goals: Vec<u32>,
}

impl<C: Core> Elab<C> {
    /// `search`: the goals that are left.
    pub(super) fn aesop_search(&mut self, g: u32, set: &RuleSet, options: &Options, simp: Option<SimpCtx>) -> R<Vec<u32>> {
        let call = Call { set, options, simp };
        self.enter_goal(g);
        let elab = self.save_elab();
        let root = self.m.point();
        let r = self.aesop_run(&call, g, root.clone());
        let env = self.env_forward(&elab.env);
        self.restore_elab(&elab);
        self.replay_env(&env);
        self.m.goto_point(&root);
        let (extraction, complete) = r?;
        for (l, value) in extraction.levels {
            if self.m.lassignment(l).is_none() {
                self.m.lassign_set(l, value);
            }
        }
        for m in extraction.order {
            if self.m.is_assigned(m) || self.m.delayed(m).is_some() {
                continue;
            }
            match &extraction.copied[&m] {
                Copied::Value(e) => self.m.assign(m, *e),
                Copied::Delayed(xs, pending) => self.m.assign_delayed(m, xs.clone().into(), *pending),
            }
        }
        if complete {
            let e = self.m.st().mvar(g);
            let e = self.m.instantiate_mvars(e);
            if self.m.st_ref().has_mvar(e) {
                return err("aesop: internal error: extracted proof has metavariables.");
            }
        }
        Ok(extraction.goals)
    }

    fn aesop_run(&mut self, call: &Call, g: u32, root: C::Point) -> R<(Extraction, bool)> {
        let (forward, matches) = self.initial_forward_state(call.set, g)?;
        let mvars = self.goal_mvars(g);
        let mut tree = Tree {
            goals: Vec::new(),
            rapps: Vec::new(),
            clusters: vec![Cluster { parent: None, goals: vec![0], state: State::Unknown, irrelevant: false }],
            root,
            ids: 1,
            introduced: FxHashSet::default(),
            iteration: 1,
            queue: Heap::default(),
        };
        tree.goals.push(new_goal(0, None, 0, 0, g, mvars, (forward, matches), 1.0, 1));
        tree.enqueue(0);
        let t = &mut tree;
        let mut deep = false;
        let options = call.options;
        let reached = |max: usize, n: usize| max != 0 && n >= max;
        let what = loop {
            if t.goals[0].state == State::Unprovable {
                break if deep { "failed to prove the goal. Some goals were not explored because the maximum rule application depth was reached." } else { "failed to prove the goal after exhaustive search." };
            }
            if t.clusters[0].state == State::Proven {
                let mut out = Extraction::default();
                self.extract(t, 0, false, &mut out)?;
                return Ok((out, true));
            }
            if reached(options.max_goals, t.goals.len()) {
                break "maximum number of goals reached.";
            }
            if reached(options.max_rapps, t.rapps.len()) {
                break "maximum number of rule applications reached.";
            }
            let g = loop {
                let Some(next) = t.queue.pop() else { return err("aesop/expandNextGoal: internal error: no active goals left") };
                if t.active(next.goal) {
                    break next.goal;
                }
            };
            if options.max_depth != 0 && t.goals[g].depth >= options.max_depth {
                t.goals[g].forced = true;
                t.mark_unprovable(g);
                deep = true;
            } else {
                self.with_inc_rec_depth(|me| me.expand_goal(call, t, g))?;
                t.goals[g].expanded = t.iteration;
                if t.active(g) {
                    t.enqueue(g);
                }
            }
            t.iteration += 1;
        };
        // `handleNonfatalError`.
        let mut rapps = 0;
        self.expand_safe_prefix(call, t, 0, &mut rapps)?;
        if options.terminal {
            return err(format!("Tactic `aesop` failed, {what}"));
        }
        if !t.has_progress() {
            return err("Tactic `aesop` failed, made no progress");
        }
        let mut out = Extraction::default();
        self.extract(t, 0, true, &mut out)?;
        Ok((out, false))
    }

    /// The state that `t.goals[g]` was made in.
    fn go_parent(&mut self, t: &Tree<C::Point>, g: usize) {
        let point = match t.clusters[t.goals[g].parent].parent {
            Some(r) => t.rapps[r].point.clone(),
            None => t.root.clone(),
        };
        self.m.goto_point(&point);
    }

    /// `getMVarDependencies`.
    fn goal_mvars(&mut self, g: u32) -> Vec<u32> {
        self.dependencies(g, false)
    }

    fn dependencies(&mut self, g: u32, delayed: bool) -> Vec<u32> {
        let mut out: Vec<u32> = Vec::new();
        let mut done = FxHashSet::default();
        let mut hyps = FxHashSet::default();
        let mut todo = vec![g];
        while let Some(m) = todo.pop() {
            if !done.insert(m) {
                continue;
            }
            let decl = self.m.mdecl(m);
            let (ty, lctx) = (decl.ty, decl.lctx);
            let mut es = vec![ty];
            for x in self.m.ctx_fvars(lctx) {
                if hyps.insert(x) {
                    let d = self.m.fdecl(x);
                    es.push(d.ty);
                    es.extend(d.val);
                }
            }
            for e in es {
                if self.m.st_ref().has_mvar(e) {
                    for &m in self.m.get_mvars(e).iter() {
                        if !out.contains(&m) {
                            out.push(m);
                        }
                        todo.push(m);
                    }
                }
            }
            if let Some(pending) = self.m.delayed(m).map(|d| d.pending) {
                if delayed && !self.m.is_assigned(pending) && self.m.delayed(pending).is_none() && !out.contains(&pending) {
                    out.push(pending);
                }
                todo.push(pending);
            }
        }
        out
    }

    // Expansion.

    /// `expandGoal`.
    fn expand_goal(&mut self, call: &Call, t: &mut Tree<C::Point>, g: usize) -> R<()> {
        if self.normalize(call, t, g)? {
            return Ok(());
        }
        let postponed = if t.goals[g].selected {
            Vec::new()
        } else {
            match self.first_safe_rule(call, t, g)? {
                None => return Ok(()),
                Some(postponed) => postponed,
            }
        };
        self.first_unsafe_rule(call, t, g, postponed)
    }

    /// The goal after normalisation, its state current.
    fn go_normal(&mut self, t: &Tree<C::Point>, g: usize) -> R<u32> {
        let Normal::Goal(goal, point) = &t.goals[g].normal else {
            return err("aesop: internal error during expansion: expected goal to be normalised (but not proven by normalisation).");
        };
        let (goal, point) = (*goal, point.clone());
        self.m.goto_point(&point);
        self.enter_goal(goal);
        Ok(goal)
    }

    /// `GoalRef.updateForwardState`.
    fn update_forward(&mut self, call: &Call, t: &mut Tree<C::Point>, g: usize, phase: Phase) -> R<()> {
        if call.set.forward.is_empty() {
            return Ok(());
        }
        let goal = self.go_normal(t, g)?;
        let new = self.forward_update(call.set, &mut t.goals[g].forward, goal, phase)?;
        add_matches(&mut t.goals[g].matches, new);
        Ok(())
    }

    /// `runRuleTac` in the state now, which it leaves as it was.
    fn run_rule(&mut self, call: &Call, g: u32, rule: &Selected) -> R<Option<Vec<Application<C::Point>>>> {
        let saved = self.save_elab();
        self.enter_goal(g);
        let r = self.caught(|me| me.rule_tac(call, g, &rule.rule, &rule.hyps));
        let r = r?.filter(|apps| !apps.is_empty());
        // The declarations that the rule made stay, as they do in the state it left.
        let env = r.is_some().then(|| self.env_forward(&saved.env));
        self.restore_elab(&saved);
        if let Some(env) = env {
            self.replay_env(&env);
        }
        Ok(r)
    }

    /// `runFirstSafeRule`: the safe rules that are postponed, or nothing when one was applied.
    fn first_safe_rule(&mut self, call: &Call, t: &mut Tree<C::Point>, g: usize) -> R<Option<Vec<Queued<C::Point>>>> {
        self.update_forward(call, t, g, Phase::Safe)?;
        let rules = if g == 0 {
            vec![Selected { rule: Arc::new(self.preprocess_rule()), hyps: Vec::new() }]
        } else {
            let goal = self.go_normal(t, g)?;
            self.applicable(call.set, &t.goals[g].matches, goal, Phase::Safe)?
        };
        let mut postponed = Vec::new();
        for rule in rules {
            let goal = self.go_normal(t, g)?;
            let Some(apps) = self.run_rule(call, goal, &rule)? else { continue };
            let [app] = &apps[..] else { continue };
            self.m.goto_point(&app.point);
            if t.goals[g].mvars.iter().any(|&m| self.m.is_assigned(m) || self.m.delayed(m).is_some()) {
                postponed.push(Queued::Postponed(rule.rule, apps));
                continue;
            }
            self.add_rapps(call, t, g, &rule.rule, true, 1.0, apps)?;
            return Ok(None);
        }
        Ok(Some(postponed))
    }

    fn preprocess_rule(&mut self) -> Rule {
        let name = self.m.n("Aesop.BuiltinRule.preprocess");
        let name = super::RuleName { name, builder: super::Builder::Tactic, phase: Phase::Safe, local: false };
        Rule { name, prio: Prio::Penalty(0), tac: Tac::Preprocess }
    }

    /// `runFirstUnsafeRule`.
    fn first_unsafe_rule(&mut self, call: &Call, t: &mut Tree<C::Point>, g: usize, postponed: Vec<Queued<C::Point>>) -> R<()> {
        self.update_forward(call, t, g, Phase::Unsafe)?;
        if !t.goals[g].selected {
            let goal = self.go_normal(t, g)?;
            let rules = self.applicable(call.set, &t.goals[g].matches, goal, Phase::Unsafe)?;
            let mut queue = postponed;
            queue.extend(rules.into_iter().map(Queued::Rule));
            let key = |q: &Queued<C::Point>| match q {
                Queued::Rule(r) => (r.rule.prio, r.rule.name.clone()),
                Queued::Postponed(r, _) => (Prio::Percent(POSTPONED), r.name.clone()),
            };
            queue.sort_by(|a, b| {
                let (a, b) = (key(a), key(b));
                self.compare_rules((&a.0, &a.1), (&b.0, &b.1))
            });
            t.goals[g].selected = true;
            t.goals[g].queue = queue.into();
        }
        while let Some(next) = t.goals[g].queue.pop_front() {
            let (rule, prob, apps) = match next {
                Queued::Postponed(rule, apps) => (rule, POSTPONED, apps),
                Queued::Rule(rule) => {
                    let goal = self.go_normal(t, g)?;
                    let Some(apps) = self.run_rule(call, goal, &rule)? else { continue };
                    let Prio::Percent(prob) = rule.rule.prio else { continue };
                    (rule.rule, prob, apps)
                }
            };
            self.add_rapps(call, t, g, &rule, false, prob, apps)?;
            break;
        }
        if t.goals[g].queue.is_empty() && t.goals[g].state != State::Proven && t.unprovable(g) {
            t.mark_unprovable(g);
        }
        Ok(())
    }

    /// `applicable…Rules` of the rule set, by priority and name.
    fn applicable(&mut self, set: &RuleSet, matches: &[Arc<FMatch>], g: u32, phase: Phase) -> R<Vec<Selected>> {
        self.enter_goal(g);
        let index = &set.index[phase as usize];
        let mut found: Vec<(usize, Vec<u32>)> = Vec::new();
        let mut add = |i: usize, hyp: Option<u32>| {
            if set.erased[i] {
                return;
            }
            let at = match found.iter().position(|f| f.0 == i) {
                Some(at) => at,
                None => {
                    found.push((i, Vec::new()));
                    found.len() - 1
                }
            };
            if let Some(x) = hyp {
                if !found[at].1.contains(&x) {
                    found[at].1.push(x);
                }
            }
        };
        let ty = self.goal_type(g);
        let ty = self.m.instantiate_mvars(ty);
        for i in self.m.dt_get_unify(&index.target, ty)? {
            add(i as usize, None);
        }
        for x in self.local_hyps() {
            let ty = self.m.fdecl(x).ty;
            let ty = self.m.instantiate_mvars(ty);
            for i in self.m.dt_get_unify(&index.hyp, ty)? {
                add(i as usize, Some(x));
            }
        }
        for &i in &index.unindexed {
            add(i, None);
        }
        let mut out: Vec<Selected> = found.into_iter().map(|(i, hyps)| Selected { rule: set.rules[i].clone(), hyps }).collect();
        let mut groups: Vec<Vec<Arc<FMatch>>> = Vec::new();
        for m in matches.iter().filter(|m| m.rule.name.phase == phase) {
            match groups.iter_mut().find(|g| g[0].rule.name == m.rule.name) {
                Some(group) => group.push(m.clone()),
                None => groups.push(vec![m.clone()]),
            }
        }
        for group in groups {
            let of = &group[0].rule;
            let rule = Rule { name: of.name.clone(), prio: of.prio, tac: Tac::Matches(group) };
            out.push(Selected { rule: Arc::new(rule), hyps: Vec::new() });
        }
        out.sort_by(|a, b| self.compare_rules((&a.rule.prio, &a.rule.name), (&b.rule.prio, &b.rule.name)));
        Ok(out)
    }

    // New nodes.

    /// `addRapps`.
    #[allow(clippy::too_many_arguments)]
    fn add_rapps(&mut self, call: &Call, t: &mut Tree<C::Point>, g: usize, rule: &Rule, safe: bool, prob: f64, apps: Vec<Application<C::Point>>) -> R<()> {
        let mut new = Vec::new();
        for app in apps {
            let prob = t.goals[g].prob * app.prob.unwrap_or(prob);
            new.push(self.add_rapp(call, t, g, rule, safe, prob, app)?);
        }
        for &r in &new {
            for c in t.rapps[r].children.clone() {
                for g in t.clusters[c].goals.clone() {
                    t.enqueue(g);
                }
            }
        }
        for r in new {
            t.mark_proven(At::Rapp(r));
        }
        Ok(())
    }

    /// `addRapp`.
    #[allow(clippy::too_many_arguments)]
    fn add_rapp(&mut self, call: &Call, t: &mut Tree<C::Point>, parent: usize, rule: &Rule, safe: bool, prob: f64, app: Application<C::Point>) -> R<usize> {
        self.m.goto_point(&app.point);
        // `addRappUnsafe`: an application to the root goal takes a child of the declaration's generator of names; one
        // further down takes a child of its parent's, which no name comes from (restoring a state leaves the generator).
        if t.clusters.first().is_some_and(|c| c.goals.contains(&parent)) {
            self.aux_name_idx += 1;
        }
        let r = t.rapps.len();
        let depth = t.goals[parent].depth + 1;
        let old = t.goals[parent].current();
        let consumed: &[Arc<FMatch>] = if let Tac::Matches(ms) = &rule.tac { ms } else { &[] };
        let mut subgoal_mvars = FxHashSet::default();
        for s in &app.goals {
            subgoal_mvars.extend(self.goal_mvars(s.g));
        }
        let is_set = |me: &Self, m: u32| me.m.is_assigned(m) || me.m.delayed(m).is_some();
        let (mut assigned, mut gone) = (Vec::new(), Vec::new());
        for &m in &t.goals[parent].mvars {
            if is_set(self, m) {
                assigned.push(m);
                gone.push(m);
            } else if !subgoal_mvars.contains(&m) {
                gone.push(m);
            }
        }
        // `copyGoals`.
        let mut copies: Vec<Goal<C::Point>> = Vec::new();
        for g in t.goals_to_copy(&gone, parent)? {
            let pre = t.goals[g].pre;
            let forward = self.forward_diff(call.set, &t.goals[parent].forward, &t.goals[parent].matches, old, &Subgoal { g: pre, diff: None }, &[])?;
            let mvars = self.goal_mvars(pre);
            subgoal_mvars.extend(&mvars);
            t.ids += 1;
            copies.push(new_goal(t.ids - 1, Some(t.goals[g].original), 0, depth, pre, mvars, forward, prob, t.iteration));
        }
        let mut subgoals = app.goals;
        subgoals.extend(copies.iter().map(|c| Subgoal { g: c.pre, diff: None }));
        for &m in &t.goals[parent].mvars {
            if !subgoal_mvars.contains(&m) && !is_set(self, m) {
                subgoals.push(Subgoal { g: m, diff: None });
            }
        }
        // `partitionGoalsAndMVars`.
        let with: Vec<Vec<u32>> = subgoals.iter().map(|s| self.goal_mvars(s.g)).collect();
        let all: FxHashSet<u32> = with.iter().flatten().copied().collect();
        let mut goals = Vec::new();
        for (s, mvars) in subgoals.into_iter().zip(with) {
            if all.contains(&s.g) {
                continue;
            }
            if let Some(i) = copies.iter().position(|c| c.pre == s.g) {
                goals.push(copies.swap_remove(i));
                continue;
            }
            let forward = self.forward_diff(call.set, &t.goals[parent].forward, &t.goals[parent].matches, old, &s, consumed)?;
            t.ids += 1;
            goals.push(new_goal(t.ids - 1, None, 0, depth, s.g, mvars, forward, prob, t.iteration));
        }
        let mut introduced = Vec::new();
        for &m in goals.iter().flat_map(|g| &g.mvars) {
            if !t.goals[parent].mvars.contains(&m) && t.introduced.insert(m) {
                introduced.push(m);
            }
        }
        let hashes: Vec<u64> = goals.iter().map(|g| g.id as u64).collect();
        let occurrences: Vec<Vec<usize>> = goals.iter().map(|g| g.mvars.iter().map(|&m| m as usize).collect()).collect();
        let mut goals: Vec<Option<Goal<C::Point>>> = goals.into_iter().map(Some).collect();
        let mut children = Vec::new();
        for places in cluster(&hashes, &occurrences) {
            let c = t.clusters.len();
            let first = t.goals.len();
            for mut g in places.into_iter().filter_map(|i| goals[i].take()) {
                g.parent = c;
                t.goals.push(g);
            }
            t.clusters.push(Cluster { parent: Some(r), goals: (first..t.goals.len()).collect(), state: State::Unknown, irrelevant: false });
            children.push(c);
        }
        let preprocess = matches!(rule.tac, Tac::Preprocess);
        t.rapps.push(Rapp { parent, children, state: State::Unknown, irrelevant: false, safe, preprocess, point: app.point, introduced, assigned });
        t.goals[parent].children.push(r);
        Ok(r)
    }

    /// `diffGoals` and `applyGoalDiff`: the forward state and the matches in the goal `s` that comes of `old`.
    fn forward_diff(&mut self, set: &RuleSet, state: &ForwardState, matches: &[Arc<FMatch>], old: u32, s: &Subgoal, consumed: &[Arc<FMatch>]) -> R<(ForwardState, Vec<Arc<FMatch>>)> {
        if set.forward.is_empty() {
            return Ok((ForwardState::default(), Vec::new()));
        }
        let (mut state, mut matches) = (state.clone(), matches.to_vec());
        let (from, to) = (self.m.mdecl(old).lctx, self.m.mdecl(s.g).lctx);
        let (mut added, mut removed, mut renamed) = (Vec::new(), Vec::new(), Vec::new());
        if from != to {
            self.enter_goal(old);
            let before = self.local_hyps();
            self.enter_goal(s.g);
            let after = self.local_hyps();
            let before_set: FxHashSet<u32> = before.iter().copied().collect();
            let after_set: FxHashSet<u32> = after.iter().copied().collect();
            let roots: FxHashMap<u32, u32> = before.iter().map(|&x| (self.m.st_ref().fvar_root(x), x)).collect();
            let mut kept = FxHashSet::default();
            for &x in after.iter().filter(|x| !before_set.contains(x)) {
                match roots.get(&self.m.st_ref().fvar_root(x)) {
                    Some(&y) if !after_set.contains(&y) && self.same_decl(y, x, &renamed)? => {
                        renamed.push((y, x));
                        kept.insert(y);
                    }
                    _ => added.push(x),
                }
            }
            removed.extend(before.iter().copied().filter(|x| !after_set.contains(x) && !kept.contains(x)));
        }
        if let Some((new, used)) = &s.diff {
            added.clone_from(new);
            removed.clone_from(used);
        }
        for &x in &removed {
            state.erase(self, x, set);
        }
        matches.retain(|m| !self.fmatch_uses(m, &removed) && !consumed.iter().any(|c| c.same(m)));
        if !renamed.is_empty() {
            state.rename(self, &renamed);
            matches = matches.iter().map(|m| self.rename_fmatch(m, &renamed)).collect();
        }
        self.enter_goal(s.g);
        for x in added {
            let ty = self.m.fdecl(x).ty;
            let ty = self.m.instantiate_mvars(ty);
            let uses = self.forward_uses(set, ty)?;
            state.enqueue(x, uses, set);
        }
        Ok((state, matches))
    }

    /// `isGoalDiffDefeqLDecl`, `new` being what `old` is called in the goal now.
    fn same_decl(&mut self, old: u32, new: u32, renamed: &[(u32, u32)]) -> R<bool> {
        let (a, b) = (self.m.fdecl(old), self.m.fdecl(new));
        let pairs = match (a.val, b.val) {
            (Some(v), Some(w)) => vec![(a.ty, b.ty), (v, w)],
            (None, None) => vec![(a.ty, b.ty)],
            _ => return Ok(false),
        };
        for (a, b) in pairs {
            let (a, b) = (self.m.instantiate_mvars(a), self.m.instantiate_mvars(b));
            let a = self.rename_fvars(a, renamed);
            if !self.known_fvars(a) || !self.rigid_eq(a, b)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    // Normalisation.

    /// `normalizeGoalIfNecessary`: whether the goal is proven.
    fn normalize(&mut self, call: &Call, t: &mut Tree<C::Point>, g: usize) -> R<bool> {
        let pre = t.goals[g].pre;
        if g == 0 {
            t.goals[g].normal = Normal::Goal(pre, t.root.clone());
            return Ok(false);
        }
        match t.goals[g].normal {
            Normal::Proven(_) => return Ok(true),
            Normal::Goal(..) => return Ok(false),
            Normal::Not => {}
        }
        self.go_parent(t, g);
        let mut state = NormState { forward: t.goals[g].forward.clone(), matches: t.goals[g].matches.clone() };
        let r = self.norm_steps(call, pre, &t.goals[g].mvars, &mut state)?;
        let point = self.m.point();
        let goal = &mut t.goals[g];
        match r {
            Step::Changed(post) => {
                goal.normal = Normal::Goal(post, point);
                (goal.forward, goal.matches) = (state.forward, state.matches);
            }
            Step::Unchanged => goal.normal = Normal::Goal(pre, point),
            Step::Proven => {
                goal.normal = Normal::Proven(point);
                t.mark_proven(At::Goal(g));
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `runNormSteps`.
    fn norm_steps(&mut self, call: &Call, mut g: u32, mvars: &[u32], state: &mut NormState) -> R<Step> {
        let start = g;
        let mut any = false;
        for _ in 0..call.options.max_norm {
            if !call.set.forward.is_empty() {
                let new = self.forward_update(call.set, &mut state.forward, g, Phase::Norm)?;
                add_matches(&mut state.matches, new);
            }
            let rules = self.applicable(call.set, &state.matches, g, Phase::Norm)?;
            let (pre, post): (Vec<_>, Vec<_>) = rules.into_iter().partition(|r| matches!(r.rule.prio, Prio::Penalty(p) if p < 0));
            let mut next = Step::Unchanged;
            for step in 0..4 {
                next = match step {
                    0 => self.first_norm_rule(call, g, &pre, state)?,
                    1 => self.norm_unfold(call, g, state)?,
                    2 => self.norm_simp(call, g, mvars, state)?,
                    _ => self.first_norm_rule(call, g, &post, state)?,
                };
                if !matches!(next, Step::Unchanged) {
                    break;
                }
            }
            match next {
                Step::Proven => return Ok(Step::Proven),
                Step::Changed(new) => (g, any) = (new, true),
                Step::Unchanged => return Ok(if any { Step::Changed(g) } else { Step::Unchanged }),
            }
        }
        let _ = start;
        err("aesop: exceeded maximum number of normalisation iterations. This means normalisation probably got stuck in an infinite loop.")
    }

    /// `runFirstNormRule`.
    fn first_norm_rule(&mut self, call: &Call, g: u32, rules: &[Selected], state: &mut NormState) -> R<Step> {
        for rule in rules {
            let r = self.run_rule(call, g, rule)?;
            if let Tac::Matches(used) = &rule.rule.tac {
                state.matches.retain(|m| !used.iter().any(|u| u.same(m)));
            }
            let Some(mut apps) = r else { continue };
            let (Some(app), true) = (apps.pop(), apps.is_empty()) else {
                return err("aesop: error while running norm rule: rule did not produce exactly one rule application.");
            };
            self.m.goto_point(&app.point);
            return match &app.goals[..] {
                [] => Ok(Step::Proven),
                [s] => {
                    (state.forward, state.matches) = self.forward_diff(call.set, &state.forward, &state.matches, g, s, &[])?;
                    Ok(Step::Changed(s.g))
                }
                _ => err("aesop: error while running norm rule: rule produced more than one subgoal."),
            };
        }
        Ok(Step::Unchanged)
    }

    fn norm_changed(&mut self, call: &Call, old: u32, new: u32, state: &mut NormState) -> R<Step> {
        let s = Subgoal { g: new, diff: None };
        (state.forward, state.matches) = self.forward_diff(call.set, &state.forward, &state.matches, old, &s, &[])?;
        Ok(Step::Changed(new))
    }

    /// `normUnfold`.
    fn norm_unfold(&mut self, call: &Call, g: u32, state: &mut NormState) -> R<Step> {
        if !call.options.unfold || call.set.unfold.is_empty() {
            return Ok(Step::Unchanged);
        }
        self.enter_goal(g);
        let mut goal = g;
        let ty = self.goal_type(g);
        let ty = self.m.instantiate_mvars(ty);
        if let Some(r) = self.unfold_many(call.set, ty)? {
            match self.apply_simp_to_target_pub(g, ty, r)? {
                Some(next) => goal = next,
                None => return err("aesop: error in norm unfold: the goal was closed"),
            }
        }
        for x in self.local_hyps() {
            self.enter_goal(goal);
            let lctx = self.m.lctx();
            let Some(x) = self.m.local_fvar(lctx, x) else { continue };
            let ty = self.m.fdecl(x).ty;
            let ty = self.m.instantiate_mvars(ty);
            if let Some(r) = self.unfold_many(call.set, ty)? {
                goal = self.apply_simp_to_hyp(goal, x, r)?;
            }
        }
        if goal == g { Ok(Step::Unchanged) } else { self.norm_changed(call, g, goal, state) }
    }

    /// `normSimp`.
    fn norm_simp(&mut self, call: &Call, g: u32, mvars: &[u32], state: &mut NormState) -> R<Step> {
        let Some(ctx) = &call.simp else { return Ok(Step::Unchanged) };
        let mut ctx = ctx.clone();
        self.enter_goal(g);
        let saved = self.save_elab();
        for (term, stx) in &call.set.simp {
            if matches!(term, super::Term::Stx(_)) {
                let before = ctx.clone();
                if self.caught(|me| me.add_simp_term(&mut ctx, stx, call.options))?.is_none() {
                    ctx = before;
                }
                self.enter_goal(g);
            }
        }
        ctx.cfg.fail_if_unchanged = false;
        if !ctx.cfg.zeta_delta {
            for x in self.local_hyps() {
                if self.m.fdecl(x).val.is_some() {
                    let root = self.m.st_ref().fvar_root(x);
                    ctx.add_unfold_fvar(x, root);
                }
            }
        }
        let next = if call.options.simp_all {
            self.simp_all(&mut ctx, g, Default::default())?.0
        } else {
            let hyps = self.local_hyps();
            self.simp_goal(&mut ctx, g, true, &hyps, Default::default())?.0.map(|(_, next)| next)
        };
        match next {
            None if mvars.iter().any(|&m| !self.m.is_assigned(m) && self.m.delayed(m).is_none()) => {
                self.restore_elab(&saved);
                Ok(Step::Unchanged)
            }
            None => Ok(Step::Proven),
            Some(next) if next == g => Ok(Step::Unchanged),
            Some(next) => self.norm_changed(call, g, next, state),
        }
    }

    // The end.

    /// `expandSafePrefix`: whether it was expanded in full.
    fn expand_safe_prefix(&mut self, call: &Call, t: &mut Tree<C::Point>, g: usize, rapps: &mut usize) -> R<bool> {
        if t.goals[g].state == State::Proven {
            return Ok(true);
        }
        if !t.goals[g].selected && !t.has_safe_rapp(g) {
            if self.normalize(call, t, g)? {
                return Ok(true);
            }
            if call.options.max_prefix > 0 && *rapps > call.options.max_prefix {
                return Ok(false);
            }
            self.first_safe_rule(call, t, g)?;
            *rapps += 1;
        }
        if t.goals[g].state == State::Proven {
            return Ok(true);
        }
        if let Some(r) = self.safe_rapp(t, g)? {
            for c in t.rapps[r].children.clone() {
                for g in t.clusters[c].goals.clone() {
                    if !self.with_inc_rec_depth(|me| me.expand_safe_prefix(call, t, g, rapps))? {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }

    fn safe_rapp(&self, t: &Tree<C::Point>, g: usize) -> R<Option<usize>> {
        let mut safe = t.goals[g].children.iter().copied().filter(|&r| t.rapps[r].safe);
        let first = safe.next();
        if safe.next().is_some() { err("aesop: internal error: goal has multiple safe rapps") } else { Ok(first) }
    }

    /// `extractProofGoal` and `extractSafePrefixGoal`.
    fn extract(&mut self, t: &Tree<C::Point>, g: usize, prefix: bool, out: &mut Extraction) -> R<()> {
        let goal = &t.goals[g];
        let (post, point) = match &goal.normal {
            Normal::Not => return err("aesop: internal error during proof reconstruction: a goal was not normalised."),
            Normal::Goal(post, point) => (Some(*post), point),
            Normal::Proven(point) => (None, point),
        };
        self.m.goto_point(point);
        self.copy_mvar(goal.pre, out)?;
        let Some(post) = post else { return Ok(()) };
        let rapp = if prefix {
            self.safe_rapp(t, g)?
        } else {
            goal.children.iter().copied().find(|&r| t.rapps[r].state == State::Proven)
        };
        let Some(r) = rapp else {
            if !prefix {
                return err("aesop: internal error during proof reconstruction: a goal does not have a proven rapp.");
            }
            out.goals.push(post);
            return Ok(());
        };
        let rapp = &t.rapps[r];
        self.m.goto_point(&rapp.point);
        self.copy_mvar(post, out)?;
        for &m in &rapp.assigned {
            self.copy_mvar(m, out)?;
        }
        for &c in &rapp.children {
            let goals = &t.clusters[c].goals;
            if prefix {
                for &g in goals {
                    self.extract(t, g, prefix, out)?;
                }
            } else {
                let Some(&g) = goals.iter().find(|&&g| t.goals[g].state == State::Proven) else {
                    return err("aesop: internal error during proof reconstruction: an mvar cluster does not contain a proven goal.");
                };
                self.extract(t, g, prefix, out)?;
            }
        }
        Ok(())
    }

    /// `copyExprMVar` from the state now.  The metavariables are there in every state; what the type and the context
    /// of one refer to is to be there too.
    fn copy_mvar(&mut self, m: u32, out: &mut Extraction) -> R<()> {
        if out.copied.contains_key(&m) {
            return Ok(());
        }
        if out.declared.insert(m) && !self.m.is_assigned(m) {
            let decl = self.m.mdecl(m);
            let (ty, lctx) = (decl.ty, decl.lctx);
            let mut es = vec![ty];
            for x in self.m.ctx_fvars(lctx) {
                let d = self.m.fdecl(x);
                es.push(d.ty);
                es.extend(d.val);
            }
            for e in es {
                self.copy_mvars_of(e, out)?;
            }
            for m in self.dependencies(m, true) {
                self.copy_mvar(m, out)?;
            }
        }
        let copied = if self.m.is_assigned(m) {
            let e = self.m.st().mvar(m);
            let e = self.m.instantiate_mvars(e);
            for &m in self.m.get_mvars(e).iter() {
                self.copy_mvar(m, out)?;
            }
            Copied::Value(e)
        } else if let Some(d) = self.m.delayed(m) {
            let (xs, pending) = (d.fvars.to_vec(), d.pending);
            let e = self.m.st().mvar(pending);
            for &m in self.m.get_mvars(e).iter() {
                self.copy_mvar(m, out)?;
            }
            self.copy_mvar(pending, out)?;
            Copied::Delayed(xs, pending)
        } else {
            return Ok(());
        };
        if out.copied.insert(m, copied).is_none() {
            out.order.push(m);
        }
        Ok(())
    }

    /// The metavariables that `e` itself mentions, those of its universe levels too.
    fn copy_mvars_of(&mut self, e: Expr, out: &mut Extraction) -> R<()> {
        let (mvars, levels) = self.raw_mvars(e);
        for l in levels {
            if let (Some(l1), true) = (self.m.lassignment(l), out.levels.iter().all(|o| o.0 != l)) {
                let value = self.m.instantiate_level(l1);
                out.levels.push((l, value));
            }
        }
        for m in mvars {
            self.copy_mvar(m, out)?;
        }
        Ok(())
    }
}

#[allow(clippy::too_many_arguments)]
fn new_goal<P>(id: usize, original: Option<usize>, parent: usize, depth: u32, pre: u32, mvars: Vec<u32>, forward: (ForwardState, Vec<Arc<FMatch>>), prob: f64, added: usize) -> Goal<P> {
    Goal {
        id,
        original: original.unwrap_or(id),
        parent,
        children: Vec::new(),
        depth,
        state: State::Unknown,
        irrelevant: false,
        forced: false,
        pre,
        normal: Normal::Not,
        mvars,
        forward: forward.0,
        matches: forward.1,
        prob,
        added,
        expanded: 0,
        selected: false,
        queue: VecDeque::new(),
    }
}
