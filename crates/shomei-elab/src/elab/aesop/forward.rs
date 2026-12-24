//! Aesop's forward reasoning (`Aesop/Forward`): what hypotheses match the premises of the forward rules, kept from
//! goal to goal.

use super::{Prio, RuleName, RuleSet, Term};
use crate::core::Core;
use crate::elab::Elab;
use crate::expr::{BI, E, Expr};
use crate::level::Level;
use crate::meta::discr::Key;
use crate::meta::{R, Transparency, err};
use smallvec::SmallVec;
use std::sync::Arc;

/// `Slot`: a premise that a hypothesis is to match.  Its index is its place in the cluster.
struct Slot {
    premise: usize,
    deps: Vec<usize>,
    /// The premises it depends on that the slots before it do too.
    common: Vec<usize>,
    /// The premises that the slots after it depend on.
    forward: Vec<usize>,
}

/// `ForwardRule`.
pub(super) struct ForwardRule {
    pub name: RuleName,
    pub prio: Prio,
    term: Term,
    destruct: bool,
    premises: usize,
    levels: usize,
    clusters: Vec<Vec<Slot>>,
    conclusion: Vec<usize>,
    /// The keys of the premises that have a slot.
    pub keys: Vec<(usize, Vec<Key>)>,
}

impl ForwardRule {
    /// `ForwardRuleInfo.isConstant`.
    pub fn is_constant(&self) -> bool {
        self.premises == 0
    }
}

/// `Substitution`.
#[derive(Clone)]
struct Subst {
    premises: Vec<Option<Expr>>,
    levels: Vec<Option<Level>>,
}

impl Subst {
    fn empty(rule: &ForwardRule) -> Subst {
        Subst { premises: vec![None; rule.premises], levels: vec![None; rule.levels] }
    }

    /// `mergeCompatible`: what `self` has comes first.
    fn merge(&self, o: &Subst) -> Subst {
        Subst {
            premises: self.premises.iter().zip(&o.premises).map(|(a, b)| a.or(*b)).collect(),
            levels: self.levels.iter().zip(&o.levels).map(|(a, b)| a.or(*b)).collect(),
        }
    }
}

/// `Match`: hypotheses for the slots up to `level` of a cluster.
struct Match {
    subst: Subst,
    level: usize,
}

struct Hyp {
    x: u32,
    subst: Subst,
}

/// What the matches and the hypotheses instantiate a premise with (an entry of an `EMap`).
#[derive(Clone)]
struct Inst {
    e: Expr,
    matches: Vec<Arc<Match>>,
    hyps: Vec<Arc<Hyp>>,
}

/// `ClusterState`.
#[derive(Clone)]
struct ClusterState {
    /// `VariableMap`, by premise and slot.
    vars: Vec<((usize, usize), Vec<Inst>)>,
    complete: Vec<Arc<Match>>,
    all: bool,
    queues: Vec<Vec<u32>>,
}

/// `RuleState`.
#[derive(Clone)]
struct RuleState {
    rule: usize,
    clusters: Vec<ClusterState>,
}

type Uses = Arc<Vec<(usize, usize)>>;

/// `ForwardState`.
#[derive(Clone, Default)]
pub(super) struct ForwardState {
    rules: Vec<Arc<RuleState>>,
    hyps: Vec<(u32, Uses)>,
}

/// `ForwardRuleMatch`.
pub(super) struct FMatch {
    pub rule: Arc<ForwardRule>,
    clusters: Vec<Arc<Match>>,
}

/// `Match.equiv`: matches that the slots to come and the conclusion cannot tell apart.
fn equiv(rule: &ForwardRule, cluster: usize, a: &Match, b: &Match) -> bool {
    a.level == b.level
        && rule.clusters[cluster][a.level]
            .forward
            .iter()
            .chain(&rule.conclusion)
            .all(|&p| a.subst.premises[p] == b.subst.premises[p])
}

impl FMatch {
    pub fn same(&self, o: &FMatch) -> bool {
        self.rule.name == o.rule.name
            && self.clusters.len() == o.clusters.len()
            && self.clusters.iter().zip(&o.clusters).enumerate().all(|(i, (a, b))| equiv(&self.rule, i, a, b))
    }
}

/// `insert` of `ForwardRuleMatches`.
pub(super) fn add_matches(ms: &mut Vec<Arc<FMatch>>, new: Vec<Arc<FMatch>>) {
    for m in new {
        if !ms.iter().any(|o| o.same(&m)) {
            ms.push(m);
        }
    }
}

/// The places of the elements, grouped with those they share something with (`Aesop.cluster`, which visits its hash
/// maps in their order).
pub(super) fn cluster(hashes: &[u64], occurrences: &[Vec<usize>]) -> Vec<Vec<usize>> {
    use crate::lean_map::{LeanHash, LeanMap};
    #[derive(PartialEq, Eq)]
    struct K(u64);
    impl LeanHash for K {
        fn lean_hash(&self) -> u64 {
            self.0
        }
    }
    let n = hashes.len();
    let mut parents: Vec<usize> = (0..n).collect();
    // `add` takes the sizes from the parents.
    let mut sizes: Vec<usize> = (0..n).collect();
    if let Some(last) = sizes.last_mut() {
        *last = 1;
    }
    fn rep(parents: &mut [usize], i: usize) -> usize {
        if parents[i] == i {
            return i;
        }
        let r = rep(parents, parents[i]);
        parents[i] = r;
        r
    }
    let mut seen: Vec<(usize, Vec<usize>)> = Vec::new();
    for (a, occs) in occurrences.iter().enumerate() {
        for &b in occs {
            match seen.iter_mut().find(|(x, _)| *x == b) {
                Some((_, others)) => {
                    for &o in others.iter() {
                        let (x, y) = (rep(&mut parents, a), rep(&mut parents, o));
                        if x != y {
                            let size = sizes[x] + sizes[y];
                            let (child, root) = if sizes[x] < sizes[y] { (x, y) } else { (y, x) };
                            parents[child] = root;
                            sizes[root] = size;
                        }
                    }
                    others.push(a);
                }
                None => seen.push((b, vec![a])),
            }
        }
    }
    let mut places: LeanMap<K, usize> = LeanMap::default();
    for (i, &h) in hashes.iter().enumerate() {
        places.insert(K(h), i);
    }
    let mut sets: LeanMap<K, Vec<usize>> = LeanMap::default();
    for (_, &i) in places.iter() {
        let r = K(rep(&mut parents, i) as u64);
        let mut set = sets.get(&r).cloned().unwrap_or_default();
        set.push(i);
        sets.insert(r, set);
    }
    sets.iter().map(|(_, s)| s.clone()).collect()
}

/// The slot with the most dependencies, then the last one.
fn largest(slots: &[Slot], among: impl Fn(&Slot) -> bool) -> Option<usize> {
    (0..slots.len()).filter(|&i| among(&slots[i])).max_by_key(|&i| (slots[i].deps.len(), slots[i].premise))
}

/// `sortSlots`.
fn sort_slots(mut unseen: Vec<Slot>) -> Vec<Slot> {
    let mut out: Vec<Slot> = Vec::with_capacity(unseen.len());
    let mut before: Vec<usize> = Vec::new();
    while !unseen.is_empty() {
        let next = largest(&unseen, |s| out.is_empty() || s.deps.iter().any(|d| before.contains(d)));
        let mut slot = unseen.remove(next.unwrap_or(0));
        slot.common = before.iter().copied().filter(|d| slot.deps.contains(d)).collect();
        for s in &unseen {
            for &d in &s.deps {
                if !slot.forward.contains(&d) {
                    slot.forward.push(d);
                }
            }
        }
        for &d in &slot.deps {
            if !before.contains(&d) {
                before.push(d);
            }
        }
        out.push(slot);
    }
    out
}

impl ForwardState {
    /// `eraseHyp`.
    pub fn erase<C: Core>(&mut self, el: &mut Elab<C>, x: u32, set: &RuleSet) {
        let Some(at) = self.hyps.iter().position(|h| h.0 == x) else { return };
        let (_, uses) = self.hyps.remove(at);
        for &(r, premise) in uses.iter() {
            let Some(state) = self.rules.iter_mut().find(|s| s.rule == r) else { continue };
            let state = Arc::make_mut(state);
            let rule = &set.forward[r];
            for (cluster, slots) in state.clusters.iter_mut().zip(&rule.clusters) {
                let Some(at) = slots.iter().position(|s| s.premise == premise) else { continue };
                if let Some(i) = cluster.queues[at].iter().position(|&y| y == x) {
                    cluster.queues[at].remove(i);
                }
                if !cluster.all {
                    continue;
                }
                let st = el.m.st();
                let mut keep = |m: &Arc<Match>| !m.subst.premises.iter().flatten().any(|&e| st.contains_fvar(e, x));
                for ((_, slot), insts) in &mut cluster.vars {
                    if *slot >= at {
                        for inst in insts.iter_mut() {
                            inst.matches.retain(&mut keep);
                            inst.hyps.retain(|h| h.x != x);
                        }
                    }
                }
                cluster.complete.retain(&mut keep);
            }
        }
    }

    /// `enqueueHyp`.
    pub fn enqueue(&mut self, x: u32, uses: Vec<(usize, usize)>, set: &RuleSet) {
        if uses.is_empty() {
            return;
        }
        for &(r, premise) in &uses {
            let rule = &set.forward[r];
            let at = match self.rules.iter().position(|s| s.rule == r) {
                Some(at) => at,
                None => {
                    let clusters = rule
                        .clusters
                        .iter()
                        .map(|s| ClusterState { vars: Vec::new(), complete: Vec::new(), all: false, queues: vec![Vec::new(); s.len()] })
                        .collect();
                    self.rules.push(Arc::new(RuleState { rule: r, clusters }));
                    self.rules.len() - 1
                }
            };
            let state = Arc::make_mut(&mut self.rules[at]);
            for (cluster, slots) in state.clusters.iter_mut().zip(&rule.clusters) {
                if let Some(at) = slots.iter().position(|s| s.premise == premise) {
                    cluster.queues[at].push(x);
                    cluster.all |= cluster.queues.iter().all(|q| !q.is_empty());
                }
            }
        }
        self.hyps.push((x, Arc::new(uses)));
    }

    /// The hypotheses `renamed` have new variables here, which Lean keeps.
    pub fn rename<C: Core>(&mut self, el: &mut Elab<C>, renamed: &[(u32, u32)]) {
        let to = |x: u32| renamed.iter().find(|r| r.0 == x).map_or(x, |r| r.1);
        for h in &mut self.hyps {
            h.0 = to(h.0);
        }
        for state in &mut self.rules {
            for cluster in &mut Arc::make_mut(state).clusters {
                for q in &mut cluster.queues {
                    q.iter_mut().for_each(|x| *x = to(*x));
                }
                for (_, insts) in &mut cluster.vars {
                    for inst in insts {
                        inst.e = el.rename_fvars(inst.e, renamed);
                        inst.matches.iter_mut().for_each(|m| *m = el.rename_match(m, renamed));
                        for h in &mut inst.hyps {
                            *h = Arc::new(Hyp { x: to(h.x), subst: el.rename_subst(&h.subst, renamed) });
                        }
                    }
                }
                cluster.complete.iter_mut().for_each(|m| *m = el.rename_match(m, renamed));
            }
        }
    }
}

/// What `RuleState.update` works with: the rule, and its premises opened in the goal.
struct Opened<'a> {
    rule: &'a ForwardRule,
    cluster: usize,
    premises: &'a [u32],
    levels: &'a [u32],
}

impl<C: Core> Elab<C> {
    pub(super) fn rename_fvars(&mut self, e: Expr, renamed: &[(u32, u32)]) -> Expr {
        let from: Vec<u32> = renamed.iter().map(|r| r.0).filter(|&x| self.m.st().contains_fvar(e, x)).collect();
        if from.is_empty() {
            return e;
        }
        let to: Vec<Expr> = renamed.iter().filter(|r| from.contains(&r.0)).map(|r| self.m.st().fvar(r.1)).collect();
        let open = self.m.st().abstract_fvars(e, &from);
        self.m.st().instantiate_rev(open, &to)
    }

    fn rename_subst(&mut self, s: &Subst, renamed: &[(u32, u32)]) -> Subst {
        let premises = s.premises.iter().map(|p| p.map(|e| self.rename_fvars(e, renamed))).collect();
        Subst { premises, levels: s.levels.clone() }
    }

    fn rename_match(&mut self, m: &Match, renamed: &[(u32, u32)]) -> Arc<Match> {
        Arc::new(Match { subst: self.rename_subst(&m.subst, renamed), level: m.level })
    }

    pub(super) fn rename_fmatch(&mut self, m: &FMatch, renamed: &[(u32, u32)]) -> Arc<FMatch> {
        let clusters = m.clusters.iter().map(|m| self.rename_match(m, renamed)).collect();
        Arc::new(FMatch { rule: m.rule.clone(), clusters })
    }

    /// `anyHyp`: whether one of `xs` is a hypothesis of the match.
    pub(super) fn fmatch_uses(&self, m: &FMatch, xs: &[u32]) -> bool {
        self.fmatch_hyps(m).iter().any(|x| xs.contains(x))
    }

    fn fmatch_hyps(&self, m: &FMatch) -> Vec<u32> {
        let st = self.m.st_ref();
        let mut out = Vec::new();
        for &e in m.clusters.iter().flat_map(|m| m.subst.premises.iter().flatten()) {
            let mut e = e;
            while let E::MData(_, x) = st.get(e) {
                e = x;
            }
            if let E::FVar(x) = st.get(e) {
                out.push(x);
            }
        }
        out
    }

    /// `isDefEqReducibleRigid`.
    pub(super) fn rigid_eq(&mut self, a: Expr, b: Expr) -> R<bool> {
        if a == b {
            return Ok(true);
        }
        self.with_new_mctx_depth(|me| me.at_transparency(Transparency::Reducible, |me| me.m.is_def_eq(a, b)))
    }

    /// Whether every variable of `e` is one of the current context.
    pub(super) fn known_fvars(&mut self, e: Expr) -> bool {
        let lctx = self.m.lctx();
        self.fvars_of(e).into_iter().all(|x| self.m.ctx_contains(lctx, x))
    }

    /// `elabForwardRuleTerm`, with its universe metavariables.
    fn forward_term(&mut self, g: u32, term: &Term) -> R<(Expr, Vec<u32>)> {
        let e = match term {
            Term::Const(c) => self.const_fresh(*c),
            Term::Stx(stx) => self.aesop_term(g, stx)?,
        };
        let e = self.m.instantiate_mvars(e);
        let mut out = Vec::new();
        for l in self.level_mvars_in(e) {
            if !out.contains(&l) {
                out.push(l);
            }
        }
        Ok((e, out))
    }

    /// The universe metavariables of `e`, in the order `collectLevelMVars` finds them.
    fn level_mvars_in(&mut self, e: Expr) -> Vec<u32> {
        self.raw_mvars(e).1
    }

    /// The metavariables that `e` itself mentions and those of its universe levels, assigned or not.
    pub(super) fn raw_mvars(&mut self, e: Expr) -> (Vec<u32>, Vec<u32>) {
        let (mut out, mut levels) = (Vec::new(), Vec::new());
        let mut seen = rustc_hash::FxHashSet::default();
        let mut todo = vec![e];
        while let Some(e) = todo.pop() {
            let st = self.m.st_ref();
            if !(st.has_mvar(e) || st.ex.has_lmvar(e)) || !seen.insert(e) {
                continue;
            }
            match st.get(e) {
                E::MVar(m) => out.push(m),
                E::Sort(l) => self.level_mvars_of(l, &mut levels),
                E::Const(_, us) => st.lv.list_get(us).iter().for_each(|&l| self.level_mvars_of(l, &mut levels)),
                E::App(f, a) => todo.extend([a, f]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([b, t]),
                E::Let(_, t, v, b, _) => todo.extend([b, v, t]),
                E::MData(_, a) | E::Proj(_, _, a) => todo.push(a),
                _ => {}
            }
        }
        (out, levels)
    }

    /// `forallMetaTelescope` with reducible definitions left alone.
    pub(super) fn open_premises(&mut self, ty: Expr) -> R<(Vec<Expr>, Vec<BI>, Expr)> {
        let mut n = 0;
        let mut t = ty;
        while let E::Pi(_, _, _, b) = self.m.st_ref().get(t) {
            n += 1;
            t = b;
        }
        self.meta_telescope(ty, n)
    }

    /// `ForwardRuleInfo.ofExpr`; `immediate` are the premises that hypotheses are to match.
    pub(super) fn forward_rule(&mut self, g: u32, name: RuleName, prio: Prio, term: Term, destruct: bool, immediate: &[usize]) -> R<ForwardRule> {
        let (e, levels) = self.forward_term(g, &term)?;
        self.with_new_mctx_depth(|me| {
            let ty = me.m.infer(e)?;
            let ty = me.m.instantiate_mvars(ty);
            let (ms, bis, end) = me.open_premises(ty)?;
            let ids: Vec<u32> = ms.iter().map(|&m| me.mvar_id(m)).collect();
            let place = |m: &u32| ids.iter().position(|x| x == m);
            let mut slots = Vec::new();
            let mut keys = Vec::new();
            let mut depended: Vec<usize> = Vec::new();
            for (i, &m) in ids.iter().enumerate() {
                if bis[i] == BI::Inst {
                    continue;
                }
                let t = me.m.mdecl(m).ty;
                keys.push((i, me.m.dt_path(t, false)?));
                // `getMVarDependencies`: those of the types of the metavariables too.
                let mut deps: Vec<usize> = Vec::new();
                let mut todo = vec![t];
                while let Some(t) = todo.pop() {
                    for i in me.m.get_mvars(t).iter().filter_map(place) {
                        if !deps.contains(&i) {
                            deps.push(i);
                            todo.push(me.m.mdecl(ids[i]).ty);
                        }
                    }
                }
                deps.sort();
                depended.extend(&deps);
                slots.push(Slot { premise: i, deps, common: Vec::new(), forward: Vec::new() });
            }
            slots.retain(|s| !depended.contains(&s.premise) && immediate.contains(&s.premise));
            keys.retain(|k| slots.iter().any(|s| s.premise == k.0));
            let hashes: Vec<u64> = slots.iter().map(|s| s.premise as u64).collect();
            let occurrences: Vec<Vec<usize>> = slots.iter().map(|s| s.deps.clone()).collect();
            let mut slots: Vec<Option<Slot>> = slots.into_iter().map(Some).collect();
            let clusters = cluster(&hashes, &occurrences)
                .into_iter()
                .map(|c| sort_slots(c.into_iter().filter_map(|i| slots[i].take()).collect()))
                .collect();
            let conclusion = me.m.get_mvars(end).iter().filter_map(place).collect();
            Ok(ForwardRule { name, prio, term, destruct, premises: ids.len(), levels: levels.len(), clusters, conclusion, keys })
        })
    }

    /// `applicableForwardRules` of a hypothesis's type.
    pub(super) fn forward_uses(&mut self, set: &RuleSet, ty: Expr) -> R<Vec<(usize, usize)>> {
        if set.forward.is_empty() {
            return Ok(Vec::new());
        }
        let found = self.m.dt_get_unify(&set.forward_tree, ty)?;
        Ok(found.into_iter().map(|i| set.forward_places[i as usize]).filter(|&(r, _)| !set.forward_erased[r]).collect())
    }

    /// `mkInitialForwardState`.
    pub(super) fn initial_forward_state(&mut self, set: &RuleSet, g: u32) -> R<(ForwardState, Vec<Arc<FMatch>>)> {
        self.enter_goal(g);
        let mut state = ForwardState::default();
        for x in self.local_hyps() {
            let ty = self.m.fdecl(x).ty;
            let uses = self.forward_uses(set, ty)?;
            state.enqueue(x, uses, set);
        }
        let constant = |(i, r): (usize, &Arc<ForwardRule>)| {
            (r.is_constant() && !set.forward_erased[i]).then(|| Arc::new(FMatch { rule: r.clone(), clusters: Vec::new() }))
        };
        Ok((state, set.forward.iter().enumerate().filter_map(constant).collect()))
    }

    /// `ForwardState.update`: the matches that the hypotheses added since the last time complete.
    pub(super) fn forward_update(&mut self, set: &RuleSet, state: &mut ForwardState, g: u32, phase: super::Phase) -> R<Vec<Arc<FMatch>>> {
        let mut out = Vec::new();
        for s in &mut state.rules {
            let rule = &set.forward[s.rule];
            if rule.name.phase != phase || !s.clusters.iter().all(|c| c.all) || s.clusters.iter().all(|c| c.queues.iter().all(|q| q.is_empty())) {
                continue;
            }
            self.enter_goal(g);
            let s = Arc::make_mut(s);
            self.with_new_mctx_depth(|me| -> R<()> {
                let Some((e, levels)) = me.observing(|me| me.forward_term(g, &rule.term))? else { return Ok(()) };
                if levels.len() != rule.levels {
                    return Ok(());
                }
                let ty = me.m.infer(e)?;
                let ty = me.m.instantiate_mvars(ty);
                let (premises, _, _) = me.open_premises(ty)?;
                if premises.len() != rule.premises {
                    return Ok(());
                }
                let premises: Vec<u32> = premises.iter().map(|&m| me.mvar_id(m)).collect();
                for i in 0..s.clusters.len() {
                    let run = Opened { rule, cluster: i, premises: &premises, levels: &levels };
                    let mut new = Vec::new();
                    if s.clusters[i].all {
                        for slot in 0..rule.clusters[i].len() {
                            me.add_queued(&run, &mut s.clusters[i], slot, &mut new)?;
                        }
                    }
                    if new.is_empty() || s.clusters.iter().any(|c| c.complete.is_empty()) {
                        continue;
                    }
                    let mut products: Vec<Vec<Arc<Match>>> = vec![Vec::new()];
                    for (j, c) in s.clusters.iter().enumerate() {
                        let options = if i == j { &new } else { &c.complete };
                        products = products
                            .into_iter()
                            .flat_map(|p| options.iter().map(move |m| p.iter().cloned().chain([m.clone()]).collect()))
                            .collect();
                    }
                    out.extend(products.into_iter().map(|clusters| Arc::new(FMatch { rule: rule.clone(), clusters })));
                }
                Ok(())
            })?;
        }
        Ok(out)
    }

    /// `addQueuedRawHyps`.
    fn add_queued(&mut self, run: &Opened, cs: &mut ClusterState, slot: usize, new: &mut Vec<Arc<Match>>) -> R<()> {
        for x in std::mem::take(&mut cs.queues[slot]) {
            if let Some(subst) = self.match_premise(run, slot, x)? {
                self.add_hyp_to(run, cs, slot, Hyp { x, subst }, new)?;
            }
        }
        Ok(())
    }

    /// `matchPremise?`.
    fn match_premise(&mut self, run: &Opened, slot: usize, x: u32) -> R<Option<Subst>> {
        let slot = &run.rule.clusters[run.cluster][slot];
        let premise = self.m.mdecl(run.premises[slot.premise]).ty;
        let ty = self.m.fdecl(x).ty;
        let saved = self.m.save();
        let out = (|| {
            if !self.at_transparency(Transparency::Reducible, |me| me.m.is_def_eq(premise, ty))? {
                return Ok(None);
            }
            let mut subst = Subst::empty(run.rule);
            for &d in &slot.deps {
                let var = self.m.st().mvar(run.premises[d]);
                let value = self.m.instantiate_mvars(var);
                if value == var || self.m.has_assignable_mvar(value) {
                    return err("aesop: internal error: matchPremise?: a variable that the hypothesis does not determine");
                }
                subst.premises[d] = Some(value);
            }
            subst.premises[slot.premise] = Some(self.m.st().fvar(x));
            for (i, &l) in run.levels.iter().enumerate() {
                if let Some(l) = self.m.lassignment(l) {
                    subst.levels[i] = Some(self.m.instantiate_level(l));
                }
            }
            Ok(Some(subst))
        })();
        self.m.restore(saved);
        out
    }

    /// The entry of `insts` for `e`, after those that are of another context are dropped.
    fn inst_place(&mut self, insts: &mut Vec<Inst>, e: Expr) -> R<Option<usize>> {
        let mut i = 0;
        while i < insts.len() {
            let other = insts[i].e;
            if !self.known_fvars(other) {
                insts.remove(i);
                continue;
            }
            if self.rigid_eq(other, e)? {
                return Ok(Some(i));
            }
            i += 1;
        }
        Ok(None)
    }

    /// The entry for what `subst` has for the premise `var`, made if there is none.
    fn inst_entry<'c>(&mut self, cs: &'c mut ClusterState, var: usize, slot: usize, subst: &Subst) -> R<&'c mut Inst> {
        let Some(e) = subst.premises[var] else { return err("aesop: internal error: substitution contains no instantiation for a variable") };
        let at = match cs.vars.iter().position(|v| v.0 == (var, slot)) {
            Some(at) => at,
            None => {
                cs.vars.push(((var, slot), Vec::new()));
                cs.vars.len() - 1
            }
        };
        let insts = &mut cs.vars[at].1;
        let i = match self.inst_place(insts, e)? {
            Some(i) => i,
            None => {
                insts.push(Inst { e, matches: Vec::new(), hyps: Vec::new() });
                insts.len() - 1
            }
        };
        Ok(&mut insts[i])
    }

    /// `ClusterState.addHyp`.
    fn add_hyp_to(&mut self, run: &Opened, cs: &mut ClusterState, slot: usize, h: Hyp, new: &mut Vec<Arc<Match>>) -> R<()> {
        if slot == 0 {
            return self.add_match(run, cs, Match { subst: h.subst, level: 0 }, new);
        }
        let h = Arc::new(h);
        let common = &run.rule.clusters[run.cluster][slot].common;
        let mut changed = false;
        for &var in common {
            let inst = self.inst_entry(cs, var, slot, &h.subst)?;
            if !inst.hyps.iter().any(|o| o.x == h.x) {
                inst.hyps.push(h.clone());
                changed = true;
            }
        }
        if !changed {
            return Ok(());
        }
        // `findMatches`: those for the slot before that agree with it on each variable they share.
        let mut found: Option<Vec<Arc<Match>>> = None;
        for &var in common {
            let there = self.inst_entry(cs, var, slot - 1, &h.subst)?.matches.clone();
            found = Some(match found {
                None => there,
                Some(ms) => ms.into_iter().filter(|m| there.iter().any(|o| equiv(run.rule, run.cluster, m, o))).collect(),
            });
        }
        for m in found.unwrap_or_default() {
            self.add_match(run, cs, Match { subst: m.subst.merge(&h.subst), level: m.level + 1 }, new)?;
        }
        Ok(())
    }

    /// `ClusterState.addMatch`.
    fn add_match(&mut self, run: &Opened, cs: &mut ClusterState, m: Match, new: &mut Vec<Arc<Match>>) -> R<()> {
        let slots = &run.rule.clusters[run.cluster];
        let m = Arc::new(m);
        if m.level + 1 == slots.len() {
            if !cs.complete.iter().any(|o| equiv(run.rule, run.cluster, o, &m)) {
                cs.complete.push(m.clone());
                new.push(m);
            }
            return Ok(());
        }
        let next = m.level + 1;
        let common = &slots[next].common;
        let mut changed = false;
        for &var in common {
            let inst = self.inst_entry(cs, var, m.level, &m.subst)?;
            if !inst.matches.iter().any(|o| equiv(run.rule, run.cluster, o, &m)) {
                inst.matches.push(m.clone());
                changed = true;
            }
        }
        if !changed {
            return Ok(());
        }
        self.add_queued(run, cs, next, new)?;
        // `findHyps`.
        let mut found: Option<Vec<Arc<Hyp>>> = None;
        for &var in common {
            let there = self.inst_entry(cs, var, next, &m.subst)?.hyps.clone();
            found = Some(match found {
                None => there,
                Some(hs) => hs.into_iter().filter(|h| there.iter().any(|o| o.x == h.x)).collect(),
            });
        }
        for h in found.unwrap_or_default() {
            self.add_match(run, cs, Match { subst: m.subst.merge(&h.subst), level: next }, new)?;
        }
        Ok(())
    }

    /// `ForwardRuleMatch.getProof`.
    fn fmatch_proof(&mut self, g: u32, m: &FMatch) -> R<Option<Expr>> {
        self.enter_goal(g);
        self.with_new_mctx_depth(|me| {
            let (e, levels) = me.forward_term(g, &m.rule.term)?;
            let ty = me.m.infer(e)?;
            let ty = me.m.instantiate_mvars(ty);
            let (args, bis, _) = me.open_premises(ty)?;
            if args.len() != m.rule.premises || levels.len() != m.rule.levels {
                return err("aesop: the term of a forward rule does not have the arguments expected");
            }
            let mut subst = Subst::empty(&m.rule);
            for c in &m.clusters {
                subst = c.subst.merge(&subst);
            }
            for (&l, value) in levels.iter().zip(&subst.levels) {
                if let Some(value) = *value {
                    me.m.lassign_set(l, value);
                }
            }
            for (&arg, value) in args.iter().zip(&subst.premises) {
                if let Some(value) = *value {
                    let arg = me.mvar_id(arg);
                    me.m.assign(arg, value);
                }
            }
            let found = me.caught(|me| {
                me.synth_app_instances(&args, &bis, false, false, |_| crate::meta::Ex::error(crate::meta::ErrMsg::from("aesop: an instance that does not fit".to_string())))
            })?;
            if found.is_none() {
                return Ok(None);
            }
            let proof = me.m.st().apps(e, &args);
            Ok(Some(me.m.abstract_mvars_expr(proof)?))
        })
    }

    /// `ForwardRuleMatch.apply` with `skipExistingProps`: the new goal, the new hypothesis and those used up.
    pub(super) fn apply_fmatch(&mut self, g: u32, m: &FMatch) -> R<Option<(u32, u32, Vec<u32>)>> {
        self.enter_goal(g);
        let prefix = self.m.n("fwd");
        let name = self.unused_user_name(prefix);
        let Some(proof) = self.fmatch_proof(g, m)? else { return Ok(None) };
        self.enter_goal(g);
        let ty = self.m.infer(proof)?;
        for x in self.local_hyps() {
            let other = self.m.fdecl(x).ty;
            if self.rigid_eq(ty, other)? {
                return Ok(None);
            }
        }
        let next = self.assert_hyp(g, name, ty, proof)?;
        let (xs, next) = self.intro_n(next, 1, &[], false, true)?;
        if !m.rule.destruct {
            return Ok(Some((next, xs[0], Vec::new())));
        }
        self.enter_goal(next);
        let mut used: SmallVec<[u32; 4]> = SmallVec::new();
        for x in self.fmatch_hyps(m) {
            let e = self.m.st().fvar(x);
            if self.m.is_proof(e)? {
                used.push(x);
            }
        }
        let next = self.try_clear_many(next, &used);
        Ok(Some((next, xs[0], used.into_vec())))
    }

    /// `getUnusedUserName`.
    fn unused_user_name(&mut self, base: crate::name::Name) -> crate::name::Name {
        let text = self.m.st_ref().names.display(base).to_string();
        let mut next: Option<usize> = None;
        for (_, n) in self.m.ctx_named(self.m.lctx()) {
            let names = &self.m.st_ref().names;
            if names.has_macro_scopes(n) {
                continue;
            }
            let shown = names.display(n).to_string();
            let i = match shown.strip_prefix(&text) {
                Some("") => 1,
                Some(rest) => match rest.strip_prefix('_').and_then(|r| r.parse::<usize>().ok()) {
                    Some(i) => i + 1,
                    None => continue,
                },
                None => continue,
            };
            next = Some(next.map_or(i, |j| j.max(i)));
        }
        match next {
            None => base,
            Some(i) => self.append_index_after(base, i),
        }
    }
}
