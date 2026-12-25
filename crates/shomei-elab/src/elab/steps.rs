//! Proof states kept from one elaboration of a proof to the next (`architecture/core-representation.md`, the
//! states of a proof): after each tactic of the `by` block that is a declaration's proof, the elaborator's state is
//! kept, and a later elaboration of a proof that begins with the same tactics goes on from there.
//!
//! One mechanism serves the steps of a proof tried one at a time (`proof/tactic`), the candidates that begin alike,
//! and the editor, which elaborates a proof again after an edit in it.
//!
//! **What is shared cannot change a result.**  The header of the declaration is elaborated each time.  Where the
//! proof begins, the state of the elaborator is compared with the one the kept states were made from ([`Ground`]):
//! everything the elaboration has made so far, the names it would make next, the environment (which the caller
//! names, [`Steps::enter`]).  Only when all of it is the same are the kept states taken up, and only as far as the
//! tactics are the same syntax at the same places in the text.  What a tactic left is then put back whole: free
//! variables, contexts and metavariables at their numbers, assignments, messages, auxiliary declarations, the
//! counters of names, the instance answers it found, the steps it spent.  A proof elaborated from a kept state is the
//! proof an elaboration from the start makes.
//!
//! Taking parts of proofs from one another (`tool-chain/server-api.md`, 部分証明) is another matter: a part is a
//! theorem of its own (`sub_proof`), and what is known of it is known by its statement and its syntax wherever it
//! stands.  Its place is [`Elab::sub_proof`], which is asked before a block is elaborated; nothing here stands in its
//! way (a block whose parts are taken apart is not kept in steps).
use super::app::{ElabBranch, ElabSaved};
use super::{Elab, tactic::Goals};
use crate::core::Core;
use crate::expr::Expr;
use crate::meta::R;
use crate::meta::arena::{Arena, Ground};
use crate::name::Name;
use crate::syntax::{Info, Node, Syntax};
use std::sync::Arc;

/// How many scratch terms may be there with kept states before the states are dropped and the terms with them.
const MOST_TERMS: usize = 6 << 20;

/// The state after a tactic.
struct Kept<S> {
    /// The state the tactic was run from: none for the beginning of the proof.
    parent: Option<usize>,
    item: Syntax,
    goals: Goals,
    state: ElabBranch<S>,
    /// What the tactic appended.
    arena: Arena,
    counters: Counters,
    /// What the elaborator said it does not support, since the beginning of the proof.
    unsupported: Vec<String>,
    /// The instance answers found by the tactic.
    answers: crate::meta::xcache::Answers,
    /// The terms the tactics embedded in syntax since the beginning of the proof.
    embedded: Vec<Expr>,
    /// The heartbeats spent since the beginning of the proof.
    spent: u64,
    /// What the tactic read of the environment, where that is recorded.
    reads: crate::reads::ReadSet,
}

/// The counters names are made from.
#[derive(Clone, PartialEq)]
struct Counters {
    scope: u64,
    aux_name: usize,
    command_aux_name: usize,
    app_builder: u64,
    fresh: (u64, u64),
}

/// The proofs that begin at the same state.
struct Root<S> {
    place: u64,
    goals: Goals,
    ground: Ground,
    counters: Counters,
    quotation: (Option<u32>, bool),
    aux_name_base: Name,
    level_names: Vec<Name>,
    messages: usize,
    nodes: Vec<Kept<S>>,
    /// When it was last used, for dropping the oldest.
    used: u64,
}

/// What a look at a proof found: the goals after its last tactic.
#[derive(Clone, Debug, Default)]
pub struct Reached {
    pub goals: Vec<GoalView>,
    /// Whether what was reached was reached without anything unsupported or an error.
    pub sound: bool,
}

/// A goal, as text and as a statement.
#[derive(Clone, Debug, Default)]
pub struct GoalView {
    /// Its name (`case …`), when it has one.
    pub tag: Option<String>,
    pub hypotheses: Vec<Hypothesis>,
    pub target: Shown,
    /// The goal with its hypotheses bound, a closed lasting term: none when something in it is not determined.
    pub closed: Option<shomei_store::ExprId>,
}

#[derive(Clone, Debug, Default)]
pub struct Hypothesis {
    pub name: String,
    /// Whether a text can refer to it: its name is one a source can write, and no later hypothesis has it.
    pub accessible: bool,
    pub ty: Shown,
    pub value: Option<Shown>,
}

/// A term of a goal as text.
#[derive(Clone, Debug, Default)]
pub struct Shown {
    pub readable: String,
    /// Written to read back in the goal's context, in the short form and with everything written; none when it was not
    /// asked for or no text can say it.
    pub short: Option<String>,
    pub explicit: Option<String>,
}

/// Which term of a goal: a hypothesis's type or value, or the target.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Which {
    Type(usize),
    Value(usize),
    Target,
}

/// A text for a term of a goal, read: does it elaborate to the term there?
pub struct Probe {
    pub goal: usize,
    pub which: Which,
    pub text: crate::parse::stx::Stx,
}

/// What a look at the goals is to say of them.
#[derive(Default)]
pub struct Look {
    pub notations: crate::display::Notations,
    /// Whether to write the terms so that they read back.
    pub reparsable: bool,
    /// Texts to try, and what came of each.
    pub probes: Vec<Probe>,
    pub agreed: Vec<bool>,
    pub reached: Option<Reached>,
}

/// The kept states of an elaborator.
pub struct Steps<C: Core> {
    roots: Vec<Root<C::Snap>>,
    /// The environment the elaborator is at, as the caller numbers them.
    place: u64,
    clock: u64,
    /// The items of the block being run whose states are kept, by their address.
    armed: Option<*const Node>,
    /// Of the last proof: how many tactics were taken from a kept state, and how many were run.
    pub taken: usize,
    pub run: usize,
    /// How many states may be kept.
    most: usize,
    pub look: Option<Look>,
}

impl<C: Core> Steps<C> {
    pub fn new(most: usize) -> Self {
        Steps { roots: Vec::new(), place: 0, clock: 0, armed: None, taken: 0, run: 0, most, look: None }
    }

    /// The elaborator is at the environment `place` from now on: what is kept is told apart by it.  Of the
    /// environment 0 nothing is kept.
    pub fn enter(&mut self, place: u64) {
        self.place = place;
        (self.taken, self.run) = (0, 0);
    }

    pub fn count(&self) -> usize {
        self.roots.iter().map(|r| r.nodes.len()).sum()
    }

    fn drop_oldest(&mut self) {
        while self.count() > self.most && self.roots.len() > 1 {
            let oldest = (0..self.roots.len()).min_by_key(|&i| self.roots[i].used).expect("a root");
            self.roots.remove(oldest);
        }
        if self.count() > self.most {
            // One proof with more states than may be kept: the states are given up together.
            self.roots.clear();
        }
    }

    pub fn clear(&mut self) {
        self.roots.clear();
    }
}

/// Whether two trees are the same at the same places: the space after the last token aside, which belongs to what
/// comes after.
fn same(a: &Syntax, b: &Syntax, last: bool) -> bool {
    if Arc::ptr_eq(&a.0, &b.0) && a.1 == b.1 {
        return true;
    }
    let info = match (a.1, b.1) {
        (Info::Orig { lead: l, pos: p, trail: t, end: e }, Info::Orig { lead: m, pos: q, trail: u, end: f }) => l == m && p == q && e == f && (last || t == u),
        (x, y) => x == y,
    };
    info && match (&*a.0, &*b.0) {
        (Node::Missing, Node::Missing) => true,
        (Node::Atom(x), Node::Atom(y)) => x == y,
        (Node::Ident(x, p), Node::Ident(y, q)) => x == y && p == q,
        (Node::Node(k, x), Node::Node(l, y)) => {
            // The last child that is anything: empty groups after it have no token.
            let end = x.iter().rposition(|s| !s.0.is_empty_group()).unwrap_or(0);
            k == l && x.len() == y.len() && x.iter().zip(y).enumerate().all(|(i, (x, y))| same(x, y, last && i >= end))
        }
        _ => false,
    }
}

impl Node {
    fn is_empty_group(&self) -> bool {
        matches!(self, Node::Node(_, args) if args.iter().all(|a| a.0.is_empty_group()))
    }
}

/// Where a run in kept steps is.
struct Run<C: Core> {
    base: ElabSaved<C>,
    root: usize,
    at: Option<usize>,
    next: usize,
    /// The heartbeats counted when the proof began, less those of the steps taken over.
    begun: u64,
    embedded: usize,
    /// States are kept after the tactics.
    keep: bool,
    stored: u64,
    fixed: (usize, usize, usize),
}

impl<C: Core> Elab<C> {
    /// Before the declaration's terms go: whether kept states need them.
    pub(super) fn keep_or_drop_steps(&mut self) {
        let Some(steps) = &mut self.steps else { return };
        steps.armed = None;
        if self.m.st_ref().ex.local_len() > MOST_TERMS {
            steps.clear();
        }
        let keep = steps.count() != 0;
        self.m.engine().keep_scratch = keep;
    }

    /// The block `code` begins, the proof of the declaration when `body`: its items are run in kept steps.
    pub(super) fn arm_steps(&mut self, code: &Syntax, body: bool) {
        let Some(steps) = &mut self.steps else { return };
        steps.armed = None;
        // Of an environment that is not told apart nothing is kept, but its goals can be looked at.
        let wanted = steps.place != 0 || steps.look.is_some();
        let plain = wanted && !self.info.enabled && self.sub_proofs.is_none() && !self.suppress_elab_errors;
        if body && plain && code.kind() == self.k.tactic_seq && code.arg(0).kind() == self.k.tactic_seq1 {
            steps.armed = Some(Arc::as_ptr(&code.arg(0).arg(0).0));
        }
    }

    pub(super) fn keeps_steps_of(&self, items: &Syntax) -> bool {
        self.steps.as_ref().is_some_and(|s| s.armed == Some(Arc::as_ptr(&items.0)))
    }

    fn step_counters(&mut self) -> Counters {
        Counters {
            scope: super::hygiene::next_scope(),
            aux_name: self.aux_name_idx,
            command_aux_name: self.command_aux_name_idx,
            app_builder: self.app_builder_fresh,
            fresh: self.m.engine().fresh_counters(),
        }
    }

    fn set_step_counters(&mut self, c: &Counters) {
        super::hygiene::set_next_scope(c.scope);
        self.aux_name_idx = c.aux_name;
        self.command_aux_name_idx = c.command_aux_name;
        self.app_builder_fresh = c.app_builder;
        self.m.engine().set_fresh_counters(c.fresh);
    }

    /// Run the items of a proof, from the latest kept state that a proof with the same first items has left, and keep
    /// the state after each.
    pub(super) fn eval_kept_items(&mut self, items: &Syntax, kind: Name, goals: &mut Goals) -> R<()> {
        let known = self.steps.as_ref().is_some_and(|s| s.place != 0);
        let mut run = known.then(|| self.take_up_steps(items, goals));
        for (i, item) in items.args().iter().enumerate().skip(run.as_ref().map_or(0, |r| r.next)) {
            if i % 2 == 1 {
                self.token_info(item, kind, goals)?;
                continue;
            }
            if known && let Some(steps) = &mut self.steps {
                steps.run += 1;
            }
            self.eval_tactic(item, goals)?;
            if let Some(run) = &mut run {
                self.keep_step(run, item, goals);
            }
        }
        if self.steps.as_ref().is_some_and(|s| s.look.is_some()) {
            self.look_at(goals)?;
        }
        Ok(())
    }

    fn take_up_steps(&mut self, items: &Syntax, goals: &mut Goals) -> Run<C> {
        crate::reads::cut();
        let ground = self.m.engine().ground();
        let counters = self.step_counters();
        let quotation = super::hygiene::quotation_index();
        let base = self.save_elab();
        let begun = self.m.heartbeats();
        let (messages, embedded) = (self.messages.len(), self.expr_stx.len());
        let fixed = (self.fixed_elabs.len(), self.do_actions.len(), self.task_logs.len());
        let stored = self.m.engine().xcache.stored;
        let steps = self.steps.as_mut().expect("steps are kept");
        steps.clock += 1;
        let (clock, place) = (steps.clock, steps.place);
        let found = steps.roots.iter().position(|r| {
            r.place == place
                && r.goals == *goals
                && r.counters == counters
                && r.quotation == quotation
                && r.aux_name_base == self.aux_name_base
                && r.level_names == self.level_names
                && r.messages == messages
                && crate::meta::Meta::stands_on(&r.ground, &ground)
        });
        let root = found.unwrap_or_else(|| {
            steps.roots.push(Root { place, goals: goals.clone(), ground, counters, quotation, aux_name_base: self.aux_name_base, level_names: self.level_names.clone(), messages, nodes: Vec::new(), used: clock });
            steps.roots.len() - 1
        });
        let kept = &mut steps.roots[root];
        kept.used = clock;
        // The way along the kept states as far as the items are the same.
        let (mut path, mut next) = (Vec::new(), 0);
        for (i, item) in items.args().iter().enumerate().step_by(2) {
            let parent = path.last().copied();
            let Some(n) = kept.nodes.iter().position(|n| n.parent == parent && same(&n.item, item, true)) else { break };
            path.push(n);
            next = i + 1;
        }
        steps.taken += path.len();
        let mut run = Run { base, root, at: None, next, begun, embedded, keep: true, stored, fixed };
        let Some(&last) = path.last() else { return run };
        // The states move out while the elaborator goes to them.
        let nodes = std::mem::take(&mut kept.nodes);
        let engine = self.m.engine();
        for &n in &path {
            engine.arena_extend(&nodes[n].arena);
        }
        engine.arena_extended();
        for &n in &path {
            crate::reads::note_all(&nodes[n].reads);
            engine.xcache.take_answers(&nodes[n].answers);
        }
        let node = &nodes[last];
        self.goto_elab(&run.base, &node.state);
        self.set_step_counters(&node.counters);
        self.expr_stx.extend_from_slice(&node.embedded);
        *goals = node.goals.clone();
        crate::elab::lean_meta::note_unsupported(node.unsupported.clone());
        // The steps count as spent.
        crate::lean_rt::obj::add_heartbeats(node.spent);
        crate::reads::cut();
        run.at = Some(last);
        run.stored = self.m.engine().xcache.stored;
        self.steps.as_mut().expect("steps are kept").roots[root].nodes = nodes;
        run
    }

    fn keep_step(&mut self, run: &mut Run<C>, item: &Syntax, goals: &Goals) {
        // What a state has no place for: elaborators and actions fixed for a syntax still to be met.
        if !run.keep || run.fixed != (self.fixed_elabs.len(), self.do_actions.len(), self.task_logs.len()) {
            run.keep = false;
            return;
        }
        let root = &self.steps.as_ref().expect("steps are kept").roots[run.root];
        let from = run.at.map_or(root.ground.marks(), |n| root.nodes[n].arena.end());
        let engine = self.m.engine();
        if !engine.keeps_ground(&self.steps.as_ref().expect("steps are kept").roots[run.root].ground) {
            run.keep = false;
            return;
        }
        let arena = engine.arena_since(from);
        let answers = engine.xcache.answers_since(run.stored);
        run.stored = engine.xcache.stored;
        let state = self.kept_branch(&run.base);
        let unsupported = crate::elab::lean_meta::take_unsupported();
        crate::elab::lean_meta::note_unsupported(unsupported.clone());
        let counters = self.step_counters();
        let spent = self.m.heartbeats().wrapping_sub(run.begun);
        let node = Kept { parent: run.at, item: item.clone(), goals: goals.clone(), state, arena, counters, unsupported, answers, embedded: self.expr_stx[run.embedded..].to_vec(), spent, reads: crate::reads::cut() };
        let steps = self.steps.as_mut().expect("steps are kept");
        let nodes = &mut steps.roots[run.root].nodes;
        nodes.push(node);
        run.at = Some(nodes.len() - 1);
        if steps.count() > steps.most {
            // Never the proof being run.
            let used = steps.roots[run.root].used;
            steps.drop_oldest();
            match steps.roots.iter().position(|r| r.used == used) {
                Some(root) => run.root = root,
                None => run.keep = false,
            }
        }
    }

    /// Look at the goals, as asked, and leave the proof there.
    fn look_at(&mut self, goals: &mut Goals) -> R<()> {
        self.prune(goals);
        let mut look = self.steps.as_mut().and_then(|s| s.look.take()).expect("a look is asked for");
        let said = crate::elab::lean_meta::take_unsupported();
        let sound = said.is_empty() && !self.messages.has_errors();
        let saved = self.m.lctx();
        let mut views = Vec::new();
        for (i, &g) in goals.iter().enumerate() {
            for probe in 0..look.probes.len() {
                if look.probes[probe].goal == i {
                    let agreed = self.try_text(g, look.probes[probe].which, &look.probes[probe].text.to_syntax());
                    look.agreed.push(agreed);
                }
            }
            views.push(self.goal_view(g, &look));
        }
        // What was tried says nothing about the proof.
        crate::elab::lean_meta::take_unsupported();
        crate::elab::lean_meta::note_unsupported(said);
        self.m.set_lctx(saved);
        look.reached = Some(Reached { goals: views, sound });
        self.steps.as_mut().expect("steps are kept").look = Some(look);
        // The rest of the declaration is of no interest: the goals are closed as after an error.
        for g in std::mem::take(goals) {
            if !self.m.is_assigned(g) {
                self.admit_goal(g, true)?;
            }
        }
        Ok(())
    }

    /// The hypotheses of a goal that are shown, as Lean shows them (none that it keeps for itself).
    fn shown_hypotheses(&mut self, g: u32) -> Vec<(u32, Name)> {
        let lctx = self.m.mdecl(g).lctx;
        let named = self.m.engine().ctx_named(lctx);
        named.into_iter().filter(|&(x, _)| !self.m.fdecl(x).is_implementation_detail()).collect()
    }

    /// A term of a goal, instantiated: none for a value that is not there (or hidden).
    fn goal_term(&mut self, g: u32, which: Which, hypotheses: &[(u32, Name)]) -> Option<Expr> {
        let e = match which {
            Which::Target => self.m.mdecl(g).ty,
            Which::Type(i) => self.m.fdecl(hypotheses.get(i)?.0).ty,
            Which::Value(i) => self.m.fdecl(hypotheses.get(i)?.0).visible_value()?,
        };
        self.m.set_lctx(self.m.mdecl(g).lctx);
        Some(self.m.instantiate_mvars(e))
    }

    pub(super) fn goal_view(&mut self, g: u32, look: &Look) -> GoalView {
        let hypotheses = self.shown_hypotheses(g);
        let mut names = rustc_hash::FxHashMap::default();
        let mut writable = rustc_hash::FxHashMap::default();
        let mut shown = Vec::new();
        for (i, &(x, name)) in hypotheses.iter().enumerate() {
            let table = &self.m.st_ref().names;
            let hygienic = table.has_macro_scopes(name) || table.is_internal(name);
            let clean = table.display(table.erase_macro_scopes(name)).to_string();
            let accessible = !hygienic && !name.is_anon() && !hypotheses[i + 1..].iter().any(|&(_, n)| n == name);
            let text = if name.is_anon() { "inst✝".to_string() } else if accessible { clean } else { format!("{clean}✝") };
            names.insert(x, text.clone());
            if accessible {
                writable.insert(x, text.clone());
            }
            shown.push((text, accessible));
        }
        let terms: Vec<(Option<Expr>, Option<Expr>)> = (0..hypotheses.len()).map(|i| (self.goal_term(g, Which::Type(i), &hypotheses), self.goal_term(g, Which::Value(i), &hypotheses))).collect();
        let target = self.goal_term(g, Which::Target, &hypotheses).expect("a goal has a target");
        let tag = {
            let table = &self.m.st_ref().names;
            let name = self.m.mdecl(g).user_name;
            (!name.is_anon()).then(|| table.display(table.erase_macro_scopes(name)).to_string())
        };
        let closed = self.closed_goal(g);
        let m = &*self.m.engine();
        let (kinds, known) = (|c: Name| crate::driver::binder_kinds(m, c), crate::driver::OfConstants(m));
        let follow = |c: Name, applied: usize| m.env.get_eager(c).is_some_and(|constant| crate::display::levels_follow(&m.st, &constant.lparams, constant.ty, applied));
        let show = |e: Expr| -> Shown {
            let plain = crate::display::Display::new(&m.st).with_locals(names.clone()).limited(crate::driver::TEXT_LIMIT).with_notations(&look.notations, &known, &kinds);
            let readable = plain.readable(e);
            let (mut short, mut explicit) = (None, None);
            if look.reparsable && !m.st.ex.has_any_mvar(e) {
                let display = crate::display::Display::new(&m.st).with_locals(writable.clone()).limited(crate::driver::TEXT_LIMIT).with_notations(&look.notations, &known, &kinds).with_levels(&follow);
                let text = display.short(e, false);
                short = (display.unwritable().is_none() && !display.too_long()).then_some(text);
                let text = display.reparsable(e);
                explicit = (display.unwritable().is_none() && !display.too_long()).then_some(text);
            }
            Shown { readable, short, explicit }
        };
        let hypotheses = shown.into_iter().zip(terms).map(|((name, accessible), (ty, value))| Hypothesis { name, accessible, ty: ty.map(&show).unwrap_or_default(), value: value.map(&show) }).collect();
        GoalView { tag, hypotheses, target: show(target), closed }
    }

    /// Whether the text `stx`, elaborated in the context of the goal, is the term `which` of it, up to the names of
    /// binders.
    fn try_text(&mut self, g: u32, which: Which, stx: &Syntax) -> bool {
        let hypotheses = self.shown_hypotheses(g);
        let Some(term) = self.goal_term(g, which, &hypotheses) else { return false };
        let saved = self.save_elab();
        let recover = std::mem::replace(&mut self.tactic_recover, false);
        let made = self.without_err_to_sorry(|me| {
            let expected = if matches!(which, Which::Value(_)) { me.m.infer(term).ok() } else { None };
            me.with_synthesize(|me| if expected.is_none() { me.elab_type(stx) } else { me.elab_ensuring(stx, expected) })
        });
        self.tactic_recover = recover;
        let agreed = made.is_ok_and(|made| {
            let made = self.m.instantiate_mvars(made);
            crate::meta::alpha_eq(self.m.st_ref(), made, term, &mut Default::default())
        });
        self.restore_elab(&saved);
        agreed
    }
}
