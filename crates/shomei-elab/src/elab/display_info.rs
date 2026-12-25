//! What an editor shows of one declaration (`toolchain/lsp.md`, 表示用の情報の作り方): the goals at each tactic and
//! the types of the identifiers, recorded while the declaration is elaborated once more for them.
//!
//! The record is made from the info trees, where Lean's language server finds the same: the goals of a tactic are
//! written down as its node is made (what is a metavariable then may be a term later), the identifiers when the
//! declaration is done and its terms are complete.  Nothing of it is used by an elaboration.
use super::Elab;
use super::info_tree::{Info, InfoAssignment, Tree};
use super::steps::{GoalView, Look};
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::Ctx;
use crate::name::Name;
use crate::syntax::{Node, Syntax};
use rustc_hash::FxHashMap;

/// What was recorded of a command.
#[derive(Clone, Debug, Default)]
pub struct Recorded {
    /// The roots of the trees.
    pub nodes: Vec<Shape>,
    pub terms: Vec<TermAt>,
}

/// A node of an info tree, as far as showing goals asks about it.
#[derive(Clone, Debug)]
pub struct Shape {
    pub what: What,
    pub children: Vec<Shape>,
}

#[derive(Clone, Debug)]
pub enum What {
    Tactic(Box<TacticAt>),
    /// The expansion of a macro.
    Expansion,
    Other,
}

/// A tactic: its place in the text (bytes), the space after it, and the goals before and after it.
#[derive(Clone, Debug)]
pub struct TacticAt {
    pub range: Option<(u32, u32)>,
    pub trailing: u32,
    /// A `by` block or its token.
    pub by: bool,
    /// The whole syntax is a `by` block.
    pub by_block: bool,
    pub before: Vec<GoalView>,
    pub after: Vec<GoalView>,
}

/// An identifier and what it stands for.
#[derive(Clone, Debug)]
pub struct TermAt {
    pub start: u32,
    pub end: u32,
    /// The constant it names; none for a local.
    pub constant: Option<Name>,
    pub name: String,
    pub ty: String,
    pub binder: bool,
}

/// A recording in progress.
#[derive(Default)]
pub struct Recorder {
    /// How goals are written.
    look: Look,
    /// The goals of the tactics whose nodes are being made, by the number the node carries.
    goals: Vec<(Vec<GoalView>, Vec<GoalView>)>,
    recorded: Recorded,
}

impl Recorder {
    pub fn new(notations: crate::display::Notations) -> Self {
        Recorder { look: Look { notations, ..Look::default() }, ..Recorder::default() }
    }

    pub fn finish(self) -> Recorded {
        self.recorded
    }
}

impl<C: Core> Elab<C> {
    /// The goals as they are now, when they are recorded for the tactic `stx`.
    pub(super) fn goals_shown(&mut self, stx: &Syntax, goals: &[u32]) -> Option<Vec<GoalView>> {
        self.display.as_ref()?;
        stx.head_pos_canonical()?;
        let recorder = self.display.take()?;
        let saved = self.m.lctx();
        let state = self.m.save();
        let views = goals.iter().map(|&g| self.goal_view(g, &recorder.look)).collect();
        self.m.restore(state);
        self.m.set_lctx(saved);
        self.display = Some(recorder);
        Some(views)
    }

    /// Record a tactic with the goals `before` it and the ones after it: the number for its node.
    pub(super) fn record_goals(&mut self, stx: &Syntax, before: Option<Vec<GoalView>>, after: &[u32]) -> Option<u32> {
        let before = before?;
        let after = self.goals_shown(stx, after)?;
        let goals = &mut self.display.as_mut()?.goals;
        goals.push((before, after));
        Some(goals.len() as u32 - 1)
    }

    /// The info trees are about to go: what is to be shown of them is written down.
    pub(super) fn record_trees(&mut self) {
        let Some(mut recorder) = self.display.take() else { return };
        let mut terms = Vec::new();
        for tree in self.info.frames.iter().flatten().chain(&self.info.trees) {
            shapes(tree, &self.info.assignment, &recorder.goals, &mut recorder.recorded.nodes, &mut terms);
        }
        let saved = self.m.lctx();
        for (stx, lctx, e, binder) in terms {
            let Some((start, end)) = stx.head_pos_canonical().zip(stx.tail_pos_canonical()) else { continue };
            if recorder.recorded.terms.iter().any(|t| (t.start, t.end) == (start, end)) {
                continue;
            }
            if let Some((constant, name, ty)) = self.described(&stx, lctx, e, &recorder.look) {
                recorder.recorded.terms.push(TermAt { start, end, constant, name, ty, binder });
            }
        }
        self.m.set_lctx(saved);
        // The numbers in the nodes are of the trees gone through.
        recorder.goals.clear();
        self.display = Some(recorder);
    }

    /// The constant that the identifier `stx` with the term `e` names, its name, and its type, as texts.
    fn described(&mut self, stx: &Syntax, lctx: Ctx, e: Expr, look: &Look) -> Option<(Option<Name>, String, String)> {
        self.m.set_lctx(lctx);
        let e = self.m.instantiate_mvars(e);
        let constant = match self.m.st_ref().get(e) {
            E::Const(c, _) => Some(c),
            _ => None,
        };
        let ty = match constant.and_then(|c| self.m.find(c).map(|found| found.ty)) {
            // With the universe parameters of its declaration.
            Some(ty) => ty,
            None => self.m.infer(e).ok()?,
        };
        let ty = self.m.instantiate_mvars(ty);
        let name = {
            let names = &self.m.st_ref().names;
            match (constant, &*stx.0) {
                (Some(c), _) => names.display(c).to_string(),
                (None, Node::Ident(x, _)) => names.display(names.erase_macro_scopes(*x)).to_string(),
                (None, _) => return None,
            }
        };
        let locals = self.m.engine().ctx_named(lctx);
        let m = &*self.m.engine();
        let shown: FxHashMap<u32, String> = locals.into_iter().map(|(x, n)| (x, if n.is_anon() { "inst✝".into() } else { m.st.names.display(m.st.names.erase_macro_scopes(n)).to_string() })).collect();
        let (kinds, known) = (|c: Name| crate::driver::binder_kinds(m, c), crate::driver::OfConstants(m));
        let text = crate::display::Display::new(&m.st).with_locals(shown).limited(crate::driver::TEXT_LIMIT).with_notations(&look.notations, &known, &kinds).readable(ty);
        Some((constant, name, text))
    }
}

/// An identifier's node: its syntax, its context, its term, whether it binds.
type Term = (Syntax, Ctx, Expr, bool);

fn shapes(tree: &Tree, assignment: &InfoAssignment, goals: &[(Vec<GoalView>, Vec<GoalView>)], out: &mut Vec<Shape>, terms: &mut Vec<Term>) {
    match tree {
        // A context is no node of the tree: Lean's search for a nested tactic does not go on below one.
        Tree::Context(_, inner) => {
            let mut children = Vec::new();
            shapes(inner, assignment, goals, &mut children, terms);
            if !children.is_empty() {
                out.push(Shape { what: What::Other, children });
            }
        }
        Tree::Node(info, below) => {
            if let Info::Term { stx, lctx, expr, is_binder, .. } = info
                && stx.is_ident()
            {
                terms.push((stx.clone(), *lctx, *expr, *is_binder));
            }
            let mut children = Vec::new();
            for tree in below {
                shapes(tree, assignment, goals, &mut children, terms);
            }
            let what = match info {
                Info::Tactic { stx, step, .. } => match step.and_then(|n| goals.get(n as usize)) {
                    Some((before, after)) => {
                        let token = |s: &Syntax| s.atom_val().is_some_and(|t| &*t == "by");
                        let by_block = stx.nargs() == 2 && token(&stx.arg(0));
                        let range = stx.head_pos_canonical().zip(stx.tail_pos_canonical());
                        let end = stx.range_with_trailing().map_or(0, |r| r.end);
                        What::Tactic(Box::new(TacticAt { range, trailing: range.map_or(0, |(_, stop)| end.saturating_sub(stop)), by: by_block || token(stx), by_block, before: before.clone(), after: after.clone() }))
                    }
                    None => What::Other,
                },
                Info::MacroExpansion { .. } => What::Expansion,
                _ => What::Other,
            };
            if children.is_empty() && !matches!(what, What::Tactic(_)) {
                return;
            }
            out.push(Shape { what, children });
        }
        Tree::Hole(hole) => {
            if let Some(filled) = assignment.get(hole) {
                shapes(filled, assignment, goals, out, terms);
            }
        }
        Tree::Lean(_) | Tree::Frozen(_) => {}
    }
}

/// Goals found at a place, as Lean's `GoalsAtResult`.
struct Found<'a> {
    tactic: &'a TacticAt,
    after: bool,
    indented: bool,
    hanging_by: bool,
    priority: u8,
}

impl Recorded {
    /// The goals at the byte `at` of `text`: Lean's `InfoTree.goalsAt?`.  None when no tactic is there; no goal when
    /// the tactics there have closed them all.
    pub fn goals_at(&self, text: &str, at: u32) -> Option<Vec<GoalView>> {
        let column = |at: u32| {
            let at = at as usize;
            text.get(..at).map_or(0, |before| before.rfind('\n').map_or(before, |n| &before[n + 1..]).chars().count())
        };
        let mut found = Vec::new();
        for node in &self.nodes {
            found.extend(goals_below(node, text, at, &column));
        }
        let most = found.iter().map(|f| f.priority).max()?;
        let mut goals = Vec::new();
        for f in found.iter().filter(|f| f.priority == most) {
            goals.extend(if f.after { f.tactic.after.iter().cloned() } else { f.tactic.before.iter().cloned() });
        }
        Some(goals)
    }

    /// The identifier at the byte `at`: the shortest one there.
    pub fn term_at(&self, at: u32) -> Option<&TermAt> {
        self.terms.iter().filter(|t| t.start <= at && at <= t.end).min_by_key(|t| t.end - t.start)
    }
}

fn goals_below<'a>(node: &'a Shape, text: &str, at: u32, column: &dyn Fn(u32) -> usize) -> Vec<Found<'a>> {
    let mut found: Vec<Found> = node.children.iter().flat_map(|c| goals_below(c, text, at, column)).collect();
    let What::Tactic(tactic) = &node.what else { return found };
    let Some((start, stop)) = tactic.range else { return found };
    let here = column(start);
    for f in &mut found {
        if f.hanging_by {
            (f.hanging_by, f.indented) = (false, column(at) <= here);
        }
    }
    let at_end = (stop + tactic.trailing) as usize == text.len();
    let inside = start <= at && (at < stop + tactic.trailing.max(1) || at_end);
    if inside && (found.is_empty() || at >= stop && found.iter().all(|f| f.indented)) {
        return vec![Found {
            tactic,
            after: at > start && !node.children.iter().any(|c| has_nested(c, (start, stop), at)),
            indented: here > column(at),
            hanging_by: tactic.by,
            priority: if at == stop + tactic.trailing { 0 } else { 1 },
        }];
    }
    found
}

/// Whether a tactic in the node, other than the one at `own` itself, ends after `at`.
fn has_nested(node: &Shape, own: (u32, u32), at: u32) -> bool {
    match &node.what {
        What::Tactic(tactic) => {
            // A proof inside a term (`simp [show p by …]`) is not looked into.
            if tactic.by_block {
                return false;
            }
            if tactic.range.is_some_and(|range| range.1 > at && range != own) {
                return true;
            }
            node.children.iter().any(|c| has_nested(c, own, at))
        }
        What::Expansion => node.children.iter().any(|c| has_nested(c, own, at)),
        What::Other => false,
    }
}
