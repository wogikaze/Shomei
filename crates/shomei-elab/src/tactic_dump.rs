//! A record of tactic steps, for comparison with Lean's (`quality/conformance.md`, 証明状態の比較): after each
//! tactic written in the source, the goals it leaves, each as a closed term (the target under its hypotheses).
//!
//! Recording is asked for on the thread that elaborates ([`begin`]).  A step is made with the node of the tactic in
//! the info tree (`withTacticInfoContext`), and the steps of a command are the ones whose nodes are in its trees
//! when it is done ([`finish`]), in the order of the trees: what Lean's trees hold of a file, which is where the
//! host's record comes from.  A tactic that failed inside a combinator that goes on (`first`, `try`, `<;>`) keeps
//! its node, in Lean and here; one whose elaboration was taken back with its trees does not.
//!
//! The rest of leap-elab's recorder of tactic steps (its dumps as text) is not kept: every question about it is
//! answered "no".
use crate::{core::Core, elab::Elab, elab::info_tree, syntax::Syntax};
use std::cell::RefCell;

/// A tactic: where its syntax stands in the source (bytes), its kind (the token's text for a token), and the goals
/// after it.  A goal with something in it that is not determined yet (a metavariable) is none.
#[derive(Clone, Debug)]
pub struct Step {
    pub start: u32,
    pub stop: u32,
    pub kind: String,
    pub goals: Vec<Option<shomei_store::ExprId>>,
    /// The tactic failed: the goals are the ones it failed with.
    pub failed: bool,
}

#[derive(Default)]
struct Recording {
    /// Nothing is recorded for now ([`pause`]).
    paused: bool,
    /// The steps whose nodes are being recorded, by the number their nodes carry less `base`: the steps since
    /// the trees were last gone through.
    base: u32,
    made: Vec<Step>,
    /// The steps of the commands done.
    kept: Vec<Step>,
}

thread_local! {
    static STEPS: RefCell<Option<Recording>> = const { RefCell::new(None) };
}

/// Record the tactic steps of the elaborations on this thread from now on.
pub fn begin() {
    STEPS.with(|s| *s.borrow_mut() = Some(Recording::default()));
}

/// The steps recorded since [`begin`]; recording ends.
pub fn take() -> Vec<Step> {
    STEPS.with(|s| s.borrow_mut().take()).map(|recording| recording.kept).unwrap_or_default()
}

pub fn recording() -> bool {
    STEPS.with(|s| s.borrow().as_ref().is_some_and(|recording| !recording.paused))
}

/// Stop recording for a while, or go on: for an elaboration whose steps are recorded another time.
pub fn pause(paused: bool) {
    STEPS.with(|s| {
        if let Some(recording) = s.borrow_mut().as_mut() {
            recording.paused = paused;
        }
    });
}

/// A step for the node of the tactic `stx`, which left `goals`: its number, for the node.  None when nothing is
/// recorded, or the syntax has no place in the source.
pub fn step<C: Core>(e: &mut Elab<C>, stx: &Syntax, goals: &[u32], failed: bool) -> Option<u32> {
    if !recording() {
        return None;
    }
    // A tactic written in the source: its syntax has its place there.
    let (start, stop) = (stx.head_pos_canonical()?, stx.tail_pos_canonical()?);
    // Lean's `Syntax.getKind`: the token's text for a token, `ident` for an identifier.
    let kind = match stx.atom_val() {
        Some(token) => token.to_string(),
        None if stx.is_ident() => "ident".to_string(),
        None => e.m.st_ref().names.display(stx.kind()).to_string(),
    };
    if std::env::var_os("SHOMEI_DEBUG_STEPS").is_some() {
        eprintln!("[step] {start}..{stop} {kind}{}", if failed { " (failed)" } else { "" });
        for &g in goals {
            let (tag, ty) = {
                let decl = e.m.mdecl(g);
                (decl.user_name, decl.ty)
            };
            let ty = e.m.instantiate_mvars(ty);
            eprintln!("[step]    ?{g} {}: {}", e.m.st_ref().names.display(tag), crate::pp::pp(&e.m, ty, 8));
        }
    }
    let goals = goals.iter().map(|&g| e.closed_goal(g)).collect();
    STEPS.with(|s| {
        let mut recording = s.borrow_mut();
        let made = &mut recording.as_mut()?.made;
        let recording = recording.as_mut()?;
        recording.made.push(Step { start, stop, kind, goals, failed });
        Some(recording.base + recording.made.len() as u32 - 1)
    })
}

/// The info trees recorded so far are about to go (the declaration they are of ends, or its command does): the
/// steps whose nodes they hold are kept, each after the steps of the nodes inside its own (the order in which the
/// tactics finish).  The trees of the nodes still being recorded come first: their nodes are made later.
pub fn finish<C: Core>(e: &Elab<C>) {
    fn walk(tree: &info_tree::Tree, assignment: &info_tree::InfoAssignment, out: &mut Vec<u32>) {
        match tree {
            info_tree::Tree::Context(_, inner) => walk(inner, assignment, out),
            info_tree::Tree::Node(info, children) => {
                for child in children {
                    walk(child, assignment, out);
                }
                if let info_tree::Info::Tactic { step: Some(number), .. } = info {
                    out.push(*number);
                }
            }
            info_tree::Tree::Hole(hole) => {
                if let Some(filled) = assignment.get(hole) {
                    walk(filled, assignment, out);
                }
            }
            info_tree::Tree::Lean(_) | info_tree::Tree::Frozen(_) => {}
        }
    }
    if !recording() {
        return;
    }
    let mut order = Vec::new();
    for tree in e.info.frames.iter().flatten().chain(&e.info.trees) {
        walk(tree, &e.info.assignment, &mut order);
    }
    STEPS.with(|s| {
        if let Some(recording) = s.borrow_mut().as_mut() {
            let made = std::mem::take(&mut recording.made);
            let base = recording.base;
            recording.base += made.len() as u32;
            // A node made before the trees were last gone through has a number below `base`: its step is kept.
            recording.kept.extend(order.into_iter().filter_map(|number| made.get(number.checked_sub(base)? as usize).cloned()));
        }
    });
}

impl<C: Core> Elab<C> {
    /// The goal `g` with its hypotheses bound: `∀ hypotheses, target`, a `let` for a hypothesis with a value, as a
    /// lasting term.  The hypotheses are the goal's local context without what Lean keeps there for itself (a
    /// recursive declaration's own local).  None when something in it is not determined.
    pub fn closed_goal(&mut self, g: u32) -> Option<shomei_store::ExprId> {
        let decl = self.m.mdecl(g);
        let (lctx, target) = (decl.lctx, decl.ty);
        let hypotheses: Vec<u32> = self.m.ctx_fvars(lctx).into_iter().filter(|&x| !self.m.fdecl(x).is_implementation_detail()).collect();
        // What binding the hypotheses does to the metavariables of the goal (one that depends on a hypothesis is
        // assigned another under a binder) is undone: looking at a goal must not change it.
        let state = self.m.save();
        let saved = self.m.lctx();
        self.m.set_lctx(lctx);
        let target = self.m.instantiate_mvars(target);
        // `mkForallFVars hypotheses target (usedLetOnly := false)`.
        let bounds: Vec<crate::meta::binding::Bound> = hypotheses.iter().map(|&x| crate::meta::binding::Bound::FVar(x)).collect();
        let options = crate::meta::binding::BindingOpts { lambda: false, used_only: false, used_let_only: false, eta_reduce: false, generalize_nondep: true, mvar_bi: crate::expr::BI::Implicit };
        let closed = self.m.mk_binding_vars(&bounds, target, options, &[]);
        let closed = closed.ok().and_then(|closed| {
            let closed = self.m.instantiate_mvars(closed);
            let st = self.m.st();
            // Without metadata: the host's goals come through an export, which has none.
            let closed = st.strip_mdata_if(closed, &|_, _| true);
            if st.ex.has_fvar(closed) || st.ex.has_any_mvar(closed) {
                return None;
            }
            st.persist(closed).map(Into::into)
        });
        self.m.restore(state);
        self.m.set_lctx(saved);
        closed
    }
}

pub fn enabled() -> bool {
    false
}

pub fn done(_pos: u32) -> bool {
    false
}

pub fn selected(_stx: &Syntax) -> bool {
    false
}

pub fn options<C: Core>(_e: &mut Elab<C>) {}

pub fn do_term<C: Core>(_e: &Elab<C>, _stx: &Syntax, _expected: crate::expr::Expr, _value: crate::expr::Expr) {}

pub fn terms<C: Core>(_e: &Elab<C>) {}

pub fn enter_command<C: Core>(_e: &mut Elab<C>, _stx: &Syntax) {}

pub fn goals<C: Core>(_e: &mut Elab<C>, _goals: &[u32]) -> String {
    String::new()
}

pub fn record<C: Core>(_e: &Elab<C>, _info: &crate::elab::info_tree::Info, _before: String, _after: String, _error: Option<String>) {}
