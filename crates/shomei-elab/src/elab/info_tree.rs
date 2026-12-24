//! Info trees (Lean's `InfoTree`, `Lean.Elab.InfoTree`): what elaborating each piece of syntax produced (the term it
//! elaborated to, the variables it bound, tactic goals, macro expansions), recorded where Lean records it. They are
//! an output of elaboration, read by Lean's linters and the language server; Lean code reads them as Lean
//! `InfoTree`s (`lean_meta::info`).
//!
//! A tree refers to the terms, local contexts and metavariables of the declaration being elaborated; Lean code's
//! own trees, recorded while it runs on the native elaborator's behalf, are grafted in as Lean objects.
use super::{Elab, R};
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::{Ctx, Ex};
use crate::name::Name;
use crate::syntax::Syntax;

/// The elaborator an `ElabInfo` names: Lean's elaborator declaration for a syntax kind the native elaborator ran,
/// read from Lean's elaborator tables when the tree reaches Lean code.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Elaborator {
    Anonymous,
    Decl(Name),
    /// The first term elaborator of the kind (`elabUsingElabFns`'s `elabFn.declName`).
    TermKind(Name),
    /// The first command elaborator of the kind.
    CommandKind(Name),
    /// The first tactic elaborator of the kind.
    TacticKind(Name),
}

/// `Lean.Elab.Info`, for the kinds the native elaborator records.
#[derive(Clone, Debug)]
pub enum Info {
    /// `TermInfo`.
    Term { elaborator: Elaborator, stx: Syntax, lctx: Ctx, expected: Option<Expr>, expr: Expr, is_binder: bool, displayable: bool },
    /// `PartialTermInfo`: a term that failed to elaborate.
    PartialTerm { elaborator: Elaborator, stx: Syntax, lctx: Ctx, expected: Option<Expr> },
    /// `CommandInfo`.
    Command { elaborator: Elaborator, stx: Syntax },
    /// `TacticInfo`: the goals and their contexts at both boundaries of the tactic.
    /// `step`: the node's entry in the record of tactic steps, when one is kept (`crate::tactic_dump`).
    Tactic { elaborator: Elaborator, stx: Syntax, before: TacticState, after: TacticState, step: Option<u32> },
    /// `MacroExpansionInfo`.
    MacroExpansion { lctx: Ctx, stx: Syntax, output: Syntax },
    /// `CompletionInfo.fieldId` for a structure literal field.
    FieldCompletion { stx: Syntax, name: Name, lctx: Ctx, structure: Name },
    /// `CompletionInfo.dot` for a field of the term `expr` (`addDotCompletionInfo`).
    DotTermCompletion { stx: Syntax, lctx: Ctx, expr: Expr, expected: Option<Expr> },
    /// `CompletionInfo.dotId` for an identifier inferred from the expected type.
    DotCompletion { stx: Syntax, name: Name, lctx: Ctx, expected: Option<Expr> },
    /// `CompletionInfo.id` for an identifier `resolveName` resolves, or one a dot trails (`elabCompletion`'s, `dangling`).
    IdCompletion { stx: Syntax, id: Name, dangling: bool, lctx: Ctx, expected: Option<Expr> },
    /// `CompletionInfo.endSection` for an `end` command: its name, whether a dot trails it, and the names of the
    /// scopes, innermost first.
    EndSectionCompletion { stx: Syntax, id: Option<Name>, dangling: bool, scopes: Vec<String> },
    /// Error name completion spans the identifier, including a trailing dot.
    ErrorNameCompletion { stx: Syntax, partial: Syntax },
    ErrorName { stx: Syntax, name: Name },
    /// `FieldInfo`.
    Field { proj: Name, field: Name, lctx: Ctx, val: Expr, stx: Syntax },
    /// An inherited field whose default is redeclared.
    FieldRedecl { stx: Syntax },
    /// `FVarAliasInfo`: free variable `id` stands for `base`.
    FVarAlias { user_name: Name, id: u32, base: u32 },
    /// `Term.BodyInfo` (a `CustomInfo`): a definition's body, `None` when it failed to elaborate.
    Body { stx: Syntax, value: Option<Expr> },
    /// `Term.AsyncBodyInfo`: the information recorded by a theorem's proof task.
    AsyncBody { stx: Syntax },
    /// `Tactic.UnusedSimpArgsInfo` (a `CustomInfo`): which arguments of the `simp` call `stx` a run used.
    UnusedSimpArgs { stx: Syntax, mask: Vec<bool> },
    /// `Term.CoeExpansionTrace`: the instances unfolded when elaborating a coercion.
    CoeExpansion { stx: Syntax, declarations: Vec<Name> },
    /// `ChoiceInfo`: overloaded/ambiguous candidates when no single alternative was committed.
    Choice { elaborator: Elaborator, stx: Syntax },
    /// `ChoiceResolutionInfo`: which alternative of a `choice` syntax node was chosen.
    ChoiceResolution { stx: Syntax, chosen_alt_idx: usize },
}

#[derive(Clone, Debug)]
pub struct TacticState {
    pub(crate) goals: Vec<u32>,
    pub(super) version: crate::meta::projection::TacticVersion,
}

impl TacticState {
    pub(super) fn capture(m: &mut impl Core, goals: Vec<u32>) -> Self {
        Self { goals, version: m.tactic_version() }
    }
}

/// `PartialContextInfo`.
#[derive(Clone, Debug)]
pub enum Context {
    /// `commandCtx`: the command's context, its metavariables as they are when its trees are read.
    Command,
    /// A command context captured before a scoped term leaves its environment, namespace and options.
    SavedCommand(LeanContext),
    ParentDecl(Name),
    AutoImplicit(Vec<Expr>),
}

/// A Lean `InfoTree` object Lean code recorded, owned.
#[derive(Clone)]
pub struct LeanTree(pub crate::lean_rt::obj::Obj<crate::lean_rt::views::InfoTree>);

impl std::fmt::Debug for LeanTree {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "LeanTree({:#x})", self.0.borrow().addr())
    }
}

/// The owned Lean values of a scoped command context. Its metavariable context is made with the tree it encloses.
#[derive(Clone)]
pub struct LeanContext {
    pub(crate) env: crate::lean_rt::obj::Obj,
    pub(crate) options: crate::lean_rt::obj::Obj<crate::lean_rt::views::Options>,
    pub(crate) namespace: crate::lean_rt::obj::Obj<crate::lean_rt::views::Name>,
    pub(crate) opens: crate::lean_rt::obj::Obj<crate::lean_rt::view::List<crate::lean_rt::views::OpenDecl>>,
}

impl std::fmt::Debug for LeanContext {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "LeanContext({:#x})", self.env.borrow().addr())
    }
}

/// `InfoTree`.
#[derive(Clone, Debug)]
pub enum Tree {
    Context(Context, Box<Tree>),
    Node(Info, Vec<Tree>),
    /// A tree to come: the one elaborating metavariable `m` (a postponed term or tactic block) makes later.
    Hole(u32),
    /// A tree Lean code recorded, referring to the declaration's terms.
    Lean(LeanTree),
    /// A tree made Lean's (`freeze_info_trees`), which outlives the declaration.
    Frozen(LeanTree),
}

/// Hole assignments saved with a speculative elaboration. A snapshot shares the existing tree bodies.
pub type InfoAssignment = im::HashMap<u32, std::sync::Arc<Tree>, rustc_hash::FxBuildHasher>;

/// The trees of an asynchronous theorem's proof a frozen tree has as the hole named `.0` (`elabAsync`'s
/// `lazyAssignment`).
#[derive(Clone)]
pub struct LazyBody(pub crate::lean_rt::obj::Obj<crate::lean_rt::views::Name>, pub LeanTree);

impl std::fmt::Debug for LazyBody {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "LazyBody({:?})", self.1)
    }
}

/// `InfoState`: the trees of the node being recorded, and the trees of holes filled in.
#[derive(Clone, Debug)]
pub struct State {
    pub enabled: bool,
    pub assignment: InfoAssignment,
    /// The proof trees of the asynchronous theorems whose holes the frozen trees have, filled once read.
    pub lazy: Vec<LazyBody>,
    pub trees: Vec<Tree>,
    /// The trees of the enclosing nodes being recorded, set aside for their children's.
    pub frames: Vec<Vec<Tree>>,
    /// The handler that runs the innermost tactic being recorded, when it is a declaration the node names as its
    /// elaborator (`expandEval`'s `elaborator := m.declName` for a macro) rather than the first elaborator of its kind.
    pub tactic_elaborator: Option<Name>,
}

impl Default for State {
    fn default() -> Self {
        State { enabled: true, assignment: Default::default(), lazy: Vec::new(), trees: Vec::new(), frames: Vec::new(), tactic_elaborator: None }
    }
}

impl Tree {
    /// The terms the tree's nodes record and the goals of its tactic nodes, which name the metavariables Lean code
    /// reads the tree with.
    pub(crate) fn terms(&self, goal: &mut impl FnMut(u32) -> Expr, out: &mut Vec<Expr>) {
        match self {
            Tree::Context(c, t) => {
                if let Context::AutoImplicit(xs) = c {
                    out.extend(xs.iter().copied());
                }
                t.terms(goal, out);
            }
            Tree::Node(info, children) => {
                match info {
                    Info::Term { expected, expr, .. } => out.extend(std::iter::once(*expr).chain(*expected)),
                    Info::PartialTerm { expected, .. } | Info::DotCompletion { expected, .. }
                    | Info::IdCompletion { expected, .. } => out.extend(*expected),
                    Info::DotTermCompletion { expr, expected, .. } => out.extend(std::iter::once(*expr).chain(*expected)),
                    Info::Field { val, .. } => out.push(*val),
                    Info::Body { value, .. } => out.extend(*value),
                    Info::Tactic { before, after, .. } => {
                        out.extend(before.goals.iter().chain(&after.goals).map(|&g| goal(g)));
                    }
                    _ => {}
                }
                for t in children {
                    t.terms(goal, out);
                }
            }
            Tree::Hole(_) | Tree::Lean(_) | Tree::Frozen(_) => {}
        }
    }

    /// `InfoTree.substitute`: holes replaced by the trees assigned to them.
    pub fn substitute(self, a: &InfoAssignment) -> Tree {
        match self {
            Tree::Context(c, t) => Tree::Context(c, Box::new(t.substitute(a))),
            Tree::Node(i, cs) => Tree::Node(i, cs.into_iter().map(|t| t.substitute(a)).collect()),
            Tree::Hole(m) => match a.get(&m) {
                Some(t) => t.as_ref().clone().substitute(a),
                None => Tree::Hole(m),
            },
            Tree::Lean(t) => Tree::Lean(t),
            Tree::Frozen(t) => Tree::Frozen(t),
        }
    }

    /// Whether the tree is a tactic block's (`runTactic`'s node under its contexts): what fills a hole once.
    pub(crate) fn is_tactic_block(&self) -> bool {
        match self {
            Tree::Context(_, t) => t.is_tactic_block(),
            Tree::Node(Info::Tactic { .. }, _) => true,
            _ => false,
        }
    }

    fn has_hole_for(&self, m: u32) -> bool {
        match self {
            Tree::Hole(x) => *x == m,
            Tree::Context(_, t) => t.has_hole_for(m),
            Tree::Node(_, cs) => cs.iter().any(|t| t.has_hole_for(m)),
            Tree::Lean(_) | Tree::Frozen(_) => false,
        }
    }
}

/// What `withInfoContext'`'s `mkInfo` makes of a result: a node, or a hole for a metavariable elaborated later.
pub enum Made {
    Node(Info),
    Hole(u32),
}

impl<C: Core> Elab<C> {
    /// `getResetInfoTrees`: the trees recorded so far set aside, for a node's children to be recorded.
    pub(crate) fn push_info_frame(&mut self) {
        let t = std::mem::take(&mut self.info.trees);
        self.info.frames.push(t);
    }

    /// The trees recorded since `push_info_frame`, those set aside the state's again.
    pub(crate) fn pop_info_frame(&mut self) -> Vec<Tree> {
        let saved = self.info.frames.pop().expect("an info frame set aside");
        std::mem::replace(&mut self.info.trees, saved)
    }

    /// `pushInfoTree`.
    pub(crate) fn push_info_tree(&mut self, t: Tree) {
        if self.info.enabled {
            self.info.trees.push(t);
        }
    }

    /// `pushInfoLeaf`.
    pub(crate) fn push_info_leaf(&mut self, i: Info) {
        self.push_info_tree(Tree::Node(i, Vec::new()));
    }

    /// `Elab.withInfoContext'`: the trees `f` records become the children of the node `mk` makes from its result,
    /// or of `on_err`'s when it fails; when `mk` gives a hole, they are dropped for it.
    pub(crate) fn with_info_context<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> R<T>,
        mk: impl FnOnce(&mut Self, &T) -> Made,
        on_err: impl FnOnce(&mut Self) -> Info,
    ) -> R<T> {
        if !self.info.enabled {
            return f(self);
        }
        self.push_info_frame();
        let r = f(self);
        let made = match &r {
            Ok(x) => mk(self, x),
            // An elaborator that does not take the syntax leaves no node: Lean restores the state it began with.
            Err(ex) if ex.is_unsupported_syntax() => {
                self.pop_info_frame();
                return r;
            }
            Err(_) => Made::Node(on_err(self)),
        };
        let children = self.pop_info_frame();
        self.info.trees.push(match made {
            Made::Node(i) => Tree::Node(i, children),
            Made::Hole(m) => Tree::Hole(m),
        });
        r
    }

    /// `withInfoTreeContext`: the trees `f` records, made one tree by `mk`.
    pub(crate) fn with_info_tree_context<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>, mk: impl FnOnce(&mut Self, Vec<Tree>) -> Tree) -> R<T> {
        if !self.info.enabled {
            return f(self);
        }
        self.push_info_frame();
        let r = f(self);
        let children = self.pop_info_frame();
        let t = mk(self, children);
        self.info.trees.push(t);
        r
    }

    /// `elabCommand` of the end of input (`elabEoi`, which does nothing): its command info node.
    pub(crate) fn elab_eoi(&mut self, stx: &Syntax) -> crate::meta::R<()> {
        if self.info.enabled {
            let info = Info::Command { elaborator: Elaborator::CommandKind(stx.kind()), stx: stx.clone() };
            self.info.trees.push(Tree::Context(Context::Command, Box::new(Tree::Node(info, Vec::new()))));
        }
        // `elabCommand`'s trace node and messages; `elabEoi` does nothing.
        self.with_command_trace(stx, |_| Ok(()))
    }

    /// `getResetInfoTrees`: the info trees made since the enclosing context, taken.
    pub(crate) fn take_info_trees(&mut self) -> Vec<Tree> {
        std::mem::take(&mut self.info.trees)
    }

    /// `modifyInfoState (·.trees ++ trees)`.
    pub(crate) fn restore_info_trees(&mut self, trees: Vec<Tree>) {
        self.info.trees.extend(trees);
    }

    /// A command's deriving handlers and finalizers complete the same command info tree.
    pub(crate) fn complete_command_info(&mut self, start: usize, stx: &Syntax) {
        if self.info.trees.len() <= start + 1 {
            return;
        }
        let mut extra = self.info.trees.split_off(start + 1);
        if let Tree::Context(Context::Command | Context::SavedCommand(_), tree) = &mut self.info.trees[start]
            && let Tree::Node(Info::Command { .. }, children) = &mut **tree
        {
            children.append(&mut extra);
        } else {
            let first = self.info.trees.pop().expect("the command's first info tree");
            let info = Info::Command { elaborator: Elaborator::CommandKind(stx.kind()), stx: stx.clone() };
            let tree = Tree::Node(info, std::iter::once(first).chain(extra).collect());
            self.info.trees.push(Tree::Context(Context::Command, Box::new(tree)));
        }
    }

    /// `withSaveInfoContext`: the trees `f` records, holes filled in, each in the command's context.
    pub(crate) fn with_save_info_context<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.with_saved_partial_info_context(f, Context::Command)
    }

    /// `withSaveParentDeclInfoContext`.
    pub(crate) fn with_save_parent_decl_info_context<T>(&mut self, decl: Name, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.with_saved_partial_info_context(f, Context::ParentDecl(decl))
    }

    fn with_saved_partial_info_context<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>, c: Context) -> R<T> {
        if !self.info.enabled {
            return f(self);
        }
        self.push_info_frame();
        let r = f(self);
        let trees = self.pop_info_frame();
        // Preserve the command's scoped values while native trees and their pending holes stay in the same
        // conversion as the enclosing declaration. This also gives free-variable uses one identity across scopes.
        let c = if matches!(c, Context::Command) && self.info_readers > 0 {
            match self.lean_meta_command_info_context() {
                Some(Ok(context)) => Context::SavedCommand(context),
                Some(Err(m)) => return Err(crate::meta::Ex::error(m)),
                None => c,
            }
        } else {
            c
        };
        let trees: Vec<Tree> = trees.into_iter().map(|t| Tree::Context(c.clone(), Box::new(t.substitute(&self.info.assignment)))).collect();
        self.info.trees.extend(trees);
        r
    }

    /// `withInfoHole`: the last tree `f` records is the one hole `m` stands for; the others are dropped.
    pub(crate) fn with_info_hole<T>(&mut self, m: u32, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        if !self.info.enabled {
            return f(self);
        }
        self.push_info_frame();
        let r = f(self);
        let mut trees = self.pop_info_frame();
        if let Some(t) = trees.pop() {
            self.info.assignment.insert(m, std::sync::Arc::new(t));
        }
        r
    }

    /// `withInfoHole` of a metavariable no tree has a hole of (`tacticToDischarge`'s goal, which `Term.runTactic` runs
    /// the discharger on): the trees `f` records belong to no tree, and are dropped.
    pub(crate) fn with_unreferenced_info_hole<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        if !self.info.enabled {
            return f(self);
        }
        self.push_info_frame();
        let r = f(self);
        drop(self.pop_info_frame());
        r
    }

    /// `withMacroExpansionInfo`.
    pub(crate) fn with_macro_expansion_info<T>(&mut self, stx: &Syntax, output: &Syntax, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let (stx, output) = (stx.clone(), output.clone());
        self.term_reader.expansions.push_back((stx.clone(), output.clone()));
        let r = self.with_info_tree_context(f, |me, cs| Tree::Node(Info::MacroExpansion { lctx: me.m.lctx(), stx, output }, cs));
        let r = self.add_macro_stack(r);
        self.term_reader.expansions.pop_back();
        r
    }

    /// `withMacroExpansion`'s macro stack entry alone, for a macro the native elaborator takes as the term it expands
    /// to.
    pub(crate) fn with_macro_stack_entry<T>(&mut self, stx: &Syntax, output: &Syntax, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.term_reader.expansions.push_back((stx.clone(), output.clone()));
        let r = f(self);
        let r = self.add_macro_stack(r);
        self.term_reader.expansions.pop_back();
        r
    }

    /// The error contexts' `addMacroStack` under `pp.macroStack`: an error thrown under macro expansions gets the
    /// innermost expansion's result and each expansion's syntax, innermost first. The error gets the stack it was
    /// thrown under once, where it leaves the innermost expansion or where it is logged inside it.
    pub(crate) fn add_macro_stack<T>(&mut self, r: R<T>) -> R<T> {
        use crate::meta::msg_data::MsgData;
        match r {
            Err(ex) if self.m.opts().pp_macro_stack && ex.error_msg().is_some_and(|e| !e.has_macro_stack()) && !self.term_reader.expansions.is_empty() => {
                let Ok(e) = ex.into_error() else { unreachable!("an error") };
                let reference = e.reference().cloned();
                let stack: Vec<(Syntax, Syntax)> = self.term_reader.expansions.iter().rev().cloned().collect();
                let indent = |m: MsgData| MsgData::Nest(2, Box::new(MsgData::Compose(vec![MsgData::Line, m])));
                let top = stack[0].1.clone();
                let mut parts = vec![MsgData::Captured(e), MsgData::Line, "with resulting expansion".into(), indent(MsgData::Syntax(top))];
                for (before, _) in stack {
                    parts.extend([MsgData::Line, "while expanding".into(), indent(MsgData::Syntax(before))]);
                }
                let mut msg = self.msg(MsgData::Compose(parts)).with_macro_stack();
                if let Some(reference) = reference {
                    msg.set_ref(&reference);
                }
                Err(Ex::error(msg))
            }
            r => r,
        }
    }

    /// `isTacticOrPostponedHole?`: the metavariable `e` is when a tactic block or a postponed term fills it later.
    fn tactic_or_postponed_hole(&self, e: Expr) -> Option<u32> {
        let E::MVar(m) = self.m.st_ref().get(e) else { return None };
        match self.synth.get(&m) {
            Some(super::SynthKind::Tactic { .. } | super::SynthKind::Postponed { .. }) => Some(m),
            _ => None,
        }
    }

    /// `mkTermInfo`: a hole for a term a tactic block or postponed elaboration fills later, unless a nested
    /// elaboration already made that hole.
    pub(crate) fn mk_term_info(&self, elaborator: Elaborator, stx: &Syntax, e: Expr, expected: Option<Expr>, lctx: Option<Ctx>, is_binder: bool) -> Made {
        if let Some(m) = self.tactic_or_postponed_hole(e)
            && !self.info.trees.iter().any(|t| t.has_hole_for(m))
        {
            return Made::Hole(m);
        }
        let e = self.remove_save_info_annotation(e);
        Made::Node(Info::Term { elaborator, stx: stx.clone(), lctx: lctx.unwrap_or(self.m.lctx()), expected, expr: e, is_binder, displayable: false })
    }

    /// `mkPartialTermInfo`.
    pub(crate) fn mk_partial_term_info(&self, elaborator: Elaborator, stx: &Syntax, expected: Option<Expr>, lctx: Option<Ctx>) -> Info {
        Info::PartialTerm { elaborator, stx: stx.clone(), lctx: lctx.unwrap_or(self.m.lctx()), expected }
    }

    /// Keep info for a surrounding expansion when its inner term postponed.
    pub(super) fn mk_save_info_annotation(&mut self, e: Expr) -> Expr {
        if matches!(self.m.st_ref().get(e), E::MVar(_)) {
            let key = self.m.n("save_info");
            self.mk_annotation(key, e)
        } else {
            e
        }
    }

    /// `removeSaveInfoAnnotation`.
    fn remove_save_info_annotation(&self, mut e: Expr) -> Expr {
        let k = self.m.st_ref().names.find_str(Name::ANON, "save_info");
        while let Some(k) = k
            && let Some(x) = self.annotation(k, e)
        {
            e = x;
        }
        e
    }

    /// `Term.withTermInfoContext'`: the trees `f` records under a node for the term it elaborates `stx` to.
    /// In a pattern, the info is recorded once the pattern is elaborated (Lean annotates the pattern's terms with
    /// their syntax, `mkPatternWithRef`, for `savePatternInfo`).
    pub(crate) fn with_term_info_context(&mut self, elaborator: Elaborator, stx: &Syntax, expected: Option<Expr>, f: impl FnOnce(&mut Self) -> R<Expr>) -> R<Expr> {
        if self.in_pattern {
            let e = f(self)?;
            let key = self.m.k().pattern_ref;
            if let E::MData(kv, _) = self.m.st_ref().get(e)
                && matches!(self.m.st_ref().kv_get(kv, key), Some(crate::expr::KVal::Syntax(_)))
            {
                return Ok(e);
            }
            let src = self.source();
            let stx = crate::expr::syntax_value::SyntaxValue::capture(stx, &self.m.st_ref().names, &src);
            let kv = self.m.st().kv(&[(key, crate::expr::KVal::Syntax(stx.into()))]);
            return Ok(self.m.st().mdata(kv, e));
        }
        self.with_info_context(
            f,
            |me, &e| me.mk_term_info(elaborator, stx, e, expected, None, false),
            |me| me.mk_partial_term_info(elaborator, stx, expected, None),
        )
    }

    /// `Term.addTermInfo'`: a leaf for the term `e` that `stx` stands for, outside patterns (Lean annotates a
    /// pattern's terms instead, recorded once the pattern is elaborated).
    pub(crate) fn add_term_info(&mut self, stx: &Syntax, e: Expr, expected: Option<Expr>, lctx: Option<Ctx>, elaborator: Elaborator, is_binder: bool) {
        if self.in_pattern || !self.info.enabled {
            return;
        }
        let made = self.mk_term_info(elaborator, stx, e, expected, lctx, is_binder);
        self.push_info_tree(match made {
            Made::Node(i) => Tree::Node(i, Vec::new()),
            Made::Hole(m) => Tree::Hole(m),
        });
    }

    /// `addPreDefInfo` and the other `addTermInfo' ref (← mkConstWithLevelParams decl) (isBinder := true)`: `stx`
    /// binds the constant `decl`, in a saved context (`withSaveInfoContext`) when `save`.
    pub(crate) fn add_decl_binder_info(&mut self, stx: &Syntax, decl: Name, save: bool) -> R<()> {
        let Some(c) = self.m.find(decl) else { return Ok(()) };
        let lparams = c.lparams.clone();
        let us: Vec<_> = lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let e = self.m.st().cnst(decl, &us);
        let add = |me: &mut Self| {
            me.add_term_info(stx, e, None, None, Elaborator::Anonymous, true);
            Ok(())
        };
        if save { self.with_save_info_context(add) } else { add(self) }
    }

    /// The reference of the pre-definition of the declaration node `d`: its view's `getDeclarationSelectionRef`, an
    /// example's keyword (its view's syntax is the `example` command).
    pub(crate) fn pre_def_ref(&self, d: &Syntax) -> Syntax {
        if self.in_example { d.arg(0) } else { self.declaration_selection_ref(d) }
    }

    /// `getDeclarationSelectionRef`: a declaration's name (`declId`, an instance's name when it has one), else its
    /// keyword.
    pub(crate) fn declaration_selection_ref(&self, d: &Syntax) -> Syntax {
        if d.kind() == self.k.instance {
            return if d.arg(3).nargs() > 0 { d.arg(3).arg(0) } else { d.arg(1) };
        }
        if d.arg(1).arg(0).is_ident() {
            d.arg(1).arg(0)
        } else if d.arg(1).is_ident() {
            d.arg(1)
        } else {
            d.arg(0)
        }
    }

    /// `Term.addLocalVarInfo`: `stx` binds the free variable `x`.
    pub(crate) fn add_local_var_info(&mut self, stx: &Syntax, x: Expr) {
        self.add_term_info(stx, x, None, None, Elaborator::Anonymous, true);
    }

    /// `Term.mkBodyInfo`'s node around the elaboration of a definition's body `stx`.
    pub(crate) fn with_body_info(&mut self, stx: &Syntax, f: impl FnOnce(&mut Self) -> R<Expr>) -> R<Expr> {
        self.with_save_parent_decl_info_context(self.decl_name, |me| {
            me.with_info_context(
                f,
                |_, &e| Made::Node(Info::Body { stx: stx.clone(), value: Some(e) }),
                |_| Info::Body { stx: stx.clone(), value: None },
            )
        })
    }

    /// The trees recorded so far made Lean's, before the declaration whose terms they refer to ends, those of the
    /// nodes being recorded too, all in one conversion.
    pub(crate) fn freeze_info_trees(&mut self) {
        crate::tactic_dump::terms(self);
        crate::tactic_dump::finish(self);
        self.record_trees();
        // The holes' trees are of the declaration too.
        let holes = std::mem::take(&mut self.info.assignment);
        // Trees no code reads once the declaration ends are dropped with it.
        if self.info_readers == 0 {
            self.info.trees.clear();
            for f in &mut self.info.frames {
                f.clear();
            }
            return;
        }
        let frames: Vec<&Vec<Tree>> = self.info.frames.iter().chain(std::iter::once(&self.info.trees)).collect();
        if frames.iter().all(|ts| ts.iter().all(|t| matches!(t, Tree::Frozen(_)))) {
            return;
        }
        // Term elaboration runs in `runTermElabM`, whose `withSaveInfoContext` gives its trees the declaration's
        // context: each tree not already in a command context gets this conversion's, whose metavariable context
        // interprets its terms (a parent-declaration context, the bodies' among them, sets no metavariable context).
        let mut sizes = Vec::new();
        let mut trees = Vec::new();
        let mut all = std::mem::take(&mut self.info.frames);
        all.push(std::mem::take(&mut self.info.trees));
        for ts in all {
            sizes.push(ts.len());
            trees.extend(ts.into_iter().map(|t| match t {
                t @ (Tree::Frozen(_) | Tree::Context(Context::Command | Context::SavedCommand(_), _)) => t.substitute(&holes),
                t => Tree::Context(Context::Command, Box::new(t.substitute(&holes))),
            }));
        }
        let mut frozen = match self.lean_meta_info_trees_lazy(&trees, &holes) {
            Some(Ok(ts)) => ts.into_iter().map(Tree::Frozen).collect::<Vec<_>>().into_iter(),
            Some(Err(m)) => panic!("{m}"),
            None => Vec::new().into_iter(),
        };
        let mut frames: Vec<Vec<Tree>> = sizes.into_iter().map(|n| frozen.by_ref().take(n).collect()).collect();
        self.info.trees = frames.pop().expect("the current frame");
        self.info.frames = frames;
    }

    /// Lean code's trees, recorded while it ran on the native elaborator's behalf.
    pub(crate) fn push_lean_info_trees(&mut self, ts: impl IntoIterator<Item = LeanTree>) {
        for t in ts {
            self.push_info_tree(Tree::Lean(t));
        }
    }
}
