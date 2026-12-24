//! leap-elab's boundary to interpreted Lean code, of which the ported meta layer names a few things.  Shomei runs no
//! Lean code (D6): what would cross the boundary does not exist, and messages keep their native form.
use std::sync::Arc;

/// A message with what is needed to format it later: the reader of the context it was made in.
#[derive(Clone)]
pub(crate) struct StructuredMessage(Arc<(Arc<crate::meta::projection::DiagnosticReader>, crate::meta::Msg)>);

impl StructuredMessage {
    pub(crate) fn native(reader: crate::meta::projection::DiagnosticReader, message: crate::meta::Msg) -> Self {
        StructuredMessage(Arc::new((Arc::new(reader), message)))
    }
    pub(crate) fn reader(&self) -> &Arc<crate::meta::projection::DiagnosticReader> {
        &self.0.0
    }
    pub(crate) fn message(&self) -> &crate::meta::Msg {
        &self.0.1
    }
}

/// An internal exception of Lean code (`Exception.internal`).  None is ever made.
#[derive(Clone)]
pub struct InternalException {
    never: std::convert::Infallible,
    pub(crate) name: String,
}

impl std::fmt::Debug for InternalException {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.name)
    }
}

/// Note a record for the states of Lean code.  There are none.
pub fn note_record(_names: &crate::name::Names, _r: &crate::record::Record) {}

/// Log a record of a module for the states of Lean code.  There are none.
pub fn log_record(_module: impl FnOnce() -> String, _r: &crate::record::Record, _layer: crate::record::RecordLayer) {}

// What follows keeps the shape of the ported elaborator where it reaches for interpreted Lean code: handles of
// Lean objects that are never made, and operations on the runtime's state that have nothing to do.

use super::Elab;
use crate::core::Core;
use crate::expr::Expr;
use crate::name::Name;

/// A Lean object the elaborator would hold.  None exists.
#[derive(Clone)]
pub struct Never(std::convert::Infallible);

impl Never {
    pub(crate) fn absurd<T>(&self) -> T {
        match self.0 {}
    }
}

/// An attribute the dependencies register.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AttrKind {
    /// Lean's `mkSimpAttr` for the corresponding simp set.
    Simp,
    Other,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum AttrTime {
    AfterTypeChecking,
    AfterCompilation,
    BeforeElaboration,
}

/// A scope change of the extensions' states.
#[derive(Clone, Copy)]
pub enum ScopeOp {
    Push,
    Pop,
    Activate(Name),
    DelimitsLocal(usize),
}

/// A monad operation of a Lean-defined `do` monad, on the terms it takes.
pub(in crate::elab) enum DoOp {
    MonadApp(Expr),
    Pure(Expr, Expr),
    Bind(Expr, Expr, Expr, Expr),
}

/// Extension states and record logs at a backtracking point.  The runtime has none.
pub(in crate::elab) struct EnvironmentCheckpoint;

pub(in crate::elab) fn environment_checkpoint<C: Core>() -> EnvironmentCheckpoint {
    EnvironmentCheckpoint
}

pub(in crate::elab) fn restore_environment<C: Core>(_saved: &EnvironmentCheckpoint, _native_changed: bool) {}

pub(in crate::elab) fn retain_declared_realizations<C: Core>(_enabled: &super::PersistentMap<Name, usize>) {}

/// Whether a file build runs (Lean code then takes up the compiler's attributes).
pub fn in_file_build() -> bool {
    false
}

/// Whether the engine elaborates a command for Lean code.
pub fn in_forwarded_command<C: Core>() -> bool {
    false
}

pub fn forget_terms<C: Core>() {}

pub(super) fn reset_forwarded_indices<C: Core>(_elab: &mut Elab<C>) {}

pub(crate) fn settle_record_layers<C: Core>() -> bool {
    false
}

/// The revision of the latest change to the record logs.
pub(crate) fn record_revision() -> usize {
    0
}

/// A Lean simp procedure's slot.  Only the default (native) one exists.
#[derive(Clone, Default)]
pub enum LeanMethod {
    #[default]
    Default,
    NoOp,
    DoneSame,
    Custom(Arc<LeanFn>),
}

/// A discharger written in Lean.
#[derive(Clone)]
pub struct LeanDisch(Never);

/// The context a native simp run's Lean callbacks run in.
#[derive(Clone)]
pub struct LeanEnv(Never);

/// A native run's theorems as Lean values.
#[derive(Clone)]
pub struct LeanThms(Never);

/// Lean's options of a simp run.
#[derive(Clone)]
pub struct LeanSimpOptions(Never);

/// A simproc of a `Simprocs` table, with the keys it is indexed by; a native one runs natively.
#[derive(Clone)]
pub struct LeanSimproc {
    pub name: Name,
    pub post: bool,
    pub dsimp: bool,
    pub native: bool,
    pub keys: Vec<crate::meta::discr::Key>,
}

pub(in crate::elab) type SnapshotTaskObj = Never;
pub(in crate::elab) type MatchedMarkersRef = Never;

/// A Lean message.
pub(in crate::elab) struct LeanMessage(Never);

#[derive(Clone)]
pub(in crate::elab) struct LeanMessageLog(Never);

impl LeanMessageLog {
    pub(in crate::elab) fn same(&self, _other: &Self) -> bool {
        self.0.absurd()
    }
}

#[derive(Clone)]
pub(in crate::elab) struct LeanSnapshotTasks(Never);

impl LeanSnapshotTasks {
    pub(in crate::elab) fn len(&self) -> usize {
        self.0.absurd()
    }
    pub(in crate::elab) fn is_empty(&self) -> bool {
        self.0.absurd()
    }
    pub(in crate::elab) fn get_owned(&self, _i: usize) -> SnapshotTaskObj {
        self.0.absurd()
    }
}

pub(in crate::elab) fn has_errors<C: Core>(el: &mut Elab<C>) -> crate::meta::R<bool> {
    Ok(el.messages.has_errors())
}

/// The reader of a term elaboration: the macro expansions it is inside of.
#[derive(Clone, Default)]
pub(in crate::elab) struct TermReader {
    pub(in crate::elab) fixed: crate::elab::do_elab::FixedScope,
    pub(in crate::elab) expansions: im::Vector<(crate::syntax::Syntax, crate::syntax::Syntax)>,
}

impl std::fmt::Debug for TermReader {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("TermReader").field("expansions", &self.expansions.len()).finish_non_exhaustive()
    }
}

/// A runtime for proofs on other threads.
pub(in crate::elab) struct ProofRuntime(Never);

/// The diagnostics whose formatting was put off.
#[derive(Default)]
pub(in crate::elab) struct Captures;

/// A command scope's settings, in the order they were set.
#[derive(Clone, Debug, Default)]
pub struct ScopeOptions {
    entries: Arc<Vec<(String, String)>>,
}

impl ScopeOptions {
    pub(in crate::elab) fn iter(&self) -> std::slice::Iter<'_, (String, String)> {
        self.entries.iter()
    }
    pub(in crate::elab) fn push(&mut self, setting: (String, String)) {
        Arc::make_mut(&mut self.entries).push(setting);
    }
    pub(in crate::elab) fn pop(&mut self) {
        Arc::make_mut(&mut self.entries).pop();
    }
}

/// The options a piece of Lean code inherited.  No Lean code runs: there are none.
#[derive(Clone, Debug, Default)]
pub(in crate::elab) struct SavedOptions;

impl SavedOptions {
    pub(in crate::elab) fn capture() -> Self {
        SavedOptions
    }
    pub(in crate::elab) fn with<T>(&self, f: impl FnOnce() -> T) -> T {
        f()
    }
}

/// The source text of the file being elaborated, for what reads spans of it.
pub(super) fn with_file_source<C: Core, T>(f: impl FnOnce(&str) -> T) -> T {
    FILE_SOURCE.with(|source| f(&source.borrow()))
}

thread_local! {
    static FILE_SOURCE: std::cell::RefCell<std::sync::Arc<str>> = std::cell::RefCell::new("".into());
}

/// Set the source text of the file this thread elaborates.
pub fn set_file_source(text: std::sync::Arc<str>) {
    FILE_SOURCE.with(|source| *source.borrow_mut() = text);
}

/// A registration of Lean code for a postponed error.
#[derive(Clone)]
pub(in crate::elab) struct LeanRegistration(Never);

/// The congruence theorems of a simp run as Lean code changed them.
#[derive(Clone)]
pub(crate) struct CongrView(Never);

impl CongrView {
    pub(crate) fn get(&self, _c: &Name) -> Option<&Arc<[crate::info::CongrThm]>> {
        self.0.absurd()
    }
}

pub mod traces {
    use super::*;
    use crate::expr::BI;
    use crate::syntax::Syntax;

    /// The traces a command captured.  Shomei captures none.
    #[derive(Default)]
    pub(in crate::elab) struct Traces;

    pub(in crate::elab) enum Field {
        Term(Syntax),
        Proj(Syntax, Name, Name),
        Source(Expr),
        Nested(Syntax, Vec<Expr>),
    }

    pub(in crate::elab) enum Node {
        Instance(Name, bool),
        Finalize,
        Field(Name, Expr),
        Defaults(Vec<(Name, bool)>),
    }

    pub(in crate::elab) trait TraceValue {
        fn expr(&self) -> Option<Expr>;
    }
    impl TraceValue for Expr {
        fn expr(&self) -> Option<Expr> {
            Some(*self)
        }
    }
    impl TraceValue for () {
        fn expr(&self) -> Option<Expr> {
            None
        }
    }

    pub(in crate::elab) struct TraceNode;

    impl TraceNode {
        pub(in crate::elab) fn emit<C: Core>(self, _el: &mut Elab<C>, _parts: &[Part<'_>], _value: Option<Expr>) -> crate::meta::R<()> {
            Ok(())
        }
    }

    pub(in crate::elab) enum Part<'a> {
        Text(&'a str),
        Name(Name),
        ConstName(Name),
        Names(&'a [Name]),
        Indent(Expr),
        Syntax(&'a Syntax),
        Binder(BI),
        Defaults(Vec<(Name, bool, Expr)>),
        Expr(Expr),
        Nest(Expr),
        InlineTrailing(Expr),
        View(&'a Syntax, Vec<Expr>),
        Expanded(Vec<(Name, Field)>),
        Values(&'a rustc_hash::FxHashMap<Name, Expr>),
        Default(Expr, &'a [Name]),
        Exception(&'a crate::meta::Ex),
        Syntaxes(&'a [Syntax]),
        Goal(u32),
        Exprs(&'a [Expr]),
    }

    impl<C: Core> Elab<C> {
        /// Whether traces of `class` are asked for.  None is made.
        pub(in crate::elab) fn trace_enabled(&mut self, _class: &str) -> crate::meta::R<bool> {
            Ok(false)
        }
        pub(in crate::elab) fn retain_meta_traces(&mut self) -> crate::meta::R<()> {
            self.m.take_meta_traces();
            Ok(())
        }
        pub(in crate::elab) fn structure_trace(&mut self, _parts: &[Part<'_>]) -> crate::meta::R<()> {
            Ok(())
        }
        pub(in crate::elab) fn capture_trace(&mut self, _class: &str, _parts: &[Part<'_>]) -> crate::meta::R<()> {
            Ok(())
        }
        pub(in crate::elab) fn inst_trace(&mut self, _parts: &[Part<'_>]) -> crate::meta::R<()> {
            Ok(())
        }
        pub(in crate::elab) fn with_trace_node<T>(
            &mut self,
            _class: &'static str,
            _enabled: bool,
            body: impl FnOnce(&mut Self) -> crate::meta::R<T>,
            _message: impl FnOnce(&mut Self, TraceNode, &crate::meta::R<T>) -> crate::meta::R<()>,
        ) -> crate::meta::R<T> {
            body(self)
        }
        pub(in crate::elab) fn with_inst_node<T: TraceValue>(&mut self, _node: Node, body: impl FnOnce(&mut Self) -> crate::meta::R<T>) -> crate::meta::R<T> {
            body(self)
        }
        pub(in crate::elab) fn add_traces_as_messages(&mut self, _reference: &Syntax) -> crate::meta::R<()> {
            Ok(())
        }
        pub(in crate::elab) fn flush_traces(&mut self, _reference: &Syntax, _traces: Traces) -> crate::meta::R<()> {
            Ok(())
        }
    }
}

/// Log the kernel's refusal `rep` of a declaration at `reference`.  The elaborator has no kernel: nothing refuses.
pub(in crate::elab) fn log_kernel_refusal<C: Core>(e: &mut Elab<C>, reference: &crate::syntax::Syntax, rep: &crate::kernel::report::Report) -> crate::meta::R<()> {
    e.emit_message(reference, crate::elab::log::Severity::Error, rep.text.clone().into(), None)
}

/// The equation information of an imported `partial_fixpoint` clique.  It is in an extension's state Shomei does
/// not import.
pub fn partial_fixpoint_eqn_info<C: Core>(_e: &mut Elab<C>, _c: Name) -> Option<crate::elab::predef::partial_fixpoint::EqnInfo> {
    None
}

pub mod catalog;
mod native;
mod stubs;
pub(in crate::elab) use native::TacticMacros;
pub use native::{KeptMark, SyntaxView, begin_file_macros, set_syntax_view};

thread_local! {
    static UNSUPPORTED: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// The error of meeting something Shomei does not support (yet, or by design: the code of a library).  What was
/// met is noted, so that the declaration's failure is told apart from an error in it.
pub(crate) fn unsupported(what: impl Into<String>) -> crate::meta::Ex {
    let what = what.into();
    let text = format!("unsupported: {what}");
    UNSUPPORTED.with(|u| u.borrow_mut().push(what));
    crate::meta::Ex::error(text)
}

/// An option that the engine has no setting for was set.  Unless it is one that changes nothing of what a term
/// elaborates to (how messages are shown, what linters and tactics do, what is traced), what is elaborated under
/// it is reported as unsupported: Lean may make something else of it.
pub fn unknown_option(name: &str) {
    const FAMILIES: [&str; 16] = [
        "linter.", "pp.", "trace.", "profiler", "warn", "diagnostics", "debug.", "compiler.", "format.", "lang.", "tactic.", "aesop.", "grind.", "simp", "eval.",
        "server.",
    ];
    const NAMES: [&str; 6] = ["quotPrecheck", "quotPrecheck.allowSectionVars", "allowUnsafeReducibility", "backward.dsimp.useDefEqAttr", "stderrAsMessages", "printMessageEndPos"];
    if FAMILIES.iter().any(|family| name.starts_with(family)) || NAMES.contains(&name) {
        return;
    }
    let _ = unsupported(format!("the option `{name}`"));
}

/// What was met and is not supported since the last call.
pub fn take_unsupported() -> Vec<String> {
    UNSUPPORTED.with(|u| std::mem::take(&mut *u.borrow_mut()))
}

/// Put back what was taken by [`take_unsupported`].
pub(crate) fn note_unsupported(what: Vec<String>) {
    UNSUPPORTED.with(|u| drop(u.borrow_mut().splice(0..0, what)));
}

/// What a declaration that the kernel has not checked yet is to Lean code.
#[derive(Clone)]
pub struct PreliminaryConstant;

/// `auxLemmasExt`'s state at the start of a forked proof body.
pub(crate) struct AuxLemmaMark;

/// A Lean function a native simp run calls.
pub struct LeanFn(Never);
