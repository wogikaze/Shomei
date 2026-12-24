//! The metaprogramming core: local contexts, metavariables, and the
//! operations of Lean's `MetaM` (`whnf`, `inferType`, `isDefEq`, instance
//! synthesis) on the store's terms.
#![forbid(unsafe_code)]
#[cfg(feature = "meta-profile")]
pub(crate) mod profile;
pub mod arena;
pub mod aux;
mod ex;
pub use ex::{catch, none_on_error, raise_pending, swap_pending, take_deferred, take_pending, take_swallowed, has_pending, Pending, Caught, Ex, Runtime, RuntimeLimit, RuntimeParts, R};
pub mod binding;
pub(crate) mod branch;
pub mod realize;
pub mod defeq;
pub(crate) mod diagnostics;
mod diagnostic_state;
pub mod discr;
pub mod fvbound;
mod inductive;
pub mod infer;
pub mod inst;
pub mod kabstract;
mod let_to_have;
pub mod levels;
pub mod mpool;
pub(crate) mod projection;
pub mod trace;
pub mod synth;
pub mod synth_order;
pub(crate) mod unification_hint;
mod eval;
pub mod whnf;
pub mod xcache;
pub(crate) mod memo;
pub mod xcands;
pub mod lasting;
pub mod localinst;
pub mod msg_data;
mod ctx;
pub(crate) mod termcache;
mod visible;
pub mod layers;
pub(crate) use visible::alpha_eq;
#[cfg(test)]
mod assignment_tests;
#[cfg(test)]
mod unit_tests;

use crate::env::{Env, Store};
use crate::expr::{Expr, BI, E};
use crate::info::Info;
use crate::level::{LNode, Level};
use crate::name::Name;
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash, PartialOrd, Ord, bytemuck::Zeroable)]
#[repr(u8)]
pub enum Transparency {
    /// Lean's `.none`: nothing unfolds.
    None = 0,
    Reducible,
    Instances,
    Implicit,
    Default,
    All,
}

impl Transparency {
    /// The `TransparencyMode` constructor index Lean stores in `Meta.Config`.
    pub fn lean_code(self) -> u8 {
        match self {
            Transparency::All => 0,
            Transparency::Default => 1,
            Transparency::Reducible => 2,
            Transparency::Instances => 3,
            Transparency::None => 4,
            Transparency::Implicit => 5,
        }
    }
    /// Lean's `toString` of the `TransparencyMode`.
    pub fn lean_name(self) -> &'static str {
        match self {
            Transparency::None => "none",
            Transparency::Reducible => "reducible",
            Transparency::Instances => "instances",
            Transparency::Implicit => "implicit",
            Transparency::Default => "default",
            Transparency::All => "all",
        }
    }
}

/// An error message: its text, and for a message made of terms, its structure in the local context it was made in,
/// from which Lean code receives the error as Lean raises it, for Lean's pretty printer to render. An exception Lean
/// code threw keeps its `MessageData` and its reference as thrown; its text is formatted when native code reads it
/// (`Elab::error_text`).
#[derive(Clone)]
pub struct ErrMsg(Box<ErrBody>);

#[derive(Clone)]
struct ErrBody {
    /// The reference the error was raised at: none until the native scope it leaves gives it one (`set_ref`); a Lean
    /// exception's as thrown, which a reference without a position (`.missing`) leaves to the enclosing one when it is
    /// logged, as Lean's `logAt` does.
    reference: Option<crate::syntax::Syntax>,
    /// A Lean exception's text is formatted from its structure when first read.
    text: std::cell::OnceCell<String>,
    structure: Option<crate::elab::lean_meta::StructuredMessage>,
    /// A Lean throw that reads no local or metavariable context, made into the structure only when the message is
    /// observed (logged, or raised into Lean code), so errors the elaborator catches and discards cost no Lean call.
    deferred: Option<Msg>,
    /// Whether `CoreM`'s `logMessage` logs the message while elaboration errors are suppressed (after a parse error).
    kept_on_partial_syntax: bool,
    /// Whether the message has the macro stack it was thrown under (`addMacroStack`, under `pp.macroStack`).
    macro_stack: bool,
}

#[derive(Clone)]
pub(crate) struct DiagnosticHint {
    pub reference: crate::syntax::Syntax,
    pub text: msg_data::MsgData,
    pub suggestions: Vec<HintSuggestion>,
}

#[derive(Clone)]
pub enum SuggestionReplacement {
    Text(String),
    Syntax(crate::name::Name, crate::syntax::Syntax),
}

/// A code action and its inline preview. Positions are UTF-8 offsets into the source file.
#[derive(Clone)]
pub struct HintSuggestion {
    pub(crate) replacement: SuggestionReplacement,
    pub(crate) span: Option<std::ops::Range<u32>>,
    pub(crate) title: Option<String>,
    pub(crate) preview: Option<crate::syntax::Syntax>,
    pub(crate) constant_label: Option<Name>,
    pub(crate) without_diff: bool,
    /// `preInfo?`: text shown before the suggestion.
    pub(crate) pre_info: Option<String>,
}

impl HintSuggestion {
    pub fn text(text: impl Into<String>, span: std::ops::Range<u32>) -> Self {
        Self { replacement: SuggestionReplacement::Text(text.into()), span: Some(span), title: None, preview: None, constant_label: None, without_diff: false, pre_info: None }
    }

    /// Use Lean's category printer for the replacement and the hint's reference for the edit.
    pub fn syntax(category: crate::name::Name, replacement: crate::syntax::Syntax) -> Self {
        Self { replacement: SuggestionReplacement::Syntax(category, replacement), span: None, title: None, preview: None, constant_label: None, without_diff: false, pre_info: None }
    }

    /// Replace a term with a qualified constant, displaying a link to its declaration.
    pub fn constant(category: Name, name: Name) -> Self {
        Self {
            constant_label: Some(name),
            without_diff: true,
            ..Self::syntax(category, crate::syntax::Syntax::ident(name))
        }
    }

    pub fn with_title(mut self, title: impl Into<String>) -> Self {
        self.title = Some(title.into());
        self
    }

    /// Lean's `Hint.Suggestion` replacing the hint's reference with `text`.
    pub fn at_reference(text: impl Into<String>) -> Self {
        Self { replacement: SuggestionReplacement::Text(text.into()), span: None, title: None, preview: None, constant_label: None, without_diff: false, pre_info: None }
    }

    pub fn with_pre_info(mut self, pre_info: impl Into<String>) -> Self {
        self.pre_info = Some(pre_info.into());
        self
    }

    pub fn with_preview(mut self, preview: crate::syntax::Syntax) -> Self {
        self.preview = Some(preview);
        self
    }

    pub fn without_diff(mut self) -> Self {
        self.without_diff = true;
        self
    }
}

/// Additional Lean message data supplied by the application that requested an instance.
#[derive(Clone)]
pub enum InstanceNote {
    Text(&'static str),
    Lean(crate::lean_rt::obj::Obj),
    /// `elabNumLit`'s: the numeral and the type it is expected at.
    Numeral(String, Expr),
}

impl std::fmt::Debug for InstanceNote {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Text(s) => f.debug_tuple("Text").field(s).finish(),
            Self::Lean(_) => f.write_str("MessageData"),
            Self::Numeral(v, e) => f.debug_tuple("Numeral").field(v).field(e).finish(),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum InstanceFailure { Missing, Assignment, Values, Types, Stuck }

impl InstanceFailure {
    pub(crate) fn function(self) -> &'static str {
        match self {
            Self::Missing => "Leap.throwMissingInstance",
            Self::Assignment => "Leap.throwUnassignedInstance",
            Self::Values => "Leap.throwDifferentInstances",
            Self::Types => "Leap.throwDifferentInstanceTypes",
            Self::Stuck => "Leap.throwStuckInstance",
        }
    }
}

/// A message's structure, for Lean code to raise the error as Lean does.
#[derive(Clone)]
pub enum Msg {
    Text,
    Instance { kind: InstanceFailure, args: Vec<Expr>, note: Option<InstanceNote> },
    PatternCount { expected: usize, patterns: Vec<crate::syntax::Syntax> },
    ResolveLVal { args: [Expr; 5], field_ref: crate::syntax::Syntax, full_ref: crate::syntax::Syntax },
    /// `findDeprecatedBinderName?`'s warning (`rename`), or `ElabAppArgs`'s error for a removed parameter, about the
    /// named argument `reference` of parameter `old` of `decl`.
    DeprecatedArg { reference: crate::syntax::Syntax, decl: Name, old: Name, rename: bool },
    /// `throwInvalidNamedArg` for the named argument `reference` named `name` of the function `function` (anonymous
    /// when not a constant), whose parameters found so far are `valid`.
    InvalidNamedArg { reference: crate::syntax::Syntax, name: Name, function: Name, valid: Vec<Name> },
    /// `CollectPatternVars`'s `throwInvalidNamedArgs`: the named arguments `refs`, named `names`, of the pattern
    /// function `fun_id` with parameters `params`, `used` of them given.
    PatternNamedArgs { fun_id: crate::syntax::Syntax, refs: Vec<crate::syntax::Syntax>, names: Vec<Name>, params: Vec<Name>, used: Vec<Name> },
    /// The exception Lean's function `lean` throws on the terms `args` (its explicit arguments, in order;
    /// metavariables instantiated).
    Throw { lean: LeanThrow, args: Vec<crate::expr::Expr> },
    /// `throwError data`, with the terms `data` mentions and the metavariables `context` (whose declarations Lean's
    /// metavariable context must have, as `withContext` of a metavariable gives a message about it).
    Data { data: std::sync::Arc<msg_data::MsgData>, context: Vec<u32> },
}

impl Msg {
    pub(crate) fn roots(&self, st: &mut Store) -> std::borrow::Cow<'_, [Expr]> {
        use std::borrow::Cow;
        match self {
            Msg::Text | Msg::PatternCount { .. } | Msg::DeprecatedArg { .. } | Msg::InvalidNamedArg { .. } | Msg::PatternNamedArgs { .. } => Cow::Borrowed(&[]),
            Msg::Instance { args, note: Some(InstanceNote::Numeral(_, ty)), .. } => {
                let mut roots = Vec::with_capacity(args.len() + 1);
                roots.extend_from_slice(args);
                roots.push(*ty);
                Cow::Owned(roots)
            }
            Msg::Throw { args, .. } | Msg::Instance { args, .. } => Cow::Borrowed(args),
            Msg::ResolveLVal { args, .. } => Cow::Borrowed(args),
            Msg::Data { data, context } => {
                let mut roots = Vec::new();
                data.roots(st, &mut roots);
                roots.extend(context.iter().map(|&g| st.mvar(g)));
                Cow::Owned(roots)
            }
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum ApplySubject {
    Term,
    Expression,
    Constant,
}

/// The Lean core `MetaM` functions that raise native errors as Lean raises them.
#[derive(Clone, Copy, Debug)]
pub enum LeanThrow {
    /// `throwAppTypeMismatch f a`.
    AppTypeMismatch,
    /// `throwTypeMismatchError header? expectedType eType e`: the header as a one-component name, anonymous for none.
    TypeMismatch(Name),
    /// `decide`'s error on the goal given, whose proposition did not reduce to `true`.
    DecideFailed,
    ApplyUnification { subject: ApplySubject, conclusion: bool },
    ApplyArity(usize),
    ApplyNMismatch(usize),
    ApplyAssigned,
    ReflAssigned,
    ReflExpectedEquality,
    ReflEqualityMismatch,
    RflExpectedRelation,
    RflMismatch,
    RflNoLemma,
    RflUnsolved { heq: bool },
    ApplyAssignInstance,
    FailedToSynthesize,
    SimpaMismatch,
    SimpaOccurs,
    SimpaClose,
    CalcEndpoint { right: bool },
    CalcTransInstance,
    TacticOccurs,
    RewriteAssigned,
    RewriteAssignInstance,
    RewriteInvalid,
    RewriteMVar,
    RewriteNoOccurrence,
    RewriteDependent,
    RewriteNoLocation,
    RwaTypeMismatch,
    RewriteEquations(Name, bool),
    IntroAnnotation,
    SubstInvalidEq,
    /// `resolveLValAux e eType lval`'s exception (`Leap.throwResolveLVal`).
    ResolveLVal,
    DottedAtomic(Name),
    DottedNoExpectedType(Name),
    DottedInvalidType(Name),
    DottedUnknown { ident: Name, full: Name },
    DottedUniverse,
    DottedPrivate(Name),
    DottedLocalUniverses,
    AssumptionFailed,
    UnassignedLevels(LevelErrorSite),
    InductiveParamMismatch,
    UnknownConstant(Name),
    /// `addLValArg`'s `throwUnusableParameter`: the parameter's user name, whether named arguments were allowed,
    /// whether the function was coerced (the arguments: the function, the function before coercion, the parameter's
    /// type).
    LValUnusableParameter { user_name: Name, allow_named: bool, coerced: bool },
    /// `addLValArg`'s failure to find a parameter of type `base ...` (the arguments: the function, the function
    /// before coercion, the value).
    LValNoParameter { base: Name, coerced: bool },
    UnknownIdentifier { ident: Name, hint: Name, auto_bound: bool },
    DeclarationValueLevel(Name),
    InductiveTypeLevel(Name),
    InductiveFieldLevel(Name),
    InductiveCtorLevel(Name),
}

/// Origin of an expression registered by Term.registerLevelMVarErrorExprInfo.
#[derive(Clone, Copy, Debug)]
pub enum LevelErrorSite {
    Binder(Name),
    Let,
    Have,
    Field(Name),
    FieldDefault(Name),
}

impl LevelErrorSite {
    pub fn label(self, names: &crate::name::Names) -> String {
        match self {
            Self::Binder(n) if names.has_macro_scopes(n) => "Failed to infer universe levels in binder type".into(),
            Self::Binder(n) => format!("Failed to infer universe levels in type of binder `{}`", names.display(n)),
            Self::Let => "failed to infer universe levels in `let` declaration type".into(),
            Self::Have => "failed to infer universe levels in `have` declaration type".into(),
            Self::Field(n) => format!("Failed to infer universe levels in type of field `{}`", names.display(n)),
            Self::FieldDefault(n) => format!("Failed to infer universe levels in default value for field `{}`", names.display(n)),
        }
    }
}

impl LeanThrow {
    pub fn name_args(self) -> smallvec::SmallVec<[Name; 2]> {
        match self {
            Self::TypeMismatch(n) => smallvec::smallvec![n],
            Self::DottedAtomic(n) | Self::DottedNoExpectedType(n) | Self::DottedInvalidType(n) | Self::DottedPrivate(n) => smallvec::smallvec![n],
            Self::DottedUnknown { ident, full } => smallvec::smallvec![ident, full],
            Self::UnknownIdentifier { ident, hint, .. } => smallvec::smallvec![ident, hint],
            Self::DeclarationValueLevel(n) | Self::InductiveTypeLevel(n) | Self::InductiveFieldLevel(n) | Self::InductiveCtorLevel(n) | Self::UnknownConstant(n) => smallvec::smallvec![n],
            Self::UnassignedLevels(LevelErrorSite::Binder(n) | LevelErrorSite::Field(n) | LevelErrorSite::FieldDefault(n)) => smallvec::smallvec![n],
            Self::LValUnusableParameter { user_name, .. } => smallvec::smallvec![user_name],
            Self::LValNoParameter { base, .. } => smallvec::smallvec![base],
            _ => smallvec::SmallVec::new(),
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            LeanThrow::ApplyUnification { .. } => "Leap.throwApplyUnification",
            LeanThrow::ApplyArity(_) => "Leap.throwApplyArity",
            LeanThrow::ApplyNMismatch(_) => "Leap.throwApplyNMismatch",
            LeanThrow::ReflAssigned => "Leap.throwReflAssigned",
            LeanThrow::ReflExpectedEquality => "Leap.throwReflExpectedEquality",
            LeanThrow::ReflEqualityMismatch => "Leap.throwReflEqualityMismatch",
            LeanThrow::RflExpectedRelation => "Leap.throwRflExpectedRelation",
            LeanThrow::RflMismatch => "Leap.throwRflMismatch",
            LeanThrow::RflNoLemma => "Leap.throwRflNoLemma",
            LeanThrow::RflUnsolved { .. } => "Leap.throwRflUnsolved",
            LeanThrow::ApplyAssigned => "Leap.throwApplyAssigned",
            LeanThrow::ApplyAssignInstance => "Leap.throwApplyAssignInstance",
            LeanThrow::FailedToSynthesize => "Lean.Meta.throwFailedToSynthesize",
            LeanThrow::UnassignedLevels(site) => match site {
                LevelErrorSite::Binder(_) => "Leap.throwBinderLevel",
                LevelErrorSite::Let => "Leap.throwLetLevel",
                LevelErrorSite::Have => "Leap.throwHaveLevel",
                LevelErrorSite::Field(_) => "Leap.throwFieldLevel",
                LevelErrorSite::FieldDefault(_) => "Leap.throwFieldDefaultLevel",
            },
            LeanThrow::UnknownConstant(_) => "Leap.throwUnknownConstInTerm",
            LeanThrow::LValUnusableParameter { .. } => "Leap.throwLValUnusableParameter",
            LeanThrow::LValNoParameter { .. } => "Leap.throwLValNoParameter",
            LeanThrow::UnknownIdentifier { auto_bound: true, .. } => "Leap.throwAppUnknownAutoImplicit",
            LeanThrow::UnknownIdentifier { auto_bound: false, .. } => "Leap.throwAppUnknownIdentifier",
            LeanThrow::AppTypeMismatch => "Lean.Meta.throwAppTypeMismatch",
            LeanThrow::TypeMismatch(_) => "Leap.throwTypeMismatch",
            LeanThrow::DecideFailed => "Leap.throwDecideFailed",
            LeanThrow::InductiveParamMismatch => "Leap.throwInductiveParamMismatch",
            LeanThrow::DeclarationValueLevel(_) => "Leap.throwDeclarationValueLevel",
            LeanThrow::InductiveTypeLevel(_) => "Leap.throwInductiveTypeLevel",
            LeanThrow::InductiveFieldLevel(_) => "Leap.throwInductiveFieldLevel",
            LeanThrow::InductiveCtorLevel(_) => "Leap.throwInductiveCtorLevel",
            LeanThrow::SimpaMismatch => "Leap.throwSimpaMismatch",
            LeanThrow::SimpaOccurs => "Leap.throwSimpaOccurs",
            LeanThrow::SimpaClose => "Leap.throwSimpaClose",
            LeanThrow::ResolveLVal => "Leap.throwResolveLVal",
            LeanThrow::DottedAtomic(_) => "Leap.throwDottedAtomic",
            LeanThrow::DottedNoExpectedType(_) => "Leap.throwDottedNoExpectedType",
            LeanThrow::DottedInvalidType(_) => "Leap.throwDottedInvalidType",
            LeanThrow::DottedUnknown { .. } => "Leap.throwDottedUnknown",
            LeanThrow::DottedUniverse => "Leap.throwDottedUniverse",
            LeanThrow::DottedPrivate(_) => "Leap.throwDottedPrivate",
            LeanThrow::DottedLocalUniverses => "Leap.throwDottedLocalUniverses",
            LeanThrow::CalcEndpoint { .. } => "Leap.throwCalcEndpoint",
            LeanThrow::CalcTransInstance => "Leap.throwCalcTransInstance",
            LeanThrow::TacticOccurs => "Leap.throwTacticOccurs",
            LeanThrow::RewriteAssigned => "Leap.throwRewriteAssigned",
            LeanThrow::RewriteAssignInstance => "Leap.throwRewriteAssignInstance",
            LeanThrow::RewriteInvalid => "Leap.throwRewriteInvalid",
            LeanThrow::RewriteMVar => "Leap.throwRewriteMVar",
            LeanThrow::RewriteNoOccurrence => "Leap.throwRewriteNoOccurrence",
            LeanThrow::RewriteDependent => "Leap.throwRewriteDependent",
            LeanThrow::RewriteNoLocation => "Leap.throwRewriteNoLocation",
            LeanThrow::RwaTypeMismatch => "Leap.throwRwaTypeMismatch",
            LeanThrow::RewriteEquations(..) => "Leap.throwRewriteEquations",
            LeanThrow::IntroAnnotation => "Leap.throwIntroAnnotation",
            LeanThrow::AssumptionFailed => "Leap.throwAssumptionFailed",
            LeanThrow::SubstInvalidEq => "Leap.throwSubstInvalidEq",
        }
    }
}

impl LeanThrow {
    /// Whether Lean's function reads nothing of the local and metavariable contexts (only its arguments, the
    /// environment, options, namespace, open declarations and reference), so its message can be made later.
    pub(crate) fn context_free(&self) -> bool {
        matches!(self, LeanThrow::UnknownIdentifier { .. } | LeanThrow::UnknownConstant(_))
    }
}

impl ErrMsg {
    pub(crate) fn reference(&self) -> Option<&crate::syntax::Syntax> { self.0.reference.as_ref() }
    /// The exception Lean code threw at `reference` with message `data`, whose text is `text` when the boundary
    /// formatted it (a runtime error's, which native code tells by its text), else formatted when first read.
    pub(crate) fn thrown(reference: crate::syntax::Syntax, data: crate::elab::lean_meta::StructuredMessage, text: Option<String>) -> Self {
        let body = ErrBody { reference: Some(reference), text: text.map(std::cell::OnceCell::from).unwrap_or_default(), structure: Some(data), deferred: None, kept_on_partial_syntax: false, macro_stack: false};
        ErrMsg(Box::new(body))
    }
    pub(crate) fn set_ref(&mut self, reference: &crate::syntax::Syntax) {
        if self.0.reference.is_none() && reference.head_pos().is_some() {
            self.0.reference = Some(reference.clone());
        }
    }
    pub(crate) fn with_structure(mut self, data: crate::elab::lean_meta::StructuredMessage) -> Self {
        self.0.structure = Some(data);
        self
    }
    pub(crate) fn structure(&self) -> Option<&crate::elab::lean_meta::StructuredMessage> {
        self.0.structure.as_ref()
    }
    /// The message `text` whose structure is the context-free throw `msg`, made when observed.
    pub(crate) fn deferred_throw(text: String, msg: Msg) -> Self {
        ErrMsg(Box::new(ErrBody { reference: None, text: text.into(), structure: None, deferred: Some(msg), kept_on_partial_syntax: false, macro_stack: false}))
    }
    pub(crate) fn deferred(&self) -> Option<&Msg> {
        self.0.deferred.as_ref()
    }
    pub(crate) fn kept_on_partial_syntax(&self) -> bool {
        self.0.kept_on_partial_syntax
    }
    pub(crate) fn has_macro_stack(&self) -> bool {
        self.0.macro_stack
    }
    pub(crate) fn with_macro_stack(mut self) -> Self {
        self.0.macro_stack = true;
        self
    }
    pub(crate) fn keep_on_partial_syntax(mut self, kept: bool) -> Self {
        self.0.kept_on_partial_syntax = kept;
        self
    }
    /// The text, unless it is a Lean exception's not formatted yet (`Elab::error_text` formats it).
    pub fn formatted(&self) -> Option<&str> {
        self.0.text.get().map(String::as_str)
    }
    /// The text of an error the engine raised, which is native.
    pub fn native_text(&self) -> &str {
        self.formatted().expect("an engine error's text is native")
    }
    /// A Lean exception's text, formatted from its structure (`format`) on first use.
    pub(crate) fn text_or_format(&self, format: impl FnOnce(&crate::elab::lean_meta::StructuredMessage) -> String) -> &str {
        self.0.text.get_or_init(|| format(self.0.structure.as_ref().expect("an unformatted message is a Lean exception's")))
    }
}

impl From<String> for ErrMsg {
    fn from(text: String) -> ErrMsg {
        ErrMsg(Box::new(ErrBody { reference: None, text: text.into(), structure: None, deferred: None, kept_on_partial_syntax: false, macro_stack: false}))
    }
}

impl From<&str> for ErrMsg {
    fn from(text: &str) -> ErrMsg {
        ErrMsg::from(text.to_string())
    }
}

impl std::fmt::Debug for ErrMsg {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.formatted() {
            Some(text) => std::fmt::Debug::fmt(text, f),
            None => f.write_str("<a Lean exception's message>"),
        }
    }
}

/// Lean's `maxRecDepthErrorMessage`.
pub const MAX_REC_DEPTH_MESSAGE: &str = "maximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_option diagnostics true` to get diagnostic information";

pub fn err<T>(s: impl Into<String>) -> R<T> {
    let text: String = s.into();
    Err(Ex::error(text))
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MKind {
    Natural,
    Synthetic,
    SyntheticOpaque,
}

/// A local context: the last node of a chain, 0 for the empty context.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default, Hash)]
pub struct Ctx(pub u32);

#[derive(Clone, Debug)]
pub struct FVarDecl {
    pub name: Name,
    pub ty: Expr,
    pub val: Option<Expr>,
    pub bi: BI,
    pub nondep: bool,
    /// The context node that first added this variable.
    pub home: Ctx,
    /// Whether its type is a class (a local instance).
    pub inst: bool,
    pub kind: LocalKind,
}

/// Lean's `LocalDeclKind`, in its constructor order.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum LocalKind {
    #[default]
    Default,
    /// A temporary variable of a macro or tactic: a let variable `whnf` unfolds whatever `zetaDelta` says.
    ImplDetail,
    /// A recursive declaration's own local (`withAuxDecl`), with the declaration's full name when its context maps
    /// it to one (`LocalContext.auxDeclToFullName`; a context Lean code assembles from declarations may not).
    AuxDecl(Option<Name>),
}

impl LocalKind {
    /// The constructor index of Lean's `LocalDeclKind`.
    pub fn lean_index(self) -> u64 {
        match self {
            LocalKind::Default => 0,
            LocalKind::ImplDetail => 1,
            LocalKind::AuxDecl(_) => 2,
        }
    }
}

/// Sentinel stored in `FVarDecl.val` while a `let` binder's value in `infer_lambda` awaits first read.
pub(crate) const LAZY_LET_VAL: Expr = Expr(u32::MAX);

impl FVarDecl {
    /// Lean's `LocalDecl.isImplementationDetail`: hidden from tactics, instance search and goal display.
    pub fn is_implementation_detail(&self) -> bool { self.kind != LocalKind::Default }

    /// Lean's `LocalDecl.value?`: a nondependent `have` hides its value.
    pub fn visible_value(&self) -> Option<Expr> {
        if self.nondep { None } else { self.val }
    }
}

struct ZetaTracking {
    id: u64,
    fvars: FxHashSet<u32>,
}

/// The tracking and caches `exit_zeta_tracking` restores.
pub struct ZetaTrackSaved {
    outer: Option<ZetaTracking>,
    entry_trail: usize,
    entry_undo: u64,
    caches: Box<inst::Caches>,
    transient: FxHashMap<defeq::DefEqKey, bool>,
    memo: WhnfMemo,
    infer_memo: InferMemo,
    synth: synth::Answers,
}

/// A custom unfolding predicate on definitions (`Meta::can_unfold_custom`), which the engine lends itself to for the
/// call.
pub type CanUnfold = Arc<dyn Fn(&mut Meta, Name) -> bool>;

/// The predicate and caches `exit_can_unfold` restores.
pub struct CanUnfoldSaved {
    p: Option<CanUnfold>,
    caches: Box<inst::Caches>,
    memo: WhnfMemo,
    infer_memo: InferMemo,
}

/// The configuration and caches `exit_zeta_delta` restores.
pub struct ZetaSaved {
    on: bool,
    set: FxHashSet<u32>,
    stashed: bool,
    /// The enclosing frame's caches when not stashed in `config_stash`.
    held: Option<(Box<inst::Caches>, WhnfMemo)>,
    /// The transient defeq cache, set aside while a nonempty `zetaDeltaSet` runs on fresh caches.
    transient: Option<FxHashMap<defeq::DefEqKey, bool>>,
}

/// The caches of the other `eta_struct` setting, which `exit_eta_struct` brings back.
pub struct EtaSaved {
    stashed: bool,
    held: Option<(Box<inst::Caches>, WhnfMemo)>,
}

/// The home of a free variable, and the context of a metavariable, whose declaration the engine has not seen (Lean
/// code made it; its terms mention it): looking the declaration up is Lean's "unknown free variable" or "unknown
/// metavariable" error, until the declaration comes (`declare_fvar`, `redeclare_mvar`).
pub const UNDECLARED: Ctx = Ctx(u32::MAX);

#[derive(Clone, Copy, Debug)]
struct RemapNode {
    parent: u32,
    root: u32,
    fvar: u32,
    depth: u32,
}

#[derive(Clone, Copy, Debug)]
enum AliasEvent {
    /// Existing aliased root got another alias without lowering its bound: no earlier context changes.
    Noop,
    /// `root` was newly added to `aliased_roots`: only contexts containing `root` itself change.
    NewRoot(u32),
    /// Existing aliased root's lower bound decreased: invalidate conservatively.
    InvalidateAll,
}

#[derive(Clone, Copy, Debug)]
pub struct CtxNode {
    pub fvar: u32,
    /// The variable's user name in this context and those extending it (Lean's `LocalDecl.userName`, which a
    /// context renaming the variable changes).
    pub name: Name,
    pub prev: Ctx,
    pub len: u32,
    /// The latest node at or before this one holding a local instance.
    pub last_inst: Ctx,
    /// The first node of the increasing free-variable ID run ending here.
    pub run: Ctx,
    /// An ancestor link for logarithmic searches within increasing runs.
    pub jump: Ctx,
    /// Upper bound on `fvar_root(node.fvar)` across this context and all its ancestors.
    pub max_root: u32,
}

impl CtxNode {
    /// Derive membership-search links from the immutable predecessor.
    pub(crate) fn index(&mut self, nodes: &[CtxNode], id: Ctx) {
        let p = nodes[self.prev.0 as usize];
        self.run = if self.prev.0 != 0 && p.fvar < self.fvar { p.run } else { id };
        let j = nodes[p.jump.0 as usize];
        let jj = nodes[j.jump.0 as usize];
        self.jump = if p.len - j.len == j.len - jj.len { j.jump } else { self.prev };
    }
}

/// Sentinel high range in `MVarDecl::ty` encoding an index into `Meta::lazy_mvar_tys` for
/// deferred typeclass-candidate binder-type instantiation (`synth::try_resolve`).
pub(super) const LAZY_TY_BASE: u32 = 0xF000_0000;

#[derive(Clone, Copy)]
pub(super) struct LazyMVarTy {
    pub(super) mvar: u32,
    pub(super) raw_ty: Expr,
    pub(super) apps_start: u32,
    pub(super) apps_len: u32,
    pub(super) lparams_start: u32,
    pub(super) lparams_len: u32,
}

#[derive(Default)]
pub(super) struct LazyMVarTys {
    pub(super) entries: Vec<LazyMVarTy>,
    pub(super) apps: Vec<Expr>,
    pub(super) lparams: Vec<(Name, Level)>,
}

impl LazyMVarTys {
    #[inline(always)]
    pub(super) fn mark(&self) -> (usize, usize, usize) {
        (self.entries.len(), self.apps.len(), self.lparams.len())
    }
    #[inline(always)]
    pub(super) fn truncate(&mut self, (e, a, l): (usize, usize, usize)) {
        self.entries.truncate(e);
        self.apps.truncate(a);
        self.lparams.truncate(l);
    }
    pub(super) fn clear(&mut self) {
        self.entries.clear();
        self.apps.clear();
        self.lparams.clear();
        if self.entries.capacity() > 1 << 14 { self.entries.shrink_to_fit(); }
        if self.apps.capacity() > 1 << 15 { self.apps.shrink_to_fit(); }
        if self.lparams.capacity() > 1 << 13 { self.lparams.shrink_to_fit(); }
    }
    #[inline]
    pub(super) fn push_lparams(&mut self, ps: &[Name], us: &[Level]) -> (u32, u32) {
        let start = self.lparams.len() as u32;
        for (&p, &u) in ps.iter().zip(us.iter()) {
            self.lparams.push((p, u));
        }
        (start, ps.len() as u32)
    }
    #[inline]
    pub(super) fn push_entry(&mut self, mvar: u32, raw_ty: Expr, apps: &[Expr], lparams_start: u32, lparams_len: u32) -> Expr {
        let apps_start = self.apps.len() as u32;
        self.apps.extend_from_slice(apps);
        let idx = self.entries.len() as u32;
        self.entries.push(LazyMVarTy { mvar, raw_ty, apps_start, apps_len: apps.len() as u32, lparams_start, lparams_len });
        Expr(LAZY_TY_BASE + idx)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MVarDecl {
    pub ty: Expr,
    pub lctx: Ctx,
    pub kind: MKind,
    pub depth: u32,
    pub user_name: Name,
    pub num_scope_args: u32,
    /// An instance argument of an instance being tried: assignments must keep its type up to instances
    /// transparency (Lean's `markInstanceTyped`).
    pub instance_typed: bool,
}

impl MVarDecl {
    /// Whether the engine has the declaration: an undeclared metavariable (`UNDECLARED`) is Lean's own, declared in
    /// Lean's metavariable context, and its context is no context of the engine's.
    pub fn declared(&self) -> bool {
        self.lctx != UNDECLARED
    }
}

/// The Lean options of the declaration being elaborated that change elaboration, with Lean's defaults.
#[derive(Clone, Copy, Debug)]
pub struct Opts {
    /// `backward.isDefEq.respectTransparency`
    pub respect_transparency: bool,
    /// `backward.isDefEq.respectTransparency.types`
    pub respect_transparency_types: bool,
    /// `backward.isDefEq.lazyWhnfCore`
    pub lazy_whnf_core: bool,
    pub lazy_proj_delta: bool,
    pub implicit_bump: bool,
    pub throw_on_stuck_after_app: bool,
    pub respect_instance_search_types: bool,
    pub reducible_class_field: bool,
    pub canon_instances: bool,
    /// `maxSynthPendingDepth`
    pub max_synth_pending_depth: u32,
    /// `autoImplicit`
    pub auto_implicit: bool,
    /// `autoLift`
    pub auto_lift: bool,
    /// `relaxedAutoImplicit`
    pub relaxed_auto_implicit: bool,
    /// `match.ignoreUnusedAlts`
    pub match_ignore_unused_alts: bool,
    /// `backward.match.rowMajor`
    pub match_row_major: bool,
    /// `backward.inferInstanceAs.wrap`
    pub wrap_inferred_instances: bool,
    /// `backward.inferInstanceAs.wrap.instances`
    pub wrap_instance_definitions: bool,
    /// `backward.inferInstanceAs.wrap.data`
    pub wrap_instance_data: bool,
    /// `backward.inferInstanceAs.wrap.reuseSubInstances`
    pub wrap_reuse_sub_instances: bool,
    /// `Elab.async`
    pub elab_async: bool,
    /// `Elab.inServer`
    pub in_server: bool,
    /// `maxHeartbeats` and `synthInstance.maxHeartbeats`, in thousands (0: no limit).
    pub max_heartbeats: u64,
    pub synth_max_heartbeats: u64,
    /// `synthInstance.maxSize`: the largest answer instance search keeps, in instances.
    pub synth_max_size: u64,
    /// `hygiene`
    pub hygiene: bool,
    /// `tactic.skipAssignedInstances`
    pub skip_assigned_instances: bool,
    /// `tactic.hygienic`
    pub tactic_hygienic: bool,
    /// `debug.proofAsSorry`
    pub proof_as_sorry: bool,
    /// `debug.terminalTacticsAsSorry`
    pub terminal_tactics_as_sorry: bool,
    /// `debug.rawDecreasingByGoal`
    pub raw_decreasing_by_goal: bool,
    /// `wf.preprocess`
    pub wf_preprocess: bool,
    pub legacy_do: bool,
    /// `tactic.simp.trace`
    pub simp_trace: bool,
    /// `simp.rfl.checkTransparency`
    pub simp_rfl_check_transparency: bool,
    /// `warning.simp.varHead` and `warning.simp.otherHead`.
    pub warn_simp_var_head: bool,
    pub warn_simp_other_head: bool,
    /// `backward.split`
    pub(crate) backward_split: bool,
    /// `cleanup.letToHave`
    pub cleanup_let_to_have: bool,
    /// `warn.sorry`
    pub warn_sorry: bool,
    /// `backward.proofsInPublic`
    pub proofs_in_public: bool,
    pub check_synth_order: bool,
    pub trace_synth_order: bool,
    pub warn_class_def_reducibility: bool,
    /// `backward.privateInPublic`
    pub private_in_public: bool,
    /// `backward.defeqAttrib.useBackward`: `dsimp` also uses `@[backward_defeq]` theorems.
    pub nonrecursive_eqns: bool,
    pub deep_recursive_split: bool,
    pub defeq_use_backward: bool,
    /// `showInferredTerminationBy`
    pub show_inferred_termination_by: bool,
    /// `maxRecDepth`
    pub max_rec_depth: u32,
    /// `maxUniverseOffset`
    pub max_universe_offset: u64,
    /// `inductive.autoPromoteIndices`
    pub inductive_auto_promote_indices: bool,
    /// `bootstrap.inductiveCheckResultingUniverse`
    pub inductive_check_resulting_universe: bool,
    pub strict_resolution_order: bool,
    pub trace_resolution_order: bool,
    pub trace_definition_body: bool,
    pub trace_structure: bool,
    pub trace_elab_command: bool,
    pub trace_elab_do: bool,
    pub trace_elab_do_step: bool,
    pub trace_elab_do_match: bool,
    pub pp_macro_stack: bool,
    pub trace_struct_inst: bool,
    pub trace_modify_op: bool,
    pub(crate) trace_meta: trace::Options,
    pub trace_profiler: bool,
    pub trace_profiler_heartbeats: bool,
    pub trace_profiler_threshold: u64,
    pub trace_instance_name: bool,
    /// `genCtorIdx`
    pub gen_ctor_idx: bool,
    /// `genSizeOf`
    pub gen_size_of: bool,
    /// `genSizeOfSpec`
    pub gen_size_of_spec: bool,
    /// `genInjectivity`
    pub gen_injectivity: bool,
    /// `bootstrap.genMatcherCode`
    pub bootstrap_gen_matcher_code: bool,
    /// `backward.linearNoConfusionType`
    pub backward_linear_no_confusion_type: bool,
    /// `simprocs`
    pub simprocs: bool,
    pub dsimp_instances: bool,
    pub exponentiation_threshold: u64,
    /// `debug.moduleNameAtTimeout`: a timeout message names where it struck.
    pub module_name_at_timeout: bool,
    /// `diagnostics`
    pub diagnostics: bool,
    /// `linter.unusedSimpArgs` and `linter.all`, when set (`Linter.getLinterValue`).
    pub linter_unused_simp_args: Option<bool>,
    pub linter_all: Option<bool>,
}

impl Default for Opts {
    fn default() -> Self {
        Opts {
            respect_transparency: true,
            respect_transparency_types: true,
            lazy_whnf_core: true,
            lazy_proj_delta: true,
            implicit_bump: true,
            throw_on_stuck_after_app: false,
            respect_instance_search_types: true,
            reducible_class_field: true,
            canon_instances: true,
            max_synth_pending_depth: 1,
            auto_implicit: true,
            auto_lift: true,
            relaxed_auto_implicit: true,
            match_ignore_unused_alts: false,
            match_row_major: true,
            wrap_inferred_instances: true,
            wrap_instance_definitions: true,
            wrap_instance_data: true,
            wrap_reuse_sub_instances: true,
            elab_async: false,
            in_server: false,
            max_heartbeats: 200000,
            synth_max_heartbeats: 20000,
            synth_max_size: 128,
            hygiene: true,
            tactic_hygienic: true,
            proof_as_sorry: false,
            terminal_tactics_as_sorry: false,
            raw_decreasing_by_goal: false,
            wf_preprocess: true,
            legacy_do: false,
            simp_trace: false,
            simp_rfl_check_transparency: false,
            warn_simp_var_head: true,
            warn_simp_other_head: true,
            backward_split: true,
            skip_assigned_instances: true,
            cleanup_let_to_have: true,
            warn_sorry: true,
            proofs_in_public: false,
            check_synth_order: true,
            trace_synth_order: false,
            warn_class_def_reducibility: true,
            private_in_public: false,
            nonrecursive_eqns: true,
            deep_recursive_split: true,
            defeq_use_backward: false,
            show_inferred_termination_by: false,
            max_rec_depth: 512,
            max_universe_offset: 32,
            inductive_auto_promote_indices: true,
            inductive_check_resulting_universe: true,
            strict_resolution_order: false,
            trace_resolution_order: false,
            trace_definition_body: false,
            trace_structure: false,
            trace_elab_command: false,
            trace_elab_do: false,
            trace_elab_do_step: false,
            trace_elab_do_match: false,
            pp_macro_stack: false,
            trace_struct_inst: false,
            trace_modify_op: false,
            trace_meta: Default::default(),
            trace_profiler: false,
            trace_profiler_heartbeats: false,
            trace_profiler_threshold: 10,
            trace_instance_name: false,
            gen_ctor_idx: true,
            gen_size_of: true,
            gen_size_of_spec: true,
            gen_injectivity: true,
            bootstrap_gen_matcher_code: true,
            backward_linear_no_confusion_type: true,
            simprocs: true,
            dsimp_instances: false,
            exponentiation_threshold: 256,
            module_name_at_timeout: true,
            diagnostics: false,
            linter_unused_simp_args: None,
            linter_all: None,
        }
    }
}

/// A `Nat` option's value, at most `u64::MAX`: Lean's `Nat` has no bound, and a limit no count reaches is the same
/// limit.
fn nat_option(name: &str, value: &str) -> u64 {
    assert!(!value.is_empty() && value.bytes().all(|b| b.is_ascii_digit()), "{name}: number expected");
    value.parse().unwrap_or(u64::MAX)
}

impl Opts {
    /// Reader options that can change unification or reduction under the same Meta configuration.
    pub(crate) fn defeq_options_key(&self) -> u8 {
        self.respect_transparency as u8
            | (self.respect_transparency_types as u8) << 1
            | (!self.lazy_whnf_core as u8) << 2
            | (!self.lazy_proj_delta as u8) << 3
            | (!self.implicit_bump as u8) << 4
            | (self.throw_on_stuck_after_app as u8) << 5
            | (!self.respect_instance_search_types as u8) << 6
            | (!self.reducible_class_field as u8) << 7
    }

    pub(crate) fn synth_options_key(&self) -> u16 {
        self.defeq_options_key() as u16 | (!self.canon_instances as u16) << 8
    }

    /// Set option `name` to `value` as `set_option` does; options that don't change elaboration are ignored.
    pub fn set(&mut self, name: &str, value: &str) {
        let on = value == "true";
        if let Some(class) = name.strip_prefix("trace.") {
            self.trace_meta.set(class, on);
        }
        match name {
            "backward.isDefEq.respectTransparency" => self.respect_transparency = on,
            "backward.isDefEq.respectTransparency.types" => self.respect_transparency_types = on,
            "backward.isDefEq.lazyWhnfCore" => self.lazy_whnf_core = on,
            "backward.isDefEq.lazyProjDelta" => self.lazy_proj_delta = on,
            "backward.isDefEq.implicitBump" => self.implicit_bump = on,
            "backward.isDefEq.throwOnStuckAfterApp" => self.throw_on_stuck_after_app = on,
            "backward.isDefEq.respectTransparency.instanceSearchTypes" => self.respect_instance_search_types = on,
            "backward.whnf.reducibleClassField" => self.reducible_class_field = on,
            "backward.synthInstance.canonInstances" => self.canon_instances = on,
            "maxSynthPendingDepth" => self.max_synth_pending_depth = value.parse().expect("maxSynthPendingDepth: number expected"),
            "backward.dsimp.instances" => self.dsimp_instances = on,
            "backward.split" => self.backward_split = on,
            "exponentiation.threshold" => self.exponentiation_threshold = value.parse().unwrap_or(u64::MAX),
            "autoImplicit" => self.auto_implicit = on,
            "autoLift" => self.auto_lift = on,
            "relaxedAutoImplicit" => self.relaxed_auto_implicit = on,
            "match.ignoreUnusedAlts" => self.match_ignore_unused_alts = on,
            "backward.match.rowMajor" => self.match_row_major = on,
            "backward.inferInstanceAs.wrap" => self.wrap_inferred_instances = on,
            "backward.inferInstanceAs.wrap.instances" => self.wrap_instance_definitions = on,
            "backward.inferInstanceAs.wrap.data" => self.wrap_instance_data = on,
            "backward.inferInstanceAs.wrap.reuseSubInstances" => self.wrap_reuse_sub_instances = on,
            "Elab.async" => self.elab_async = on,
            "Elab.inServer" => self.in_server = on,
            "hygiene" => self.hygiene = on,
            "tactic.skipAssignedInstances" => self.skip_assigned_instances = on,
            "tactic.hygienic" => self.tactic_hygienic = on,
            "debug.proofAsSorry" => self.proof_as_sorry = on,
            "debug.terminalTacticsAsSorry" => self.terminal_tactics_as_sorry = on,
            "debug.rawDecreasingByGoal" => self.raw_decreasing_by_goal = on,
            "wf.preprocess" => self.wf_preprocess = on,
            "backward.do.legacy" => self.legacy_do = on,
            "tactic.simp.trace" => self.simp_trace = on,
            "simp.rfl.checkTransparency" => self.simp_rfl_check_transparency = on,
            "warning.simp.varHead" => self.warn_simp_var_head = on,
            "warning.simp.otherHead" => self.warn_simp_other_head = on,
            "cleanup.letToHave" => self.cleanup_let_to_have = on,
            "backward.proofsInPublic" => self.proofs_in_public = on,
            "synthInstance.checkSynthOrder" => self.check_synth_order = on,
            "trace.Meta.synthOrder" => self.trace_synth_order = on,
            "warn.classDefReducibility" => self.warn_class_def_reducibility = on,
            "backward.privateInPublic" => self.private_in_public = on,
            "backward.eqns.nonrecursive" => self.nonrecursive_eqns = on,
            "showInferredTerminationBy" => self.show_inferred_termination_by = on,
            "backward.eqns.deepRecursiveSplit" => self.deep_recursive_split = on,
            "backward.defeqAttrib.useBackward" => self.defeq_use_backward = on,
            "maxHeartbeats" => self.max_heartbeats = nat_option(name, value),
            "synthInstance.maxHeartbeats" => self.synth_max_heartbeats = nat_option(name, value),
            "synthInstance.maxSize" => self.synth_max_size = nat_option(name, value),
            "maxRecDepth" => self.max_rec_depth = nat_option(name, value).min(u32::MAX as u64) as u32,
            "maxUniverseOffset" => self.max_universe_offset = nat_option(name, value),
            "bootstrap.inductiveCheckResultingUniverse" => self.inductive_check_resulting_universe = on,
            "inductive.autoPromoteIndices" => self.inductive_auto_promote_indices = on,
            "structure.strictResolutionOrder" => self.strict_resolution_order = on,
            "trace.Elab.instance.mkInstanceName" => self.trace_instance_name = on,
            "trace.profiler" => self.trace_profiler = on,
            "trace.profiler.useHeartbeats" => self.trace_profiler_heartbeats = on,
            "trace.profiler.threshold" => self.trace_profiler_threshold = value.parse().unwrap_or(u64::MAX),
            "trace.Elab.structInst" => self.trace_struct_inst = on,
            "trace.Elab.structInst.modifyOp" => self.trace_modify_op = on,
            "trace.Elab.definition.body" => self.trace_definition_body = on,
            "trace.Elab.structure" => self.trace_structure = on,
            "trace.Elab.command" => self.trace_elab_command = on,
            "trace.Elab.do" => self.trace_elab_do = on,
            "trace.Elab.do.step" => self.trace_elab_do_step = on,
            "trace.Elab.do.match" => self.trace_elab_do_match = on,
            "pp.macroStack" => self.pp_macro_stack = on,
            "trace.Elab.structure.resolutionOrder" => self.trace_resolution_order = on,
            "genCtorIdx" => self.gen_ctor_idx = on,
            "genSizeOf" => self.gen_size_of = on,
            "genSizeOfSpec" => self.gen_size_of_spec = on,
            "genInjectivity" => self.gen_injectivity = on,
            "bootstrap.genMatcherCode" => self.bootstrap_gen_matcher_code = on,
            "backward.linearNoConfusionType" => self.backward_linear_no_confusion_type = on,
            "simprocs" => self.simprocs = on,
            "diagnostics" => self.diagnostics = on,
            "debug.moduleNameAtTimeout" => self.module_name_at_timeout = on,
            "linter.unusedSimpArgs" => self.linter_unused_simp_args = Some(on),
            "linter.all" => self.linter_all = Some(on),
            "warn.sorry" => self.warn_sorry = on,
            // An option the engine has no setting for: what is elaborated under it may not be what Lean makes.
            _ => crate::elab::lean_meta::unknown_option(name),
        }
    }
}

/// Lean's heartbeat budgets: the count the command's (`maxHeartbeats`, from `Core.Context.initHeartbeats`) and the
/// running instance synthesis's (`synthInstance.maxHeartbeats`) start from, the budget spent, and how many of the
/// engine's native work units the count has taken in (ideas/heartbeats.md, rule 3).
#[derive(Default)]
pub struct Heartbeats {
    pub core_init: u64,
    pub synth_init: Option<u64>,
    pub timeout: Option<Timeout>,
    /// The thread's units at their costs (`units::cost`, in thousandths of an allocation) the count has taken in, and
    /// what is left of them below a heartbeat.
    units: u64,
    remainder: u64,
}

/// Where the count stood when import work began ([`Meta::import_work_begin`]).
pub struct ImportMark {
    beats: u64,
    remainder: u64,
    units: [u64; crate::units::PATHS.len()],
}

/// Caller's heartbeat counter and budgets saved across a realization (`Lean.Environment.realizeValue`
/// restores `IO.getNumHeartbeats` and `Lean.Meta.realizeConst` resets `initHeartbeats`;
/// ideas/heartbeats.md, rule 5).
pub struct RealizationHeartbeats {
    beats: u64,
    saved: Heartbeats,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Timeout {
    Core,
    Synth,
    /// `whnf`'s `withIncRecDepth` reached `maxRecDepth`: `whnf` returns its term unreduced and the next `tick` fails,
    /// for its caller to raise Lean's runtime exception (`limit_error`).
    RecDepth,
}

/// Lean's `throwMaxHeartbeat` message, at `site` when given, for the limit `option` (`max` in thousands).
pub fn timeout_message(site: Option<&str>, option: &str, max: u64) -> String {
    let at = site.map_or(String::new(), |site| format!(" at `{site}`"));
    format!("(deterministic) timeout{at}, maximum number of heartbeats ({max}) has been reached\n\nNote: Use `set_option {option} <num>` to set the limit.\n\nHint: Additional diagnostic information may be available using the `set_option diagnostics true` command.")
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Delayed {
    pub fvars: Vec<u32>,
    pub pending: u32,
}

#[derive(Clone, Copy, Debug)]
pub struct LMVarDecl {
    pub depth: u32,
    pub order: LMVarOrder,
}

/// Where a universe metavariable stands in the order of Lean's metavariable names, which `Level.normLt` sorts them by:
/// Lean names each `_uniq.N` as it creates it. The engine's `i`-th one is `(i, anonymous)`; one Lean code created is
/// `(b, n)`, with `b` the engine's count when the Lean run that made it started and `n` its Lean name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LMVarOrder {
    pub created_after: u32,
    pub lean_name: Name,
}

/// Universe metavariable `a` before `b` in [`LMVarOrder`]'s order, a total one: the engine's count before, the engine's
/// metavariables before Lean code's, Lean names by `Name.lt`.
pub(crate) fn lmvar_lt(names: &crate::name::Names, lmvars: &[LMVarDecl], a: u32, b: u32) -> bool {
    let (x, y) = (lmvars[a as usize].order, lmvars[b as usize].order);
    if x.created_after != y.created_after {
        return x.created_after < y.created_after;
    }
    match (x.lean_name == Name::ANON, y.lean_name == Name::ANON) {
        (true, false) => true,
        (false, true) => false,
        (false, false) if x.lean_name != y.lean_name => crate::level::name_lt(names, x.lean_name, y.lean_name),
        _ => a < b,
    }
}

enum Undo {
    Assign(u32),
    SetAssignment(u32, Expr),
    LAssign(u32, Option<Level>),
    Delayed(u32, Option<Box<Delayed>>),
    Kind(u32, MKind),
    UserName(u32, Name),
    Reassign(u32, Expr),
    LReassign(u32, Level),
    Redeclare(u32, Box<MVarDecl>),
    LRedeclare(u32, u32),
    /// The let variable newly recorded by zeta-delta tracking.
    Zeta(u64, u32),
}


/// The process's `LEAP_TRACE_TC`, `LEAP_TRACE_DEFEQ` and `LEAP_TC_STATS` switches.
static TRACE_FLAGS: std::sync::LazyLock<(bool, bool, bool)> = std::sync::LazyLock::new(|| {
    let on = |v: &str| std::env::var_os(v).is_some();
    (on("LEAP_TRACE_TC"), on("LEAP_TRACE_DEFEQ"), on("LEAP_TC_STATS"))
});

/// The `whnf` results of terms Lean's cache leaves out (free variables, metavariables), by term and transparency: the
/// result and the metavariable state it holds in.
pub(super) type WhnfMemo = memo::IdMemo<(u32, u64)>;

/// The inferred types of terms the inference cache leaves out, by term and whether the transparency is `all`: the type
/// and the metavariable state it holds in.
pub(super) type InferMemo = memo::IdMemo<(u32, u64)>;

fn empty_whnf_memo() -> WhnfMemo {
    memo::IdMemo::new()
}

fn empty_infer_memo() -> InferMemo {
    memo::IdMemo::new()
}

pub(super) struct RealizationMemos {
    pub(super) imv_memo: memo::ImvMemo,
    pub(super) assign_epoch: u64,
    pub(super) undo_epoch: u64,
    pub(super) whnf_memo: WhnfMemo,
    pub(super) infer_memo: InferMemo,
}

type MVarNames = im::HashMap<Name, u32, rustc_hash::FxBuildHasher>;

/// Copy-on-write list of postponed universe constraints: zero heap allocation when empty, O(1) clone when shared.
#[derive(Clone, Debug, Default)]
pub struct PostponedList(Option<Arc<Vec<Postponed>>>);

impl PostponedList {
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.0.as_ref().is_none_or(|v| v.is_empty())
    }
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.0.as_ref().map_or(0, |v| v.len())
    }
    #[inline(always)]
    pub fn as_slice(&self) -> &[Postponed] {
        self.0.as_ref().map_or(&[], |v| v.as_slice())
    }
    #[inline(always)]
    pub fn iter(&self) -> std::slice::Iter<'_, Postponed> {
        self.as_slice().iter()
    }
    #[inline(always)]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (None, None) => true,
            (Some(a), Some(b)) => Arc::ptr_eq(a, b),
            _ => false,
        }
    }
    #[inline]
    pub fn clear(&mut self) {
        self.0 = None;
    }
    #[inline]
    pub fn push(&mut self, p: Postponed) {
        match &mut self.0 {
            Some(rc) => Arc::make_mut(rc).push(p),
            None => self.0 = Some(Arc::new(vec![p])),
        }
    }
    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [Postponed] {
        match &mut self.0 {
            Some(rc) => Arc::make_mut(rc).as_mut_slice(),
            None => &mut [],
        }
    }
    #[inline]
    pub fn take_vec(&mut self) -> Vec<Postponed> {
        match self.0.take() {
            None => Vec::new(),
            Some(rc) => Arc::try_unwrap(rc).unwrap_or_else(|r| (*r).clone()),
        }
    }
    #[inline]
    pub fn from_vec(v: Vec<Postponed>) -> Self {
        if v.is_empty() { Self(None) } else { Self(Some(Arc::new(v))) }
    }
}

#[derive(Clone, Debug, Default)]
struct SnapData {
    user_names: MVarNames,
    /// Entries after those of `parent`.
    entries: Arc<Vec<SnapEntry>>,
    /// Number of ancestors.
    depth: u32,
    parent: Option<Snap>,
    postponed: PostponedList,
    /// Which of the metavariables and universe metavariables made since the base were undone when the snapshot was
    /// taken: the others belong to its state, which `goto` brings back with them (Lean's restored context has them).
    undone: (UndoneSpan, UndoneSpan),
    /// `(history, epoch)` of `Meta::undone` when the snapshot was taken, so `goto` skips `set_span` whenever no ID
    /// below `undone.hi` changed since.
    undone_mark: ((u64, u64), (u64, u64)),
}

/// Assignments and user names to restore when instance search revisits a saved state.
#[derive(Clone, Debug)]
pub struct Snap(Arc<SnapData>);

impl Default for Snap {
    fn default() -> Self {
        Self(Arc::new(SnapData::default()))
    }
}

/// The undone IDs among `lo..hi`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct UndoneSpan {
    lo: u32,
    hi: u32,
    undone: Vec<(u32, u32)>,
}

#[derive(Clone, Debug)]
enum SnapEntry {
    Assign(u32, Expr),
    SetAssignment(u32, Expr),
    LAssign(u32, Option<Level>),
    LReassign(u32, Level),
    Delayed(u32, Delayed),
    Kind(u32, MKind),
    UserName(u32, Name),
    Reassign(u32, Expr),
    Redeclare(u32, Box<MVarDecl>),
    LRedeclare(u32, u32),
    Zeta(u64, u32),
}

#[derive(Clone, Debug)]
pub struct Saved {
    user_names: MVarNames,
    trail: usize,
    postponed: PostponedList,
    /// `undo_epoch` when saved: while it is unchanged, the trail past `trail` is what happened since.
    undo: u64,
    /// How many metavariables and universe metavariables existed: restoring undoes those made since.
    mvars: u32,
    lmvars: u32,
    /// The length of `refused_exponents` for a state of `save`: Lean's `SavedState.restore` restores the message log,
    /// `withNewMCtxDepth` only the metavariable context.
    exponents: Option<usize>,
}

/// A state of the assignments that stays reachable while held, wherever the trail goes: a save point while the trail
/// keeps it, and once the trail leaves it, the entries since the state it extends (`Meta::goto_point`).
pub struct Point {
    saved: Saved,
    undone: (UndoneSpan, UndoneSpan),
    undone_mark: ((u64, u64), (u64, u64)),
    branch: std::cell::OnceCell<Branch>,
}

/// A point's state as the state of `base` and the trail entries since, with the values they had at the point.
struct Branch {
    base: Arc<Point>,
    entries: Box<[SnapEntry]>,
}

impl Point {
    pub fn saved(&self) -> &Saved {
        &self.saved
    }
}

/// Ranges of metavariable IDs, disjoint and in order: those a restore undid. With the lowest ID whose status changed
/// at each change (`low_since`), for numberings of the IDs in order that depend on which were undone.
#[derive(Clone, Default, Debug)]
pub struct Undone(Vec<(u32, u32)>, UndoneChanges);

/// The changes' lowest IDs by epoch, each lower than those of the later changes kept: a change dominates the earlier
/// ones whose lowest ID is not below its own. `id` names this history: a copy starts one of its own, so an epoch read
/// from one history is never compared with another's.
#[derive(Debug)]
struct UndoneChanges {
    id: u64,
    epoch: u64,
    lows: Vec<(u64, u32)>,
}

fn undone_history() -> u64 {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}

impl Default for UndoneChanges {
    fn default() -> Self {
        UndoneChanges { id: undone_history(), epoch: 0, lows: Vec::new() }
    }
}

impl Clone for UndoneChanges {
    fn clone(&self) -> Self {
        UndoneChanges { id: undone_history(), epoch: self.epoch, lows: self.lows.clone() }
    }
}

impl Undone {
    /// The epoch of the last change.
    pub fn epoch(&self) -> u64 {
        self.1.epoch
    }
    /// The history the epochs count: its own for each copy.
    pub fn history(&self) -> u64 {
        self.1.id
    }
    /// The lowest ID whose undone status changed after epoch `epoch` (made anew, undone, brought back): none when none
    /// changed.
    pub fn low_since(&self, epoch: u64) -> Option<u32> {
        let lows = &self.1.lows;
        lows.get(lows.partition_point(|&(e, _)| e <= epoch)).map(|&(_, low)| low)
    }
    /// The IDs from `low` on may have changed their status.
    fn changed_from(&mut self, low: u32) {
        let changes = &mut self.1;
        changes.epoch += 1;
        while changes.lows.last().is_some_and(|&(_, l)| l >= low) { changes.lows.pop(); }
        changes.lows.push((changes.epoch, low));
    }
    /// No ID keeps its status: the metavariables are all dropped.
    fn reset(&mut self) {
        self.0.clear();
        self.changed_from(0);
    }
    /// The IDs from `from` to `to`, the newest ones, were undone.
    fn undo(&mut self, from: u32, to: u32) {
        if from >= to { return; }
        self.changed_from(from);
        let mut start = from;
        while let Some(&(s, e)) = self.0.last() {
            if e < start { break; }
            start = start.min(s);
            self.0.pop();
        }
        self.0.push((start, to));
    }
    /// The IDs from `from` on are made anew (the metavariables are dropped): none of them was undone.
    pub fn forget_from(&mut self, from: u32) {
        self.changed_from(from);
        while let Some(last) = self.0.last_mut() {
            if last.1 <= from { break; }
            if last.0 < from { last.1 = from; break; }
            self.0.pop();
        }
    }
    /// The undone IDs among `lo..hi`.
    fn span(&self, lo: u32, hi: u32) -> UndoneSpan {
        if lo >= hi || self.0.last().is_none_or(|&(_, e)| e <= lo) {
            return UndoneSpan { lo, hi, undone: Vec::new() };
        }
        let i = self.0.partition_point(|&(_, e)| e <= lo);
        let undone = self.0[i..].iter().take_while(|&&(s, _)| s < hi).map(|&(s, e)| (s.max(lo), e.min(hi))).collect();
        UndoneSpan { lo, hi, undone }
    }
    /// The IDs among `span.lo..span.hi` are undone exactly as `span` has them.
    fn set_span(&mut self, span: &UndoneSpan) {
        let (lo, hi) = (span.lo, span.hi);
        if lo >= hi { return; }
        if span.undone.is_empty() && self.0.last().is_none_or(|&(_, e)| e < lo) {
            return;
        }
        // The ranges that meet or touch `lo..hi`: their parts outside it stay, the span replaces the rest.
        let i = self.0.partition_point(|&(_, e)| e < lo);
        let j = i + self.0[i..].iter().take_while(|&&(s, _)| s <= hi).count();
        if span.undone.is_empty() && i == j {
            return;
        }
        let mut pieces: smallvec::SmallVec<[(u32, u32); 4]> = smallvec::SmallVec::new();
        let outside_before = (i < j && self.0[i].0 < lo).then(|| (self.0[i].0, lo));
        let outside_after = (i < j && self.0[j - 1].1 > hi).then(|| (hi, self.0[j - 1].1));
        for (s, e) in outside_before.into_iter().chain(span.undone.iter().copied()).chain(outside_after) {
            match pieces.last_mut() {
                Some(last) if last.1 >= s => last.1 = last.1.max(e),
                _ => pieces.push((s, e)),
            }
        }
        if self.0[i..j] == pieces[..] {
            return;
        }
        self.changed_from(lo);
        self.0.splice(i..j, pieces);
    }
    /// The ranges below `n`.
    fn below(&self, n: u32) -> Vec<(u32, u32)> {
        self.0.iter().filter(|&&(s, _)| s < n).map(|&(s, e)| (s, e.min(n))).collect()
    }
    /// Whether ID `id` was undone.
    pub fn contains(&self, id: u32) -> bool {
        if self.0.last().is_none_or(|&(_, e)| e <= id) { return false; }
        let i = self.0.partition_point(|&(_, e)| e <= id);
        self.0.get(i).is_some_and(|&(s, _)| s <= id)
    }
}

/// The undone metavariable and universe metavariable IDs among those a saved state had (`Meta::undone_below`).
#[derive(Clone, PartialEq, Debug)]
pub struct UndoneBelow(Vec<(u32, u32)>, Vec<(u32, u32)>);

pub struct DepthScope {
    point: Arc<Point>,
    postponed: PostponedList,
    level_assign_depth: u32,
    id: u64,
}

/// Caller settings saved across a nested forwarded command (`elabCommand`) whose `reset_settings`
/// resets per-declaration state.
pub(crate) struct SavedCommandSettings {
    opts: Opts,
    lctx: Ctx,
    postponed: PostponedList,
    depth: u32,
    native_mctx_scopes: Vec<u64>,
    level_assign_depth: u32,
    transparency: Transparency,
    cfg: defeq::Cfg,
    zeta_delta: bool,
    zeta_delta_set: FxHashSet<u32>,
    zeta_tracked: Option<ZetaTracking>,
    synth_pending_depth: u32,
}

/// The engine's settings of the running Lean task, which each task has of its own as a thread of its own has in stock
/// (`Meta::swap_task_registers`), and the caches it holds while another task runs under other settings
/// (`Meta::switch_task_caches`). The metavariable assignments are the task's world, which a switch reaches with
/// `snapshot` and `goto` from `Meta::origin`.
pub struct TaskRegisters {
    lctx: Ctx,
    depth: u32,
    native_mctx_scopes: Vec<u64>,
    level_assign_depth: u32,
    transparency: Transparency,
    eta_struct: bool,
    smart_unfolding: bool,
    zeta_delta: bool,
    zeta_delta_set: FxHashSet<u32>,
    config_stash: [Option<(Box<inst::Caches>, WhnfMemo)>; 8],
    zeta_tracked: Option<ZetaTracking>,
    whnf_let_mvar: bool,
    infer_dep_mvar: bool,
    infer_dep_alias: bool,
    reduction_diagnostics: diagnostics::Reduction,
    at_matcher: bool,
    can_unfold_custom: Option<CanUnfold>,
    lean_fresh: u64,
    mvars_to_abstract: Vec<u32>,
    cfg: defeq::Cfg,
    opts: Opts,
    hb: Heartbeats,
    defeq_depth: usize,
    recursion_depth: crate::core::RecursionDepth,
    track: bool,
    exporting: bool,
    synth_pending_depth: u32,
    caches: Option<TaskCaches>,
}

/// The caches valid under a task's settings that depend on them.
pub struct TaskCaches {
    caches: Box<inst::Caches>,
    transient: FxHashMap<defeq::DefEqKey, bool>,
    whnf_memo: WhnfMemo,
    infer_memo: InferMemo,
}

impl TaskRegisters {
    /// `Meta::cache_settings` of these registers.
    fn cache_settings(&self) -> Option<(bool, bool, bool)> {
        (self.zeta_tracked.is_none() && self.can_unfold_custom.is_none() && self.zeta_delta_set.is_empty())
            .then_some((self.eta_struct, self.zeta_delta, self.smart_unfolding))
    }
}

#[derive(Clone)]
pub struct Postponed {
    pub lhs: Level,
    pub rhs: Level,
    pub(crate) origin: Arc<PostponedOrigin>,
}

pub(crate) enum PostponedOrigin {
    Native { reference: crate::syntax::Syntax, context: Option<DefEqContext> },
    Lean { reference: crate::lean_rt::obj::Obj<crate::lean_rt::views::Syntax>, context: crate::lean_rt::obj::Obj<crate::lean_rt::view::Opt<crate::lean_rt::views::DefEqContext>> },
}

#[derive(Clone, Copy)]
pub(crate) struct DefEqContext {
    pub lhs: Expr,
    pub rhs: Expr,
    pub local: Ctx,
}

impl Postponed {
    pub(crate) fn native(lhs: Level, rhs: Level, reference: crate::syntax::Syntax, context: Option<DefEqContext>) -> Self {
        let origin = Arc::new(PostponedOrigin::Native { reference, context });
        Self { lhs, rhs, origin }
    }

    pub(crate) fn extend_roots(&self, m: &mut impl crate::core::Core, roots: &mut std::borrow::Cow<'_, [Expr]>) {
        let (lhs, rhs) = (m.st().sort(self.lhs), m.st().sort(self.rhs));
        roots.to_mut().extend([lhs, rhs]);
        if let PostponedOrigin::Native { context: Some(ctx), .. } = self.origin.as_ref() {
            roots.to_mut().extend([ctx.lhs, ctx.rhs]);
            let mut local = ctx.local;
            while let Some((prev, x)) = m.ctx_tail(local) {
                let decl = m.fdecl(x);
                roots.to_mut().push(decl.ty);
                roots.to_mut().extend(decl.val);
                local = prev;
            }
        }
    }
}

impl std::fmt::Debug for Postponed {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Postponed").field("lhs", &self.lhs).field("rhs", &self.rhs).finish_non_exhaustive()
    }
}

pub struct SmartUnfoldingSaved {
    enabled: bool,
    stashed: bool,
    held: Option<(Box<inst::Caches>, WhnfMemo)>,
}

/// The reduction state of one view of the constants (the declaration's, or the module's exported one,
/// `with_exported_lookup`): the caches, the definitional equality and instance synthesis state.
pub struct ViewState {
    caches: Box<inst::Caches>,
    syntactic: Box<inst::SyntacticCaches>,
    closed_let_to_have: FxHashMap<Expr, Expr>,
    whnf_memo: WhnfMemo,
    infer_memo: InferMemo,
    dq: defeq::DefEqState,
    config_stash: [Option<(Box<inst::Caches>, WhnfMemo)>; 8],
    synth: Box<synth::State>,
    xcands: xcands::XCands,
    /// Whether `synth`, `xcache` and `xcands` are a synthesis state, not the placeholder a view sharing another's
    /// keeps (`Meta::switch_view`).
    synthesis: bool,
}

/// What the view's reduction state depends on beyond its own caches' keys: the environment, its auxiliary
/// declarations, reducibility and entries, the caches' resets (`Meta::view_epoch`), and the settings whose changes
/// run on caches of their own.
type ViewStamp = (u64, usize, u64, u64, u64, u64, [bool; 6]);

/// How the engine sees the environment's constants: as the declaration does, as importers of the module do
/// (Lean's exported environment, for Lean code run in the public scope), or as the declaration does but with each
/// definition whose body is not exposed seen as its axiom (the native elaboration of an exposed body).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum View {
    Declaration,
    Exported,
    Public,
}

/// The view `Meta::enter_view` or `Meta::enter_public_view` left, its `exporting` and whether it was in a public
/// scope.
pub struct ViewSaved {
    view: View,
    exporting: bool,
    public_scope: bool,
}

/// How the engine's work for a Lean environment sees constants of the module that environment does not see as the
/// constant index has them (`Meta::replace_branch_view`): hidden (`None`), or as the earlier constant of the name at
/// its index position.
pub type BranchView = std::sync::Arc<rustc_hash::FxHashMap<Name, Option<u32>>>;

/// The selected constants and the auxiliary prefix at entry. Auxiliaries that native work introduces
/// inside this view are visible even when the view hides an installation of their name.
#[derive(Clone)]
pub struct BranchState {
    pub(crate) view: BranchView,
    pub(crate) aux_revision: u64,
}

pub struct Meta {
    /// The view in force.
    view: View,
    /// In the native elaboration of an exposed body (`enter_public_view`): `exporting` decides between the public
    /// view and the declaration's (`set_exporting`).
    in_public_scope: bool,
    /// Look constants up in the module's exported view (`view` is `View::Exported`).
    exported_lookup: bool,
    /// Each view's reduction state while another is in force, with the stamp it was valid at: a later switch to the
    /// view takes it up when the stamp still holds.
    stashed_views: [Option<(ViewStamp, Box<ViewState>)>; 3],
    /// Counts the resets of the reduction caches that no other part of `ViewStamp` shows.
    pub(crate) view_epoch: u64,
    pub st: Store,
    /// Empty stores used while a realization borrows the active term store, one per nesting depth.
    realization_stores: Vec<Store>,
    /// Recycled vacant `Env` placeholders of finished realizations (`fork_realization`), avoiding `mmap`/`munmap` per fork.
    realization_envs: Vec<Env>,
    /// Recycled memo tables of finished realizations (`fork_realization`), avoiding 1.15 MiB zeroed reallocations.
    realization_memos: Vec<RealizationMemos>,
    /// Membership tables of finished realizations, cleared, for the next one's (`fork_realization`).
    membership_pool: Vec<ctx::Membership>,
    pub env: Env,
    /// Changes to the environment's metadata and module views, including restored branches.
    pub(crate) environment_generation: u64,
    /// The changes of `environment_generation` that are changes of the branch view (`replace_branch_view`), which a
    /// Lean environment's own lookups do not read (`suspend_branch_view`).
    branch_view_changes: u64,
    /// Changes to the instance tables and other checkpointed metadata that come without a new generation (the
    /// scope's local instances, module views).
    pub(crate) entries_version: u64,
    /// The tables of the last environment checkpoint, with what they depend on.
    checkpoint_tables: std::cell::RefCell<Option<(realize::TablesKey, std::sync::Arc<realize::Tables>)>>,
    pub info: Info,
    /// The version of the reducibility statuses (`Reducibility::version`) the reduction and instance caches hold
    /// results for.
    caches_red: u64,
    pub fvars: Vec<FVarDecl>,
    pub ctx_nodes: Vec<CtxNode>,
    ctx_membership: ctx::Membership,
    /// Free variable translations by term and immutable receiving context.
    ctx_remaps: Option<Box<crate::env::TCache>>,
    /// Parent-delta trie of aliased-root mappings `(parent_kid, root, fvar, depth)`; index 0 is the empty map.
    ctx_remap_nodes: Vec<RemapNode>,
    /// O(1) transition table `(parent_kid, root, fvar) -> kid` for `ctx_remap_nodes`.
    ctx_remap_step: FxHashMap<(u32, u32, u32), u32>,
    /// Single mutable `root -> local_fvar` map synchronized to `active_remap_kid` via `active_remap_undo`.
    active_remap_kid: u32,
    active_remap_locals: FxHashMap<u32, u32>,
    active_remap_undo: Vec<(u32, Option<u32>)>,
    /// Per-context cached `(fvar_alias_ver, remap_key_id, lower_bound)` for `fvars_in_context`; `remap_key_id == 0` means no aliased roots in `ctx`.
    ctx_remap_ids: FxHashMap<u32, (u64, u32, u32)>,
    alias_events: Vec<(u64, AliasEvent)>,
    ctx_names: FxHashMap<u32, im::HashMap<Name, u32>>,
    /// Binder infos a context node gives its variable other than its declaration's (Lean's `LocalDecl.binderInfo`,
    /// which Lean code changes per context, `setBinderInfosD`), by node.
    ctx_bis: FxHashMap<u32, BI>,
    pub lctx: Ctx,
    pub mvars: Vec<MVarDecl>,
    pub(super) lazy_mvar_tys: LazyMVarTys,
    pub(super) eval_arena: eval::EvalArena,
    /// Lean's MetavarContext.userNames, including assigned metavariables.
    user_names: MVarNames,
    pub massign: Vec<Option<Expr>>,
    pub dassign: FxHashMap<u32, Delayed>,
    pub lmvars: Vec<LMVarDecl>,
    pub lassign: Vec<Option<Level>>,
    trail: Vec<Undo>,
    diagnostic_versions: diagnostic_state::Versions,
    /// Changes of declaration ownership in the append-only expression metavariable store.
    /// Each entry gives the first index and the declaration that owns the following range.
    tactic_owners: Vec<(u32, usize)>,
    pub postponed: PostponedList,
    pub(crate) reference: crate::syntax::Syntax,
    defeq_context: Option<DefEqContext>,
    pub depth: u32,
    /// Native depth scopes, with distinct identities even when no assignments separate sibling scopes.
    pub(crate) native_mctx_scopes: Vec<u64>,
    next_native_mctx_scope: u64,
    /// Lean's MetavarContext.levelAssignDepth. Levels introduced below this depth are read-only.
    pub level_assign_depth: u32,
    pub transparency: Transparency,
    /// Lean's `Meta.Config.etaStruct` as `.all` (on) or `.none` (off): structure eta in `whnf_core`'s recursor
    /// reduction and in `is_def_eq`.
    pub eta_struct: bool,
    /// Lean's `smartUnfolding` option: definitions with a `_sunfold` unfold through it.
    pub smart_unfolding: bool,
    /// Lean's `Meta.Config.zetaDelta`: whether `whnf` unfolds let-bound free variables; off, only those of
    /// `zeta_delta_set` (Lean's `zetaDeltaSet`) unfold.
    pub zeta_delta: bool,
    pub zeta_delta_set: FxHashSet<u32>,
    /// Purely syntactic caches independent of `eta_struct`, `zeta_delta`, `smart_unfolding`, `can_unfold`, and reducibility.
    pub(super) syntactic: Box<inst::SyntacticCaches>,
    pub(crate) closed_let_to_have: FxHashMap<Expr, Expr>,
    /// The caches of each `(eta_struct, zeta_delta, smart_unfolding)` setting (with empty `zeta_delta_set`,
    /// no custom `can_unfold`, and no zeta tracking) while another setting runs.
    config_stash: [Option<(Box<inst::Caches>, WhnfMemo)>; 8],
    /// Lean's `zetaDeltaFVarIds` under `trackZetaDelta`: the let variables `whnf` unfolded.
    zeta_tracked: Option<ZetaTracking>,
    next_zeta_tracking_id: u64,
    /// Whether the running `whnf` or `isDefEq` unfolded a let variable whose value has metavariables: its result
    /// then holds only while no assignment changes. Every cache keyed on metavariable-free terms must respect it, as
    /// a let variable reaches a later assignment through its value.
    whnf_let_mvar: bool,
    infer_dep_mvar: bool,
    infer_dep_alias: bool,
    pub(crate) reduction_diagnostics: diagnostics::Reduction,
    /// Inside match reduction below default transparency (Lean's `canUnfoldAtMatcher`).
    pub at_matcher: bool,
    /// Lean's `Meta.Context.customCanUnfoldPredicate?`: whether a definition may be unfolded, in place of the
    /// transparency's answer.
    pub can_unfold_custom: Option<CanUnfold>,
    /// The fresh names Lean's implementation of the engine's work so far would have drawn from Core's name generator
    /// (Lean code calling the engine advances its generator by those of the call). A native port of a Lean function
    /// reproduces the Lean state it touches besides its result (these names, caches, `zetaDeltaFVarIds`): equal
    /// results with a shifted name generator still change later Lean output.
    pub lean_fresh: u64,
    /// The metavariables the running `mk_binding_vars` binds, which `elimMVarDeps` leaves alone.
    mvars_to_abstract: Vec<u32>,
    pub cfg: defeq::Cfg,
    pub opts: Opts,
    /// The project's options, which every declaration starts from.
    pub project_opts: Opts,
    pub dq: defeq::DefEqState,
    pub k: crate::known::Known,
    /// Global instances, indexed by their discrimination tree keys.
    pub inst_trie: discr::InstTrie,
    /// Constants the elaborator must not see: the declaration being elaborated, `hidden_added` (the constants its
    /// command added), and by `is_hidden`'s rule the auxiliary constants Lean makes under its name.
    pub hidden: Option<Name>,
    pub hidden_added: Vec<Name>,
    /// The constants of the module that Lean code's environment the engine works for does not see as the constant
    /// index has them: bound in an environment it went back from (`SavedState.restore`), they are not found, or found
    /// as the earlier constant of the name that environment has, until it sees them again.
    branch_view: BranchView,
    branch_aux_revision: u64,
    /// Whether `branch_view` has any entry, read by every lookup.
    branch_viewing: bool,
    /// Instances instance search does not find: in a declaration replayed against its module, the instances the
    /// module declares from the declaration's position on (the corpus line's `laterInstances`).
    pub hidden_instances: rustc_hash::FxHashSet<Name>,
    /// The auxiliary declarations the current declaration's elaboration added, in order, which `find` returns
    /// ahead of the hidden stock constants of the same names until `reset`.
    pub aux: aux::AuxDecls,
    pub caches: Box<inst::Caches>,
    pub hb: Heartbeats,
    pub synth: Box<synth::State>,
    pub(crate) trace_journal: trace::Journal,
    /// The exponents `check_exponent` refused with a warning, in order, for the caller to log as Lean's
    /// `checkExponent` does (`take_refused_exponents`).
    refused_exponents: Vec<num_bigint::BigUint>,
    /// Namespaces whose scoped instances are active.
    pub active_ns: Vec<Name>,
    pub(crate) unification_hint_scope: crate::info::UnificationHintScopes,
    hint_index: unification_hint::Index,
    pub(crate) hint_overlay: Option<Arc<unification_hint::Overlay>>,
    /// `attribute [local instance]` constants, and erased instances.
    pub local_insts: Vec<(Name, crate::record::InstancePriority)>,
    pub local: localinst::LocalInsts,
    pub erased_insts: Vec<Name>,
    pub fresh: u64,
    /// The base trail length of the last `goto`, and the chain of snapshots the state is made of (root first, as
    /// `goto` replayed them or `adopt_snapshot` took them), each with the trail length right after it; levels are
    /// dropped when the trail is restored below them.
    snap_path: (usize, Vec<(Snap, usize)>),
    /// The held points the trail keeps, by their trail length: when a restore leaves one, it becomes a branch.
    points: Vec<(usize, std::sync::Weak<Point>)>,
    /// The metavariables and universe metavariables a restore undid: made after its save point.
    pub undone: (Undone, Undone),
    /// Changes whenever an assignment is made or undone (not when one is replaced by an equivalent one).
    assign_epoch: u64,
    /// Value of `assign_epoch` at the most recent universe-level metavariable change (assign, undo, reset, adopt).
    last_lassign_change: u64,
    /// Identity of the current metavariable state (parallel to `trail`, length `trail.len() + 1`):
    /// every state-changing trail push gets a fresh monotonic ID, and restoring the trail restores
    /// the exact prior state ID so caches survive failed speculative checkpoints.
    state_ids: Vec<u64>,
    next_state_id: u64,
    /// Results of `instantiate_mvars` by term, with the assignment and undo epochs they were computed in.
    imv_memo: memo::ImvMemo,
    /// Changes on every change of the assignments other than a new assignment: undoing, overwriting, or a
    /// change from outside. Between two values of `undo_epoch` assignments only grow.
    pub undo_epoch: u64,
    /// The trail lengths undoing went down to, each with the `undo_epoch` it began: increasing in both, an entry kept
    /// only while no later one went lower. Below the first entry past a saved state's epoch (or its own trail
    /// length), the trail is as it was when the state was saved.
    undo_floors: Vec<(u64, usize)>,
    /// Terms that `instantiate_mvars` returned or built, which are instantiated as of their epoch.
    /// Results of `whnf` of terms with metavariables by (term, transparency), valid in their epoch.
    whnf_memo: WhnfMemo,
    /// Results of `infer` for terms with free variables or metavariables, valid in their epoch.
    infer_memo: InferMemo,
    /// Recycled memo buffers for scoped cache switches (`enter_zeta_delta`, `enter_can_unfold`, etc.)
    /// so nested/repeated switches reuse memory in place instead of allocating fresh 384 KiB slices.
    free_whnf_memos: Vec<WhnfMemo>,
    free_custom_caches: Vec<Box<inst::Caches>>,
    free_infer_memos: Vec<InferMemo>,
    pub trace_tc: bool,
    pub trace_defeq: bool,
    pub trace_tc_stats: bool,
    pub defeq_depth: usize,
    /// Lean's `currRecDepth` of the engine's `isDefEq` and `inferType` (`withIncRecDepth`).
    pub(crate) recursion_depth: crate::core::RecursionDepth,
    /// Whether to record the metavariables whose assignment, delayed assignment or kind changes, and
    /// the level metavariables whose assignment changes, in `dirty_m` and `dirty_l`.
    pub track: bool,
    pub dirty_m: Vec<u32>,
    pub dirty_l: Vec<u32>,
    /// Instance answers shared across declarations.
    pub xcache: xcache::XCache,
    /// The environment's modules, for per-module environments (`enter_module`).
    pub modules: Option<crate::modules::Modules>,
    /// The kernel declarations are checked with, when a run has one (a file build does).
    pub kernel: Option<crate::kernel::worker::BuildKernel>,
    /// The kernels of the import roots of the module's running programs, and what they are made from.
    pub root_kernels: realize::RootKernels,
    /// The constants the current module added that the kernel has not declared yet (it checks them at the module's
    /// end, or before the module's next inductive block).
    pub kernel_pending: crate::shared::Shared<Vec<Name>>,
    /// Sections queued to the zygote's current base kernel worker since its image was loaded (in replay order),
    /// with whether each came from the user cache store. Keep only the module index alongside the section:
    /// the artifact table supplies its name, direct import hashes and visible partial axioms on replay.
    pub(crate) kernel_replayed: Vec<(u32, crate::kernel::worker::SectionAt, bool)>,
    /// Delta kernel sections after the session's frozen snapshot that a forked lane replays on connect.
    pub(crate) kernel_lane_extra: Vec<(crate::kernel::worker::NativeModule, crate::kernel::worker::SectionAt, bool)>,
    /// Workspace kernel sections (`>= dep_end`) deferred from the zygote's kernel worker until `0..dep_end` is captured.
    pub(crate) kernel_deferred: Vec<(u32, crate::kernel::worker::SectionAt, bool)>,
    /// Dependency module indices whose kernel section was already preinstalled into the zygote's kernel worker.
    pub(crate) kernel_preinstalled: rustc_hash::FxHashSet<u32>,
    /// Workspace module indices preinstalled from a cached workspace-prefix kernel image.
    pub(crate) ws_kernel_preinstalled: rustc_hash::FxHashSet<u32>,
    /// The records `add_entry` added since each open overlay (`Core::enter_entries`) began, innermost last, each with
    /// its layer: what the native run itself added, which stays when the overlay's entries go.
    pub overlay_entries: Vec<Vec<(crate::record::RecordLayer, crate::record::Record)>>,
    /// Top-level simp-only overlay state, lazily promoted on any non-overlay mutation.
    pub(crate) simp_only_overlay: Option<localinst::SimpOnlyOverlay>,
    /// The environment layer of the records taken now, and whether the layer has taken one.
    pub record_layer: crate::record::RecordLayer,
    pub layer_used: bool,
    /// The records taken in force since a Lean environment layer first took one at each overlay depth, to take
    /// them out again when Lean code drops that layer (`layers`).
    pub entry_journals: crate::shared::Shared<Vec<layers::EntryJournal>>,
    /// The modules the current declaration sees, all when none.
    pub visible: Option<crate::modules::ModuleSet>,
    /// The modules whose constants the current declaration finds: `visible`'s, except in an environment after import
    /// (`importEnv?`), which has the current module's constants its own lineage added (the constant index from
    /// `import_revision`) and none of the module's entries.
    pub visible_constants: Option<crate::modules::ModuleSet>,
    /// The constant index right after the current module's imports (`enter_module`): its revision and length; before
    /// a module, every constant is an import.
    import_revision: Option<(usize, usize)>,
    /// The modules the current module's environment has, all when none (`Modules::loaded`).
    pub loaded: Option<crate::modules::ModuleSet>,
    /// Effective `import all` modules, in environment order, excluding the current module.
    pub import_all_modules: Vec<Name>,
    /// Lean's `env.isExporting`: elaboration in the public scope of a `module` file sees the public environment
    /// (only constants and instances its public imports export).
    pub exporting: bool,
    /// The position of each module in the current module's import order (`Modules::import_rank`): the order its
    /// imported instances entered Lean's instance tree.
    pub import_rank: std::sync::Arc<[u32]>,
    /// True when the last `enter_module_for_restore` skipped full elaboration view setup (`set_instance_view`, `initialize_instance_view`, `import_rank`).
    pub(crate) restore_view_only: bool,
    /// Whether elaboration asked for a kernel check or query the build has no kernel for, since it was last cleared.
    pub(crate) kernel_missed: bool,
    /// Instance candidates shared across declarations.
    pub xcands: xcands::XCands,
    pub lasting: lasting::Lasting,
    /// The newest free variable of terms, for instantiating delayed assignments.
    pub fvbound: fvbound::FvBound,
    pub(crate) lazy_lets: FxHashMap<u32, (Expr, usize, usize)>,
    pub(crate) lazy_let_xs: Vec<Expr>,
    /// Exact memo tables lent to traversals.
    pub memo_pool: mpool::MemoPool,
    /// The constants this declaration has looked up, with all their prefixes: what anything it stores for
    /// other declarations may depend on.
    found: Found,
    /// Direct-mapped hits for the current declaration's dependency set.
    recent_finds: Box<[std::cell::Cell<Name>; 1024]>,
    /// 1024-slot cache for `seen_form_with_kind::<false>`: `(name, gen, packed_result)`.
    /// Validated in O(1) against `(env.revision, env.len, env.kernel_only_len, modules.seen_stamp, visible_id, view_flags)`.
    pub(super) seen_cache_stamp: std::cell::Cell<(usize, usize, usize, u64, u64, u8)>,
    pub(super) seen_cache_gen: std::cell::Cell<u8>,
    pub(super) seen_cache: Box<[std::cell::Cell<u64>; 4096]>,
    /// While positive, an instance search is running; `searched_hidden` notes a lookup of the hidden target in it.
    pub searching: u32,
    pub searched_hidden: std::cell::Cell<bool>,
    /// The number of names right after the environment and elaboration data were loaded.
    pub data_names: u32,
    pub(crate) environment_limit: usize,
    realization_parent: Option<realize::Parent>,
    /// The declaration's terms stay when it ends: proof states kept of it are made of them (`elab::steps`).
    pub(crate) keep_scratch: bool,
}

pub type Found = Arc<std::cell::RefCell<FoundSet>>;

/// What a lookup of a name finds ([`Meta::resolve`]), decided without decoding a constant: an auxiliary declaration of
/// the current declaration, or the `i`-th constant of the index, whole or in its axiom form.
#[derive(Clone, Copy, Debug)]
pub enum Resolved<'a> {
    Aux(&'a crate::env::Const),
    Indexed { i: usize, axiom: bool },
}

/// The revisions of the engine state a lookup in a Lean environment reads: of the constant index's branch, of the
/// visibility settings and the module views (`environment_generation`, but for changes of the branch view, which such
/// a lookup suspends), of the auxiliary declarations, and the export level of lookups.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct FindRevision {
    index: usize,
    generation: u64,
    aux: u64,
    view: View,
}

/// Looked-up constants and their prefixes, shared by cached results of the declaration.
#[derive(Default)]
pub struct FoundSet {
    pub names: rustc_hash::FxHashSet<Name>,
    /// Whether the declaration read one of its own auxiliary declarations: its shared results may depend on
    /// them, and later declarations see the stock constants instead.
    pub aux: bool,
}

impl FoundSet {
    pub fn contains(&self, n: Name) -> bool {
        self.names.contains(&n)
    }
}

impl Meta {
    /// Lean's `withIncRecDepth`: `f` one level deeper, or the `maxRecDepth` error at the limit.
    #[inline]
    pub fn with_inc_rec_depth<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.recursion_depth.enter(self.opts.max_rec_depth)?;
        let r = f(self);
        self.recursion_depth.current -= 1;
        r
    }

    pub fn new(mut st: Store, env: Env, info: Info) -> Meta {
        let k = crate::known::Known::new(&mut st.names);
        Self::with_known(st, env, info, k)
    }

    fn with_known(st: Store, env: Env, info: Info, k: crate::known::Known) -> Meta {
        Self::with_known_memos(st, env, info, k, None, false)
    }

    pub(super) fn with_known_memos(
        st: Store, env: Env, info: Info, k: crate::known::Known,
        memos: Option<RealizationMemos>, vacant: bool,
    ) -> Meta {
        let (imv_memo, assign_epoch, undo_epoch, whnf_memo, infer_memo) = if vacant {
            (
                memo::ImvMemo::new(),
                1,
                1,
                empty_whnf_memo(),
                empty_infer_memo(),
            )
        } else if let Some(mut memos) = memos {
            memos.whnf_memo.clear();
            memos.infer_memo.clear();
            let (assign_epoch, undo_epoch) = if memos.assign_epoch < u64::MAX - 1 && memos.undo_epoch < u64::MAX - 1 {
                (memos.assign_epoch + 1, memos.undo_epoch + 1)
            } else {
                (1, 1)
            };
            memos.imv_memo.clear(assign_epoch, undo_epoch);
            (memos.imv_memo, assign_epoch, undo_epoch, memos.whnf_memo, memos.infer_memo)
        } else {
            (
                memo::ImvMemo::new(),
                1,
                1,
                empty_whnf_memo(),
                empty_infer_memo(),
            )
        };
        let caches_red = info.red.version();
        let mut m = Meta {
            exported_lookup: false,
            view: View::Declaration,
            in_public_scope: false,
            stashed_views: [None, None, None],
            view_epoch: 0,
            st,
            realization_stores: Vec::new(),
            realization_envs: Vec::new(),
            realization_memos: Vec::new(),
            membership_pool: Vec::new(),
            env,
            caches_red,
            info,
            fvars: vec![FVarDecl {
                name: Name::ANON,
                ty: Expr(0),
                val: None,
                bi: BI::Default,
                nondep: false,
                home: Ctx(0),
                inst: false,
                kind: LocalKind::Default,
            }],
            ctx_nodes: vec![CtxNode { fvar: 0, name: Name::ANON, prev: Ctx(0), len: 0, last_inst: Ctx(0), run: Ctx(0), jump: Ctx(0), max_root: 0 }],
            ctx_membership: Default::default(),
            ctx_remaps: None,
            ctx_remap_nodes: vec![RemapNode { parent: 0, root: 0, fvar: 0, depth: 0 }],
            ctx_remap_step: FxHashMap::default(),
            active_remap_kid: 0,
            active_remap_locals: FxHashMap::default(),
            active_remap_undo: Vec::new(),
            ctx_remap_ids: FxHashMap::default(),
            alias_events: Vec::new(),
            ctx_names: Default::default(),
            ctx_bis: Default::default(),
            lctx: Ctx(0),
            mvars: Vec::new(),
            lazy_mvar_tys: LazyMVarTys::default(),
            eval_arena: eval::EvalArena::default(),
            user_names: Default::default(),
            massign: Vec::new(),
            dassign: FxHashMap::default(),
            lmvars: Vec::new(),
            lassign: Vec::new(),
            trail: Vec::new(),
            diagnostic_versions: Default::default(),
            tactic_owners: Vec::new(),
            postponed: PostponedList::default(),
            reference: crate::syntax::Syntax::missing(),
            defeq_context: None,
            depth: 0,
            native_mctx_scopes: Vec::new(),
            next_native_mctx_scope: 0,
            level_assign_depth: 0,
            transparency: Transparency::Default,
            eta_struct: true,
            smart_unfolding: true,
            zeta_delta: true,
            zeta_delta_set: FxHashSet::default(),
            syntactic: Box::default(),
            closed_let_to_have: FxHashMap::default(),
            config_stash: [const { None }; 8],
            zeta_tracked: None,
            next_zeta_tracking_id: 0,
            whnf_let_mvar: false,
            infer_dep_mvar: false,
            infer_dep_alias: false,
            reduction_diagnostics: Default::default(),
            at_matcher: false,
            can_unfold_custom: None,
            lean_fresh: 0,
            mvars_to_abstract: Vec::new(),
            cfg: defeq::Cfg::default(),
            opts: Opts::default(),
            project_opts: Opts::default(),
            dq: defeq::DefEqState::default(),
            k,
            inst_trie: discr::InstTrie::new(),
            hidden: None,
            hidden_added: Vec::new(),
            branch_view: BranchView::default(),
            branch_aux_revision: 0,
            branch_viewing: false,
            hidden_instances: Default::default(),
            aux: aux::AuxDecls::default(),
            caches: Default::default(),
            hb: Heartbeats::default(),
            synth: Default::default(),
            trace_journal: Default::default(),
            refused_exponents: Vec::new(),
            active_ns: Vec::new(),
            unification_hint_scope: Default::default(),
            hint_index: Default::default(),
            hint_overlay: None,
            local_insts: Vec::new(),
            local: localinst::LocalInsts::default(),
            erased_insts: Vec::new(),
            fresh: 0,
            snap_path: (0, Vec::new()),
            points: Vec::new(),
            undone: Default::default(),
            assign_epoch,
            last_lassign_change: assign_epoch,
            state_ids: vec![1],
            next_state_id: 1,
            // These integer tables also use epoch zero for empty entries.
            imv_memo,
            undo_epoch,
            undo_floors: Vec::new(),
            whnf_memo,
            infer_memo,
            free_whnf_memos: Vec::new(),
            free_custom_caches: Vec::new(),
            free_infer_memos: Vec::new(),
            trace_tc: TRACE_FLAGS.0,
            trace_defeq: TRACE_FLAGS.1,
            trace_tc_stats: TRACE_FLAGS.2,
            defeq_depth: 0,
            recursion_depth: Default::default(),
            track: false,
            dirty_m: Vec::new(),
            dirty_l: Vec::new(),
            xcache: xcache::XCache::with_red_version(caches_red),
            environment_generation: 0,
            branch_view_changes: 0,
            entries_version: 0,
            checkpoint_tables: Default::default(),
            modules: None,
            kernel: None,
            root_kernels: Default::default(),
            kernel_pending: Default::default(),
            kernel_replayed: Vec::new(),
            kernel_lane_extra: Vec::new(),
            kernel_deferred: Vec::new(),
            kernel_preinstalled: Default::default(),
            ws_kernel_preinstalled: Default::default(),
            overlay_entries: Vec::new(),
            simp_only_overlay: None,
            record_layer: crate::record::MODULE_LAYER,
            layer_used: false,
            entry_journals: Default::default(),
            visible: None,
            visible_constants: None,
            import_revision: None,
            loaded: None,
            import_all_modules: Vec::new(),
            exporting: true,
            import_rank: std::sync::Arc::from([]),
            restore_view_only: false,
            kernel_missed: false,
            xcands: xcands::XCands::default(),
            lasting: lasting::Lasting::default(),
            fvbound: fvbound::FvBound::default(),
            lazy_lets: FxHashMap::default(),
            lazy_let_xs: Vec::new(),
            memo_pool: mpool::MemoPool::default(),
            found: Default::default(),
            recent_finds: vec![std::cell::Cell::new(Name::ANON); 1024].into_boxed_slice().try_into().unwrap(),
            seen_cache_stamp: std::cell::Cell::new((usize::MAX, 0, 0, 0, 0, 0)),
            seen_cache_gen: std::cell::Cell::new(0),
            seen_cache: vec![std::cell::Cell::new(0); 4096].into_boxed_slice().try_into().unwrap(),
            searching: 0,
            searched_hidden: Default::default(),
            environment_limit: usize::MAX,
            realization_parent: None,
            keep_scratch: false,
            data_names: 0,
        };
        m.st.set_checkpoint();
        m
    }

    /// Forget everything about the previous declaration.
    pub fn reset(&mut self) {
        self.checkpoint_tables.take();
        self.lasting_persist();
        self.reduction_diagnostics = Default::default();
        self.aux.clear();
        self.opts = self.project_opts;
        self.fvars.truncate(1);
        if self.fvars.capacity() > 1 << 16 { self.fvars.shrink_to_fit(); }
        self.st.clear_fvar_aliases();
        self.ctx_nodes.truncate(1);
        if self.ctx_nodes.capacity() > 1 << 16 { self.ctx_nodes.shrink_to_fit(); }
        self.clear_ctx_membership();
        crate::shared::clear_map(&mut self.ctx_names);
        crate::shared::clear_map(&mut self.ctx_bis);
        self.lctx = Ctx(0);
        crate::shared::clear_vec(&mut self.mvars);
        self.lazy_mvar_tys.clear();
        self.eval_arena.clear();
        self.user_names = Default::default();
        crate::shared::clear_vec(&mut self.massign);
        crate::shared::clear_map(&mut self.dassign);
        crate::shared::clear_vec(&mut self.lmvars);
        crate::shared::clear_vec(&mut self.lassign);
        self.last_lassign_change = self.assign_epoch + 1;
        crate::shared::clear_vec(&mut self.trail);
        crate::shared::clear_vec(&mut self.state_ids);
        self.next_state_id += 1;
        self.state_ids.push(self.next_state_id);
        self.diagnostic_versions = Default::default();
        self.tactic_owners.clear();
        self.points.clear();
        self.undone.0.reset();
        self.undone.1.reset();
        self.snap_path.1.clear();
        self.assign_epoch += 1;
        self.undo_epoch += 1;
        self.undo_floors.clear();
        self.undo_floors.push((self.undo_epoch, 0));
        self.postponed.clear();
        self.depth = 0;
        self.native_mctx_scopes.clear();
        self.level_assign_depth = 0;
        self.transparency = Transparency::Default;
        self.cfg = defeq::Cfg::default();
        crate::shared::clear_map(&mut self.dq.transient);
        crate::shared::clear_map(&mut self.dq.fun_info);
        self.caches.clear();
        self.free_custom_caches.clear();
        self.syntactic.clear();
        crate::shared::clear_map(&mut self.closed_let_to_have);
        // The memos are by term, and the declaration's terms go.
        self.whnf_memo.clear();
        self.infer_memo.clear();
        self.imv_memo.clear(self.assign_epoch, self.undo_epoch);
        self.view_epoch += 1;
        self.stashed_views = [None, None, None];
        self.zeta_delta = true;
        self.zeta_delta_set.clear();
        self.config_stash = [const { None }; 8];
        self.zeta_tracked = None;
        *self.synth = synth::State::default();
        self.found = Default::default();
        for slot in self.recent_finds.iter() { slot.set(Name::ANON); }
        self.fvbound.clear();
        self.lazy_lets.clear();
        self.lazy_let_xs.clear();
        if !self.keep_scratch {
            self.st.ex.rewind();
            self.st.lv.rewind();
        }
    }

    /// `reset` of a declaration's settings only, its terms, contexts and metavariables kept (a declaration of a
    /// command Lean code has the engine elaborate, whose caller holds terms of the engine's).
    pub fn reset_settings(&mut self) {
        self.enter_tactic_scope();
        self.checkpoint_tables.take();
        self.opts = self.project_opts;
        self.lctx = Ctx(0);
        self.postponed.clear();
        self.depth = 0;
        self.native_mctx_scopes.clear();
        self.level_assign_depth = 0;
        self.transparency = Transparency::Default;
        self.cfg = defeq::Cfg::default();
        self.zeta_delta = true;
        self.zeta_delta_set.clear();
        self.config_stash = [const { None }; 8];
        self.zeta_tracked = None;
        *self.synth = synth::State::default();
    }

    /// Save a suspended caller's per-declaration settings before a forwarded command runs `reset_settings`.
    pub(crate) fn save_command_settings(&mut self) -> SavedCommandSettings {
        self.clear_config_stash();
        SavedCommandSettings {
            opts: self.opts,
            lctx: self.lctx,
            postponed: std::mem::take(&mut self.postponed),
            depth: self.depth,
            native_mctx_scopes: std::mem::take(&mut self.native_mctx_scopes),
            level_assign_depth: self.level_assign_depth,
            transparency: self.transparency,
            cfg: self.cfg,
            zeta_delta: self.zeta_delta,
            zeta_delta_set: std::mem::take(&mut self.zeta_delta_set),
            zeta_tracked: self.zeta_tracked.take(),
            synth_pending_depth: self.synth.pending_depth,
        }
    }

    /// Restore the caller's settings saved by [`Self::save_command_settings`].
    pub(crate) fn restore_command_settings(&mut self, saved: SavedCommandSettings) {
        let prev_cache = self.cache_settings();
        self.opts = saved.opts;
        self.lctx = saved.lctx;
        self.postponed = saved.postponed;
        self.depth = saved.depth;
        self.native_mctx_scopes = saved.native_mctx_scopes;
        self.level_assign_depth = saved.level_assign_depth;
        self.transparency = saved.transparency;
        self.cfg = saved.cfg;
        self.zeta_delta = saved.zeta_delta;
        self.zeta_delta_set = saved.zeta_delta_set;
        self.zeta_tracked = saved.zeta_tracked;
        self.synth.pending_depth = saved.synth_pending_depth;
        self.clear_config_stash();
        if self.cache_settings() != prev_cache || self.cache_settings().is_none() {
            self.caches.clear();
            crate::shared::clear_map(&mut self.dq.transient);
            self.whnf_memo.clear();
            self.infer_memo.clear();
        }
    }

    // Constants.

    /// Drop provisional declarations. A term naming one can refer to a different binding after the rollback.
    pub(crate) fn truncate_aux(&mut self, len: usize) {
        if len == self.aux.len() {
            return;
        }
        self.aux.truncate(len);
        self.clear_aux_dependent_caches();
    }

    /// Infer the type after a successful kernel check, under its checked
    /// constants. Cached types and reductions belong to one installation.
    pub(crate) fn infer_checked(&mut self, e: Expr, axioms: &[crate::env::Const]) -> R<Expr> {
        if !axioms.is_empty() {
            return self.with_provisional_consts(axioms, |m| m.infer(e));
        }
        if !self.branch_viewing { return self.infer(e); }
        self.clear_aux_dependent_caches();
        let result = self.infer(e);
        self.clear_aux_dependent_caches();
        result
    }

    /// Make unpublished declarations visible for `run` without adding them to the module or the kernel.
    pub(crate) fn with_provisional_consts<T>(&mut self, consts: &[crate::env::Const], run: impl FnOnce(&mut Self) -> T) -> T {
        let len = self.aux.len();
        for c in consts {
            self.aux.push(c.clone(), crate::modules::Exported::AsIs);
        }
        self.clear_aux_dependent_caches();
        let result = run(self);
        self.truncate_aux(len);
        result
    }

    fn clear_aux_dependent_caches(&mut self) {
        self.view_epoch += 1;
        self.caches.clear();
        self.free_custom_caches.clear();
        self.syntactic.clear();
        crate::shared::clear_map(&mut self.closed_let_to_have);
        self.whnf_memo.clear();
        self.infer_memo.clear();
        self.config_stash = [const { None }; 8];
        crate::shared::clear_map(&mut self.dq.transient);
        crate::shared::clear_map(&mut self.dq.fun_info);
        self.synth.clear_answers();
        self.synth.clear_scope_caches();
    }

    /// A constant visible to the elaborator.
    pub fn find(&self, n: Name) -> Option<&crate::env::Const> {
        self.find_in::<false>(n)
    }

    /// Whether `find(n)` would return `Some(_)`, noting the lookup as `find` does, without decoding the constant.
    pub fn contains(&self, n: Name) -> bool {
        self.resolve(n).is_some()
    }

    pub(crate) fn find_kernel(&self, n: Name) -> Option<&crate::env::Const> {
        self.find_in::<true>(n)
    }

    /// Whether `find_kernel(n)` would return `Some(_)`, without decoding the constant or noting the lookup.
    pub(crate) fn contains_kernel(&self, n: Name) -> bool {
        if self.branch_viewing && let Some(&seen) = self.branch_view.get(&n) {
            if let Some(entry) = self.branch_aux(n) {
                return entry.get(self.exported_lookup).is_some();
            }
            return seen.is_some();
        }
        if !self.aux.is_empty() && let Some(entry) = self.aux.entry(n) {
            return entry.get(self.exported_lookup).is_some();
        }
        !self.is_hidden(n) && self.seen_form::<true>(n).is_some()
    }

    /// What [`Meta::find`] of `n` finds, decided without decoding it, noting the lookup as `find` does.
    pub fn resolve(&self, n: Name) -> Option<Resolved<'_>> {
        self.resolve_in::<false>(n)
    }

    /// What [`Meta::find_kernel`] of `n` finds, as [`Meta::resolve`].
    pub fn resolve_kernel(&self, n: Name) -> Option<Resolved<'_>> {
        self.resolve_in::<true>(n)
    }

    /// The constant a resolution found.
    #[inline]
    pub fn materialize<'a>(&'a self, r: Resolved<'a>) -> &'a crate::env::Const {
        match r {
            Resolved::Aux(c) => c,
            Resolved::Indexed { i, axiom } => self.materialized(i, axiom),
        }
    }

    fn find_in<const KERNEL: bool>(&self, n: Name) -> Option<&crate::env::Const> {
        let r = self.resolve_in::<KERNEL>(n)?;
        Some(self.materialize(r))
    }

    /// The one lookup of a name behind `find`, `contains` and `resolve`: the branch view, the current declaration's
    /// auxiliary declarations, the hidden target, then the constant index as the declaration sees it.
    fn resolve_in<const KERNEL: bool>(&self, n: Name) -> Option<Resolved<'_>> {
        if self.branch_viewing && let Some(&seen) = self.branch_view.get(&n) {
            if let Some(entry) = self.branch_aux(n) {
                return self.find_aux(entry).map(Resolved::Aux);
            }
            if self.searching > 0 {
                self.searched_hidden.set(true);
            }
            return seen.map(|i| i as usize).filter(|&i| KERNEL || !self.is_kernel_only(i))
                .map(|i| Resolved::Indexed { i, axiom: false });
        }
        if !self.aux.is_empty()
            && let Some(entry) = self.aux.entry(n)
        {
            return self.find_aux(entry).map(Resolved::Aux);
        }
        if self.is_hidden(n) {
            if self.searching > 0 {
                self.searched_hidden.set(true);
            }
            return None;
        }
        let (i, axiom) = self.seen_form::<KERNEL>(n)?;
        self.note_find(n);
        Some(Resolved::Indexed { i, axiom })
    }

    #[inline(always)]
    fn note_find(&self, n: Name) {
        let slot = &self.recent_finds[(n.0.wrapping_mul(0x9E37_79B9) >> 22) as usize];
        if slot.get() != n {
            slot.set(n);
            self.note_find_miss(n);
        }
    }

    #[cold]
    #[inline(never)]
    fn note_find_miss(&self, n: Name) {
        let mut found = self.found.borrow_mut();
        let mut x = n;
        while x != Name::ANON && found.names.insert(x) {
            x = self.st.names.prefix(x);
        }
    }

    /// The visible constant's [`crate::env::Kind::tag`], noting the lookup as [`Meta::find`] does without decoding or
    /// touching `Env::at` when cached.
    #[inline]
    pub fn const_kind_tag(&self, n: Name) -> Option<u8> {
        if self.branch_viewing && let Some(&seen) = self.branch_view.get(&n) {
            if let Some(entry) = self.branch_aux(n) {
                return self.find_aux(entry).map(|c| c.kind.tag());
            }
            if self.searching > 0 {
                self.searched_hidden.set(true);
            }
            return seen.map(|i| i as usize).filter(|&i| !self.is_kernel_only(i))
                .map(|i| self.env.kind_tag(&self.st, i));
        }
        if !self.aux.is_empty() && let Some(entry) = self.aux.entry(n) {
            return self.find_aux(entry).map(|c| c.kind.tag());
        }
        if self.is_hidden(n) {
            if self.searching > 0 {
                self.searched_hidden.set(true);
            }
            return None;
        }
        let (_, tag, _) = self.seen_form_with_kind::<false>(n)?;
        self.note_find(n);
        Some(tag)
    }
    /// Whether [`Meta::find`] of `n` reads only the constant index and the module views: `n` is a constant of an
    /// imported module, neither hidden nor shadowed by an auxiliary declaration.
    pub fn finds_imported(&self, n: Name) -> bool {
        self.aux.entry(n).is_none() && !self.is_hidden(n)
            && self.modules.as_ref().zip(self.env.index_of(n)).is_some_and(|(ms, i)| Some(ms.of_const(i)) != ms.current)
    }
    /// What [`Meta::find`] of a constant [`Meta::finds_imported`] depends on besides it: the declaration's record of
    /// the constants it looked up, which `find` extends, and [`FindRevision`].
    pub fn find_revision(&self) -> (&Found, FindRevision) {
        let generation = self.environment_generation - self.branch_view_changes;
        (&self.found, FindRevision { index: self.env.revision(), generation, aux: self.aux.revision(), view: self.view })
    }
    /// `find` of an auxiliary declaration of the current declaration; out of line, so that `find` stays small where
    /// every caller inlines it.
    #[inline(never)]
    fn find_aux<'a>(&self, entry: &'a aux::Entry) -> Option<&'a crate::env::Const> {
        // A result that read it must not be shared: later declarations see the stock constant.
        if self.searching > 0 {
            self.searched_hidden.set(true);
        }
        self.found.borrow_mut().aux = true;
        entry.get(self.exported_lookup)
    }
    /// The hidden constants: the target, then the constants its command added (`set_hidden`'s list).
    pub fn hidden_names(&self) -> impl Iterator<Item = Name> + '_ {
        self.hidden.into_iter().chain(self.hidden_added.iter().copied())
    }
    /// Whether the environment of the Lean code the engine works for does not see the module's constant `n` as the
    /// constant index has it (it sees none of the name, or an earlier one).
    #[inline]
    pub fn branch_hides(&self, n: Name) -> bool {
        self.branch_viewing && self.branch_view.contains_key(&n)
    }
    pub(crate) fn branch_installation(&self, n: Name) -> Option<u32> {
        match self.branch_view.get(&n) {
            Some(&view) if self.branch_viewing => view,
            _ => self.env.index_of(n).map(|i| i as u32),
        }
    }
    /// Lookups as the constant index has them until `resume_branch_view`, for a Lean environment's own lookups: whether
    /// the view applied.
    pub fn suspend_branch_view(&mut self) -> bool {
        std::mem::replace(&mut self.branch_viewing, false)
    }
    pub fn resume_branch_view(&mut self, viewing: bool) {
        self.branch_viewing = viewing;
    }
    /// `sees_name` in the view of the Lean code the engine works for (`branch_view`).
    pub fn sees_name_in_view(&self, n: Name) -> bool {
        match self.branch_view.get(&n) {
            Some(seen) if self.branch_viewing => seen.is_some(),
            _ => self.sees_name(n),
        }
    }
    /// Work for Lean code with view `view` from now on; the view before. What the engine found and cached under
    /// another view is stale.
    pub fn replace_branch_view(&mut self, view: BranchView) -> BranchState {
        let mut saved = BranchState { view, aux_revision: self.aux.revision() };
        self.swap_branch_view(&mut saved);
        saved
    }

    /// Refresh the calling branch after a nested frame adds constants to its environment. Provisional
    /// declarations made by this branch still count as its own.
    pub(crate) fn xcache_stored(&self) -> u64 { self.xcache.stored }
    pub(crate) fn xcache_keep_stored_by(&mut self, stored: u64) { self.xcache.keep_stored_by(stored); }
    pub(crate) fn refresh_branch_view(&mut self, view: BranchView) {
        let mut saved = BranchState { view, aux_revision: self.branch_aux_revision };
        self.swap_branch_view(&mut saved);
    }

    pub fn swap_branch_view(&mut self, saved: &mut BranchState) {
        let changed = !std::sync::Arc::ptr_eq(&saved.view, &self.branch_view) && saved.view != self.branch_view;
        if changed || (!saved.view.is_empty() && saved.aux_revision != self.branch_aux_revision) {
            self.environment_generation += 1;
            self.branch_view_changes += 1;
            self.synth.clear_answers();
            self.synth.clear_scope_caches();
        }
        self.branch_viewing = !saved.view.is_empty();
        std::mem::swap(&mut self.branch_view, &mut saved.view);
        std::mem::swap(&mut self.branch_aux_revision, &mut saved.aux_revision);
    }

    pub(crate) fn select_kernel_branch(&mut self) {
        if let Some(kernel) = &mut self.kernel {
            kernel.select_branch(&self.st, &self.env, self.branch_viewing.then_some(&self.branch_view));
        }
    }

    fn branch_aux(&self, n: Name) -> Option<&aux::Entry> {
        self.aux.entry(n).filter(|entry| entry.revision > self.branch_aux_revision)
    }
    /// The view sees the constant index's constant `n`: the work added it.
    pub fn branch_take_up(&mut self, n: Name) {
        if self.branch_hides(n) {
            std::sync::Arc::make_mut(&mut self.branch_view).remove(&n);
            self.branch_viewing = !self.branch_view.is_empty();
            self.environment_generation += 1;
            self.branch_view_changes += 1;
        }
    }
    pub(crate) fn set_hidden_names(&mut self, hidden: &[Name]) {
        let head = hidden.first().copied();
        let rest = hidden.get(1..).unwrap_or_default();
        if self.hidden != head || self.hidden_added != rest {
            self.environment_generation += 1;
            self.hidden = head;
            self.hidden_added.clear();
            self.hidden_added.extend_from_slice(rest);
        }
    }
    /// The auxiliary declaration of the current declaration named `n`, without `find`'s bookkeeping; a later one
    /// supersedes an earlier (the axiom a recursive function is while its definition is made).
    pub fn aux_const(&self, n: Name) -> Option<&crate::env::Const> {
        let entry = if self.branch_hides(n) { self.branch_aux(n) } else { self.aux.entry(n) };
        entry?.get(self.exported_lookup)
    }
    /// Whether `n` is the declaration being elaborated or an auxiliary its elaboration creates
    /// (an internal name under it, a matcher, an abstracted proof, an equation lemma, ...).
    #[inline(always)]
    pub fn is_hidden(&self, n: Name) -> bool {
        let Some(h) = self.hidden else { return false };
        if n.0 < h.0 && self.hidden_added.is_empty() {
            return false;
        }
        self.is_hidden_slow(h, n)
    }

    #[inline(never)]
    fn is_hidden_slow(&self, h: Name, n: Name) -> bool {
        let added = &self.hidden_added;
        let names = &self.st.names;
        // Every component is interned after its prefix. Most imported names predate the target.
        if n.0 < h.0 || !names.is_prefix_of(h, n) {
            return !added.is_empty() && added.contains(&n);
        }
        let mut cur = n;
        while cur != h {
            let parent = names.prefix(cur);
            match names.part(cur) {
                crate::name::Part::Num(_) => return true,
                crate::name::Part::Str(s) => {
                    let s = names.sym_str(s);
                    if s.starts_with('_') || (parent == h && is_aux_component(s)) { return true; }
                }
            }
            cur = parent;
        }
        n == h || added.contains(&n)
    }

    // Local context.

    pub fn ctx_len(&self, c: Ctx) -> u32 {
        self.ctx_nodes[c.0 as usize].len
    }
    pub fn push_node_pub(&mut self, prev: Ctx, fvar: u32) -> Ctx {
        self.push_node(prev, fvar)
    }
    /// `prev` extended by `fvar` under its declaration's name.
    fn push_node(&mut self, prev: Ctx, fvar: u32) -> Ctx {
        let name = self.fvars[fvar as usize].name;
        self.push_named(prev, fvar, name)
    }
    /// `prev` extended by `fvar` under the user name `name` (the declaration's, or another context's renaming).
    pub fn push_named(&mut self, prev: Ctx, fvar: u32, name: Name) -> Ctx {
        let p = self.ctx_nodes[prev.0 as usize];
        let id = Ctx(self.ctx_nodes.len() as u32);
        let last_inst = if self.fvars[fvar as usize].inst { id } else { p.last_inst };
        let max_root = p.max_root.max(self.st.fvar_root(fvar));
        let mut node = CtxNode { fvar, name, prev, len: p.len + 1, last_inst, run: id, jump: Ctx(0), max_root };
        node.index(&self.ctx_nodes, id);
        self.ctx_nodes.push(node);
        id
    }
    /// Add a local declaration to the current context; returns the fvar.
    /// Value of local declaration `id`, instantiating a lazy `infer_lambda` `let` value on first read.
    #[inline(always)]
    pub(crate) fn fvar_val(&mut self, id: u32) -> Option<Expr> {
        let v = self.fvars[id as usize].val?;
        if v == LAZY_LET_VAL {
            Some(self.materialize_fvar_val(id))
        } else {
            Some(v)
        }
    }
    /// Unfoldable `let` value of local declaration `id` (`None` for non-let or `have`/`nondep` bindings).
    #[inline(always)]
    pub(crate) fn fvar_let_val(&mut self, id: u32) -> Option<Expr> {
        let d = &self.fvars[id as usize];
        if d.nondep { return None; }
        let v = d.val?;
        if v == LAZY_LET_VAL {
            Some(self.materialize_fvar_val(id))
        } else {
            Some(v)
        }
    }
    #[cold]
    #[inline(never)]
    pub(crate) fn materialize_fvar_val(&mut self, id: u32) -> Expr {
        let (orig_v, start, len) = self.lazy_lets.remove(&id).expect("lazy let value registered");
        let xs: smallvec::SmallVec<[Expr; 16]> = self.lazy_let_xs[start..start + len].iter().copied().collect();
        let v = self.st.instantiate_rev(orig_v, &xs);
        self.fvars[id as usize].val = Some(v);
        v
    }
    pub fn push_local(&mut self, name: Name, ty: Expr, val: Option<Expr>, bi: BI, nondep: bool) -> Expr {
        self.push_local_kind(name, ty, val, bi, nondep, LocalKind::Default)
    }
    /// Add a declaration for the same Lean free variable to the current context.
    /// The two engine declarations have independent types, values and instance indexes.
    pub fn push_local_alias(&mut self, original: Ctx, x: u32, ty: Expr, val: Option<Expr>, nondep: bool) -> Expr {
        let name = self.local_name(original, x);
        let bi = self.local_bi(original, x);
        let d = self.fdecl(x);
        let alias = self.push_local_kind(name, ty, val, bi, nondep, d.kind);
        let root = self.st.fvar_root(x);
        let id = self.fvar_id(alias);
        self.record_fvar_alias(id, root);
        alias
    }
    /// A term binder's local kind comes from the first name component, including for macro-scoped names.
    pub fn push_binder(&mut self, name: Name, ty: Expr, val: Option<Expr>, bi: BI, nondep: bool) -> Expr {
        let names = &self.st.names;
        let detail = names.last_str(names.root(name)).is_some_and(|s| s.starts_with("__"));
        self.push_local_kind(name, ty, val, bi, nondep, if detail { LocalKind::ImplDetail } else { LocalKind::Default })
    }
    /// Add an implementation-detail local (`LocalDeclKind.implDetail`) to the current context.
    pub fn push_impl_detail(&mut self, name: Name, ty: Expr, val: Option<Expr>, nondep: bool) -> Expr {
        self.push_local_kind(name, ty, val, BI::Default, nondep, LocalKind::ImplDetail)
    }
    fn push_local_kind(&mut self, name: Name, ty: Expr, val: Option<Expr>, bi: BI, nondep: bool, kind: LocalKind) -> Expr {
        let inst = kind == LocalKind::Default && self.local_instance_class(ty);
        self.push_decl(name, ty, val, bi, nondep, kind, inst)
    }
    /// Add a local Lean code declared to the current context: a local instance when its type is a class, as Lean's
    /// `withLocalDecl`, `withLetDecl` and `intro` make it whatever its kind, except a recursive declaration's own
    /// local, which `withAuxDecl` binds as no local instance.
    pub fn push_lean_local(&mut self, name: Name, ty: Expr, val: Option<Expr>, bi: BI, nondep: bool, kind: LocalKind) -> Expr {
        let inst = Self::lean_local_instance(kind) && self.local_instance_class(ty);
        self.push_decl(name, ty, val, bi, nondep, kind, inst)
    }
    /// Whether a local of type `ty` is a local instance: its type a class (`withNewFVar`'s `isClass?`, whose
    /// `catch _ => none` lets a runtime exception through). Binding a local cannot fail here, so a runtime exception is
    /// left to the next limit check.
    fn local_instance_class(&mut self, ty: Expr) -> bool {
        match self.is_class(ty) {
            Ok(class) => class.is_some(),
            Err(ex) => {
                if let Err(runtime) = ex.into_caught() {
                    runtime.defer();
                }
                false
            }
        }
    }
    /// Whether a local of kind `kind` Lean code declared can be a local instance (`push_lean_local`).
    fn lean_local_instance(kind: LocalKind) -> bool {
        !matches!(kind, LocalKind::AuxDecl(_))
    }
    fn push_decl(&mut self, name: Name, ty: Expr, val: Option<Expr>, bi: BI, nondep: bool, kind: LocalKind, inst: bool) -> Expr {
        let id = self.fvars.len() as u32;
        self.fvars.push(FVarDecl { name, ty, val, bi, nondep, home: Ctx(0), inst, kind });
        let c = self.push_node(self.lctx, id);
        self.fvars[id as usize].home = c;
        self.lctx = c;
        self.st.fvar(id)
    }
    /// A free variable without a declaration, named `name` in Lean's errors.
    pub fn undeclared_fvar(&mut self, name: Name) -> Expr {
        let id = self.fvars.len() as u32;
        let e = self.st.fvar(id);
        self.fvars.push(FVarDecl { name, ty: e, val: None, bi: BI::Default, nondep: false, home: UNDECLARED, inst: false, kind: LocalKind::Default });
        e
    }
    /// Give the undeclared free variable `x` the declaration of kind `kind` Lean code made, added to the current
    /// context (a local instance as `push_lean_local` decides).
    pub fn declare_fvar(&mut self, x: u32, name: Name, ty: Expr, val: Option<Expr>, bi: BI, nondep: bool, kind: LocalKind) {
        debug_assert_eq!(self.fvars[x as usize].home, UNDECLARED);
        let inst = Self::lean_local_instance(kind) && self.local_instance_class(ty);
        self.fvars[x as usize] = FVarDecl { name, ty, val, bi, nondep, home: UNDECLARED, inst, kind };
        let c = self.push_node(self.lctx, x);
        self.fvars[x as usize].home = c;
        self.lctx = c;
    }
    /// A metavariable without a declaration, named `name` in Lean's errors; not assignable until declared.
    pub fn undeclared_mvar(&mut self, name: Name) -> Expr {
        let sort = self.st.prop();
        let e = self.new_mvar_in(sort, UNDECLARED, MKind::Natural, name);
        let m = match self.st.get(e) { E::MVar(m) => m, _ => unreachable!() };
        // At no depth: assignable only once declared, as Lean's `isAssignable` fails on an unknown metavariable.
        self.mvars[m as usize].ty = e;
        self.mvars[m as usize].depth = u32::MAX;
        e
    }
    pub fn fvar_id(&self, e: Expr) -> u32 {
        match self.st.get(e) {
            E::FVar(i) => i,
            _ => panic!("not an fvar"),
        }
    }
    /// Replace the type and value of free variable `x`'s declaration (Lean's `LocalContext.modifyLocalDecl`);
    /// returns the previous ones.
    pub fn set_local_type_value(&mut self, x: u32, ty: Expr, val: Option<Expr>) -> (Expr, Option<Expr>) {
        self.st.fvar_alias_ver = self.st.fvar_alias_ver.wrapping_add(1);
        let d = &mut self.fvars[x as usize];
        (std::mem::replace(&mut d.ty, ty), std::mem::replace(&mut d.val, val))
    }
    /// Set the kind of free variable `x` (Lean's `LocalDeclKind`).
    pub fn set_local_kind(&mut self, x: u32, kind: LocalKind) {
        self.fvars[x as usize].kind = kind;
    }
    pub fn fdecl(&self, x: u32) -> &FVarDecl {
        &self.fvars[x as usize]
    }
    /// Whether fvar `x` is in context `c`.
    pub fn ctx_contains(&self, c: Ctx, x: u32) -> bool {
        let home = self.fvars[x as usize].home;
        // A context cannot contain a variable created after its last node.
        if c.0 <= home.0 {
            return c == home;
        }
        if let Some(value) = self.ctx_membership.get(c, x) {
            return value;
        }
        let value = self.ctx_contains_uncached(c, x);
        self.ctx_membership.put(c, x, value);
        value
    }

    pub(crate) fn clear_ctx_membership(&mut self) {
        self.ctx_membership.clear();
        self.dq.assignment_scopes.clear();
        if let Some(cache) = self.ctx_remaps.take() {
            self.st.pool.give(cache);
        }
        self.ctx_remap_nodes.truncate(1);
        crate::shared::clear_map(&mut self.ctx_remap_step);
        self.active_remap_kid = 0;
        crate::shared::clear_map(&mut self.active_remap_locals);
        self.active_remap_undo.clear();
        crate::shared::clear_map(&mut self.ctx_remap_ids);
        self.alias_events.clear();
    }

    fn ctx_contains_uncached(&self, c: Ctx, x: u32) -> bool {
        let mut n = c;
        while n.0 != 0 {
            let node = self.ctx_nodes[n.0 as usize];
            let first = self.ctx_nodes[node.run.0 as usize];
            if first.fvar <= x && x <= node.fvar {
                let mut at = n;
                while self.ctx_nodes[at.0 as usize].len >= first.len {
                    let node = self.ctx_nodes[at.0 as usize];
                    if node.fvar == x { return true; }
                    if node.fvar < x { break; }
                    let jump = self.ctx_nodes[node.jump.0 as usize];
                    at = if jump.len >= first.len && jump.fvar >= x { node.jump } else { node.prev };
                }
            }
            n = first.prev;
        }
        false
    }
    /// The position of `x`'s declaration in `ctx` (Lean's `LocalDecl.index`, declaration order), a declaration for
    /// the same Lean free variable included.
    pub fn local_index(&self, ctx: Ctx, x: u32) -> Option<u32> {
        let root = self.st.fvar_root(x);
        let mut c = ctx;
        while c.0 != 0 && c != UNDECLARED {
            let node = self.ctx_nodes[c.0 as usize];
            if node.fvar == x || self.st.fvar_root(node.fvar) == root { return Some(node.len); }
            c = node.prev;
        }
        None
    }
    /// The immutable declaration representing this Lean FVarId in `ctx`.
    pub fn local_fvar(&self, ctx: Ctx, x: u32) -> Option<u32> {
        if ctx == UNDECLARED { return None; }
        if self.ctx_contains(ctx, x) { return Some(x); }
        if self.st.fvar_alias.is_empty() { return None; }
        let root = self.st.fvar_root(x);
        let mut c = ctx;
        while c.0 != 0 {
            let node = self.ctx_nodes[c.0 as usize];
            if self.st.fvar_root(node.fvar) == root { return Some(node.fvar); }
            c = node.prev;
        }
        None
    }

    /// Read an open term produced in another local context using this context's
    /// declarations for the same Lean free variables. Unrelated variables stay free.
    #[inline]
    fn record_fvar_alias(&mut self, alias: u32, root: u32) {
        let prev_lo = self.st.aliased_roots.get(&root).copied();
        self.st.add_fvar_alias(alias, root);
        let new_lo = self.st.aliased_roots.get(&root).copied();
        let ver = self.st.fvar_alias_ver;
        if self.alias_events.last().is_some_and(|&(v, _)| v.wrapping_add(1) != ver) {
            self.alias_events.clear();
        }
        let ev = match prev_lo {
            None => AliasEvent::NewRoot(root),
            Some(old) if new_lo == Some(old) => AliasEvent::Noop,
            Some(_) => AliasEvent::InvalidateAll,
        };
        self.alias_events.push((ver, ev));
    }

    #[inline]
    fn ctx_remap_still_valid(&self, c: Ctx, ver: u64, alias_ver: u64) -> bool {
        if ver == alias_ver {
            return true;
        }
        let diff = alias_ver.wrapping_sub(ver) as usize;
        if diff == 0 || diff > 256 || self.alias_events.len() < diff {
            return false;
        }
        let tail = &self.alias_events[self.alias_events.len() - diff..];
        if tail[0].0 != ver.wrapping_add(1) || tail[diff - 1].0 != alias_ver {
            return false;
        }
        for &(_, ev) in tail {
            match ev {
                AliasEvent::Noop => {}
                AliasEvent::InvalidateAll => return false,
                AliasEvent::NewRoot(root) => {
                    if root <= self.ctx_nodes[c.0 as usize].max_root && self.ctx_contains(c, root) {
                        return false;
                    }
                }
            }
        }
        true
    }

    #[inline]
    fn step_remap_kid(&mut self, parent: u32, root: u32, fvar: u32) -> u32 {
        if let Some(&existing) = self.ctx_remap_step.get(&(parent, root, fvar)) {
            return existing;
        }
        let depth = self.ctx_remap_nodes[parent as usize].depth + 1;
        let next = self.ctx_remap_nodes.len() as u32;
        self.ctx_remap_nodes.push(RemapNode { parent, root, fvar, depth });
        self.ctx_remap_step.insert((parent, root, fvar), next);
        next
    }

    #[inline]
    fn pop_active_remap_step(&mut self) {
        let (root, prev) = self.active_remap_undo.pop().expect("active_remap_undo tracks active_remap_kid depth");
        match prev {
            Some(old) => {
                self.active_remap_locals.insert(root, old);
            }
            None => {
                self.active_remap_locals.remove(&root);
            }
        }
        self.active_remap_kid = self.ctx_remap_nodes[self.active_remap_kid as usize].parent;
    }

    #[inline]
    fn push_active_remap_step(&mut self, kid: u32) {
        let n = self.ctx_remap_nodes[kid as usize];
        let prev = self.active_remap_locals.insert(n.root, n.fvar);
        self.active_remap_undo.push((n.root, prev));
        self.active_remap_kid = kid;
    }

    fn sync_active_remap(&mut self, target: u32) {
        if self.active_remap_kid == target {
            return;
        }
        if target != 0 && self.ctx_remap_nodes[target as usize].parent == self.active_remap_kid {
            self.push_active_remap_step(target);
            return;
        }
        let mut a = self.active_remap_kid;
        let mut b = target;
        let mut down: smallvec::SmallVec<[u32; 16]> = smallvec::SmallVec::new();
        while self.ctx_remap_nodes[a as usize].depth > self.ctx_remap_nodes[b as usize].depth {
            self.pop_active_remap_step();
            a = self.active_remap_kid;
        }
        while self.ctx_remap_nodes[b as usize].depth > self.ctx_remap_nodes[a as usize].depth {
            down.push(b);
            b = self.ctx_remap_nodes[b as usize].parent;
        }
        while a != b {
            self.pop_active_remap_step();
            a = self.active_remap_kid;
            down.push(b);
            b = self.ctx_remap_nodes[b as usize].parent;
        }
        for nid in down.into_iter().rev() {
            self.push_active_remap_step(nid);
        }
    }

    pub(crate) fn fvars_in_context(&mut self, ctx: Ctx, e: Expr) -> Expr {
        if self.st.fvar_alias.is_empty() || !self.st.has_fvar(e) || ctx == UNDECLARED || ctx.0 == 0 {
            return e;
        }
        let alias_ver = self.st.fvar_alias_ver;
        let (key_id, lower_bound) = if let Some(&(ver, kid, lo)) = self.ctx_remap_ids.get(&ctx.0)
            && self.ctx_remap_still_valid(ctx, ver, alias_ver)
        {
            if ver != alias_ver {
                self.ctx_remap_ids.insert(ctx.0, (alias_ver, kid, lo));
            }
            (kid, lo)
        } else {
            let mut suffix_nodes: smallvec::SmallVec<[u32; 16]> = smallvec::SmallVec::new();
            let mut c = ctx;
            let (mut kid, mut lo) = loop {
                if c.0 == 0 {
                    break (0u32, u32::MAX);
                }
                if let Some(&(ver, kid, lo)) = self.ctx_remap_ids.get(&c.0)
                    && self.ctx_remap_still_valid(c, ver, alias_ver)
                {
                    if ver != alias_ver {
                        self.ctx_remap_ids.insert(c.0, (alias_ver, kid, lo));
                    }
                    break (kid, lo);
                }
                suffix_nodes.push(c.0);
                c = self.ctx_nodes[c.0 as usize].prev;
            };
            for &cid in suffix_nodes.iter().rev() {
                let node = self.ctx_nodes[cid as usize];
                let root = self.st.fvar_root(node.fvar);
                if let Some(&rlo) = self.st.aliased_roots.get(&root) {
                    lo = lo.min(rlo);
                    kid = self.step_remap_kid(kid, root, node.fvar);
                }
                self.ctx_remap_ids.insert(cid, (alias_ver, kid, lo));
            }
            (kid, lo)
        };
        if key_id == 0 || e.0 < lower_bound {
            return e;
        }
        if let Some(b) = self.fvbound.get(e) && b < lower_bound {
            return e;
        }
        if let Some(result) = self.ctx_remaps.as_ref().and_then(|cache| cache.get(e, key_id)) {
            return result;
        }
        // A new declaration for an existing FVarId extends the alias map without changing earlier contexts or terms.
        self.sync_active_remap(key_id);
        let cache = self.ctx_remaps.get_or_insert_with(|| self.st.pool.take());
        self.st.remap_fvars_in(e, &self.active_remap_locals, key_id, lower_bound, cache)
    }

    /// Lean's `instantiateLCtxMVars`. Share the original prefix and retain each Lean FVarId,
    /// including its membership in the metavariable's local instances.
    fn instantiate_lctx_mvars(&mut self, ctx: Ctx) -> (Ctx, FxHashMap<u32, u32>, u32) {
        self.map_lctx_suffix(ctx, Ctx(0), |me, prefix, ty, val| {
            (me.instantiate_mvars_in(prefix, ty), val.map(|v| me.instantiate_mvars_in(prefix, v)))
        })
    }

    /// Strip binder annotations from the context after `base`, retaining the original declarations in other contexts.
    pub(crate) fn cleanup_lctx_types(&mut self, ctx: Ctx, base: Ctx) -> Ctx {
        let mut first = ctx;
        let mut current = ctx;
        while current != base {
            let node = self.ctx_nodes[current.0 as usize];
            let ty = self.fvars[node.fvar as usize].ty;
            if self.cleanup_annotations(ty) != ty {
                first = node.prev;
            }
            current = node.prev;
        }
        if first == ctx {
            return ctx;
        }
        self.map_lctx_suffix(ctx, first, |me, _, ty, val| (me.cleanup_annotations(ty), val)).0
    }

    fn map_lctx_suffix(
        &mut self, ctx: Ctx, base: Ctx,
        mut f: impl FnMut(&mut Self, Ctx, Expr, Option<Expr>) -> (Expr, Option<Expr>),
    ) -> (Ctx, FxHashMap<u32, u32>, u32) {
        let mut nodes = Vec::with_capacity((self.ctx_len(ctx) - self.ctx_len(base)) as usize);
        let mut prefix = ctx;
        while prefix != base {
            nodes.push(prefix);
            prefix = self.ctx_nodes[prefix.0 as usize].prev;
        }
        let mut changed = FxHashMap::default();
        let mut changed_lo = u32::MAX;
        let mut remap_epoch = 0u32;
        let mut remap_cache: Option<Box<crate::env::TCache>> = None;
        for original in nodes.into_iter().rev() {
            let node = self.ctx_nodes[original.0 as usize];
            let decl = self.fvars[node.fvar as usize].clone();
            let (ty, val) = f(self, prefix, decl.ty, decl.val);
            let ty = if !changed.is_empty() && ty.0 >= changed_lo && self.st.has_fvar(ty)
                && !self.fvbound.get(ty).is_some_and(|b| b < changed_lo)
            {
                let cache = remap_cache.get_or_insert_with(|| self.st.pool.take());
                self.st.remap_fvars_in(ty, &changed, remap_epoch, changed_lo, cache)
            } else {
                ty
            };
            let val = val.map(|v| {
                if !changed.is_empty() && v.0 >= changed_lo && self.st.has_fvar(v)
                    && !self.fvbound.get(v).is_some_and(|b| b < changed_lo)
                {
                    let cache = remap_cache.get_or_insert_with(|| self.st.pool.take());
                    self.st.remap_fvars_in(v, &changed, remap_epoch, changed_lo, cache)
                } else {
                    v
                }
            });
            if prefix == node.prev && ty == decl.ty && val == decl.val {
                prefix = original;
                continue;
            }
            let bi = self.local_bi(original, node.fvar);
            if ty == decl.ty && val == decl.val {
                prefix = self.push_named_bi(prefix, node.fvar, node.name, bi);
            } else {
                let local = self.fvars.len() as u32;
                let root = self.st.fvar_root(node.fvar);
                self.fvars.push(FVarDecl { name: node.name, ty, val, bi, ..decl });
                self.record_fvar_alias(local, root);
                prefix = self.push_node(prefix, local);
                self.fvars[local as usize].home = prefix;
                changed_lo = changed_lo.min(self.st.fvar_lower_bound(root));
                changed.insert(root, local);
                remap_epoch = remap_epoch.wrapping_add(1);
            }
        }
        if let Some(cache) = remap_cache {
            self.st.pool.give(cache);
        }
        (prefix, changed, changed_lo)
    }

    pub fn instantiate_mvar_decl_mvars(&mut self, m: u32) {
        let mty = self.mvar_ty(m);
        let d = self.mdecl(m).clone();
        let (ctx, changes, changes_lo) = self.instantiate_lctx_mvars(d.lctx);
        let ty = self.instantiate_mvars_in(ctx, mty);
        let ty = if !changes.is_empty() && ty.0 >= changes_lo && self.st.has_fvar(ty)
            && !self.fvbound.get(ty).is_some_and(|b| b < changes_lo)
        {
            let mut cache = self.st.pool.take();
            let r = self.st.remap_fvars_in(ty, &changes, 0, changes_lo, &mut cache);
            self.st.pool.give(cache);
            r
        } else {
            ty
        };
        if ctx != d.lctx || ty != d.ty {
            self.redeclare_mvar(m, ty, ctx, d.kind, d.depth, d.user_name);
        }
    }

    /// The newest declaration named `name`, indexed over persistent context prefixes.
    pub fn ctx_find_name(&mut self, c: Ctx, name: Name) -> Option<u32> {
        if c.0 == 0 { return None; }
        if let Some(index) = self.ctx_names.get(&c.0) { return index.get(&name).copied(); }
        let mut suffix = Vec::new();
        let mut prefix = c;
        while prefix.0 != 0 && !self.ctx_names.contains_key(&prefix.0) {
            let node = self.ctx_nodes[prefix.0 as usize];
            suffix.push((node.fvar, node.name));
            prefix = node.prev;
        }
        let mut index = self.ctx_names.get(&prefix.0).cloned().unwrap_or_default();
        for (x, name) in suffix.into_iter().rev() { index.insert(name, x); }
        let result = index.get(&name).copied();
        self.ctx_names.insert(c.0, index);
        result
    }

    /// The fvars of a context with their user names in it, oldest first.
    pub fn ctx_named(&self, c: Ctx) -> Vec<(u32, Name)> {
        let mut v = Vec::with_capacity(self.ctx_len(c) as usize);
        let mut n = c;
        while n.0 != 0 {
            let node = self.ctx_nodes[n.0 as usize];
            v.push((node.fvar, node.name));
            n = node.prev;
        }
        v.reverse();
        v
    }
    /// `prev` extended by `fvar` under the user name `name` and binder info `bi` (another context's change).
    pub fn push_named_bi(&mut self, prev: Ctx, fvar: u32, name: Name, bi: BI) -> Ctx {
        let c = self.push_named(prev, fvar, name);
        if bi != self.fvars[fvar as usize].bi {
            self.ctx_bis.insert(c.0, bi);
        }
        c
    }
    /// The binder info of fvar `x` in context `c` (its declaration's when `c` does not change it).
    pub fn local_bi(&self, c: Ctx, x: u32) -> BI {
        let own = self.fvars[x as usize].bi;
        if self.ctx_bis.is_empty() {
            return own;
        }
        let mut n = c;
        while n.0 != 0 {
            let node = self.ctx_nodes[n.0 as usize];
            if node.fvar == x {
                return self.ctx_bis.get(&n.0).copied().unwrap_or(own);
            }
            n = node.prev;
        }
        own
    }
    /// The user name of fvar `x` in context `c` (its declaration's when `c` does not have it).
    pub fn local_name(&self, c: Ctx, x: u32) -> Name {
        if self.fvars[x as usize].home == c { return self.fvars[x as usize].name; }
        let mut n = c;
        while n.0 != 0 {
            let node = self.ctx_nodes[n.0 as usize];
            if node.fvar == x { return node.name; }
            n = node.prev;
        }
        self.fvars[x as usize].name
    }
    /// [`Meta::local_name`] of each of `xs` in `c`, by one walk of `c`.
    pub fn local_names(&self, c: Ctx, xs: &[u32]) -> Vec<Name> {
        let mut pending: FxHashSet<u32> = xs.iter().copied().filter(|&x| self.fvars[x as usize].home != c).collect();
        let mut found = FxHashMap::default();
        let mut n = c;
        while n.0 != 0 && !pending.is_empty() {
            let node = self.ctx_nodes[n.0 as usize];
            if pending.remove(&node.fvar) {
                found.insert(node.fvar, node.name);
            }
            n = node.prev;
        }
        xs.iter().map(|&x| found.get(&x).copied().unwrap_or(self.fvars[x as usize].name)).collect()
    }
    /// The last declaration of a nonempty context and its persistent prefix.
    pub fn ctx_tail(&self, c: Ctx) -> Option<(Ctx, u32)> {
        if c.0 == 0 { return None; }
        let node = self.ctx_nodes[c.0 as usize];
        Some((node.prev, node.fvar))
    }
    /// The fvars of a context, oldest first.
    pub fn ctx_fvars(&self, c: Ctx) -> Vec<u32> {
        let mut v = Vec::with_capacity(self.ctx_len(c) as usize);
        let mut n = c;
        while n.0 != 0 {
            v.push(self.ctx_nodes[n.0 as usize].fvar);
            n = self.ctx_nodes[n.0 as usize].prev;
        }
        v.reverse();
        v
    }
    /// The local instances of a context, newest first.
    pub fn ctx_insts(&self, c: Ctx) -> Vec<u32> {
        let mut v = Vec::new();
        let mut n = self.ctx_nodes[c.0 as usize].last_inst;
        while n.0 != 0 {
            let node = self.ctx_nodes[n.0 as usize];
            v.push(node.fvar);
            n = self.ctx_nodes[node.prev.0 as usize].last_inst;
        }
        v
    }
    /// A context with the given fvars removed.
    pub fn ctx_erase(&mut self, c: Ctx, xs: &[u32]) -> Ctx {
        // The context's declarations of `xs`: a variable an alias names is its root's, which is older than the alias.
        let aliased = !self.st.fvar_alias.is_empty();
        let roots: Vec<u32> = if aliased { xs.iter().map(|&x| self.st.fvar_root(x)).collect() } else { Vec::new() };
        let Some(first) = (if aliased { &roots[..] } else { xs }).iter().map(|&x| self.fvars[x as usize].home.0).min() else { return c; };
        let mut n = c;
        let mut suffix = Vec::new();
        let mut changed = false;
        // A prefix older than every erased variable cannot contain any of them.
        while n.0 != 0 && n.0 >= first {
            let node = self.ctx_nodes[n.0 as usize];
            if if aliased { roots.contains(&self.st.fvar_root(node.fvar)) } else { xs.contains(&node.fvar) } { changed = true; }
            else { suffix.push((node.fvar, node.name)); }
            n = node.prev;
        }
        if !changed { return c; }
        for (x, name) in suffix.into_iter().rev() { n = self.push_named(n, x, name); }
        n
    }

    // Metavariables.

    /// Materialize every pending lazy metavariable type before a diagnostic or tactic snapshot
    /// captures `mvars`, so later `lazy_mvar_tys.truncate` never leaves a captured sentinel dangling.
    #[inline]
    pub(crate) fn materialize_lazy_mvar_tys(&mut self) {
        if !self.lazy_mvar_tys.entries.is_empty() {
            self.materialize_lazy_mvar_tys_slow();
        }
    }

    #[inline(never)]
    fn materialize_lazy_mvar_tys_slow(&mut self) {
        for i in 0..self.lazy_mvar_tys.entries.len() {
            let m = self.lazy_mvar_tys.entries[i].mvar;
            let ty = self.mvars[m as usize].ty;
            if ty.0 >= LAZY_TY_BASE {
                self.materialize_mvar_ty(m, ty);
            }
        }
    }

    /// Type of metavariable `m`, materializing deferred typeclass-candidate binder types on first read.
    #[inline(always)]
    pub(super) fn mvar_ty(&mut self, m: u32) -> Expr {
        let ty = self.mvars[m as usize].ty;
        if ty.0 < LAZY_TY_BASE {
            return ty;
        }
        self.materialize_mvar_ty(m, ty)
    }

    #[inline(never)]
    fn materialize_mvar_ty(&mut self, m: u32, encoded: Expr) -> Expr {
        let entry = self.lazy_mvar_tys.entries[(encoded.0 - LAZY_TY_BASE) as usize];
        let as_ = entry.apps_start as usize;
        let ae = as_ + entry.apps_len as usize;
        let apps: smallvec::SmallVec<[Expr; 16]> = smallvec::SmallVec::from_slice(&self.lazy_mvar_tys.apps[as_..ae]);
        let ty = if entry.lparams_len == 0 {
            self.st.instantiate_rev(entry.raw_ty, &apps)
        } else {
            let ls = entry.lparams_start as usize;
            let le = ls + entry.lparams_len as usize;
            let mut ps: smallvec::SmallVec<[Name; 8]> = smallvec::SmallVec::with_capacity(le - ls);
            let mut us: smallvec::SmallVec<[Level; 8]> = smallvec::SmallVec::with_capacity(le - ls);
            for i in ls..le {
                let (p, u) = self.lazy_mvar_tys.lparams[i];
                ps.push(p);
                us.push(u);
            }
            self.st.instantiate_rev_lparams(entry.raw_ty, &apps, &ps, &us)
        };
        self.mvars[m as usize].ty = ty;
        ty
    }

    pub fn new_mvar_in(&mut self, ty: Expr, lctx: Ctx, kind: MKind, user_name: Name) -> Expr {
        let id = self.mvars.len() as u32;
        self.mvars.push(MVarDecl { ty, lctx, kind, depth: self.depth, user_name, num_scope_args: 0, instance_typed: false });
        if lctx != UNDECLARED && !user_name.is_anon() {
            self.user_names.insert(user_name, id);
        }
        self.massign.push(None);
        self.st.mvar(id)
    }
    pub fn find_user_mvar(&self, name: Name) -> Option<u32> {
        self.user_names.get(&name).copied()
    }

    /// `elabSyntheticHole` may reuse an assigned metavariable after its local context changes
    /// if every variable in the instantiated value still belongs to the active context.
    fn well_formed_in(&self, e: Expr, lctx: Ctx) -> bool {
        let mut todo = vec![e];
        let mut seen = FxHashSet::default();
        while let Some(e) = todo.pop() {
            if (!self.st.has_fvar(e) && !self.st.has_mvar(e)) || !seen.insert(e) { continue; }
            match self.st.get(e) {
                E::FVar(x) if !self.ctx_contains(lctx, x) => return false,
                E::MVar(m) if !self.is_sub_prefix(self.mdecl(m).lctx, lctx, &[]) => {
                    let Some(value) = self.assignment(m) else { return false };
                    todo.push(value);
                }
                E::App(f, a) | E::Pi(_, _, f, a) | E::Lam(_, _, f, a) => todo.extend([f, a]),
                E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
                E::MData(_, b) | E::Proj(_, _, b) => todo.push(b),
                _ => {}
            }
        }
        true
    }

    pub fn synthetic_hole(&mut self, name: Name, expected: Option<Expr>) -> R<Expr> {
        let previous = self.find_user_mvar(name);
        if let Some(m) = previous {
            let context = self.mdecl(m).lctx;
            if self.is_sub_prefix(context, self.lctx, &[]) { return Ok(self.st.mvar(m)); }
            if let Some(value) = self.assignment(m) {
                let value = self.instantiate_mvars(value);
                if self.well_formed_in(value, self.lctx) { return Ok(value); }
                let value = crate::pp::pp(self, value, 8);
                return err(format!("synthetic hole has already been defined and assigned to value incompatible with the current context\n  {value}"));
            }
            if self.dassign.contains_key(&m) {
                return err("synthetic hole has already been defined and delayed-assigned with an incompatible local context");
            }
            if !self.is_sub_prefix(self.lctx, context, &[]) {
                return err("synthetic hole has already been defined with an incompatible local context");
            }
        }
        let ty = expected.unwrap_or_else(|| self.new_type_mvar());
        let hole = self.new_mvar_in(ty, self.lctx, MKind::SyntheticOpaque, name);
        if let Some(m) = previous { self.assign(m, hole); }
        Ok(hole)
    }
    pub fn new_mvar(&mut self, ty: Expr, kind: MKind) -> Expr {
        self.new_mvar_in(ty, self.lctx, kind, Name::ANON)
    }
    /// A universe metavariable without a declaration: at no depth, so never assignable, until the declaration comes
    /// (`redeclare_lmvar`).
    pub fn undeclared_lmvar(&mut self, order: LMVarOrder) -> Level {
        let id = self.lmvars.len() as u32;
        self.lmvars.push(LMVarDecl { depth: u32::MAX, order });
        self.lassign.push(None);
        self.st.lv.mvar(id)
    }
    /// A universe metavariable Lean code made, at the current depth.
    pub fn new_lean_lmvar(&mut self, order: LMVarOrder) -> Level {
        let id = self.lmvars.len() as u32;
        self.lmvars.push(LMVarDecl { depth: self.depth, order });
        self.lassign.push(None);
        self.st.lv.mvar(id)
    }
    pub fn new_lmvar(&mut self) -> Level {
        let id = self.lmvars.len() as u32;
        self.lmvars.push(LMVarDecl { depth: self.depth, order: LMVarOrder { created_after: id, lean_name: Name::ANON } });
        self.lassign.push(None);
        self.st.lv.mvar(id)
    }
    /// A fresh `Sort ?u`.
    pub fn new_sort_mvar(&mut self) -> Expr {
        let u = self.new_lmvar();
        self.st.sort(u)
    }
    /// A fresh type `?α : Sort ?u`.
    pub fn new_type_mvar(&mut self) -> Expr {
        let s = self.new_sort_mvar();
        self.new_mvar(s, MKind::Natural)
    }
    pub fn mdecl(&self, m: u32) -> &MVarDecl {
        &self.mvars[m as usize]
    }
    pub fn assignment(&self, m: u32) -> Option<Expr> {
        self.massign[m as usize]
    }
    pub(crate) fn assignment_revision(&self) -> u64 {
        self.assign_epoch
    }
    pub fn is_assigned(&self, m: u32) -> bool {
        self.massign[m as usize].is_some()
    }
    pub fn is_delayed(&self, m: u32) -> bool {
        self.dassign.contains_key(&m)
    }
    #[inline]
    pub(crate) fn state_id(&self) -> u64 {
        debug_assert_eq!(self.state_ids.len(), self.trail.len() + 1);
        *self.state_ids.last().unwrap()
    }
    #[inline]
    pub(super) fn root_state_id(&self) -> u64 {
        self.state_ids[0]
    }
    #[inline]
    fn push_trail(&mut self, undo: Undo, changes_state: bool) {
        self.trail.push(undo);
        let next = if changes_state {
            self.next_state_id += 1;
            self.next_state_id
        } else {
            *self.state_ids.last().unwrap()
        };
        self.state_ids.push(next);
    }
    pub fn assign(&mut self, m: u32, v: Expr) {
        debug_assert!(self.massign[m as usize].is_none());
        if self.massign[m as usize].is_some() {
            self.undo_epoch += 1;
        }
        self.assign_epoch += 1;
        self.massign[m as usize] = Some(v);
        self.push_trail(Undo::Assign(m), true);
        self.mark_m(m);
    }
    /// Set an assignment from Lean's metavariable context, preserving overwritten values on rollback.
    pub fn set_assignment(&mut self, m: u32, v: Expr) {
        match self.massign[m as usize] {
            None => self.assign(m, v),
            Some(old) if old == v => {},
            Some(old) => {
                self.assign_epoch += 1;
                self.undo_epoch += 1;
                self.massign[m as usize] = Some(v);
                self.push_trail(Undo::SetAssignment(m, old), true);
                self.mark_m(m);
            }
        }
    }
    #[inline]
    fn mark_m(&mut self, m: u32) {
        if self.track {
            self.dirty_m.push(m);
        }
    }
    #[inline]
    fn mark_l(&mut self, m: u32) {
        if self.track {
            self.dirty_l.push(m);
        }
    }
    /// Invalidate the memo tables after the state was changed from outside.
    pub fn bump_epoch(&mut self) {
        self.assign_epoch += 1;
        self.undo_epoch += 1;
        for id in &mut self.state_ids {
            self.next_state_id += 1;
            *id = self.next_state_id;
        }
    }
    /// Replace an assignment by an equivalent one (path compression).
    pub fn reassign_pub(&mut self, m: u32, v: Expr) {
        let old = self.massign[m as usize].unwrap();
        self.massign[m as usize] = Some(v);
        self.push_trail(Undo::Reassign(m, old), false);
        self.mark_m(m);
    }
    /// Replace a universe assignment by an equivalent one (path compression).
    fn lreassign(&mut self, m: u32, l: Level) {
        let old = self.lassign[m as usize].unwrap();
        self.lassign[m as usize] = Some(l);
        self.push_trail(Undo::LReassign(m, old), false);
        self.mark_l(m);
    }
    pub fn assign_delayed(&mut self, m: u32, fvars: Vec<u32>, pending: u32) {
        if self.dassign.contains_key(&m) {
            self.undo_epoch += 1;
        }
        self.assign_epoch += 1;
        let old = self.dassign.insert(m, Delayed { fvars, pending });
        self.push_trail(Undo::Delayed(m, old.map(Box::new)), true);
        self.mark_m(m);
    }
    pub fn set_kind(&mut self, m: u32, k: MKind) {
        let old = self.mvars[m as usize].kind;
        self.mvars[m as usize].kind = k;
        self.push_trail(Undo::Kind(m, old), true);
        self.mark_m(m);
    }
    /// Lean's `setMVarUserName` binds the tag even if another goal shadowed this goal under the same name.
    pub fn set_mvar_user_name(&mut self, m: u32, name: Name) {
        let old = self.mvars[m as usize].user_name;
        if old != name {
            self.mvars[m as usize].user_name = name;
            self.push_trail(Undo::UserName(m, old), false);
            self.mark_m(m);
            if !old.is_anon() {
                self.user_names.remove(&old);
            }
        }
        if !name.is_anon() {
            self.user_names.insert(name, m);
        }
    }
    /// Declare universe metavariable `m` anew at `depth` (where it is assignable).
    pub fn redeclare_lmvar(&mut self, m: u32, depth: u32) {
        let old = std::mem::replace(&mut self.lmvars[m as usize].depth, depth);
        self.push_trail(Undo::LRedeclare(m, old), true);
        self.assign_epoch += 1;
        self.last_lassign_change = self.assign_epoch;
        self.undo_epoch += 1;
        self.mark_l(m);
    }
    /// Declare metavariable `m` anew, as Lean code that declares its name again does: its type, context, kind, depth
    /// and user name are the new declaration's.
    pub fn redeclare_mvar(&mut self, m: u32, ty: Expr, lctx: Ctx, kind: MKind, depth: u32, user_name: Name) {
        let d = MVarDecl { ty, lctx, kind, depth, user_name, ..self.mvars[m as usize].clone() };
        self.redeclare_mvar_decl(m, d);
    }
    fn redeclare_mvar_decl(&mut self, m: u32, d: MVarDecl) {
        let (lctx, user_name) = (d.lctx, d.user_name);
        let old = std::mem::replace(&mut self.mvars[m as usize], d);
        if old.user_name != user_name || !old.declared() {
            if old.declared() && !old.user_name.is_anon() {
                self.user_names.remove(&old.user_name);
            }
            if lctx != UNDECLARED && !user_name.is_anon() {
                self.user_names.insert(user_name, m);
            }
        }
        self.push_trail(Undo::Redeclare(m, Box::new(old)), true);
        self.assign_epoch += 1;
        self.undo_epoch += 1;
        self.mark_m(m);
    }
    /// Set `m`'s `MetavarDecl.numScopeArgs`, as a declaration Lean made carries it.
    pub fn set_num_scope_args(&mut self, m: u32, n: u32) {
        if self.mvars[m as usize].num_scope_args == n {
            return;
        }
        let old = self.mvars[m as usize].clone();
        self.mvars[m as usize].num_scope_args = n;
        self.push_trail(Undo::Redeclare(m, Box::new(old)), true);
        self.assign_epoch += 1;
        self.undo_epoch += 1;
        self.mark_m(m);
    }
    pub fn is_assignable(&self, m: u32) -> bool {
        self.mvars[m as usize].depth == self.depth
    }
    pub fn lassignment(&self, m: u32) -> Option<Level> {
        self.lassign[m as usize]
    }
    pub fn lassign_set(&mut self, m: u32, l: Level) {
        self.set_level_assignment(m, Some(l));
    }
    /// Install the binding in a metavariable context, including an unassigned declaration.
    pub fn set_level_assignment(&mut self, m: u32, value: Option<Level>) {
        let old = self.lassign[m as usize];
        if old == value { return; }
        if old.is_some() { self.undo_epoch += 1; }
        self.assign_epoch += 1;
        self.last_lassign_change = self.assign_epoch;
        self.lassign[m as usize] = value;
        self.push_trail(Undo::LAssign(m, old), true);
        self.mark_l(m);
    }
    pub fn is_lassignable(&self, m: u32) -> bool {
        let d = self.lmvars[m as usize].depth;
        d >= self.level_assign_depth
    }
    pub fn save(&self) -> Saved {
        Saved { trail: self.trail.len(), user_names: self.user_names.clone(), postponed: self.postponed.clone(), undo: self.undo_epoch,
            mvars: self.mvars.len() as u32, lmvars: self.lmvars.len() as u32, exponents: Some(self.refused_exponents.len()) }
    }
    /// Lean's `checkExponent`: whether `n` is within `exponentiation.threshold`. A refused exponent with `warning`
    /// waits in `refused_exponents` for its warning.
    pub fn check_exponent(&mut self, n: &num_bigint::BigUint, warning: bool) -> bool {
        if *n <= num_bigint::BigUint::from(self.opts.exponentiation_threshold) { return true; }
        if warning { self.refused_exponents.push(n.clone()); }
        false
    }
    pub fn take_refused_exponents(&mut self) -> Vec<num_bigint::BigUint> {
        std::mem::take(&mut self.refused_exponents)
    }
    /// The metavariables the trail assigns or delay-assigns past the lowest point it went down to since `s` was
    /// saved, possibly repeated: among them every metavariable assigned now that was not when `s` was saved. `None`
    /// when those entries outnumber `limit`.
    pub fn assigned_since(&self, s: &Saved, limit: usize) -> Option<Vec<u32>> {
        let floor = self.floor_since(s);
        if self.trail.len() - floor > limit { return None; }
        Some(self.trail[floor..].iter().filter_map(|u| match *u {
            Undo::Assign(m) | Undo::SetAssignment(m, _) | Undo::Reassign(m, _) | Undo::Delayed(m, _) => Some(m),
            _ => None,
        }).collect())
    }
    /// The universe metavariables the trail assigns past the lowest point it went down to since `s` was saved, as
    /// `assigned_since`.
    pub fn lassigned_since(&self, s: &Saved, limit: usize) -> Option<Vec<u32>> {
        let floor = self.floor_since(s);
        if self.trail.len() - floor > limit { return None; }
        Some(self.trail[floor..].iter().filter_map(|u| match *u {
            Undo::LAssign(m, _) | Undo::LReassign(m, _) => Some(m),
            _ => None,
        }).collect())
    }
    /// The undone IDs among the metavariables and universe metavariables of `s`, for `grew_since`.
    pub fn undone_below(&self, s: &Saved) -> UndoneBelow {
        UndoneBelow(self.undone.0.below(s.mvars), self.undone.1.below(s.lmvars))
    }
    /// Whether the state extends `s` by new metavariables and new assignments alone: the trail kept `s`, none of the
    /// metavariables of `s` was undone since (`undone`, what `undone_below` gave at `s`), and the trail since assigns
    /// those only anew, without assigning one again, redeclaring, renaming or changing the kind of one.
    pub fn grew_since(&self, s: &Saved, undone: &UndoneBelow) -> bool {
        if s.trail > self.trail.len() || self.floor_since(s) != s.trail || self.undone_below(s) != *undone {
            return false;
        }
        self.trail[s.trail..].iter().all(|u| match *u {
            Undo::Assign(_) | Undo::Zeta(..) | Undo::Delayed(_, None) | Undo::LAssign(_, None) => true,
            Undo::SetAssignment(m, _) | Undo::Delayed(m, Some(_)) | Undo::Kind(m, _) | Undo::UserName(m, _)
            | Undo::Reassign(m, _) | Undo::Redeclare(m, _) => m >= s.mvars,
            Undo::LAssign(m, Some(_)) | Undo::LReassign(m, _) | Undo::LRedeclare(m, _) => m >= s.lmvars,
        })
    }
    /// The lowest point the trail went down to since `(undo_epoch, trail_len)`.
    pub(super) fn unchanged_trail_prefix(&self, undo_epoch: u64, trail_len: usize) -> usize {
        let first = self.undo_floors.partition_point(|&(e, _)| e <= undo_epoch);
        self.undo_floors.get(first).map_or(trail_len, |&(_, t)| t.min(trail_len)).min(self.trail.len())
    }
    /// The lowest point the trail went down to since `s` was saved.
    fn floor_since(&self, s: &Saved) -> usize {
        self.unchanged_trail_prefix(s.undo, s.trail)
    }
    /// The current state as a point.
    pub fn point(&mut self) -> Arc<Point> {
        let saved = self.save();
        self.point_for(saved)
    }
    fn point_for(&mut self, saved: Saved) -> Arc<Point> {
        let trail = saved.trail;
        let undone = (self.undone.0.span(0, saved.mvars), self.undone.1.span(0, saved.lmvars));
        let undone_mark = self.undone_marks();
        let p = Arc::new(Point { saved, undone, undone_mark, branch: std::cell::OnceCell::new() });
        if self.points.len() == self.points.capacity() {
            self.points.retain(|(_, w)| w.strong_count() > 0);
        }
        self.points.push((trail, Arc::downgrade(&p)));
        p
    }
    fn drop_point(&mut self, p: Arc<Point>) {
        drop(p);
        while self.points.last().is_some_and(|(_, w)| w.strong_count() == 0) {
            self.points.pop();
        }
    }
    fn undone_matches_point(&self, p: &Point) -> bool {
        let ((h0, e0), (h1, e1)) = p.undone_mark;
        let m_ok = (self.undone.0.history() == h0
            && (self.undone.0.epoch() == e0
                || self.undone.0.low_since(e0).is_none_or(|low| low >= p.saved.mvars)))
            || self.undone.0.span(0, p.saved.mvars) == p.undone.0;
        let l_ok = (self.undone.1.history() == h1
            && (self.undone.1.epoch() == e1
                || self.undone.1.low_since(e1).is_none_or(|low| low >= p.saved.lmvars)))
            || self.undone.1.span(0, p.saved.lmvars) == p.undone.1;
        m_ok && l_ok
    }
    fn restore_undone_for_point(&mut self, p: &Point) {
        let ((h0, e0), (h1, e1)) = p.undone_mark;
        if !(self.undone.0.history() == h0
            && (self.undone.0.epoch() == e0
                || self.undone.0.low_since(e0).is_none_or(|low| low >= p.saved.mvars)))
        {
            self.undone.0.set_span(&p.undone.0);
        }
        if !(self.undone.1.history() == h1
            && (self.undone.1.epoch() == e1
                || self.undone.1.low_since(e1).is_none_or(|low| low >= p.saved.lmvars)))
        {
            self.undone.1.set_span(&p.undone.1);
        }
    }
    /// Whether the current metavariable state is still at `p` (`goto_point(p)` would be a no-op).
    pub fn at_point(&self, p: &Point) -> bool {
        let s = &p.saved;
        p.branch.get().is_none()
            && self.trail.len() == s.trail
            && self.floor_since(s) == s.trail
            && self.mvars.len() == s.mvars as usize
            && self.lmvars.len() == s.lmvars as usize
            && self.undone_matches_point(p)
            && self.user_names.ptr_eq(&s.user_names)
            && (self.postponed.ptr_eq(&s.postponed)
                || (self.postponed.len() == s.postponed.len()
                    && self.postponed.iter().zip(s.postponed.iter()).all(|(a, b)| {
                a.lhs == b.lhs && a.rhs == b.rhs && Arc::ptr_eq(&a.origin, &b.origin)
            })))
    }
    /// Return to the state of `p`: restore the point it extends that the trail keeps and replay the entries since.
    /// Whether it replayed any: the trail then keeps the state, but not `p` itself.
    pub fn goto_point(&mut self, p: &Arc<Point>) -> bool {
        let mut chain: smallvec::SmallVec<[&Branch; 8]> = smallvec::SmallVec::new();
        let mut kept = p;
        while let Some(b) = kept.branch.get() {
            chain.push(b);
            kept = &b.base;
        }
        self.go_to_trail(Saved { exponents: p.saved.exponents, ..kept.saved.clone() });
        self.restore_undone_for_point(p);
        if chain.is_empty() { return false; }
        for b in chain.into_iter().rev() {
            for e in b.entries.iter() {
                self.replay(e);
            }
        }
        self.postponed = p.saved.postponed.clone();
        self.user_names = p.saved.user_names.clone();
        true
    }
    /// The held points above the trail length `s` restores to become branches, before the trail leaves them: each the
    /// entries since the point below it, the lowest since a point of `s`.
    fn branch_points(&mut self, s: &Saved) {
        let first = self.points.partition_point(|&(t, _)| t <= s.trail);
        let above: Vec<Arc<Point>> = self.points.drain(first..).filter_map(|(_, w)| w.upgrade()).collect();
        if above.is_empty() { return; }
        let kept = match self.points.last() {
            Some((t, w)) if *t == s.trail => w.upgrade(),
            _ => None,
        };
        let below = kept.unwrap_or_else(|| {
            let undone = (self.undone.0.span(0, s.mvars), self.undone.1.span(0, s.lmvars));
            let undone_mark = self.undone_marks();
            let q = Arc::new(Point { saved: s.clone(), undone, undone_mark, branch: std::cell::OnceCell::new() });
            self.points.push((s.trail, Arc::downgrade(&q)));
            q
        });
        for k in (0..above.len()).rev() {
            let p = &above[k];
            self.restore_trail(Saved { exponents: None, ..p.saved.clone() });
            let base = if k == 0 { below.clone() } else { above[k - 1].clone() };
            let entries = self.snap_entries(base.saved.trail).into_boxed_slice();
            let _ = p.branch.set(Branch { base, entries });
        }
    }
    /// `restore` on the way out of a checkpoint failing with `e`. Lean's `try … catch` does not run its handler for a
    /// runtime exception, so the message log is not restored: refused exponents keep their warnings.
    pub fn restore_after(&mut self, s: Saved, e: &Ex) {
        let exponents = if e.is_runtime() { None } else { s.exponents };
        self.restore(Saved { exponents, ..s });
    }
    /// Undo what happened since `s` was saved, the metavariables made since included (`undone`).
    pub fn restore(&mut self, s: Saved) {
        let ml = self.mvars.len() as u32;
        if s.mvars < ml {
            self.undone.0.undo(s.mvars, ml);
        }
        let ll = self.lmvars.len() as u32;
        if s.lmvars < ll {
            self.undone.1.undo(s.lmvars, ll);
        }
        self.go_to_trail(s);
    }
    /// Undo what happened since `p` was created, the metavariables made since included (`undone`).
    pub(crate) fn restore_point(&mut self, p: Arc<Point>) {
        self.goto_point(&p);
        let ml = self.mvars.len() as u32;
        if p.saved.mvars < ml {
            self.undone.0.undo(p.saved.mvars, ml);
        }
        let ll = self.lmvars.len() as u32;
        if p.saved.lmvars < ll {
            self.undone.1.undo(p.saved.lmvars, ll);
        }
        self.drop_point(p);
    }
    pub(crate) fn restore_point_preserving_zeta(&mut self, p: Arc<Point>) {
        let used = self.zeta_notes_since_point(&p);
        self.restore_point(p);
        for x in used {
            self.note_zeta(x);
        }
    }
    /// The let variables the running zeta-delta tracking noted since `p`.
    /// When the trail never went below `p`, scanning `self.trail[p.saved.trail..]` finds them in O(delta).
    /// Once `p` has branched or the trail went below it, fall back to all currently tracked fvars (sorted for
    /// deterministic trail order); re-noting after `goto_point(p)` is idempotent for fvars already noted at `p`.
    fn zeta_notes_since_point(&self, p: &Point) -> Vec<u32> {
        let Some(tracked) = self.zeta_tracked.as_ref() else { return Vec::new() };
        if p.branch.get().is_none()
            && self.trail.len() >= p.saved.trail
            && self.floor_since(&p.saved) == p.saved.trail
        {
            return self.trail[p.saved.trail..].iter().filter_map(|undo| match undo {
                Undo::Zeta(id, x) if *id == tracked.id && tracked.fvars.contains(x) => Some(*x),
                _ => None,
            }).collect();
        }
        let mut fvars: Vec<u32> = tracked.fvars.iter().copied().collect();
        fvars.sort_unstable();
        fvars
    }
    /// Return the assignments to `s` (a world switch: the metavariables made since stay).
    fn go_to_trail(&mut self, s: Saved) {
        if self.points.last().is_some_and(|&(t, _)| t > s.trail) {
            self.branch_points(&s);
        }
        self.restore_trail(s);
    }
    /// Unwind `self.trail` down to `target` without replacing `user_names`, `postponed`, or `refused_exponents`
    /// (used by [`Meta::goto`], which installs the target snapshot's `postponed` and `user_names` right after).
    fn restore_trail_only(&mut self, target: usize) {
        if self.trail.len() == target {
            return;
        }
        if self.snap_path.0 > target {
            self.snap_path.1.clear();
        } else {
            let keep = self.snap_path.1.partition_point(|(_, m)| *m <= target);
            self.snap_path.1.truncate(keep);
        }
        if self.trail.len() > target {
            self.assign_epoch += 1;
            self.undo_epoch += 1;
            while self.undo_floors.last().is_some_and(|&(_, t)| t >= target) { self.undo_floors.pop(); }
            self.undo_floors.push((self.undo_epoch, target));
        }
        let mut zeta_undone = false;
        let mut diagnostic_rollback = self.diagnostic_versions.rollback(target);
        while self.trail.len() > target {
            let undo = self.trail.pop().unwrap();
            if let Some(rollback) = &mut diagnostic_rollback { rollback.record(self, &undo); }
            match undo {
                Undo::Zeta(id, x) => {
                    if let Some(t) = &mut self.zeta_tracked && t.id == id {
                        zeta_undone |= t.fvars.remove(&x);
                    }
                }
                Undo::Assign(m) => {
                    self.massign[m as usize] = None;
                    self.mark_m(m);
                }
                Undo::LAssign(m, old) => {
                    self.lassign[m as usize] = old;
                    self.last_lassign_change = self.assign_epoch;
                    self.mark_l(m);
                }
                Undo::Delayed(m, old) => {
                    if let Some(old) = old { self.dassign.insert(m, *old); } else { self.dassign.remove(&m); }
                    self.mark_m(m);
                }
                Undo::UserName(m, name) => {
                    self.mvars[m as usize].user_name = name;
                    self.mark_m(m);
                }
                Undo::Kind(m, k) => {
                    self.mvars[m as usize].kind = k;
                    self.mark_m(m);
                }
                Undo::Reassign(m, v) | Undo::SetAssignment(m, v) => {
                    self.massign[m as usize] = Some(v);
                    self.mark_m(m);
                }
                Undo::LReassign(m, l) => {
                    self.lassign[m as usize] = Some(l);
                    self.last_lassign_change = self.assign_epoch;
                    self.mark_l(m);
                }
                Undo::Redeclare(m, d) => {
                    self.mvars[m as usize] = *d;
                    self.mark_m(m);
                }
                Undo::LRedeclare(m, depth) => {
                    self.lmvars[m as usize].depth = depth;
                    self.last_lassign_change = self.assign_epoch;
                    self.mark_l(m);
                }
            }
        }
        self.state_ids.truncate(self.trail.len() + 1);
        if let Some(rollback) = diagnostic_rollback {
            rollback.finish(&mut self.diagnostic_versions, self.trail.len());
        }
        if zeta_undone {
            self.clear_zeta_caches();
        }
    }
    /// Drop caches that may have observed a let-variable unfolding whose zeta-delta note was rolled back.
    fn clear_zeta_caches(&mut self) {
        self.view_epoch += 1;
        self.caches.whnf.clear();
        self.caches.diagnostic_whnf.clear();
        self.caches.unfold.clear();
        self.caches.matcher.clear();
        self.caches.clear_defeq_per_call();
        self.dq.transient.clear();
        self.caches.binding.clear();
        self.caches.infer_fvar.clear();
        self.whnf_memo.clear();
        self.infer_memo.clear();
        self.clear_config_stash();
    }
    fn restore_trail(&mut self, s: Saved) {
        if self.trail.len() == s.trail {
            if !self.postponed.ptr_eq(&s.postponed) {
                self.postponed = s.postponed;
            }
            if !self.user_names.ptr_eq(&s.user_names) {
                self.user_names = s.user_names;
            }
            if let Some(n) = s.exponents {
                self.refused_exponents.truncate(n);
            }
            return;
        }
        if self.snap_path.0 > s.trail {
            self.snap_path.1.clear();
        } else {
            // The path's trail positions increase along it.
            let keep = self.snap_path.1.partition_point(|(_, m)| *m <= s.trail);
            self.snap_path.1.truncate(keep);
        }
        if self.trail.len() > s.trail {
            self.assign_epoch += 1;
            self.undo_epoch += 1;
            while self.undo_floors.last().is_some_and(|&(_, t)| t >= s.trail) { self.undo_floors.pop(); }
            self.undo_floors.push((self.undo_epoch, s.trail));
        }
        let mut zeta_undone = false;
        let mut diagnostic_rollback = self.diagnostic_versions.rollback(s.trail);
        while self.trail.len() > s.trail {
            crate::units::unit(crate::units::Path::State);
            let undo = self.trail.pop().unwrap();
            if let Some(rollback) = &mut diagnostic_rollback { rollback.record(self, &undo); }
            match undo {
                // Lean's `SavedState.restore` restores `zetaDeltaFVarIds`.
                Undo::Zeta(id, x) => {
                    if let Some(t) = &mut self.zeta_tracked && t.id == id {
                        zeta_undone |= t.fvars.remove(&x);
                    }
                }
                Undo::Assign(m) => {
                    self.massign[m as usize] = None;
                    self.mark_m(m);
                }
                Undo::LAssign(m, old) => {
                    self.lassign[m as usize] = old;
                    self.last_lassign_change = self.assign_epoch;
                    self.mark_l(m);
                }
                Undo::Delayed(m, old) => {
                    if let Some(old) = old { self.dassign.insert(m, *old); } else { self.dassign.remove(&m); }
                    self.mark_m(m);
                }
                Undo::UserName(m, name) => {
                    self.mvars[m as usize].user_name = name;
                    self.mark_m(m);
                }
                Undo::Kind(m, k) => {
                    self.mvars[m as usize].kind = k;
                    self.mark_m(m);
                }
                Undo::Reassign(m, v) | Undo::SetAssignment(m, v) => {
                    self.massign[m as usize] = Some(v);
                    self.mark_m(m);
                }
                Undo::LReassign(m, l) => {
                    self.lassign[m as usize] = Some(l);
                    self.last_lassign_change = self.assign_epoch;
                    self.mark_l(m);
                }
                Undo::Redeclare(m, d) => {
                    self.mvars[m as usize] = *d;
                    self.mark_m(m);
                }
                Undo::LRedeclare(m, depth) => {
                    self.lmvars[m as usize].depth = depth;
                    self.last_lassign_change = self.assign_epoch;
                    self.mark_l(m);
                }
            }
        }
        self.state_ids.truncate(self.trail.len() + 1);
        if let Some(rollback) = diagnostic_rollback {
            rollback.finish(&mut self.diagnostic_versions, self.trail.len());
        }
        self.postponed = s.postponed;
        // Lean's whnf caches no terms with free variables: a reduction that unfolded a let variable no longer
        // recorded is computed again, and records it again.
        if zeta_undone {
            self.clear_zeta_caches();
        }
        self.user_names = s.user_names;
        if let Some(n) = s.exponents { self.refused_exponents.truncate(n); }
    }
    fn snap_entries(&self, from: usize) -> Vec<SnapEntry> {
        // Walk backward so repeated writes to the same metavariable keep their intermediate values;
        // replay then reproduces every trail entry 1-for-1 instead of dropping no-op writes.
        let mut entries = Vec::with_capacity(self.trail.len() - from);
        let mut cur_m: FxHashMap<u32, Expr> = FxHashMap::default();
        let mut cur_l: FxHashMap<u32, Option<Level>> = FxHashMap::default();
        let mut cur_d: FxHashMap<u32, Delayed> = FxHashMap::default();
        let mut cur_decl: FxHashMap<u32, MVarDecl> = FxHashMap::default();
        let mut cur_ldepth: FxHashMap<u32, u32> = FxHashMap::default();
        for u in self.trail[from..].iter().rev() {
            entries.push(match u {
                Undo::Assign(m) => {
                    let v = cur_m.get(m).copied().unwrap_or_else(|| self.massign[*m as usize].unwrap());
                    SnapEntry::Assign(*m, v)
                }
                Undo::SetAssignment(m, old) => {
                    let v = cur_m.get(m).copied().unwrap_or_else(|| self.massign[*m as usize].unwrap());
                    cur_m.insert(*m, *old);
                    SnapEntry::SetAssignment(*m, v)
                }
                Undo::Reassign(m, old) => {
                    let v = cur_m.get(m).copied().unwrap_or_else(|| self.massign[*m as usize].unwrap());
                    cur_m.insert(*m, *old);
                    SnapEntry::Reassign(*m, v)
                }
                Undo::LAssign(m, old) => {
                    let l = cur_l.get(m).copied().unwrap_or_else(|| self.lassign[*m as usize]);
                    cur_l.insert(*m, *old);
                    SnapEntry::LAssign(*m, l)
                }
                Undo::LReassign(m, old) => {
                    let l = cur_l.get(m).copied().unwrap_or_else(|| self.lassign[*m as usize]).unwrap();
                    cur_l.insert(*m, Some(*old));
                    SnapEntry::LReassign(*m, l)
                }
                Undo::Delayed(m, old) => {
                    let d = cur_d.get(m).cloned().unwrap_or_else(|| self.dassign[m].clone());
                    if let Some(old) = old {
                        cur_d.insert(*m, (**old).clone());
                    }
                    SnapEntry::Delayed(*m, d)
                }
                Undo::UserName(m, old) => {
                    let name = cur_decl.get(m).map_or(self.mvars[*m as usize].user_name, |d| d.user_name);
                    cur_decl.entry(*m).or_insert_with(|| self.mvars[*m as usize].clone()).user_name = *old;
                    SnapEntry::UserName(*m, name)
                }
                Undo::Kind(m, old) => {
                    let kind = cur_decl.get(m).map_or(self.mvars[*m as usize].kind, |d| d.kind);
                    cur_decl.entry(*m).or_insert_with(|| self.mvars[*m as usize].clone()).kind = *old;
                    SnapEntry::Kind(*m, kind)
                }
                Undo::Redeclare(m, old) => {
                    let decl = cur_decl.get(m).cloned().unwrap_or_else(|| self.mvars[*m as usize].clone());
                    cur_decl.insert(*m, (**old).clone());
                    SnapEntry::Redeclare(*m, Box::new(decl))
                }
                Undo::LRedeclare(m, old) => {
                    let depth = cur_ldepth.get(m).copied().unwrap_or(self.lmvars[*m as usize].depth);
                    cur_ldepth.insert(*m, *old);
                    SnapEntry::LRedeclare(*m, depth)
                }
                Undo::Zeta(id, x) => SnapEntry::Zeta(*id, *x),
            });
        }
        entries.reverse();
        entries
    }
    /// The state of the declaration before any assignment, which every later state extends.
    pub fn origin(&self) -> Saved {
        Saved { trail: 0, user_names: Default::default(), postponed: PostponedList::default(), undo: 0, mvars: 0, lmvars: 0, exponents: None }
    }
    /// Take `snap`, just returned by `snapshot(base)`, as the state's last level: the state is `base` extended by
    /// it, so that the next `snapshot` is a delta on it and a `goto` to it or past it replays nothing it holds.
    pub fn adopt_snapshot(&mut self, base: &Saved, snap: &Snap) {
        if self.snap_path.0 == base.trail && self.snap_path.1.last().is_some_and(|(l, _)| Arc::ptr_eq(&l.0.entries, &snap.0.entries)) { return; }
        let d = snap.0.depth as usize;
        let on_path = match &snap.0.parent {
            None => true,
            Some(p) => self.snap_path.0 == base.trail && self.snap_path.1.len() == d && Arc::ptr_eq(&self.snap_path.1[d - 1].0.0.entries, &p.0.entries),
        };
        if !on_path {
            self.snap_path.1.clear();
            return;
        }
        if snap.0.parent.is_none() { self.snap_path = (base.trail, Vec::new()); }
        self.snap_path.1.push((snap.clone(), self.trail.len()));
    }
    /// The registers of a task that starts now: the settings of the running one, whose caches it shares, outside the
    /// native scopes running (zeta tracking, a custom unfolding predicate on the running caller's objects).
    pub fn new_task_registers(&self) -> TaskRegisters {
        TaskRegisters {
            lctx: self.lctx,
            depth: self.depth,
            native_mctx_scopes: Vec::new(),
            level_assign_depth: self.level_assign_depth,
            transparency: self.transparency,
            eta_struct: self.eta_struct,
            smart_unfolding: self.smart_unfolding,
            zeta_delta: self.zeta_delta,
            zeta_delta_set: self.zeta_delta_set.clone(),
            config_stash: [const { None }; 8],
            zeta_tracked: None,
            whnf_let_mvar: self.whnf_let_mvar,
            infer_dep_mvar: self.infer_dep_mvar,
            infer_dep_alias: self.infer_dep_alias,
            reduction_diagnostics: Default::default(),
            at_matcher: self.at_matcher,
            can_unfold_custom: None,
            lean_fresh: self.lean_fresh,
            mvars_to_abstract: Vec::new(),
            cfg: self.cfg,
            opts: self.opts,
            hb: Heartbeats { core_init: self.hb.core_init, synth_init: self.hb.synth_init, timeout: None, units: crate::units::cost(), remainder: 0 },
            defeq_depth: self.defeq_depth,
            recursion_depth: self.recursion_depth,
            track: self.track,
            exporting: self.exporting,
            synth_pending_depth: self.synth.pending_depth,
            caches: None,
        }
    }
    /// Exchange the running task's registers with `r`.
    pub fn swap_task_registers(&mut self, r: &mut TaskRegisters) {
        use std::mem::swap;
        macro_rules! fields { ($($f:ident),* $(,)?) => { $(swap(&mut self.$f, &mut r.$f);)* } }
        fields!(lctx, depth, native_mctx_scopes, level_assign_depth, transparency, eta_struct, smart_unfolding, zeta_delta, zeta_delta_set,
            config_stash, zeta_tracked, whnf_let_mvar, infer_dep_mvar, infer_dep_alias, reduction_diagnostics, at_matcher, can_unfold_custom, lean_fresh,
            mvars_to_abstract, cfg, opts, hb, defeq_depth, recursion_depth, track, exporting);
        swap(&mut self.synth.pending_depth, &mut r.synth_pending_depth);
    }
    /// The settings under which the caches that depend on settings serve every task with the same ones: `None` when
    /// a native scope's caches are its own (zeta tracking, a custom unfolding predicate, a `zetaDeltaSet`).
    fn cache_settings(&self) -> Option<(bool, bool, bool)> {
        (self.zeta_tracked.is_none() && self.can_unfold_custom.is_none() && self.zeta_delta_set.is_empty())
            .then_some((self.eta_struct, self.zeta_delta, self.smart_unfolding))
    }
    /// After `swap_task_registers` installed the next task's registers and gave `out` the running one's: the
    /// installed caches stay when both run under the same settings and the next holds none of its own; otherwise
    /// `out` takes them, and the next task's own (or new ones) are installed.
    pub fn switch_task_caches(&mut self, out: &mut TaskRegisters, finished: bool) {
        let own = out.caches.take();
        if own.is_none() && self.cache_settings().is_some() && self.cache_settings() == out.cache_settings() { return; }
        let next = own.unwrap_or_else(|| TaskCaches {
            caches: Default::default(),
            transient: Default::default(),
            whnf_memo: self.take_whnf_memo(),
            infer_memo: self.take_infer_memo(),
        });
        let old_caches = std::mem::replace(&mut self.caches, next.caches);
        let old_transient = std::mem::replace(&mut self.dq.transient, next.transient);
        let old_whnf = std::mem::replace(&mut self.whnf_memo, next.whnf_memo);
        let old_infer = std::mem::replace(&mut self.infer_memo, next.infer_memo);
        if finished {
            self.return_whnf_memo(old_whnf);
            self.return_infer_memo(old_infer);
        } else {
            out.caches = Some(TaskCaches {
                caches: old_caches,
                transient: old_transient,
                whnf_memo: old_whnf,
                infer_memo: old_infer,
            });
        }
    }
    /// The assignments made since `base`: a delta on the deepest level of the snapshot path the state still
    /// extends.
    pub fn snapshot(&self, base: &Saved) -> Snap {
        if self.snap_path.0 == base.trail
            && let Some((parent, end)) = self.snap_path.1.last()
        {
            // Nothing since the level: the level itself.
            if self.trail.len() == *end && self.postponed.is_empty() && parent.0.postponed.is_empty()
                && self.user_names.ptr_eq(&parent.0.user_names)
            {
                let undone = self.undone_spans(base);
                if undone == parent.0.undone {
                    return parent.clone();
                }
                return Snap(Arc::new(SnapData { undone, undone_mark: self.undone_marks(), ..(*parent.0).clone() }));
            }
            return Snap(Arc::new(SnapData {
                user_names: self.user_names.clone(),
                entries: Arc::new(self.snap_entries(*end)),
                depth: parent.0.depth + 1,
                parent: Some(parent.clone()),
                postponed: self.postponed.clone(),
                undone: self.undone_spans(base),
                undone_mark: self.undone_marks(),
            }));
        }
        Snap(Arc::new(SnapData {
            user_names: self.user_names.clone(),
            entries: Arc::new(self.snap_entries(base.trail)),
            depth: 0,
            parent: None,
            postponed: self.postponed.clone(),
            undone: self.undone_spans(base),
            undone_mark: self.undone_marks(),
        }))
    }
    /// Which metavariables and universe metavariables made since `base` are undone now.
    fn undone_spans(&self, base: &Saved) -> (UndoneSpan, UndoneSpan) {
        (self.undone.0.span(base.mvars, self.mvars.len() as u32), self.undone.1.span(base.lmvars, self.lmvars.len() as u32))
    }
    #[inline(always)]
    fn undone_marks(&self) -> ((u64, u64), (u64, u64)) {
        ((self.undone.0.history(), self.undone.0.epoch()), (self.undone.1.history(), self.undone.1.epoch()))
    }
    /// Return to the state `base` extended by `snap`.
    pub fn goto(&mut self, base: &Saved, snap: &Snap) {
        // The levels the state already holds since the last `goto` (a level determines its ancestors) need no
        // replay; collect the others, deepest first.
        let path_valid = self.snap_path.0 == base.trail;
        let mut chain: smallvec::SmallVec<[&Snap; 16]> = smallvec::SmallVec::new();
        let mut k = 0;
        let mut cur = Some(snap);
        while let Some(s) = cur {
            let d = s.0.depth as usize;
            if path_valid && d < self.snap_path.1.len() && Arc::ptr_eq(&self.snap_path.1[d].0.0.entries, &s.0.entries) {
                k = d + 1;
                break;
            }
            cur = s.0.parent.as_ref();
            chain.push(s);
        }
        let trail = if k == 0 { base.trail } else { self.snap_path.1[k - 1].1 };
        if self.trail.len() != trail {
            if self.points.last().is_some_and(|&(t, _)| t > trail) {
                self.go_to_trail(Saved { trail, user_names: base.user_names.clone(), postponed: base.postponed.clone(), undo: base.undo, mvars: base.mvars, lmvars: base.lmvars, exponents: None });
            } else {
                self.restore_trail_only(trail);
            }
        }
        if k == 0 {
            self.snap_path.0 = base.trail;
            self.snap_path.1.clear();
        } else if self.snap_path.1.len() > k {
            self.snap_path.1.truncate(k);
        }
        for level in chain.into_iter().rev() {
            for e in level.0.entries.iter() {
                self.replay(e);
            }
            self.snap_path.1.push((level.clone(), self.trail.len()));
        }
        if !self.postponed.ptr_eq(&snap.0.postponed) {
            self.postponed = snap.0.postponed.clone();
        }
        if !self.user_names.ptr_eq(&snap.0.user_names) {
            self.user_names = snap.0.user_names.clone();
        }
        let ((h0, e0), (h1, e1)) = snap.0.undone_mark;
        if !(self.undone.0.history() == h0
            && (self.undone.0.epoch() == e0
                || self.undone.0.low_since(e0).is_none_or(|low| low >= snap.0.undone.0.hi)))
        {
            self.undone.0.set_span(&snap.0.undone.0);
        }
        if !(self.undone.1.history() == h1
            && (self.undone.1.epoch() == e1
                || self.undone.1.low_since(e1).is_none_or(|low| low >= snap.0.undone.1.hi)))
        {
            self.undone.1.set_span(&snap.0.undone.1);
        }
    }
    fn replay(&mut self, e: &SnapEntry) {
        crate::units::unit(crate::units::Path::State);
        match e {
            SnapEntry::Assign(m, v) => {
                if self.massign[*m as usize].is_none() {
                    self.assign(*m, *v)
                }
            }
            SnapEntry::SetAssignment(m, v) => self.set_assignment(*m, *v),
            SnapEntry::LAssign(m, l) => self.set_level_assignment(*m, *l),
            SnapEntry::LReassign(m, l) => self.lreassign(*m, *l),
            SnapEntry::Delayed(m, d) => self.assign_delayed(*m, d.fvars.clone(), d.pending),
            SnapEntry::UserName(m, name) => self.set_mvar_user_name(*m, *name),
            SnapEntry::Kind(m, k) => self.set_kind(*m, *k),
            SnapEntry::Reassign(m, v) => self.reassign_pub(*m, *v),
            SnapEntry::Redeclare(m, d) => self.redeclare_mvar_decl(*m, (**d).clone()),
            SnapEntry::LRedeclare(m, depth) => self.redeclare_lmvar(*m, *depth),
            SnapEntry::Zeta(id, x) => {
                if let Some(t) = &mut self.zeta_tracked && t.id == *id {
                    t.fvars.insert(*x);
                }
                self.push_trail(Undo::Zeta(*id, *x), false);
            }
        }
    }
    /// Drop what the reduction, defeq and instance caches hold when the reducibility statuses changed since they
    /// were filled: by an attribute, a restored environment or a Lean caller's entries. Lean keeps no `whnf` result
    /// below default transparency and starts its defeq caches per call; ours outlive both, so each lookup checks.
    #[inline]
    pub(crate) fn sync_reducibility(&mut self) {
        let v = self.info.red.version();
        if v != self.caches_red {
            self.caches_red = v;
            self.caches.whnf.clear();
            self.caches.unfold.clear();
            self.caches.matcher.clear();
            self.caches.clear_defeq_per_call();
            self.caches.defeq_closed.clear();
            self.caches.binding.clear();
            self.caches.infer.clear();
            self.caches.infer_fvar.clear();
            self.caches.dt_key.clear();
            crate::shared::clear_map(&mut self.closed_let_to_have);
            self.whnf_memo.clear();
            self.infer_memo.clear();
            self.clear_config_stash();
            self.dq.transient.clear();
            if self.xcache.red_version != v {
                self.xcache.clear_answers();
                self.xcache.red_version = v;
            }
            self.xcands.clear();
            self.synth.clear_answers();
            self.synth.clear_scope_caches();
        }
    }
    /// Lean's `postponeIsLevelDefEq`.
    pub fn add_postponed(&mut self, lhs: Level, rhs: Level) {
        self.trace_leaf(trace::Class::LevelDefEqStuck, |_| crate::md![msg_data::MsgData::Level(lhs), " =?= ", msg_data::MsgData::Level(rhs)]);
        self.postponed.push(Postponed::native(lhs, rhs, self.reference.clone(), self.defeq_context));
    }
    pub fn take_postponed(&mut self) -> Vec<Postponed> {
        self.postponed.take_vec()
    }

    // Universe levels.

    pub fn instantiate_level(&mut self, l: Level) -> Level {
        if !self.st.lv.has_mvar(l) {
            return l;
        }
        match self.st.lv.get(l) {
            LNode::MVar(m) => match self.lassign[m as usize] {
                Some(v) => {
                    let v2 = self.instantiate_level(v);
                    if v2 != v {
                        self.lassign[m as usize] = Some(v2);
                        self.push_trail(Undo::LReassign(m, v), false);
                        self.mark_l(m);
                    }
                    v2
                }
                None => l,
            },
            // The C++ `update*` of `instantiateMVars`: an unchanged level is kept as it is, a changed one rebuilt with
            // `mk_max`/`mk_imax`.
            LNode::Succ(a) => {
                let a2 = self.instantiate_level(a);
                if a2 == a { l } else { self.st.lv.succ(a2) }
            }
            LNode::Max(a, b) => {
                let a2 = self.instantiate_level(a);
                let b2 = self.instantiate_level(b);
                if a2 == a && b2 == b { l } else { self.st.lv.max_core(a2, b2) }
            }
            LNode::IMax(a, b) => {
                let a2 = self.instantiate_level(a);
                let b2 = self.instantiate_level(b);
                if a2 == a && b2 == b { l } else { self.st.lv.imax_core(a2, b2) }
            }
            _ => l,
        }
    }
    /// `Level.normLt u v` on the levels as they are, assigned metavariables included.
    pub fn level_norm_lt(&self, u: Level, v: Level) -> bool {
        let lmvars = &self.lmvars;
        let names = &self.st.names;
        self.st.lv.norm_lt(names, &|a, b| lmvar_lt(names, lmvars, a, b), u, v)
    }
    pub fn normalize_level(&mut self, l: Level) -> Level {
        let l = self.instantiate_level(l);
        let lmvars = &self.lmvars;
        let names = &self.st.names;
        self.st.lv.normalize(names, &|a, b| lmvar_lt(names, lmvars, a, b), l)
    }

    pub fn fresh_name(&mut self, base: &str) -> Name {
        self.fresh += 1;
        let n = self.st.names.of(base);
        self.st.names.num(n, self.fresh)
    }

    pub fn with_transparency<T>(&mut self, t: Transparency, f: impl FnOnce(&mut Self) -> T) -> T {
        let old = self.transparency;
        self.transparency = t;
        let r = f(self);
        self.transparency = old;
        r
    }
    fn take_whnf_memo(&mut self) -> WhnfMemo {
        if let Some(mut memo) = self.free_whnf_memos.pop() {
            memo.clear();
            memo
        } else {
            empty_whnf_memo()
        }
    }

    fn return_whnf_memo(&mut self, memo: WhnfMemo) {
        if self.free_whnf_memos.len() < 4 {
            self.free_whnf_memos.push(memo);
        }
    }

    fn take_infer_memo(&mut self) -> InferMemo {
        if let Some(mut memo) = self.free_infer_memos.pop() {
            memo.clear();
            memo
        } else {
            empty_infer_memo()
        }
    }

    fn return_infer_memo(&mut self, memo: InferMemo) {
        if self.free_infer_memos.len() < 4 {
            self.free_infer_memos.push(memo);
        }
    }

    pub(crate) fn clear_config_stash(&mut self) {
        self.config_stash = [const { None }; 8];
    }
    #[inline]
    pub(super) fn config_stashable(&self) -> bool {
        self.zeta_delta_set.is_empty() && self.can_unfold_custom.is_none() && self.zeta_tracked.is_none()
    }
    #[inline]
    pub(super) fn config_slot(eta_struct: bool, zeta_delta: bool, smart_unfolding: bool) -> usize {
        (eta_struct as usize) * 4 + (zeta_delta as usize) * 2 + (smart_unfolding as usize)
    }

    /// Run `f` with structure eta on or off. Under stashable configurations the caches for each
    /// `(eta_struct, zeta_delta, smart_unfolding)` setting stay warm in `config_stash`.
    pub fn enter_eta_struct(&mut self, on: bool) -> EtaSaved {
        assert_ne!(self.eta_struct, on, "an eta_struct change");
        let ticks = self.caches.ticks;
        if self.config_stashable() {
            let old_slot = Self::config_slot(self.eta_struct, self.zeta_delta, self.smart_unfolding);
            let new_slot = Self::config_slot(on, self.zeta_delta, self.smart_unfolding);
            let target = self.config_stash[new_slot].take().unwrap_or_else(|| (Box::default(), self.take_whnf_memo()));
            let cur = (std::mem::replace(&mut self.caches, target.0), std::mem::replace(&mut self.whnf_memo, target.1));
            self.caches.ticks = ticks;
            if let Some((_, displaced)) = self.config_stash[old_slot].replace(cur) {
                self.return_whnf_memo(displaced);
            }
            self.eta_struct = on;
            return EtaSaved { stashed: true, held: None };
        }
        let caches = std::mem::take(&mut self.caches);
        self.caches.ticks = ticks;
        let fresh = self.take_whnf_memo();
        let memo = std::mem::replace(&mut self.whnf_memo, fresh);
        self.eta_struct = on;
        EtaSaved { stashed: false, held: Some((caches, memo)) }
    }
    pub fn exit_eta_struct(&mut self, saved: EtaSaved) {
        let cur_on = self.eta_struct;
        let back_on = !cur_on;
        let ticks = self.caches.ticks;
        if saved.stashed {
            let cur_slot = Self::config_slot(cur_on, self.zeta_delta, self.smart_unfolding);
            let back_slot = Self::config_slot(back_on, self.zeta_delta, self.smart_unfolding);
            let target = self.config_stash[back_slot].take().unwrap_or_else(|| (Box::default(), self.take_whnf_memo()));
            let mine = (std::mem::replace(&mut self.caches, target.0), std::mem::replace(&mut self.whnf_memo, target.1));
            self.caches.ticks = ticks;
            if self.config_stashable() {
                if let Some((_, displaced)) = self.config_stash[cur_slot].replace(mine) {
                    self.return_whnf_memo(displaced);
                }
            } else {
                self.return_whnf_memo(mine.1);
            }
            self.eta_struct = back_on;
            return;
        }
        self.eta_struct = back_on;
        let (caches, memo) = saved.held.expect("direct EtaSaved caches");
        self.caches = caches;
        self.caches.ticks = ticks;
        let old = std::mem::replace(&mut self.whnf_memo, memo);
        self.return_whnf_memo(old);
    }
    pub fn with_eta_struct<T>(&mut self, on: bool, f: impl FnOnce(&mut Self) -> T) -> T {
        if self.eta_struct == on {
            return f(self);
        }
        let saved = self.enter_eta_struct(on);
        let r = f(self);
        self.exit_eta_struct(saved);
        r
    }
    fn take_custom_caches(&mut self) -> Box<inst::Caches> {
        if let Some(mut caches) = self.free_custom_caches.pop() {
            caches.clear();
            caches
        } else {
            Box::default()
        }
    }
    fn return_custom_caches(&mut self, mut caches: Box<inst::Caches>) {
        if self.free_custom_caches.len() < 2 {
            caches.clear();
            self.free_custom_caches.push(caches);
        }
    }
    /// Unfold definitions as `p` says (Lean's `withCanUnfoldPred`) until `exit_can_unfold`, on fresh caches: the
    /// caches hold results of the transparency's predicate.
    pub fn enter_can_unfold(&mut self, p: CanUnfold) -> CanUnfoldSaved {
        let ticks = self.caches.ticks;
        let fresh_c = self.take_custom_caches();
        let caches = std::mem::replace(&mut self.caches, fresh_c);
        self.caches.ticks = ticks;
        let fresh_w = self.take_whnf_memo();
        let fresh_i = self.take_infer_memo();
        let memo = std::mem::replace(&mut self.whnf_memo, fresh_w);
        let infer_memo = std::mem::replace(&mut self.infer_memo, fresh_i);
        CanUnfoldSaved { p: self.can_unfold_custom.replace(p), caches, memo, infer_memo }
    }
    /// Unfold definitions by the transparency alone until `exit_can_unfold` restores the custom predicate, if any, on
    /// fresh caches (Lean's fresh `Meta.Context` of a `realizeValue`).
    pub fn suspend_can_unfold(&mut self) -> Option<CanUnfoldSaved> {
        self.can_unfold_custom.as_ref()?;
        let ticks = self.caches.ticks;
        let fresh_c = self.take_custom_caches();
        let caches = std::mem::replace(&mut self.caches, fresh_c);
        self.caches.ticks = ticks;
        let fresh_w = self.take_whnf_memo();
        let fresh_i = self.take_infer_memo();
        let memo = std::mem::replace(&mut self.whnf_memo, fresh_w);
        let infer_memo = std::mem::replace(&mut self.infer_memo, fresh_i);
        Some(CanUnfoldSaved { p: self.can_unfold_custom.take(), caches, memo, infer_memo })
    }
    pub fn exit_can_unfold(&mut self, saved: CanUnfoldSaved) {
        let ticks = self.caches.ticks;
        let old_c = std::mem::replace(&mut self.caches, saved.caches);
        self.caches.ticks = ticks;
        self.return_custom_caches(old_c);
        let old_w = std::mem::replace(&mut self.whnf_memo, saved.memo);
        let old_i = std::mem::replace(&mut self.infer_memo, saved.infer_memo);
        self.return_whnf_memo(old_w);
        self.return_infer_memo(old_i);
        self.can_unfold_custom = saved.p;
    }
    /// Run `f` with Lean's `smartUnfolding` as `on`, on fresh caches under a setting other than the current one (as
    /// `with_eta_struct`).
    pub fn with_smart_unfolding<T>(&mut self, on: bool, f: impl FnOnce(&mut Self) -> T) -> T {
        let saved = self.enter_smart_unfolding(on);
        let result = f(self);
        self.exit_smart_unfolding(saved);
        result
    }

    pub fn enter_smart_unfolding(&mut self, enabled: bool) -> Option<Box<SmartUnfoldingSaved>> {
        (self.smart_unfolding != enabled).then(|| {
            let ticks = self.caches.ticks;
            if self.config_stashable() {
                let old_slot = Self::config_slot(self.eta_struct, self.zeta_delta, self.smart_unfolding);
                let new_slot = Self::config_slot(self.eta_struct, self.zeta_delta, enabled);
                let target = self.config_stash[new_slot].take().unwrap_or_else(|| (Box::default(), self.take_whnf_memo()));
                let cur = (std::mem::replace(&mut self.caches, target.0), std::mem::replace(&mut self.whnf_memo, target.1));
                self.caches.ticks = ticks;
                if let Some((_, displaced)) = self.config_stash[old_slot].replace(cur) {
                    self.return_whnf_memo(displaced);
                }
                return Box::new(SmartUnfoldingSaved {
                    enabled: std::mem::replace(&mut self.smart_unfolding, enabled),
                    stashed: true,
                    held: None,
                });
            }
            let caches = std::mem::take(&mut self.caches);
            self.caches.ticks = ticks;
            let fresh = self.take_whnf_memo();
            Box::new(SmartUnfoldingSaved {
                enabled: std::mem::replace(&mut self.smart_unfolding, enabled),
                stashed: false,
                held: Some((caches, std::mem::replace(&mut self.whnf_memo, fresh))),
            })
        })
    }

    pub fn exit_smart_unfolding(&mut self, saved: Option<Box<SmartUnfoldingSaved>>) {
        if let Some(saved) = saved {
            let ticks = self.caches.ticks;
            if saved.stashed {
                let cur_slot = Self::config_slot(self.eta_struct, self.zeta_delta, self.smart_unfolding);
                let back_slot = Self::config_slot(self.eta_struct, self.zeta_delta, saved.enabled);
                let target = self.config_stash[back_slot].take().unwrap_or_else(|| (Box::default(), self.take_whnf_memo()));
                let mine = (std::mem::replace(&mut self.caches, target.0), std::mem::replace(&mut self.whnf_memo, target.1));
                self.caches.ticks = ticks;
                if self.config_stashable() {
                    if let Some((_, displaced)) = self.config_stash[cur_slot].replace(mine) {
                        self.return_whnf_memo(displaced);
                    }
                } else {
                    self.return_whnf_memo(mine.1);
                }
                self.smart_unfolding = saved.enabled;
                return;
            }
            self.smart_unfolding = saved.enabled;
            let (caches, memo) = saved.held.expect("direct SmartUnfoldingSaved caches");
            self.caches = caches;
            self.caches.ticks = ticks;
            let old = std::mem::replace(&mut self.whnf_memo, memo);
            self.return_whnf_memo(old);
        }
    }
    /// Run `f` with Lean's `zetaDelta` as `on` and `zetaDeltaSet` as `set`.
    pub fn with_zeta_delta<T>(&mut self, on: bool, set: FxHashSet<u32>, f: impl FnOnce(&mut Self) -> T) -> T {
        if self.zeta_delta == on && self.zeta_delta_set == set {
            return f(self);
        }
        let saved = self.enter_zeta_delta(on, set);
        let r = f(self);
        self.exit_zeta_delta(saved);
        r
    }
    /// Switch to Lean's `zetaDelta` as `on` and `zetaDeltaSet` as `set` until `exit_zeta_delta`. Lean keys its caches
    /// by the configuration and starts fresh ones for a nonempty `zetaDeltaSet`: the caches of each setting with an
    /// empty set are kept across switches (under structure eta), those of a nonempty set dropped on exit.
    pub fn enter_zeta_delta(&mut self, on: bool, set: FxHashSet<u32>) -> ZetaSaved {
        let ticks = self.caches.ticks;
        let stash_in = self.config_stashable() && set.is_empty();
        if stash_in {
            let old_slot = Self::config_slot(self.eta_struct, self.zeta_delta, self.smart_unfolding);
            let new_slot = Self::config_slot(self.eta_struct, on, self.smart_unfolding);
            let target = self.config_stash[new_slot].take().unwrap_or_else(|| (Box::default(), self.take_whnf_memo()));
            let cur = (std::mem::replace(&mut self.caches, target.0), std::mem::replace(&mut self.whnf_memo, target.1));
            self.caches.ticks = ticks;
            if let Some((_, displaced)) = self.config_stash[old_slot].replace(cur) {
                self.return_whnf_memo(displaced);
            }
            let prev_on = std::mem::replace(&mut self.zeta_delta, on);
            let prev_set = std::mem::replace(&mut self.zeta_delta_set, set);
            return ZetaSaved { on: prev_on, set: prev_set, stashed: true, held: None, transient: None };
        }
        let target = (Box::default(), self.take_whnf_memo());
        let cur = (std::mem::replace(&mut self.caches, target.0), std::mem::replace(&mut self.whnf_memo, target.1));
        self.caches.ticks = ticks;
        let prev_on = std::mem::replace(&mut self.zeta_delta, on);
        let prev_set = std::mem::replace(&mut self.zeta_delta_set, set);
        // Lean's `withZetaDeltaSet` runs a nonempty set on fresh caches (`withFreshCache`), the transient one included;
        // the `synthInstance` answers of a set are keyed by it instead (`synth_cache_flags`).
        let transient = (!self.zeta_delta_set.is_empty()).then(|| std::mem::take(&mut self.dq.transient));
        ZetaSaved { on: prev_on, set: prev_set, stashed: false, held: Some(cur), transient }
    }
    pub fn exit_zeta_delta(&mut self, saved: ZetaSaved) {
        let ticks = self.caches.ticks;
        if saved.stashed {
            let cur_slot = Self::config_slot(self.eta_struct, self.zeta_delta, self.smart_unfolding);
            let back_slot = Self::config_slot(self.eta_struct, saved.on, self.smart_unfolding);
            let target = self.config_stash[back_slot].take().unwrap_or_else(|| (Box::default(), self.take_whnf_memo()));
            let mine = (std::mem::replace(&mut self.caches, target.0), std::mem::replace(&mut self.whnf_memo, target.1));
            self.caches.ticks = ticks;
            if self.config_stashable() {
                if let Some((_, displaced)) = self.config_stash[cur_slot].replace(mine) {
                    self.return_whnf_memo(displaced);
                }
            } else {
                self.return_whnf_memo(mine.1);
            }
            self.zeta_delta = saved.on;
            self.zeta_delta_set = saved.set;
            return;
        }
        let back = saved.held.expect("direct ZetaSaved caches");
        let mine = (std::mem::replace(&mut self.caches, back.0), std::mem::replace(&mut self.whnf_memo, back.1));
        self.caches.ticks = ticks;
        self.return_whnf_memo(mine.1);
        if let Some(t) = saved.transient {
            self.dq.transient = t;
        }
        self.zeta_delta = saved.on;
        self.zeta_delta_set = saved.set;
    }
    /// Lean's `withTrackingZetaDelta`: `f`'s result and the let variables `whnf` unfolded in it, on fresh caches so
    /// that no cached result hides an unfolding.
    pub fn with_zeta_delta_tracking<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> (T, FxHashSet<u32>) {
        let saved = self.enter_zeta_tracking();
        let r = f(self);
        (r, self.exit_zeta_tracking(saved))
    }
    /// Fresh reduction caches (whnf, inference, defeq), returning the ones in force.
    fn reset_reduction_caches(&mut self) -> (Box<inst::Caches>, WhnfMemo, InferMemo) {
        let ticks = self.caches.ticks;
        let caches = std::mem::take(&mut self.caches);
        self.caches.ticks = ticks;
        let fresh_w = self.take_whnf_memo();
        let fresh_i = self.take_infer_memo();
        let memo = std::mem::replace(&mut self.whnf_memo, fresh_w);
        let infer_memo = std::mem::replace(&mut self.infer_memo, fresh_i);
        (caches, memo, infer_memo)
    }

    /// Run Meta operations with the exported constants and their exposed bodies.
    pub fn with_exported_lookup<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
        let saved = self.enter_view(true);
        let result = run(self);
        self.leave_view(saved);
        result
    }

    /// Look constants up in the module's exported view (`exported`, Lean's `isExporting` environment of a `module`
    /// file) or in the declaration's until `leave_view`, with `exporting` set to match.
    pub fn enter_view(&mut self, exported: bool) -> Option<ViewSaved> {
        let view = if exported { View::Exported } else { View::Declaration };
        let in_view = self.view == view || exported && !self.is_export_module();
        if in_view && self.exporting == exported {
            return None;
        }
        let saved = ViewSaved { view: self.view, exporting: self.exporting, public_scope: self.in_public_scope };
        if !in_view {
            self.switch_view(view);
            self.in_public_scope = false;
        }
        self.exporting = exported;
        Some(saved)
    }

    /// Elaborate natively in a `module` file's public scope until `leave_view`: while `exporting`, a definition whose
    /// body is not exposed is seen as its axiom; leaving the exporting context (`withoutExporting`) puts the
    /// declaration's view back in force until `exporting` is set again (`set_exporting`).
    pub fn enter_public_view(&mut self) -> Option<ViewSaved> {
        if self.in_public_scope || !self.is_export_module() {
            return None;
        }
        let saved = ViewSaved { view: self.view, exporting: self.exporting, public_scope: self.in_public_scope };
        self.in_public_scope = true;
        self.switch_view(if self.exporting { View::Public } else { View::Declaration });
        Some(saved)
    }

    /// Go back to the view `enter_view` or `enter_public_view` left.
    pub fn leave_view(&mut self, saved: Option<ViewSaved>) {
        let Some(saved) = saved else { return };
        self.switch_view(saved.view);
        self.exporting = saved.exporting;
        self.in_public_scope = saved.public_scope;
    }

    /// Lean's `setExporting`. In a public scope the view follows: the public view while exporting, the
    /// declaration's otherwise.
    pub fn set_exporting(&mut self, exporting: bool) {
        self.exporting = exporting;
        if self.in_public_scope {
            self.switch_view(if exporting { View::Public } else { View::Declaration });
        }
    }

    /// Put `view` in force. Each view has its own reduction state, kept while another is in force and taken up
    /// again while what it depends on stays (`ViewStamp`); the replay log stays with the declaration's view. The
    /// declaration's view and the public one share the instance synthesis state: synthesis unfolds at `instances`
    /// transparency, where a definition whose body is not exposed does not unfold in either.
    fn switch_view(&mut self, view: View) {
        if self.view == view {
            return;
        }
        let shared = matches!((self.view, view), (View::Declaration, View::Public) | (View::Public, View::Declaration));
        let stamp = self.view_stamp();
        let mut state = match self.stashed_views[view as usize].take() {
            Some((at, state)) if at == stamp => state,
            Some((_, mut state)) => {
                self.reset_view_state(&mut state, shared);
                state
            }
            None => Box::new(self.fresh_view_state(shared)),
        };
        if !shared && !state.synthesis {
            self.take_shared_synthesis(view, stamp, &mut state);
        }
        let left = self.swap_view_state(state, !shared);
        self.stashed_views[self.view as usize] = Some((stamp, left));
        self.view = view;
        self.exported_lookup = view == View::Exported;
    }

    fn view_stamp(&self) -> ViewStamp {
        let settings = [self.eta_struct, self.smart_unfolding, self.can_unfold_custom.is_none(), self.zeta_delta,
            self.zeta_delta_set.is_empty(), self.zeta_tracked.is_none()];
        (self.view_epoch, self.env.revision(), self.environment_generation, self.aux.revision(), self.info.red.version(),
            self.entries_version, settings)
    }

    /// A view's reduction state, before any reduction; with `shared`, its synthesis state is a placeholder, the shared
    /// one staying in force.
    fn fresh_view_state(&self, shared: bool) -> ViewState {
        let xcands = if shared {
            Default::default()
        } else {
            self.xcands.environment(self.info.instances.len())
        };
        ViewState {
            caches: Default::default(), syntactic: Box::default(), closed_let_to_have: FxHashMap::default(), whnf_memo: empty_whnf_memo(), infer_memo: empty_infer_memo(), dq: Default::default(),
            config_stash: [const { None }; 8], synth: Default::default(), xcands, synthesis: !shared,
        }
    }

    /// Give `state`, the placeholder synthesis state `view` kept while it shared the other view's, the synthesis state
    /// the declaration's and the public view share: kept with the other one's state when that one was left for the
    /// exported view, else a new one, as for a stale state.
    fn take_shared_synthesis(&mut self, view: View, stamp: ViewStamp, state: &mut ViewState) {
        let other = match view {
            View::Declaration => View::Public,
            View::Public => View::Declaration,
            View::Exported => unreachable!("the exported view shares no synthesis state"),
        };
        match self.stashed_views[other as usize].as_mut() {
            Some((at, o)) if *at == stamp && o.synthesis => {
                std::mem::swap(&mut o.synth, &mut state.synth);
                std::mem::swap(&mut o.xcands, &mut state.xcands);
                o.synthesis = false;
            }
            _ => {
                state.synth = Default::default();
                state.xcands = self.xcands.environment(self.info.instances.len());
            }
        }
        state.synthesis = true;
    }

    /// Clear a stale `ViewState` in place, reusing its `whnf_memo` and `infer_memo` allocations.
    fn reset_view_state(&self, state: &mut ViewState, shared: bool) {
        state.caches = Default::default();
        state.syntactic.clear();
        crate::shared::clear_map(&mut state.closed_let_to_have);
        state.whnf_memo.clear();
        state.infer_memo.clear();
        state.dq = Default::default();
        state.config_stash = [const { None }; 8];
        state.synth = Default::default();
        if shared {
            state.xcands = Default::default();
        } else {
            state.xcands = self.xcands.environment(self.info.instances.len());
        }
        state.synthesis = !shared;
    }

    /// Put `state` in force, the caches' tick count and the synthesis depth going on: the state it replaced.
    /// Put `state` in force, its synthesis state with `instances`: the state it replaced.
    fn swap_view_state(&mut self, mut state: Box<ViewState>, instances: bool) -> Box<ViewState> {
        std::mem::swap(&mut state.caches, &mut self.caches);
        std::mem::swap(&mut state.syntactic, &mut self.syntactic);
        std::mem::swap(&mut state.closed_let_to_have, &mut self.closed_let_to_have);
        std::mem::swap(&mut state.whnf_memo, &mut self.whnf_memo);
        std::mem::swap(&mut state.infer_memo, &mut self.infer_memo);
        std::mem::swap(&mut state.dq, &mut self.dq);
        std::mem::swap(&mut state.config_stash, &mut self.config_stash);
        self.caches.ticks = state.caches.ticks;
        if instances {
            debug_assert!(state.synthesis, "a placeholder synthesis state put in force");
            std::mem::swap(&mut state.synth, &mut self.synth);
            std::mem::swap(&mut state.xcands, &mut self.xcands);
            self.synth.pending_depth = state.synth.pending_depth;
        }
        state
    }
    /// Record that `whnf` unfolded the let variable `x`, when tracked (`trackZetaDelta`), undone by `restore`.
    pub(crate) fn note_zeta(&mut self, x: u32) {
        if let Some(t) = &mut self.zeta_tracked
            && t.fvars.insert(x)
        {
            let id = t.id;
            self.push_trail(Undo::Zeta(id, x), false);
        }
    }
    /// Whether the running zeta-delta tracking has seen `whnf` unfold the let variable `x`.
    pub fn zeta_tracked_contains(&self, x: u32) -> bool {
        self.zeta_tracked.as_ref().is_some_and(|t| t.fvars.contains(&x))
    }
    /// Track the let variables `whnf` unfolds until `exit_zeta_tracking`, on fresh caches.
    pub fn enter_zeta_tracking(&mut self) -> ZetaTrackSaved {
        let entry_trail = self.trail.len();
        let entry_undo = self.undo_epoch;
        let (caches, memo, infer_memo) = self.reset_reduction_caches();
        self.next_zeta_tracking_id += 1;
        let outer = self.zeta_tracked.replace(ZetaTracking { id: self.next_zeta_tracking_id, fvars: FxHashSet::default() });
        let transient = std::mem::take(&mut self.dq.transient);
        let synth = std::mem::take(&mut self.synth.cache);
        ZetaTrackSaved { outer, entry_trail, entry_undo, caches, transient, memo, infer_memo, synth }
    }
    /// The let variables `whnf` unfolded since `enter_zeta_tracking`. An enclosing tracking's set is restored
    /// unconditionally (`withResetZetaDeltaFVarIds`), reconciling the trail if the inner scope rewound below entry.
    pub fn exit_zeta_tracking(&mut self, saved: ZetaTrackSaved) -> FxHashSet<u32> {
        let tracking = std::mem::replace(&mut self.zeta_tracked, saved.outer);
        let ticks = self.caches.ticks;
        self.caches = saved.caches;
        self.caches.ticks = ticks;
        let old_w = std::mem::replace(&mut self.whnf_memo, saved.memo);
        let old_i = std::mem::replace(&mut self.infer_memo, saved.infer_memo);
        self.return_whnf_memo(old_w);
        self.return_infer_memo(old_i);
        self.dq.transient = saved.transient;
        self.synth.cache = saved.synth;
        let intact = self.unchanged_trail_prefix(saved.entry_undo, saved.entry_trail) >= saved.entry_trail;
        let mut neutralized = false;
        let mut missing: Vec<u32> = Vec::new();
        let mut outer_id = 0u64;
        if let Some(outer) = &self.zeta_tracked {
            outer_id = outer.id;
            if !intact {
                let mut present = FxHashSet::default();
                for u in &mut self.trail {
                    if let Undo::Zeta(uid, x) = u && *uid == outer_id {
                        if outer.fvars.contains(x) && present.insert(*x) {
                            // Keep the surviving undo entry for each tracked fvar.
                        } else {
                            // A sibling branch recorded `x` for `outer` (or duplicated it), while
                            // `withResetZetaDeltaFVarIds` restores `outer`'s saved set. Keep the
                            // trail slot while retiring its tracker ID (`0` is never assigned).
                            *uid = 0;
                            neutralized = true;
                        }
                    }
                }
                missing = outer.fvars.iter().copied()
                    .filter(|x| !present.contains(x))
                    .collect();
            } else {
                // Entry prefix survived intact, so all of `outer.fvars` already have undo entries
                // below `entry_trail`; any `Undo::Zeta(id, _)` appended above it came from replaying
                // a branch extending the entry prefix and must be retired.
                for u in &mut self.trail[saved.entry_trail..] {
                    if let Undo::Zeta(uid, _) = u && *uid == outer_id {
                        *uid = 0;
                        neutralized = true;
                    }
                }
            }
        }
        if neutralized {
            self.snap_path.1.clear();
        }
        if !missing.is_empty() {
            missing.sort_unstable();
            for x in missing {
                self.push_trail(Undo::Zeta(outer_id, x), false);
            }
        }
        tracking.map(|t| t.fvars).unwrap_or_default()
    }
    /// Run `f` with the current local context restored afterwards.
    pub fn scoped<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let old = self.lctx;
        let r = f(self);
        self.lctx = old;
        r
    }
    /// Start a fresh metavariable scope with read-only outer variables and no postponed levels.
    pub fn enter_depth_scope(&mut self) -> DepthScope {
        let postponed = std::mem::take(&mut self.postponed);
        let saved = Saved { trail: self.trail.len(), user_names: self.user_names.clone(), postponed: PostponedList::default(), undo: self.undo_epoch,
            mvars: self.mvars.len() as u32, lmvars: self.lmvars.len() as u32, exponents: None };
        let point = self.point_for(saved);
        let level_assign_depth = std::mem::replace(&mut self.level_assign_depth, self.depth + 1);
        self.next_native_mctx_scope += 1;
        let id = self.next_native_mctx_scope;
        self.native_mctx_scopes.push(id);
        self.depth += 1;
        DepthScope { point, postponed, level_assign_depth, id }
    }

    /// Leave the scope: its assignments are undone, its metavariables stay made (`withNewMCtxDepth`), and the let
    /// variables `whnf` unfolded in it stay noted: `withNewMCtxDepth` restores the metavariable context alone, not
    /// `zetaDeltaFVarIds`.
    pub fn exit_depth_scope(&mut self, scope: DepthScope) {
        assert_eq!(self.native_mctx_scopes.pop(), Some(scope.id));
        self.depth -= 1;
        self.level_assign_depth = scope.level_assign_depth;
        let used = self.zeta_notes_since_point(&scope.point);
        self.goto_point(&scope.point);
        self.postponed = scope.postponed;
        self.drop_point(scope.point);
        for x in used {
            self.note_zeta(x);
        }
    }

    pub fn new_depth<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let scope = self.enter_depth_scope();
        let r = f(self);
        self.exit_depth_scope(scope);
        r
    }
    /// Run `f`; restore the metavariable state if it fails or returns false.
    pub fn commit_when(&mut self, f: impl FnOnce(&mut Self) -> R<bool>) -> R<bool> {
        let s = self.save();
        match f(self) {
            Ok(true) => Ok(true),
            Ok(false) => {
                self.restore(s);
                Ok(false)
            }
            Err(e) => {
                self.restore_after(s, &e);
                Err(e)
            }
        }
    }
    pub fn try_or_restore<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let s = self.save();
        let r = f(self);
        if let Err(e) = &r {
            self.restore_after(s, e);
        }
        r
    }

    pub fn n(&mut self, s: &str) -> Name {
        self.st.names.of(s)
    }
}

/// The names Lean gives the auxiliary declarations of a definition `f`: `f.match_1`, `f.proof_1`,
/// equation lemmas `f.eq_1` and `f.eq_def`, functional induction and cases principles.
fn is_aux_component(s: &str) -> bool {
    let numbered = |p: &str| s.strip_prefix(p).is_some_and(|d| !d.is_empty() && d.bytes().all(|b| b.is_ascii_digit()));
    numbered("match_")
        || numbered("proof_")
        || numbered("eq_")
        || matches!(
            s,
            "eq_def" | "eq_unfold" | "induct" | "induct_unfolding" | "mutual_induct" | "mutual_induct_unfolding" | "fun_cases" | "fun_cases_unfolding" | "congr_simp"
        )
}

#[cfg(test)]
mod find_tests {
    use super::*;
    use crate::env::{Const, Kind};

    #[test]
    fn repeated_constant_reads_record_prefixes_in_each_declaration() {
        let mut st = Store::empty();
        let prefix = st.names.of("A");
        let name = st.names.of("A.x");
        let c = Const { name, lparams: Vec::new(), ty: st.prop(), kind: Kind::Axiom, unsafe_: false };
        let mut m = Meta::new(st, Env::from_consts(vec![c]), Info::default());
        let first = m.found.clone();
        for _ in 0..2 { assert!(m.find(name).is_some()); }
        m.reset();
        assert!(!m.found.borrow().contains(name));
        assert!(m.find(name).is_some());
        for set in [&first, &m.found] {
            assert!(set.borrow().contains(name));
            assert!(set.borrow().contains(prefix));
        }
    }

    #[test]
    fn find_revision_moves_with_what_find_reads() {
        let mut st = Store::empty();
        let name = st.names.of("A.x");
        let aux = st.names.of("A.y");
        let c = Const { name, lparams: Vec::new(), ty: st.prop(), kind: Kind::Axiom, unsafe_: false };
        let mut m = Meta::new(st, Env::from_consts(vec![c.clone()]), Info::default());
        // Without the modules no constant is an imported module's.
        assert!(!m.finds_imported(name));
        let revision = |m: &Meta| m.find_revision().1;
        let r0 = revision(&m);
        assert!(r0 == revision(&m));
        m.set_hidden_names(&[name]);
        let r1 = revision(&m);
        assert!(r1 != r0);
        m.aux.push(Const { name: aux, ..c }, crate::modules::Exported::AsIs);
        let r2 = revision(&m);
        assert!(r2 != r1);
        m.view = View::Exported;
        assert!(revision(&m) != r2);
        m.view = View::Declaration;
        assert!(revision(&m) == r2);
        let found = m.find_revision().0.clone();
        m.reset();
        assert!(!Arc::ptr_eq(&found, m.find_revision().0));
    }
}

#[cfg(test)]
mod depth_scope_tests {
    use super::*;

    #[test]
    fn zeta_rollback_respects_tracking_scopes() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
        let outer = m.enter_zeta_tracking();
        m.note_zeta(1);
        let saved = m.save();
        let inner = m.enter_zeta_tracking();
        m.note_zeta(1);
        m.note_zeta(2);
        let inner_used = m.exit_zeta_tracking(inner);
        assert_eq!(inner_used, [1, 2].into_iter().collect());
        m.note_zeta(3);
        m.restore(saved);
        let outer_used = m.exit_zeta_tracking(outer);
        assert_eq!(outer_used, [1].into_iter().collect());
    }

    /// A depth scope's exit undoes its assignments but keeps what it noted unfolded (`withNewMCtxDepth`), while a
    /// checkpoint's restore undoes both.
    #[test]
    fn depth_scopes_keep_zeta_notes() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
        let tracking = m.enter_zeta_tracking();
        let scope = m.enter_depth_scope();
        m.note_zeta(1);
        m.exit_depth_scope(scope);
        assert!(m.zeta_tracked_contains(1));
        let saved = m.save();
        let scope = m.enter_depth_scope();
        m.note_zeta(2);
        m.exit_depth_scope(scope);
        m.restore(saved);
        assert!(!m.zeta_tracked_contains(2));
        assert_eq!(m.exit_zeta_tracking(tracking), [1].into_iter().collect());
    }

    #[test]
    fn declaration_resets_drop_native_depth_scopes() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
        let _scope = m.enter_depth_scope();
        assert_eq!(m.native_mctx_scopes.len(), 1);
        m.reset_settings();
        assert_eq!(m.depth, 0);
        assert!(m.native_mctx_scopes.is_empty());

        let _scope = m.enter_depth_scope();
        m.reset();
        assert_eq!(m.depth, 0);
        assert!(m.native_mctx_scopes.is_empty());
    }

    #[test]
    fn save_and_restore_command_settings_preserves_depth_and_scopes() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
        let scope = m.enter_depth_scope();
        assert_eq!(m.depth, 1);
        assert_eq!(m.native_mctx_scopes.len(), 1);
        let saved = m.save_command_settings();
        m.reset_settings();
        assert_eq!(m.depth, 0);
        assert!(m.native_mctx_scopes.is_empty());
        m.restore_command_settings(saved);
        assert_eq!(m.level_assign_depth, 1);
        assert_eq!(m.depth, 1);
        assert_eq!(m.native_mctx_scopes.len(), 1);
        m.exit_depth_scope(scope);
        assert_eq!(m.depth, 0);
        assert!(m.native_mctx_scopes.is_empty());
    }

    #[test]
    #[should_panic(expected = "metavariable context depth underflow")]
    fn exit_depth_panics_on_underflow() {
        use crate::core::Core;
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
        m.exit_depth(0);
    }

    /// A saved point can include zeta notes made by a tracking scope that has since ended.
    /// Re-entering that point during a rewrite must leave the rewrite's undo boundary intact.
    #[test]
    fn depth_scope_survives_replaying_expired_zeta_notes() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
        let base = m.point();
        let expired = m.enter_zeta_tracking();
        for x in 0..4 { m.note_zeta(x); }
        m.exit_zeta_tracking(expired);

        let live = m.enter_zeta_tracking();
        let scope = m.enter_depth_scope();
        let here = m.point();
        m.goto_point(&base);
        m.goto_point(&here);
        m.exit_depth_scope(scope);
        assert!(m.exit_zeta_tracking(live).is_empty());
    }

    /// Even when the replay is long enough for a slice, skipping one obsolete note shifts an
    /// assignment into the prefix that the depth scope keeps. The assignment must be undone.
    #[test]
    fn replayed_depth_scope_drops_assignments_and_keeps_live_zeta_notes() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
        let base = m.point();
        let expired = m.enter_zeta_tracking();
        m.note_zeta(1);
        m.exit_zeta_tracking(expired);

        let live = m.enter_zeta_tracking();
        let scope = m.enter_depth_scope();
        let one = m.st.lv.one();
        let ty = m.st.sort(one);
        let var = m.new_mvar(ty, MKind::Natural);
        let E::MVar(id) = m.st.get(var) else { unreachable!() };
        let prop = m.st.prop();
        m.assign(id, prop);
        m.note_zeta(2);
        let here = m.point();
        m.goto_point(&base);
        m.goto_point(&here);
        assert_eq!(m.assignment(id), Some(prop));
        m.exit_depth_scope(scope);
        assert_eq!(m.assignment(id), None);
        assert_eq!(m.exit_zeta_tracking(live), [2].into_iter().collect());
    }

    /// Compressing a chain of level assignments records four LReassign entries. They all
    /// replay at already assigned values, but cannot be dropped from the undo boundary.
    #[test]
    fn depth_scope_survives_replaying_compressed_levels() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
        let base = m.point();
        let one = m.st.lv.one();
        let mut u = one;
        for _ in 0..5 {
            let next = m.new_lmvar();
            let LNode::MVar(id) = m.st.lv.get(next) else { unreachable!() };
            m.lassign_set(id, u);
            u = next;
        }
        assert_eq!(m.instantiate_level(u), one);
        let tracking = m.enter_zeta_tracking();
        let scope = m.enter_depth_scope();
        let here = m.point();
        m.goto_point(&base);
        m.goto_point(&here);
        m.exit_depth_scope(scope);
        assert_eq!(m.instantiate_level(u), one);
        assert!(m.exit_zeta_tracking(tracking).is_empty());
    }

    /// A depth scope whose body rewinds to an earlier point without returning to the entry state
    /// still restores the outer assignments, postponed constraints, and zeta notes on exit.
    #[test]
    fn depth_scope_restores_outer_state_after_non_returning_rewind() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
        let one = m.st.lv.one();
        let ty = m.st.sort(one);
        let prop = m.st.prop();
        let outer = m.new_mvar(ty, MKind::Natural);
        let E::MVar(outer_id) = m.st.get(outer) else { unreachable!() };
        let base = m.point();
        m.assign(outer_id, prop);
        m.add_postponed(one, one);
        let live = m.enter_zeta_tracking();
        m.note_zeta(1);

        let scope = m.enter_depth_scope();
        assert!(m.postponed.is_empty());
        let inner = m.new_mvar(ty, MKind::Natural);
        let E::MVar(inner_id) = m.st.get(inner) else { unreachable!() };
        m.assign(inner_id, prop);
        m.goto_point(&base);
        assert_eq!(m.assignment(outer_id), None);
        m.note_zeta(3);
        m.exit_depth_scope(scope);

        assert_eq!(m.assignment(outer_id), Some(prop));
        assert_eq!(m.assignment(inner_id), None);
        assert_eq!(m.postponed.len(), 1);
        assert_eq!(m.exit_zeta_tracking(live), [1, 3].into_iter().collect());
    }

    /// Replaying a branch preserves intermediate values of repeated writes and exact trail offsets,
    /// so raw `Saved` checkpoints created before and between repeated writes still restore cleanly.
    #[test]
    fn replaying_repeated_writes_preserves_intermediate_values_and_saved_offsets() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
        let base = m.point();
        let one = m.st.lv.one();
        let two = m.st.lv.succ(one);
        let ty = m.st.sort(one);
        let prop = m.st.prop();
        let l1 = m.new_lmvar();
        let LNode::MVar(l1_id) = m.st.lv.get(l1) else { unreachable!() };
        let l2 = m.new_lmvar();
        let LNode::MVar(l2_id) = m.st.lv.get(l2) else { unreachable!() };
        let mv = m.new_mvar(ty, MKind::Natural);
        let E::MVar(mv_id) = m.st.get(mv) else { unreachable!() };
        let mv2 = m.new_mvar(ty, MKind::Natural);
        let E::MVar(mv2_id) = m.st.get(mv2) else { unreachable!() };
        let n1 = m.st.names.of("n1");
        let n2 = m.st.names.of("n2");

        m.lassign_set(l1_id, one);
        m.lassign_set(l2_id, l1);
        m.set_mvar_user_name(mv_id, n1);
        m.set_num_scope_args(mv_id, 2);
        let between = m.save();

        // Path-compress l2 (l1 -> one), overwrite l1, rename mv, change num_scope_args, then save.
        assert_eq!(m.instantiate_level(l2), one);
        m.set_level_assignment(l1_id, Some(two));
        m.set_mvar_user_name(mv_id, n2);
        m.set_num_scope_args(mv_id, 5);
        let after_writes = m.save();

        m.assign(mv2_id, prop);
        let here = m.point();
        let trail_len = m.trail.len();

        m.goto_point(&base);
        m.goto_point(&here);
        assert_eq!(m.trail.len(), trail_len);
        assert_eq!(m.mvars[mv_id as usize].num_scope_args, 5);

        m.restore(after_writes);
        assert_eq!(m.assignment(mv2_id), None);
        assert_eq!(m.lassignment(l1_id), Some(two));
        assert_eq!(m.lassignment(l2_id), Some(one));
        assert_eq!(m.mvars[mv_id as usize].user_name, n2);
        assert_eq!(m.mvars[mv_id as usize].num_scope_args, 5);

        m.restore(between);
        assert_eq!(m.lassignment(l1_id), Some(one));
        assert_eq!(m.lassignment(l2_id), Some(l1));
        assert_eq!(m.mvars[mv_id as usize].user_name, n1);
        assert_eq!(m.mvars[mv_id as usize].num_scope_args, 2);

        // Path compression alone (`LReassign`) also preserves `state_id` across snapshot replay.
        let base2 = m.save();
        let u = m.new_lmvar();
        let v = m.new_lmvar();
        let LNode::MVar(u_id) = m.st.lv.get(u) else { unreachable!() };
        let LNode::MVar(v_id) = m.st.lv.get(v) else { unreachable!() };
        m.lassign_set(u_id, v);
        m.lassign_set(v_id, one);
        let linked = m.save();
        assert_eq!(m.instantiate_level(u), one);
        let compressed = m.save();
        m.set_level_assignment(v_id, None);
        let snap = m.snapshot(&base2);
        m.goto(&base2, &snap);
        assert_eq!(m.lassignment(v_id), None);
        m.restore(compressed);
        assert_eq!(m.lassignment(v_id), Some(one));
        assert_eq!(m.lassignment(u_id), Some(one));
        let sid = m.state_id();
        m.restore(linked);
        assert_eq!(m.state_id(), sid);
        assert_eq!(m.lassignment(u_id), Some(v));
    }

    /// `restore_point_preserving_zeta` undoes temporary metavariables and assignments while
    /// preserving live zeta notes even after a rewind.
    #[test]
    fn restore_point_preserving_zeta_survives_rewind_and_undoes_mvars() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
        let base = m.point();
        let expired = m.enter_zeta_tracking();
        m.note_zeta(9);
        m.exit_zeta_tracking(expired);

        let live = m.enter_zeta_tracking();
        let p = m.point();
        let one = m.st.lv.one();
        let ty = m.st.sort(one);
        let prop = m.st.prop();
        let tmp = m.new_mvar(ty, MKind::Natural);
        let E::MVar(tmp_id) = m.st.get(tmp) else { unreachable!() };
        m.assign(tmp_id, prop);
        m.note_zeta(4);
        let here = m.point();
        m.goto_point(&base);
        m.goto_point(&here);
        m.restore_point_preserving_zeta(p);

        assert_eq!(m.assignment(tmp_id), None);
        assert!(m.undone.0.contains(tmp_id));
        assert_eq!(m.exit_zeta_tracking(live), [4].into_iter().collect());
    }

    /// Exiting depth scopes pops trailing dead point refs and keeps refused exponent warnings
    /// even after branching onto an earlier point that recorded an exponent count.
    #[test]
    fn depth_scope_does_not_accumulate_points_or_drop_refused_exponents() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
        for _ in 0..8 {
            let scope = m.enter_depth_scope();
            m.exit_depth_scope(scope);
        }
        assert!(m.points.is_empty());

        let base = m.point();
        let one = m.st.lv.one();
        let ty = m.st.sort(one);
        let prop = m.st.prop();
        let outer = m.new_mvar(ty, MKind::Natural);
        let E::MVar(outer_id) = m.st.get(outer) else { unreachable!() };
        m.assign(outer_id, prop);
        let scope = m.enter_depth_scope();
        let big = num_bigint::BigUint::from(u64::MAX);
        assert!(!m.check_exponent(&big, true));
        assert_eq!(m.refused_exponents.len(), 1);
        m.goto_point(&base);
        // Re-record refused exponent inside the depth scope after rewinding to `base` (which truncated).
        assert!(!m.check_exponent(&big, true));
        assert_eq!(m.refused_exponents.len(), 1);
        m.exit_depth_scope(scope);
        assert_eq!(m.refused_exponents.len(), 1);
        assert_eq!(m.assignment(outer_id), Some(prop));
    }

    /// Rewinding inside a depth scope or `restore_point` to a checkpoint before outer metavariables
    /// were created must restore both their assignments and their live (non-undone) status on exit.
    #[test]
    fn depth_scope_and_restore_point_recover_outer_mvar_undone_status() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
        let one = m.st.lv.one();
        let ty = m.st.sort(one);
        let prop = m.st.prop();

        let before = m.save();
        let outer = m.new_mvar(ty, MKind::Natural);
        let E::MVar(outer_id) = m.st.get(outer) else { unreachable!() };
        let outer_lv = m.new_lmvar();
        let LNode::MVar(outer_lv_id) = m.st.lv.get(outer_lv) else { unreachable!() };
        // Also test the unassigned-outer case where `restore(before)` leaves `trail.len()` unchanged.
        let p_unassigned = m.point();
        let scope_unassigned = m.enter_depth_scope();
        m.restore(before.clone());
        assert!(m.undone.0.contains(outer_id) && m.undone.1.contains(outer_lv_id));
        assert!(!m.at_point(&p_unassigned));
        m.exit_depth_scope(scope_unassigned);
        assert!(!m.undone.0.contains(outer_id) && !m.undone.1.contains(outer_lv_id));
        assert!(m.at_point(&p_unassigned));

        // Now assign both outer mvars, rewind past their creation inside a depth scope, and exit.
        m.assign(outer_id, prop);
        m.lassign_set(outer_lv_id, one);
        let scope = m.enter_depth_scope();
        let inner = m.new_mvar(ty, MKind::Natural);
        let E::MVar(inner_id) = m.st.get(inner) else { unreachable!() };
        m.restore(before.clone());
        assert!(m.undone.0.contains(outer_id) && m.undone.1.contains(outer_lv_id));
        m.exit_depth_scope(scope);
        assert_eq!(m.assignment(outer_id), Some(prop));
        assert_eq!(m.lassignment(outer_lv_id), Some(one));
        assert!(!m.undone.0.contains(outer_id) && !m.undone.1.contains(outer_lv_id));
        assert!(m.undone.0.contains(inner_id));

        // `restore_point` similarly recovers outer live status while undoing metavariables made since `p`.
        let p = m.point();
        let tmp = m.new_mvar(ty, MKind::Natural);
        let E::MVar(tmp_id) = m.st.get(tmp) else { unreachable!() };
        m.restore(before);
        assert!(m.undone.0.contains(outer_id) && m.undone.1.contains(outer_lv_id));
        m.restore_point(p);
        assert_eq!(m.assignment(outer_id), Some(prop));
        assert_eq!(m.lassignment(outer_lv_id), Some(one));
        assert!(!m.undone.0.contains(outer_id) && !m.undone.1.contains(outer_lv_id));
        assert!(m.undone.0.contains(tmp_id));
    }

    /// Rolling back a zeta note clears both `infer_memo` and `infer_fvar` on both `restore`
    /// (`restore_trail`) and `goto` (`restore_trail_only`).
    #[test]
    fn zeta_rollback_clears_infer_caches_on_both_rollback_paths() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
        let prop = m.st.prop();
        let tracking = m.enter_zeta_tracking();
        let base = m.save();
        let base_snap = m.snapshot(&base);

        // Path 1: `restore` (`restore_trail`).
        m.note_zeta(7);
        m.infer_memo.put(prop.0 as u64, (prop.0, m.state_id()));
        m.caches.infer_fvar.insert((prop, m.lctx, false), (prop, m.st.fvar_alias_ver));
        m.restore(base.clone());
        assert!(m.infer_memo.get(prop.0 as u64).is_none());
        assert!(m.caches.infer_fvar.is_empty());

        // Path 2: `goto` (`restore_trail_only`, when no held points sit above `base`).
        m.note_zeta(7);
        m.infer_memo.put(prop.0 as u64, (prop.0, m.state_id()));
        m.caches.infer_fvar.insert((prop, m.lctx, false), (prop, m.st.fvar_alias_ver));
        m.goto(&base, &base_snap);
        assert!(m.infer_memo.get(prop.0 as u64).is_none());
        assert!(m.caches.infer_fvar.is_empty());

        assert!(m.exit_zeta_tracking(tracking).is_empty());
    }

    /// `exit_zeta_tracking` unconditionally restores the enclosing tracker's saved set
    /// (`withResetZetaDeltaFVarIds`), repairing missing undo records after an inner rewind and
    /// retiring stale notes from another branch without dropping or resurrecting outer notes.
    #[test]
    fn nested_zeta_tracking_reconciles_outer_set_after_inner_rewind() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
        let outer = m.enter_zeta_tracking();
        let saved = m.save();
        let base = m.point();
        m.note_zeta(10);

        // Case 1: inner tracker rewinds past `10` to `saved` and exits. `10` stays tracked
        // immediately after exit (Lean's `withResetZetaDeltaFVarIds`), and restoring `saved`
        // again removes it via the restored undo entry.
        let inner = m.enter_zeta_tracking();
        m.restore(saved.clone());
        assert!(m.exit_zeta_tracking(inner).is_empty());
        assert!(m.zeta_tracked_contains(10));
        m.restore(saved.clone());
        assert!(!m.zeta_tracked_contains(10));

        // Case 2: round-trip replay inside an inner tracker keeps `10` tracked and undoable.
        m.note_zeta(10);
        let here = m.point();
        let inner2 = m.enter_zeta_tracking();
        m.goto_point(&base);
        m.goto_point(&here);
        assert!(m.exit_zeta_tracking(inner2).is_empty());
        assert!(m.zeta_tracked_contains(10));
        m.restore(saved.clone());
        assert!(!m.zeta_tracked_contains(10));

        // Case 3: inner tracker switches to a sibling branch that recorded a different outer note
        // (`20`) after a shared note (`0`). Exiting keeps `{0, 10}` without `20`, a subsequent
        // point round-trip does not resurrect `20`, `restore(s_with_0)` drops `10` while keeping
        // `0`, and `restore(saved)` drops `0`.
        m.note_zeta(0);
        let s_with_0 = m.save();
        m.note_zeta(20);
        let branch_20 = m.point();
        m.restore(s_with_0.clone());
        m.note_zeta(10);
        let inner3 = m.enter_zeta_tracking();
        m.goto_point(&branch_20);
        assert!(m.exit_zeta_tracking(inner3).is_empty());
        assert!(m.zeta_tracked_contains(0));
        assert!(m.zeta_tracked_contains(10));
        assert!(!m.zeta_tracked_contains(20));
        let after_branch = m.point();
        m.goto_point(&base);
        m.goto_point(&after_branch);
        assert!(m.zeta_tracked_contains(0));
        assert!(m.zeta_tracked_contains(10));
        assert!(!m.zeta_tracked_contains(20));
        m.restore(s_with_0.clone());
        assert!(m.zeta_tracked_contains(0));
        assert!(!m.zeta_tracked_contains(10));

        // Case 4: inner tracker replays a fresh branch (`branch_30`) rooted at the intact entry
        // prefix (`s_with_0`, without rewinding below `entry_trail`). Exiting keeps `{0}` without
        // `30`, and a later point round-trip must not resurrect `30`.
        m.note_zeta(30);
        let branch_30 = m.point();
        m.restore(s_with_0.clone());
        let inner4 = m.enter_zeta_tracking();
        m.goto_point(&branch_30);
        assert_eq!(m.unchanged_trail_prefix(inner4.entry_undo, inner4.entry_trail), inner4.entry_trail);
        assert!(m.exit_zeta_tracking(inner4).is_empty());
        assert!(m.zeta_tracked_contains(0));
        assert!(!m.zeta_tracked_contains(30));
        let after_ext = m.point();
        m.goto_point(&base);
        m.goto_point(&after_ext);
        assert!(m.zeta_tracked_contains(0));
        assert!(!m.zeta_tracked_contains(30));
        m.restore(s_with_0);
        assert!(m.zeta_tracked_contains(0));
        m.restore(saved);
        assert!(m.exit_zeta_tracking(outer).is_empty());
    }

    /// A task switch (`TaskContext::switch`: `snapshot(&origin)` + `swap_task_registers` + `goto(&origin, &world)`)
    /// restores the incoming task's `zeta_tracked` set before replaying its snapshot. Replaying a `SnapEntry::Zeta`
    /// for a variable already in that set must still push its `Undo::Zeta` trail slot so depth scopes, later
    /// checkpoints, and rollback keep exact trail positions.
    #[test]
    fn task_switch_replay_preserves_zeta_trail_and_depth_scope() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
        let origin = m.origin();
        let one = m.st.lv.one();
        let ty = m.st.sort(one);
        let prop = m.st.prop();

        let mut task_b_regs = m.new_task_registers();
        let task_b_world = m.snapshot(&origin);

        let tracking = m.enter_zeta_tracking();
        let before_notes = m.save();
        for x in 10..14 {
            m.note_zeta(x);
        }
        let scope = m.enter_depth_scope();
        let inner = m.new_mvar(ty, MKind::Natural);
        let E::MVar(inner_id) = m.st.get(inner) else { unreachable!() };
        m.assign(inner_id, prop);
        m.note_zeta(20);
        let trail_before_switch = m.trail.len();

        // Switch Task A -> Task B.
        let task_a_world = m.snapshot(&origin);
        m.adopt_snapshot(&origin, &task_a_world);
        m.swap_task_registers(&mut task_b_regs);
        m.goto(&origin, &task_b_world);
        assert_eq!(m.trail.len(), 0);

        // Switch Task B -> Task A: `swap_task_registers` installs Task A's `zeta_tracked` (already
        // containing 10..14 and 20) before `goto(&origin, &task_a_world)` replays them.
        m.swap_task_registers(&mut task_b_regs);
        m.goto(&origin, &task_a_world);
        assert_eq!(m.trail.len(), trail_before_switch);
        assert_eq!(m.assignment(inner_id), Some(prop));

        // Exiting the depth scope undoes `inner_id` while keeping `10..14` and `20`.
        m.exit_depth_scope(scope);
        assert_eq!(m.assignment(inner_id), None);
        for x in [10, 11, 12, 13, 20] {
            assert!(m.zeta_tracked_contains(x));
        }

        // Restoring `before_notes` removes every note whose trail slot was replayed back.
        m.restore(before_notes);
        assert!(m.exit_zeta_tracking(tracking).is_empty());
    }
}


#[cfg(test)]
mod fvars_in_context_incremental_tests {
    use super::*;
    use crate::env::{Env, Store};
    use crate::expr::BI;

    #[test]
    fn incremental_fvars_in_context_handles_new_and_older_root_aliases() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let one = m.st.lv.one();
        let ty = m.st.sort(one);
        let a_n = m.n("a");
        let b_n = m.n("b");
        let c_n = m.n("c");
        let x1 = m.push_local(a_n, ty, None, BI::Default, false);
        let id1 = m.fvar_id(x1);
        let ctx1 = m.lctx;
        let x2 = m.push_local(b_n, ty, None, BI::Default, false);
        let _id2 = m.fvar_id(x2);
        let ctx2 = m.lctx;
        let x3 = m.push_local(c_n, ty, None, BI::Default, false);
        let id3 = m.fvar_id(x3);
        let ctx3 = m.lctx;

        // Alias id3 (newer than ctx1 & ctx2): ctx1/ctx2 max_root < id3!
        let m_saved = m.lctx;
        m.lctx = ctx2;
        let x3_alt = m.push_local_alias(ctx3, id3, ty, None, false);
        let ctx3_alt = m.lctx;
        let term = m.st.apps(x1, &[x2, x3]);
        assert_eq!(m.fvars_in_context(ctx3_alt, term), m.st.apps(x1, &[x2, x3_alt]));
        // ctx1 and ctx2 cached before/after:
        let app12 = m.st.app(x1, x2);
        assert_eq!(m.fvars_in_context(ctx2, app12), app12);
        assert_eq!(m.fvars_in_context(ctx1, x1), x1);

        // Now alias id1 (OLDER than ctx2 & ctx3_alt!): must invalidate ctx2/ctx3_alt cleanly!
        m.lctx = Ctx(0);
        let x1_alt = m.push_local_alias(ctx1, id1, ty, None, false);
        let ctx1_alt = m.lctx;
        let term2 = m.st.app(x1_alt, x3_alt);
        // Reading term2 in ctx3 must map x1_alt -> x1 and x3_alt -> x3!
        assert_eq!(m.fvars_in_context(ctx3, term2), m.st.app(x1, x3));
        // Reading x1 in ctx1_alt must map x1 -> x1_alt!
        assert_eq!(m.fvars_in_context(ctx1_alt, x1), x1_alt);

        // Repeated alias of already-aliased id1 must still remap correctly:
        m.lctx = Ctx(0);
        let x1_alt2 = m.push_local_alias(ctx1, id1, ty, None, false);
        let ctx1_alt2 = m.lctx;
        assert_eq!(m.fvars_in_context(ctx1_alt2, x1_alt), x1_alt2);
        assert_eq!(m.fvars_in_context(ctx3, x1_alt2), x1);
        m.lctx = m_saved;
    }

    /// Contexts on sibling branches of one prefix, each with its own declarations of the same variables, read in
    /// turn: the remap of each context is the one of its own last declarations, whichever context was read before,
    /// and stays so after the remap caches are dropped.
    #[test]
    fn fvars_in_context_switches_between_sibling_alias_contexts() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let one = m.st.lv.one();
        let ty = m.st.sort(one);
        let (a_n, b_n) = (m.n("a"), m.n("b"));
        let x1 = m.push_local(a_n, ty, None, BI::Default, false);
        let x2 = m.push_local(b_n, ty, None, BI::Default, false);
        let (id1, id2) = (m.fvar_id(x1), m.fvar_id(x2));
        let base = m.lctx;
        // Branch a: both variables declared again, in order.
        let a1 = m.push_local_alias(base, id1, ty, None, false);
        let a2 = m.push_local_alias(base, id2, ty, None, false);
        let ctx_a = m.lctx;
        // Branch b, from the same prefix: only the second, declared twice.
        m.lctx = base;
        let b2 = m.push_local_alias(base, id2, ty, None, false);
        let ctx_b1 = m.lctx;
        let b2_again = m.push_local_alias(ctx_b1, id2, ty, None, false);
        let ctx_b2 = m.lctx;
        let term = m.st.app(x1, x2);
        let shared = m.st.app(term, term);
        let mixed = m.st.app(a1, b2);
        let expect = |m: &mut Meta, ctx: Ctx, f: Expr, g: Expr| {
            let t = m.st.app(f, g);
            (ctx, m.st.app(t, t), m.st.app(f, g))
        };
        let cases = [
            expect(&mut m, ctx_a, a1, a2),
            expect(&mut m, ctx_b1, x1, b2),
            expect(&mut m, ctx_b2, x1, b2_again),
            expect(&mut m, base, x1, x2),
        ];
        for round in 0..2 {
            // Deep to shallow, sibling to sibling, and back, so the active remap is undone and redone across branches.
            for &i in &[0, 1, 2, 0, 3, 2, 1, 3, 0] {
                let (ctx, want_shared, want_mixed) = cases[i];
                assert_eq!(m.fvars_in_context(ctx, shared), want_shared, "round {round}, context {i}");
                assert_eq!(m.fvars_in_context(ctx, mixed), want_mixed, "round {round}, context {i}");
            }
            m.clear_ctx_membership();
        }
    }
}
