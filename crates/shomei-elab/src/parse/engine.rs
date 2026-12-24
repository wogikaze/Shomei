//! Lean's parser combinators (`Lean/Parser/Types.lean`, `Basic.lean`, `Extension.lean`), natively: a parser is a
//! node of a [`Graph`] built from the parser definitions of the environment (`eval.rs`), and [`Engine::run`]
//! applies it to the parser state as the corresponding `ParserFn` does, with the same syntax stack, positions,
//! precedences, errors and caches.
use super::eval::V;
use super::flat_parsers::{FlatNode, FlatParsers, PView};
use super::lex::{Kind, LexError, Lexer, Tok};
use super::stx::{Info, Stx};
use super::tokens::{TokenStr, TokenTable};
use crate::name::{Name, Names, Part};
use crate::shared::Shared;
use rustc_hash::{FxHashMap, FxHashSet};
use std::borrow::Cow;
use std::sync::Arc;

pub type Pid = u32;

/// A Lean parser function named by its declaration or by its entry in the alias registry.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum LeanParser {
    Declaration(Name),
    Alias(Name),
}

impl LeanParser {
    pub fn name(self) -> Name {
        match self {
            Self::Declaration(name) | Self::Alias(name) => name,
        }
    }
}

pub const MAX_PREC: u32 = 1024;

/// Mathlib's `Mapping.superscript` and `Mapping.subscript` (`Mathlib/Util/Superscript.lean`): the characters, and
/// the ordinary ones they stand for, place by place.
pub const SUPERSCRIPT: (&str, &str) = (
    "⁰¹²³⁴⁵⁶⁷⁸⁹ᵃᵇᶜᵈᵉᶠᵍʰⁱʲᵏˡᵐⁿᵒᵖ𐞥ʳˢᵗᵘᵛʷˣʸᶻᴬᴮᴰᴱᴳᴴᴵᴶᴷᴸᴹᴺᴼᴾꟴᴿᵀᵁⱽᵂᵝᵞᵟᵋᶿᶥᶹᵠᵡ⁺⁻⁼⁽⁾",
    "0123456789abcdefghijklmnopqrstuvwxyzABDEGHIJKLMNOPQRTUVWβγδεθιυφχ+-=()",
);
pub const SUBSCRIPT: (&str, &str) = (
    "₀₁₂₃₄₅₆₇₈₉ₐₑₕᵢⱼₖₗₘₙₒₚᵣₛₜᵤᵥₓᴀʙᴄᴅᴇꜰɢʜɪᴊᴋʟᴍɴᴏᴘꞯʀꜱᴛᴜᴠᴡʏᴢᵦᵧᵨᵩᵪ₊₋₌₍₎",
    "0123456789aehijklmnoprstuvxABCDEFGHIJKLMNOPQRSTUVWYZβγρφχ+-=()",
);

/// Lean's `OrElseOnAntiquotBehavior`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(serde::Serialize, serde::Deserialize)]
pub enum Antiquot {
    AcceptLhs,
    TakeLongest,
    Merge,
}

/// The primitive parsers and combinators, each the `Parser` of the Lean declaration it is named after.
#[derive(Clone, Debug)]
#[derive(serde::Serialize, serde::Deserialize)]
pub enum P {
    /// A parser declaration whose definition is being evaluated (`eval.rs`); afterwards an [`P::Alias`].
    Hole(Name),
    Alias(Pid),
    AndThen(Pid, Pid),
    OrElse(Pid, Pid),
    Node(Name, Pid),
    TrailingNodeAux(Name, Pid),
    Error(Arc<str>),
    ErrorAtSavedPos(Arc<str>, bool),
    CheckPrec(u32),
    CheckLhsPrec(u32),
    SetLhsPrec(u32),
    AddQuotDepth(i32, Pid),
    SuppressInsideQuot(Pid),
    Atomic(Pid),
    Recover(Pid, Pid),
    OptionalNoAntiquot(Pid),
    Lookahead(Pid),
    NotFollowedBy(Pid, Arc<str>),
    ManyNoAntiquot(Pid),
    Many1NoAntiquot(Pid),
    Many1Unbox(Pid),
    SepByNoAntiquot { p: Pid, sep: Pid, trailing: bool, one: bool },
    SymbolNoAntiquot(Arc<str>),
    NonReservedSymbolNoAntiquot(Arc<str>, bool),
    UnicodeSymbolNoAntiquot(Box<(Arc<str>, Arc<str>)>),
    TokenWithAntiquot(Pid),
    /// A literal token of the kind (`numLitNoAntiquot`, `strLitNoAntiquot`, ...), with its first-token key and
    /// the description its errors expect.
    Lit(Box<LitInfo>),
    HexnumNoAntiquot,
    IdentNoAntiquot,
    RawIdentNoAntiquot,
    IdentEq(Name),
    /// `hygieneInfoNoAntiquot`, its node kind (`hygieneInfo`) given for its info.
    HygieneInfoNoAntiquot(Name),
    FieldIdxFn,
    DocCommentOpen(Arc<str>),
    CommentBody,
    CheckWsBefore(Arc<str>),
    CheckNoWsBefore(Arc<str>),
    CheckLinebreakBefore(Arc<str>),
    CheckColEq(Arc<str>),
    CheckColGe(Arc<str>),
    CheckColGt(Arc<str>),
    CheckLineEq(Arc<str>),
    CheckNoImmediateColon,
    WithPosition(Pid),
    WithPositionAfterLinebreak(Pid),
    WithoutPosition(Pid),
    WithForbidden(Arc<str>, Pid),
    WithoutForbidden(Pid),
    Eoi,
    Category(Name, u32),
    WithCache(Name, Pid),
    WithResetCache(Pid),
    SetExpected(Arc<[Arc<str>]>, Pid),
    PushNone,
    WithAntiquot(Pid, Pid, Antiquot),
    WithoutInfo(Pid),
    WithAntiquotSuffixSplice(Name, Pid, Pid),
    Skip,
    /// A parser whose implementation leap does not have: running it is an error naming the declaration.
    Unsupported(Name),
    /// A pretty-printing combinator (`ppSpace`, `ppLine`, ...): nothing to the parser, layout to the formatter.
    Pp(PpOp),
    /// A pretty-printing combinator around a parser (`ppIndent p`, `ppRealGroup p`, ...): the parser, laid out.
    PpWrap(PpOp, Pid),
    /// `sepByIndent p sep psep` (or `sepBy1Indent`): the parser `inner` it unfolds to, and its parsers `p` and
    /// `psep`, which its formatter takes apart.
    SepByIndent { inner: Pid, p: Pid, psep: Pid },
    /// `leadingNode kind prec p`: the parser `inner` it unfolds to, with what its parenthesizer reads.
    LeadingNode { kind: Name, prec: u32, p: Pid, inner: Pid },
    /// `trailingNode kind prec lhsPrec p`: the parser `inner` it unfolds to, with what its parenthesizer reads.
    TrailingNode { kind: Name, prec: u32, lhs_prec: u32, p: Pid, inner: Pid },
    /// A parser written in Lean (a `Parser` structure around a function of its own, like Mathlib's superscripts),
    /// which the host's meta layer runs ([`Interp::lean_run`]): its handle, its declaration, and its info.
    Lean(u32, Name, Arc<PInfo>),
    /// A parser structure: its function and its info.
    Mk(Pid, Arc<PInfo>),
    WithForbiddens(Arc<[Arc<str>]>, Pid),
    /// `withoutVersoSyntax`, `ifVersoFn` and `ifVersoModuleDocsFn` (with `true`).
    WithoutVerso(Pid),
    IfVerso(Pid, Pid, bool),
    /// `withSetOption` (`false`: the `set_option` command on top of the stack) and `withSetOptionValue` (`true`: the
    /// option's name two entries below its value on top): the option set for the parser, which reads only
    /// `doc.verso` and `doc.verso.module`.
    WithSetOption(Pid, bool),
    /// Shomei: Mathlib's `Superscript.scriptFnNoAntiquot`, a parser function of Mathlib's own: the parser function
    /// run on a run of superscript (or, with bit 0 set, subscript) characters written as ordinary ones; with bit 1,
    /// the run may go on after white space.
    Script(u8, Pid),
    /// Shomei: the parser functions of Mathlib's cross-reference attributes (`stacksTagFn` and the like in
    /// `Mathlib/Tactic/CrossRefAttribute.lean`): a run of letters and digits (and, with the flag, of `.` and `_`)
    /// as a token of the kind.
    IdToken(bool, Name),
    // The `ParserFn`s parsers are made of; predicates are closures of the graph, run by the [`Interp`].
    TakeUntil(u32),
    TakeWhile(u32),
    Ch(char, bool),
    Raw(Pid, bool),
    FinishCommentBlock(bool, u32),
    CheckStackTop(u32, Arc<str>),
    InterpolatedStr(Pid),
    /// `withOpen` (the command on the stack is an `open`, with `true`) and `withOpenDecl`.
    WithOpen(Pid, bool),
    /// `parserOfStack offset prec`: the parser the identifier `offset` below the top of the stack names.
    ParserOfStack(u32, u32),
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct LitInfo {
    pub kind: Name,
    pub key: Arc<str>,
    pub desc: Arc<str>,
}

/// What runs the Lean functions parsers take as arguments: predicates on characters and on syntax.
/// A symbol parser's arguments as written: the symbol, the ASCII one of a unicode symbol, and whether the
/// pretty printer keeps the one the syntax has (`preserveForPP`).
#[derive(Clone, Debug)]
#[derive(serde::Serialize, serde::Deserialize)]
pub struct Written {
    pub sym: Arc<str>,
    pub ascii: Option<Arc<str>>,
    pub preserve: bool,
}

/// The pretty-printing combinators of `Lean.Parser.Extra`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(serde::Serialize, serde::Deserialize)]
pub enum PpOp {
    HardSpace,
    Space,
    Line,
    AllowUngrouped,
    HardLineUnlessUngrouped,
    RealFill,
    RealGroup,
    Indent,
    Dedent,
    DedentIfGrouped,
}

pub trait Interp {
    fn names(&self) -> &Names;
    fn names_mut(&mut self) -> &mut Names;
    fn pred(&mut self, f: &V, arg: Arg) -> Result<bool, String>;
    /// Whether `n` is a parser declaration (of type `Parser`, `TrailingParser`, `ParserDescr` or
    /// `TrailingParserDescr`).
    fn is_parser_decl(&mut self, n: Name) -> bool;
    /// The parser declarations a name resolves to without fields in the elaborator's scope, with `opened` opened
    /// last (`resolveGlobalName`).
    fn resolve_parser(&mut self, id: Name, opened: &[Name]) -> Vec<Name>;
    /// `ResolveName.resolveNamespace` in the elaborator's scope, with `opened` opened before it.
    fn resolve_namespace(&mut self, id: Name, opened: &[Name]) -> Vec<Name>;
    /// Run the parser written in Lean `h` on `input` in context `c` from state `s`; `native` runs a parser of ours
    /// the Lean code calls, possibly on another input, with the interpreter of the host the Lean code lends it.
    fn lean_run(&mut self, h: u32, input: &str, c: &Ctx, s: &mut St, native: &mut dyn FnMut(&mut dyn Interp, Pid, &str, &Ctx, &mut St)) -> Result<(), String>;
    /// Whether parsers written in Lean run here.
    fn runs_lean(&self) -> bool;
}

pub enum Arg<'s> {
    Char(char),
    Stx(&'s Stx),
}

/// Lean's `FirstTokens`.
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(serde::Serialize, serde::Deserialize)]
pub enum First {
    Epsilon,
    Unknown,
    Tokens(Vec<TokenStr>),
    Opt(Vec<TokenStr>),
}

impl First {
    fn seq(self, q: First) -> First {
        match (self, q) {
            (First::Epsilon, q) => q,
            (First::Opt(a), First::Opt(b)) => First::Opt(cat(a, b)),
            (First::Opt(a), First::Tokens(b)) => First::Tokens(cat(a, b)),
            (First::Opt(_), First::Unknown) => First::Unknown,
            (p, _) => p,
        }
    }
    fn to_optional(self) -> First {
        match self {
            First::Tokens(t) => First::Opt(t),
            t => t,
        }
    }
    fn merge(self, q: First) -> First {
        match (self, q) {
            (First::Epsilon, q) => q.to_optional(),
            (p, First::Epsilon) => p.to_optional(),
            (First::Tokens(a), First::Tokens(b)) => First::Tokens(cat(a, b)),
            (First::Opt(a) | First::Tokens(a), First::Opt(b)) | (First::Opt(a), First::Tokens(b)) => First::Opt(cat(a, b)),
            _ => First::Unknown,
        }
    }
}

fn cat<T>(mut a: Vec<T>, b: Vec<T>) -> Vec<T> {
    a.extend(b);
    a
}

/// Lean's `ParserInfo`: the first tokens, the tokens the parser uses (`collectTokens []`), and the node kinds in the
/// order `collectKinds` inserts them into a set (`p.collectKinds ∘ q.collectKinds` inserts `q`'s first). An interpreted parser supplies the kinds of its evaluated set.
#[derive(Clone, Debug)]
#[derive(serde::Serialize, serde::Deserialize)]
pub struct PInfo {
    pub first: First,
    pub tokens: Vec<TokenStr>,
    pub kinds: Vec<Name>,
}

impl PInfo {
    pub fn new(first: First, tokens: Vec<TokenStr>) -> PInfo {
        PInfo { first, tokens, kinds: Vec::new() }
    }
    fn eps() -> PInfo {
        PInfo::new(First::Epsilon, Vec::new())
    }
    fn unknown() -> PInfo {
        PInfo::new(First::Unknown, Vec::new())
    }
    fn atomic(k: &str) -> PInfo {
        PInfo::new(First::Tokens(vec![k.into()]), Vec::new())
    }
    /// `nodeInfo n`: the inner parser's kinds, then `n`.
    fn node(mut self, n: Name) -> PInfo {
        self.kinds.push(n);
        self
    }
}

/// Node kinds the engine itself builds.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub struct Kinds {
    pub null: Name,
    pub choice: Name,
    pub ident: Name,
    pub hygiene_info: Name,
    pub num: Name,
    pub scientific: Name,
    pub str: Name,
    pub char: Name,
    pub name: Name,
    pub field_idx: Name,
    pub hexnum: Name,
    pub token_antiquot: Name,
    pub antiquot: u32,
    pub antiquot_suffix_splice: Name,
    pub interpolated_str: Name,
    pub open: Name,
    pub open_simple: Name,
    pub open_scoped: Name,
    pub interpolated_str_lit: Name,
    pub syntax: Name,
    pub stx: Name,
    pub eoi: Name,
    pub exit: Name,
    pub import: Name,
}

impl Kinds {
    pub fn new(n: &mut Names) -> Kinds {
        let a = Name::ANON;
        Kinds {
            null: n.str(a, "null"),
            choice: n.str(a, "choice"),
            ident: n.str(a, "ident"),
            hygiene_info: n.str(a, "hygieneInfo"),
            num: n.str(a, "num"),
            scientific: n.str(a, "scientific"),
            str: n.str(a, "str"),
            char: n.str(a, "char"),
            name: n.str(a, "name"),
            field_idx: n.str(a, "fieldIdx"),
            hexnum: n.str(a, "hexnum"),
            token_antiquot: n.str(a, "token_antiquot"),
            antiquot: n.sym("antiquot"),
            antiquot_suffix_splice: n.str(a, "antiquot_suffix_splice"),
            interpolated_str: n.str(a, "interpolatedStrKind"),
            open: n.of("Lean.Parser.Command.open"),
            open_simple: n.of("Lean.Parser.Command.openSimple"),
            open_scoped: n.of("Lean.Parser.Command.openScoped"),
            interpolated_str_lit: n.str(a, "interpolatedStrLitKind"),
            syntax: n.str(a, "syntax"),
            stx: n.str(a, "stx"),
            eoi: n.of("Lean.Parser.Command.eoi"),
            exit: n.of("Lean.Parser.Command.exit"),
            import: n.of("Lean.Parser.Command.import"),
        }
    }
}

/// The parsers: nodes, and their infos once computed.
#[derive(Default)]
pub struct Graph {
    flat: Option<FlatParsers>,
    pub(super) nodes: Vec<P>,
    overrides: FxHashMap<Pid, P>,
    lean_handles: FxHashMap<Pid, u32>,
    infos: FxHashMap<Pid, Arc<PInfo>>,
    invalidated_infos: FxHashSet<Pid>,
    /// The Lean functions parsers take as arguments.
    pub(super) closures: Vec<V>,
    /// The parser of each declaration read.
    pub(super) decls: FxHashMap<Name, Pid>,
    removed_decls: FxHashSet<Name>,
    /// Registered aliases and their parser if they take no arguments.
    pub(super) aliases: FxHashMap<Name, Option<Pid>>,
    /// The parsers written in Lean, by declaration and arguments.
    pub(super) lean_apps: FxHashMap<(LeanParser, Vec<Pid>), Pid>,
    /// The symbols of the symbol parsers as written (the parser matches them trimmed), which the formatter emits.
    pub(super) symbols: FxHashMap<Pid, Written>,
    /// The parser declaration each declaration node stands for.
    pub(super) decl_nodes: FxHashMap<Pid, Name>,
    /// The declarations read where Lean does not run (the builtin tables) that failed to run in Lean too.
    pub(super) lean_unreadable: rustc_hash::FxHashSet<Name>,
    /// In a forked lane, avoid writing to inherited zygote graph pages.
    lane_mode: bool,
    lane_nodes: Vec<P>,
    lane_overrides: FxHashMap<Pid, P>,
    lane_infos: FxHashMap<Pid, Option<Arc<PInfo>>>,
    lane_closures: Vec<V>,
    lane_decls: FxHashMap<Name, Option<Pid>>,
    lane_aliases: FxHashMap<Name, Option<Pid>>,
    lane_lean_apps: FxHashMap<(LeanParser, Vec<Pid>), Pid>,
    lane_symbols: FxHashMap<Pid, Written>,
    lane_decl_nodes: FxHashMap<Pid, Name>,
    lane_lean_unreadable: rustc_hash::FxHashSet<Name>,
}

impl Graph {
    pub(super) fn from_flat(flat: FlatParsers, lean_apps: FxHashMap<(LeanParser, Vec<Pid>), Pid>) -> Self {
        Self { flat: Some(flat), lean_apps, ..Self::default() }
    }

    pub(super) fn swap_flat(&mut self, flat: FlatParsers, live_lean_handles: FxHashMap<Pid, u32>) {
        self.flat = Some(flat);
        self.nodes = Vec::new();
        self.overrides.clear();
        self.overrides.shrink_to_fit();
        self.lean_handles = live_lean_handles;
        self.infos = FxHashMap::default();
        self.invalidated_infos = FxHashSet::default();
        self.decls = FxHashMap::default();
        self.removed_decls = FxHashSet::default();
        self.aliases = FxHashMap::default();
        self.symbols = FxHashMap::default();
        self.decl_nodes = FxHashMap::default();
    }

    pub(super) fn set_lean_handle(&mut self, id: Pid, h: u32) {
        let base_len = self.base_node_len();
        if (id as usize) < base_len {
            if let Some(P::Lean(old, _, _)) = self.overrides.get_mut(&id) {
                *old = h;
            } else {
                self.lean_handles.insert(id, h);
            }
        } else {
            let P::Lean(old, _, _) = &mut self.nodes[id as usize - base_len] else { panic!("cached Lean parser node") };
            *old = h;
        }
    }

    #[inline]
    fn base_node_len(&self) -> usize {
        self.flat.as_ref().map_or(0, FlatParsers::node_len)
    }

    #[inline]
    pub(super) fn total_zygote_nodes(&self) -> usize {
        self.base_node_len() + self.nodes.len()
    }

    pub fn layer_for_lane(&mut self) {
        self.lane_mode = true;
    }

    #[inline]
    pub fn node_view(&self, id: Pid) -> PView<'_> {
        self.lookup(id, self.flat_nodes())
    }

    fn flat_nodes(&self) -> &[FlatNode] {
        self.flat.as_ref().map_or(&[], FlatParsers::nodes)
    }

    #[inline(always)]
    fn lookup(&self, id: Pid, mapped: &[FlatNode]) -> PView<'_> {
        let idx = id as usize;
        let base_len = mapped.len();
        let zygote_len = base_len + self.nodes.len();
        if idx < zygote_len {
            if !self.lane_overrides.is_empty() && let Some(p) = self.lane_overrides.get(&id) {
                return PView::from_p(p);
            }
            if idx < base_len {
                if !self.overrides.is_empty() && let Some(p) = self.overrides.get(&id) {
                    return PView::from_p(p);
                }
                return self.flat.as_ref().unwrap().node_view(id, &mapped[idx], &self.lean_handles);
            }
            PView::from_p(&self.nodes[idx - base_len])
        } else {
            PView::from_p(&self.lane_nodes[idx - zygote_len])
        }
    }

    pub fn node_owned(&self, id: Pid) -> P {
        self.node_view(id).to_owned()
    }

    #[inline]
    pub fn closure(&self, id: u32) -> &V {
        let idx = id as usize;
        if idx < self.closures.len() {
            &self.closures[idx]
        } else {
            &self.lane_closures[idx - self.closures.len()]
        }
    }

    pub fn decl_get(&self, d: &Name) -> Option<Pid> {
        if !self.lane_decls.is_empty()
            && let Some(&entry) = self.lane_decls.get(d)
        {
            return entry;
        }
        if let Some(&p) = self.decls.get(d) {
            return Some(p);
        }
        if !self.removed_decls.is_empty() && self.removed_decls.contains(d) {
            return None;
        }
        self.flat.as_ref().and_then(|f| f.g_decl_get(*d))
    }

    pub fn decl_insert(&mut self, d: Name, p: Pid) {
        if self.lane_mode {
            self.lane_decls.insert(d, Some(p));
        } else {
            self.removed_decls.remove(&d);
            self.decls.insert(d, p);
        }
    }

    pub fn decl_remove(&mut self, d: &Name) {
        if self.lane_mode {
            if self.decls.contains_key(d) || (!self.removed_decls.contains(d) && self.flat.as_ref().is_some_and(|f| f.g_decl_get(*d).is_some())) {
                self.lane_decls.insert(*d, None);
            } else {
                self.lane_decls.remove(d);
            }
        } else {
            self.decls.remove(d);
            if self.flat.as_ref().is_some_and(|f| f.g_decl_get(*d).is_some()) {
                self.removed_decls.insert(*d);
            }
        }
    }

    pub fn alias_get(&self, n: &Name) -> Option<Option<Pid>> {
        if !self.lane_aliases.is_empty()
            && let Some(&entry) = self.lane_aliases.get(n)
        {
            return Some(entry);
        }
        if let Some(&entry) = self.aliases.get(n) {
            return Some(entry);
        }
        self.flat.as_ref().and_then(|f| f.g_alias_get(*n))
    }

    pub fn alias_insert(&mut self, n: Name, p: Option<Pid>) {
        if self.lane_mode {
            self.lane_aliases.insert(n, p);
        } else {
            self.aliases.insert(n, p);
        }
    }

    pub fn lean_app_get(&self, key: &(LeanParser, Vec<Pid>)) -> Option<Pid> {
        if !self.lane_lean_apps.is_empty()
            && let Some(&p) = self.lane_lean_apps.get(key)
        {
            return Some(p);
        }
        self.lean_apps.get(key).copied()
    }

    pub fn lean_app_insert(&mut self, key: (LeanParser, Vec<Pid>), p: Pid) {
        if self.lane_mode {
            self.lane_lean_apps.insert(key, p);
        } else {
            self.lean_apps.insert(key, p);
        }
    }

    pub fn symbol_get(&self, id: Pid) -> Option<Cow<'_, Written>> {
        if !self.lane_symbols.is_empty()
            && let Some(w) = self.lane_symbols.get(&id)
        {
            return Some(Cow::Borrowed(w));
        }
        if let Some(w) = self.symbols.get(&id) {
            return Some(Cow::Borrowed(w));
        }
        self.flat.as_ref().and_then(|f| f.g_symbol_get(id)).map(Cow::Owned)
    }

    pub fn symbol_insert(&mut self, id: Pid, w: Written) {
        if self.lane_mode {
            self.lane_symbols.insert(id, w);
        } else {
            self.symbols.insert(id, w);
        }
    }

    pub fn decl_node_get(&self, id: Pid) -> Option<Name> {
        if !self.lane_decl_nodes.is_empty()
            && let Some(&n) = self.lane_decl_nodes.get(&id)
        {
            return Some(n);
        }
        if let Some(&n) = self.decl_nodes.get(&id) {
            return Some(n);
        }
        self.flat.as_ref().and_then(|f| f.g_decl_node_get(id))
    }

    pub fn decl_node_insert(&mut self, id: Pid, n: Name) {
        if self.lane_mode {
            self.lane_decl_nodes.insert(id, n);
        } else {
            self.decl_nodes.insert(id, n);
        }
    }

    pub fn unsupported_decl_holes(&self, d: Name) -> Vec<Pid> {
        let mut out = Vec::new();
        if let Some(flat) = &self.flat {
            for kv in flat.unsupported_holes_for(d) {
                if matches!(self.node_view(kv.val), PView::Unsupported(_)) {
                    out.push(kv.val);
                }
            }
        }
        for (&p, &n) in self.decl_nodes.iter().chain(self.lane_decl_nodes.iter()) {
            if n == d && matches!(self.node_view(p), PView::Unsupported(_)) && !out.contains(&p) {
                out.push(p);
            }
        }
        for (&p, node) in self.overrides.iter().chain(self.lane_overrides.iter()) {
            if matches!(node, P::Unsupported(_)) && self.decl_node_get(p) == Some(d) && !out.contains(&p) {
                out.push(p);
            }
        }
        out
    }

    pub fn has_unsupported_decl_hole(&self, d: Name) -> bool {
        if let Some(flat) = &self.flat
            && flat.unsupported_holes_for(d).iter().any(|kv| matches!(self.node_view(kv.val), PView::Unsupported(_)))
        {
            return true;
        }
        if self.decl_nodes.iter().chain(self.lane_decl_nodes.iter())
            .any(|(&p, &n)| n == d && matches!(self.node_view(p), PView::Unsupported(_)))
        {
            return true;
        }
        self.overrides.iter().chain(self.lane_overrides.iter())
            .any(|(&p, node)| matches!(node, P::Unsupported(_)) && self.decl_node_get(p) == Some(d))
    }

    pub fn is_lean_unreadable(&self, d: &Name) -> bool {
        self.lean_unreadable.contains(d) || (!self.lane_lean_unreadable.is_empty() && self.lane_lean_unreadable.contains(d))
    }

    pub fn mark_lean_unreadable(&mut self, d: Name) {
        if self.lane_mode {
            self.lane_lean_unreadable.insert(d);
        } else {
            self.lean_unreadable.insert(d);
        }
    }

    pub fn add(&mut self, p: P) -> Pid {
        let base_len = self.base_node_len();
        if self.lane_mode {
            let id = (base_len + self.nodes.len() + self.lane_nodes.len()) as Pid;
            self.lane_nodes.push(p);
            id
        } else {
            let id = (base_len + self.nodes.len()) as Pid;
            self.nodes.push(p);
            id
        }
    }

    pub fn add_closure(&mut self, v: V) -> u32 {
        if self.lane_mode {
            let id = (self.closures.len() + self.lane_closures.len()) as u32;
            self.lane_closures.push(v);
            id
        } else {
            self.closures.push(v);
            (self.closures.len() - 1) as u32
        }
    }

    pub fn set(&mut self, id: Pid, p: P) {
        let idx = id as usize;
        let base_len = self.base_node_len();
        let zygote_len = base_len + self.nodes.len();
        if self.lane_mode {
            if idx < zygote_len {
                self.lane_overrides.insert(id, p);
                self.lane_infos.insert(id, None);
            } else {
                self.lane_nodes[idx - zygote_len] = p;
                self.lane_infos.remove(&id);
            }
        } else if idx < base_len {
            self.overrides.insert(id, p);
            self.infos.remove(&id);
            self.invalidated_infos.insert(id);
        } else {
            self.nodes[idx - base_len] = p;
            self.infos.remove(&id);
        }
    }

    /// A parser named by `parserOfStack` reads its declaration's cached info. Intermediate
    /// combinators can compute theirs again from the graph if a later parser uses them.
    pub(super) fn retain_decl_infos(&mut self) {
        let mut keep: FxHashSet<Pid> = self.decls.values().copied().collect();
        if let Some(flat) = &self.flat {
            for kv in flat.g_decls_table() {
                if kv.key != u32::MAX && !self.removed_decls.contains(&Name(kv.key)) && !self.decls.contains_key(&Name(kv.key)) {
                    keep.insert(kv.val);
                }
            }
        }
        self.infos.retain(|id, _| keep.contains(id));
        self.shrink_to_fit();
    }

    pub(super) fn shrink_to_fit(&mut self) {
        self.nodes.shrink_to_fit();
        self.infos.shrink_to_fit();
    }

    pub(super) fn collect_all_infos(&self) -> Vec<(Pid, Arc<PInfo>)> {
        let mut out: FxHashMap<Pid, Arc<PInfo>> = FxHashMap::default();
        if let Some(flat) = &self.flat {
            for kv in flat.info_table() {
                if kv.key != u32::MAX && !self.invalidated_infos.contains(&kv.key) {
                    out.insert(kv.key, Arc::new(flat.decode_pinfo(kv.val)));
                }
            }
        }
        for (&pid, info) in &self.infos {
            out.insert(pid, info.clone());
        }
        let mut pairs: Vec<(Pid, Arc<PInfo>)> = out.into_iter().collect();
        pairs.sort_unstable_by_key(|&(pid, _)| pid);
        pairs
    }

    pub(super) fn collect_all_decls(&self) -> Vec<(Name, Pid)> {
        let mut out: FxHashMap<Name, Pid> = FxHashMap::default();
        if let Some(flat) = &self.flat {
            for kv in flat.g_decls_table() {
                if kv.key != u32::MAX && !self.removed_decls.contains(&Name(kv.key)) {
                    out.insert(Name(kv.key), kv.val);
                }
            }
        }
        for (&n, &p) in &self.decls {
            out.insert(n, p);
        }
        out.into_iter().collect()
    }

    pub(super) fn collect_all_aliases(&self) -> Vec<(Name, Option<Pid>)> {
        let mut out: FxHashMap<Name, Option<Pid>> = FxHashMap::default();
        if let Some(flat) = &self.flat {
            for kv in flat.g_aliases_table() {
                if kv.key != u32::MAX {
                    out.insert(Name(kv.key), (kv.val != u32::MAX).then_some(kv.val));
                }
            }
        }
        for (&n, &p) in &self.aliases {
            out.insert(n, p);
        }
        out.into_iter().collect()
    }

    pub(super) fn collect_all_symbols(&self) -> Vec<(Pid, Written)> {
        let mut out: FxHashMap<Pid, Written> = FxHashMap::default();
        if let Some(flat) = &self.flat {
            for s in flat.g_symbols_table() {
                if s.pid != u32::MAX {
                    out.insert(s.pid, flat.g_symbol_get(s.pid).unwrap());
                }
            }
        }
        for (&p, w) in &self.symbols {
            out.insert(p, w.clone());
        }
        out.into_iter().collect()
    }

    pub(super) fn collect_all_decl_nodes(&self) -> Vec<(Pid, Name)> {
        let mut out: FxHashMap<Pid, Name> = FxHashMap::default();
        if let Some(flat) = &self.flat {
            for kv in flat.g_decl_nodes_table() {
                if kv.key != u32::MAX {
                    out.insert(kv.key, Name(kv.val));
                }
            }
        }
        for (&p, &n) in &self.decl_nodes {
            out.insert(p, n);
        }
        out.into_iter().collect()
    }

    pub(super) fn collect_all_lean_apps(&self) -> Vec<((LeanParser, Vec<Pid>), Pid)> {
        self.lean_apps.iter().map(|(k, &v)| (k.clone(), v)).collect()
    }

    /// Visit the cached tokens of `id` without allocating a [`PInfo`] when backed by a flat archive.
    pub fn for_each_info_cached_token(&self, id: Pid, mut cb: impl FnMut(&str)) {
        if !self.lane_infos.is_empty() && let Some(slot) = self.lane_infos.get(&id) {
            let info = slot.as_ref().expect("parser info computed");
            for tk in &info.tokens {
                cb(tk.as_str());
            }
            return;
        }
        if let Some(info) = self.infos.get(&id) {
            for tk in &info.tokens {
                cb(tk.as_str());
            }
            return;
        }
        if !self.invalidated_infos.contains(&id)
            && let Some(flat) = &self.flat
            && flat.for_each_info_token(id, cb)
        {
            return;
        }
        panic!("parser info computed");
    }

    /// The info of a parser whose info was computed.
    pub fn info_cached(&self, id: Pid) -> Arc<PInfo> {
        if !self.lane_infos.is_empty() && let Some(slot) = self.lane_infos.get(&id) {
            return slot.clone().expect("parser info computed");
        }
        if let Some(i) = self.infos.get(&id) {
            return i.clone();
        }
        if !self.invalidated_infos.contains(&id)
            && let Some(flat) = &self.flat
            && let Some(idx) = flat.lookup_info_idx(id)
        {
            return Arc::new(flat.decode_pinfo(idx));
        }
        panic!("parser info computed")
    }

    /// The parser's info, as Lean's combinators compute it.
    pub fn info(&mut self, id: Pid) -> Arc<PInfo> {
        if self.lane_mode {
            if !self.lane_infos.is_empty() {
                match self.lane_infos.get(&id) {
                    Some(Some(i)) => return i.clone(),
                    Some(None) => {
                        let i = self.compute_info(id);
                        self.lane_infos.insert(id, Some(i.clone()));
                        return i;
                    }
                    None => {}
                }
            }
            if let Some(i) = self.infos.get(&id) {
                return i.clone();
            }
            if !self.invalidated_infos.contains(&id)
                && let Some(flat) = &self.flat
                && let Some(idx) = flat.lookup_info_idx(id)
            {
                let i = Arc::new(flat.decode_pinfo(idx));
                self.lane_infos.insert(id, Some(i.clone()));
                return i;
            }
            let i = self.compute_info(id);
            self.lane_infos.insert(id, Some(i.clone()));
            return i;
        }
        if let Some(i) = self.infos.get(&id) {
            return i.clone();
        }
        if !self.invalidated_infos.contains(&id)
            && let Some(flat) = &self.flat
            && let Some(idx) = flat.lookup_info_idx(id)
        {
            let i = Arc::new(flat.decode_pinfo(idx));
            self.infos.insert(id, i.clone());
            return i;
        }
        let i = self.compute_info(id);
        self.infos.insert(id, i.clone());
        i
    }

    fn compute_info(&mut self, id: Pid) -> Arc<PInfo> {
        enum Action {
            Return(Arc<PInfo>),
            Delegate(Pid),
            Node(Name, Pid),
            Seq(Pid, Pid),
            Merge(Pid, Pid),
            Opt(Pid),
            UnknownOf(Pid),
            SepBy { p: Pid, sep: Pid, one: bool },
            Ready(PInfo),
        }
        let action = match self.node_view(id) {
            PView::Hole(n) => panic!("parser info of {n:?} while it is being defined"),
            PView::Lean(_, _, i) | PView::Mk(_, i) => Action::Return(i.to_rc()),
            PView::Pp(_) => Action::Ready(PInfo::eps()),
            PView::PpWrap(_, q) | PView::SepByIndent { inner: q, .. } | PView::LeadingNode { inner: q, .. } | PView::TrailingNode { inner: q, .. } => Action::Delegate(q),
            PView::Node(n, q) | PView::TrailingNodeAux(n, q) => Action::Node(n, q),
            PView::Alias(q) | PView::Atomic(q) | PView::Lookahead(q) | PView::Many1NoAntiquot(q) | PView::TokenWithAntiquot(q) | PView::WithPosition(q) | PView::WithPositionAfterLinebreak(q) | PView::AddQuotDepth(_, q) | PView::SuppressInsideQuot(q) | PView::WithoutPosition(q) | PView::WithForbidden(_, q) | PView::WithoutForbidden(q) | PView::WithCache(_, q) | PView::WithResetCache(q) | PView::SetExpected(_, q) | PView::Recover(q, _) | PView::WithForbiddens(_, q) | PView::WithoutVerso(q) | PView::WithSetOption(q, _) | PView::WithOpen(q, _) => Action::Delegate(q),
            PView::AndThen(a, b) | PView::WithAntiquotSuffixSplice(_, a, b) => Action::Seq(a, b),
            PView::OrElse(a, b) | PView::WithAntiquot(a, b, _) | PView::IfVerso(a, b, _) => Action::Merge(a, b),
            PView::OptionalNoAntiquot(q) => Action::Opt(q),
            PView::ManyNoAntiquot(q) | PView::Many1Unbox(q) => Action::UnknownOf(q),
            PView::SepByNoAntiquot { p, sep, one, .. } => Action::SepBy { p, sep, one },
            PView::Error(_) | PView::CheckPrec(_) | PView::CheckLhsPrec(_) | PView::SetLhsPrec(_) | PView::CheckWsBefore(_) | PView::CheckNoWsBefore(_) | PView::CheckLinebreakBefore(_) | PView::CheckColGe(_) | PView::Skip => Action::Ready(PInfo::eps()),
            // `nodeInfo hygieneInfoKind epsilonInfo`.
            PView::HygieneInfoNoAntiquot(k) => Action::Ready(PInfo::eps().node(k)),
            PView::SymbolNoAntiquot(s) | PView::DocCommentOpen(s) => {
                let t = TokenStr::new(s);
                Action::Ready(PInfo::new(First::Tokens(vec![t]), vec![t]))
            }
            PView::NonReservedSymbolNoAntiquot(s, include_ident) => {
                let s = TokenStr::new(s);
                Action::Ready(PInfo::new(First::Tokens(if include_ident { vec![s, "ident".into()] } else { vec![s] }), Vec::new()))
            }
            PView::UnicodeSymbolNoAntiquot(s, a) => {
                let (s, a) = (TokenStr::new(s), TokenStr::new(a));
                Action::Ready(PInfo::new(First::Tokens(vec![s, a]), vec![s, a]))
            }
            PView::Lit { key, .. } => Action::Ready(PInfo::atomic(key)),
            PView::HexnumNoAntiquot => Action::Ready(PInfo::atomic("hexnum")),
            PView::IdentNoAntiquot | PView::IdentEq(_) => Action::Ready(PInfo::atomic("ident")),
            PView::FieldIdxFn => Action::Ready(PInfo::atomic("fieldIdx")),
            PView::WithoutInfo(_) | PView::RawIdentNoAntiquot | PView::ErrorAtSavedPos(..) | PView::NotFollowedBy(..) | PView::CheckColEq(_) | PView::CheckColGt(_) | PView::CheckLineEq(_) | PView::CheckNoImmediateColon | PView::Eoi | PView::Category(..) | PView::PushNone | PView::CommentBody | PView::Unsupported(_) | PView::TakeUntil(_) | PView::TakeWhile(_) | PView::Ch(..) | PView::Raw(..) | PView::FinishCommentBlock(..) | PView::CheckStackTop(..) | PView::InterpolatedStr(_) | PView::ParserOfStack(..) | PView::Script(..) | PView::IdToken(..) => Action::Ready(PInfo::unknown()),
        };
        let same = |g: &mut Graph, q: Pid| (*g.info(q)).clone();
        let info = match action {
            Action::Return(r) => return r,
            Action::Delegate(q) => return self.info(q),
            Action::Node(n, q) => same(self, q).node(n),
            Action::Seq(a, b) => {
                let (a, b) = (same(self, a), same(self, b));
                PInfo { first: a.first.seq(b.first), tokens: cat(a.tokens, b.tokens), kinds: cat(b.kinds, a.kinds) }
            }
            Action::Merge(a, b) => {
                let (a, b) = (same(self, a), same(self, b));
                PInfo { first: a.first.merge(b.first), tokens: cat(a.tokens, b.tokens), kinds: cat(b.kinds, a.kinds) }
            }
            Action::Opt(q) => {
                let i = same(self, q);
                PInfo { first: i.first.to_optional(), ..i }
            }
            Action::UnknownOf(q) => PInfo { first: First::Unknown, ..same(self, q) },
            Action::SepBy { p, sep, one } => {
                let (a, b) = (same(self, p), same(self, sep));
                PInfo { first: if one { a.first } else { First::Unknown }, tokens: cat(a.tokens, b.tokens), kinds: cat(b.kinds, a.kinds) }
            }
            Action::Ready(i) => i,
        };
        Arc::new(info)
    }
}

/// Preserve immutable parser-info sharing in the dependency cache.
// Needs the parser plan cache, which is not ported.
#[cfg(any())]
mod info_cache {
    use super::*;
    use crate::env::Store;
    use crate::parse::parsers::Parsers;

    mod tests {
        use super::*;

        #[test]
        fn parser_node_stays_compact() {
            assert!(std::mem::size_of::<P>() <= 24, "P grew to {} bytes", std::mem::size_of::<P>());
        }

        #[test]
        fn dependency_cache_retains_named_parser_info_and_recomputes_its_children() {
            let mut st = Store::empty();
            let first_name = st.names.len();
            let mut ps = Parsers::empty(&mut st.names);
            let k_name = st.names.of("K");
            let d_name = st.names.of("D");
            let token = ps.g.add(P::SymbolNoAntiquot("jsx".into()));
            let node = ps.g.add(P::Node(k_name, token));
            let parser = ps.g.add(P::Alias(node));
            ps.g.decls.insert(d_name, parser);
            let expected = ps.g.info(parser);
            let path = std::env::temp_dir().join(format!("leap-info-cache-retain-{}", std::process::id()));
            let _saved = crate::parse::cache::save(&path, &st, first_name, ps);
            let mut fresh = Store::empty();
            let mut restored = crate::parse::cache::load(&path, &mut fresh).unwrap().g;
            let _ = std::fs::remove_file(&path);
            assert!(restored.flat.as_ref().unwrap().lookup_info_idx(node).is_none());
            for info in [restored.info_cached(parser), restored.info(node)] {
                assert_eq!(info.first, expected.first);
                assert_eq!(info.tokens, expected.tokens);
                assert_eq!(info.kinds, expected.kinds);
            }
        }

        #[test]
        fn wrappers_share_info_after_cache_roundtrip() {
            let mut st = Store::empty();
            let first_name = st.names.len();
            let mut ps = Parsers::empty(&mut st.names);
            let k_name = st.names.of("K");
            let d_node = st.names.of("D.node");
            let d_wrap = st.names.of("D.wrap");
            let d_tok = st.names.of("D.tok");
            let token = ps.g.add(P::SymbolNoAntiquot("token".into()));
            let node = ps.g.add(P::Node(k_name, token));
            let mut wrapped = node;
            for _ in 0..64 {
                wrapped = ps.g.add(P::WithPosition(wrapped));
                ps.g.info(wrapped);
            }
            let unread = ps.g.add(P::Alias(wrapped));
            ps.g.decls.insert(d_node, node);
            ps.g.decls.insert(d_wrap, wrapped);
            ps.g.decls.insert(d_tok, token);
            let info = ps.g.info(node);
            assert!(Arc::ptr_eq(&info, &ps.g.info(wrapped)));
            assert_eq!(info.tokens.as_slice(), &[TokenStr::new("token")]);
            assert_eq!(info.kinds, vec![k_name]);
            let inner = ps.g.info(token);
            assert!(!Arc::ptr_eq(&inner, &info));
            assert!(inner.kinds.is_empty());

            let path = std::env::temp_dir().join(format!("leap-info-cache-share-{}", std::process::id()));
            let _saved = crate::parse::cache::save(&path, &st, first_name, ps);
            let mut fresh = Store::empty();
            let mut restored = crate::parse::cache::load(&path, &mut fresh).unwrap().g;
            let _ = std::fs::remove_file(&path);
            let flat = restored.flat.as_ref().unwrap();
            assert_eq!(flat.lookup_info_idx(node), flat.lookup_info_idx(wrapped));
            let info = restored.info_cached(node);
            assert_eq!(info.kinds, vec![k_name]);
            let unread_info = restored.info(unread);
            assert_eq!(unread_info.kinds, vec![k_name]);
            assert!(Arc::ptr_eq(&restored.info_cached(wrapped), &unread_info));
            let r_inner = restored.info_cached(token);
            assert_eq!(r_inner.first, inner.first);
            assert_eq!(r_inner.tokens, inner.tokens);
            assert_eq!(r_inner.kinds, inner.kinds);
        }

        #[test]
        fn lane_layering_preserves_zygote_graph_and_invalidates_overridden_info() {
            let mut graph = Graph::default();
            let base_tok = graph.add(P::SymbolNoAntiquot("base".into()));
            let base_hole = graph.add(P::Unsupported(Name(42)));
            graph.decl_node_insert(base_hole, Name(42));
            graph.symbol_insert(base_tok, Written { sym: "base".into(), ascii: None, preserve: false });
            let _ = graph.info(base_tok);
            let _ = graph.info(base_hole);
            let base_nodes_len = graph.nodes.len();
            let base_infos_len = graph.infos.len();

            graph.layer_for_lane();
            let lane_tok = graph.add(P::SymbolNoAntiquot("lane".into()));
            graph.symbol_insert(lane_tok, Written { sym: "lane".into(), ascii: None, preserve: false });
            assert_eq!(graph.nodes.len(), base_nodes_len);
            assert_eq!(graph.infos.len(), base_infos_len);
            assert_eq!(graph.info(lane_tok).tokens.as_slice(), &[TokenStr::new("lane")]);
            assert_eq!(graph.symbol_get(base_tok).unwrap().sym.as_ref(), "base");
            assert_eq!(graph.symbol_get(lane_tok).unwrap().sym.as_ref(), "lane");

            // Override a zygote hole in lane mode: updates node and invalidates zygote cached info without touching zygote.
            assert_eq!(graph.unsupported_decl_holes(Name(42)), vec![base_hole]);
            graph.set(base_hole, P::Alias(lane_tok));
            assert!(graph.unsupported_decl_holes(Name(42)).is_empty());
            assert_eq!(graph.info(base_hole).tokens.as_slice(), &[TokenStr::new("lane")]);
            assert!(matches!(graph.nodes[base_hole as usize], P::Unsupported(Name(42))));
            assert_eq!(graph.symbols.len(), 1);
            assert_eq!(graph.decl_nodes.len(), 1);
        }
    }
}

/// Lean's `LeadingIdentBehavior`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(serde::Serialize, serde::Deserialize)]
pub enum Behavior {
    Default,
    Symbol,
    Both,
}

/// Lean's `PrattParsingTables`, keyed by token: identifiers are `ident`, literals their kind's name.
#[derive(Clone, Default)]
#[derive(serde::Serialize, serde::Deserialize)]
pub struct Tables {
    pub leading_table: im::HashMap<TokenStr, Arc<[(Pid, u32)]>>,
    pub leading_parsers: Vec<(Pid, u32)>,
    pub trailing_table: im::HashMap<TokenStr, Arc<[(Pid, u32)]>>,
    pub trailing_parsers: Vec<(Pid, u32)>,
}

#[derive(Clone)]
#[derive(serde::Serialize, serde::Deserialize)]
pub struct Category {
    pub decl: Name,
    pub behavior: Behavior,
    pub tables: Tables,
    /// The category's antiquotation parser (`mkCategoryAntiquotParser`).
    pub antiquot: Pid,
    /// The parser of each declaration added to the category.
    pub decls: im::HashMap<Name, Pid>,
}

/// What parsing a command sees of the environment: the token table and the categories.
#[derive(Clone)]
pub struct Scope {
    pub tokens: TokenTable,
    pub cats: im::HashMap<Name, Shared<Category>>,
    /// The scoped entries of the visible modules by namespace, and the namespaces whose entries are active.
    pub scoped: im::HashMap<Name, im::Vector<Scoped>>,
    /// Uncompiled scoped entries deferred until their namespace is activated in single-module builds.
    pub deferred_scoped: im::HashMap<Name, Arc<Vec<(Arc<str>, crate::parse::state::Entry)>>>,
    pub active: FxHashSet<Name>,
    /// The syntax node kinds (`isValidSyntaxNodeKind`).
    pub kinds: crate::name::NameSet,
}

impl Scope {
    /// Whether two scopes that come from one are the same: the tables they are made of are shared.  (The node kinds are
    /// not looked at: they change with the entries a file gives its importers.)
    pub fn same(&self, other: &Scope) -> bool {
        self.tokens.shares(&other.tokens)
            && self.cats.ptr_eq(&other.cats)
            && self.scoped.ptr_eq(&other.scoped)
            && self.deferred_scoped.ptr_eq(&other.deferred_scoped)
            && self.active == other.active
    }
}

/// A parser-extension entry, its parser already read.
#[derive(Clone)]
#[derive(serde::Serialize, serde::Deserialize)]
pub enum Scoped {
    Token(TokenStr),
    Kind(Name),
    Category(Name, Shared<Category>),
    Parser { cat: Name, decl: Name, leading: bool, p: Pid, prio: u32, first: First },
}

impl Scope {
    /// `activateScoped`: add the entries scoped to `ns`.
    pub fn activate(&mut self, ns: Name) {
        if !self.active.insert(ns) {
            return;
        }
        let scoped = self.scoped.clone();
        for e in scoped.get(&ns).into_iter().flatten() {
            self.apply(e);
        }
    }
    /// `ParserExtension.addEntryImpl`.
    pub fn apply(&mut self, e: &Scoped) {
        match e {
            Scoped::Token(t) => self.tokens.insert(t),
            Scoped::Kind(k) => {
                if !self.kinds.contains(k) {
                    self.kinds.insert(*k);
                }
            }
            Scoped::Category(c, ct) => {
                self.cats.entry(*c).or_insert_with(|| ct.clone());
            }
            Scoped::Parser { cat, decl, leading, p, prio, first } => {
                if let Some(ct) = self.cats.get_mut(cat) {
                    ct.add(*decl, *leading, *p, *prio, first);
                }
            }
        }
    }
}

impl Category {
    /// `addLeadingParser` and `addTrailingParser`: index the parser by its first tokens, or among those
    /// without.
    pub fn add(&mut self, decl: Name, leading: bool, p: Pid, prio: u32, first: &First) {
        match first {
            First::Tokens(tks) | First::Opt(tks) => {
                self.add_flat_tokens(decl, leading, p, prio, tks.iter().map(|t| t.as_str()));
            }
            _ => self.add_unindexed(decl, leading, p, prio),
        }
    }

    pub(super) fn add_flat_tokens<'a>(&mut self, decl: Name, leading: bool, p: Pid, prio: u32, tks: impl Iterator<Item = &'a str>) {
        self.decls.insert(decl, p);
        let t = &mut self.tables;
        let table = if leading { &mut t.leading_table } else { &mut t.trailing_table };
        let mut seen: smallvec::SmallVec<[&'a str; 4]> = smallvec::SmallVec::new();
        for tk in tks {
            if !seen.contains(&tk) {
                seen.push(tk);
                let previous = table.get(tk).map_or(&[][..], Arc::as_ref);
                let candidates = std::iter::once((p, prio)).chain(previous.iter().copied()).collect();
                table.insert(TokenStr::new(tk), candidates);
            }
        }
    }

    pub(super) fn add_unindexed(&mut self, decl: Name, leading: bool, p: Pid, prio: u32) {
        self.decls.insert(decl, p);
        let list = if leading { &mut self.tables.leading_parsers } else { &mut self.tables.trailing_parsers };
        list.insert(0, (p, prio));
    }
}

/// Lean's `Error`: the token it is at (missing when unset), what was unexpected, and what was expected.
#[derive(Clone, Debug)]
pub struct Error {
    pub unexpected_tk: Stx,
    pub unexpected: Arc<str>,
    pub expected: Vec<Arc<str>>,
}

impl PartialEq for Error {
    fn eq(&self, o: &Error) -> bool {
        self.unexpected == o.unexpected && self.expected == o.expected && self.unexpected_tk.struct_eq(&o.unexpected_tk)
    }
}

impl Error {
    fn new(unexpected: Arc<str>, expected: Vec<Arc<str>>) -> Error {
        Error { unexpected_tk: Stx::Missing, unexpected, expected }
    }
    fn merge(self, e2: Error) -> Error {
        Error {
            unexpected_tk: e2.unexpected_tk,
            unexpected: if e2.unexpected.is_empty() { self.unexpected } else { e2.unexpected },
            expected: cat(self.expected, e2.expected),
        }
    }
    fn expected(m: &str) -> Error {
        Error::new("".into(), vec![m.into()])
    }

    /// `mkErrorMessage` (`Lean/Parser/Module.lean`) of the error at `pos`, with `trailing` the trailing whitespace of
    /// the syntax stack's last original syntax (`lastTrailing`): where it is reported, where its range ends, and its
    /// text (`Error.toString`).
    pub fn report(&self, pos: u32, trailing: Option<(u32, u32)>) -> (u32, Option<u32>, String) {
        let (mut pos, mut end) = (pos, None);
        let mut unexpected = self.unexpected.to_string();
        if !matches!(self.unexpected_tk, Stx::Missing) {
            if let Some(start) = self.unexpected_tk.head_info().and_then(Info::pos)
                && let Some(stop) = self.unexpected_tk.tail_info().and_then(Info::end)
            {
                (pos, end) = (start, Some(stop));
            }
            unexpected = match &self.unexpected_tk {
                Stx::Ident(..) => "unexpected identifier".into(),
                Stx::Atom(_, v) => format!("unexpected token '{v}'"),
                _ => "unexpected token".into(),
            };
            if let Some((start, stop)) = trailing
                && stop == pos
            {
                pos = start;
            }
        }
        let mut parts = Vec::new();
        if !unexpected.is_empty() {
            parts.push(unexpected);
        }
        if !self.expected.is_empty() {
            let mut expected: Vec<&str> = self.expected.iter().map(|e| &**e).collect();
            expected.sort();
            expected.dedup();
            let n = expected.len();
            let mut text = String::from("expected ");
            for (i, e) in expected.iter().enumerate() {
                text.push_str(e);
                if i + 2 == n {
                    text.push_str(" or ");
                } else if i + 1 < n {
                    text.push_str(", ");
                }
            }
            parts.push(text);
        }
        (pos, end, parts.join("; "))
    }
}

/// Lean's `CacheableParserContext` and the token table and categories in force.
#[derive(Clone)]
pub struct Ctx {
    pub prec: u32,
    pub quot_depth: u32,
    pub suppress_inside_quot: bool,
    pub saved_pos: Option<u32>,
    pub forbidden: Arc<Vec<Arc<str>>>,
    pub scope: Arc<Scope>,
    /// Namespaces opened by an enclosing `open … in` in the command being parsed.
    pub opened: Arc<Vec<Name>>,
    /// The options `doc.verso` and `doc.verso.module`.
    pub verso: bool,
    pub verso_module: Option<bool>,
}

impl Ctx {
    fn same_cacheable(&self, o: &Ctx) -> bool {
        self.prec == o.prec && self.quot_depth == o.quot_depth && self.suppress_inside_quot == o.suppress_inside_quot && self.saved_pos == o.saved_pos && (Arc::ptr_eq(&self.forbidden, &o.forbidden) || self.forbidden == o.forbidden)
    }
}

#[derive(Clone)]
struct TokenCache {
    start: u32,
    stop: u32,
    token: Stx,
}

struct CacheEntry {
    ctx: Ctx,
    stx: Stx,
    lhs_prec: u32,
    pos: u32,
    err: Option<Error>,
}

/// Lean's `ParserState`.
pub struct St {
    pub stack: Vec<Stx>,
    /// `SyntaxStack.drop`: the stack entries below it are hidden from the parser running (`withCacheFn`).
    pub drop: usize,
    pub lhs_prec: u32,
    pub pos: u32,
    pub err: Option<Error>,
    tk_cache: TokenCache,
    cache: FxHashMap<(u32, Name), Vec<CacheEntry>>,
    /// The errors recovered from (`recoveredErrors`): where each is, with the stack's [`St::last_trailing`] after the
    /// recovery.
    pub recovered: Vec<(u32, Option<(u32, u32)>, Error)>,
}

impl St {
    pub fn new(src_len: usize, pos: u32) -> St {
        St { stack: Vec::new(), drop: 0, lhs_prec: 0, pos, err: None, tk_cache: TokenCache { start: src_len as u32 + 1, stop: 0, token: Stx::Missing }, cache: FxHashMap::default(), recovered: Vec::new() }
    }
    pub fn size(&self) -> usize {
        self.stack.len() - self.drop
    }
    pub fn has_error(&self) -> bool {
        self.err.is_some()
    }
    /// `lastTrailing`: the trailing whitespace (start and stop) of the last syntax on the stack whose tail has
    /// original source information.
    pub fn last_trailing(&self) -> Option<(u32, u32)> {
        self.stack[self.drop..].iter().rev().find_map(|x| match x.tail_info() {
            Some(Info::Orig { end, trail, .. }) => Some((end, trail)),
            _ => None,
        })
    }
    fn shrink(&mut self, n: usize) {
        self.stack.truncate(self.drop + n);
    }
    /// The top of the stack; missing when the stack is empty (where Lean's `back` panics and goes on with the
    /// default).
    pub fn back(&self) -> Stx {
        self.back_ref().clone()
    }
    fn back_ref(&self) -> &Stx {
        self.stack[self.drop..].last().unwrap_or(&Stx::Missing)
    }
    fn pop(&mut self) {
        if self.size() > 0 {
            self.stack.pop();
        }
    }
    fn restore(&mut self, sz: usize, pos: u32) {
        self.shrink(sz);
        self.err = None;
        self.pos = pos;
    }
    fn mk_node(&mut self, k: Name, ini: usize) {
        if self.err.is_some() && self.size() == ini {
            self.stack.push(Stx::Missing);
        } else {
            let args = self.stack.drain(self.drop + ini..).collect();
            self.stack.push(Stx::Node(Info::None, k, args));
        }
    }
    fn mk_trailing_node(&mut self, k: Name, ini: usize) {
        let args = self.stack.drain(self.drop + ini - 1..).collect();
        self.stack.push(Stx::Node(Info::None, k, args));
    }
    fn set_error(&mut self, e: Error) {
        self.err = Some(e);
    }
    fn mk_error(&mut self, msg: &str) {
        self.set_error(Error::expected(msg));
        self.stack.push(Stx::Missing);
    }
    fn mk_unexpected(&mut self, msg: &str, push_missing: bool) {
        self.set_error(Error::new(msg.into(), Vec::new()));
        if push_missing {
            self.stack.push(Stx::Missing);
        }
    }
    fn mk_error_at(&mut self, msg: &str, pos: u32, ini: Option<usize>) {
        self.pos = pos;
        if let Some(n) = ini {
            self.shrink(n);
        }
        self.set_error(Error::new("".into(), vec![msg.into()]));
        self.stack.push(Stx::Missing);
    }
    /// `mkUnexpectedTokenErrors`: the error is at the token on top of the stack, which becomes missing.
    fn mk_unexpected_token(&mut self, ex: Vec<Arc<str>>, ini_pos: u32) {
        let tk = if self.size() > 0 { self.stack.pop().unwrap() } else { Stx::Missing };
        self.pos = if ini_pos > 0 { ini_pos } else { tk.head_info().and_then(Info::pos).expect("token position") };
        self.set_error(Error { unexpected_tk: tk, unexpected: "".into(), expected: ex });
        self.stack.push(Stx::Missing);
    }
}

pub struct Engine<'a> {
    pub g: &'a Graph,
    /// Borrow the typed node section once for the command, across all combinator calls.
    mapped: &'a [FlatNode],
    pub rt: &'a mut dyn Interp,
    pub k: &'a Kinds,
    pub src: &'a str,
    /// The byte offsets of the line starts, for columns ([`line_starts`]).
    pub lines: &'a [u32],
    /// The parsers for antiquotations in token position, `antiquotExpr`.
    pub antiquot_expr: Pid,
    /// Unsupported parsers run, by declaration.
    pub unsupported: FxHashMap<Name, u32>,
    /// The first error running a Lean parser, including errors inside a native callback.
    pub lean_error: Option<(Name, String)>,
    /// Parser declarations the parse named (`parserOfStack`) that are not read yet.
    pub needed: Vec<Name>,
    /// Deferred scoped parser namespaces opened by `open ... in` during this parse.
    pub needed_scoped: Vec<Name>,
}

impl<'a> Engine<'a> {
    pub fn new(g: &'a Graph, rt: &'a mut dyn Interp, k: &'a Kinds, src: &'a str, lines: &'a [u32], antiquot_expr: Pid) -> Engine<'a> {
        Engine { g, mapped: g.flat_nodes(), rt, k, src, lines, antiquot_expr, unsupported: FxHashMap::default(), lean_error: None, needed: Vec::new(), needed_scoped: Vec::new() }
    }

    /// Run a predicate closure; one that fails to evaluate counts as unsupported and is false.
    fn pred(&mut self, f: u32, arg: Arg) -> bool {
        match self.rt.pred(self.g.closure(f), arg) {
            Ok(b) => b,
            Err(e) => {
                let n = self.unsupported.entry(Name::ANON).or_default();
                if *n < 3 {
                    eprintln!("predicate: {e}");
                }
                *n += 1;
                false
            }
        }
    }

    /// `whitespace`, whose errors push nothing.
    pub fn whitespace(&mut self, c: &Ctx, s: &mut St) {
        match Lexer::new(self.src, &c.scope.tokens).whitespace(s.pos as usize) {
            Ok(p) => s.pos = p as u32,
            Err(e) => {
                s.pos = e.pos as u32;
                s.mk_unexpected(e.msg, false);
            }
        }
    }
    /// `tokenFn` from a fresh state: where the token at `pos` ends.
    pub fn token_end(&mut self, c: &Ctx, pos: u32) -> Option<u32> {
        let mut s = St::new(self.src.len(), pos);
        self.token(Vec::new(), c, &mut s);
        (!s.has_error()).then_some(s.pos)
    }

    /// `InputContext.get`: the character at `i`, `'A'` past the end or inside a character.
    fn get(&self, i: u32) -> char {
        self.src.get(i as usize..).and_then(|s| s.chars().next()).unwrap_or('A')
    }
    fn at_end(&self, i: u32) -> bool {
        i as usize >= self.src.len()
    }
    /// The line and the column in characters of `i` (`FileMap.toPosition`).
    fn position(&self, i: u32) -> (usize, usize) {
        let i = i.min(self.src.len() as u32);
        let line = self.lines.partition_point(|&s| s <= i) - 1;
        let start = self.lines[line] as usize;
        let col = self.src.get(start..i as usize).map_or(0, |s| s.chars().count());
        (line, col)
    }

    /// Shomei: Mathlib's `Superscript.scriptFnNoAntiquot`.  A run of superscript (or subscript) characters, with
    /// white space between its parts when `many`, is written out in the ordinary characters they stand for, and
    /// `inner` parses that text; the positions of what it makes are brought back to the source.
    fn script(&mut self, sub: bool, many: bool, inner: Pid, c: &Ctx, s: &mut St) {
        let (special, normal) = if sub { SUBSCRIPT } else { SUPERSCRIPT };
        let to_normal = |ch: char| special.chars().position(|x| x == ch).and_then(|i| normal.chars().nth(i));
        let start = s.pos;
        // `satisfyTokensFn`: the runs, each with the white space after it.
        if self.at_end(start) {
            return s.mk_unexpected("unexpected end of input", true);
        }
        if to_normal(self.get(start)).is_none() {
            let message = if sub { "expected subscript character" } else { "expected superscript character" };
            return s.mk_unexpected(message, true);
        }
        let mut runs: Vec<(u32, u32, u32)> = Vec::new();
        loop {
            let from = s.pos;
            while !self.at_end(s.pos) && to_normal(self.get(s.pos)).is_some() {
                s.pos = self.next(s.pos);
            }
            if s.pos == from {
                break;
            }
            let stop = s.pos;
            self.whitespace(c, s);
            if s.has_error() {
                return;
            }
            runs.push((from, stop, s.pos));
            if !many {
                break;
            }
        }
        // The text in ordinary characters, and where its positions are in the source: from the first of a pair
        // on, a position is as far from it as its place in the source is from the second.
        let mut text = String::new();
        let mut aligns: Vec<(u32, u32)> = vec![(0, start)];
        for &(from, stop, after) in &runs {
            let mut pos = from;
            while pos < stop {
                let ch = self.get(pos);
                let plain = to_normal(ch).expect("a character of the run");
                text.push(plain);
                pos += ch.len_utf8() as u32;
                if ch.len_utf8() != plain.len_utf8() {
                    aligns.push((text.len() as u32, pos));
                }
            }
            text.push(' ');
            if after - stop != 1 {
                aligns.push((text.len() as u32, after));
            }
        }
        let align = |pos: u32| {
            let i = aligns.partition_point(|&(a, _)| a <= pos);
            let (a, b) = aligns[i.saturating_sub(1)];
            pos - a + b
        };
        let lines = line_starts(&text);
        let mut inner_state = St::new(text.len(), 0);
        let (unsupported, needed, needed_scoped, lean_error) = {
            let mut e = Engine::new(self.g, &mut *self.rt, self.k, &text, &lines, self.antiquot_expr);
            e.run(inner, c, &mut inner_state);
            (e.unsupported, e.needed, e.needed_scoped, e.lean_error)
        };
        for (n, k) in unsupported {
            *self.unsupported.entry(n).or_default() += k;
        }
        self.needed.extend(needed);
        self.needed_scoped.extend(needed_scoped);
        if self.lean_error.is_none() {
            self.lean_error = lean_error;
        }
        s.pos = align(inner_state.pos);
        if let Some(e) = inner_state.err.take() {
            s.set_error(e);
            s.stack.push(Stx::Missing);
            return;
        }
        fn aligned(stx: &Stx, align: &dyn Fn(u32) -> u32) -> Stx {
            let info = |i: &Info| match *i {
                Info::Orig { lead, pos, trail, end } => Info::Orig { lead: align(lead), pos: align(pos), trail: align(trail), end: align(end) },
                Info::Synth { pos, end, canonical } => Info::Synth { pos: align(pos), end: align(end), canonical },
                Info::None => Info::None,
            };
            match stx {
                Stx::Missing => Stx::Missing,
                // The ordinary text stays: `num` and the like read it.
                Stx::Atom(i, v) => Stx::Atom(info(i), v.clone()),
                Stx::Ident(i, (a, b), n, pre) => Stx::Ident(info(i), (align(*a), align(*b)), *n, pre.clone()),
                Stx::Node(i, k, args) => Stx::Node(info(i), *k, args.iter().map(|a| aligned(a, align)).collect()),
            }
        }
        let made = inner_state.back();
        s.stack.push(aligned(&made, &align));
    }

    pub fn run(&mut self, id: Pid, c: &Ctx, s: &mut St) {
        let g = self.g;
        match g.lookup(id, self.mapped) {
            PView::Hole(n) => panic!("parser {n:?} run while it is being defined"),
            PView::Alias(q) => self.run(q, c, s),
            PView::AndThen(p, q) => {
                self.run(p, c, s);
                if !s.has_error() {
                    self.run(q, c, s);
                }
            }
            PView::OrElse(p, q) => self.orelse(p, q, Antiquot::Merge, c, s),
            PView::Node(k, p) => {
                let ini = s.size();
                self.run(p, c, s);
                s.mk_node(k, ini);
            }
            PView::TrailingNodeAux(k, p) => {
                let ini = s.size();
                self.run(p, c, s);
                s.mk_trailing_node(k, ini);
            }
            PView::Error(m) => s.mk_unexpected(m, true),
            PView::ErrorAtSavedPos(m, delta) => {
                if let Some(p) = c.saved_pos {
                    let p = if delta { self.next(p) } else { p };
                    s.pos = p;
                    s.mk_unexpected(m, true);
                }
            }
            PView::CheckPrec(p) => {
                if c.prec > p {
                    s.mk_unexpected("unexpected token at this precedence level; consider parenthesizing the term", true);
                }
            }
            PView::CheckLhsPrec(p) => {
                if s.lhs_prec < p {
                    s.mk_unexpected("unexpected token at this precedence level; consider parenthesizing the term", true);
                }
            }
            PView::SetLhsPrec(p) => {
                if !s.has_error() {
                    s.lhs_prec = p;
                }
            }
            PView::AddQuotDepth(d, p) => {
                let c2 = Ctx { quot_depth: (c.quot_depth as i64 + d as i64).max(0) as u32, ..c.clone() };
                self.run(p, &c2, s);
            }
            PView::SuppressInsideQuot(p) => {
                if c.quot_depth == 0 {
                    let c2 = Ctx { suppress_inside_quot: true, ..c.clone() };
                    self.run(p, &c2, s);
                } else {
                    self.run(p, c, s);
                }
            }
            PView::Atomic(p) => {
                let ini = s.pos;
                self.run(p, c, s);
                if s.has_error() {
                    s.pos = ini;
                }
            }
            PView::Recover(p, h) => {
                self.run(p, c, s);
                if let Some(msg) = s.err.take() {
                    let (pos, stack, lhs) = (s.pos, s.stack.clone(), s.lhs_prec);
                    self.run(h, c, s);
                    s.lhs_prec = lhs;
                    if s.has_error() {
                        s.pos = pos;
                        s.stack = stack;
                        s.err = Some(msg);
                    } else {
                        let trailing = s.last_trailing();
                        s.recovered.push((s.pos, trailing, msg));
                    }
                }
            }
            PView::OptionalNoAntiquot(p) => {
                let (ini, pos) = (s.size(), s.pos);
                self.run(p, c, s);
                if s.has_error() && s.pos == pos {
                    s.restore(ini, pos);
                }
                s.mk_node(self.k.null, ini);
            }
            PView::Lookahead(p) => {
                let (ini, pos) = (s.size(), s.pos);
                self.run(p, c, s);
                if !s.has_error() {
                    s.restore(ini, pos);
                }
            }
            PView::NotFollowedBy(p, m) => {
                let (ini, pos) = (s.size(), s.pos);
                self.run(p, c, s);
                let failed = s.has_error();
                s.restore(ini, pos);
                if !failed {
                    s.mk_unexpected(&format!("unexpected {m}"), true);
                }
            }
            PView::ManyNoAntiquot(p) => {
                let ini = s.size();
                self.many_aux(p, c, s);
                s.mk_node(self.k.null, ini);
            }
            PView::Many1NoAntiquot(p) => self.many1(p, c, s),
            PView::Many1Unbox(p) => {
                self.many1(p, c, s);
                if !s.has_error() {
                    let stx = s.back();
                    if stx.args().len() == 1 {
                        s.pop();
                        s.stack.push(stx.args()[0].clone());
                    }
                }
            }
            PView::SepByNoAntiquot { p, sep, trailing, one } => {
                let ini = s.size();
                self.sep_by(p, sep, trailing, ini, !one, c, s);
            }
            PView::SymbolNoAntiquot(sym) => {
                self.satisfy_symbol(|v| &**v == sym, || vec![format!("'{sym}'").into()], c, s);
            }
            PView::UnicodeSymbolNoAntiquot(sym, ascii) => {
                self.satisfy_symbol(|v| &**v == sym || &**v == ascii, || vec![format!("'{sym}', '{ascii}'").into()], c, s);
            }
            PView::NonReservedSymbolNoAntiquot(sym, _) => {
                self.token_with(|| vec![format!("'{sym}'").into()], c, s);
                if s.has_error() {
                    return;
                }
                match s.back() {
                    Stx::Atom(_, v) if &*v == sym => {}
                    Stx::Ident(info, (a, b), _, _) if &self.src[a as usize..b as usize] == sym => {
                        s.pop();
                        s.stack.push(Stx::Atom(info, sym.into()));
                    }
                    _ => s.mk_unexpected_token(vec![format!("'{sym}'").into()], 0),
                }
            }
            PView::TokenWithAntiquot(p) => {
                self.run(p, c, s);
                if self.get(s.pos) == '%' {
                    self.token_antiquot(c, s);
                }
            }
            PView::Lit { kind, desc, .. } => self.expect_token(kind, desc, c, s),
            PView::HexnumNoAntiquot => {
                let start = s.pos;
                let lx = Lexer::new(self.src, &c.scope.tokens);
                match lx.hex_digits(start as usize) {
                    Ok(stop) => self.push_lit_token(self.k.hexnum, start, stop as u32, &lx, s),
                    Err(e) => self.lex_error(e, s),
                }
            }
            PView::IdentNoAntiquot => {
                let (ini, pos) = (s.size(), s.pos);
                self.expect_token(self.k.ident, "identifier", c, s);
                if !c.forbidden.is_empty()
                    && !s.has_error()
                    && let Stx::Ident(_, (a, b), _, _) = s.back()
                    && c.forbidden.iter().any(|f| **f == self.src[a as usize..b as usize])
                {
                    s.mk_error_at("forbidden token", pos, Some(ini));
                }
            }
            PView::RawIdentNoAntiquot => {
                let i = s.pos;
                if self.at_end(i) {
                    s.mk_unexpected("unexpected end of input", true);
                } else {
                    let empty = TokenTable::default();
                    let lx = Lexer::new(self.src, &empty);
                    let mut parts = Default::default();
                    match lx.ident_end(i as usize, &mut parts) {
                        Ok(stop) => {
                            let tok = Tok { kind: Kind::Ident, start: i as usize, stop, trail: 0 };
                            // `mkIdResult`: the identifier pushed, then the whitespace's error if any.
                            let (trail, failed) = match lx.whitespace(stop) {
                                Ok(trail) => (trail, None),
                                Err(e) => (e.pos, Some(e)),
                            };
                            let stx = self.ident_stx(Tok { trail, ..tok }, &parts);
                            s.pos = trail as u32;
                            s.stack.push(stx);
                            if let Some(e) = failed {
                                self.lex_error(e, s);
                            }
                        }
                        Err(e) => self.lex_error(e, s),
                    }
                }
            }
            PView::IdentEq(id) => {
                self.token_with(|| vec!["identifier".into()], c, s);
                if s.has_error() {
                    return;
                }
                match s.back() {
                    Stx::Ident(_, _, v, _) => {
                        if v != id {
                            let m = format!("identifier '{}'", self.rt.names().display(id));
                            s.mk_unexpected_token(vec![m.into()], 0);
                        }
                    }
                    _ => s.mk_unexpected_token(vec!["identifier".into()], 0),
                }
            }
            PView::HygieneInfoNoAntiquot(_) => {
                let (pos, trailing_stop) = if s.size() > 0
                    && let prev = s.back()
                    && let Some(Info::Orig { lead, pos, trail, end }) = prev.tail_info()
                {
                    s.pop();
                    s.stack.push(prev.set_tail_info(Info::Orig { lead, pos, trail: end, end }));
                    (end, trail)
                } else {
                    (s.pos, s.pos)
                };
                let id = Stx::Ident(Info::Orig { lead: pos, pos, trail: trailing_stop, end: pos }, (pos, pos), Name::ANON, Vec::new());
                s.stack.push(Stx::node(self.k.hygiene_info, vec![id]));
            }
            PView::FieldIdxFn => {
                let (ini, pos) = (s.size(), s.pos);
                let cur = self.get(pos);
                if cur.is_ascii_digit() && cur != '0' {
                    let lx = Lexer::new(self.src, &c.scope.tokens);
                    match lx.field_idx(pos as usize) {
                        Ok(t) => self.push_lit(self.k.field_idx, t, s),
                        Err(e) => self.lex_error(e, s),
                    }
                } else {
                    s.mk_error_at("field index", pos, Some(ini));
                }
            }
            PView::DocCommentOpen(sym) => {
                let start = s.pos as usize;
                self.satisfy_symbol(|v| &**v == sym, || vec![format!("'{sym}'").into()], c, s);
                if !s.has_error()
                    && let Some(Stx::Atom(Info::Orig { lead, pos, end, trail }, _)) = s.stack.last_mut()
                {
                    // Lean's `docCommentOpen`: only pure whitespace belongs to the opening delimiter's
                    // trailing trivia; a comment marker (`--`, `/-`) begins the docstring text.
                    if !self.src[*end as usize..*trail as usize].chars().all(super::chars::is_whitespace) {
                        let stop = start + sym.len();
                        let mut p = stop;
                        for ch in self.src[stop..].chars() {
                            if super::chars::is_whitespace(ch) {
                                p += ch.len_utf8();
                            } else {
                                break;
                            }
                        }
                        *lead = start as u32;
                        *pos = start as u32;
                        *end = stop as u32;
                        *trail = p as u32;
                        s.pos = p as u32;
                    }
                }
            }
            PView::CommentBody => {
                // Lean's `commentBodyFn` + `docCommentCloseFn`: text atom (with trailing space/newline
                // before `-/`) followed by the closing `"-/"` atom (with trailing whitespace).
                let start = s.pos as usize;
                let lx = Lexer::new(self.src, &c.scope.tokens);
                match lx.finish_comment_block(start, 1) {
                    Err(e) => {
                        s.pos = e.pos as u32;
                        s.mk_unexpected(e.msg, true);
                    }
                    Ok(stop) => {
                        let closer_pos = stop - 2;
                        let mut text_end = closer_pos;
                        let bytes = self.src.as_bytes();
                        while text_end > start && matches!(bytes[text_end - 1], b' ' | b'\n') {
                            text_end -= 1;
                        }
                        let text_info = Info::Orig {
                            lead: start as u32,
                            pos: start as u32,
                            end: text_end as u32,
                            trail: closer_pos as u32,
                        };
                        s.stack.push(Stx::Atom(text_info, self.src[start..text_end].into()));
                        let (after_ws, failed) = match lx.whitespace(stop) {
                            Ok(p) => (p, None),
                            Err(e) => (e.pos, Some(e.msg)),
                        };
                        let close_info = Info::Orig {
                            lead: closer_pos as u32,
                            pos: closer_pos as u32,
                            end: stop as u32,
                            trail: after_ws as u32,
                        };
                        s.pos = after_ws as u32;
                        s.stack.push(Stx::Atom(close_info, "-/".into()));
                        if let Some(msg) = failed {
                            s.mk_unexpected(msg, false);
                        }
                    }
                }
            }
            PView::CheckWsBefore(m) => {
                if !self.check_tail(&pick_non_none(s, self.k.null), |t, _| t.0 < t.1) {
                    s.mk_error(m);
                }
            }
            PView::CheckNoWsBefore(m) => {
                if !self.check_tail(&pick_non_none(s, self.k.null), |t, _| t.0 == t.1) {
                    s.mk_error(m);
                }
            }
            PView::CheckLinebreakBefore(m) => {
                if !self.check_tail(&s.back(), |t, src| src[t.0 as usize..t.1 as usize].contains('\n')) {
                    s.mk_error(m);
                }
            }
            PView::CheckColEq(m) | PView::CheckColGe(m) | PView::CheckColGt(m) | PView::CheckLineEq(m) => {
                if let Some(saved) = c.saved_pos {
                    let (sl, sc) = self.position(saved);
                    let (l, col) = self.position(s.pos);
                    let ok = match g.node_view(id) {
                        PView::CheckColEq(_) => col == sc,
                        PView::CheckColGe(_) => col >= sc,
                        PView::CheckColGt(_) => col > sc,
                        _ => l == sl,
                    };
                    if !ok {
                        s.mk_error(m);
                    }
                }
            }
            PView::CheckNoImmediateColon => {
                if self.check_tail(&s.back(), |t, _| t.0 == t.1) && !self.at_end(s.pos) && self.get(s.pos) == ':' {
                    s.mk_unexpected("unexpected ':'", true);
                }
            }
            PView::WithPosition(p) => {
                let c2 = Ctx { saved_pos: Some(s.pos), ..c.clone() };
                self.run(p, &c2, s);
            }
            PView::WithPositionAfterLinebreak(p) => {
                let prev = s.back();
                if self.check_tail(&prev, |t, src| src[t.0 as usize..t.1 as usize].contains('\n')) {
                    let c2 = Ctx { saved_pos: Some(s.pos), ..c.clone() };
                    self.run(p, &c2, s);
                } else {
                    self.run(p, c, s);
                }
            }
            PView::WithoutPosition(p) => {
                let c2 = Ctx { saved_pos: None, ..c.clone() };
                self.run(p, &c2, s);
            }
            PView::WithForbidden(tk, p) => {
                if c.forbidden.iter().any(|x| &**x == tk) {
                    self.run(p, c, s);
                } else {
                    let mut f = (*c.forbidden).clone();
                    f.push(tk.into());
                    let c2 = Ctx { forbidden: Arc::new(f), ..c.clone() };
                    self.run(p, &c2, s);
                }
            }
            PView::WithoutForbidden(p) => {
                let c2 = Ctx { forbidden: Arc::new(Vec::new()), ..c.clone() };
                self.run(p, &c2, s);
            }
            PView::Eoi => {
                if !self.at_end(s.pos) {
                    s.mk_error("expected end of file");
                }
            }
            PView::Category(cat, prec) => {
                let c2 = Ctx { prec, ..c.clone() };
                self.with_cache(cat, &c2, s, |e, c, s| e.category(cat, c, s));
            }
            PView::WithCache(n, p) => {
                self.with_cache(n, c, s, |e, c, s| e.run(p, c, s));
            }
            PView::WithResetCache(p) => {
                let drop = std::mem::replace(&mut s.drop, 0);
                let cache = std::mem::take(&mut s.cache);
                self.run(p, c, s);
                s.cache = cache;
                s.drop = drop;
            }
            PView::SetExpected(ex, p) => {
                self.run(p, c, s);
                if let Some(e) = &mut s.err {
                    e.expected = ex.to_rc_vec();
                }
            }
            PView::PushNone => s.stack.push(Stx::node(self.k.null, Vec::new())),
            PView::WithAntiquot(a, p, b) => self.with_antiquot(a, p, b, c, s),
            PView::WithoutInfo(p) => self.run(p, c, s),
            PView::WithAntiquotSuffixSplice(k, p, suffix) => {
                self.run(p, c, s);
                if !s.has_error() && self.is_antiquots(&s.back()) {
                    let (ini, pos) = (s.size(), s.pos);
                    self.run(suffix, c, s);
                    if s.has_error() {
                        s.restore(ini, pos);
                    } else {
                        let kind = self.rt.names_mut().append(k, self.k.antiquot_suffix_splice);
                        let n = s.size() - 2;
                        s.mk_node(kind, n);
                    }
                }
            }
            PView::Skip | PView::Pp(_) => {}
            PView::PpWrap(_, q) | PView::SepByIndent { inner: q, .. } | PView::LeadingNode { inner: q, .. } | PView::TrailingNode { inner: q, .. } => self.run(q, c, s),
            PView::Mk(f, _) => self.run(f, c, s),
            PView::WithForbiddens(tks, p) => {
                let f = if c.forbidden.is_empty() {
                    tks.to_rc_vec()
                } else {
                    let mut f = (*c.forbidden).clone();
                    let n = f.len();
                    tks.for_each(|t| {
                        if !f[..n].iter().any(|x| &**x == t) {
                            f.push(t.into());
                        }
                    });
                    f
                };
                let c2 = Ctx { forbidden: Arc::new(f), ..c.clone() };
                self.run(p, &c2, s);
            }
            PView::WithoutVerso(p) => {
                let c2 = Ctx { verso: false, ..c.clone() };
                let drop = std::mem::replace(&mut s.drop, 0);
                let cache = std::mem::take(&mut s.cache);
                self.run(p, &c2, s);
                s.cache = cache;
                s.drop = drop;
            }
            PView::WithSetOption(p, value) => {
                let (name, val) = if value {
                    let n = s.size();
                    if n < 3 { return self.run(p, c, s); }
                    (s.stack[s.stack.len() - 3].clone(), s.back())
                } else {
                    let top = s.back();
                    if top.node_kind().map(|k| self.rt.names().display(k).to_string()).as_deref() != Some("Lean.Parser.Command.set_option") {
                        return self.run(p, c, s);
                    }
                    (top.args().get(1).cloned().unwrap_or(Stx::Missing), top.args().get(3).cloned().unwrap_or(Stx::Missing))
                };
                // `optionValueToDataValue?`: only `true` and `false` matter to the options the parser reads.
                let v = match &val { Stx::Atom(_, a) if &**a == "true" => Some(true), Stx::Atom(_, a) if &**a == "false" => Some(false), _ => None };
                let option = match &name { Stx::Ident(_, _, n, _) => Some(self.rt.names().display(self.rt.names().erase_macro_scopes(*n)).to_string()), _ => None };
                let c2 = match (option.as_deref(), v) {
                    (Some("doc.verso"), Some(v)) => Ctx { verso: v, ..c.clone() },
                    (Some("doc.verso.module"), Some(v)) => Ctx { verso_module: Some(v), ..c.clone() },
                    _ => return self.run(p, c, s),
                };
                // `adaptUncacheableContextFn`: a cache of its own.
                let drop = std::mem::replace(&mut s.drop, 0);
                let cache = std::mem::take(&mut s.cache);
                self.run(p, &c2, s);
                s.cache = cache;
                s.drop = drop;
            }
            PView::IfVerso(a, b, module) => {
                let v = if module { c.verso_module.unwrap_or(c.verso) } else { c.verso };
                self.run(if v { a } else { b }, c, s);
            }
            PView::Script(flags, inner) => self.script(flags & 1 != 0, flags & 2 != 0, inner, c, s),
            PView::IdToken(dots, kind) => {
                // The identifiers are those of databases outside Lean, for documentation: which of them a
                // database takes for well formed is not checked here.
                let start = s.pos;
                while !self.at_end(s.pos) {
                    let ch = self.get(s.pos);
                    if !(ch.is_ascii_alphanumeric() || dots && (ch == '.' || ch == '_')) {
                        break;
                    }
                    s.pos = self.next(s.pos);
                }
                if s.pos == start {
                    let what = self.rt.names().display(kind);
                    return s.mk_error(&what);
                }
                // `mkNodeToken`.
                self.raw_aux(start, true, c, s);
                let n = s.size() - 1;
                s.mk_node(kind, n);
            }
            PView::TakeUntil(f) | PView::TakeWhile(f) => {
                let until = matches!(g.node_view(id), PView::TakeUntil(_));
                while !self.at_end(s.pos) {
                    let ch = self.get(s.pos);
                    if self.pred(f, Arg::Char(ch)) == until {
                        break;
                    }
                    s.pos = self.next(s.pos);
                }
            }
            PView::Ch(ch, trailing) => {
                let start = s.pos;
                if self.at_end(start) {
                    s.mk_unexpected("unexpected end of input", true);
                } else if self.get(start) == ch {
                    s.pos = self.next(start);
                    self.raw_aux(start, trailing, c, s);
                } else {
                    s.mk_unexpected(&format!("'{ch}'"), true);
                }
            }
            PView::Raw(p, trailing) => {
                let start = s.pos;
                self.run(p, c, s);
                if !s.has_error() {
                    self.raw_aux(start, trailing, c, s);
                }
            }
            PView::FinishCommentBlock(push_missing, nesting) => match Lexer::new(self.src, &c.scope.tokens).finish_comment_block(s.pos as usize, nesting) {
                Ok(p) => s.pos = p as u32,
                Err(e) => {
                    s.pos = e.pos as u32;
                    s.mk_unexpected(e.msg, push_missing);
                }
            },
            PView::CheckStackTop(f, m) => {
                let top = s.back();
                if !self.pred(f, Arg::Stx(&top)) {
                    s.mk_unexpected(m, true);
                }
            }
            PView::InterpolatedStr(p) => self.interpolated_str(p, c, s),
            PView::ParserOfStack(offset, prec) => {
                let c = &Ctx { prec, ..c.clone() };
                let n = s.size();
                if n < offset as usize + 1 {
                    return s.mk_unexpected("failed to determine parser using syntax stack, stack is too small", true);
                }
                let Stx::Ident(_, _, id, pre) = s.stack[s.drop + n - offset as usize - 1].clone() else {
                    return s.mk_unexpected("failed to determine parser using syntax stack, the specified element on the stack is not an identifier", true);
                };
                // `resolveParserNameCore`: a preresolved parser declaration, a category, the parser declarations the
                // name resolves to, and last an alias.
                let preresolved = pre.iter().find_map(|p| match p {
                    crate::syntax::Pre::Decl(d, fields) if fields.is_empty() && self.rt.is_parser_decl(*d) => Some(*d),
                    _ => None,
                });
                let cat = self.rt.names().erase_macro_scopes(id);
                if preresolved.is_none() && c.scope.cats.contains_key(&cat) {
                    self.category(cat, c, s);
                } else {
                    let resolved = match preresolved {
                        Some(d) => vec![d],
                        None => self.rt.resolve_parser(id, &c.opened),
                    };
                    match resolved.as_slice() {
                        [] => match self.g.alias_get(&cat) {
                            Some(Some(p)) => self.run(p, c, s),
                            Some(None) => {
                                let msg = format!("parser alias {}, must not take parameters", self.rt.names().display(id));
                                return s.mk_unexpected(&msg, true);
                            }
                            None => {
                                let k = self.g_name_parser_of_stack();
                                *self.unsupported.entry(k).or_default() += 1;
                                let msg = format!("unknown parser {}", self.rt.names().display(id));
                                return s.mk_unexpected(&msg, true);
                            }
                        },
                        [d] => {
                            let Some(p) = self.g.decl_get(d) else {
                                // Read between parses: the driver reads it and parses the command again.
                                self.needed.push(*d);
                                return s.mk_unexpected("parser not read yet", true);
                            };
                            // `evalParserConst`: the parser's tokens added, in a context that does not share
                            // the parser cache.
                            let mut scope = (*c.scope).clone();
                            self.g.for_each_info_cached_token(p, |tk| scope.tokens.insert(tk));
                            let c2 = Ctx { scope: Arc::new(scope), ..c.clone() };
                            let drop = std::mem::replace(&mut s.drop, 0);
                            let cache = std::mem::take(&mut s.cache);
                            self.run(p, &c2, s);
                            s.cache = cache;
                            s.drop = drop;
                        }
                        _ => {
                            let m = format!("ambiguous parser name {}", self.rt.names().display(id));
                            return s.mk_unexpected(&m, true);
                        }
                    }
                }
                if !s.has_error() && s.size() != n + 1 {
                    s.mk_unexpected("expected parser to return exactly one syntax object", true);
                }
            }
            PView::WithOpen(p, whole) => {
                let top = s.back();
                let decl = if !whole {
                    top
                } else if top.node_kind() == Some(self.k.open) {
                    top.args().get(1).cloned().unwrap_or(Stx::Missing)
                } else {
                    return self.run(p, c, s);
                };
                let (ids, add_simple) = match decl.node_kind() {
                    Some(k) if k == self.k.open_simple => (decl.args().first().map(|a| a.args().to_vec()).unwrap_or_default(), true),
                    Some(k) if k == self.k.open_scoped => (decl.args().get(1).map(|a| a.args().to_vec()).unwrap_or_default(), false),
                    _ => return self.run(p, c, s),
                };
                // `withNamespaces`, in a context that does not share the parser cache.
                let mut scope = (*c.scope).clone();
                let mut opened = (*c.opened).clone();
                for id in ids {
                    let Stx::Ident(_, _, n, _) = id else { continue };
                    for ns in self.rt.resolve_namespace(n, &opened) {
                        if add_simple {
                            opened.insert(0, ns);
                        }
                        if scope.deferred_scoped.contains_key(&ns) {
                            self.needed_scoped.push(ns);
                        } else {
                            scope.activate(ns);
                        }
                    }
                }
                let c2 = Ctx { scope: Arc::new(scope), opened: Arc::new(opened), ..c.clone() };
                let drop = std::mem::replace(&mut s.drop, 0);
                let cache = std::mem::take(&mut s.cache);
                self.run(p, &c2, s);
                s.cache = cache;
                s.drop = drop;
            }
            PView::Lean(h, decl, _) => {
                let (g, k, src, lines, ae) = (self.g, self.k, self.src, self.lines, self.antiquot_expr);
                let (mut unsupported, mut needed, mut needed_scoped): (FxHashMap<Name, u32>, Vec<Name>, Vec<Name>) = (FxHashMap::default(), Vec::new(), Vec::new());
                let mut lean_error = None;
                let mut native = |rt: &mut dyn Interp, id: Pid, input: &str, c: &Ctx, s: &mut St| {
                    let own;
                    let lines: &[u32] = if input == src {
                        lines
                    } else {
                        own = line_starts(input);
                        &own
                    };
                    let mut e = Engine::new(g, rt, k, input, lines, ae);
                    e.run(id, c, s);
                    for (n, k) in e.unsupported {
                        *unsupported.entry(n).or_default() += k;
                    }
                    needed.extend(e.needed);
                    needed_scoped.extend(e.needed_scoped);
                    if lean_error.is_none() { lean_error = e.lean_error; }
                };
                let r = self.rt.lean_run(h, src, c, s, &mut native);
                for (n, k) in unsupported {
                    *self.unsupported.entry(n).or_default() += k;
                }
                self.needed.extend(needed);
                self.needed_scoped.extend(needed_scoped);
                if self.lean_error.is_none() { self.lean_error = lean_error; }
                if let Err(m) = r {
                    *self.unsupported.entry(decl).or_default() += 1;
                    s.mk_unexpected(&format!("Lean parser {}: {m}", self.rt.names().display(decl)), true);
                    self.lean_error.get_or_insert((decl, m));
                }
            }
            PView::Unsupported(n) => {
                // Read where Lean did not run (a builtin table): the driver reads it in Lean, then parses again.
                if self.rt.runs_lean() && !self.g.is_lean_unreadable(&n) {
                    self.needed.push(n);
                    return s.mk_unexpected("parser not read yet", true);
                }
                *self.unsupported.entry(n).or_default() += 1;
                let m = format!("unsupported parser {}", self.rt.names().display(n));
                s.mk_unexpected(&m, true);
            }
        }
    }

    /// `rawAux`: the text from `start` as an atom, with the whitespace after it if `trailing`.
    fn raw_aux(&mut self, start: u32, trailing: bool, c: &Ctx, s: &mut St) {
        let stop = s.pos;
        let val: Arc<str> = self.src[start as usize..stop as usize].into();
        let trail = if trailing {
            self.whitespace(c, s);
            s.pos
        } else {
            stop
        };
        s.stack.push(Stx::Atom(Info::Orig { lead: start, pos: start, trail, end: stop }, val));
    }

    /// `interpolatedStrFn`.
    fn interpolated_str(&mut self, p: Pid, c: &Ctx, s: &mut St) {
        let size = s.size();
        let (kind, lit) = (self.k.interpolated_str, self.k.interpolated_str_lit);
        let mut start = s.pos;
        if self.at_end(start) {
            s.mk_unexpected("unexpected end of input", true);
            return;
        }
        if self.get(start) != '"' {
            s.mk_error("interpolated string");
            return;
        }
        s.pos = self.next(start);
        loop {
            let i = s.pos;
            if self.at_end(i) {
                s.mk_error("unterminated string literal");
                s.mk_node(kind, size);
                return;
            }
            let cur = self.get(i);
            s.pos = self.next(i);
            if cur == '"' {
                self.node_token(lit, start, c, s);
                s.mk_node(kind, size);
                return;
            } else if cur == '\\' {
                match Lexer::new(self.src, &c.scope.tokens).quoted_char_core(s.pos as usize, true, true) {
                    Ok(j) => s.pos = j as u32,
                    Err(e) => return self.lex_error(e, s),
                }
            } else if cur == '{' {
                self.node_token(lit, start, c, s);
                self.run(p, c, s);
                if s.has_error() {
                    return;
                }
                let i = s.pos;
                if self.get(i) == '}' {
                    s.pos = self.next(i);
                    start = i;
                } else {
                    s.mk_error("'}'");
                    s.mk_node(kind, size);
                    return;
                }
            }
        }
    }

    /// `mkNodeToken k start` with the whitespace after it.
    fn node_token(&mut self, k: Name, start: u32, c: &Ctx, s: &mut St) {
        if s.has_error() {
            return;
        }
        let stop = s.pos;
        self.whitespace(c, s);
        let info = Info::Orig { lead: start, pos: start, trail: s.pos, end: stop };
        s.stack.push(Stx::node(k, vec![Stx::Atom(info, self.src[start as usize..stop as usize].into())]));
    }

    fn g_name_parser_of_stack(&mut self) -> Name {
        self.rt.names_mut().of("Lean.Parser.parserOfStack")
    }

    fn next(&self, i: u32) -> u32 {
        i + self.src.get(i as usize..).and_then(|s| s.chars().next()).map_or(1, |c| c.len_utf8() as u32)
    }

    fn is_antiquot(&self, stx: &Stx) -> bool {
        matches!(stx, Stx::Node(_, k, _) if matches!(self.rt.names().part(*k), Part::Str(s) if s == self.k.antiquot))
    }
    /// Lean's `isAntiquots`.
    fn is_antiquots(&self, stx: &Stx) -> bool {
        self.is_antiquot(stx) || (stx.node_kind() == Some(self.k.choice) && !stx.args().is_empty() && stx.args().iter().all(|a| self.is_antiquot(a)))
    }

    /// Whether the trailing whitespace of `prev` (its range and the source) satisfies `f`.
    fn check_tail(&self, prev: &Stx, f: impl Fn((u32, u32), &str) -> bool) -> bool {
        match prev.tail_info() {
            Some(Info::Orig { trail, end, .. }) => f((end, trail.max(end)), self.src),
            _ => false,
        }
    }

    fn orelse(&mut self, p: Pid, q: Pid, b: Antiquot, c: &Ctx, s: &mut St) {
        let (ini, pos) = (s.size(), s.pos);
        self.run(p, c, s);
        if s.has_error() {
            if s.pos == pos {
                let e1 = s.err.take().unwrap();
                s.restore(ini, pos);
                self.run(q, c, s);
                if s.pos == pos && let Some(e2) = s.err.take() {
                    s.err = Some(e1.merge(e2));
                }
            }
            return;
        }
        if b == Antiquot::AcceptLhs || s.size() != ini + 1 || !self.is_antiquots(s.back_ref()) {
            return;
        }
        let p_back = s.back();
        let p_pos = s.pos;
        s.restore(ini, pos);
        self.run(q, c, s);
        if s.has_error() {
            s.restore(ini, p_pos);
            s.stack.push(p_back);
            return;
        }
        if s.pos > p_pos {
            return;
        }
        if s.pos < p_pos || b != Antiquot::Merge || s.size() != ini + 1 || !self.is_antiquots(&s.back()) {
            s.restore(ini, p_pos);
            s.stack.push(p_back);
            return;
        }
        let q_back = s.back();
        s.pop();
        for x in [p_back, q_back] {
            if x.node_kind() == Some(self.k.choice) {
                s.stack.extend(x.args().iter().cloned());
            } else {
                s.stack.push(x);
            }
        }
        s.mk_node(self.k.choice, ini);
    }

    fn with_antiquot(&mut self, a: Pid, p: Pid, b: Antiquot, c: &Ctx, s: &mut St) {
        if self.get(s.pos) == '$' {
            self.orelse(a, p, b, c, s);
        } else {
            self.run(p, c, s);
        }
    }

    fn many_aux(&mut self, p: Pid, c: &Ctx, s: &mut St) {
        loop {
            let (ini, pos) = (s.size(), s.pos);
            self.run(p, c, s);
            if s.has_error() {
                if pos == s.pos {
                    s.restore(ini, pos);
                }
                return;
            }
            if pos == s.pos {
                s.mk_unexpected("invalid 'many' parser combinator application, parser did not consume anything", true);
                return;
            }
            if s.size() > ini + 1 {
                s.mk_node(self.k.null, ini);
            }
        }
    }

    fn many1(&mut self, p: Pid, c: &Ctx, s: &mut St) {
        let ini = s.size();
        self.run(p, c, s);
        if !s.has_error() {
            self.many_aux(p, c, s);
        }
        s.mk_node(self.k.null, ini);
    }

    #[allow(clippy::too_many_arguments)]
    fn sep_by(&mut self, p: Pid, sep: Pid, trailing: bool, ini: usize, mut p_opt: bool, c: &Ctx, s: &mut St) {
        let null = self.k.null;
        loop {
            let (sz, pos) = (s.size(), s.pos);
            self.run(p, c, s);
            if s.has_error() {
                if s.pos > pos {
                } else if p_opt {
                    s.restore(sz, pos);
                } else {
                    s.stack.push(Stx::Missing);
                }
                s.mk_node(null, ini);
                return;
            }
            if s.size() > sz + 1 {
                s.mk_node(null, sz);
            }
            let (sz, pos) = (s.size(), s.pos);
            self.run(sep, c, s);
            if s.has_error() {
                s.restore(sz, pos);
                s.mk_node(null, ini);
                return;
            }
            if s.size() > sz + 1 {
                s.mk_node(null, sz);
            }
            p_opt = trailing;
        }
    }

    fn satisfy_symbol(&mut self, ok: impl Fn(&Arc<str>) -> bool, ex: impl Fn() -> Vec<Arc<str>>, c: &Ctx, s: &mut St) {
        let ini = s.pos;
        self.token_with(&ex, c, s);
        if s.has_error() {
            return;
        }
        if let Stx::Atom(_, v) = s.back_ref()
            && ok(v)
        {
            return;
        }
        s.mk_unexpected_token(ex(), ini);
    }

    fn expect_token(&mut self, k: Name, desc: &str, c: &Ctx, s: &mut St) {
        self.token_with(|| vec![desc.into()], c, s);
        if !s.has_error() && !self.is_of_kind(s.back_ref(), k) {
            s.mk_unexpected_token(vec![desc.into()], 0);
        }
    }

    /// Lean's `isOfKind`: an atom's kind is its value as a simple name.
    fn is_of_kind(&self, stx: &Stx, k: Name) -> bool {
        match stx {
            Stx::Node(_, kk, _) => *kk == k,
            Stx::Ident(..) => k == self.k.ident,
            Stx::Atom(_, v) => self.rt.names().prefix(k) == Name::ANON && self.rt.names().last_str(k) == Some(&**v),
            Stx::Missing => false,
        }
    }

    /// `tokenAntiquotFn` after a token: `%$x`.
    fn token_antiquot(&mut self, c: &Ctx, s: &mut St) {
        if s.has_error() {
            return;
        }
        let (ini, pos) = (s.size(), s.pos);
        let steps: [&dyn Fn(&mut Self, &Ctx, &mut St); 5] = [
            &|e, _, s| {
                if !e.check_tail(&pick_non_none(s, e.k.null), |t, _| t.0 == t.1) {
                    s.mk_error("");
                }
            },
            &|e, c, s| e.satisfy_symbol(|v| &**v == "%", || vec!["'%'".into()], c, s),
            &|e, c, s| e.satisfy_symbol(|v| &**v == "$", || vec!["'$'".into()], c, s),
            &|e, _, s| {
                if !e.check_tail(&pick_non_none(s, e.k.null), |t, _| t.0 == t.1) {
                    s.mk_error("");
                }
            },
            &|e, c, s| e.run(e.antiquot_expr, c, s),
        ];
        for f in steps {
            f(self, c, s);
            if s.has_error() {
                s.restore(ini, pos);
                return;
            }
        }
        s.mk_node(self.k.token_antiquot, ini - 1);
    }

    fn with_cache(&mut self, name: Name, c: &Ctx, s: &mut St, p: impl FnOnce(&mut Self, &Ctx, &mut St)) {
        let key = (s.pos, name);
        if let Some(es) = s.cache.get(&key)
            && let Some(r) = es.iter().find(|r| r.ctx.same_cacheable(c))
        {
            let (stx, lhs, pos, err) = (r.stx.clone(), r.lhs_prec, r.pos, r.err.clone());
            s.stack.push(stx);
            s.lhs_prec = lhs;
            s.pos = pos;
            s.err = err;
            return;
        }
        let ini = s.stack.len();
        let drop = std::mem::replace(&mut s.drop, ini);
        s.lhs_prec = 0;
        s.err = None;
        p(self, c, s);
        s.drop = drop;
        assert_eq!(s.stack.len(), ini + 1, "withCacheFn: unexpected stack growth");
        let e = CacheEntry { ctx: c.clone(), stx: s.stack.last().unwrap().clone(), lhs_prec: s.lhs_prec, pos: s.pos, err: s.err.clone() };
        s.cache.entry(key).or_default().push(e);
    }

    /// `categoryParserFnImpl`.
    fn category(&mut self, cat: Name, c: &Ctx, s: &mut St) {
        let cat = if cat == self.k.syntax { self.k.stx } else { cat };
        let scope = c.scope.clone();
        let Some(ct) = scope.cats.get(&cat) else {
            let m = format!("unknown parser category '{}'", self.rt.names().display(cat));
            s.mk_unexpected(&m, true);
            return;
        };
        // `prattParser`: the leading parser, with antiquotations accepted as they are, then the trailing loop.
        if self.get(s.pos) == '$' {
            let (ini, pos) = (s.size(), s.pos);
            self.run(ct.antiquot, c, s);
            if s.has_error() && s.pos == pos {
                let e1 = s.err.take().unwrap();
                s.restore(ini, pos);
                self.leading(cat, ct, c, s);
                if s.pos == pos && let Some(e2) = s.err.take() {
                    s.err = Some(e1.merge(e2));
                }
            }
        } else {
            self.leading(cat, ct, c, s);
        }
        if !s.has_error() {
            self.trailing_loop(ct, c, s);
        }
    }

    /// `leadingParserAux`.
    fn leading(&mut self, cat: Name, ct: &Category, c: &Ctx, s: &mut St) {
        let ini = s.size();
        let Some([found, extra]) = self.indexed(&ct.tables.leading_table, ct.behavior, c, s) else { return };
        let ps = [&ct.tables.leading_parsers[..], found, extra];
        if ps.iter().all(|p| p.is_empty()) {
            let desc: Arc<str> = self.rt.names().display(cat).into();
            self.token(vec![desc.clone()], c, s);
            if s.has_error() {
                return;
            }
            s.mk_unexpected_token(vec![desc], 0);
            return;
        }
        self.longest_match(None, ps, c, s);
        if s.size() != ini + 1 {
            s.mk_node(self.k.null, ini);
        }
    }

    /// `trailingLoop`.
    fn trailing_loop(&mut self, ct: &Category, c: &Ctx, s: &mut St) {
        loop {
            let (ini, pos) = (s.size(), s.pos);
            let Some([found, extra]) = self.indexed(&ct.tables.trailing_table, Behavior::Default, c, s) else {
                s.restore(ini, pos);
                return;
            };
            let ps = [found, extra, &ct.tables.trailing_parsers[..]];
            if ps.iter().all(|p| p.is_empty()) {
                return;
            }
            let left = s.back();
            s.pop();
            self.longest_match(Some(&left), ps, c, s);
            if s.has_error() {
                if s.pos == pos {
                    s.restore(ini - 1, pos);
                    s.stack.push(left);
                }
                return;
            }
        }
    }

    /// `indexed`: the parsers for the next token, or `None` with the error state when there is no token.
    /// Borrow the table's runs in parser order. Only `Both` can add a second run.
    fn indexed<'t>(&mut self, map: &'t im::HashMap<TokenStr, Arc<[(Pid, u32)]>>, b: Behavior, c: &Ctx, s: &mut St) -> Option<[&'t [(Pid, u32)]; 2]> {
        if s.tk_cache.start != s.pos {
            let (ini, pos) = (s.size(), s.pos);
            self.token(Vec::new(), c, s);
            if s.has_error() {
                return None;
            }
            s.restore(ini, pos);
        }
        let find = |k: &str| map.get(k).map_or(&[][..], |ps| ps.as_ref());
        let first = match &s.tk_cache.token {
            Stx::Atom(_, v) => find(v),
            Stx::Ident(..) if matches!(b, Behavior::Default) => find("ident"),
            Stx::Ident(_, _, val, _) => {
                let simple = (self.rt.names().prefix(*val) == Name::ANON).then(|| self.rt.names().last_str(*val)).flatten();
                let by_val = simple.and_then(|v| map.get(v));
                match by_val {
                    None => find("ident"),
                    Some(ps) if matches!(b, Behavior::Both) && simple != Some("ident") => return Some([ps, find("ident")]),
                    Some(ps) => ps,
                }
            }
            Stx::Node(_, k, _) => match self.rt.names().last_str(*k) {
                Some(v) if self.rt.names().prefix(*k) == Name::ANON => find(v),
                _ => &[],
            },
            Stx::Missing => &[],
        };
        Some([first, &[]])
    }

    /// `runLongestMatchParser`.
    fn run_longest(&mut self, left: Option<&Stx>, start_lhs: u32, p: Pid, c: &Ctx, s: &mut St) {
        s.lhs_prec = if left.is_some() { start_lhs } else { MAX_PREC };
        let start = s.size();
        if let Some(l) = left {
            s.stack.push(l.clone());
        }
        self.run(p, c, s);
        if s.size() == start + 1 {
        } else if s.has_error() {
            s.shrink(start);
            s.stack.push(Stx::Missing);
        } else {
            s.mk_error("longestMatch parsers must generate exactly one Syntax node");
        }
    }

    /// `longestMatchFn`.
    fn longest_match(&mut self, left: Option<&Stx>, ps: [&[(Pid, u32)]; 3], c: &Ctx, s: &mut St) {
        let mut rest = ps.into_iter().flatten();
        match rest.next() {
            None => s.mk_error("longestMatch: empty list"),
            Some(&(p, prio)) => {
                let (start, start_lhs, start_pos) = (s.size(), s.lhs_prec, s.pos);
                self.run_longest(left, start_lhs, p, c, s);
                let Some(next) = rest.next() else { return };
                let mut prev_prio = prio;
                for &(p, prio) in std::iter::once(next).chain(rest) {
                    let score = |s: &St, prio: u32| (s.pos, if s.err.is_some() { 0 } else { 1 }, prio);
                    let prev = score(s, prev_prio);
                    let (prev_err, prev_stop, prev_size, prev_lhs) = (s.err.take(), s.pos, s.size(), s.lhs_prec);
                    s.restore(prev_size, start_pos);
                    self.run_longest(left, start_lhs, p, c, s);
                    match prev.cmp(&score(s, prio)) {
                        std::cmp::Ordering::Less => {
                            let top = s.back();
                            s.shrink(start);
                            s.stack.push(top);
                            prev_prio = prio;
                        }
                        std::cmp::Ordering::Greater => {
                            s.shrink(prev_size);
                            s.lhs_prec = prev_lhs;
                            s.pos = prev_stop;
                            s.err = prev_err;
                        }
                        std::cmp::Ordering::Equal => {
                            match prev_err {
                                None => s.lhs_prec = s.lhs_prec.min(prev_lhs),
                                Some(old) => {
                                    if let Some(e) = s.err.take() {
                                        let ne = if old == e { e } else { old.merge(e) };
                                        s.shrink(prev_size);
                                        s.err = Some(ne);
                                    }
                                }
                            }
                            prev_prio = prio;
                        }
                    }
                }
                if s.size() > start + 1 {
                    s.mk_node(self.k.choice, start);
                }
            }
        }
    }

    /// `tokenFn`.
    pub fn token(&mut self, expected: Vec<Arc<str>>, c: &Ctx, s: &mut St) {
        self.token_with(|| expected, c, s);
    }

    fn token_with(&mut self, expected: impl FnOnce() -> Vec<Arc<str>>, c: &Ctx, s: &mut St) {
        let i = s.pos;
        if self.at_end(i) {
            s.set_error(Error::new("unexpected end of input".into(), expected()));
            s.stack.push(Stx::Missing);
            return;
        }
        if s.tk_cache.start == i {
            s.stack.push(s.tk_cache.token.clone());
            s.pos = s.tk_cache.stop;
            return;
        }
        let lx = Lexer::new(self.src, &c.scope.tokens);
        let mut parts = Default::default();
        let (t, failed) = match lx.token_with_parts(i as usize, &mut parts) {
            Ok(t) => (t, None),
            Err(LexError { token: Some(t), msg, .. }) => (t, Some(msg)),
            Err(e) => return self.lex_error(e, s),
        };
        {
            {
                let stx = match t.kind {
                    Kind::Atom => {
                        let v = &self.src[t.start..t.stop];
                        if c.forbidden.iter().any(|f| **f == *v) {
                            s.mk_error_at("forbidden token", i, None);
                            return;
                        }
                        Stx::Atom(orig(t), v.into())
                    }
                    Kind::Ident => self.ident_stx(t, &parts),
                    Kind::Num => self.lit(self.k.num, t),
                    Kind::Scientific => self.lit(self.k.scientific, t),
                    Kind::Str => self.lit(self.k.str, t),
                    Kind::Char => self.lit(self.k.char, t),
                    Kind::Name => self.lit(self.k.name, t),
                };
                s.pos = t.trail as u32;
                s.stack.push(stx.clone());
                // `mkNodeToken`: the token pushed, then its whitespace's error (`updateTokenCache` caches no error).
                if let Some(msg) = failed {
                    s.mk_unexpected(msg, false);
                    return;
                }
                if s.size() > 0 {
                    s.tk_cache = TokenCache { start: i, stop: s.pos, token: stx };
                }
            }
        }
    }

    fn lex_error(&self, e: LexError, s: &mut St) {
        if e.expected {
            s.mk_error_at(e.msg, e.pos as u32, None);
        } else {
            s.pos = e.pos as u32;
            s.mk_unexpected(e.msg, e.push_missing);
        }
    }

    fn lit(&self, k: Name, t: Tok) -> Stx {
        Stx::node(k, vec![Stx::Atom(orig(t), self.src[t.start..t.stop].into())])
    }
    fn push_lit(&self, k: Name, t: Tok, s: &mut St) {
        s.pos = t.trail as u32;
        s.stack.push(self.lit(k, t));
    }
    fn push_lit_token(&self, k: Name, start: u32, stop: u32, lx: &Lexer, s: &mut St) {
        match lx.whitespace(stop as usize) {
            Ok(trail) => self.push_lit(k, Tok { kind: Kind::Num, start: start as usize, stop: stop as usize, trail }, s),
            // `mkNodeToken`: the literal pushed, then the whitespace's error.
            Err(e) => {
                self.push_lit(k, Tok { kind: Kind::Num, start: start as usize, stop: stop as usize, trail: e.pos }, s);
                self.lex_error(e, s);
            }
        }
    }

    fn ident_stx(&mut self, t: Tok, parts: &[(usize, usize)]) -> Stx {
        let mut n = Name::ANON;
        for &(a, b) in parts {
            n = self.rt.names_mut().str(n, &self.src[a..b]);
        }
        Stx::Ident(orig(t), (t.start as u32, t.stop as u32), n, Vec::new())
    }
}

/// The byte offsets of the line starts of `src`.
pub fn line_starts(src: &str) -> Vec<u32> {
    let mut lines = vec![0];
    lines.extend(src.bytes().enumerate().filter(|&(_, b)| b == b'\n').map(|(i, _)| i as u32 + 1));
    lines
}

fn orig(t: Tok) -> Info {
    Info::Orig { lead: t.start as u32, pos: t.start as u32, trail: t.trail as u32, end: t.stop as u32 }
}

/// `pickNonNone`: the last element of the stack that is not none.
fn pick_non_none(s: &St, null: Name) -> Stx {
    s.stack[s.drop..].iter().rev().find(|x| !x.is_none(null)).cloned().unwrap_or(Stx::Missing)
}
