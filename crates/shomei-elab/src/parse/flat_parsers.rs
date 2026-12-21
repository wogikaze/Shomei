//! Immutable memory-mapped backing for [`super::parsers::Parsers`] and [`super::engine::Graph`]
//! (`parsers-*.bin` and `parsers-base-*.bin`).
#![forbid(unsafe_code)]

use std::fs::File;
use std::path::Path;
use std::rc::Rc;
use std::sync::Arc;

use rustc_hash::{FxHashMap, FxHashSet};

use super::engine::{
    Antiquot, Behavior, Category, First, Graph, Kinds, LeanParser, LitInfo, P, PInfo, Pid, PpOp, Scope, Scoped, Tables,
    Written,
};
use super::parsers::{AliasInfo, Consts, Parsers};
use super::tokens::{FlatTrie, FlatTrieEdge, FlatTrieNode, TokenStr, TokenTable};
use crate::name::{Name, NameDelta, NameSet, Names};

const MAGIC: [u8; 8] = *b"LEAPPRS1";
const VERSION: u32 = 2;
const NUM_SECTIONS: usize = 28;

const SEC_NAMES: usize = 0;
const SEC_META: usize = 1;
const SEC_STRINGS: usize = 2;
const SEC_STR_RANGES: usize = 3;
const SEC_NAME_POOL: usize = 4;
const SEC_G_NODES: usize = 5;
const SEC_G_INFO_VALS: usize = 6;
const SEC_G_INFO_TABLE: usize = 7;
const SEC_G_DECLS_TABLE: usize = 8;
const SEC_G_ALIASES_TABLE: usize = 9;
const SEC_G_SYMBOLS_TABLE: usize = 10;
const SEC_G_DECL_NODES_TABLE: usize = 11;
const SEC_G_UNSUPPORTED_HOLES: usize = 12;
const SEC_PS_DECLS_TABLE: usize = 13;
const SEC_PS_MODULES_TABLE: usize = 14;
const SEC_PS_SCOPED: usize = 15;
const SEC_PS_DEPS_TABLE: usize = 16;
const SEC_HEADER_TRIE_NODES: usize = 17;
const SEC_HEADER_TRIE_EDGES: usize = 18;
const SEC_BUILTIN_TRIE_NODES: usize = 19;
const SEC_BUILTIN_TRIE_EDGES: usize = 20;
const SEC_BUILTIN_KINDS_BITS: usize = 21;
const SEC_BUILTIN_KINDS_EXTRA: usize = 22;
const SEC_BUILTIN_CATS: usize = 23;
const SEC_BUILTIN_TBL_ROWS: usize = 24;
const SEC_BUILTIN_CANDS: usize = 25;
const SEC_BUILTIN_DECLS: usize = 26;
const SEC_CLOSURES: usize = 27;

const MAX_BITSET_NAME: u32 = 64 * 1024 * 1024;

// FlatNode tags (0..=78).
const N_HOLE: u8 = 0;
const N_ALIAS: u8 = 1;
const N_AND_THEN: u8 = 2;
const N_OR_ELSE: u8 = 3;
const N_NODE: u8 = 4;
const N_TRAILING_NODE_AUX: u8 = 5;
const N_ERROR: u8 = 6;
const N_ERROR_AT_SAVED_POS: u8 = 7;
const N_CHECK_PREC: u8 = 8;
const N_CHECK_LHS_PREC: u8 = 9;
const N_SET_LHS_PREC: u8 = 10;
const N_ADD_QUOT_DEPTH: u8 = 11;
const N_SUPPRESS_INSIDE_QUOT: u8 = 12;
const N_ATOMIC: u8 = 13;
const N_RECOVER: u8 = 14;
const N_OPTIONAL_NO_ANTIQUOT: u8 = 15;
const N_LOOKAHEAD: u8 = 16;
const N_NOT_FOLLOWED_BY: u8 = 17;
const N_MANY_NO_ANTIQUOT: u8 = 18;
const N_MANY1_NO_ANTIQUOT: u8 = 19;
const N_MANY1_UNBOX: u8 = 20;
const N_SEP_BY_NO_ANTIQUOT: u8 = 21;
const N_SYMBOL_NO_ANTIQUOT: u8 = 22;
const N_NON_RESERVED_SYMBOL_NO_ANTIQUOT: u8 = 23;
const N_UNICODE_SYMBOL_NO_ANTIQUOT: u8 = 24;
const N_TOKEN_WITH_ANTIQUOT: u8 = 25;
const N_LIT: u8 = 26;
const N_HEXNUM_NO_ANTIQUOT: u8 = 27;
const N_IDENT_NO_ANTIQUOT: u8 = 28;
const N_RAW_IDENT_NO_ANTIQUOT: u8 = 29;
const N_IDENT_EQ: u8 = 30;
const N_HYGIENE_INFO_NO_ANTIQUOT: u8 = 31;
const N_FIELD_IDX_FN: u8 = 32;
const N_DOC_COMMENT_OPEN: u8 = 33;
const N_COMMENT_BODY: u8 = 34;
const N_CHECK_WS_BEFORE: u8 = 35;
const N_CHECK_NO_WS_BEFORE: u8 = 36;
const N_CHECK_LINEBREAK_BEFORE: u8 = 37;
const N_CHECK_COL_EQ: u8 = 38;
const N_CHECK_COL_GE: u8 = 39;
const N_CHECK_COL_GT: u8 = 40;
const N_CHECK_LINE_EQ: u8 = 41;
const N_CHECK_NO_IMMEDIATE_COLON: u8 = 42;
const N_WITH_POSITION: u8 = 43;
const N_WITH_POSITION_AFTER_LINEBREAK: u8 = 44;
const N_WITHOUT_POSITION: u8 = 45;
const N_WITH_FORBIDDEN: u8 = 46;
const N_WITHOUT_FORBIDDEN: u8 = 47;
const N_EOI: u8 = 48;
const N_CATEGORY: u8 = 49;
const N_WITH_CACHE: u8 = 50;
const N_WITH_RESET_CACHE: u8 = 51;
const N_SET_EXPECTED: u8 = 52;
const N_PUSH_NONE: u8 = 53;
const N_WITH_ANTIQUOT: u8 = 54;
const N_WITHOUT_INFO: u8 = 55;
const N_WITH_ANTIQUOT_SUFFIX_SPLICE: u8 = 56;
const N_SKIP: u8 = 57;
const N_UNSUPPORTED: u8 = 58;
const N_PP: u8 = 59;
const N_PP_WRAP: u8 = 60;
const N_SEP_BY_INDENT: u8 = 61;
const N_LEADING_NODE: u8 = 62;
const N_TRAILING_NODE: u8 = 63;
const N_LEAN: u8 = 64;
const N_MK: u8 = 65;
const N_WITH_FORBIDDENS: u8 = 66;
const N_WITHOUT_VERSO: u8 = 67;
const N_IF_VERSO: u8 = 68;
const N_WITH_SET_OPTION: u8 = 69;
const N_TAKE_UNTIL: u8 = 70;
const N_TAKE_WHILE: u8 = 71;
const N_CH: u8 = 72;
const N_RAW: u8 = 73;
const N_FINISH_COMMENT_BLOCK: u8 = 74;
const N_CHECK_STACK_TOP: u8 = 75;
const N_INTERPOLATED_STR: u8 = 76;
const N_WITH_OPEN: u8 = 77;
const N_PARSER_OF_STACK: u8 = 78;
const N_SCRIPT: u8 = 79;
const N_ID_TOKEN: u8 = 80;

const FIRST_EPSILON: u8 = 0;
const FIRST_UNKNOWN: u8 = 1;
const FIRST_TOKENS: u8 = 2;
const FIRST_OPT: u8 = 3;

const SCOPED_TOKEN: u8 = 0;
const SCOPED_KIND: u8 = 1;
const SCOPED_CATEGORY: u8 = 2;
const SCOPED_PARSER: u8 = 3;

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct Header {
    magic: [u8; 8],
    version: u32,
    antiquot_expr: u32,
    header: u32,
    command: u32,
    g_infos_mask: u32,
    g_decls_mask: u32,
    g_aliases_mask: u32,
    g_symbols_mask: u32,
    g_decl_nodes_mask: u32,
    ps_decls_mask: u32,
    ps_modules_mask: u32,
    ps_deps_mask: u32,
    sections: [[u64; 2]; NUM_SECTIONS],
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub struct FlatStr {
    pub(super) off: u32,
    pub(super) len: u32,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub(super) struct FlatU32Kv {
    pub(super) key: u32,
    pub(super) val: u32,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub(super) struct FlatNode {
    pub(super) tag: u8,
    pub(super) flags: u8,
    pub(super) _pad: u16,
    pub(super) a: u32,
    pub(super) b: u32,
    pub(super) c: u32,
    pub(super) d: u32,
    pub(super) e: u32,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub(super) struct FlatPInfo {
    pub(super) first_tag: u8,
    pub(super) _pad: [u8; 3],
    pub(super) first_start: u32,
    pub(super) first_len: u32,
    pub(super) tok_start: u32,
    pub(super) tok_len: u32,
    pub(super) kind_start: u32,
    pub(super) kind_len: u32,
    pub(super) _pad2: u32,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub(super) struct FlatSymbolSlot {
    pub(super) pid: u32,
    pub(super) flags: u32,
    pub(super) sym_off: u32,
    pub(super) sym_len: u32,
    pub(super) ascii_off: u32,
    pub(super) ascii_len: u32,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub(super) struct FlatPsDeclSlot {
    pub(super) name: u32,
    pub(super) pid: u32,
    pub(super) leading: u8,
    pub(super) _pad: [u8; 7],
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub(super) struct FlatModSlot {
    pub(super) name_off: u32,
    pub(super) name_len: u32,
    pub(super) ent_start: u32,
    pub(super) ent_len: u32,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub(super) struct FlatScoped {
    pub(super) scoped_ns: u32,
    pub(super) tag: u8,
    pub(super) flags: u8,
    pub(super) _pad: u16,
    pub(super) a: u32,
    pub(super) b: u32,
    pub(super) c: u32,
    pub(super) d: u32,
    pub(super) e: u32,
    pub(super) f: u32,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct FlatBuiltinCat {
    cat: u32,
    decl: u32,
    antiquot: u32,
    behavior: u8,
    _pad: [u8; 3],
    lead_tbl_start: u32,
    lead_tbl_len: u32,
    lead_prs_start: u32,
    lead_prs_len: u32,
    trail_tbl_start: u32,
    trail_tbl_len: u32,
    trail_prs_start: u32,
    trail_prs_len: u32,
    decls_start: u32,
    decls_len: u32,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct FlatBuiltinRow {
    tok_off: u32,
    tok_len: u32,
    cand_start: u32,
    cand_len: u32,
}

/// Small metadata bundled in `SEC_META`.
#[derive(serde::Serialize, serde::Deserialize)]
pub(super) struct FlatMeta {
    pub(super) k: Kinds,
    pub(super) c: Consts,
    pub(super) alias_info: FxHashMap<Name, AliasInfo>,
    pub(super) failures: Vec<(Name, String)>,
    pub(super) lean_apps: Vec<((LeanParser, Vec<Pid>), Pid)>,
    pub(super) builtin_scoped: Vec<(Name, Vec<Scoped>)>,
    pub(super) builtin_active: Vec<Name>,
}

/// Borrowed slice of strings from either a dynamic `P` node or a flat `FlatParsers` archive.
#[derive(Clone, Copy)]
pub enum StrSlice<'a> {
    Owned(&'a [Rc<str>]),
    Flat(&'a FlatParsers, &'a [FlatStr]),
}

impl<'a> StrSlice<'a> {
    #[inline]
    pub fn len(&self) -> usize {
        match self {
            Self::Owned(s) => s.len(),
            Self::Flat(_, s) => s.len(),
        }
    }

    pub fn to_rc_vec(&self) -> Vec<Rc<str>> {
        match self {
            Self::Owned(s) => s.to_vec(),
            Self::Flat(f, s) => s.iter().map(|r| Rc::from(f.str_at(r.off, r.len))).collect(),
        }
    }

    pub fn for_each(&self, mut cb: impl FnMut(&str)) {
        match self {
            Self::Owned(s) => {
                for item in *s {
                    cb(item);
                }
            }
            Self::Flat(f, s) => {
                for r in *s {
                    cb(f.str_at(r.off, r.len));
                }
            }
        }
    }
}

/// Borrowed reference to a `PInfo` attached to a `P::Lean` or `P::Mk` node.
#[derive(Clone, Copy)]
pub enum PInfoRef<'a> {
    Owned(&'a Rc<PInfo>),
    Flat(&'a FlatParsers, u32),
}

impl PInfoRef<'_> {
    pub fn to_rc(self) -> Rc<PInfo> {
        match self {
            Self::Owned(r) => r.clone(),
            Self::Flat(f, idx) => Rc::new(f.decode_pinfo(idx)),
        }
    }
}

/// Zero-copy borrowed view of a [`P`] node in [`Graph`].
#[derive(Clone, Copy)]
pub enum PView<'a> {
    Hole(Name),
    Alias(Pid),
    AndThen(Pid, Pid),
    OrElse(Pid, Pid),
    Node(Name, Pid),
    TrailingNodeAux(Name, Pid),
    Error(&'a str),
    ErrorAtSavedPos(&'a str, bool),
    CheckPrec(u32),
    CheckLhsPrec(u32),
    SetLhsPrec(u32),
    AddQuotDepth(i32, Pid),
    SuppressInsideQuot(Pid),
    Atomic(Pid),
    Recover(Pid, Pid),
    OptionalNoAntiquot(Pid),
    Lookahead(Pid),
    NotFollowedBy(Pid, &'a str),
    ManyNoAntiquot(Pid),
    Many1NoAntiquot(Pid),
    Many1Unbox(Pid),
    SepByNoAntiquot { p: Pid, sep: Pid, trailing: bool, one: bool },
    SymbolNoAntiquot(&'a str),
    NonReservedSymbolNoAntiquot(&'a str, bool),
    UnicodeSymbolNoAntiquot(&'a str, &'a str),
    TokenWithAntiquot(Pid),
    Lit { kind: Name, key: &'a str, desc: &'a str },
    HexnumNoAntiquot,
    IdentNoAntiquot,
    RawIdentNoAntiquot,
    IdentEq(Name),
    HygieneInfoNoAntiquot(Name),
    FieldIdxFn,
    DocCommentOpen(&'a str),
    CommentBody,
    CheckWsBefore(&'a str),
    CheckNoWsBefore(&'a str),
    CheckLinebreakBefore(&'a str),
    CheckColEq(&'a str),
    CheckColGe(&'a str),
    CheckColGt(&'a str),
    CheckLineEq(&'a str),
    CheckNoImmediateColon,
    WithPosition(Pid),
    WithPositionAfterLinebreak(Pid),
    WithoutPosition(Pid),
    WithForbidden(&'a str, Pid),
    WithoutForbidden(Pid),
    Eoi,
    Category(Name, u32),
    WithCache(Name, Pid),
    WithResetCache(Pid),
    SetExpected(StrSlice<'a>, Pid),
    PushNone,
    WithAntiquot(Pid, Pid, Antiquot),
    WithoutInfo(Pid),
    WithAntiquotSuffixSplice(Name, Pid, Pid),
    Skip,
    Unsupported(Name),
    Pp(PpOp),
    PpWrap(PpOp, Pid),
    SepByIndent { inner: Pid, p: Pid, psep: Pid },
    LeadingNode { kind: Name, prec: u32, p: Pid, inner: Pid },
    TrailingNode { kind: Name, prec: u32, lhs_prec: u32, p: Pid, inner: Pid },
    Lean(u32, Name, PInfoRef<'a>),
    Mk(Pid, PInfoRef<'a>),
    WithForbiddens(StrSlice<'a>, Pid),
    WithoutVerso(Pid),
    IfVerso(Pid, Pid, bool),
    WithSetOption(Pid, bool),
    Script(u8, Pid),
    IdToken(bool, Name),
    TakeUntil(u32),
    TakeWhile(u32),
    Ch(char, bool),
    Raw(Pid, bool),
    FinishCommentBlock(bool, u32),
    CheckStackTop(u32, &'a str),
    InterpolatedStr(Pid),
    WithOpen(Pid, bool),
    ParserOfStack(u32, u32),
}

impl<'a> PView<'a> {
    #[inline]
    pub fn from_p(p: &'a P) -> Self {
        match p {
            P::Hole(n) => Self::Hole(*n),
            P::Alias(q) => Self::Alias(*q),
            P::AndThen(a, b) => Self::AndThen(*a, *b),
            P::OrElse(a, b) => Self::OrElse(*a, *b),
            P::Node(k, q) => Self::Node(*k, *q),
            P::TrailingNodeAux(k, q) => Self::TrailingNodeAux(*k, *q),
            P::Error(m) => Self::Error(m),
            P::ErrorAtSavedPos(m, d) => Self::ErrorAtSavedPos(m, *d),
            P::CheckPrec(x) => Self::CheckPrec(*x),
            P::CheckLhsPrec(x) => Self::CheckLhsPrec(*x),
            P::SetLhsPrec(x) => Self::SetLhsPrec(*x),
            P::AddQuotDepth(d, q) => Self::AddQuotDepth(*d, *q),
            P::SuppressInsideQuot(q) => Self::SuppressInsideQuot(*q),
            P::Atomic(q) => Self::Atomic(*q),
            P::Recover(a, b) => Self::Recover(*a, *b),
            P::OptionalNoAntiquot(q) => Self::OptionalNoAntiquot(*q),
            P::Lookahead(q) => Self::Lookahead(*q),
            P::NotFollowedBy(q, m) => Self::NotFollowedBy(*q, m),
            P::ManyNoAntiquot(q) => Self::ManyNoAntiquot(*q),
            P::Many1NoAntiquot(q) => Self::Many1NoAntiquot(*q),
            P::Many1Unbox(q) => Self::Many1Unbox(*q),
            P::SepByNoAntiquot { p, sep, trailing, one } => Self::SepByNoAntiquot { p: *p, sep: *sep, trailing: *trailing, one: *one },
            P::SymbolNoAntiquot(s) => Self::SymbolNoAntiquot(s),
            P::NonReservedSymbolNoAntiquot(s, b) => Self::NonReservedSymbolNoAntiquot(s, *b),
            P::UnicodeSymbolNoAntiquot(pair) => Self::UnicodeSymbolNoAntiquot(&pair.0, &pair.1),
            P::TokenWithAntiquot(q) => Self::TokenWithAntiquot(*q),
            P::Lit(lit) => Self::Lit { kind: lit.kind, key: &lit.key, desc: &lit.desc },
            P::HexnumNoAntiquot => Self::HexnumNoAntiquot,
            P::IdentNoAntiquot => Self::IdentNoAntiquot,
            P::RawIdentNoAntiquot => Self::RawIdentNoAntiquot,
            P::IdentEq(n) => Self::IdentEq(*n),
            P::HygieneInfoNoAntiquot(n) => Self::HygieneInfoNoAntiquot(*n),
            P::FieldIdxFn => Self::FieldIdxFn,
            P::DocCommentOpen(s) => Self::DocCommentOpen(s),
            P::CommentBody => Self::CommentBody,
            P::CheckWsBefore(s) => Self::CheckWsBefore(s),
            P::CheckNoWsBefore(s) => Self::CheckNoWsBefore(s),
            P::CheckLinebreakBefore(s) => Self::CheckLinebreakBefore(s),
            P::CheckColEq(s) => Self::CheckColEq(s),
            P::CheckColGe(s) => Self::CheckColGe(s),
            P::CheckColGt(s) => Self::CheckColGt(s),
            P::CheckLineEq(s) => Self::CheckLineEq(s),
            P::CheckNoImmediateColon => Self::CheckNoImmediateColon,
            P::WithPosition(q) => Self::WithPosition(*q),
            P::WithPositionAfterLinebreak(q) => Self::WithPositionAfterLinebreak(*q),
            P::WithoutPosition(q) => Self::WithoutPosition(*q),
            P::WithForbidden(s, q) => Self::WithForbidden(s, *q),
            P::WithoutForbidden(q) => Self::WithoutForbidden(*q),
            P::Eoi => Self::Eoi,
            P::Category(n, x) => Self::Category(*n, *x),
            P::WithCache(n, q) => Self::WithCache(*n, *q),
            P::WithResetCache(q) => Self::WithResetCache(*q),
            P::SetExpected(ex, q) => Self::SetExpected(StrSlice::Owned(ex), *q),
            P::PushNone => Self::PushNone,
            P::WithAntiquot(a, b, k) => Self::WithAntiquot(*a, *b, *k),
            P::WithoutInfo(q) => Self::WithoutInfo(*q),
            P::WithAntiquotSuffixSplice(n, a, b) => Self::WithAntiquotSuffixSplice(*n, *a, *b),
            P::Skip => Self::Skip,
            P::Unsupported(n) => Self::Unsupported(*n),
            P::Pp(op) => Self::Pp(*op),
            P::PpWrap(op, q) => Self::PpWrap(*op, *q),
            P::SepByIndent { inner, p, psep } => Self::SepByIndent { inner: *inner, p: *p, psep: *psep },
            P::LeadingNode { kind, prec, p, inner } => Self::LeadingNode { kind: *kind, prec: *prec, p: *p, inner: *inner },
            P::TrailingNode { kind, prec, lhs_prec, p, inner } => Self::TrailingNode { kind: *kind, prec: *prec, lhs_prec: *lhs_prec, p: *p, inner: *inner },
            P::Lean(h, n, info) => Self::Lean(*h, *n, PInfoRef::Owned(info)),
            P::Mk(q, info) => Self::Mk(*q, PInfoRef::Owned(info)),
            P::WithForbiddens(tks, q) => Self::WithForbiddens(StrSlice::Owned(tks), *q),
            P::WithoutVerso(q) => Self::WithoutVerso(*q),
            P::IfVerso(a, b, m) => Self::IfVerso(*a, *b, *m),
            P::WithSetOption(q, v) => Self::WithSetOption(*q, *v),
            P::Script(f, q) => Self::Script(*f, *q),
            P::IdToken(d, k) => Self::IdToken(*d, *k),
            P::TakeUntil(f) => Self::TakeUntil(*f),
            P::TakeWhile(f) => Self::TakeWhile(*f),
            P::Ch(c, t) => Self::Ch(*c, *t),
            P::Raw(q, t) => Self::Raw(*q, *t),
            P::FinishCommentBlock(pm, n) => Self::FinishCommentBlock(*pm, *n),
            P::CheckStackTop(f, m) => Self::CheckStackTop(*f, m),
            P::InterpolatedStr(q) => Self::InterpolatedStr(*q),
            P::WithOpen(q, w) => Self::WithOpen(*q, *w),
            P::ParserOfStack(o, x) => Self::ParserOfStack(*o, *x),
        }
    }

    pub fn to_owned(self) -> P {
        match self {
            Self::Hole(n) => P::Hole(n),
            Self::Alias(q) => P::Alias(q),
            Self::AndThen(a, b) => P::AndThen(a, b),
            Self::OrElse(a, b) => P::OrElse(a, b),
            Self::Node(k, q) => P::Node(k, q),
            Self::TrailingNodeAux(k, q) => P::TrailingNodeAux(k, q),
            Self::Error(m) => P::Error(m.into()),
            Self::ErrorAtSavedPos(m, d) => P::ErrorAtSavedPos(m.into(), d),
            Self::CheckPrec(x) => P::CheckPrec(x),
            Self::CheckLhsPrec(x) => P::CheckLhsPrec(x),
            Self::SetLhsPrec(x) => P::SetLhsPrec(x),
            Self::AddQuotDepth(d, q) => P::AddQuotDepth(d, q),
            Self::SuppressInsideQuot(q) => P::SuppressInsideQuot(q),
            Self::Atomic(q) => P::Atomic(q),
            Self::Recover(a, b) => P::Recover(a, b),
            Self::OptionalNoAntiquot(q) => P::OptionalNoAntiquot(q),
            Self::Lookahead(q) => P::Lookahead(q),
            Self::NotFollowedBy(q, m) => P::NotFollowedBy(q, m.into()),
            Self::ManyNoAntiquot(q) => P::ManyNoAntiquot(q),
            Self::Many1NoAntiquot(q) => P::Many1NoAntiquot(q),
            Self::Many1Unbox(q) => P::Many1Unbox(q),
            Self::SepByNoAntiquot { p, sep, trailing, one } => P::SepByNoAntiquot { p, sep, trailing, one },
            Self::SymbolNoAntiquot(s) => P::SymbolNoAntiquot(s.into()),
            Self::NonReservedSymbolNoAntiquot(s, b) => P::NonReservedSymbolNoAntiquot(s.into(), b),
            Self::UnicodeSymbolNoAntiquot(s, a) => P::UnicodeSymbolNoAntiquot(Box::new((s.into(), a.into()))),
            Self::TokenWithAntiquot(q) => P::TokenWithAntiquot(q),
            Self::Lit { kind, key, desc } => P::Lit(Box::new(LitInfo { kind, key: key.into(), desc: desc.into() })),
            Self::HexnumNoAntiquot => P::HexnumNoAntiquot,
            Self::IdentNoAntiquot => P::IdentNoAntiquot,
            Self::RawIdentNoAntiquot => P::RawIdentNoAntiquot,
            Self::IdentEq(n) => P::IdentEq(n),
            Self::HygieneInfoNoAntiquot(n) => P::HygieneInfoNoAntiquot(n),
            Self::FieldIdxFn => P::FieldIdxFn,
            Self::DocCommentOpen(s) => P::DocCommentOpen(s.into()),
            Self::CommentBody => P::CommentBody,
            Self::CheckWsBefore(s) => P::CheckWsBefore(s.into()),
            Self::CheckNoWsBefore(s) => P::CheckNoWsBefore(s.into()),
            Self::CheckLinebreakBefore(s) => P::CheckLinebreakBefore(s.into()),
            Self::CheckColEq(s) => P::CheckColEq(s.into()),
            Self::CheckColGe(s) => P::CheckColGe(s.into()),
            Self::CheckColGt(s) => P::CheckColGt(s.into()),
            Self::CheckLineEq(s) => P::CheckLineEq(s.into()),
            Self::CheckNoImmediateColon => P::CheckNoImmediateColon,
            Self::WithPosition(q) => P::WithPosition(q),
            Self::WithPositionAfterLinebreak(q) => P::WithPositionAfterLinebreak(q),
            Self::WithoutPosition(q) => P::WithoutPosition(q),
            Self::WithForbidden(s, q) => P::WithForbidden(s.into(), q),
            Self::WithoutForbidden(q) => P::WithoutForbidden(q),
            Self::Eoi => P::Eoi,
            Self::Category(n, x) => P::Category(n, x),
            Self::WithCache(n, q) => P::WithCache(n, q),
            Self::WithResetCache(q) => P::WithResetCache(q),
            Self::SetExpected(ex, q) => P::SetExpected(ex.to_rc_vec().into(), q),
            Self::PushNone => P::PushNone,
            Self::WithAntiquot(a, b, k) => P::WithAntiquot(a, b, k),
            Self::WithoutInfo(q) => P::WithoutInfo(q),
            Self::WithAntiquotSuffixSplice(n, a, b) => P::WithAntiquotSuffixSplice(n, a, b),
            Self::Skip => P::Skip,
            Self::Unsupported(n) => P::Unsupported(n),
            Self::Pp(op) => P::Pp(op),
            Self::PpWrap(op, q) => P::PpWrap(op, q),
            Self::SepByIndent { inner, p, psep } => P::SepByIndent { inner, p, psep },
            Self::LeadingNode { kind, prec, p, inner } => P::LeadingNode { kind, prec, p, inner },
            Self::TrailingNode { kind, prec, lhs_prec, p, inner } => P::TrailingNode { kind, prec, lhs_prec, p, inner },
            Self::Lean(h, n, info) => P::Lean(h, n, info.to_rc()),
            Self::Mk(q, info) => P::Mk(q, info.to_rc()),
            Self::WithForbiddens(tks, q) => P::WithForbiddens(tks.to_rc_vec().into(), q),
            Self::WithoutVerso(q) => P::WithoutVerso(q),
            Self::IfVerso(a, b, m) => P::IfVerso(a, b, m),
            Self::WithSetOption(q, v) => P::WithSetOption(q, v),
            Self::Script(f, q) => P::Script(f, q),
            Self::IdToken(d, k) => P::IdToken(d, k),
            Self::TakeUntil(f) => P::TakeUntil(f),
            Self::TakeWhile(f) => P::TakeWhile(f),
            Self::Ch(c, t) => P::Ch(c, t),
            Self::Raw(q, t) => P::Raw(q, t),
            Self::FinishCommentBlock(pm, n) => P::FinishCommentBlock(pm, n),
            Self::CheckStackTop(f, m) => P::CheckStackTop(f, m.into()),
            Self::InterpolatedStr(q) => P::InterpolatedStr(q),
            Self::WithOpen(q, w) => P::WithOpen(q, w),
            Self::ParserOfStack(o, x) => P::ParserOfStack(o, x),
        }
    }
}

#[inline]
fn hash_u32(x: u32) -> usize {
    (x.wrapping_mul(0x9e3779b1) ^ (x >> 16)) as usize
}

#[inline]
fn fnv_str(s: &str) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for &b in s.as_bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

#[inline]
fn behavior_to_u8(b: Behavior) -> u8 {
    match b {
        Behavior::Default => 0,
        Behavior::Symbol => 1,
        Behavior::Both => 2,
    }
}

#[inline]
fn behavior_from_u8(v: u8) -> Option<Behavior> {
    match v {
        0 => Some(Behavior::Default),
        1 => Some(Behavior::Symbol),
        2 => Some(Behavior::Both),
        _ => None,
    }
}

#[inline]
fn antiquot_to_u8(a: Antiquot) -> u8 {
    match a {
        Antiquot::AcceptLhs => 0,
        Antiquot::TakeLongest => 1,
        Antiquot::Merge => 2,
    }
}

#[inline]
fn antiquot_from_u8(v: u8) -> Option<Antiquot> {
    match v {
        0 => Some(Antiquot::AcceptLhs),
        1 => Some(Antiquot::TakeLongest),
        2 => Some(Antiquot::Merge),
        _ => None,
    }
}

#[inline]
fn ppop_to_u8(op: PpOp) -> u8 {
    match op {
        PpOp::HardSpace => 0,
        PpOp::Space => 1,
        PpOp::Line => 2,
        PpOp::AllowUngrouped => 3,
        PpOp::HardLineUnlessUngrouped => 4,
        PpOp::RealFill => 5,
        PpOp::RealGroup => 6,
        PpOp::Indent => 7,
        PpOp::Dedent => 8,
        PpOp::DedentIfGrouped => 9,
    }
}

#[inline]
fn ppop_from_u8(v: u8) -> Option<PpOp> {
    match v {
        0 => Some(PpOp::HardSpace),
        1 => Some(PpOp::Space),
        2 => Some(PpOp::Line),
        3 => Some(PpOp::AllowUngrouped),
        4 => Some(PpOp::HardLineUnlessUngrouped),
        5 => Some(PpOp::RealFill),
        6 => Some(PpOp::RealGroup),
        7 => Some(PpOp::Indent),
        8 => Some(PpOp::Dedent),
        9 => Some(PpOp::DedentIfGrouped),
        _ => None,
    }
}

#[derive(Clone)]
pub struct FlatParsers {
    inner: Arc<FlatParsersInner>,
}

struct FlatParsersInner {
    mmap: Arc<memmap2::Mmap>,
    antiquot_expr: u32,
    header: u32,
    command: u32,
    g_infos_mask: u32,
    g_decls_mask: u32,
    g_aliases_mask: u32,
    g_symbols_mask: u32,
    g_decl_nodes_mask: u32,
    ps_decls_mask: u32,
    ps_modules_mask: u32,
    ps_deps_mask: u32,
    sections: [[usize; 2]; NUM_SECTIONS],
}

fn check_section<T>(file_len: usize, sec: [u64; 2]) -> Result<[usize; 2], String> {
    let off = usize::try_from(sec[0]).map_err(|_| "section offset overflow")?;
    let len = usize::try_from(sec[1]).map_err(|_| "section length overflow")?;
    let end = off.checked_add(len).ok_or("section range overflow")?;
    if end > file_len {
        return Err("section out of bounds".into());
    }
    let align = std::mem::align_of::<T>();
    if align > 1 && off % align != 0 {
        return Err("unaligned section offset".into());
    }
    let sz = std::mem::size_of::<T>();
    if sz > 1 && len % sz != 0 {
        return Err("misaligned section length".into());
    }
    Ok([off, len])
}

fn check_table_mask(len: usize, mask: u32, label: &str) -> Result<(), String> {
    if len == 0 {
        if mask != 0 {
            return Err(format!("{label}: non-zero mask for empty table"));
        }
    } else if !len.is_power_of_two() || mask as usize != len - 1 {
        return Err(format!("{label}: invalid hash table mask"));
    }
    Ok(())
}

impl FlatParsers {
    #[inline]
    fn bytes(&self, sec: usize) -> &[u8] {
        let [off, len] = self.inner.sections[sec];
        &self.inner.mmap[off..off + len]
    }

    #[inline]
    pub(super) fn closures_bytes(&self) -> &[u8] {
        self.bytes(SEC_CLOSURES)
    }

    #[inline]
    pub(super) fn str_at(&self, off: u32, len: u32) -> &str {
        let s = self.bytes(SEC_STRINGS);
        let a = off as usize;
        std::str::from_utf8(&s[a..a + len as usize]).expect("flat parsers utf-8")
    }

    #[inline]
    fn str_ranges(&self) -> &[FlatStr] {
        bytemuck::cast_slice(self.bytes(SEC_STR_RANGES))
    }

    #[inline]
    fn name_pool(&self) -> &[u32] {
        bytemuck::cast_slice(self.bytes(SEC_NAME_POOL))
    }

    #[inline]
    pub(super) fn nodes(&self) -> &[FlatNode] {
        bytemuck::cast_slice(self.bytes(SEC_G_NODES))
    }

    #[inline]
    pub(super) fn node_len(&self) -> usize {
        self.nodes().len()
    }

    #[inline]
    fn info_vals(&self) -> &[FlatPInfo] {
        bytemuck::cast_slice(self.bytes(SEC_G_INFO_VALS))
    }

    #[inline]
    pub(super) fn info_table(&self) -> &[FlatU32Kv] {
        bytemuck::cast_slice(self.bytes(SEC_G_INFO_TABLE))
    }

    #[inline]
    pub(super) fn g_decls_table(&self) -> &[FlatU32Kv] {
        bytemuck::cast_slice(self.bytes(SEC_G_DECLS_TABLE))
    }

    #[inline]
    pub(super) fn g_aliases_table(&self) -> &[FlatU32Kv] {
        bytemuck::cast_slice(self.bytes(SEC_G_ALIASES_TABLE))
    }

    #[inline]
    pub(super) fn g_symbols_table(&self) -> &[FlatSymbolSlot] {
        bytemuck::cast_slice(self.bytes(SEC_G_SYMBOLS_TABLE))
    }

    #[inline]
    pub(super) fn g_decl_nodes_table(&self) -> &[FlatU32Kv] {
        bytemuck::cast_slice(self.bytes(SEC_G_DECL_NODES_TABLE))
    }

    #[inline]
    pub(super) fn unsupported_holes_slice(&self) -> &[FlatU32Kv] {
        bytemuck::cast_slice(self.bytes(SEC_G_UNSUPPORTED_HOLES))
    }

    #[inline]
    pub(super) fn ps_decls_table(&self) -> &[FlatPsDeclSlot] {
        bytemuck::cast_slice(self.bytes(SEC_PS_DECLS_TABLE))
    }

    #[inline]
    pub(super) fn ps_modules_table(&self) -> &[FlatModSlot] {
        bytemuck::cast_slice(self.bytes(SEC_PS_MODULES_TABLE))
    }

    #[inline]
    pub(super) fn ps_scoped_all(&self) -> &[FlatScoped] {
        bytemuck::cast_slice(self.bytes(SEC_PS_SCOPED))
    }

    #[inline]
    pub(super) fn ps_deps_table(&self) -> &[FlatStr] {
        bytemuck::cast_slice(self.bytes(SEC_PS_DEPS_TABLE))
    }

    #[inline(always)]
    pub(super) fn node_view(&self, id: Pid, n: &FlatNode, lean_handles: &FxHashMap<Pid, u32>) -> PView<'_> {
        match n.tag {
            N_HOLE => PView::Hole(Name(n.a)),
            N_ALIAS => PView::Alias(n.a),
            N_AND_THEN => PView::AndThen(n.a, n.b),
            N_OR_ELSE => PView::OrElse(n.a, n.b),
            N_NODE => PView::Node(Name(n.a), n.b),
            N_TRAILING_NODE_AUX => PView::TrailingNodeAux(Name(n.a), n.b),
            N_ERROR => PView::Error(self.str_at(n.a, n.b)),
            N_ERROR_AT_SAVED_POS => PView::ErrorAtSavedPos(self.str_at(n.a, n.b), n.flags != 0),
            N_CHECK_PREC => PView::CheckPrec(n.a),
            N_CHECK_LHS_PREC => PView::CheckLhsPrec(n.a),
            N_SET_LHS_PREC => PView::SetLhsPrec(n.a),
            N_ADD_QUOT_DEPTH => PView::AddQuotDepth(n.a as i32, n.b),
            N_SUPPRESS_INSIDE_QUOT => PView::SuppressInsideQuot(n.a),
            N_ATOMIC => PView::Atomic(n.a),
            N_RECOVER => PView::Recover(n.a, n.b),
            N_OPTIONAL_NO_ANTIQUOT => PView::OptionalNoAntiquot(n.a),
            N_LOOKAHEAD => PView::Lookahead(n.a),
            N_NOT_FOLLOWED_BY => PView::NotFollowedBy(n.a, self.str_at(n.b, n.c)),
            N_MANY_NO_ANTIQUOT => PView::ManyNoAntiquot(n.a),
            N_MANY1_NO_ANTIQUOT => PView::Many1NoAntiquot(n.a),
            N_MANY1_UNBOX => PView::Many1Unbox(n.a),
            N_SEP_BY_NO_ANTIQUOT => PView::SepByNoAntiquot {
                p: n.a,
                sep: n.b,
                trailing: n.flags & 1 != 0,
                one: n.flags & 2 != 0,
            },
            N_SYMBOL_NO_ANTIQUOT => PView::SymbolNoAntiquot(self.str_at(n.a, n.b)),
            N_NON_RESERVED_SYMBOL_NO_ANTIQUOT => PView::NonReservedSymbolNoAntiquot(self.str_at(n.a, n.b), n.flags != 0),
            N_UNICODE_SYMBOL_NO_ANTIQUOT => PView::UnicodeSymbolNoAntiquot(self.str_at(n.a, n.b), self.str_at(n.c, n.d)),
            N_TOKEN_WITH_ANTIQUOT => PView::TokenWithAntiquot(n.a),
            N_LIT => PView::Lit { kind: Name(n.a), key: self.str_at(n.b, n.c), desc: self.str_at(n.d, n.e) },
            N_HEXNUM_NO_ANTIQUOT => PView::HexnumNoAntiquot,
            N_IDENT_NO_ANTIQUOT => PView::IdentNoAntiquot,
            N_RAW_IDENT_NO_ANTIQUOT => PView::RawIdentNoAntiquot,
            N_IDENT_EQ => PView::IdentEq(Name(n.a)),
            N_HYGIENE_INFO_NO_ANTIQUOT => PView::HygieneInfoNoAntiquot(Name(n.a)),
            N_FIELD_IDX_FN => PView::FieldIdxFn,
            N_DOC_COMMENT_OPEN => PView::DocCommentOpen(self.str_at(n.a, n.b)),
            N_COMMENT_BODY => PView::CommentBody,
            N_CHECK_WS_BEFORE => PView::CheckWsBefore(self.str_at(n.a, n.b)),
            N_CHECK_NO_WS_BEFORE => PView::CheckNoWsBefore(self.str_at(n.a, n.b)),
            N_CHECK_LINEBREAK_BEFORE => PView::CheckLinebreakBefore(self.str_at(n.a, n.b)),
            N_CHECK_COL_EQ => PView::CheckColEq(self.str_at(n.a, n.b)),
            N_CHECK_COL_GE => PView::CheckColGe(self.str_at(n.a, n.b)),
            N_CHECK_COL_GT => PView::CheckColGt(self.str_at(n.a, n.b)),
            N_CHECK_LINE_EQ => PView::CheckLineEq(self.str_at(n.a, n.b)),
            N_CHECK_NO_IMMEDIATE_COLON => PView::CheckNoImmediateColon,
            N_WITH_POSITION => PView::WithPosition(n.a),
            N_WITH_POSITION_AFTER_LINEBREAK => PView::WithPositionAfterLinebreak(n.a),
            N_WITHOUT_POSITION => PView::WithoutPosition(n.a),
            N_WITH_FORBIDDEN => PView::WithForbidden(self.str_at(n.b, n.c), n.a),
            N_WITHOUT_FORBIDDEN => PView::WithoutForbidden(n.a),
            N_EOI => PView::Eoi,
            N_CATEGORY => PView::Category(Name(n.a), n.b),
            N_WITH_CACHE => PView::WithCache(Name(n.a), n.b),
            N_WITH_RESET_CACHE => PView::WithResetCache(n.a),
            N_SET_EXPECTED => {
                let s = &self.str_ranges()[n.b as usize..n.b as usize + n.c as usize];
                PView::SetExpected(StrSlice::Flat(self, s), n.a)
            }
            N_PUSH_NONE => PView::PushNone,
            N_WITH_ANTIQUOT => PView::WithAntiquot(n.a, n.b, antiquot_from_u8(n.flags).expect("antiquot")),
            N_WITHOUT_INFO => PView::WithoutInfo(n.a),
            N_WITH_ANTIQUOT_SUFFIX_SPLICE => PView::WithAntiquotSuffixSplice(Name(n.a), n.b, n.c),
            N_SKIP => PView::Skip,
            N_UNSUPPORTED => PView::Unsupported(Name(n.a)),
            N_PP => PView::Pp(ppop_from_u8(n.flags).expect("ppop")),
            N_PP_WRAP => PView::PpWrap(ppop_from_u8(n.flags).expect("ppop"), n.a),
            N_SEP_BY_INDENT => PView::SepByIndent { inner: n.a, p: n.b, psep: n.c },
            N_LEADING_NODE => PView::LeadingNode { kind: Name(n.a), prec: n.b, p: n.c, inner: n.d },
            N_TRAILING_NODE => PView::TrailingNode { kind: Name(n.a), prec: n.b, lhs_prec: n.c, p: n.d, inner: n.e },
            N_LEAN => {
                let h = if !lean_handles.is_empty() {
                    lean_handles.get(&id).copied().unwrap_or(n.a)
                } else {
                    n.a
                };
                PView::Lean(h, Name(n.b), PInfoRef::Flat(self, n.c))
            }
            N_MK => PView::Mk(n.a, PInfoRef::Flat(self, n.b)),
            N_WITH_FORBIDDENS => {
                let s = &self.str_ranges()[n.b as usize..n.b as usize + n.c as usize];
                PView::WithForbiddens(StrSlice::Flat(self, s), n.a)
            }
            N_WITHOUT_VERSO => PView::WithoutVerso(n.a),
            N_IF_VERSO => PView::IfVerso(n.a, n.b, n.flags != 0),
            N_WITH_SET_OPTION => PView::WithSetOption(n.a, n.flags != 0),
            N_SCRIPT => PView::Script(n.flags, n.a),
            N_ID_TOKEN => PView::IdToken(n.flags != 0, Name(n.a)),
            N_TAKE_UNTIL => PView::TakeUntil(n.a),
            N_TAKE_WHILE => PView::TakeWhile(n.a),
            N_CH => PView::Ch(char::from_u32(n.a).expect("valid char"), n.flags != 0),
            N_RAW => PView::Raw(n.a, n.flags != 0),
            N_FINISH_COMMENT_BLOCK => PView::FinishCommentBlock(n.flags != 0, n.a),
            N_CHECK_STACK_TOP => PView::CheckStackTop(n.a, self.str_at(n.b, n.c)),
            N_INTERPOLATED_STR => PView::InterpolatedStr(n.a),
            N_WITH_OPEN => PView::WithOpen(n.a, n.flags != 0),
            N_PARSER_OF_STACK => PView::ParserOfStack(n.a, n.b),
            _ => unreachable!("validated FlatNode tag"),
        }
    }

    pub(super) fn decode_pinfo(&self, info_idx: u32) -> PInfo {
        let f = self.info_vals()[info_idx as usize];
        let ranges = self.str_ranges();
        let first = match f.first_tag {
            FIRST_EPSILON => First::Epsilon,
            FIRST_UNKNOWN => First::Unknown,
            FIRST_TOKENS => First::Tokens(
                ranges[f.first_start as usize..f.first_start as usize + f.first_len as usize]
                    .iter()
                    .map(|r| TokenStr::new(self.str_at(r.off, r.len)))
                    .collect(),
            ),
            FIRST_OPT => First::Opt(
                ranges[f.first_start as usize..f.first_start as usize + f.first_len as usize]
                    .iter()
                    .map(|r| TokenStr::new(self.str_at(r.off, r.len)))
                    .collect(),
            ),
            _ => unreachable!("validated first_tag"),
        };
        let tokens = ranges[f.tok_start as usize..f.tok_start as usize + f.tok_len as usize]
            .iter()
            .map(|r| TokenStr::new(self.str_at(r.off, r.len)))
            .collect();
        let kinds = self.name_pool()[f.kind_start as usize..f.kind_start as usize + f.kind_len as usize]
            .iter()
            .map(|&n| Name(n))
            .collect();
        PInfo { first, tokens, kinds }
    }

    pub(super) fn lookup_info_idx(&self, pid: Pid) -> Option<u32> {
        let tbl = self.info_table();
        if tbl.is_empty() {
            return None;
        }
        let mask = self.inner.g_infos_mask as usize;
        let mut slot = hash_u32(pid) & mask;
        for _ in 0..=mask {
            let kv = tbl[slot];
            if kv.key == u32::MAX {
                return None;
            }
            if kv.key == pid {
                return Some(kv.val);
            }
            slot = (slot + 1) & mask;
        }
        None
    }

    pub(super) fn for_each_info_token(&self, pid: Pid, mut cb: impl FnMut(&str)) -> bool {
        let Some(idx) = self.lookup_info_idx(pid) else { return false };
        let f = self.info_vals()[idx as usize];
        let ranges = &self.str_ranges()[f.tok_start as usize..f.tok_start as usize + f.tok_len as usize];
        for r in ranges {
            cb(self.str_at(r.off, r.len));
        }
        true
    }

    pub(super) fn g_decl_get(&self, n: Name) -> Option<Pid> {
        let tbl = self.g_decls_table();
        if tbl.is_empty() {
            return None;
        }
        let mask = self.inner.g_decls_mask as usize;
        let mut slot = hash_u32(n.0) & mask;
        for _ in 0..=mask {
            let kv = tbl[slot];
            if kv.key == u32::MAX {
                return None;
            }
            if kv.key == n.0 {
                return Some(kv.val);
            }
            slot = (slot + 1) & mask;
        }
        None
    }

    pub(super) fn g_alias_get(&self, n: Name) -> Option<Option<Pid>> {
        let tbl = self.g_aliases_table();
        if tbl.is_empty() {
            return None;
        }
        let mask = self.inner.g_aliases_mask as usize;
        let mut slot = hash_u32(n.0) & mask;
        for _ in 0..=mask {
            let kv = tbl[slot];
            if kv.key == u32::MAX {
                return None;
            }
            if kv.key == n.0 {
                return Some((kv.val != u32::MAX).then_some(kv.val));
            }
            slot = (slot + 1) & mask;
        }
        None
    }

    pub(super) fn g_symbol_get(&self, id: Pid) -> Option<Written> {
        let tbl = self.g_symbols_table();
        if tbl.is_empty() {
            return None;
        }
        let mask = self.inner.g_symbols_mask as usize;
        let mut slot = hash_u32(id) & mask;
        for _ in 0..=mask {
            let s = tbl[slot];
            if s.pid == u32::MAX {
                return None;
            }
            if s.pid == id {
                return Some(Written {
                    sym: Rc::from(self.str_at(s.sym_off, s.sym_len)),
                    ascii: (s.flags & 1 != 0).then(|| Rc::from(self.str_at(s.ascii_off, s.ascii_len))),
                    preserve: s.flags & 2 != 0,
                });
            }
            slot = (slot + 1) & mask;
        }
        None
    }

    pub(super) fn g_decl_node_get(&self, id: Pid) -> Option<Name> {
        let tbl = self.g_decl_nodes_table();
        if tbl.is_empty() {
            return None;
        }
        let mask = self.inner.g_decl_nodes_mask as usize;
        let mut slot = hash_u32(id) & mask;
        for _ in 0..=mask {
            let kv = tbl[slot];
            if kv.key == u32::MAX {
                return None;
            }
            if kv.key == id {
                return Some(Name(kv.val));
            }
            slot = (slot + 1) & mask;
        }
        None
    }

    pub(super) fn unsupported_holes_for(&self, d: Name) -> &[FlatU32Kv] {
        let all = self.unsupported_holes_slice();
        let start = all.partition_point(|kv| kv.key < d.0);
        let mut end = start;
        while end < all.len() && all[end].key == d.0 {
            end += 1;
        }
        &all[start..end]
    }

    pub(super) fn ps_decl_get(&self, n: Name) -> Option<(bool, Pid)> {
        let tbl = self.ps_decls_table();
        if tbl.is_empty() {
            return None;
        }
        let mask = self.inner.ps_decls_mask as usize;
        let mut slot = hash_u32(n.0) & mask;
        for _ in 0..=mask {
            let s = tbl[slot];
            if s.name == u32::MAX {
                return None;
            }
            if s.name == n.0 {
                return Some((s.leading != 0, s.pid));
            }
            slot = (slot + 1) & mask;
        }
        None
    }

    pub(super) fn ps_module_slice(&self, name: &str) -> Option<&[FlatScoped]> {
        let tbl = self.ps_modules_table();
        if tbl.is_empty() {
            return None;
        }
        let mask = self.inner.ps_modules_mask as usize;
        let mut slot = fnv_str(name) as usize & mask;
        for _ in 0..=mask {
            let s = tbl[slot];
            if s.name_off == u32::MAX {
                return None;
            }
            if self.str_at(s.name_off, s.name_len) == name {
                let a = s.ent_start as usize;
                return Some(&self.ps_scoped_all()[a..a + s.ent_len as usize]);
            }
            slot = (slot + 1) & mask;
        }
        None
    }

    pub(super) fn ps_dep_contains(&self, name: &str) -> bool {
        let tbl = self.ps_deps_table();
        if tbl.is_empty() {
            return false;
        }
        let mask = self.inner.ps_deps_mask as usize;
        let mut slot = fnv_str(name) as usize & mask;
        for _ in 0..=mask {
            let s = tbl[slot];
            if s.off == u32::MAX {
                return false;
            }
            if self.str_at(s.off, s.len) == name {
                return true;
            }
            slot = (slot + 1) & mask;
        }
        false
    }

    /// Apply a flat-backed module's entries directly into `scope`, avoiding `Rc<Vec<_>>` and `First::Tokens`
    /// allocations for global entries.
    pub(super) fn apply_flat_module(&self, entries: &[FlatScoped], scope: &mut Scope) {
        let ranges = self.str_ranges();
        for &e in entries {
            if e.scoped_ns == u32::MAX {
                match e.tag {
                    SCOPED_TOKEN => scope.tokens.insert(self.str_at(e.a, e.b)),
                    SCOPED_KIND => {
                        let k = Name(e.a);
                        if !scope.kinds.contains(&k) {
                            scope.kinds.insert(k);
                        }
                    }
                    SCOPED_CATEGORY => {
                        let cat = Name(e.a);
                        let decl = Name(e.b);
                        let antiquot = e.c;
                        let behavior = behavior_from_u8(e.flags).expect("valid behavior");
                        scope.cats.entry(cat).or_insert_with(|| {
                            Category { decl, behavior, tables: Tables::default(), antiquot, decls: Default::default() }.into()
                        });
                    }
                    SCOPED_PARSER => {
                        let cat = Name(e.a);
                        if let Some(ct) = scope.cats.get_mut(&cat) {
                            let decl = Name(e.b);
                            let p = e.c;
                            let prio = e.d;
                            let leading = e.flags & 1 != 0;
                            let first_tag = e.flags >> 1;
                            match first_tag {
                                FIRST_TOKENS | FIRST_OPT => {
                                    let tks = &ranges[e.e as usize..e.e as usize + e.f as usize];
                                    ct.add_flat_tokens(decl, leading, p, prio, tks.iter().map(|r| self.str_at(r.off, r.len)));
                                }
                                _ => {
                                    ct.add_unindexed(decl, leading, p, prio);
                                }
                            }
                        }
                    }
                    _ => unreachable!("validated FlatScoped tag"),
                }
            } else {
                let ns = Name(e.scoped_ns);
                scope.scoped.entry(ns).or_default().push_back(self.decode_scoped(e));
            }
        }
    }

    pub(super) fn decode_scoped(&self, e: FlatScoped) -> Scoped {
        let ranges = self.str_ranges();
        match e.tag {
            SCOPED_TOKEN => Scoped::Token(TokenStr::new(self.str_at(e.a, e.b))),
            SCOPED_KIND => Scoped::Kind(Name(e.a)),
            SCOPED_CATEGORY => Scoped::Category(
                Name(e.a),
                Category {
                    decl: Name(e.b),
                    behavior: behavior_from_u8(e.flags).expect("valid behavior"),
                    tables: Tables::default(),
                    antiquot: e.c,
                    decls: Default::default(),
                }
                .into(),
            ),
            SCOPED_PARSER => {
                let leading = e.flags & 1 != 0;
                let first_tag = e.flags >> 1;
                let first = match first_tag {
                    FIRST_EPSILON => First::Epsilon,
                    FIRST_UNKNOWN => First::Unknown,
                    FIRST_TOKENS => First::Tokens(
                        ranges[e.e as usize..e.e as usize + e.f as usize]
                            .iter()
                            .map(|r| TokenStr::new(self.str_at(r.off, r.len)))
                            .collect(),
                    ),
                    FIRST_OPT => First::Opt(
                        ranges[e.e as usize..e.e as usize + e.f as usize]
                            .iter()
                            .map(|r| TokenStr::new(self.str_at(r.off, r.len)))
                            .collect(),
                    ),
                    _ => unreachable!("validated first_tag"),
                };
                Scoped::Parser { cat: Name(e.a), decl: Name(e.b), leading, p: e.c, prio: e.d, first }
            }
            _ => unreachable!("validated FlatScoped tag"),
        }
    }

    pub(super) fn materialize_module(&self, entries: &[FlatScoped]) -> Rc<Vec<(Option<Name>, Scoped)>> {
        Rc::new(
            entries
                .iter()
                .map(|&e| {
                    let ns = (e.scoped_ns != u32::MAX).then_some(Name(e.scoped_ns));
                    (ns, self.decode_scoped(e))
                })
                .collect(),
        )
    }

    pub(super) fn header_tokens(&self) -> TokenTable {
        let [no, nl] = self.inner.sections[SEC_HEADER_TRIE_NODES];
        let [eo, el] = self.inner.sections[SEC_HEADER_TRIE_EDGES];
        TokenTable::from_flat(FlatTrie::from_validated(Arc::clone(&self.inner.mmap), no, nl, eo, el))
    }

    pub(super) fn builtin_tokens(&self) -> TokenTable {
        let [no, nl] = self.inner.sections[SEC_BUILTIN_TRIE_NODES];
        let [eo, el] = self.inner.sections[SEC_BUILTIN_TRIE_EDGES];
        TokenTable::from_flat(FlatTrie::from_validated(Arc::clone(&self.inner.mmap), no, nl, eo, el))
    }

    pub(super) fn builtin_kinds(&self) -> NameSet {
        let [ko, kl] = self.inner.sections[SEC_BUILTIN_KINDS_BITS];
        let mut kinds = if kl > 0 {
            NameSet::from_mapped_bits(Arc::clone(&self.inner.mmap), ko, kl)
        } else {
            NameSet::default()
        };
        let extra_kinds: &[u32] = bytemuck::cast_slice(self.bytes(SEC_BUILTIN_KINDS_EXTRA));
        for &k in extra_kinds {
            kinds.insert(Name(k));
        }
        kinds
    }

    fn builtin_scope(&self, meta: &FlatMeta) -> Scope {
        let tokens = self.builtin_tokens();
        let kinds = self.builtin_kinds();

        let flat_cats: &[FlatBuiltinCat] = bytemuck::cast_slice(self.bytes(SEC_BUILTIN_CATS));
        let rows: &[FlatBuiltinRow] = bytemuck::cast_slice(self.bytes(SEC_BUILTIN_TBL_ROWS));
        let cands: &[FlatU32Kv] = bytemuck::cast_slice(self.bytes(SEC_BUILTIN_CANDS));
        let decls: &[FlatU32Kv] = bytemuck::cast_slice(self.bytes(SEC_BUILTIN_DECLS));
        let mut cats = im::HashMap::default();
        for fc in flat_cats {
            let mut leading_table = im::HashMap::default();
            for row in &rows[fc.lead_tbl_start as usize..fc.lead_tbl_start as usize + fc.lead_tbl_len as usize] {
                let tk = TokenStr::new(self.str_at(row.tok_off, row.tok_len));
                let slice: Rc<[(Pid, u32)]> = cands[row.cand_start as usize..row.cand_start as usize + row.cand_len as usize]
                    .iter()
                    .map(|kv| (kv.key, kv.val))
                    .collect();
                leading_table.insert(tk, slice);
            }
            let leading_parsers: Vec<(Pid, u32)> = cands[fc.lead_prs_start as usize..fc.lead_prs_start as usize + fc.lead_prs_len as usize]
                .iter()
                .map(|kv| (kv.key, kv.val))
                .collect();
            let mut trailing_table = im::HashMap::default();
            for row in &rows[fc.trail_tbl_start as usize..fc.trail_tbl_start as usize + fc.trail_tbl_len as usize] {
                let tk = TokenStr::new(self.str_at(row.tok_off, row.tok_len));
                let slice: Rc<[(Pid, u32)]> = cands[row.cand_start as usize..row.cand_start as usize + row.cand_len as usize]
                    .iter()
                    .map(|kv| (kv.key, kv.val))
                    .collect();
                trailing_table.insert(tk, slice);
            }
            let trailing_parsers: Vec<(Pid, u32)> = cands[fc.trail_prs_start as usize..fc.trail_prs_start as usize + fc.trail_prs_len as usize]
                .iter()
                .map(|kv| (kv.key, kv.val))
                .collect();
            let mut cat_decls = im::HashMap::default();
            for kv in &decls[fc.decls_start as usize..fc.decls_start as usize + fc.decls_len as usize] {
                cat_decls.insert(Name(kv.key), kv.val);
            }
            cats.insert(
                Name(fc.cat),
                Category {
                    decl: Name(fc.decl),
                    behavior: behavior_from_u8(fc.behavior).expect("valid behavior"),
                    tables: Tables { leading_table, leading_parsers, trailing_table, trailing_parsers },
                    antiquot: fc.antiquot,
                    decls: cat_decls,
                }
                .into(),
            );
        }

        let mut scoped = im::HashMap::default();
        for (ns, list) in &meta.builtin_scoped {
            scoped.insert(*ns, list.iter().cloned().collect());
        }
        let active: FxHashSet<Name> = meta.builtin_active.iter().copied().collect();
        Scope { tokens, cats, scoped, deferred_scoped: Default::default(), active, kinds }
    }

    pub(super) fn open(path: &Path, names: &mut Names) -> Option<(Self, FlatMeta)> {
        let file = match File::open(path) {
            Ok(f) => f,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return None,
            Err(e) => panic!("{}: {e}", path.display()),
        };
        let mmap = Arc::new(crate::artifact::map_immutable(&file).unwrap_or_else(|e| panic!("{}: {e}", path.display())));
        let inner = Self::validate(mmap).unwrap_or_else(|e| panic!("{}: invalid flat parsers archive: {e}", path.display()));
        let flat = Self { inner: Arc::new(inner) };
        let delta: NameDelta = bincode::deserialize(flat.bytes(SEC_NAMES)).expect("flat parsers NameDelta");
        delta.restore(names);
        let meta: FlatMeta = bincode::deserialize(flat.bytes(SEC_META)).expect("flat parsers metadata");
        Some((flat, meta))
    }

    pub(super) fn into_parsers(self, meta: FlatMeta) -> Parsers {
        let builtin = self.builtin_scope(&meta);
        let header_tokens = self.header_tokens();
        let antiquot_expr = self.inner.antiquot_expr;
        let header = self.inner.header;
        let command = self.inner.command;
        let lean_apps: FxHashMap<(LeanParser, Vec<Pid>), Pid> = meta.lean_apps.into_iter().collect();
        let g = Graph::from_flat(self.clone(), lean_apps);
        Parsers::from_flat(
            self,
            g,
            meta.k,
            meta.c,
            builtin,
            Rc::new(meta.alias_info),
            antiquot_expr,
            header,
            header_tokens,
            command,
            meta.failures,
        )
    }

    fn validate(mmap: Arc<memmap2::Mmap>) -> Result<FlatParsersInner, String> {
        let hdr_sz = std::mem::size_of::<Header>();
        if mmap.len() < hdr_sz {
            return Err("truncated header".into());
        }
        let hdr: Header = *bytemuck::from_bytes(&mmap[..hdr_sz]);
        if hdr.magic != MAGIC {
            return Err("bad magic".into());
        }
        if hdr.version != VERSION {
            return Err(format!("unsupported version {}", hdr.version));
        }
        let sections = [
            check_section::<u8>(mmap.len(), hdr.sections[SEC_NAMES])?,
            check_section::<u8>(mmap.len(), hdr.sections[SEC_META])?,
            check_section::<u8>(mmap.len(), hdr.sections[SEC_STRINGS])?,
            check_section::<FlatStr>(mmap.len(), hdr.sections[SEC_STR_RANGES])?,
            check_section::<u32>(mmap.len(), hdr.sections[SEC_NAME_POOL])?,
            check_section::<FlatNode>(mmap.len(), hdr.sections[SEC_G_NODES])?,
            check_section::<FlatPInfo>(mmap.len(), hdr.sections[SEC_G_INFO_VALS])?,
            check_section::<FlatU32Kv>(mmap.len(), hdr.sections[SEC_G_INFO_TABLE])?,
            check_section::<FlatU32Kv>(mmap.len(), hdr.sections[SEC_G_DECLS_TABLE])?,
            check_section::<FlatU32Kv>(mmap.len(), hdr.sections[SEC_G_ALIASES_TABLE])?,
            check_section::<FlatSymbolSlot>(mmap.len(), hdr.sections[SEC_G_SYMBOLS_TABLE])?,
            check_section::<FlatU32Kv>(mmap.len(), hdr.sections[SEC_G_DECL_NODES_TABLE])?,
            check_section::<FlatU32Kv>(mmap.len(), hdr.sections[SEC_G_UNSUPPORTED_HOLES])?,
            check_section::<FlatPsDeclSlot>(mmap.len(), hdr.sections[SEC_PS_DECLS_TABLE])?,
            check_section::<FlatModSlot>(mmap.len(), hdr.sections[SEC_PS_MODULES_TABLE])?,
            check_section::<FlatScoped>(mmap.len(), hdr.sections[SEC_PS_SCOPED])?,
            check_section::<FlatStr>(mmap.len(), hdr.sections[SEC_PS_DEPS_TABLE])?,
            check_section::<FlatTrieNode>(mmap.len(), hdr.sections[SEC_HEADER_TRIE_NODES])?,
            check_section::<FlatTrieEdge>(mmap.len(), hdr.sections[SEC_HEADER_TRIE_EDGES])?,
            check_section::<FlatTrieNode>(mmap.len(), hdr.sections[SEC_BUILTIN_TRIE_NODES])?,
            check_section::<FlatTrieEdge>(mmap.len(), hdr.sections[SEC_BUILTIN_TRIE_EDGES])?,
            check_section::<u64>(mmap.len(), hdr.sections[SEC_BUILTIN_KINDS_BITS])?,
            check_section::<u32>(mmap.len(), hdr.sections[SEC_BUILTIN_KINDS_EXTRA])?,
            check_section::<FlatBuiltinCat>(mmap.len(), hdr.sections[SEC_BUILTIN_CATS])?,
            check_section::<FlatBuiltinRow>(mmap.len(), hdr.sections[SEC_BUILTIN_TBL_ROWS])?,
            check_section::<FlatU32Kv>(mmap.len(), hdr.sections[SEC_BUILTIN_CANDS])?,
            check_section::<FlatU32Kv>(mmap.len(), hdr.sections[SEC_BUILTIN_DECLS])?,
            check_section::<u8>(mmap.len(), hdr.sections[SEC_CLOSURES])?,
        ];

        check_table_mask(sections[SEC_G_INFO_TABLE][1] / std::mem::size_of::<FlatU32Kv>(), hdr.g_infos_mask, "g_infos")?;
        check_table_mask(sections[SEC_G_DECLS_TABLE][1] / std::mem::size_of::<FlatU32Kv>(), hdr.g_decls_mask, "g_decls")?;
        check_table_mask(sections[SEC_G_ALIASES_TABLE][1] / std::mem::size_of::<FlatU32Kv>(), hdr.g_aliases_mask, "g_aliases")?;
        check_table_mask(sections[SEC_G_SYMBOLS_TABLE][1] / std::mem::size_of::<FlatSymbolSlot>(), hdr.g_symbols_mask, "g_symbols")?;
        check_table_mask(sections[SEC_G_DECL_NODES_TABLE][1] / std::mem::size_of::<FlatU32Kv>(), hdr.g_decl_nodes_mask, "g_decl_nodes")?;
        check_table_mask(sections[SEC_PS_DECLS_TABLE][1] / std::mem::size_of::<FlatPsDeclSlot>(), hdr.ps_decls_mask, "ps_decls")?;
        check_table_mask(sections[SEC_PS_MODULES_TABLE][1] / std::mem::size_of::<FlatModSlot>(), hdr.ps_modules_mask, "ps_modules")?;
        check_table_mask(sections[SEC_PS_DEPS_TABLE][1] / std::mem::size_of::<FlatStr>(), hdr.ps_deps_mask, "ps_deps")?;

        FlatTrie::validate(
            &mmap,
            sections[SEC_HEADER_TRIE_NODES][0],
            sections[SEC_HEADER_TRIE_NODES][1],
            sections[SEC_HEADER_TRIE_EDGES][0],
            sections[SEC_HEADER_TRIE_EDGES][1],
        )?;
        FlatTrie::validate(
            &mmap,
            sections[SEC_BUILTIN_TRIE_NODES][0],
            sections[SEC_BUILTIN_TRIE_NODES][1],
            sections[SEC_BUILTIN_TRIE_EDGES][0],
            sections[SEC_BUILTIN_TRIE_EDGES][1],
        )?;

        Ok(FlatParsersInner {
            mmap,
            antiquot_expr: hdr.antiquot_expr,
            header: hdr.header,
            command: hdr.command,
            g_infos_mask: hdr.g_infos_mask,
            g_decls_mask: hdr.g_decls_mask,
            g_aliases_mask: hdr.g_aliases_mask,
            g_symbols_mask: hdr.g_symbols_mask,
            g_decl_nodes_mask: hdr.g_decl_nodes_mask,
            ps_decls_mask: hdr.ps_decls_mask,
            ps_modules_mask: hdr.ps_modules_mask,
            ps_deps_mask: hdr.ps_deps_mask,
            sections,
        })
    }
}

struct StrPool {
    bytes: Vec<u8>,
    index: FxHashMap<String, (u32, u32)>,
}

impl StrPool {
    fn new() -> Self {
        Self { bytes: Vec::new(), index: FxHashMap::default() }
    }
    fn intern(&mut self, s: &str) -> (u32, u32) {
        if let Some(&pair) = self.index.get(s) {
            return pair;
        }
        let off = u32::try_from(self.bytes.len()).expect("flat parsers string pool overflow");
        let len = u32::try_from(s.len()).expect("flat parsers string length overflow");
        self.bytes.extend_from_slice(s.as_bytes());
        self.index.insert(s.to_owned(), (off, len));
        (off, len)
    }
}

struct PInfoPool {
    vals: Vec<FlatPInfo>,
    by_ptr: FxHashMap<usize, u32>,
    by_flat_idx: FxHashMap<u32, u32>,
}

impl PInfoPool {
    fn new() -> Self {
        Self { vals: Vec::new(), by_ptr: FxHashMap::default(), by_flat_idx: FxHashMap::default() }
    }

    fn intern_rc(
        &mut self,
        info: &Rc<PInfo>,
        strs: &mut StrPool,
        str_ranges: &mut Vec<FlatStr>,
        name_pool: &mut Vec<u32>,
    ) -> u32 {
        let ptr = Rc::as_ptr(info) as usize;
        if let Some(&id) = self.by_ptr.get(&ptr) {
            return id;
        }
        let id = self.push_info(info, strs, str_ranges, name_pool);
        self.by_ptr.insert(ptr, id);
        id
    }

    fn intern_flat(
        &mut self,
        src: &FlatParsers,
        src_idx: u32,
        strs: &mut StrPool,
        str_ranges: &mut Vec<FlatStr>,
        name_pool: &mut Vec<u32>,
    ) -> u32 {
        if let Some(&id) = self.by_flat_idx.get(&src_idx) {
            return id;
        }
        let info = src.decode_pinfo(src_idx);
        let id = self.push_info(&info, strs, str_ranges, name_pool);
        self.by_flat_idx.insert(src_idx, id);
        id
    }

    fn push_info(
        &mut self,
        info: &PInfo,
        strs: &mut StrPool,
        str_ranges: &mut Vec<FlatStr>,
        name_pool: &mut Vec<u32>,
    ) -> u32 {
        let (first_tag, first_start, first_len) = encode_first(&info.first, strs, str_ranges);
        let tok_start = str_ranges.len() as u32;
        for tk in &info.tokens {
            let (off, len) = strs.intern(tk.as_str());
            str_ranges.push(FlatStr { off, len });
        }
        let tok_len = str_ranges.len() as u32 - tok_start;
        let kind_start = name_pool.len() as u32;
        for k in &info.kinds {
            name_pool.push(k.0);
        }
        let kind_len = name_pool.len() as u32 - kind_start;
        let id = self.vals.len() as u32;
        self.vals.push(FlatPInfo {
            first_tag,
            _pad: [0; 3],
            first_start,
            first_len,
            tok_start,
            tok_len,
            kind_start,
            kind_len,
            _pad2: 0,
        });
        id
    }
}

fn encode_first(first: &First, strs: &mut StrPool, str_ranges: &mut Vec<FlatStr>) -> (u8, u32, u32) {
    match first {
        First::Epsilon => (FIRST_EPSILON, 0, 0),
        First::Unknown => (FIRST_UNKNOWN, 0, 0),
        First::Tokens(tks) | First::Opt(tks) => {
            let start = str_ranges.len() as u32;
            for tk in tks {
                let (off, len) = strs.intern(tk.as_str());
                str_ranges.push(FlatStr { off, len });
            }
            let tag = if matches!(first, First::Tokens(_)) { FIRST_TOKENS } else { FIRST_OPT };
            (tag, start, str_ranges.len() as u32 - start)
        }
    }
}

fn push_str_slice(s: StrSlice<'_>, strs: &mut StrPool, str_ranges: &mut Vec<FlatStr>) -> (u32, u32) {
    let start = str_ranges.len() as u32;
    s.for_each(|item| {
        let (off, len) = strs.intern(item);
        str_ranges.push(FlatStr { off, len });
    });
    (start, str_ranges.len() as u32 - start)
}

fn encode_node(
    v: PView<'_>,
    strs: &mut StrPool,
    str_ranges: &mut Vec<FlatStr>,
    name_pool: &mut Vec<u32>,
    pinfo_pool: &mut PInfoPool,
) -> FlatNode {
    let mk = |tag: u8, flags: u8, a: u32, b: u32, c: u32, d: u32, e: u32| FlatNode { tag, flags, _pad: 0, a, b, c, d, e };
    match v {
        PView::Hole(n) => mk(N_HOLE, 0, n.0, 0, 0, 0, 0),
        PView::Alias(q) => mk(N_ALIAS, 0, q, 0, 0, 0, 0),
        PView::AndThen(a, b) => mk(N_AND_THEN, 0, a, b, 0, 0, 0),
        PView::OrElse(a, b) => mk(N_OR_ELSE, 0, a, b, 0, 0, 0),
        PView::Node(k, q) => mk(N_NODE, 0, k.0, q, 0, 0, 0),
        PView::TrailingNodeAux(k, q) => mk(N_TRAILING_NODE_AUX, 0, k.0, q, 0, 0, 0),
        PView::Error(s) => { let (a, b) = strs.intern(s); mk(N_ERROR, 0, a, b, 0, 0, 0) }
        PView::ErrorAtSavedPos(s, d) => { let (a, b) = strs.intern(s); mk(N_ERROR_AT_SAVED_POS, d as u8, a, b, 0, 0, 0) }
        PView::CheckPrec(x) => mk(N_CHECK_PREC, 0, x, 0, 0, 0, 0),
        PView::CheckLhsPrec(x) => mk(N_CHECK_LHS_PREC, 0, x, 0, 0, 0, 0),
        PView::SetLhsPrec(x) => mk(N_SET_LHS_PREC, 0, x, 0, 0, 0, 0),
        PView::AddQuotDepth(d, q) => mk(N_ADD_QUOT_DEPTH, 0, d as u32, q, 0, 0, 0),
        PView::SuppressInsideQuot(q) => mk(N_SUPPRESS_INSIDE_QUOT, 0, q, 0, 0, 0, 0),
        PView::Atomic(q) => mk(N_ATOMIC, 0, q, 0, 0, 0, 0),
        PView::Recover(a, b) => mk(N_RECOVER, 0, a, b, 0, 0, 0),
        PView::OptionalNoAntiquot(q) => mk(N_OPTIONAL_NO_ANTIQUOT, 0, q, 0, 0, 0, 0),
        PView::Lookahead(q) => mk(N_LOOKAHEAD, 0, q, 0, 0, 0, 0),
        PView::NotFollowedBy(q, s) => { let (b, c) = strs.intern(s); mk(N_NOT_FOLLOWED_BY, 0, q, b, c, 0, 0) }
        PView::ManyNoAntiquot(q) => mk(N_MANY_NO_ANTIQUOT, 0, q, 0, 0, 0, 0),
        PView::Many1NoAntiquot(q) => mk(N_MANY1_NO_ANTIQUOT, 0, q, 0, 0, 0, 0),
        PView::Many1Unbox(q) => mk(N_MANY1_UNBOX, 0, q, 0, 0, 0, 0),
        PView::SepByNoAntiquot { p, sep, trailing, one } => mk(N_SEP_BY_NO_ANTIQUOT, (trailing as u8) | ((one as u8) << 1), p, sep, 0, 0, 0),
        PView::SymbolNoAntiquot(s) => { let (a, b) = strs.intern(s); mk(N_SYMBOL_NO_ANTIQUOT, 0, a, b, 0, 0, 0) }
        PView::NonReservedSymbolNoAntiquot(s, i) => { let (a, b) = strs.intern(s); mk(N_NON_RESERVED_SYMBOL_NO_ANTIQUOT, i as u8, a, b, 0, 0, 0) }
        PView::UnicodeSymbolNoAntiquot(s, t) => {
            let (a, b) = strs.intern(s);
            let (c, d) = strs.intern(t);
            mk(N_UNICODE_SYMBOL_NO_ANTIQUOT, 0, a, b, c, d, 0)
        }
        PView::TokenWithAntiquot(q) => mk(N_TOKEN_WITH_ANTIQUOT, 0, q, 0, 0, 0, 0),
        PView::Lit { kind, key, desc } => {
            let (b, c) = strs.intern(key);
            let (d, e) = strs.intern(desc);
            mk(N_LIT, 0, kind.0, b, c, d, e)
        }
        PView::HexnumNoAntiquot => mk(N_HEXNUM_NO_ANTIQUOT, 0, 0, 0, 0, 0, 0),
        PView::IdentNoAntiquot => mk(N_IDENT_NO_ANTIQUOT, 0, 0, 0, 0, 0, 0),
        PView::RawIdentNoAntiquot => mk(N_RAW_IDENT_NO_ANTIQUOT, 0, 0, 0, 0, 0, 0),
        PView::IdentEq(n) => mk(N_IDENT_EQ, 0, n.0, 0, 0, 0, 0),
        PView::HygieneInfoNoAntiquot(n) => mk(N_HYGIENE_INFO_NO_ANTIQUOT, 0, n.0, 0, 0, 0, 0),
        PView::FieldIdxFn => mk(N_FIELD_IDX_FN, 0, 0, 0, 0, 0, 0),
        PView::DocCommentOpen(s) => { let (a, b) = strs.intern(s); mk(N_DOC_COMMENT_OPEN, 0, a, b, 0, 0, 0) }
        PView::CommentBody => mk(N_COMMENT_BODY, 0, 0, 0, 0, 0, 0),
        PView::CheckWsBefore(s) => { let (a, b) = strs.intern(s); mk(N_CHECK_WS_BEFORE, 0, a, b, 0, 0, 0) }
        PView::CheckNoWsBefore(s) => { let (a, b) = strs.intern(s); mk(N_CHECK_NO_WS_BEFORE, 0, a, b, 0, 0, 0) }
        PView::CheckLinebreakBefore(s) => { let (a, b) = strs.intern(s); mk(N_CHECK_LINEBREAK_BEFORE, 0, a, b, 0, 0, 0) }
        PView::CheckColEq(s) => { let (a, b) = strs.intern(s); mk(N_CHECK_COL_EQ, 0, a, b, 0, 0, 0) }
        PView::CheckColGe(s) => { let (a, b) = strs.intern(s); mk(N_CHECK_COL_GE, 0, a, b, 0, 0, 0) }
        PView::CheckColGt(s) => { let (a, b) = strs.intern(s); mk(N_CHECK_COL_GT, 0, a, b, 0, 0, 0) }
        PView::CheckLineEq(s) => { let (a, b) = strs.intern(s); mk(N_CHECK_LINE_EQ, 0, a, b, 0, 0, 0) }
        PView::CheckNoImmediateColon => mk(N_CHECK_NO_IMMEDIATE_COLON, 0, 0, 0, 0, 0, 0),
        PView::WithPosition(q) => mk(N_WITH_POSITION, 0, q, 0, 0, 0, 0),
        PView::WithPositionAfterLinebreak(q) => mk(N_WITH_POSITION_AFTER_LINEBREAK, 0, q, 0, 0, 0, 0),
        PView::WithoutPosition(q) => mk(N_WITHOUT_POSITION, 0, q, 0, 0, 0, 0),
        PView::WithForbidden(s, q) => { let (b, c) = strs.intern(s); mk(N_WITH_FORBIDDEN, 0, q, b, c, 0, 0) }
        PView::WithoutForbidden(q) => mk(N_WITHOUT_FORBIDDEN, 0, q, 0, 0, 0, 0),
        PView::Eoi => mk(N_EOI, 0, 0, 0, 0, 0, 0),
        PView::Category(n, x) => mk(N_CATEGORY, 0, n.0, x, 0, 0, 0),
        PView::WithCache(n, q) => mk(N_WITH_CACHE, 0, n.0, q, 0, 0, 0),
        PView::WithResetCache(q) => mk(N_WITH_RESET_CACHE, 0, q, 0, 0, 0, 0),
        PView::SetExpected(ex, q) => { let (b, c) = push_str_slice(ex, strs, str_ranges); mk(N_SET_EXPECTED, 0, q, b, c, 0, 0) }
        PView::PushNone => mk(N_PUSH_NONE, 0, 0, 0, 0, 0, 0),
        PView::WithAntiquot(a, b, k) => mk(N_WITH_ANTIQUOT, antiquot_to_u8(k), a, b, 0, 0, 0),
        PView::WithoutInfo(q) => mk(N_WITHOUT_INFO, 0, q, 0, 0, 0, 0),
        PView::WithAntiquotSuffixSplice(n, a, b) => mk(N_WITH_ANTIQUOT_SUFFIX_SPLICE, 0, n.0, a, b, 0, 0),
        PView::Skip => mk(N_SKIP, 0, 0, 0, 0, 0, 0),
        PView::Unsupported(n) => mk(N_UNSUPPORTED, 0, n.0, 0, 0, 0, 0),
        PView::Pp(op) => mk(N_PP, ppop_to_u8(op), 0, 0, 0, 0, 0),
        PView::PpWrap(op, q) => mk(N_PP_WRAP, ppop_to_u8(op), q, 0, 0, 0, 0),
        PView::SepByIndent { inner, p, psep } => mk(N_SEP_BY_INDENT, 0, inner, p, psep, 0, 0),
        PView::LeadingNode { kind, prec, p, inner } => mk(N_LEADING_NODE, 0, kind.0, prec, p, inner, 0),
        PView::TrailingNode { kind, prec, lhs_prec, p, inner } => mk(N_TRAILING_NODE, 0, kind.0, prec, lhs_prec, p, inner),
        PView::Lean(h, n, info) => {
            let idx = match info {
                PInfoRef::Owned(r) => pinfo_pool.intern_rc(r, strs, str_ranges, name_pool),
                PInfoRef::Flat(f, i) => pinfo_pool.intern_flat(f, i, strs, str_ranges, name_pool),
            };
            mk(N_LEAN, 0, h, n.0, idx, 0, 0)
        }
        PView::Mk(q, info) => {
            let idx = match info {
                PInfoRef::Owned(r) => pinfo_pool.intern_rc(r, strs, str_ranges, name_pool),
                PInfoRef::Flat(f, i) => pinfo_pool.intern_flat(f, i, strs, str_ranges, name_pool),
            };
            mk(N_MK, 0, q, idx, 0, 0, 0)
        }
        PView::WithForbiddens(tks, q) => { let (b, c) = push_str_slice(tks, strs, str_ranges); mk(N_WITH_FORBIDDENS, 0, q, b, c, 0, 0) }
        PView::WithoutVerso(q) => mk(N_WITHOUT_VERSO, 0, q, 0, 0, 0, 0),
        PView::IfVerso(a, b, m) => mk(N_IF_VERSO, m as u8, a, b, 0, 0, 0),
        PView::WithSetOption(q, v) => mk(N_WITH_SET_OPTION, v as u8, q, 0, 0, 0, 0),
        PView::Script(f, q) => mk(N_SCRIPT, f, q, 0, 0, 0, 0),
        PView::IdToken(d, k) => mk(N_ID_TOKEN, d as u8, k.0, 0, 0, 0, 0),
        PView::TakeUntil(f) => mk(N_TAKE_UNTIL, 0, f, 0, 0, 0, 0),
        PView::TakeWhile(f) => mk(N_TAKE_WHILE, 0, f, 0, 0, 0, 0),
        PView::Ch(c, t) => mk(N_CH, t as u8, c as u32, 0, 0, 0, 0),
        PView::Raw(q, t) => mk(N_RAW, t as u8, q, 0, 0, 0, 0),
        PView::FinishCommentBlock(pm, n) => mk(N_FINISH_COMMENT_BLOCK, pm as u8, n, 0, 0, 0, 0),
        PView::CheckStackTop(f, s) => { let (b, c) = strs.intern(s); mk(N_CHECK_STACK_TOP, 0, f, b, c, 0, 0) }
        PView::InterpolatedStr(q) => mk(N_INTERPOLATED_STR, 0, q, 0, 0, 0, 0),
        PView::WithOpen(q, w) => mk(N_WITH_OPEN, w as u8, q, 0, 0, 0, 0),
        PView::ParserOfStack(o, x) => mk(N_PARSER_OF_STACK, 0, o, x, 0, 0, 0),
    }
}

fn build_u32_table(entries: &[(u32, u32)]) -> (Vec<FlatU32Kv>, u32) {
    if entries.is_empty() {
        return (Vec::new(), 0);
    }
    let cap = (entries.len() * 2).next_power_of_two().max(4);
    let mask = cap - 1;
    let mut tbl = vec![FlatU32Kv { key: u32::MAX, val: u32::MAX }; cap];
    for &(k, v) in entries {
        debug_assert_ne!(k, u32::MAX);
        let mut slot = hash_u32(k) & mask;
        while tbl[slot].key != u32::MAX {
            slot = (slot + 1) & mask;
        }
        tbl[slot] = FlatU32Kv { key: k, val: v };
    }
    (tbl, mask as u32)
}

fn push_section(out: &mut Vec<u8>, data: &[u8]) -> [u64; 2] {
    let pad = (8 - (out.len() % 8)) % 8;
    out.resize(out.len() + pad, 0);
    let off = out.len() as u64;
    out.extend_from_slice(data);
    [off, data.len() as u64]
}

/// Write `ps` (plus `names` delta from `first_name` and pre-serialized `closures_blob`) as a flat
/// memory-mapped archive at `path`, then re-map it and return the [`FlatParsers`] backing (plus live
/// `P::Lean` handles so cold builds keep their bound runtime handles).
pub(super) fn write_parsers(
    path: &Path,
    names: &Names,
    first_name: usize,
    ps: &mut Parsers,
    closures_blob: &[u8],
) -> (FlatParsers, FxHashMap<Pid, u32>) {
    write_parsers_with(path, names, first_name, ps, closures_blob, || {})
}

pub(super) fn write_parsers_with(
    path: &Path,
    names: &Names,
    first_name: usize,
    ps: &mut Parsers,
    closures_blob: &[u8],
    after_rename: impl FnOnce(),
) -> (FlatParsers, FxHashMap<Pid, u32>) {
    ps.g.retain_decl_infos();

    let mut strs = StrPool::new();
    let mut str_ranges: Vec<FlatStr> = Vec::new();
    let mut name_pool: Vec<u32> = Vec::new();
    let mut pinfo_pool = PInfoPool::new();

    // 1. Graph nodes (preserving live P::Lean handles for caller).
    let total_nodes = ps.g.total_zygote_nodes();
    let mut flat_nodes = Vec::with_capacity(total_nodes);
    let mut live_lean_handles = FxHashMap::default();
    for id in 0..total_nodes as Pid {
        let view = ps.g.node_view(id);
        if let PView::Lean(h, _, _) = view {
            live_lean_handles.insert(id, h);
        }
        flat_nodes.push(encode_node(view, &mut strs, &mut str_ranges, &mut name_pool, &mut pinfo_pool));
    }

    // 2. Graph infos (retained declaration infos).
    let info_entries: Vec<(u32, u32)> = ps.g.collect_all_infos()
        .into_iter()
        .map(|(pid, info)| {
            let idx = pinfo_pool.intern_rc(&info, &mut strs, &mut str_ranges, &mut name_pool);
            (pid, idx)
        })
        .collect();
    let (g_info_table, g_infos_mask) = build_u32_table(&info_entries);

    // 3. Graph decls, aliases, symbols, decl_nodes, unsupported_holes.
    let g_decls_vec: Vec<(u32, u32)> = ps.g.collect_all_decls().into_iter().map(|(n, p)| (n.0, p)).collect();
    let (g_decls_table, g_decls_mask) = build_u32_table(&g_decls_vec);

    let g_aliases_vec: Vec<(u32, u32)> = ps.g.collect_all_aliases().into_iter().map(|(n, p)| (n.0, p.unwrap_or(u32::MAX))).collect();
    let (g_aliases_table, g_aliases_mask) = build_u32_table(&g_aliases_vec);

    let all_symbols = ps.g.collect_all_symbols();
    let (g_symbols_table, g_symbols_mask) = if all_symbols.is_empty() {
        (Vec::new(), 0)
    } else {
        let cap = (all_symbols.len() * 2).next_power_of_two().max(4);
        let mask = cap - 1;
        let mut tbl = vec![FlatSymbolSlot { pid: u32::MAX, flags: 0, sym_off: 0, sym_len: 0, ascii_off: 0, ascii_len: 0 }; cap];
        for (pid, w) in all_symbols {
            let (sym_off, sym_len) = strs.intern(&w.sym);
            let mut flags = 0u32;
            let (ascii_off, ascii_len) = if let Some(a) = &w.ascii {
                flags |= 1;
                strs.intern(a)
            } else {
                (0, 0)
            };
            if w.preserve {
                flags |= 2;
            }
            let mut slot = hash_u32(pid) & mask;
            while tbl[slot].pid != u32::MAX {
                slot = (slot + 1) & mask;
            }
            tbl[slot] = FlatSymbolSlot { pid, flags, sym_off, sym_len, ascii_off, ascii_len };
        }
        (tbl, mask as u32)
    };

    let all_decl_nodes = ps.g.collect_all_decl_nodes();
    let g_decl_nodes_vec: Vec<(u32, u32)> = all_decl_nodes.iter().map(|&(p, n)| (p, n.0)).collect();
    let (g_decl_nodes_table, g_decl_nodes_mask) = build_u32_table(&g_decl_nodes_vec);
    let mut unsupported_holes: Vec<FlatU32Kv> = all_decl_nodes
        .iter()
        .filter(|&&(p, _)| matches!(ps.g.node_view(p), PView::Unsupported(_)))
        .map(|&(p, n)| FlatU32Kv { key: n.0, val: p })
        .collect();
    unsupported_holes.sort_unstable_by_key(|kv| (kv.key, kv.val));

    // 4. Parsers::decls.
    let all_ps_decls = ps.collect_all_decls();
    let (ps_decls_table, ps_decls_mask) = if all_ps_decls.is_empty() {
        (Vec::new(), 0)
    } else {
        let cap = (all_ps_decls.len() * 2).next_power_of_two().max(4);
        let mask = cap - 1;
        let mut tbl = vec![FlatPsDeclSlot { name: u32::MAX, pid: 0, leading: 0, _pad: [0; 7] }; cap];
        for (n, (leading, pid)) in all_ps_decls {
            let mut slot = hash_u32(n.0) & mask;
            while tbl[slot].name != u32::MAX {
                slot = (slot + 1) & mask;
            }
            tbl[slot] = FlatPsDeclSlot { name: n.0, pid, leading: leading as u8, _pad: [0; 7] };
        }
        (tbl, mask as u32)
    };

    // 5. Parsers::modules.
    let all_modules = ps.collect_all_modules();
    let mut flat_scoped: Vec<FlatScoped> = Vec::new();
    let (ps_modules_table, ps_modules_mask) = if all_modules.is_empty() {
        (Vec::new(), 0)
    } else {
        let cap = (all_modules.len() * 2).next_power_of_two().max(4);
        let mask = cap - 1;
        let mut tbl = vec![FlatModSlot { name_off: u32::MAX, name_len: 0, ent_start: 0, ent_len: 0 }; cap];
        for (mod_name, entries) in all_modules {
            let (name_off, name_len) = strs.intern(&mod_name);
            let ent_start = flat_scoped.len() as u32;
            for (ns, sc) in entries.iter() {
                let scoped_ns = ns.map_or(u32::MAX, |n| n.0);
                let fs = match sc {
                    Scoped::Token(t) => {
                        let (a, b) = strs.intern(t.as_str());
                        FlatScoped { scoped_ns, tag: SCOPED_TOKEN, flags: 0, _pad: 0, a, b, c: 0, d: 0, e: 0, f: 0 }
                    }
                    Scoped::Kind(k) => {
                        FlatScoped { scoped_ns, tag: SCOPED_KIND, flags: 0, _pad: 0, a: k.0, b: 0, c: 0, d: 0, e: 0, f: 0 }
                    }
                    Scoped::Category(cat, ct) => {
                        debug_assert!(
                            ct.tables.leading_table.is_empty()
                                && ct.tables.leading_parsers.is_empty()
                                && ct.tables.trailing_table.is_empty()
                                && ct.tables.trailing_parsers.is_empty()
                                && ct.decls.is_empty(),
                            "module Scoped::Category carries only empty initial tables"
                        );
                        FlatScoped {
                            scoped_ns,
                            tag: SCOPED_CATEGORY,
                            flags: behavior_to_u8(ct.behavior),
                            _pad: 0,
                            a: cat.0,
                            b: ct.decl.0,
                            c: ct.antiquot,
                            d: 0,
                            e: 0,
                            f: 0,
                        }
                    }
                    Scoped::Parser { cat, decl, leading, p, prio, first } => {
                        let (ft, e, f) = encode_first(first, &mut strs, &mut str_ranges);
                        FlatScoped {
                            scoped_ns,
                            tag: SCOPED_PARSER,
                            flags: (*leading as u8) | (ft << 1),
                            _pad: 0,
                            a: cat.0,
                            b: decl.0,
                            c: *p,
                            d: *prio,
                            e,
                            f,
                        }
                    }
                };
                flat_scoped.push(fs);
            }
            let ent_len = flat_scoped.len() as u32 - ent_start;
            let mut slot = fnv_str(&mod_name) as usize & mask;
            while tbl[slot].name_off != u32::MAX {
                slot = (slot + 1) & mask;
            }
            tbl[slot] = FlatModSlot { name_off, name_len, ent_start, ent_len };
        }
        (tbl, mask as u32)
    };

    // 6. Parsers::dependencies.
    let all_deps = ps.collect_all_dependencies();
    let (ps_deps_table, ps_deps_mask) = if all_deps.is_empty() {
        (Vec::new(), 0)
    } else {
        let cap = (all_deps.len() * 2).next_power_of_two().max(4);
        let mask = cap - 1;
        let mut tbl = vec![FlatStr { off: u32::MAX, len: 0 }; cap];
        for dep in all_deps {
            let (off, len) = strs.intern(&dep);
            let mut slot = fnv_str(&dep) as usize & mask;
            while tbl[slot].off != u32::MAX {
                slot = (slot + 1) & mask;
            }
            tbl[slot] = FlatStr { off, len };
        }
        (tbl, mask as u32)
    };

    // 7. FlatTries for header_tokens and builtin.tokens.
    let (header_trie_nodes, header_trie_edges) = ps.header_tokens.encode_flat();
    let (builtin_trie_nodes, builtin_trie_edges) = ps.builtin.tokens.encode_flat();

    // 8. builtin.kinds bitset + extra.
    let all_kinds = ps.builtin.kinds.to_vec();
    let mut max_bit_kind = 0u32;
    let mut has_bit_kind = false;
    let mut extra_kinds = Vec::new();
    for &k in &all_kinds {
        if k.0 < MAX_BITSET_NAME {
            has_bit_kind = true;
            if k.0 > max_bit_kind {
                max_bit_kind = k.0;
            }
        } else {
            extra_kinds.push(k.0);
        }
    }
    let mut kind_bits = if has_bit_kind {
        vec![0u64; (max_bit_kind as usize / 64) + 1]
    } else {
        Vec::new()
    };
    for &k in &all_kinds {
        if k.0 < MAX_BITSET_NAME {
            kind_bits[k.0 as usize / 64] |= 1u64 << (k.0 & 63);
        }
    }

    // 9. builtin.cats.
    let mut flat_cats = Vec::with_capacity(ps.builtin.cats.len());
    let mut flat_rows = Vec::new();
    let mut flat_cands = Vec::new();
    let mut flat_cat_decls = Vec::new();
    let mut sorted_cats: Vec<Name> = ps.builtin.cats.keys().copied().collect();
    // By index: the table is searched by index.
    sorted_cats.sort_unstable_by_key(|n| n.0);
    for cat in sorted_cats {
        let ct = &ps.builtin.cats[&cat];
        let lead_tbl_start = flat_rows.len() as u32;
        let mut lead_keys: Vec<TokenStr> = ct.tables.leading_table.keys().copied().collect();
        lead_keys.sort_unstable();
        for tk in lead_keys {
            let (tok_off, tok_len) = strs.intern(tk.as_str());
            let cand_start = flat_cands.len() as u32;
            for &(pid, prio) in ct.tables.leading_table[&tk].iter() {
                flat_cands.push(FlatU32Kv { key: pid, val: prio });
            }
            flat_rows.push(FlatBuiltinRow { tok_off, tok_len, cand_start, cand_len: flat_cands.len() as u32 - cand_start });
        }
        let lead_tbl_len = flat_rows.len() as u32 - lead_tbl_start;

        let lead_prs_start = flat_cands.len() as u32;
        for &(pid, prio) in &ct.tables.leading_parsers {
            flat_cands.push(FlatU32Kv { key: pid, val: prio });
        }
        let lead_prs_len = flat_cands.len() as u32 - lead_prs_start;

        let trail_tbl_start = flat_rows.len() as u32;
        let mut trail_keys: Vec<TokenStr> = ct.tables.trailing_table.keys().copied().collect();
        trail_keys.sort_unstable();
        for tk in trail_keys {
            let (tok_off, tok_len) = strs.intern(tk.as_str());
            let cand_start = flat_cands.len() as u32;
            for &(pid, prio) in ct.tables.trailing_table[&tk].iter() {
                flat_cands.push(FlatU32Kv { key: pid, val: prio });
            }
            flat_rows.push(FlatBuiltinRow { tok_off, tok_len, cand_start, cand_len: flat_cands.len() as u32 - cand_start });
        }
        let trail_tbl_len = flat_rows.len() as u32 - trail_tbl_start;

        let trail_prs_start = flat_cands.len() as u32;
        for &(pid, prio) in &ct.tables.trailing_parsers {
            flat_cands.push(FlatU32Kv { key: pid, val: prio });
        }
        let trail_prs_len = flat_cands.len() as u32 - trail_prs_start;

        let decls_start = flat_cat_decls.len() as u32;
        let mut decl_keys: Vec<Name> = ct.decls.keys().copied().collect();
        decl_keys.sort_unstable_by_key(|n| n.0);
        for d in decl_keys {
            flat_cat_decls.push(FlatU32Kv { key: d.0, val: ct.decls[&d] });
        }
        let decls_len = flat_cat_decls.len() as u32 - decls_start;

        flat_cats.push(FlatBuiltinCat {
            cat: cat.0,
            decl: ct.decl.0,
            antiquot: ct.antiquot,
            behavior: behavior_to_u8(ct.behavior),
            _pad: [0; 3],
            lead_tbl_start,
            lead_tbl_len,
            lead_prs_start,
            lead_prs_len,
            trail_tbl_start,
            trail_tbl_len,
            trail_prs_start,
            trail_prs_len,
            decls_start,
            decls_len,
        });
    }

    // 10. Small metadata blob.
    let builtin_scoped: Vec<(Name, Vec<Scoped>)> = ps.builtin.scoped.iter().map(|(&n, v)| (n, v.iter().cloned().collect())).collect();
    let builtin_active: Vec<Name> = ps.builtin.active.iter().copied().collect();
    let mut lean_apps: Vec<((LeanParser, Vec<Pid>), Pid)> = ps.g.collect_all_lean_apps();
    lean_apps.sort_by_key(|(_, p)| *p);
    let meta = FlatMeta {
        k: ps.k.clone(),
        c: ps.c_clone(),
        alias_info: (*ps.alias_info).clone(),
        failures: ps.failures.clone(),
        lean_apps,
        builtin_scoped,
        builtin_active,
    };
    let delta_bytes = bincode::serialize(&NameDelta::capture(names, first_name)).expect("serialize parsers NameDelta");
    let meta_bytes = bincode::serialize(&meta).expect("serialize parsers meta");

    let hdr_sz = std::mem::size_of::<Header>();
    let mut out = vec![0u8; hdr_sz];
    let mut sections = [[0u64; 2]; NUM_SECTIONS];
    sections[SEC_NAMES] = push_section(&mut out, &delta_bytes);
    sections[SEC_META] = push_section(&mut out, &meta_bytes);
    sections[SEC_STRINGS] = push_section(&mut out, &strs.bytes);
    sections[SEC_STR_RANGES] = push_section(&mut out, bytemuck::cast_slice(&str_ranges));
    sections[SEC_NAME_POOL] = push_section(&mut out, bytemuck::cast_slice(&name_pool));
    sections[SEC_G_NODES] = push_section(&mut out, bytemuck::cast_slice(&flat_nodes));
    sections[SEC_G_INFO_VALS] = push_section(&mut out, bytemuck::cast_slice(&pinfo_pool.vals));
    sections[SEC_G_INFO_TABLE] = push_section(&mut out, bytemuck::cast_slice(&g_info_table));
    sections[SEC_G_DECLS_TABLE] = push_section(&mut out, bytemuck::cast_slice(&g_decls_table));
    sections[SEC_G_ALIASES_TABLE] = push_section(&mut out, bytemuck::cast_slice(&g_aliases_table));
    sections[SEC_G_SYMBOLS_TABLE] = push_section(&mut out, bytemuck::cast_slice(&g_symbols_table));
    sections[SEC_G_DECL_NODES_TABLE] = push_section(&mut out, bytemuck::cast_slice(&g_decl_nodes_table));
    sections[SEC_G_UNSUPPORTED_HOLES] = push_section(&mut out, bytemuck::cast_slice(&unsupported_holes));
    sections[SEC_PS_DECLS_TABLE] = push_section(&mut out, bytemuck::cast_slice(&ps_decls_table));
    sections[SEC_PS_MODULES_TABLE] = push_section(&mut out, bytemuck::cast_slice(&ps_modules_table));
    sections[SEC_PS_SCOPED] = push_section(&mut out, bytemuck::cast_slice(&flat_scoped));
    sections[SEC_PS_DEPS_TABLE] = push_section(&mut out, bytemuck::cast_slice(&ps_deps_table));
    sections[SEC_HEADER_TRIE_NODES] = push_section(&mut out, bytemuck::cast_slice(&header_trie_nodes));
    sections[SEC_HEADER_TRIE_EDGES] = push_section(&mut out, bytemuck::cast_slice(&header_trie_edges));
    sections[SEC_BUILTIN_TRIE_NODES] = push_section(&mut out, bytemuck::cast_slice(&builtin_trie_nodes));
    sections[SEC_BUILTIN_TRIE_EDGES] = push_section(&mut out, bytemuck::cast_slice(&builtin_trie_edges));
    sections[SEC_BUILTIN_KINDS_BITS] = push_section(&mut out, bytemuck::cast_slice(&kind_bits));
    sections[SEC_BUILTIN_KINDS_EXTRA] = push_section(&mut out, bytemuck::cast_slice(&extra_kinds));
    sections[SEC_BUILTIN_CATS] = push_section(&mut out, bytemuck::cast_slice(&flat_cats));
    sections[SEC_BUILTIN_TBL_ROWS] = push_section(&mut out, bytemuck::cast_slice(&flat_rows));
    sections[SEC_BUILTIN_CANDS] = push_section(&mut out, bytemuck::cast_slice(&flat_cands));
    sections[SEC_BUILTIN_DECLS] = push_section(&mut out, bytemuck::cast_slice(&flat_cat_decls));
    sections[SEC_CLOSURES] = push_section(&mut out, closures_blob);

    let hdr = Header {
        magic: MAGIC,
        version: VERSION,
        antiquot_expr: ps.antiquot_expr,
        header: ps.header,
        command: ps.command,
        g_infos_mask,
        g_decls_mask,
        g_aliases_mask,
        g_symbols_mask,
        g_decl_nodes_mask,
        ps_decls_mask,
        ps_modules_mask,
        ps_deps_mask,
        sections,
    };
    out[..hdr_sz].copy_from_slice(bytemuck::bytes_of(&hdr));
    let file = crate::env::replace_with(path, |f| {
        use std::io::Write;
        f.write_all(&out)?;
        f.try_clone()
    })
    .expect("save flat parsers");
    after_rename();

    let mmap = Arc::new(crate::artifact::map_immutable(&file).unwrap_or_else(|e| panic!("{}: {e}", path.display())));
    let inner = FlatParsers::validate(mmap).expect("valid written flat parsers");
    (FlatParsers { inner: Arc::new(inner) }, live_lean_handles)
}
