//! Parsers from their definitions: a lazy evaluator of Lean terms that reduces a parser definition of the
//! environment (beta, delta, iota on constructors, projections, literals) until it reaches Lean's parser
//! combinators, which become nodes of the engine's [`Graph`]. Any parser built by composing combinators is
//! read this way; a parser with its own `ParserFn` that is not one of the combinators becomes
//! [`P::Unsupported`].
use super::engine::{Antiquot, Arg, Ctx, First, Graph, Interp, Kinds, LeanParser, P, PInfo, Pid, St};
use super::parsers::Src;
use super::stx::{Info, Stx};
use crate::env::Kind;
use crate::expr::{E, Expr};
use crate::name::{Name, Names, Part};
use rustc_hash::FxHashMap;
use std::sync::{Mutex, OnceLock};
use std::sync::Arc;

pub type Th = Arc<Mutex<Thunk>>;

pub enum Thunk {
    Val(V),
    Lazy(Arc<Vec<Th>>, Expr),
    Busy,
}

/// The error of a parser structure whose function is not one of the `ParserFn`s parsers are made of.
const OWN_FN: &str = "parser with its own function";

#[derive(Clone)]
pub enum V {
    Nat(u64),
    Str(Arc<str>),
    Name(Name),
    P(Pid),
    /// A `ParserFn` combinator applied to its arguments: the parser whose `fn` it is.
    Fn(Pid),
    /// The `info` of a parser.
    PInfo(Pid),
    /// A syntax tree, as the `Syntax` value it is.
    Stx(Stx),
    Clo(Arc<Vec<Th>>, Expr),
    /// A constructor, recursor or primitive applied to (some of) its arguments.
    App(Head, Arc<Vec<Th>>),
    /// A type, proof or instance argument nothing inspects.
    Erased,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(serde::Serialize, serde::Deserialize)]
pub enum Head {
    Ctor(Name),
    Rec(Name),
    Prim(Prim, u8),
    /// The implementation of a `partial def` whose value, applied to all its arguments (the `u8`), is a parser
    /// function (`partial_app`).
    Partial(Name, u8),
}

/// The primitives: Lean's parser combinators (`P...`), the `ParserFn`s parsers are made of (`F...`), and the
/// operations on data whose definitions are implemented natively in Lean too.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(serde::Serialize, serde::Deserialize)]
pub enum Prim {
    AndThen,
    OrElse,
    Node,
    TrailingNodeAux,
    Error,
    ErrorAtSavedPos,
    CheckPrec,
    CheckLhsPrec,
    SetLhsPrec,
    IncQuotDepth,
    DecQuotDepth,
    SuppressInsideQuot,
    Atomic,
    Recover,
    OptionalNoAntiquot,
    Lookahead,
    NotFollowedBy,
    ManyNoAntiquot,
    Many1NoAntiquot,
    Many1Unbox,
    SepByNoAntiquot,
    SepBy1NoAntiquot,
    SymbolNoAntiquot,
    NonReservedSymbolNoAntiquot,
    UnicodeSymbolNoAntiquot,
    TokenWithAntiquot,
    NumLit,
    ScientificLit,
    StrLit,
    CharLit,
    NameLit,
    HexnumNoAntiquot,
    IdentNoAntiquot,
    RawIdentNoAntiquot,
    IdentEq,
    HygieneInfoNoAntiquot,
    CheckWsBefore,
    CheckNoWsBefore,
    CheckLinebreakBefore,
    CheckColEq,
    CheckColGe,
    CheckColGt,
    CheckLineEq,
    CheckNoImmediateColon,
    WithPosition,
    WithPositionAfterLinebreak,
    WithoutPosition,
    WithForbidden,
    WithoutForbidden,
    Eoi,
    CategoryParser,
    WithCache,
    WithResetCache,
    SetExpected,
    PushNone,
    WithAntiquot,
    WithAntiquotAcceptLhs,
    WithoutInfo,
    WithAntiquotSuffixSplice,
    Skip,
    DocCommentOpen,
    CommentBody,
    VersoCommentBody,
    Pp(super::engine::PpOp),
    PpWrap(super::engine::PpOp),
    SepByIndent(bool),
    LeadingNode,
    TrailingNode,
    /// Combinators that only change the options or debugging output, which the parse does not read: the
    /// parser argument itself (the last).
    Identity,
    FieldIdxFn,
    WithForbiddens,
    WithOpen,
    WithOpenDecl,
    ParserOfStack,
    WithoutVerso,
    /// Shomei: Mathlib's `Superscript.scriptParser`.
    ScriptParser,
    /// Shomei: a parser function of Mathlib's cross-reference attributes, by its place in [`ID_TOKENS`].
    IdTokenFn(u8),
    WithSetOption(bool),
    AndThenFn,
    TakeUntilFn,
    TakeWhileFn,
    ChFn,
    RawFn,
    FinishCommentBlock,
    CheckStackTopFn,
    InterpolatedStrFn,
    IfVerso,
    IfVersoModuleDocs,
    IfVersoFn,
    IfVersoModuleDocsFn,
    CharOfNat,
    TrimAscii,
    SliceCopy,
    CharDecEq,
    NameStr,
    NameNum,
    NameAppend,
    NameToString,
    NameBeq,
    StringAppend,
    StringDecEq,
    NatSucc,
    NatAdd,
    NatSub,
    NatMul,
    NatBeq,
    NatBle,
    NatDecEq,
    NatDecLt,
    NatDecLe,
}

fn prim_table(n: &mut Names) -> FxHashMap<Name, (Prim, usize)> {
    use super::engine::PpOp;
    use Prim::*;
    let parser = [
        ("andthen", AndThen, 2),
        ("orelse", OrElse, 2),
        ("node", Node, 2),
        ("trailingNodeAux", TrailingNodeAux, 2),
        ("error", Error, 1),
        ("errorAtSavedPos", ErrorAtSavedPos, 2),
        ("checkPrec", CheckPrec, 1),
        ("checkLhsPrec", CheckLhsPrec, 1),
        ("setLhsPrec", SetLhsPrec, 1),
        ("incQuotDepth", IncQuotDepth, 1),
        ("decQuotDepth", DecQuotDepth, 1),
        ("suppressInsideQuot", SuppressInsideQuot, 1),
        ("atomic", Atomic, 1),
        ("recover", Recover, 2),
        ("optionalNoAntiquot", OptionalNoAntiquot, 1),
        ("lookahead", Lookahead, 1),
        ("notFollowedBy", NotFollowedBy, 2),
        ("manyNoAntiquot", ManyNoAntiquot, 1),
        ("many1NoAntiquot", Many1NoAntiquot, 1),
        ("many1Unbox", Many1Unbox, 1),
        ("sepByNoAntiquot", SepByNoAntiquot, 3),
        ("sepBy1NoAntiquot", SepBy1NoAntiquot, 3),
        ("symbolNoAntiquot", SymbolNoAntiquot, 1),
        ("nonReservedSymbolNoAntiquot", NonReservedSymbolNoAntiquot, 2),
        ("unicodeSymbolNoAntiquot", UnicodeSymbolNoAntiquot, 3),
        ("tokenWithAntiquot", TokenWithAntiquot, 1),
        ("numLitNoAntiquot", NumLit, 0),
        ("scientificLitNoAntiquot", ScientificLit, 0),
        ("strLitNoAntiquot", StrLit, 0),
        ("charLitNoAntiquot", CharLit, 0),
        ("nameLitNoAntiquot", NameLit, 0),
        ("hexnumNoAntiquot", HexnumNoAntiquot, 0),
        ("identNoAntiquot", IdentNoAntiquot, 0),
        ("rawIdentNoAntiquot", RawIdentNoAntiquot, 0),
        ("identEq", IdentEq, 1),
        ("hygieneInfoNoAntiquot", HygieneInfoNoAntiquot, 0),
        ("checkWsBefore", CheckWsBefore, 1),
        ("checkNoWsBefore", CheckNoWsBefore, 1),
        ("checkLinebreakBefore", CheckLinebreakBefore, 1),
        ("checkColEq", CheckColEq, 1),
        ("checkColGe", CheckColGe, 1),
        ("checkColGt", CheckColGt, 1),
        ("checkLineEq", CheckLineEq, 1),
        ("checkNoImmediateColon", CheckNoImmediateColon, 0),
        ("withPosition", WithPosition, 1),
        ("withPositionAfterLinebreak", WithPositionAfterLinebreak, 1),
        ("withoutPosition", WithoutPosition, 1),
        ("withForbidden", WithForbidden, 2),
        ("withoutForbidden", WithoutForbidden, 1),
        ("eoi", Eoi, 0),
        ("categoryParser", CategoryParser, 2),
        ("withCache", WithCache, 2),
        ("withResetCache", WithResetCache, 1),
        ("setExpected", SetExpected, 2),
        ("pushNone", PushNone, 0),
        ("withAntiquot", WithAntiquot, 2),
        ("withAntiquotAcceptLhs", WithAntiquotAcceptLhs, 2),
        ("withoutInfo", WithoutInfo, 1),
        ("withAntiquotSuffixSplice", WithAntiquotSuffixSplice, 3),
        ("skip", Skip, 0),
        ("ppHardSpace", Pp(PpOp::HardSpace), 0),
        ("ppSpace", Pp(PpOp::Space), 0),
        ("ppLine", Pp(PpOp::Line), 0),
        ("ppAllowUngrouped", Pp(PpOp::AllowUngrouped), 0),
        ("ppHardLineUnlessUngrouped", Pp(PpOp::HardLineUnlessUngrouped), 0),
        ("ppRealFill", PpWrap(PpOp::RealFill), 1),
        ("ppRealGroup", PpWrap(PpOp::RealGroup), 1),
        ("ppIndent", PpWrap(PpOp::Indent), 1),
        ("ppDedent", PpWrap(PpOp::Dedent), 1),
        ("ppDedentIfGrouped", PpWrap(PpOp::DedentIfGrouped), 1),
        ("leadingNode", LeadingNode, 3),
        ("trailingNode", TrailingNode, 4),
        ("sepByIndent", SepByIndent(false), 4),
        ("sepBy1Indent", SepByIndent(true), 4),
        ("Command.docCommentOpen", DocCommentOpen, 1),
        ("Command.commentBody", CommentBody, 0),
        ("Command.versoCommentBody", VersoCommentBody, 0),
        ("evalInsideQuot", Identity, 2),
        ("dbgTraceState", Identity, 2),
        ("withSetOption", WithSetOption(false), 1),
        ("withSetOptionValue", WithSetOption(true), 1),
        ("fieldIdxFn", FieldIdxFn, 0),
        ("withForbiddens", WithForbiddens, 3),
        ("withOpen", WithOpen, 1),
        ("parserOfStack", ParserOfStack, 2),
        ("withOpenDecl", WithOpenDecl, 1),
        ("andthenFn", AndThenFn, 2),
        ("takeUntilFn", TakeUntilFn, 1),
        ("takeWhileFn", TakeWhileFn, 1),
        ("chFn", ChFn, 2),
        ("rawFn", RawFn, 2),
        ("finishCommentBlock", FinishCommentBlock, 2),
        ("checkStackTopFn", CheckStackTopFn, 2),
        ("interpolatedStrFn", InterpolatedStrFn, 1),
    ];
    let data = [
        ("Lean.Doc.Parser.withoutVersoSyntax", WithoutVerso, 1),
        ("Mathlib.Tactic.Superscript.scriptParser", ScriptParser, 6),
        ("Mathlib.CrossRef.stacksTagFn", IdTokenFn(0), 0),
        ("Mathlib.CrossRef.wikidataIdFn", IdTokenFn(1), 0),
        ("Mathlib.CrossRef.lmfdbIdFn", IdTokenFn(2), 0),
        ("Mathlib.CrossRef.pibaseIdFn", IdTokenFn(3), 0),
        ("Mathlib.CrossRef.dlmfIdFn", IdTokenFn(4), 0),
        ("Mathlib.CrossRef.oeisIdFn", IdTokenFn(5), 0),
        ("Lean.Doc.Parser.ifVerso", IfVerso, 2),
        ("Lean.Doc.Parser.ifVersoModuleDocs", IfVersoModuleDocs, 2),
        ("Lean.Doc.Parser.ifVersoFn", IfVersoFn, 2),
        ("Lean.Doc.Parser.ifVersoModuleDocsFn", IfVersoModuleDocsFn, 2),
        ("Char.ofNat", CharOfNat, 1),
        ("String.trimAscii", TrimAscii, 1),
        ("String.Slice.copy", SliceCopy, 1),
        ("instDecidableEqChar", CharDecEq, 2),
        ("Lean.Name.str", NameStr, 2),
        ("Lean.Name.num", NameNum, 2),
        ("Lean.Name.append", NameAppend, 2),
        ("Lean.Name.toString", NameToString, 2),
        ("Lean.Name.beq", NameBeq, 2),
        ("String.append", StringAppend, 2),
        ("String.decEq", StringDecEq, 2),
        ("Nat.succ", NatSucc, 1),
        ("Nat.add", NatAdd, 2),
        ("Nat.sub", NatSub, 2),
        ("Nat.mul", NatMul, 2),
        ("Nat.beq", NatBeq, 2),
        ("Nat.ble", NatBle, 2),
        ("Nat.decEq", NatDecEq, 2),
        ("Nat.decLt", NatDecLt, 2),
        ("Nat.decLe", NatDecLe, 2),
    ];
    let mut t = FxHashMap::default();
    for (s, p, a) in parser {
        t.insert(n.of(&format!("Lean.Parser.{s}")), (p, a));
    }
    for (s, p, a) in data {
        t.insert(n.of(s), (p, a));
    }
    t
}

type R<T> = Result<T, String>;

/// Names the evaluator itself reads.
struct Known {
    anon: Name,
    parser: Name,
    trailing_parser: Name,
    parser_fn: Name,
    parser_mk: Name,
    bool_true: Name,
    bool_false: Name,
    decidable_intro: Name,
    nat_zero: Name,
    nat_succ: Name,
    list_nil: Name,
    list_cons: Name,
    unsafe_rec: u32,
    antiquot: Antiquot,
}

pub struct Eval<'a, 'b> {
    pub src: &'a mut Src<'b>,
    pub g: &'a mut Graph,
    pub k: &'a Kinds,
    prims: &'a FxHashMap<Name, (Prim, usize)>,
    kn: &'a Known,
    consts: &'a mut crate::shared::LaneMap<Name, V>,
    /// The file's text, for the substrings of syntax values.
    pub text: Arc<str>,
    /// The parser declarations being evaluated, innermost last.
    stack: Vec<Name>,
    /// The other declarations being unfolded, innermost last.
    trail: Vec<Name>,
    /// The applications of `partial def` implementations being evaluated, innermost last, each with the node of the
    /// parser function it defines.
    partials: Vec<(Name, Vec<Th>, Pid)>,
    /// The parser declarations that could not be read, with the reason.
    pub failures: Vec<(Name, String)>,
    empty_env: Arc<Vec<Th>>,
}

/// Immutable builtin names shared by parser compilation and command predicates.
struct Builtins {
    prims: FxHashMap<Name, (Prim, usize)>,
    known: Known,
}

impl Builtins {
    fn new(names: &mut Names) -> Self {
        let prims = prim_table(names);
        let known = Known {
            anon: names.of("Lean.Name.anonymous"),
            parser: names.of("Lean.Parser.Parser"),
            trailing_parser: names.of("Lean.Parser.TrailingParser"),
            parser_fn: names.of("Lean.Parser.ParserFn"),
            parser_mk: names.of("Lean.Parser.Parser.mk"),
            bool_true: names.of("Bool.true"),
            bool_false: names.of("Bool.false"),
            decidable_intro: names.of("Decidable.intro"),
            nat_zero: names.of("Nat.zero"),
            nat_succ: names.of("Nat.succ"),
            list_nil: names.of("List.nil"),
            list_cons: names.of("List.cons"),
            unsafe_rec: names.sym("_unsafe_rec"),
            antiquot: Antiquot::TakeLongest,
        };
        Self { prims, known }
    }
}

/// Shomei: the identifiers of Mathlib's cross-reference attributes: whether `.` and `_` are part of one, and the
/// node kind.
const ID_TOKENS: [(bool, &str); 6] = [
    (false, "stacksTag"),
    (false, "wikidataId"),
    (true, "lmfdbId"),
    (false, "pibaseId"),
    (true, "dlmfId"),
    (false, "oeisId"),
];

/// Evaluated constants are local to the evaluator; builtin names are shared across commands.
#[derive(Default)]
pub struct Memo {
    consts: crate::shared::LaneMap<Name, V>,
    builtins: Arc<OnceLock<Builtins>>,
}

impl Memo {
    pub(super) fn fresh(&self) -> Self {
        Self { consts: crate::shared::LaneMap::default(), builtins: self.builtins.clone() }
    }
    pub(super) fn layer_for_lane(&mut self) {
        self.consts.layer_for_lane();
    }
    /// Forget the value of the constant `n`, which left the environment.
    pub(super) fn forget(&mut self, n: &Name) {
        self.consts.remove_own(n);
    }
}

impl<'a, 'b> Eval<'a, 'b> {
    pub fn new(src: &'a mut Src<'b>, g: &'a mut Graph, k: &'a Kinds, memo: &'a mut Memo) -> Eval<'a, 'b> {
        let builtins = memo.builtins.get_or_init(|| Builtins::new(src.names_mut()));
        Eval { src, g, k, prims: &builtins.prims, kn: &builtins.known, consts: &mut memo.consts, stack: Vec::new(), trail: Vec::new(), partials: Vec::new(), failures: Vec::new(), text: "".into(), empty_env: Arc::new(Vec::new()) }
    }

    fn val(v: V) -> Th {
        Arc::new(Mutex::new(Thunk::Val(v)))
    }
    fn lazy(env: &Arc<Vec<Th>>, e: Expr) -> Th {
        Arc::new(Mutex::new(Thunk::Lazy(env.clone(), e)))
    }

    fn force(&mut self, t: &Th) -> R<V> {
        if let Thunk::Val(v) = &*t.lock().unwrap() {
            return Ok(v.clone());
        }
        let st = std::mem::replace(&mut *t.lock().unwrap(), Thunk::Busy);
        let v = match st {
            Thunk::Val(v) => v,
            Thunk::Lazy(env, e) => self.eval(&env, e)?,
            Thunk::Busy => return Err("cyclic value".into()),
        };
        *t.lock().unwrap() = Thunk::Val(v.clone());
        Ok(v)
    }

    pub fn eval(&mut self, env: &Arc<Vec<Th>>, e: Expr) -> R<V> {
        match self.src.ex().get(e) {
            E::BVar(i) => {
                let t = env.get(env.len().wrapping_sub(1 + i as usize)).ok_or("loose bound variable")?.clone();
                self.force(&t)
            }
            E::Const(n, _) => self.constant(n),
            E::App(..) => {
                let mut args: smallvec::SmallVec<[Expr; 8]> = smallvec::SmallVec::new();
                let mut f = e;
                while let E::App(g, a) = self.src.ex().get(f) {
                    args.push(a);
                    f = g;
                }
                args.reverse();
                // A function of parsers (not one of the combinators we have) whose parser we cannot read, its
                // function being one of its own or its definition beyond our evaluator, runs in Lean; with other
                // arguments, an application around it does.
                if self.src.runs_lean()
                    && let E::Const(c, _) = self.src.ex().get(f)
                    && !self.prims.contains_key(&c)
                    && self.parser_fn_arity(c) == Some(args.len())
                {
                    let r = self.apply_all(env, f, &args);
                    let own = match &r {
                        Err(_) => true,
                        Ok(v) => self.has_own_fn(v)?,
                    };
                    if own && let Some(v) = self.lean_app(env, c, &args)? {
                        return Ok(v);
                    }
                    return r;
                }
                self.apply_all(env, f, &args)
            }
            E::Lam(..) => Ok(V::Clo(env.clone(), e)),
            E::Let(_, _, val, body, _) => {
                let mut env2 = (**env).clone();
                env2.push(Self::lazy(env, val));
                self.eval(&Arc::new(env2), body)
            }
            E::Nat(k) => Ok(V::Nat(k)),
            E::BigNat(_) => Err("big literal".into()),
            E::Str(i) => Ok(V::Str(self.src.ex().str_lit(i).to_string().into())),
            E::Proj(_, i, s) => {
                let i = i.small().ok_or("invalid projection index")?;
                let v = self.eval(env, s)?;
                self.proj(v, i)
            }
            E::MData(_, b) => self.eval(env, b),
            E::Sort(_) | E::Pi(..) => Ok(V::Erased),
            E::FVar(_) | E::MVar(_) => Err("free variable".into()),
        }
    }

    fn apply_all(&mut self, env: &Arc<Vec<Th>>, f: Expr, args: &[Expr]) -> R<V> {
        let v = self.eval(env, f)?;
        if args.is_empty() || matches!(v, V::Erased) {
            return Ok(v);
        }
        let mut thunks: smallvec::SmallVec<[Th; 8]> = smallvec::SmallVec::with_capacity(args.len());
        for &a in args {
            thunks.push(self.arg(env, a)?);
        }
        self.apply_many(v, &thunks)
    }

    fn apply_many(&mut self, mut f: V, args: &[Th]) -> R<V> {
        let mut pos = 0;
        while pos < args.len() {
            match f {
                V::Erased => return Ok(V::Erased),
                V::Clo(mut env, mut lam) => {
                    let start = pos;
                    while pos < args.len() && let E::Lam(_, _, _, body) = self.src.ex().get(lam) {
                        lam = body;
                        pos += 1;
                    }
                    Arc::make_mut(&mut env).extend_from_slice(&args[start..pos]);
                    f = self.eval(&env, lam)?;
                }
                V::App(h, mut cur) => match h {
                    Head::Ctor(_) => {
                        Arc::make_mut(&mut cur).extend_from_slice(&args[pos..]);
                        return Ok(V::App(h, cur));
                    }
                    Head::Prim(p, arity) => {
                        let need = (arity as usize).saturating_sub(cur.len());
                        let take = need.min(args.len() - pos);
                        Arc::make_mut(&mut cur).extend_from_slice(&args[pos..pos + take]);
                        pos += take;
                        if cur.len() == arity as usize {
                            let vec = Arc::try_unwrap(cur).unwrap_or_else(|r| (*r).clone());
                            f = self.prim(p, vec)?;
                        } else {
                            return Ok(V::App(h, cur));
                        }
                    }
                    Head::Partial(imp, k) => {
                        let need = (k as usize).saturating_sub(cur.len());
                        let take = need.min(args.len() - pos);
                        Arc::make_mut(&mut cur).extend_from_slice(&args[pos..pos + take]);
                        pos += take;
                        if cur.len() == k as usize {
                            let value = self.src.env_get(imp).and_then(|c| c.ready_value()).ok_or("partial def without a value")?;
                            let vec = Arc::try_unwrap(cur).unwrap_or_else(|r| (*r).clone());
                            f = self.partial_app(imp, value, vec)?;
                        } else {
                            return Ok(V::App(h, cur));
                        }
                    }
                    Head::Rec(r) => {
                        let mut vec = Arc::try_unwrap(cur).unwrap_or_else(|r| (*r).clone());
                        vec.extend_from_slice(&args[pos..]);
                        return self.recursor(r, vec);
                    }
                },
                _ => return Err("application of a non-function".into()),
            }
        }
        Ok(f)
    }

    /// The thunk of argument `a`: a variable's own, which keeps an argument the same value across calls
    /// (`partial_app`), or a new one.
    fn arg(&self, env: &Arc<Vec<Th>>, a: Expr) -> R<Th> {
        match self.src.ex().get(a) {
            E::BVar(i) => Ok(env.get(env.len().wrapping_sub(1 + i as usize)).ok_or("loose bound variable")?.clone()),
            _ => Ok(Self::lazy(env, a)),
        }
    }

    /// The number of arguments of `c` when it is a function to parsers.
    fn parser_fn_arity(&self, c: Name) -> Option<usize> {
        let ci = self.src.env_get(c)?;
        if !matches!(ci.kind, Kind::Def { .. }) {
            return None;
        }
        let mut t = ci.ty;
        let mut n = 0;
        while let E::Pi(_, _, _, b) = self.src.ex().get(t) {
            t = b;
            n += 1;
        }
        match self.src.ex().get(t) {
            E::Const(r, _) if n > 0 && (r == self.kn.parser || r == self.kn.trailing_parser) => Some(n),
            _ => None,
        }
    }

    /// Whether `v` is a parser structure around a function of its own.
    fn has_own_fn(&mut self, v: &V) -> R<bool> {
        match v {
            V::App(Head::Ctor(c), args) if *c == self.kn.parser_mk && args.len() == 2 => Ok(!matches!(self.force(&args[1])?, V::Fn(_))),
            _ => Ok(false),
        }
    }

    /// The parser written in Lean `c` applied to `args`, when they are all parsers.
    fn lean_app(&mut self, env: &Arc<Vec<Th>>, c: Name, args: &[Expr]) -> R<Option<V>> {
        let mut ps = Vec::new();
        for &a in args {
            let v = self.eval(env, a)?;
            match self.to_parser(v) {
                Ok(p) => ps.push(p),
                Err(_) => return Ok(None),
            }
        }
        self.lean_parser(c, ps).map(|p| Some(V::P(p)))
    }

    /// The node of the parser written in Lean `c` applied to `ps`, made once.
    pub(super) fn lean_parser(&mut self, c: Name, ps: Vec<Pid>) -> R<Pid> {
        self.lean_application(LeanParser::Declaration(c), ps)
    }

    pub(super) fn lean_application(&mut self, parser: LeanParser, ps: Vec<Pid>) -> R<Pid> {
        let key = (parser, ps);
        if let Some(p) = self.g.lean_app_get(&key) {
            return Ok(p);
        }
        let (h, info) = self.src.lean_eval(parser, &key.1, self.g)
            .map_err(|e| format!("Lean parser {}: {e}", self.src.names().display(parser.name())))?;
        let p = self.g.add(P::Lean(h, parser.name(), Arc::new(info)));
        self.g.lean_app_insert(key, p);
        Ok(p)
    }

    fn proj(&mut self, v: V, i: u32) -> R<V> {
        match v {
            V::App(Head::Ctor(c), args) => {
                let np = match &self.src.env_get(c).ok_or("unknown constructor")?.kind {
                    Kind::Ctor { nparams, .. } => *nparams as usize,
                    _ => return Err(format!("projection {i} of {} (under {:?})", self.src.names().display(c), self.trail.iter().rev().take(4).map(|n| self.src.names().display(*n)).collect::<Vec<_>>())),
                };
                let t = args.get(np + i as usize).ok_or("projection of a partial constructor")?.clone();
                self.force(&t)
            }
            V::Erased => Ok(V::Erased),
            V::P(p) => Ok(if i == 0 { V::PInfo(p) } else { V::Fn(p) }),
            _ => Err("projection of a non-structure".into()),
        }
    }

    /// The value of the constant `n`.
    pub(super) fn constant_of(&mut self, n: Name) -> R<V> {
        self.constant(n)
    }

    fn constant(&mut self, n: Name) -> R<V> {
        if let Some(v) = self.consts.get(&n) {
            return Ok(v.clone());
        }
        if let Some(&(p, arity)) = self.prims.get(&n) {
            let v = V::App(Head::Prim(p, arity as u8), self.empty_env.clone());
            return if arity == 0 { self.prim(p, Vec::new()) } else { Ok(v) };
        }
        if n == self.kn.anon {
            return Ok(V::Name(Name::ANON));
        }
        enum Of {
            Ctor,
            Rec,
            Erased,
            Def(Expr, bool),
            /// The implementation of a `partial def` to parser functions: its name, value and number of parameters.
            Partial(Name, Expr, u8),
            Opaque,
        }
        let c = self.src.env_get(n).ok_or_else(|| format!("unknown constant {}", self.src.names().display(n)))?;
        let of = match &c.kind {
            Kind::Ctor { .. } => Of::Ctor,
            Kind::Rec { .. } => Of::Rec,
            Kind::Induct { .. } | Kind::Thm { .. } | Kind::Axiom | Kind::Quot(_) => Of::Erased,
            Kind::Def { value, partial: true, .. } if let Some(k) = self.parser_fn_params(c.ty) => Of::Partial(n, *value, k),
            Kind::Def { value, .. } => Of::Def(*value, matches!(self.src.ex().get(c.ty), E::Const(t, _) if t == self.kn.parser || t == self.kn.trailing_parser)),
            Kind::Opaque { .. } => Of::Opaque,
        };
        // A `partial def`'s implementation is its `_unsafe_rec` declaration.
        let of = match of {
            Of::Opaque => {
                let imp = self.src.names_mut().mk(n, Part::Str(self.kn.unsafe_rec));
                let Some(c) = self.src.env_get(imp) else { return Err(format!("opaque {}", self.src.names().display(n))) };
                let Some(value) = c.ready_value() else { return Err(format!("opaque {}", self.src.names().display(n))) };
                match self.parser_fn_params(c.ty) {
                    Some(k) => Of::Partial(imp, value, k),
                    None => Of::Def(value, false),
                }
            }
            of => of,
        };
        let v = match of {
            Of::Ctor => {
                if n == self.kn.nat_zero {
                    V::Nat(0)
                } else {
                    V::App(Head::Ctor(n), self.empty_env.clone())
                }
            }
            Of::Rec => V::App(Head::Rec(n), self.empty_env.clone()),
            Of::Erased => V::Erased,
            Of::Def(value, is_parser) => {
                if is_parser {
                    return self.parser_const(n, value);
                }
                self.trail.push(n);
                let empty = self.empty_env.clone();
                let v = self.eval(&empty, value);
                self.trail.pop();
                v.map_err(|e| if e.contains(" in ") { e } else { format!("{e} in {}", self.src.names().display(n)) })?
            }
            Of::Partial(imp, value, 0) => self.partial_app(imp, value, Vec::new())?,
            Of::Partial(imp, _, k) => V::App(Head::Partial(imp, k), self.empty_env.clone()),
            Of::Opaque => unreachable!(),
        };
        self.consts.insert(n, v.clone());
        Ok(v)
    }

    /// A parser declaration: a node that refers to its definition, so that the definition may refer to it.
    fn parser_const(&mut self, n: Name, value: Expr) -> R<V> {
        let hole = self.g.add(P::Hole(n));
        self.g.decl_node_insert(hole, n);
        self.consts.insert(n, V::P(hole));
        self.stack.push(n);
        let empty = self.empty_env.clone();
        let r = self.eval(&empty, value).and_then(|v| self.to_parser(v));
        self.stack.pop();
        // A parser we cannot read, its function being one of its own or its definition beyond our evaluator,
        // runs in Lean.
        let r = match r {
            Err(e) if self.src.runs_lean() => self.lean_parser(n, Vec::new()).map_err(|l| format!("{e}; in Lean: {l}")),
            r => r,
        };
        match r {
            Ok(p) => self.g.set(hole, P::Alias(p)),
            Err(e) => {
                self.failures.push((n, e));
                self.g.set(hole, P::Unsupported(n));
            }
        }
        Ok(V::P(hole))
    }

    pub fn apply(&mut self, f: V, a: Th) -> R<V> {
        match f {
            V::Clo(env, lam) => {
                let E::Lam(_, _, _, body) = self.src.ex().get(lam) else { unreachable!() };
                let mut env2 = (*env).clone();
                env2.push(a);
                self.eval(&Arc::new(env2), body)
            }
            V::App(h, args) => {
                let mut args = (*args).clone();
                args.push(a);
                match h {
                    Head::Prim(p, arity) => {
                        if args.len() == arity as usize { self.prim(p, args) } else { Ok(V::App(h, Arc::new(args))) }
                    }
                    Head::Rec(r) => self.recursor(r, args),
                    Head::Partial(imp, k) => {
                        if args.len() == k as usize {
                            let value = self.src.env_get(imp).and_then(|c| c.ready_value()).ok_or("partial def without a value")?;
                            self.partial_app(imp, value, args)
                        } else {
                            Ok(V::App(h, Arc::new(args)))
                        }
                    }
                    Head::Ctor(_) => Ok(V::App(h, Arc::new(args))),
                }
            }
            V::Erased => Ok(V::Erased),
            _ => Err("application of a non-function".into()),
        }
    }

    /// The number of parameters of a function of type `ty` to parser functions (`ParserFn`, a function itself).
    fn parser_fn_params(&self, mut ty: Expr) -> Option<u8> {
        let mut n = 0u8;
        while let E::Pi(_, _, _, b) = self.src.ex().get(ty) {
            ty = b;
            n = n.checked_add(1)?;
        }
        matches!(self.src.ex().get(ty), E::Const(t, _) if t == self.kn.parser_fn).then_some(n)
    }

    /// `partial def` implementation `imp`, whose value is a parser function, applied to all its arguments `args`. In
    /// Lean the parser function is a closure that calls `imp` again only when it runs, so a definition may refer to
    /// itself through it (`Lake.Toml.recNodeFn`). Here the application under the same arguments while it is being
    /// evaluated is the node of the parser function it defines, as a parser declaration is to its own definition.
    fn partial_app(&mut self, imp: Name, value: Expr, args: Vec<Th>) -> R<V> {
        let same = |a: &[Th]| a.len() == args.len() && a.iter().zip(&args).all(|(x, y)| Arc::ptr_eq(x, y));
        if let Some(&(_, _, hole)) = self.partials.iter().rev().find(|(n, a, _)| *n == imp && same(a)) {
            return Ok(V::Fn(hole));
        }
        let hole = self.g.add(P::Hole(imp));
        self.partials.push((imp, args.clone(), hole));
        self.trail.push(imp);
        let r = (|| {
            let empty = self.empty_env.clone();
            let f = self.eval(&empty, value)?;
            self.apply_many(f, &args)
        })();
        self.trail.pop();
        self.partials.pop();
        match r {
            Ok(V::Fn(p)) => {
                self.g.set(hole, P::Alias(p));
                Ok(V::Fn(hole))
            }
            // A function of its own, or a failure: no parser function refers to the node it would have defined.
            r => {
                self.g.set(hole, P::Unsupported(imp));
                r
            }
        }
    }

    fn recursor(&mut self, r: Name, args: Vec<Th>) -> R<V> {
        let Kind::Rec { nparams, nindices, nmotives, nminors, rules, k, .. } = &self.src.env_get(r).unwrap().kind else { unreachable!() };
        let (np, nmot, nmin) = (*nparams as usize, *nmotives as usize, *nminors as usize);
        let major = np + nmot + nmin + *nindices as usize;
        if args.len() <= major {
            return Ok(V::App(Head::Rec(r), Arc::new(args)));
        }
        let (rules, k) = (rules.clone(), *k);
        let value = self.force(&args[major])?;
        // A K recursor (such as Eq.rec) has a unique fieldless constructor.
        // Transport through an erased proof uses its rule without inspecting the proof.
        let (ctor, fields) = match (value, rules.as_slice()) {
            (V::Erased, [rule]) if k && rule.nfields == 0 => (rule.ctor, Vec::new()),
            (value, _) => self.ctor_view(value).map_err(|e| format!("{e} in {}", self.src.names().display(r)))?,
        };
        let rule = rules.iter().find(|rl| rl.ctor == ctor).ok_or("no recursor rule")?;
        let empty = self.empty_env.clone();
        let v = self.eval(&empty, rule.rhs)?;
        let nf = rule.nfields as usize;
        let mut all: smallvec::SmallVec<[Th; 12]> = smallvec::SmallVec::with_capacity(np + nmot + nmin + nf + args.len().saturating_sub(major + 1));
        all.extend(args[..np + nmot + nmin].iter().cloned());
        all.extend(fields[fields.len() - nf..].iter().cloned());
        all.extend(args[major + 1..].iter().cloned());
        self.apply_many(v, &all)
    }

    /// A value as a constructor application.
    fn ctor_view(&mut self, value: V) -> R<(Name, Vec<Th>)> {
        match value {
            V::App(Head::Ctor(c), args) => Ok((c, (*args).clone())),
            V::Nat(0) => Ok((self.kn.nat_zero, Vec::new())),
            V::Nat(k) => Ok((self.kn.nat_succ, vec![Self::val(V::Nat(k - 1))])),
            V::Name(n) => {
                if n.is_anon() {
                    Ok((self.kn.anon, Vec::new()))
                } else {
                    let pre = Self::val(V::Name(self.src.names().prefix(n)));
                    match self.src.names().part(n) {
                        Part::Str(s) => {
                            let s = self.src.names().sym_str(s).to_string();
                            Ok((self.src.names_mut().of("Lean.Name.str"), vec![pre, Self::val(V::Str(s.into()))]))
                        }
                        Part::Num(k) => Ok((self.src.names_mut().of("Lean.Name.num"), vec![pre, Self::val(V::Nat(k))])),
                    }
                }
            }
            V::Stx(x) => Ok(self.stx_view(&x)),
            _ => Err("match on a value that is not a constructor".into()),
        }
    }

    /// A syntax tree as a `Syntax` constructor application.
    fn stx_view(&mut self, x: &Stx) -> (Name, Vec<Th>) {
        let src = self.text.clone();
        let ctor = |e: &mut Self, n: &str, args: Vec<V>| -> V { V::App(Head::Ctor(e.src.names_mut().of(n)), Arc::new(args.into_iter().map(Self::val).collect())) };
        let pos = |e: &mut Self, p: u32| ctor(e, "String.Pos.Raw.mk", vec![V::Nat(p as u64)]);
        let substr = |e: &mut Self, a: u32, b: u32| {
            let (pa, pb) = (pos(e, a), pos(e, b));
            ctor(e, "Substring.Raw.mk", vec![V::Str(src.clone()), pa, pb])
        };
        let info = |e: &mut Self, i: Info| match i {
            Info::None => ctor(e, "Lean.SourceInfo.none", vec![]),
            Info::Orig { lead, pos: p, trail, end } => {
                let args = vec![substr(e, lead, p), pos(e, p), substr(e, end, trail), pos(e, end)];
                ctor(e, "Lean.SourceInfo.original", args)
            }
            Info::Synth { pos: p, end, canonical } => {
                let args = vec![pos(e, p), pos(e, end), e.of_bool(canonical)];
                ctor(e, "Lean.SourceInfo.synthetic", args)
            }
        };
        let (n, args) = match x {
            Stx::Missing => ("Lean.Syntax.missing", vec![]),
            Stx::Atom(i, v) => ("Lean.Syntax.atom", vec![info(self, *i), V::Str(v.clone())]),
            Stx::Ident(i, (a, b), v, pre) => {
                let mut l = ctor(self, "List.nil", vec![V::Erased]);
                for p in pre.iter().rev() {
                    let p = match p {
                        crate::syntax::Pre::Namespace(ns) => ctor(self, "Lean.Syntax.Preresolved.namespace", vec![V::Name(*ns)]),
                        crate::syntax::Pre::Decl(n, fs) => {
                            let mut fl = ctor(self, "List.nil", vec![V::Erased]);
                            for f in fs.iter().rev() {
                                fl = ctor(self, "List.cons", vec![V::Erased, V::Str(f.clone()), fl]);
                            }
                            ctor(self, "Lean.Syntax.Preresolved.decl", vec![V::Name(*n), fl])
                        }
                    };
                    l = ctor(self, "List.cons", vec![V::Erased, p, l]);
                }
                ("Lean.Syntax.ident", vec![info(self, *i), substr(self, *a, *b), V::Name(*v), l])
            }
            Stx::Node(i, k, a) => {
                let mut l = ctor(self, "List.nil", vec![V::Erased]);
                for c in a.iter().rev() {
                    l = ctor(self, "List.cons", vec![V::Erased, V::Stx(c.clone()), l]);
                }
                let arr = ctor(self, "Array.mk", vec![V::Erased, l]);
                ("Lean.Syntax.node", vec![info(self, *i), V::Name(*k), arr])
            }
        };
        (self.src.names_mut().of(n), args.into_iter().map(Self::val).collect())
    }

    pub fn nat(&mut self, t: &Th) -> R<u64> {
        match self.force(t)? {
            V::Nat(k) => Ok(k),
            v => Err(format!("expected a natural number, got {}", self.show(&v))),
        }
    }
    pub fn str(&mut self, t: &Th) -> R<Arc<str>> {
        match self.force(t)? {
            V::Str(s) => Ok(s),
            v => Err(format!("expected a string, got {} (under {:?})", self.show(&v), self.trail.iter().rev().take(4).map(|n| self.src.names().display(*n)).collect::<Vec<_>>())),
        }
    }
    pub fn name(&mut self, t: &Th) -> R<Name> {
        match self.force(t)? {
            V::Name(n) => Ok(n),
            v => Err(format!("expected a name, got {}", self.show(&v))),
        }
    }
    pub fn bool(&mut self, t: &Th) -> R<bool> {
        match self.force(t)? {
            V::App(Head::Ctor(c), _) if c == self.kn.bool_true => Ok(true),
            V::App(Head::Ctor(c), _) if c == self.kn.bool_false => Ok(false),
            _ => Err("expected a boolean".into()),
        }
    }
    fn list(&mut self, t: &Th) -> R<Vec<Th>> {
        let mut out = Vec::new();
        let mut t = t.clone();
        loop {
            match self.force(&t)? {
                V::App(Head::Ctor(c), args) if c == self.kn.list_nil && args.len() == 1 => return Ok(out),
                V::App(Head::Ctor(c), args) if c == self.kn.list_cons && args.len() == 3 => {
                    out.push(args[1].clone());
                    t = args[2].clone();
                }
                _ => return Err("expected a list".into()),
            }
        }
    }
    /// A `ParserFn`: one of the primitives, or a parser's function.
    fn fnp(&mut self, t: &Th) -> R<Pid> {
        match self.force(t)? {
            V::Fn(p) => Ok(p),
            v => Err(format!("parser function {}", self.show(&v))),
        }
    }
    fn array(&mut self, t: &Th) -> R<Vec<Th>> {
        match self.force(t)? {
            V::App(Head::Ctor(_), args) if args.len() == 2 => self.list(&args[1]),
            v => Err(format!("expected an array, got {}", self.show(&v))),
        }
    }
    fn parser(&mut self, t: &Th) -> R<Pid> {
        let v = self.force(t)?;
        self.to_parser(v)
    }
    pub fn to_parser(&mut self, v: V) -> R<Pid> {
        match v {
            V::P(p) => Ok(p),
            // A parser structure built around one of the `ParserFn`s.
            V::App(Head::Ctor(c), args) if c == self.kn.parser_mk && args.len() == 2 => {
                let f = match self.force(&args[1])? {
                    V::Fn(p) => p,
                    f => return Err(format!("{OWN_FN} ({}{})", self.show(&f), self.trail.last().map_or(String::new(), |n| format!(", under {}", self.src.names().display(*n))))),
                };
                let info = match self.force(&args[0])? {
                    V::PInfo(q) if q == f => return Ok(f),
                    V::PInfo(q) => (*self.g.info(q)).clone(),
                    V::App(Head::Ctor(_), ia) if ia.len() == 3 => {
                        let nil = Self::val(V::App(Head::Ctor(self.kn.list_nil), Arc::new(vec![Self::val(V::Erased)])));
                        let ct = self.force(&ia[0])?;
                        let toks = self.apply(ct, nil)?;
                        let toks = self.list(&Self::val(toks))?;
                        let tokens = toks.iter().map(|t| Ok(crate::parse::tokens::TokenStr::new(&self.str(t)?))).collect::<R<Vec<_>>>()?;
                        let first = match self.force(&ia[2])? {
                            V::App(Head::Ctor(fc), fa) => {
                                let tks = |e: &mut Self, i: usize| -> R<Vec<crate::parse::tokens::TokenStr>> {
                                    e.list(&fa[i])?.iter().map(|t| Ok(crate::parse::tokens::TokenStr::new(&e.str(t)?))).collect()
                                };
                                match self.src.names().last_str(fc) {
                                    Some("epsilon") => First::Epsilon,
                                    Some("unknown") => First::Unknown,
                                    Some("tokens") => First::Tokens(tks(self, 0)?),
                                    Some("optTokens") => First::Opt(tks(self, 0)?),
                                    _ => return Err("first tokens".into()),
                                }
                            }
                            _ => return Err("first tokens".into()),
                        };
                        PInfo::new(first, tokens)
                    }
                    _ => return Err("parser info".into()),
                };
                Ok(self.g.add(P::Mk(f, Arc::new(info))))
            }
            _ => Err("expected a parser".into()),
        }
    }
    fn of_bool(&self, b: bool) -> V {
        V::App(Head::Ctor(if b { self.kn.bool_true } else { self.kn.bool_false }), Arc::new(Vec::new()))
    }
    /// A decision: `Decidable.intro` (`Decidable` is a structure of the Boolean and its reflection proof).
    fn decide(&self, b: bool) -> V {
        V::App(Head::Ctor(self.kn.decidable_intro), Arc::new(vec![Self::val(V::Erased), Self::val(self.of_bool(b)), Self::val(V::Erased)]))
    }

    /// The parser the definition of combinator `c` applied to `args` unfolds to.
    fn unfold(&mut self, c: &str, args: &[Th]) -> R<Pid> {
        let n = self.src.names_mut().of(c);
        let body = self.src.env_get(n).and_then(|c| c.ready_value()).ok_or_else(|| format!("the definition of {c}"))?;
        let mut f = self.eval(&Arc::new(Vec::new()), body)?;
        for x in args {
            f = self.apply(f, x.clone())?;
        }
        self.to_parser(f)
    }

    fn add(&mut self, p: P) -> R<V> {
        Ok(V::P(self.g.add(p)))
    }

    fn prim(&mut self, p: Prim, a: Vec<Th>) -> R<V> {
        use Prim::*;
        let k = self.k;
        Ok(match p {
            AndThen => {
                let (x, y) = (self.parser(&a[0])?, self.parser(&a[1])?);
                return self.add(P::AndThen(x, y));
            }
            OrElse => {
                let (x, y) = (self.parser(&a[0])?, self.parser(&a[1])?);
                return self.add(P::OrElse(x, y));
            }
            Node => {
                let (n, x) = (self.name(&a[0])?, self.parser(&a[1])?);
                return self.add(P::Node(n, x));
            }
            TrailingNodeAux => {
                let (n, x) = (self.name(&a[0])?, self.parser(&a[1])?);
                return self.add(P::TrailingNodeAux(n, x));
            }
            Error => {
                let m = self.str(&a[0])?;
                return self.add(P::Error(m));
            }
            ErrorAtSavedPos => {
                let (m, d) = (self.str(&a[0])?, self.bool(&a[1])?);
                return self.add(P::ErrorAtSavedPos(m, d));
            }
            CheckPrec | CheckLhsPrec | SetLhsPrec => {
                let n = self.nat(&a[0])? as u32;
                return self.add(match p {
                    CheckPrec => P::CheckPrec(n),
                    CheckLhsPrec => P::CheckLhsPrec(n),
                    _ => P::SetLhsPrec(n),
                });
            }
            IncQuotDepth | DecQuotDepth => {
                let x = self.parser(&a[0])?;
                return self.add(P::AddQuotDepth(if p == IncQuotDepth { 1 } else { -1 }, x));
            }
            SuppressInsideQuot | Atomic | OptionalNoAntiquot | Lookahead | ManyNoAntiquot | Many1NoAntiquot | Many1Unbox | TokenWithAntiquot | WithPosition | WithPositionAfterLinebreak | WithoutPosition | WithoutForbidden | WithResetCache | WithoutInfo => {
                let x = self.parser(&a[0])?;
                return self.add(match p {
                    SuppressInsideQuot => P::SuppressInsideQuot(x),
                    Atomic => P::Atomic(x),
                    OptionalNoAntiquot => P::OptionalNoAntiquot(x),
                    Lookahead => P::Lookahead(x),
                    ManyNoAntiquot => P::ManyNoAntiquot(x),
                    Many1NoAntiquot => P::Many1NoAntiquot(x),
                    Many1Unbox => P::Many1Unbox(x),
                    TokenWithAntiquot => P::TokenWithAntiquot(x),
                    WithPosition => P::WithPosition(x),
                    WithPositionAfterLinebreak => P::WithPositionAfterLinebreak(x),
                    WithoutPosition => P::WithoutPosition(x),
                    WithoutForbidden => P::WithoutForbidden(x),
                    WithResetCache => P::WithResetCache(x),
                    _ => P::WithoutInfo(x),
                });
            }
            Recover => {
                let (x, h) = (self.parser(&a[0])?, self.parser(&a[1])?);
                return self.add(P::Recover(x, h));
            }
            NotFollowedBy => {
                let (x, m) = (self.parser(&a[0])?, self.str(&a[1])?);
                return self.add(P::NotFollowedBy(x, m));
            }
            SepByNoAntiquot | SepBy1NoAntiquot => {
                let (x, sep, t) = (self.parser(&a[0])?, self.parser(&a[1])?, self.bool(&a[2])?);
                return self.add(P::SepByNoAntiquot { p: x, sep, trailing: t, one: p == SepBy1NoAntiquot });
            }
            SymbolNoAntiquot => {
                let s = self.str(&a[0])?;
                let id = self.g.add(P::SymbolNoAntiquot(s.trim_ascii().into()));
                self.g.symbol_insert(id, super::engine::Written { sym: s, ascii: None, preserve: false });
                V::P(id)
            }
            NonReservedSymbolNoAntiquot => {
                let (s, i) = (self.str(&a[0])?, self.bool(&a[1])?);
                let id = self.g.add(P::NonReservedSymbolNoAntiquot(s.trim_ascii().into(), i));
                self.g.symbol_insert(id, super::engine::Written { sym: s, ascii: None, preserve: false });
                V::P(id)
            }
            UnicodeSymbolNoAntiquot => {
                let (s, t, keep) = (self.str(&a[0])?, self.str(&a[1])?, self.bool(&a[2])?);
                let id = self.g.add(P::UnicodeSymbolNoAntiquot(Box::new((s.trim_ascii().into(), t.trim_ascii().into()))));
                self.g.symbol_insert(id, super::engine::Written { sym: s, ascii: Some(t), preserve: keep });
                V::P(id)
            }
            NumLit => return self.add(P::Lit(Box::new(super::engine::LitInfo { kind: k.num, key: "num".into(), desc: "numeral".into() }))),
            ScientificLit => return self.add(P::Lit(Box::new(super::engine::LitInfo { kind: k.scientific, key: "scientific".into(), desc: "scientific number".into() }))),
            StrLit => return self.add(P::Lit(Box::new(super::engine::LitInfo { kind: k.str, key: "str".into(), desc: "string literal".into() }))),
            CharLit => return self.add(P::Lit(Box::new(super::engine::LitInfo { kind: k.char, key: "char".into(), desc: "character literal".into() }))),
            NameLit => return self.add(P::Lit(Box::new(super::engine::LitInfo { kind: k.name, key: "name".into(), desc: "Name literal".into() }))),
            HexnumNoAntiquot => return self.add(P::HexnumNoAntiquot),
            IdentNoAntiquot => return self.add(P::IdentNoAntiquot),
            RawIdentNoAntiquot => return self.add(P::RawIdentNoAntiquot),
            IdentEq => {
                let n = self.name(&a[0])?;
                return self.add(P::IdentEq(n));
            }
            HygieneInfoNoAntiquot => {
                let k = self.src.names_mut().str(Name::ANON, "hygieneInfo");
                return self.add(P::HygieneInfoNoAntiquot(k));
            }
            CheckWsBefore | CheckNoWsBefore | CheckLinebreakBefore | CheckColEq | CheckColGe | CheckColGt | CheckLineEq => {
                let m = self.str(&a[0])?;
                return self.add(match p {
                    CheckWsBefore => P::CheckWsBefore(m),
                    CheckNoWsBefore => P::CheckNoWsBefore(m),
                    CheckLinebreakBefore => P::CheckLinebreakBefore(m),
                    CheckColEq => P::CheckColEq(m),
                    CheckColGe => P::CheckColGe(m),
                    CheckColGt => P::CheckColGt(m),
                    _ => P::CheckLineEq(m),
                });
            }
            CheckNoImmediateColon => return self.add(P::CheckNoImmediateColon),
            WithForbidden => {
                let (t, x) = (self.str(&a[0])?, self.parser(&a[1])?);
                return self.add(P::WithForbidden(t, x));
            }
            Eoi => return self.add(P::Eoi),
            CategoryParser => {
                let (c, prec) = (self.name(&a[0])?, self.nat(&a[1])? as u32);
                return self.add(P::Category(c, prec));
            }
            WithCache => {
                let (n, x) = (self.name(&a[0])?, self.parser(&a[1])?);
                return self.add(P::WithCache(n, x));
            }
            SetExpected => {
                let ex = self.list(&a[0])?;
                let ex: Vec<Arc<str>> = ex.iter().map(|t| self.str(t)).collect::<R<_>>()?;
                let x = self.parser(&a[1])?;
                return self.add(P::SetExpected(ex.into(), x));
            }
            PushNone => return self.add(P::PushNone),
            WithAntiquot | WithAntiquotAcceptLhs => {
                let (x, y) = (self.parser(&a[0])?, self.parser(&a[1])?);
                return self.add(P::WithAntiquot(x, y, if p == WithAntiquot { self.kn.antiquot } else { Antiquot::AcceptLhs }));
            }
            WithAntiquotSuffixSplice => {
                let (n, x, s) = (self.name(&a[0])?, self.parser(&a[1])?, self.parser(&a[2])?);
                return self.add(P::WithAntiquotSuffixSplice(n, x, s));
            }
            Skip => return self.add(P::Skip),
            Pp(op) => return self.add(P::Pp(op)),
            SepByIndent(one) => {
                // The parser its definition unfolds to, and its parsers for the formatter.
                let inner = self.unfold(if one { "Lean.Parser.sepBy1Indent" } else { "Lean.Parser.sepByIndent" }, &a)?;
                let (p, psep) = (self.parser(&a[0])?, self.parser(&a[2])?);
                return self.add(P::SepByIndent { inner, p, psep });
            }
            LeadingNode => {
                let inner = self.unfold("Lean.Parser.leadingNode", &a)?;
                let (kind, prec, p) = (self.name(&a[0])?, self.nat(&a[1])? as u32, self.parser(&a[2])?);
                return self.add(P::LeadingNode { kind, prec, p, inner });
            }
            TrailingNode => {
                let inner = self.unfold("Lean.Parser.trailingNode", &a)?;
                let (kind, prec, lhs_prec, p) = (self.name(&a[0])?, self.nat(&a[1])? as u32, self.nat(&a[2])? as u32, self.parser(&a[3])?);
                return self.add(P::TrailingNode { kind, prec, lhs_prec, p, inner });
            }
            PpWrap(op) => {
                let x = self.parser(&a[0])?;
                return self.add(P::PpWrap(op, x));
            }
            DocCommentOpen => {
                let s = self.str(&a[0])?;
                let id = self.g.add(P::DocCommentOpen(s.trim_ascii().into()));
                self.g.symbol_insert(id, super::engine::Written { sym: s, ascii: None, preserve: false });
                V::P(id)
            }
            CommentBody => {
                let inner = self.g.add(P::CommentBody);
                let kind = self.src.names_mut().of("Lean.Parser.Command.commentBody");
                return self.add(P::Node(kind, inner));
            }
            VersoCommentBody => {
                let verso_name = self.src.names_mut().of("Lean.Parser.Command.versoCommentBody");
                let mut kinds = Vec::new();
                let doc_kinds = self.src.names_mut().of("Lean.Doc.Parser.documentKinds");
                if let Ok(v) = self.constant(doc_kinds)
                    && let Ok(xs) = self.list(&Self::val(v))
                {
                    for x in xs {
                        if let Ok(k) = self.name(&x) {
                            kinds.push(k);
                        }
                    }
                }
                let fail_kind = self.src.names_mut().of("Lean.Doc.parseFailureKind");
                if let Ok(v) = self.constant(fail_kind)
                    && let Ok(k) = self.name(&Self::val(v))
                {
                    kinds.push(k);
                }
                kinds.push(verso_name);
                let info = PInfo { first: First::Unknown, tokens: Vec::new(), kinds };
                let fn_id = if self.src.runs_lean() {
                    self.lean_parser(verso_name, Vec::new()).unwrap_or_else(|_| {
                        let u = self.g.add(P::Unsupported(verso_name));
                        self.g.decl_node_insert(u, verso_name);
                        u
                    })
                } else {
                    // Shomei: the body of a Verso doc comment is markup for documentation, which Lean's own
                    // code parses.  It has no part in what a declaration means: here it is read as the text up
                    // to the end of the comment, under the kind of the Verso body.
                    let inner = self.g.add(P::CommentBody);
                    self.g.add(P::Node(verso_name, inner))
                };
                return self.add(P::Mk(fn_id, Arc::new(info)));
            }
            Identity => return self.force(a.last().unwrap()),
            FieldIdxFn => V::Fn(self.g.add(P::FieldIdxFn)),
            WithForbiddens => {
                let tks = self.array(&a[0])?;
                let tks: Vec<Arc<str>> = tks.iter().map(|t| self.str(t)).collect::<R<_>>()?;
                let x = self.parser(&a[1])?;
                return self.add(P::WithForbiddens(tks.into(), x));
            }
            ParserOfStack => {
                let (o, prec) = (self.nat(&a[0])?, self.nat(&a[1])?);
                return self.add(P::ParserOfStack(o as u32, prec as u32));
            }
            WithOpen | WithOpenDecl => {
                let x = self.parser(&a[0])?;
                return self.add(P::WithOpen(x, p == WithOpen));
            }
            WithoutVerso => {
                let x = self.parser(&a[0])?;
                return self.add(P::WithoutVerso(x));
            }
            IdTokenFn(which) => {
                let (dots, kind) = ID_TOKENS[which as usize];
                let kind = self.src.names_mut().of(kind);
                V::Fn(self.g.add(P::IdToken(dots, kind)))
            }
            ScriptParser => {
                // Shomei: `scriptParser m antiquotName errorMsg p many kind`, whose function is Mathlib's own
                // (`scriptFnNoAntiquot`): `node kind { info with the mapping's characters as tokens, fn :=
                // withAntiquotFn (mkAntiquot antiquotName `term (isPseudoKind := true)).fn script }`.  Which
                // of the two mappings `m` is shows in the message.
                let (antiquot_name, message) = (self.str(&a[1])?, self.str(&a[2])?);
                let sub = message.contains("subscript");
                let (inner, many, kind) = (self.parser(&a[3])?, self.bool(&a[4])?, self.name(&a[5])?);
                let script = self.g.add(P::Script(sub as u8 | (many as u8) << 1, inner));
                let mk_antiquot = self.src.names_mut().of("Lean.Parser.mkAntiquot");
                let term = self.src.names_mut().of("term");
                let f = self.constant(mk_antiquot)?;
                let args = [Self::val(V::Str(antiquot_name)), Self::val(V::Name(term)), Self::val(self.of_bool(true)), Self::val(self.of_bool(true))];
                let antiquot = self.apply_many(f, &args)?;
                let antiquot = self.to_parser(antiquot)?;
                let with = self.g.add(P::WithAntiquot(antiquot, script, Antiquot::AcceptLhs));
                let (special, _) = if sub { super::engine::SUBSCRIPT } else { super::engine::SUPERSCRIPT };
                let mut characters: Vec<String> = special.chars().map(String::from).collect();
                characters.sort();
                let tokens: Vec<super::tokens::TokenStr> =
                    std::iter::once("$".to_string()).chain(characters).map(|t| super::tokens::TokenStr::new(&t)).collect();
                let info = PInfo::new(First::Tokens(tokens.clone()), tokens);
                let mk = self.g.add(P::Mk(with, Arc::new(info)));
                return self.add(P::Node(kind, mk));
            }
            WithSetOption(value) => {
                let x = self.parser(&a[0])?;
                return self.add(P::WithSetOption(x, value));
            }
            AndThenFn => {
                let (x, y) = (self.fnp(&a[0])?, self.fnp(&a[1])?);
                V::Fn(self.g.add(P::AndThen(x, y)))
            }
            TakeUntilFn | TakeWhileFn => {
                let f = self.force(&a[0])?;
                let f = self.g.add_closure(f);
                V::Fn(self.g.add(if p == TakeUntilFn { P::TakeUntil(f) } else { P::TakeWhile(f) }))
            }
            ChFn => {
                let (c, t) = (self.nat(&a[0])?, self.bool(&a[1])?);
                V::Fn(self.g.add(P::Ch(char::from_u32(c as u32).ok_or("character")?, t)))
            }
            RawFn => {
                let (x, t) = (self.fnp(&a[0])?, self.bool(&a[1])?);
                V::Fn(self.g.add(P::Raw(x, t)))
            }
            FinishCommentBlock => {
                let (m, n) = (self.bool(&a[0])?, self.nat(&a[1])?);
                V::Fn(self.g.add(P::FinishCommentBlock(m, n as u32)))
            }
            CheckStackTopFn => {
                let f = self.force(&a[0])?;
                let f = self.g.add_closure(f);
                let m = self.str(&a[1])?;
                V::Fn(self.g.add(P::CheckStackTop(f, m)))
            }
            InterpolatedStrFn => {
                let x = self.fnp(&a[0])?;
                V::Fn(self.g.add(P::InterpolatedStr(x)))
            }
            IfVerso | IfVersoModuleDocs => {
                let (x, y) = (self.parser(&a[0])?, self.parser(&a[1])?);
                return self.add(P::IfVerso(x, y, p == IfVersoModuleDocs));
            }
            IfVersoFn | IfVersoModuleDocsFn => {
                let (x, y) = (self.fnp(&a[0])?, self.fnp(&a[1])?);
                V::Fn(self.g.add(P::IfVerso(x, y, p == IfVersoModuleDocsFn)))
            }
            CharOfNat => V::Nat(self.nat(&a[0])?),
            TrimAscii => V::Str(self.str(&a[0])?.trim_ascii().into()),
            SliceCopy => V::Str(self.str(&a[0])?),
            CharDecEq => {
                let (x, y) = (self.nat(&a[0])?, self.nat(&a[1])?);
                self.decide(x == y)
            }
            NameStr => {
                let (pre, s) = (self.name(&a[0])?, self.str(&a[1])?);
                V::Name(self.src.names_mut().str(pre, &s))
            }
            NameNum => {
                let (pre, i) = (self.name(&a[0])?, self.nat(&a[1])?);
                V::Name(self.src.names_mut().num(pre, i))
            }
            NameAppend => {
                let (x, y) = (self.name(&a[0])?, self.name(&a[1])?);
                V::Name(self.src.names_mut().append(x, y))
            }
            NameToString => {
                let n = self.name(&a[0])?;
                V::Str(self.src.names().display(n).into())
            }
            NameBeq => {
                let (x, y) = (self.name(&a[0])?, self.name(&a[1])?);
                self.of_bool(x == y)
            }
            StringAppend => {
                let (x, y) = (self.str(&a[0])?, self.str(&a[1])?);
                V::Str(format!("{x}{y}").into())
            }
            StringDecEq => {
                let (x, y) = (self.str(&a[0])?, self.str(&a[1])?);
                self.decide(x == y)
            }
            NatSucc => V::Nat(self.nat(&a[0])? + 1),
            NatAdd | NatSub | NatMul | NatBeq | NatBle | NatDecEq | NatDecLt | NatDecLe => {
                let (x, y) = (self.nat(&a[0])?, self.nat(&a[1])?);
                match p {
                    NatAdd => V::Nat(x + y),
                    NatSub => V::Nat(x.saturating_sub(y)),
                    NatMul => V::Nat(x * y),
                    NatBeq => self.of_bool(x == y),
                    NatBle => self.of_bool(x <= y),
                    NatDecEq => self.decide(x == y),
                    NatDecLt => self.decide(x < y),
                    _ => self.decide(x <= y),
                }
            }
        })
    }

    /// The parser of a constant (`mkParserOfConstant` for `Parser` and `TrailingParser` declarations).
    pub fn parser_of(&mut self, n: Name) -> R<Pid> {
        let v = self.constant(n)?;
        self.to_parser(v)
    }

    /// Apply the constant `f` to values and read the result as a parser.
    pub fn apply_parser(&mut self, f: Name, args: Vec<V>) -> R<Pid> {
        let mut v = self.constant(f)?;
        for a in args {
            v = self.apply(v, Self::val(a))?;
        }
        self.to_parser(v)
    }
    /// A value, for error messages.
    pub fn show(&self, v: &V) -> String {
        match v {
            V::Nat(k) => format!("{k}"),
            V::Str(s) => format!("{s:?}"),
            V::Name(n) => format!("`{}", self.src.names().display(*n)),
            V::P(_) => "a parser".into(),
            V::Fn(_) => "a parser function".into(),
            V::PInfo(_) => "a parser info".into(),
            V::Stx(_) => "syntax".into(),
            V::Clo(..) => "a function".into(),
            V::App(Head::Ctor(c), a) => format!("{} applied to {}", self.src.names().display(*c), a.len()),
            V::App(Head::Rec(c), a) => format!("{} applied to {}", self.src.names().display(*c), a.len()),
            V::App(Head::Prim(p, _), a) => format!("{p:?} applied to {}", a.len()),
            V::App(Head::Partial(c, _), a) => format!("{} applied to {}", self.src.names().display(*c), a.len()),
            V::Erased => "erased".into(),
        }
    }
    pub fn force_pub(&mut self, t: &Th) -> R<V> {
        self.force(t)
    }
    pub fn thunk(v: V) -> Th {
        Self::val(v)
    }
    pub fn of_bool_v(&self, b: bool) -> V {
        self.of_bool(b)
    }
}

/// What the Lean predicates parsers take keep while a parse runs: their own evaluator's graph and constants.
pub struct Preds {
    g: Graph,
    memo: Memo,
}

impl Preds {
    pub fn new(memo: Memo) -> Preds {
        Preds { g: Graph::default(), memo }
    }
}

/// Runs the Lean predicates parsers take, with an evaluator of its own, and the parsers written in Lean, in the
/// source's host.
pub struct Rt<'a, 'b> {
    src: &'a mut Src<'b>,
    k: &'a Kinds,
    /// The file's text.
    text: Arc<str>,
    preds: &'a mut Preds,
}

/// The namespace scope `open` resolves in: the current namespace, the open namespaces, and which names
/// are namespaces.
pub trait NsScope {
    fn current(&self) -> Name;
    fn opened(&self) -> Vec<Name>;
    fn is_namespace(&self, n: Name) -> bool;
}

impl<'a, 'b> Rt<'a, 'b> {
    pub fn new(src: &'a mut Src<'b>, k: &'a Kinds, text: Arc<str>, preds: &'a mut Preds) -> Rt<'a, 'b> {
        Rt { src, k, text, preds }
    }
}

impl Interp for Rt<'_, '_> {
    fn runs_lean(&self) -> bool {
        self.src.runs_lean()
    }
    fn names(&self) -> &Names {
        self.src.names()
    }
    fn names_mut(&mut self) -> &mut Names {
        self.src.names_mut()
    }
    fn pred(&mut self, f: &V, arg: Arg) -> Result<bool, String> {
        let mut src = self.src.builtin();
        let mut e = Eval::new(&mut src, &mut self.preds.g, self.k, &mut self.preds.memo);
        e.text = self.text.clone();
        let a = match arg {
            Arg::Char(c) => V::Nat(c as u64),
            Arg::Stx(x) => V::Stx(x.clone()),
        };
        e.apply(f.clone(), Eval::thunk(a)).and_then(|v| e.bool(&Eval::thunk(v)))
    }
    fn is_parser_decl(&mut self, n: Name) -> bool {
        let parser_types: Vec<Name> = ["Lean.Parser.Parser", "Lean.Parser.TrailingParser", "Lean.ParserDescr", "Lean.TrailingParserDescr"].iter().map(|t| self.src.names_mut().of(t)).collect();
        self.src.env_get(n).is_some_and(|c| matches!(self.src.ex().get(c.ty), crate::expr::E::Const(t, _) if parser_types.contains(&t)))
    }
    fn resolve_parser(&mut self, id: Name, opened: &[Name]) -> Vec<Name> {
        let resolved = self.src.resolve_global(id, opened);
        resolved.into_iter().filter(|(n, fields)| fields.is_empty() && self.is_parser_decl(*n)).map(|(n, _)| n).collect()
    }
    fn resolve_namespace(&mut self, id: Name, opened: &[Name]) -> Vec<Name> {
        let mut out = Vec::new();
        // `resolveNamespaceUsingScope?`: the innermost enclosing namespace in which `id` is a namespace.
        let mut cur = self.src.ns().current();
        loop {
            // At the root, `_root_.x` is `x` (`replacePrefix rootNamespace .anonymous`).
            let n = if cur.is_anon() {
                let root = self.src.names_mut().of("_root_");
                self.src.names_mut().strip_prefix(root, id).unwrap_or(id)
            } else {
                self.src.names_mut().append(cur, id)
            };
            if self.src.ns().is_namespace(n) {
                out.push(n);
                break;
            }
            if cur.is_anon() {
                break;
            }
            cur = self.src.names().prefix(cur);
        }
        // `resolveNamespaceUsingOpenDecls`.
        for o in opened.iter().copied().chain(self.src.ns().opened()) {
            let n = self.src.names_mut().append(o, id);
            if self.src.ns().is_namespace(n) {
                out.push(n);
            }
        }
        out
    }
    fn lean_run(&mut self, h: u32, input: &str, c: &Ctx, s: &mut St, native: &mut dyn FnMut(&mut dyn Interp, Pid, &str, &Ctx, &mut St)) -> Result<(), String> {
        let Rt { src, k, text, preds } = self;
        src.lean_run(h, input, c, s, &mut |src, id, input, c, s| native(&mut Rt { src, k: *k, text: text.clone(), preds: &mut **preds }, id, input, c, s))
    }
}

// leap-elab's tests of this file build their own stores; they wait for a port.
#[cfg(any())]
mod tests {
    use super::*;
    use crate::env::{Const, Env, Hints, Store};

    #[test]
    fn command_predicates_read_the_current_environment() {
        let mut st = Store::empty();
        let k = Kinds::new(&mut st.names);
        let n = st.names.of("ScopedPredicate");
        let ty = st.prop();
        let first = st.nat_lit(1);
        let second = st.nat_lit(2);
        let constant = |value| Const { name: n, lparams: Vec::new(), ty, kind: Kind::Def { value, hints: Hints::Abbrev, all: crate::env::Block::Alone, partial: false }, unsafe_: false };
        let mut env = Env::from_consts(vec![constant(first)]);
        let mut g = Graph::default();
        let mut memo = Memo::default();
        let read = |st: &mut Store, env: &Env, g: &mut Graph, memo: &mut Memo| {
            let mut host = super::super::parsers::PlainStore { st, env, ns: &super::super::parsers::TopScope };
            let mut src = Src::new(&mut host, None);
            Eval::new(&mut src, g, &k, memo).constant(n).unwrap()
        };
        assert!(matches!(read(&mut st, &env, &mut g, &mut memo), V::Nat(1)));
        env.forget(n);
        env.push(constant(second));
        let mut next = memo.fresh();
        assert!(matches!(read(&mut st, &env, &mut g, &mut next), V::Nat(2)));
    }
}
