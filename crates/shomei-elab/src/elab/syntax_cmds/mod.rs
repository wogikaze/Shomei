//! The commands that extend syntax (Lean 4.35's `Lean.Elab.Syntax`, `Notation`, `Mixfix`, `Macro`,
//! `MacroRules`): `syntax`, `syntax_abbrev`, `declare_syntax_cat`, `notation`, the mixfix commands, `macro` and
//! `macro_rules`. They produce stock's constants directly, as the elaboration of the commands stock generates
//! would make them, and the parser entries the commands' attributes register. A case not reproduced exactly is an
//! error naming it.
pub mod catalog;
pub mod cmd;
pub mod descr;
pub mod elab_host;
pub mod native_macro;
pub mod notation;
pub mod quot;
pub mod rules;

use crate::env::{Const, Store};
use crate::expr::{E, Expr};
use crate::name::{Name, Part};
use crate::modules::Exported;
use crate::parse::engine::Scope;
use crate::parse::module::Kind;
use crate::parse::parsers::AliasInfo;
use crate::parse::state::Entry;
use crate::parse::stx::Stx;
use crate::syntax::Syntax;

pub type R<T> = Result<T, Error>;

/// A syntax command's error: its message and the syntax it is at (`throwErrorAt`, or the innermost `withRef`), the
/// command's when none.
#[derive(Debug)]
pub struct Error {
    pub message: crate::meta::ErrMsg,
    pub at: Option<Syntax>,
}

impl Error {
    pub fn at(stx: &Stx, message: impl Into<String>) -> Error {
        Error { message: message.into().into(), at: None }.or_at(stx)
    }
    /// `withRef stx`: `stx` as the error's syntax unless it has a positioned one.
    pub fn or_at(mut self, stx: &Stx) -> Error {
        if self.at.as_ref().is_none_or(|s| s.head_pos().is_none()) {
            self.at = Some(stx.to_syntax());
        }
        self
    }
}

impl From<String> for Error {
    fn from(message: String) -> Error {
        Error { message: message.into(), at: None }
    }
}

/// An elaborator error: its text, at its reference.
impl From<crate::meta::Ex> for Error {
    fn from(e: crate::meta::Ex) -> Error {
        match e.report_message() {
            Ok(m) => Error { at: m.reference().cloned(), message: m },
            Err(e) => Error { message: format!("{e:?}").into(), at: None },
        }
    }
}

impl From<&str> for Error {
    fn from(message: &str) -> Error {
        Error { message: message.into(), at: None }
    }
}

/// The constants of a generated `meta def`.
#[derive(Default)]
pub struct Definition {
    pub consts: Vec<(Const, Exported)>,
}

/// What the commands need from the elaborator.
pub trait Host {
    fn st(&mut self) -> &mut Store;
    fn st_ref(&self) -> &Store;
    /// A constant of the environment as the command sees it: the imports' and the file's so far.
    fn find(&self, n: Name) -> Option<&Const>;
    /// Finish a generated syntax command so its declarations and attributes are available to its siblings.
    fn finish_syntax(&mut self, out: &mut Out) -> R<()>;
    fn namespace(&self) -> Name;
    fn module(&self) -> Name;
    /// The parser state in force.
    fn parser_scope(&self) -> &Scope;
    /// `resolveGlobalName`: the constants a name may refer to in the current scope, with the fields after them.
    fn resolve_global(&mut self, id: Name) -> Vec<(Name, Vec<String>)>;
    /// The constants the name of a parser in a `syntax` command may refer to: `resolve_global`, unless the host
    /// knows more parser declarations than the declarations it has seen so far.
    fn resolve_parser_name(&mut self, id: Name) -> Vec<(Name, Vec<String>)> {
        self.resolve_global(id)
    }
    /// The constant `n` that a parser's name resolved to.
    fn find_parser(&self, n: Name) -> Option<&Const> {
        self.find(n)
    }
    /// `resolveNamespaceCore (allowEmpty := true)`: the namespaces a name may refer to.
    fn resolve_namespace(&mut self, id: Name) -> Vec<Name>;
    /// The unique name of the section variable `id` (the term elaborator's `sectionVars`).
    fn section_var_uid(&self, id: Name) -> Option<Name>;
    /// The file's text, for identifiers' source text.
    fn source(&self) -> &str;
    /// Log an error at its syntax, leaving the expansion available for elaboration.
    fn log_error(&mut self, reference: &crate::syntax::Syntax, message: String) -> R<()>;
    /// A fresh hygienic name for a variable an expansion binds.
    fn fresh_name(&mut self, base: &str) -> Name;
    /// `base` as the command's quotation writes it: with the command's current macro scope.
    fn quoted_name(&mut self, base: &str) -> Name;
    /// The macro scopes `n` steps of Lean's elaboration of the command take that the native one does not run as such.
    fn take_macro_scopes(&mut self, n: usize);
    /// The scopes `runTermElabM` takes elaborating the section variables, for a term elaboration of the command that
    /// does not use them.
    fn take_section_variable_scopes(&mut self);
    /// The enclosing quotation context, which a definition's elaboration leaves.
    type DeclContext;
    /// Enter the quotation context of the definition `decl` a command elaborates (`withInitQuotContext` of its
    /// `declId`, `decl`'s last component): the scopes taken in it are its own.
    fn enter_decl_context(&mut self, decl: Name) -> Self::DeclContext;
    fn leave_decl_context(&mut self, outer: Self::DeclContext);
    /// The variables a quotation's expansion binds, `info`, `scp` and `quotCtx`: hygienic names in the macro scope
    /// the expansion runs in, fresh for each expansion.
    fn quot_vars(&mut self) -> [Name; 3];
    /// The `hygiene` option: off, a quotation's identifiers are quoted as they are.
    fn hygiene(&self) -> bool;
    /// Whether `n` is a syntax node kind (`isValidSyntaxNodeKind`).
    fn is_node_kind(&self, n: Name) -> bool;
    /// The definition `decl : ty := value` as `meta def` elaborates it: the auxiliary declarations its
    /// elaboration makes, then the definition. Their terms are the elaboration's, which the next one discards
    /// unless persisted.
    fn elab_value(&mut self, value: &crate::syntax::Syntax, ty: Name, decl: Name, attrs: &Stx) -> R<Definition>;
    /// The exported view of a generated declaration, with its declaration attributes.
    fn decl_export(&self, c: &Const, attrs: &Stx) -> Exported;
    /// The regular hints Lean gives a definition whose value is `value` (one more than `getMaxHeight`).
    fn regular_hints(&self, value: Expr) -> crate::env::Hints;
    /// Lean's `expandMacro?`: the expansion of `stx` by the macros of its kind, `None` without any.
    fn expand_macro(&mut self, stx: &Stx) -> Option<R<Stx>>;
    /// `getParserAliasInfo`, `None` for a name that is no alias.
    fn alias(&self, n: Name) -> Option<AliasInfo>;
    /// Whether declarations are elaborated in the exporting view; sets it to `exporting`, giving the previous one.
    fn set_exporting(&mut self, exporting: bool) -> bool;
    /// Lean's `Scope.isPublic`: inside a `public section`.
    fn scope_public(&self) -> bool;
    /// Lean's `recordExtraModUseFromDecl decl isMeta` under the current exporting view.
    fn record_extra_mod_use_from_decl(&mut self, decl: Name, is_meta: bool) -> R<()>;
    /// The quotation precheck of a notation's right-hand side `qrhs` (section variables allowed for a `local`
    /// notation), its error logged.
    fn precheck_notation(&mut self, qrhs: &Stx, local: bool) -> R<()>;
    /// Whether a `·` in the syntax is available to a surrounding anonymous-function binder.
    fn has_cdot(&self, stx: &Stx) -> bool;
    /// `Term.expandCDot? e info`: `e`'s `·`s of the hygiene info `info` as a function, `None` when it has none.
    fn expand_cdot(&mut self, e: &Stx, info: Option<Name>) -> R<Option<Stx>>;
}

/// What a command adds: constants in order, parser entries with how they are in force, and for the
/// elaborator to apply to the declarations it made, their doc comments and the attributes the command
/// gave them (`@[...]` instances, applied as Lean applies a declaration's attributes).
#[derive(Default)]
pub struct Out {
    /// Constants with the exported forms captured where each declaration was elaborated.
    pub consts: Vec<(Const, Exported)>,
    pub parser: Vec<(Entry, Kind)>,
    pub docs: Vec<(Name, Stx)>,
    pub attrs: Vec<(Name, Stx)>,
    /// The errors of the commands the command is made of, which Lean logs: what the others made stays.
    pub errors: Vec<Error>,
    /// The macros the command declares, `@[macro kind] decl`, with how they are in force.
    pub macros: Vec<(Name, Name, Kind)>,
    /// The syntax kinds the command declares elaborators for (`elab`, `elab_rules`), with how they are in force.
    /// The elaborators themselves are code that is not run: syntax of these kinds is opaque.
    pub elabs: Vec<(Name, Kind)>,
    /// The unexpanders the command declares, `@[app_unexpander c] decl`, as `(c, decl, kind)`.
    pub unexpanders: Vec<(Name, Name, Kind)>,
    /// Those of them whose alternatives' right sides are syntax quotations, for native expansion.
    pub native_macros: Vec<(Kind, native_macro::NativeMacro)>,
    /// The `meta def`s among the constants: the command's own definitions, not the auxiliary declarations
    /// (matchers) their elaboration makes.
    pub metas: Vec<Name>,
    /// A generated declaration whose range is determined by its group of alternatives.
    pub ranges: Vec<(Name, Syntax, Syntax)>,
}

impl Out {
    /// Log the error of one of the commands this one is made of.
    pub fn log(&mut self, r: R<()>) {
        if let Err(e) = r {
            self.errors.push(e);
        }
    }
    /// A constant the command makes, its terms persisted at once: the elaboration of a later part of the command
    /// discards the terms it did not persist.
    pub fn add_const<H: Host>(&mut self, h: &mut H, c: Const, exported: Exported) {
        let st = h.st();
        let mut persist = |e: Expr| st.persist(e).expect("the persistent segment is full");
        let ty = persist(c.ty);
        let kind = match c.kind {
            crate::env::Kind::Def { value, hints, all, partial } => crate::env::Kind::Def { value: persist(value), hints, all, partial },
            crate::env::Kind::Thm { value, all } => crate::env::Kind::Thm { value: persist(value.expect_ready()).into(), all },
            crate::env::Kind::Opaque { value, all } => crate::env::Kind::Opaque { value: persist(value), all },
            crate::env::Kind::Axiom => crate::env::Kind::Axiom,
            _ => unreachable!("an inductive constant of a generated definition"),
        };
        self.consts.push((Const { ty, kind, ..c }, exported));
    }
    /// A `meta def` the command makes, added as `add_const` adds it.
    pub fn add_meta_def<H: Host>(&mut self, h: &mut H, c: Const, exported: Exported) {
        self.metas.push(c.name);
        self.add_const(h, c, exported);
    }

    /// The doc comment and `@[...]` attributes a command's declaration `decl` gets (none when missing).
    pub fn decorate<H: Host>(&mut self, h: &H, decl: Name, doc: &Stx, attrs: &Stx) {
        if !is_none(h, doc) {
            self.docs.push((decl, arg(doc, 0)));
        }
        if !is_none(h, attrs) {
            self.attrs.push((decl, arg(attrs, 0)));
        }
    }
}

/// Run a syntax-extending command, `None` when `stx` is none of them.
pub fn command<H: Host>(h: &mut H, stx: &Stx) -> Option<R<Out>> {
    let k = stx.node_kind()?;
    let kind = h.st_ref().names.display(k);
    let mut out = Out::default();
    let r = match kind.as_str() {
        "Lean.Parser.Command.syntax" => cmd::elab_syntax_cmd(h, stx, &mut out).map(|_| ()),
        "Lean.Parser.Command.syntaxAbbrev" => cmd::elab_syntax_abbrev(h, stx, &mut out),
        "Lean.Parser.Command.syntaxCat" => cmd::elab_declare_syntax_cat(h, stx, &mut out),
        "Lean.Parser.Command.notation" => notation::notation(h, stx, &mut out),
        "Lean.Parser.Command.mixfix" => notation::mixfix(h, stx, &mut out),
        "Lean.Parser.Command.macro" => notation::macro_cmd(h, stx, &mut out),
        "Lean.Parser.Command.macro_rules" => rules::macro_rules(h, stx, &mut out),
        "Lean.Parser.Command.elab" => notation::elab_cmd(h, stx, &mut out),
        "Lean.Parser.Command.elab_rules" => rules::elab_rules(h, stx, &mut out),
        "Lean.Parser.Command.binderPredicate" => catalog::binder_predicate(h, stx, &mut out),
        "Mathlib.Notation3.notation3" => catalog::notation3(h, stx, &mut out),
        _ => return None,
    };
    Some(r.map(|()| out))
}

/// Builders of the terms stock's elaboration produces.
pub struct Mk<'a, H: Host>(pub &'a mut H);

impl<H: Host> Mk<'_, H> {
    pub fn n(&mut self, s: &str) -> Name {
        self.0.st().names.of(s)
    }
    pub fn c(&mut self, s: &str) -> Expr {
        let n = self.n(s);
        self.0.st().cnst(n, &[])
    }
    pub fn app(&mut self, f: &str, args: &[Expr]) -> Expr {
        let f = self.c(f);
        self.0.st().apps(f, args)
    }
    pub fn str(&mut self, s: &str) -> Expr {
        let st = self.0.st();
        let i = st.ex.strs.intern(s.into());
        st.mk(E::Str(i))
    }
    pub fn bool(&mut self, b: bool) -> Expr {
        self.c(if b { "Bool.true" } else { "Bool.false" })
    }
    /// A numeral of type `Nat` as elaborated: `@OfNat.ofNat Nat n (instOfNatNat n)`.
    pub fn nat(&mut self, k: u64) -> Expr {
        let lit = self.0.st().nat_lit(k);
        let nat = self.c("Nat");
        let inst = self.app("instOfNatNat", &[lit]);
        let of = self.n("OfNat.ofNat");
        let zero = crate::level::Level(0);
        let of = self.0.st().cnst(of, &[zero]);
        self.0.st().apps(of, &[nat, lit, inst])
    }
    /// `toExpr` of a name: `Name.mkStrN` for up to 8 string components, else `Name.mkStr`/`Name.mkNum` chains.
    pub fn name(&mut self, n: Name) -> Expr {
        let parts = self.0.st_ref().names.parts(n);
        if !parts.is_empty() && parts.len() <= 8 && parts.iter().all(|p| matches!(p, Part::Str(_))) {
            let strs: Vec<String> = parts.iter().map(|p| self.part_str(*p)).collect();
            let args: Vec<Expr> = strs.iter().map(|s| self.str(s)).collect();
            return self.app(&format!("Lean.Name.mkStr{}", parts.len()), &args);
        }
        let mut e = self.c("Lean.Name.anonymous");
        for p in parts {
            e = match p {
                Part::Str(_) => {
                    let s = self.part_str(p);
                    let s = self.str(&s);
                    self.app("Lean.Name.mkStr", &[e, s])
                }
                Part::Num(k) => {
                    let k = self.nat(k);
                    self.app("Lean.Name.mkNum", &[e, k])
                }
            };
        }
        e
    }
    fn part_str(&self, p: Part) -> String {
        match p {
            Part::Str(s) => self.0.st_ref().names.sym_str(s).to_string(),
            Part::Num(_) => unreachable!(),
        }
    }
}

/// The parts of a syntax tree the commands read.
pub fn kind_is<H: Host>(h: &H, stx: &Stx, k: &str) -> bool {
    stx.node_kind().is_some_and(|n| h.st_ref().names.display(n) == k)
}

pub fn arg(stx: &Stx, i: usize) -> Stx {
    stx.args().get(i).cloned().unwrap_or(Stx::Missing)
}

/// Lean's `Syntax.isNone`: missing, or an empty null node.
pub fn is_none<H: Host>(h: &H, stx: &Stx) -> bool {
    match stx {
        Stx::Missing => true,
        Stx::Node(_, _, a) => a.is_empty() && kind_is(h, stx, "null"),
        _ => false,
    }
}

pub fn ident(stx: &Stx) -> Option<Name> {
    match stx {
        Stx::Ident(_, _, n, _) => Some(*n),
        _ => None,
    }
}

/// The value of a string literal node (`isStrLit?`).
pub fn str_lit<H: Host>(h: &H, stx: &Stx) -> Option<String> {
    if !kind_is(h, stx, "str") {
        return None;
    }
    let Stx::Atom(_, v) = arg(stx, 0) else { return None };
    decode_str(&v)
}

/// The value of a numeral node (`isNatLit?`), decimal, binary, octal or hexadecimal.
pub fn nat_lit<H: Host>(h: &H, stx: &Stx) -> Option<u64> {
    if !kind_is(h, stx, "num") {
        return None;
    }
    let Stx::Atom(_, v) = arg(stx, 0) else { return None };
    decode_nat_lit(&v)
}

/// The value of a numeral's source text: binary, octal, hexadecimal or decimal digits, `_` separators ignored.
pub fn decode_nat_lit(v: &str) -> Option<u64> {
    decode_numeral(v)
}

pub(crate) fn decode_numeral<T: num_traits::Num>(v: &str) -> Option<T> {
    let v: String = v.chars().filter(|&c| c != '_').collect();
    let (radix, digits) = match v.get(..2) {
        Some("0b" | "0B") => (2, &v[2..]),
        Some("0o" | "0O") => (8, &v[2..]),
        Some("0x" | "0X") => (16, &v[2..]),
        _ => (10, &v[..]),
    };
    T::from_str_radix(digits, radix).ok()
}

/// Lean's `String.decodeLit` for a string literal's source: escapes, gaps and raw strings.
pub fn decode_str(src: &str) -> Option<String> {
    if let Some(rest) = src.strip_prefix('r') {
        let hashes = rest.chars().take_while(|&c| c == '#').count();
        let body = &rest[hashes..];
        return Some(body.get(1..body.len() - 1 - hashes)?.to_string());
    }
    decode_quoted(src.get(1..src.len() - 1)?, false)
}

/// Lean's `isInterpolatedStrLit?` decoding: a chunk of an interpolated string between its delimiters (`"` or `}`,
/// `"` or `{`), which may escape `{`.
pub fn decode_interp_str_lit(src: &str) -> Option<String> {
    let first = src.chars().next()?.len_utf8();
    let last = src.chars().next_back()?.len_utf8();
    decode_quoted(src.get(first..src.len().checked_sub(last)?)?, true)
}

/// Lean's `decodeCharLit`: the character of a character literal's source (`'a'`, `'\\n'`).
pub fn decode_char_lit(src: &str) -> Option<char> {
    let body = src.get(1..src.len().checked_sub(1)?)?;
    decode_quoted(body, false)?.chars().next()
}

/// The characters of a string literal's body (`decodeQuotedChar`, `decodeInterpStrQuotedChar` when `interp`).
fn decode_quoted(body: &str, interp: bool) -> Option<String> {
    let mut out = String::new();
    let mut it = body.chars().peekable();
    while let Some(c) = it.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match it.next()? {
            '\\' => out.push('\\'),
            '"' => out.push('"'),
            '\'' => out.push('\''),
            'n' => out.push('\n'),
            't' => out.push('\t'),
            'r' => out.push('\r'),
            'x' => {
                let h: String = [it.next()?, it.next()?].iter().collect();
                out.push(char::from_u32(u32::from_str_radix(&h, 16).ok()?)?);
            }
            'u' => {
                let h: String = (0..4).map(|_| it.next()).collect::<Option<String>>()?;
                out.push(char::from_u32(u32::from_str_radix(&h, 16).ok()?)?);
            }
            '\n' => {
                while it.peek().is_some_and(|c| c.is_whitespace()) {
                    it.next();
                }
            }
            '{' if interp => out.push('{'),
            _ => return None,
        }
    }
    Some(out)
}
