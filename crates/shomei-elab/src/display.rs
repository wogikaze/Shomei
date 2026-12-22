//! Terms as text (`toolchain/server-api.md`, 項の表示).
//!
//! Two forms.  The form that reads back ([`Display::reparsable`]) writes everything the elaborator would
//! otherwise have to find: every constant with its universe levels and all its arguments (`@f.{u} a b`), every
//! binder with its type.  What cannot be written is left as `_` for the elaborator to fill in (an instance that
//! is an unnamed binder of the statement, a constant with a private name): whether the text reads back as the
//! term is not decided here but by reading it back, each time (D24).  The form for reading
//! ([`Display::readable`]) leaves out what a reader does not want (implicit arguments, universe levels, the
//! types of binders that follow from their use) and writes applications of declared notations as their notations.
//!
//! Neither is Lean's own display: no text here is compared with what Lean prints.
use crate::env::Store;
use crate::expr::{BI, E, Expr};
use crate::level::{LNode, Level};
use crate::name::Name;
use rustc_hash::FxHashMap;

/// A notation that an application of a constant is written with (D31: a notation declared with a template is
/// turned around): the pieces of the notation, and where each of the constant's explicit arguments goes.
#[derive(Clone, Debug)]
pub struct Notation {
    /// How many explicit arguments the notation shows: the constant applied to that many is written with it.
    pub arity: usize,
    pub pieces: Vec<Piece>,
    /// The precedence of the notation as a whole.
    pub precedence: u32,
}

/// A piece of a notation: a token as written, or one of the explicit arguments with the precedence it is read
/// at.
#[derive(Clone, Debug)]
pub enum Piece {
    Token(String),
    Arg { index: usize, precedence: u32 },
}

/// How terms are written.
pub struct Display<'a> {
    st: &'a Store,
    /// The name each free variable of the local context is written with: none for one that no text can name.
    locals: FxHashMap<u32, String>,
    /// The notations of constants, for the readable form.
    notations: Option<&'a FxHashMap<Name, Notation>>,
    /// The binder kinds of each constant's arguments, for the readable form (which arguments are implicit).
    binders: Option<&'a dyn Fn(Name) -> Vec<BI>>,
}

/// The binders a term is written under, innermost last: the name each is written with (none: it cannot be
/// named), and whether it is an unnamed instance.
#[derive(Clone)]
struct Bound {
    name: Option<String>,
}

// Lean's precedences: an application is read where a term of precedence up to `APP` is asked for (`leadPrec`),
// its arguments where one of `ARG` is (`argPrec`); only an atom or a term in parentheses is one of `ARG`.
const APP: u32 = 1022;
const ARG: u32 = 1023;
const LOWEST: u32 = 0;

impl<'a> Display<'a> {
    pub fn new(st: &'a Store) -> Self {
        Display { st, locals: FxHashMap::default(), notations: None, binders: None }
    }

    /// With the free variables of a local context: each by the name the text may use for it.
    pub fn with_locals(mut self, locals: FxHashMap<u32, String>) -> Self {
        self.locals = locals;
        self
    }

    /// With what the readable form needs to know of constants.
    pub fn with_notations(mut self, notations: &'a FxHashMap<Name, Notation>, binders: &'a dyn Fn(Name) -> Vec<BI>) -> Self {
        self.notations = Some(notations);
        self.binders = Some(binders);
        self
    }

    /// The term as text that is meant to read back as the term.
    pub fn reparsable(&self, e: Expr) -> String {
        let mut out = String::new();
        self.explicit(e, &mut Vec::new(), LOWEST, &mut out);
        out
    }

    /// The term as text for a reader.
    pub fn readable(&self, e: Expr) -> String {
        let mut out = String::new();
        self.plain(e, &mut Vec::new(), LOWEST, &mut out);
        out
    }

    // Names and levels.

    /// An identifier for a binder: the name when it is one a text can write and refer to.
    fn binder_name(&self, n: Name) -> Option<String> {
        let names = &self.st.names;
        if n.is_anon() || names.has_macro_scopes(n) || names.is_internal(n) {
            return None;
        }
        let text = crate::pretty::names::to_string_escaped(names, n);
        // A name of several components is no binder a text can write.
        (names.num_parts(n) == 1 && !text.contains('✝')).then_some(text)
    }

    /// A constant by a name that means it wherever the text is read: from the root, so that no namespace, no
    /// `open` and no local variable stands in its way.  None for a name no text can write (a private one).
    fn constant(&self, n: Name) -> Option<String> {
        let names = &self.st.names;
        if names.is_private(n) || names.has_macro_scopes(n) {
            return None;
        }
        Some(format!("_root_.{}", crate::pretty::names::to_string_escaped(names, n)))
    }

    fn level(&self, l: Level, nested: bool, out: &mut String) {
        let lv = &self.st.lv;
        let (base, offset) = lv.offset(l);
        let open = |out: &mut String, needed: bool| {
            if needed {
                out.push('(');
            }
        };
        let close = |out: &mut String, needed: bool| {
            if needed {
                out.push(')');
            }
        };
        match lv.get(base) {
            LNode::Zero => out.push_str(&offset.to_string()),
            LNode::Param(n) => {
                open(out, nested && offset > 0);
                out.push_str(&crate::pretty::names::to_string_escaped(&self.st.names, n));
                if offset > 0 {
                    out.push_str(&format!(" + {offset}"));
                }
                close(out, nested && offset > 0);
            }
            LNode::MVar(_) => out.push('_'),
            LNode::Max(a, b) | LNode::IMax(a, b) => {
                let word = if matches!(lv.get(base), LNode::Max(..)) { "max" } else { "imax" };
                open(out, nested || offset > 0);
                out.push_str(word);
                out.push(' ');
                self.level(a, true, out);
                out.push(' ');
                self.level(b, true, out);
                close(out, nested || offset > 0);
                if offset > 0 {
                    out.push_str(&format!(" + {offset}"));
                    // `(max a b) + 1` inside another level is one level.
                }
            }
            LNode::Succ(_) => unreachable!("an offset was taken off"),
        }
    }

    fn sort(&self, l: Level, at: u32, out: &mut String) {
        let lv = &self.st.lv;
        if lv.is_zero(l) {
            return out.push_str("Prop");
        }
        // `Type u` is `Sort (u + 1)`.
        let (word, of) = match lv.get(l) {
            LNode::Succ(below) => ("Type", below),
            _ => ("Sort", l),
        };
        let bare = word == "Type" && lv.is_zero(of);
        let paren = at > APP && !bare;
        if paren {
            out.push('(');
        }
        out.push_str(word);
        if !bare {
            out.push(' ');
            self.level(of, true, out);
        }
        if paren {
            out.push(')');
        }
    }

    fn binder(&self, name: &Option<String>, bi: BI, ty: &str, out: &mut String) {
        let (open, close) = match bi {
            BI::Default => ('(', ')'),
            BI::Implicit => ('{', '}'),
            BI::StrictImplicit => ('⦃', '⦄'),
            BI::Inst => ('[', ']'),
        };
        out.push(open);
        match (name, bi) {
            (Some(name), _) => out.push_str(&format!("{name} : ")),
            // An instance without a name is written without one.
            (None, BI::Inst) => {}
            (None, _) => out.push_str("_ : "),
        }
        out.push_str(ty);
        out.push(close);
    }

    fn string(&self, s: &str, out: &mut String) {
        out.push('"');
        for c in s.chars() {
            match c {
                '"' => out.push_str("\\\""),
                '\\' => out.push_str("\\\\"),
                '\n' => out.push_str("\\n"),
                '\t' => out.push_str("\\t"),
                '\r' => out.push_str("\\r"),
                c if (c as u32) < 0x20 => out.push_str(&format!("\\x{:02x}", c as u32)),
                c => out.push(c),
            }
        }
        out.push('"');
    }

    // The form that reads back.

    /// `e` under `bound`, where a term of precedence `at` is read.
    fn explicit(&self, e: Expr, bound: &mut Vec<Bound>, at: u32, out: &mut String) {
        let st = self.st;
        let paren = |needed: bool, out: &mut String, f: &mut dyn FnMut(&mut String)| {
            if needed {
                out.push('(');
            }
            f(out);
            if needed {
                out.push(')');
            }
        };
        match st.get(e) {
            E::BVar(i) => match bound.len().checked_sub(1 + i as usize).and_then(|k| bound[k].name.clone()) {
                Some(name) => out.push_str(&name),
                None => out.push('_'),
            },
            E::FVar(x) => match self.locals.get(&x) {
                Some(name) => out.push_str(name),
                None => out.push('_'),
            },
            E::MVar(_) => out.push('_'),
            E::Sort(l) => self.sort(l, at, out),
            E::Const(..) | E::App(..) => {
                let (f, args) = st.app_args(e);
                let head = match st.get(f) {
                    E::Const(n, ls) => match self.constant(n) {
                        Some(name) => {
                            let levels = st.lv.list_get(ls);
                            let mut text = format!("@{name}");
                            if !levels.is_empty() {
                                text.push_str(".{");
                                for (i, &l) in levels.iter().enumerate() {
                                    if i > 0 {
                                        text.push_str(", ");
                                    }
                                    self.level(l, false, &mut text);
                                }
                                text.push('}');
                            }
                            Some(text)
                        }
                        None => None,
                    },
                    _ => {
                        let mut text = String::new();
                        self.explicit(f, bound, ARG, &mut text);
                        Some(text)
                    }
                };
                let Some(head) = head else { return out.push('_') };
                paren(!args.is_empty() && at > APP, out, &mut |out| {
                    out.push_str(&head);
                    for &a in &args {
                        out.push(' ');
                        self.explicit(a, bound, ARG, out);
                    }
                });
            }
            E::Lam(..) => {
                // fun (x : A) (y : B) => body
                paren(at > LOWEST, out, &mut |out| {
                    out.push_str("fun");
                    let mut body = e;
                    let depth = bound.len();
                    while let E::Lam(n, bi, t, b) = st.get(body) {
                        let mut ty = String::new();
                        self.explicit(t, bound, LOWEST, &mut ty);
                        let name = self.binder_name(n);
                        out.push(' ');
                        self.binder(&name, bi, &ty, out);
                        bound.push(Bound { name });
                        body = b;
                    }
                    out.push_str(" => ");
                    self.explicit(body, bound, LOWEST, out);
                    bound.truncate(depth);
                });
            }
            E::Pi(n, bi, t, b) => {
                paren(at > LOWEST, out, &mut |out| {
                    let name = self.binder_name(n);
                    let used = st.has_loose_bvar(b, 0);
                    if name.is_none() && !used && bi == BI::Default {
                        // A → B
                        self.explicit(t, bound, 26, out);
                        out.push_str(" → ");
                        bound.push(Bound { name: None });
                        self.explicit(b, bound, 25, out);
                        bound.pop();
                    } else {
                        let mut ty = String::new();
                        self.explicit(t, bound, LOWEST, &mut ty);
                        out.push_str("∀ ");
                        self.binder(&name, bi, &ty, out);
                        out.push_str(", ");
                        bound.push(Bound { name });
                        self.explicit(b, bound, LOWEST, out);
                        bound.pop();
                    }
                });
            }
            E::Let(n, t, v, b, nondep) => {
                paren(at > LOWEST, out, &mut |out| {
                    let name = self.binder_name(n);
                    out.push_str(if nondep { "have " } else { "let " });
                    out.push_str(name.as_deref().unwrap_or("_"));
                    out.push_str(" : ");
                    self.explicit(t, bound, LOWEST, out);
                    out.push_str(" := ");
                    self.explicit(v, bound, LOWEST, out);
                    out.push_str("; ");
                    bound.push(Bound { name });
                    self.explicit(b, bound, LOWEST, out);
                    bound.pop();
                });
            }
            E::Nat(k) => paren(at > APP, out, &mut |out| out.push_str(&format!("nat_lit {k}"))),
            E::BigNat(i) => paren(at > APP, out, &mut |out| out.push_str(&format!("nat_lit {}", st.ex.bignat(i)))),
            E::Str(s) => self.string(st.ex.str_lit(s), out),
            // No text is read as a bare projection or as a term with metadata: the elaborator is left to find it.
            E::Proj(..) | E::MData(..) => out.push('_'),
        }
    }

    // The form for reading.

    /// An application written with its notation, where a term of precedence `at` is read.
    fn notation(&self, notation: &Notation, arguments: &[Expr], bound: &mut Vec<Bound>, at: u32, out: &mut String) {
        let paren = at > notation.precedence;
        if paren {
            out.push('(');
        }
        for piece in &notation.pieces {
            match piece {
                Piece::Token(token) => out.push_str(token),
                Piece::Arg { index, precedence } => self.plain(arguments[*index], bound, *precedence, out),
            }
        }
        if paren {
            out.push(')');
        }
    }

    fn plain(&self, e: Expr, bound: &mut Vec<Bound>, at: u32, out: &mut String) {
        let st = self.st;
        let paren = |needed: bool, out: &mut String, f: &mut dyn FnMut(&mut String)| {
            if needed {
                out.push('(');
            }
            f(out);
            if needed {
                out.push(')');
            }
        };
        match st.get(e) {
            E::BVar(i) => match bound.len().checked_sub(1 + i as usize).and_then(|k| bound[k].name.clone()) {
                Some(name) => out.push_str(&name),
                None => out.push_str("x✝"),
            },
            E::FVar(x) => out.push_str(self.locals.get(&x).map_or("x✝", String::as_str)),
            E::MVar(i) => out.push_str(&format!("?m.{i}")),
            E::Sort(l) => self.sort(l, at, out),
            E::Const(..) | E::App(..) => {
                let (f, args) = st.app_args(e);
                let E::Const(c, _) = st.get(f) else {
                    return paren(!args.is_empty() && at > APP, out, &mut |out| {
                        self.plain(f, bound, ARG, out);
                        for &a in &args {
                            out.push(' ');
                            self.plain(a, bound, ARG, out);
                        }
                    });
                };
                // A numeral: `OfNat.ofNat α n inst`.
                if st.names.display(c) == "OfNat.ofNat"
                    && args.len() == 3
                    && let E::Nat(k) = st.get(args[1])
                {
                    return out.push_str(&k.to_string());
                }
                // The explicit arguments: the ones a reader is shown.
                let kinds = self.binders.map(|binders| binders(c)).unwrap_or_default();
                let shown: Vec<Expr> = args.iter().enumerate().filter(|(i, _)| kinds.get(*i).is_none_or(|bi| *bi == BI::Default)).map(|(_, a)| *a).collect();
                // A notation of the constant, when it has one for that many arguments (or fewer: the notation
                // is then applied to the rest).
                if let Some(notation) = self.notations.and_then(|n| n.get(&c))
                    && shown.len() >= notation.arity
                {
                    let (inside, rest) = shown.split_at(notation.arity);
                    if rest.is_empty() {
                        return self.notation(notation, inside, bound, at, out);
                    }
                    if at > APP {
                        out.push('(');
                    }
                    self.notation(notation, inside, bound, ARG, out);
                    for &a in rest {
                        out.push(' ');
                        self.plain(a, bound, ARG, out);
                    }
                    if at > APP {
                        out.push(')');
                    }
                    return;
                }
                let name = crate::pretty::names::to_string(&st.names, c);
                paren(!shown.is_empty() && at > APP, out, &mut |out| {
                    out.push_str(&name);
                    for &a in &shown {
                        out.push(' ');
                        self.plain(a, bound, ARG, out);
                    }
                });
            }
            E::Lam(..) => {
                paren(at > LOWEST, out, &mut |out| {
                    out.push_str("fun");
                    let mut body = e;
                    let depth = bound.len();
                    while let E::Lam(n, bi, t, b) = st.get(body) {
                        let mut ty = String::new();
                        self.plain(t, bound, LOWEST, &mut ty);
                        let name = self.binder_name(n).or_else(|| Some(format!("{}✝", st.names.display(st.names.erase_macro_scopes(n)))));
                        out.push(' ');
                        self.binder(&name, bi, &ty, out);
                        bound.push(Bound { name });
                        body = b;
                    }
                    out.push_str(" => ");
                    self.plain(body, bound, LOWEST, out);
                    bound.truncate(depth);
                });
            }
            E::Pi(n, bi, t, b) => {
                paren(at > LOWEST, out, &mut |out| {
                    let used = st.has_loose_bvar(b, 0);
                    let name = self.binder_name(n);
                    if !used && bi == BI::Default {
                        self.plain(t, bound, 26, out);
                        out.push_str(" → ");
                        bound.push(Bound { name: None });
                        self.plain(b, bound, 25, out);
                        bound.pop();
                    } else {
                        let mut ty = String::new();
                        self.plain(t, bound, LOWEST, &mut ty);
                        out.push_str("∀ ");
                        let shown = name.clone().or_else(|| (bi != BI::Inst).then(|| format!("{}✝", st.names.display(st.names.erase_macro_scopes(n)))));
                        self.binder(&shown, bi, &ty, out);
                        out.push_str(", ");
                        bound.push(Bound { name: shown });
                        self.plain(b, bound, LOWEST, out);
                        bound.pop();
                    }
                });
            }
            E::Let(n, t, v, b, nondep) => {
                paren(at > LOWEST, out, &mut |out| {
                    let name = self.binder_name(n).unwrap_or_else(|| "x✝".into());
                    out.push_str(if nondep { "have " } else { "let " });
                    out.push_str(&name);
                    out.push_str(" : ");
                    self.plain(t, bound, LOWEST, out);
                    out.push_str(" := ");
                    self.plain(v, bound, LOWEST, out);
                    out.push_str("; ");
                    bound.push(Bound { name: Some(name) });
                    self.plain(b, bound, LOWEST, out);
                    bound.pop();
                });
            }
            E::Nat(k) => out.push_str(&k.to_string()),
            E::BigNat(i) => out.push_str(&st.ex.bignat(i).to_string()),
            E::Str(s) => self.string(st.ex.str_lit(s), out),
            E::Proj(_, i, inner) => {
                self.plain(inner, bound, ARG, out);
                match i.small() {
                    Some(i) => out.push_str(&format!(".{}", i + 1)),
                    None => out.push_str(".…"),
                }
            }
            E::MData(_, inner) => self.plain(inner, bound, at, out),
        }
    }
}

/// What a notation's parser is made of, read from its description in the environment (a term of type
/// `Lean.ParserDescr`): the tokens as written and the places of terms with the precedence each is read at, in
/// order; the precedence of the whole; and, for a notation that begins with a term, the precedence that term is
/// read at.
pub struct ParserShape {
    pub items: Vec<ShapeItem>,
    pub precedence: u32,
    pub leading_term: Option<u32>,
}

pub enum ShapeItem {
    Token(String),
    Term(u32),
}

/// The shape of the parser description `value`; none for one that is more than tokens and terms in a row.
pub fn parser_shape(st: &Store, value: Expr) -> Option<ParserShape> {
    let number = |e: Expr| -> Option<u32> {
        match st.get(e) {
            E::Nat(k) => u32::try_from(k).ok(),
            // `OfNat.ofNat Nat k inst`
            E::App(..) => {
                let (f, args) = st.app_args(e);
                match (st.get(f), args.get(1).map(|a| st.get(*a))) {
                    (E::Const(c, _), Some(E::Nat(k))) if st.names.display(c) == "OfNat.ofNat" => u32::try_from(k).ok(),
                    _ => None,
                }
            }
            _ => None,
        }
    };
    let head = |e: Expr| -> (String, Vec<Expr>) {
        let (f, args) = st.app_args(e);
        match st.get(f) {
            E::Const(c, _) => (st.names.display(c).to_string(), args.to_vec()),
            _ => (String::new(), Vec::new()),
        }
    };
    // The last string of a name literal (`Lean.Name.mkStr1 "andthen"`, `Lean.Name.str p "andthen"`).
    let last_string = |e: Expr| -> Option<String> {
        let (_, args) = st.app_args(e);
        args.iter().rev().find_map(|a| match st.get(*a) {
            E::Str(s) => Some(st.ex.str_lit(s).to_string()),
            _ => None,
        })
    };
    fn items(st: &Store, e: Expr, head: &dyn Fn(Expr) -> (String, Vec<Expr>), number: &dyn Fn(Expr) -> Option<u32>, last_string: &dyn Fn(Expr) -> Option<String>, out: &mut Vec<ShapeItem>) -> Option<()> {
        let (name, args) = head(e);
        match (name.as_str(), &args[..]) {
            ("Lean.ParserDescr.binary", [combinator, first, second]) if last_string(*combinator).as_deref() == Some("andthen") => {
                items(st, *first, head, number, last_string, out)?;
                items(st, *second, head, number, last_string, out)
            }
            // A symbol; one with a spelling in Unicode and one in ASCII is written in Unicode.
            ("Lean.ParserDescr.symbol", [text]) | ("Lean.ParserDescr.nonReservedSymbol", [text, _]) | ("Lean.ParserDescr.unicodeSymbol", [text, ..]) => match st.get(*text) {
                E::Str(s) => {
                    out.push(ShapeItem::Token(st.ex.str_lit(s).to_string()));
                    Some(())
                }
                _ => None,
            },
            ("Lean.ParserDescr.cat", [category, precedence]) if last_string(*category).as_deref() == Some("term") => {
                out.push(ShapeItem::Term(number(*precedence)?));
                Some(())
            }
            _ => None,
        }
    }
    let (name, args) = head(value);
    let mut out = Vec::new();
    match (name.as_str(), &args[..]) {
        ("Lean.ParserDescr.node", [_, precedence, body]) => {
            items(st, *body, &head, &number, &last_string, &mut out)?;
            Some(ParserShape { items: out, precedence: number(*precedence)?, leading_term: None })
        }
        ("Lean.ParserDescr.trailingNode", [_, precedence, left, body]) => {
            items(st, *body, &head, &number, &last_string, &mut out)?;
            Some(ParserShape { items: out, precedence: number(*precedence)?, leading_term: Some(number(*left)?) })
        }
        _ => None,
    }
}

/// The notation a macro declares for a constant, when its one rule is a template that applies the constant to
/// the notation's terms: the constant and the notation.  `shape` gives the parser of the macro's kind.
pub fn notation_of(def: &crate::front::macros::MacroDef, shape: &ParserShape) -> Option<(Name, Notation)> {
    use crate::elab::syntax_cmds::native_macro::{Pat, Tmpl};
    let native = def.native.as_ref()?;
    let [(Pat::Node(_, pattern), template)] = &native.alts[..] else { return None };
    // The constant and the variables it is applied to, in order.
    let constant = |t: &Tmpl| -> Option<Name> {
        match t {
            Tmpl::Ident(name, pre, _) => Some(pre.iter().find_map(|p| match p {
                crate::syntax::Pre::Decl(decl, fields) if fields.is_empty() => Some(*decl),
                _ => None,
            }).unwrap_or(*name)),
            _ => None,
        }
    };
    let variable = |t: &Tmpl| match t {
        Tmpl::Var(v, _) => Some(*v),
        _ => None,
    };
    let (applied, variables): (Name, Vec<Name>) = match template {
        Tmpl::Ident(..) => (constant(template)?, Vec::new()),
        Tmpl::Node(_, parts) => match &parts[..] {
            // `binop% f a b`, `binrel% f a b`, `unop% f a` and the like.
            [Tmpl::Atom(word), f, rest @ ..] if word.trim().ends_with('%') => (constant(f)?, rest.iter().map(variable).collect::<Option<_>>()?),
            // `f a b`
            [f, Tmpl::Node(_, arguments)] => (constant(f)?, arguments.iter().map(variable).collect::<Option<_>>()?),
            _ => return None,
        },
        _ => return None,
    };
    // The variable at each place of the pattern that is a term.
    let places: Vec<Option<Name>> = pattern
        .iter()
        .map(|p| match p {
            Pat::Any(v) | Pat::Kinds(_, v) => *v,
            _ => None,
        })
        .collect();
    let index_of = |place: usize| -> Option<usize> {
        let v = (*places.get(place)?)?;
        variables.iter().position(|x| *x == v)
    };
    let mut pieces = Vec::new();
    let mut place = 0;
    if let Some(precedence) = shape.leading_term {
        pieces.push(Piece::Arg { index: index_of(place)?, precedence });
        place += 1;
    }
    for item in &shape.items {
        match item {
            ShapeItem::Token(token) => pieces.push(Piece::Token(token.clone())),
            ShapeItem::Term(precedence) => pieces.push(Piece::Arg { index: index_of(place)?, precedence: *precedence }),
        }
        place += 1;
    }
    // Each argument is shown once.
    let shown = pieces.iter().filter(|p| matches!(p, Piece::Arg { .. })).count();
    (shown == variables.len() && place == places.len()).then_some((applied, Notation { arity: variables.len(), pieces, precedence: shape.precedence }))
}
