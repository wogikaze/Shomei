//! Syntax quotations (Lean's `Lean.Elab.Quotation`): a quotation becomes the term that builds its syntax
//! (`stxQuot.expand`), and a `match` with quotation patterns the term that tests and takes apart its
//! discriminants (`match_syntax.expand`). Both are expansions to term syntax, which the term elaborator then
//! elaborates against the expected type, as stock does. [`to_syntax`] turns a parser tree into the elaborator's
//! with its quotations expanded: the expansion needs the identifiers' source text, which only the parser's tree
//! keeps.
use super::{Host, R, arg, kind_is};
use crate::name::{Name, Names, Part};
use crate::parse::stx::Stx;
use crate::syntax::{Info, Node, Pre, Syntax};
use rustc_hash::FxHashMap;
use std::sync::Arc;

/// An expansion of `stx` at `stx`'s source range, synthetic, as a macro expansion's result takes its reference's
/// (`withRef`): what reads positions of the result (declaration ranges, error positions) sees the original's.
fn spanned(stx: &Stx, expanded: Syntax) -> Syntax {
    let info = match (stx.head_info().and_then(Info::pos), stx.tail_info().and_then(Info::end)) {
        (Some(pos), Some(end)) => Info::Synth { pos, end, canonical: false },
        _ => expanded.1,
    };
    Syntax(expanded.0, info)
}

/// The elaborator's tree of `stx`, with its quotations and syntax matches expanded.
pub fn to_syntax<H: Host>(h: &mut H, stx: &Stx) -> R<Syntax> {
    Q::new(h).conv(stx)
}

pub(in crate::elab) fn is_quotation_kind(names: &Names, kind: Name) -> bool {
    match names.last_str(kind) {
        Some("quot") => true,
        Some("dynamicQuot") => names.display(kind) == "Lean.Parser.Term.dynamicQuot",
        _ => false,
    }
}

pub struct Q<'a, H: Host> {
    pub h: &'a mut H,
    /// The variables of the quotation being expanded (`Host::quot_vars`).
    qvars: [Name; 3],
    /// The `hygiene` option of an enclosing `set_option hygiene … in`, which Lean's quotation elaborator reads
    /// inside its `withOptions`.
    hygiene: Option<bool>,
}

/// A pattern of a syntax match: a quotation's content, `_`, a variable, or `x@p`.
#[derive(Clone)]
pub enum Pat {
    Quot(Stx),
    Hole,
    Var(Name),
    At(Name, Box<Pat>),
}

type Alt = (Vec<Pat>, Syntax);

/// A syntax-match alternative and the bar at which Lean reports redundancy. Compiler-generated alternatives
/// carry no reference.
pub struct Alternative {
    pub patterns: Vec<Pat>,
    pub rhs: Syntax,
    pub reference: Option<Syntax>,
}

impl Alternative {
    pub fn generated(patterns: Vec<Pat>, rhs: Syntax) -> Self {
        Self { patterns, rhs, reference: None }
    }
}

fn unmark_alternatives(stx: Syntax, app: Name, marks: &FxHashMap<Name, usize>, used: &mut [bool]) -> Syntax {
    let Node::Node(kind, args) = &*stx.0 else { return stx };
    if *kind == app
        && let [head, args] = args.as_slice()
        && let [rhs] = args.args()
        && let Some(i) = head.ident_name().and_then(|name| marks.get(&name))
    {
        used[*i] = true;
        return rhs.clone();
    }
    let children: Vec<_> = args.iter().map(|child| unmark_alternatives(child.clone(), app, marks, used)).collect();
    if args.iter().zip(&children).all(|(old, new)| Arc::ptr_eq(&old.0, &new.0)) {
        stx
    } else {
        Syntax::with_info(Node::Node(*kind, children), stx.1)
    }
}

fn s_ident(n: Name) -> Syntax {
    Syntax::ident(n)
}

/// Lean's `Quotation.getAntiquotationIds`. Choices expose their first interpretation.
pub(in crate::elab) fn antiquotation_ids(names: &mut crate::name::Names, stx: &Stx) -> R<Vec<Syntax>> {
    let choice = names.of("choice");
    let token = names.of("token_antiquot");
    let hole = names.of("Lean.Parser.Term.hole");
    let mut ids = Vec::new();
    let mut stack = vec![stx];
    while let Some(node) = stack.pop() {
        let Stx::Node(_, kind, args) = node else { continue };
        let ordinary = names.last_str(*kind) == Some("antiquot");
        if (ordinary || *kind == token) && args.get(1).is_none_or(|a| a.args().is_empty()) {
            let payload = args.get(if ordinary { 2 } else { 3 });
            let term = match payload {
                Some(Stx::Atom(..)) => None, // `$_`
                Some(id @ Stx::Ident(..)) => Some(id),
                Some(nested) => Some(nested.args().get(1).ok_or("complex antiquotation not allowed here")?),
                None => return Err("complex antiquotation not allowed here".into()),
            };
            match term {
                Some(id @ Stx::Ident(..)) => ids.push(id.to_syntax()),
                Some(t) if t.node_kind() != Some(hole) => return Err("complex antiquotation not allowed here".into()),
                _ => {}
            }
        }
        if *kind == choice {
            stack.extend(args.first());
        } else {
            stack.extend(args.iter().rev());
        }
    }
    Ok(ids)
}

impl<'a, H: Host> Q<'a, H> {
    pub fn new(h: &'a mut H) -> Self {
        Q { h, qvars: [Name::ANON; 3], hygiene: None }
    }
    fn hygiene(&self) -> bool {
        self.hygiene.unwrap_or_else(|| self.h.hygiene())
    }
    fn n(&mut self, s: &str) -> Name {
        self.h.st().names.of(s)
    }
    fn kind(&self, stx: &Stx) -> String {
        stx.node_kind().map(|k| self.h.st_ref().names.display(k)).unwrap_or_default()
    }
    fn node(&mut self, k: &str, args: Vec<Syntax>) -> Syntax {
        let k = self.n(k);
        Syntax::node(k, args)
    }
    fn null(&mut self, args: Vec<Syntax>) -> Syntax {
        self.node("null", args)
    }
    /// `mkCIdent c`: an identifier that refers to the constant `c` whatever is in scope, preresolved to it, its name
    /// `c` with the reserved macro scope of `_internal`, which no local captures.
    pub(super) fn cid(&mut self, c: &str) -> Syntax {
        let n = self.n(c);
        let names = &mut self.h.st().names;
        let at = names.str(n, "_@");
        let internal = names.str(at, "_internal");
        let hyg = names.str(internal, "_hyg");
        let scoped = names.num(hyg, 0);
        Syntax::of_node(Node::Ident(scoped, vec![Pre::Decl(n, Vec::new())]))
    }
    /// A fresh hygienic name for a variable the expansion binds.
    fn fresh(&mut self, base: &str) -> Name {
        self.h.fresh_name(base)
    }
    pub(super) fn app(&mut self, f: Syntax, args: Vec<Syntax>) -> Syntax {
        if args.is_empty() {
            return f;
        }
        let a = self.null(args);
        self.node("Lean.Parser.Term.app", vec![f, a])
    }
    pub(super) fn capp(&mut self, c: &str, args: Vec<Syntax>) -> Syntax {
        let f = self.cid(c);
        self.app(f, args)
    }
    pub(super) fn explicit(&mut self, c: &str) -> Syntax {
        let i = self.cid(c);
        self.node("Lean.Parser.Term.explicit", vec![Syntax::atom("@"), i])
    }
    fn str_lit(&mut self, s: &str) -> Syntax {
        let q = quote_str(s);
        self.node("str", vec![Syntax::atom(&q)])
    }
    fn num_lit(&mut self, k: u64) -> Syntax {
        self.node("num", vec![Syntax::atom(&k.to_string())])
    }
    fn hole(&mut self) -> Syntax {
        self.node("Lean.Parser.Term.hole", vec![Syntax::atom("_")])
    }
    fn fun1(&mut self, x: Name, body: Syntax) -> Syntax {
        let b = self.null(vec![s_ident(x)]);
        let t = self.null(vec![]);
        let basic = self.node("Lean.Parser.Term.basicFun", vec![b, t, Syntax::atom("=>"), body]);
        self.node("Lean.Parser.Term.fun", vec![Syntax::atom("fun"), basic])
    }

    fn paren(&mut self, term: Syntax, scope: Name) -> Syntax {
        let info = self.node("hygieneInfo", vec![s_ident(scope)]);
        let open = self.node("Lean.Parser.Term.hygienicLParen", vec![Syntax::atom("("), info]);
        self.node("Lean.Parser.Term.paren", vec![open, term, Syntax::atom(")")])
    }

    /// A local binding in a quotation expansion.
    fn binding(&mut self, keyword: &str, x: Syntax, v: Syntax, b: Syntax) -> Syntax {
        let lid = self.node("Lean.Parser.Term.letId", vec![x]);
        let (n1, n2) = (self.null(vec![]), self.null(vec![]));
        let id_decl = self.node("Lean.Parser.Term.letIdDecl", vec![lid, n1, n2, Syntax::atom(":="), v]);
        let decl = self.node("Lean.Parser.Term.letDecl", vec![id_decl]);
        let cfg_args = self.null(vec![]);
        let cfg = self.node("Lean.Parser.Term.letConfig", vec![cfg_args]);
        let semi = self.null(vec![Syntax::atom(";")]);
        self.node(&format!("Lean.Parser.Term.{keyword}"), vec![Syntax::atom(keyword), cfg, decl, semi, b])
    }

    // `quote` of values (Lean's `Quote` instances).
    fn q_bool(&mut self, b: bool) -> Syntax {
        self.cid(if b { "Bool.true" } else { "Bool.false" })
    }
    pub(super) fn q_name(&mut self, n: Name) -> Syntax {
        let names = &self.h.st_ref().names;
        let parts = names.parts(n);
        let escaped: Option<Vec<String>> = if parts.is_empty() {
            None
        } else {
            parts.iter().map(|p| match p {
                Part::Str(s) => escape_part(names.sym_str(*s)),
                Part::Num(_) => None,
            }).collect()
        };
        match escaped {
            Some(ss) => {
                let lit = format!("`{}", ss.join("."));
                let l = self.node("name", vec![Syntax::atom(&lit)]);
                self.node("Lean.Parser.Term.quotedName", vec![l])
            }
            None => self.quote_name_mk(n),
        }
    }
    /// `quoteNameMk`.
    fn quote_name_mk(&mut self, n: Name) -> Syntax {
        if n.is_anon() {
            return self.cid("Lean.Name.anonymous");
        }
        let pre = self.h.st_ref().names.prefix(n);
        let p = self.quote_name_mk(pre);
        match self.h.st_ref().names.part(n) {
            Part::Str(s) => {
                let s = self.h.st_ref().names.sym_str(s).to_string();
                let s = self.str_lit(&s);
                self.capp("Lean.Name.mkStr", vec![p, s])
            }
            Part::Num(k) => {
                let k = self.num_lit(k);
                self.capp("Lean.Name.mkNum", vec![p, k])
            }
        }
    }
    fn q_list(&mut self, xs: Vec<Syntax>) -> Syntax {
        let mut out = self.cid("List.nil");
        for x in xs.into_iter().rev() {
            out = self.capp("List.cons", vec![x, out]);
        }
        out
    }
    fn q_array(&mut self, xs: Vec<Syntax>) -> Syntax {
        if xs.len() <= 8 {
            let c = format!("Array.mkArray{}", xs.len());
            self.capp(&c, xs)
        } else {
            let l = self.q_list(xs);
            self.capp("List.toArray", vec![l])
        }
    }
    fn q_names(&mut self, ks: &[Name]) -> Syntax {
        let xs = ks.iter().map(|k| self.q_name(*k)).collect();
        self.q_list(xs)
    }

    /// The elaborator's tree of `stx`, quotations and syntax matches expanded.
    pub fn conv(&mut self, stx: &Stx) -> R<Syntax> {
        match stx {
            Stx::Missing => Ok(Syntax::missing()),
            Stx::Atom(i, v) => Ok(Syntax::with_info(Node::Atom(v.clone()), *i)),
            Stx::Ident(i, _, n, pre) => Ok(Syntax::with_info(Node::Ident(*n, pre.clone()), *i)),
            Stx::Node(i, k, args) => {
                let kind = self.kind(stx);
                // Quotation prechecking and nested-action lifting inspect the original syntax: the latter's
                // delimiters (`liftNestedActionDelimiter`), whose contents the do elaborator lifts from, `return`,
                // `unless`, `try` and `for` included as the terms that become `do` blocks.
                if matches!(kind.as_str(), "Lean.Parser.Term.precheckedQuot" | "Lean.Parser.Term.do" | "Lean.Parser.Term.doSeqIndent"
                    | "Lean.Parser.Term.doSeqBracketed" | "Lean.Parser.Term.termReturn" | "Lean.Parser.Term.termUnless"
                    | "Lean.Parser.Term.termTry" | "Lean.Parser.Term.termFor") {
                    return Ok(stx.to_syntax());
                }
                if self.is_quot(stx) || kind == "Lean.Parser.Tactic.quotSeq" {
                    // The enclosing parenthesis expands its `·`s before the quotation adds its own binders.
                    if self.h.has_cdot(stx) {
                        return Ok(stx.to_syntax());
                    }
                    return self.expand_quotation(stx, H::quot_vars);
                }
                if kind == "Lean.Parser.Term.match"
                    && let Some(r) = self.match_syntax(stx)
                {
                    return r.map(|e| spanned(stx, e));
                }
                // `set_option hygiene v in e`: `e`'s quotations under the option.
                if kind == "Lean.Parser.Term.set_option"
                    && let Stx::Ident(_, _, option, _) = &arg(stx, 1)
                    && self.h.st_ref().names.display(self.h.st_ref().names.erase_macro_scopes(*option)) == "hygiene"
                    && let Some(value) = first_atom(&arg(stx, 3)).and_then(|v| match &*v { "true" => Some(true), "false" => Some(false), _ => None })
                {
                    let outer = self.hygiene.replace(value);
                    let a = args.iter().map(|x| self.conv(x)).collect::<R<Vec<_>>>();
                    self.hygiene = outer;
                    return Ok(Syntax::with_info(Node::Node(*k, a?), *i));
                }
                if kind == "Lean.Parser.Term.fun" && self.is_fun_match_quot(stx) {
                    return self.fun_match_alts(stx).map(|e| spanned(stx, e));
                }
                // Equation alternatives can become a term `match` during elaboration, including in
                // local declarations. Preserve quotation patterns for that match's syntax elaborator.
                if kind == "Lean.Parser.Term.matchAlts" && arg(stx, 0).args().iter().any(|alt| self.has_quot_pat(alt)) {
                    return self.conv_match_alts(stx, false);
                }
                // A `do` `match`'s patterns are the `do` elaborator's, which makes a syntax match of them a term
                // `match` (`expand_syntax_match`).
                // Preserve patterns until their enclosing syntax expands to a match.
                let pat_at = match kind.as_str() {
                    "Lean.Parser.Term.doLetElse" => Some(3),
                    "Lean.Parser.Term.doPatDecl" => Some(0),
                    "Lean.Parser.Term.doIfLet" => Some(1),
                    "Lean.term_Matches_|" => Some(2),
                    _ => None,
                };
                if let Some(at) = pat_at {
                    let syntax_match = self.is_quot_pat(&args[at]);
                    let a = args.iter().enumerate().map(|(j, x)| {
                        if j == at { return self.conv_pattern(x); }
                        // The alternative sequences of a syntax match elaborate once per emitted branch.
                        if syntax_match && ((kind == "Lean.Parser.Term.doLetElse" && j >= 7)
                            || (kind == "Lean.Parser.Term.doPatDecl" && j == 4)) {
                            return Ok(x.to_syntax());
                        }
                        self.conv(x)
                    }).collect::<R<Vec<_>>>()?;
                    return Ok(Syntax::with_info(Node::Node(*k, a), *i));
                }
                if kind == "Lean.Parser.Term.doMatch" || kind == "Lean.Parser.Term.doCatchMatch" {
                    let last = args.len() - 1;
                    let mut a = args[..last].iter().map(|x| self.conv(x)).collect::<R<Vec<_>>>()?;
                    let syntax_match = arg(&args[last], 0).args().iter().any(|alt| self.has_quot_pat(alt));
                    a.push(self.conv_match_alts(&args[last], syntax_match)?);
                    return Ok(Syntax::node(*k, a));
                }
                let a = args.iter().map(|x| self.conv(x)).collect::<R<Vec<_>>>()?;
                Ok(Syntax::with_info(Node::Node(*k, a), *i))
            }
        }
    }

    /// `Syntax.isQuot`.
    pub fn is_quot(&self, stx: &Stx) -> bool {
        stx.node_kind().is_some_and(|k| is_quotation_kind(&self.h.st_ref().names, k))
    }
    /// `getQuotContent`.
    fn quot_content(&self, stx: &Stx) -> Stx {
        let stx = if stx.args().len() == 1 { arg(stx, 0) } else { stx.clone() };
        if self.kind(&stx) == "Lean.Parser.Term.dynamicQuot" { arg(&stx, 3) } else { arg(&stx, 1) }
    }

    pub fn quot_content_pub(&self, stx: &Stx) -> Stx {
        self.quot_content(stx)
    }
    pub fn fresh_pub(&mut self, base: &str) -> Name {
        self.fresh(base)
    }
    pub fn pat_pub(&mut self, p: &Stx) -> R<Pat> {
        self.pat(p)
    }
    pub fn fun_pub(&mut self, x: Name, body: Syntax) -> Syntax {
        self.fun1(x, body)
    }
    /// `throw e` for the exception constant `e`.
    pub fn throw_unsupported(&mut self, e: &str) -> Syntax {
        let ex = self.cid(e);
        self.capp("MonadExcept.throw", vec![ex])
    }

    /// `getQuotKind`.
    fn quot_kind(&mut self, stx: &Stx) -> R<Name> {
        let k = self.kind(stx);
        Ok(match k.as_str() {
            "Lean.Parser.Command.quot" => self.n("command"),
            "Lean.Parser.Term.quot" => self.n("term"),
            "Lean.Parser.Tactic.quot" => self.n("tactic"),
            "Lean.Parser.Tactic.quotSeq" => self.n("tactic.seq"),
            "Lean.Parser.Term.dynamicQuot" => {
                // `withoutExporting <| elabParserName id`.
                let outer = self.h.set_exporting(false);
                let r = super::descr::quot_kind_of(self.h, &arg(stx, 1));
                self.h.set_exporting(outer);
                return r;
            }
            _ => {
                let kn = stx.node_kind().unwrap();
                if self.h.st_ref().names.last_str(kn) == Some("quot") {
                    self.h.st_ref().names.prefix(kn)
                } else {
                    return Err(format!("unexpected quotation kind {k}").into());
                }
            }
        })
    }

    /// `stxQuot.expand`.
    pub(super) fn expand_quotation(&mut self, source: &Stx, binders: impl FnOnce(&mut H) -> [Name; 3]) -> R<Syntax> {
        let stx = if source.args().len() == 1 { arg(source, 0) } else { source.clone() };
        let kind = self.quot_kind(&stx)?;
        let content = self.quot_content(&stx);
        let outer = std::mem::replace(&mut self.qvars, binders(self.h));
        let result = self.quote_syntax(&content).and_then(|body| self.mk_syntax_quotation(body, kind));
        self.qvars = outer;
        result.map(|expanded| spanned(source, expanded))
    }

    /// `mkSyntaxQuotation`.
    fn mk_syntax_quotation(&mut self, stx: Syntax, kind: Name) -> R<Syntax> {
        let [info, scp, ctx] = self.qvars;
        let info_base = self.n("info");
        let scope = self.h.st().names.strip_prefix(info_base, info).expect("quotation binder scope");
        let k = self.q_name(kind);
        let mk = self.explicit("Lean.TSyntax.mk");
        let t = self.app(mk, vec![k, stx]);
        let t = self.paren(t, scope);
        let pure = self.capp("Pure.pure", vec![t]);
        let f3 = self.fun1(ctx, pure);
        let f3 = self.paren(f3, scope);
        let get_ctx = self.cid("Lean.MonadQuotation.getContext");
        let b3 = self.capp("Bind.bind", vec![get_ctx, f3]);
        let f2 = self.fun1(scp, b3);
        let f2 = self.paren(f2, scope);
        let get_scp = self.cid("Lean.MonadQuotation.getCurrMacroScope");
        let b2 = self.capp("Bind.bind", vec![get_scp, f2]);
        let f1 = self.fun1(info, b2);
        let f1 = self.paren(f1, scope);
        let get_info = self.cid("Lean.MonadRef.mkInfoFromRefPos");
        Ok(self.capp("Bind.bind", vec![get_info, f1]))
    }

    fn antiquot_kind(&self, stx: &Stx) -> Option<(Name, bool)> {
        let k = stx.node_kind()?;
        let names = &self.h.st_ref().names;
        if names.last_str(k) != Some("antiquot") {
            return None;
        }
        let p = names.prefix(k);
        if names.last_str(p) == Some("pseudo") { Some((names.prefix(p), true)) } else { Some((p, false)) }
    }
    fn is_antiquot(&self, stx: &Stx) -> bool {
        self.antiquot_kind(stx).is_some()
    }
    /// `isAntiquots`.
    fn is_antiquots(&self, stx: &Stx) -> bool {
        self.is_antiquot(stx) || (kind_is(self.h, stx, "choice") && !stx.args().is_empty() && stx.args().iter().all(|a| self.is_antiquot(a)))
    }
    fn canonical_antiquot(&self, stx: &Stx) -> Stx {
        if kind_is(self.h, stx, "choice") { arg(stx, 0) } else { stx.clone() }
    }
    fn is_escaped(&self, stx: &Stx) -> bool {
        !arg(stx, 1).args().is_empty()
    }
    /// `antiquotKinds`.
    fn antiquot_kinds(&self, stx: &Stx) -> Vec<(Name, bool)> {
        if kind_is(self.h, stx, "choice") {
            stx.args().iter().filter_map(|a| self.antiquot_kind(a)).collect()
        } else {
            self.antiquot_kind(stx).into_iter().collect()
        }
    }
    /// `getAntiquotTerm`: the term after `$`.
    fn antiquot_term(&mut self, stx: &Stx) -> Stx {
        let e = if self.is_antiquot(stx) { arg(stx, 2) } else { arg(stx, 3) };
        match &e {
            Stx::Ident(..) => e,
            Stx::Atom(..) => {
                let k = self.n("Lean.Parser.Term.hole");
                Stx::node(k, vec![e])
            }
            _ => arg(&e, 1),
        }
    }
    fn suffix_splice_kind(&self, stx: &Stx) -> Option<Name> {
        let k = stx.node_kind()?;
        let names = &self.h.st_ref().names;
        (names.last_str(k) == Some("antiquot_suffix_splice")).then(|| names.prefix(k))
    }
    fn splice_kind(&self, stx: &Stx) -> Option<Name> {
        let k = stx.node_kind()?;
        let names = &self.h.st_ref().names;
        (names.last_str(k) == Some("antiquot_scope")).then(|| names.prefix(k))
    }
    fn is_token_antiquot(&self, stx: &Stx) -> bool {
        kind_is(self.h, stx, "token_antiquot")
    }

    /// The variables of the antiquotations inside a `$[…]` splice (`getAntiquotationIds`).
    fn splice_ids(&mut self, splice: &Stx) -> R<Vec<Name>> {
        let ids = antiquotation_ids(&mut self.h.st().names, splice)?;
        Ok(ids.iter().filter_map(|id| id.ident_name()).collect())
    }

    /// `getAntiquotSpliceContents`.
    fn splice_contents(&self, splice: &Stx) -> Vec<Stx> {
        arg(splice, 3).args().to_vec()
    }

    /// `getSepFromSplice`: the separator of a `sepBy` splice, its suffix without the `*`.
    fn splice_sep(&self, splice: &Stx) -> R<Arc<str>> {
        let suffix = if self.splice_kind(splice).is_some() { arg(splice, 5) } else { arg(splice, 1) };
        let Stx::Atom(_, text) = &suffix else { return Err("a splice without its suffix".into()) };
        let mut sep: String = text.to_string();
        sep.pop();
        Ok(sep.into())
    }

    /// The last component of a splice's kind: `optional`, `many` or `sepBy`.
    fn splice_suffix(&self, kind: Name) -> R<&'static str> {
        match self.h.st_ref().names.last_str(kind) {
            Some("optional") => Ok("optional"),
            Some("many") => Ok("many"),
            Some("sepBy") => Ok("sepBy"),
            _ => Err("invalid antiquotation suffix splice kind".into()),
        }
    }

    /// The variable an antiquotation binds in a pattern: none for `$_`.
    fn pattern_var(&mut self, antiquot: &Stx) -> R<Option<Name>> {
        let t = self.antiquot_term(antiquot);
        match &t {
            Stx::Ident(_, _, x, _) => Ok(Some(*x)),
            _ if kind_is(self.h, &t, "Lean.Parser.Term.hole") => Ok(None),
            _ => Err("unsupported antiquotation kind in pattern".into()),
        }
    }

    /// A macro alternative's pattern as the native expansion tests it: `getHeadInfo`'s tests, the arguments' patterns
    /// below a node. `x@p` is not covered.
    pub fn native_pattern(&mut self, pat: &Pat) -> R<super::native_macro::Pat> {
        use super::native_macro::Pat as N;
        match pat {
            Pat::Hole => Ok(N::Any(None)),
            Pat::Var(x) => Ok(N::Any(Some(*x))),
            Pat::At(..) => Err("native macro: an `x@p` pattern".into()),
            Pat::Quot(quoted) => self.native_quoted(quoted),
        }
    }

    /// The pattern of quoted syntax, by `getHeadInfo`'s cases in their order.
    fn native_quoted(&mut self, quoted: &Stx) -> R<super::native_macro::Pat> {
        use super::native_macro::Pat as N;
        if matches!(quoted, Stx::Atom(..)) || kind_is(self.h, quoted, "patternIgnore") {
            return Ok(N::Any(None));
        }
        if self.is_token_antiquot(quoted) {
            // `have $(getAntiquotTerm quoted) := __discr`: an identifier binds the token, `_` nothing.
            return Ok(N::Any(self.pattern_var(quoted)?));
        }
        if self.is_antiquots(quoted) && !self.is_escaped(&self.canonical_antiquot(quoted)) {
            let kinds = self.antiquot_kinds(quoted);
            let c = self.canonical_antiquot(quoted);
            let x = self.pattern_var(&c)?;
            let unnamed = super::is_none(self.h, &arg(&c, 3));
            return Ok(if unnamed || kinds.iter().all(|k| k.1) { N::Any(x) } else { N::Kinds(kinds.iter().map(|k| k.0).collect(), x) });
        }
        if self.suffix_splice_kind(quoted).is_some() || self.splice_kind(quoted).is_some() {
            return Err("unexpected antiquotation splice".into());
        }
        let args = quoted.args();
        if let [only] = args
            && let Some(kind) = self.suffix_splice_kind(only)
        {
            // `$x?`, `$xs*`, `$xs,*`: no test.
            let inner = arg(only, 0);
            let x = self.pattern_var(&self.canonical_antiquot(&inner))?;
            return Ok(match self.splice_suffix(kind)? {
                "optional" => N::Opt(x),
                "many" => N::Many(x),
                _ => N::Sep(x),
            });
        }
        if let [only] = args
            && let Some(kind) = self.splice_kind(only)
        {
            // `$[…]?`, `$[…]*`, `$[…],*`.
            let contents = self.splice_contents(only);
            let ids = self.splice_ids(only)?;
            let null = self.n("null");
            return Ok(match self.splice_suffix(kind)? {
                "optional" => N::OptScope(Box::new(self.native_quoted(&Stx::node(null, contents))?), ids),
                suffix => {
                    let each = match contents.as_slice() {
                        [one] => one.clone(),
                        _ => Stx::node(null, contents),
                    };
                    N::ManyScope { each: Box::new(self.native_quoted(&each)?), ids, sep: suffix == "sepBy" }
                }
            });
        }
        if let Some(at) = args.iter().position(|a| self.suffix_splice_kind(a).is_some() || self.splice_kind(a).is_some()) {
            // The arguments before the splice, the ones it takes as a node of their own, the ones after it.
            let null = self.n("null");
            let prefix = args[..at].iter().map(|a| self.native_quoted(a)).collect::<R<Vec<_>>>()?;
            let slice = self.native_quoted(&Stx::node(null, vec![args[at].clone()]))?;
            let suffix = args[at + 1..].iter().map(|a| self.native_quoted(a)).collect::<R<Vec<_>>>()?;
            return Ok(N::Slice { prefix, slice: Box::new(slice), suffix });
        }
        // Not an antiquotation, or an escaped one: the shape of the head.
        let quoted = if self.is_antiquot(quoted) {
            let mut a = quoted.args().to_vec();
            let mut esc = arg(quoted, 1).args().to_vec();
            esc.pop();
            let null = self.n("null");
            a[1] = Stx::node(null, esc);
            Stx::node(quoted.node_kind().unwrap(), a)
        } else {
            quoted.clone()
        };
        if let Stx::Ident(_, _, id, _) = &quoted {
            return Ok(N::Ident(*id));
        }
        let kind = quoted.node_kind().ok_or("native macro: missing syntax in a pattern")?;
        let kd = self.h.st_ref().names.display(kind);
        if ["str", "num", "scientific", "char", "name", "fieldIdx"].contains(&kd.as_str()) {
            let Stx::Atom(_, v) = arg(&quoted, 0) else { return Err("literal pattern".into()) };
            return Ok(N::Lit(kind, v.clone()));
        }
        let args = quoted.args().iter().map(|a| self.native_quoted(a)).collect::<R<Vec<_>>>()?;
        Ok(if kd == "null" { N::Null(args) } else { N::Node(kind, args) })
    }

    /// The variable of an antiquotation in a template: the antiquotations of other terms run code.
    fn template_var(&mut self, antiquot: &Stx) -> R<Name> {
        match &self.antiquot_term(antiquot) {
            Stx::Ident(_, _, x, _) => Ok(*x),
            _ => Err("native macro: an antiquotation of a term".into()),
        }
    }

    /// A quotation's content as the native expansion builds it (`quote_syntax` without code): its antiquotations of
    /// variables, its optional parts and repetitions, its identifiers with their preresolved names. Antiquotations
    /// of other terms are not covered: they run code.
    pub fn native_template(&mut self, stx: &Stx) -> R<super::native_macro::Tmpl> {
        use super::native_macro::Tmpl as T;
        match stx {
            Stx::Ident(_, _, val, own) => {
                // Without hygiene: no macro scope, and only the identifier's own preresolution.
                let hygienic = self.hygiene();
                let pre = if hygienic { self.preresolve(*val, own) } else { own.to_vec() };
                Ok(T::Ident(*val, pre, hygienic))
            }
            Stx::Atom(_, v) => Ok(T::Atom(v.clone())),
            Stx::Missing => Err("missing syntax in a quotation".into()),
            Stx::Node(_, k, args) => {
                if self.is_quot(stx) {
                    return Err("native macro: a nested quotation".into());
                }
                if self.is_antiquots(stx) && !self.is_escaped(&self.canonical_antiquot(stx)) {
                    let c = self.canonical_antiquot(stx);
                    let x = self.template_var(&c)?;
                    // The quotation's elaboration coerces an identifier to the antiquotation's kind; of Init's
                    // coercions, only `declId`'s builds a node.
                    let decl_id = self.n("Lean.Parser.Command.declId");
                    let coe = self.antiquot_kinds(stx).iter().any(|&(k, pseudo)| k == decl_id && !pseudo)
                        .then(|| super::native_macro::IdentNode { kind: decl_id, null: self.n("null") });
                    return Ok(T::Var(x, coe));
                }
                if self.is_token_antiquot(stx) && !self.is_escaped(stx) {
                    // `tk%$x`: the token at the position of what `x` is bound to.
                    let Stx::Atom(_, text) = arg(stx, 0) else { return Err("native macro: a token antiquotation of a node".into()) };
                    let x = self.template_var(stx)?;
                    return Ok(T::AtomAt(text, x));
                }
                if self.suffix_splice_kind(stx).is_some() || self.splice_kind(stx).is_some() {
                    return Err("native macro: an antiquotation splice outside a sequence".into());
                }
                let null = self.n("null");
                // `unescapeAntiquot`.
                let mut args: Vec<Stx> = args.to_vec();
                if self.is_antiquot(stx) {
                    let mut esc = arg(stx, 1).args().to_vec();
                    esc.pop();
                    args[1] = Stx::node(null, esc);
                }
                let mut out = Vec::with_capacity(args.len());
                for a in &args {
                    if let Some(kind) = self.suffix_splice_kind(a) {
                        if *k != null {
                            return Err("native macro: an antiquotation splice outside a sequence".into());
                        }
                        let inner = arg(a, 0);
                        let x = self.template_var(&self.canonical_antiquot(&inner))?;
                        out.push(match self.splice_suffix(kind)? {
                            "optional" => T::Opt(x),
                            "many" => T::Many(x),
                            _ => T::Sep(x, self.splice_sep(a)?),
                        });
                    } else if let Some(kind) = self.splice_kind(a) {
                        if *k != null {
                            return Err("native macro: an antiquotation splice outside a sequence".into());
                        }
                        let ids = self.splice_ids(a)?;
                        if ids.is_empty() {
                            return Err("antiquotation splice must contain at least one antiquotation".into());
                        }
                        let contents = self.splice_contents(a).iter().map(|c| self.native_template(c)).collect::<R<Vec<_>>>()?;
                        out.push(match self.splice_suffix(kind)? {
                            "optional" => T::OptScope(contents, ids),
                            suffix => {
                                // Each repetition is the first of the contents (`inner[0]!`).
                                let each = contents.into_iter().next().ok_or("an empty antiquotation splice")?;
                                let sep = if suffix == "sepBy" { Some(self.splice_sep(a)?) } else { None };
                                T::ManyScope { each: Box::new(each), ids, sep }
                            }
                        });
                    } else {
                        out.push(self.native_template(a)?);
                    }
                }
                Ok(T::Node(*k, out))
            }
        }
    }

    /// The names a quotation preresolves its identifier `val` to (`getPreresolved` at the quotation): the global
    /// constants it resolves to with their fields, a section variable (or one followed by fields) by its unique name
    /// (the macro scopes belonging to the variable, not the fields), the namespaces it names, then the names the
    /// identifier was preresolved to already (`own`).
    pub fn preresolve(&mut self, val: Name, own: &[Pre]) -> Vec<Pre> {
        let mut pre: Vec<Pre> = self.h.resolve_global(val).into_iter().map(|(c, fields)| Pre::Decl(c, fields.into_iter().map(Arc::from).collect())).collect();
        let (mut id, scopes) = {
            let names = &mut self.h.st().names;
            if names.has_macro_scopes(val) {
                let b = names.erase_macro_scopes(val);
                (b, names.strip_prefix(b, val))
            } else {
                (val, None)
            }
        };
        let mut projs: Vec<String> = Vec::new();
        while let Some(s) = self.h.st_ref().names.last_str(id).map(|s| s.to_string()) {
            let full = match scopes {
                Some(sc) => self.h.st().names.append(id, sc),
                None => id,
            };
            if let Some(uid) = self.h.section_var_uid(full) {
                pre.push(Pre::Decl(uid, projs.into_iter().map(Arc::from).collect()));
                break;
            }
            projs.insert(0, s);
            id = self.h.st_ref().names.prefix(id);
        }
        for ns in self.h.resolve_namespace(val) {
            pre.push(Pre::Namespace(ns));
        }
        pre.extend(own.iter().cloned());
        pre
    }

    fn quote_syntax(&mut self, stx: &Stx) -> R<Syntax> {
        let info = Syntax::ident(self.qvars[0]);
        match stx {
            Stx::Ident(source_info, (a, b), val, own) => {
                // Original text can be empty, as in an identifier inserted by the hygiene parser.
                let raw = if a < b || matches!(source_info, Info::Orig { .. }) {
                    self.h.source()[*a as usize..*b as usize].to_string()
                } else {
                    crate::pretty::names::to_string(&self.h.st_ref().names, *val)
                };
                // Without hygiene: no macro scope, and only the identifier's own preresolution.
                let pres = if self.hygiene() { self.preresolve(*val, own) } else { own.to_vec() };
                let mut pre = Vec::new();
                for p in pres {
                    pre.push(match p {
                        Pre::Namespace(ns) => {
                            let n = self.q_name(ns);
                            self.capp("Lean.Syntax.Preresolved.namespace", vec![n])
                        }
                        Pre::Decl(d, fields) => {
                            let n = self.q_name(d);
                            let fs: Vec<Syntax> = fields.iter().map(|f| self.str_lit(f)).collect();
                            let fs = self.q_list(fs);
                            self.capp("Lean.Syntax.Preresolved.decl", vec![n, fs])
                        }
                    });
                }
                let raw = self.str_lit(&raw);
                let raw = self.capp("String.toRawSubstring'", vec![raw]);
                let v = self.q_name(*val);
                let (ctx, scp) = (Syntax::ident(self.qvars[2]), Syntax::ident(self.qvars[1]));
                let scoped = if self.hygiene() { self.capp("Lean.addMacroScope", vec![ctx, v, scp]) } else { v };
                let pre = self.q_list(pre);
                Ok(self.capp("Lean.Syntax.ident", vec![info, raw, scoped, pre]))
            }
            Stx::Atom(_, v) => {
                let v = self.str_lit(v);
                Ok(self.capp("Lean.Syntax.atom", vec![info, v]))
            }
            Stx::Missing => Err("missing syntax in a quotation".into()),
            Stx::Node(_, k, args) => {
                if self.is_antiquots(stx) && !self.is_escaped(&self.canonical_antiquot(stx)) {
                    let ks: Vec<Name> = self.antiquot_kinds(stx).into_iter().map(|x| x.0).collect();
                    let ks = self.q_names(&ks);
                    let c = self.canonical_antiquot(stx);
                    let t = self.antiquot_term(&c);
                    let t = self.conv(&t)?;
                    let raw = self.explicit("Lean.TSyntax.raw");
                    return Ok(self.app(raw, vec![ks, t]));
                }
                if self.is_token_antiquot(stx) && !self.is_escaped(stx) {
                    let Stx::Atom(_, val) = arg(stx, 0) else { return Err(super::Error::at(stx, "expected token")) };
                    let t = self.antiquot_term(stx);
                    let t = self.conv(&t)?;
                    let canonical = s_ident(self.n("canonical"));
                    let tru = self.cid("Bool.true");
                    let named = self.node("Lean.Parser.Term.namedArgument", vec![Syntax::atom("("), canonical, Syntax::atom(":="), tru, Syntax::atom(")")]);
                    let from = self.capp("Lean.SourceInfo.fromRef", vec![t, named]);
                    let v = self.str_lit(&val);
                    return Ok(self.capp("Lean.Syntax.atom", vec![from, v]));
                }
                // Splices belong in a `many` node; an escaped one (`$$x*` in a nested quotation) is quoted as syntax.
                if self.suffix_splice_kind(stx).is_some() && !self.is_escaped(&self.canonical_antiquot(&arg(stx, 0)))
                    || self.splice_kind(stx).is_some() && !self.is_escaped(stx)
                {
                    return Err(super::Error::at(stx, "unexpected antiquotation splice"));
                }
                // `unescapeAntiquot`.
                let mut args: Vec<Stx> = args.to_vec();
                if self.is_antiquot(stx) {
                    let mut esc = arg(stx, 1).args().to_vec();
                    esc.pop();
                    let null = self.n("null");
                    args[1] = Stx::node(null, esc);
                }
                let null = self.h.st().names.of("null");
                // The arguments: elements, or an array once a splice is appended (`ArrayStxBuilder`).
                let mut elems: Vec<Syntax> = Vec::new();
                let mut arr: Option<Syntax> = None;
                for a in &args {
                    if *k == null
                        && let Some(sk) = self.suffix_splice_kind(a)
                    {
                        let inner = arg(a, 0);
                        if !self.is_escaped(&self.canonical_antiquot(&inner)) {
                            let ks: Vec<Name> = self.antiquot_kinds(&inner).into_iter().map(|x| x.0).collect();
                            let c = self.canonical_antiquot(&inner);
                            let val = self.antiquot_term(&c);
                            let val = self.conv(&val)?;
                            let part = match self.h.st_ref().names.display(sk).as_str() {
                                "many" => {
                                    let ks = self.q_names(&ks);
                                    let raw = self.explicit("Lean.TSyntaxArray.raw");
                                    self.app(raw, vec![ks, val])
                                }
                                "sepBy" => {
                                    let Stx::Atom(_, suffix) = arg(a, 1) else { return Err(super::Error::at(a, "unexpected antiquotation splice")) };
                                    let sep = suffix.strip_suffix('*').unwrap_or(&suffix).to_string();
                                    let ks = self.q_names(&ks);
                                    let sep = self.str_lit(&sep);
                                    let f = self.explicit("Lean.Syntax.TSepArray.elemsAndSeps");
                                    self.app(f, vec![ks, sep, val])
                                }
                                // `match Option.map (@TSyntax.raw ks) val with | some x => Array.empty.push x | none => Array.empty`.
                                "optional" => {
                                    let ks = self.q_names(&ks);
                                    let raw = self.explicit("Lean.TSyntax.raw");
                                    let raw = self.app(raw, vec![ks]);
                                    let d = self.capp("Option.map", vec![raw, val]);
                                    let x = self.fresh("x");
                                    let some = self.capp("Option.some", vec![s_ident(x)]);
                                    let empty = self.cid("Array.empty");
                                    let pushed = self.capp("Array.push", vec![empty.clone(), s_ident(x)]);
                                    let none = self.cid("Option.none");
                                    self.mk_match(vec![d], vec![(vec![some], pushed), (vec![none], empty)])
                                }
                                other => return Err(format!("antiquotation suffix splice `{other}`").into()),
                            };
                            let built = match arr.take() {
                                Some(x) => x,
                                None => self.q_array(std::mem::take(&mut elems)),
                            };
                            let append_c = self.n("Array.append");
                            let append_name = if self.h.find(append_c).is_some() { "Array.append" } else { "Array.appendCore" };
                            arr = Some(self.capp(append_name, vec![built, part]));
                            continue;
                        }
                    }
                    if *k == null
                        && let Some(sk) = self.splice_kind(a)
                        && !self.is_escaped(a)
                    {
                        let part = self.quote_splice(sk, a)?;
                        let built = match arr.take() {
                            Some(x) => x,
                            None => self.q_array(std::mem::take(&mut elems)),
                        };
                        let append_c = self.n("Array.append");
                        let append_name = if self.h.find(append_c).is_some() { "Array.append" } else { "Array.appendCore" };
                        arr = Some(self.capp(append_name, vec![built, part]));
                        continue;
                    }
                    let q = self.quote_syntax(a)?;
                    match arr.take() {
                        Some(x) => arr = Some(self.capp("Array.push", vec![x, q])),
                        None => elems.push(q),
                    }
                }
                let kq = self.q_name(*k);
                Ok(match arr {
                    Some(a) => self.capp("Lean.Syntax.node", vec![info, kq, a]),
                    None if (1..=8).contains(&elems.len()) => {
                        let c = format!("Lean.Syntax.node{}", elems.len());
                        let mut all = vec![info, kq];
                        all.extend(elems);
                        self.capp(&c, all)
                    }
                    None => {
                        let a = self.q_array(elems);
                        self.capp("Lean.Syntax.node", vec![info, kq, a])
                    }
                })
            }
        }
    }

    /// `fun | alts`, its alternatives' patterns quotations: `expandMatchAltsIntoMatch`.
    fn is_fun_match_quot(&self, stx: &Stx) -> bool {
        let alts = arg(stx, 1);
        kind_is(self.h, &alts, "Lean.Parser.Term.matchAlts") && arg(&alts, 0).args().iter().any(|alt| self.has_quot_pat(alt))
    }
    fn fun_match_alts(&mut self, stx: &Stx) -> R<Syntax> {
        let alts = arg(&arg(stx, 1), 0).args().to_vec();
        let n = alt_groups(&alts[0]).first().map_or(0, |g| g.len());
        let xs: Vec<Name> = (0..n).map(|_| self.fresh("x")).collect();
        let discrs = xs.iter().map(|x| Syntax::ident(*x)).collect();
        let body = self.compile_alts(discrs, &alts)?;
        let mut out = body;
        for x in xs.into_iter().rev() {
            out = self.fun1(x, out);
        }
        Ok(out)
    }

    /// `match_syntax.expand` on a `match`, `None` when no pattern is a quotation.
    fn match_syntax(&mut self, stx: &Stx) -> Option<R<Syntax>> {
        let alts = arg(&arg(stx, 5), 0).args().to_vec();
        let any_quot = alts.iter().any(|alt| self.has_quot_pat(alt));
        if !any_quot {
            return None;
        }
        let discrs = arg(stx, 3).args().iter().filter(|d| !matches!(d, Stx::Atom(..))).map(|d| self.conv(&arg(d, 1))).collect::<R<Vec<_>>>();
        Some(discrs.and_then(|ds| self.compile_alts(ds, &alts)))
    }

    /// Preserve patterns and any right-hand sides whose elaboration is delayed.
    fn conv_match_alts(&mut self, alts: &Stx, delay_rhs: bool) -> R<Syntax> {
        let Stx::Node(_, k, args) = alts else { return self.conv(alts) };
        let mut out = Vec::new();
        for list in args.iter() {
            let Stx::Node(_, lk, xs) = list else { return Err("unsupported syntax".into()) };
            let mut ys = Vec::new();
            for alt in xs.iter() {
                let Stx::Node(_, ak, a) = alt else { return Err("unsupported syntax".into()) };
                let groups = self.conv_pattern(&a[1])?;
                let rhs = if delay_rhs { a[3].to_syntax() } else { self.conv(&a[3])? };
                ys.push(Syntax::node(*ak, vec![self.conv(&a[0])?, groups, self.conv(&a[2])?, rhs]));
            }
            out.push(Syntax::node(*lk, ys));
        }
        Ok(Syntax::node(*k, out))
    }

    /// A pattern as written, the terms of its antiquotations converted.
    fn conv_pattern(&mut self, p: &Stx) -> R<Syntax> {
        match p {
            Stx::Node(_, k, args) if !self.is_antiquot(p) => Ok(Syntax::node(*k, args.iter().map(|x| self.conv_pattern(x)).collect::<R<Vec<_>>>()?)),
            Stx::Node(_, k, args) => Ok(Syntax::node(*k, args.iter().map(|x| self.conv(x)).collect::<R<Vec<_>>>()?)),
            _ => self.conv(p),
        }
    }

    /// `match_syntax.expand` on a term `match` given as the elaborator's syntax, its right-hand sides as they are.
    pub fn match_syntax_of(&mut self, m: &Syntax) -> R<Syntax> {
        let discrs = m.arg(3).args().iter().filter(|d| d.atom_val().is_none()).map(|d| d.arg(1)).collect();
        // `getQuotKind` on every quotation pattern before compiling them.
        for alt in m.arg(5).arg(0).args() {
            for g in alt.arg(1).args().iter().filter(|g| g.atom_val().is_none()) {
                for p in g.args().iter().filter(|p| p.atom_val().is_none()) {
                    let p = Stx::of_syntax(p);
                    if self.is_quot(&p) {
                        self.quot_kind(&p)?;
                    }
                }
            }
        }
        let mut alts = Vec::new();
        for alt in m.arg(5).arg(0).args() {
            // `expandMatchAlts?`: an alternative for each pattern group.
            for g in alt.arg(1).args().iter().filter(|g| g.atom_val().is_none()) {
                let pats = g.args().iter().filter(|p| p.atom_val().is_none()).map(|p| self.pat(&Stx::of_syntax(p))).collect::<R<Vec<_>>>()?;
                alts.push(Alternative { patterns: pats, rhs: alt.arg(3), reference: Some(alt.arg(0)) });
            }
        }
        self.compile_alternatives(discrs, alts)
    }

    /// Lean's `floatOutAntiquotTerms`: lift non-atomic antiquotation terms inside a splice into `let __stx_lift := e`.
    fn float_out_antiquot_terms(&mut self, stx: &Stx, lets: &mut Vec<(Name, Syntax)>) -> R<Stx> {
        if self.is_antiquots(stx) {
            let canon = self.canonical_antiquot(stx);
            if !self.is_escaped(&canon) {
                let e = self.antiquot_term(&canon);
                if matches!(&e, Stx::Ident(_, _, n, _) if self.h.st_ref().names.prefix(*n).is_anon()) {
                    return Ok(stx.clone());
                }
                let name = self.fresh("__stx_lift");
                lets.push((name, self.conv(&e)?));
                let replace = |stx: &Stx| {
                    let Stx::Node(info, kind, args) = stx else { unreachable!("antiquotation node") };
                    let mut args = args.to_vec();
                    args[2] = Stx::Ident(crate::parse::stx::Info::None, (0, 0), name, Vec::new());
                    Stx::Node(*info, *kind, args.into())
                };
                return Ok(if kind_is(self.h, stx, "choice") {
                    Stx::node(self.n("null"), stx.args().iter().map(replace).collect())
                } else {
                    replace(stx)
                });
            }
        }
        if let Stx::Node(info, k, args) = stx {
            let out = args.iter().map(|c| self.float_out_antiquot_terms(c, lets)).collect::<R<Vec<_>>>()?;
            return Ok(Stx::Node(*info, *k, out.into()));
        }
        Ok(stx.clone())
    }

    /// The array of nodes an antiquotation splice `$[...]?`, `$[...]*` or `$[...],*` in a quotation stands for.
    fn quote_splice(&mut self, sk: Name, splice: &Stx) -> R<Syntax> {
        let mut lets = Vec::new();
        let splice = self.float_out_antiquot_terms(splice, &mut lets)?;
        let ids = antiquotation_ids(&mut self.h.st().names, &splice)?;
        if ids.is_empty() {
            return Err("antiquotation splice must contain at least one antiquotation".into());
        }
        let inner = arg(&splice, 3).args().iter().map(|c| self.quote_syntax(c)).collect::<R<Vec<_>>>()?;
        let kind = self.h.st_ref().names.display(sk);
        let arr = if kind == "optional" {
            let somes = ids.iter().map(|x| self.capp("Option.some", vec![x.clone()])).collect();
            let holes = ids.iter().map(|_| self.hole()).collect();
            let yes = self.q_array(inner);
            let empty = self.cid("Array.empty");
            self.mk_match(ids, vec![(somes, yes), (holes, empty)])
        } else {
            let last = ids.last().unwrap().clone();
            let zipped = ids[..ids.len() - 1].iter().rev().fold(last, |acc, x| self.capp("Array.zip", vec![x.clone(), acc]));
            let tuple = self.mk_tuple(&ids);
            let body = inner.into_iter().next().ok_or("unsupported syntax")?;
            let f = self.fun_pat(tuple, body);
            self.capp("Array.map", vec![f, zipped])
        };
        let mut arr = if kind == "sepBy" {
            let Stx::Atom(_, suffix) = arg(&splice, 5) else { return Err("unsupported syntax".into()) };
            let sep = suffix.strip_suffix('*').unwrap_or(&suffix).to_string();
            let sep = if sep.is_empty() {
                self.cid("Lean.mkNullNode")
            } else {
                let lit = self.str_lit(&sep);
                self.capp("Lean.mkAtom", vec![lit])
            };
            self.capp("Lean.mkSepArray", vec![arr, sep])
        } else {
            arr
        };
        for (a, e) in lets.into_iter().rev() {
            arr = self.binding("let", s_ident(a), e, arr);
        }
        Ok(arr)
    }

    /// `mkTuple`: `Unit.unit`, `e`, or `Prod.mk e₀ (mkTuple es)`.
    fn mk_tuple(&mut self, es: &[Syntax]) -> Syntax {
        match es {
            [] => self.cid("Unit.unit"),
            [e] => e.clone(),
            [e, rest @ ..] => {
                let r = self.mk_tuple(rest);
                self.capp("Prod.mk", vec![e.clone(), r])
            }
        }
    }

    /// `fun p => b` for a binder pattern `p`.
    fn fun_pat(&mut self, p: Syntax, body: Syntax) -> Syntax {
        let b = self.null(vec![p]);
        let t = self.null(vec![]);
        let basic = self.node("Lean.Parser.Term.basicFun", vec![b, t, Syntax::atom("=>"), body]);
        self.node("Lean.Parser.Term.fun", vec![Syntax::atom("fun"), basic])
    }

    /// `match d₀, … with | p₀, … => rhs | …`.
    fn mk_match(&mut self, discrs: Vec<Syntax>, alts: Vec<(Vec<Syntax>, Syntax)>) -> Syntax {
        let comma = |xs: Vec<Syntax>| -> Vec<Syntax> {
            let mut out = Vec::new();
            for (i, x) in xs.into_iter().enumerate() {
                if i > 0 {
                    out.push(Syntax::atom(","));
                }
                out.push(x);
            }
            out
        };
        let ds = discrs
            .into_iter()
            .map(|d| {
                let h = self.null(vec![]);
                self.node("Lean.Parser.Term.matchDiscr", vec![h, d])
            })
            .collect();
        let ds = self.null(comma(ds));
        let alts = alts
            .into_iter()
            .map(|(ps, rhs)| {
                let ps = self.null(comma(ps));
                let groups = self.null(vec![ps]);
                self.node("Lean.Parser.Term.matchAlt", vec![Syntax::atom("|"), groups, Syntax::atom("=>"), rhs])
            })
            .collect();
        let alts = self.null(alts);
        let alts = self.node("Lean.Parser.Term.matchAlts", vec![alts]);
        let (g, m) = (self.null(vec![]), self.null(vec![]));
        self.node("Lean.Parser.Term.match", vec![Syntax::atom("match"), g, m, ds, Syntax::atom("with"), alts])
    }

    /// Whether an alternative has a quotation pattern (`x@` of one included).
    fn has_quot_pat(&self, alt: &Stx) -> bool {
        alt_groups(alt).iter().flatten().any(|p| self.is_quot_pat(p))
    }

    fn is_quot_pat(&self, pat: &Stx) -> bool {
        self.is_quot(pat) || (kind_is(self.h, pat, "Lean.Parser.Term.namedPattern") && self.is_quot(&arg(pat, 3)))
    }

    /// The patterns of a match alternative.
    fn pat(&mut self, p: &Stx) -> R<Pat> {
        if self.is_quot(p) {
            return Ok(Pat::Quot(self.quot_content(p)));
        }
        match self.kind(p).as_str() {
            "Lean.Parser.Term.hole" => Ok(Pat::Hole),
            "Lean.Parser.Term.namedPattern" => {
                let x = super::ident(&arg(p, 0)).ok_or("unsupported pattern")?;
                if !super::is_none(self.h, &arg(p, 2)) {
                    return Err("match (syntax) : unexpected pattern kind namedPattern".into());
                }
                let inner = self.pat(&arg(p, 3))?;
                Ok(Pat::At(x, Box::new(inner)))
            }
            _ => match p {
                Stx::Ident(_, _, n, _) => Ok(Pat::Var(*n)),
                _ => Err(format!("match (syntax) : unexpected pattern kind {}", self.kind(p)).into()),
            },
        }
    }

    /// The alternatives `alts` compiled, one with several pattern groups as one alternative for each, with its
    /// right-hand side (`elabMatch`'s `expandMatchAlts?`, before the syntax match elaborator takes them).
    fn compile_alts(&mut self, discrs: Vec<Syntax>, alts: &[Stx]) -> R<Syntax> {
        // `getQuotKind` on every quotation pattern before compiling them.
        for alt in alts {
            for p in alt_groups(alt).iter().flatten() {
                if self.is_quot(p) {
                    self.quot_kind(p)?;
                }
            }
        }
        let mut out = Vec::new();
        for alt in alts {
            let rhs = self.conv(&arg(alt, 3))?;
            let reference = arg(alt, 0).to_syntax();
            for g in alt_groups(alt) {
                let pats = g.iter().map(|p| self.pat(p)).collect::<R<Vec<_>>>()?;
                out.push(Alternative { patterns: pats, rhs: rhs.clone(), reference: Some(reference.clone()) });
            }
        }
        self.compile_alternatives(discrs, out)
    }
}

/// A match alternative's pattern groups (`| p, q | r, s => rhs`), each its patterns.
pub fn alt_groups(alt: &Stx) -> Vec<Vec<Stx>> {
    arg(alt, 1).args().iter().filter(|g| !matches!(g, Stx::Atom(..))).map(|g| g.args().iter().filter(|p| !matches!(p, Stx::Atom(..))).cloned().collect()).collect()
}

/// The patterns of an alternative with one pattern group.
pub(super) fn alt_pats_iter(alt: &Stx) -> R<impl Iterator<Item = &Stx>> {
    let groups = alt.args().get(1).map_or(&[][..], Stx::args);
    let mut groups = groups.iter().filter(|g| !matches!(g, Stx::Atom(..)));
    let (Some(group), None) = (groups.next(), groups.next()) else {
        return Err("match alternative with several pattern groups".into());
    };
    Ok(group.args().iter().filter(|p| !matches!(p, Stx::Atom(..))))
}

pub fn alt_pats(alt: &Stx) -> R<Vec<Stx>> {
    Ok(alt_pats_iter(alt)?.cloned().collect())
}

/// `String.quote`.
fn quote_str(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            c if (c as u32) < 0x20 || c as u32 == 0x7f => out.push_str(&format!("\\x{:02x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// `Name.escapePart` without forcing: the part as an identifier writes it, `None` when it cannot be written.
fn escape_part(s: &str) -> Option<String> {
    use crate::parse::chars::{is_id_first, is_id_rest};
    let mut cs = s.chars();
    let plain = cs.next().is_some_and(is_id_first) && cs.all(is_id_rest);
    if plain {
        Some(s.to_string())
    } else if !s.contains('»') {
        Some(format!("«{s}»"))
    } else {
        None
    }
}

/// What a head pattern tests (`HeadCheck`).
#[derive(Clone)]
enum Check {
    Unconditional,
    Shape(Vec<Name>, Option<usize>),
    Slice(usize, usize),
    Other(Stx),
}

/// How an alternative's right-hand side binds what its pattern matched.
#[derive(Clone)]
enum Bind {
    None,
    /// `have x := __discr`.
    Var(Syntax),
    /// `have x := @TSyntax.mk ks __discr`.
    TSyntax(Syntax, Vec<Name>),
    /// `have x := @TSyntaxArray.mk ks (Syntax.getArgs __discr)` and the like for splices.
    Splice(Syntax, Vec<Name>, String, String),
    /// `x@p`: `p`'s, then `have x := __discr`.
    At(Name, Box<Bind>),
}

/// `getHeadInfo` of an alternative's first pattern.
#[derive(Clone)]
enum Head {
    /// Matches unconditionally, binding as given.
    Unconditional(Bind),
    /// An antiquotation of the kinds `ks` (`$x:k`), binding `x`.
    Antiquot(Vec<Name>, Bind),
    /// A node of `kind` with the argument patterns, an identifier or a literal (`lit`).
    Node { quoted: Stx, kind: Name, args: Vec<Stx>, ident: bool, lit: bool },
    /// A splice between fixed patterns. Its arguments match a slice of the discriminant's children.
    Slice { prefix: usize, suffix: usize, args: Vec<Stx> },
    /// An optional splice `$[contents]?` as the whole node (`quoted`), binding the antiquotations `ids` in it.
    OptSplice { quoted: Stx, contents: Vec<Stx>, ids: Vec<Syntax> },
    /// A splice `$[contents]*` (`$[contents],*` with `sep_by`) as the whole node (`quoted`), binding the arrays of
    /// the antiquotations `ids` in it.
    ManySplice { quoted: Stx, contents: Vec<Stx>, ids: Vec<Syntax>, sep_by: bool },
    /// `x@p` of a node or splice pattern `p`: `p`'s test and expansion, the right-hand side under `have x := __discr`.
    At(Name, Box<Head>),
}

impl Head {
    /// The head under its `x@` names.
    fn base(&self) -> &Head {
        match self {
            Head::At(_, h) => h.base(),
            h => h,
        }
    }
}

enum MatchResult {
    /// Covered: the alternative's patterns after the test, and whether the test decides it.
    Covered(Alt, bool),
    Uncovered,
    Undecided,
}

impl<H: Host> Q<'_, H> {
    fn head(&mut self, pat: &Pat) -> R<Head> {
        match pat {
            Pat::Hole => Ok(Head::Unconditional(Bind::None)),
            Pat::Var(x) => Ok(Head::Unconditional(Bind::Var(Syntax::ident(*x)))),
            Pat::At(x, p) => Ok(match self.head(p)? {
                Head::Unconditional(b) => Head::Unconditional(Bind::At(*x, Box::new(b))),
                Head::Antiquot(ks, b) => Head::Antiquot(ks, Bind::At(*x, Box::new(b))),
                h => Head::At(*x, Box::new(h)),
            }),
            Pat::Quot(quoted) => {
                if matches!(quoted, Stx::Atom(..)) || kind_is(self.h, quoted, "patternIgnore") {
                    return Ok(Head::Unconditional(Bind::None));
                }
                if self.is_token_antiquot(quoted) {
                    // `have $(getAntiquotTerm quoted) := __discr`: an identifier binds the token, `_` nothing.
                    let t = self.antiquot_term(quoted);
                    return match &t {
                        Stx::Ident(..) => Ok(Head::Unconditional(Bind::Var(t.to_syntax()))),
                        _ if kind_is(self.h, &t, "Lean.Parser.Term.hole") => Ok(Head::Unconditional(Bind::None)),
                        _ => Err("unsupported antiquotation kind in pattern".into()),
                    };
                }
                if self.is_antiquots(quoted) && !self.is_escaped(&self.canonical_antiquot(quoted)) {
                    let kinds = self.antiquot_kinds(quoted);
                    let ks: Vec<Name> = kinds.iter().map(|k| k.0).collect();
                    let c = self.canonical_antiquot(quoted);
                    let t = self.antiquot_term(&c);
                    let b = match &t {
                        Stx::Ident(..) => Bind::TSyntax(t.to_syntax(), ks.clone()),
                        _ if kind_is(self.h, &t, "Lean.Parser.Term.hole") => Bind::None,
                        _ => return Err("unsupported antiquotation kind in pattern".into()),
                    };
                    let unnamed = super::is_none(self.h, &arg(&c, 3));
                    return Ok(if unnamed || kinds.iter().all(|k| k.1) { Head::Unconditional(b) } else { Head::Antiquot(ks, b) });
                }
                if self.suffix_splice_kind(quoted).is_some() || self.splice_kind(quoted).is_some() {
                    return Err(super::Error::at(quoted, "unexpected antiquotation splice"));
                }
                if quoted.args().len() == 1 && let Some(sk) = self.suffix_splice_kind(&arg(quoted, 0)) {
                    let inner = arg(&arg(quoted, 0), 0);
                    let ks: Vec<Name> = self.antiquot_kinds(&inner).into_iter().map(|k| k.0).collect();
                    let c = self.canonical_antiquot(&inner);
                    let t = self.antiquot_term(&c);
                    let sk = self.h.st_ref().names.display(sk);
                    let sep = match arg(&arg(quoted, 0), 1) {
                        Stx::Atom(_, v) => v.strip_suffix('*').unwrap_or(&v).to_string(),
                        _ => String::new(),
                    };
                    return Ok(Head::Unconditional(match &t {
                        Stx::Ident(..) => Bind::Splice(t.to_syntax(), ks, sk, sep),
                        _ if kind_is(self.h, &t, "Lean.Parser.Term.hole") => Bind::None,
                        _ => return Err("unsupported antiquotation kind in pattern".into()),
                    }));
                }
                if quoted.args().len() == 1 && let Some(k) = self.splice_kind(&arg(quoted, 0)) {
                    let k = self.h.st_ref().names.display(k).to_string();
                    let splice = arg(quoted, 0);
                    let contents = arg(&splice, 3).args().to_vec();
                    // The generated binders and their uses share the source identifier. Lean's linter
                    // groups the aliases introduced by the splice by that source range.
                    let ids = antiquotation_ids(&mut self.h.st().names, &splice)?;
                    return Ok(if k == "optional" {
                        Head::OptSplice { quoted: quoted.clone(), contents, ids }
                    } else {
                        Head::ManySplice { quoted: quoted.clone(), contents, ids, sep_by: k == "sepBy" }
                    });
                }
                if let Some(prefix) = quoted.args().iter().position(|a| self.suffix_splice_kind(a).is_some() || self.splice_kind(a).is_some()) {
                    let mut args = quoted.args().to_vec();
                    let suffix = args.len() - prefix - 1;
                    args[prefix] = Stx::node(self.n("null"), vec![args[prefix].clone()]);
                    return Ok(Head::Slice { prefix, suffix, args });
                }
                let quoted = if self.is_antiquot(quoted) {
                    let mut a = quoted.args().to_vec();
                    let mut esc = arg(quoted, 1).args().to_vec();
                    esc.pop();
                    let null = self.n("null");
                    a[1] = Stx::node(null, esc);
                    Stx::node(quoted.node_kind().unwrap(), a)
                } else {
                    quoted.clone()
                };
                let (kind, ident) = match &quoted {
                    Stx::Ident(..) => (self.n("ident"), true),
                    _ => (quoted.node_kind().unwrap(), false),
                };
                let lit = ["str", "num", "scientific", "char", "name", "fieldIdx"].iter().any(|l| self.h.st_ref().names.display(kind) == *l);
                Ok(Head::Node { args: quoted.args().to_vec(), quoted, kind, ident, lit })
            }
        }
    }

    fn check(h: &Head) -> Check {
        match h.base() {
            Head::Unconditional(_) => Check::Unconditional,
            Head::Antiquot(ks, _) => Check::Shape(ks.clone(), None),
            Head::Slice { prefix, suffix, .. } => Check::Slice(*prefix, *suffix),
            Head::Node { quoted, kind, args, ident, lit } => {
                if *ident || *lit { Check::Other(quoted.clone()) } else { Check::Shape(vec![*kind], Some(args.len())) }
            }
            Head::OptSplice { quoted, .. } | Head::ManySplice { quoted, .. } => Check::Other(quoted.clone()),
            Head::At(..) => unreachable!("a base head"),
        }
    }


    /// `noOpMatchAdaptPats`.
    fn adapt(taken: &Check, mut alt: Alt) -> Alt {
        let size = match taken {
            Check::Shape(_, Some(size)) => *size,
            Check::Slice(prefix, suffix) => prefix + 1 + suffix,
            _ => return alt,
        };
        let mut pats = vec![Pat::Hole; size];
        pats.extend(alt.0);
        alt.0 = pats;
        alt
    }

    fn bind_rhs(&mut self, b: &Bind, discr: Name, rhs: Syntax) -> Syntax {
        let d = Syntax::ident(discr);
        match b {
            Bind::None => rhs,
            Bind::Var(x) => self.binding("have", x.clone(), d, rhs),
            Bind::TSyntax(x, ks) => {
                let ks = self.q_names(ks);
                let mk = self.explicit("Lean.TSyntax.mk");
                let v = self.app(mk, vec![ks, d]);
                self.binding("have", x.clone(), v, rhs)
            }
            Bind::Splice(x, ks, kind, sep) => {
                let ks = self.q_names(ks);
                let v = match kind.as_str() {
                    "optional" => {
                        let mk = self.explicit("Lean.TSyntax.mk");
                        let f = self.app(mk, vec![ks]);
                        let opt = self.capp("Lean.Syntax.getOptional?", vec![d]);
                        self.capp("Option.map", vec![f, opt])
                    }
                    "many" => {
                        let mk = self.explicit("Lean.TSyntaxArray.mk");
                        let args = self.capp("Lean.Syntax.getArgs", vec![d]);
                        self.app(mk, vec![ks, args])
                    }
                    _ => {
                        let mk = self.explicit("Lean.Syntax.TSepArray.mk");
                        let sep = self.str_lit(sep);
                        let args = self.capp("Lean.Syntax.getArgs", vec![d]);
                        self.app(mk, vec![ks, sep, args])
                    }
                };
                self.binding("have", x.clone(), v, rhs)
            }
            Bind::At(x, inner) => {
                let r = self.bind_rhs(inner, discr, rhs);
                self.binding("have", Syntax::ident(*x), Syntax::ident(discr), r)
            }
        }
    }

    /// `onMatch` of `head` (the alternative's own head) under the test `taken`, with the alternative's
    /// remaining patterns.
    fn on_match(&mut self, head: &Head, taken: &Check, rest: Alt, discr: Name) -> MatchResult {
        match head {
            Head::At(x, inner) => match self.on_match(inner, taken, rest, discr) {
                MatchResult::Covered((pats, rhs), exh) => {
                    let rhs = self.binding("have", Syntax::ident(*x), Syntax::ident(discr), rhs);
                    MatchResult::Covered((pats, rhs), exh)
                }
                r => r,
            },
            Head::Unconditional(b) => {
                let (pats, rhs) = Self::adapt(taken, rest);
                let rhs = self.bind_rhs(b, discr, rhs);
                MatchResult::Covered((pats, rhs), matches!(taken, Check::Unconditional))
            }
            Head::Antiquot(ks, b) => match taken {
                Check::Shape(ks2, sz) => {
                    if ks2 == ks {
                        let (pats, rhs) = Self::adapt(taken, rest);
                        let rhs = self.bind_rhs(b, discr, rhs);
                        MatchResult::Covered((pats, rhs), sz.is_none())
                    } else {
                        MatchResult::Uncovered
                    }
                }
                _ => MatchResult::Undecided,
            },
            Head::Node { quoted, kind, args, ident, lit } => match taken {
                Check::Other(stx2) => {
                    if *ident || *lit {
                        if quoted.struct_eq(stx2) { MatchResult::Covered(rest, true) } else { MatchResult::Uncovered }
                    } else {
                        MatchResult::Undecided
                    }
                }
                Check::Shape(ks, sz) => {
                    if ks.len() == 1 && ks[0] == *kind && *sz == Some(args.len()) {
                        let (pats, rhs) = rest;
                        let mut all: Vec<Pat> = args.iter().map(|a| Pat::Quot(a.clone())).collect();
                        all.extend(pats);
                        MatchResult::Covered((all, rhs), true)
                    } else {
                        MatchResult::Uncovered
                    }
                }
                Check::Unconditional | Check::Slice(..) => MatchResult::Undecided,
            },
            Head::Slice { prefix, suffix, args } => match taken {
                Check::Slice(p, s) if prefix == p && suffix == s => {
                    let (pats, rhs) = rest;
                    let mut all: Vec<_> = args.iter().cloned().map(Pat::Quot).collect();
                    all.extend(pats);
                    MatchResult::Covered((all, rhs), true)
                }
                Check::Slice(..) => MatchResult::Uncovered,
                _ => MatchResult::Undecided,
            },
            Head::OptSplice { quoted, .. } | Head::ManySplice { quoted, .. } => match taken {
                Check::Other(stx2) if quoted.struct_eq(stx2) => MatchResult::Covered(rest, true),
                _ => MatchResult::Undecided,
            },
        }
    }

    fn pattern_vars(&mut self, pat: &Pat, vars: &mut Vec<Syntax>) -> R<()> {
        match pat {
            Pat::Hole => {}
            Pat::Quot(q) => vars.extend(antiquotation_ids(&mut self.h.st().names, q)?),
            Pat::Var(n) => vars.push(Syntax::ident(*n)),
            Pat::At(n, p) => {
                self.pattern_vars(p, vars)?;
                vars.push(Syntax::ident(*n));
            }
        }
        Ok(())
    }

    fn pattern_syntax(&mut self, pat: &Pat) -> Syntax {
        match pat {
            Pat::Quot(q) => self.node("Lean.Parser.Term.quot", vec![Syntax::atom("`("), q.to_syntax(), Syntax::atom(")")]),
            Pat::Hole => self.hole(),
            Pat::Var(n) => Syntax::ident(*n),
            Pat::At(n, p) => {
                let ty = self.null(vec![]);
                let p = self.pattern_syntax(p);
                self.node("Lean.Parser.Term.namedPattern", vec![Syntax::ident(*n), Syntax::atom("@"), ty, p])
            }
        }
    }

    fn let_delayed(&mut self, name: Syntax, binders: Vec<Syntax>, rhs: Syntax, body: Syntax) -> Syntax {
        let id = self.node("Lean.Parser.Term.letId", vec![name]);
        let binders = self.null(binders);
        let ty = self.null(vec![]);
        let decl = self.node("Lean.Parser.Term.letIdDecl", vec![id, binders, ty, Syntax::atom(":="), rhs]);
        let decl = self.node("Lean.Parser.Term.letDecl", vec![decl]);
        let semi = self.null(vec![Syntax::atom(";")]);
        self.node("Lean.Parser.Term.let_delayed", vec![Syntax::atom("let_delayed"), decl, semi, body])
    }

    /// Lean's `deduplicate`: both branches may use this alternative. Bind its RHS once, taking
    /// the variables of its patterns (or Unit so it is evaluated only in the selected branch).
    fn deduplicate(&mut self, alt: &Alt, lets: &mut Vec<(Syntax, Vec<Syntax>, Syntax)>) -> R<Alt> {
        let (pats, rhs) = alt;
        if rhs.kind() == self.n("Lean.Parser.Term.app") && rhs.arg(0).is_ident() && rhs.arg(1).args().iter().all(Syntax::is_ident) {
            return Ok(alt.clone());
        }
        let name = Syntax::ident(self.fresh("rhs"));
        let mut vars = vec![];
        for p in pats { self.pattern_vars(p, &mut vars)?; }
        let args = if vars.is_empty() { vec![self.cid("Unit.unit")] } else { vars.clone() };
        if vars.is_empty() { vars.push(self.hole()); }
        lets.push((name.clone(), vars, rhs.clone()));
        Ok((pats.clone(), self.app(name, args)))
    }

    /// Lean's `markRhss` and `checkUnusedAlts`: a fresh application marker follows each RHS through
    /// compilation, including when `deduplicate` floats it into a binding. Remove the markers from the
    /// expansion and log unused source alternatives at their bars in source order.
    pub fn compile_alternatives(&mut self, discrs: Vec<Syntax>, alts: Vec<Alternative>) -> R<Syntax> {
        let app = self.n("Lean.Parser.Term.app");
        let ignore = self.n("Lean.Parser.Term.noErrorIfUnused");
        let clear = self.n("Lean.Parser.Term.clear");
        let mut marks = FxHashMap::default();
        let mut refs = Vec::with_capacity(alts.len());
        let mut marked = Vec::with_capacity(alts.len());
        for Alternative { patterns, rhs, mut reference } in alts {
            let mut body = rhs.clone();
            while body.kind() == clear {
                body = body.arg(3);
            }
            if body.kind() == ignore {
                reference = None;
            }
            let marker = self.fresh("alt_idx");
            marks.insert(marker, refs.len());
            refs.push(reference);
            marked.push((patterns, self.app(Syntax::ident(marker), vec![rhs])));
        }
        let expanded = self.compile(discrs, marked)?;
        let mut used = vec![false; refs.len()];
        let expanded = unmark_alternatives(expanded, app, &marks, &mut used);
        for (i, (reference, used)) in refs.into_iter().zip(used).enumerate() {
            if !used && let Some(reference) = reference {
                self.h.log_error(&reference, format!("redundant alternative #{}", i + 1))?;
            }
        }
        Ok(expanded)
    }

    /// `compileStxMatch`.
    fn compile(&mut self, discrs: Vec<Syntax>, alts: Vec<Alt>) -> R<Syntax> {
        if discrs.is_empty() {
            return match alts.into_iter().next() {
                Some((pats, rhs)) if pats.is_empty() => Ok(rhs),
                Some(_) => Err("match (syntax): patterns left".into()),
                None => Err("non-exhaustive 'match' (syntax)".into()),
            };
        }
        let Some(first) = alts.first() else { return Err("non-exhaustive 'match' (syntax)".into()) };
        let head = self.head(&first.0[0])?;
        let taken = Self::check(&head);
        let discr_var = self.fresh("__discr");
        let mut yes = Vec::new();
        let mut non_exhaustive = Vec::new();
        let mut undecided = Vec::new();
        let mut lets = Vec::new();
        for (i, alt) in alts.iter().enumerate() {
            let h = if i == 0 { head.clone() } else { self.head(&alt.0[0])? };
            let rest = (alt.0[1..].to_vec(), alt.1.clone());
            match self.on_match(&h, &taken, rest, discr_var) {
                MatchResult::Covered(a, exh) if undecided.is_empty() => {
                    yes.push(a);
                    if !exh {
                        non_exhaustive.push(alt.clone());
                    }
                }
                MatchResult::Undecided | MatchResult::Covered(..) => {
                    let alt = self.deduplicate(alt, &mut lets)?;
                    undecided.push(alt.clone());
                    non_exhaustive.push(alt);
                }
                MatchResult::Uncovered => non_exhaustive.push(alt.clone()),
            }
        }
        let d = Syntax::ident(discr_var);
        let rest: Vec<Syntax> = discrs[1..].to_vec();
        if !undecided.is_empty() {
            let mut pats = Self::adapt(&taken, (vec![], Syntax::missing())).0;
            let mut ds = vec![d.clone()];
            for _ in &rest {
                let v = self.fresh("__discr");
                pats.push(Pat::Var(v));
                ds.push(Syntax::ident(v));
            }
            let alts = undecided.into_iter().map(|(ps, rhs)| {
                (ps.iter().map(|p| self.pattern_syntax(p)).collect(), rhs)
            }).collect();
            yes.push((pats, self.mk_match(ds, alts)));
        }
        let mut body = match head.base() {
            Head::At(..) => unreachable!("a base head"),
            Head::Unconditional(_) => self.compile(rest, yes)?,
            Head::Antiquot(ks, _) => {
                let mut cond = self.cid("Bool.false");
                for k in ks.clone() {
                    let kq = self.q_name(k);
                    let is = self.capp("Lean.Syntax.isOfKind", vec![d.clone(), kq]);
                    cond = self.capp("Bool.or", vec![cond, is]);
                }
                let y = self.compile(rest, yes)?;
                let n = self.compile(discrs.clone(), non_exhaustive)?;
                self.capp("cond", vec![cond, y, n])
            }
            Head::Node { quoted, kind, args, ident, lit } => {
                let (cond, new) = if *lit {
                    let kq = self.q_name(*kind);
                    let Stx::Atom(_, v) = arg(quoted, 0) else { return Err("literal pattern".into()) };
                    let val = self.lit_value(*kind, &v)?;
                    (self.capp("Lean.Syntax.matchesLit", vec![d.clone(), kq, val]), Vec::new())
                } else {
                    let names = &self.h.st_ref().names;
                    let cond = if names.display(*kind) == "null" {
                        let n = self.num_lit(args.len() as u64);
                        self.capp("Lean.Syntax.matchesNull", vec![d.clone(), n])
                    } else if *ident {
                        let Stx::Ident(_, _, id, _) = quoted else { unreachable!() };
                        let q = self.q_name(*id);
                        self.capp("Lean.Syntax.matchesIdent", vec![d.clone(), q])
                    } else {
                        let kq = self.q_name(*kind);
                        self.capp("Lean.Syntax.isOfKind", vec![d.clone(), kq])
                    };
                    let new: Vec<Syntax> = (0..args.len()).map(|i| {
                        let n = self.num_lit(i as u64);
                        self.capp("Lean.Syntax.getArg", vec![d.clone(), n])
                    }).collect();
                    (cond, new)
                };
                let mut ds = new;
                ds.extend(rest);
                let y = self.compile(ds, yes)?;
                let n = self.compile(discrs.clone(), non_exhaustive)?;
                let tru = self.cid("Bool.true");
                let eq = self.capp("Eq", vec![cond, tru]);
                self.capp("ite", vec![eq, y, n])
            }
            Head::Slice { prefix, suffix, .. } => {
                let count = self.capp("Lean.Syntax.getNumArgs", vec![d.clone()]);
                let fixed = self.num_lit((prefix + suffix) as u64);
                let cond = self.capp("GE.ge", vec![count.clone(), fixed]);
                let mut ds = Vec::new();
                for i in 0..*prefix {
                    let idx = self.num_lit(i as u64);
                    ds.push(self.capp("Lean.Syntax.getArg", vec![d.clone(), idx]));
                }
                let args = self.capp("Lean.Syntax.getArgs", vec![d.clone()]);
                let start = self.num_lit(*prefix as u64);
                let tail = self.num_lit(*suffix as u64);
                let stop = self.capp("Nat.sub", vec![count.clone(), tail]);
                let middle = self.capp("Array.extract", vec![args, start, stop]);
                ds.push(self.capp("Lean.mkNullNode", vec![middle]));
                for i in (1..=*suffix).rev() {
                    let offset = self.num_lit(i as u64);
                    let idx = self.capp("Nat.sub", vec![count.clone(), offset]);
                    ds.push(self.capp("Lean.Syntax.getArg", vec![d.clone(), idx]));
                }
                ds.extend(rest);
                let y = self.compile(ds, yes)?;
                let n = self.compile(discrs.clone(), non_exhaustive)?;
                self.capp("ite", vec![cond, y, n])
            }
            Head::OptSplice { contents, ids, .. } => {
                // `let_delayed yes _ ids* := yes; if __discr.isNone then yes () none… else match __discr with
                // | `(contents) => yes () (some ids)… | _ => no`.
                let contents = contents.clone();
                let ids = ids.clone();
                let y = self.compile(rest, yes)?;
                let n = self.compile(discrs.clone(), non_exhaustive)?;
                let yes_id = Syntax::ident(self.fresh("yes"));
                let unit = self.cid("Unit.unit");
                let mut nones = vec![unit.clone()];
                let mut somes = vec![unit];
                for x in &ids {
                    nones.push(self.cid("Option.none"));
                    somes.push(self.capp("Option.some", vec![x.clone()]));
                }
                let call_none = self.app(yes_id.clone(), nones);
                let call_some = self.app(yes_id.clone(), somes);
                let null = self.n("null");
                let inner = self.compile(vec![d.clone()], vec![(vec![Pat::Quot(Stx::node(null, contents))], call_some), (vec![Pat::Hole], n)])?;
                // An `if` on the `Bool`, as stock writes it: its elaboration coerces the condition to `Prop`, and the
                // coercion's expansion records the module of its instances.
                let is_none = self.capp("Lean.Syntax.isNone", vec![d.clone()]);
                let body = self.node("termIfThenElse", vec![Syntax::atom("if"), is_none, Syntax::atom("then"), call_none, Syntax::atom("else"), inner]);
                let hole = self.node("Lean.Parser.Term.hole", vec![Syntax::atom("_")]);
                let mut binders = vec![hole];
                binders.extend(ids);
                self.let_delayed(yes_id, binders, y, body)
            }
            Head::ManySplice { contents, ids, sep_by, .. } => {
                // `match (__discr.getArgs).mapM (fun | `(contents) => some tuple | _ => none) with | some res => yes
                // | none => no`, `getSepElems` for a separated splice; with several antiquotations, each the
                // projection of the tuples.
                let (contents, ids, sep_by) = (contents.clone(), ids.clone(), *sep_by);
                let mut y = self.compile(rest, yes)?;
                let n = self.compile(discrs.clone(), non_exhaustive)?;
                let mut elems = self.capp("Lean.Syntax.getArgs", vec![d.clone()]);
                if sep_by {
                    elems = self.capp("Array.getSepElems", vec![elems]);
                }
                let tuple = self.mk_tuple(&ids);
                let res = if let [one] = ids.as_slice() {
                    one.clone()
                } else {
                    let tuples = Syntax::ident(self.fresh("tuples"));
                    for id in &ids {
                        let proj = self.fun_pat(tuple.clone(), id.clone());
                        let m = self.capp("Array.map", vec![proj, tuples.clone()]);
                        y = self.binding("have", id.clone(), m, y);
                    }
                    tuples
                };
                let null = self.n("null");
                let contents = if contents.len() == 1 { contents[0].clone() } else { Stx::node(null, contents) };
                let x = self.fresh("x");
                let some_t = self.capp("Option.some", vec![tuple]);
                let none_t = self.cid("Option.none");
                let inner = self.compile(vec![Syntax::ident(x)], vec![(vec![Pat::Quot(contents)], some_t), (vec![Pat::Hole], none_t)])?;
                let f = self.fun1(x, inner);
                let mapped = self.capp("Array.mapM", vec![f, elems]);
                let some_p = self.capp("Option.some", vec![res]);
                let none_p = self.cid("Option.none");
                self.mk_match(vec![mapped], vec![(vec![some_p], y), (vec![none_p], n)])
            }
        };
        for (name, binders, rhs) in lets {
            body = self.let_delayed(name, binders, rhs, body);
        }
        Ok(self.binding("have", d, discrs[0].clone(), body))
    }

    /// A literal pattern's value (`isLit?`): the atom's text.
    fn lit_value(&mut self, _kind: Name, v: &str) -> R<Syntax> {
        Ok(self.str_lit(v))
    }
}

/// The text of the first atom of `stx`.
fn first_atom(stx: &Stx) -> Option<std::sync::Arc<str>> {
    match stx {
        Stx::Atom(_, v) => Some(v.clone()),
        Stx::Node(_, _, args) => args.iter().find_map(first_atom),
        _ => None,
    }
}
