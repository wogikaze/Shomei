//! Lean's parenthesizer (`Lean.PrettyPrinter.Parenthesizer`): parentheses inserted into syntax where its parse would
//! otherwise differ, along the parsers that produce it. A right-to-left traversal runs each parser's parenthesizer
//! (the parser graph walked as Lean's combinator parenthesizers walk it), collecting for each Pratt parser call the
//! precedences that decide whether its syntax is parenthesized.
use crate::name::{Name, Names};
use crate::parse::engine::{Graph, P, Pid};
use crate::parse::parsers::{Parsers, Src};
use crate::parse::stx::{Info, Stx};
use crate::syntax::Pre;
use rustc_hash::FxHashSet;

/// `Parser.maxPrec`.
const MAX_PREC: u32 = 1024;

pub enum Fail {
    Backtrack,
    Error(String),
}

type R<T> = Result<T, Fail>;

fn err<T>(m: impl Into<String>) -> R<T> {
    Err(Fail::Error(m.into()))
}

/// `Syntax.Traverser`.
#[derive(Clone)]
struct Trav {
    cur: Stx,
    parents: Vec<Stx>,
    idxs: Vec<usize>,
}

fn set_arg(s: &Stx, i: usize, x: Stx) -> Stx {
    match s {
        Stx::Node(info, k, a) if i < a.len() => {
            let mut v = a.to_vec();
            v[i] = x;
            Stx::Node(*info, *k, v.into())
        }
        _ => s.clone(),
    }
}

impl Trav {
    fn down(&mut self, i: usize) {
        let n = self.cur.args().len();
        let parent = std::mem::replace(&mut self.cur, Stx::Missing);
        if i < n {
            self.cur = parent.args()[i].clone();
        }
        self.parents.push(parent);
        self.idxs.push(i);
    }
    fn up(&mut self) {
        if let (Some(p), Some(i)) = (self.parents.pop(), self.idxs.pop()) {
            let cur = std::mem::replace(&mut self.cur, Stx::Missing);
            self.cur = if i < p.args().len() { set_arg(&p, i, cur) } else { p };
        }
    }
    fn left(&mut self) {
        if let Some(&i) = self.idxs.last() {
            self.up();
            self.down(i.saturating_sub(1));
        }
    }
    fn right(&mut self) {
        if let Some(&i) = self.idxs.last() {
            self.up();
            self.down(i + 1);
        }
    }
    fn idx(&self) -> usize {
        self.idxs.last().copied().unwrap_or(0)
    }
}

/// `Parenthesizer.State`.
#[derive(Clone)]
struct State {
    trav: Trav,
    cont_prec: Option<u32>,
    cont_cat: Name,
    min_prec: Option<u32>,
    trail_prec: Option<u32>,
    trail_cat: Name,
    visited_token: bool,
}

pub struct Parenthesizer<'a, 'b> {
    pub ps: &'a mut Parsers,
    pub src: &'a mut Src<'b>,
    cats: FxHashSet<Name>,
    /// `pp.parens`.
    force_parens: bool,
    /// The category of the Pratt parser call being parenthesized (`Context.cat`).
    cat: Name,
    st: State,
}

impl<'a, 'b> Parenthesizer<'a, 'b> {
    pub fn new(ps: &'a mut Parsers, src: &'a mut Src<'b>, force_parens: bool) -> Parenthesizer<'a, 'b> {
        let st = State { trav: Trav { cur: Stx::Missing, parents: Vec::new(), idxs: Vec::new() }, cont_prec: None, cont_cat: Name::ANON, min_prec: None, trail_prec: None, trail_cat: Name::ANON, visited_token: false };
        Parenthesizer { ps, src, cats: FxHashSet::default(), force_parens, cat: Name::ANON, st }
    }

    /// `parenthesizeCategory cat stx`.
    pub fn parenthesize_category(&mut self, cat: Name, stx: &Stx) -> Result<Stx, String> {
        self.st = State { trav: Trav { cur: stx.clone(), parents: Vec::new(), idxs: Vec::new() }, cont_prec: None, cont_cat: Name::ANON, min_prec: None, trail_prec: None, trail_cat: Name::ANON, visited_token: false };
        match self.category(cat, 0) {
            Ok(()) => Ok(self.st.trav.cur.clone()),
            Err(Fail::Backtrack) => Err("parenthesize: uncaught backtrack exception".into()),
            Err(Fail::Error(m)) => Err(m),
        }
    }

    fn names(&self) -> &Names {
        self.src.names()
    }
    fn n(&mut self, s: &str) -> Name {
        self.src.names_mut().of(s)
    }
    fn g(&self) -> &Graph {
        &self.ps.g
    }
    fn cur(&self) -> &Stx {
        &self.st.trav.cur
    }
    fn cur_kind(&self) -> String {
        match self.cur() {
            Stx::Missing => "missing".into(),
            Stx::Atom(..) => "atom".into(),
            Stx::Ident(..) => "ident".into(),
            Stx::Node(_, k, _) => self.names().display(*k),
        }
    }

    /// `addPrecCheck`.
    fn add_prec_check(&mut self, prec: u32) {
        self.st.cont_prec = Some(self.st.cont_prec.unwrap_or(prec).min(prec));
        self.st.min_prec = Some(self.st.min_prec.unwrap_or(prec).min(prec));
    }
    /// `visitArgs`.
    fn visit_args(&mut self, x: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        let n = self.cur().args().len();
        if n > 0 {
            self.st.trav.down(n - 1);
            x(self)?;
            self.st.trav.up();
        }
        self.st.trav.left();
        Ok(())
    }
    /// `visitToken`.
    fn visit_token(&mut self) -> R<()> {
        self.st.cont_prec = None;
        self.st.cont_cat = Name::ANON;
        self.st.visited_token = true;
        self.st.trav.left();
        Ok(())
    }
    fn orelse(&mut self, p1: impl FnOnce(&mut Self) -> R<()>, p2: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        let saved = self.st.clone();
        match p1(self) {
            Err(Fail::Backtrack) => {
                self.st = saved;
                p2(self)
            }
            r => r,
        }
    }
    fn check_kind(&mut self, k: Name) -> R<()> {
        let ok = match self.cur() {
            Stx::Node(_, j, _) => *j == k,
            Stx::Ident(..) => self.names().display(k) == "ident",
            Stx::Atom(..) => self.names().display(k) == "atom",
            Stx::Missing => self.names().display(k) == "missing",
        };
        if ok { Ok(()) } else { Err(Fail::Backtrack) }
    }
    fn is_token(&self, sym: &str) -> bool {
        matches!(self.cur(), Stx::Atom(_, v) if v.trim() == sym.trim())
    }

    /// The parenthesizer of parser `p`.
    fn run(&mut self, p: Pid) -> R<()> {
        if let Some(d) = self.g().decl_node_get(p) {
            match self.names().display(d).as_str() {
                // `declBody.parenthesizer`.
                "Lean.Parser.Command.declBody" => {
                    let term = self.n("term");
                    return self.category(term, 0);
                }
                // `binderDefault.parenthesizer`: `:= by tac` parenthesized, apart from `binderTactic`.
                "Lean.Parser.Term.binderDefault" => return self.binder_default(),
                _ => {}
            }
        }
        let node = self.g().node_owned(p);
        match node {
            P::Hole(n) => err(format!("parenthesizer of {} while it is being defined", self.names().display(n))),
            P::Alias(q) => self.run(q),
            P::AndThen(a, b) => {
                self.run(b)?;
                self.run(a)
            }
            P::OrElse(a, b) => self.orelse_par(a, b),
            P::Node(k, q) => {
                self.check_kind(k)?;
                self.visit_args(|f| f.run(q))
            }
            P::LeadingNode { kind, prec, p: q, .. } => {
                self.check_kind(kind)?;
                self.visit_args(|f| f.run(q))?;
                self.add_prec_check(prec);
                self.st.cont_prec = Some((MAX_PREC - 1).min(prec));
                Ok(())
            }
            P::TrailingNode { kind, prec, lhs_prec, p: q, .. } => {
                self.check_kind(kind)?;
                self.visit_args(|f| {
                    f.run(q)?;
                    f.add_prec_check(prec);
                    let cat = f.cat;
                    f.st.cont_cat = cat;
                    f.category(cat, lhs_prec)
                })
            }
            P::TrailingNodeAux(k, q) => {
                self.check_kind(k)?;
                self.visit_args(|f| f.run(q))
            }
            P::CheckPrec(prec) => {
                self.add_prec_check(prec);
                Ok(())
            }
            P::Error(_) | P::ErrorAtSavedPos(..) | P::CheckLhsPrec(_) | P::SetLhsPrec(_) | P::Lookahead(_) | P::NotFollowedBy(..) | P::CheckWsBefore(_) | P::CheckNoWsBefore(_) => Ok(()),
            P::CheckLinebreakBefore(_) | P::CheckColEq(_) | P::CheckColGe(_) | P::CheckColGt(_) | P::CheckLineEq(_) | P::CheckNoImmediateColon | P::Eoi | P::Skip | P::CheckStackTop(..) | P::Pp(_) => Ok(()),
            P::WithPosition(q) | P::WithPositionAfterLinebreak(q) => {
                self.st.cont_prec = None;
                self.run(q)
            }
            P::AddQuotDepth(_, q) | P::SuppressInsideQuot(q) | P::Atomic(q) | P::WithoutPosition(q) | P::WithForbidden(_, q) | P::WithoutForbidden(q) | P::WithCache(_, q) | P::WithResetCache(q) | P::SetExpected(_, q) | P::WithoutInfo(q) | P::WithForbiddens(_, q) | P::WithoutVerso(q) | P::WithOpen(q, _) | P::Recover(q, _) | P::Mk(q, _) | P::PpWrap(_, q) => self.run(q),
            P::SepByIndent { inner, .. } => self.run(inner),
            P::OptionalNoAntiquot(q) => self.visit_args(|f| f.run(q)),
            P::ManyNoAntiquot(q) | P::Many1NoAntiquot(q) => self.many(q),
            P::Many1Unbox(q) => {
                if self.cur_kind() == "null" { self.many(q) } else { self.run(q) }
            }
            P::SepByNoAntiquot { p: q, sep, .. } => {
                let n = self.cur().args().len();
                self.visit_args(|f| {
                    for i in (0..n).rev() {
                        f.run(if i % 2 == 0 { q } else { sep })?;
                    }
                    Ok(())
                })
            }
            P::SymbolNoAntiquot(sym) | P::NonReservedSymbolNoAntiquot(sym, _) | P::DocCommentOpen(sym) => {
                if self.is_token(&sym) { self.visit_token() } else { Err(Fail::Backtrack) }
            }
            P::UnicodeSymbolNoAntiquot(pair) => {
                let (sym, ascii) = &*pair;
                if self.is_token(sym) || self.is_token(ascii) { self.visit_token() } else { Err(Fail::Backtrack) }
            }
            P::Ch(..) | P::Lit(..) | P::HexnumNoAntiquot | P::FieldIdxFn | P::CommentBody | P::RawIdentNoAntiquot | P::IdentEq(_) => self.visit_token(),
            P::IdentNoAntiquot => {
                let k = self.n("ident");
                self.check_kind(k)?;
                self.visit_token()
            }
            P::TokenWithAntiquot(q) => {
                if self.cur_kind() == "token_antiquot" { self.visit_args(|f| f.run(q)) } else { self.run(q) }
            }
            P::HygieneInfoNoAntiquot(_) | P::PushNone => {
                self.st.trav.left();
                Ok(())
            }
            P::Category(cat, prec) => self.category(cat, prec),
            P::WithAntiquot(anti, q, _) => {
                let k = self.cur_kind();
                if k.ends_with("antiquot") || k.ends_with("antiquot_scope") { self.orelse_par(anti, q) } else { self.run(q) }
            }
            P::WithAntiquotSuffixSplice(_, q, suffix) => {
                if self.cur_kind().ends_with("antiquot_suffix_splice") {
                    self.visit_args(|f| {
                        f.run(suffix)?;
                        f.run(q)
                    })
                } else {
                    self.run(q)
                }
            }
            P::InterpolatedStr(q) => {
                let k = self.n("interpolatedStrLitKind");
                let chunks: Vec<bool> = self.cur().args().iter().rev().map(|c| c.node_kind() == Some(k)).collect();
                self.visit_args(|f| {
                    for lit in chunks {
                        if lit {
                            f.st.trav.left();
                        } else {
                            f.run(q)?;
                        }
                    }
                    Ok(())
                })
            }
            P::ParserOfStack(offset, _) => {
                let (parent, idx) = (self.st.trav.parents.last().cloned(), self.st.trav.idxs.last().copied());
                let (Some(parent), Some(idx)) = (parent, idx) else { return err("parserOfStack at the root") };
                let stx = parent.args().get(idx.wrapping_sub(offset as usize)).cloned().unwrap_or(Stx::Missing);
                let k = stx.node_kind().unwrap_or(Name::ANON);
                self.for_kind(k)
            }
            P::IfVerso(_, q, _) => self.run(q),
            P::Unsupported(n) => err(format!("no parenthesizer for the unsupported parser {}", self.names().display(n))),
            P::Lean(_, n, _) => err(format!("the parenthesizer of the Lean parser {}", self.names().display(n))),
            other => err(format!("no parenthesizer for parser node {:?}", std::mem::discriminant(&other))),
        }
    }

    fn orelse_par(&mut self, a: Pid, b: Pid) -> R<()> {
        if self.cur_kind() == "choice" {
            let n = self.cur().args().len();
            self.visit_args(|f| {
                for _ in 0..n {
                    f.orelse_par(a, b)?;
                }
                Ok(())
            })
        } else {
            self.orelse(|f| f.run(a), |f| f.run(b))
        }
    }

    fn many(&mut self, q: Pid) -> R<()> {
        let n = self.cur().args().len();
        self.visit_args(|f| {
            for _ in 0..n {
                f.run(q)?;
            }
            Ok(())
        })
    }

    /// `binderDefault.parenthesizer`.
    fn binder_default(&mut self) -> R<()> {
        let by = self.n("Lean.Parser.Term.byTactic");
        let prec = match self.cur().args().get(1) {
            Some(Stx::Node(_, k, _)) if *k == by => MAX_PREC,
            _ => 0,
        };
        self.visit_args(|f| {
            f.term(prec)?;
            f.visit_token()
        })
    }

    /// `categoryParser.parenthesizer cat prec`: the category's parenthesizer (`term`, `tactic` and `level` have
    /// one), or none.
    fn category(&mut self, cat: Name, prec: u32) -> R<()> {
        match self.names().display(cat).as_str() {
            "term" => self.term(prec),
            "tactic" | "level" => self.maybe_parenthesize(cat, false, prec, |f| f.category_core(cat)),
            "rawStx" => {
                self.st.trav.left();
                Ok(())
            }
            _ => self.category_core(cat),
        }
    }

    /// `term.parenthesizer`.
    fn term(&mut self, prec: u32) -> R<()> {
        let term = self.n("term");
        self.maybe_parenthesize(term, true, prec, |f| f.category_core(term))
    }

    /// `parenthesizeCategoryCore cat`.
    fn category_core(&mut self, cat: Name) -> R<()> {
        let saved = self.cat;
        self.cat = cat;
        let r = (|| {
            if self.cur_kind() == "choice" {
                let n = self.cur().args().len();
                self.visit_args(|f| {
                    for _ in 0..n {
                        f.category_core(cat)?;
                    }
                    Ok(())
                })
            } else if self.cur_kind().ends_with("antiquot") {
                err("an antiquotation in pretty-printed syntax")
            } else {
                let k = match self.cur() {
                    Stx::Ident(..) => self.n("ident"),
                    Stx::Missing => self.n("missing"),
                    Stx::Atom(..) => self.n("atom"),
                    Stx::Node(_, k, _) => *k,
                };
                self.for_kind(k)
            }
        })();
        self.cat = saved;
        r?;
        self.st.cont_cat = cat;
        Ok(())
    }

    /// `parenthesizerForKind k`.
    fn for_kind(&mut self, k: Name) -> R<()> {
        let ks = self.names().display(k);
        if ks == "missing" {
            return Ok(());
        }
        let decl = match ks.as_str() {
            "ident" => self.n("Lean.Parser.Term.ident"),
            "num" => self.n("Lean.Parser.Term.num"),
            "scientific" => self.n("Lean.Parser.Term.scientific"),
            "char" => self.n("Lean.Parser.Term.char"),
            "str" => self.n("Lean.Parser.Term.str"),
            _ => k,
        };
        if self.cats.is_empty() {
            self.cats = self.ps.builtin.cats.keys().copied().collect();
        }
        let cats = self.cats.clone();
        let (_, p) = self.ps.parser_of_decl(self.src, &cats, decl).map_err(|e| Fail::Error(format!("no parenthesizer for kind {ks}: {e}")))?;
        self.run(p)
    }

    /// `maybeParenthesize cat canJuxtapose mkParen prec x`.
    fn maybe_parenthesize(&mut self, cat: Name, can_juxtapose: bool, prec: u32, x: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        let idx = self.st.trav.idx();
        let st = self.st.clone();
        self.st = State { trav: st.trav.clone(), cont_prec: None, cont_cat: Name::ANON, min_prec: None, trail_prec: None, trail_cat: Name::ANON, visited_token: false };
        x(self)?;
        let Some(min_prec) = self.st.min_prec else {
            // A syntax tree without precedences: left as it is.
            return Ok(());
        };
        let (trail_prec, trail_cat) = (self.st.trail_prec, self.st.trail_cat);
        let juxtaposed = can_juxtapose && matches!((trail_prec, st.cont_prec), (Some(t), Some(c)) if trail_cat == st.cont_cat && t <= c);
        if (self.force_parens && !st.trav.parents.is_empty() && min_prec < MAX_PREC) || prec > min_prec || juxtaposed {
            if idx > 0 {
                self.st.trav.right();
            }
            // The whitespace around the syntax goes around the parentheses.
            let mut stx = self.st.trav.cur.clone();
            if let Some(Info::Orig { pos, trail, end, .. }) = stx.head_info() {
                stx = stx.set_head_info(Info::Orig { lead: pos, pos, trail, end });
            }
            if let Some(Info::Orig { lead, pos, end, .. }) = stx.tail_info() {
                stx = stx.set_tail_info(Info::Orig { lead, pos, trail: end, end });
            }
            let mut wrapped = self.wrap(cat, stx.clone())?;
            if let Some(Info::Orig { lead, pos, end, .. }) = stx.head_info() {
                wrapped = wrapped.set_head_info(Info::Orig { lead, pos, trail: end, end });
            }
            if let Some(Info::Orig { pos, trail, end, .. }) = stx.tail_info() {
                wrapped = wrapped.set_tail_info(Info::Orig { lead: pos, pos, trail, end });
            }
            self.st.trav.cur = wrapped;
            self.st.trav.left();
            self.st.cont_prec = Some(MAX_PREC);
            self.st.cont_cat = cat;
            self.st.trail_prec = None;
        }
        let trail_prec = self.st.trail_prec;
        if st.visited_token {
            self.st.trail_prec = st.trail_prec;
            self.st.trail_cat = st.trail_cat;
        } else {
            self.st.trail_prec = Some(trail_prec.map_or(prec, |t| t.min(prec)));
            self.st.trail_cat = cat;
        }
        self.st.min_prec = st.min_prec;
        Ok(())
    }

    /// The parenthesized syntax of category `cat` (`term.parenthesizer`'s `wrapParens`, and the tactic and level
    /// parentheses), the source information of `stx` moved to the parentheses.
    fn wrap(&mut self, cat: Name, stx: Stx) -> R<Stx> {
        let a = |s: &str| Stx::Atom(Info::None, s.into());
        match self.names().display(cat).as_str() {
            "term" => {
                // `SourceInfo.fromRef stx`.
                let info = match (stx.head_info(), stx.tail_info()) {
                    (Some(h), Some(t)) => match (pos_of(h), end_of(t)) {
                        (Some(p), Some(e)) => Info::Synth { pos: p, end: e, canonical: false },
                        _ => Info::None,
                    },
                    _ => Info::None,
                };
                let inner = set_info_none(&stx);
                let hyg = self.hygiene_info();
                let lparen = Stx::node(self.n("Lean.Parser.Term.hygienicLParen"), vec![a("("), hyg]);
                Ok(Stx::Node(info, self.n("Lean.Parser.Term.paren"), vec![lparen, inner, a(")")].into()))
            }
            "tactic" => {
                let seq = self.tactic_seq(stx);
                Ok(Stx::node(self.n("Lean.Parser.Tactic.paren"), vec![a("("), seq, a(")")]))
            }
            "level" => Ok(Stx::node(self.n("Lean.Parser.Level.paren"), vec![a("("), stx, a(")")])),
            c => err(format!("parentheses for category {c}")),
        }
    }

    /// The `hygieneInfo` of the parentheses `wrapParens` makes: the identifier of the quotation's context with
    /// the namespaces open where it is.
    fn hygiene_info(&mut self) -> Stx {
        let n = {
            let names = self.src.names_mut();
            let at = names.str(Name::ANON, "_@");
            let m = names.str(at, "UnhygienicMain");
            let h = names.str(m, "_hyg");
            names.num(h, 1)
        };
        let pre = ["Lean.PrettyPrinter.Parenthesizer.term", "Lean.Syntax.MonadTraverser", "Std.Format", "Lean.Parser", "Lean.Core"].iter().map(|s| Pre::Namespace(self.n(s))).collect();
        Stx::node(self.n("hygieneInfo"), vec![Stx::Ident(Info::None, (0, 0), n, pre)])
    }

    /// `(tacticSeq| $stx)` as the tactic parentheses hold it.
    fn tactic_seq(&mut self, stx: Stx) -> Stx {
        let null = self.n("null");
        let one = self.n("Lean.Parser.Tactic.tacticSeq1Indented");
        let seq = self.n("Lean.Parser.Tactic.tacticSeq");
        Stx::node(seq, vec![Stx::node(one, vec![Stx::node(null, vec![stx])])])
    }
}

fn pos_of(i: Info) -> Option<u32> {
    match i {
        Info::Orig { pos, .. } | Info::Synth { pos, .. } => Some(pos),
        Info::None => None,
    }
}
fn end_of(i: Info) -> Option<u32> {
    match i {
        Info::Orig { end, .. } | Info::Synth { end, .. } => Some(end),
        Info::None => None,
    }
}

/// `Syntax.setInfo .none` on the node itself (atoms and identifiers lose theirs).
fn set_info_none(s: &Stx) -> Stx {
    match s {
        Stx::Node(_, k, a) => Stx::Node(Info::None, *k, a.clone()),
        Stx::Atom(_, v) => Stx::Atom(Info::None, v.clone()),
        Stx::Ident(_, r, n, p) => Stx::Ident(Info::None, *r, *n, p.clone()),
        Stx::Missing => Stx::Missing,
    }
}
