//! Parsing a file (`Lean/Parser/Module.lean`): the header, then one command at a time from where the last one
//! stopped, recovering from errors as stock does; and the [`Frontend`] a driver runs a file with, which keeps
//! the parser state between commands.
use super::engine::{Ctx, Engine, Interp, Scope, St, line_starts};
use super::eval::{Preds, Rt};
use super::parsers::{Parsers, Src};
use super::state::{Entry, Export, Import};
use super::stx::{Info, Stx};
use crate::name::{Name, Names};
use rustc_hash::FxHashMap;
use std::sync::Arc;

/// A file being parsed, and where its next command starts (`ModuleParserState`).
pub struct File {
    pub src: Arc<str>,
    pub(crate) lines: Vec<u32>,
    pub pos: u32,
    pub recovering: bool,
    has_leading: bool,
    /// Unsupported parsers run, by declaration.
    pub unsupported: FxHashMap<Name, u32>,
    lean_error: Option<(Name, String)>,
    /// Parser declarations the last command named that are not read yet: read them
    /// (`Parsers::parser_of_decl`), [`File::rewind`] and parse the command again.
    pub needed: Vec<Name>,
    pub needed_scoped: Vec<Name>,
    /// The errors parsing the last command reported (`parseCommand`'s messages): where each is, where its range ends,
    /// and its text.
    pub errors: Vec<(u32, Option<u32>, String)>,
    /// The options `doc.verso` and `doc.verso.module` of the scope the next command is parsed in (the parser
    /// context's `options`).
    pub verso: bool,
    pub verso_module: Option<bool>,
}

/// Where a file's next command starts, to parse it again.
#[derive(Clone, Copy)]
pub struct Mark {
    pos: u32,
    recovering: bool,
    has_leading: bool,
}

impl Mark {
    /// The place in the text.
    pub fn at(&self) -> u32 {
        self.pos
    }
    /// The same mark in a text where what is there has moved by `shift` bytes.
    pub fn moved(self, shift: i64) -> Mark {
        Mark { pos: (self.pos as i64 + shift) as u32, ..self }
    }
    pub fn same_but_for_place(&self, other: &Mark) -> bool {
        self.recovering == other.recovering && self.has_leading == other.has_leading
    }
}

impl File {
    pub fn new(src: &str) -> File {
        File { src: src.into(), lines: line_starts(src), pos: 0, recovering: false, has_leading: true, unsupported: FxHashMap::default(), lean_error: None, needed: Vec::new(), needed_scoped: Vec::new(), errors: Vec::new(), verso: false, verso_module: None }
    }

    pub fn mark(&self) -> Mark {
        Mark { pos: self.pos, recovering: self.recovering, has_leading: self.has_leading }
    }
    pub fn rewind(&mut self, m: Mark) {
        (self.pos, self.recovering, self.has_leading) = (m.pos, m.recovering, m.has_leading);
    }

    /// `parseHeader`.
    pub fn header(&mut self, ps: &Parsers, rt: &mut dyn Interp) -> Stx {
        let scope = Arc::new(Scope { tokens: ps.header_tokens.clone(), ..ps.builtin.clone() });
        let c = Parsers::ctx(scope);
        let mut e = Engine::new(&ps.g, rt, &ps.k, &self.src, &self.lines, ps.antiquot_expr);
        let mut s = St::new(self.src.len(), 0);
        e.whitespace(&c, &mut s);
        if !s.has_error() {
            e.run(ps.header, &c, &mut s);
        }
        let stx = if s.size() == 0 { Stx::Missing } else { s.back() };
        let (stx, set) = start_of_file_leading(&stx);
        self.pos = s.pos;
        self.recovering = s.has_error();
        self.has_leading = !set;
        stx
    }

    /// `parseCommand`: the next command in `scope`.
    pub fn command(&mut self, ps: &Parsers, rt: &mut dyn Interp, scope: &Arc<Scope>) -> Stx {
        let c = Ctx { verso: self.verso, verso_module: self.verso_module, ..Parsers::ctx(scope.clone()) };
        let mut e = Engine::new(&ps.g, rt, &ps.k, &self.src, &self.lines, ps.antiquot_expr);
        let mut stx;
        self.errors.clear();
        loop {
            if self.pos as usize >= self.src.len() {
                let p = self.pos;
                let atom = Stx::Atom(Info::Orig { lead: p, pos: p, trail: p, end: p }, "".into());
                stx = Stx::node(ps.k.eoi, vec![atom]);
                break;
            }
            let start = self.pos;
            let mut s = St::new(self.src.len(), start);
            e.whitespace(&c, &mut s);
            if !s.has_error() {
                e.run(ps.command, &c, &mut s);
            }
            for (pos, trailing, err) in s.recovered.drain(..) {
                self.errors.push(err.report(pos, trailing));
            }
            self.pos = s.pos;
            if self.recovering && s.size() > 0 && is_antiquot(&e, &s.back()) {
                continue;
            }
            if !s.has_error() {
                stx = s.back();
                self.recovering = false;
                break;
            }
            if self.pos == start {
                self.pos = e.token_end(&c, self.pos).unwrap_or(self.pos + 1);
            }
            let ignore = s.size() == 0 || s.back().head_info().and_then(Info::pos).is_none();
            if !(self.recovering && ignore) {
                let err = s.err.as_ref().expect("a parse error");
                self.errors.push(err.report(s.pos, s.last_trailing()));
            }
            self.recovering = true;
            if !ignore {
                stx = s.back();
                break;
            }
        }
        self.lean_error = e.lean_error.take();
        self.needed = std::mem::take(&mut e.needed);
        self.needed_scoped = std::mem::take(&mut e.needed_scoped);
        for (n, k) in e.unsupported.drain() {
            *self.unsupported.entry(n).or_default() += k;
        }
        if self.has_leading {
            stx = start_of_file_leading(&stx).0;
        }
        self.has_leading = false;
        stx
    }
}

fn is_antiquot(e: &Engine, stx: &Stx) -> bool {
    matches!(stx, Stx::Node(_, k, _) if e.rt.names().last_str(*k) == Some("antiquot"))
}

/// `setStartOfFileLeading`: the first token's leading whitespace starts at the start of the file.
fn start_of_file_leading(stx: &Stx) -> (Stx, bool) {
    match stx.head_info() {
        Some(Info::Orig { pos, trail, end, .. }) => (stx.set_head_info(Info::Orig { lead: 0, pos, trail, end }), true),
        _ => (stx.clone(), false),
    }
}

/// Whether a parsed header opens a `module` file (`Lean.Parser.Module.header` arg 0).
pub fn header_is_module(header: &Stx) -> bool {
    header.args().first().is_some_and(|p| !p.args().is_empty())
}

/// The modules a parsed header imports, `Init` first unless it says `prelude` (Lean's
/// `HeaderSyntax.imports`).
pub fn header_imports(names: &Names, header: &Stx) -> Vec<Import> {
    let a = header.args();
    let prelude = a.get(1).is_some_and(|p| !p.args().is_empty());
    let is_module = header_is_module(header);
    let mut out = Vec::new();
    if !prelude { out.push(Import { module: "Init".into(), exported: true, all: false }); }
    for i in a.get(2).map(Stx::args).unwrap_or_default() {
        if let Some(m) = i.args().iter().find_map(|a| if let Stx::Ident(_, _, m, _) = a { Some(*m) } else { None }) {
            let present = |index| i.args().get(index).is_some_and(|p: &Stx| !p.args().is_empty());
            out.push(Import { module: names.display(m), exported: !is_module || present(0), all: present(3) });
        }
    }
    out
}

/// How an entry a command adds is in force (Lean's `AttributeKind`): everywhere after it, in the
/// namespace's scope, or until the end of the current section or namespace.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Global,
    Scoped(Name),
    Local,
}

/// A file's frontend as a driver runs it: the header, then the next command each time, with the parser
/// state the elaborated commands leave. The parser state is a stack, as Lean's `ScopedEnvExtension` keeps
/// it: [`Frontend::push_scope`] and [`Frontend::pop_scope`] at `namespace`, `section` and `end`; global
/// entries reach every level, scoped ones every level where their namespace is active, local ones the top and the
/// levels below it up to the first that delimits them.
pub struct Frontend {
    pub file: File,
    /// The parser state, innermost scope last.
    pub scopes: Vec<Arc<Scope>>,
    /// Whether each scope delimits local entries (`ScopedEnvExtension.State.delimitsLocal`), innermost last.
    pub delimits_local: Vec<bool>,
    /// The modules the header imports.
    pub imports: Vec<Import>,
    /// Whether the header declares `module` (`globalLevel != .private`).
    pub is_module: bool,
}

/// A frontend's parser state (`Frontend::save`).
#[derive(Clone)]
pub struct Saved {
    scopes: Vec<Arc<Scope>>,
    delimits_local: Vec<bool>,
}

impl Saved {
    /// Whether two states that come from one are the same: they share what no command between them has changed.
    pub fn same(&self, other: &Saved) -> bool {
        self.delimits_local == other.delimits_local && self.scopes.len() == other.scopes.len() && self.scopes.iter().zip(&other.scopes).all(|(a, b)| Arc::ptr_eq(a, b) || a.same(b))
    }
}

impl Frontend {
    /// Parse the header of `text`. [`Frontend::start`] then starts the parser state from its imports.
    pub fn new(ps: &Parsers, src: &mut Src, text: &str) -> (Frontend, Stx) {
        let mut file = File::new(text);
        let header = {
            let mut preds = Preds::new(ps.command_memo());
            let mut rt = Rt::new(src, &ps.k, file.src.clone(), &mut preds);
            file.header(ps, &mut rt)
        };
        let is_module = header_is_module(&header);
        let imports = header_imports(src.names(), &header);
        (Frontend { file, scopes: Vec::new(), delimits_local: Vec::new(), imports, is_module }, header)
    }

    /// The parser state the file starts from: what its imports declare.
    pub fn start(&mut self, ps: &mut Parsers, src: &mut Src, export: &Export) {
        self.scopes = vec![Arc::new(ps.scope(src, export, &self.imports, self.is_module))];
        self.delimits_local = vec![true];
    }

    /// Like [`Frontend::start`], keeping no scope for other files ([`Parsers::scope_plain`]).
    pub fn start_plain(&mut self, ps: &mut Parsers, src: &mut Src, export: &Export) {
        self.scopes = vec![Arc::new(ps.scope_plain(src, export, &self.imports, self.is_module))];
        self.delimits_local = vec![true];
    }

    /// Like [`Frontend::start`], for a single-module build that does not reuse prefix scopes.
    pub fn start_once(&mut self, ps: &mut Parsers, src: &mut Src, export: &Export) {
        self.scopes = vec![Arc::new(ps.scope_once(src, export, &self.imports, self.is_module))];
        self.delimits_local = vec![true];
    }

    /// The parser state in force.
    pub fn scope(&self) -> &Arc<Scope> {
        self.scopes.last().expect("parser state")
    }

    /// The next command (`Lean.Parser.Command.eoi` at the end of the file). Parser declarations it names
    /// that are not read yet (`parserOfStack`) are read, and the command parsed again.
    pub fn next_command(&mut self, ps: &mut Parsers, src: &mut Src) -> Stx {
        let mark = self.file.mark();
        loop {
            let stx = {
                let mut preds = Preds::new(ps.command_memo());
                let mut rt = Rt::new(src, &ps.k, self.file.src.clone(), &mut preds);
                let scope = self.scope().clone();
                self.file.command(ps, &mut rt, &scope)
            };
            if let Some(failure) = self.file.lean_error.take() { ps.failures.push(failure); }
            if self.file.needed.is_empty() && self.file.needed_scoped.is_empty() {
                return stx;
            }
            for ns in std::mem::take(&mut self.file.needed_scoped) {
                self.materialize_scoped(ps, src, ns);
            }
            let cats = self.scope().cats.keys().copied().collect();
            for d in std::mem::take(&mut self.file.needed) {
                if ps.unreadable_without_lean(d) {
                    if let Err(e) = ps.read_in_lean(src, d) {
                        ps.failures.push((d, e));
                    }
                } else if let Err(e) = ps.parser_of_decl(src, &cats, d) {
                    ps.failures.push((d, e));
                    ps.mark_unsupported(d);
                }
            }
            self.file.rewind(mark);
        }
    }

    /// The end-of-input marker has no command body.
    pub fn is_eoi(ps: &Parsers, stx: &Stx) -> bool {
        stx.node_kind() == Some(ps.k.eoi)
    }

    /// Whether the frontend stops after elaborating this command (`Parser.isTerminalCommand`).
    pub fn is_terminal(ps: &Parsers, stx: &Stx) -> bool {
        stx.node_kind().is_some_and(|kind| kind == ps.k.eoi || kind == ps.k.exit || kind == ps.k.import)
    }

    /// Register an entry a command adds (`parserExtension.add`), as Lean's parser attribute does for a parser: its
    /// tokens first (`addToken`, each an entry of its own, of the attribute's kind), its node kinds (`collectKinds`,
    /// each by `addSyntaxNodeKind`, global), then the parser. A parser's declaration must be in the environment first.
    /// A command's node kind on its own is among its parser's. The entries registered, in order, with their kinds.
    pub fn register(&mut self, ps: &mut Parsers, src: &mut Src, e: &Entry, kind: Kind) -> Result<Vec<(Entry, Kind)>, String> {
        let cats = self.scope().cats.keys().copied().collect();
        let mut entries = Vec::new();
        match e {
            Entry::Parser { decl, .. } => {
                let (_, p) = ps.parser_of_decl(src, &cats, *decl)?;
                let info = ps.g.info(p);
                entries.extend(info.tokens.iter().map(|t| (Entry::Token(t.clone()), kind)));
                entries.extend(super::kind_set::order(src.names(), &info.kinds).into_iter().map(|k| (Entry::Kind(k), Kind::Global)));
            }
            _ => {}
        }
        entries.push((e.clone(), kind));
        for (en, kind) in &entries {
            let x = ps.read(src, &cats, en)?;
            self.apply(&x, *kind);
        }
        Ok(entries)
    }

    /// Bring one entry, its parser read, into force as `kind` says.
    pub fn apply(&mut self, x: &crate::parse::engine::Scoped, kind: Kind) {
        // Lean's `stateStackModify`: the top, and each level below a top that does not delimit local entries.
        let local_from = self.delimits_local.iter().rposition(|&d| d).unwrap_or(0);
        for (i, s) in self.scopes.iter_mut().enumerate() {
            let s = Arc::make_mut(s);
            match kind {
                Kind::Global => s.apply(x),
                Kind::Scoped(ns) => {
                    s.scoped.entry(ns).or_default().push_back(x.clone());
                    if s.active.contains(&ns) {
                        s.apply(x);
                    }
                }
                Kind::Local => {
                    if i >= local_from {
                        s.apply(x);
                    }
                }
            }
        }
    }

    /// The parser state, for `Frontend::restore`.
    pub fn save(&self) -> Saved {
        Saved { scopes: self.scopes.clone(), delimits_local: self.delimits_local.clone() }
    }

    /// Go back to the parser state `save` gave.
    pub fn restore(&mut self, s: &Saved) {
        self.scopes.clone_from(&s.scopes);
        self.delimits_local.clone_from(&s.delimits_local);
    }

    /// `activateScoped`: the entries scoped to `ns` come into force in the current scope.
    fn materialize_scoped(&mut self, ps: &mut Parsers, src: &mut Src, ns: Name) {
        let Some(raw) = self.scope().deferred_scoped.get(&ns).cloned() else {
            return;
        };
        let mut cats: rustc_hash::FxHashSet<Name> = self.scope().cats.keys().copied().collect();
        let mut compiled = im::Vector::new();
        for (module, e) in raw.iter() {
            match ps.read(src, &cats, e) {
                Ok(x) => {
                    if let crate::parse::engine::Scoped::Category(c, _) = &x {
                        cats.insert(*c);
                    }
                    compiled.push_back(x);
                }
                Err(err) => {
                    ps.failures.push((Name::ANON, format!("{module}: {err}")));
                }
            }
        }
        for scope_rc in &mut self.scopes {
            if scope_rc.deferred_scoped.contains_key(&ns) {
                let s = Arc::make_mut(scope_rc);
                s.deferred_scoped.remove(&ns);
                if !compiled.is_empty() {
                    let mut combined = compiled.clone();
                    if let Some(existing) = s.scoped.remove(&ns) {
                        combined.append(existing);
                    }
                    s.scoped.insert(ns, combined);
                }
            }
        }
    }

    pub fn activate_with(&mut self, ps: &mut Parsers, src: &mut Src, ns: Name) {
        if self.scope().active.contains(&ns) {
            return;
        }
        self.materialize_scoped(ps, src, ns);
        Arc::make_mut(self.scopes.last_mut().expect("parser state")).activate(ns);
    }

    pub fn activate(&mut self, ns: Name) {
        if self.scope().active.contains(&ns) {
            return;
        }
        Arc::make_mut(self.scopes.last_mut().expect("parser state")).activate(ns);
    }
    pub fn push_scope(&mut self) {
        let top = self.scope().clone();
        self.scopes.push(top);
        self.delimits_local.push(true);
    }
    pub fn pop_scope(&mut self) {
        if self.scopes.len() > 1 {
            self.scopes.pop();
            self.delimits_local.pop();
        }
    }
    /// `end_local_scope depth` (`setDelimitsLocal`): the innermost `depth` scopes no longer delimit local entries.
    pub fn end_local_scope(&mut self, depth: usize) {
        let n = self.delimits_local.len();
        for d in &mut self.delimits_local[n.saturating_sub(depth)..] {
            *d = false;
        }
    }
}
