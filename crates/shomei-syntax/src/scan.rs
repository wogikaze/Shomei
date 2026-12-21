//! Scanning a file for its imports and for the commands that change the
//! syntax (`architecture/pipeline.md`, the first stage).
//!
//! The scan reads no environment.  It splits the file into commands at the
//! lines that start with a command keyword, follows `namespace`, `section`
//! and `open`, and keeps the text of each syntax command with the scope it
//! was written in.  The text may run past the end of its command (up to the
//! next command the scan recognizes): the parser reads one command from its
//! start.

use crate::lex::{Kind, Lexer, Token};

/// An import in a file's header.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Import {
    pub module: String,
    /// `public import`: importers of this file see it too.
    pub public: bool,
    /// `meta import`.
    pub meta: bool,
    /// `import all`: the private part of the module.
    pub all: bool,
}

/// The header of a Lean file.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Header {
    /// The file starts with `module`: it uses the module system.
    pub is_module: bool,
    /// The file starts with `prelude`: `Init` is not imported implicitly.
    pub is_prelude: bool,
    pub imports: Vec<Import>,
    /// The byte offset where the header ends.
    pub end: usize,
}

/// The module name written at the start of `text`, with `«»` removed.
fn module_name(text: &str) -> String {
    text.chars().filter(|c| !matches!(c, '«' | '»')).collect()
}

/// Read the header of a Lean file: `module`, `prelude` and the imports.
pub fn read_header(src: &str) -> Header {
    let mut header = Header::default();
    let mut lexer = Lexer::new(src).peekable();
    if lexer.peek().is_some_and(|t| t.is_ident("module")) {
        header.is_module = true;
        header.end = lexer.next().unwrap().end();
    }
    if lexer.peek().is_some_and(|t| t.is_ident("prelude")) {
        header.is_prelude = true;
        header.end = lexer.next().unwrap().end();
    }
    loop {
        let mut import = Import { module: String::new(), public: false, meta: false, all: false };
        let mut ahead = lexer.clone();
        if ahead.peek().is_some_and(|t| t.is_ident("public")) {
            import.public = true;
            ahead.next();
        }
        if ahead.peek().is_some_and(|t| t.is_ident("meta")) {
            import.meta = true;
            ahead.next();
        }
        if !ahead.peek().is_some_and(|t| t.is_ident("import")) {
            break;
        }
        ahead.next();
        if ahead.peek().is_some_and(|t| t.is_ident("all")) {
            // `import all Foo`, unless `all` is itself the module.
            let mut after = ahead.clone();
            after.next();
            if after.peek().is_some_and(|t| t.kind == Kind::Ident && !t.line_start) {
                import.all = true;
                ahead.next();
            }
        }
        let Some(name) = ahead.next().filter(|t| t.kind == Kind::Ident) else {
            break;
        };
        import.module = module_name(name.text);
        header.end = name.end();
        header.imports.push(import);
        lexer = ahead;
    }
    header
}

/// What a syntax command is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum SyntaxKind {
    /// `notation`, `infix`, `infixl`, `infixr`, `prefix`, `postfix`.
    Notation,
    Notation3,
    Syntax,
    SyntaxCat,
    Macro,
    MacroRules,
    Elab,
    ElabRules,
    /// `simproc`, `dsimproc` and their `_decl` forms.
    Simproc,
    BinderPredicate,
    /// `initialize`, `builtin_initialize`.
    Initialize,
    /// `run_cmd`, `run_elab`, `run_meta`.
    RunCmd,
}

impl SyntaxKind {
    fn of_keyword(word: &str) -> Option<Self> {
        Some(match word {
            "notation" | "infix" | "infixl" | "infixr" | "prefix" | "postfix" => Self::Notation,
            "notation3" => Self::Notation3,
            "syntax" => Self::Syntax,
            "declare_syntax_cat" => Self::SyntaxCat,
            "macro" => Self::Macro,
            "macro_rules" => Self::MacroRules,
            "elab" => Self::Elab,
            "elab_rules" => Self::ElabRules,
            "simproc" | "dsimproc" | "simproc_decl" | "dsimproc_decl" => Self::Simproc,
            "binder_predicate" => Self::BinderPredicate,
            "initialize" | "builtin_initialize" => Self::Initialize,
            "run_cmd" | "run_elab" | "run_meta" => Self::RunCmd,
            _ => return None,
        })
    }
}

/// Where a syntax command applies (`local`, `scoped`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AttrKind {
    Global,
    /// Until the end of the enclosing section or namespace.
    Local,
    /// Where the namespace is open: the current one, or the one written in
    /// `scoped[NS]` (kept as written).
    Scoped(Option<String>),
}

/// A command that changes the syntax, with the scope it was written in.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SyntaxEntry {
    pub kind: SyntaxKind,
    /// The keyword as written (`infixl`, `notation3`, ...).
    pub keyword: String,
    pub attr_kind: AttrKind,
    /// The namespace the command is in (empty at the root).
    pub namespace: String,
    /// The `open` commands in effect, outermost first, as written.
    pub opens: Vec<String>,
    /// The command from its first token, with its doc comment, attributes
    /// and `... in` prefixes.  It may run past the end of the command.
    pub text: String,
    /// The line of the first token, from 1.
    pub line: u32,
}

/// The result of scanning a file.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FileScan {
    pub header: Header,
    pub entries: Vec<SyntaxEntry>,
    /// The number of commands the scan told apart.
    pub commands: usize,
}

/// Keywords that start a command wherever their line is indented: syntax
/// commands and the commands that open and close scopes.  None of them
/// occurs in a term or a tactic block.
fn is_scope_or_syntax_keyword(word: &str) -> bool {
    SyntaxKind::of_keyword(word).is_some() || matches!(word, "namespace" | "section" | "end" | "mutual")
}

/// Words that start a command when their line is not indented.
fn is_command_start(word: &str) -> bool {
    is_scope_or_syntax_keyword(word)
        || matches!(
            word,
            "theorem" | "lemma" | "def" | "abbrev" | "instance" | "example" | "axiom" | "opaque" | "inductive"
                | "coinductive" | "structure" | "class" | "open" | "export" | "universe" | "variable" | "include"
                | "omit" | "attribute" | "set_option" | "alias" | "irreducible_def" | "proof_wanted"
                | "assert_not_exists" | "assert_not_imported" | "add_decl_doc" | "library_note"
                | "suppress_compilation" | "unsuppress_compilation" | "compile_inductive"
                | "initialize_simps_projections" | "register_simp_attr" | "register_label_attr" | "register_option"
                | "register_builtin_option" | "declare_aesop_rule_sets" | "add_aesop_rules" | "erase_aesop_rules"
                | "unseal" | "seal" | "unif_hint" | "grind_pattern" | "extend_docs" | "recall"
                | "insert_to_additive_translation" | "declare_simp_like_tactic" | "declare_config_elab"
                | "declare_command_config_elab" | "private" | "protected" | "public" | "noncomputable" | "unsafe"
                | "partial" | "nonrec" | "meta" | "local" | "scoped" | "import"
        )
}

/// Modifiers that may precede the keyword of a command.
fn is_modifier(word: &str) -> bool {
    matches!(
        word,
        "private" | "protected" | "public" | "noncomputable" | "unsafe" | "partial" | "nonrec" | "meta" | "local" | "scoped"
    )
}

/// Commands that can be written in front of another with `in`.
fn takes_in(word: &str) -> bool {
    matches!(word, "open" | "set_option" | "universe" | "variable" | "include" | "omit" | "attribute" | "namespace" | "section")
}

fn starts_command(token: &Token<'_>, next: Option<&Token<'_>>) -> bool {
    if !token.line_start {
        return false;
    }
    match token.kind {
        Kind::Ident if token.text == "deriving" => next.is_some_and(|n| n.is_ident("instance")) && token.column == 0,
        Kind::Ident => is_scope_or_syntax_keyword(token.text) || token.column == 0 && is_command_start(token.text),
        Kind::DocComment => token.column == 0,
        Kind::Symbol if token.column == 0 => {
            token.is_symbol('@') && next.is_some_and(|n| n.is_symbol('[') && n.start == token.end())
                || token.is_symbol('#') && next.is_some_and(|n| n.kind == Kind::Ident && n.start == token.end())
        }
        _ => false,
    }
}

enum Frame {
    Namespace { name: String, opens: Vec<String> },
    Section { opens: Vec<String> },
    Mutual,
}

struct Scopes {
    /// The opens written outside of any namespace or section.
    root_opens: Vec<String>,
    frames: Vec<Frame>,
}

impl Scopes {
    fn namespace(&self) -> String {
        let parts: Vec<&str> = self
            .frames
            .iter()
            .filter_map(|f| match f {
                Frame::Namespace { name, .. } => Some(name.as_str()),
                _ => None,
            })
            .collect();
        parts.join(".")
    }

    fn opens(&self) -> Vec<String> {
        let mut all = self.root_opens.clone();
        for frame in &self.frames {
            if let Frame::Namespace { opens, .. } | Frame::Section { opens } = frame {
                all.extend(opens.iter().cloned());
            }
        }
        all
    }

    fn add_open(&mut self, text: String) {
        let target = self.frames.iter_mut().rev().find_map(|f| match f {
            Frame::Namespace { opens, .. } | Frame::Section { opens } => Some(opens),
            Frame::Mutual => None,
        });
        target.unwrap_or(&mut self.root_opens).push(text);
    }

    /// `end` or `end Name`.
    fn end(&mut self, name: Option<&str>) {
        match self.frames.last_mut() {
            // `namespace A.B` ... `end B` leaves namespace `A` open.
            Some(Frame::Namespace { name: open, .. })
                if name.is_some_and(|n| open.len() > n.len() && open.ends_with(n) && open[..open.len() - n.len()].ends_with('.')) =>
            {
                let keep = open.len() - name.unwrap().len() - 1;
                open.truncate(keep);
            }
            Some(_) => {
                self.frames.pop();
            }
            None => {}
        }
    }
}

/// Scan a file.
pub fn scan(src: &str) -> FileScan {
    let header = read_header(src);
    let tokens: Vec<Token<'_>> = Lexer::at(src, header.end).collect();
    // Split into commands.  A command whose last token is `in` continues
    // with the next one (`open Foo in` on a line of its own).
    let mut starts: Vec<usize> = Vec::new();
    for (i, token) in tokens.iter().enumerate() {
        if starts_command(token, tokens.get(i + 1)) {
            // A command goes on after `in`, and after a doc comment,
            // attributes and modifiers that have not reached their keyword.
            let continues = starts.last().is_some_and(|&first| {
                tokens[i - 1].is_ident("in") || only_modifiers(&tokens[first..i])
            });
            if !continues {
                starts.push(i);
            }
        }
    }
    let mut scan = FileScan { header, entries: Vec::new(), commands: starts.len() };
    let mut scopes = Scopes { root_opens: Vec::new(), frames: Vec::new() };
    for (n, &first) in starts.iter().enumerate() {
        let last = starts.get(n + 1).copied().unwrap_or(tokens.len());
        let command = &tokens[first..last];
        let text_end = tokens.get(last).map_or(src.len(), |t| t.start);
        let text = || src[command[0].start..text_end].trim_end().to_string();
        // Find the keyword: after the doc comment, attributes, modifiers,
        // and any commands prefixed with `in`.
        let mut at = 0;
        let mut attr_kind = AttrKind::Global;
        let keyword = loop {
            let Some(token) = command.get(at) else { break None };
            match token.kind {
                Kind::DocComment => at += 1,
                Kind::Symbol if token.is_symbol('@') && command.get(at + 1).is_some_and(|t| t.is_symbol('[')) => {
                    at = skip_brackets(command, at + 1);
                }
                Kind::Ident if is_modifier(token.text) => {
                    match token.text {
                        "local" => attr_kind = AttrKind::Local,
                        "scoped" => {
                            attr_kind = AttrKind::Scoped(None);
                            // `scoped[NS]`
                            if command.get(at + 1).is_some_and(|t| t.is_symbol('[') && t.start == token.end()) {
                                let close = skip_brackets(command, at + 1);
                                let inner = &command[at + 2..close.saturating_sub(1).max(at + 2)];
                                if let (Some(a), Some(b)) = (inner.first(), inner.last()) {
                                    attr_kind = AttrKind::Scoped(Some(src[a.start..b.end()].to_string()));
                                }
                                at = close - 1;
                            }
                        }
                        _ => {}
                    }
                    at += 1;
                }
                Kind::Ident if takes_in(token.text) => {
                    // `open Foo in <command>`: the keyword is after `in`.
                    match command[at..].iter().position(|t| t.is_ident("in")) {
                        Some(offset)
                            if !command[at + 1..at + offset].iter().any(|t| t.line_start && is_command_start(t.text)) =>
                        {
                            at += offset + 1;
                        }
                        _ => break Some(at),
                    }
                }
                _ => break Some(at),
            }
        };
        let Some(keyword_at) = keyword else { continue };
        let keyword = command[keyword_at];
        if keyword.kind != Kind::Ident {
            continue;
        }
        let prefixed = keyword_at > 0 && command[..keyword_at].iter().any(|t| t.is_ident("in"));
        match keyword.text {
            "namespace" if !prefixed => {
                if let Some(name) = command.get(keyword_at + 1).filter(|t| t.kind == Kind::Ident) {
                    scopes.frames.push(Frame::Namespace { name: module_name(name.text), opens: Vec::new() });
                }
            }
            "section" if !prefixed => scopes.frames.push(Frame::Section { opens: Vec::new() }),
            "mutual" => scopes.frames.push(Frame::Mutual),
            "end" => {
                let name = command.get(keyword_at + 1).filter(|t| t.kind == Kind::Ident && !t.line_start);
                scopes.end(name.map(|t| t.text));
            }
            "open" if !prefixed => scopes.add_open(text()),
            word => {
                if let Some(kind) = SyntaxKind::of_keyword(word) {
                    let namespace = scopes.namespace();
                    scan.entries.push(SyntaxEntry {
                        kind,
                        keyword: word.to_string(),
                        attr_kind,
                        namespace,
                        opens: scopes.opens(),
                        text: text(),
                        line: src[..command[0].start].matches('\n').count() as u32 + 1,
                    });
                }
            }
        }
    }
    scan
}

/// Whether the tokens are only what may precede the keyword of a command:
/// a doc comment, attributes and modifiers.
fn only_modifiers(tokens: &[Token<'_>]) -> bool {
    let mut at = 0;
    while let Some(token) = tokens.get(at) {
        match token.kind {
            Kind::DocComment if token.text.starts_with("/--") => at += 1,
            Kind::Symbol if token.is_symbol('@') && tokens.get(at + 1).is_some_and(|t| t.is_symbol('[')) => {
                at = skip_brackets(tokens, at + 1);
            }
            Kind::Ident if is_modifier(token.text) => {
                at += 1;
                // `scoped[NS]`
                if tokens.get(at).is_some_and(|t| t.is_symbol('[') && t.start == token.end()) {
                    at = skip_brackets(tokens, at);
                }
            }
            _ => return false,
        }
    }
    true
}

/// The index after the bracket group that opens at `tokens[open]`.
fn skip_brackets(tokens: &[Token<'_>], open: usize) -> usize {
    let mut depth = 0usize;
    for (i, token) in tokens.iter().enumerate().skip(open) {
        if token.is_symbol('[') {
            depth += 1;
        } else if token.is_symbol(']') {
            depth -= 1;
            if depth == 0 {
                return i + 1;
            }
        }
    }
    tokens.len()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn headers() {
        let h = read_header("/- copyright -/\nimport A.B\nimport C -- trailing\n\ntheorem import : True := trivial");
        assert!(!h.is_module && !h.is_prelude);
        assert_eq!(h.imports.iter().map(|i| i.module.as_str()).collect::<Vec<_>>(), ["A.B", "C"]);

        let src = "module\n\npublic import Mathlib.Init\nimport all Foo.Bar\npublic meta import Lean.Elab\nmeta import «Odd Name».X\n\n/-! doc -/\n@[expose] public section";
        let h = read_header(src);
        assert!(h.is_module);
        let flags: Vec<_> = h.imports.iter().map(|i| (i.module.as_str(), i.public, i.meta, i.all)).collect();
        assert_eq!(flags, [
            ("Mathlib.Init", true, false, false),
            ("Foo.Bar", false, false, true),
            ("Lean.Elab", true, true, false),
            ("Odd Name.X", false, true, false),
        ]);
        assert!(src[h.end..].trim_start().starts_with("/-! doc -/"));
        assert!(read_header("prelude\nimport Init.Core").is_prelude);
        assert!(read_header("/- /- nested -/ still a comment -/ def x := 1").imports.is_empty());
        // A module may be called `all`.
        let h = read_header("import all\nimport all all\ndef x := 1");
        assert_eq!(h.imports.iter().map(|i| (i.module.as_str(), i.all)).collect::<Vec<_>>(), [("all", false), ("all", true)]);
    }

    fn kinds(scan: &FileScan) -> Vec<(SyntaxKind, &str, &str)> {
        scan.entries.iter().map(|e| (e.kind, e.keyword.as_str(), e.namespace.as_str())).collect()
    }

    #[test]
    fn syntax_commands_with_their_scopes() {
        let src = r#"import Foo

open Lean Meta

namespace A.B

/-- Addition. -/
scoped infixl:65 " +' " => myAdd

section
open Classical in
theorem t : True := by
  open Nat in exact trivial

local notation "⟪" x "⟫" => f x
end

@[inherit_doc] notation:max "‖" x "‖₊" => nnnorm x
theorem u : 1 = 1 :=
rfl

end B

scoped[Topology] notation "𝓝" => nhds

macro "my_tac" : tactic => `(tactic| simp)
macro_rules
  | `(tactic| trivial) => `(tactic| my_tac)

end A

set_option hygiene false in
notation "top" => f

syntax (name := foo) "foo " term : tactic
declare_syntax_cat widget
elab "bar" : tactic => do
  pure ()
initialize myExt : Nat ← pure 1
run_cmd Lean.logInfo "x"
"#;
        let scan = scan(src);
        use SyntaxKind::*;
        assert_eq!(kinds(&scan), [
            (Notation, "infixl", "A.B"),
            (Notation, "notation", "A.B"),
            (Notation, "notation", "A.B"),
            (Notation, "notation", "A"),
            (Macro, "macro", "A"),
            (MacroRules, "macro_rules", "A"),
            (Notation, "notation", ""),
            (Syntax, "syntax", ""),
            (SyntaxCat, "declare_syntax_cat", ""),
            (Elab, "elab", ""),
            (Initialize, "initialize", ""),
            (RunCmd, "run_cmd", ""),
        ]);
        let e = &scan.entries;
        assert_eq!(e[0].attr_kind, AttrKind::Scoped(None));
        assert_eq!(e[0].text, "/-- Addition. -/\nscoped infixl:65 \" +' \" => myAdd");
        assert_eq!(e[0].line, 7);
        assert_eq!(e[0].opens, ["open Lean Meta"]);
        // `open ... in` applies to one command and is not a scope command,
        // neither in front of a command nor inside a proof.
        assert_eq!(e[1].attr_kind, AttrKind::Local);
        assert_eq!(e[1].opens, ["open Lean Meta"]);
        assert_eq!(e[2].attr_kind, AttrKind::Global);
        assert!(e[2].text.starts_with("@[inherit_doc] notation:max"));
        // The text ends where the next command starts, not at a later line
        // that merely is not indented.
        assert!(e[2].text.ends_with("nnnorm x"));
        assert_eq!(e[3].attr_kind, AttrKind::Scoped(Some("Topology".into())));
        assert!(e[5].text.contains("| `(tactic| trivial)"));
        // A prefix with `in` on its own line belongs to the command.
        assert_eq!(e[6].text, "set_option hygiene false in\nnotation \"top\" => f");
        assert_eq!(e[6].namespace, "");
    }

    #[test]
    fn scopes_close_one_at_a_time() {
        let src = "namespace A.B\nsection S\nopen X\nmutual\n  def f := 1\nend\nnotation \"a\" => 1\nend S\nnotation \"b\" => 2\nend B\nnotation \"c\" => 3\nend A\nnotation \"d\" => 4\n";
        let scan = scan(src);
        let seen: Vec<(&str, usize)> = scan.entries.iter().map(|e| (e.namespace.as_str(), e.opens.len())).collect();
        assert_eq!(seen, [("A.B", 1), ("A.B", 0), ("A", 0), ("", 0)]);
    }
}
