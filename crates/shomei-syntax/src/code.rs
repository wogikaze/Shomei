//! The code of a Lean source file as the catalogue compares it (`language/catalog.md`, 上流の定義との照合): its
//! tokens, without white space and comments.
//!
//! Two texts that differ only in white space and comments have the same tokens here.  (Lean itself reads a few texts
//! apart by their white space, `f [x]` and `f[x]` among them; the comparison is for noticing changes of the code,
//! and is by the specification without white space.)

use crate::lex::{Kind, Lexer, Token};
use crate::scan::read_header;

/// The tokens of `src` after its header, documentation left out.
fn tokens(src: &str) -> impl Iterator<Item = Token<'_>> {
    Lexer::at(src, read_header(src).end).filter(|t| t.kind != Kind::DocComment)
}

/// Write `token` after what `out` ends with, with a space where the two would else read as one word.
fn push(out: &mut String, token: &Token<'_>, last: &mut Option<Kind>) {
    let word = |k: Kind| matches!(k, Kind::Ident | Kind::Number | Kind::Char | Kind::Str);
    if last.is_some_and(word) && word(token.kind) {
        out.push(' ');
    }
    out.push_str(token.text);
    *last = Some(token.kind);
}

/// The whole code of a file, its imports left out.
pub fn normalized(src: &str) -> String {
    let (mut out, mut last) = (String::with_capacity(src.len()), None);
    for token in tokens(src) {
        push(&mut out, &token, &mut last);
    }
    out
}

/// The words that only code of the meta level has: the modifier of its declarations, the types of its monads and of
/// what it works on, and the commands that define syntax, macros, elaborators and simprocs.
const META_WORDS: &[&str] = &[
    "meta",
    "MetaM", "TacticM", "MacroM", "TermElabM", "CommandElabM", "CoreM", "SimpM", "Simproc", "DSimproc", "MVarId", "NormNumExt", "PositivityExt", "TSyntax", "Syntax", "elab",
    "elab_rules", "macro", "macro_rules", "syntax", "declare_syntax_cat", "simproc", "dsimproc", "simproc_decl", "dsimproc_decl", "simprocs", "initialize",
];

/// The commands at which a file is cut to tell its meta code from its mathematics.
const COMMANDS: &[&str] = &[
    "theorem", "lemma", "def", "abbrev", "instance", "structure", "class", "inductive", "axiom", "opaque", "example", "variable", "universe", "namespace", "section", "end",
    "notation", "notation3", "infix", "infixl", "infixr", "prefix", "postfix", "alias", "attribute", "elab", "elab_rules", "macro", "macro_rules", "syntax",
    "declare_syntax_cat", "simproc", "dsimproc", "simproc_decl", "dsimproc_decl", "initialize", "add_decl_doc", "assert_not_exists", "irreducible_def", "run_cmd",
];

/// The words that may stand between the start of a command and its keyword.
const MODIFIERS: &[&str] = &["private", "protected", "public", "noncomputable", "unsafe", "partial", "nonrec", "meta", "scoped", "local"];

/// Whether `src` may have code of the meta level: whether one of its words occurs in the text at all.
pub fn mentions_meta(src: &str) -> bool {
    META_WORDS.iter().any(|w| src.contains(w))
}

/// The commands of a file of mathematics that are code of the meta level, as [`normalized`] writes them, one a
/// line; empty when it has none.
///
/// A file is cut at the keywords of commands outside brackets, wherever they stand on the line, so that white space
/// does not change the cuts.
pub fn meta_commands(src: &str) -> String {
    let all: Vec<Token<'_>> = tokens(src).collect();
    let word = |t: &Token<'_>, of: &[&str]| t.kind == Kind::Ident && of.contains(&t.text);
    // Where each command starts: at its attributes and modifiers.
    let (mut starts, mut depth) = (vec![0usize], 0i32);
    // Where the attributes and modifiers in front of the token at hand begin.
    let mut lead: Option<usize> = None;
    let mut i = 0;
    while i < all.len() {
        let t = &all[i];
        if depth == 0 && t.is_symbol('@') && all.get(i + 1).is_some_and(|t| t.is_symbol('[')) {
            lead.get_or_insert(i);
            // Past the attributes, to the bracket that closes them.
            let mut open = 0;
            i += 1;
            while i < all.len() {
                match all[i].text {
                    "[" if all[i].kind == Kind::Symbol => open += 1,
                    "]" if all[i].kind == Kind::Symbol => open -= 1,
                    _ => {}
                }
                i += 1;
                if open == 0 {
                    break;
                }
            }
            continue;
        }
        if t.kind == Kind::Symbol {
            match t.text {
                "(" | "[" | "{" | "⟨" => depth += 1,
                ")" | "]" | "}" | "⟩" => depth = (depth - 1).max(0),
                _ => {}
            }
        }
        if depth == 0 && word(t, MODIFIERS) {
            lead.get_or_insert(i);
        } else {
            if depth == 0 && word(t, COMMANDS) {
                starts.push(lead.unwrap_or(i));
            }
            lead = None;
        }
        i += 1;
    }
    starts.push(all.len());
    let mut out = String::new();
    for cut in starts.windows(2) {
        let command = &all[cut[0]..cut[1]];
        let meta = |t: &Token<'_>| t.kind == Kind::Ident && t.text.split('.').any(|part| META_WORDS.contains(&part));
        if !command.iter().any(meta) {
            continue;
        }
        let mut last = None;
        for token in command {
            push(&mut out, token, &mut last);
        }
        out.push('\n');
    }
    out
}

/// What a text of code (as [`normalized`] or [`meta_commands`] writes it) declares and mentions, by last component:
/// how files of code are told to depend on each other.
#[derive(Default, Debug)]
pub struct Words {
    /// The declarations and kinds of syntax it declares.
    pub declares: Vec<String>,
    /// The words that pieces of syntax it declares start with (`syntax "ring_nf" …`).
    pub starts: Vec<String>,
    /// Every word in it.
    pub mentions: Vec<String>,
    /// The kinds of syntax it gives an elaborator or a macro for by an attribute (`@[tactic k]`).
    pub elaborates: Vec<String>,
}

pub fn words(code: &str) -> Words {
    let mut out = Words::default();
    let all: Vec<Token<'_>> = Lexer::new(code).collect();
    let last = |text: &str| text.rsplit('.').next().unwrap_or(text).trim_matches(['«', '»']).to_string();
    for (i, t) in all.iter().enumerate() {
        if t.kind != Kind::Ident {
            continue;
        }
        out.mentions.push(last(t.text));
        if ["syntax", "elab", "macro"].contains(&t.text) {
            // Past the precedence, the name and the priority, to the first word.
            let mut at = i + 1;
            while all.get(at).is_some_and(|t| t.is_symbol(':')) {
                at += 2;
            }
            while all.get(at).is_some_and(|t| t.is_symbol('(')) {
                while all.get(at).is_some_and(|t| !t.is_symbol(')')) {
                    at += 1;
                }
                at += 1;
            }
            if let Some(start) = all.get(at).filter(|t| t.kind == Kind::Str) {
                out.starts.push(start.text.trim_matches('"').trim().to_string());
            }
        }
        let previous = i.checked_sub(1).map(|j| &all[j]);
        let before = |word: &str| previous.is_some_and(|p| p.is_ident(word));
        let names = ["def", "abbrev", "structure", "inductive", "class", "opaque", "simproc", "dsimproc", "simproc_decl", "dsimproc_decl", "theorem", "lemma"];
        let named = t.text != "name" && i >= 3 && all[i - 1].is_symbol('=') && all[i - 2].is_symbol(':') && all[i - 3].is_ident("name");
        if named || names.iter().any(|w| before(w)) {
            out.declares.push(last(t.text));
        }
        let attributes = ["tactic", "term_elab", "command_elab", "macro"];
        if attributes.iter().any(|w| before(w)) && i >= 2 && (all[i - 2].is_symbol('[') || all[i - 2].is_symbol(',')) {
            out.elaborates.push(last(t.text));
        }
    }
    for list in [&mut out.declares, &mut out.starts, &mut out.mentions, &mut out.elaborates] {
        list.sort_unstable();
        list.dedup();
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const FILE: &str = r#"module
public import A.B
/-! About. -/
namespace N
/-- A tactic. -/
syntax (name := foo) "foo" (ppSpace colGt term)? : tactic -- its syntax
@[tactic foo] def evalFoo : Tactic := fun stx => do
  let x ← f stx "a  b" 'c'
  logInfo m!"{x} is /- no comment -/"
end N
"#;

    #[test]
    fn white_space_and_comments_do_not_count() {
        let other = FILE
            .replace("-- its syntax", "/- another\n comment -/")
            .replace("/-- A tactic. -/", "/-- Another word on it. -/")
            .replace("  let x ← f stx", "\n\n    let   x ←\n f\tstx")
            .replace("public import A.B", "public import A.C");
        assert_ne!(other, FILE);
        assert_eq!(normalized(&other), normalized(FILE));
    }

    #[test]
    fn everything_else_counts() {
        for (from, to) in [("f stx", "g stx"), ("f stx", "fstx"), ("a  b", "a b"), ("no comment", "a comment"), (":= fun", ":= λ"), ("'c'", "'d'")] {
            assert_ne!(normalized(&FILE.replace(from, to)), normalized(FILE), "{from} to {to}");
        }
    }

    #[test]
    fn the_meta_code_of_a_file_of_mathematics() {
        let file = "theorem a : True := by trivial\n@[positivity f _]\nmeta def evalF : PositivityExt where eval {u} x := do g (def y)\nlemma b : 1 = 1 := rfl\n";
        assert_eq!(meta_commands(file), "@[positivity f _]meta def evalF:PositivityExt where eval{u}x:=do g(def y)\n");
        assert_eq!(meta_commands(&file.replace("trivial", "simp").replace("lemma b", "  lemma\n c")), meta_commands(file));
        assert_eq!(meta_commands(&file.replace("]\nmeta def", "] meta\n   def").replace("trivial\n", "trivial ")), meta_commands(file));
        assert_eq!(meta_commands("theorem a : True := trivial"), "");
        // No type of the meta level is named in it.
        assert_eq!(meta_commands("lemma a : True := trivial\n@[gcongr_forward] meta def b : ForwardExt where\n  eval h g := f h g"), "@[gcongr_forward]meta def b:ForwardExt where eval h g:=f h g\n");
        assert!(meta_commands("open Lean in\nelab \"x\" : tactic => pure ()").starts_with("elab \"x\":tactic"));
    }

    #[test]
    fn what_files_declare_and_mention() {
        let w = words(&normalized(FILE));
        assert_eq!(w.declares, ["evalFoo", "foo"]);
        assert_eq!(w.elaborates, ["foo"]);
        assert_eq!(w.starts, ["foo"]);
        assert_eq!(words("syntax:max (name := a) (priority := low) \"b \" term : term").starts, ["b"]);
        assert!(w.mentions.contains(&"logInfo".to_string()));
    }
}
