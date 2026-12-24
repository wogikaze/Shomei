//! Where the declarations of a module stand in its source, with their documentation, for going to a definition and
//! for hovering.  The source is looked through as text: the namespaces and the names after the keywords that
//! declare.  A constant that no name in the text stands for (one a `structure` or an attribute makes) is where the
//! nearest name it is under is.
use rustc_hash::FxHashMap;
use shomei_syntax::lex::{Kind, Lexer, Token};
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// A declaration in a source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Place {
    /// The name after the keyword.
    pub range: Range<usize>,
    pub doc: Option<String>,
}

/// A source looked through.
pub struct Source {
    pub path: PathBuf,
    pub text: Arc<str>,
    pub(super) places: FxHashMap<String, Place>,
}

fn declares(word: &str) -> bool {
    matches!(word, "theorem" | "lemma" | "def" | "abbrev" | "instance" | "axiom" | "opaque" | "inductive" | "coinductive" | "structure" | "class" | "irreducible_def" | "alias")
}

/// What the text of a documentation comment says.
fn doc_text(token: &str) -> String {
    token.trim_start_matches("/--").trim_end_matches("-/").trim().to_string()
}

/// The declarations of `text` by their full names.
pub fn places(text: &str) -> FxHashMap<String, Place> {
    let tokens: Vec<Token> = Lexer::new(text).collect();
    let mut out = FxHashMap::default();
    // The names of the open `namespace`s; none for a `section`.
    let mut frames: Vec<Option<String>> = Vec::new();
    let mut doc: Option<String> = None;
    let plain = |name: &str| -> String { name.chars().filter(|c| !matches!(c, '«' | '»')).collect() };
    for (i, token) in tokens.iter().enumerate() {
        if token.kind == Kind::DocComment {
            doc = (!token.text.starts_with("/-!")).then(|| doc_text(token.text));
            continue;
        }
        if token.kind != Kind::Ident {
            continue;
        }
        let next = tokens.get(i + 1).filter(|n| n.kind == Kind::Ident);
        // Words at the beginning of a line: elsewhere these are parts of terms and tactics.
        if token.line_start {
            match token.text {
                "namespace" => {
                    if let Some(next) = next {
                        frames.push(Some(plain(next.text)));
                    }
                    continue;
                }
                "section" => {
                    frames.push(None);
                    continue;
                }
                "mutual" => {
                    frames.push(None);
                    continue;
                }
                "end" => {
                    let named = next.filter(|n| text[token.end()..n.start].trim_matches(' ').is_empty() && !n.line_start).map(|n| plain(n.text));
                    match (frames.last_mut(), named) {
                        // `end B` inside `namespace A.B` leaves `A` open.
                        (Some(Some(open)), Some(name)) if open.len() > name.len() && open.ends_with(&format!(".{name}")) => open.truncate(open.len() - name.len() - 1),
                        _ => {
                            frames.pop();
                        }
                    }
                    continue;
                }
                _ => {}
            }
        }
        // The documentation is of the command it stands before.
        let modifier = matches!(token.text, "private" | "protected" | "public" | "noncomputable" | "unsafe" | "partial" | "nonrec" | "meta" | "scoped" | "local");
        if token.line_start && token.column == 0 && !declares(token.text) && !modifier {
            doc = None;
        }
        // `class inductive`, `class abbrev`: the name is after the second word.
        if !declares(token.text) || next.is_none_or(|n| declares(n.text)) {
            continue;
        }
        let first = (0..=i).rev().find(|&k| tokens[k].line_start).unwrap_or(i);
        let modifiers = tokens[first..i].iter().all(|t| t.kind != Kind::Ident || matches!(t.text, "private" | "protected" | "public" | "noncomputable" | "unsafe" | "partial" | "nonrec" | "meta" | "scoped" | "local" | "class")) || tokens[first].is_symbol('@');
        if !modifiers {
            continue;
        }
        let name = next.expect("a name follows");
        let written = plain(name.text);
        let full = match written.strip_prefix("_root_.") {
            Some(root) => root.to_string(),
            None => frames.iter().flatten().chain([&written]).cloned().collect::<Vec<_>>().join("."),
        };
        let end = match token.text {
            // An `instance` may have a priority or its type where others have a name.
            "instance" if tokens.get(i + 2).is_some_and(|t| t.is_symbol('=')) => continue,
            _ => name.end(),
        };
        out.entry(full).or_insert(Place { range: name.start..end, doc: doc.take() });
    }
    out
}

impl Source {
    pub fn read(path: &Path) -> Option<Source> {
        let text: Arc<str> = std::fs::read_to_string(path).ok()?.into();
        let places = places(&text);
        Some(Source { path: path.to_path_buf(), text, places })
    }

    /// Where `name` is declared, or the nearest name it is under; whether it is `name` itself.
    pub fn find(&self, name: &str) -> Option<(&Place, bool)> {
        if let Some(place) = self.places.get(name) {
            return Some((place, true));
        }
        let mut at = name;
        while let Some((prefix, _)) = at.rsplit_once('.') {
            if let Some(place) = self.places.get(prefix) {
                return Some((place, false));
            }
            at = prefix;
        }
        None
    }
}

/// The sources of modules, read when they are asked about.
#[derive(Default)]
pub struct Sources {
    pub roots: Vec<PathBuf>,
    read: FxHashMap<String, Option<Arc<Source>>>,
}

impl Sources {
    pub fn new(roots: Vec<PathBuf>) -> Sources {
        Sources { roots, read: FxHashMap::default() }
    }

    pub fn module(&mut self, module: &str) -> Option<Arc<Source>> {
        if let Some(read) = self.read.get(module) {
            return read.clone();
        }
        let relative = PathBuf::from(module.replace('.', "/")).with_extension("lean");
        let read = self.roots.iter().map(|root| root.join(&relative)).find(|p| p.is_file()).and_then(|p| Source::read(&p)).map(Arc::new);
        self.read.insert(module.to_string(), read.clone());
        read
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn declarations_are_found_by_their_full_names() {
        let text = "/-- The first. -/\ndef a := 1\nnamespace N.M\nsection\n@[simp] theorem b : 1 = 1 := by\n  have := 2\n  rfl\nend\n/-- A thing. -/\nprivate structure S where\n  x : Nat\nend M\nlemma c : 1 = 1 := rfl\nend N\ntheorem _root_.d.e : 1 = 1 := rfl\n";
        let found = places(text);
        let mut names: Vec<&str> = found.keys().map(String::as_str).collect();
        names.sort();
        assert_eq!(names, ["N.M.S", "N.M.b", "N.c", "a", "d.e"]);
        assert_eq!(found["a"].doc.as_deref(), Some("The first."));
        assert_eq!(found["N.M.S"].doc.as_deref(), Some("A thing."));
        assert_eq!(&text[found["N.c"].range.clone()], "c");
        let source = Source { path: PathBuf::new(), text: text.into(), places: found };
        assert_eq!(source.find("N.M.S.x").map(|(p, own)| (&text[p.range.clone()], own)), Some(("S", false)));
        assert!(source.find("zzz").is_none());
    }
}
