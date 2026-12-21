//! The part of Lean's lexical grammar that does not depend on the token
//! table: whitespace and comments, identifiers, numbers, strings and
//! character literals (`Lean/Parser/Basic.lean`).
//!
//! Symbols do depend on the token table (the longest known token wins), so
//! this lexer hands out any other character as a one-character symbol.

use crate::chars::{ID_BEGIN_ESCAPE, ID_END_ESCAPE, is_id_first, is_id_rest};

/// A lexical element.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    /// An identifier, possibly with several components (`Foo.bar`, `«a b».c`).
    Ident,
    Number,
    /// A string literal, raw or interpolated ones included.
    Str,
    Char,
    /// `/-- ... -/` or `/-! ... -/`.
    DocComment,
    /// Any other character.
    Symbol,
}

/// A token with its place in the source.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Token<'a> {
    pub kind: Kind,
    pub text: &'a str,
    /// Byte offset of the token.
    pub start: usize,
    /// Whether the token is the first on its line.
    pub line_start: bool,
    /// The column of the token, in characters.
    pub column: u32,
}

impl Token<'_> {
    pub fn end(&self) -> usize {
        self.start + self.text.len()
    }

    pub fn is_ident(&self, word: &str) -> bool {
        self.kind == Kind::Ident && self.text == word
    }

    pub fn is_symbol(&self, c: char) -> bool {
        self.kind == Kind::Symbol && self.text.starts_with(c)
    }
}

fn char_at(src: &str, at: usize) -> Option<char> {
    src[at..].chars().next()
}

/// The end of the block comment whose opening `/-` ends at `at`.  Block
/// comments nest.
fn block_comment_end(src: &str, mut at: usize) -> usize {
    let bytes = src.as_bytes();
    let mut depth = 1;
    while at < bytes.len() {
        if bytes[at..].starts_with(b"-/") {
            at += 2;
            depth -= 1;
            if depth == 0 {
                return at;
            }
        } else if bytes[at..].starts_with(b"/-") {
            at += 2;
            depth += 1;
        } else {
            at += 1;
        }
    }
    at
}

/// Skip whitespace and comments.  Doc comments (`/--`, `/-!`) are tokens.
pub fn skip_trivia(src: &str, mut at: usize) -> usize {
    let bytes = src.as_bytes();
    loop {
        match bytes.get(at) {
            Some(b' ' | b'\t' | b'\r' | b'\n') => at += 1,
            Some(b'-') if bytes.get(at + 1) == Some(&b'-') => {
                while at < bytes.len() && bytes[at] != b'\n' {
                    at += 1;
                }
            }
            Some(b'/') if bytes.get(at + 1) == Some(&b'-') && !matches!(bytes.get(at + 2), Some(b'-' | b'!')) => {
                at = block_comment_end(src, at + 2);
            }
            // Other Unicode whitespace.
            Some(&b) if b >= 0x80 => match char_at(src, at) {
                Some(c) if c.is_whitespace() => at += c.len_utf8(),
                _ => return at,
            },
            _ => return at,
        }
    }
}

/// The end of the identifier at `at`, if one starts there.
pub fn ident_end(src: &str, at: usize) -> Option<usize> {
    let mut end = at;
    loop {
        let mut chars = src[end..].chars();
        match chars.next() {
            Some(ID_BEGIN_ESCAPE) => {
                let close = src[end..].find(ID_END_ESCAPE)?;
                end += close + ID_END_ESCAPE.len_utf8();
            }
            Some(c) if is_id_first(c) => {
                end += c.len_utf8();
                for c in chars {
                    if !is_id_rest(c) {
                        break;
                    }
                    end += c.len_utf8();
                }
            }
            _ => return (end > at).then_some(end),
        }
        // A dot continues the name when a component follows.
        let mut after = src[end..].chars();
        match (after.next(), after.next()) {
            (Some('.'), Some(c)) if is_id_first(c) || c == ID_BEGIN_ESCAPE => end += 1,
            _ => return Some(end),
        }
    }
}

/// The end of the number at `at` (which starts with a digit).
fn number_end(src: &str, at: usize) -> usize {
    let bytes = src.as_bytes();
    let mut end = at;
    while end < bytes.len() && (bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_') {
        end += 1;
    }
    // A decimal point followed by a digit: `1.5`, but not `x.1.2` or `n.succ`.
    if bytes.get(end) == Some(&b'.') && bytes.get(end + 1).is_some_and(|b| b.is_ascii_digit()) {
        end += 1;
        while end < bytes.len() && (bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_') {
            end += 1;
        }
        // An exponent with a sign: `1.5e-3`.
        if matches!(bytes.get(end), Some(b'-' | b'+')) && matches!(bytes.get(end - 1), Some(b'e' | b'E')) {
            end += 1;
            while end < bytes.len() && bytes[end].is_ascii_digit() {
                end += 1;
            }
        }
    }
    end
}

/// The end of the string literal whose opening quote is at `at`.  In an
/// interpolated string, `{` opens a term that runs to the matching `}`.
fn string_end(src: &str, at: usize, interpolated: bool) -> usize {
    let bytes = src.as_bytes();
    let mut end = at + 1;
    while end < bytes.len() {
        match bytes[end] {
            b'"' => return end + 1,
            b'\\' => end += 2,
            b'{' if interpolated => {
                let mut lexer = Lexer::at(src, end + 1);
                let mut depth = 1;
                end = bytes.len();
                while let Some(token) = lexer.next() {
                    if token.is_symbol('{') {
                        depth += 1;
                    } else if token.is_symbol('}') {
                        depth -= 1;
                        if depth == 0 {
                            end = token.end();
                            break;
                        }
                    }
                }
            }
            _ => end += 1,
        }
    }
    bytes.len()
}

/// The end of the raw string at `at` (`r"..."`, `r#"..."#`), if one starts there.
fn raw_string_end(src: &str, at: usize) -> Option<usize> {
    let bytes = src.as_bytes();
    if bytes.get(at) != Some(&b'r') {
        return None;
    }
    let mut hashes = 0;
    while bytes.get(at + 1 + hashes) == Some(&b'#') {
        hashes += 1;
    }
    if bytes.get(at + 1 + hashes) != Some(&b'"') {
        return None;
    }
    let mut end = at + 2 + hashes;
    while end < bytes.len() {
        if bytes[end] == b'"' && bytes[end + 1..].iter().take(hashes).filter(|&&b| b == b'#').count() == hashes {
            return Some(end + 1 + hashes);
        }
        end += 1;
    }
    Some(bytes.len())
}

/// The end of the character literal at `at` (a `'`), if one starts there.
/// A quote that does not start a literal is a symbol (`f '' s`).
fn char_end(src: &str, at: usize) -> Option<usize> {
    let mut chars = src[at + 1..].char_indices();
    let (_, first) = chars.next()?;
    if first == '\\' {
        // An escape: up to the closing quote, which comes within a few characters.
        let rest = &src[at + 2..];
        let close = rest.char_indices().skip(1).take(10).find(|(_, c)| *c == '\'')?.0;
        return Some(at + 2 + close + 1);
    }
    if first == '\'' {
        return None;
    }
    match chars.next() {
        Some((i, '\'')) => Some(at + 1 + i + 1),
        _ => None,
    }
}

/// A lexer over a source text.
#[derive(Clone)]
pub struct Lexer<'a> {
    src: &'a str,
    pos: usize,
    /// Where the line of `pos` starts, and whether a token was seen on it.
    line: usize,
    seen_on_line: bool,
    /// The previous token was an identifier ending in `!` with a quote
    /// right after it: the string that follows is interpolated.
    interpolated_next: bool,
}

impl<'a> Lexer<'a> {
    pub fn new(src: &'a str) -> Self {
        Self::at(src, 0)
    }

    /// A lexer that starts at byte `pos`.
    pub fn at(src: &'a str, pos: usize) -> Self {
        let line = src[..pos].rfind('\n').map_or(0, |i| i + 1);
        let seen_on_line = !src[line..pos].trim().is_empty();
        Self { src, pos, line, seen_on_line, interpolated_next: false }
    }

    pub fn pos(&self) -> usize {
        self.pos
    }

    pub fn source(&self) -> &'a str {
        self.src
    }
}

impl<'a> Iterator for Lexer<'a> {
    type Item = Token<'a>;

    fn next(&mut self) -> Option<Token<'a>> {
        let src = self.src;
        let start = skip_trivia(src, self.pos);
        if let Some(newline) = src[self.pos..start].rfind('\n') {
            self.line = self.pos + newline + 1;
            self.seen_on_line = false;
        }
        let first = char_at(src, start)?;
        let bytes = src.as_bytes();
        let (kind, end) = if bytes[start..].starts_with(b"/-") {
            (Kind::DocComment, block_comment_end(src, start + 2))
        } else if first == '"' {
            (Kind::Str, string_end(src, start, self.interpolated_next))
        } else if let Some(end) = raw_string_end(src, start) {
            (Kind::Str, end)
        } else if let Some(end) = ident_end(src, start) {
            (Kind::Ident, end)
        } else if first.is_ascii_digit() {
            (Kind::Number, number_end(src, start))
        } else if first == '\'' {
            match char_end(src, start) {
                Some(end) => (Kind::Char, end),
                None => (Kind::Symbol, start + 1),
            }
        } else {
            (Kind::Symbol, start + first.len_utf8())
        };
        let end = end.min(src.len());
        self.interpolated_next =
            kind == Kind::Ident && src[start..end].ends_with('!') && bytes.get(end) == Some(&b'"');
        let token = Token {
            kind,
            text: &src[start..end],
            start,
            line_start: !self.seen_on_line,
            column: src[self.line..start].chars().count() as u32,
        };
        self.seen_on_line = true;
        // A token may span lines (a doc comment, a string).
        if let Some(newline) = src[start..end].rfind('\n') {
            self.line = start + newline + 1;
        }
        self.pos = end;
        Some(token)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lex(src: &str) -> Vec<(Kind, &str)> {
        Lexer::new(src).map(|t| (t.kind, t.text)).collect()
    }

    #[test]
    fn comments_are_skipped_and_doc_comments_are_tokens() {
        use Kind::*;
        assert_eq!(
            lex("-- line\n/- block /- nested -/ still -/ theorem /-- doc -/ foo /-! mod -/"),
            [(Ident, "theorem"), (DocComment, "/-- doc -/"), (Ident, "foo"), (DocComment, "/-! mod -/")]
        );
        assert_eq!(lex("a - b -- c\n- d"), [(Ident, "a"), (Symbol, "-"), (Ident, "b"), (Symbol, "-"), (Ident, "d")]);
    }

    #[test]
    fn identifiers() {
        use Kind::*;
        assert_eq!(lex("Foo.bar x' h₁ «a b».c α.β n! x?"), [
            (Ident, "Foo.bar"), (Ident, "x'"), (Ident, "h₁"), (Ident, "«a b».c"), (Ident, "α.β"), (Ident, "n!"), (Ident, "x?")
        ]);
        // A dot that is not followed by a component is a symbol; so are λ and →.
        assert_eq!(lex("x.1 f.{u} a.«b» s.2.1"), [
            (Ident, "x"), (Symbol, "."), (Number, "1"), (Ident, "f"), (Symbol, "."), (Symbol, "{"), (Ident, "u"),
            (Symbol, "}"), (Ident, "a.«b»"), (Ident, "s"), (Symbol, "."), (Number, "2.1")
        ]);
        assert_eq!(lex("λ x → y"), [(Symbol, "λ"), (Ident, "x"), (Symbol, "→"), (Ident, "y")]);
    }

    #[test]
    fn literals() {
        use Kind::*;
        assert_eq!(lex(r#""a \" b" 'c' '\n' '\'' 12 0x1F 1.5 1.5e-3 2e10"#), [
            (Str, r#""a \" b""#), (Char, "'c'"), (Char, "'\\n'"), (Char, "'\\''"), (Number, "12"), (Number, "0x1F"),
            (Number, "1.5"), (Number, "1.5e-3"), (Number, "2e10")
        ]);
        // A quote that does not open a character literal is a symbol.
        assert_eq!(lex("f '' s"), [(Ident, "f"), (Symbol, "'"), (Symbol, "'"), (Ident, "s")]);
        assert_eq!(lex(r###"r"a\b" r#"a "quoted" b"# r"###), [(Str, r#"r"a\b""#), (Str, r###"r#"a "quoted" b"#"###), (Ident, "r")]);
        // An interpolated string holds terms, which may hold strings.
        assert_eq!(lex(r#"s!"a {f "}" x} b" y"#), [(Ident, "s!"), (Str, r#""a {f "}" x} b""#), (Ident, "y")]);
        assert_eq!(lex(r#""a {b" c"#), [(Str, r#""a {b""#), (Ident, "c")]);
    }

    #[test]
    fn positions() {
        let tokens: Vec<Token<'_>> = Lexer::new("theorem foo :\n    a = b := by\n  simp\nend").collect();
        let starts: Vec<(&str, bool, u32)> = tokens.iter().map(|t| (t.text, t.line_start, t.column)).collect();
        assert_eq!(starts[0], ("theorem", true, 0));
        assert_eq!(starts[1], ("foo", false, 8));
        assert_eq!(starts[3], ("a", true, 4));
        assert_eq!(*starts.last().unwrap(), ("end", true, 0));
        assert_eq!(tokens[1].start, 8);
        assert_eq!(tokens[1].end(), 11);
        // Columns count characters, not bytes.
        let t: Vec<Token<'_>> = Lexer::new("αβ x").collect();
        assert_eq!(t[1].column, 3);
    }
}
