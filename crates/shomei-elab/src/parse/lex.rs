//! Lean's token function (`Lean/Parser/Basic.lean`: `whitespace`, `tokenFn` and the literal functions): from a
//! position, the next token with its source information, positions being byte offsets into the file.
use super::chars::{ID_BEGIN_ESCAPE, ID_END_ESCAPE, is_id_first, is_id_rest, is_whitespace};
use super::tokens::TokenTable;

/// What a token is: an atom of the token table, an identifier, or a literal of the given kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Atom,
    Ident,
    Num,
    Scientific,
    Str,
    Char,
    Name,
}

/// A token as stock's `SourceInfo.original` records it: it spans `start..stop`, and the whitespace and
/// comments after it run to `trail`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tok {
    pub kind: Kind,
    pub start: usize,
    pub stop: usize,
    pub trail: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LexError {
    pub pos: usize,
    pub msg: &'static str,
    /// Whether `msg` is what was expected (`mkErrorAt`) rather than what was unexpected (`mkUnexpectedErrorAt`).
    pub expected: bool,
    /// Whether the error pushes a missing node (`mkUnexpectedError`'s `pushMissing`): `whitespace`'s errors do not.
    pub push_missing: bool,
    /// The token lexed before its trailing whitespace failed, which Lean pushes before the error (`mkNodeToken`).
    pub token: Option<Tok>,
}

type R<T> = Result<T, LexError>;
pub(super) type IdentParts = smallvec::SmallVec<[(usize, usize); 2]>;

pub struct Lexer<'a> {
    pub src: &'a str,
    pub tokens: &'a TokenTable,
}

impl<'a> Lexer<'a> {
    pub fn new(src: &'a str, tokens: &'a TokenTable) -> Lexer<'a> {
        Lexer { src, tokens }
    }
    fn get(&self, i: usize) -> Option<char> {
        self.src.get(i..).and_then(|s| s.chars().next())
    }
    /// The character after the one at `i` (Lean's `getNext`).
    fn get_next(&self, i: usize) -> Option<char> {
        let c = self.get(i)?;
        self.get(i + c.len_utf8())
    }
    fn next(&self, i: usize) -> usize {
        i + self.get(i).map_or(1, |c| c.len_utf8())
    }
    fn err<T>(pos: usize, msg: &'static str) -> R<T> {
        Err(LexError { pos, msg, expected: false, push_missing: true, token: None })
    }

    /// Whitespace and comments from `i` (Lean's `whitespace`): `/--` and `/-!` are tokens, not comments. Its errors push
    /// no missing node.
    pub fn whitespace(&self, i: usize) -> R<usize> {
        self.whitespace_from(i).map_err(|e| LexError { push_missing: false, ..e })
    }
    fn whitespace_from(&self, mut i: usize) -> R<usize> {
        loop {
            let Some(c) = self.get(i) else { return Ok(i) };
            if c == '\t' {
                return Self::err(i, "tabs are not allowed; please configure your editor to expand them");
            } else if c == '\r' {
                return Self::err(i, "isolated carriage returns are not allowed");
            } else if is_whitespace(c) {
                i += 1;
            } else if c == '-' && self.get(i + 1) == Some('-') {
                i += 2;
                while let Some(d) = self.get(i) {
                    if d == '\n' {
                        break;
                    }
                    i += d.len_utf8();
                }
            } else if c == '/' && self.get(i + 1) == Some('-') {
                let k = i + 2;
                match self.get(k) {
                    Some('-' | '!') => return Ok(i),
                    _ => i = self.finish_comment_block(self.next(k), 1)?,
                }
            } else {
                return Ok(i);
            }
        }
    }
    /// The rest of a block comment from `i`, `nesting` levels deep, up to and including its `-/`.
    pub fn finish_comment_block(&self, mut i: usize, mut nesting: u32) -> R<usize> {
        loop {
            let Some(c) = self.get(i) else { return Self::err(i, "unterminated comment") };
            i += c.len_utf8();
            if c == '-' {
                match self.get(i) {
                    None => return Self::err(i, "unterminated comment"),
                    Some('/') => {
                        i += 1;
                        if nesting == 1 {
                            return Ok(i);
                        }
                        nesting -= 1;
                    }
                    _ => {}
                }
            } else if c == '/' {
                match self.get(i) {
                    None => return Self::err(i, "unterminated comment"),
                    Some('-') => {
                        i += 1;
                        nesting += 1;
                    }
                    _ => {}
                }
            }
        }
    }
    /// The token from `start` to `stop` with its trailing whitespace; when the whitespace fails, the error carries the
    /// token with the whitespace up to it.
    fn mk(&self, kind: Kind, start: usize, stop: usize) -> R<Tok> {
        match self.whitespace(stop) {
            Ok(trail) => Ok(Tok { kind, start, stop, trail }),
            Err(e) => Err(LexError { token: Some(Tok { kind, start, stop, trail: e.pos }), ..e }),
        }
    }

    /// The token at `i` (Lean's `tokenFn`).
    pub fn token(&self, i: usize) -> R<Tok> {
        self.token_with_parts(i, &mut IdentParts::new())
    }

    /// Retain the identifier spans from longest match, including when trailing whitespace raises an error.
    pub(super) fn token_with_parts(&self, i: usize, parts: &mut IdentParts) -> R<Tok> {
        let Some(c) = self.get(i) else { return Self::err(i, "unexpected end of input") };
        if c == '"' {
            let stop = self.str_lit(i + 1, i)?;
            self.mk(Kind::Str, i, stop)
        } else if c == '\'' && self.get_next(i) != Some('\'') {
            self.char_lit(i)
        } else if c.is_ascii_digit() {
            self.number(i)
        } else if c == '`' && self.get_next(i).is_some_and(|d| is_id_first(d) || d == ID_BEGIN_ESCAPE) {
            let stop = self.ident_end(i + 1, parts)?;
            self.mk(Kind::Name, i, stop)
        } else if c == 'r' && self.is_raw_str_start(i + 1) {
            let stop = self.raw_str(i)?;
            self.mk(Kind::Str, i, stop)
        } else {
            let tk = self.tokens.longest_match(self.src.as_bytes(), i);
            if is_id_first(c) || c == ID_BEGIN_ESCAPE {
                let stop = self.ident_end(i, parts)?;
                // A token at least as long as the identifier (a keyword) is the token.
                match tk {
                    Some(n) if n >= stop - i => self.mk(Kind::Atom, i, i + n),
                    _ => self.mk(Kind::Ident, i, stop),
                }
            } else {
                match tk {
                    Some(n) => self.mk(Kind::Atom, i, i + n),
                    // `mkTokenAndFixPos` without a token.
                    None => Err(LexError { pos: i, msg: "token", expected: true, push_missing: true, token: None }),
                }
            }
        }
    }

    /// The parts of a (dotted) identifier from `i`, and where it stops (Lean's `identFnAux`).
    pub(super) fn ident_end(&self, mut i: usize, parts: &mut IdentParts) -> R<usize> {
        parts.clear();
        loop {
            match self.get(i) {
                Some(ID_BEGIN_ESCAPE) => {
                    let start = i + ID_BEGIN_ESCAPE.len_utf8();
                    let Some(k) = self.src[start..].find(ID_END_ESCAPE) else {
                        return Self::err(start, "unterminated identifier escape");
                    };
                    parts.push((start, start + k));
                    i = start + k + ID_END_ESCAPE.len_utf8();
                }
                Some(c) if is_id_first(c) => {
                    let start = i;
                    i += c.len_utf8();
                    while let Some(d) = self.get(i).filter(|&d| is_id_rest(d)) {
                        i += d.len_utf8();
                    }
                    parts.push((start, i));
                }
                // `mkTokenAndFixPos` without a token (reached only at the identifier's start), or `mkEOIError`.
                Some(_) => return Err(LexError { pos: i, msg: "token", expected: true, push_missing: true, token: None }),
                None => return Self::err(i, "unexpected end of input"),
            }
            // A `.` followed by the start of another part continues the identifier.
            if self.get(i) == Some('.') && self.get(i + 1).is_some_and(|d| is_id_first(d) || d == ID_BEGIN_ESCAPE) {
                i += 1;
            } else {
                return Ok(i);
            }
        }
    }

    /// A field index after `.` (Lean's `fieldIdxFn`): digits, not starting with `0`.
    pub fn field_idx(&self, start: usize) -> R<Tok> {
        if !self.get(start).is_some_and(|c| c.is_ascii_digit() && c != '0') {
            return Self::err(start, "field index expected");
        }
        let mut i = start + 1;
        while self.get(i).is_some_and(|c| c.is_ascii_digit()) {
            i += 1;
        }
        self.mk(Kind::Num, start, i)
    }

    /// Hexadecimal digits from `i` (Lean's `hexNumberFn` without the prefix), at least one.
    pub fn hex_digits(&self, i: usize) -> R<usize> {
        self.take_digits(i, |c| c.is_ascii_hexdigit(), true)
    }

    fn hex_digit(&self, i: usize) -> R<usize> {
        match self.get(i) {
            Some(c) if c.is_ascii_hexdigit() => Ok(i + 1),
            None => Self::err(i, "unexpected end of input"),
            _ => Self::err(i, "invalid hexadecimal numeral"),
        }
    }
    /// After a `\` (Lean's `quotedCharCoreFn`); `in_string` admits string gaps.
    fn quoted_char(&self, i: usize, in_string: bool) -> R<usize> {
        self.quoted_char_core(i, in_string, false)
    }
    /// An escape after `\\` (Lean's `quotedCharCoreFn`); with `brace`, `{` is quotable too (inside
    /// interpolated strings).
    pub fn quoted_char_core(&self, i: usize, in_string: bool, brace: bool) -> R<usize> {
        match self.get(i) {
            None => Self::err(i, "unexpected end of input"),
            Some('\\' | '"' | '\'' | 'r' | 'n' | 't') => Ok(i + 1),
            Some('{') if brace => Ok(i + 1),
            Some('x') => self.hex_digit(i + 1).and_then(|j| self.hex_digit(j)),
            Some('u') => (0..4).try_fold(i + 1, |j, _| self.hex_digit(j)),
            Some('\n') if in_string => self.string_gap(i),
            _ => Self::err(i, "invalid escape sequence"),
        }
    }
    /// The whitespace of a string gap, which holds exactly one newline (Lean's `stringGapFn`).
    fn string_gap(&self, mut i: usize) -> R<usize> {
        let mut seen = false;
        loop {
            match self.get(i) {
                None => return Ok(i),
                Some('\n') => {
                    if seen {
                        return Self::err(i, "unexpected additional newline in string gap");
                    }
                    seen = true;
                    i += 1;
                }
                Some(c) if is_whitespace(c) => i += 1,
                _ if seen => return Ok(i),
                _ => return Self::err(i, "expecting newline in string gap"),
            }
        }
    }
    /// A string literal's rest from `i`, after its opening `"` at `start`.
    fn str_lit(&self, mut i: usize, start: usize) -> R<usize> {
        loop {
            let Some(c) = self.get(i) else { return Self::err(start, "unterminated string literal") };
            i += c.len_utf8();
            if c == '"' {
                return Ok(i);
            } else if c == '\\' {
                i = self.quoted_char(i, true)?;
            }
        }
    }
    fn char_lit(&self, start: usize) -> R<Tok> {
        let i = start + 1;
        let Some(c) = self.get(i) else { return Self::err(i, "unexpected end of input") };
        let mut i = i + c.len_utf8();
        if c == '\\' {
            i = self.quoted_char(i, false)?;
        }
        if self.get(i) != Some('\'') {
            // Lean consumes the character before reporting it.
            return Self::err(self.next(i), "missing end of character literal");
        }
        self.mk(Kind::Char, start, i + 1)
    }
    fn is_raw_str_start(&self, mut i: usize) -> bool {
        while self.get(i) == Some('#') {
            i += 1;
        }
        self.get(i) == Some('"')
    }
    /// A raw string literal `r#…"…"#…` from its `r` at `start`.
    fn raw_str(&self, start: usize) -> R<usize> {
        let mut i = start + 1;
        let mut num = 0;
        while self.get(i) == Some('#') {
            num += 1;
            i += 1;
        }
        i += 1; // the opening `"`
        loop {
            let Some(c) = self.get(i) else { return Self::err(start, "unterminated raw string literal") };
            i += c.len_utf8();
            if c != '"' {
                continue;
            }
            if num == 0 {
                return Ok(i);
            }
            let mut closing = 0;
            while closing < num && self.get(i) == Some('#') {
                closing += 1;
                i += 1;
            }
            if closing == num {
                return Ok(i);
            }
        }
    }
    /// Digits with `_` separators (Lean's `takeDigitsFn`).
    fn take_digits(&self, mut i: usize, is_digit: fn(char) -> bool, mut need: bool) -> R<usize> {
        loop {
            match self.get(i) {
                Some('_') => {
                    i += 1;
                    need = true;
                }
                Some(c) if is_digit(c) => {
                    i += 1;
                    need = false;
                }
                _ if need => return Self::err(i, "digit expected"),
                _ => return Ok(i),
            }
        }
    }
    /// A numeral from `start` (Lean's `numberFnAux`): binary, octal, hexadecimal, decimal or scientific.
    fn number(&self, start: usize) -> R<Tok> {
        let dec: fn(char) -> bool = |c| c.is_ascii_digit();
        if self.get(start) == Some('0') {
            match self.get(start + 1) {
                Some('b' | 'B') => return self.mk(Kind::Num, start, self.take_digits(start + 2, |c| c == '0' || c == '1', true)?),
                Some('o' | 'O') => return self.mk(Kind::Num, start, self.take_digits(start + 2, |c| ('0'..='7').contains(&c), true)?),
                Some('x' | 'X') => return self.mk(Kind::Num, start, self.take_digits(start + 2, |c| c.is_ascii_hexdigit(), true)?),
                _ => {}
            }
        }
        let i = self.take_digits(start + 1, dec, false)?;
        match self.get(i) {
            Some('.') if self.get(i + 1) == Some('.') => self.mk(Kind::Num, start, i),
            Some('.' | 'e' | 'E') => {
                // The optional fraction, then the optional exponent.
                let (mut i, bare_dot) = if self.get(i) == Some('.') {
                    if self.get(i + 1).is_some_and(|c| c.is_ascii_digit()) { (self.take_digits(i + 1, dec, false)?, false) } else { (i + 1, true) }
                } else {
                    (i, false)
                };
                match self.get(i) {
                    Some('e' | 'E') => {
                        let mut j = i + 1;
                        if matches!(self.get(j), Some('-' | '+')) {
                            j += 1;
                        }
                        if !self.get(j).is_some_and(|c| c.is_ascii_digit()) {
                            return Self::err(i, "missing exponent digits in scientific literal");
                        }
                        i = self.take_digits(j, dec, false)?;
                    }
                    Some(c) if bare_dot && (is_id_first(c) || c == ID_BEGIN_ESCAPE) => {
                        return Self::err(start, "unexpected identifier after decimal point; consider parenthesizing the number");
                    }
                    _ => {}
                }
                self.mk(Kind::Scientific, start, i)
            }
            _ => self.mk(Kind::Num, start, i),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn identifier_parts_survive_trailing_whitespace_errors() {
        let mut tokens = TokenTable::default();
        tokens.insert("if");
        let src = "if.α.«x.y» /- unfinished";
        let mut parts = IdentParts::new();
        let error = Lexer::new(src, &tokens).token_with_parts(0, &mut parts).unwrap_err();
        let token = error.token.unwrap();
        assert_eq!(error.msg, "unterminated comment");
        assert_eq!(token.kind, Kind::Ident);
        assert_eq!(token.stop, "if.α.«x.y»".len());
        assert_eq!(parts.iter().map(|&(a, b)| &src[a..b]).collect::<Vec<_>>(), ["if", "α", "x.y"]);
    }
}
