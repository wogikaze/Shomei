//! A scanner for the JSON subset that lean4export writes, and the matching
//! string escaping.
//!
//! A record is split into the raw text of its fields without building a
//! tree; values are parsed where they are used.

use std::borrow::Cow;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JsonError(pub String);

impl std::fmt::Display for JsonError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for JsonError {}

pub type Result<T> = std::result::Result<T, JsonError>;

fn err<T>(message: impl Into<String>) -> Result<T> {
    Err(JsonError(message.into()))
}

/// The end of the JSON value starting at `at`.
fn value_end(bytes: &[u8], at: usize) -> Result<usize> {
    let mut i = at;
    let mut depth = 0usize;
    loop {
        let Some(&b) = bytes.get(i) else {
            return if depth == 0 && i > at { Ok(i) } else { err("truncated JSON value") };
        };
        match b {
            b'"' => {
                i += 1;
                loop {
                    match bytes.get(i) {
                        Some(b'"') => break,
                        Some(b'\\') => i += 2,
                        Some(_) => i += 1,
                        None => return err("unterminated JSON string"),
                    }
                }
                i += 1;
                if depth == 0 {
                    return Ok(i);
                }
            }
            b'{' | b'[' => {
                depth += 1;
                i += 1;
            }
            b'}' | b']' => {
                if depth == 0 {
                    return Ok(i);
                }
                depth -= 1;
                i += 1;
                if depth == 0 {
                    return Ok(i);
                }
            }
            b',' if depth == 0 => return Ok(i),
            _ => i += 1,
        }
    }
}

fn skip_ws(bytes: &[u8], mut i: usize) -> usize {
    while matches!(bytes.get(i), Some(b' ' | b'\t' | b'\r' | b'\n')) {
        i += 1;
    }
    i
}

const MAX_FIELDS: usize = 32;

/// The fields of a JSON object: keys and the raw text of their values.
#[derive(Clone, Copy)]
pub struct Fields<'a> {
    items: [(&'a str, &'a str); MAX_FIELDS],
    len: usize,
}

/// Split a JSON object into its fields.
pub fn object(raw: &str) -> Result<Fields<'_>> {
    let bytes = raw.as_bytes();
    let mut i = skip_ws(bytes, 0);
    if bytes.get(i) != Some(&b'{') {
        return err(format!("expected a JSON object, found `{}`", clip(raw)));
    }
    i = skip_ws(bytes, i + 1);
    let mut fields = Fields { items: [("", ""); MAX_FIELDS], len: 0 };
    if bytes.get(i) == Some(&b'}') {
        return Ok(fields);
    }
    loop {
        if bytes.get(i) != Some(&b'"') {
            return err("expected a JSON object key");
        }
        let key_end = value_end(bytes, i)?;
        let key = &raw[i + 1..key_end - 1];
        i = skip_ws(bytes, key_end);
        if bytes.get(i) != Some(&b':') {
            return err("expected `:` after a JSON object key");
        }
        i = skip_ws(bytes, i + 1);
        let end = value_end(bytes, i)?;
        if fields.len == MAX_FIELDS {
            return err("too many fields in a JSON object");
        }
        fields.items[fields.len] = (key, raw[i..end].trim_end());
        fields.len += 1;
        i = skip_ws(bytes, end);
        match bytes.get(i) {
            Some(b',') => i = skip_ws(bytes, i + 1),
            Some(b'}') => return Ok(fields),
            _ => return err("expected `,` or `}` in a JSON object"),
        }
    }
}

fn clip(s: &str) -> &str {
    let mut end = s.len().min(60);
    while !s.is_char_boundary(end) {
        end -= 1;
    }
    &s[..end]
}

impl<'a> Fields<'a> {
    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn iter(&self) -> impl Iterator<Item = (&'a str, &'a str)> + '_ {
        self.items[..self.len].iter().copied()
    }

    pub fn get(&self, key: &str) -> Option<&'a str> {
        self.iter().find(|(k, _)| *k == key).map(|(_, v)| v)
    }

    pub fn req(&self, key: &str) -> Result<&'a str> {
        match self.get(key) {
            Some(v) => Ok(v),
            None => err(format!("missing field `{key}`")),
        }
    }

    pub fn u64(&self, key: &str) -> Result<u64> {
        number(self.req(key)?)
    }

    pub fn u32(&self, key: &str) -> Result<u32> {
        let n = self.u64(key)?;
        u32::try_from(n).or_else(|_| err(format!("field `{key}` is out of range: {n}")))
    }

    pub fn bool(&self, key: &str) -> Result<bool> {
        boolean(self.req(key)?)
    }

    pub fn str(&self, key: &str) -> Result<Cow<'a, str>> {
        string(self.req(key)?)
    }
}

/// Parse a JSON unsigned integer.
pub fn number(raw: &str) -> Result<u64> {
    let bytes = raw.as_bytes();
    if bytes.is_empty() || bytes.len() > 20 {
        return err(format!("expected an unsigned integer, found `{}`", clip(raw)));
    }
    let mut n: u64 = 0;
    for &b in bytes {
        if !b.is_ascii_digit() {
            return err(format!("expected an unsigned integer, found `{}`", clip(raw)));
        }
        n = match n.checked_mul(10).and_then(|n| n.checked_add(u64::from(b - b'0'))) {
            Some(n) => n,
            None => return err(format!("integer out of range: `{raw}`")),
        };
    }
    Ok(n)
}

pub fn boolean(raw: &str) -> Result<bool> {
    match raw {
        "true" => Ok(true),
        "false" => Ok(false),
        _ => err(format!("expected a boolean, found `{}`", clip(raw))),
    }
}

/// Decode a JSON string literal (with its quotes).
pub fn string(raw: &str) -> Result<Cow<'_, str>> {
    let bytes = raw.as_bytes();
    if bytes.len() < 2 || bytes[0] != b'"' || bytes[bytes.len() - 1] != b'"' {
        return err(format!("expected a string, found `{}`", clip(raw)));
    }
    let inner = &raw[1..raw.len() - 1];
    if !inner.as_bytes().contains(&b'\\') {
        return Ok(Cow::Borrowed(inner));
    }
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match chars.next() {
            Some('"') => out.push('"'),
            Some('\\') => out.push('\\'),
            Some('/') => out.push('/'),
            Some('n') => out.push('\n'),
            Some('r') => out.push('\r'),
            Some('t') => out.push('\t'),
            Some('b') => out.push('\u{8}'),
            Some('f') => out.push('\u{c}'),
            Some('u') => {
                let unit = |chars: &mut std::str::Chars<'_>| -> Result<u32> {
                    let hex: String = chars.take(4).collect();
                    if hex.len() != 4 {
                        return err("truncated \\u escape");
                    }
                    u32::from_str_radix(&hex, 16).or_else(|_| err("invalid \\u escape"))
                };
                let hi = unit(&mut chars)?;
                let code = if (0xd800..0xdc00).contains(&hi) {
                    if chars.next() != Some('\\') || chars.next() != Some('u') {
                        return err("unpaired surrogate in a \\u escape");
                    }
                    let lo = unit(&mut chars)?;
                    if !(0xdc00..0xe000).contains(&lo) {
                        return err("unpaired surrogate in a \\u escape");
                    }
                    0x10000 + ((hi - 0xd800) << 10) + (lo - 0xdc00)
                } else {
                    hi
                };
                match char::from_u32(code) {
                    Some(c) => out.push(c),
                    None => return err("invalid code point in a \\u escape"),
                }
            }
            _ => return err("invalid escape in a string"),
        }
    }
    Ok(Cow::Owned(out))
}

/// The raw elements of a JSON array.
pub fn array(raw: &str) -> Result<ArrayIter<'_>> {
    let bytes = raw.as_bytes();
    if bytes.first() != Some(&b'[') || bytes.last() != Some(&b']') {
        return err(format!("expected an array, found `{}`", clip(raw)));
    }
    Ok(ArrayIter { raw, at: skip_ws(bytes, 1) })
}

pub struct ArrayIter<'a> {
    raw: &'a str,
    at: usize,
}

impl<'a> Iterator for ArrayIter<'a> {
    type Item = Result<&'a str>;

    fn next(&mut self) -> Option<Self::Item> {
        let bytes = self.raw.as_bytes();
        if self.at >= bytes.len() - 1 {
            return None;
        }
        let end = match value_end(bytes, self.at) {
            Ok(end) => end,
            Err(e) => {
                self.at = bytes.len();
                return Some(Err(e));
            }
        };
        let item = self.raw[self.at..end].trim_end();
        let mut next = skip_ws(bytes, end);
        if bytes.get(next) == Some(&b',') {
            next = skip_ws(bytes, next + 1);
        }
        self.at = next;
        Some(Ok(item))
    }
}

/// The numbers of a JSON array of unsigned integers.
pub fn numbers(raw: &str, out: &mut Vec<u64>) -> Result<()> {
    for item in array(raw)? {
        out.push(number(item?)?);
    }
    Ok(())
}

/// Append `s` as a JSON string literal, escaped the way Lean's `Json.compress`
/// escapes it: `"`, `\`, newline, carriage return, and `\u00XX` for the other
/// characters below U+0020.
pub fn write_string(s: &str, out: &mut Vec<u8>) {
    out.push(b'"');
    for &b in s.as_bytes() {
        match b {
            b'"' => out.extend_from_slice(b"\\\""),
            b'\\' => out.extend_from_slice(b"\\\\"),
            b'\n' => out.extend_from_slice(b"\\n"),
            b'\r' => out.extend_from_slice(b"\\r"),
            0..0x20 => {
                const HEX: &[u8; 16] = b"0123456789abcdef";
                out.extend_from_slice(b"\\u00");
                out.push(HEX[usize::from(b >> 4)]);
                out.push(HEX[usize::from(b & 15)]);
            }
            _ => out.push(b),
        }
    }
    out.push(b'"');
}

/// Append an unsigned integer in decimal.
pub fn write_number(mut n: u64, out: &mut Vec<u8>) {
    let mut buf = [0u8; 20];
    let mut at = buf.len();
    loop {
        at -= 1;
        buf[at] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    out.extend_from_slice(&buf[at..]);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn splits_lean4export_records() {
        let f = object(r#"{"forallE":{"binderInfo":"default","body":2,"name":7,"type":1},"ie":3}"#).unwrap();
        assert_eq!(f.len(), 2);
        assert_eq!(f.u64("ie").unwrap(), 3);
        let inner = object(f.req("forallE").unwrap()).unwrap();
        assert_eq!(inner.str("binderInfo").unwrap(), "default");
        assert_eq!(inner.u32("body").unwrap(), 2);
        assert!(inner.get("missing").is_none());

        let f = object(r#"{"const":{"name":10,"us":[2, 3]},"ie":22}"#).unwrap();
        let c = object(f.req("const").unwrap()).unwrap();
        let mut us = Vec::new();
        numbers(c.req("us").unwrap(), &mut us).unwrap();
        assert_eq!(us, [2, 3]);

        let f = object(r#"{"a":[{"x":"}]"},{"y":[1,[2]]}],"b":true}"#).unwrap();
        let items: Vec<_> = array(f.req("a").unwrap()).unwrap().map(|r| r.unwrap()).collect();
        assert_eq!(items, [r#"{"x":"}]"}"#, r#"{"y":[1,[2]]}"#]);
        assert!(f.bool("b").unwrap());
        assert_eq!(array("[]").unwrap().count(), 0);
        assert_eq!(object("{}").unwrap().len(), 0);
    }

    #[test]
    fn strings_round_trip_with_lean_escaping() {
        for s in ["", "plain", "α → β", "a\"b\\c", "line1\nline2\r", "\u{1}\t\u{1f}", "𝔸"] {
            let mut out = Vec::new();
            write_string(s, &mut out);
            let text = String::from_utf8(out).unwrap();
            assert_eq!(string(&text).unwrap(), s, "{text}");
        }
        let mut out = Vec::new();
        write_string("a\tb\n", &mut out);
        assert_eq!(out, br#""a\u0009b\n""#);
        assert_eq!(string(r#""𝔸é\/""#).unwrap(), "𝔸é/");
        assert!(string(r#""\ud835""#).is_err());
        assert!(number("12a").is_err());
        assert!(number("99999999999999999999").is_err());
        let mut n = Vec::new();
        write_number(18446744073709551615, &mut n);
        assert_eq!(n, b"18446744073709551615");
    }

    #[test]
    fn malformed_records_are_errors() {
        assert!(object("[1]").is_err());
        assert!(object(r#"{"a":1"#).is_err());
        assert!(object(r#"{"a" 1}"#).is_err());
        assert!(object(r#"{"a":"unterminated}"#).is_err());
    }
}
