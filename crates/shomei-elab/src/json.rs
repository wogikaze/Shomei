//! A reader for the JSON lines of the elaboration data: values borrow the line's text, so that reading a line
//! allocates only its arrays and objects.
use std::borrow::Cow;

/// A JSON value.
#[derive(Debug)]
pub enum J<'a> {
    Null,
    Bool(bool),
    Nat(u64),
    /// A number with a sign, fraction or exponent, or beyond `u64`: its text.
    Num(&'a str),
    Str(Cow<'a, str>),
    Arr(Vec<J<'a>>),
    /// Keys in their order (keys with escapes are not read).
    Obj(Vec<(&'a str, J<'a>)>),
}

static NULL: J<'static> = J::Null;

/// The value's JSON text.
impl std::fmt::Display for J<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let string = |f: &mut std::fmt::Formatter<'_>, s: &str| write!(f, "{}", serde_json::Value::String(s.to_string()));
        match self {
            J::Null => write!(f, "null"),
            J::Bool(b) => write!(f, "{b}"),
            J::Nat(k) => write!(f, "{k}"),
            J::Num(t) => write!(f, "{t}"),
            J::Str(s) => string(f, s),
            J::Arr(xs) => {
                write!(f, "[")?;
                for (i, x) in xs.iter().enumerate() {
                    if i > 0 { write!(f, ",")?; }
                    write!(f, "{x}")?;
                }
                write!(f, "]")
            }
            J::Obj(kvs) => {
                write!(f, "{{")?;
                for (i, (k, v)) in kvs.iter().enumerate() {
                    if i > 0 { write!(f, ",")?; }
                    string(f, k)?;
                    write!(f, ":{v}")?;
                }
                write!(f, "}}")
            }
        }
    }
}

impl<'a> J<'a> {
    /// The value of the JSON text `s`.
    pub fn parse(s: &'a str) -> J<'a> {
        let mut p = P { s: s.as_bytes(), src: s, at: 0 };
        let v = p.value();
        p.ws();
        assert!(p.at == p.s.len(), "JSON: trailing text at byte {}", p.at);
        v
    }
    pub fn as_object(&self) -> Option<&[(&'a str, J<'a>)]> {
        if let J::Obj(o) = self { Some(o) } else { None }
    }
    pub fn as_array(&self) -> Option<&Vec<J<'a>>> {
        if let J::Arr(a) = self { Some(a) } else { None }
    }
    pub fn as_str(&self) -> Option<&str> {
        if let J::Str(s) = self { Some(s) } else { None }
    }
    pub fn as_u64(&self) -> Option<u64> {
        if let J::Nat(k) = self { Some(*k) } else { None }
    }
    pub fn as_bool(&self) -> Option<bool> {
        if let J::Bool(b) = self { Some(*b) } else { None }
    }
    pub fn is_null(&self) -> bool {
        matches!(self, J::Null)
    }
    /// The value of the first entry with key `k`, if this is an object with one.
    pub fn get(&self, k: &str) -> Option<&J<'a>> {
        self.as_object()?.iter().find(|(x, _)| *x == k).map(|(_, v)| v)
    }
    /// The value as `serde_json` reads its text, at any depth.
    pub fn to_value(&self) -> serde_json::Value {
        use serde_json::Value;
        match self {
            J::Null => Value::Null,
            J::Bool(b) => Value::Bool(*b),
            J::Nat(k) => Value::from(*k),
            J::Num(t) => Value::Number(t.parse().unwrap_or_else(|e| panic!("JSON: the number {t}: {e}"))),
            J::Str(s) => Value::String(s.to_string()),
            J::Arr(xs) => Value::Array(xs.iter().map(J::to_value).collect()),
            J::Obj(kvs) => Value::Object(kvs.iter().map(|(k, v)| (k.to_string(), v.to_value())).collect()),
        }
    }
}

impl<'a> std::ops::Index<&str> for J<'a> {
    type Output = J<'a>;
    /// As `get`, null when missing (as `serde_json::Value`'s indexing).
    fn index(&self, k: &str) -> &J<'a> {
        self.get(k).unwrap_or(&NULL)
    }
}

impl<'a> std::ops::Index<usize> for J<'a> {
    type Output = J<'a>;
    fn index(&self, i: usize) -> &J<'a> {
        self.as_array().and_then(|a| a.get(i)).unwrap_or(&NULL)
    }
}

struct P<'a> {
    s: &'a [u8],
    src: &'a str,
    at: usize,
}

impl<'a> P<'a> {
    fn ws(&mut self) {
        while self.at < self.s.len() && matches!(self.s[self.at], b' ' | b'\t' | b'\n' | b'\r') {
            self.at += 1;
        }
    }
    fn eat(&mut self, c: u8) {
        self.ws();
        assert!(self.s.get(self.at) == Some(&c), "JSON: expected {:?} at byte {}", c as char, self.at);
        self.at += 1;
    }
    fn lit(&mut self, w: &str, v: J<'a>) -> J<'a> {
        assert!(self.s[self.at..].starts_with(w.as_bytes()), "JSON: bad literal at byte {}", self.at);
        self.at += w.len();
        v
    }
    fn value(&mut self) -> J<'a> {
        self.ws();
        match self.s.get(self.at) {
            Some(b'{') => {
                self.at += 1;
                let mut o = Vec::new();
                self.ws();
                if self.s.get(self.at) == Some(&b'}') {
                    self.at += 1;
                    return J::Obj(o);
                }
                loop {
                    self.ws();
                    let k = match self.string() {
                        Cow::Borrowed(k) => k,
                        Cow::Owned(_) => panic!("JSON: a key with escapes at byte {}", self.at),
                    };
                    self.eat(b':');
                    o.push((k, self.value()));
                    self.ws();
                    match self.s.get(self.at) {
                        Some(b',') => self.at += 1,
                        Some(b'}') => {
                            self.at += 1;
                            return J::Obj(o);
                        }
                        _ => panic!("JSON: expected , or }} at byte {}", self.at),
                    }
                }
            }
            Some(b'[') => {
                self.at += 1;
                let mut a = Vec::new();
                self.ws();
                if self.s.get(self.at) == Some(&b']') {
                    self.at += 1;
                    return J::Arr(a);
                }
                loop {
                    a.push(self.value());
                    self.ws();
                    match self.s.get(self.at) {
                        Some(b',') => self.at += 1,
                        Some(b']') => {
                            self.at += 1;
                            return J::Arr(a);
                        }
                        _ => panic!("JSON: expected , or ] at byte {}", self.at),
                    }
                }
            }
            Some(b'"') => J::Str(self.string()),
            Some(b't') => self.lit("true", J::Bool(true)),
            Some(b'f') => self.lit("false", J::Bool(false)),
            Some(b'n') => self.lit("null", J::Null),
            Some(b'-' | b'0'..=b'9') => self.number(),
            _ => panic!("JSON: unexpected text at byte {}", self.at),
        }
    }
    fn number(&mut self) -> J<'a> {
        let start = self.at;
        while self.at < self.s.len() && matches!(self.s[self.at], b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9') {
            self.at += 1;
        }
        let text = &self.src[start..self.at];
        match text.parse::<u64>() {
            Ok(k) => J::Nat(k),
            Err(_) => J::Num(text),
        }
    }
    /// A string at `at` (its opening quote), borrowed unless it has escapes.
    fn string(&mut self) -> Cow<'a, str> {
        assert!(self.s.get(self.at) == Some(&b'"'), "JSON: expected a string at byte {}", self.at);
        self.at += 1;
        let start = self.at;
        while self.s[self.at] != b'"' {
            if self.s[self.at] == b'\\' {
                return Cow::Owned(self.escaped(start));
            }
            self.at += 1;
        }
        self.at += 1;
        Cow::Borrowed(&self.src[start..self.at - 1])
    }
    fn escaped(&mut self, start: usize) -> String {
        let mut out = String::from(&self.src[start..self.at]);
        loop {
            match self.s[self.at] {
                b'"' => {
                    self.at += 1;
                    return out;
                }
                b'\\' => {
                    let c = self.s[self.at + 1];
                    self.at += 2;
                    match c {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{8}'),
                        b'f' => out.push('\u{c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let mut c = self.hex4();
                            if (0xD800..0xDC00).contains(&c) {
                                assert!(self.s[self.at..].starts_with(b"\\u"), "JSON: a lone surrogate at byte {}", self.at);
                                self.at += 2;
                                c = 0x10000 + ((c - 0xD800) << 10) + (self.hex4() - 0xDC00);
                            }
                            out.push(char::from_u32(c).expect("JSON: a bad \\u escape"));
                        }
                        _ => panic!("JSON: a bad escape at byte {}", self.at),
                    }
                }
                _ => {
                    let rest = &self.src[self.at..];
                    let ch = rest.chars().next().unwrap();
                    out.push(ch);
                    self.at += ch.len_utf8();
                }
            }
        }
    }
    fn hex4(&mut self) -> u32 {
        let h = u32::from_str_radix(&self.src[self.at..self.at + 4], 16).expect("JSON: a bad \\u escape");
        self.at += 4;
        h
    }
}

/// Deserialize JSON text without `serde_json`'s default 128-level recursion limit:
/// Lean syntax trees, grind patterns, and record values nest deeper than 128 levels.
pub fn from_str_deep<'a, T: serde::Deserialize<'a>>(s: &'a str) -> serde_json::Result<T> {
    let mut de = serde_json::Deserializer::from_str(s);
    de.disable_recursion_limit();
    let v = T::deserialize(&mut de)?;
    de.end()?;
    Ok(v)
}

/// Deserialize JSON bytes without `serde_json`'s default 128-level recursion limit.
pub fn from_slice_deep<'a, T: serde::Deserialize<'a>>(bytes: &'a [u8]) -> serde_json::Result<T> {
    let mut de = serde_json::Deserializer::from_slice(bytes);
    de.disable_recursion_limit();
    let v = T::deserialize(&mut de)?;
    de.end()?;
    Ok(v)
}

#[cfg(test)]
mod tests {
    use super::J;

    /// Every line of the elaboration data reads as `serde_json` reads it.
    #[test]
    fn reads_as_serde_json() {
        fn same(a: &J, b: &serde_json::Value) -> bool {
            match (a, b) {
                (J::Null, serde_json::Value::Null) => true,
                (J::Bool(x), serde_json::Value::Bool(y)) => x == y,
                (J::Nat(x), serde_json::Value::Number(y)) => y.as_u64() == Some(*x),
                (J::Num(t), serde_json::Value::Number(y)) => y.as_u64().is_none() && t.parse::<serde_json::Number>().ok().as_ref() == Some(y),
                (J::Str(x), serde_json::Value::String(y)) => x == y,
                (J::Arr(x), serde_json::Value::Array(y)) => x.len() == y.len() && x.iter().zip(y).all(|(a, b)| same(a, b)),
                (J::Obj(x), serde_json::Value::Object(y)) => {
                    x.len() == y.len() && x.iter().zip(y).all(|((k, a), (l, b))| k == l && same(a, b))
                }
                _ => false,
            }
        }
        for line in [
            r#"{"a":[1,2.5,-3,1e3,18446744073709551616],"b":"x\"y\\zé😀/","c":{},"d":[],"e":null,"f":true,"g":false}"#,
            r#" { "k" : [ { "x" : "«a.b»" } ] } "#,
        ] {
            assert!(same(&J::parse(line), &serde_json::from_str(line).unwrap()), "{line}");
            assert_eq!(J::parse(line).to_value(), serde_json::from_str::<serde_json::Value>(line).unwrap(), "{line}");
        }
        // Deeper than `serde_json`'s default limit, as a grind pattern of a constructor with many fields.
        let deep = format!("{}0{}", "[".repeat(1000), "]".repeat(1000));
        let mut v = &J::parse(&deep).to_value();
        for _ in 0..1000 {
            v = &v[0];
        }
        assert_eq!(v, &serde_json::Value::from(0u64));
    }
}
