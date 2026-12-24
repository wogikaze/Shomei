//! The entries of `grind`'s attributes, as the elaborator reads them: what a module added, in load order, with the
//! patterns of the E-matching theorems in one byte string, read when a theorem is first wanted.
#![forbid(unsafe_code)]

use crate::name::{Name, Names};
use crate::record::Record;
use serde_json::Value;

/// One entry of an attribute (`Lean.Meta.Grind.Entry`), or of `symbolPrioExt`.
#[derive(Clone, Copy, serde::Serialize, serde::Deserialize)]
pub struct GrindEntry {
    /// The attribute (`grind`, `lia`, …).
    pub set: Name,
    pub scope: Option<Name>,
    pub module: u32,
    pub what: GrindWhat,
}

#[derive(Clone, Copy, serde::Serialize, serde::Deserialize)]
pub enum GrindWhat {
    Prio(Name, u32),
    Cases(Name, bool),
    Ext(Name),
    FunCC(Name),
    /// A theorem on an injective function: its name, its first symbol and where [`GrindLog::reader`] finds the rest.
    Inj(Name, Name, u32),
    Ematch(Name, Name, u32),
}

#[derive(Clone, Default, serde::Serialize, serde::Deserialize)]
pub struct GrindLog {
    pub entries: Vec<GrindEntry>,
    blob: Blob,
}

/// Bytes that are written and read as one piece.
#[derive(Clone, Default)]
struct Blob(Vec<u8>);

impl serde::Serialize for Blob {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_bytes(&self.0)
    }
}

impl<'de> serde::Deserialize<'de> for Blob {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct V;
        impl serde::de::Visitor<'_> for V {
            type Value = Blob;
            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("bytes")
            }
            fn visit_bytes<E>(self, v: &[u8]) -> Result<Blob, E> {
                Ok(Blob(v.to_vec()))
            }
            fn visit_byte_buf<E>(self, v: Vec<u8>) -> Result<Blob, E> {
                Ok(Blob(v))
            }
        }
        d.deserialize_byte_buf(V)
    }
}

/// The first number of a term in the byte string.
pub mod tag {
    pub const BVAR: u32 = 0;
    pub const SORT: u32 = 1;
    pub const CONST: u32 = 2;
    pub const APP: u32 = 3;
    pub const LAM: u32 = 4;
    pub const PI: u32 = 5;
    pub const LET: u32 = 6;
    pub const NAT: u32 = 7;
    pub const STR: u32 = 8;
    pub const PROJ: u32 = 9;
    /// A ground pattern (`mkGroundPattern`).
    pub const GROUND: u32 = 10;
    /// A term the record does not describe.
    pub const UNKNOWN: u32 = 11;

    pub const L_ZERO: u32 = 0;
    pub const L_SUCC: u32 = 1;
    pub const L_MAX: u32 = 2;
    pub const L_IMAX: u32 = 3;
    pub const L_PARAM: u32 = 4;
    pub const L_UNKNOWN: u32 = 5;

    pub const H_CONST: u32 = 0;
    pub const H_PROJ: u32 = 1;
    pub const H_LIT: u32 = 2;
    pub const H_SORT: u32 = 3;
    pub const H_LAM: u32 = 4;
    pub const H_PI: u32 = 5;
    pub const H_UNKNOWN: u32 = 6;

    pub const C_NOT_DEF_EQ: u32 = 0;
    pub const C_DEF_EQ: u32 = 1;
    pub const C_SIZE_LT: u32 = 2;
    pub const C_DEPTH_LT: u32 = 3;
    pub const C_GEN_LT: u32 = 4;
    pub const C_IS_GROUND: u32 = 5;
    pub const C_IS_VALUE: u32 = 6;
    pub const C_NOT_VALUE: u32 = 7;
    pub const C_MAX_INSTS: u32 = 8;
    pub const C_GUARD: u32 = 9;
    pub const C_CHECK: u32 = 10;
    pub const C_UNKNOWN: u32 = 11;
}

/// Reads the numbers and strings of an entry.
pub struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Reader<'_> {
    pub fn num(&mut self) -> u32 {
        let mut n = 0;
        let mut shift = 0;
        loop {
            let b = self.bytes.get(self.at).copied().unwrap_or(0);
            self.at += 1;
            n |= u32::from(b & 0x7f) << shift;
            if b < 0x80 || shift >= 28 {
                return n;
            }
            shift += 7;
        }
    }
    pub fn name(&mut self) -> Name {
        Name(self.num())
    }
    pub fn text(&mut self) -> String {
        let n = self.num() as usize;
        let s = self.bytes.get(self.at..self.at + n).unwrap_or_default();
        self.at += n;
        String::from_utf8_lossy(s).into_owned()
    }
}

struct Writer<'a> {
    names: &'a mut Names,
    out: &'a mut Vec<u8>,
}

impl Writer<'_> {
    fn num(&mut self, mut n: u32) {
        while n >= 0x80 {
            self.out.push(n as u8 & 0x7f | 0x80);
            n >>= 7;
        }
        self.out.push(n as u8);
    }
    fn name(&mut self, v: &Value) -> Name {
        crate::syntax::name_of_json(self.names, v)
    }
    fn put_name(&mut self, v: &Value) {
        let n = self.name(v);
        self.num(n.0);
    }
    fn text(&mut self, s: &str) {
        self.num(s.len() as u32);
        self.out.extend_from_slice(s.as_bytes());
    }
    fn index(&mut self, v: &Value) {
        self.num(v.as_u64().and_then(|n| u32::try_from(n).ok()).unwrap_or(u32::MAX));
    }
    fn list(&mut self, v: &Value, mut f: impl FnMut(&mut Self, &Value)) {
        let vs = v.as_array().map_or(&[][..], |v| v);
        self.num(vs.len() as u32);
        for v in vs {
            f(self, v);
        }
    }

    fn level(&mut self, v: &Value) {
        if v.as_str() == Some("zero") {
            return self.num(tag::L_ZERO);
        }
        let Some((k, b)) = v.as_object().and_then(|o| o.iter().next()) else { return self.num(tag::L_UNKNOWN) };
        match k.as_str() {
            "succ" => {
                self.num(tag::L_SUCC);
                self.level(b);
            }
            "max" | "imax" => {
                self.num(if k == "max" { tag::L_MAX } else { tag::L_IMAX });
                self.level(&b[0]);
                self.level(&b[1]);
            }
            "param" => {
                self.num(tag::L_PARAM);
                self.put_name(b);
            }
            _ => self.num(tag::L_UNKNOWN),
        }
    }

    fn term(&mut self, v: &Value) {
        if let Some(c) = v.get("const") {
            self.num(tag::CONST);
            self.put_name(c);
            self.list(&v["us"], Self::level);
        } else if let Some(b) = v.get("mdata") {
            let ground = v["data"].as_array().is_some_and(|d| d.len() == 1 && d[0][0].as_array().is_some_and(|n| n.len() == 2 && n[0] == "grind" && n[1] == "ground_pat"));
            self.num(if ground { tag::GROUND } else { tag::UNKNOWN });
            if ground {
                self.term(b);
            }
        } else if let Some((k, b)) = v.as_object().and_then(|o| o.iter().next()) {
            match k.as_str() {
                "bvar" => {
                    self.num(tag::BVAR);
                    self.index(b);
                }
                "sort" => {
                    self.num(tag::SORT);
                    self.level(b);
                }
                "app" => {
                    self.num(tag::APP);
                    self.term(&b[0]);
                    self.term(&b[1]);
                }
                "lam" | "forallE" => {
                    self.num(if k == "lam" { tag::LAM } else { tag::PI });
                    self.text(b[2].as_str().unwrap_or(""));
                    self.term(&b[0]);
                    self.term(&b[1]);
                }
                "letE" => {
                    self.num(tag::LET);
                    self.term(&b[0]);
                    self.term(&b[1]);
                    self.term(&b[2]);
                }
                "natVal" | "strVal" => {
                    self.num(if k == "natVal" { tag::NAT } else { tag::STR });
                    self.text(b.as_str().unwrap_or(""));
                }
                "proj" => {
                    self.num(tag::PROJ);
                    self.put_name(&b[0]);
                    self.index(&b[1]);
                    self.term(&b[2]);
                }
                _ => self.num(tag::UNKNOWN),
            }
        } else {
            self.num(tag::UNKNOWN);
        }
    }

    fn head(&mut self, v: &Value) {
        if let Some(c) = v.get("const") {
            self.num(tag::H_CONST);
            self.put_name(c);
        } else if let Some(p) = v.get("proj") {
            self.num(tag::H_PROJ);
            self.put_name(&p[0]);
            self.index(&p[1]);
        } else if v.get("lit").is_some() {
            self.num(tag::H_LIT);
        } else {
            self.num(match v.as_str() {
                Some("sort") => tag::H_SORT,
                Some("lam") => tag::H_LAM,
                Some("forallE") => tag::H_PI,
                _ => tag::H_UNKNOWN,
            });
        }
    }

    fn cnstr(&mut self, v: &Value) {
        let Some((k, b)) = v.as_object().and_then(|o| o.iter().next()) else { return self.num(tag::C_UNKNOWN) };
        match k.as_str() {
            "notDefEq" | "defEq" => {
                self.num(if k == "defEq" { tag::C_DEF_EQ } else { tag::C_NOT_DEF_EQ });
                self.index(&b[0]);
                self.list(&b[1]["levelNames"], Self::put_name);
                self.index(&b[1]["numMVars"]);
                self.term(&b[1]["expr"]);
            }
            "sizeLt" | "depthLt" => {
                self.num(if k == "sizeLt" { tag::C_SIZE_LT } else { tag::C_DEPTH_LT });
                self.index(&b[0]);
                self.index(&b[1]);
            }
            "genLt" | "isGround" | "maxInsts" => {
                self.num(match k.as_str() {
                    "genLt" => tag::C_GEN_LT,
                    "isGround" => tag::C_IS_GROUND,
                    _ => tag::C_MAX_INSTS,
                });
                self.index(b);
            }
            "isValue" | "notValue" => {
                self.num(if k == "isValue" { tag::C_IS_VALUE } else { tag::C_NOT_VALUE });
                self.index(&b[0]);
                self.num(u32::from(b[1].as_bool().unwrap_or(false)));
            }
            "guard" | "check" => {
                self.num(if k == "guard" { tag::C_GUARD } else { tag::C_CHECK });
                self.term(b);
            }
            _ => self.num(tag::C_UNKNOWN),
        }
    }
}

impl GrindLog {
    /// The entry of `r`, when it is one of `grind`'s.
    ///
    /// An E-matching theorem is written as: its proof, its kind, whether it is minimal, its number of parameters, then
    /// the lists of its patterns, symbols, universe parameters and constraints. One on an injective function is its proof
    /// and the lists of its symbols and universe parameters.
    pub(super) fn push(&mut self, names: &mut Names, r: &Record, module: u32) {
        let at = self.blob.0.len() as u32;
        let mut w = Writer { names, out: &mut self.blob.0 };
        let first = |w: &mut Writer, symbols: &[Value]| symbols.first().and_then(|s| s.get("const")).map_or(Name::ANON, |n| w.name(n));
        let (set, scope, what) = match r {
            Record::GrindSymbolPrio { name, prio, scope } => (Name::ANON, *scope, GrindWhat::Prio(*name, *prio)),
            Record::GrindCases { set, cases, eager, scope } => (*set, *scope, GrindWhat::Cases(*cases, *eager)),
            Record::GrindExt { set, ext, scope } => (*set, *scope, GrindWhat::Ext(*ext)),
            Record::GrindFunCC { set, fun_cc, scope } => (*set, *scope, GrindWhat::FunCC(*fun_cc)),
            Record::GrindInj { set, inj, proof, symbols, level_params, scope } => {
                w.num(proof.0);
                w.num(symbols.len() as u32);
                symbols.iter().for_each(|s| w.head(s));
                w.num(level_params.len() as u32);
                level_params.iter().for_each(|n| w.num(n.0));
                (*set, *scope, GrindWhat::Inj(*inj, first(&mut w, symbols), at))
            }
            Record::GrindEmatch { set, thm, proof, kind, min_indexable, num_params, patterns, symbols, level_params, cnstrs, scope } => {
                w.num(proof.0);
                w.text(kind);
                w.num(u32::from(*min_indexable));
                w.num(*num_params);
                w.num(patterns.len() as u32);
                patterns.iter().for_each(|p| w.term(p));
                w.num(symbols.len() as u32);
                symbols.iter().for_each(|s| w.head(s));
                w.num(level_params.len() as u32);
                level_params.iter().for_each(|n| w.num(n.0));
                w.num(cnstrs.len() as u32);
                cnstrs.iter().for_each(|c| w.cnstr(c));
                (*set, *scope, GrindWhat::Ematch(*thm, first(&mut w, symbols), at))
            }
            _ => return,
        };
        self.entries.push(GrindEntry { set, scope, module, what });
    }

    /// Reads the entry written at `at`.
    pub fn reader(&self, at: u32) -> Reader<'_> {
        Reader { bytes: &self.blob.0, at: at as usize }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numbers_and_strings_are_read_as_they_were_written() {
        let mut names = Names::fresh();
        let mut out = Vec::new();
        let mut w = Writer { names: &mut names, out: &mut out };
        let ns = [0, 1, 127, 128, 300, 1 << 20, u32::MAX];
        ns.iter().for_each(|&n| w.num(n));
        w.text("a ∧ b");
        w.num(7);
        let mut r = Reader { bytes: &out, at: 0 };
        for n in ns {
            assert_eq!(r.num(), n);
        }
        assert_eq!(r.text(), "a ∧ b");
        assert_eq!(r.num(), 7);
    }
}
