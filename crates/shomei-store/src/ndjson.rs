//! Reading and writing lean4export NDJSON (format 3.1).
//!
//! [`Reader`] turns the records of an export into persistent terms and
//! [`Decl`]s.
//! It is strict: a record with a missing, extra or ill-typed field is an
//! error, so that nothing an independent checker would see is dropped on the
//! way through the store.
//! [`Writer`] writes declarations back in the layout lean4export uses, with
//! every name, level and term record a declaration needs before it.

use crate::{
    decl::{ConstVal, Constructor, Decl, Hints, InductiveType, QuotKind, RecRule, Recursor, Safety},
    expr::{BinderInfo, E, ExprId, NatLit},
    json::{self, Fields, JsonError},
    level::{L, LevelId},
    name::{NameId, Part},
    store::Store,
};
use num_bigint::BigUint;
use rustc_hash::FxHashMap;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NdjsonError {
    /// 1-based line number, or 0 when unknown.
    pub line: usize,
    pub message: String,
}

impl std::fmt::Display for NdjsonError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.line == 0 {
            f.write_str(&self.message)
        } else {
            write!(f, "line {}: {}", self.line, self.message)
        }
    }
}

impl std::error::Error for NdjsonError {}

impl From<JsonError> for NdjsonError {
    fn from(e: JsonError) -> Self {
        NdjsonError { line: 0, message: e.0 }
    }
}

type Result<T> = std::result::Result<T, NdjsonError>;

fn bad<T>(message: impl Into<String>) -> Result<T> {
    Err(NdjsonError { line: 0, message: message.into() })
}

const UNSET: u32 = u32::MAX;

/// What a record of an export was.
#[derive(Debug, PartialEq, Eq)]
pub enum Record {
    /// The header, or a name, level or term definition.
    Table,
    Decl(Decl),
}

/// A reader of one lean4export stream.
pub struct Reader<'s> {
    store: &'s Store,
    names: Vec<u32>,
    levels: Vec<u32>,
    exprs: Vec<u32>,
    seen_header: bool,
    numbers: Vec<u64>,
}

fn only<'a>(f: &Fields<'a>, keys: &[&str], what: &str) -> Result<()> {
    if f.len() != keys.len() || !keys.iter().all(|k| f.get(k).is_some()) {
        let found: Vec<&str> = f.iter().map(|(k, _)| k).collect();
        return bad(format!("{what}: expected the fields {keys:?}, found {found:?}"));
    }
    Ok(())
}

impl<'s> Reader<'s> {
    pub fn new(store: &'s Store) -> Self {
        Self {
            store,
            names: vec![NameId::ANON.0],
            levels: vec![LevelId::ZERO.0],
            exprs: Vec::new(),
            seen_header: false,
            numbers: Vec::new(),
        }
    }

    /// A reader for records that follow a header read elsewhere.
    pub fn without_header(store: &'s Store) -> Self {
        Self { seen_header: true, ..Self::new(store) }
    }

    /// The name a record of the stream refers to by `index`, when the
    /// stream has defined it.
    pub fn name(&self, index: u64) -> Option<NameId> {
        self.name_at(index).ok()
    }

    /// The term a record of the stream refers to by `index`, when the
    /// stream has defined it.
    pub fn expr(&self, index: u64) -> Option<ExprId> {
        match self.exprs.get(index as usize) {
            Some(&e) if e != UNSET => Some(ExprId(e)),
            _ => None,
        }
    }

    fn name_at(&self, index: u64) -> Result<NameId> {
        match self.names.get(index as usize) {
            Some(&n) if n != UNSET => Ok(NameId(n)),
            _ => bad(format!("unknown name index {index}")),
        }
    }

    fn level_at(&self, index: u64) -> Result<LevelId> {
        match self.levels.get(index as usize) {
            Some(&u) if u != UNSET => Ok(LevelId(u)),
            _ => bad(format!("unknown level index {index}")),
        }
    }

    fn expr_at(&self, index: u64) -> Result<ExprId> {
        match self.exprs.get(index as usize) {
            Some(&e) if e != UNSET => Ok(ExprId(e)),
            _ => bad(format!("unknown expression index {index}")),
        }
    }

    fn define(table: &mut Vec<u32>, index: u64, value: u32, what: &str) -> Result<()> {
        let index = usize::try_from(index).ok().filter(|&i| i < u32::MAX as usize);
        let Some(index) = index else {
            return bad(format!("{what} index out of range"));
        };
        if index >= table.len() {
            table.resize(index + 1, UNSET);
        }
        if table[index] != UNSET {
            return bad(format!("{what} index {index} is defined twice"));
        }
        table[index] = value;
        Ok(())
    }

    fn name_field(&self, f: &Fields<'_>, key: &str) -> Result<NameId> {
        self.name_at(f.u64(key)?)
    }

    fn expr_field(&self, f: &Fields<'_>, key: &str) -> Result<ExprId> {
        self.expr_at(f.u64(key)?)
    }

    fn name_list(&mut self, raw: &str) -> Result<Vec<NameId>> {
        self.numbers.clear();
        json::numbers(raw, &mut self.numbers)?;
        self.numbers.iter().map(|&i| self.name_at(i)).collect()
    }

    fn const_val(&mut self, f: &Fields<'_>) -> Result<ConstVal> {
        Ok(ConstVal {
            name: self.name_field(f, "name")?,
            lparams: self.name_list(f.req("levelParams")?)?,
            ty: self.expr_field(f, "type")?,
        })
    }

    /// Read one line of the export.
    pub fn line(&mut self, line: &str) -> Result<Record> {
        let f = json::object(line)?;
        if let Some(index) = f.get("ie") {
            if !self.seen_header {
                return bad("the export does not start with a header");
            }
            let index = json::number(index)?;
            let e = self.expr_record(&f)?;
            Self::define(&mut self.exprs, index, e.0, "expression")?;
            return Ok(Record::Table);
        }
        if let Some(index) = f.get("in") {
            if !self.seen_header {
                return bad("the export does not start with a header");
            }
            let index = json::number(index)?;
            let n = self.name_record(&f)?;
            Self::define(&mut self.names, index, n.0, "name")?;
            return Ok(Record::Table);
        }
        if let Some(index) = f.get("il") {
            if !self.seen_header {
                return bad("the export does not start with a header");
            }
            let index = json::number(index)?;
            let u = self.level_record(&f)?;
            Self::define(&mut self.levels, index, u.0, "level")?;
            return Ok(Record::Table);
        }
        if let Some(meta) = f.get("meta") {
            only(&f, &["meta"], "header")?;
            if self.seen_header {
                return bad("the export has two headers");
            }
            let version = json::object(json::object(meta)?.req("format")?)?.str("version")?;
            if version != "3.1.0" {
                return bad(format!("unsupported lean4export format version {version}"));
            }
            self.seen_header = true;
            return Ok(Record::Table);
        }
        if !self.seen_header {
            return bad("the export does not start with a header");
        }
        if f.len() != 1 {
            return bad("a declaration record has exactly one field");
        }
        let (kind, raw) = f.iter().next().unwrap();
        Ok(Record::Decl(self.decl_record(kind, raw)?))
    }

    fn name_record(&mut self, f: &Fields<'_>) -> Result<NameId> {
        if let Some(raw) = f.get("str") {
            only(f, &["in", "str"], "name record")?;
            let d = json::object(raw)?;
            only(&d, &["pre", "str"], "name record")?;
            let prefix = self.name_at(d.u64("pre")?)?;
            Ok(self.store.names.str(prefix, &d.str("str")?))
        } else if let Some(raw) = f.get("num") {
            only(f, &["in", "num"], "name record")?;
            let d = json::object(raw)?;
            only(&d, &["i", "pre"], "name record")?;
            let prefix = self.name_at(d.u64("pre")?)?;
            Ok(self.store.names.num(prefix, d.u64("i")?))
        } else {
            bad("unsupported name record")
        }
    }

    fn level_record(&mut self, f: &Fields<'_>) -> Result<LevelId> {
        if f.len() != 2 {
            return bad("a level record has two fields");
        }
        let levels = &self.store.levels;
        if let Some(raw) = f.get("succ") {
            Ok(levels.succ(self.level_at(json::number(raw)?)?))
        } else if let Some(raw) = f.get("param") {
            Ok(levels.param(&self.store.names, self.name_at(json::number(raw)?)?))
        } else if let Some(raw) = f.get("max").or_else(|| f.get("imax")) {
            self.numbers.clear();
            json::numbers(raw, &mut self.numbers)?;
            let [a, b] = self.numbers[..] else {
                return bad("a max or imax level record has two arguments");
            };
            let (a, b) = (self.level_at(a)?, self.level_at(b)?);
            Ok(if f.get("max").is_some() { levels.max(a, b) } else { levels.imax(a, b) })
        } else {
            bad("unsupported level record")
        }
    }

    fn binder_info(raw: &str) -> Result<BinderInfo> {
        match raw {
            "\"default\"" => Ok(BinderInfo::Default),
            "\"implicit\"" => Ok(BinderInfo::Implicit),
            "\"strictImplicit\"" => Ok(BinderInfo::StrictImplicit),
            "\"instImplicit\"" => Ok(BinderInfo::InstImplicit),
            _ => bad(format!("unknown binder info {raw}")),
        }
    }

    fn expr_record(&mut self, f: &Fields<'_>) -> Result<ExprId> {
        if f.len() != 2 {
            return bad("an expression record has two fields");
        }
        let store = self.store;
        let (kind, raw) = f.iter().find(|(k, _)| *k != "ie").unwrap();
        let view = match kind {
            "app" => {
                let d = json::object(raw)?;
                only(&d, &["arg", "fn"], "app")?;
                E::App(self.expr_field(&d, "fn")?, self.expr_field(&d, "arg")?)
            }
            "bvar" => {
                let i = json::number(raw)?;
                match u32::try_from(i) {
                    Ok(i) if i < (1 << 20) - 1 => E::BVar(i),
                    _ => return bad("bound variable index is too big"),
                }
            }
            "sort" => E::Sort(self.level_at(json::number(raw)?)?),
            "const" => {
                let d = json::object(raw)?;
                only(&d, &["name", "us"], "const")?;
                let name = self.name_field(&d, "name")?;
                self.numbers.clear();
                json::numbers(d.req("us")?, &mut self.numbers)?;
                let us: Vec<LevelId> =
                    self.numbers.iter().map(|&i| self.level_at(i)).collect::<Result<_>>()?;
                E::Const(name, store.levels.list(&us))
            }
            "lam" | "forallE" => {
                let d = json::object(raw)?;
                only(&d, &["binderInfo", "body", "name", "type"], kind)?;
                let (name, bi) = (self.name_field(&d, "name")?, Self::binder_info(d.req("binderInfo")?)?);
                let (ty, body) = (self.expr_field(&d, "type")?, self.expr_field(&d, "body")?);
                if kind == "lam" { E::Lam(name, bi, ty, body) } else { E::Pi(name, bi, ty, body) }
            }
            "letE" => {
                let d = json::object(raw)?;
                only(&d, &["body", "name", "nondep", "type", "value"], "letE")?;
                E::Let(
                    self.name_field(&d, "name")?,
                    self.expr_field(&d, "type")?,
                    self.expr_field(&d, "value")?,
                    self.expr_field(&d, "body")?,
                    d.bool("nondep")?,
                )
            }
            "natVal" => {
                let digits = json::string(raw)?;
                if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
                    return bad("a natural number literal is a string of decimal digits");
                }
                match digits.parse::<u64>() {
                    Ok(small) => E::Nat(NatLit::Small(small)),
                    Err(_) => E::Nat(store.nat_lit(&BigUint::parse_bytes(digits.as_bytes(), 10).unwrap())),
                }
            }
            "strVal" => E::Str(store.names.intern_str(&json::string(raw)?)),
            "proj" => {
                let d = json::object(raw)?;
                only(&d, &["idx", "struct", "typeName"], "proj")?;
                E::Proj(self.name_field(&d, "typeName")?, d.u32("idx")?, self.expr_field(&d, "struct")?)
            }
            "mdata" => {
                // Metadata does not take part in checking: keep the term.
                let d = json::object(raw)?;
                return self.expr_field(&d, "expr");
            }
            _ => return bad(format!("unsupported expression record {kind}")),
        };
        Ok(store.mk_persistent(view))
    }

    fn decl_record(&mut self, kind: &str, raw: &str) -> Result<Decl> {
        let d = json::object(raw)?;
        match kind {
            "axiom" => {
                only(&d, &["isUnsafe", "levelParams", "name", "type"], kind)?;
                Ok(Decl::Axiom { val: self.const_val(&d)?, is_unsafe: d.bool("isUnsafe")? })
            }
            "def" => {
                only(&d, &["all", "hints", "levelParams", "name", "safety", "type", "value"], kind)?;
                let hints = match d.req("hints")? {
                    "\"opaque\"" => Hints::Opaque,
                    "\"abbrev\"" => Hints::Abbrev,
                    other => {
                        let h = json::object(other)?;
                        only(&h, &["regular"], "hints")?;
                        Hints::Regular(h.u32("regular")?)
                    }
                };
                let safety = match d.req("safety")? {
                    "\"safe\"" => Safety::Safe,
                    "\"unsafe\"" => Safety::Unsafe,
                    "\"partial\"" => Safety::Partial,
                    other => return bad(format!("unknown definition safety {other}")),
                };
                Ok(Decl::Def {
                    val: self.const_val(&d)?,
                    value: self.expr_field(&d, "value")?,
                    hints,
                    safety,
                    all: self.name_list(d.req("all")?)?,
                })
            }
            "thm" => {
                only(&d, &["all", "levelParams", "name", "type", "value"], kind)?;
                // `null` in an export of statements only (not lean4export).
                let value = match d.req("value")? {
                    "null" => None,
                    raw => Some(self.expr_at(json::number(raw)?)?),
                };
                Ok(Decl::Thm { val: self.const_val(&d)?, value, all: self.name_list(d.req("all")?)? })
            }
            "opaque" => {
                only(&d, &["all", "isUnsafe", "levelParams", "name", "type", "value"], kind)?;
                Ok(Decl::Opaque {
                    val: self.const_val(&d)?,
                    value: self.expr_field(&d, "value")?,
                    is_unsafe: d.bool("isUnsafe")?,
                    all: self.name_list(d.req("all")?)?,
                })
            }
            "quot" => {
                only(&d, &["kind", "levelParams", "name", "type"], kind)?;
                let quot_kind = match d.req("kind")? {
                    "\"type\"" => QuotKind::Type,
                    "\"ctor\"" => QuotKind::Ctor,
                    "\"lift\"" => QuotKind::Lift,
                    "\"ind\"" => QuotKind::Ind,
                    other => return bad(format!("unknown quotient kind {other}")),
                };
                Ok(Decl::Quot { val: self.const_val(&d)?, kind: quot_kind })
            }
            "inductive" => {
                only(&d, &["ctors", "recs", "types"], kind)?;
                let mut types = Vec::new();
                for item in json::array(d.req("types")?)? {
                    let t = json::object(item?)?;
                    only(
                        &t,
                        &[
                            "all", "ctors", "isRec", "isReflexive", "isUnsafe", "levelParams", "name",
                            "numIndices", "numNested", "numParams", "type",
                        ],
                        "inductive type",
                    )?;
                    types.push(InductiveType {
                        val: self.const_val(&t)?,
                        num_params: t.u32("numParams")?,
                        num_indices: t.u32("numIndices")?,
                        all: self.name_list(t.req("all")?)?,
                        ctors: self.name_list(t.req("ctors")?)?,
                        num_nested: t.u32("numNested")?,
                        is_rec: t.bool("isRec")?,
                        is_unsafe: t.bool("isUnsafe")?,
                        is_reflexive: t.bool("isReflexive")?,
                    });
                }
                let mut ctors = Vec::new();
                for item in json::array(d.req("ctors")?)? {
                    let c = json::object(item?)?;
                    only(
                        &c,
                        &["cidx", "induct", "isUnsafe", "levelParams", "name", "numFields", "numParams", "type"],
                        "constructor",
                    )?;
                    ctors.push(Constructor {
                        val: self.const_val(&c)?,
                        induct: self.name_field(&c, "induct")?,
                        cidx: c.u32("cidx")?,
                        num_params: c.u32("numParams")?,
                        num_fields: c.u32("numFields")?,
                        is_unsafe: c.bool("isUnsafe")?,
                    });
                }
                let mut recs = Vec::new();
                for item in json::array(d.req("recs")?)? {
                    let r = json::object(item?)?;
                    only(
                        &r,
                        &[
                            "all", "isUnsafe", "k", "levelParams", "name", "numIndices", "numMinors",
                            "numMotives", "numParams", "rules", "type",
                        ],
                        "recursor",
                    )?;
                    let mut rules = Vec::new();
                    for rule in json::array(r.req("rules")?)? {
                        let rule = json::object(rule?)?;
                        only(&rule, &["ctor", "nfields", "rhs"], "recursor rule")?;
                        rules.push(RecRule {
                            ctor: self.name_field(&rule, "ctor")?,
                            nfields: rule.u32("nfields")?,
                            rhs: self.expr_field(&rule, "rhs")?,
                        });
                    }
                    recs.push(Recursor {
                        val: self.const_val(&r)?,
                        all: self.name_list(r.req("all")?)?,
                        num_params: r.u32("numParams")?,
                        num_indices: r.u32("numIndices")?,
                        num_motives: r.u32("numMotives")?,
                        num_minors: r.u32("numMinors")?,
                        rules,
                        k: r.bool("k")?,
                        is_unsafe: r.bool("isUnsafe")?,
                    });
                }
                Ok(Decl::Inductive { types, ctors, recs })
            }
            _ => bad(format!("unsupported declaration record {kind}")),
        }
    }
}

/// Read a whole export, handing each declaration to `each` in order.
pub fn read(
    store: &Store,
    input: impl std::io::BufRead,
    mut each: impl FnMut(Decl) -> std::result::Result<(), String>,
) -> Result<()> {
    let mut reader = Reader::new(store);
    let mut number = 0usize;
    for line in input.lines() {
        number += 1;
        let line = line.map_err(|e| NdjsonError { line: number, message: e.to_string() })?;
        if line.trim().is_empty() {
            continue;
        }
        match reader.line(&line) {
            Ok(Record::Table) => {}
            Ok(Record::Decl(decl)) => each(decl).map_err(|message| NdjsonError { line: number, message })?,
            Err(e) => return Err(NdjsonError { line: number, ..e }),
        }
    }
    if !reader.seen_header {
        return bad("the export is empty");
    }
    Ok(())
}

/// The header line Shomei writes.
pub fn header() -> String {
    format!(
        "{{\"meta\":{{\"exporter\":{{\"name\":\"shomei\",\"version\":\"{}\"}},\"format\":{{\"version\":\"3.1.0\"}},\"lean\":{{\"githash\":\"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9\",\"version\":\"4.36.0\"}}}}}}\n",
        env!("CARGO_PKG_VERSION")
    )
}

/// A writer of one lean4export stream.
///
/// Names and levels are numbered from 1 and terms from 0, in the order they
/// are first needed, as lean4export does.
pub struct Writer<'s> {
    store: &'s Store,
    names: FxHashMap<NameId, u32>,
    levels: FxHashMap<LevelId, u32>,
    exprs: FxHashMap<ExprId, u32>,
    next_name: u32,
    next_level: u32,
    next_expr: u32,
}

macro_rules! put {
    ($out:expr, $($part:expr),+ $(,)?) => {{ $( Put::put(&$part, $out); )+ }};
}

trait Put {
    fn put(&self, out: &mut Vec<u8>);
}

impl Put for &str {
    fn put(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(self.as_bytes());
    }
}

impl Put for u32 {
    fn put(&self, out: &mut Vec<u8>) {
        json::write_number(u64::from(*self), out);
    }
}

impl Put for u64 {
    fn put(&self, out: &mut Vec<u8>) {
        json::write_number(*self, out);
    }
}

impl Put for bool {
    fn put(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(if *self { b"true" } else { b"false" });
    }
}

impl Put for [u32] {
    fn put(&self, out: &mut Vec<u8>) {
        out.push(b'[');
        for (i, n) in self.iter().enumerate() {
            if i > 0 {
                out.push(b',');
            }
            json::write_number(u64::from(*n), out);
        }
        out.push(b']');
    }
}

impl Put for Vec<u32> {
    fn put(&self, out: &mut Vec<u8>) {
        self.as_slice().put(out);
    }
}

impl<'s> Writer<'s> {
    pub fn new(store: &'s Store) -> Self {
        Self::continuing(store, 1, 1, 0)
    }

    /// A writer whose records continue a stream that already used the
    /// indices below the given ones.  The anonymous name and level zero
    /// keep index 0, as in every stream.
    pub fn continuing(store: &'s Store, next_name: u32, next_level: u32, next_expr: u32) -> Self {
        let mut names = FxHashMap::default();
        names.insert(NameId::ANON, 0);
        let mut levels = FxHashMap::default();
        levels.insert(LevelId::ZERO, 0);
        Self { store, names, levels, exprs: FxHashMap::default(), next_name, next_level, next_expr }
    }

    /// A writer whose records follow the ones `reader` has read: they
    /// refer to the names and levels defined there by the indices they
    /// have there, so that no name or level is defined twice, and number
    /// their terms from `next_expr`.
    pub fn after(reader: &Reader<'s>, next_expr: u32) -> Self {
        let mut names = FxHashMap::default();
        for (index, &name) in reader.names.iter().enumerate().rev() {
            if name != UNSET {
                names.insert(NameId(name), index as u32);
            }
        }
        let mut levels = FxHashMap::default();
        for (index, &level) in reader.levels.iter().enumerate().rev() {
            if level != UNSET {
                levels.insert(LevelId(level), index as u32);
            }
        }
        Self {
            store: reader.store,
            names,
            levels,
            exprs: FxHashMap::default(),
            next_name: reader.names.len() as u32,
            next_level: reader.levels.len() as u32,
            next_expr,
        }
    }

    fn name(&mut self, n: NameId, out: &mut Vec<u8>) -> u32 {
        if let Some(&i) = self.names.get(&n) {
            return i;
        }
        let names = &self.store.names;
        let (prefix, part) = names.split(n).expect("the anonymous name is index 0");
        let pre = self.name(prefix, out);
        let index = self.next_name;
        self.next_name += 1;
        match part {
            Part::Str(s) => {
                put!(out, "{\"in\":", index, ",\"str\":{\"pre\":", pre, ",\"str\":");
                json::write_string(s, out);
                put!(out, "}}\n");
            }
            Part::Num(k) => put!(out, "{\"in\":", index, ",\"num\":{\"i\":", k, ",\"pre\":", pre, "}}\n"),
        }
        self.names.insert(n, index);
        index
    }

    fn name_list(&mut self, ns: &[NameId], out: &mut Vec<u8>) -> Vec<u32> {
        ns.iter().map(|&n| self.name(n, out)).collect()
    }

    fn level(&mut self, u: LevelId, out: &mut Vec<u8>) -> u32 {
        if let Some(&i) = self.levels.get(&u) {
            return i;
        }
        let record: (&str, Vec<u32>) = match self.store.levels.view(u) {
            L::Zero => unreachable!("zero is index 0"),
            L::Succ(a) => ("succ", vec![self.level(a, out)]),
            L::Max(a, b) => ("max", vec![self.level(a, out), self.level(b, out)]),
            L::IMax(a, b) => ("imax", vec![self.level(a, out), self.level(b, out)]),
            L::Param(n) => ("param", vec![self.name(n, out)]),
            L::MVar(_) => panic!("a level metavariable cannot be exported"),
        };
        let index = self.next_level;
        self.next_level += 1;
        put!(out, "{\"il\":", index, ",\"", record.0, "\":");
        if record.1.len() == 1 {
            put!(out, record.1[0]);
        } else {
            put!(out, record.1);
        }
        put!(out, "}\n");
        self.levels.insert(u, index);
        index
    }

    /// Write the records of `root` and return its index.
    fn expr(&mut self, root: ExprId, out: &mut Vec<u8>) -> u32 {
        if let Some(&i) = self.exprs.get(&root) {
            return i;
        }
        let store = self.store;
        let mut stack = vec![(root, false)];
        while let Some((e, expanded)) = stack.pop() {
            if self.exprs.contains_key(&e) {
                continue;
            }
            let node = store.node(e);
            if !expanded {
                let (children, n) = node.children();
                if n > 0 {
                    stack.push((e, true));
                    stack.extend(children[..n].iter().rev().map(|&c| (c, false)));
                    continue;
                }
            }
            let at = |w: &Self, c: ExprId| w.exprs[&c];
            let index = self.next_expr;
            match node.view() {
                E::MData(_, inner) => {
                    // Written without its metadata, like lean4export does by default.
                    let inner = at(self, inner);
                    self.exprs.insert(e, inner);
                    continue;
                }
                E::BVar(i) => put!(out, "{\"bvar\":", i, ",\"ie\":", index, "}\n"),
                E::Sort(u) => {
                    let u = self.level(u, out);
                    put!(out, "{\"ie\":", index, ",\"sort\":", u, "}\n");
                }
                E::Const(n, us) => {
                    let n = self.name(n, out);
                    let us: Vec<u32> =
                        store.levels.list_items(us).iter().map(|&u| self.level(u, out)).collect();
                    put!(out, "{\"const\":{\"name\":", n, ",\"us\":", us, "},\"ie\":", index, "}\n");
                }
                E::App(f, x) => {
                    put!(out, "{\"app\":{\"arg\":", at(self, x), ",\"fn\":", at(self, f), "},\"ie\":", index, "}\n")
                }
                E::Lam(n, bi, t, b) | E::Pi(n, bi, t, b) => {
                    let n = self.name(n, out);
                    let bi = match bi {
                        BinderInfo::Default => "default",
                        BinderInfo::Implicit => "implicit",
                        BinderInfo::StrictImplicit => "strictImplicit",
                        BinderInfo::InstImplicit => "instImplicit",
                    };
                    let (t, b) = (at(self, t), at(self, b));
                    if matches!(node.view(), E::Lam(..)) {
                        put!(out, "{\"ie\":", index, ",\"lam\":{\"binderInfo\":\"", bi, "\",\"body\":", b,
                            ",\"name\":", n, ",\"type\":", t, "}}\n");
                    } else {
                        put!(out, "{\"forallE\":{\"binderInfo\":\"", bi, "\",\"body\":", b, ",\"name\":", n,
                            ",\"type\":", t, "},\"ie\":", index, "}\n");
                    }
                }
                E::Let(n, t, v, b, nondep) => {
                    let n = self.name(n, out);
                    put!(out, "{\"ie\":", index, ",\"letE\":{\"body\":", at(self, b), ",\"name\":", n,
                        ",\"nondep\":", nondep, ",\"type\":", at(self, t), ",\"value\":", at(self, v), "}}\n");
                }
                E::Nat(lit) => {
                    put!(out, "{\"ie\":", index, ",\"natVal\":\"");
                    match lit {
                        NatLit::Small(v) => json::write_number(v, out),
                        NatLit::Big(_) => out.extend_from_slice(store.nat_value(lit).to_string().as_bytes()),
                    }
                    put!(out, "\"}\n");
                }
                E::Str(s) => {
                    put!(out, "{\"ie\":", index, ",\"strVal\":");
                    json::write_string(store.names.string(s), out);
                    put!(out, "}\n");
                }
                E::Proj(s, i, x) => {
                    let s = self.name(s, out);
                    put!(out, "{\"ie\":", index, ",\"proj\":{\"idx\":", i, ",\"struct\":", at(self, x),
                        ",\"typeName\":", s, "}}\n");
                }
                E::FVar(_) | E::MVar(_) => panic!("an open term cannot be exported"),
            }
            self.exprs.insert(e, index);
            self.next_expr += 1;
        }
        self.exprs[&root]
    }

    /// `"levelParams":[..],"name":N` and `"type":T` parts shared by all constants.
    fn const_val(&mut self, val: &ConstVal, out: &mut Vec<u8>) -> (Vec<u32>, u32, u32) {
        let lparams = self.name_list(&val.lparams, out);
        let name = self.name(val.name, out);
        let ty = self.expr(val.ty, out);
        (lparams, name, ty)
    }

    /// Write a declaration, preceded by the records it needs that were not
    /// written before.
    pub fn decl(&mut self, decl: &Decl, out: &mut Vec<u8>) {
        match decl {
            Decl::Axiom { val, is_unsafe } => {
                let (lparams, name, ty) = self.const_val(val, out);
                put!(out, "{\"axiom\":{\"isUnsafe\":", *is_unsafe, ",\"levelParams\":", lparams, ",\"name\":",
                    name, ",\"type\":", ty, "}}\n");
            }
            Decl::Def { val, value, hints, safety, all } => {
                let (lparams, name, ty) = self.const_val(val, out);
                let value = self.expr(*value, out);
                let all = self.name_list(all, out);
                put!(out, "{\"def\":{\"all\":", all, ",\"hints\":");
                match hints {
                    Hints::Opaque => put!(out, "\"opaque\""),
                    Hints::Abbrev => put!(out, "\"abbrev\""),
                    Hints::Regular(h) => put!(out, "{\"regular\":", *h, "}"),
                }
                let safety = match safety {
                    Safety::Safe => "safe",
                    Safety::Unsafe => "unsafe",
                    Safety::Partial => "partial",
                };
                put!(out, ",\"levelParams\":", lparams, ",\"name\":", name, ",\"safety\":\"", safety,
                    "\",\"type\":", ty, ",\"value\":", value, "}}\n");
            }
            Decl::Thm { val, value, all } => {
                let (lparams, name, ty) = self.const_val(val, out);
                let value = value.map(|v| self.expr(v, out));
                let all = self.name_list(all, out);
                put!(out, "{\"thm\":{\"all\":", all, ",\"levelParams\":", lparams, ",\"name\":", name,
                    ",\"type\":", ty, ",\"value\":");
                match value {
                    Some(value) => put!(out, value),
                    // A statement without its proof: not a lean4export record.
                    None => put!(out, "null"),
                }
                put!(out, "}}\n");
            }
            Decl::Opaque { val, value, is_unsafe, all } => {
                let (lparams, name, ty) = self.const_val(val, out);
                let value = self.expr(*value, out);
                let all = self.name_list(all, out);
                put!(out, "{\"opaque\":{\"all\":", all, ",\"isUnsafe\":", *is_unsafe, ",\"levelParams\":",
                    lparams, ",\"name\":", name, ",\"type\":", ty, ",\"value\":", value, "}}\n");
            }
            Decl::Quot { val, kind } => {
                let (lparams, name, ty) = self.const_val(val, out);
                let kind = match kind {
                    QuotKind::Type => "type",
                    QuotKind::Ctor => "ctor",
                    QuotKind::Lift => "lift",
                    QuotKind::Ind => "ind",
                };
                put!(out, "{\"quot\":{\"kind\":\"", kind, "\",\"levelParams\":", lparams, ",\"name\":", name,
                    ",\"type\":", ty, "}}\n");
            }
            Decl::Inductive { types, ctors, recs } => {
                // Every table record first: the declaration is a single line.
                let mut body = Vec::new();
                put!(&mut body, "{\"inductive\":{\"ctors\":[");
                for (i, c) in ctors.iter().enumerate() {
                    let (lparams, name, ty) = self.const_val(&c.val, out);
                    let induct = self.name(c.induct, out);
                    if i > 0 {
                        body.push(b',');
                    }
                    put!(&mut body, "{\"cidx\":", c.cidx, ",\"induct\":", induct, ",\"isUnsafe\":", c.is_unsafe,
                        ",\"levelParams\":", lparams, ",\"name\":", name, ",\"numFields\":", c.num_fields,
                        ",\"numParams\":", c.num_params, ",\"type\":", ty, "}");
                }
                put!(&mut body, "],\"recs\":[");
                for (i, r) in recs.iter().enumerate() {
                    let (lparams, name, ty) = self.const_val(&r.val, out);
                    let all = self.name_list(&r.all, out);
                    if i > 0 {
                        body.push(b',');
                    }
                    put!(&mut body, "{\"all\":", all, ",\"isUnsafe\":", r.is_unsafe, ",\"k\":", r.k,
                        ",\"levelParams\":", lparams, ",\"name\":", name, ",\"numIndices\":", r.num_indices,
                        ",\"numMinors\":", r.num_minors, ",\"numMotives\":", r.num_motives, ",\"numParams\":",
                        r.num_params, ",\"rules\":[");
                    for (j, rule) in r.rules.iter().enumerate() {
                        let ctor = self.name(rule.ctor, out);
                        let rhs = self.expr(rule.rhs, out);
                        if j > 0 {
                            body.push(b',');
                        }
                        put!(&mut body, "{\"ctor\":", ctor, ",\"nfields\":", rule.nfields, ",\"rhs\":", rhs, "}");
                    }
                    put!(&mut body, "],\"type\":", ty, "}");
                }
                put!(&mut body, "],\"types\":[");
                for (i, t) in types.iter().enumerate() {
                    let (lparams, name, ty) = self.const_val(&t.val, out);
                    let all = self.name_list(&t.all, out);
                    let ctor_names = self.name_list(&t.ctors, out);
                    if i > 0 {
                        body.push(b',');
                    }
                    put!(&mut body, "{\"all\":", all, ",\"ctors\":", ctor_names, ",\"isRec\":", t.is_rec,
                        ",\"isReflexive\":", t.is_reflexive, ",\"isUnsafe\":", t.is_unsafe, ",\"levelParams\":",
                        lparams, ",\"name\":", name, ",\"numIndices\":", t.num_indices, ",\"numNested\":",
                        t.num_nested, ",\"numParams\":", t.num_params, ",\"type\":", ty, "}");
                }
                put!(&mut body, "]}}\n");
                out.extend_from_slice(&body);
            }
        }
    }
}

/// A declaration as a self-contained sequence of records (no header): what
/// the embedded kernel checks.
///
/// A theorem without its proof is written as an axiom with the theorem's
/// statement, which is what it is to everything that depends on it.
pub fn bundle(store: &Store, decl: &Decl) -> Vec<u8> {
    let mut out = Vec::new();
    let mut writer = Writer::new(store);
    match decl {
        Decl::Thm { val, value: None, .. } => {
            writer.decl(&Decl::Axiom { val: val.clone(), is_unsafe: false }, &mut out)
        }
        decl => writer.decl(decl, &mut out),
    }
    out
}
