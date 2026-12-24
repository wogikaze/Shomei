//! Compact binary encoding for `artifact::Section::Records` (replacing JSON lines):
//! - Section-local string table (deduplicating repeated discrimination keys, statuses, binder infos and name components).
//! - Section-local name table (referencing parent local name IDs and local string IDs).
//! - Tagged binary records for every variant of [`crate::record::Record`].
use crate::name::{Name, Names, Part};
use crate::record::{AltInfo, Field, InstancePriority, NoConfusionShape, Parent, Record, Tag};
use rustc_hash::FxHashMap;
use serde_json::Value;

pub(crate) const MAGIC: &[u8; 4] = b"LREC";
const VERSION: u32 = 1;

#[inline]
pub(crate) fn is_binary(bytes: &[u8]) -> bool {
    bytes.len() >= 4 && &bytes[..4] == MAGIC
}

const ALL_TAGS: [Tag; 17] = [
    Tag::Protected, Tag::Defeq, Tag::BackwardDefeq, Tag::Namespace,
    Tag::AuxRecursor, Tag::Meta, Tag::Noncomputable, Tag::CtorElim,
    Tag::ElabAsElim, Tag::Recursive, Tag::WfRec, Tag::MatchPattern,
    Tag::MatcherLike, Tag::PartialFixpoint, Tag::CoeDecl, Tag::ElabWithoutExpectedType, Tag::CompletionBlackList,
];

fn tag_code(t: Tag) -> u8 {
    ALL_TAGS.iter().position(|&x| x == t).expect("a tag kind") as u8
}

fn tag_of(code: u8) -> Result<Tag, String> {
    ALL_TAGS.get(code as usize).copied().ok_or_else(|| format!("unknown tag code {code}"))
}

fn put_u64(out: &mut Vec<u8>, mut x: u64) {
    while x >= 128 {
        out.push((x as u8 & 0x7f) | 0x80);
        x >>= 7;
    }
    out.push(x as u8);
}

fn put_u32(out: &mut Vec<u8>, x: u32) {
    put_u64(out, u64::from(x));
}

struct Encoder<'a> {
    names: &'a Names,
    str_map: FxHashMap<String, u32>,
    strs: Vec<String>,
    name_map: FxHashMap<Name, u32>,
    local_names: Vec<(u32, bool, u64)>, // (pre, is_num, str_id_or_num)
    body: Vec<u8>,
}

impl<'a> Encoder<'a> {
    fn new(names: &'a Names) -> Self {
        let mut e = Self {
            names,
            str_map: FxHashMap::default(),
            strs: Vec::new(),
            name_map: FxHashMap::default(),
            local_names: Vec::new(),
            body: Vec::new(),
        };
        e.name_map.insert(Name::ANON, 0);
        e
    }

    fn str_id(&mut self, s: &str) -> u32 {
        if let Some(&id) = self.str_map.get(s) {
            return id;
        }
        let id = u32::try_from(self.strs.len()).expect("local record string count");
        let owned = s.to_owned();
        self.strs.push(owned.clone());
        self.str_map.insert(owned, id);
        id
    }

    fn name_id(&mut self, n: Name) -> u32 {
        if let Some(&id) = self.name_map.get(&n) {
            return id;
        }
        let mut chain = Vec::new();
        let mut cur = n;
        while !self.name_map.contains_key(&cur) {
            chain.push(cur);
            cur = self.names.prefix(cur);
        }
        let mut pre = self.name_map[&cur];
        for cur in chain.into_iter().rev() {
            let entry = match self.names.part(cur) {
                Part::Str(s) => (pre, false, u64::from(self.str_id(self.names.sym_str(s)))),
                Part::Num(k) => (pre, true, k),
            };
            self.local_names.push(entry);
            let id = u32::try_from(self.local_names.len()).expect("local record name count");
            self.name_map.insert(cur, id);
            pre = id;
        }
        pre
    }

    fn u32(&mut self, x: u32) { put_u32(&mut self.body, x); }
    fn bool(&mut self, b: bool) { self.body.push(b as u8); }
    fn name(&mut self, n: Name) { let id = self.name_id(n); self.u32(id); }
    fn opt_name(&mut self, n: Option<Name>) {
        match n {
            None => self.u32(0),
            Some(n) => { let id = self.name_id(n); self.u32(id + 1); }
        }
    }
    fn names(&mut self, ns: &[Name]) {
        self.u32(ns.len() as u32);
        for &n in ns { self.name(n); }
    }
    fn u32s(&mut self, xs: &[u32]) {
        self.u32(xs.len() as u32);
        for &x in xs { self.u32(x); }
    }
    fn string(&mut self, s: &str) { let id = self.str_id(s); self.u32(id); }
    fn strings(&mut self, xs: &[String]) {
        self.u32(xs.len() as u32);
        for s in xs { self.string(s); }
    }
    fn values(&mut self, vs: &[Value]) {
        self.u32(vs.len() as u32);
        for v in vs {
            let s = v.to_string();
            self.string(&s);
        }
    }

    fn record(&mut self, r: &Record) {
        match r {
            Record::Tag(t, n) => { self.body.push(0); self.body.push(tag_code(*t)); self.name(*n); }
            Record::Reducibility { name, status, scope } => {
                self.body.push(1); self.name(*name); self.string(status); self.opt_name(*scope);
            }
            Record::SimpThm { set, thm, proof, level_params, inv, keys, priority, post, perm, rfl, scope } => {
                self.body.push(2);
                self.name(*set); self.opt_name(*thm); self.opt_name(*proof);
                self.names(level_params);
                self.body.push(u8::from(*inv) | (u8::from(*post) << 1) | (u8::from(*perm) << 2) | (u8::from(*rfl) << 3));
                self.u32(*priority); self.strings(keys); self.opt_name(*scope);
            }
            Record::SimpUnfold { set, unfold, scope } => {
                self.body.push(3); self.name(*set); self.name(*unfold); self.opt_name(*scope);
            }
            Record::SimpUnfoldThms { set, unfold, thms, scope } => {
                self.body.push(4); self.name(*set); self.name(*unfold); self.names(thms); self.opt_name(*scope);
            }
            Record::Simproc { name, set, builtin, post, keys, scope } => {
                self.body.push(5);
                self.name(*name); self.name(*set);
                self.body.push(match builtin { None => 0, Some(false) => 1, Some(true) => 2 } | (u8::from(*post) << 2));
                self.strings(keys); self.opt_name(*scope);
            }
            Record::LibEntry { name, set, names, nums, keys, scope } => {
                self.body.push(41);
                self.name(*name); self.name(*set); self.names(names); self.u32s(nums); self.strings(keys); self.opt_name(*scope);
            }
            Record::Instance { name, class, priority, synth_order, scope, keys } => {
                // Keep tag 6 identical for u32 priorities; use tag 40 for wide priorities so older readers
                // reject wide records explicitly instead of silently truncating >= 2^64.
                match priority {
                    InstancePriority::Small(n) => {
                        self.body.push(6);
                        self.name(*name); self.opt_name(*class); self.u32(*n);
                    }
                    InstancePriority::Wide(_) => {
                        self.body.push(40);
                        self.name(*name); self.opt_name(*class);
                        let mut digits = priority.nat().to_radix_le(128);
                        let (last, prefix) = digits.split_last_mut().unwrap();
                        self.body.extend(prefix.iter().map(|b| b | 0x80));
                        self.body.push(*last);
                    }
                }
                self.u32s(synth_order); self.opt_name(*scope); self.strings(keys);
            }
            Record::DefaultInstance { name, class, priority } => {
                self.body.push(7); self.name(*name); self.name(*class); self.u32(*priority);
            }
            Record::Class { name, out_params, out_level_params } => {
                self.body.push(8); self.name(*name); self.u32s(out_params); self.u32s(out_level_params);
            }
            Record::Structure { name, field_names, fields, parents, resolution_order } => {
                self.body.push(9);
                self.name(*name); self.names(field_names);
                self.u32(fields.len() as u32);
                for f in fields {
                    self.opt_name(f.auto_param); self.string(&f.binder_info);
                    self.opt_name(f.default); self.opt_name(f.inherited_default);
                    self.name(f.name); self.name(f.proj_fn); self.opt_name(f.subobject);
                }
                self.u32(parents.len() as u32);
                for p in parents {
                    self.name(p.proj_fn); self.name(p.struct_name); self.bool(p.subobject);
                }
                self.names(resolution_order);
            }
            Record::AuxParentProjection { name, nparams, from_class } => {
                self.body.push(10); self.name(*name); self.u32(*nparams); self.bool(*from_class);
            }
            Record::Projection { name, ctor, nparams, i, from_class } => {
                self.body.push(11); self.name(*name); self.name(*ctor); self.u32(*nparams); self.u32(*i); self.bool(*from_class);
            }
            Record::NoConfusion { name, arity, shape } => {
                self.body.push(12); self.name(*name); self.u32(*arity);
                match shape {
                    NoConfusionShape::Fields(f) => { self.body.push(0); self.u32(*f); }
                    NoConfusionShape::Sides { lhs, rhs } => { self.body.push(1); self.u32(*lhs); self.u32(*rhs); }
                }
            }
            Record::SparseCasesOn { name, ind_name, major_pos, arity, ctors } => {
                self.body.push(13); self.name(*name); self.name(*ind_name); self.u32(*major_pos); self.u32(*arity); self.names(ctors);
            }
            Record::Matcher { name, num_params, num_discrs, alt_num_params, alt_infos, u_elim_pos, discr_infos, overlaps } => {
                self.body.push(14);
                self.name(*name); self.u32(*num_params); self.u32(*num_discrs); self.u32s(alt_num_params);
                self.u32(alt_infos.len() as u32);
                for a in alt_infos {
                    self.bool(a.has_unit_thunk); self.u32(a.num_fields); self.u32(a.num_overlaps);
                }
                self.u32(u_elim_pos.map_or(0, |x| x + 1));
                self.u32(discr_infos.len() as u32);
                for &d in discr_infos { self.opt_name(d); }
                self.u32(overlaps.len() as u32);
                for (alt, with) in overlaps { self.u32(*alt); self.u32s(with); }
            }
            Record::CongrKinds { name, kinds } => { self.body.push(15); self.name(*name); self.strings(kinds); }
            Record::Congr { name, fun, hyps, priority, scope } => {
                self.body.push(16); self.name(*name); self.name(*fun); self.u32s(hyps); self.u32(*priority); self.opt_name(*scope);
            }
            Record::FunIndInfo { name, fun_name, level_mask, params } => {
                self.body.push(17); self.name(*name); self.name(*fun_name);
                self.u32(level_mask.len() as u32);
                for &b in level_mask { self.bool(b); }
                self.strings(params);
            }
            Record::StructuralRec { name, rec_arg_pos } => { self.body.push(18); self.name(*name); self.u32(*rec_arg_pos); }
            Record::DeclRanges { name, range, selection } => {
                self.body.push(19); self.name(*name);
                for &x in range { self.u32(x); }
                for &x in selection { self.u32(x); }
            }
            Record::Ext { name, priority, keys, scope } => {
                self.body.push(20); self.name(*name); self.u32(*priority); self.strings(keys); self.opt_name(*scope);
            }
            Record::Refl { name, keys, scope } => {
                self.body.push(21); self.name(*name); self.strings(keys); self.opt_name(*scope);
            }
            Record::PartialFixpointMonotone { name, keys, scope } => {
                self.body.push(22); self.name(*name); self.strings(keys); self.opt_name(*scope);
            }
            Record::NoIndex { name, inv, keys } => {
                self.body.push(23); self.name(*name); self.bool(*inv);
                self.u32(keys.len() as u32);
                for ks in keys { self.strings(ks); }
            }
            Record::Coe { name, ty, num_args, coercee, scope } => {
                self.body.push(24); self.name(*name); self.string(ty); self.u32(*num_args); self.u32(*coercee); self.opt_name(*scope);
            }
            Record::CustomEliminator { name, induction, type_names, scope } => {
                self.body.push(25); self.name(*name); self.bool(*induction); self.names(type_names); self.opt_name(*scope);
            }
            Record::UnificationHint { name, scope, keys } => {
                self.body.push(26); self.name(*name); self.opt_name(*scope); self.strings(keys);
            }
            Record::Macro { name, decl, scope } => { self.body.push(27); self.name(*name); self.name(*decl); self.opt_name(*scope); }
            Record::TermElab { name, decl, scope } => { self.body.push(28); self.name(*name); self.name(*decl); self.opt_name(*scope); }
            Record::Alias { name, target } => { self.body.push(29); self.name(*name); self.name(*target); }
            Record::ExtraModUse { module, exported, meta } => {
                self.body.push(30); self.name(*module); self.body.push(u8::from(*exported) | (u8::from(*meta) << 1));
            }
            Record::IndirectModUse { name, kind } => { self.body.push(31); self.name(*name); self.string(kind); }
            Record::DeprecatedArg { name, old_arg, new_arg } => {
                self.body.push(33); self.name(*name); self.name(*old_arg); self.opt_name(*new_arg);
            }
            Record::GrindSymbolPrio { name, prio, scope } => {
                self.body.push(34); self.name(*name); self.u32(*prio); self.opt_name(*scope);
            }
            Record::GrindEmatch { set, thm, proof, kind, min_indexable, num_params, patterns, symbols, level_params, cnstrs, scope } => {
                self.body.push(35);
                self.name(*set); self.name(*thm); self.name(*proof); self.string(kind);
                self.bool(*min_indexable); self.u32(*num_params);
                self.values(patterns); self.values(symbols); self.names(level_params); self.values(cnstrs);
                self.opt_name(*scope);
            }
            Record::GrindExt { set, ext, scope } => { self.body.push(36); self.name(*set); self.name(*ext); self.opt_name(*scope); }
            Record::GrindCases { set, cases, eager, scope } => {
                self.body.push(37); self.name(*set); self.name(*cases); self.bool(*eager); self.opt_name(*scope);
            }
            Record::GrindInj { set, inj, proof, symbols, level_params, scope } => {
                self.body.push(38); self.name(*set); self.name(*inj); self.name(*proof);
                self.values(symbols); self.names(level_params); self.opt_name(*scope);
            }
            Record::GrindFunCC { set, fun_cc, scope } => {
                self.body.push(39); self.name(*set); self.name(*fun_cc); self.opt_name(*scope);
            }
        }
    }
}

/// Encode `records` into the binary `Section::Records` format.
pub(crate) fn encode(names: &Names, records: &[Record]) -> Vec<u8> {
    let mut enc = Encoder::new(names);
    for r in records {
        enc.record(r);
    }
    let mut out = Vec::with_capacity(16 + enc.body.len() + enc.local_names.len() * 8);
    out.extend_from_slice(MAGIC);
    out.extend_from_slice(&VERSION.to_le_bytes());
    put_u32(&mut out, enc.strs.len() as u32);
    for s in &enc.strs {
        put_u32(&mut out, s.len() as u32);
        out.extend_from_slice(s.as_bytes());
    }
    put_u32(&mut out, enc.local_names.len() as u32);
    for &(pre, is_num, val) in &enc.local_names {
        out.push(is_num as u8);
        put_u32(&mut out, pre);
        put_u64(&mut out, val);
    }
    put_u32(&mut out, records.len() as u32);
    out.extend_from_slice(&enc.body);
    out
}

struct Decoder<'a> {
    b: &'a [u8],
    at: usize,
    strs: Vec<&'a str>,
    names: Vec<Name>,
}

impl<'a> Decoder<'a> {
    #[inline]
    fn byte(&mut self) -> Result<u8, String> {
        let &x = self.b.get(self.at).ok_or("truncated binary records")?;
        self.at += 1;
        Ok(x)
    }
    #[inline]
    fn u64(&mut self) -> Result<u64, String> {
        let (mut x, mut shift) = (0u64, 0);
        loop {
            let b = self.byte()?;
            x |= u64::from(b & 0x7f) << shift;
            if b < 0x80 { return Ok(x); }
            shift += 7;
            if shift >= 64 { return Err("varint overflow in binary records".into()); }
        }
    }
    #[inline]
    fn u32(&mut self) -> Result<u32, String> {
        u32::try_from(self.u64()?).map_err(|_| "u32 overflow in binary records".into())
    }
    // Instance priorities use the same unsigned varint as indices but have no width bound.
    fn instance_priority(&mut self) -> Result<InstancePriority, String> {
        let start = self.at;
        let mut word = 0u32;
        for shift in (0..32).step_by(7) {
            let b = self.byte()?;
            if shift == 28 && b >= 16 {
                if b >= 128 {
                    while self.byte()? >= 128 {}
                }
                let digits: Vec<_> = self.b[start..self.at].iter().map(|b| b & 0x7f).collect();
                return Ok(num_bigint::BigUint::from_radix_le(&digits, 128).unwrap().into());
            }
            word |= u32::from(b & 0x7f) << shift;
            if b < 128 { return Ok(InstancePriority::Small(word)); }
        }
        unreachable!()
    }
    fn bool(&mut self) -> Result<bool, String> { Ok(self.byte()? != 0) }
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let end = self.at.checked_add(n).filter(|&e| e <= self.b.len()).ok_or("truncated binary records")?;
        let s = &self.b[self.at..end];
        self.at = end;
        Ok(s)
    }
    fn str_ref(&mut self) -> Result<&'a str, String> {
        let id = self.u32()? as usize;
        self.strs.get(id).copied().ok_or_else(|| format!("record string id {id} out of range"))
    }
    fn string(&mut self) -> Result<String, String> { Ok(self.str_ref()?.to_owned()) }
    fn strings(&mut self) -> Result<Vec<String>, String> {
        let n = self.u32()? as usize;
        (0..n).map(|_| self.string()).collect()
    }
    fn name(&mut self) -> Result<Name, String> {
        let id = self.u32()? as usize;
        self.names.get(id).copied().ok_or_else(|| format!("record name id {id} out of range"))
    }
    fn opt_name(&mut self) -> Result<Option<Name>, String> {
        let raw = self.u32()?;
        if raw == 0 { Ok(None) } else {
            let id = (raw - 1) as usize;
            self.names.get(id).copied().map(Some).ok_or_else(|| format!("record name id {id} out of range"))
        }
    }
    fn names(&mut self) -> Result<Vec<Name>, String> {
        let n = self.u32()? as usize;
        (0..n).map(|_| self.name()).collect()
    }
    fn u32s(&mut self) -> Result<Vec<u32>, String> {
        let n = self.u32()? as usize;
        (0..n).map(|_| self.u32()).collect()
    }
    fn values(&mut self) -> Result<Vec<Value>, String> {
        let n = self.u32()? as usize;
        (0..n).map(|_| {
            let s = self.str_ref()?;
            crate::json::from_str_deep(s).map_err(|e| format!("record json value: {e}"))
        }).collect()
    }

    fn record(&mut self) -> Result<Record, String> {
        let kind = self.byte()?;
        Ok(match kind {
            0 => Record::Tag(tag_of(self.byte()?)?, self.name()?),
            1 => Record::Reducibility { name: self.name()?, status: self.string()?, scope: self.opt_name()? },
            2 => {
                let (set, thm, proof, level_params) = (self.name()?, self.opt_name()?, self.opt_name()?, self.names()?);
                let flags = self.byte()?;
                let priority = self.u32()?;
                let keys = self.strings()?;
                let scope = self.opt_name()?;
                Record::SimpThm {
                    set, thm, proof, level_params,
                    inv: flags & 1 != 0, post: flags & 2 != 0, perm: flags & 4 != 0, rfl: flags & 8 != 0,
                    priority, keys, scope,
                }
            }
            3 => Record::SimpUnfold { set: self.name()?, unfold: self.name()?, scope: self.opt_name()? },
            4 => Record::SimpUnfoldThms { set: self.name()?, unfold: self.name()?, thms: self.names()?, scope: self.opt_name()? },
            5 => {
                let (name, set) = (self.name()?, self.name()?);
                let flags = self.byte()?;
                let builtin = match flags & 3 { 0 => None, 1 => Some(false), _ => Some(true) };
                Record::Simproc { name, set, builtin, post: flags & 4 != 0, keys: self.strings()?, scope: self.opt_name()? }
            }
            6 => Record::Instance {
                name: self.name()?, class: self.opt_name()?, priority: self.u32()?.into(),
                synth_order: self.u32s()?, scope: self.opt_name()?, keys: self.strings()?,
            },
            7 => Record::DefaultInstance { name: self.name()?, class: self.name()?, priority: self.u32()? },
            8 => Record::Class { name: self.name()?, out_params: self.u32s()?, out_level_params: self.u32s()? },
            9 => {
                let (name, field_names) = (self.name()?, self.names()?);
                let nf = self.u32()? as usize;
                let mut fields = Vec::with_capacity(nf);
                for _ in 0..nf {
                    fields.push(Field {
                        auto_param: self.opt_name()?, binder_info: self.string()?,
                        default: self.opt_name()?, inherited_default: self.opt_name()?,
                        name: self.name()?, proj_fn: self.name()?, subobject: self.opt_name()?,
                    });
                }
                let np = self.u32()? as usize;
                let mut parents = Vec::with_capacity(np);
                for _ in 0..np {
                    parents.push(Parent { proj_fn: self.name()?, struct_name: self.name()?, subobject: self.bool()? });
                }
                Record::Structure { name, field_names, fields, parents, resolution_order: self.names()? }
            }
            10 => Record::AuxParentProjection { name: self.name()?, nparams: self.u32()?, from_class: self.bool()? },
            11 => Record::Projection { name: self.name()?, ctor: self.name()?, nparams: self.u32()?, i: self.u32()?, from_class: self.bool()? },
            12 => {
                let (name, arity) = (self.name()?, self.u32()?);
                let shape = if self.byte()? == 0 {
                    NoConfusionShape::Fields(self.u32()?)
                } else {
                    NoConfusionShape::Sides { lhs: self.u32()?, rhs: self.u32()? }
                };
                Record::NoConfusion { name, arity, shape }
            }
            13 => Record::SparseCasesOn { name: self.name()?, ind_name: self.name()?, major_pos: self.u32()?, arity: self.u32()?, ctors: self.names()? },
            14 => {
                let (name, num_params, num_discrs, alt_num_params) = (self.name()?, self.u32()?, self.u32()?, self.u32s()?);
                let na = self.u32()? as usize;
                let mut alt_infos = Vec::with_capacity(na);
                for _ in 0..na {
                    alt_infos.push(AltInfo { has_unit_thunk: self.bool()?, num_fields: self.u32()?, num_overlaps: self.u32()? });
                }
                let u_elim_pos = self.u32()?.checked_sub(1);
                let nd = self.u32()? as usize;
                let mut discr_infos = Vec::with_capacity(nd);
                for _ in 0..nd { discr_infos.push(self.opt_name()?); }
                let no = self.u32()? as usize;
                let mut overlaps = Vec::with_capacity(no);
                for _ in 0..no { overlaps.push((self.u32()?, self.u32s()?)); }
                Record::Matcher { name, num_params, num_discrs, alt_num_params, alt_infos, u_elim_pos, discr_infos, overlaps }
            }
            15 => Record::CongrKinds { name: self.name()?, kinds: self.strings()? },
            16 => Record::Congr { name: self.name()?, fun: self.name()?, hyps: self.u32s()?, priority: self.u32()?, scope: self.opt_name()? },
            17 => {
                let (name, fun_name) = (self.name()?, self.name()?);
                let nm = self.u32()? as usize;
                let mut level_mask = Vec::with_capacity(nm);
                for _ in 0..nm { level_mask.push(self.bool()?); }
                Record::FunIndInfo { name, fun_name, level_mask, params: self.strings()? }
            }
            18 => Record::StructuralRec { name: self.name()?, rec_arg_pos: self.u32()? },
            19 => {
                let name = self.name()?;
                let range = [self.u32()?, self.u32()?, self.u32()?, self.u32()?, self.u32()?, self.u32()?];
                let selection = [self.u32()?, self.u32()?, self.u32()?, self.u32()?, self.u32()?, self.u32()?];
                Record::DeclRanges { name, range, selection }
            }
            20 => Record::Ext { name: self.name()?, priority: self.u32()?, keys: self.strings()?, scope: self.opt_name()? },
            21 => Record::Refl { name: self.name()?, keys: self.strings()?, scope: self.opt_name()? },
            22 => Record::PartialFixpointMonotone { name: self.name()?, keys: self.strings()?, scope: self.opt_name()? },
            23 => {
                let (name, inv) = (self.name()?, self.bool()?);
                let nk = self.u32()? as usize;
                let mut keys = Vec::with_capacity(nk);
                for _ in 0..nk { keys.push(self.strings()?); }
                Record::NoIndex { name, inv, keys }
            }
            24 => Record::Coe { name: self.name()?, ty: self.string()?, num_args: self.u32()?, coercee: self.u32()?, scope: self.opt_name()? },
            25 => Record::CustomEliminator { name: self.name()?, induction: self.bool()?, type_names: self.names()?, scope: self.opt_name()? },
            26 => Record::UnificationHint { name: self.name()?, scope: self.opt_name()?, keys: self.strings()? },
            27 => Record::Macro { name: self.name()?, decl: self.name()?, scope: self.opt_name()? },
            28 => Record::TermElab { name: self.name()?, decl: self.name()?, scope: self.opt_name()? },
            29 => Record::Alias { name: self.name()?, target: self.name()? },
            30 => {
                let module = self.name()?;
                let flags = self.byte()?;
                Record::ExtraModUse { module, exported: flags & 1 != 0, meta: flags & 2 != 0 }
            }
            31 => Record::IndirectModUse { name: self.name()?, kind: self.string()? },
            33 => Record::DeprecatedArg { name: self.name()?, old_arg: self.name()?, new_arg: self.opt_name()? },
            34 => Record::GrindSymbolPrio { name: self.name()?, prio: self.u32()?, scope: self.opt_name()? },
            35 => Record::GrindEmatch {
                set: self.name()?, thm: self.name()?, proof: self.name()?, kind: self.string()?,
                min_indexable: self.bool()?, num_params: self.u32()?,
                patterns: self.values()?, symbols: self.values()?, level_params: self.names()?,
                cnstrs: self.values()?, scope: self.opt_name()?,
            },
            36 => Record::GrindExt { set: self.name()?, ext: self.name()?, scope: self.opt_name()? },
            37 => Record::GrindCases { set: self.name()?, cases: self.name()?, eager: self.bool()?, scope: self.opt_name()? },
            38 => Record::GrindInj {
                set: self.name()?, inj: self.name()?, proof: self.name()?,
                symbols: self.values()?, level_params: self.names()?, scope: self.opt_name()?,
            },
            39 => Record::GrindFunCC { set: self.name()?, fun_cc: self.name()?, scope: self.opt_name()? },
            41 => Record::LibEntry {
                name: self.name()?, set: self.name()?, names: self.names()?, nums: self.u32s()?, keys: self.strings()?, scope: self.opt_name()?,
            },
            40 => Record::Instance {
                name: self.name()?, class: self.opt_name()?, priority: self.instance_priority()?,
                synth_order: self.u32s()?, scope: self.opt_name()?, keys: self.strings()?,
            },
            k => return Err(format!("unknown binary record kind {k}")),
        })
    }
}

/// Stream-decode a `Section::Records` payload (either binary `LREC` or legacy UTF-8 JSONL),
/// invoking `on_record` for each decoded record without allocating a temporary `Vec<Record>`.
pub(crate) fn decode_each<C>(
    ctx: &mut C,
    mut names_of: impl FnMut(&mut C) -> &mut Names,
    bytes: &[u8],
    mut on_record: impl FnMut(&mut C, Record),
) -> Result<(), String> {
    if !is_binary(bytes) {
        let text = std::str::from_utf8(bytes).map_err(|e| format!("UTF-8 records: {e}"))?;
        for line in text.lines().filter(|l| !l.is_empty()) {
            let record = Record::from_json(names_of(ctx), &crate::json::J::parse(line))?;
            on_record(ctx, record);
        }
        return Ok(());
    }
    if bytes.len() < 8 { return Err("truncated binary records header".into()); }
    let version = u32::from_le_bytes(bytes[4..8].try_into().unwrap());
    if version != VERSION { return Err(format!("binary records version {version}, expected {VERSION}")); }
    let mut dec = Decoder { b: bytes, at: 8, strs: Vec::new(), names: vec![Name::ANON] };
    let nstrs = dec.u32()? as usize;
    dec.strs.reserve(nstrs);
    for _ in 0..nstrs {
        let len = dec.u32()? as usize;
        let s = std::str::from_utf8(dec.take(len)?).map_err(|e| format!("record UTF-8: {e}"))?;
        dec.strs.push(s);
    }
    let nnames = dec.u32()? as usize;
    dec.names.reserve(nnames);
    {
        let names = names_of(ctx);
        for _ in 0..nnames {
            let is_num = dec.byte()? != 0;
            let pre_id = dec.u32()? as usize;
            let pre = *dec.names.get(pre_id).ok_or_else(|| format!("record name prefix {pre_id}"))?;
            let val = dec.u64()?;
            let n = if is_num {
                names.num(pre, val)
            } else {
                let s = *dec.strs.get(val as usize).ok_or_else(|| format!("record name string {val}"))?;
                names.str(pre, s)
            };
            dec.names.push(n);
        }
    }
    let nrecs = dec.u32()? as usize;
    for _ in 0..nrecs {
        let record = dec.record()?;
        on_record(ctx, record);
    }
    if dec.at != bytes.len() {
        return Err("trailing bytes in binary records section".into());
    }
    Ok(())
}

/// Decode a `Section::Records` payload (either binary `LREC` or legacy UTF-8 JSONL).
pub(crate) fn decode(names: &mut Names, bytes: &[u8]) -> Result<Vec<Record>, String> {
    let mut out = Vec::new();
    decode_each(names, |n| n, bytes, |_, r| out.push(r))?;
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    const SAMPLES: &str = include_str!("record_samples.jsonl");

    #[test]
    fn every_record_round_trips_through_binary() {
        let mut names = Names::fresh();
        let mut records = Vec::new();
        for line in SAMPLES.lines().filter(|l| !l.is_empty()) {
            records.push(Record::from_json(&mut names, &crate::json::J::parse(line)).unwrap());
        }
        let encoded = encode(&names, &records);
        assert!(is_binary(&encoded));
        let mut names2 = Names::fresh();
        let decoded = decode(&mut names2, &encoded).unwrap();
        assert_eq!(decoded.len(), records.len());
        for (a, b) in records.iter().zip(&decoded) {
            assert_eq!(a.to_json(&names), b.to_json(&names2));
        }
    }

    #[test]
    fn instance_priority_survives_binary_records_and_branch_snapshots() {
        let mut names = Names::fresh();
        for n in [0u128, u32::MAX as u128, 1 << 32, (1 << 60) + 1, u64::MAX as u128, 1 << 64, u128::MAX] {
            let line = format!(r#"{{"instance":["inst"],"class":["C"],"priority":{n},"synthOrder":[1,0],"scope":null,"keys":[]}}"#);
            let record = Record::from_json(&mut names, &crate::json::J::parse(&line)).unwrap();
            let Record::Instance { priority, .. } = &record else { unreachable!() };
            assert_eq!(priority.nat(), num_bigint::BigUint::from(n));
            let branch = record.to_json(&names);
            assert_eq!(Record::from_value(&mut names, &branch).unwrap(), record);
            let bytes = encode(&names, std::slice::from_ref(&record));
            assert_eq!(decode(&mut names, &bytes).unwrap(), [record]);
        }
    }

    #[test]
    fn deeply_nested_json_value_round_trips_through_binary() {
        let mut names = Names::fresh();
        let set = names.str(Name::ANON, "grind");
        let thm = names.str(Name::ANON, "deep_grind_pattern");
        // Nest deeper than serde_json's default 128-level recursion limit.
        let mut deep = Value::from(0u64);
        for _ in 0..200 {
            deep = Value::Array(vec![deep]);
        }
        let records = vec![Record::GrindEmatch {
            set,
            thm,
            proof: thm,
            kind: "default".into(),
            min_indexable: false,
            num_params: 0,
            patterns: vec![deep],
            symbols: Vec::new(),
            level_params: Vec::new(),
            cnstrs: Vec::new(),
            scope: None,
        }];
        let encoded = encode(&names, &records);
        let mut names2 = Names::fresh();
        let decoded = decode(&mut names2, &encoded).expect("decode deeply nested record json");
        assert_eq!(decoded.len(), 1);
        assert_eq!(records[0].to_json(&names), decoded[0].to_json(&names2));
    }
}
