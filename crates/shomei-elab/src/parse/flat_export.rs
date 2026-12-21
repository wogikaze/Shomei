//! Immutable memory-mapped backing for [`super::state::Export`] (`parser-plan-*.bin`).
#![forbid(unsafe_code)]

use std::fs::File;
use std::path::Path;
use std::sync::Arc;

use rustc_hash::FxHashMap;

use super::engine::Behavior;
use super::state::{Entry, Import, Module};
use crate::name::{Name, NameDelta, Names};

const MAGIC: [u8; 8] = *b"LEAPEXP1";
const VERSION: u32 = 2;
const NUM_SECTIONS: usize = 9;

const SEC_NAMES: usize = 0;
const SEC_BUILTIN: usize = 1;
const SEC_STRINGS: usize = 2;
const SEC_MODS: usize = 3;
const SEC_MOD_TABLE: usize = 4;
const SEC_IMPORTS: usize = 5;
const SEC_GCATS: usize = 6;
const SEC_ENTRIES: usize = 7;
const SEC_PRE_NAMES: usize = 8;

const MOD_FLAG_DEFINED: u32 = 1 << 0;
const IMP_FLAG_EXPORTED: u8 = 1 << 0;
const IMP_FLAG_ALL: u8 = 1 << 1;

const ENT_TOKEN: u8 = 0;
const ENT_KIND: u8 = 1;
const ENT_CATEGORY: u8 = 2;
const ENT_PARSER: u8 = 3;

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct Header {
    magic: [u8; 8],
    version: u32,
    mod_table_mask: u32,
    sections: [[u64; 2]; NUM_SECTIONS],
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub(super) struct FlatMod {
    pub(super) name_off: u32,
    pub(super) name_len: u32,
    pub(super) imp_start: u32,
    pub(super) imp_len: u32,
    pub(super) ent_start: u32,
    pub(super) ent_len: u32,
    pub(super) gcat_start: u32,
    pub(super) gcat_len: u32,
    pub(super) flags: u32,
    pub(super) _pad: u32,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub(super) struct FlatImport {
    pub(super) target: u32,
    pub(super) flags: u8,
    pub(super) _pad: [u8; 3],
}

impl FlatImport {
    #[inline]
    pub(super) fn exported(self) -> bool {
        self.flags & IMP_FLAG_EXPORTED != 0
    }
    #[inline]
    pub(super) fn all(self) -> bool {
        self.flags & IMP_FLAG_ALL != 0
    }
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub struct FlatEntry {
    pub(super) scoped: u32,
    pub(super) tag: u8,
    pub(super) behavior: u8,
    pub(super) _pad: u16,
    pub(super) a: u32,
    pub(super) b: u32,
    pub(super) c: u32,
}

/// Borrowed view of a parser-extension entry from a memory-mapped or in-memory [`super::state::Export`].
#[derive(Clone, Copy, Debug)]
pub enum EntryView<'a> {
    Token(&'a str),
    Kind(Name),
    Category { cat: Name, decl: Name, behavior: Behavior },
    Parser { cat: Name, decl: Name, prio: u32 },
}

impl EntryView<'_> {
    pub fn to_owned(self) -> Entry {
        match self {
            EntryView::Token(s) => Entry::Token(s.into()),
            EntryView::Kind(k) => Entry::Kind(k),
            EntryView::Category { cat, decl, behavior } => Entry::Category { cat, decl, behavior },
            EntryView::Parser { cat, decl, prio } => Entry::Parser { cat, decl, prio },
        }
    }
}

#[derive(Clone)]
pub struct FlatExport {
    inner: Arc<FlatExportInner>,
}

struct FlatExportInner {
    mmap: Arc<memmap2::Mmap>,
    mod_table_mask: u32,
    sections: [[usize; 2]; NUM_SECTIONS],
}

#[inline]
fn fnv_str(s: &str) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for &b in s.as_bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

#[inline]
fn behavior_to_u8(b: Behavior) -> u8 {
    match b {
        Behavior::Default => 0,
        Behavior::Symbol => 1,
        Behavior::Both => 2,
    }
}

#[inline]
fn behavior_from_u8(v: u8) -> Option<Behavior> {
    match v {
        0 => Some(Behavior::Default),
        1 => Some(Behavior::Symbol),
        2 => Some(Behavior::Both),
        _ => None,
    }
}

fn check_section<T>(file_len: usize, sec: [u64; 2]) -> Result<[usize; 2], String> {
    let off = usize::try_from(sec[0]).map_err(|_| "section offset overflow")?;
    let len = usize::try_from(sec[1]).map_err(|_| "section length overflow")?;
    let end = off.checked_add(len).ok_or("section range overflow")?;
    if end > file_len {
        return Err("section out of bounds".into());
    }
    let align = std::mem::align_of::<T>();
    if align > 1 && off % align != 0 {
        return Err("unaligned section offset".into());
    }
    let sz = std::mem::size_of::<T>();
    if sz > 1 && len % sz != 0 {
        return Err("misaligned section length".into());
    }
    Ok([off, len])
}

impl FlatExport {
    #[inline]
    fn bytes(&self, sec: usize) -> &[u8] {
        let [off, len] = self.inner.sections[sec];
        &self.inner.mmap[off..off + len]
    }

    #[inline]
    pub(super) fn mods(&self) -> &[FlatMod] {
        bytemuck::cast_slice(self.bytes(SEC_MODS))
    }

    #[inline]
    fn mod_table(&self) -> &[u32] {
        bytemuck::cast_slice(self.bytes(SEC_MOD_TABLE))
    }

    #[inline]
    pub(super) fn imports_all(&self) -> &[FlatImport] {
        bytemuck::cast_slice(self.bytes(SEC_IMPORTS))
    }

    #[inline]
    pub(super) fn gcats_all(&self) -> &[u32] {
        bytemuck::cast_slice(self.bytes(SEC_GCATS))
    }

    #[inline]
    pub(super) fn entries_all(&self) -> &[FlatEntry] {
        bytemuck::cast_slice(self.bytes(SEC_ENTRIES))
    }

    #[inline]
    pub(super) fn str_at(&self, off: u32, len: u32) -> &str {
        let s = self.bytes(SEC_STRINGS);
        let a = off as usize;
        let b = a + len as usize;
        std::str::from_utf8(&s[a..b]).expect("flat export utf-8")
    }

    #[inline]
    pub(super) fn len(&self) -> usize {
        self.mods().len()
    }

    #[inline]
    pub(super) fn mod_name(&self, idx: usize) -> &str {
        let m = self.mods()[idx];
        self.str_at(m.name_off, m.name_len)
    }

    #[inline]
    pub(super) fn mod_defined(&self, idx: usize) -> bool {
        self.mods()[idx].flags & MOD_FLAG_DEFINED != 0
    }

    #[inline]
    pub(super) fn mod_imports(&self, idx: usize) -> &[FlatImport] {
        let m = self.mods()[idx];
        let a = m.imp_start as usize;
        &self.imports_all()[a..a + m.imp_len as usize]
    }

    #[inline]
    pub(super) fn mod_gcats(&self, idx: usize) -> &[u32] {
        let m = self.mods()[idx];
        let a = m.gcat_start as usize;
        &self.gcats_all()[a..a + m.gcat_len as usize]
    }

    #[inline]
    pub(super) fn mod_entries(&self, idx: usize) -> &[FlatEntry] {
        let m = self.mods()[idx];
        let a = m.ent_start as usize;
        &self.entries_all()[a..a + m.ent_len as usize]
    }

    #[inline]
    pub(super) fn decode_entry(&self, e: FlatEntry) -> (Option<Name>, EntryView<'_>) {
        let ns = (e.scoped != u32::MAX).then_some(Name(e.scoped));
        let view = match e.tag {
            ENT_TOKEN => EntryView::Token(self.str_at(e.a, e.b)),
            ENT_KIND => EntryView::Kind(Name(e.a)),
            ENT_CATEGORY => EntryView::Category {
                cat: Name(e.a),
                decl: Name(e.b),
                behavior: behavior_from_u8(e.behavior).expect("valid behavior"),
            },
            ENT_PARSER => EntryView::Parser { cat: Name(e.a), decl: Name(e.b), prio: e.c },
            _ => unreachable!("validated entry tag"),
        };
        (ns, view)
    }

    pub(super) fn lookup(&self, name: &str) -> Option<usize> {
        let table = self.mod_table();
        if table.is_empty() {
            return None;
        }
        let mask = self.inner.mod_table_mask as usize;
        let mut slot = fnv_str(name) as usize & mask;
        for _ in 0..=mask {
            let idx = table[slot];
            if idx == u32::MAX {
                return None;
            }
            if self.mod_name(idx as usize) == name {
                return Some(idx as usize);
            }
            slot = (slot + 1) & mask;
        }
        None
    }

    pub(super) fn parse_builtin(&self) -> serde_json::Value {
        let raw = self.bytes(SEC_BUILTIN);
        if raw.is_empty() {
            return serde_json::Value::Null;
        }
        serde_json::from_slice(raw).expect("builtin parsers json")
    }

    pub(super) fn materialize_module(&self, idx: usize) -> Option<Module> {
        if !self.mod_defined(idx) {
            return None;
        }
        let imports = self
            .mod_imports(idx)
            .iter()
            .map(|imp| Import {
                module: self.mod_name(imp.target as usize).to_owned(),
                exported: imp.exported(),
                all: imp.all(),
            })
            .collect();
        let entries = self
            .mod_entries(idx)
            .iter()
            .map(|&e| {
                let (ns, view) = self.decode_entry(e);
                (ns, view.to_owned())
            })
            .collect();
        Some(Module { imports, entries })
    }

    pub(super) fn names_fingerprint(&self) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        let pre = self.bytes(SEC_PRE_NAMES);
        h.update(&(pre.len() as u64).to_le_bytes());
        h.update(pre);
        let names = self.bytes(SEC_NAMES);
        h.update(&(names.len() as u64).to_le_bytes());
        h.update(names);
        *h.finalize().as_bytes()
    }

    pub(super) fn open(path: &Path, names: &mut Names) -> Option<Self> {
        let file = match File::open(path) {
            Ok(f) => f,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return None,
            Err(e) => panic!("{}: {e}", path.display()),
        };
        let mmap = Arc::new(crate::artifact::map_immutable(&file).unwrap_or_else(|e| panic!("{}: {e}", path.display())));
        let inner = Self::validate(mmap).unwrap_or_else(|e| panic!("{}: invalid flat parser export: {e}", path.display()));
        let delta: NameDelta = bincode::deserialize(&inner.mmap[inner.sections[SEC_NAMES][0]..inner.sections[SEC_NAMES][0] + inner.sections[SEC_NAMES][1]])
            .expect("flat parser export names");
        delta.restore(names);
        Some(Self { inner: Arc::new(inner) })
    }

    /// Fallibly open a base snapshot's flat parser export and materialize its builtin JSON and defined modules
    /// with every `Name` id remapped into `names`.
    /// Validates all section/string/name bounds before mutating `names` so returning `None` leaves `names` untouched.
    pub(super) fn try_materialize_remapped(
        path: &Path,
        base_env_names: usize,
        expected_base_fp: [u8; 32],
        names: &mut Names,
    ) -> Option<(serde_json::Value, FxHashMap<String, Module>)> {
        let file = File::open(path).ok()?;
        let mmap = Arc::new(crate::artifact::map_immutable(&file).ok()?);
        let inner = Self::validate(mmap).ok()?;
        let flat = Self { inner: Arc::new(inner) };
        let pre_raw = flat.bytes(SEC_PRE_NAMES);
        if pre_raw.is_empty() {
            return None;
        }
        let (stored_fp, stored_base_len, mid_delta): ([u8; 32], u32, NameDelta) =
            bincode::deserialize(pre_raw).ok()?;
        if stored_base_len as usize != base_env_names
            || stored_fp != expected_base_fp
            || names.prefix_fingerprint(base_env_names) != Some(expected_base_fp)
        {
            return None;
        }
        let export_delta: NameDelta = bincode::deserialize(flat.bytes(SEC_NAMES)).ok()?;
        let orig_first = base_env_names.checked_add(mid_delta.len())?;
        let orig_total = orig_first.checked_add(export_delta.len())?;
        if !mid_delta.prefixes_valid(base_env_names) || !export_delta.prefixes_valid(orig_first) {
            return None;
        }
        let builtin_raw = flat.bytes(SEC_BUILTIN);
        let builtin: serde_json::Value = if builtin_raw.is_empty() {
            serde_json::Value::Null
        } else {
            serde_json::from_slice(builtin_raw).ok()?
        };
        let strings = flat.bytes(SEC_STRINGS);
        let mods = flat.mods();
        let imports_all = flat.imports_all();
        let entries_all = flat.entries_all();
        let valid_str = |off: u32, len: u32| -> bool {
            let Some(end) = (off as usize).checked_add(len as usize) else { return false };
            strings.get(off as usize..end).is_some_and(|b| std::str::from_utf8(b).is_ok())
        };
        for m in mods {
            if !valid_str(m.name_off, m.name_len) {
                return None;
            }
            let imp_end = (m.imp_start as usize).checked_add(m.imp_len as usize)?;
            if imp_end > imports_all.len() {
                return None;
            }
            for imp in &imports_all[m.imp_start as usize..imp_end] {
                if (imp.target as usize) >= mods.len() {
                    return None;
                }
            }
            let ent_end = (m.ent_start as usize).checked_add(m.ent_len as usize)?;
            if ent_end > entries_all.len() {
                return None;
            }
            for &e in &entries_all[m.ent_start as usize..ent_end] {
                if e.scoped != u32::MAX && (e.scoped as usize) >= orig_total {
                    return None;
                }
                match e.tag {
                    ENT_TOKEN => {
                        if !valid_str(e.a, e.b) {
                            return None;
                        }
                    }
                    ENT_KIND => {
                        if (e.a as usize) >= orig_total {
                            return None;
                        }
                    }
                    ENT_CATEGORY => {
                        if (e.a as usize) >= orig_total
                            || (e.b as usize) >= orig_total
                            || behavior_from_u8(e.behavior).is_none()
                        {
                            return None;
                        }
                    }
                    ENT_PARSER => {
                        if (e.a as usize) >= orig_total || (e.b as usize) >= orig_total {
                            return None;
                        }
                    }
                    _ => return None,
                }
            }
        }
        // All bounds validated; safe to intern and remap names.
        let mid_remap = mid_delta.remap_from(base_env_names, base_env_names, &[], names)?;
        let delta_remap = export_delta.remap_from(orig_first, base_env_names, &mid_remap, names)?;
        let remap = |n: Name| -> Name {
            let id = n.0 as usize;
            if id < base_env_names {
                n
            } else if id < orig_first {
                mid_remap[id - base_env_names]
            } else {
                delta_remap[id - orig_first]
            }
        };
        let mut out: FxHashMap<String, Module> = FxHashMap::with_capacity_and_hasher(mods.len(), Default::default());
        for i in 0..mods.len() {
            if !flat.mod_defined(i) {
                continue;
            }
            let imports = flat
                .mod_imports(i)
                .iter()
                .map(|imp| Import {
                    module: flat.mod_name(imp.target as usize).to_owned(),
                    exported: imp.exported(),
                    all: imp.all(),
                })
                .collect();
            let entries = flat
                .mod_entries(i)
                .iter()
                .map(|&e| {
                    let (ns, view) = flat.decode_entry(e);
                    let ns = ns.map(remap);
                    let entry = match view {
                        EntryView::Token(s) => Entry::Token(s.into()),
                        EntryView::Kind(k) => Entry::Kind(remap(k)),
                        EntryView::Category { cat, decl, behavior } => {
                            Entry::Category { cat: remap(cat), decl: remap(decl), behavior }
                        }
                        EntryView::Parser { cat, decl, prio } => {
                            Entry::Parser { cat: remap(cat), decl: remap(decl), prio }
                        }
                    };
                    (ns, entry)
                })
                .collect();
            out.insert(flat.mod_name(i).to_owned(), Module { imports, entries });
        }
        Some((builtin, out))
    }

    fn validate(mmap: Arc<memmap2::Mmap>) -> Result<FlatExportInner, String> {
        let hdr_sz = std::mem::size_of::<Header>();
        if mmap.len() < hdr_sz {
            return Err("truncated header".into());
        }
        let hdr: Header = *bytemuck::from_bytes(&mmap[..hdr_sz]);
        if hdr.magic != MAGIC {
            return Err("bad magic".into());
        }
        if hdr.version != VERSION {
            return Err(format!("unsupported version {}", hdr.version));
        }
        let sections = [
            check_section::<u8>(mmap.len(), hdr.sections[SEC_NAMES])?,
            check_section::<u8>(mmap.len(), hdr.sections[SEC_BUILTIN])?,
            check_section::<u8>(mmap.len(), hdr.sections[SEC_STRINGS])?,
            check_section::<FlatMod>(mmap.len(), hdr.sections[SEC_MODS])?,
            check_section::<u32>(mmap.len(), hdr.sections[SEC_MOD_TABLE])?,
            check_section::<FlatImport>(mmap.len(), hdr.sections[SEC_IMPORTS])?,
            check_section::<u32>(mmap.len(), hdr.sections[SEC_GCATS])?,
            check_section::<FlatEntry>(mmap.len(), hdr.sections[SEC_ENTRIES])?,
            check_section::<u8>(mmap.len(), hdr.sections[SEC_PRE_NAMES])?,
        ];
        let mod_count = sections[SEC_MODS][1] / std::mem::size_of::<FlatMod>();
        let table_len = sections[SEC_MOD_TABLE][1] / std::mem::size_of::<u32>();
        if mod_count == 0 {
            if table_len != 0 || hdr.mod_table_mask != 0 {
                return Err("non-empty table for empty mods".into());
            }
        } else if !table_len.is_power_of_two() || table_len <= mod_count || hdr.mod_table_mask as usize != table_len - 1 {
            return Err("invalid mod hash table".into());
        }
        Ok(FlatExportInner { mmap, mod_table_mask: hdr.mod_table_mask, sections })
    }
}

struct StrPool {
    bytes: Vec<u8>,
    index: FxHashMap<String, (u32, u32)>,
}

impl StrPool {
    fn new() -> Self {
        Self { bytes: Vec::new(), index: FxHashMap::default() }
    }
    fn intern(&mut self, s: &str) -> (u32, u32) {
        if let Some(&pair) = self.index.get(s) {
            return pair;
        }
        let off = u32::try_from(self.bytes.len()).expect("string pool overflow");
        let len = u32::try_from(s.len()).expect("string length overflow");
        self.bytes.extend_from_slice(s.as_bytes());
        self.index.insert(s.to_owned(), (off, len));
        (off, len)
    }
}

fn push_section(out: &mut Vec<u8>, data: &[u8]) -> [u64; 2] {
    let pad = (8 - (out.len() % 8)) % 8;
    out.resize(out.len() + pad, 0);
    let off = out.len() as u64;
    out.extend_from_slice(data);
    [off, data.len() as u64]
}

/// Serialize `export` (plus `names` delta from `first_name`) into an immutable flat binary file
/// at `path`, then memory-map and return the [`FlatExport`] backing.
pub(super) fn write_export(
    path: &Path,
    names: &Names,
    first_name: usize,
    builtin: &serde_json::Value,
    modules: &FxHashMap<String, Module>,
) -> FlatExport {
    write_export_with(path, names, first_name, builtin, modules, || {})
}

fn write_export_with(
    path: &Path,
    names: &Names,
    first_name: usize,
    builtin: &serde_json::Value,
    modules: &FxHashMap<String, Module>,
    after_rename: impl FnOnce(),
) -> FlatExport {
    let mut mod_names: Vec<&String> = modules.keys().collect();
    mod_names.sort_unstable();

    let mut ids: FxHashMap<String, u32> = FxHashMap::with_capacity_and_hasher(modules.len(), Default::default());
    let mut ordered_names: Vec<String> = Vec::with_capacity(modules.len());
    for name in &mod_names {
        let id = ordered_names.len() as u32;
        ordered_names.push((*name).clone());
        ids.insert((*name).clone(), id);
    }
    // Also intern any ghost import targets not present in `modules` so every `FlatImport.target` is valid.
    for name in &mod_names {
        for imp in &modules[*name].imports {
            if !ids.contains_key(&imp.module) {
                let id = ordered_names.len() as u32;
                ordered_names.push(imp.module.clone());
                ids.insert(imp.module.clone(), id);
            }
        }
    }

    let mut strs = StrPool::new();
    let mut flat_mods = Vec::with_capacity(ordered_names.len());
    let mut flat_imports = Vec::new();
    let mut flat_gcats = Vec::new();
    let mut flat_entries = Vec::new();

    for name in &ordered_names {
        let (name_off, name_len) = strs.intern(name);
        let imp_start = flat_imports.len() as u32;
        let ent_start = flat_entries.len() as u32;
        let gcat_start = flat_gcats.len() as u32;
        let mut flags = 0u32;
        if let Some(m) = modules.get(name) {
            flags |= MOD_FLAG_DEFINED;
            for imp in &m.imports {
                let target = ids[&imp.module];
                let mut iflags = 0u8;
                if imp.exported {
                    iflags |= IMP_FLAG_EXPORTED;
                }
                if imp.all {
                    iflags |= IMP_FLAG_ALL;
                }
                flat_imports.push(FlatImport { target, flags: iflags, _pad: [0; 3] });
            }
            for (ns, e) in &m.entries {
                if ns.is_none()
                    && let Entry::Category { cat, .. } = e
                {
                    flat_gcats.push(cat.0);
                }
                let scoped = ns.map_or(u32::MAX, |n| n.0);
                let fe = match e {
                    Entry::Token(t) => {
                        let (a, b) = strs.intern(t.as_str());
                        FlatEntry { scoped, tag: ENT_TOKEN, behavior: 0, _pad: 0, a, b, c: 0 }
                    }
                    Entry::Kind(k) => FlatEntry { scoped, tag: ENT_KIND, behavior: 0, _pad: 0, a: k.0, b: 0, c: 0 },
                    Entry::Category { cat, decl, behavior } => FlatEntry {
                        scoped,
                        tag: ENT_CATEGORY,
                        behavior: behavior_to_u8(*behavior),
                        _pad: 0,
                        a: cat.0,
                        b: decl.0,
                        c: 0,
                    },
                    Entry::Parser { cat, decl, prio } => FlatEntry {
                        scoped,
                        tag: ENT_PARSER,
                        behavior: 0,
                        _pad: 0,
                        a: cat.0,
                        b: decl.0,
                        c: *prio,
                    },
                };
                flat_entries.push(fe);
            }
        }
        flat_mods.push(FlatMod {
            name_off,
            name_len,
            imp_start,
            imp_len: flat_imports.len() as u32 - imp_start,
            ent_start,
            ent_len: flat_entries.len() as u32 - ent_start,
            gcat_start,
            gcat_len: flat_gcats.len() as u32 - gcat_start,
            flags,
            _pad: 0,
        });
    }

    let (mod_table, mod_table_mask) = if ordered_names.is_empty() {
        (Vec::new(), 0u32)
    } else {
        let cap = (ordered_names.len() * 2).next_power_of_two().max(4);
        let mask = cap - 1;
        let mut table = vec![u32::MAX; cap];
        for (i, name) in ordered_names.iter().enumerate() {
            let mut slot = fnv_str(name) as usize & mask;
            while table[slot] != u32::MAX {
                slot = (slot + 1) & mask;
            }
            table[slot] = i as u32;
        }
        (table, mask as u32)
    };

    let delta_bytes = bincode::serialize(&NameDelta::capture(names, first_name)).expect("serialize export NameDelta");
    let base_len = names.base_len();
    let pre_names_bytes = if first_name >= base_len && first_name <= names.len() {
        let base_fp = names.prefix_fingerprint(base_len).expect("base prefix fingerprint");
        let pre = NameDelta::capture_range(names, base_len, first_name);
        bincode::serialize(&(base_fp, base_len as u32, pre)).expect("serialize pre-names")
    } else {
        Vec::new()
    };
    let builtin_bytes = serde_json::to_vec(builtin).expect("serialize builtin json");

    let hdr_sz = std::mem::size_of::<Header>();
    let mut out = vec![0u8; hdr_sz];
    let mut sections = [[0u64; 2]; NUM_SECTIONS];
    sections[SEC_NAMES] = push_section(&mut out, &delta_bytes);
    sections[SEC_BUILTIN] = push_section(&mut out, &builtin_bytes);
    sections[SEC_STRINGS] = push_section(&mut out, &strs.bytes);
    sections[SEC_MODS] = push_section(&mut out, bytemuck::cast_slice(&flat_mods));
    sections[SEC_MOD_TABLE] = push_section(&mut out, bytemuck::cast_slice(&mod_table));
    sections[SEC_IMPORTS] = push_section(&mut out, bytemuck::cast_slice(&flat_imports));
    sections[SEC_GCATS] = push_section(&mut out, bytemuck::cast_slice(&flat_gcats));
    sections[SEC_ENTRIES] = push_section(&mut out, bytemuck::cast_slice(&flat_entries));
    sections[SEC_PRE_NAMES] = push_section(&mut out, &pre_names_bytes);

    let hdr = Header { magic: MAGIC, version: VERSION, mod_table_mask, sections };
    out[..hdr_sz].copy_from_slice(bytemuck::bytes_of(&hdr));
    let file = crate::env::replace_with(path, |f| {
        use std::io::Write;
        f.write_all(&out)?;
        f.try_clone()
    })
    .expect("save flat parser export");
    after_rename();

    let mmap = Arc::new(crate::artifact::map_immutable(&file).unwrap_or_else(|e| panic!("{}: {e}", path.display())));
    let inner = FlatExport::validate(mmap).expect("valid written flat export");
    FlatExport { inner: Arc::new(inner) }
}

// leap-elab's tests of this file build their own stores; they wait for a port.
#[cfg(any())]
mod tests {
    use super::*;

    #[test]
    fn write_export_maps_own_inode_when_overwritten_after_rename() {
        let path = std::env::temp_dir().join(format!("leap-flat-export-race-{}", std::process::id()));
        let _ = std::fs::remove_file(&path);

        let names = Names::new();
        let first = names.len();
        let mut mods_a = FxHashMap::default();
        mods_a.insert(
            "ModA".to_owned(),
            Module {
                imports: Vec::new(),
                entries: vec![(None, Entry::Token("tokA".into()))],
            },
        );
        let mut mods_b = FxHashMap::default();
        mods_b.insert(
            "ModB".to_owned(),
            Module {
                imports: Vec::new(),
                entries: vec![(None, Entry::Token("tokB".into()))],
            },
        );
        let builtin = serde_json::json!({"tokens": []});

        let flat_a = write_export_with(&path, &names, first, &builtin, &mods_a, || {
            let _ = write_export(&path, &names, first, &builtin, &mods_b);
        });

        // Writer A maps its own published inode, not B's replacement.
        assert!(flat_a.lookup("ModA").is_some());
        assert!(flat_a.lookup("ModB").is_none());
        let idx_a = flat_a.lookup("ModA").unwrap();
        let entries_a = flat_a.mod_entries(idx_a);
        assert_eq!(entries_a.len(), 1);
        assert!(matches!(flat_a.decode_entry(entries_a[0]).1, EntryView::Token("tokA")));

        // A fresh reader at `path` sees B, the last complete publication.
        let mut fresh_names = Names::new();
        let flat_reader = FlatExport::open(&path, &mut fresh_names).expect("open latest export");
        assert!(flat_reader.lookup("ModA").is_none());
        assert!(flat_reader.lookup("ModB").is_some());
        let idx_b = flat_reader.lookup("ModB").unwrap();
        let entries_b = flat_reader.mod_entries(idx_b);
        assert_eq!(entries_b.len(), 1);
        assert!(matches!(flat_reader.decode_entry(entries_b[0]).1, EntryView::Token("tokB")));

        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn try_materialize_remapped_remaps_names_and_validates_bounds_before_mutating() {
        let dir = std::env::temp_dir().join(format!("leap-flat-export-remap-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("base.bin");

        let mut base_names_init = Names::new();
        let base_cat = base_names_init.of("Base.Cat");
        let base_env_names = base_names_init.len();
        base_names_init.save(&dir).unwrap();
        let mut base_names = Names::try_open_base(&dir).unwrap();
        let base_fp = base_names.prefix_fingerprint(base_env_names).unwrap();

        let mid_ns = base_names.of("Mid.Ns");
        let first_export = base_names.len();
        let exp_decl = base_names.str(mid_ns, "MyParser");
        let exp_kind = base_names.of("Export.Kind");

        let mut mods = FxHashMap::default();
        mods.insert(
            "BaseMod".to_owned(),
            Module {
                imports: Vec::new(),
                entries: vec![
                    (None, Entry::Token("tok".into())),
                    (Some(mid_ns), Entry::Kind(exp_kind)),
                    (None, Entry::Category { cat: base_cat, decl: exp_decl, behavior: Behavior::Symbol }),
                    (Some(mid_ns), Entry::Parser { cat: base_cat, decl: exp_decl, prio: 42 }),
                ],
            },
        );
        let builtin = serde_json::json!({"tokens": ["x"]});
        let _flat = write_export(&path, &base_names, first_export, &builtin, &mods);

        // Extend base names with unrelated workspace names BEFORE remapping.
        let mut ext_names = Names::try_open_base(&dir).unwrap();
        let _ws = ext_names.of("Workspace.InsertedBefore");
        let (got_builtin, got_mods) =
            FlatExport::try_materialize_remapped(&path, base_env_names, base_fp, &mut ext_names)
                .expect("remap flat export");
        assert_eq!(got_builtin, builtin);
        let bm = &got_mods["BaseMod"];
        assert_eq!(bm.entries.len(), 4);
        assert!(matches!(&bm.entries[0], (None, Entry::Token(t)) if &**t == "tok"));
        let (Some(ns1), Entry::Kind(k1)) = &bm.entries[1] else { panic!("expected Kind") };
        assert_eq!(ext_names.display(*ns1), "Mid.Ns");
        assert_eq!(ext_names.display(*k1), "Export.Kind");
        let (None, Entry::Category { cat, decl, behavior }) = &bm.entries[2] else { panic!("expected Category") };
        assert_eq!(ext_names.display(*cat), "Base.Cat");
        assert_eq!(ext_names.display(*decl), "Mid.Ns.MyParser");
        assert_eq!(*behavior, Behavior::Symbol);
        let (Some(ns3), Entry::Parser { cat, decl, prio }) = &bm.entries[3] else { panic!("expected Parser") };
        assert_eq!(ext_names.display(*ns3), "Mid.Ns");
        assert_eq!(ext_names.display(*cat), "Base.Cat");
        assert_eq!(ext_names.display(*decl), "Mid.Ns.MyParser");
        assert_eq!(*prio, 42);

        // Wrong base_env_names or mismatched base fingerprint (same length, different components)
        // must fail cleanly without mutating names.
        let mut clean_names = Names::try_open_base(&dir).unwrap();
        let len_before = clean_names.len();
        assert!(FlatExport::try_materialize_remapped(&path, 1, base_fp, &mut clean_names).is_none());
        assert!(FlatExport::try_materialize_remapped(&path, base_env_names, [0x99u8; 32], &mut clean_names).is_none());
        assert_eq!(clean_names.len(), len_before, "failed validation must not mutate names");

        let mut alt_names = Names::new();
        let _ = alt_names.of("Other.Cat");
        assert_eq!(alt_names.len(), base_env_names);
        assert!(FlatExport::try_materialize_remapped(&path, base_env_names, base_fp, &mut alt_names).is_none());
        assert_eq!(alt_names.len(), base_env_names, "mismatched target base names must not mutate names");

        let _ = std::fs::remove_dir_all(&dir);
    }
}
