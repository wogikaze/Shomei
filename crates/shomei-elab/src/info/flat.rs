//! Immutable memory-mapped backing for [`super::Info`] (`elab.bin`), paired with thin copy-on-write overlays.
#![forbid(unsafe_code)]

use std::io::Write;
use std::path::Path;
use std::sync::Arc;

use rustc_hash::{FxBuildHasher, FxHashMap};

use super::{
    Added, AltInfo, ClassInfo, CoeKind, CongrArgKind, CongrThm, ExtEntry, FieldInfo, Info, InstEntry, MatcherInfo,
    NO_LINK, ParentInfo, ProjInfo, Red, RedExtra, RedIndex, Reducibility, SimprocEntry, LibEntry, SparseCasesOnInfo, StructInfo,
    UnificationHints,
};
use crate::expr::BI;
use crate::meta::discr::{Key, KeyRec};
use crate::name::{Name, NameSet};
use crate::shared::{AppendVec, LayeredMap, Shared};

type SharedMap<K, V> = im::HashMap<K, V, FxBuildHasher>;

const NUM_SETS: usize = 12;
const NUM_MAPS: usize = 9;
const NUM_SECTIONS: usize = 29;

pub(super) const SET_AUX_RECURSORS: usize = 0;
pub(super) const SET_NO_CONFUSION: usize = 1;
pub(super) const SET_ELAB_AS_ELIM: usize = 2;
pub(super) const SET_ELAB_WITHOUT_EXPECTED_TYPE: usize = 3;
pub(super) const SET_COE_DECLS: usize = 4;
pub(super) const SET_PROTECTED: usize = 5;
pub(super) const SET_DEFEQ: usize = 6;
pub(super) const SET_BACKWARD_DEFEQ: usize = 7;
pub(super) const SET_WF_REC: usize = 8;
pub(super) const SET_PARTIAL_FIXPOINT: usize = 9;
pub(super) const SET_RECURSIVE: usize = 10;
pub(super) const SET_NAMESPACES: usize = 11;

const MAP_CLASSES: usize = 0;
const MAP_PROJECTIONS: usize = 1;
const MAP_MATCHERS: usize = 2;
const MAP_STRUCTURES: usize = 3;
const MAP_SPARSE_CASES: usize = 4;
const MAP_CONGR_KINDS: usize = 5;
const MAP_STRUCTURAL_REC: usize = 6;
const MAP_AUX_PARENT_PROJ: usize = 7;
const MAP_NO_INDEX: usize = 8;

const SEC_SET_DESCS: usize = 0;
const SEC_SET_BITS: usize = 1;
const SEC_SET_SORTED: usize = 2;
const SEC_MAP_DESCS: usize = 3;
const SEC_MAP_TABLES: usize = 4;
const SEC_MAP_BITS: usize = 5;
const SEC_U32_POOL: usize = 6;
const SEC_NAME_POOL: usize = 7;
const SEC_CLASSES: usize = 8;
const SEC_PROJECTIONS: usize = 9;
const SEC_MATCHERS: usize = 10;
const SEC_ALT_INFOS: usize = 11;
const SEC_OVERLAPS: usize = 12;
const SEC_STRUCTURES: usize = 13;
const SEC_FIELDS: usize = 14;
const SEC_PARENTS: usize = 15;
const SEC_SPARSE_CASES: usize = 16;
const SEC_CONGR_KINDS: usize = 17;
const SEC_CONGR_KIND_BYTES: usize = 18;
const SEC_STRUCTURAL_REC: usize = 19;
const SEC_AUX_PARENT_PROJ: usize = 20;
const SEC_NO_INDEX: usize = 21;
const SEC_NO_INDEX_LISTS: usize = 22;
const SEC_NO_INDEX_KEYS: usize = 23;
const SEC_INSTANCES: usize = 24;
const SEC_SOURCE_ORDER: usize = 25;
const SEC_ADDED_RECS: usize = 26;
const SEC_ADDED_PAYLOAD: usize = 27;
const SEC_AUX_INDEXES: usize = 28;

// Sub-header inside SEC_AUX_INDEXES for RedIndex, DepSources, NamespaceIndex, and Tail bincode blob.
const AUX_SUB_SECTIONS: usize = 10;
const AUX_RED_TABLE: usize = 0;
const AUX_RED_HEADS: usize = 1;
const AUX_RED_LINKS: usize = 2;
const AUX_DEP_SOURCES: usize = 3;
const AUX_DEP_RUNS: usize = 4;
const AUX_NS_TABLE: usize = 5;
const AUX_NS_HEADS: usize = 6;
const AUX_NS_LINKS: usize = 7;
const AUX_TAIL: usize = 8;
const AUX_RED_BITS: usize = 9;

const SET_EMPTY: u32 = 0;
const SET_BITS: u32 = 1;
const SET_SORTED: u32 = 2;

const ADDED_RED: u32 = 0;
const ADDED_SCOPED_RED: u32 = 1;
const ADDED_MATCH_PATTERN: u32 = 2;
const ADDED_COE: u32 = 3;
const ADDED_ALIAS: u32 = 4;
const ADDED_NAMESPACE: u32 = 5;
const ADDED_PAYLOAD: u32 = 6;

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct SetDesc {
    kind: u32,
    len: u32,
    start: u32,
    count: u32,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct MapDesc {
    table_start: u32,
    table_len: u32,
    bits_start: u32,
    bits_len: u32,
    recs_start: u32,
    recs_len: u32,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct ClassRec {
    key: u32,
    out_start: u32,
    out_len: u32,
    level_start: u32,
    level_len: u32,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct ProjRec {
    key: u32,
    ctor: u32,
    nparams: u32,
    i: u32,
    from_class: u32,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct MatcherRec {
    key: u32,
    num_params: u32,
    num_discrs: u32,
    uelim_pos: u32,
    alt_num_params: [u32; 2],
    alt_infos: [u32; 2],
    discr_hnames: [u32; 2],
    overlaps: [u32; 2],
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub struct AltInfoRec {
    pub num_fields: u32,
    pub num_overlaps: u32,
    pub has_unit_thunk: u32,
}

impl AltInfoRec {
    #[inline]
    pub fn to_alt_info(self) -> AltInfo {
        AltInfo {
            num_fields: self.num_fields,
            num_overlaps: self.num_overlaps,
            has_unit_thunk: self.has_unit_thunk != 0,
        }
    }
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct OverlapRec {
    alt: u32,
    start: u32,
    len: u32,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct StructRec {
    key: u32,
    field_names: [u32; 2],
    fields: [u32; 2],
    parents: [u32; 2],
    res_order: [u32; 2],
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub struct FieldRec {
    name: u32,
    proj_fn: u32,
    subobject: u32,
    bi: u32,
}

impl FieldRec {
    #[inline]
    fn to_field_info(self) -> FieldInfo {
        FieldInfo {
            name: Name(self.name),
            proj_fn: Name(self.proj_fn),
            subobject: (self.subobject != u32::MAX).then_some(Name(self.subobject)),
            bi: match self.bi {
                1 => BI::Implicit,
                2 => BI::StrictImplicit,
                3 => BI::Inst,
                _ => BI::Default,
            },
        }
    }
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub struct ParentRec {
    struct_name: u32,
    proj_fn: u32,
    subobject: u32,
}

impl ParentRec {
    #[inline]
    fn to_parent_info(self) -> ParentInfo {
        ParentInfo {
            struct_name: Name(self.struct_name),
            subobject: self.subobject != 0,
            proj_fn: Name(self.proj_fn),
        }
    }
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct SparseCasesRec {
    key: u32,
    ind: u32,
    major_pos: u32,
    arity: u32,
    ctors_start: u32,
    ctors_len: u32,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct CongrKindsRec {
    key: u32,
    start: u32,
    len: u32,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct U32MapRec {
    key: u32,
    val: u32,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct AuxParentRec {
    key: u32,
    nparams: u32,
    from_class: u32,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct NoIndexRec {
    name: u32,
    inv: u32,
    lists_start: u32,
    lists_len: u32,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct RangeRec {
    start: u32,
    len: u32,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct InstRec {
    name: u32,
    class: u32,
    prio: u32,
    synth_start: u32,
    synth_len: u32,
    scope: u32,
    module: u32,
}

// Section byte lengths fit in u32, so a count of u32s has a spare high bit.
// When set, the span starts with the priority's words and prio gives their count.
const WIDE_PRIORITY: u32 = 1 << 31;

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct AddedRec {
    module: u32,
    tag_and_flags: u32,
    a: u32,
    b: u32,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct RedHeadRec {
    name: u32,
    link: u32,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct RedLinkRec {
    source: u32,
    red: u32,
    prev: u32,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub(super) struct DepSourceRec {
    pub(super) module: u32,
    pub(super) pos: u32,
    pub(super) added_runs_start: u32,
    pub(super) added_runs_len: u32,
    pub(super) added_count: u32,
    pub(super) inst_runs_start: u32,
    pub(super) inst_runs_len: u32,
    pub(super) inst_count: u32,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub(super) struct RunRec {
    pub(super) start: u32,
    pub(super) len: u32,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct NsHeadRec {
    name: u32,
    link: u32,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct NsLinkRec {
    module: u32,
    prev: u32,
}

#[derive(serde::Serialize, serde::Deserialize)]
struct InfoTail {
    big_lits: Shared<FxHashMap<num_bigint::BigUint, u32>>,
    simprocs: Shared<Vec<SimprocEntry>>,
    lib_entries: Shared<Vec<LibEntry>>,
    grind: Shared<super::grind::GrindLog>,
    fun_inds: Shared<super::FunInds>,
    instance_records: usize,
    default_instance_records: usize,
    inst_keys: LayeredMap<u32, Box<[Key]>>,
    indirect_mod_uses: LayeredMap<(u32, Name, String), ()>,
    extra_mod_uses: LayeredMap<(u32, Name, bool, bool), ()>,
    red_entries: SharedMap<Name, Option<Red>>,
    red_extra: im::Vector<RedExtra>,
    scoped_instances: SharedMap<Name, im::Vector<u32>>,
    default_instances: SharedMap<Name, Vec<(Name, u32, u32)>>,
    match_patterns: NameSet,
    coes: SharedMap<Name, super::CoeInfo>,
    aliases: SharedMap<Name, Vec<(Name, u32)>>,
    custom_eliminators: SharedMap<(bool, Vec<Name>), Vec<(u32, Name)>>,
    ext_theorems: im::Vector<(ExtEntry, u32)>,
    refl_lemmas: im::Vector<(Name, Vec<Key>, u32)>,
    monotone_lemmas: im::Vector<(Name, Vec<Key>, u32)>,
    unification_hints: UnificationHints,
    congr_thms: SharedMap<Name, Vec<(CongrThm, u32)>>,
}

#[inline(always)]
fn name_hash(n: u32) -> usize {
    (n.wrapping_mul(0x9e37_79b9)) as usize
}

#[inline(always)]
fn name_bloom(n: Name) -> u64 {
    let x = n.0.wrapping_mul(0x9e37_79b9);
    (1u64 << (x & 63)) | (1u64 << ((x >> 6) & 63))
}

#[inline(always)]
fn no_index_hash(name: u32, inv: u32) -> usize {
    (name.wrapping_mul(0x9e37_79b9) ^ inv.wrapping_mul(0x85eb_ca6b)) as usize
}

#[inline(always)]
fn no_index_bloom(key: (Name, bool)) -> u64 {
    let x = key.0.0.wrapping_mul(0x9e37_79b9) ^ (key.1 as u32).wrapping_mul(0x85eb_ca6b);
    (1u64 << (x & 63)) | (1u64 << ((x >> 6) & 63))
}

#[inline(always)]
fn bit_has_bytes(bits: &[u8], n: Name) -> bool {
    let idx = n.0 as usize;
    let b = idx >> 3;
    b < bits.len() && (bits[b] & (1u8 << (idx & 7))) != 0
}

#[inline]
fn red_to_u32(r: Red) -> u32 {
    match r {
        Red::Reducible => 0,
        Red::Semireducible => 1,
        Red::Irreducible => 2,
        Red::ImplicitReducible => 3,
        Red::InstanceReducible => 4,
    }
}

#[inline]
fn red_from_u32(v: u32) -> Red {
    match v {
        0 => Red::Reducible,
        1 => Red::Semireducible,
        2 => Red::Irreducible,
        3 => Red::ImplicitReducible,
        4 => Red::InstanceReducible,
        _ => panic!("invalid Red tag {v}"),
    }
}

#[inline]
fn congr_arg_to_u8(k: CongrArgKind) -> u8 {
    match k {
        CongrArgKind::Fixed => 0,
        CongrArgKind::FixedNoParam => 1,
        CongrArgKind::Eq => 2,
        CongrArgKind::Cast => 3,
        CongrArgKind::HEq => 4,
        CongrArgKind::SubsingletonInst => 5,
    }
}

#[inline]
fn congr_arg_from_u8(v: u8) -> CongrArgKind {
    match v {
        0 => CongrArgKind::Fixed,
        1 => CongrArgKind::FixedNoParam,
        2 => CongrArgKind::Eq,
        3 => CongrArgKind::Cast,
        4 => CongrArgKind::HEq,
        5 => CongrArgKind::SubsingletonInst,
        _ => panic!("invalid CongrArgKind tag {v}"),
    }
}

#[inline]
fn coe_kind_to_u32(k: CoeKind) -> u32 {
    match k {
        CoeKind::Coe => 0,
        CoeKind::CoeFun => 1,
        CoeKind::CoeSort => 2,
    }
}

#[inline]
fn coe_kind_from_u32(v: u32) -> CoeKind {
    match v {
        0 => CoeKind::Coe,
        1 => CoeKind::CoeFun,
        2 => CoeKind::CoeSort,
        _ => panic!("invalid CoeKind tag {v}"),
    }
}

#[derive(Clone, Copy)]
struct FlatSet {
    kind: u8,
    len: u32,
    off: usize,
    byte_len: usize,
}

#[derive(Clone, Copy)]
struct FlatMap {
    recs_len: usize,
    bits_off: usize,
    bits_byte_len: usize,
    table_off: usize,
    table_byte_len: usize,
}

/// Immutable mapped `elab.bin` backing shared across [`Info`] clones, views, and forked lanes.
pub(super) struct FlatInfoInner {
    backing: Arc<memmap2::Mmap>,
    ranges: [(usize, usize); NUM_SECTIONS],
    aux_ranges: [(usize, usize); AUX_SUB_SECTIONS],
    sets: [FlatSet; NUM_SETS],
    maps: [FlatMap; NUM_MAPS],
    red_bits: (usize, usize),
}

#[derive(Clone)]
pub(super) struct FlatInfo(pub(super) Arc<FlatInfoInner>);

impl FlatInfo {
    pub(super) fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }

    #[inline(always)]
    fn raw(&self, sec: usize) -> &[u8] {
        let (off, len) = self.0.ranges[sec];
        &self.0.backing[off..off + len]
    }

    #[inline(always)]
    fn aux_raw(&self, sub: usize) -> &[u8] {
        let (off, len) = self.0.aux_ranges[sub];
        &self.0.backing[off..off + len]
    }

    #[inline(always)]
    fn slice<T: bytemuck::Pod>(&self, sec: usize) -> &[T] {
        bytemuck::cast_slice(self.raw(sec))
    }

    #[inline(always)]
    fn aux_slice<T: bytemuck::Pod>(&self, sub: usize) -> &[T] {
        bytemuck::cast_slice(self.aux_raw(sub))
    }

    #[inline(always)]
    fn map_len(&self, map_idx: usize) -> usize {
        self.0.maps[map_idx].recs_len
    }

    #[inline(always)]
    fn set_len(&self, set_idx: usize) -> usize {
        self.0.sets[set_idx].len as usize
    }

    #[inline(always)]
    fn set_contains(&self, set_idx: usize, key: Name) -> bool {
        let s = self.0.sets[set_idx];
        if s.kind == SET_BITS as u8 {
            bit_has_bytes(&self.0.backing[s.off..s.off + s.byte_len], key)
        } else {
            bytemuck::cast_slice::<u8, Name>(&self.0.backing[s.off..s.off + s.byte_len])
                .binary_search(&key)
                .is_ok()
        }
    }

    fn set_iter(&self, set_idx: usize) -> Vec<Name> {
        let s = self.0.sets[set_idx];
        if s.len == 0 {
            return Vec::new();
        }
        if s.kind == SET_BITS as u8 {
            let words: &[u64] = bytemuck::cast_slice(&self.0.backing[s.off..s.off + s.byte_len]);
            let mut out = Vec::with_capacity(s.len as usize);
            for (wi, &w) in words.iter().enumerate() {
                let mut x = w;
                let base = (wi as u32) << 6;
                while x != 0 {
                    let bit = x.trailing_zeros();
                    out.push(Name(base | bit));
                    x &= x - 1;
                }
            }
            out
        } else {
            bytemuck::cast_slice::<u8, Name>(&self.0.backing[s.off..s.off + s.byte_len]).to_vec()
        }
    }

    pub(super) fn namespaces_set(&self) -> NameSet {
        let s = self.0.sets[SET_NAMESPACES];
        if s.len == 0 {
            NameSet::default()
        } else if s.kind == SET_BITS as u8 {
            NameSet::from_mapped_bits(self.0.backing.clone(), s.off, s.byte_len)
        } else {
            self.set_iter(SET_NAMESPACES).into_iter().collect()
        }
    }

    #[inline(always)]
    fn map_may_contain(&self, map_idx: usize, key: Name) -> bool {
        let m = self.0.maps[map_idx];
        if m.recs_len == 0 {
            return false;
        }
        m.bits_byte_len == 0
            || bit_has_bytes(&self.0.backing[m.bits_off..m.bits_off + m.bits_byte_len], key)
    }

    #[inline(always)]
    fn probe_table_only(&self, m: FlatMap, key: Name, key_of: impl Fn(usize) -> u32) -> Option<usize> {
        let table: &[u32] = bytemuck::cast_slice(&self.0.backing[m.table_off..m.table_off + m.table_byte_len]);
        let mask = table.len() - 1;
        let mut slot = name_hash(key.0) & mask;
        loop {
            let entry = table[slot];
            if entry == 0 {
                return None;
            }
            let idx = (entry - 1) as usize;
            if key_of(idx) == key.0 {
                return Some(idx);
            }
            slot = (slot + 1) & mask;
        }
    }

    #[inline(always)]
    fn map_contains_name<T: bytemuck::Pod>(&self, map_idx: usize, sec: usize, key: Name, key_of: impl Fn(&T) -> u32) -> bool {
        let m = self.0.maps[map_idx];
        if m.recs_len == 0 {
            return false;
        }
        if m.bits_byte_len != 0 {
            return bit_has_bytes(&self.0.backing[m.bits_off..m.bits_off + m.bits_byte_len], key);
        }
        let recs = self.slice::<T>(sec);
        self.probe_table_only(m, key, |i| key_of(&recs[i])).is_some()
    }

    #[inline(always)]
    fn u32_pool(&self, r: [u32; 2]) -> &[u32] {
        if r[1] == 0 {
            return &[];
        }
        let all = self.slice::<u32>(SEC_U32_POOL);
        &all[r[0] as usize..(r[0] + r[1]) as usize]
    }

    #[inline(always)]
    fn name_pool(&self, r: [u32; 2]) -> &[Name] {
        if r[1] == 0 {
            return &[];
        }
        let all = self.slice::<Name>(SEC_NAME_POOL);
        &all[r[0] as usize..(r[0] + r[1]) as usize]
    }

    #[inline(always)]
    fn class_contains(&self, key: Name) -> bool {
        self.map_contains_name::<ClassRec>(MAP_CLASSES, SEC_CLASSES, key, |r| r.key)
    }

    #[inline(always)]
    fn class_get(&self, key: Name) -> Option<ClassRef<'_>> {
        if !self.map_may_contain(MAP_CLASSES, key) {
            return None;
        }
        let recs = self.slice::<ClassRec>(SEC_CLASSES);
        let idx = self.probe_table_only(self.0.maps[MAP_CLASSES], key, |i| recs[i].key)?;
        let r = recs[idx];
        Some(ClassRef {
            out_params: self.u32_pool([r.out_start, r.out_len]),
            out_level_params: self.u32_pool([r.level_start, r.level_len]),
        })
    }

    #[inline(always)]
    fn proj_contains(&self, key: Name) -> bool {
        self.map_contains_name::<ProjRec>(MAP_PROJECTIONS, SEC_PROJECTIONS, key, |r| r.key)
    }

    #[inline(always)]
    fn proj_get(&self, key: Name) -> Option<ProjInfo> {
        if !self.map_may_contain(MAP_PROJECTIONS, key) {
            return None;
        }
        let recs = self.slice::<ProjRec>(SEC_PROJECTIONS);
        let idx = self.probe_table_only(self.0.maps[MAP_PROJECTIONS], key, |i| recs[i].key)?;
        let r = recs[idx];
        Some(ProjInfo { ctor: Name(r.ctor), nparams: r.nparams, i: r.i, from_class: r.from_class != 0 })
    }

    #[inline(always)]
    fn matcher_contains(&self, key: Name) -> bool {
        self.map_contains_name::<MatcherRec>(MAP_MATCHERS, SEC_MATCHERS, key, |r| r.key)
    }

    #[inline(always)]
    fn matcher_get(&self, key: Name) -> Option<MatcherRef<'_>> {
        if !self.map_may_contain(MAP_MATCHERS, key) {
            return None;
        }
        let recs = self.slice::<MatcherRec>(SEC_MATCHERS);
        let idx = self.probe_table_only(self.0.maps[MAP_MATCHERS], key, |i| recs[i].key)?;
        let r = recs[idx];
        let alt_infos = if r.alt_infos[1] == 0 {
            &[]
        } else {
            &self.slice::<AltInfoRec>(SEC_ALT_INFOS)
                [r.alt_infos[0] as usize..(r.alt_infos[0] + r.alt_infos[1]) as usize]
        };
        let overlaps = if r.overlaps[1] == 0 {
            &[]
        } else {
            &self.slice::<OverlapRec>(SEC_OVERLAPS)
                [r.overlaps[0] as usize..(r.overlaps[0] + r.overlaps[1]) as usize]
        };
        Some(MatcherRef {
            num_params: r.num_params,
            num_discrs: r.num_discrs,
            uelim_pos: (r.uelim_pos != u32::MAX).then_some(r.uelim_pos),
            alt_num_params: self.u32_pool(r.alt_num_params),
            inner: MatcherRefInner::Flat {
                alt_infos,
                discr_hnames: self.u32_pool(r.discr_hnames),
                overlaps,
                u32_pool: self.slice::<u32>(SEC_U32_POOL),
            },
        })
    }

    #[inline(always)]
    fn struct_contains(&self, key: Name) -> bool {
        self.map_contains_name::<StructRec>(MAP_STRUCTURES, SEC_STRUCTURES, key, |r| r.key)
    }

    #[inline(always)]
    fn struct_get(&self, key: Name) -> Option<StructRef<'_>> {
        if !self.map_may_contain(MAP_STRUCTURES, key) {
            return None;
        }
        let recs = self.slice::<StructRec>(SEC_STRUCTURES);
        let idx = self.probe_table_only(self.0.maps[MAP_STRUCTURES], key, |i| recs[i].key)?;
        let r = recs[idx];
        let fields = if r.fields[1] == 0 {
            &[]
        } else {
            &self.slice::<FieldRec>(SEC_FIELDS)[r.fields[0] as usize..(r.fields[0] + r.fields[1]) as usize]
        };
        let parents = if r.parents[1] == 0 {
            &[]
        } else {
            &self.slice::<ParentRec>(SEC_PARENTS)[r.parents[0] as usize..(r.parents[0] + r.parents[1]) as usize]
        };
        Some(StructRef {
            field_names: self.name_pool(r.field_names),
            resolution_order: self.name_pool(r.res_order),
            inner: StructRefInner::Flat { fields, parents },
        })
    }

    #[inline(always)]
    fn sparse_cases_contains(&self, key: Name) -> bool {
        self.map_contains_name::<SparseCasesRec>(MAP_SPARSE_CASES, SEC_SPARSE_CASES, key, |r| r.key)
    }

    #[inline(always)]
    fn sparse_cases_get(&self, key: Name) -> Option<SparseCasesOnRef<'_>> {
        if !self.map_may_contain(MAP_SPARSE_CASES, key) {
            return None;
        }
        let recs = self.slice::<SparseCasesRec>(SEC_SPARSE_CASES);
        let idx = self.probe_table_only(self.0.maps[MAP_SPARSE_CASES], key, |i| recs[i].key)?;
        let r = recs[idx];
        Some(SparseCasesOnRef {
            ind: Name(r.ind),
            major_pos: r.major_pos,
            arity: r.arity,
            ctors: self.name_pool([r.ctors_start, r.ctors_len]),
        })
    }

    #[inline(always)]
    fn congr_kinds_contains(&self, key: Name) -> bool {
        self.map_contains_name::<CongrKindsRec>(MAP_CONGR_KINDS, SEC_CONGR_KINDS, key, |r| r.key)
    }

    #[inline(always)]
    fn congr_kinds_get(&self, key: Name) -> Option<Box<[CongrArgKind]>> {
        if !self.map_may_contain(MAP_CONGR_KINDS, key) {
            return None;
        }
        let recs = self.slice::<CongrKindsRec>(SEC_CONGR_KINDS);
        let idx = self.probe_table_only(self.0.maps[MAP_CONGR_KINDS], key, |i| recs[i].key)?;
        let r = recs[idx];
        let bytes = &self.raw(SEC_CONGR_KIND_BYTES)[r.start as usize..(r.start + r.len) as usize];
        Some(bytes.iter().map(|&b| congr_arg_from_u8(b)).collect())
    }

    #[inline(always)]
    fn structural_rec_contains(&self, key: Name) -> bool {
        self.map_contains_name::<U32MapRec>(MAP_STRUCTURAL_REC, SEC_STRUCTURAL_REC, key, |r| r.key)
    }

    #[inline(always)]
    fn structural_rec_get(&self, key: Name) -> Option<u32> {
        if !self.map_may_contain(MAP_STRUCTURAL_REC, key) {
            return None;
        }
        let recs = self.slice::<U32MapRec>(SEC_STRUCTURAL_REC);
        let idx = self.probe_table_only(self.0.maps[MAP_STRUCTURAL_REC], key, |i| recs[i].key)?;
        Some(recs[idx].val)
    }

    #[inline(always)]
    fn aux_parent_proj_contains(&self, key: Name) -> bool {
        self.map_contains_name::<AuxParentRec>(MAP_AUX_PARENT_PROJ, SEC_AUX_PARENT_PROJ, key, |r| r.key)
    }

    #[inline(always)]
    fn aux_parent_proj_get(&self, key: Name) -> Option<(u32, bool)> {
        if !self.map_may_contain(MAP_AUX_PARENT_PROJ, key) {
            return None;
        }
        let recs = self.slice::<AuxParentRec>(SEC_AUX_PARENT_PROJ);
        let idx = self.probe_table_only(self.0.maps[MAP_AUX_PARENT_PROJ], key, |i| recs[i].key)?;
        let r = recs[idx];
        Some((r.nparams, r.from_class != 0))
    }

    #[inline(always)]
    fn no_index_get(&self, key: (Name, bool)) -> Option<Vec<Vec<Key>>> {
        if !self.map_may_contain(MAP_NO_INDEX, key.0) {
            return None;
        }
        let m = self.0.maps[MAP_NO_INDEX];
        let recs = self.slice::<NoIndexRec>(SEC_NO_INDEX);
        let table: &[u32] = bytemuck::cast_slice(&self.0.backing[m.table_off..m.table_off + m.table_byte_len]);
        let mask = table.len() - 1;
        let inv = key.1 as u32;
        let mut slot = no_index_hash(key.0.0, inv) & mask;
        let idx = loop {
            let entry = table[slot];
            if entry == 0 {
                return None;
            }
            let i = (entry - 1) as usize;
            if recs[i].name == key.0.0 && recs[i].inv == inv {
                break i;
            }
            slot = (slot + 1) & mask;
        };
        let r = recs[idx];
        let lists = &self.slice::<RangeRec>(SEC_NO_INDEX_LISTS)
            [r.lists_start as usize..(r.lists_start + r.lists_len) as usize];
        let keys = self.slice::<KeyRec>(SEC_NO_INDEX_KEYS);
        Some(
            lists
                .iter()
                .map(|lr| {
                    keys[lr.start as usize..(lr.start + lr.len) as usize]
                        .iter()
                        .map(|&kr| Key::of_rec(kr))
                        .collect()
                })
                .collect(),
        )
    }

    #[inline]
    pub(super) fn inst_len(&self) -> usize {
        self.slice::<InstRec>(SEC_INSTANCES).len()
    }

    #[inline]
    pub(super) fn inst_get(&self, i: usize) -> Option<InstRef<'_>> {
        let r = self.slice::<InstRec>(SEC_INSTANCES).get(i)?;
        let span = self.u32_pool([r.synth_start, r.synth_len & !WIDE_PRIORITY]);
        let (prio, synth_order) = if r.synth_len & WIDE_PRIORITY == 0 {
            (std::slice::from_ref(&r.prio), span)
        } else {
            span.split_at(r.prio as usize)
        };
        Some(InstRef {
            name: Name(r.name),
            class: Name(r.class),
            prio,
            synth_order,
            scope: (r.scope != u32::MAX).then_some(Name(r.scope)),
            module: r.module,
        })
    }

    #[inline]
    pub(super) fn source_order(&self) -> &[u32] {
        self.slice::<u32>(SEC_SOURCE_ORDER)
    }

    #[inline]
    pub(super) fn added_len(&self) -> usize {
        self.slice::<AddedRec>(SEC_ADDED_RECS).len()
    }

    #[inline]
    pub(super) fn added_get(&self, i: usize) -> (u32, Added) {
        let r = self.slice::<AddedRec>(SEC_ADDED_RECS)[i];
        let tag = r.tag_and_flags & 0xff;
        let flags = (r.tag_and_flags >> 8) & 0xff;
        let added = match tag {
            ADDED_RED => Added::Red(Name(r.a), red_from_u32(flags)),
            ADDED_SCOPED_RED => Added::ScopedRed { name: Name(r.a), status: red_from_u32(flags), scope: Name(r.b) },
            ADDED_MATCH_PATTERN => Added::MatchPattern(Name(r.a)),
            ADDED_COE => Added::Coe {
                name: Name(r.a),
                kind: coe_kind_from_u32(flags),
                num_args: r.b >> 16,
                coercee: r.b & 0xffff,
            },
            ADDED_ALIAS => Added::Alias(Name(r.a), Name(r.b)),
            ADDED_NAMESPACE => Added::Namespace(Name(r.a)),
            ADDED_PAYLOAD => {
                let bytes = &self.raw(SEC_ADDED_PAYLOAD)[r.a as usize..(r.a + r.b) as usize];
                bincode::deserialize(bytes).expect("flat added payload")
            }
            _ => panic!("invalid flat Added tag {tag}"),
        };
        (r.module, added)
    }

    #[inline]
    pub(super) fn added_is_red(&self, i: usize) -> bool {
        (self.slice::<AddedRec>(SEC_ADDED_RECS)[i].tag_and_flags & 0xff) == ADDED_RED
    }

    #[inline]
    pub(super) fn added_module_and_ns(&self, i: usize) -> Option<(u32, Name)> {
        let r = self.slice::<AddedRec>(SEC_ADDED_RECS)[i];
        ((r.tag_and_flags & 0xff) == ADDED_NAMESPACE).then_some((r.module, Name(r.a)))
    }

    #[inline(always)]
    pub(super) fn red_contains(&self, key: Name) -> bool {
        let (off, len) = self.0.red_bits;
        if len != 0 {
            return bit_has_bytes(&self.0.backing[off..off + len], key);
        }
        self.red_head(key).is_some()
    }

    #[inline(always)]
    fn red_head(&self, key: Name) -> Option<u32> {
        let (off, len) = self.0.red_bits;
        if len != 0 && !bit_has_bytes(&self.0.backing[off..off + len], key) {
            return None;
        }
        let table = self.aux_slice::<u32>(AUX_RED_TABLE);
        if table.is_empty() {
            return None;
        }
        let heads = self.aux_slice::<RedHeadRec>(AUX_RED_HEADS);
        let mask = table.len() - 1;
        let mut slot = name_hash(key.0) & mask;
        loop {
            let entry = table[slot];
            if entry == 0 {
                return None;
            }
            let h = heads[(entry - 1) as usize];
            if h.name == key.0 {
                return Some(h.link);
            }
            slot = (slot + 1) & mask;
        }
    }

    #[inline]
    pub(super) fn red_lookup_visible(&self, key: Name, sources: &[u64]) -> Option<(u32, Red)> {
        let mut cur = self.red_head(key)?;
        let links = self.aux_slice::<RedLinkRec>(AUX_RED_LINKS);
        let mut best: Option<(u32, Red)> = None;
        while cur != u32::MAX {
            let l = links[cur as usize];
            if sources.get(l.source as usize / 64).is_some_and(|w| w & (1 << (l.source % 64)) != 0)
                && best.is_none_or(|(bs, _)| l.source > bs)
            {
                best = Some((l.source, red_from_u32(l.red)));
            }
            cur = l.prev;
        }
        best
    }

    #[inline]
    pub(super) fn dep_sources(&self) -> &[DepSourceRec] {
        self.aux_slice::<DepSourceRec>(AUX_DEP_SOURCES)
    }

    #[inline]
    pub(super) fn dep_source(&self, module: u32) -> Option<DepSourceRec> {
        let ds = self.dep_sources();
        let idx = ds.binary_search_by_key(&module, |r| r.module).ok()?;
        Some(ds[idx])
    }

    #[inline]
    pub(super) fn dep_runs(&self, start: u32, len: u32) -> &[RunRec] {
        let all = self.aux_slice::<RunRec>(AUX_DEP_RUNS);
        &all[start as usize..(start + len) as usize]
    }

    #[inline]
    pub(super) fn ns_modules(&self, key: Name) -> FlatNsIter<'_> {
        let table = self.aux_slice::<u32>(AUX_NS_TABLE);
        let links = self.aux_slice::<NsLinkRec>(AUX_NS_LINKS);
        if table.is_empty() {
            return FlatNsIter { links, cur: NO_LINK };
        }
        let heads = self.aux_slice::<NsHeadRec>(AUX_NS_HEADS);
        let mask = table.len() - 1;
        let mut slot = name_hash(key.0) & mask;
        let cur = loop {
            let entry = table[slot];
            if entry == 0 {
                break NO_LINK;
            }
            let h = heads[(entry - 1) as usize];
            if h.name == key.0 {
                break h.link;
            }
            slot = (slot + 1) & mask;
        };
        FlatNsIter { links, cur }
    }
}

pub(super) struct FlatNsIter<'a> {
    links: &'a [NsLinkRec],
    cur: u32,
}

impl Iterator for FlatNsIter<'_> {
    type Item = u32;
    #[inline]
    fn next(&mut self) -> Option<u32> {
        if self.cur == NO_LINK {
            return None;
        }
        let l = self.links[self.cur as usize];
        self.cur = l.prev;
        Some(l.module)
    }
}

// ---------------------------------------------------------------------------
// Zero-allocation borrowed views returned by mapped Info tables
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
pub struct ClassRef<'a> {
    pub out_params: &'a [u32],
    pub out_level_params: &'a [u32],
}

impl ClassRef<'_> {
    pub fn to_owned(self) -> ClassInfo {
        ClassInfo { out_params: self.out_params.to_vec(), out_level_params: self.out_level_params.to_vec() }
    }
}

#[derive(Clone, Copy)]
enum MatcherRefInner<'a> {
    Owned(&'a MatcherInfo),
    Flat {
        alt_infos: &'a [AltInfoRec],
        discr_hnames: &'a [u32],
        overlaps: &'a [OverlapRec],
        u32_pool: &'a [u32],
    },
}

#[derive(Clone, Copy)]
pub struct MatcherRef<'a> {
    pub num_params: u32,
    pub num_discrs: u32,
    pub uelim_pos: Option<u32>,
    pub alt_num_params: &'a [u32],
    inner: MatcherRefInner<'a>,
}

impl<'a> MatcherRef<'a> {
    fn from_owned(m: &'a MatcherInfo) -> Self {
        Self {
            num_params: m.num_params,
            num_discrs: m.num_discrs,
            uelim_pos: m.uelim_pos,
            alt_num_params: &m.alt_num_params,
            inner: MatcherRefInner::Owned(m),
        }
    }

    pub fn to_owned(self) -> MatcherInfo {
        match self.inner {
            MatcherRefInner::Owned(m) => m.clone(),
            MatcherRefInner::Flat { alt_infos, discr_hnames, overlaps, u32_pool } => MatcherInfo {
                num_params: self.num_params,
                num_discrs: self.num_discrs,
                alt_num_params: self.alt_num_params.to_vec(),
                alt_infos: alt_infos.iter().map(|a| a.to_alt_info()).collect(),
                uelim_pos: self.uelim_pos,
                discr_hnames: discr_hnames.iter().map(|&n| (n != u32::MAX).then_some(Name(n))).collect(),
                overlaps: overlaps
                    .iter()
                    .map(|o| (o.alt, u32_pool[o.start as usize..(o.start + o.len) as usize].to_vec()))
                    .collect(),
            },
        }
    }
}

#[derive(Clone, Copy)]
enum StructRefInner<'a> {
    Owned(&'a StructInfo),
    Flat { fields: &'a [FieldRec], parents: &'a [ParentRec] },
}

#[derive(Clone, Copy)]
pub struct StructRef<'a> {
    pub field_names: &'a [Name],
    pub resolution_order: &'a [Name],
    inner: StructRefInner<'a>,
}

impl<'a> StructRef<'a> {
    fn from_owned(s: &'a StructInfo) -> Self {
        Self {
            field_names: &s.field_names,
            resolution_order: &s.resolution_order,
            inner: StructRefInner::Owned(s),
        }
    }

    pub fn field(&self, n: Name) -> Option<FieldInfo> {
        match self.inner {
            StructRefInner::Owned(s) => s.field(n).cloned(),
            StructRefInner::Flat { fields, .. } => {
                fields.iter().find(|f| f.name == n.0).map(|f| f.to_field_info())
            }
        }
    }

    pub fn field_index(&self, n: Name) -> Option<usize> {
        self.field_names.iter().position(|f| *f == n)
    }

    pub fn fields_is_empty(&self) -> bool {
        match self.inner {
            StructRefInner::Owned(s) => s.fields.is_empty(),
            StructRefInner::Flat { fields, .. } => fields.is_empty(),
        }
    }

    pub fn fields_len(&self) -> usize {
        match self.inner {
            StructRefInner::Owned(s) => s.fields.len(),
            StructRefInner::Flat { fields, .. } => fields.len(),
        }
    }

    pub fn fields_iter(&self) -> StructFieldsIter<'a> {
        match self.inner {
            StructRefInner::Owned(s) => StructFieldsIter::Owned(s.fields.iter()),
            StructRefInner::Flat { fields, .. } => StructFieldsIter::Flat(fields.iter()),
        }
    }

    pub fn fields_vec(&self) -> Vec<FieldInfo> {
        match self.inner {
            StructRefInner::Owned(s) => s.fields.clone(),
            StructRefInner::Flat { fields, .. } => fields.iter().map(|f| f.to_field_info()).collect(),
        }
    }

    pub fn field_by_proj(&self, proj: Name) -> Option<FieldInfo> {
        match self.inner {
            StructRefInner::Owned(s) => s.fields.iter().find(|f| f.proj_fn == proj).cloned(),
            StructRefInner::Flat { fields, .. } => {
                fields.iter().find(|f| f.proj_fn == proj.0).map(|f| f.to_field_info())
            }
        }
    }

    pub fn parents_iter(&self) -> StructParentsIter<'a> {
        match self.inner {
            StructRefInner::Owned(s) => StructParentsIter::Owned(s.parents.iter()),
            StructRefInner::Flat { parents, .. } => StructParentsIter::Flat(parents.iter()),
        }
    }

    pub fn has_parent(&self, parent: Name) -> bool {
        match self.inner {
            StructRefInner::Owned(s) => s.parents.iter().any(|p| p.struct_name == parent),
            StructRefInner::Flat { parents, .. } => parents.iter().any(|p| p.struct_name == parent.0),
        }
    }

    pub fn to_owned(self) -> StructInfo {
        match self.inner {
            StructRefInner::Owned(s) => s.clone(),
            StructRefInner::Flat { fields, parents } => StructInfo {
                field_names: self.field_names.to_vec(),
                fields: fields.iter().map(|f| f.to_field_info()).collect(),
                parents: parents.iter().map(|p| p.to_parent_info()).collect(),
                resolution_order: self.resolution_order.to_vec(),
            },
        }
    }
}

pub enum StructFieldsIter<'a> {
    Owned(std::slice::Iter<'a, FieldInfo>),
    Flat(std::slice::Iter<'a, FieldRec>),
}

impl Iterator for StructFieldsIter<'_> {
    type Item = FieldInfo;
    #[inline]
    fn next(&mut self) -> Option<FieldInfo> {
        match self {
            Self::Owned(it) => it.next().cloned(),
            Self::Flat(it) => it.next().map(|f| f.to_field_info()),
        }
    }
    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        match self {
            Self::Owned(it) => it.size_hint(),
            Self::Flat(it) => it.size_hint(),
        }
    }
}

impl ExactSizeIterator for StructFieldsIter<'_> {}

pub enum StructParentsIter<'a> {
    Owned(std::slice::Iter<'a, ParentInfo>),
    Flat(std::slice::Iter<'a, ParentRec>),
}

impl Iterator for StructParentsIter<'_> {
    type Item = ParentInfo;
    #[inline]
    fn next(&mut self) -> Option<ParentInfo> {
        match self {
            Self::Owned(it) => it.next().cloned(),
            Self::Flat(it) => it.next().map(|p| p.to_parent_info()),
        }
    }
    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        match self {
            Self::Owned(it) => it.size_hint(),
            Self::Flat(it) => it.size_hint(),
        }
    }
}

impl ExactSizeIterator for StructParentsIter<'_> {}

#[derive(Clone, Copy)]
pub struct SparseCasesOnRef<'a> {
    pub ind: Name,
    pub major_pos: u32,
    pub arity: u32,
    pub ctors: &'a [Name],
}

impl SparseCasesOnRef<'_> {
    pub fn to_owned(self) -> SparseCasesOnInfo {
        SparseCasesOnInfo {
            ind: self.ind,
            major_pos: self.major_pos,
            arity: self.arity,
            ctors: self.ctors.to_vec(),
        }
    }
}

#[derive(Clone, Copy)]
pub struct InstRef<'a> {
    pub name: Name,
    pub class: Name,
    pub prio: &'a [u32],
    pub synth_order: &'a [u32],
    pub scope: Option<Name>,
    pub module: u32,
}

// ---------------------------------------------------------------------------
// Mapped + copy-on-write overlay containers for Info
// ---------------------------------------------------------------------------

#[derive(Clone, Default)]
struct ZygoteBits {
    base_word: usize,
    words: Vec<u64>,
    saturated: bool,
}

impl ZygoteBits {
    #[inline(always)]
    fn contains(&self, n: Name) -> bool {
        if self.saturated {
            return true;
        }
        let w = (n.0 >> 6) as usize;
        w >= self.base_word && {
            let rel = w - self.base_word;
            rel < self.words.len() && (self.words[rel] & (1u64 << (n.0 & 63))) != 0
        }
    }

    fn insert(&mut self, n: Name) {
        if self.saturated {
            return;
        }
        let w = (n.0 >> 6) as usize;
        let bit = 1u64 << (n.0 & 63);
        if self.words.is_empty() {
            self.base_word = w;
            self.words.push(bit);
            return;
        }
        if w < self.base_word {
            let shift = self.base_word - w;
            let new_len = self.words.len().saturating_add(shift);
            if new_len > 1_000_000 {
                self.words.clear();
                self.words.shrink_to_fit();
                self.saturated = true;
                return;
            }
            let old_len = self.words.len();
            self.words.resize(new_len, 0);
            self.words.copy_within(0..old_len, shift);
            self.words[..shift].fill(0);
            self.base_word = w;
            self.words[0] |= bit;
            return;
        }
        let rel = w - self.base_word;
        if rel >= self.words.len() {
            let new_len = rel + 1;
            if new_len > 1_000_000 {
                self.words.clear();
                self.words.shrink_to_fit();
                self.saturated = true;
                return;
            }
            self.words.resize(new_len, 0);
        }
        self.words[rel] |= bit;
    }
}

#[derive(Clone, Default)]
struct ZygoteNameSet {
    bits: ZygoteBits,
    entries: FxHashMap<Name, bool>,
}

/// A set of [`Name`]s backed by an immutable mapped section of `elab.bin`, a mutable zygote delta layer
/// (allocated lazily on the first write and frozen when a lane forks), and a persistent per-lane overlay.
#[derive(Clone, Default)]
pub struct InfoNameSet {
    mapped: Option<(FlatInfo, usize)>,
    zygote: Option<Arc<ZygoteNameSet>>,
    zygote_ver: u64,
    changes: im::HashMap<Name, bool, FxBuildHasher>,
    bloom: u64,
    len: usize,
    frozen: bool,
}

pub struct InfoNameSetIdentity {
    mapped_base: Option<(std::sync::Weak<FlatInfoInner>, usize)>,
    zygote_base: Option<std::sync::Weak<ZygoteNameSet>>,
    zygote_ver: u64,
    changes: im::HashMap<Name, bool, FxBuildHasher>,
    len: usize,
}

impl InfoNameSet {
    pub(super) fn from_mapped(flat: FlatInfo, set_idx: usize) -> Self {
        let len = flat.set_len(set_idx);
        Self {
            mapped: Some((flat, set_idx)),
            zygote: None,
            zygote_ver: 0,
            changes: Default::default(),
            bloom: 0,
            len,
            frozen: false,
        }
    }

    pub fn freeze_for_lane(&mut self) {
        self.frozen = true;
    }

    pub fn identity(&self) -> InfoNameSetIdentity {
        InfoNameSetIdentity {
            mapped_base: self.mapped.as_ref().map(|(flat, idx)| (Arc::downgrade(&flat.0), *idx)),
            zygote_base: self.zygote.as_ref().map(Arc::downgrade),
            zygote_ver: self.zygote_ver,
            changes: self.changes.clone(),
            len: self.len,
        }
    }

    pub fn same_identity(&self, id: &InfoNameSetIdentity) -> bool {
        if self.len != id.len || self.zygote_ver != id.zygote_ver || !self.changes.ptr_eq(&id.changes) {
            return false;
        }
        let mapped_eq = match (&self.mapped, &id.mapped_base) {
            (None, None) => true,
            (Some((flat, idx)), Some((w, id_idx))) => *idx == *id_idx && w.ptr_eq(&Arc::downgrade(&flat.0)),
            _ => false,
        };
        if !mapped_eq {
            return false;
        }
        match (&self.zygote, &id.zygote_base) {
            (None, None) => true,
            (Some(rc), Some(w)) => w.ptr_eq(&Arc::downgrade(rc)),
            _ => false,
        }
    }

    #[inline(always)]
    fn mapped_contains(&self, key: Name) -> bool {
        self.mapped.as_ref().is_some_and(|(flat, idx)| flat.set_contains(*idx, key))
    }

    #[inline(always)]
    fn base_contains(&self, key: Name) -> bool {
        if let Some(z) = &self.zygote
            && z.bits.contains(key)
            && let Some(&present) = z.entries.get(&key)
        {
            return present;
        }
        self.mapped_contains(key)
    }

    #[inline(always)]
    pub fn contains(&self, key: &Name) -> bool {
        if self.bloom != 0 {
            let mask = name_bloom(*key);
            if (self.bloom & mask) == mask
                && let Some(&present) = self.changes.get(key)
            {
                return present;
            }
        }
        self.base_contains(*key)
    }

    fn can_mut_zygote(&mut self) -> bool {
        !self.frozen
            && self.changes.is_empty()
            && match &mut self.zygote {
                None => true,
                Some(rc) => Arc::get_mut(rc).is_some(),
            }
    }

    pub fn insert(&mut self, key: Name) -> bool {
        if self.can_mut_zygote() {
            if self.base_contains(key) {
                return false;
            }
            let in_mapped = self.mapped_contains(key);
            let z = Arc::get_mut(self.zygote.get_or_insert_with(|| Arc::new(ZygoteNameSet::default()))).unwrap();
            if in_mapped {
                z.entries.remove(&key);
            } else {
                z.bits.insert(key);
                z.entries.insert(key, true);
            }
            self.zygote_ver = self.zygote_ver.wrapping_add(1);
            self.len += 1;
            return true;
        }
        if self.contains(&key) {
            return false;
        }
        self.len += 1;
        if self.base_contains(key) {
            self.changes.remove(&key);
        } else {
            self.bloom |= name_bloom(key);
            self.changes.insert(key, true);
        }
        true
    }

    pub fn remove(&mut self, key: &Name) -> bool {
        if self.can_mut_zygote() {
            if !self.base_contains(*key) {
                return false;
            }
            let in_mapped = self.mapped_contains(*key);
            let z = Arc::get_mut(self.zygote.get_or_insert_with(|| Arc::new(ZygoteNameSet::default()))).unwrap();
            if in_mapped {
                z.bits.insert(*key);
                z.entries.insert(*key, false);
            } else {
                z.entries.remove(key);
            }
            self.zygote_ver = self.zygote_ver.wrapping_add(1);
            self.len -= 1;
            return true;
        }
        if !self.contains(key) {
            return false;
        }
        self.len -= 1;
        if self.base_contains(*key) {
            self.bloom |= name_bloom(*key);
            self.changes.insert(*key, false);
        } else {
            self.changes.remove(key);
        }
        true
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn to_vec(&self) -> Vec<Name> {
        let mut out = match &self.mapped {
            Some((flat, idx)) => {
                let mut v = flat.set_iter(*idx);
                if self.zygote.is_some() || !self.changes.is_empty() {
                    v.retain(|k| {
                        self.changes.get(k) != Some(&false)
                            && !self.zygote.as_ref().is_some_and(|z| z.entries.get(k) == Some(&false))
                    });
                }
                v
            }
            None => Vec::with_capacity(self.len),
        };
        if let Some(z) = &self.zygote {
            for (&k, &present) in &z.entries {
                if present && !self.mapped_contains(k) && self.changes.get(&k) != Some(&false) {
                    out.push(k);
                }
            }
        }
        for (&k, &present) in &self.changes {
            if present && !self.base_contains(k) {
                out.push(k);
            }
        }
        out
    }

    pub fn iter(&self) -> std::vec::IntoIter<Name> {
        self.to_vec().into_iter()
    }
}

impl std::iter::Extend<Name> for InfoNameSet {
    fn extend<I: IntoIterator<Item = Name>>(&mut self, keys: I) {
        for key in keys {
            self.insert(key);
        }
    }
}

trait HasName {
    fn name_key(&self) -> Name;
}

impl HasName for Name {
    #[inline(always)]
    fn name_key(&self) -> Name {
        *self
    }
}

impl HasName for (Name, bool) {
    #[inline(always)]
    fn name_key(&self) -> Name {
        self.0
    }
}

#[derive(Clone)]
struct ZygoteMap<K, V> {
    bits: ZygoteBits,
    entries: FxHashMap<K, Option<V>>,
}

impl<K, V> Default for ZygoteMap<K, V> {
    fn default() -> Self {
        Self { bits: ZygoteBits::default(), entries: FxHashMap::default() }
    }
}

/// Shared copy-on-write map backing for `Info`'s metadata tables: immutable mapped snapshot,
/// lazy mutable zygote delta layer (frozen when a lane forks), and persistent per-lane overlay.
#[derive(Clone)]
struct OverlayMap<K, V> {
    mapped: Option<FlatInfo>,
    zygote: Option<Arc<ZygoteMap<K, V>>>,
    changes: im::HashMap<K, Option<Arc<V>>, FxBuildHasher>,
    bloom: u64,
    len: usize,
    frozen: bool,
}

impl<K: Clone + Eq + std::hash::Hash, V: Clone> Default for OverlayMap<K, V> {
    fn default() -> Self {
        Self {
            mapped: None,
            zygote: None,
            changes: Default::default(),
            bloom: 0,
            len: 0,
            frozen: false,
        }
    }
}

impl<K: Clone + Eq + std::hash::Hash + HasName, V: Clone> OverlayMap<K, V> {
    fn from_mapped(flat: FlatInfo, len: usize) -> Self {
        Self { mapped: Some(flat), zygote: None, changes: Default::default(), bloom: 0, len, frozen: false }
    }

    fn freeze_for_lane(&mut self) {
        self.frozen = true;
    }

    #[inline(always)]
    fn lookup_overlay(&self, key: &K, bloom_of: impl FnOnce(&K) -> u64) -> Option<Option<&V>> {
        if self.bloom != 0 {
            let mask = bloom_of(key);
            if (self.bloom & mask) == mask
                && let Some(opt) = self.changes.get(key)
            {
                return Some(opt.as_deref());
            }
        }
        if let Some(z) = &self.zygote
            && z.bits.contains(key.name_key())
            && let Some(opt) = z.entries.get(key)
        {
            return Some(opt.as_ref());
        }
        None
    }

    fn can_mut_zygote(&mut self) -> bool {
        !self.frozen
            && self.changes.is_empty()
            && match &mut self.zygote {
                None => true,
                Some(rc) => Arc::get_mut(rc).is_some(),
            }
    }

    #[inline]
    fn shadowed(&self, key: &K) -> bool {
        self.changes.contains_key(key) || self.zygote.as_ref().is_some_and(|z| z.entries.contains_key(key))
    }

    fn append_overlay_entries(&self, out: &mut Vec<(K, V)>) {
        if let Some(z) = &self.zygote {
            for (k, v) in &z.entries {
                if !self.changes.contains_key(k) && let Some(v) = v {
                    out.push((k.clone(), v.clone()));
                }
            }
        }
        for (k, v) in &self.changes {
            if let Some(v) = v {
                out.push((k.clone(), (**v).clone()));
            }
        }
    }

    fn append_overlay_keys(&self, out: &mut Vec<K>) {
        if let Some(z) = &self.zygote {
            for (k, v) in &z.entries {
                if !self.changes.contains_key(k) && v.is_some() {
                    out.push(k.clone());
                }
            }
        }
        for (k, v) in &self.changes {
            if v.is_some() {
                out.push(k.clone());
            }
        }
    }

    fn insert_with(&mut self, key: K, value: V, mask: u64, base_get: impl FnOnce(&FlatInfo, &K) -> Option<V>) -> Option<V> {
        if self.can_mut_zygote() {
            let z = Arc::get_mut(self.zygote.get_or_insert_with(|| Arc::new(ZygoteMap::default()))).unwrap();
            let old = match z.entries.get_mut(&key) {
                Some(slot) => slot.replace(value),
                None => {
                    let old = self.mapped.as_ref().and_then(|f| base_get(f, &key));
                    z.bits.insert(key.name_key());
                    z.entries.insert(key, Some(value));
                    old
                }
            };
            self.len += usize::from(old.is_none());
            return old;
        }
        let old = match self.changes.get(&key) {
            Some(opt) => opt.as_deref().cloned(),
            None => match self.zygote.as_ref().and_then(|z| z.entries.get(&key)) {
                Some(opt) => opt.clone(),
                None => self.mapped.as_ref().and_then(|f| base_get(f, &key)),
            },
        };
        self.len += usize::from(old.is_none());
        self.bloom |= mask;
        self.changes.insert(key, Some(Arc::new(value)));
        old
    }

    fn remove_with(&mut self, key: &K, mask: u64, base_get: impl FnOnce(&FlatInfo, &K) -> Option<V>) -> Option<V> {
        if self.can_mut_zygote() {
            let in_mapped = self.mapped.as_ref().and_then(|f| base_get(f, key));
            if let Some(rc) = &mut self.zygote {
                let z = Arc::get_mut(rc).unwrap();
                match z.entries.get_mut(key) {
                    Some(None) => return None,
                    Some(slot) => {
                        let old = slot.take();
                        if in_mapped.is_none() {
                            z.entries.remove(key);
                        }
                        self.len -= 1;
                        return old;
                    }
                    None => {}
                }
            }
            let old = in_mapped?;
            let z = Arc::get_mut(self.zygote.get_or_insert_with(|| Arc::new(ZygoteMap::default()))).unwrap();
            z.bits.insert(key.name_key());
            z.entries.insert(key.clone(), None);
            self.len -= 1;
            return Some(old);
        }
        let in_base = match self.zygote.as_ref().and_then(|z| z.entries.get(key)) {
            Some(opt) => opt.clone(),
            None => self.mapped.as_ref().and_then(|f| base_get(f, key)),
        };
        let old = match self.changes.get(key) {
            Some(opt) => opt.as_deref().cloned()?,
            None => in_base.clone()?,
        };
        if in_base.is_some() {
            self.bloom |= mask;
            self.changes.insert(key.clone(), None);
        } else {
            self.changes.remove(key);
        }
        self.len -= 1;
        Some(old)
    }
}

macro_rules! impl_common_name_map {
    ($ty:ident, $val:ty, $map_idx:expr, $flat_contains:ident) => {
        #[derive(Clone, Default)]
        pub struct $ty(OverlayMap<Name, $val>);

        impl $ty {
            pub(super) fn from_mapped(flat: FlatInfo) -> Self {
                let len = flat.map_len($map_idx);
                Self(OverlayMap::from_mapped(flat, len))
            }
            pub fn freeze_for_lane(&mut self) { self.0.freeze_for_lane(); }
            pub fn len(&self) -> usize { self.0.len }
            pub fn is_empty(&self) -> bool { self.0.len == 0 }
            #[inline(always)]
            pub fn contains_key(&self, key: &Name) -> bool {
                if let Some(opt) = self.0.lookup_overlay(key, |k| name_bloom(*k)) {
                    return opt.is_some();
                }
                self.0.mapped.as_ref().is_some_and(|f| f.$flat_contains(*key))
            }
        }
    };
}

impl_common_name_map!(ClassMap, ClassInfo, MAP_CLASSES, class_contains);
impl ClassMap {
    #[inline(always)]
    pub fn get(&self, key: &Name) -> Option<ClassRef<'_>> {
        if let Some(opt) = self.0.lookup_overlay(key, |k| name_bloom(*k)) {
            return opt.map(|c| ClassRef { out_params: &c.out_params, out_level_params: &c.out_level_params });
        }
        self.0.mapped.as_ref().and_then(|f| f.class_get(*key))
    }
    pub fn insert(&mut self, key: Name, value: ClassInfo) -> Option<ClassInfo> {
        self.0.insert_with(key, value, name_bloom(key), |f, k| f.class_get(*k).map(ClassRef::to_owned))
    }
    pub fn remove(&mut self, key: &Name) -> Option<ClassInfo> {
        self.0.remove_with(key, name_bloom(*key), |f, k| f.class_get(*k).map(ClassRef::to_owned))
    }
    fn collect_entries(&self) -> Vec<(Name, ClassInfo)> {
        let mut out = Vec::with_capacity(self.len());
        if let Some(f) = &self.0.mapped {
            for r in f.slice::<ClassRec>(SEC_CLASSES) {
                let k = Name(r.key);
                if !self.0.shadowed(&k) {
                    out.push((k, ClassInfo {
                        out_params: f.u32_pool([r.out_start, r.out_len]).to_vec(),
                        out_level_params: f.u32_pool([r.level_start, r.level_len]).to_vec(),
                    }));
                }
            }
        }
        self.0.append_overlay_entries(&mut out);
        out
    }
}

impl_common_name_map!(ProjMap, ProjInfo, MAP_PROJECTIONS, proj_contains);
impl ProjMap {
    #[inline(always)]
    pub fn get(&self, key: &Name) -> Option<ProjInfo> {
        if let Some(opt) = self.0.lookup_overlay(key, |k| name_bloom(*k)) {
            return opt.copied();
        }
        self.0.mapped.as_ref().and_then(|f| f.proj_get(*key))
    }
    pub fn insert(&mut self, key: Name, value: ProjInfo) -> Option<ProjInfo> {
        self.0.insert_with(key, value, name_bloom(key), |f, k| f.proj_get(*k))
    }
    pub fn remove(&mut self, key: &Name) -> Option<ProjInfo> {
        self.0.remove_with(key, name_bloom(*key), |f, k| f.proj_get(*k))
    }
    fn collect_entries(&self) -> Vec<(Name, ProjInfo)> {
        let mut out = Vec::with_capacity(self.len());
        if let Some(f) = &self.0.mapped {
            for r in f.slice::<ProjRec>(SEC_PROJECTIONS) {
                let k = Name(r.key);
                if !self.0.shadowed(&k) {
                    out.push((k, ProjInfo { ctor: Name(r.ctor), nparams: r.nparams, i: r.i, from_class: r.from_class != 0 }));
                }
            }
        }
        self.0.append_overlay_entries(&mut out);
        out
    }
}

impl_common_name_map!(MatcherMap, MatcherInfo, MAP_MATCHERS, matcher_contains);
impl MatcherMap {
    #[inline(always)]
    pub fn get(&self, key: &Name) -> Option<MatcherRef<'_>> {
        if let Some(opt) = self.0.lookup_overlay(key, |k| name_bloom(*k)) {
            return opt.map(MatcherRef::from_owned);
        }
        self.0.mapped.as_ref().and_then(|f| f.matcher_get(*key))
    }
    pub fn insert(&mut self, key: Name, value: MatcherInfo) -> Option<MatcherInfo> {
        self.0.insert_with(key, value, name_bloom(key), |f, k| f.matcher_get(*k).map(MatcherRef::to_owned))
    }
    pub fn remove(&mut self, key: &Name) -> Option<MatcherInfo> {
        self.0.remove_with(key, name_bloom(*key), |f, k| f.matcher_get(*k).map(MatcherRef::to_owned))
    }
    pub fn keys(&self) -> Vec<Name> {
        let mut out = Vec::with_capacity(self.len());
        if let Some(f) = &self.0.mapped {
            for r in f.slice::<MatcherRec>(SEC_MATCHERS) {
                let k = Name(r.key);
                if !self.0.shadowed(&k) { out.push(k); }
            }
        }
        self.0.append_overlay_keys(&mut out);
        out
    }
    fn collect_entries(&self) -> Vec<(Name, MatcherInfo)> {
        let mut out = Vec::with_capacity(self.len());
        if let Some(f) = &self.0.mapped {
            for r in f.slice::<MatcherRec>(SEC_MATCHERS) {
                let k = Name(r.key);
                if !self.0.shadowed(&k) {
                    out.push((k, f.matcher_get(k).expect("flat matcher").to_owned()));
                }
            }
        }
        self.0.append_overlay_entries(&mut out);
        out
    }
}

impl_common_name_map!(StructMap, StructInfo, MAP_STRUCTURES, struct_contains);
impl StructMap {
    #[inline(always)]
    pub fn get(&self, key: &Name) -> Option<StructRef<'_>> {
        if let Some(opt) = self.0.lookup_overlay(key, |k| name_bloom(*k)) {
            return opt.map(StructRef::from_owned);
        }
        self.0.mapped.as_ref().and_then(|f| f.struct_get(*key))
    }
    #[inline]
    pub fn at(&self, key: &Name) -> StructRef<'_> {
        self.get(key).expect("structure metadata")
    }
    pub fn insert(&mut self, key: Name, value: StructInfo) -> Option<StructInfo> {
        self.0.insert_with(key, value, name_bloom(key), |f, k| f.struct_get(*k).map(StructRef::to_owned))
    }
    pub fn remove(&mut self, key: &Name) -> Option<StructInfo> {
        self.0.remove_with(key, name_bloom(*key), |f, k| f.struct_get(*k).map(StructRef::to_owned))
    }
    fn collect_entries(&self) -> Vec<(Name, StructInfo)> {
        let mut out = Vec::with_capacity(self.len());
        if let Some(f) = &self.0.mapped {
            for r in f.slice::<StructRec>(SEC_STRUCTURES) {
                let k = Name(r.key);
                if !self.0.shadowed(&k) {
                    out.push((k, f.struct_get(k).expect("flat structure").to_owned()));
                }
            }
        }
        self.0.append_overlay_entries(&mut out);
        out
    }
}

impl_common_name_map!(SparseCasesMap, SparseCasesOnInfo, MAP_SPARSE_CASES, sparse_cases_contains);
impl SparseCasesMap {
    #[inline(always)]
    pub fn get(&self, key: &Name) -> Option<SparseCasesOnRef<'_>> {
        if let Some(opt) = self.0.lookup_overlay(key, |k| name_bloom(*k)) {
            return opt.map(|s| SparseCasesOnRef { ind: s.ind, major_pos: s.major_pos, arity: s.arity, ctors: &s.ctors });
        }
        self.0.mapped.as_ref().and_then(|f| f.sparse_cases_get(*key))
    }
    #[inline]
    pub fn at(&self, key: &Name) -> SparseCasesOnRef<'_> {
        self.get(key).expect("sparse casesOn metadata")
    }
    pub fn insert(&mut self, key: Name, value: SparseCasesOnInfo) -> Option<SparseCasesOnInfo> {
        self.0.insert_with(key, value, name_bloom(key), |f, k| f.sparse_cases_get(*k).map(SparseCasesOnRef::to_owned))
    }
    pub fn remove(&mut self, key: &Name) -> Option<SparseCasesOnInfo> {
        self.0.remove_with(key, name_bloom(*key), |f, k| f.sparse_cases_get(*k).map(SparseCasesOnRef::to_owned))
    }
    fn collect_entries(&self) -> Vec<(Name, SparseCasesOnInfo)> {
        let mut out = Vec::with_capacity(self.len());
        if let Some(f) = &self.0.mapped {
            for r in f.slice::<SparseCasesRec>(SEC_SPARSE_CASES) {
                let k = Name(r.key);
                if !self.0.shadowed(&k) {
                    out.push((k, f.sparse_cases_get(k).expect("flat sparse_cases_on").to_owned()));
                }
            }
        }
        self.0.append_overlay_entries(&mut out);
        out
    }
}

impl_common_name_map!(CongrKindsMap, Box<[CongrArgKind]>, MAP_CONGR_KINDS, congr_kinds_contains);
impl CongrKindsMap {
    #[inline(always)]
    pub fn get(&self, key: &Name) -> Option<Box<[CongrArgKind]>> {
        if let Some(opt) = self.0.lookup_overlay(key, |k| name_bloom(*k)) {
            return opt.cloned();
        }
        self.0.mapped.as_ref().and_then(|f| f.congr_kinds_get(*key))
    }
    pub fn insert(&mut self, key: Name, value: Box<[CongrArgKind]>) -> Option<Box<[CongrArgKind]>> {
        self.0.insert_with(key, value, name_bloom(key), |f, k| f.congr_kinds_get(*k))
    }
    fn collect_entries(&self) -> Vec<(Name, Box<[CongrArgKind]>)> {
        let mut out = Vec::with_capacity(self.len());
        if let Some(f) = &self.0.mapped {
            for r in f.slice::<CongrKindsRec>(SEC_CONGR_KINDS) {
                let k = Name(r.key);
                if !self.0.shadowed(&k) {
                    out.push((k, f.congr_kinds_get(k).expect("flat congr_kinds")));
                }
            }
        }
        self.0.append_overlay_entries(&mut out);
        out
    }
}

impl_common_name_map!(StructuralRecMap, u32, MAP_STRUCTURAL_REC, structural_rec_contains);
impl StructuralRecMap {
    #[inline(always)]
    pub fn get(&self, key: &Name) -> Option<u32> {
        if let Some(opt) = self.0.lookup_overlay(key, |k| name_bloom(*k)) {
            return opt.copied();
        }
        self.0.mapped.as_ref().and_then(|f| f.structural_rec_get(*key))
    }
    pub fn insert(&mut self, key: Name, value: u32) -> Option<u32> {
        self.0.insert_with(key, value, name_bloom(key), |f, k| f.structural_rec_get(*k))
    }
    pub fn keys(&self) -> Vec<Name> {
        let mut out = Vec::with_capacity(self.len());
        if let Some(f) = &self.0.mapped {
            for r in f.slice::<U32MapRec>(SEC_STRUCTURAL_REC) {
                let k = Name(r.key);
                if !self.0.shadowed(&k) { out.push(k); }
            }
        }
        self.0.append_overlay_keys(&mut out);
        out
    }
    fn collect_entries(&self) -> Vec<(Name, u32)> {
        let mut out = Vec::with_capacity(self.len());
        if let Some(f) = &self.0.mapped {
            for r in f.slice::<U32MapRec>(SEC_STRUCTURAL_REC) {
                let k = Name(r.key);
                if !self.0.shadowed(&k) { out.push((k, r.val)); }
            }
        }
        self.0.append_overlay_entries(&mut out);
        out
    }
}

impl_common_name_map!(AuxParentProjMap, (u32, bool), MAP_AUX_PARENT_PROJ, aux_parent_proj_contains);
impl AuxParentProjMap {
    #[inline(always)]
    pub fn get(&self, key: &Name) -> Option<(u32, bool)> {
        if let Some(opt) = self.0.lookup_overlay(key, |k| name_bloom(*k)) {
            return opt.copied();
        }
        self.0.mapped.as_ref().and_then(|f| f.aux_parent_proj_get(*key))
    }
    pub fn insert(&mut self, key: Name, value: (u32, bool)) -> Option<(u32, bool)> {
        self.0.insert_with(key, value, name_bloom(key), |f, k| f.aux_parent_proj_get(*k))
    }
    fn collect_entries(&self) -> Vec<(Name, (u32, bool))> {
        let mut out = Vec::with_capacity(self.len());
        if let Some(f) = &self.0.mapped {
            for r in f.slice::<AuxParentRec>(SEC_AUX_PARENT_PROJ) {
                let k = Name(r.key);
                if !self.0.shadowed(&k) { out.push((k, (r.nparams, r.from_class != 0))); }
            }
        }
        self.0.append_overlay_entries(&mut out);
        out
    }
}

#[derive(Clone, Default)]
pub struct NoIndexMap(OverlayMap<(Name, bool), Vec<Vec<Key>>>);

impl NoIndexMap {
    pub(super) fn from_mapped(flat: FlatInfo) -> Self {
        let len = flat.map_len(MAP_NO_INDEX);
        Self(OverlayMap::from_mapped(flat, len))
    }
    pub fn freeze_for_lane(&mut self) { self.0.freeze_for_lane(); }
    #[inline(always)]
    pub fn get(&self, key: &(Name, bool)) -> Option<Vec<Vec<Key>>> {
        if let Some(opt) = self.0.lookup_overlay(key, |k| no_index_bloom(*k)) {
            return opt.cloned();
        }
        self.0.mapped.as_ref().and_then(|f| f.no_index_get(*key))
    }
    pub fn insert(&mut self, key: (Name, bool), value: Vec<Vec<Key>>) -> Option<Vec<Vec<Key>>> {
        self.0.insert_with(key, value, no_index_bloom(key), |f, k| f.no_index_get(*k))
    }
    fn collect_entries(&self) -> Vec<((Name, bool), Vec<Vec<Key>>)> {
        let mut out = Vec::with_capacity(self.0.len);
        if let Some(f) = &self.0.mapped {
            for r in f.slice::<NoIndexRec>(SEC_NO_INDEX) {
                let k = (Name(r.name), r.inv != 0);
                if !self.0.shadowed(&k) {
                    out.push((k, f.no_index_get(k).expect("flat no_index_keys")));
                }
            }
        }
        self.0.append_overlay_entries(&mut out);
        out
    }
}

/// Append-only instance table backed by a mapped snapshot prefix plus an [`AppendVec`] tail.
#[derive(Clone, Default)]
pub struct InstVec {
    base: Option<FlatInfo>,
    base_len: usize,
    added: AppendVec<InstEntry>,
}

impl InstVec {
    pub(super) fn from_mapped(flat: FlatInfo) -> Self {
        let base_len = flat.inst_len();
        Self { base: Some(flat), base_len, added: AppendVec::default() }
    }

    #[inline]
    pub(crate) fn base_len(&self) -> usize {
        self.base_len
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.base_len + self.added.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub fn get(&self, i: usize) -> Option<InstRef<'_>> {
        if i < self.base_len {
            self.base.as_ref()?.inst_get(i)
        } else {
            let e = self.added.get(i - self.base_len)?;
            Some(InstRef {
                name: e.name,
                class: e.class,
                prio: e.prio.words(),
                synth_order: &e.synth_order,
                scope: e.scope,
                module: e.module,
            })
        }
    }

    #[inline]
    pub fn at(&self, i: usize) -> InstRef<'_> {
        self.get(i).expect("instance index")
    }

    #[inline]
    pub fn push(&mut self, entry: InstEntry) {
        self.added.push(entry);
    }

    pub fn truncate(&mut self, len: usize) {
        if len >= self.len() {
            return;
        }
        if len >= self.base_len {
            self.added.truncate(len - self.base_len);
        } else {
            self.base_len = len;
            self.added = AppendVec::default();
        }
    }

    pub fn iter(&self) -> impl Iterator<Item = InstRef<'_>> + '_ {
        (0..self.len()).map(move |i| self.at(i))
    }
}

/// Append-only module-entry log backed by a mapped snapshot prefix plus an [`AppendVec`] tail.
#[derive(Clone, Default)]
pub(super) struct AddedLog {
    base: Option<FlatInfo>,
    base_len: usize,
    extra: AppendVec<(u32, Added)>,
}

impl AddedLog {
    pub(super) fn from_mapped(flat: FlatInfo) -> Self {
        let base_len = flat.added_len();
        Self { base: Some(flat), base_len, extra: AppendVec::default() }
    }

    #[inline]
    pub(super) fn len(&self) -> usize {
        self.base_len + self.extra.len()
    }

    #[inline]
    pub(super) fn base(&self) -> Option<&FlatInfo> {
        self.base.as_ref()
    }

    #[inline]
    pub(super) fn base_len(&self) -> usize {
        self.base_len
    }

    #[inline]
    pub(super) fn push(&mut self, item: (u32, Added)) {
        self.extra.push(item);
    }

    #[inline]
    pub(super) fn get_owned(&self, i: usize) -> (u32, Added) {
        if i < self.base_len {
            self.base.as_ref().expect("flat added base").added_get(i)
        } else {
            self.extra[i - self.base_len].clone()
        }
    }

    #[inline]
    pub(super) fn is_red(&self, i: usize) -> bool {
        if i < self.base_len {
            self.base.as_ref().expect("flat added base").added_is_red(i)
        } else {
            matches!(self.extra[i - self.base_len].1, Added::Red(..))
        }
    }

    #[inline]
    pub(super) fn module_and_ns(&self, i: usize) -> Option<(u32, Name)> {
        if i < self.base_len {
            self.base.as_ref().expect("flat added base").added_module_and_ns(i)
        } else {
            let (m, a) = &self.extra[i - self.base_len];
            match a {
                Added::Namespace(n) => Some((*m, *n)),
                _ => None,
            }
        }
    }

    #[inline]
    pub(super) fn extra_ref(&self, i: usize) -> Option<&(u32, Added)> {
        (i >= self.base_len).then(|| &self.extra[i - self.base_len])
    }
}

// ---------------------------------------------------------------------------
// Writer & Mapper for elab.bin
// ---------------------------------------------------------------------------

fn build_name_table(len: usize, key_of: impl Fn(usize) -> u32) -> Vec<u32> {
    if len == 0 {
        return Vec::new();
    }
    let cap = (len * 2).next_power_of_two().max(16);
    let mask = cap - 1;
    let mut table = vec![0u32; cap];
    for idx in 0..len {
        let mut slot = name_hash(key_of(idx)) & mask;
        while table[slot] != 0 {
            slot = (slot + 1) & mask;
        }
        table[slot] = (idx as u32) + 1;
    }
    table
}

fn build_no_index_table(recs: &[NoIndexRec]) -> Vec<u32> {
    if recs.is_empty() {
        return Vec::new();
    }
    let cap = (recs.len() * 2).next_power_of_two().max(16);
    let mask = cap - 1;
    let mut table = vec![0u32; cap];
    for (idx, r) in recs.iter().enumerate() {
        let mut slot = no_index_hash(r.name, r.inv) & mask;
        while table[slot] != 0 {
            slot = (slot + 1) & mask;
        }
        table[slot] = (idx as u32) + 1;
    }
    table
}

fn build_bitset_bounded(names: impl Clone + Iterator<Item = Name>) -> Option<Vec<u64>> {
    let max_name = names.clone().map(|n| n.0).max()? as usize;
    let words = (max_name >> 6) + 1;
    if words > 1_000_000 {
        return None;
    }
    let mut bits = vec![0u64; words];
    for n in names {
        let idx = n.0 as usize;
        bits[idx >> 6] |= 1u64 << (idx & 63);
    }
    Some(bits)
}

fn encode_set(names: Vec<Name>, set_bits: &mut Vec<u64>, set_sorted: &mut Vec<Name>) -> SetDesc {
    if names.is_empty() {
        return SetDesc { kind: SET_EMPTY, len: 0, start: 0, count: 0 };
    }
    let max_name = names.iter().map(|n| n.0).max().unwrap_or(0) as usize;
    let words = (max_name >> 6) + 1;
    if words <= 1_000_000 {
        let start = u32::try_from(set_bits.len()).expect("set_bits fits in u32");
        let base = set_bits.len();
        set_bits.resize(base + words, 0);
        let mut unique = 0u32;
        for n in names {
            let idx = n.0 as usize;
            let bit = 1u64 << (idx & 63);
            let slot = &mut set_bits[base + (idx >> 6)];
            if (*slot & bit) == 0 {
                *slot |= bit;
                unique += 1;
            }
        }
        SetDesc { kind: SET_BITS, len: unique, start, count: words as u32 }
    } else {
        let mut sorted = names;
        sorted.sort_unstable();
        sorted.dedup();
        let start = u32::try_from(set_sorted.len()).expect("set_sorted fits in u32");
        let count = sorted.len() as u32;
        set_sorted.extend_from_slice(&sorted);
        SetDesc { kind: SET_SORTED, len: count, start, count }
    }
}

fn push_map(
    map_tables: &mut Vec<u32>,
    map_bits: &mut Vec<u64>,
    table: &[u32],
    bits: Option<&[u64]>,
    recs_len: usize,
) -> MapDesc {
    let table_start = u32::try_from(map_tables.len()).expect("map_tables fits in u32");
    map_tables.extend_from_slice(table);
    let (bits_start, bits_len) = match bits {
        Some(b) if !b.is_empty() => {
            let s = u32::try_from(map_bits.len()).expect("map_bits fits in u32");
            map_bits.extend_from_slice(b);
            (s, b.len() as u32)
        }
        _ => (0, 0),
    };
    MapDesc {
        table_start,
        table_len: table.len() as u32,
        bits_start,
        bits_len,
        recs_start: 0,
        recs_len: recs_len as u32,
    }
}

fn write_aligned(out: &mut Vec<u8>, bytes: &[u8]) -> (u32, u32) {
    let aligned = (out.len() + 7) & !7;
    out.resize(aligned, 0);
    let off = u32::try_from(out.len()).expect("elab.bin offset fits in u32");
    out.extend_from_slice(bytes);
    let len = u32::try_from(bytes.len()).expect("elab.bin section len fits in u32");
    (off, len)
}

pub(super) fn save_elab(info: &Info, path: &Path, stamp: u64, schema: u64) -> std::io::Result<()> {
    let mut set_descs = [SetDesc { kind: SET_EMPTY, len: 0, start: 0, count: 0 }; NUM_SETS];
    let mut set_bits: Vec<u64> = Vec::new();
    let mut set_sorted: Vec<Name> = Vec::new();

    let name_sets: [(usize, Vec<Name>); 11] = [
        (SET_AUX_RECURSORS, info.aux_recursors.to_vec()),
        (SET_NO_CONFUSION, info.no_confusion.to_vec()),
        (SET_ELAB_AS_ELIM, info.elab_as_elim.to_vec()),
        (SET_ELAB_WITHOUT_EXPECTED_TYPE, info.elab_without_expected_type.to_vec()),
        (SET_COE_DECLS, info.coe_decls.to_vec()),
        (SET_PROTECTED, info.protected.to_vec()),
        (SET_DEFEQ, info.defeq.to_vec()),
        (SET_BACKWARD_DEFEQ, info.backward_defeq.to_vec()),
        (SET_WF_REC, info.wf_rec.to_vec()),
        (SET_PARTIAL_FIXPOINT, info.partial_fixpoint.to_vec()),
        (SET_RECURSIVE, info.recursive.to_vec()),
    ];
    for (idx, names) in name_sets {
        set_descs[idx] = encode_set(names, &mut set_bits, &mut set_sorted);
    }
    set_descs[SET_NAMESPACES] = encode_set(info.namespaces.to_vec(), &mut set_bits, &mut set_sorted);

    let mut map_descs = [MapDesc {
        table_start: 0, table_len: 0, bits_start: 0, bits_len: 0, recs_start: 0, recs_len: 0,
    }; NUM_MAPS];
    let mut map_tables: Vec<u32> = Vec::new();
    let mut map_bits: Vec<u64> = Vec::new();
    let mut u32_pool: Vec<u32> = Vec::new();
    let mut name_pool: Vec<Name> = Vec::new();

    // Map 0: classes
    let class_recs: Vec<ClassRec> = {
        let mut entries = info.classes.collect_entries();
        entries.sort_unstable_by_key(|(k, _)| *k);
        entries.iter().map(|(k, c)| {
            let out_start = u32_pool.len() as u32;
            u32_pool.extend_from_slice(&c.out_params);
            let level_start = u32_pool.len() as u32;
            u32_pool.extend_from_slice(&c.out_level_params);
            ClassRec {
                key: k.0,
                out_start,
                out_len: c.out_params.len() as u32,
                level_start,
                level_len: c.out_level_params.len() as u32,
            }
        }).collect()
    };
    {
        let t = build_name_table(class_recs.len(), |i| class_recs[i].key);
        let b = build_bitset_bounded(class_recs.iter().map(|r| Name(r.key)));
        map_descs[MAP_CLASSES] = push_map(&mut map_tables, &mut map_bits, &t, b.as_deref(), class_recs.len());
    }

    // Map 1: projections
    let proj_recs: Vec<ProjRec> = {
        let mut entries = info.projections.collect_entries();
        entries.sort_unstable_by_key(|(k, _)| *k);
        entries.iter().map(|&(k, p)| ProjRec {
            key: k.0, ctor: p.ctor.0, nparams: p.nparams, i: p.i, from_class: p.from_class as u32,
        }).collect()
    };
    {
        let t = build_name_table(proj_recs.len(), |i| proj_recs[i].key);
        let b = build_bitset_bounded(proj_recs.iter().map(|r| Name(r.key)));
        map_descs[MAP_PROJECTIONS] = push_map(&mut map_tables, &mut map_bits, &t, b.as_deref(), proj_recs.len());
    }

    // Map 2: matchers
    let mut alt_infos: Vec<AltInfoRec> = Vec::new();
    let mut overlaps: Vec<OverlapRec> = Vec::new();
    let matcher_recs: Vec<MatcherRec> = {
        let mut entries = info.matchers.collect_entries();
        entries.sort_unstable_by_key(|(k, _)| *k);
        entries.iter().map(|(k, m)| {
            let anp_s = u32_pool.len() as u32;
            u32_pool.extend_from_slice(&m.alt_num_params);
            let ai_s = alt_infos.len() as u32;
            alt_infos.extend(m.alt_infos.iter().map(|a| AltInfoRec {
                num_fields: a.num_fields,
                num_overlaps: a.num_overlaps,
                has_unit_thunk: a.has_unit_thunk as u32,
            }));
            let dh_s = u32_pool.len() as u32;
            u32_pool.extend(m.discr_hnames.iter().map(|o| o.map_or(u32::MAX, |n| n.0)));
            let ov_s = overlaps.len() as u32;
            for (alt, targets) in &m.overlaps {
                let ts = u32_pool.len() as u32;
                u32_pool.extend_from_slice(targets);
                overlaps.push(OverlapRec { alt: *alt, start: ts, len: targets.len() as u32 });
            }
            MatcherRec {
                key: k.0,
                num_params: m.num_params,
                num_discrs: m.num_discrs,
                uelim_pos: m.uelim_pos.unwrap_or(u32::MAX),
                alt_num_params: [anp_s, m.alt_num_params.len() as u32],
                alt_infos: [ai_s, m.alt_infos.len() as u32],
                discr_hnames: [dh_s, m.discr_hnames.len() as u32],
                overlaps: [ov_s, m.overlaps.len() as u32],
            }
        }).collect()
    };
    {
        let t = build_name_table(matcher_recs.len(), |i| matcher_recs[i].key);
        let b = build_bitset_bounded(matcher_recs.iter().map(|r| Name(r.key)));
        map_descs[MAP_MATCHERS] = push_map(&mut map_tables, &mut map_bits, &t, b.as_deref(), matcher_recs.len());
    }

    // Map 3: structures
    let mut fields_pool: Vec<FieldRec> = Vec::new();
    let mut parents_pool: Vec<ParentRec> = Vec::new();
    let struct_recs: Vec<StructRec> = {
        let mut entries = info.structures.collect_entries();
        entries.sort_unstable_by_key(|(k, _)| *k);
        entries.iter().map(|(k, s)| {
            let fn_s = name_pool.len() as u32;
            name_pool.extend_from_slice(&s.field_names);
            let f_s = fields_pool.len() as u32;
            fields_pool.extend(s.fields.iter().map(|f| FieldRec {
                name: f.name.0,
                proj_fn: f.proj_fn.0,
                subobject: f.subobject.map_or(u32::MAX, |n| n.0),
                bi: f.bi.code() as u32,
            }));
            let p_s = parents_pool.len() as u32;
            parents_pool.extend(s.parents.iter().map(|p| ParentRec {
                struct_name: p.struct_name.0,
                proj_fn: p.proj_fn.0,
                subobject: p.subobject as u32,
            }));
            let ro_s = name_pool.len() as u32;
            name_pool.extend_from_slice(&s.resolution_order);
            StructRec {
                key: k.0,
                field_names: [fn_s, s.field_names.len() as u32],
                fields: [f_s, s.fields.len() as u32],
                parents: [p_s, s.parents.len() as u32],
                res_order: [ro_s, s.resolution_order.len() as u32],
            }
        }).collect()
    };
    {
        let t = build_name_table(struct_recs.len(), |i| struct_recs[i].key);
        let b = build_bitset_bounded(struct_recs.iter().map(|r| Name(r.key)));
        map_descs[MAP_STRUCTURES] = push_map(&mut map_tables, &mut map_bits, &t, b.as_deref(), struct_recs.len());
    }

    // Map 4: sparse_cases_on
    let sc_recs: Vec<SparseCasesRec> = {
        let mut entries = info.sparse_cases_on.collect_entries();
        entries.sort_unstable_by_key(|(k, _)| *k);
        entries.iter().map(|(k, s)| {
            let cs = name_pool.len() as u32;
            name_pool.extend_from_slice(&s.ctors);
            SparseCasesRec {
                key: k.0,
                ind: s.ind.0,
                major_pos: s.major_pos,
                arity: s.arity,
                ctors_start: cs,
                ctors_len: s.ctors.len() as u32,
            }
        }).collect()
    };
    {
        let t = build_name_table(sc_recs.len(), |i| sc_recs[i].key);
        let b = build_bitset_bounded(sc_recs.iter().map(|r| Name(r.key)));
        map_descs[MAP_SPARSE_CASES] = push_map(&mut map_tables, &mut map_bits, &t, b.as_deref(), sc_recs.len());
    }

    // Map 5: congr_kinds
    let mut ck_bytes: Vec<u8> = Vec::new();
    let ck_recs: Vec<CongrKindsRec> = {
        let mut entries = info.congr_kinds.collect_entries();
        entries.sort_unstable_by_key(|(k, _)| *k);
        entries.iter().map(|(k, ks)| {
            let s = ck_bytes.len() as u32;
            ck_bytes.extend(ks.iter().map(|&kind| congr_arg_to_u8(kind)));
            CongrKindsRec { key: k.0, start: s, len: ks.len() as u32 }
        }).collect()
    };
    {
        let t = build_name_table(ck_recs.len(), |i| ck_recs[i].key);
        let b = build_bitset_bounded(ck_recs.iter().map(|r| Name(r.key)));
        map_descs[MAP_CONGR_KINDS] = push_map(&mut map_tables, &mut map_bits, &t, b.as_deref(), ck_recs.len());
    }

    // Map 6: structural_rec
    let sr_recs: Vec<U32MapRec> = {
        let mut entries = info.structural_rec.collect_entries();
        entries.sort_unstable_by_key(|(k, _)| *k);
        entries.iter().map(|&(k, v)| U32MapRec { key: k.0, val: v }).collect()
    };
    {
        let t = build_name_table(sr_recs.len(), |i| sr_recs[i].key);
        let b = build_bitset_bounded(sr_recs.iter().map(|r| Name(r.key)));
        map_descs[MAP_STRUCTURAL_REC] = push_map(&mut map_tables, &mut map_bits, &t, b.as_deref(), sr_recs.len());
    }

    // Map 7: aux_parent_projections
    let ap_recs: Vec<AuxParentRec> = {
        let mut entries = info.aux_parent_projections.collect_entries();
        entries.sort_unstable_by_key(|(k, _)| *k);
        entries.iter().map(|&(k, (nparams, from_class))| AuxParentRec {
            key: k.0, nparams, from_class: from_class as u32,
        }).collect()
    };
    {
        let t = build_name_table(ap_recs.len(), |i| ap_recs[i].key);
        let b = build_bitset_bounded(ap_recs.iter().map(|r| Name(r.key)));
        map_descs[MAP_AUX_PARENT_PROJ] = push_map(&mut map_tables, &mut map_bits, &t, b.as_deref(), ap_recs.len());
    }

    // Map 8: no_index_keys
    let mut ni_lists: Vec<RangeRec> = Vec::new();
    let mut ni_keys: Vec<KeyRec> = Vec::new();
    let ni_recs: Vec<NoIndexRec> = {
        let mut entries = info.no_index_keys.collect_entries();
        entries.sort_unstable_by_key(|(k, _)| *k);
        entries.iter().map(|((name, inv), lists)| {
            let ls = ni_lists.len() as u32;
            for ks in lists {
                let ks_s = ni_keys.len() as u32;
                ni_keys.extend(ks.iter().map(|k| k.rec()));
                ni_lists.push(RangeRec { start: ks_s, len: ks.len() as u32 });
            }
            NoIndexRec { name: name.0, inv: *inv as u32, lists_start: ls, lists_len: lists.len() as u32 }
        }).collect()
    };
    {
        let t = build_no_index_table(&ni_recs);
        let b = build_bitset_bounded(ni_recs.iter().map(|r| Name(r.name)));
        map_descs[MAP_NO_INDEX] = push_map(&mut map_tables, &mut map_bits, &t, b.as_deref(), ni_recs.len());
    }

    // Instances
    let inst_recs: Vec<InstRec> = info.instances.iter().map(|e| {
        let synth_start = u32_pool.len() as u32;
        let (prio, flag) = if let &[word] = e.prio {
            (word, 0)
        } else {
            u32_pool.extend_from_slice(e.prio);
            (e.prio.len() as u32, WIDE_PRIORITY)
        };
        u32_pool.extend_from_slice(e.synth_order);
        InstRec {
            name: e.name.0,
            class: e.class.0,
            prio,
            synth_start,
            synth_len: (u32_pool.len() as u32 - synth_start) | flag,
            scope: e.scope.map_or(u32::MAX, |s| s.0),
            module: e.module,
        }
    }).collect();

    // source_order + precomputed source_positions
    let source_order: &[u32] = &info.source_order;
    let mut source_pos: FxHashMap<u32, u32> = FxHashMap::default();
    for (i, &m) in source_order.iter().enumerate() {
        source_pos.insert(m, i as u32);
    }

    // Added log + RedIndex + DepSources + NamespaceIndex
    let mut added_recs: Vec<AddedRec> = Vec::with_capacity(info.added.len());
    let mut added_payload: Vec<u8> = Vec::new();
    let mut red_head_map: FxHashMap<Name, u32> = FxHashMap::default();
    let mut red_latest: FxHashMap<Name, (u32, Red)> = FxHashMap::default();
    let mut red_links: Vec<RedLinkRec> = Vec::new();
    let mut ns_head_map: FxHashMap<Name, u32> = FxHashMap::default();
    let mut ns_links: Vec<NsLinkRec> = Vec::new();
    let mut dep_source_runs: FxHashMap<u32, (Vec<RunRec>, u32, Vec<RunRec>, u32)> =
        FxHashMap::with_capacity_and_hasher(source_order.len(), Default::default());
    let push_run = |runs: &mut Vec<RunRec>, count: &mut u32, i: u32| {
        match runs.last_mut() {
            Some(r) if r.start + r.len == i => r.len += 1,
            _ => runs.push(RunRec { start: i, len: 1 }),
        }
        *count += 1;
    };

    let mut encode_added = |i: usize, module: u32, entry: &Added| -> std::io::Result<()> {
        let ds = dep_source_runs.entry(module).or_default();
        push_run(&mut ds.0, &mut ds.1, i as u32);
        let rec = match entry {
            &Added::Red(name, red) => {
                if let Some(&pos) = source_pos.get(&module) {
                    let prev = red_head_map.get(&name).copied().unwrap_or(u32::MAX);
                    let link = red_links.len() as u32;
                    red_links.push(RedLinkRec { source: pos, red: red_to_u32(red), prev });
                    red_head_map.insert(name, link);
                    red_latest
                        .entry(name)
                        .and_modify(|cur| {
                            if pos >= cur.0 {
                                *cur = (pos, red);
                            }
                        })
                        .or_insert((pos, red));
                }
                AddedRec { module, tag_and_flags: ADDED_RED | (red_to_u32(red) << 8), a: name.0, b: 0 }
            }
            &Added::ScopedRed { name, status, scope } => AddedRec {
                module,
                tag_and_flags: ADDED_SCOPED_RED | (red_to_u32(status) << 8),
                a: name.0,
                b: scope.0,
            },
            &Added::MatchPattern(name) => AddedRec { module, tag_and_flags: ADDED_MATCH_PATTERN, a: name.0, b: 0 },
            &Added::Coe { name, kind, num_args, coercee } if num_args <= u16::MAX as u32 && coercee <= u16::MAX as u32 => {
                AddedRec {
                    module,
                    tag_and_flags: ADDED_COE | (coe_kind_to_u32(kind) << 8),
                    a: name.0,
                    b: (num_args << 16) | coercee,
                }
            }
            &Added::Alias(a, t) => AddedRec { module, tag_and_flags: ADDED_ALIAS, a: a.0, b: t.0 },
            &Added::Namespace(n) => {
                let prev = ns_head_map.get(&n).copied().unwrap_or(NO_LINK);
                let link = ns_links.len() as u32;
                ns_links.push(NsLinkRec { module, prev });
                ns_head_map.insert(n, link);
                AddedRec { module, tag_and_flags: ADDED_NAMESPACE, a: n.0, b: 0 }
            }
            other => {
                let off = u32::try_from(added_payload.len()).expect("added_payload fits in u32");
                bincode::serialize_into(&mut added_payload, other).map_err(std::io::Error::other)?;
                let len = u32::try_from(added_payload.len() - off as usize).expect("added payload len fits in u32");
                AddedRec { module, tag_and_flags: ADDED_PAYLOAD, a: off, b: len }
            }
        };
        added_recs.push(rec);
        Ok(())
    };

    for i in 0..info.added.len() {
        if let Some((module, entry)) = info.added.extra_ref(i) {
            encode_added(i, *module, entry)?;
        } else {
            let (module, entry) = info.added.get_owned(i);
            encode_added(i, module, &entry)?;
        }
    }

    for i in 0..info.instance_records.min(inst_recs.len()) {
        let module = inst_recs[i].module;
        let ds = dep_source_runs.entry(module).or_default();
        push_run(&mut ds.2, &mut ds.3, i as u32);
    }
    for &module in source_order {
        dep_source_runs.entry(module).or_default();
    }

    // Build SEC_AUX_INDEXES sub-container, dropping each scratch vector as soon as it is copied.
    let mut aux_buf = vec![0u8; 8 * AUX_SUB_SECTIONS];
    let mut write_aux = |i: usize, bytes: &[u8]| {
        let (off, len) = write_aligned(&mut aux_buf, bytes);
        aux_buf[8 * i..8 * i + 4].copy_from_slice(&off.to_le_bytes());
        aux_buf[8 * i + 4..8 * i + 8].copy_from_slice(&len.to_le_bytes());
    };
    {
        let mut red_heads: Vec<RedHeadRec> = red_head_map
            .into_iter()
            .map(|(name, link)| RedHeadRec { name: name.0, link })
            .collect();
        red_heads.sort_unstable_by_key(|r| r.name);
        let red_table = build_name_table(red_heads.len(), |i| red_heads[i].name);
        let red_bits = build_bitset_bounded(red_heads.iter().map(|r| Name(r.name))).unwrap_or_default();
        write_aux(AUX_RED_TABLE, bytemuck::cast_slice(&red_table));
        write_aux(AUX_RED_HEADS, bytemuck::cast_slice(&red_heads));
        write_aux(AUX_RED_LINKS, bytemuck::cast_slice(&red_links));
        write_aux(AUX_RED_BITS, bytemuck::cast_slice(&red_bits));
    }
    drop(red_links);
    {
        let mut dep_source_vec: Vec<_> = dep_source_runs.into_iter().collect();
        dep_source_vec.sort_unstable_by_key(|&(module, _)| module);
        let mut dep_runs: Vec<RunRec> = Vec::new();
        let dep_sources: Vec<DepSourceRec> = dep_source_vec
            .into_iter()
            .map(|(module, (aruns, acnt, iruns, icnt))| {
                let pos = source_pos.get(&module).copied().unwrap_or(u32::MAX);
                let a_start = dep_runs.len() as u32;
                dep_runs.extend_from_slice(&aruns);
                let i_start = dep_runs.len() as u32;
                dep_runs.extend_from_slice(&iruns);
                DepSourceRec {
                    module,
                    pos,
                    added_runs_start: a_start,
                    added_runs_len: aruns.len() as u32,
                    added_count: acnt,
                    inst_runs_start: i_start,
                    inst_runs_len: iruns.len() as u32,
                    inst_count: icnt,
                }
            })
            .collect();
        write_aux(AUX_DEP_SOURCES, bytemuck::cast_slice(&dep_sources));
        write_aux(AUX_DEP_RUNS, bytemuck::cast_slice(&dep_runs));
    }
    drop(source_pos);
    {
        let mut ns_heads: Vec<NsHeadRec> = ns_head_map
            .into_iter()
            .map(|(name, link)| NsHeadRec { name: name.0, link })
            .collect();
        ns_heads.sort_unstable_by_key(|r| r.name);
        let ns_table = build_name_table(ns_heads.len(), |i| ns_heads[i].name);
        write_aux(AUX_NS_TABLE, bytemuck::cast_slice(&ns_table));
        write_aux(AUX_NS_HEADS, bytemuck::cast_slice(&ns_heads));
        write_aux(AUX_NS_LINKS, bytemuck::cast_slice(&ns_links));
    }
    drop(ns_links);
    {
        // Keep only `red.entries` that differ from the full-snapshot FlatRedIndex view (empty for normal snapshots).
        let mut red_entries = SharedMap::default();
        for (&name, &val) in &info.red.entries {
            if val != red_latest.get(&name).map(|&(_, r)| r) {
                red_entries.insert(name, val);
            }
        }
        // Also record any name present in `red_latest` whose current `info.red.get(&name)` differs (e.g. removed or empty view).
        for (&name, &(_, red)) in &red_latest {
            let current = info.red.get(&name).copied();
            if current != Some(red) {
                red_entries.insert(name, current);
            }
        }
        drop(red_latest);
        let tail = InfoTail {
            big_lits: info.big_lits.clone(),
            simprocs: info.simprocs.clone(),
            lib_entries: info.lib_entries.clone(),
            grind: info.grind.clone(),
            fun_inds: info.fun_inds.clone(),
            instance_records: info.instance_records,
            default_instance_records: info.default_instance_records,
            inst_keys: info.inst_keys.clone(),
            indirect_mod_uses: info.indirect_mod_uses.clone(),
            extra_mod_uses: info.extra_mod_uses.clone(),
            red_entries,
            red_extra: info.red.extra.clone(),
            scoped_instances: info.scoped_instances.clone(),
            default_instances: info.default_instances.clone(),
            match_patterns: info.match_patterns.clone(),
            coes: info.coes.clone(),
            aliases: info.aliases.clone(),
            custom_eliminators: info.custom_eliminators.clone(),
            ext_theorems: info.ext_theorems.clone(),
            refl_lemmas: info.refl_lemmas.clone(),
            monotone_lemmas: info.monotone_lemmas.clone(),
            unification_hints: info.unification_hints.clone(),
            congr_thms: info.congr_thms.clone(),
        };
        let tail_bytes = bincode::serialize(&tail).map_err(std::io::Error::other)?;
        drop(tail);
        write_aux(AUX_TAIL, &tail_bytes);
    }

    let sections: [&[u8]; NUM_SECTIONS] = [
        bytemuck::cast_slice(&set_descs),
        bytemuck::cast_slice(&set_bits),
        bytemuck::cast_slice(&set_sorted),
        bytemuck::cast_slice(&map_descs),
        bytemuck::cast_slice(&map_tables),
        bytemuck::cast_slice(&map_bits),
        bytemuck::cast_slice(&u32_pool),
        bytemuck::cast_slice(&name_pool),
        bytemuck::cast_slice(&class_recs),
        bytemuck::cast_slice(&proj_recs),
        bytemuck::cast_slice(&matcher_recs),
        bytemuck::cast_slice(&alt_infos),
        bytemuck::cast_slice(&overlaps),
        bytemuck::cast_slice(&struct_recs),
        bytemuck::cast_slice(&fields_pool),
        bytemuck::cast_slice(&parents_pool),
        bytemuck::cast_slice(&sc_recs),
        bytemuck::cast_slice(&ck_recs),
        &ck_bytes,
        bytemuck::cast_slice(&sr_recs),
        bytemuck::cast_slice(&ap_recs),
        bytemuck::cast_slice(&ni_recs),
        bytemuck::cast_slice(&ni_lists),
        bytemuck::cast_slice(&ni_keys),
        bytemuck::cast_slice(&inst_recs),
        bytemuck::cast_slice(source_order),
        bytemuck::cast_slice(&added_recs),
        &added_payload,
        &aux_buf,
    ];

    let header_len = 24 + 8 * NUM_SECTIONS;
    let mut header = vec![0u8; header_len];
    header[0..8].copy_from_slice(&stamp.to_le_bytes());
    header[8..16].copy_from_slice(&schema.to_le_bytes());
    header[16..20].copy_from_slice(&(NUM_SECTIONS as u32).to_le_bytes());
    header[20..24].copy_from_slice(&0u32.to_le_bytes());

    let mut at = header_len;
    let mut ranges = [(0u32, 0u32); NUM_SECTIONS];
    for (i, sec) in sections.iter().enumerate() {
        at = (at + 7) & !7;
        let off = u32::try_from(at).expect("elab.bin offset fits in u32");
        let len = u32::try_from(sec.len()).expect("elab.bin section len fits in u32");
        ranges[i] = (off, len);
        header[24 + 8 * i..28 + 8 * i].copy_from_slice(&off.to_le_bytes());
        header[28 + 8 * i..32 + 8 * i].copy_from_slice(&len.to_le_bytes());
        at += sec.len();
    }

    crate::env::replace_with(path, |file| {
        let mut w = std::io::BufWriter::with_capacity(1 << 16, file);
        w.write_all(&header)?;
        let mut pos = header_len;
        let zeros = [0u8; 8];
        for (i, sec) in sections.iter().enumerate() {
            let off = ranges[i].0 as usize;
            if off > pos {
                w.write_all(&zeros[..off - pos])?;
                pos = off;
            }
            w.write_all(sec)?;
            pos += sec.len();
        }
        w.flush()
    })
}


fn validate_elab_contents(flat: &FlatInfo, path: &Path) -> Result<(), String> {
    let check_range = |start: u32, len: u32, total: usize, what: &str| -> Result<(), String> {
        if (start as usize).checked_add(len as usize).is_none_or(|e| e > total) {
            return Err(format!("{}: {what} range out of bounds", path.display()));
        }
        Ok(())
    };

    let u32_pool_len = flat.slice::<u32>(SEC_U32_POOL).len();
    let name_pool_len = flat.slice::<Name>(SEC_NAME_POOL).len();
    let alt_infos_len = flat.slice::<AltInfoRec>(SEC_ALT_INFOS).len();
    let overlaps = flat.slice::<OverlapRec>(SEC_OVERLAPS);
    let fields_len = flat.slice::<FieldRec>(SEC_FIELDS).len();
    let parents_len = flat.slice::<ParentRec>(SEC_PARENTS).len();
    let congr_bytes = flat.raw(SEC_CONGR_KIND_BYTES);
    let no_index_lists = flat.slice::<RangeRec>(SEC_NO_INDEX_LISTS);
    let no_index_keys = flat.slice::<KeyRec>(SEC_NO_INDEX_KEYS);
    let added_payload = flat.raw(SEC_ADDED_PAYLOAD);
    let added_recs = flat.slice::<AddedRec>(SEC_ADDED_RECS);
    let inst_recs = flat.slice::<InstRec>(SEC_INSTANCES);

    for r in flat.slice::<ClassRec>(SEC_CLASSES) {
        check_range(r.out_start, r.out_len, u32_pool_len, "class out")?;
        check_range(r.level_start, r.level_len, u32_pool_len, "class level")?;
    }
    for r in flat.slice::<MatcherRec>(SEC_MATCHERS) {
        check_range(r.alt_num_params[0], r.alt_num_params[1], u32_pool_len, "matcher alt_num_params")?;
        check_range(r.alt_infos[0], r.alt_infos[1], alt_infos_len, "matcher alt_infos")?;
        check_range(r.discr_hnames[0], r.discr_hnames[1], u32_pool_len, "matcher discr_hnames")?;
        check_range(r.overlaps[0], r.overlaps[1], overlaps.len(), "matcher overlaps")?;
    }
    for r in overlaps {
        check_range(r.start, r.len, u32_pool_len, "overlap")?;
    }
    for r in flat.slice::<StructRec>(SEC_STRUCTURES) {
        check_range(r.field_names[0], r.field_names[1], name_pool_len, "struct field_names")?;
        check_range(r.fields[0], r.fields[1], fields_len, "struct fields")?;
        check_range(r.parents[0], r.parents[1], parents_len, "struct parents")?;
        check_range(r.res_order[0], r.res_order[1], name_pool_len, "struct res_order")?;
    }
    for r in flat.slice::<SparseCasesRec>(SEC_SPARSE_CASES) {
        check_range(r.ctors_start, r.ctors_len, name_pool_len, "sparse_cases ctors")?;
    }
    for r in flat.slice::<CongrKindsRec>(SEC_CONGR_KINDS) {
        check_range(r.start, r.len, congr_bytes.len(), "congr_kinds")?;
    }
    for &b in congr_bytes {
        if b > 5 {
            return Err(format!("{}: invalid CongrArgKind tag {b}", path.display()));
        }
    }
    for r in flat.slice::<NoIndexRec>(SEC_NO_INDEX) {
        check_range(r.lists_start, r.lists_len, no_index_lists.len(), "no_index lists")?;
    }
    for r in no_index_lists {
        check_range(r.start, r.len, no_index_keys.len(), "no_index keys")?;
    }
    for k in no_index_keys {
        if !k.is_valid() {
            return Err(format!("{}: invalid no_index key tag", path.display()));
        }
    }
    for r in inst_recs {
        let len = r.synth_len & !WIDE_PRIORITY;
        check_range(r.synth_start, len, u32_pool_len, "inst synth_order")?;
        if r.synth_len & WIDE_PRIORITY != 0
            && (r.prio < 2 || r.prio > len || flat.u32_pool([r.synth_start, len])[0] == 0)
        {
            return Err(format!("{}: invalid wide instance priority", path.display()));
        }
    }
    for r in added_recs {
        let tag = r.tag_and_flags & 0xff;
        let flags = (r.tag_and_flags >> 8) & 0xff;
        match tag {
            ADDED_RED | ADDED_SCOPED_RED => {
                if flags > 4 {
                    return Err(format!("{}: invalid Added Red flag {flags}", path.display()));
                }
            }
            ADDED_COE => {
                if flags > 2 {
                    return Err(format!("{}: invalid Added CoeKind flag {flags}", path.display()));
                }
            }
            ADDED_MATCH_PATTERN | ADDED_ALIAS | ADDED_NAMESPACE => {}
            ADDED_PAYLOAD => {
                check_range(r.a, r.b, added_payload.len(), "added payload")?;
                let bytes = &added_payload[r.a as usize..(r.a as usize + r.b as usize)];
                if bincode::deserialize::<Added>(bytes).is_err() {
                    return Err(format!("{}: corrupt Added payload", path.display()));
                }
            }
            _ => return Err(format!("{}: invalid Added tag {tag}", path.display())),
        }
    }
    let red_heads = flat.aux_slice::<RedHeadRec>(AUX_RED_HEADS);
    let red_links = flat.aux_slice::<RedLinkRec>(AUX_RED_LINKS);
    for h in red_heads {
        if h.link != u32::MAX && (h.link as usize) >= red_links.len() {
            return Err(format!("{}: red head link out of bounds", path.display()));
        }
    }
    for (idx, l) in red_links.iter().enumerate() {
        if l.red > 4 {
            return Err(format!("{}: invalid red link tag {}", path.display(), l.red));
        }
        if l.prev != u32::MAX && (l.prev as usize) >= idx {
            return Err(format!("{}: red link {idx} non-acyclic prev {}", path.display(), l.prev));
        }
    }
    let ns_heads = flat.aux_slice::<NsHeadRec>(AUX_NS_HEADS);
    let ns_links = flat.aux_slice::<NsLinkRec>(AUX_NS_LINKS);
    for h in ns_heads {
        if h.link != NO_LINK && (h.link as usize) >= ns_links.len() {
            return Err(format!("{}: ns head link out of bounds", path.display()));
        }
    }
    for (idx, l) in ns_links.iter().enumerate() {
        if l.prev != NO_LINK && (l.prev as usize) >= idx {
            return Err(format!("{}: ns link {idx} non-acyclic prev {}", path.display(), l.prev));
        }
    }
    let dep_runs = flat.aux_slice::<RunRec>(AUX_DEP_RUNS);
    for ds in flat.aux_slice::<DepSourceRec>(AUX_DEP_SOURCES) {
        check_range(ds.added_runs_start, ds.added_runs_len, dep_runs.len(), "dep added_runs")?;
        check_range(ds.inst_runs_start, ds.inst_runs_len, dep_runs.len(), "dep inst_runs")?;
        for rr in &dep_runs[ds.added_runs_start as usize..(ds.added_runs_start + ds.added_runs_len) as usize] {
            check_range(rr.start, rr.len, added_recs.len(), "dep added run")?;
        }
        for rr in &dep_runs[ds.inst_runs_start as usize..(ds.inst_runs_start + ds.inst_runs_len) as usize] {
            check_range(rr.start, rr.len, inst_recs.len(), "dep inst run")?;
        }
    }

    // Validate hash-table lookup completeness and membership bitsets for all 9 flat maps
    // plus AUX_RED_TABLE / red_bits and AUX_NS_TABLE so collect_entries / lookups cannot panic.
    let check_name_map = |map_idx: usize, count: usize, key_of: &dyn Fn(usize) -> u32, label: &str| -> Result<(), String> {
        let m = flat.0.maps[map_idx];
        if count == 0 {
            return Ok(());
        }
        let table: &[u32] = bytemuck::cast_slice(&flat.0.backing[m.table_off..m.table_off + m.table_byte_len]);
        let occupied = table.iter().filter(|&&e| e != 0).count();
        if occupied != count {
            return Err(format!("{}: {label} table occupancy {occupied} != {count}", path.display()));
        }
        for idx in 0..count {
            let key = Name(key_of(idx));
            if !flat.map_may_contain(map_idx, key) {
                return Err(format!("{}: {label} bitset missing entry {idx}", path.display()));
            }
            if flat.probe_table_only(m, key, key_of) != Some(idx) {
                return Err(format!("{}: {label} table missing entry {idx}", path.display()));
            }
        }
        Ok(())
    };
    let classes = flat.slice::<ClassRec>(SEC_CLASSES);
    check_name_map(MAP_CLASSES, classes.len(), &|i| classes[i].key, "classes")?;
    let projections = flat.slice::<ProjRec>(SEC_PROJECTIONS);
    check_name_map(MAP_PROJECTIONS, projections.len(), &|i| projections[i].key, "projections")?;
    let matchers = flat.slice::<MatcherRec>(SEC_MATCHERS);
    check_name_map(MAP_MATCHERS, matchers.len(), &|i| matchers[i].key, "matchers")?;
    let structures = flat.slice::<StructRec>(SEC_STRUCTURES);
    check_name_map(MAP_STRUCTURES, structures.len(), &|i| structures[i].key, "structures")?;
    let sparse_cases = flat.slice::<SparseCasesRec>(SEC_SPARSE_CASES);
    check_name_map(MAP_SPARSE_CASES, sparse_cases.len(), &|i| sparse_cases[i].key, "sparse_cases")?;
    let congr_kinds = flat.slice::<CongrKindsRec>(SEC_CONGR_KINDS);
    check_name_map(MAP_CONGR_KINDS, congr_kinds.len(), &|i| congr_kinds[i].key, "congr_kinds")?;
    let structural_rec = flat.slice::<U32MapRec>(SEC_STRUCTURAL_REC);
    check_name_map(MAP_STRUCTURAL_REC, structural_rec.len(), &|i| structural_rec[i].key, "structural_rec")?;
    let aux_parent = flat.slice::<AuxParentRec>(SEC_AUX_PARENT_PROJ);
    check_name_map(MAP_AUX_PARENT_PROJ, aux_parent.len(), &|i| aux_parent[i].key, "aux_parent_proj")?;

    let no_index = flat.slice::<NoIndexRec>(SEC_NO_INDEX);
    if !no_index.is_empty() {
        let m = flat.0.maps[MAP_NO_INDEX];
        let table: &[u32] = bytemuck::cast_slice(&flat.0.backing[m.table_off..m.table_off + m.table_byte_len]);
        let occupied = table.iter().filter(|&&e| e != 0).count();
        if occupied != no_index.len() {
            return Err(format!("{}: no_index table occupancy {occupied} != {}", path.display(), no_index.len()));
        }
        let mask = table.len() - 1;
        for (idx, r) in no_index.iter().enumerate() {
            if r.inv > 1 || !flat.map_may_contain(MAP_NO_INDEX, Name(r.name)) {
                return Err(format!("{}: no_index entry {idx} invalid or missing in bitset", path.display()));
            }
            let mut slot = no_index_hash(r.name, r.inv) & mask;
            loop {
                let entry = table[slot];
                if entry == 0 {
                    return Err(format!("{}: no_index table missing entry {idx}", path.display()));
                }
                if (entry - 1) as usize == idx {
                    break;
                }
                slot = (slot + 1) & mask;
            }
        }
    }

    let red_table = flat.aux_slice::<u32>(AUX_RED_TABLE);
    if !red_heads.is_empty() {
        if red_table.is_empty() || red_table.iter().filter(|&&e| e != 0).count() != red_heads.len() {
            return Err(format!("{}: red table occupancy mismatch", path.display()));
        }
        for h in red_heads {
            if flat.red_head(Name(h.name)) != Some(h.link) {
                return Err(format!("{}: red head/bitset lookup mismatch", path.display()));
            }
        }
    }
    let ns_table = flat.aux_slice::<u32>(AUX_NS_TABLE);
    if !ns_heads.is_empty() {
        if ns_table.is_empty() || ns_table.iter().filter(|&&e| e != 0).count() != ns_heads.len() {
            return Err(format!("{}: ns table occupancy mismatch", path.display()));
        }
        let mask = ns_table.len() - 1;
        for (idx, h) in ns_heads.iter().enumerate() {
            let mut slot = name_hash(h.name) & mask;
            loop {
                let entry = ns_table[slot];
                if entry == 0 {
                    return Err(format!("{}: ns table missing entry {idx}", path.display()));
                }
                if (entry - 1) as usize == idx {
                    break;
                }
                slot = (slot + 1) & mask;
            }
        }
    }
    Ok(())
}

pub(super) fn read_elab(dir: &Path, stamp: u64, schema: u64) -> Info {
    try_read_elab(dir, stamp, schema, false).unwrap_or_else(|e| panic!("{e}"))
}

pub(super) fn try_read_elab(dir: &Path, stamp: u64, schema: u64, validate_contents: bool) -> Result<Info, String> {
    let path = dir.join("elab.bin");
    let file = std::fs::File::open(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mmap = crate::artifact::map_immutable(&file).map_err(|e| format!("{}: {e}", path.display()))?;
    mmap.advise(memmap2::Advice::Random).map_err(|e| format!("{}: {e}", path.display()))?;
    let mmap = Arc::new(mmap);
    let data: &[u8] = &mmap;
    if data.len() < 24 + 8 * NUM_SECTIONS {
        return Err(format!("{}: truncated elab.bin header", path.display()));
    }
    let saved = u64::from_le_bytes(data[0..8].try_into().unwrap());
    if saved != stamp {
        return Err(format!("{} was built against another name table; rebuild the snapshot with build-env", path.display()));
    }
    let saved_schema = u64::from_le_bytes(data[8..16].try_into().unwrap());
    if saved_schema != schema {
        return Err(format!("{} was written by an elaborator with other data types; rebuild it with build-meta", path.display()));
    }
    let num_sec = u32::from_le_bytes(data[16..20].try_into().unwrap()) as usize;
    if num_sec != NUM_SECTIONS {
        return Err(format!("{}: unexpected elab.bin section count {num_sec}", path.display()));
    }

    let mut ranges = [(0usize, 0usize); NUM_SECTIONS];
    for (i, r) in ranges.iter_mut().enumerate() {
        let off = u32::from_le_bytes(data[24 + 8 * i..28 + 8 * i].try_into().unwrap()) as usize;
        let len = u32::from_le_bytes(data[28 + 8 * i..32 + 8 * i].try_into().unwrap()) as usize;
        let end = off.checked_add(len).ok_or_else(|| format!("{}: elab.bin section {i} overflow", path.display()))?;
        if end > data.len() {
            return Err(format!("{}: elab.bin section {i} out of bounds", path.display()));
        }
        *r = (off, len);
    }

    let (aux_off, aux_len) = ranges[SEC_AUX_INDEXES];
    let aux_data = &data[aux_off..aux_off + aux_len];
    if aux_data.len() < 8 * AUX_SUB_SECTIONS {
        return Err(format!("{}: truncated aux index header", path.display()));
    }
    let mut aux_ranges = [(0usize, 0usize); AUX_SUB_SECTIONS];
    for (i, r) in aux_ranges.iter_mut().enumerate() {
        let rel = u32::from_le_bytes(aux_data[8 * i..8 * i + 4].try_into().unwrap()) as usize;
        let len = u32::from_le_bytes(aux_data[8 * i + 4..8 * i + 8].try_into().unwrap()) as usize;
        let end = rel.checked_add(len).ok_or_else(|| format!("{}: elab.bin aux section {i} overflow", path.display()))?;
        if end > aux_data.len() {
            return Err(format!("{}: elab.bin aux section {i} out of bounds", path.display()));
        }
        *r = (aux_off + rel, len);
    }

    let sec_slice = |sec: usize| &data[ranges[sec].0..ranges[sec].0 + ranges[sec].1];
    let aux_slice = |sub: usize| &data[aux_ranges[sub].0..aux_ranges[sub].0 + aux_ranges[sub].1];

    let set_descs: &[SetDesc] = bytemuck::try_cast_slice(sec_slice(SEC_SET_DESCS))
        .map_err(|e| format!("{}: set_descs: {e}", path.display()))?;
    if set_descs.len() != NUM_SETS {
        return Err(format!("{}: set_descs len mismatch", path.display()));
    }
    let set_bits_all: &[u64] = bytemuck::try_cast_slice(sec_slice(SEC_SET_BITS))
        .map_err(|e| format!("{}: set_bits: {e}", path.display()))?;
    let set_sorted_all: &[Name] = bytemuck::try_cast_slice(sec_slice(SEC_SET_SORTED))
        .map_err(|e| format!("{}: set_sorted: {e}", path.display()))?;
    let mut sets = [FlatSet { kind: SET_BITS as u8, len: 0, off: 0, byte_len: 0 }; NUM_SETS];
    for (i, &d) in set_descs.iter().enumerate() {
        sets[i] = match d.kind {
            SET_EMPTY => FlatSet { kind: SET_BITS as u8, len: 0, off: 0, byte_len: 0 },
            SET_BITS => {
                let start = d.start as usize;
                let count = d.count as usize;
                let end = start.checked_add(count).ok_or_else(|| format!("{}: set_bits range overflow", path.display()))?;
                if end > set_bits_all.len() {
                    return Err(format!("{}: set {i} bits out of bounds", path.display()));
                }
                FlatSet {
                    kind: SET_BITS as u8,
                    len: d.len,
                    off: ranges[SEC_SET_BITS].0 + start * 8,
                    byte_len: count * 8,
                }
            }
            SET_SORTED => {
                let start = d.start as usize;
                let count = d.count as usize;
                let end = start.checked_add(count).ok_or_else(|| format!("{}: set_sorted range overflow", path.display()))?;
                if end > set_sorted_all.len() {
                    return Err(format!("{}: set {i} sorted out of bounds", path.display()));
                }
                FlatSet {
                    kind: SET_SORTED as u8,
                    len: d.len,
                    off: ranges[SEC_SET_SORTED].0 + start * 4,
                    byte_len: count * 4,
                }
            }
            other => return Err(format!("{}: invalid set kind {other}", path.display())),
        };
    }

    let map_descs: &[MapDesc] = bytemuck::try_cast_slice(sec_slice(SEC_MAP_DESCS))
        .map_err(|e| format!("{}: map_descs: {e}", path.display()))?;
    if map_descs.len() != NUM_MAPS {
        return Err(format!("{}: map_descs len mismatch", path.display()));
    }
    let map_tables_all: &[u32] = bytemuck::try_cast_slice(sec_slice(SEC_MAP_TABLES))
        .map_err(|e| format!("{}: map_tables: {e}", path.display()))?;
    let map_bits_all: &[u64] = bytemuck::try_cast_slice(sec_slice(SEC_MAP_BITS))
        .map_err(|e| format!("{}: map_bits: {e}", path.display()))?;
    let _ = bytemuck::try_cast_slice::<u8, u32>(sec_slice(SEC_U32_POOL)).map_err(|e| format!("{}: u32_pool: {e}", path.display()))?;
    let _ = bytemuck::try_cast_slice::<u8, Name>(sec_slice(SEC_NAME_POOL)).map_err(|e| format!("{}: name_pool: {e}", path.display()))?;
    let map_rec_lens = [
        bytemuck::try_cast_slice::<u8, ClassRec>(sec_slice(SEC_CLASSES)).map_err(|e| format!("{}: classes: {e}", path.display()))?.len(),
        bytemuck::try_cast_slice::<u8, ProjRec>(sec_slice(SEC_PROJECTIONS)).map_err(|e| format!("{}: projections: {e}", path.display()))?.len(),
        bytemuck::try_cast_slice::<u8, MatcherRec>(sec_slice(SEC_MATCHERS)).map_err(|e| format!("{}: matchers: {e}", path.display()))?.len(),
        bytemuck::try_cast_slice::<u8, StructRec>(sec_slice(SEC_STRUCTURES)).map_err(|e| format!("{}: structures: {e}", path.display()))?.len(),
        bytemuck::try_cast_slice::<u8, SparseCasesRec>(sec_slice(SEC_SPARSE_CASES)).map_err(|e| format!("{}: sparse_cases: {e}", path.display()))?.len(),
        bytemuck::try_cast_slice::<u8, CongrKindsRec>(sec_slice(SEC_CONGR_KINDS)).map_err(|e| format!("{}: congr_kinds: {e}", path.display()))?.len(),
        bytemuck::try_cast_slice::<u8, U32MapRec>(sec_slice(SEC_STRUCTURAL_REC)).map_err(|e| format!("{}: structural_rec: {e}", path.display()))?.len(),
        bytemuck::try_cast_slice::<u8, AuxParentRec>(sec_slice(SEC_AUX_PARENT_PROJ)).map_err(|e| format!("{}: aux_parent_proj: {e}", path.display()))?.len(),
        bytemuck::try_cast_slice::<u8, NoIndexRec>(sec_slice(SEC_NO_INDEX)).map_err(|e| format!("{}: no_index: {e}", path.display()))?.len(),
    ];
    let _ = bytemuck::try_cast_slice::<u8, AltInfoRec>(sec_slice(SEC_ALT_INFOS)).map_err(|e| format!("{}: alt_infos: {e}", path.display()))?;
    let _ = bytemuck::try_cast_slice::<u8, OverlapRec>(sec_slice(SEC_OVERLAPS)).map_err(|e| format!("{}: overlaps: {e}", path.display()))?;
    let _ = bytemuck::try_cast_slice::<u8, FieldRec>(sec_slice(SEC_FIELDS)).map_err(|e| format!("{}: fields: {e}", path.display()))?;
    let _ = bytemuck::try_cast_slice::<u8, ParentRec>(sec_slice(SEC_PARENTS)).map_err(|e| format!("{}: parents: {e}", path.display()))?;
    let _ = bytemuck::try_cast_slice::<u8, RangeRec>(sec_slice(SEC_NO_INDEX_LISTS)).map_err(|e| format!("{}: no_index_lists: {e}", path.display()))?;
    let _ = bytemuck::try_cast_slice::<u8, KeyRec>(sec_slice(SEC_NO_INDEX_KEYS)).map_err(|e| format!("{}: no_index_keys: {e}", path.display()))?;
    let _ = bytemuck::try_cast_slice::<u8, InstRec>(sec_slice(SEC_INSTANCES)).map_err(|e| format!("{}: instances: {e}", path.display()))?;
    let _ = bytemuck::try_cast_slice::<u8, u32>(sec_slice(SEC_SOURCE_ORDER)).map_err(|e| format!("{}: source_order: {e}", path.display()))?;
    let _ = bytemuck::try_cast_slice::<u8, AddedRec>(sec_slice(SEC_ADDED_RECS)).map_err(|e| format!("{}: added_recs: {e}", path.display()))?;
    let mut maps = [FlatMap { recs_len: 0, bits_off: 0, bits_byte_len: 0, table_off: 0, table_byte_len: 0 }; NUM_MAPS];
    for (i, &d) in map_descs.iter().enumerate() {
        let recs_len = d.recs_len as usize;
        if recs_len != map_rec_lens[i] {
            return Err(format!("{}: map {i} record count mismatch", path.display()));
        }
        let b_start = d.bits_start as usize;
        let b_len = d.bits_len as usize;
        if b_start.checked_add(b_len).is_none_or(|e| e > map_bits_all.len()) {
            return Err(format!("{}: map {i} bits out of bounds", path.display()));
        }
        let t_start = d.table_start as usize;
        let t_len = d.table_len as usize;
        if t_start.checked_add(t_len).is_none_or(|e| e > map_tables_all.len()) {
            return Err(format!("{}: map {i} table out of bounds", path.display()));
        }
        if recs_len > 0 {
            if !t_len.is_power_of_two() {
                return Err(format!("{}: map {i} table len {t_len} not power of two", path.display()));
            }
            if validate_contents {
                let table = &map_tables_all[t_start..t_start + t_len];
                let mut has_empty = false;
                for &entry in table {
                    if entry == 0 {
                        has_empty = true;
                    } else if (entry - 1) as usize >= recs_len {
                        return Err(format!("{}: map {i} table entry out of bounds", path.display()));
                    }
                }
                if !has_empty {
                    return Err(format!("{}: map {i} table has no empty slot", path.display()));
                }
            }
        }
        maps[i] = FlatMap {
            recs_len,
            bits_off: ranges[SEC_MAP_BITS].0 + b_start * 8,
            bits_byte_len: b_len * 8,
            table_off: ranges[SEC_MAP_TABLES].0 + t_start * 4,
            table_byte_len: t_len * 4,
        };
    }

    let check_aux_ht = |table: &[u32], limit: usize, label: &str| -> Result<(), String> {
        if table.is_empty() {
            return Ok(());
        }
        if !table.len().is_power_of_two() {
            return Err(format!("{}: {label} table not power of two", path.display()));
        }
        if validate_contents {
            let mut has_empty = false;
            for &entry in table {
                if entry == 0 {
                    has_empty = true;
                } else if (entry - 1) as usize >= limit {
                    return Err(format!("{}: {label} table entry out of bounds", path.display()));
                }
            }
            if !has_empty {
                return Err(format!("{}: {label} table has no empty slot", path.display()));
            }
        }
        Ok(())
    };
    let red_table = bytemuck::try_cast_slice::<u8, u32>(aux_slice(AUX_RED_TABLE))
        .map_err(|e| format!("{}: red_table: {e}", path.display()))?;
    let red_heads = bytemuck::try_cast_slice::<u8, RedHeadRec>(aux_slice(AUX_RED_HEADS))
        .map_err(|e| format!("{}: red_heads: {e}", path.display()))?;
    check_aux_ht(red_table, red_heads.len(), "red")?;
    let _ = bytemuck::try_cast_slice::<u8, RedLinkRec>(aux_slice(AUX_RED_LINKS))
        .map_err(|e| format!("{}: red_links: {e}", path.display()))?;
    let _ = bytemuck::try_cast_slice::<u8, DepSourceRec>(aux_slice(AUX_DEP_SOURCES))
        .map_err(|e| format!("{}: dep_sources: {e}", path.display()))?;
    let _ = bytemuck::try_cast_slice::<u8, RunRec>(aux_slice(AUX_DEP_RUNS))
        .map_err(|e| format!("{}: dep_runs: {e}", path.display()))?;
    let ns_table = bytemuck::try_cast_slice::<u8, u32>(aux_slice(AUX_NS_TABLE))
        .map_err(|e| format!("{}: ns_table: {e}", path.display()))?;
    let ns_heads = bytemuck::try_cast_slice::<u8, NsHeadRec>(aux_slice(AUX_NS_HEADS))
        .map_err(|e| format!("{}: ns_heads: {e}", path.display()))?;
    check_aux_ht(ns_table, ns_heads.len(), "ns")?;
    let _ = bytemuck::try_cast_slice::<u8, NsLinkRec>(aux_slice(AUX_NS_LINKS))
        .map_err(|e| format!("{}: ns_links: {e}", path.display()))?;
    let _ = bytemuck::try_cast_slice::<u8, u64>(aux_slice(AUX_RED_BITS))
        .map_err(|e| format!("{}: red_bits: {e}", path.display()))?;
    let red_bits = aux_ranges[AUX_RED_BITS];

    let flat = FlatInfo(Arc::new(FlatInfoInner { backing: mmap, ranges, aux_ranges, sets, maps, red_bits }));

    if validate_contents {
        validate_elab_contents(&flat, &path)?;
    }

    let tail: InfoTail = bincode::deserialize(flat.aux_raw(AUX_TAIL))
        .map_err(|e| format!("{}: elab.bin tail: {e}", path.display()))?;
    let simp_sets = super::SimpSets::try_map(&dir.join("simp.bin"), stamp, validate_contents)?;
    let inst_trie = crate::meta::discr::InstTrie::try_map(&dir.join("inst.bin"), stamp, schema, validate_contents)?;
    if validate_contents {
        inst_trie
            .validate_vals_lt(flat.inst_len())
            .map_err(|e| format!("{}: {e}", dir.join("inst.bin").display()))?;
    }

    let source_order_vec = flat.source_order().to_vec();
    let num_sources = source_order_vec.len();
    let mut all_sources = vec![u64::MAX; num_sources.div_ceil(64)];
    if num_sources % 64 != 0 && let Some(last) = all_sources.last_mut() {
        *last = (1u64 << (num_sources % 64)) - 1;
    }

    let red = Reducibility::from_flat(tail.red_entries, RedIndex::from_flat(flat.clone()), all_sources, tail.red_extra);

    let inst_indexed = flat.inst_len().min(tail.instance_records);
    Ok(Info {
        view: None,
        big_lits: tail.big_lits,
        simp_sets: simp_sets.into(),
        simp_data: Default::default(),
        saved_simp: Default::default(),
        simp_entries: Default::default(),
        simp_restage_delta: None,
        inst_restage_delta: None,
        simprocs: tail.simprocs,
        lib_entries: tail.lib_entries,
        grind: tail.grind,
        fun_inds: tail.fun_inds,
        red,
        instances: InstVec::from_mapped(flat.clone()),
        instance_records: tail.instance_records,
        default_instance_records: tail.default_instance_records,
        inst_keys: tail.inst_keys,
        added: AddedLog::from_mapped(flat.clone()),
        namespace_flat: Some(flat.clone()),
        namespace_heads: Default::default(),
        namespace_links: Default::default(),
        namespace_indexed: flat.added_len(),
        source_order: source_order_vec.into(),
        inst_trie,
        inst_view: Default::default(),
        inst_private: Default::default(),
        scoped_instances: tail.scoped_instances,
        default_instances: tail.default_instances,
        classes: ClassMap::from_mapped(flat.clone()),
        structures: StructMap::from_mapped(flat.clone()),
        aux_parent_projections: AuxParentProjMap::from_mapped(flat.clone()),
        projections: ProjMap::from_mapped(flat.clone()),
        matchers: MatcherMap::from_mapped(flat.clone()),
        sparse_cases_on: SparseCasesMap::from_mapped(flat.clone()),
        congr_kinds: CongrKindsMap::from_mapped(flat.clone()),
        aux_recursors: InfoNameSet::from_mapped(flat.clone(), SET_AUX_RECURSORS),
        match_patterns: tail.match_patterns,
        no_confusion: InfoNameSet::from_mapped(flat.clone(), SET_NO_CONFUSION),
        elab_as_elim: InfoNameSet::from_mapped(flat.clone(), SET_ELAB_AS_ELIM),
        elab_without_expected_type: InfoNameSet::from_mapped(flat.clone(), SET_ELAB_WITHOUT_EXPECTED_TYPE),
        coes: tail.coes,
        coe_decls: InfoNameSet::from_mapped(flat.clone(), SET_COE_DECLS),
        aliases: tail.aliases,
        protected: InfoNameSet::from_mapped(flat.clone(), SET_PROTECTED),
        namespaces: flat.namespaces_set(),
        recursive: InfoNameSet::from_mapped(flat.clone(), SET_RECURSIVE),
        structural_rec: StructuralRecMap::from_mapped(flat.clone()),
        extra_mod_uses: tail.extra_mod_uses,
        indirect_mod_uses: tail.indirect_mod_uses,
        custom_eliminators: tail.custom_eliminators,
        entry_rank: Default::default(),
        ext_theorems: tail.ext_theorems,
        refl_lemmas: tail.refl_lemmas,
        monotone_lemmas: tail.monotone_lemmas,
        unification_hints: tail.unification_hints,
        congr_thms: tail.congr_thms,
        no_index_keys: NoIndexMap::from_mapped(flat.clone()),
        defeq: InfoNameSet::from_mapped(flat.clone(), SET_DEFEQ),
        backward_defeq: InfoNameSet::from_mapped(flat.clone(), SET_BACKWARD_DEFEQ),
        wf_rec: InfoNameSet::from_mapped(flat.clone(), SET_WF_REC),
        partial_fixpoint: InfoNameSet::from_mapped(flat.clone(), SET_PARTIAL_FIXPOINT),
        views: super::Views::from_flat(flat, inst_indexed).into(),
        in_lane: false,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::info::{CoeInfo, CongrThm, ExtEntry, UnificationHintEntry};
    use crate::name::Names;

    fn tmp_dir(tag: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("leap-flat-info-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn flat_info_full_round_trip_mutate_and_resave() {
        let mut names = Names::fresh();
        let mut info = Info::default();

        // Populate dense/sparse sets (normal IDs -> SET_BITS; huge synthetic ID -> SET_SORTED fallback).
        for i in 1..=2500u32 {
            info.protected.insert(Name(i * 2));
            info.defeq.insert(Name(i * 2 + 1));
        }
        info.backward_defeq.insert(Name(10));
        info.backward_defeq.insert(Name(100_000_000));
        info.aux_recursors.insert(Name(20));
        info.no_confusion.insert(Name(30));
        info.elab_as_elim.insert(Name(40));
        info.elab_without_expected_type.insert(Name(50));
        info.coe_decls.insert(Name(60));
        info.wf_rec.insert(Name(70));
        info.partial_fixpoint.insert(Name(80));
        info.recursive.insert(Name(90));

        // Populate all 9 metadata maps.
        info.classes.insert(Name(100), ClassInfo { out_params: vec![0, 2], out_level_params: vec![1] });
        info.projections.insert(Name(101), ProjInfo { ctor: Name(102), nparams: 3, i: 1, from_class: true });
        info.matchers.insert(Name(103), MatcherInfo {
            num_params: 2,
            num_discrs: 1,
            alt_num_params: vec![0, 2],
            alt_infos: vec![
                AltInfo { num_fields: 0, num_overlaps: 0, has_unit_thunk: true },
                AltInfo { num_fields: 2, num_overlaps: 1, has_unit_thunk: false },
            ],
            uelim_pos: Some(0),
            discr_hnames: vec![Some(Name(104)), None],
            overlaps: vec![(1, vec![0])],
        });
        info.structures.insert(Name(105), StructInfo {
            field_names: vec![Name(106), Name(107)],
            fields: vec![
                FieldInfo { name: Name(106), proj_fn: Name(108), subobject: None, bi: BI::Default },
                FieldInfo { name: Name(107), proj_fn: Name(109), subobject: Some(Name(110)), bi: BI::Inst },
            ],
            parents: vec![ParentInfo { struct_name: Name(110), subobject: true, proj_fn: Name(109) }],
            resolution_order: vec![Name(105), Name(110)],
        });
        info.sparse_cases_on.insert(Name(111), SparseCasesOnInfo {
            ind: Name(112), major_pos: 4, arity: 6, ctors: vec![Name(113), Name(114)],
        });
        info.congr_kinds.insert(Name(115), vec![CongrArgKind::Fixed, CongrArgKind::Eq, CongrArgKind::HEq].into());
        info.structural_rec.insert(Name(116), 2);
        info.aux_parent_projections.insert(Name(117), (3, true));
        info.no_index_keys.insert((Name(118), true), vec![vec![Key::Const(Name(119), 1), Key::Star]]);

        // Populate instances + added entries across multiple sources.
        let inst0 = names.of("Inst0");
        let inst1 = names.of("Inst1");
        let scope_ns = names.of("MyScope");
        let rec_i0 = crate::record::Record::Instance {
            name: inst0, class: Some(Name(100)), priority: 1000.into(), synth_order: vec![],
            scope: None, keys: vec!["const:Class:0".into()],
        };
        let rec_i1 = crate::record::Record::Instance {
            name: inst1, class: Some(Name(100)), priority: num_bigint::BigUint::from((1u128 << 64) + 99).into(), synth_order: vec![1, 0],
            scope: Some(scope_ns), keys: vec!["const:Class:0".into()],
        };
        info.apply_record(&mut names, &rec_i0, 1, None, false);
        info.apply_record(&mut names, &rec_i1, 2, None, false);

        info.added.push((1, Added::Red(Name(300), Red::Reducible)));
        info.added.push((2, Added::Red(Name(300), Red::Irreducible)));
        info.added.push((1, Added::Namespace(Name(301))));
        info.added.push((2, Added::Namespace(Name(301))));
        info.added.push((1, Added::Alias(Name(302), Name(303))));
        info.added.push((1, Added::Coe { name: Name(304), kind: CoeKind::CoeFun, num_args: 2, coercee: 1 }));
        info.added.push((1, Added::MatchPattern(Name(305))));
        info.added.push((1, Added::DefaultInstance { class: Name(100), inst: inst0, prio: 100 }));
        info.added.push((1, Added::Ext(Box::new(ExtEntry { name: Name(306), prio: 1000, keys: vec![Key::Star], scope: None }))));
        info.added.push((1, Added::Congr(Box::new((Name(307), CongrThm { name: Name(308), hyps: vec![0], prio: 100 })))));
        info.added.push((1, Added::Refl(Box::new((Name(309), vec![Key::Other])))));
        info.added.push((1, Added::Monotone(Box::new((Name(310), vec![Key::Arrow])))));
        info.added.push((1, Added::UnificationHint(Box::new(UnificationHintEntry {
            name: Name(313), scope: None, keys: vec![Key::Lit(7)], module: 1,
        }))));
        info.view(&names, |_, _| true);

        let dir1 = tmp_dir("r1");
        info.save(&dir1, 99).unwrap();
        let mut r1 = Info::read(&dir1, 99);

        // Verify sets (dense + sparse) and namespaces.
        assert!(r1.protected.contains(&Name(2)));
        assert!(r1.protected.contains(&Name(5000)));
        assert!(!r1.protected.contains(&Name(3)));
        assert_eq!(r1.protected.len(), 2500);
        assert!(r1.defeq.contains(&Name(3)));
        assert!(r1.backward_defeq.contains(&Name(10)));
        assert!(r1.backward_defeq.contains(&Name(100_000_000)));
        assert!(!r1.backward_defeq.contains(&Name(100_000_001)));
        assert!(r1.aux_recursors.contains(&Name(20)));
        assert!(r1.no_confusion.contains(&Name(30)));
        assert!(r1.elab_as_elim.contains(&Name(40)));
        assert!(r1.elab_without_expected_type.contains(&Name(50)));
        assert!(r1.coe_decls.contains(&Name(60)));
        assert!(r1.wf_rec.contains(&Name(70)));
        assert!(r1.partial_fixpoint.contains(&Name(80)));
        assert!(r1.recursive.contains(&Name(90)));
        assert!(r1.namespaces.contains(&Name(301)));

        // Verify all 9 maps.
        assert!(r1.classes.contains_key(&Name(100)));
        assert!(!r1.classes.contains_key(&Name(9999)));
        let c = r1.classes.get(&Name(100)).unwrap();
        assert_eq!(c.out_params, &[0, 2]);
        assert_eq!(c.out_level_params, &[1]);
        assert!(r1.projections.contains_key(&Name(101)));
        let p = r1.projections.get(&Name(101)).unwrap();
        assert_eq!((p.ctor, p.nparams, p.i, p.from_class), (Name(102), 3, 1, true));
        assert!(r1.matchers.contains_key(&Name(103)));
        let m = r1.matchers.get(&Name(103)).unwrap().to_owned();
        assert_eq!((m.num_params, m.num_discrs, m.uelim_pos), (2, 1, Some(0)));
        assert_eq!(m.alt_num_params, vec![0, 2]);
        assert_eq!(m.discr_hnames, vec![Some(Name(104)), None]);
        assert_eq!(m.overlaps, vec![(1, vec![0])]);
        assert!(r1.structures.contains_key(&Name(105)));
        let s = r1.structures.get(&Name(105)).unwrap();
        assert_eq!(s.field_names, &[Name(106), Name(107)]);
        assert_eq!(s.fields_iter().count(), 2);
        assert_eq!(s.parents_iter().map(|p| p.struct_name).collect::<Vec<_>>(), vec![Name(110)]);
        assert_eq!(s.field(Name(107)).unwrap().subobject, Some(Name(110)));
        assert_eq!(s.field(Name(107)).unwrap().bi, BI::Inst);
        assert_eq!(s.resolution_order, &[Name(105), Name(110)]);
        assert!(r1.sparse_cases_on.contains_key(&Name(111)));
        let sc = r1.sparse_cases_on.get(&Name(111)).unwrap();
        assert_eq!((sc.ind, sc.major_pos, sc.arity, sc.ctors), (Name(112), 4, 6, &[Name(113), Name(114)][..]));
        assert!(r1.congr_kinds.contains_key(&Name(115)));
        assert_eq!(r1.congr_kinds.get(&Name(115)).unwrap().as_ref(), &[CongrArgKind::Fixed, CongrArgKind::Eq, CongrArgKind::HEq]);
        assert!(r1.structural_rec.contains_key(&Name(116)));
        assert_eq!(r1.structural_rec.get(&Name(116)), Some(2));
        assert!(r1.aux_parent_projections.contains_key(&Name(117)));
        assert_eq!(r1.aux_parent_projections.get(&Name(117)), Some((3, true)));
        assert_eq!(r1.no_index_keys.get(&(Name(118), true)).unwrap(), vec![vec![Key::Const(Name(119), 1), Key::Star]]);
        assert!(r1.no_index_keys.get(&(Name(118), false)).is_none());

        // Verify instances, RedIndex, and NamespaceIndex.
        assert_eq!(r1.instances.len(), 2);
        assert_eq!(r1.instances.at(0).synth_order, &[] as &[u32]);
        assert_eq!(r1.instances.at(0).prio, &[1000]);
        assert_eq!(r1.instances.at(1).prio, &[1, 0, 99]);
        assert_eq!(r1.instances.at(1).synth_order, &[1, 0]);
        assert_eq!(r1.red(Name(300)), Red::Irreducible);
        assert_eq!(r1.namespace_modules(Name(301)).collect::<Vec<_>>(), vec![2, 1]);

        // Verify defeq identity + lane/branch isolation over mapped base.
        let id_before = r1.defeq.identity();
        assert!(r1.defeq.same_identity(&id_before));
        let mut branch = r1.clone();
        branch.layer_for_lane();
        assert!(branch.protected.remove(&Name(2)));
        assert!(!branch.protected.contains(&Name(2)));
        assert!(r1.protected.contains(&Name(2)));
        assert!(branch.defeq.insert(Name(9999)));
        assert!(!branch.defeq.same_identity(&id_before));
        assert!(r1.defeq.same_identity(&id_before));
        assert!(branch.matchers.remove(&Name(103)).is_some());
        assert!(!branch.matchers.contains_key(&Name(103)));
        assert!(r1.matchers.contains_key(&Name(103)));
        branch.classes.insert(Name(100), ClassInfo { out_params: vec![5], out_level_params: vec![] });
        assert_eq!(branch.classes.get(&Name(100)).unwrap().out_params, &[5]);
        assert_eq!(r1.classes.get(&Name(100)).unwrap().out_params, &[0, 2]);
        branch.added.push((3, Added::Namespace(Name(301))));
        assert_eq!(branch.namespace_modules(Name(301)).collect::<Vec<_>>(), vec![3, 2, 1]);
        assert_eq!(r1.namespace_modules(Name(301)).collect::<Vec<_>>(), vec![2, 1]);

        // Verify double round-trip (save -> read -> mutate -> save -> read).
        branch.red.insert(Name(300), Red::ImplicitReducible);
        branch.coes.insert(Name(400), CoeInfo { kind: CoeKind::Coe, num_args: 1, coercee: 0 });
        assert!(Info::try_read(&dir1, 99).is_ok(), "round-trip fixture must pass deep Info::try_read");
        // All-zero map hash table on a populated map (matchers) must fail Info::try_read.
        let bad_zero_map = tmp_dir("r1-zero-map");
        for f in ["elab.bin", "simp.bin", "inst.bin"] {
            std::fs::copy(dir1.join(f), bad_zero_map.join(f)).unwrap();
        }
        let mut eb_zm = std::fs::read(bad_zero_map.join("elab.bin")).unwrap();
        let mt_off = u32::from_le_bytes(eb_zm[24 + 8 * SEC_MAP_TABLES..28 + 8 * SEC_MAP_TABLES].try_into().unwrap()) as usize;
        let mt_len = u32::from_le_bytes(eb_zm[28 + 8 * SEC_MAP_TABLES..32 + 8 * SEC_MAP_TABLES].try_into().unwrap()) as usize;
        eb_zm[mt_off..mt_off + mt_len].fill(0);
        std::fs::write(bad_zero_map.join("elab.bin"), &eb_zm).unwrap();
        assert!(Info::try_read(&bad_zero_map, 99).is_err());
        let _ = std::fs::remove_dir_all(&bad_zero_map);

        let dir2 = tmp_dir("r2");
        branch.save(&dir2, 100).unwrap();
        assert!(Info::try_read(&dir2, 100).is_ok(), "double round-trip fixture must pass deep Info::try_read");
        let mut r2 = Info::read(&dir2, 100);
        assert!(!r2.protected.contains(&Name(2)));
        assert!(r2.protected.contains(&Name(5000)));
        assert!(r2.defeq.contains(&Name(9999)));
        assert!(!r2.matchers.contains_key(&Name(103)));
        assert_eq!(r2.classes.get(&Name(100)).unwrap().out_params, &[5]);
        assert_eq!(r2.red(Name(300)), Red::ImplicitReducible);
        assert_eq!(r2.namespace_modules(Name(301)).collect::<Vec<_>>(), vec![3, 2, 1]);

        let _ = std::fs::remove_dir_all(&dir1);
        let _ = std::fs::remove_dir_all(&dir2);
    }

    #[test]
    fn flat_info_views_and_lane_module_view_handle_dep_and_post_snapshot_sources() {
        let mut names = Names::fresh();
        let m0_name = names.of("Dep0");
        let m1_name = names.of("Dep1");
        let m2_name = names.of("Ws2");
        let c_red = names.of("Target");
        let inst0 = names.of("InstDep0");
        let inst1 = names.of("InstDep1");
        let inst2 = names.of("InstWs2");
        let inst_always = names.of("InstAlways");
        let cls = names.of("MyClass");
        let ns0 = names.of("Ns0");

        let mut info = Info::default();
        let inst_rec = |name| crate::record::Record::Instance {
            name, class: Some(cls), priority: 1000.into(), synth_order: vec![],
            scope: None, keys: vec!["const:MyClass:0".into()],
        };
        let red_rec = |status: &str| crate::record::Record::Reducibility {
            name: c_red, status: status.into(), scope: None,
        };
        info.apply_record(&mut names, &inst_rec(inst0), 0, None, false);
        info.apply_record(&mut names, &red_rec("reducible"), 0, None, false);
        info.apply_record(&mut names, &crate::record::Record::Tag(crate::record::Tag::Namespace, ns0), 0, None, false);
        info.apply_record(&mut names, &inst_rec(inst1), 1, None, false);
        info.apply_record(&mut names, &red_rec("irreducible"), 1, None, false);
        info.view(&names, |_, _| true);

        let dir = tmp_dir("views");
        info.save(&dir, 77).unwrap();

        let mut modules = crate::modules::Modules::empty();
        let m0 = modules.add_module(m0_name, &[], false);
        let m1 = modules.add_module(m1_name, &[(m0, false, false, true)], false);
        let m2 = modules.add_module(m2_name, &[(m0, false, false, true), (m1, false, false, true)], false);
        assert_eq!((m0, m1, m2), (0, 1, 2));

        let mut loaded = Info::read(&dir, 77);
        loaded.cache_views(&dir);
        loaded.plan_views(&modules, [m0, m1, m2]);

        // View seeing only Dep0 sees Reducible and inst0 (not inst1).
        modules.current = Some(m0);
        let vis0 = modules.visible(m0);
        loaded.module_view(&names, &modules, &vis0);
        assert_eq!(loaded.red(c_red), Red::Reducible);
        assert!(loaded.instance_visible(0));
        assert!(!loaded.instance_visible(1));
        assert!(loaded.namespaces.contains(&ns0));

        // View seeing Dep0 + Dep1 sees Irreducible and both inst0 and inst1.
        modules.current = Some(m1);
        let vis1 = modules.visible(m1);
        loaded.module_view(&names, &modules, &vis1);
        assert_eq!(loaded.red(c_red), Red::Irreducible);
        assert!(loaded.instance_visible(0));
        assert!(loaded.instance_visible(1));

        // Post-snapshot workspace module + ALWAYS addition exercises `ensure_mutable_source`.
        loaded.apply_record(&mut names, &inst_rec(inst2), m2, None, true);
        loaded.apply_record(&mut names, &red_rec("implicitReducible"), m2, None, true);
        loaded.apply_record(&mut names, &inst_rec(inst_always), super::super::ALWAYS, None, true);
        loaded.prepare_for_fork(&names);

        // Forked lane read-only module_view_in_lane path.
        let mut lane = loaded.clone();
        lane.views = loaded.views.clone();
        lane.layer_for_lane();
        modules.current = Some(m2);
        let vis2 = modules.visible(m2);
        lane.module_view(&names, &modules, &vis2);
        assert_eq!(lane.red(c_red), Red::ImplicitReducible);
        assert!(lane.instance_visible(0));
        assert!(lane.instance_visible(1));
        assert!(lane.instance_visible(2));
        assert!(lane.instance_visible(3));

        // Cloned Info (whose `views` starts Default::default()) re-attaches `base_flat` cleanly.
        let mut detached = Info::read(&dir, 77).clone();
        detached.module_view(&names, &modules, &vis0);
        assert_eq!(detached.red(c_red), Red::Reducible);
        assert!(detached.instance_visible(0));
        assert!(!detached.instance_visible(1));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn flat_info_zygote_delta_avoids_bloom_saturation_and_isolates_lanes() {
        let mut info = Info::default();
        for i in 1..=200u32 {
            info.defeq.insert(Name(i));
            info.projections.insert(Name(i), ProjInfo { ctor: Name(i + 1000), nparams: 1, i: 0, from_class: false });
        }
        let dir = tmp_dir("zygote");
        info.save(&dir, 55).unwrap();
        let mut zygote = Info::read(&dir, 55);

        // Zygote restores many workspace modules over the mapped base without saturating the per-lane bloom filter.
        let id0 = zygote.defeq.identity();
        for i in 10_000..10_250u32 {
            assert!(zygote.defeq.insert(Name(i)));
            assert!(zygote.projections.insert(Name(i), ProjInfo { ctor: Name(i + 1), nparams: 2, i: 1, from_class: true }).is_none());
        }
        // Override and remove mapped entries in the zygote too.
        assert!(zygote.defeq.remove(&Name(10)));
        assert!(!zygote.defeq.contains(&Name(10)));
        assert!(zygote.defeq.insert(Name(10)));
        assert!(zygote.defeq.contains(&Name(10)));
        assert!(zygote.defeq.remove(&Name(11)));
        assert!(zygote.projections.remove(&Name(12)).is_some());
        assert_eq!(zygote.projections.insert(Name(13), ProjInfo { ctor: Name(999), nparams: 3, i: 2, from_class: true }).unwrap().ctor, Name(1013));

        assert_eq!(zygote.defeq.bloom, 0);
        assert!(zygote.defeq.changes.is_empty());
        assert_eq!(zygote.projections.0.bloom, 0);
        assert!(zygote.projections.0.changes.is_empty());
        assert!(!zygote.defeq.same_identity(&id0));
        assert_eq!(zygote.defeq.len(), 200 + 250 - 1);
        assert_eq!(zygote.projections.len(), 200 + 250 - 1);

        // Fork a lane: zygote layer freezes, lane writes stay isolated.
        let mut lane = zygote.clone();
        lane.layer_for_lane();
        assert!(lane.defeq.insert(Name(20_000)));
        assert!(lane.defeq.remove(&Name(10_005)));
        assert!(lane.projections.remove(&Name(10_005)).is_some());
        assert!(zygote.defeq.contains(&Name(10_005)));
        assert!(!zygote.defeq.contains(&Name(20_000)));
        assert!(zygote.projections.contains_key(&Name(10_005)));
        assert!(!lane.projections.contains_key(&Name(10_005)));

        // Re-save and verify exact entries survive across mapped + zygote + lane layers.
        let dir2 = tmp_dir("zygote2");
        lane.save(&dir2, 55).unwrap();
        let reloaded = Info::read(&dir2, 55);
        assert_eq!(reloaded.defeq.len(), lane.defeq.len());
        assert_eq!(reloaded.projections.len(), lane.projections.len());
        assert!(reloaded.defeq.contains(&Name(10)));
        assert!(!reloaded.defeq.contains(&Name(11)));
        assert!(reloaded.defeq.contains(&Name(20_000)));
        assert!(!reloaded.defeq.contains(&Name(10_005)));
        assert!(!reloaded.projections.contains_key(&Name(12)));
        assert_eq!(reloaded.projections.get(&Name(13)).unwrap().ctor, Name(999));
        assert!(!reloaded.projections.contains_key(&Name(10_005)));
        assert_eq!(reloaded.projections.get(&Name(10_006)).unwrap().ctor, Name(10_007));

        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&dir2);
    }

    #[test]
    fn flat_info_equal_source_red_restore_resave() {
        let mut names = Names::fresh();
        let x = names.of("SameMod.x");
        let mut info = Info::default();
        info.apply_record(
            &mut names,
            &crate::record::Record::Reducibility { name: x, status: "reducible".into(), scope: None },
            1,
            None,
            false,
        );
        info.apply_record(
            &mut names,
            &crate::record::Record::Reducibility { name: x, status: "irreducible".into(), scope: None },
            1,
            None,
            false,
        );
        info.view(&names, |_, _| true);
        assert_eq!(info.red(x), Red::Irreducible);

        // First save/load: newest entry in module 1 (Irreducible) wins.
        let dir1 = tmp_dir("eqred1");
        info.save(&dir1, 61).unwrap();
        let mut loaded = Info::read(&dir1, 61);
        assert_eq!(loaded.red(x), Red::Irreducible);

        // Restore x to Reducible, resave, and reload: must keep Reducible rather than dropping it as redundant.
        loaded.red.insert(x, Red::Reducible);
        assert_eq!(loaded.red(x), Red::Reducible);
        let dir2 = tmp_dir("eqred2");
        loaded.save(&dir2, 61).unwrap();
        let reloaded = Info::read(&dir2, 61);
        assert_eq!(reloaded.red(x), Red::Reducible);

        let _ = std::fs::remove_dir_all(&dir1);
        let _ = std::fs::remove_dir_all(&dir2);
    }

    #[test]
    fn extend_full_view_from_base_matches_single_pass_info() {
        use crate::record::{Record, Tag};
        let dir = tmp_dir("extend-full-view");
        let base_dir = dir.join("base");
        let ext_dir = dir.join("ext");
        let full_dir = dir.join("full");
        for d in [&base_dir, &ext_dir, &full_dir] {
            std::fs::create_dir_all(d).unwrap();
        }

        let mut names = Names::fresh();
        let n_red = names.of("My.Red");
        let n_scope = names.of("My.Scope");
        let n_cls = names.of("My.Class");
        let n_inst1 = names.of("My.Inst1");
        let n_inst2 = names.of("My.Inst2");
        let n_sinst1 = names.of("My.ScopedInst1");
        let n_sinst2 = names.of("My.ScopedInst2");
        let n_alias = names.of("My.Alias");
        let n_tgt1 = names.of("My.Target1");
        let n_tgt2 = names.of("My.Target2");
        let n_ns1 = names.of("My.Ns1");
        let n_ns2 = names.of("My.Ns2");
        let n_simp = names.of("simp");
        let n_thm1 = names.of("My.Thm1");
        let n_thm2 = names.of("My.Thm2");
        let n_mp1 = names.of("My.Mp1");
        let n_mp2 = names.of("My.Mp2");
        let n_coe1 = names.of("My.Coe1");
        let n_coe2 = names.of("My.Coe2");
        let n_prot1 = names.of("My.Prot1");
        let n_prot2 = names.of("My.Prot2");

        let base_recs = vec![
            (0u32, Record::Reducibility { name: n_red, status: "reducible".into(), scope: None }),
            (0, Record::Reducibility { name: n_red, status: "irreducible".into(), scope: Some(n_scope) }),
            (0, Record::Instance { name: n_inst1, class: Some(n_cls), priority: 100.into(), synth_order: vec![0], scope: None, keys: vec!["const:My.Class:0".into()] }),
            (0, Record::Instance { name: n_sinst1, class: Some(n_cls), priority: 50.into(), synth_order: vec![], scope: Some(n_scope), keys: vec!["const:My.Class:0".into()] }),
            (0, Record::DefaultInstance { name: n_inst1, class: n_cls, priority: 100 }),
            (0, Record::Alias { name: n_alias, target: n_tgt1 }),
            (0, Record::Tag(Tag::Namespace, n_ns1)),
            (0, Record::Tag(Tag::MatchPattern, n_mp1)),
            (0, Record::Tag(Tag::Protected, n_prot1)),
            (0, Record::Coe { name: n_coe1, ty: "coe".into(), num_args: 1, coercee: 0, scope: None }),
            (0, Record::SimpThm { set: n_simp, thm: Some(n_thm1), proof: Some(n_thm1), inv: false, keys: vec!["const:My.Thm1:0".into()], priority: 1000, post: true, perm: false, rfl: false, scope: None, level_params: vec![] }),
        ];
        let suffix_recs = vec![
            (1u32, Record::Reducibility { name: n_red, status: "irreducible".into(), scope: None }),
            (1, Record::Instance { name: n_inst2, class: Some(n_cls), priority: 200.into(), synth_order: vec![0, 1], scope: None, keys: vec!["const:My.Class:0".into()] }),
            (1, Record::Instance { name: n_sinst2, class: Some(n_cls), priority: 80.into(), synth_order: vec![], scope: Some(n_scope), keys: vec!["const:My.Class:0".into()] }),
            (1, Record::DefaultInstance { name: n_inst2, class: n_cls, priority: 200 }),
            (1, Record::Alias { name: n_alias, target: n_tgt2 }),
            (1, Record::Tag(Tag::Namespace, n_ns2)),
            (1, Record::Tag(Tag::MatchPattern, n_mp2)),
            (1, Record::Tag(Tag::Protected, n_prot2)),
            (1, Record::Coe { name: n_coe2, ty: "coeFun".into(), num_args: 2, coercee: 1, scope: None }),
            (1, Record::SimpThm { set: n_simp, thm: Some(n_thm2), proof: Some(n_thm2), inv: false, keys: vec!["const:My.Thm2:0".into()], priority: 1000, post: true, perm: false, rfl: false, scope: None, level_params: vec![] }),
        ];

        // 1. Build base and save.
        let mut base = Info::default();
        for (m, r) in &base_recs {
            base.apply_record(&mut names, r, *m, None, false);
        }
        base.view(&names, |_, _| true);
        base.save(&base_dir, 42).unwrap();

        // 2. Extend from base via try_read + apply_record + extend_full_view + save.
        let mut ext = Info::try_read(&base_dir, 42).expect("try_read base");
        let from_added = ext.added_len();
        let from_inst = ext.instances.len();
        for (m, r) in &suffix_recs {
            ext.apply_record(&mut names, r, *m, None, false);
        }
        ext.extend_full_view(from_added, from_inst);
        ext.save(&ext_dir, 99).unwrap();

        // 3. Single-pass full build.
        let mut full = Info::default();
        for (m, r) in base_recs.iter().chain(&suffix_recs) {
            full.apply_record(&mut names, r, *m, None, false);
        }
        full.view(&names, |_, _| true);
        full.save(&full_dir, 99).unwrap();

        // 4. Reload both and assert exact equivalence across all view & indexed structures.
        let e = Info::read(&ext_dir, 99);
        let f = Info::read(&full_dir, 99);
        assert_eq!(e.red(n_red), f.red(n_red));
        assert_eq!(e.red.extra_len(), f.red.extra_len());
        assert_eq!(e.instances.len(), f.instances.len());
        assert_eq!(e.added_len(), f.added_len());
        assert_eq!(e.scoped_instances.get(&n_scope).map(|v| v.iter().copied().collect::<Vec<_>>()),
                   f.scoped_instances.get(&n_scope).map(|v| v.iter().copied().collect::<Vec<_>>()));
        assert_eq!(e.default_instances_of(n_cls), f.default_instances_of(n_cls));
        assert_eq!(e.alias_targets(n_alias), f.alias_targets(n_alias));
        assert_eq!(e.namespaces.contains(&n_ns1), f.namespaces.contains(&n_ns1));
        assert_eq!(e.namespaces.contains(&n_ns2), f.namespaces.contains(&n_ns2));
        assert_eq!(e.match_patterns.contains(&n_mp1), f.match_patterns.contains(&n_mp1));
        assert_eq!(e.match_patterns.contains(&n_mp2), f.match_patterns.contains(&n_mp2));
        assert_eq!(e.protected.contains(&n_prot1), f.protected.contains(&n_prot1));
        assert_eq!(e.protected.contains(&n_prot2), f.protected.contains(&n_prot2));
        assert_eq!(e.coes.len(), f.coes.len());
        assert_eq!(e.simp_sets.get(&n_simp).unwrap().len(), f.simp_sets.get(&n_simp).unwrap().len());
        // Check stamp mismatch returns None from try_read.
        assert!(Info::try_read(&base_dir, 999).is_err());

        // Malformed elab.bin / simp.bin / inst.bin with valid stamp+schema headers must return None instead of panicking.
        let copy_base = |sub: &str| {
            let d = dir.join(sub);
            std::fs::create_dir_all(&d).unwrap();
            for f in ["elab.bin", "simp.bin", "inst.bin"] {
                std::fs::copy(base_dir.join(f), d.join(f)).unwrap();
            }
            d
        };
        let bad_elab = copy_base("bad-elab-off");
        let mut eb = std::fs::read(bad_elab.join("elab.bin")).unwrap();
        eb[24..28].copy_from_slice(&0xffff_ff00u32.to_le_bytes());
        std::fs::write(bad_elab.join("elab.bin"), &eb).unwrap();
        assert!(Info::try_read(&bad_elab, 42).is_err());

        let bad_inst = copy_base("bad-inst-magic");
        let mut ib = std::fs::read(bad_inst.join("inst.bin")).unwrap();
        ib[0..8].copy_from_slice(b"BADMAGIC");
        std::fs::write(bad_inst.join("inst.bin"), &ib).unwrap();
        assert!(Info::try_read(&bad_inst, 42).is_err());

        let bad_simp = copy_base("bad-simp-off");
        let mut sb = std::fs::read(bad_simp.join("simp.bin")).unwrap();
        sb[16..20].copy_from_slice(&0xffff_ff00u32.to_le_bytes());
        std::fs::write(bad_simp.join("simp.bin"), &sb).unwrap();
        assert!(Info::try_read(&bad_simp, 42).is_err());

        // Bad AddedRec tag inside valid section bounds must fail try_read cleanly.
        let bad_added = copy_base("bad-added-tag");
        let mut eb2 = std::fs::read(bad_added.join("elab.bin")).unwrap();
        let added_off = u32::from_le_bytes(eb2[24 + 8 * SEC_ADDED_RECS..28 + 8 * SEC_ADDED_RECS].try_into().unwrap()) as usize;
        eb2[added_off + 4..added_off + 8].copy_from_slice(&0xffu32.to_le_bytes());
        std::fs::write(bad_added.join("elab.bin"), &eb2).unwrap();
        assert!(Info::try_read(&bad_added, 42).is_err());

        // Self-cyclic RedLinkRec must fail try_read cleanly (no infinite loop).
        let bad_red_cyc = copy_base("bad-red-cycle");
        let mut eb3 = std::fs::read(bad_red_cyc.join("elab.bin")).unwrap();
        let aux_off = u32::from_le_bytes(eb3[24 + 8 * SEC_AUX_INDEXES..28 + 8 * SEC_AUX_INDEXES].try_into().unwrap()) as usize;
        let rl_rel = u32::from_le_bytes(eb3[aux_off + 8 * AUX_RED_LINKS..aux_off + 8 * AUX_RED_LINKS + 4].try_into().unwrap()) as usize;
        let rl_off = aux_off + rl_rel;
        // Set prev = 0 on link 0 -> self-cycle.
        eb3[rl_off + 8..rl_off + 12].copy_from_slice(&0u32.to_le_bytes());
        std::fs::write(bad_red_cyc.join("elab.bin"), &eb3).unwrap();
        assert!(Info::try_read(&bad_red_cyc, 42).is_err());

        // Self-referential star child in inst.bin trie must fail try_read cleanly.
        let bad_inst_cyc = copy_base("bad-inst-cycle");
        let mut ib2 = std::fs::read(bad_inst_cyc.join("inst.bin")).unwrap();
        let nodes_off = u32::from_le_bytes(ib2[24..28].try_into().unwrap()) as usize;
        // FlatNode.star is at byte offset 8 within node 0: set star = 0 (self-loop).
        ib2[nodes_off + 8..nodes_off + 12].copy_from_slice(&0u32.to_le_bytes());
        std::fs::write(bad_inst_cyc.join("inst.bin"), &ib2).unwrap();
        assert!(Info::try_read(&bad_inst_cyc, 42).is_err());

        // Out-of-bounds ThmRec.chain in simp.bin must fail try_read cleanly.
        let bad_simp_chain = copy_base("bad-simp-chain");
        let mut sb2 = std::fs::read(bad_simp_chain.join("simp.bin")).unwrap();
        // array 1 in simp.bin header (offset 16 + 8*1) is thms; ThmRec.chain is the 9th u32 (offset 32).
        let thms_off = u32::from_le_bytes(sb2[24..28].try_into().unwrap()) as usize;
        sb2[thms_off + 32..thms_off + 36].copy_from_slice(&999u32.to_le_bytes());
        std::fs::write(bad_simp_chain.join("simp.bin"), &sb2).unwrap();
        assert!(Info::try_read(&bad_simp_chain, 42).is_err());

        // Zero-node inst.bin trie (missing root) must fail try_read cleanly.
        let bad_inst_empty = copy_base("bad-inst-empty");
        let mut ib3 = std::fs::read(bad_inst_empty.join("inst.bin")).unwrap();
        ib3[28..32].copy_from_slice(&0u32.to_le_bytes());
        std::fs::write(bad_inst_empty.join("inst.bin"), &ib3).unwrap();
        assert!(Info::try_read(&bad_inst_empty, 42).is_err());

        // Out-of-bounds instance leaf value in inst.bin must fail try_read cleanly.
        let bad_inst_val = copy_base("bad-inst-val");
        let mut ib4 = std::fs::read(bad_inst_val.join("inst.bin")).unwrap();
        let vals_off = u32::from_le_bytes(ib4[32..36].try_into().unwrap()) as usize;
        let vals_len = u32::from_le_bytes(ib4[36..40].try_into().unwrap()) as usize;
        assert!(vals_len >= 4, "base fixture must have at least one instance leaf value");
        ib4[vals_off..vals_off + 4].copy_from_slice(&999u32.to_le_bytes());
        std::fs::write(bad_inst_val.join("inst.bin"), &ib4).unwrap();
        assert!(Info::try_read(&bad_inst_val, 42).is_err());

        // Indexed trie (> INDEX_MIN kids) tests: all-zero hash tables and shared child nodes in both inst.bin and simp.bin.
        let indexed_dir = dir.join("indexed-base");
        std::fs::create_dir_all(&indexed_dir).unwrap();
        let mut idx_info = Info::default();
        for i in 0..10u32 {
            let inst_name = names.of(&format!("My.IdxInst{i}"));
            let thm_name = names.of(&format!("My.IdxThm{i}"));
            idx_info.apply_record(
                &mut names,
                &Record::Instance {
                    name: inst_name,
                    class: Some(n_cls),
                    priority: 100.into(),
                    synth_order: vec![],
                    scope: None,
                    keys: vec![format!("const:My.IdxK{i}:0")],
                },
                0,
                None,
                false,
            );
            idx_info.apply_record(
                &mut names,
                &Record::SimpThm {
                    set: n_simp,
                    thm: Some(thm_name),
                    proof: Some(thm_name),
                    inv: false,
                    keys: vec![format!("const:My.IdxS{i}:0")],
                    priority: 1000,
                    post: true,
                    perm: false,
                    rfl: false,
                    scope: None,
                    level_params: vec![],
                },
                0,
                None,
                false,
            );
        }
        idx_info.view(&names, |_, _| true);
        idx_info.save(&indexed_dir, 42).unwrap();
        assert!(Info::try_read(&indexed_dir, 42).is_ok(), "valid indexed fixture must pass Info::try_read");

        let copy_indexed = |sub: &str| {
            let d = dir.join(sub);
            std::fs::create_dir_all(&d).unwrap();
            for f in ["elab.bin", "simp.bin", "inst.bin"] {
                std::fs::copy(indexed_dir.join(f), d.join(f)).unwrap();
            }
            d
        };

        // 1. All-zero hash table on a populated inst.bin node must fail try_read cleanly.
        let bad_inst_zero_tbl = copy_indexed("bad-inst-zero-table");
        let mut iz = std::fs::read(bad_inst_zero_tbl.join("inst.bin")).unwrap();
        let it_off = u32::from_le_bytes(iz[48..52].try_into().unwrap()) as usize;
        let it_len = u32::from_le_bytes(iz[52..56].try_into().unwrap()) as usize;
        assert!(it_len > 0, "indexed inst.bin must have a non-empty trie hash table");
        iz[it_off..it_off + it_len].fill(0);
        std::fs::write(bad_inst_zero_tbl.join("inst.bin"), &iz).unwrap();
        assert!(Info::try_read(&bad_inst_zero_tbl, 42).is_err());

        // 2. All-zero hash table on a populated simp.bin node must fail try_read cleanly.
        let bad_simp_zero_tbl = copy_indexed("bad-simp-zero-table");
        let mut sz = std::fs::read(bad_simp_zero_tbl.join("simp.bin")).unwrap();
        // array 6 in simp.bin header (offset 16 + 8*6 = 64) is `table`.
        let st_off = u32::from_le_bytes(sz[64..68].try_into().unwrap()) as usize;
        let st_len = u32::from_le_bytes(sz[68..72].try_into().unwrap()) as usize;
        assert!(st_len > 0, "indexed simp.bin must have a non-empty trie hash table");
        sz[st_off..st_off + st_len].fill(0);
        std::fs::write(bad_simp_zero_tbl.join("simp.bin"), &sz).unwrap();
        assert!(Info::try_read(&bad_simp_zero_tbl, 42).is_err());

        // 3. Shared child node across two kids (acyclic DAG) in inst.bin must fail try_read cleanly.
        let bad_inst_shared_kids = copy_indexed("bad-inst-shared-kids");
        let mut isk = std::fs::read(bad_inst_shared_kids.join("inst.bin")).unwrap();
        let ik_off = u32::from_le_bytes(isk[40..44].try_into().unwrap()) as usize;
        let ik_len = u32::from_le_bytes(isk[44..48].try_into().unwrap()) as usize;
        let kid_sz = std::mem::size_of::<crate::meta::discr::Kid>();
        assert!(ik_len >= 2 * kid_sz, "indexed inst.bin must have at least two kids");
        let child0: [u8; 4] = isk[ik_off + 16..ik_off + 20].try_into().unwrap();
        let child1: [u8; 4] = isk[ik_off + kid_sz + 16..ik_off + kid_sz + 20].try_into().unwrap();
        assert_ne!(child0, child1);
        isk[ik_off + kid_sz + 16..ik_off + kid_sz + 20].copy_from_slice(&child0);
        std::fs::write(bad_inst_shared_kids.join("inst.bin"), &isk).unwrap();
        assert!(Info::try_read(&bad_inst_shared_kids, 42).is_err());

        // 4. Shared child node across star + kid (acyclic DAG) in inst.bin must fail try_read cleanly.
        let bad_inst_shared_star = copy_indexed("bad-inst-shared-star");
        let mut iss = std::fs::read(bad_inst_shared_star.join("inst.bin")).unwrap();
        let in_off = u32::from_le_bytes(iss[24..28].try_into().unwrap()) as usize;
        // Root node 0's `star` field (offset 8..12) set to child0 (already targeted by kids[0]).
        iss[in_off + 8..in_off + 12].copy_from_slice(&child0);
        std::fs::write(bad_inst_shared_star.join("inst.bin"), &iss).unwrap();
        assert!(Info::try_read(&bad_inst_shared_star, 42).is_err());

        // 5. Shared child node across two kids (acyclic DAG) in simp.bin must fail try_read cleanly.
        let bad_simp_shared_kids = copy_indexed("bad-simp-shared-kids");
        let mut ssk = std::fs::read(bad_simp_shared_kids.join("simp.bin")).unwrap();
        // array 5 in simp.bin header (offset 16 + 8*5 = 56) is `kids`.
        let sk_off = u32::from_le_bytes(ssk[56..60].try_into().unwrap()) as usize;
        let sk_len = u32::from_le_bytes(ssk[60..64].try_into().unwrap()) as usize;
        assert!(sk_len >= 2 * kid_sz, "indexed simp.bin must have at least two kids");
        let schild0: [u8; 4] = ssk[sk_off + 16..sk_off + 20].try_into().unwrap();
        let schild1: [u8; 4] = ssk[sk_off + kid_sz + 16..sk_off + kid_sz + 20].try_into().unwrap();
        assert_ne!(schild0, schild1);
        ssk[sk_off + kid_sz + 16..sk_off + kid_sz + 20].copy_from_slice(&schild0);
        std::fs::write(bad_simp_shared_kids.join("simp.bin"), &ssk).unwrap();
        assert!(Info::try_read(&bad_simp_shared_kids, 42).is_err());

        let _ = std::fs::remove_dir_all(&dir);
    }
}
