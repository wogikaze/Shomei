//! Environment packs: the dependencies' environment in one file that is
//! opened by mapping it (`architecture/environment-import.md`).
//!
//! A pack is the tables of an [`Env`] written as they are: terms with
//! maximal sharing and their hash tables, declarations, auxiliary
//! information, and the discrimination trees of instances and simp sets,
//! built when the pack is made.  Opening a pack reads its header and points
//! the tables into the mapping; nothing is decoded or rebuilt.
//!
//! A pack is produced by Shomei and read back by the same version of
//! Shomei.  It is not an interchange format: the header carries a format
//! version, and a pack of another version is refused.

use crate::{
    aux::Key,
    env::{BaseTables, ConstRow, Env, FactRow, InstanceRow, KeyRow, ModuleRow, NONE, SimpRow, UnitRow},
    expr::Node,
    intern::{Blobs, Element, Interner, Item, build_base_table},
    level::{LevelNode, Levels},
    name::{NameId, NameNode, Names},
    shared::{Backing, Frozen},
    store::Store,
};
use bytemuck::{Pod, Zeroable};
use memmap2::Mmap;
use std::{
    fs::File,
    io::{self, BufWriter, Seek, SeekFrom, Write},
    path::Path,
    sync::Arc,
};

const MAGIC: [u8; 8] = *b"SHOMEIPK";
/// The version of the layout below.
pub const FORMAT_VERSION: u32 = 5;
const PAGE: u64 = 4096;
const HEADER_BYTES: u64 = PAGE;

/// The declarations of the pack were checked by the kernel when it was made.
pub const PACK_CHECKED: u32 = 1;

#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable)]
struct FileHeader {
    magic: [u8; 8],
    version: u32,
    sections: u32,
    flags: u32,
    _pad: u32,
    identity: [u8; 32],
}

#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable)]
struct SectionRow {
    id: u32,
    elem_size: u32,
    offset: u64,
    len: u64,
}

mod section {
    pub const STR_DATA: u32 = 1;
    pub const STR_ENDS: u32 = 2;
    pub const STR_TABLE: u32 = 3;
    pub const NAME_NODES: u32 = 4;
    pub const NAME_TABLE: u32 = 5;
    pub const LEVEL_NODES: u32 = 6;
    pub const LEVEL_TABLE: u32 = 7;
    pub const LEVELS_DATA: u32 = 8;
    pub const LEVELS_ENDS: u32 = 9;
    pub const LEVELS_TABLE: u32 = 10;
    pub const BIGNAT_DATA: u32 = 11;
    pub const BIGNAT_ENDS: u32 = 12;
    pub const BIGNAT_TABLE: u32 = 13;
    pub const KV_DATA: u32 = 14;
    pub const KV_ENDS: u32 = 15;
    pub const KV_TABLE: u32 = 16;
    pub const EXPR_NODES: u32 = 17;
    pub const EXPR_TABLE: u32 = 18;
    pub const LIST_DATA: u32 = 19;
    pub const LIST_ENDS: u32 = 20;
    pub const LIST_TABLE: u32 = 21;
    pub const MODULES: u32 = 30;
    pub const CONSTS: u32 = 31;
    pub const CONST_INDEX: u32 = 32;
    pub const UNITS: u32 = 33;
    pub const FACTS: u32 = 34;
    pub const FACT_INDEX: u32 = 35;
    pub const INSTANCES: u32 = 36;
    pub const SIMPS: u32 = 37;
    pub const TRIE_NODES: u32 = 40;
    pub const TRIE_EDGES: u32 = 41;
    pub const TRIE_VALUES: u32 = 42;
    pub const TRIE_ROOTS: u32 = 43;
    pub const SYNTAX: u32 = 50;
    pub const PARSER: u32 = 51;
    pub const MACROS: u32 = 52;
    pub const MANIFEST: u32 = 60;
}

/// A node of a discrimination tree: its edges, sorted by key, and the rows
/// stored at it, in the order they were registered.
#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable, Debug, Default)]
pub struct TrieNode {
    pub first_edge: u32,
    pub edges: u32,
    pub first_value: u32,
    pub values: u32,
}

#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable, Debug)]
pub struct TrieEdge {
    pub key: KeyRow,
    pub child: u32,
}

/// The root of one discrimination tree of the pack.
#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable, Debug)]
pub struct TrieRoot {
    /// `TRIE_INSTANCES`, `TRIE_SIMP_PRE` or `TRIE_SIMP_POST`.
    pub kind: u32,
    /// The simp set, for the simp trees.
    pub set: NameId,
    pub node: u32,
}

pub const TRIE_INSTANCES: u32 = 0;
pub const TRIE_SIMP_PRE: u32 = 1;
pub const TRIE_SIMP_POST: u32 = 2;

/// The discrimination trees of a pack.
#[derive(Default)]
pub struct Tries {
    nodes: Frozen<TrieNode>,
    edges: Frozen<TrieEdge>,
    values: Frozen<u32>,
    roots: Frozen<TrieRoot>,
}

impl Tries {
    /// The root of a tree, if the pack has one.
    pub fn root(&self, kind: u32, set: NameId) -> Option<u32> {
        self.roots.as_slice().iter().find(|r| r.kind == kind && (kind == TRIE_INSTANCES || r.set == set)).map(|r| r.node)
    }

    /// The simp sets that have a tree.
    pub fn simp_sets(&self) -> Vec<NameId> {
        let mut sets: Vec<NameId> = Vec::new();
        for root in self.roots.as_slice() {
            if root.kind != TRIE_INSTANCES && !sets.contains(&root.set) {
                sets.push(root.set);
            }
        }
        sets
    }

    /// The child of `node` along `key`.
    pub fn child(&self, node: u32, key: KeyRow) -> Option<u32> {
        let n = self.nodes.as_slice()[node as usize];
        let edges = &self.edges.as_slice()[n.first_edge as usize..(n.first_edge + n.edges) as usize];
        edges.binary_search_by(|e| e.key.cmp(&key)).ok().map(|i| edges[i].child)
    }

    /// The edges out of `node`.
    pub fn edges(&self, node: u32) -> &[TrieEdge] {
        let n = self.nodes.as_slice()[node as usize];
        &self.edges.as_slice()[n.first_edge as usize..(n.first_edge + n.edges) as usize]
    }

    /// The rows stored at `node`, in registration order.
    pub fn values(&self, node: u32) -> &[u32] {
        let n = self.nodes.as_slice()[node as usize];
        &self.values.as_slice()[n.first_value as usize..(n.first_value + n.values) as usize]
    }

    /// The rows stored under exactly this path of keys.
    pub fn exact(&self, root: u32, keys: &[KeyRow]) -> &[u32] {
        let mut node = root;
        for &key in keys {
            match self.child(node, key) {
                Some(child) => node = child,
                None => return &[],
            }
        }
        self.values(node)
    }

    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }
}

/// A discrimination tree being built.
#[derive(Default)]
struct TrieBuilder {
    /// Per node: children by key, and values.
    nodes: Vec<(std::collections::BTreeMap<KeyRow, u32>, Vec<u32>)>,
}

impl TrieBuilder {
    fn new_node(&mut self) -> u32 {
        self.nodes.push(Default::default());
        self.nodes.len() as u32 - 1
    }

    fn insert(&mut self, root: u32, keys: &[KeyRow], value: u32) {
        let mut node = root;
        for &key in keys {
            node = match self.nodes[node as usize].0.get(&key) {
                Some(&child) => child,
                None => {
                    let child = self.new_node();
                    self.nodes[node as usize].0.insert(key, child);
                    child
                }
            };
        }
        self.nodes[node as usize].1.push(value);
    }

    fn finish(self) -> (Vec<TrieNode>, Vec<TrieEdge>, Vec<u32>) {
        let (mut nodes, mut edges, mut values) = (Vec::new(), Vec::new(), Vec::new());
        for (children, vals) in self.nodes {
            nodes.push(TrieNode {
                first_edge: edges.len() as u32,
                edges: children.len() as u32,
                first_value: values.len() as u32,
                values: vals.len() as u32,
            });
            edges.extend(children.into_iter().map(|(key, child)| TrieEdge { key, child }));
            values.extend(vals);
        }
        (nodes, edges, values)
    }
}

/// What a pack was made from and whether it was checked.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PackInfo {
    /// A hash of the inputs: the Lean version, the revisions of the
    /// dependencies, the versions of the exporter and of Shomei.
    pub identity: [u8; 32],
    /// The kernel checked every declaration when the pack was made.
    pub checked: bool,
    /// A description of the inputs (JSON).
    pub manifest: String,
}

impl PackInfo {
    pub fn identity_hex(&self) -> String {
        self.identity.iter().map(|b| format!("{b:02x}")).collect()
    }
}

struct PackWriter {
    out: BufWriter<File>,
    offset: u64,
    sections: Vec<SectionRow>,
}

impl PackWriter {
    fn section<T: Pod>(&mut self, id: u32, items: impl Iterator<Item = T>) -> io::Result<u64> {
        let padding = (PAGE - self.offset % PAGE) % PAGE;
        self.out.write_all(&vec![0u8; padding as usize])?;
        self.offset += padding;
        let start = self.offset;
        let mut len = 0u64;
        let mut chunk: Vec<T> = Vec::with_capacity(1 << 16);
        let mut items = items.peekable();
        while items.peek().is_some() {
            chunk.clear();
            chunk.extend(items.by_ref().take(1 << 16));
            self.out.write_all(bytemuck::cast_slice(&chunk))?;
            len += chunk.len() as u64;
        }
        self.offset += len * std::mem::size_of::<T>() as u64;
        self.sections.push(SectionRow { id, elem_size: std::mem::size_of::<T>() as u32, offset: start, len });
        Ok(len)
    }

    fn slice<T: Pod>(&mut self, id: u32, items: &[T]) -> io::Result<()> {
        self.section(id, items.iter().copied()).map(|_| ())
    }

    fn interner<T: Item + Pod>(&mut self, nodes: u32, table: u32, interner: &Interner<T>) -> io::Result<()> {
        let len = interner.len() as u32;
        self.section(nodes, (0..len).map(|i| interner.get(i)))?;
        let built = build_base_table((0..len).map(|i| interner.get(i).table_hash()));
        self.slice(table, &built)
    }

    fn blobs<E: Element + Pod>(&mut self, data: u32, ends: u32, table: u32, blobs: &Blobs<E>) -> io::Result<()> {
        let len = blobs.len() as u32;
        self.section(data, (0..len).flat_map(|i| blobs.get(i).iter().copied()))?;
        let mut end = 0u32;
        self.section(
            ends,
            (0..len).map(|i| {
                end = end.checked_add(blobs.get(i).len() as u32).expect("a pack's blob data exceeds 4 GiB");
                end
            }),
        )?;
        self.slice(table, &build_base_table(blobs.hashes()))
    }
}

/// What a pack carries beside the environment's tables, opaque to this
/// crate.
#[derive(Clone, Copy, Default)]
pub struct Extras<'a> {
    /// The serialized syntax table of the dependencies.
    pub syntax: &'a [u8],
    /// The parser state the host wrote for the dependencies.
    pub parser: &'a [u8],
    /// The macros of the dependencies that expand without running code,
    /// as read from their sources.
    pub macros: &'a [u8],
}

/// Write the environment as a pack.
///
/// The environment must not have a pack underneath it.
pub fn write(env: &Env, info: &PackInfo, extras: Extras<'_>, path: &Path) -> io::Result<()> {
    let staging = path.with_extension(format!("tmp{}", std::process::id()));
    let mut w = PackWriter { out: BufWriter::new(File::create(&staging)?), offset: 0, sections: Vec::new() };
    w.out.write_all(&vec![0u8; HEADER_BYTES as usize])?;
    w.offset = HEADER_BYTES;

    let store = &env.store;
    w.blobs(section::STR_DATA, section::STR_ENDS, section::STR_TABLE, store.names.strings())?;
    w.interner(section::NAME_NODES, section::NAME_TABLE, store.names.nodes())?;
    w.interner(section::LEVEL_NODES, section::LEVEL_TABLE, store.levels.nodes())?;
    w.blobs(section::LEVELS_DATA, section::LEVELS_ENDS, section::LEVELS_TABLE, store.levels.lists())?;
    w.blobs(section::BIGNAT_DATA, section::BIGNAT_ENDS, section::BIGNAT_TABLE, store.bignats())?;
    w.blobs(section::KV_DATA, section::KV_ENDS, section::KV_TABLE, store.kvs())?;
    w.interner(section::EXPR_NODES, section::EXPR_TABLE, store.exprs())?;
    w.blobs(section::LIST_DATA, section::LIST_ENDS, section::LIST_TABLE, env.lists())?;

    let raw = env.raw();
    w.section(section::MODULES, (0..raw.modules.len() as u32).map(|i| raw.modules.get(i)))?;
    w.section(section::CONSTS, (0..raw.consts.len() as u32).map(|i| raw.consts.get(i)))?;
    w.section(section::UNITS, (0..raw.units.len() as u32).map(|i| raw.units.get(i)))?;
    w.section(section::FACTS, (0..raw.facts.len() as u32).map(|i| raw.facts.get(i)))?;
    w.section(section::INSTANCES, (0..raw.instances.len() as u32).map(|i| raw.instances.get(i)))?;
    w.section(section::SIMPS, (0..raw.simps.len() as u32).map(|i| raw.simps.get(i)))?;
    // For each name, its newest row plus one.
    let names = store.names.len() as u32;
    let index = |head: &dyn Fn(NameId) -> u32| -> Vec<u32> {
        (0..names).map(|n| head(NameId(n))).map(|row| if row == NONE { 0 } else { row + 1 }).collect()
    };
    w.slice(section::CONST_INDEX, &index(&|n| env.const_head(n)))?;
    w.slice(section::FACT_INDEX, &index(&|n| env.fact_head(n)))?;

    // The discrimination trees: instances, and each simp set before and
    // after its subterms.
    let mut tries = TrieBuilder::default();
    let mut roots: Vec<TrieRoot> = Vec::new();
    let keys = |list| -> Vec<KeyRow> { bytemuck::cast_slice::<u32, KeyRow>(env.list_items(list)).to_vec() };
    let instances = tries.new_node();
    roots.push(TrieRoot { kind: TRIE_INSTANCES, set: NameId::ANON, node: instances });
    for i in 0..raw.instances.len() as u32 {
        tries.insert(instances, &keys(raw.instances.get(i).keys), i);
    }
    for i in 0..raw.simps.len() as u32 {
        let row = raw.simps.get(i);
        if row.kind != crate::env::SIMP_KIND_THM {
            continue;
        }
        let kind = if row.flags & crate::env::SIMP_POST != 0 { TRIE_SIMP_POST } else { TRIE_SIMP_PRE };
        let root = match roots.iter().find(|r| r.kind == kind && r.set == row.set) {
            Some(root) => root.node,
            None => {
                let node = tries.new_node();
                roots.push(TrieRoot { kind, set: row.set, node });
                node
            }
        };
        tries.insert(root, &keys(row.keys), i);
    }
    let (nodes, edges, values) = tries.finish();
    w.slice(section::TRIE_NODES, &nodes)?;
    w.slice(section::TRIE_EDGES, &edges)?;
    w.slice(section::TRIE_VALUES, &values)?;
    w.slice(section::TRIE_ROOTS, &roots)?;

    w.slice(section::SYNTAX, extras.syntax)?;
    w.slice(section::PARSER, extras.parser)?;
    w.slice(section::MACROS, extras.macros)?;
    w.slice(section::MANIFEST, info.manifest.as_bytes())?;

    let header = FileHeader {
        magic: MAGIC,
        version: FORMAT_VERSION,
        sections: w.sections.len() as u32,
        flags: if info.checked { PACK_CHECKED } else { 0 },
        _pad: 0,
        identity: info.identity,
    };
    assert!(
        std::mem::size_of::<FileHeader>() + w.sections.len() * std::mem::size_of::<SectionRow>() <= HEADER_BYTES as usize
    );
    w.out.seek(SeekFrom::Start(0))?;
    w.out.write_all(bytemuck::bytes_of(&header))?;
    w.out.write_all(bytemuck::cast_slice(&w.sections))?;
    w.out.flush()?;
    w.out.get_ref().sync_all()?;
    drop(w);
    std::fs::rename(&staging, path)
}

/// An opened pack: the environment over its tables, and what the pack says
/// about itself.
pub struct Pack {
    pub env: Env,
    pub info: PackInfo,
    pub tries: Tries,
    /// The serialized syntax table of the dependencies.
    pub syntax: Frozen<u8>,
    /// The parser state the host wrote for the dependencies.
    pub parser: Frozen<u8>,
    /// The macros of the dependencies, as read from their sources.
    pub macros: Frozen<u8>,
}

fn invalid(message: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message.into())
}

struct Mapped {
    map: Arc<Mmap>,
    sections: Vec<SectionRow>,
}

impl Mapped {
    fn get<T: Pod + Send + Sync + 'static>(&self, id: u32) -> io::Result<Frozen<T>> {
        let Some(row) = self.sections.iter().find(|s| s.id == id) else {
            return Err(invalid(format!("the pack has no section {id}")));
        };
        let bytes = row.len.checked_mul(u64::from(row.elem_size));
        let end = bytes.and_then(|b| row.offset.checked_add(b));
        if row.elem_size as usize != std::mem::size_of::<T>()
            || end.is_none_or(|end| end > self.map.len() as u64)
            || row.offset % std::mem::align_of::<T>() as u64 != 0
        {
            return Err(invalid(format!("section {id} of the pack is malformed")));
        }
        if row.len == 0 {
            return Ok(Frozen::default());
        }
        let keep: Arc<dyn Backing> = self.map.clone();
        // SAFETY: the range was checked to lie inside the mapping, which is
        // page-aligned and so aligned for `T`; `T` is plain data, valid for
        // any bytes; the mapping is read-only and lives as long as `keep`.
        Ok(unsafe { Frozen::from_raw(self.map.as_ptr().add(row.offset as usize) as *const T, row.len as usize, keep) })
    }
}

/// Open a pack by mapping it.
///
/// The file must not change while it is mapped.
pub fn open(path: &Path) -> io::Result<Pack> {
    let file = File::open(path)?;
    // SAFETY: the mapping is read-only; packs are written once under a
    // temporary name and renamed, and never modified afterwards.
    let map = Arc::new(unsafe { Mmap::map(&file)? });
    if map.len() < HEADER_BYTES as usize {
        return Err(invalid("not an environment pack: the file is too short"));
    }
    let header: FileHeader = bytemuck::pod_read_unaligned(&map[..std::mem::size_of::<FileHeader>()]);
    if header.magic != MAGIC {
        return Err(invalid("not an environment pack"));
    }
    if header.version != FORMAT_VERSION {
        return Err(invalid(format!(
            "the pack has format version {}, this Shomei reads version {FORMAT_VERSION}: rebuild the pack",
            header.version
        )));
    }
    let table_start = std::mem::size_of::<FileHeader>();
    let table_end = table_start + header.sections as usize * std::mem::size_of::<SectionRow>();
    if table_end > HEADER_BYTES as usize {
        return Err(invalid("the pack's section table is malformed"));
    }
    let sections: Vec<SectionRow> =
        map[table_start..table_end].chunks_exact(std::mem::size_of::<SectionRow>()).map(bytemuck::pod_read_unaligned).collect();
    let m = Mapped { map, sections };
    use section::*;
    let blobs = |data, ends, table| -> io::Result<Blobs<u8>> {
        Ok(Blobs::with_base(m.get(data)?, m.get(ends)?, m.get(table)?))
    };
    let names = Names::with_base(
        Interner::<NameNode>::with_base(m.get(NAME_NODES)?, m.get(NAME_TABLE)?),
        blobs(STR_DATA, STR_ENDS, STR_TABLE)?,
    );
    let levels = Levels::with_base(
        Interner::<LevelNode>::with_base(m.get(LEVEL_NODES)?, m.get(LEVEL_TABLE)?),
        Blobs::<u32>::with_base(m.get(LEVELS_DATA)?, m.get(LEVELS_ENDS)?, m.get(LEVELS_TABLE)?),
    );
    let store = Store::with_base(
        names,
        levels,
        blobs(BIGNAT_DATA, BIGNAT_ENDS, BIGNAT_TABLE)?,
        blobs(KV_DATA, KV_ENDS, KV_TABLE)?,
        Interner::<Node>::with_base(m.get(EXPR_NODES)?, m.get(EXPR_TABLE)?),
    );
    let env = Env::with_base(BaseTables {
        store,
        lists: Blobs::<u32>::with_base(m.get(LIST_DATA)?, m.get(LIST_ENDS)?, m.get(LIST_TABLE)?),
        modules: m.get::<ModuleRow>(MODULES)?,
        consts: m.get::<ConstRow>(CONSTS)?,
        const_index: m.get(CONST_INDEX)?,
        units: m.get::<UnitRow>(UNITS)?,
        facts: m.get::<FactRow>(FACTS)?,
        fact_index: m.get(FACT_INDEX)?,
        instances: m.get::<InstanceRow>(INSTANCES)?,
        simps: m.get::<SimpRow>(SIMPS)?,
    });
    let tries = Tries {
        nodes: m.get(TRIE_NODES)?,
        edges: m.get(TRIE_EDGES)?,
        values: m.get(TRIE_VALUES)?,
        roots: m.get(TRIE_ROOTS)?,
    };
    let manifest = m.get::<u8>(MANIFEST)?;
    let info = PackInfo {
        identity: header.identity,
        checked: header.flags & PACK_CHECKED != 0,
        manifest: String::from_utf8_lossy(manifest.as_slice()).into_owned(),
    };
    Ok(Pack { env, info, tries, syntax: m.get(SYNTAX)?, parser: m.get(PARSER)?, macros: m.get(MACROS)? })
}

/// The keys of a path, encoded for a lookup in [`Tries`].
pub fn key_rows(store: &Store, keys: &[Key]) -> Vec<KeyRow> {
    keys.iter().map(|&k| KeyRow::encode(store, k)).collect()
}
