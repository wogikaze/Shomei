//! The parser state a file starts from: the builtin state, and the parser-extension entries of the modules in
//! its import closure with the imports that decide which of them a file sees. `ParseExport.lean`'s output
//! provides them for stock's modules; a driver adds the modules it builds itself ([`Export::add`]).
use super::engine::Behavior;
use super::flat_export::{EntryView, FlatEntry, FlatExport};
use crate::name::{Name, Names};
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::Value;
use std::borrow::Cow;
use std::path::Path;

/// A parser-extension entry (Lean's `ParserExtension.OLeanEntry`): the parser of a
/// `Parser`, `TrailingParser`, `ParserDescr` or `TrailingParserDescr` declaration is read from the
/// environment.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Entry {
    Token(crate::parse::tokens::TokenStr),
    /// A syntax node kind (`isValidSyntaxNodeKind`).
    Kind(Name),
    Category { cat: Name, decl: Name, behavior: Behavior },
    Parser { cat: Name, decl: Name, prio: u32 },
}

impl Entry {
    pub fn as_view(&self) -> EntryView<'_> {
        match self {
            Entry::Token(t) => EntryView::Token(t.as_str()),
            Entry::Kind(k) => EntryView::Kind(*k),
            Entry::Category { cat, decl, behavior } => EntryView::Category { cat: *cat, decl: *decl, behavior: *behavior },
            Entry::Parser { cat, decl, prio } => EntryView::Parser { cat: *cat, decl: *decl, prio: *prio },
        }
    }
}

/// A direct import and the flags controlling the visibility of parser entries.
#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct Import<T = String> {
    pub module: T,
    pub exported: bool,
    pub all: bool,
}

/// What a module contributes to its importers' parser state.
#[derive(Default, serde::Serialize, serde::Deserialize)]
pub struct Module {
    /// The modules it imports, in order.
    pub imports: Vec<Import>,
    /// Its exported entries in the order it added them, each global or scoped to a namespace.
    pub entries: Vec<(Option<Name>, Entry)>,
}

/// Zero-allocation iterator over a module's parser entries.
pub enum ModuleEntries<'a> {
    Empty,
    Owned(std::slice::Iter<'a, (Option<Name>, Entry)>),
    Flat(&'a FlatExport, std::slice::Iter<'a, FlatEntry>),
}

impl<'a> Iterator for ModuleEntries<'a> {
    type Item = (Option<Name>, EntryView<'a>);
    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Empty => None,
            Self::Owned(it) => it.next().map(|(ns, e)| (*ns, e.as_view())),
            Self::Flat(flat, it) => it.next().map(|&e| flat.decode_entry(e)),
        }
    }
    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        match self {
            Self::Empty => (0, Some(0)),
            Self::Owned(it) => it.size_hint(),
            Self::Flat(_, it) => it.size_hint(),
        }
    }
}

impl ExactSizeIterator for ModuleEntries<'_> {}

#[derive(Default)]
struct OverlayNode {
    imports: Vec<Import<usize>>,
    global_cats: Vec<Name>,
}

struct ExtraNode {
    name: String,
    imports: Vec<Import<usize>>,
    global_cats: Vec<Name>,
    empty_dependency: bool,
}

#[derive(Default)]
pub struct Export {
    flat: Option<FlatExport>,
    /// The builtin state as `ParseExport.lean` writes it: lazily parsed from `flat` if unset.
    builtin: Option<Value>,
    /// Dynamic or overridden modules by graph node index (`Some` = added/replaced, `None` = removed).
    overlay_modules: FxHashMap<usize, Option<Module>>,
    /// Overridden graph edges/categories for `flat` indices `0..flat_len`.
    overlay_nodes: FxHashMap<usize, OverlayNode>,
    /// Bitset of `flat` indices marked empty by `omit_empty_dependencies` / `mark_empty_built`.
    flat_empty: Vec<u64>,
    /// Module names interned beyond `flat` (indices `flat_len..`).
    extra_index: FxHashMap<String, usize>,
    extra_nodes: Vec<ExtraNode>,
}

/// A name as `ParseExport.lean` writes it (its components), interned.
pub fn name_in(names: &mut Names, v: &Value) -> Name {
    let mut n = Name::ANON;
    for p in v.as_array().expect("name") {
        n = match p {
            Value::String(s) => names.str(n, s),
            Value::Number(k) => names.num(n, k.as_u64().expect("name component")),
            _ => panic!("name component {p}"),
        };
    }
    n
}

pub fn name_of(v: &Value) -> String {
    let parts: Vec<String> = v.as_array().map_or(Vec::new(), |a| a.iter().map(|p| p.as_str().map_or_else(|| p.to_string(), str::to_string)).collect());
    parts.join(".")
}

pub fn behavior_of(v: &Value) -> Behavior {
    match v.as_str() {
        Some("default") => Behavior::Default,
        Some("symbol") => Behavior::Symbol,
        _ => Behavior::Both,
    }
}

/// An entry as `ParseExport.lean` writes it, with its namespace if scoped.
pub(crate) fn entry_of(names: &mut Names, e: &Value) -> Option<(Option<Name>, Entry)> {
    let entry = if let Some(t) = e.get("token").and_then(Value::as_str) {
        Entry::Token(t.into())
    } else if let Some(k) = e.get("kind") {
        Entry::Kind(name_in(names, k))
    } else if let Some(c) = e.get("category") {
        Entry::Category { cat: name_in(names, c), decl: name_in(names, &e["decl"]), behavior: behavior_of(&e["behavior"]) }
    } else if let Some(d) = e.get("parser") {
        Entry::Parser { cat: name_in(names, &e["cat"]), decl: name_in(names, d), prio: e["prio"].as_u64().expect("priority") as u32 }
    } else {
        return None;
    };
    Some((e.get("scoped").map(|ns| name_in(names, ns)), entry))
}

impl Export {
    pub(super) fn from_flat(flat: FlatExport) -> Self {
        Self {
            flat: Some(flat),
            builtin: None,
            overlay_modules: FxHashMap::default(),
            overlay_nodes: FxHashMap::default(),
            flat_empty: Vec::new(),
            extra_index: FxHashMap::default(),
            extra_nodes: Vec::new(),
        }
    }

    pub fn names_fingerprint(&self) -> [u8; 32] {
        self.flat.as_ref().map_or([0u8; 32], FlatExport::names_fingerprint)
    }

    pub(super) fn open_flat(path: &Path, names: &mut Names) -> Option<Self> {
        FlatExport::open(path, names).map(Self::from_flat)
    }

    pub(super) fn extend_from_flat_base(
        base_path: &Path,
        base_env_names: usize,
        expected_base_fp: [u8; 32],
        names: &mut Names,
        extra: impl FnOnce(&mut Names) -> Vec<(String, Module)>,
    ) -> Option<Self> {
        let (builtin, mut modules) = FlatExport::try_materialize_remapped(base_path, base_env_names, expected_base_fp, names)?;
        for (name, module) in extra(names) {
            modules.insert(name, module);
        }
        Some(Self::from_modules(builtin, modules))
    }

    pub(super) fn save_flat(mut self, path: &Path, names: &Names, first_name: usize) -> Self {
        let builtin = self.take_builtin();
        let mut owned: FxHashMap<String, Module> = FxHashMap::default();
        let flat_len = self.flat_len();
        if let Some(flat) = &self.flat {
            for i in 0..flat_len {
                if let Some(ov) = self.overlay_modules.get(&i) {
                    if let Some(m) = ov {
                        owned.insert(flat.mod_name(i).to_owned(), Module {
                            imports: m.imports.clone(),
                            entries: m.entries.clone(),
                        });
                    }
                } else if let Some(m) = flat.materialize_module(i) {
                    owned.insert(flat.mod_name(i).to_owned(), m);
                }
            }
        }
        for (i, ov) in self.overlay_modules {
            if i >= flat_len
                && let Some(m) = ov
            {
                owned.insert(self.extra_nodes[i - flat_len].name.clone(), m);
            }
        }
        let flat = super::flat_export::write_export(path, names, first_name, &builtin, &owned);
        Self::from_flat(flat)
    }

    pub fn from_modules(builtin: Value, modules: FxHashMap<String, Module>) -> Self {
        let mut out = Export { builtin: Some(builtin), ..Export::default() };
        for (name, module) in modules {
            out.add(name, module);
        }
        out
    }

    pub fn load(path: &str, names: &mut Names) -> Export {
        let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{path}: {e}"));
        Self::from_jsonl(&text, names)
    }

    pub fn from_jsonl(text: &str, names: &mut Names) -> Export {
        let mut out = Export::default();
        for line in text.lines() {
            let v: Value = serde_json::from_str(line).expect("export line");
            if let Some(b) = v.get("builtin") {
                out.builtin = Some(b.clone());
                continue;
            }
            let imports = v["imports"].as_array().unwrap().iter().map(|i| Import {
                module: name_of(&i["module"]), exported: i["exported"] == true, all: i["all"] == true,
            }).collect();
            let entries = v["entries"].as_array().unwrap().iter().filter_map(|e| entry_of(names, e)).collect();
            out.add(name_of(&v["module"]), Module { imports, entries });
        }
        out
    }

    /// The builtin parser metadata JSON, lazily parsed from the memory-mapped export if needed.
    pub fn builtin(&self) -> Cow<'_, Value> {
        if let Some(v) = &self.builtin {
            Cow::Borrowed(v)
        } else if let Some(flat) = &self.flat {
            Cow::Owned(flat.parse_builtin())
        } else {
            Cow::Owned(Value::Null)
        }
    }

    pub fn set_builtin(&mut self, value: Value) {
        self.builtin = Some(value);
    }

    pub fn take_builtin(&mut self) -> Value {
        if let Some(v) = self.builtin.take() {
            v
        } else if let Some(flat) = &self.flat {
            flat.parse_builtin()
        } else {
            Value::Null
        }
    }

    #[inline]
    fn flat_len(&self) -> usize {
        self.flat.as_ref().map_or(0, FlatExport::len)
    }

    #[inline]
    fn total_nodes(&self) -> usize {
        self.flat_len() + self.extra_nodes.len()
    }

    #[inline]
    fn lookup_idx(&self, name: &str) -> Option<usize> {
        if let Some(flat) = &self.flat
            && let Some(i) = flat.lookup(name)
        {
            return Some(i);
        }
        self.extra_index.get(name).copied()
    }

    fn intern_idx(&mut self, name: &str) -> usize {
        if let Some(i) = self.lookup_idx(name) {
            return i;
        }
        let i = self.total_nodes();
        self.extra_nodes.push(ExtraNode {
            name: name.to_owned(),
            imports: Vec::new(),
            global_cats: Vec::new(),
            empty_dependency: false,
        });
        self.extra_index.insert(name.to_owned(), i);
        i
    }

    #[inline]
    fn node_name(&self, idx: usize) -> &str {
        let flat_len = self.flat_len();
        if idx < flat_len {
            self.flat.as_ref().unwrap().mod_name(idx)
        } else {
            self.extra_nodes[idx - flat_len].name.as_str()
        }
    }

    #[inline]
    fn is_empty_dependency(&self, idx: usize) -> bool {
        let flat_len = self.flat_len();
        if idx < flat_len {
            let w = idx >> 6;
            w < self.flat_empty.len() && (self.flat_empty[w] & (1u64 << (idx & 63))) != 0
        } else {
            self.extra_nodes[idx - flat_len].empty_dependency
        }
    }

    fn set_empty_dependency(&mut self, idx: usize, val: bool) {
        let flat_len = self.flat_len();
        if idx < flat_len {
            let w = idx >> 6;
            if val {
                if self.flat_empty.len() <= w {
                    self.flat_empty.resize(w + 1, 0);
                }
                self.flat_empty[w] |= 1u64 << (idx & 63);
            } else if w < self.flat_empty.len() {
                self.flat_empty[w] &= !(1u64 << (idx & 63));
            }
        } else {
            self.extra_nodes[idx - flat_len].empty_dependency = val;
        }
    }

    #[inline]
    fn for_each_import(&self, idx: usize, mut f: impl FnMut(usize, bool, bool)) {
        let flat_len = self.flat_len();
        if idx < flat_len {
            if let Some(ov) = self.overlay_nodes.get(&idx) {
                for e in &ov.imports {
                    f(e.module, e.exported, e.all);
                }
            } else {
                for e in self.flat.as_ref().unwrap().mod_imports(idx) {
                    f(e.target as usize, e.exported(), e.all());
                }
            }
        } else {
            for e in &self.extra_nodes[idx - flat_len].imports {
                f(e.module, e.exported, e.all);
            }
        }
    }

    #[inline]
    fn for_each_global_cat(&self, idx: usize, mut f: impl FnMut(Name)) {
        let flat_len = self.flat_len();
        if idx < flat_len {
            if let Some(ov) = self.overlay_nodes.get(&idx) {
                for &c in &ov.global_cats {
                    f(c);
                }
            } else {
                for &c in self.flat.as_ref().unwrap().mod_gcats(idx) {
                    f(Name(c));
                }
            }
        } else {
            for &c in &self.extra_nodes[idx - flat_len].global_cats {
                f(c);
            }
        }
    }

    fn post_order(&self, i: usize, done: &mut [bool], out: &mut Vec<usize>) {
        if std::mem::replace(&mut done[i], true) {
            return;
        }
        let flat_len = self.flat_len();
        if i < flat_len {
            if let Some(ov) = self.overlay_nodes.get(&i) {
                for edge in &ov.imports {
                    self.post_order(edge.module, done, out);
                }
            } else {
                for edge in self.flat.as_ref().unwrap().mod_imports(i) {
                    self.post_order(edge.target as usize, done, out);
                }
            }
        } else {
            for edge in &self.extra_nodes[i - flat_len].imports {
                self.post_order(edge.module, done, out);
            }
        }
        out.push(i);
    }

    /// Whether a module is currently defined in this export.
    pub fn has_module(&self, name: &str) -> bool {
        let Some(idx) = self.lookup_idx(name) else { return false };
        if let Some(ov) = self.overlay_modules.get(&idx) {
            ov.is_some()
        } else {
            idx < self.flat_len() && self.flat.as_ref().unwrap().mod_defined(idx)
        }
    }

    /// Whether `name` has no parser entries. Panics if `name` is unknown to this export.
    pub fn module_entries_empty(&self, name: &str) -> bool {
        let idx = self.lookup_idx(name).unwrap_or_else(|| panic!("no parser export for module {name}"));
        if let Some(ov) = self.overlay_modules.get(&idx) {
            ov.as_ref().unwrap_or_else(|| panic!("no parser export for module {name}")).entries.is_empty()
        } else if idx < self.flat_len() {
            let flat = self.flat.as_ref().unwrap();
            assert!(flat.mod_defined(idx), "no parser export for module {name}");
            flat.mod_entries(idx).is_empty()
        } else {
            panic!("no parser export for module {name}");
        }
    }

    /// Zero-allocation iterator over the parser entries of `name`.
    pub fn module_entries(&self, name: &str) -> ModuleEntries<'_> {
        let Some(idx) = self.lookup_idx(name) else { return ModuleEntries::Empty };
        if let Some(ov) = self.overlay_modules.get(&idx) {
            match ov {
                Some(m) => ModuleEntries::Owned(m.entries.iter()),
                None => ModuleEntries::Empty,
            }
        } else if idx < self.flat_len() {
            let flat = self.flat.as_ref().unwrap();
            ModuleEntries::Flat(flat, flat.mod_entries(idx).iter())
        } else {
            ModuleEntries::Empty
        }
    }

    /// All currently defined module names.
    pub fn module_names(&self) -> Vec<&str> {
        let flat_len = self.flat_len();
        let mut out = Vec::new();
        if let Some(flat) = &self.flat {
            for i in 0..flat_len {
                let present = match self.overlay_modules.get(&i) {
                    Some(ov) => ov.is_some(),
                    None => flat.mod_defined(i),
                };
                if present {
                    out.push(flat.mod_name(i));
                }
            }
        }
        for (&i, ov) in &self.overlay_modules {
            if i >= flat_len && ov.is_some() {
                out.push(self.extra_nodes[i - flat_len].name.as_str());
            }
        }
        out
    }

    /// Number of defined modules and total parser entries across them (for diagnostics/census).
    pub fn module_stats(&self) -> (usize, usize) {
        let flat_len = self.flat_len();
        let mut mods = 0usize;
        let mut entries = 0usize;
        if let Some(flat) = &self.flat {
            for i in 0..flat_len {
                match self.overlay_modules.get(&i) {
                    Some(Some(m)) => {
                        mods += 1;
                        entries += m.entries.len();
                    }
                    Some(None) => {}
                    None if flat.mod_defined(i) => {
                        mods += 1;
                        entries += flat.mod_entries(i).len();
                    }
                    None => {}
                }
            }
        }
        for (&i, ov) in &self.overlay_modules {
            if i >= flat_len
                && let Some(m) = ov
            {
                mods += 1;
                entries += m.entries.len();
            }
        }
        (mods, entries)
    }

    /// Add a module, or replace the one of that name.
    pub fn add(&mut self, name: String, m: Module) {
        let i = self.intern_idx(&name);
        let imports = m.imports.iter().map(|edge| Import {
            module: self.intern_idx(&edge.module), exported: edge.exported, all: edge.all,
        }).collect();
        let global_cats: Vec<Name> = m.entries.iter().filter_map(|(ns, e)| match e {
            Entry::Category { cat, .. } if ns.is_none() => Some(*cat),
            _ => None,
        }).collect();
        let flat_len = self.flat_len();
        if i < flat_len {
            self.overlay_nodes.insert(i, OverlayNode { imports, global_cats });
            self.set_empty_dependency(i, false);
        } else {
            let node = &mut self.extra_nodes[i - flat_len];
            node.imports = imports;
            node.global_cats = global_cats;
            node.empty_dependency = false;
        }
        self.overlay_modules.insert(i, Some(m));
    }

    pub fn remove(&mut self, name: &str) -> Option<Module> {
        let i = self.lookup_idx(name)?;
        let flat_len = self.flat_len();
        let module = if let Some(ov) = self.overlay_modules.get_mut(&i) {
            ov.take()?
        } else if i < flat_len {
            let m = self.flat.as_ref().unwrap().materialize_module(i)?;
            self.overlay_modules.insert(i, None);
            m
        } else {
            return None;
        };
        if i < flat_len {
            self.overlay_nodes.insert(i, OverlayNode::default());
            self.set_empty_dependency(i, false);
        } else {
            let node = &mut self.extra_nodes[i - flat_len];
            node.imports.clear();
            node.global_cats.clear();
            node.empty_dependency = false;
        }
        Some(module)
    }

    /// Project modules delimit the dependency prefix even when stock exported no parser entries for
    /// them. Their own builds can introduce categories used when later parser entries are compiled.
    pub fn omit_empty_dependencies(&mut self, dependencies: &[String]) {
        for name in dependencies {
            if self.has_module(name) && self.module_entries_empty(name)
                && let Some(idx) = self.lookup_idx(name)
            {
                self.set_empty_dependency(idx, true);
            }
        }
    }

    /// Mark a finished build module with no parser entries so `parser_sources` omits it just like empty dependencies.
    pub fn mark_empty_built(&mut self, name: &str) {
        if self.has_module(name) && self.module_entries_empty(name)
            && let Some(idx) = self.lookup_idx(name)
        {
            self.set_empty_dependency(idx, true);
        }
    }

    /// Collect every global parser category (`Entry::Category` with `ns.is_none()`) in `m`'s public import closure.
    pub fn public_global_categories(&self, m: &str, out: &mut FxHashSet<Name>) {
        let Some(root) = self.lookup_idx(m) else { return };
        let mut seen = vec![false; self.total_nodes()];
        let mut stack = Vec::new();
        self.for_each_import(root, |target, exported, _| {
            if exported {
                stack.push(target);
            }
        });
        while let Some(i) = stack.pop() {
            if std::mem::replace(&mut seen[i], true) {
                continue;
            }
            self.for_each_global_cat(i, |c| {
                out.insert(c);
            });
            self.for_each_import(i, |target, exported, _| {
                if exported {
                    stack.push(target);
                }
            });
        }
    }

    pub fn public_closure(&self, m: &str) -> Vec<&str> {
        let Some(root) = self.lookup_idx(m) else { return Vec::new() };
        let mut seen = vec![false; self.total_nodes()];
        let mut stack = Vec::new();
        self.for_each_import(root, |target, exported, _| {
            if exported {
                stack.push(target);
            }
        });
        let mut out = Vec::new();
        while let Some(i) = stack.pop() {
            if std::mem::replace(&mut seen[i], true) {
                continue;
            }
            out.push(self.node_name(i));
            self.for_each_import(i, |target, exported, _| {
                if exported {
                    stack.push(target);
                }
            });
        }
        out
    }

    /// Visible sources of parser entries for an already-registered module `name`, without materializing its `Import` list.
    pub fn parser_sources_of(&self, name: &str, is_module: bool) -> Option<Vec<&str>> {
        if !self.has_module(name) {
            return None;
        }
        let root = self.lookup_idx(name)?;
        let private_level = !is_module;
        let total = self.total_nodes();
        let mut access = vec![0u8; total];
        let mut stack = Vec::new();
        self.for_each_import(root, |target, _, all| {
            stack.push((target, private_level || all));
        });
        while let Some((i, all)) = stack.pop() {
            let level = if all { 2 } else { 1 };
            if access[i] >= level {
                continue;
            }
            access[i] = level;
            self.for_each_import(i, |target, exported, edge_all| {
                if exported || all {
                    stack.push((target, private_level || (all && edge_all)));
                }
            });
        }
        let mut order = Vec::new();
        let mut done = vec![false; total];
        let mut out = Vec::new();
        let mut roots = Vec::new();
        self.for_each_import(root, |target, _, _| roots.push(target));
        for target in roots {
            self.post_order(target, &mut done, &mut order);
            out.extend(
                order
                    .drain(..)
                    .filter(|&j| access[j] != 0 && !self.is_empty_dependency(j))
                    .map(|j| self.node_name(j)),
            );
        }
        Some(out)
    }

    /// Visible sources of parser entries, in Lean's postorder. Both traversals include empty modules:
    /// their exports decide visibility and their private imports can decide the order of two visible sources.
    ///
    /// Matches Lean's `importModulesCore` (`Lean/Elab/Import.lean`, `Lean/Environment.lean`):
    /// - Under `module` (`is_module == true`, `globalLevel` is `.exported`/`.server`): an ordinary import
    ///   exposes public imports, and `import all` exposes every direct import, with private access
    ///   continuing only across further `import all` edges.
    /// - Outside `module` (`is_module == false`, `globalLevel == .private`): `importAll` stays `true`
    ///   across every transitive edge regardless of `public` / `import all` annotations.
    pub fn parser_sources<'s>(&'s self, imports: &'s [Import], is_module: bool) -> Vec<&'s str> {
        let private_level = !is_module;
        let total = self.total_nodes();
        let mut access = vec![0u8; total];
        let mut stack: Vec<_> = imports
            .iter()
            .filter_map(|e| Some((self.lookup_idx(&e.module)?, private_level || e.all)))
            .collect();
        while let Some((i, all)) = stack.pop() {
            let level = if all { 2 } else { 1 };
            if access[i] >= level {
                continue;
            }
            access[i] = level;
            self.for_each_import(i, |target, exported, edge_all| {
                if exported || all {
                    stack.push((target, private_level || (all && edge_all)));
                }
            });
        }
        let mut order = Vec::new();
        let mut done = vec![false; total];
        let mut missing = FxHashSet::default();
        let mut out = Vec::new();
        for edge in imports {
            let m = &edge.module;
            if let Some(i) = self.lookup_idx(m) {
                self.post_order(i, &mut done, &mut order);
                out.extend(
                    order
                        .drain(..)
                        .filter(|&j| access[j] != 0 && !self.is_empty_dependency(j))
                        .map(|j| self.node_name(j)),
                );
            } else if missing.insert(m.as_str()) {
                out.push(m.as_str());
            }
        }
        out
    }

    pub fn materialize_module(&self, name: &str) -> Option<Module> {
        let i = self.lookup_idx(name)?;
        if let Some(ov) = self.overlay_modules.get(&i) {
            ov.as_ref().map(|m| Module { imports: m.imports.clone(), entries: m.entries.clone() })
        } else if i < self.flat_len() {
            self.flat.as_ref().unwrap().materialize_module(i)
        } else {
            None
        }
    }
}

// leap-elab's tests of this file build their own stores; they wait for a port.
#[cfg(any())]
mod tests {
    use super::*;

    fn ordinary(module: &str) -> Import {
        Import { module: module.into(), exported: true, all: false }
    }

    #[test]
    fn import_all_upgrades_a_public_path_and_stops_at_ordinary_imports() {
        let edges = |name: &str, exported, all| Import { module: name.into(), exported, all };
        let mut export = Export::default();
        let module = |imports| Module { imports, entries: Vec::new() };
        export.add("B".into(), module(vec![edges("Private", false, false), edges("Inner", false, true)]));
        export.add("Private".into(), module(vec![edges("Hidden", false, true)]));
        export.add("Inner".into(), module(vec![edges("Visible", false, false)]));
        export.add("A".into(), module(vec![edges("B", true, false), edges("B", false, true)]));
        assert_eq!(export.parser_sources(&[ordinary("A")], true), ["B", "A"]);
        for paths in [[ordinary("A"), edges("A", false, true)], [edges("A", false, true), ordinary("A")]] {
            assert_eq!(export.parser_sources(&paths, true), ["Private", "Visible", "Inner", "B", "A"]);
        }
        assert_eq!(
            export.parser_sources(&[ordinary("A")], false),
            ["Hidden", "Private", "Visible", "Inner", "B", "A"]
        );
    }

    #[test]
    fn legacy_root_sees_transitive_private_imports_while_module_root_requires_import_all() {
        let edges = |name: &str, exported, all| Import { module: name.into(), exported, all };
        let mut export = Export::default();
        let module = |imports| Module { imports, entries: vec![(None, Entry::Kind(Name(3)))] };
        export.add("DeepPrivate".into(), module(vec![]));
        export.add("Derive".into(), module(vec![edges("DeepPrivate", false, false)]));
        export.add("ProjectionReplay".into(), module(vec![edges("Derive", false, false)]));
        assert_eq!(
            export.parser_sources(&[ordinary("ProjectionReplay")], false),
            ["DeepPrivate", "Derive", "ProjectionReplay"]
        );
        assert_eq!(
            export.parser_sources(&[ordinary("ProjectionReplay")], true),
            ["ProjectionReplay"]
        );
        assert_eq!(
            export.parser_sources(&[edges("ProjectionReplay", false, true)], true),
            ["Derive", "ProjectionReplay"]
        );
    }

    #[test]
    fn visibility_uses_private_imports_for_order_and_tracks_module_replacement() {
        let mut export = Export::default();
        let module = |imports: &[&str], exported: &[&str]| Module {
            imports: imports.iter().map(|s| Import { module: (*s).into(), exported: exported.contains(s), all: false }).collect(),
            entries: vec![(None, Entry::Kind(Name(3)))],
        };
        export.add("A".into(), module(&[], &[]));
        export.add("B".into(), module(&["A"], &[]));
        export.add("C".into(), module(&["B"], &["B"]));
        let imports = vec![ordinary("C"), ordinary("A"), ordinary("Missing"), ordinary("Missing")];
        assert_eq!(export.parser_sources(&imports, true), ["A", "B", "C", "Missing"]);
        assert_eq!(export.parser_sources(&[ordinary("C")], true), ["B", "C"]);
        assert_eq!(export.parser_sources(&[ordinary("C")], false), ["A", "B", "C"]);
        let saved = export.remove("C").unwrap();
        assert_eq!(export.parser_sources(&imports, true), ["C", "A", "Missing"]);
        export.add("C".into(), saved);
        assert_eq!(export.parser_sources(&imports, true), ["A", "B", "C", "Missing"]);
        export.add("C".into(), module(&["A"], &["A"]));
        assert_eq!(export.parser_sources(&imports, true), ["A", "C", "Missing"]);
        export.add("C".into(), module(&["Ghost"], &["Ghost"]));
        assert_eq!(export.parser_sources(&[ordinary("C")], true), ["Ghost", "C"]);
        export.add("Ghost".into(), module(&["A"], &["A"]));
        assert_eq!(export.parser_sources(&[ordinary("C")], true), ["A", "Ghost", "C"]);
        let mut empty = module(&["Ghost"], &["Ghost"]);
        empty.entries.clear();
        export.add("Bridge".into(), empty);
        assert_eq!(export.parser_sources(&[ordinary("Bridge"), ordinary("B")], true), ["A", "Ghost", "Bridge", "B"]);
        export.omit_empty_dependencies(&["Bridge".into()]);
        assert_eq!(export.parser_sources(&[ordinary("Bridge")], true), ["A", "Ghost"]);
        let path = std::env::temp_dir().join(format!("leap-flat-export-vis-{}", std::process::id()));
        let names = Names::new();
        let restored = export.save_flat(&path, &names, 0);
        assert_eq!(restored.parser_sources(&[ordinary("C")], true), ["A", "Ghost", "C"]);
        assert_eq!(restored.parser_sources_of("C", true).unwrap(), ["A", "Ghost"]);
        std::fs::remove_file(path).unwrap();
    }

    #[test]
    #[should_panic(expected = "no parser export for module Missing")]
    fn module_entries_empty_panics_on_unknown_module() {
        let export = Export::default();
        let _ = export.module_entries_empty("Missing");
    }
}
