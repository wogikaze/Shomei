//! Names, in the shape the ported elaborator code uses them.
//!
//! The table itself is the store's ([`shomei_store::name::Names`]): one
//! interner for the pack and everything made later.  This module gives it
//! the interface of leap-elab's `name` module (`Name`, `Part`, `Names`),
//! so that code ported from there reads the same.  A [`Name`] is the
//! store's `NameId` under another type name; a string component is given
//! by the index of its interned string.

#[path = "name_set.rs"]
mod set;
pub use set::NameSet;

use shomei_store::{
    env::Env,
    name::{NameId, Part as StorePart, StrId},
};
use std::sync::Arc;

/// A name: an index into the store's table; 0 is the anonymous name.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default, serde::Serialize, serde::Deserialize, bytemuck::Pod, bytemuck::Zeroable)]
pub struct Name(pub u32);

impl Name {
    pub const ANON: Name = Name(0);

    pub fn is_anon(self) -> bool {
        self.0 == 0
    }

    #[inline]
    pub fn id(self) -> NameId {
        NameId(self.0)
    }
}

impl From<NameId> for Name {
    fn from(n: NameId) -> Self {
        Name(n.0)
    }
}

impl From<Name> for NameId {
    fn from(n: Name) -> Self {
        NameId(n.0)
    }
}

/// The last component of a name: a string, by the index of its interned
/// string ([`Names::sym_str`]), or a number.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Part {
    Str(u32),
    Num(u64),
}

/// The name table of an environment.  Cloning shares it.
#[derive(Clone)]
pub struct Names {
    env: Arc<Env>,
}

impl Names {
    /// The names of an environment of its own that holds nothing (for tests).
    pub fn fresh() -> Self {
        Self::new(Arc::new(Env::new()))
    }

    pub fn new(env: Arc<Env>) -> Self {
        Self { env }
    }

    #[inline]
    fn table(&self) -> &shomei_store::name::Names {
        &self.env.store.names
    }

    /// Whether the builtin that stands for the code of a library declaring `n` is in force
    /// ([`Env::builtin_in_force`]).
    pub fn builtin_in_force(&self, n: Name) -> bool {
        self.env.builtin_in_force(n.id())
    }

    /// Whether a module of one of the libraries that Shomei has builtins for declares `n`.
    pub fn is_of_code_library(&self, n: Name) -> bool {
        let names = self.table();
        let root = |m: u32| names.last_str(names.root(self.env.module(m).name));
        self.env.declaring_modules(n.id()).into_iter().any(|m| matches!(root(m), Some("Mathlib" | "Batteries" | "Aesop" | "Qq")))
    }

    /// Whether the simproc `n` may be run by its builtin: as [`Names::builtin_in_force`], where one of Lean's own
    /// need not be declared in what a file imports.
    pub fn simproc_in_force(&self, n: Name) -> bool {
        self.builtin_in_force(n) || self.env.declaring_modules(n.id()).is_empty()
    }

    /// The number of names.
    pub fn len(&self) -> usize {
        self.table().len()
    }

    pub fn is_empty(&self) -> bool {
        false
    }

    /// The number of names the environment's pack holds: their indices
    /// are the same in every process that opens the pack.
    pub fn base_len(&self) -> usize {
        self.table().nodes().base_len() as usize
    }

    /// A fingerprint of the first `count` names, whatever was interned
    /// after them.
    pub(crate) fn prefix_fingerprint(&self, count: usize) -> Option<[u8; 32]> {
        if count > self.len() {
            return None;
        }
        let mut h = blake3::Hasher::new();
        h.update(b"SHOMEI-NAMES-PREFIX-V1");
        h.update(&(count as u64).to_le_bytes());
        for i in 1..count {
            let n = Name(i as u32);
            h.update(&self.prefix(n).0.to_le_bytes());
            match self.part(n) {
                Part::Str(s) => {
                    let s = self.sym_str(s).as_bytes();
                    h.update(&[0u8]);
                    h.update(&(s.len() as u64).to_le_bytes());
                    h.update(s);
                }
                Part::Num(k) => {
                    h.update(&[1u8]);
                    h.update(&k.to_le_bytes());
                }
            }
        }
        Some(*h.finalize().as_bytes())
    }

    /// Lean's `Name.hash`.
    pub fn lean_hash(&self, n: Name) -> u64 {
        self.table().hash(n.id())
    }

    pub fn find_sym(&self, s: &str) -> Option<u32> {
        self.table().find_str_id(s).map(|id| id.0)
    }

    pub fn sym(&self, s: &str) -> u32 {
        self.table().intern_str(s).0
    }

    pub fn sym_str(&self, i: u32) -> &str {
        self.table().string(StrId(i))
    }

    pub fn mk(&self, pre: Name, p: Part) -> Name {
        match p {
            Part::Str(s) => self.table().str_id(pre.id(), StrId(s)).into(),
            Part::Num(k) => self.table().num(pre.id(), k).into(),
        }
    }

    pub fn find(&self, pre: Name, p: Part) -> Option<Name> {
        match p {
            Part::Str(s) => self.table().find_str(pre.id(), self.sym_str(s)).map(Name::from),
            Part::Num(k) => self.table().find_num(pre.id(), k).map(Name::from),
        }
    }

    pub fn find_str(&self, pre: Name, s: &str) -> Option<Name> {
        self.table().find_str(pre.id(), s).map(Name::from)
    }

    pub fn str(&self, pre: Name, s: &str) -> Name {
        self.table().str(pre.id(), s).into()
    }

    pub fn num(&self, pre: Name, k: u64) -> Name {
        self.table().num(pre.id(), k).into()
    }

    /// The name with the given dot-separated components (no escaping).
    pub fn of(&self, s: &str) -> Name {
        self.table().dotted(s).into()
    }

    #[inline]
    pub fn prefix(&self, n: Name) -> Name {
        self.table().prefix(n.id()).into()
    }

    /// The last component of a name that is not the anonymous name.
    #[inline]
    pub fn part(&self, n: Name) -> Part {
        match self.table().split(n.id()) {
            Some((_, StorePart::Num(k))) => Part::Num(k),
            _ => Part::Str(self.table().last_str_id(n.id()).map_or(0, |s| s.0)),
        }
    }

    /// The last component as a string, if it is one.
    pub fn last_str(&self, n: Name) -> Option<&str> {
        if n.is_anon() {
            return None;
        }
        self.table().last_str(n.id())
    }

    pub fn parts(&self, mut n: Name) -> Vec<Part> {
        let mut v = Vec::new();
        while !n.is_anon() {
            v.push(self.part(n));
            n = self.prefix(n);
        }
        v.reverse();
        v
    }

    pub fn num_parts(&self, n: Name) -> usize {
        self.table().depth(n.id())
    }

    pub fn root(&self, n: Name) -> Name {
        self.table().root(n.id()).into()
    }

    /// Lean's `Name.appendCore`: the components of `b` after those of `a`.
    pub fn append(&self, a: Name, b: Name) -> Name {
        self.table().append(a.id(), b.id()).into()
    }

    /// For a name with macro scopes (`has_macro_scopes`), split it into
    /// `(base, has_scope_suffix)` matching Lean's `extractMacroScopes` and
    /// `MacroScopesView.review`: `None` without macro scopes;
    /// `Some((base, true))` when `_@` is present and there is at least one
    /// numeric scope after `_hyg`; `Some((base, false))` when
    /// `extractMacroScopes` yields empty scopes, so `review` emits no
    /// scope suffix.
    fn split_macro_scopes(&self, n: Name) -> Option<(Name, bool)> {
        if !self.has_macro_scopes(n) {
            return None;
        }
        let mut tail = n;
        let mut has_nums = false;
        while !tail.is_anon() && matches!(self.part(tail), Part::Num(_)) {
            has_nums = true;
            tail = self.prefix(tail);
        }
        let mut m = self.prefix(tail);
        while !m.is_anon() {
            if self.last_str(m) == Some("_@") {
                return Some((self.prefix(m), has_nums));
            }
            m = self.prefix(m);
        }
        Some((Name::ANON, false))
    }

    /// Lean's `Name.append`: append the base names and carry the macro
    /// scopes to the end.
    pub fn append_scoped(&self, a: Name, b: Name) -> Name {
        match (self.split_macro_scopes(a), self.split_macro_scopes(b)) {
            (Some(_), Some(_)) => Name::ANON,
            (Some((a_base, keep)), None) => {
                let scopes = keep.then(|| self.strip_prefix(a_base, a).unwrap_or(Name::ANON));
                let base = self.append(a_base, b);
                self.append(base, scopes.unwrap_or(Name::ANON))
            }
            (None, Some((b_base, keep))) => {
                let scopes = keep.then(|| self.strip_prefix(b_base, b).unwrap_or(Name::ANON));
                let base = self.append(a, b_base);
                self.append(base, scopes.unwrap_or(Name::ANON))
            }
            (None, None) => self.append(a, b),
        }
    }

    /// Append an atomic string component, propagating the namespace's
    /// macro scopes.
    pub fn str_scoped(&self, namespace: Name, suffix: &str) -> Name {
        if !self.has_macro_scopes(namespace) {
            return self.str(namespace, suffix);
        }
        let component = self.str(Name::ANON, suffix);
        self.append_scoped(namespace, component)
    }

    /// Look up an existing suffixed name, carrying the namespace's macro
    /// scopes to the end.
    pub fn find_str_scoped(&self, namespace: Name, suffix: &str) -> Option<Name> {
        let (base, keep) = self.split_macro_scopes(namespace).unwrap_or((namespace, false));
        let mut name = self.find_str(base, suffix)?;
        if keep {
            let mut scope = Vec::new();
            let mut n = namespace;
            while n != base {
                scope.push(self.part(n));
                n = self.prefix(n);
            }
            for part in scope.into_iter().rev() {
                name = self.find(name, part)?;
            }
        }
        Some(name)
    }

    pub fn is_prefix_of(&self, p: Name, n: Name) -> bool {
        self.table().is_prefix_of(p.id(), n.id())
    }

    /// `n` with prefix `p` removed, if `p` is a prefix.
    pub fn strip_prefix(&self, p: Name, n: Name) -> Option<Name> {
        if n == p {
            return Some(Name::ANON);
        }
        if n.is_anon() {
            return None;
        }
        let pre = self.prefix(n);
        let part = self.part(n);
        let r = self.strip_prefix(p, pre)?;
        Some(self.mk(r, part))
    }

    /// Lean's `Name.appendAfter`: `n`'s last string component extended by
    /// `suffix`, in the name before its macro scopes when it has some
    /// (`modifyBase`).
    pub fn append_after(&self, n: Name, suffix: &str) -> Name {
        let mut tail = n;
        while !tail.is_anon() && matches!(self.part(tail), Part::Num(_)) {
            tail = self.prefix(tail);
        }
        let mut base = n;
        if self.last_str(tail) == Some("_hyg") {
            let mut p = self.prefix(tail);
            while !p.is_anon() {
                if self.last_str(p) == Some("_@") {
                    base = self.prefix(p);
                    break;
                }
                p = self.prefix(p);
            }
        }
        let out = match self.last_str(base) {
            Some(s) => self.str(self.prefix(base), &format!("{s}{suffix}")),
            None => self.str(base, suffix),
        };
        // `MacroScopesView.review` emits a suffix only when there are numeric scopes.
        if base == n || tail == n {
            return out;
        }
        let scopes = self.strip_prefix(base, n).expect("macro scope prefix");
        self.append(out, scopes)
    }

    /// Lean's `Name.hasMacroScopes`: the last string component, after any
    /// numerals, is the `_hyg` marker.
    pub fn has_macro_scopes(&self, mut n: Name) -> bool {
        while !n.is_anon() {
            match self.part(n) {
                Part::Str(s) => return self.sym_str(s) == "_hyg",
                Part::Num(_) => n = self.prefix(n),
            }
        }
        false
    }

    /// Lean's `Name.eraseMacroScopes`: for a name with macro scopes, the
    /// components before its last `_@`.
    pub fn erase_macro_scopes(&self, n: Name) -> Name {
        if !self.has_macro_scopes(n) {
            return n;
        }
        let mut m = n;
        while !m.is_anon() {
            if self.last_str(m) == Some("_@") {
                return self.prefix(m);
            }
            m = self.prefix(m);
        }
        Name::ANON
    }

    /// Whether some component starts with `_` (Lean's `isInternal`).
    pub fn is_internal(&self, mut n: Name) -> bool {
        while !n.is_anon() {
            if self.last_str(n).is_some_and(|s| s.starts_with('_')) {
                return true;
            }
            n = self.prefix(n);
        }
        false
    }

    pub fn is_private(&self, n: Name) -> bool {
        let r = self.root(n);
        self.last_str(r) == Some("_private")
    }

    /// The components joined by dots, without escaping.
    pub fn display(&self, n: Name) -> String {
        if n.is_anon() {
            return "[anonymous]".into();
        }
        let mut s = String::new();
        for (i, p) in self.parts(n).into_iter().enumerate() {
            if i > 0 {
                s.push('.');
            }
            match p {
                Part::Str(x) => s.push_str(self.sym_str(x)),
                Part::Num(k) => s.push_str(&k.to_string()),
            }
        }
        s
    }
}

/// Names made after a given point of the table, in the order they were
/// made: what a file that refers to names by index needs to be read by a
/// process whose table is only the same up to that point.
#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct NameDelta(Vec<(Name, Component)>);

#[derive(serde::Serialize, serde::Deserialize)]
enum Component {
    Str(String),
    Num(u64),
}

impl NameDelta {
    pub(crate) fn capture(names: &Names, first: usize) -> Self {
        Self::capture_range(names, first, names.len())
    }

    pub(crate) fn capture_range(names: &Names, first: usize, end: usize) -> Self {
        Self(
            (first..end)
                .map(|i| {
                    let n = Name(i as u32);
                    (
                        names.prefix(n),
                        match names.part(n) {
                            Part::Str(s) => Component::Str(names.sym_str(s).to_string()),
                            Part::Num(k) => Component::Num(k),
                        },
                    )
                })
                .collect(),
        )
    }

    /// Make the names of the delta in `names` again, at the indices they
    /// had.  Indices past the pack's are not the same from one process to
    /// the next, so a file read by another process has to be written with
    /// all its names in the pack: then the delta is empty.
    pub(crate) fn restore(self, names: &Names) {
        let first = names.len();
        for (i, (prefix, part)) in self.0.into_iter().enumerate() {
            let n = match part {
                Component::Str(s) => names.str(prefix, &s),
                Component::Num(k) => names.num(prefix, k),
            };
            assert_eq!(n.0 as usize, first + i, "a file refers to names outside the pack by index");
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether every entry's prefix lies strictly before its own original
    /// index (`orig_first + i`), so that [`Self::remap_from`] cannot fail
    /// midway.
    pub(crate) fn prefixes_valid(&self, orig_first: usize) -> bool {
        self.0.iter().enumerate().all(|(i, (prefix, _))| (prefix.0 as usize) < orig_first + i)
    }

    /// Intern a delta captured at `orig_first` into `names`, where the
    /// indices `0..base_env_names` are the same as in the original table
    /// and `base_env_names..orig_first` map through `mid_remap`.  Returns
    /// the name for each original index `orig_first + i`.
    pub(crate) fn remap_from(
        self,
        orig_first: usize,
        base_env_names: usize,
        mid_remap: &[Name],
        names: &Names,
    ) -> Option<Vec<Name>> {
        if orig_first != base_env_names + mid_remap.len() || !self.prefixes_valid(orig_first) {
            return None;
        }
        let mut out = Vec::with_capacity(self.0.len());
        for (prefix, part) in self.0 {
            let pid = prefix.0 as usize;
            let mapped_pre = if pid < base_env_names {
                prefix
            } else if pid < orig_first {
                mid_remap[pid - base_env_names]
            } else {
                out[pid - orig_first]
            };
            let n = match part {
                Component::Str(s) => names.str(mapped_pre, &s),
                Component::Num(k) => names.num(mapped_pre, k),
            };
            out.push(n);
        }
        Some(out)
    }
}

/// A name as the JSON array of its components (Lean's exports write names so).
pub fn name_json(names: &Names, n: Name) -> serde_json::Value {
    let mut parts = Vec::new();
    let mut cur = n;
    while cur != Name::ANON {
        parts.push(match names.part(cur) {
            Part::Str(s) => serde_json::Value::String(names.sym_str(s).to_string()),
            Part::Num(k) => serde_json::json!(k),
        });
        cur = names.prefix(cur);
    }
    parts.reverse();
    serde_json::Value::Array(parts)
}
