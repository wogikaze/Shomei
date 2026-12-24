//! Auxiliary constants in declaration order, indexed by name. A later declaration of the same name shadows
//! its earlier entry, as when a recursive definition replaces its provisional axiom.
use crate::{env::{Const, Kind, Store}, modules::Exported, name::Name};
use rustc_hash::FxHashMap;
use std::{cell::OnceCell, sync::Arc};

/// Only staged Lean addDecls need the checked view before publication.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Check {
    Ordinary,
    Staged(crate::kernel::worker::CheckLimit),
    Omitted,
}

#[derive(Clone)]
pub(super) struct Entry {
    check: Check,
    pub(super) constant: Const,
    pub(super) exported: Exported,
    axiom: OnceCell<Box<Const>>,
    pub(super) revision: u64,
}

impl Entry {
    pub(super) fn get(&self, exporting: bool) -> Option<&Const> {
        if !exporting {
            return Some(&self.constant);
        }
        match self.exported {
            Exported::AsIs => Some(&self.constant),
            Exported::Axiom => Some(self.axiom.get_or_init(|| {
                Box::new(self.constant.exported_axiom())
            })),
            Exported::Absent => None,
        }
    }
}

#[derive(Clone, Default)]
pub struct AuxDecls {
    inherited: Snapshot,
    declarations: Arc<Vec<Entry>>,
    by_name: FxHashMap<Name, usize>,
    frozen: Snapshot,
    revision: u64,
}

/// Closed declaration prefixes shared by realization environments. A branch appends its own declarations
/// without copying the declarations or name index of its inherited prefix.
#[derive(Clone, Default)]
pub(super) struct Snapshot {
    declarations: im::Vector<Entry>,
    by_name: im::HashMap<Name, usize, rustc_hash::FxBuildHasher>,
}

impl AuxDecls {
    pub(super) fn from_snapshot(snapshot: Snapshot) -> Self {
        Self { inherited: snapshot.clone(), frozen: snapshot, ..Self::default() }
    }

    pub fn push(&mut self, constant: Const, exported: Exported) {
        self.push_checked(constant, exported, Check::Ordinary);
    }
    pub(crate) fn push_checked(&mut self, constant: Const, exported: Exported, check: Check) {
        self.push_entry(Entry { constant, exported, check, axiom: OnceCell::new(), revision: 0 });
    }
    pub(crate) fn check(&self, name: Name) -> Check {
        self.entry(name).map_or(Check::Ordinary, |e| e.check)
    }
    pub(super) fn push_entry(&mut self, mut entry: Entry) {
        self.revision += 1;
        entry.revision = self.revision;
        self.by_name.insert(entry.constant.name, self.declarations.len());
        Arc::make_mut(&mut self.declarations).push(entry);
    }
    /// Restore the branch to its first `len` declarations. Snapshots handed to realizations retain their own prefix.
    pub fn truncate(&mut self, len: usize) {
        if len == self.len() {
            return;
        }
        self.revision += 1;
        let inherited = self.inherited.declarations.len();
        let keep = len.checked_sub(inherited).expect("cannot truncate inherited declarations");
        let removed: Vec<Name> = Arc::make_mut(&mut self.declarations).drain(keep..).map(|c| c.constant.name).collect();
        for n in removed {
            self.by_name.remove(&n);
            if let Some(i) = self.declarations.iter().rposition(|c| c.constant.name == n) {
                self.by_name.insert(n, i);
            }
        }
        if len < self.frozen.declarations.len() {
            for c in self.frozen.declarations.split_off(len) {
                let name = c.constant.name;
                let previous = self.by_name.get(&name).map(|&i| inherited + i)
                    .or_else(|| self.inherited.by_name.get(&name).copied());
                match previous {
                    Some(i) => { self.frozen.by_name.insert(name, i); }
                    None => { self.frozen.by_name.remove(&name); }
                }
            }
        }
    }
    pub fn clear(&mut self) {
        if !self.is_empty() {
            self.revision += 1;
        }
        self.inherited = Snapshot::default();
        self.frozen = Snapshot::default();
        if let Some(declarations) = Arc::get_mut(&mut self.declarations) {
            declarations.clear();
        } else {
            self.declarations = Arc::default();
        }
        self.by_name.clear();
    }
    pub(super) fn revision(&self) -> u64 { self.revision }
    pub fn len(&self) -> usize { self.inherited.declarations.len() + self.declarations.len() }
    pub fn is_empty(&self) -> bool { self.inherited.declarations.is_empty() && self.declarations.is_empty() }
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = &Const> {
        self.inherited.declarations.iter().chain(self.declarations.iter()).map(|entry| &entry.constant)
    }
    /// Declarations a branch sees before it publishes its own additions.
    pub fn entries(&self) -> impl DoubleEndedIterator<Item = (&Const, Exported)> {
        self.inherited.declarations.iter().chain(self.declarations.iter())
            .map(|entry| (&entry.constant, entry.exported))
    }
    pub(super) fn since(&self, len: usize) -> &[Entry] {
        &self.declarations[len - self.inherited.declarations.len()..]
    }
    pub(super) fn entry(&self, name: Name) -> Option<&Entry> {
        self.by_name.get(&name).map(|&i| &self.declarations[i])
            .or_else(|| self.inherited.by_name.get(&name).map(|&i| &self.inherited.declarations[i]))
    }

    pub(super) fn diagnostic_view(&self) -> DiagnosticView {
        DiagnosticView { inherited: self.inherited.clone(), declarations: self.declarations.clone() }
    }

    pub(super) fn snapshot(&mut self, store: &mut Store) -> Snapshot {
        let first = self.frozen.declarations.len() - self.inherited.declarations.len();
        for c in &self.declarations[first..] {
            let mut constant = c.constant.clone();
            let mut persist = |e| store.persist(e).expect("a realization environment's closed constant");
            constant.ty = persist(constant.ty);
            match &mut constant.kind {
                Kind::Def { value, .. } | Kind::Opaque { value, .. } => *value = persist(*value),
                Kind::Thm { value, .. } => if let Some(e) = value.get_ready() { *value = crate::env::LazyExpr::ready(persist(e)); },
                Kind::Rec { rules, .. } => for r in rules { r.rhs = persist(r.rhs); },
                _ => {}
            }
            self.frozen.by_name.insert(constant.name, self.frozen.declarations.len());
            self.frozen.declarations.push_back(Entry { constant, exported: c.exported, check: c.check, axiom: OnceCell::new(), revision: 0 });
        }
        self.frozen.clone()
    }
}

pub(super) struct DiagnosticView {
    inherited: Snapshot,
    declarations: Arc<Vec<Entry>>,
}

impl DiagnosticView {
    pub(super) fn iter(&self) -> impl DoubleEndedIterator<Item = &Entry> {
        self.inherited.declarations.iter().chain(self.declarations.iter())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{env::Kind, expr::Expr};

    fn get(aux: &AuxDecls, name: Name) -> Option<&Const> {
        aux.entry(name)?.get(false)
    }

    #[test]
    fn newest_declaration_shadows_without_changing_insertion_order() {
        let mut aux = AuxDecls::default();
        let first = Const { name: Name(1), lparams: Vec::new(), ty: Expr(0), kind: Kind::Axiom, unsafe_: false };
        aux.push(first.clone(), Exported::AsIs);
        aux.push(Const { name: Name(2), ..first.clone() }, Exported::AsIs);
        aux.push(Const { ty: Expr(7), ..first }, Exported::AsIs);
        assert_eq!(get(&aux, Name(1)).unwrap().ty, Expr(7));
        assert_eq!(aux.iter().map(|c| c.name).collect::<Vec<_>>(), [Name(1), Name(2), Name(1)]);
        aux.clear();
        assert!(get(&aux, Name(1)).is_none());
        aux.push(Const { name: Name(1), lparams: Vec::new(), ty: Expr(9), kind: Kind::Axiom, unsafe_: false }, Exported::AsIs);
        assert_eq!(get(&aux, Name(1)).unwrap().ty, Expr(9));
    }

    #[test]
    fn realization_prefixes_share_closed_declarations_and_isolate_shadowing_branches() {
        let mut store = Store::empty();
        let mut aux = AuxDecls::default();
        let value = store.prop();
        let level = store.lv.succ(crate::level::LevelStore::ZERO);
        let ty = store.sort(level);
        for i in 0..193 {
            let name = store.names.of(&format!("aux{i}"));
            aux.push(Const { name, lparams: Vec::new(), ty, kind: Kind::Def { value, hints: crate::env::Hints::Opaque, all: crate::env::Block::Alone, partial: false }, unsafe_: false }, Exported::AsIs);
        }
        let first = aux.snapshot(&mut store);
        let name = first.declarations[0].constant.name;
        let c = get(&aux, name).unwrap();
        aux.push(Const { ty: value, kind: Kind::Axiom, ..c.clone() }, Exported::AsIs);
        let second = aux.snapshot(&mut store);
        assert!(std::ptr::eq(&first.declarations[0], &second.declarations[0]));
        assert_eq!(first.by_name.get(&name), Some(&0));
        assert_eq!(second.by_name.get(&name), Some(&193));
        let mut branch = AuxDecls::from_snapshot(first.clone());
        assert_eq!(branch.len(), 193);
        assert_eq!(get(&branch, name).unwrap().ty, first.declarations[0].constant.ty);
        branch.push(get(&aux, name).unwrap().clone(), Exported::AsIs);
        assert_eq!(get(&branch, name).unwrap().ty, value);
        assert_eq!(branch.iter().map(|c| c.name).collect::<Vec<_>>(), aux.iter().map(|c| c.name).collect::<Vec<_>>());
        let branch_snapshot = branch.snapshot(&mut store);
        branch.truncate(first.declarations.len());
        let rolled_back = branch.snapshot(&mut store);
        assert_eq!(rolled_back.by_name.get(&name), Some(&0));
        assert_eq!(branch_snapshot.by_name.get(&name), Some(&193));
        aux.truncate(192);
        let replacement = store.names.of("replacement");
        aux.push(Const { name: replacement, ..get(&aux, name).unwrap().clone() }, Exported::AsIs);
        let rebuilt = aux.snapshot(&mut store);
        assert_eq!(rebuilt.by_name.get(&name), Some(&0));
        assert!(!rebuilt.by_name.contains_key(&first.declarations[192].constant.name));
        assert_eq!(rebuilt.declarations[192].constant.name, replacement);
        branch.clear();
        aux.clear();
        store.ex.rewind();
        store.lv.rewind();
        let first = AuxDecls::from_snapshot(first);
        let second = AuxDecls::from_snapshot(second);
        let branch = AuxDecls::from_snapshot(branch_snapshot);
        assert!(matches!(store.get(get(&first, name).unwrap().ty), crate::expr::E::Sort(_)));
        assert_eq!(get(&second, name).unwrap().ty, get(&branch, name).unwrap().ty);
        assert!(matches!(get(&second, name).unwrap().kind, Kind::Axiom));
        assert_eq!(second.iter().rev().next().unwrap().name, name);
        assert_eq!(first.len(), 193);
        assert_eq!(second.len(), 194);
    }
}
