//! Comparing two environments declaration by declaration
//! (`quality/conformance.md`, "差分検査").
//!
//! The two sides are the host's files for the same modules written by two
//! producers: two hosts (premise V9), or the host and Shomei.  The
//! comparison of declarations is the one of the subset guarantee (S2):
//! names, kinds, universe parameters and types have to be the same terms,
//! values may differ inside proofs, and the proofs of theorems are not
//! compared.  Auxiliary information is compared entry by entry.

use rustc_hash::{FxHashMap, FxHashSet};
use shomei_host::{
    DeclFiles, HostError,
    read::{read_aux, read_decls},
};
use shomei_store::{
    Decl, NameId, Store,
    aux::Entry,
    s2::{Comparison, Mismatch},
};
use std::path::Path;

type Result<T> = std::result::Result<T, HostError>;

/// One side of a comparison: the declarations of some modules, each with
/// the name of its module.
pub struct Side {
    pub decls: Vec<(NameId, Decl)>,
}

impl Side {
    /// Read the declarations of the modules `wanted` accepts.
    pub fn read(store: &Store, files: &DeclFiles, wanted: &dyn Fn(&str) -> bool) -> Result<Self> {
        let mut decls: Vec<(u32, Decl)> = Vec::new();
        let modules = read_decls(store, files, |module, decl| {
            decls.push((module, decl));
            Ok(())
        })?;
        let decls = decls
            .into_iter()
            .map(|(m, d)| (modules[m as usize].info.name, d))
            .filter(|(m, _)| wanted(&store.names.display(*m)))
            .collect();
        Ok(Self { decls })
    }
}

/// A declaration that differs between the sides.
#[derive(Clone, Debug)]
pub struct Difference {
    pub module: String,
    pub name: String,
    /// What differs, in words.
    pub what: Vec<String>,
}

/// The result of comparing declarations.
#[derive(Clone, Debug, Default)]
pub struct DeclDiff {
    /// Declarations on both sides.
    pub compared: usize,
    /// Declarations of the left side that the right side lacks, and the
    /// other way round, as `module: name`.
    pub only_left: Vec<String>,
    pub only_right: Vec<String>,
    pub differences: Vec<Difference>,
    /// Declarations that agree in the sense of S2 and are not the same
    /// terms (their proofs differ).
    pub differing_proofs: usize,
    /// The declarations common to both sides come in another order within
    /// some module.
    pub reordered_modules: Vec<String>,
}

impl DeclDiff {
    /// No violation of S2.
    pub fn agrees(&self) -> bool {
        self.only_left.is_empty() && self.only_right.is_empty() && self.differences.is_empty()
    }

    pub fn summary(&self) -> String {
        format!(
            "{} declarations compared: {} only on the left, {} only on the right, {} differ; {} agree up to proofs; {} modules in another order",
            self.compared,
            self.only_left.len(),
            self.only_right.len(),
            self.differences.len(),
            self.differing_proofs,
            self.reordered_modules.len()
        )
    }
}

/// The types of the constant `name` on the two sides, when both have it.
fn types_of(a: &Decl, b: &Decl, name: NameId) -> Option<(shomei_store::ExprId, shomei_store::ExprId)> {
    let of = |d: &Decl| d.consts().into_iter().find(|c| c.name == name).map(|c| c.ty);
    Some((of(a)?, of(b)?))
}

fn describe(store: &Store, mismatch: &Mismatch) -> String {
    let name = |n: &NameId| store.names.display(*n);
    match mismatch {
        Mismatch::Kind { left, right } => format!("kind: {left} and {right}"),
        Mismatch::Names => "the constants declared".to_string(),
        Mismatch::LevelParams(n) => format!("universe parameters of {}", name(n)),
        Mismatch::Type(n) => format!("type of {}", name(n)),
        Mismatch::Value(n) => format!("value of {}", name(n)),
        Mismatch::Field(n, field) => format!("{field} of {}", name(n)),
    }
}

/// Compare the declarations of two sides.  `is_theorem` tells whether a
/// constant from outside the two sides (a dependency) is a theorem.
pub fn diff_decls(store: &Store, left: &Side, right: &Side, is_theorem: &dyn Fn(NameId) -> bool) -> DeclDiff {
    let theorems: FxHashSet<NameId> = left
        .decls
        .iter()
        .chain(&right.decls)
        .filter_map(|(_, d)| matches!(d, Decl::Thm { .. }).then(|| d.main_name()))
        .collect();
    let theorem = |c: NameId| theorems.contains(&c) || is_theorem(c);
    let mut comparison = Comparison::new(store, &theorem);
    let key = |(module, decl): &(NameId, Decl)| (*module, decl.main_name());
    let on_right: FxHashMap<(NameId, NameId), usize> = right.decls.iter().enumerate().map(|(i, d)| (key(d), i)).collect();
    let on_left: FxHashSet<(NameId, NameId)> = left.decls.iter().map(key).collect();
    let label = |(module, decl): &(NameId, Decl)| {
        format!("{}: {}", store.names.display(*module), store.names.display(decl.main_name()))
    };

    let mut diff = DeclDiff::default();
    // The place on the right of the last common declaration of each module.
    let mut last: FxHashMap<NameId, usize> = FxHashMap::default();
    let mut reordered: FxHashSet<NameId> = FxHashSet::default();
    for entry in &left.decls {
        let Some(&at) = on_right.get(&key(entry)) else {
            diff.only_left.push(label(entry));
            continue;
        };
        diff.compared += 1;
        if last.insert(entry.0, at).is_some_and(|before| before > at) {
            reordered.insert(entry.0);
        }
        let other = &right.decls[at].1;
        let mismatches = comparison.compare(&entry.1, other);
        if !mismatches.is_empty() {
            diff.differences.push(Difference {
                module: store.names.display(entry.0),
                name: store.names.display(entry.1.main_name()),
                what: mismatches
                    .iter()
                    .map(|m| {
                        let text = describe(store, m);
                        // Where the types part, for the reader of the report.
                        let detail = match m {
                            Mismatch::Type(n) => types_of(&entry.1, other, *n)
                                .and_then(|(a, b)| shomei_store::s2::first_difference(store, a, b)),
                            _ => None,
                        };
                        match detail {
                            Some(detail) => format!("{text} ({detail})"),
                            None => text,
                        }
                    })
                    .collect(),
            });
        } else if entry.1 != *other {
            diff.differing_proofs += 1;
        }
    }
    diff.only_right = right.decls.iter().filter(|d| !on_left.contains(&key(d))).map(label).collect();
    let mut names: Vec<String> = reordered.into_iter().map(|m| store.names.display(m)).collect();
    names.sort();
    diff.reordered_modules = names;
    diff
}

/// The result of comparing auxiliary information.
#[derive(Clone, Debug, Default)]
pub struct AuxDiff {
    pub compared: usize,
    /// Entries of one side that the other lacks, as `module: entry`.
    pub only_left: Vec<String>,
    pub only_right: Vec<String>,
}

impl AuxDiff {
    pub fn agrees(&self) -> bool {
        self.only_left.is_empty() && self.only_right.is_empty()
    }
}

/// Compare two files of auxiliary information as sets of entries per
/// module.  `wanted` selects the modules and `ignore` leaves kinds of
/// entries out (a host may not give access to some).
pub fn diff_aux(
    store: &Store,
    left: &Path,
    right: &Path,
    wanted: &dyn Fn(&str) -> bool,
    ignore: &dyn Fn(&Entry) -> bool,
) -> Result<AuxDiff> {
    let read = |path: &Path| -> Result<Vec<(NameId, Entry)>> {
        let aux = read_aux(store, path)?;
        Ok(aux
            .entries
            .iter()
            .map(|(m, e)| (aux.modules[*m as usize].name, e.clone()))
            .filter(|(m, e)| wanted(&store.names.display(*m)) && !ignore(e))
            .collect())
    };
    let (a, b) = (read(left)?, read(right)?);
    let label = |(module, entry): &(NameId, Entry)| format!("{}: {entry:?}", store.names.display(*module));
    let mut diff = AuxDiff::default();
    let mut unmatched: Vec<bool> = vec![true; b.len()];
    // Entries are few per module; group the right side by module.
    let mut by_module: FxHashMap<NameId, Vec<usize>> = FxHashMap::default();
    for (i, (module, _)) in b.iter().enumerate() {
        by_module.entry(*module).or_default().push(i);
    }
    for entry in &a {
        let found = by_module
            .get(&entry.0)
            .and_then(|candidates| candidates.iter().copied().find(|&i| unmatched[i] && b[i].1 == entry.1));
        match found {
            Some(i) => {
                unmatched[i] = false;
                diff.compared += 1;
            }
            None => diff.only_left.push(label(entry)),
        }
    }
    diff.only_right = b.iter().zip(&unmatched).filter(|(_, u)| **u).map(|(e, _)| label(e)).collect();
    Ok(diff)
}
