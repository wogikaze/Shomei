//! Temporary projects kept across gate runs: the Lean side is the same for the same fixture, and building or
//! elaborating it again is the cost the gates need not pay each time.

#![allow(dead_code)]

use std::{
    fs,
    path::{Path, PathBuf},
};

/// The repository root, from this crate.
pub fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

/// The project directory of a gate fixture, under the repository's `.cache/gates`.
/// With `SHOMEI_FRESH`, the directory starts empty.
pub fn cache_dir(name: &str) -> PathBuf {
    let dir = repository().join(".cache/gates").join(name);
    if std::env::var_os("SHOMEI_FRESH").is_some() {
        let _ = fs::remove_dir_all(&dir);
    }
    fs::create_dir_all(&dir).unwrap();
    dir
}

/// Copy the files of `from` into `to`, leaving an unchanged file's timestamp alone (so Lake does not build it
/// again), and keeping `keep` at the top level of `to` (`.lake`, the host's files and build state).
fn sync_tree(from: &Path, to: &Path, keep: &[&str]) {
    fs::create_dir_all(to).unwrap();
    for entry in fs::read_dir(to).unwrap() {
        let entry = entry.unwrap();
        let name = entry.file_name();
        if name.to_str().is_some_and(|n| keep.contains(&n)) || from.join(&name).exists() {
            continue;
        }
        let target = entry.path();
        if entry.file_type().unwrap().is_dir() {
            fs::remove_dir_all(&target).unwrap();
        } else {
            fs::remove_file(&target).unwrap();
        }
    }
    for entry in fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let source = entry.path();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            sync_tree(&source, &target, &[]);
        } else {
            let bytes = fs::read(&source).unwrap();
            if fs::read(&target).ok().as_deref() != Some(bytes.as_slice()) {
                fs::write(&target, bytes).unwrap();
            }
        }
    }
}

/// The persistent project of a fixture under `crates/shomei-build/tests/fixtures`, under `.cache/gates/<name>`.
/// Files the fixture no longer has are removed; `.lake` is kept.
pub fn fixture(name: &str, fixture: &str) -> PathBuf {
    let dir = cache_dir(name);
    sync_tree(&repository().join(fixture), &dir, &[".lake"]);
    dir
}

/// Print what the decision procedures' proofs cost.  Returns what is over the budget (M2.2): the kernel takes a
/// small part of the time the proofs take to make, and they are no larger than Lean's.
#[must_use]
pub fn show_costs(tag: &str, costs: &[shomei_build::costs::ByProcedure]) -> Vec<String> {
    let mut over = Vec::new();
    for by in costs {
        for (which, costs) in [("used", &by.used), ("alone", &by.alone)] {
            if costs.theorems.is_empty() {
                continue;
            }
            println!("[{tag}] cost of {} ({which}): {}", by.procedure, costs.summary());
            // The size does not depend on the machine: as a whole the proofs of a procedure are as large as Lean's,
            // but for what a few small ones differ in.  The time does, but both times are of the same run.
            let (size, host) = costs.sizes();
            if size as f64 > 1.1 * host as f64 + 1000.0 {
                over.push(format!("the proofs with {} ({which}) are of {size} terms, the host's of {host}", by.procedure));
            }
            if costs.kernel().as_secs_f64() > 0.2 * costs.making().as_secs_f64() + 0.1 {
                over.push(format!("the kernel takes {:?} for the proofs with {} ({which}), which take {:?} to make", costs.kernel(), by.procedure, costs.making()));
            }
        }
        for cost in by.used.most(10, |c| c.kernel) {
            println!("[{tag}]     slowest of {}: {cost}", by.procedure);
        }
        for cost in by.used.most(10, |c| c.size as f64 / c.host_size.max(1) as f64) {
            println!("[{tag}]     largest of {} against the host's: {cost}", by.procedure);
        }
    }
    over
}
