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
