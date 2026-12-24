//! Temporary projects kept across gate runs: the Lean side is the same for the same fixture, and building or
//! elaborating it again is the cost the gates need not pay each time.

#![allow(dead_code)]

use std::{
    fs,
    path::{Path, PathBuf},
};

/// The repository root, from this crate.
pub fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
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
/// again), and leaving everything else in `to` (`.lake`, the host's files) as it is.
pub fn sync_dir(from: &Path, to: &Path) {
    fs::create_dir_all(to).unwrap();
    for entry in fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let source = entry.path();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            sync_dir(&source, &target);
        } else {
            let bytes = fs::read(&source).unwrap();
            if fs::read(&target).ok().as_deref() != Some(bytes.as_slice()) {
                fs::write(&target, bytes).unwrap();
            }
        }
    }
}

/// The persistent project of a fixture under `crates/shomei-build/tests/fixtures`, under `.cache/gates/<name>`.
pub fn fixture(name: &str, fixture: &str) -> PathBuf {
    let dir = cache_dir(name);
    sync_dir(&repository().join(fixture), &dir);
    dir
}
