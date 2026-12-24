//! The data elaboration reads beyond the declarations (`architecture/environment-import.md`), in the form the
//! elaborator maps into memory: files beside an environment pack, made when the pack is.
//!
//! The host tool writes the data module by module as records (`elab-meta`); they are read once, when the pack is
//! built, into the elaborator's tables, whose flat form (tries of instances and simp lemmas among them) is saved
//! beside the pack.  The tables name things by the indices of the pack's name table, so the names the records
//! mention are entered into the environment before the pack is written.
use shomei_host::{HostError, Result};
use shomei_elab::info::Info;
use shomei_elab::name::Names;
use shomei_store::env::Env;
use shomei_store::pack::PackInfo;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// Where the data of the pack at `pack` is kept: by the layout it has, so that two versions of Shomei on one machine
/// do not take it from each other.
pub fn dir_of(pack: &Path) -> PathBuf {
    pack.with_extension(format!("{:016x}.elab", shomei_elab::info::schema()))
}

/// The stamp of the data: of the records it was made from and of the layout it has.
pub fn stamp_of(records: &Path) -> Result<u64> {
    use sha2::{Digest, Sha256};
    let mut h = Sha256::new();
    h.update(shomei_elab::info::schema().to_le_bytes());
    let listed = records.join("modules.txt");
    let modules = std::fs::read(&listed).map_err(|e| HostError(format!("{}: {e}", listed.display())))?;
    h.update(&modules);
    // The records are many files: their sizes stand for them, with the tool that wrote them.
    h.update(shomei_host::tool::elab_meta_version_id().as_bytes());
    let count = modules.iter().filter(|&&b| b == b'\n').count();
    for file in std::iter::once("head.jsonl".to_string()).chain((0..count).map(|i| format!("{i}.jsonl"))) {
        let len = std::fs::metadata(records.join(&file)).map(|m| m.len()).unwrap_or(u64::MAX);
        h.update(len.to_le_bytes());
    }
    let digest = h.finalize();
    Ok(u64::from_le_bytes(digest[..8].try_into().expect("eight bytes")))
}

/// The index each module of `env` has, by its name as text.
pub fn module_indices(env: &Env) -> rustc_hash::FxHashMap<String, u32> {
    (0..env.module_count() as u32).map(|m| (env.store.names.display(env.module(m).name).to_string(), m)).collect()
}

/// Read the records in `records` for the modules of `env` and save the tables at `out`.  The names the records
/// mention are entered into `env`.  Returns the number of modules with records.
pub fn build(env: &Arc<Env>, records: &Path, out: &Path, stamp: u64) -> Result<usize> {
    let mut names = Names::new(env.clone());
    let mut info = Info::default();
    let indices = module_indices(env);
    let loaded = shomei_elab::driver::load_info(&mut info, &mut names, records, |module| indices.get(module).copied(), true).map_err(HostError)?;
    info.view(&names, |_, _| true);
    let _ = std::fs::remove_dir_all(out);
    std::fs::create_dir_all(out).map_err(|e| HostError(format!("{}: {e}", out.display())))?;
    info.save(out, stamp).map_err(|e| HostError(format!("{}: {e}", out.display())))?;
    Ok(loaded)
}

/// The data of the pack at `pack`, whose manifest records its stamp.
pub fn open(pack: &Path, info: &PackInfo) -> Result<Info> {
    let dir = dir_of(pack);
    let stamp = crate::pack_build::manifest_field(info, "elabData")
        .and_then(|s| u64::from_str_radix(&s, 16).ok())
        .ok_or_else(|| HostError(format!("{}: the pack records no elaboration data", pack.display())))?;
    Info::try_read(&dir, stamp).map_err(|e| HostError(format!("{}: the elaboration data is missing or of another pack: {e}", dir.display())))
}

/// The lock of the pack at `path`, a file beside it.
fn lock_of(path: &Path, take: impl Fn(&std::fs::File) -> std::io::Result<()>) -> Result<std::fs::File> {
    let lock = path.with_extension("lock");
    let error = |e: std::io::Error| HostError(format!("{}: {e}", lock.display()));
    if let Some(parent) = lock.parent() {
        std::fs::create_dir_all(parent).map_err(error)?;
    }
    let file = std::fs::OpenOptions::new().create(true).truncate(false).write(true).open(&lock).map_err(error)?;
    take(&file).map_err(error)?;
    Ok(file)
}

/// `make`, with nobody else making or opening the pack at `path` and the data beside it.
pub fn making<P>(path: &Path, make: impl FnOnce() -> Result<P>) -> Result<P> {
    let _making = lock_of(path, std::fs::File::lock)?;
    make()
}

/// `open`, with nobody making the pack at `path` or the data beside it meanwhile.  Where no lock can be made (a pack in
/// a directory that is not written to) nobody makes packs either.
pub fn reading<P>(path: &Path, open: impl FnOnce() -> Result<P>) -> Result<P> {
    let _reading = lock_of(path, std::fs::File::lock_shared).ok();
    open()
}

/// What `find` opens of the pack at `path` and the data beside it, or else what `make` makes and opens.
///
/// The pack and its data are files of their own, written one after the other.  One process at a time makes them,
/// and nobody opens them meanwhile, so that the data of one are not met beside the pack of another.  Who waited for
/// another to make them looks again first.
pub fn found_or_made<P>(path: &Path, find: impl Fn() -> Option<P>, make: impl FnOnce() -> Result<P>) -> Result<P> {
    let reading = lock_of(path, std::fs::File::lock_shared)?;
    if let Some(found) = find() {
        return Ok(found);
    }
    drop(reading);
    making(path, || match find() {
        Some(found) => Ok(found),
        None => make(),
    })
}

/// Whether the data of the pack at `pack` is there, in the layout of this version, and is of this pack: a run that
/// makes both can end between the two.
pub fn is_present(pack: &Path, info: &PackInfo) -> bool {
    use std::io::Read;
    let dir = dir_of(pack);
    let mut header = [0; 16];
    let read = std::fs::File::open(dir.join("elab.bin")).and_then(|mut f| f.read_exact(&mut header));
    let stamp = crate::pack_build::manifest_field(info, "elabData").and_then(|s| u64::from_str_radix(&s, 16).ok());
    ["inst.bin", "simp.bin"].iter().all(|f| dir.join(f).is_file())
        && read.is_ok()
        && stamp.is_some_and(|stamp| header[..8] == stamp.to_le_bytes())
        && header[8..] == shomei_elab::info::schema().to_le_bytes()
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[test]
    fn a_pack_wanted_by_many_is_made_once() {
        let dir = std::env::temp_dir().join(format!("shomei-pack-lock-{}", std::process::id()));
        let path = dir.join("some.pack");
        let made = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            for _ in 0..8 {
                scope.spawn(|| {
                    let find = || std::fs::read_to_string(&path).ok().filter(|t| t == "whole");
                    let got = super::found_or_made(&path, find, || {
                        made.fetch_add(1, Ordering::Relaxed);
                        std::fs::write(&path, "part").unwrap();
                        std::thread::sleep(std::time::Duration::from_millis(50));
                        std::fs::write(&path, "whole").unwrap();
                        Ok("whole".to_string())
                    });
                    assert_eq!(got.unwrap(), "whole");
                });
            }
        });
        assert_eq!(made.load(Ordering::Relaxed), 1);
        let _ = std::fs::remove_dir_all(&dir);
    }
}
