//! Writing a checked environment out for other kernels
//! (`architecture/trust-and-kernel.md`, "外部での再検査").
//!
//! The environment of a project is the declarations of the modules it
//! imports, directly or not, followed by its own.  The dependencies' part
//! comes from the host's file the kernel checked when the pack was made
//! (the pack itself keeps the statements of theorems only): copied as it
//! is when the project imports all of it, and otherwise without the
//! declarations of the modules the project does not import.  The
//! project's part is written from the store and continues the copied
//! records: it refers to the names and levels they define and numbers its
//! terms after theirs.

use crate::{
    pack_build::{file_hash, manifest_field},
    project::ProjectReport,
};
use sha2::{Digest, Sha256};
use shomei_host::HostError;
use shomei_store::{
    NameId, Store,
    env::View,
    ndjson::{self, Reader, Writer},
};
use std::{
    io::{BufWriter, Read, Write},
    path::Path,
};

type Result<T> = std::result::Result<T, HostError>;

fn fail<T>(message: impl Into<String>) -> Result<T> {
    Err(HostError(message.into()))
}

/// The format of a written environment.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Format {
    /// lean4export NDJSON 3.1, the format of record.
    Ndjson,
    /// susz, the compressed format for distribution.
    Susz,
}

impl Format {
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "ndjson" => Some(Format::Ndjson),
            "susz" => Some(Format::Susz),
            _ => None,
        }
    }

    /// The format a file name asks for.
    pub fn of_path(path: &Path) -> Self {
        if path.extension().is_some_and(|e| e == "susz") { Format::Susz } else { Format::Ndjson }
    }
}

/// What was written.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ExportSummary {
    /// Bytes copied from the dependencies' file.
    pub dependency_bytes: u64,
    /// Declarations of the dependencies that were written: the ones of
    /// the modules the project imports, directly or not.
    pub dependency_decls: usize,
    /// Declarations of the project written after them.
    pub project_decls: usize,
    /// The size of the NDJSON.
    pub bytes: u64,
}

/// What the copied records define, for the records that follow them.
struct Copied<'s> {
    /// The names and levels, read into the store.
    tables: Reader<'s>,
    /// The index after the last term.
    next_expr: u32,
}

impl Copied<'_> {
    /// Note what a record defines.  A record defines at most one thing:
    /// `"in"`, `"il"` or `"ie"` is a key of the record itself, and inside
    /// a string a quote is always escaped, so the text `"ie":` appears
    /// nowhere else.
    fn note(&mut self, line: &[u8]) -> Result<()> {
        if line.starts_with(b"{\"in\":") || line.starts_with(b"{\"il\":") {
            // Names and levels are few next to terms; they are read in
            // full, so that what follows can refer to them.
            let text = std::str::from_utf8(line).map_err(|e| HostError(format!("a record is not UTF-8: {e}")))?;
            self.tables.line(text).map_err(|e| HostError(e.to_string()))?;
        } else if let Some(at) = memchr::memmem::find(line, b"\"ie\":") {
            let mut index = 0u32;
            for &b in line[at + 5..].iter().take_while(|b| b.is_ascii_digit()) {
                index = index.wrapping_mul(10).wrapping_add(u32::from(b - b'0'));
            }
            self.next_expr = self.next_expr.max(index + 1);
        }
        Ok(())
    }
}

/// Whether a record is a declaration (and not a name, a level, a term or
/// the header).  The writer puts the keys of a record in alphabetical
/// order, and no key of the other records precedes these.
fn is_declaration(line: &[u8]) -> bool {
    [&b"{\"axiom\":"[..], b"{\"def\":", b"{\"thm\":", b"{\"opaque\":", b"{\"quot\":", b"{\"inductive\":"]
        .iter()
        .any(|prefix| line.starts_with(prefix))
}

/// The name of a constant a declaration record declares: the first there
/// is.  A declaration refers to names by index and holds no text of the
/// source, so the first `"name":` is the field of one of its constants.
fn declared_name(line: &[u8], tables: &Reader<'_>) -> Option<NameId> {
    let at = memchr::memmem::find(line, b"\"name\":")? + 7;
    let mut index = 0u64;
    for &b in line[at..].iter().take_while(|b| b.is_ascii_digit()) {
        index = index.checked_mul(10)?.checked_add(u64::from(b - b'0'))?;
    }
    tables.name(index)
}

/// Copy `from` to `out`, hashing it and noting what it defines.
///
/// With `keep`, the declarations it leaves out (by a constant they
/// declare) are not copied; the names, levels and terms all are (the ones
/// only a left-out declaration uses stay unused).  Returns the bytes
/// written, the hash of all of `from`, and the number of declarations
/// copied.
fn copy_records<'s>(
    store: &'s Store,
    from: &Path,
    out: &mut impl Write,
    keep: Option<&dyn Fn(NameId) -> bool>,
) -> Result<(u64, [u8; 32], Copied<'s>, usize)> {
    let at = |e: std::io::Error| HostError(format!("{}: {e}", from.display()));
    let written = |e: std::io::Error| HostError(e.to_string());
    let mut file = std::fs::File::open(from).map_err(at)?;
    let (mut hash, mut total, mut declarations) = (Sha256::new(), 0u64, 0usize);
    let mut copied = Copied { tables: Reader::without_header(store), next_expr: 0 };
    // A record is a line; `pending` holds the start of a line that the
    // last read did not finish.
    let mut buffer = vec![0u8; 4 << 20];
    let mut pending: Vec<u8> = Vec::new();
    // Note a record; whether it is copied.
    let mut record = |copied: &mut Copied<'s>, line: &[u8]| -> Result<bool> {
        if is_declaration(line) {
            let copy = match keep {
                None => true,
                Some(keep) => match declared_name(line, &copied.tables) {
                    Some(name) => keep(name),
                    None => return fail(format!("{}: a declaration without a name", from.display())),
                },
            };
            declarations += copy as usize;
            return Ok(copy);
        }
        copied.note(line)?;
        Ok(true)
    };
    loop {
        let n = file.read(&mut buffer).map_err(at)?;
        if n == 0 {
            break;
        }
        let chunk = &buffer[..n];
        hash.update(chunk);
        if keep.is_none() {
            out.write_all(chunk).map_err(written)?;
            total += n as u64;
        }
        let mut rest = chunk;
        while let Some(end) = memchr::memchr(b'\n', rest) {
            let line: &[u8] = if pending.is_empty() {
                &rest[..end]
            } else {
                pending.extend_from_slice(&rest[..end]);
                &pending
            };
            if record(&mut copied, line)? && keep.is_some() {
                out.write_all(line).and_then(|()| out.write_all(b"\n")).map_err(written)?;
                total += line.len() as u64 + 1;
            }
            pending.clear();
            rest = &rest[end + 1..];
        }
        pending.extend_from_slice(rest);
    }
    if !pending.is_empty() {
        let copy = record(&mut copied, &pending)?;
        if keep.is_none() {
            out.write_all(b"\n").map_err(written)?;
            total += 1;
        } else if copy {
            out.write_all(&pending).and_then(|()| out.write_all(b"\n")).map_err(written)?;
            total += pending.len() as u64 + 1;
        }
    }
    Ok((total, hash.finalize().into(), copied, declarations))
}

/// Which units of the dependencies belong to the environment of the
/// project: the ones of the modules its modules import, directly or not.
/// `None` when that is all of them.
///
/// A pack holds a library as a whole, and a project imports a part of it.
/// The rest is no part of the project's environment, and need not go with
/// it: a project may declare a name that a module it does not import
/// declares too (PFR and Mathlib both have
/// `ProbabilityTheory.IdentDistrib.prodMk`).
fn dependency_units(report: &ProjectReport) -> Option<(Vec<bool>, View)> {
    let env = &report.env;
    // The pack's modules come first.
    let pack_modules = report.module_indices.iter().copied().min().unwrap_or(env.module_count() as u32);
    let pack_units = match pack_modules {
        0 => 0,
        n => {
            let last = env.module(n - 1);
            last.first_unit + last.units
        }
    };
    let mut reached = vec![false; pack_modules as usize];
    let mut work: Vec<u32> = Vec::new();
    let mut follow = |module: u32, work: &mut Vec<u32>| {
        for pair in env.list_items(env.module(module).imports).chunks_exact(2) {
            if pair[0] < pack_modules && !std::mem::replace(&mut reached[pair[0] as usize], true) {
                work.push(pair[0]);
            }
        }
    };
    for &module in &report.module_indices {
        follow(module, &mut work);
    }
    while let Some(module) = work.pop() {
        follow(module, &mut work);
    }
    if reached.iter().all(|&r| r) {
        return None;
    }
    let mut keep = vec![false; pack_units as usize];
    for module in (0..pack_modules).filter(|&m| reached[m as usize]) {
        let row = env.module(module);
        // The module's own constants, and the ones it holds that an
        // earlier module's unit declares.
        for index in row.first_const..row.first_const + row.consts {
            let unit = env.const_row(index).unit;
            if let Some(slot) = keep.get_mut(unit as usize) {
                *slot = true;
            }
        }
    }
    Some((keep, View::everything(pack_modules as usize)))
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Write the environment a project was checked into.
///
/// `dependencies` is the host's file of the dependencies' declarations in
/// full, the one the pack was checked from; it has to be the same bytes.
pub fn write_environment(
    report: &ProjectReport,
    dependencies: &Path,
    out: &Path,
    format: Format,
) -> Result<ExportSummary> {
    write_environment_with(report, dependencies, out, format, &[])
}

/// [`write_environment`] with the declarations `instead` in the places of the declarations of their names: for
/// asking another kernel what it has to say of a declaration that is not in the environment (a proof the bundled
/// kernel turned down).
pub fn write_environment_with(
    report: &ProjectReport,
    dependencies: &Path,
    out: &Path,
    format: Format,
    instead: &[shomei_store::Decl],
) -> Result<ExportSummary> {
    let ndjson_path = match format {
        Format::Ndjson => out.to_path_buf(),
        Format::Susz => out.with_extension("ndjson.partial"),
    };
    let file = std::fs::File::create(&ndjson_path).map_err(|e| HostError(format!("{}: {e}", ndjson_path.display())))?;
    let mut writer = BufWriter::with_capacity(4 << 20, file);
    let write_error = |e: std::io::Error| HostError(format!("{}: {e}", ndjson_path.display()));

    let env = &report.env;
    let units = dependency_units(report);
    // A declaration of the dependencies goes with the project when the
    // unit that declares its constants does.
    let keep = units.as_ref().map(|(units, pack)| {
        move |name: NameId| {
            env.find_const(pack, name).is_none_or(|c| units.get(c.row.unit as usize).copied().unwrap_or(true))
        }
    });
    let (dependency_bytes, hash, copied, dependency_decls) =
        copy_records(&env.store, dependencies, &mut writer, keep.as_ref().map(|k| k as &dyn Fn(NameId) -> bool))?;
    match manifest_field(&report.pack, "decls") {
        Some(expected) if expected == hex(&hash) => {}
        Some(expected) if expected == "unchecked" => {}
        Some(expected) => {
            return fail(format!(
                "{}: these are not the declarations the pack was checked from (sha256 {}, the pack records {expected})",
                dependencies.display(),
                hex(&hash)
            ));
        }
        None => return fail("the pack does not record which declarations it was checked from"),
    }

    let mut records = Writer::after(&copied.tables, copied.next_expr);
    let (mut buffer, mut project_decls, mut bytes) = (Vec::with_capacity(1 << 20), 0usize, dependency_bytes);
    if dependency_bytes == 0 {
        buffer.extend_from_slice(ndjson::header().as_bytes());
    }
    for &module in &report.module_indices {
        let row = env.module(module);
        for unit in row.first_unit..row.first_unit + row.units {
            let decl = env.decl(unit);
            match instead.iter().find(|other| other.main_name() == decl.main_name()) {
                Some(other) => records.decl(other, &mut buffer),
                None => records.decl(&decl, &mut buffer),
            }
            project_decls += 1;
            if buffer.len() >= 1 << 20 {
                writer.write_all(&buffer).map_err(write_error)?;
                bytes += buffer.len() as u64;
                buffer.clear();
            }
        }
    }
    writer.write_all(&buffer).map_err(write_error)?;
    bytes += buffer.len() as u64;
    writer.flush().map_err(write_error)?;
    drop(writer);

    if format == Format::Susz {
        let options = susz::pack::Options { threads: std::thread::available_parallelism().map_or(1, |n| n.get()) };
        let packed = susz::pack::pack_file(&ndjson_path.to_string_lossy(), &out.to_string_lossy(), &options);
        let _ = std::fs::remove_file(&ndjson_path);
        if let Err(e) = packed {
            return fail(format!("{}: packing to susz failed: {e:?}", out.display()));
        }
    }
    Ok(ExportSummary { dependency_bytes, dependency_decls, project_decls, bytes })
}

/// Check a written environment (NDJSON or susz) with the bundled kernel as
/// a whole, the way the kernel's command does.  Returns the number of
/// declarations.
pub fn check_written(path: &Path) -> Result<usize> {
    let path = path.to_path_buf();
    shomei_aitp::embed::with_stack(move || {
        let file = std::fs::File::open(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let len = file.metadata().map_err(|e| e.to_string())?.len();
        shomei_aitp::scheduler::set_size_hint(len);
        shomei_aitp::scheduler::check_file(file, len).map_err(|e| e.message)
    })
    .map_err(HostError)
}

/// Hand a written environment to a kernel outside Shomei.  `command` is a
/// shell command in which `{}` stands for the file; it accepts by exiting
/// with 0.  Returns whether it accepted, with what it printed.
pub fn check_externally(command: &str, path: &Path, timeout: std::time::Duration) -> Result<(bool, String)> {
    let quoted = format!("'{}'", path.to_string_lossy().replace('\'', "'\\''"));
    let line = if command.contains("{}") { command.replace("{}", &quoted) } else { format!("{command} {quoted}") };
    let mut process = std::process::Command::new("sh");
    process.arg("-c").arg(&line);
    let output = shomei_host::toolchain::run(&mut process, timeout)?;
    Ok((output.success, output.diagnostics()))
}

/// The hash of a file, as recorded for the dependencies' declarations.
pub fn hash_of(path: &Path) -> Result<String> {
    Ok(hex(&file_hash(path)?))
}
