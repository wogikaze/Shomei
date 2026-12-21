//! Writing a checked environment out for other kernels
//! (`architecture/trust-and-kernel.md`, "外部での再検査").
//!
//! The environment of a project is its dependencies' declarations followed
//! by its own.  The dependencies' part is the host's file the kernel
//! checked when the pack was made, copied as it is: the pack itself keeps
//! the statements of theorems only.  The project's part is written from
//! the store and continues the copied records: it refers to the names and
//! levels they define and numbers its terms after theirs.

use crate::{
    pack_build::{file_hash, manifest_field},
    project::ProjectReport,
};
use sha2::{Digest, Sha256};
use shomei_host::HostError;
use shomei_store::{
    Store,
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

/// Copy `from` to `out`, hashing it and noting what it defines.
fn copy_records<'s>(store: &'s Store, from: &Path, out: &mut impl Write) -> Result<(u64, [u8; 32], Copied<'s>)> {
    let at = |e: std::io::Error| HostError(format!("{}: {e}", from.display()));
    let mut file = std::fs::File::open(from).map_err(at)?;
    let (mut hash, mut total) = (Sha256::new(), 0u64);
    let mut copied = Copied { tables: Reader::without_header(store), next_expr: 0 };
    // A record is a line; `pending` holds the start of a line that the
    // last read did not finish.
    let mut buffer = vec![0u8; 4 << 20];
    let mut pending: Vec<u8> = Vec::new();
    loop {
        let n = file.read(&mut buffer).map_err(at)?;
        if n == 0 {
            break;
        }
        let chunk = &buffer[..n];
        hash.update(chunk);
        out.write_all(chunk).map_err(|e| HostError(e.to_string()))?;
        total += n as u64;
        let mut rest = chunk;
        while let Some(end) = memchr::memchr(b'\n', rest) {
            if pending.is_empty() {
                copied.note(&rest[..end])?;
            } else {
                pending.extend_from_slice(&rest[..end]);
                copied.note(&pending)?;
                pending.clear();
            }
            rest = &rest[end + 1..];
        }
        pending.extend_from_slice(rest);
    }
    if !pending.is_empty() {
        copied.note(&pending)?;
        out.write_all(b"\n").map_err(|e| HostError(e.to_string()))?;
        total += 1;
    }
    Ok((total, hash.finalize().into(), copied))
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
    let ndjson_path = match format {
        Format::Ndjson => out.to_path_buf(),
        Format::Susz => out.with_extension("ndjson.partial"),
    };
    let file = std::fs::File::create(&ndjson_path).map_err(|e| HostError(format!("{}: {e}", ndjson_path.display())))?;
    let mut writer = BufWriter::with_capacity(4 << 20, file);
    let write_error = |e: std::io::Error| HostError(format!("{}: {e}", ndjson_path.display()));

    let env = &report.env;
    let (dependency_bytes, hash, copied) = copy_records(&env.store, dependencies, &mut writer)?;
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
            records.decl(&env.decl(unit), &mut buffer);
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
    Ok(ExportSummary { dependency_bytes, project_decls, bytes })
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
