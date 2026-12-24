//! The time the official Lean takes for each declaration (`quality/performance.md`, 自力率は時間の重みで追う): the
//! weights of the self rate.
//!
//! Lean elaborates each file once more, one command after the other on one thread and without linters, and says what
//! processor time each command took (`lean-goals/Times.lean` of the host tool): a build says it of whole modules
//! only.  A command's time is given to the first declaration it makes; what the commands that declare nothing take
//! (scopes, notations, `attribute`) is kept apart.
use rustc_hash::FxHashMap;
use sha2::{Digest, Sha256};
use shomei_elab::name::Names;
use shomei_elab::record::Record;
use shomei_host::{Host, HostError, Workspace};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

type Result<T> = std::result::Result<T, HostError>;

/// A command of a file as the host elaborated it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CommandTime {
    /// Where it ends, in bytes; it begins where the one before it ends.
    pub end: usize,
    pub cpu: Duration,
}

/// The time of a module's declarations on the host.
#[derive(Clone, Debug, Default)]
pub struct ModuleTimes {
    /// By the name of the first declaration each command makes.
    pub decls: FxHashMap<String, Duration>,
    /// The commands that declare nothing.
    pub other: Duration,
    /// Its imports (a build pays them for each file; so did this).
    pub imports: Duration,
}

fn parse(text: &str) -> Option<(Duration, Vec<CommandTime>)> {
    let mut lines = text.lines();
    let mut header = lines.next()?.strip_prefix("header ")?.split(' ');
    let imports = Duration::from_nanos(header.next()?.parse().ok()?);
    let commands = lines
        .map(|line| {
            let mut fields = line.split(' ').map(|f| f.parse::<u64>().ok());
            let (_start, end, cpu) = (fields.next()??, fields.next()??, fields.next()??);
            Some(CommandTime { end: end as usize, cpu: Duration::from_nanos(cpu) })
        })
        .collect::<Option<Vec<_>>>()?;
    Some((imports, commands))
}

/// The times by declaration: `placed` says where each declaration with a place in the file begins (bytes).
fn by_declaration(imports: Duration, commands: &[CommandTime], mut placed: Vec<(usize, String)>) -> ModuleTimes {
    placed.sort();
    let mut times = ModuleTimes { imports, ..ModuleTimes::default() };
    let mut next = placed.into_iter().peekable();
    for command in commands {
        let mut first = None;
        while let Some((_, name)) = next.next_if(|(at, _)| *at < command.end) {
            first.get_or_insert(name);
        }
        match first {
            Some(name) => *times.decls.entry(name).or_default() += command.cpu,
            None => times.other += command.cpu,
        }
    }
    times
}

/// Where the declarations of a module begin, from the host's records of it.
fn places(names: &mut Names, records: &[u8], text: &str) -> Result<Vec<(usize, String)>> {
    let starts: Vec<usize> = std::iter::once(0).chain(text.match_indices('\n').map(|(i, _)| i + 1)).collect();
    // Only the ranges are read: they are a small part of a module's records.
    let ranges: Vec<u8> = records.split_inclusive(|&b| b == b'\n').filter(|line| line.starts_with(b"{\"declRanges\"")).flatten().copied().collect();
    let read = shomei_elab::driver::read_records(names, &ranges).map_err(HostError)?;
    Ok(read
        .iter()
        .filter_map(|record| match record {
            Record::DeclRanges { name, range, .. } => {
                let start = starts.get((range[0] as usize).saturating_sub(1)).copied()?;
                let at = text[start..].char_indices().nth(range[1] as usize).map_or(text.len(), |(i, _)| start + i);
                Some((at, names.display(*name).to_string()))
            }
            _ => None,
        })
        .collect())
}

/// One module to time.
pub(crate) struct Timed {
    pub module: String,
    pub path: PathBuf,
    pub options: Vec<(String, String)>,
}

/// The host's file of the times of a module: written again when the source, the options, the project's
/// configuration or the program that writes it have changed.
fn host_file(host: &Host, workspace: &Workspace, timed: &Timed, timeout: Duration) -> Result<PathBuf> {
    let io = |path: &Path, e: std::io::Error| HostError(format!("{}: {e}", path.display()));
    let dir = workspace.root.join(".lake/shomei/times");
    std::fs::create_dir_all(&dir).map_err(|e| io(&dir, e))?;
    let (file, note) = (dir.join(format!("{}.txt", timed.module)), dir.join(format!("{}.ok", timed.module)));
    let mut hasher = Sha256::new();
    hasher.update(shomei_host::tool::times_version_id().as_bytes());
    hasher.update(std::fs::read(&timed.path).map_err(|e| io(&timed.path, e))?);
    for (name, value) in &timed.options {
        hasher.update(format!("\0{name}={value}").as_bytes());
    }
    for name in ["lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json"] {
        if let Ok(bytes) = std::fs::read(workspace.root.join(name)) {
            hasher.update(name.as_bytes());
            hasher.update([0]);
            hasher.update(&bytes);
        }
    }
    let key: String = hasher.finalize().iter().map(|b| format!("{b:02x}")).collect();
    if file.is_file() && std::fs::read_to_string(&note).is_ok_and(|k| k == key) {
        return Ok(file);
    }
    let _ = std::fs::remove_file(&note);
    host.export_times(workspace, &timed.path, &timed.module, &timed.options, &file, timeout)?;
    std::fs::write(&note, key).map_err(|e| io(&note, e))?;
    Ok(file)
}

/// The host's files of the times of `modules`, `jobs` of them written at once.
pub(crate) fn host_files(host: &Host, workspace: &Workspace, modules: &[Timed], jobs: usize, timeout: Duration) -> Result<FxHashMap<String, PathBuf>> {
    let next = AtomicUsize::new(0);
    let files: Mutex<Vec<(String, Result<PathBuf>)>> = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..jobs.clamp(1, modules.len().max(1)) {
            scope.spawn(|| {
                while let Some(timed) = modules.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let file = host_file(host, workspace, timed, timeout);
                    files.lock().unwrap().push((timed.module.clone(), file));
                }
            });
        }
    });
    files.into_inner().unwrap().into_iter().map(|(module, file)| Ok((module, file?))).collect()
}

/// The times of the module with the source `text` from the host's file of them and the host's records of the module.
pub(crate) fn module_times(names: &mut Names, file: &Path, records: &[u8], text: &str) -> Result<ModuleTimes> {
    let written = std::fs::read_to_string(file).map_err(|e| HostError(format!("{}: {e}", file.display())))?;
    let (imports, commands) = parse(&written).ok_or_else(|| HostError(format!("{}: not a file of times", file.display())))?;
    Ok(by_declaration(imports, &commands, places(names, records, text)?))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_command_s_time_goes_to_its_first_declaration() {
        let (imports, commands) = parse("header 5 9\n10 20 100 1\n20 50 200 1\n50 60 7 1\n60 61 1 1\n").unwrap();
        let placed = vec![(30, "B".to_string()), (22, "A".to_string()), (12, "C".to_string()), (60, "D".to_string())];
        let times = by_declaration(imports, &commands, placed);
        let of = |name: &str| times.decls.get(name).map(|d| d.as_nanos());
        assert_eq!((of("C"), of("A"), of("B"), of("D")), (Some(100), Some(200), None, Some(1)));
        assert_eq!((times.other.as_nanos(), times.imports.as_nanos()), (7, 5));
        assert!(parse("nonsense").is_none());
    }
}
