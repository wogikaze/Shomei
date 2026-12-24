//! The host tool: a Lean program that runs on the official toolchain and
//! writes declarations and auxiliary information (`lean/` in this crate).
//!
//! The tool's sources are part of this crate.  It is compiled once per
//! version of the sources, into the user's cache directory.

use crate::toolchain::{HostError, LeanToolchain, Output, Result, err, io_err, run};
use sha2::{Digest, Sha256};
use std::{
    path::{Path, PathBuf},
    process::Command,
    sync::Mutex,
    time::Duration,
};

const SOURCES: &[(&str, &str)] = &[
    ("lean-toolchain", include_str!("../lean/lean-toolchain")),
    ("lakefile.toml", include_str!("../lean/lakefile.toml")),
    ("lake-manifest.json", include_str!("../lean/lake-manifest.json")),
    ("Main.lean", include_str!("../lean/Main.lean")),
    ("ShomeiHost.lean", include_str!("../lean/ShomeiHost.lean")),
    ("ShomeiHost/Out.lean", include_str!("../lean/ShomeiHost/Out.lean")),
    ("ShomeiHost/Decls.lean", include_str!("../lean/ShomeiHost/Decls.lean")),
    ("ShomeiHost/Extra.lean", include_str!("../lean/ShomeiHost/Extra.lean")),
    ("ShomeiHost/Parser.lean", include_str!("../lean/ShomeiHost/Parser.lean")),
    ("ShomeiHost/ElabMeta.lean", include_str!("../lean/ShomeiHost/ElabMeta.lean")),
];

/// The directory for files Shomei derives and can make again:
/// `SHOMEI_CACHE_DIR`, or `shomei` under the user's cache directory.
pub fn cache_dir() -> Result<PathBuf> {
    if let Some(dir) = std::env::var_os("SHOMEI_CACHE_DIR") {
        return Ok(PathBuf::from(dir));
    }
    if let Some(dir) = std::env::var_os("XDG_CACHE_HOME") {
        return Ok(PathBuf::from(dir).join("shomei"));
    }
    match std::env::var_os("HOME") {
        Some(home) => Ok(PathBuf::from(home).join(".cache/shomei")),
        None => err("no cache directory: set SHOMEI_CACHE_DIR"),
    }
}

/// The identifier of this version of the tool: a hash of its sources and of
/// the Lean version it is compiled with.
pub fn version_id() -> String {
    let mut hash = Sha256::new();
    hash.update(crate::toolchain::LEAN_VERSION.as_bytes());
    for (name, text) in SOURCES {
        hash.update(name.as_bytes());
        hash.update([0]);
        hash.update(text.as_bytes());
        hash.update([0]);
    }
    hash.finalize().iter().take(12).map(|b| format!("{b:02x}")).collect()
}

/// The identifier of some of the tool's sources.
fn part_id(files: &[&str]) -> String {
    let mut hash = Sha256::new();
    hash.update(crate::toolchain::LEAN_VERSION.as_bytes());
    for (name, text) in SOURCES {
        if files.contains(name) {
            hash.update(name.as_bytes());
            hash.update([0]);
            hash.update(text.as_bytes());
            hash.update([0]);
        }
    }
    hash.finalize().iter().take(12).map(|b| format!("{b:02x}")).collect()
}

/// The identifier of the part of the tool that writes declarations.  The
/// tool changes more often than that part does, and the declarations of a
/// large library take long to write.
pub fn decls_version_id() -> String {
    part_id(&["ShomeiHost/Out.lean", "ShomeiHost/Decls.lean"])
}

/// The identifier of the part of the tool that writes the auxiliary
/// information.
pub fn aux_version_id() -> String {
    part_id(&["ShomeiHost/Out.lean", "ShomeiHost/Extra.lean"])
}

/// The identifier of the part of the tool that writes the parser state.
pub fn parser_version_id() -> String {
    part_id(&["ShomeiHost/Out.lean", "ShomeiHost/Parser.lean"])
}

/// The identifier of the part of the tool that writes the elaboration data.
pub fn elab_meta_version_id() -> String {
    part_id(&["ShomeiHost/ElabMeta.lean"])
}

/// The program that writes the goals after each tactic of a file (`lean-goals/Goals.lean`).  It is not part of the
/// compiled tool: the toolchain runs it as a script, over the tool's library for the output tables, so that a
/// change to it leaves the tool (and what was written with it: the packs) as it is.
const GOALS_SOURCE: &str = include_str!("../lean-goals/Goals.lean");
const VERDICTS_SOURCE: &str = include_str!("../lean-goals/Verdicts.lean");
const TIMES_SOURCE: &str = include_str!("../lean-goals/Times.lean");

/// The identifier of the goals program and of what it writes with.
pub fn goals_version_id() -> String {
    script_version_id(GOALS_SOURCE)
}

/// The identifier of the verdicts program and of what it writes with.
pub fn verdicts_version_id() -> String {
    script_version_id(VERDICTS_SOURCE)
}

/// The identifier of the times program.
pub fn times_version_id() -> String {
    script_version_id(TIMES_SOURCE)
}

fn script_version_id(source: &str) -> String {
    let mut hash = Sha256::new();
    hash.update(part_id(&["ShomeiHost/Out.lean"]).as_bytes());
    hash.update(source.as_bytes());
    hash.finalize().iter().take(12).map(|b| format!("{b:02x}")).collect()
}

/// Which of a module's views to read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Level {
    /// What importers see.
    Exported,
    /// What `import all` sees: private declarations and unexposed bodies.
    Private,
}

/// The compiled host tool.
#[derive(Debug, Clone)]
pub struct HostTool {
    toolchain: LeanToolchain,
    binary: PathBuf,
}

/// The files `decls` writes.
#[derive(Debug, Clone)]
pub struct DeclFiles {
    /// lean4export NDJSON.
    pub decls: PathBuf,
    /// One line per module of the environment, in import order.
    pub modules: PathBuf,
    /// The axioms each constant depends on, when asked for.
    pub axioms: Option<PathBuf>,
}

impl HostTool {
    /// The tool for `toolchain`, compiling it if this version of its sources
    /// has not been compiled yet.
    pub fn get(toolchain: &LeanToolchain) -> Result<Self> {
        let dir = cache_dir()?.join("host-tool").join(version_id());
        let binary = dir.join(".lake/build/bin/shomei-host");
        if !binary.is_file() {
            // One build at a time in this process; other processes build in
            // their own staging directories.
            static BUILDING: Mutex<()> = Mutex::new(());
            let _guard = BUILDING.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
            if !binary.is_file() {
                Self::compile(toolchain, &dir)?;
            }
        }
        Ok(Self { toolchain: toolchain.clone(), binary })
    }

    fn compile(toolchain: &LeanToolchain, dir: &Path) -> Result<()> {
        let parent = dir.parent().expect("cache directory");
        std::fs::create_dir_all(parent).map_err(|e| io_err(parent.display(), e))?;
        // Build beside the final place and rename, so that a concurrent or
        // interrupted build never leaves a half-built tool there.
        let staging = parent.join(format!(".{}.{}", version_id(), std::process::id()));
        let _ = std::fs::remove_dir_all(&staging);
        for (name, text) in SOURCES {
            let path = staging.join(name);
            let folder = path.parent().expect("source directory");
            std::fs::create_dir_all(folder).map_err(|e| io_err(folder.display(), e))?;
            std::fs::write(&path, text).map_err(|e| io_err(path.display(), e))?;
        }
        let out = run(
            toolchain.command(&toolchain.lake()).arg("build").current_dir(&staging),
            Duration::from_secs(1800),
        );
        let outcome = match out {
            Ok(out) if out.success => match std::fs::rename(&staging, dir) {
                Ok(()) => Ok(()),
                // Another process finished the same build first.
                Err(_) if dir.join(".lake/build/bin/shomei-host").is_file() => Ok(()),
                Err(e) => Err(io_err(dir.display(), e)),
            },
            Ok(out) => Err(HostError(format!("the host tool failed to compile:\n{}", out.diagnostics()))),
            Err(e) => Err(e),
        };
        let _ = std::fs::remove_dir_all(&staging);
        outcome
    }

    pub fn binary(&self) -> &Path {
        &self.binary
    }

    /// The tool's process: the search path set, and the stack limit raised
    /// (the tool recurses over terms and over chains of declarations).
    fn command(&self, lean_path: &[PathBuf]) -> Result<Command> {
        let mut command = self.toolchain.command(Path::new("sh"));
        command
            .arg("-c")
            .arg("ulimit -s unlimited 2>/dev/null || ulimit -s 1048576 2>/dev/null; exec \"$0\" \"$@\"")
            .arg(&self.binary)
            .env(
                "LEAN_PATH",
                std::env::join_paths(lean_path).map_err(|e| HostError(format!("invalid search path: {e}")))?,
            );
        Ok(command)
    }

    fn finish(&self, what: &str, out: Result<Output>) -> Result<Output> {
        let out = out?;
        if out.success {
            Ok(out)
        } else {
            err(format!("the host tool failed to write {what}:\n{}", out.diagnostics()))
        }
    }

    /// Write the declarations of the import closure of `roots` into
    /// `out_dir`.
    ///
    /// - `only`: write only the declarations of these modules; the others
    ///   are taken as known to the reader.
    /// - `targets`: write only these constants (as lists of name
    ///   components) and what they depend on.
    /// - `statements`: write theorems without their proofs.  The result
    ///   serves an elaborator and is a fraction of the size; a kernel
    ///   cannot check it.
    /// - `axioms`: also write the axioms each constant depends on.  They
    ///   are complete when every module is written, with proofs.
    pub fn decls(
        &self,
        lean_path: &[PathBuf],
        roots: &[String],
        only: Option<&[String]>,
        targets: Option<&[String]>,
        statements: bool,
        axioms: bool,
        out_dir: &Path,
        timeout: Duration,
    ) -> Result<DeclFiles> {
        std::fs::create_dir_all(out_dir).map_err(|e| io_err(out_dir.display(), e))?;
        let stem = if statements { "statements" } else { "decls" };
        let files = DeclFiles {
            decls: out_dir.join(format!("{stem}.ndjson")),
            modules: out_dir.join(format!("{stem}.modules.ndjson")),
            axioms: axioms.then(|| out_dir.join(format!("{stem}.axioms.ndjson"))),
        };
        let mut command = self.command(lean_path)?;
        command.arg("decls").arg("--out").arg(&files.decls).arg("--modules").arg(&files.modules);
        if let Some(path) = &files.axioms {
            command.arg("--axioms").arg(path);
        }
        if statements {
            command.arg("--statements");
        }
        if let Some(only) = only {
            command.arg("--only").arg(only.join(","));
        }
        if let Some(targets) = targets {
            let names = out_dir.join("targets.json");
            std::fs::write(&names, targets.join("\n")).map_err(|e| io_err(names.display(), e))?;
            command.arg("--names").arg(&names);
        }
        command.args(roots);
        self.finish("the declarations", run(&mut command, timeout))?;
        Ok(files)
    }

    /// Write the auxiliary information of the import closure of `roots` to
    /// `out`, in the view of `level`.
    pub fn aux(
        &self,
        lean_path: &[PathBuf],
        roots: &[String],
        only: Option<&[String]>,
        level: Level,
        out: &Path,
        timeout: Duration,
    ) -> Result<()> {
        if let Some(parent) = out.parent() {
            std::fs::create_dir_all(parent).map_err(|e| io_err(parent.display(), e))?;
        }
        let mut command = self.command(lean_path)?;
        command.arg("aux").arg("--out").arg(out).arg("--level").arg(match level {
            Level::Exported => "exported",
            Level::Private => "private",
        });
        if let Some(only) = only {
            command.arg("--only").arg(only.join(","));
        }
        self.roots(&mut command, roots, out)?;
        self.finish("the auxiliary information", run(&mut command, timeout))?;
        Ok(())
    }

    /// Write the parser state of the import closure of `roots` to `out`:
    /// what Lean's own initialization registers, and each module's entries
    /// of the parser extension.
    pub fn parser(&self, lean_path: &[PathBuf], roots: &[String], out: &Path, timeout: Duration) -> Result<()> {
        if let Some(parent) = out.parent() {
            std::fs::create_dir_all(parent).map_err(|e| io_err(parent.display(), e))?;
        }
        let mut command = self.command(lean_path)?;
        command.arg("parser").arg("--out").arg(out);
        self.roots(&mut command, roots, out)?;
        self.finish("the parser state", run(&mut command, timeout))?;
        Ok(())
    }

    /// Write the elaboration data of the import closure of `roots` to the
    /// directory `out`: `modules.txt`, `head.jsonl` and one file per module
    /// (of the modules `only` names, if given).
    pub fn elab_meta(&self, lean_path: &[PathBuf], roots: &[String], only: Option<&[String]>, out: &Path, timeout: Duration) -> Result<()> {
        std::fs::create_dir_all(out).map_err(|e| io_err(out.display(), e))?;
        let mut command = self.command(lean_path)?;
        command.arg("elab-meta").arg("--out").arg(out);
        if let Some(only) = only {
            command.arg("--only").arg(only.join(","));
        }
        self.roots(&mut command, roots, &out.join("elab-meta"))?;
        self.finish("the elaboration data", run(&mut command, timeout))?;
        Ok(())
    }

    /// Write the goals after each tactic of the file `file`, elaborated as
    /// the module `module` with the Lean options `options`, to `out`: the
    /// tables of a lean4export stream and a line for each tactic (the place
    /// of its syntax, its kind, the terms of its goals: each goal with its
    /// hypotheses bound).
    pub fn goals(&self, lean_path: &[PathBuf], file: &Path, module: &str, options: &[(String, String)], out: &Path, timeout: Duration) -> Result<()> {
        self.script("Goals", GOALS_SOURCE, "the goals", lean_path, file, module, options, out, timeout)
    }

    /// Have the official Lean elaborate `file` as the module `module` and write to `out` the places of its
    /// errors, one line `LINE COLUMN` each (`lean-goals/Verdicts.lean`).
    pub fn verdicts(&self, lean_path: &[PathBuf], file: &Path, module: &str, options: &[(String, String)], out: &Path, timeout: Duration) -> Result<()> {
        self.script("Verdicts", VERDICTS_SOURCE, "the verdicts", lean_path, file, module, options, out, timeout)
    }

    /// Have the official Lean elaborate `file` as the module `module`, on one thread and without linters, and write
    /// to `out` the time of each command (`lean-goals/Times.lean`).
    pub fn times(&self, lean_path: &[PathBuf], file: &Path, module: &str, options: &[(String, String)], out: &Path, timeout: Duration) -> Result<()> {
        self.script("Times", TIMES_SOURCE, "the times", lean_path, file, module, options, out, timeout)
    }

    /// Run a program of the tool's that Lean interprets (`lean --run`) on a file: `name` with the text `source`.
    #[allow(clippy::too_many_arguments)]
    fn script(&self, name: &str, source: &str, what: &str, lean_path: &[PathBuf], file: &Path, module: &str, options: &[(String, String)], out: &Path, timeout: Duration) -> Result<()> {
        let id = script_version_id(source);
        let dir = cache_dir()?.join("host-goals").join(id);
        let script = dir.join(format!("{name}.lean"));
        if !script.is_file() {
            // One writer at a time in this process; another process writes the same text beside it.
            static WRITING: Mutex<()> = Mutex::new(());
            let _guard = WRITING.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
            if !script.is_file() {
                std::fs::create_dir_all(&dir).map_err(|e| io_err(dir.display(), e))?;
                let staging = dir.join(format!(".{name}.{}.lean", std::process::id()));
                std::fs::write(&staging, source).map_err(|e| io_err(staging.display(), e))?;
                if let Err(e) = std::fs::rename(&staging, &script)
                    && !script.is_file()
                {
                    return Err(io_err(script.display(), e));
                }
            }
        }
        // The tool's library first: `ShomeiHost.Out`.
        let library = self.binary.parent().and_then(Path::parent).map(|build| build.join("lib/lean")).ok_or_else(|| HostError("the host tool has no library".into()))?;
        let mut path = vec![library];
        path.extend(lean_path.iter().cloned());
        let mut command = self.toolchain.command(Path::new("sh"));
        command
            .arg("-c")
            .arg("ulimit -s unlimited 2>/dev/null || ulimit -s 1048576 2>/dev/null; exec \"$0\" \"$@\"")
            .arg(self.toolchain.lean())
            .arg("--run")
            .arg(&script)
            .arg(file)
            .arg(module)
            .arg(out)
            .env("LEAN_PATH", std::env::join_paths(path).map_err(|e| HostError(format!("invalid search path: {e}")))?);
        for (name, value) in options {
            command.arg(format!("{name}={value}"));
        }
        self.finish(what, run(&mut command, timeout))?;
        Ok(())
    }

    /// Pass `roots` to the tool: on the command line, or through a file
    /// beside `out` when they are too many for one.
    fn roots(&self, command: &mut Command, roots: &[String], out: &Path) -> Result<()> {
        if roots.len() > 64 {
            let file = out.with_extension("roots.json");
            let lines: Vec<String> = roots
                .iter()
                .map(|r| format!("[{}]", r.split('.').map(|p| format!("{p:?}")).collect::<Vec<_>>().join(",")))
                .collect();
            std::fs::write(&file, lines.join("\n")).map_err(|e| io_err(file.display(), e))?;
            command.arg("--roots").arg(&file);
        } else {
            command.args(roots);
        }
        Ok(())
    }
}
