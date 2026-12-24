//! The host adapter: the thin layer that asks a host to build a project and
//! to write its environment (`architecture/environment-import.md`).
//!
//! Two hosts are supported (D26): the official Lean toolchain with Lake,
//! and Leap.  On the official toolchain the host tool runs as a compiled
//! program.  Leap has its own format for compiled modules, which the
//! compiled tool cannot read, so there the tool's sources are elaborated by
//! Leap itself as part of a driver file that imports the modules to export.

use crate::{
    tool::{DeclFiles, HostTool, Level},
    toolchain::{HostError, Leap, LeanToolchain, Output, Result, err, io_err, run},
    workspace::Workspace,
};
use std::{
    path::{Path, PathBuf},
    time::Duration,
};

/// Which host does the work.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HostKind {
    /// The official Lean toolchain and Lake.
    Lean,
    Leap,
}

impl HostKind {
    pub fn name(self) -> &'static str {
        match self {
            HostKind::Lean => "lean",
            HostKind::Leap => "leap",
        }
    }
}

/// What to export.
#[derive(Clone, Debug, Default)]
pub struct ExportRequest {
    /// The modules whose import closure is the environment to read.
    pub roots: Vec<String>,
    /// Write only what these modules declare.
    pub only: Option<Vec<String>>,
    /// Write only these constants and what they depend on.  Each is a JSON
    /// array of name components (`["Nat","add"]`).
    pub targets: Option<Vec<String>>,
    /// Write theorems without their proofs.
    pub statements: bool,
    /// Also write the axioms each constant depends on.
    pub axioms: bool,
}

/// A host.
#[derive(Clone, Debug)]
pub struct Host {
    pub kind: HostKind,
    pub lean: LeanToolchain,
    pub leap: Option<Leap>,
}

const LEAP_SOURCES: &[&str] = &[
    include_str!("../lean/ShomeiHost/Out.lean"),
    include_str!("../lean/ShomeiHost/Decls.lean"),
    include_str!("../lean/ShomeiHost/Extra.lean"),
];

/// A Lean string literal.
fn lean_string(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// A Lean term for a module name.
fn lean_name(module: &str) -> String {
    module.split('.').fold("Lean.Name.anonymous".to_string(), |n, part| format!("(Lean.Name.mkStr {n} {})", lean_string(part)))
}

fn lean_name_set(modules: Option<&[String]>) -> String {
    match modules {
        None => "none".to_string(),
        Some(modules) => format!(
            "(some (([{}] : List Lean.Name).foldl (·.insert ·) {{}}))",
            modules.iter().map(|m| lean_name(m)).collect::<Vec<_>>().join(", ")
        ),
    }
}

/// A message of Lean about a file (`lean --json`): where it is (the line from 1, the column in characters from
/// 0) and what it says.
#[derive(Clone, Debug)]
pub struct Message {
    pub line: usize,
    pub column: usize,
    pub error: bool,
    pub text: String,
}

/// The messages in what `lean --json` printed: one JSON object a line.  What else is printed is not a message.
fn messages(output: &Output) -> Vec<Message> {
    let mut out = Vec::new();
    for line in output.stdout.lines() {
        let Ok(value) = serde_json::from_str::<serde_json::Value>(line) else { continue };
        let Some(pos) = value.get("pos") else { continue };
        let at = |key: &str| pos.get(key).and_then(serde_json::Value::as_u64).unwrap_or(0) as usize;
        out.push(Message {
            line: at("line"),
            column: at("column"),
            error: value.get("severity").and_then(serde_json::Value::as_str) == Some("error"),
            text: value.get("data").and_then(serde_json::Value::as_str).unwrap_or_default().to_string(),
        });
    }
    out
}

impl Host {
    /// The host to use: the one asked for, or Leap when it is installed and
    /// the official toolchain otherwise (D10, D26).
    pub fn discover(preferred: Option<HostKind>) -> Result<Self> {
        let lean = LeanToolchain::find()?;
        let leap = Leap::find();
        let kind = match preferred {
            Some(HostKind::Leap) if leap.is_none() => return err("Leap is not installed (set SHOMEI_LEAP)"),
            Some(kind) => kind,
            None if leap.is_some() => HostKind::Leap,
            None => HostKind::Lean,
        };
        Ok(Self { kind, lean, leap })
    }

    /// The same host working as `kind`.
    pub fn with_kind(&self, kind: HostKind) -> Result<Self> {
        if kind == HostKind::Leap && self.leap.is_none() {
            return err("Leap is not installed (set SHOMEI_LEAP)");
        }
        Ok(Self { kind, ..self.clone() })
    }

    fn leap(&self) -> &Leap {
        self.leap.as_ref().expect("checked when the host was chosen")
    }

    /// Build targets of a project (its default targets when none are given).
    pub fn build(&self, workspace: &Workspace, targets: &[String], timeout: Duration) -> Result<Output> {
        let mut command = match self.kind {
            HostKind::Lean => self.lean.command(&self.lean.lake()),
            HostKind::Leap => self.leap().command(),
        };
        command.arg("build").args(targets).current_dir(&workspace.root);
        run(&mut command, timeout)
    }

    /// Elaborate the file at `path` in the project with the official Lean, as a build of the project would (the
    /// project's dependencies on the search path, the Lean options `options` given as name and value): the
    /// messages Lean has for it.  Nothing is written.
    pub fn elaborate_file(&self, workspace: &Workspace, path: &Path, options: &[(String, String)], timeout: Duration) -> Result<Vec<Message>> {
        let mut command = self.lean.command(&self.lean.lake());
        command.arg("env").arg("lean").arg("--json");
        for (name, value) in options {
            command.arg("-D").arg(format!("{name}={value}"));
        }
        command.arg(path).current_dir(&workspace.root);
        Ok(messages(&run(&mut command, timeout)?))
    }

    /// Compile the file `source`, a module by its place under `root`, with the official Lean on the dependencies of
    /// the project: the messages Lean has for it.  The module is written to `olean` when there is no error.
    pub fn compile_file(&self, workspace: &Workspace, root: &Path, source: &Path, olean: &Path, options: &[(String, String)], timeout: Duration) -> Result<Vec<Message>> {
        let mut command = self.lean.command(&self.lean.lean());
        command.arg("--json").arg("-R").arg(root).arg("-o").arg(olean);
        for (name, value) in options {
            command.arg("-D").arg(format!("{name}={value}"));
        }
        command.arg(source).current_dir(root);
        command.env("LEAN_PATH", std::env::join_paths(workspace.lean_path(&self.lean)).map_err(|e| HostError(e.to_string()))?);
        Ok(messages(&run(&mut command, timeout)?))
    }

    /// Elaborate the file at `path` with the official Lean and nothing but its own libraries, from the file's
    /// directory, with the Lean options `options`: the messages Lean has for it.
    pub fn elaborate_alone(&self, path: &Path, options: &[(String, String)], timeout: Duration) -> Result<Vec<Message>> {
        let mut command = self.lean.command(&self.lean.lean());
        command.arg("--json");
        for (name, value) in options {
            command.arg("-D").arg(format!("{name}={value}"));
        }
        command.arg(path);
        if let Some(dir) = path.parent() {
            command.current_dir(dir);
        }
        Ok(messages(&run(&mut command, timeout)?))
    }

    /// Write the declarations asked for into `out_dir`.
    pub fn export_decls(
        &self,
        workspace: &Workspace,
        request: &ExportRequest,
        out_dir: &Path,
        timeout: Duration,
    ) -> Result<DeclFiles> {
        match self.kind {
            HostKind::Lean => HostTool::get(&self.lean)?.decls(
                &workspace.lean_path(&self.lean),
                &request.roots,
                request.only.as_deref(),
                request.targets.as_deref(),
                request.statements,
                request.axioms,
                out_dir,
                timeout,
            ),
            HostKind::Leap => {
                std::fs::create_dir_all(out_dir).map_err(|e| io_err(out_dir.display(), e))?;
                let stem = if request.statements { "statements" } else { "decls" };
                let files = DeclFiles {
                    decls: out_dir.join(format!("{stem}.ndjson")),
                    modules: out_dir.join(format!("{stem}.modules.ndjson")),
                    axioms: request.axioms.then(|| out_dir.join(format!("{stem}.axioms.ndjson"))),
                };
                let axioms = match &files.axioms {
                    Some(path) => format!("(some {})", lean_string(&path.to_string_lossy())),
                    None => "none".to_string(),
                };
                let targets = match &request.targets {
                    None => "pure none".to_string(),
                    Some(targets) => {
                        let names = out_dir.join("targets.json");
                        std::fs::write(&names, targets.join("\n")).map_err(|e| io_err(names.display(), e))?;
                        format!("some <$> ShomeiHost.readNames {}", lean_string(&names.to_string_lossy()))
                    }
                };
                let body = format!(
                    "  let env ← Lean.getEnv\n  let targets ← ({targets} : IO (Option (Array Lean.Name)))\n  ShomeiHost.exportDecls env {} {} {} targets {} {axioms}\n",
                    lean_string(&files.decls.to_string_lossy()),
                    lean_string(&files.modules.to_string_lossy()),
                    lean_name_set(request.only.as_deref()),
                    request.statements,
                );
                self.run_leap_driver(workspace, &request.roots, &body, timeout)?;
                Ok(files)
            }
        }
    }

    /// Write the auxiliary information asked for to `out`.
    ///
    /// Leap reads modules in full: with it, the view importers have is
    /// derived from the full one ([`crate::read::write_exported_view`]).
    pub fn export_aux(
        &self,
        workspace: &Workspace,
        request: &ExportRequest,
        level: Level,
        out: &Path,
        timeout: Duration,
    ) -> Result<()> {
        match self.kind {
            HostKind::Lean => HostTool::get(&self.lean)?.aux(
                &workspace.lean_path(&self.lean),
                &request.roots,
                request.only.as_deref(),
                level,
                out,
                timeout,
            ),
            HostKind::Leap => {
                if let Some(parent) = out.parent() {
                    std::fs::create_dir_all(parent).map_err(|e| io_err(parent.display(), e))?;
                }
                let full = match level {
                    Level::Private => out.to_path_buf(),
                    Level::Exported => out.with_extension("full.ndjson"),
                };
                let body = format!(
                    "  let env ← Lean.getEnv\n  Lean.Elab.Command.liftCoreM <| ShomeiHost.exportAux env {} {}\n",
                    lean_string(&full.to_string_lossy()),
                    lean_name_set(request.only.as_deref()),
                );
                self.run_leap_driver(workspace, &request.roots, &body, timeout)?;
                if level == Level::Exported {
                    crate::read::write_exported_view(&full, out)?;
                    let _ = std::fs::remove_file(&full);
                }
                Ok(())
            }
        }
    }

    /// Write the parser state of the import closure of `roots` to `out`.
    ///
    /// It is read from the modules the official toolchain built; a project
    /// built by Leap alone has none.
    pub fn export_parser(&self, workspace: &Workspace, roots: &[String], out: &Path, timeout: Duration) -> Result<()> {
        match self.kind {
            HostKind::Lean => HostTool::get(&self.lean)?.parser(&workspace.lean_path(&self.lean), roots, out, timeout),
            HostKind::Leap => err("the parser state is written by the official Lean only"),
        }
    }

    /// Write the data elaboration reads beyond kernel terms, of the import
    /// closure of the request's roots, to the directory `out` (of the
    /// modules `only` names, if given).
    ///
    /// It is read from the modules the official toolchain built.
    pub fn export_elab_meta(&self, workspace: &Workspace, request: &ExportRequest, out: &Path, timeout: Duration) -> Result<()> {
        match self.kind {
            HostKind::Lean => HostTool::get(&self.lean)?.elab_meta(
                &workspace.lean_path(&self.lean),
                &request.roots,
                request.only.as_deref(),
                out,
                timeout,
            ),
            HostKind::Leap => err("the elaboration data is written by the official Lean only"),
        }
    }

    /// Write the goals after each tactic of the file at `path`, a module of the project named `module`, as the
    /// official Lean elaborates it with the options `options` (premise V5): see [`HostTool::goals`].
    pub fn export_goals(&self, workspace: &Workspace, path: &Path, module: &str, options: &[(String, String)], out: &Path, timeout: Duration) -> Result<()> {
        match self.kind {
            HostKind::Lean => HostTool::get(&self.lean)?.goals(&workspace.lean_path(&self.lean), path, module, options, out, timeout),
            HostKind::Leap => err("the goals of a proof are written by the official Lean only"),
        }
    }

    /// Have the official Lean elaborate the file at `path` as the module `module` of `workspace` and write the
    /// places of its errors to `out`, one line `LINE COLUMN` each.  The file need not be the module's own: a
    /// changed copy of it is judged as the module would be.
    pub fn export_verdicts(&self, workspace: &Workspace, path: &Path, module: &str, options: &[(String, String)], out: &Path, timeout: Duration) -> Result<()> {
        match self.kind {
            HostKind::Lean => HostTool::get(&self.lean)?.verdicts(&workspace.lean_path(&self.lean), path, module, options, out, timeout),
            HostKind::Leap => err("the verdicts on a changed file are the official Lean's only"),
        }
    }

    /// Have the official Lean elaborate the file at `path`, the module `module` of `workspace`, one command after
    /// the other and write the time of each to `out`: see [`HostTool::times`].
    pub fn export_times(&self, workspace: &Workspace, path: &Path, module: &str, options: &[(String, String)], out: &Path, timeout: Duration) -> Result<()> {
        HostTool::get(&self.lean)?.times(&workspace.lean_path(&self.lean), path, module, options, out, timeout)
    }

    /// Elaborate, with Leap and inside the project, a file that imports
    /// `roots`, defines the host tool, and runs `body` as a command.
    fn run_leap_driver(&self, workspace: &Workspace, roots: &[String], body: &str, timeout: Duration) -> Result<()> {
        let mut driver = String::from("import Lean\n");
        for root in roots {
            driver.push_str(&format!("import {root}\n"));
        }
        for source in LEAP_SOURCES {
            // The tool's files import each other and `Lean`; here they are one file.
            for line in source.lines() {
                if !line.starts_with("import ") {
                    driver.push_str(line);
                    driver.push('\n');
                }
            }
        }
        driver.push_str("\nrun_cmd do\n");
        driver.push_str(body);
        let path: PathBuf = workspace.root.join(format!("ShomeiHostDriver{}.lean", std::process::id()));
        std::fs::write(&path, driver).map_err(|e| io_err(path.display(), e))?;
        let out = run(self.leap().command().arg("lean").arg(&path).current_dir(&workspace.root), timeout);
        let _ = std::fs::remove_file(&path);
        let out = out?;
        if out.success {
            Ok(())
        } else {
            Err(HostError(format!("Leap failed to run the host tool:\n{}", out.diagnostics())))
        }
    }
}
