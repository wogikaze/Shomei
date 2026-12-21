//! Locating the hosts: the official Lean toolchain and Leap.

use std::{
    io::Read,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::{Duration, Instant},
};

/// The Lean version Shomei targets (D12).
pub const LEAN_VERSION: &str = "4.36.0";

/// The toolchain name a project's `lean-toolchain` file must give.
pub const LEAN_TOOLCHAIN: &str = "leanprover/lean4:v4.36.0";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostError(pub String);

impl std::fmt::Display for HostError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for HostError {}

pub type Result<T> = std::result::Result<T, HostError>;

pub(crate) fn err<T>(message: impl Into<String>) -> Result<T> {
    Err(HostError(message.into()))
}

pub(crate) fn io_err(what: impl std::fmt::Display, e: std::io::Error) -> HostError {
    HostError(format!("{what}: {e}"))
}

/// The output of a finished host process.
#[derive(Debug, Clone)]
pub struct Output {
    pub success: bool,
    pub stdout: String,
    pub stderr: String,
    pub elapsed: Duration,
}

impl Output {
    /// The text a failed host command is reported with.
    pub fn diagnostics(&self) -> String {
        let mut text = self.stdout.trim_end().to_string();
        if !self.stderr.trim().is_empty() {
            if !text.is_empty() {
                text.push('\n');
            }
            text.push_str(self.stderr.trim_end());
        }
        text
    }
}

/// Run a host process to completion, killing it after `timeout`.
///
/// Hosts are given a limit because some of their failures do not end: Lean
/// 4.36.0 was seen to hang after reporting an error in a `module` file.
pub fn run(command: &mut Command, timeout: Duration) -> Result<Output> {
    let start = Instant::now();
    let program = command.get_program().to_string_lossy().into_owned();
    let mut child = command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| io_err(format!("cannot run {program}"), e))?;
    let mut out_pipe = child.stdout.take().expect("piped stdout");
    let mut err_pipe = child.stderr.take().expect("piped stderr");
    let (stdout, stderr, status) = std::thread::scope(|scope| {
        let out = scope.spawn(move || {
            let mut text = String::new();
            let _ = out_pipe.read_to_string(&mut text);
            text
        });
        let err = scope.spawn(move || {
            let mut text = String::new();
            let _ = err_pipe.read_to_string(&mut text);
            text
        });
        let status = loop {
            match child.try_wait() {
                Ok(Some(status)) => break Some(status),
                Ok(None) if start.elapsed() >= timeout => {
                    let _ = child.kill();
                    let _ = child.wait();
                    break None;
                }
                Ok(None) => std::thread::sleep(Duration::from_millis(5)),
                Err(_) => break None,
            }
        };
        (out.join().unwrap_or_default(), err.join().unwrap_or_default(), status)
    });
    let elapsed = start.elapsed();
    match status {
        Some(status) => Ok(Output { success: status.success(), stdout, stderr, elapsed }),
        None => err(format!("{program} did not finish within {} s", timeout.as_secs())),
    }
}

/// An installed official Lean toolchain.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeanToolchain {
    /// The toolchain's root: `bin/lean`, `bin/lake`, `lib/lean`.
    pub root: PathBuf,
}

impl LeanToolchain {
    /// The Lean 4.36.0 toolchain: `SHOMEI_LEAN_HOME` if set, otherwise the
    /// one elan installed.
    pub fn find() -> Result<Self> {
        let mut candidates = Vec::new();
        if let Some(home) = std::env::var_os("SHOMEI_LEAN_HOME") {
            candidates.push(PathBuf::from(home));
        } else {
            let elan = std::env::var_os("ELAN_HOME")
                .map(PathBuf::from)
                .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan")));
            if let Some(elan) = elan {
                candidates.push(elan.join("toolchains").join(format!("leanprover--lean4---v{LEAN_VERSION}")));
            }
        }
        for root in &candidates {
            if root.join("bin/lean").is_file() {
                let toolchain = Self { root: root.clone() };
                toolchain.verify()?;
                return Ok(toolchain);
            }
        }
        err(format!(
            "Lean {LEAN_VERSION} is not installed (looked in {candidates:?}); install it with `elan toolchain install {LEAN_TOOLCHAIN}` or set SHOMEI_LEAN_HOME"
        ))
    }

    fn verify(&self) -> Result<()> {
        let out = run(Command::new(self.lean()).arg("--version"), Duration::from_secs(60))?;
        if out.success && out.stdout.contains(&format!("version {LEAN_VERSION},")) {
            Ok(())
        } else {
            err(format!("{} is not Lean {LEAN_VERSION}: {}", self.lean().display(), out.stdout.trim()))
        }
    }

    pub fn lean(&self) -> PathBuf {
        self.root.join("bin/lean")
    }

    pub fn lake(&self) -> PathBuf {
        self.root.join("bin/lake")
    }

    /// A command of this toolchain with the environment it expects: its own
    /// `bin` first on `PATH`, and no elan override.
    pub fn command(&self, program: &Path) -> Command {
        let mut command = Command::new(program);
        let mut path = vec![self.root.join("bin")];
        path.extend(std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default()));
        command
            .env("PATH", std::env::join_paths(path).expect("PATH"))
            .env("LEAN_SYSROOT", &self.root)
            .env_remove("ELAN_TOOLCHAIN")
            .env_remove("LEAN_PATH")
            .env_remove("LEAN_SRC_PATH");
        command
    }
}

/// An installed Leap.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Leap {
    pub binary: PathBuf,
    pub version: String,
}

impl Leap {
    /// Leap: `SHOMEI_LEAP` if set, otherwise `leap` on `PATH` or in
    /// `~/.leap/bin`.  `None` when it is not installed or does not support
    /// Lean 4.36.0.
    pub fn find() -> Option<Self> {
        let mut candidates = Vec::new();
        if let Some(path) = std::env::var_os("SHOMEI_LEAP") {
            candidates.push(PathBuf::from(path));
        } else {
            for dir in std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default()) {
                candidates.push(dir.join("leap"));
            }
            if let Some(home) = std::env::var_os("HOME") {
                candidates.push(PathBuf::from(home).join(".leap/bin/leap"));
            }
        }
        candidates.into_iter().filter(|p| p.is_file()).find_map(|binary| {
            let out = run(Command::new(&binary).arg("--version"), Duration::from_secs(60)).ok()?;
            let version = out.stdout.lines().find(|l| l.starts_with("leap "))?.trim().to_string();
            version.contains(&format!("Lean {LEAN_VERSION}")).then_some(Self { binary, version })
        })
    }

    pub fn command(&self) -> Command {
        let mut command = Command::new(&self.binary);
        command.env_remove("LEAN_PATH").env_remove("LEAN_SRC_PATH");
        command
    }
}
