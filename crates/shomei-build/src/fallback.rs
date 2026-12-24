//! The server's fallback (`architecture/fallback.md`, サーバでのフォールバック): what Shomei does not support of a
//! fragment is elaborated by the host, and judged by the kernel here.
//!
//! The host is given a module of its own: the text the snapshot was made from with the fragment after it.  It is
//! compiled in a directory of its own, and its declarations are written out with the host's tool.  What comes back is
//! a proof like any other: the kernel checks each declaration of it on the environment of the snapshot, and only what
//! it accepts is checked.  The host's word alone decides nothing but a failure: a candidate the host has an error for
//! is in error.
//!
//! The same text is not given to the host twice: what came back is kept as long as the server lives.
use crate::server::MODULE;
use rustc_hash::FxHashMap;
use sha2::{Digest, Sha256};
use shomei_host::{DeclFiles, ExportRequest, Host, HostError, HostKind, Workspace, workspace::Package};
use std::path::PathBuf;
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

/// Whether the host is asked (`architecture/fallback.md`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Policy {
    /// Shomei's own answer stands.
    None,
    /// What Shomei does not support goes to the host (D22).
    #[default]
    Unsupported,
    /// What Shomei finds in error goes there too.
    All,
}

impl Policy {
    pub fn from_name(name: &str) -> Option<Policy> {
        Some(match name {
            "none" => Policy::None,
            "unsupported" => Policy::Unsupported,
            "all" => Policy::All,
            _ => return None,
        })
    }

    pub const NAMES: [&'static str; 3] = ["none", "unsupported", "all"];
}

/// What the host made of a text.
#[derive(Debug)]
pub struct Answer {
    /// The errors it has, each with the line it is on (from 1).
    pub errors: Vec<(usize, String)>,
    /// What it declared: none when there is an error (Lean writes no module then).
    pub files: Option<Files>,
    pub seconds: f64,
}

/// The host's files on the module.
#[derive(Clone, Debug)]
pub struct Files {
    pub decls: DeclFiles,
    /// The records about its declarations (`elab-meta`).
    pub records: PathBuf,
}

type Slot = Arc<Mutex<Option<Result<Arc<Answer>, String>>>>;

/// The host as a server uses it.
pub struct Side {
    host: Host,
    workspace: Workspace,
    dir: PathBuf,
    timeout: Duration,
    asked: Mutex<FxHashMap<String, Slot>>,
    /// How many runs may still begin.
    free: (Mutex<usize>, Condvar),
}

impl Side {
    /// The host for the modules of `workspace` (its dependencies must be built), at most `runs` at once.
    pub fn new(host: &Host, workspace: &Workspace, runs: usize, timeout: Duration) -> Result<Side, HostError> {
        // Leap reads modules in full and writes no elaboration data: the official Lean is asked.
        let host = host.with_kind(HostKind::Lean)?;
        let n = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_nanos());
        let dir = std::env::temp_dir().join(format!("shomei-fallback-{}-{n}", std::process::id()));
        std::fs::create_dir_all(&dir).map_err(|e| HostError(format!("{}: {e}", dir.display())))?;
        Ok(Side { host, workspace: workspace.clone(), dir, timeout, asked: Mutex::default(), free: (Mutex::new(runs.max(1)), Condvar::new()) })
    }

    pub fn name(&self) -> &'static str {
        self.host.kind.name()
    }

    /// What the host makes of `text`.
    pub fn ask(&self, text: &str) -> Result<Arc<Answer>, String> {
        let key: String = Sha256::digest(text).iter().take(16).map(|b| format!("{b:02x}")).collect();
        let slot = self.asked.lock().unwrap().entry(key.clone()).or_default().clone();
        // The first to ask runs it; who asks the same meanwhile waits for that.
        let mut answer = slot.lock().unwrap();
        if let Some(answer) = &*answer {
            return answer.clone();
        }
        {
            let mut free = self.free.0.lock().unwrap();
            while *free == 0 {
                free = self.free.1.wait(free).unwrap();
            }
            *free -= 1;
        }
        let found = self.run(&key, text).map(Arc::new).map_err(|e| e.0);
        *self.free.0.lock().unwrap() += 1;
        self.free.1.notify_one();
        *answer = Some(found.clone());
        found
    }

    fn run(&self, key: &str, text: &str) -> Result<Answer, HostError> {
        let started = Instant::now();
        let io = |path: &std::path::Path, e: std::io::Error| HostError(format!("{}: {e}", path.display()));
        // The module is found where a package's is: the directory stands beside the dependencies.
        let dir = self.dir.join(key);
        let relative = PathBuf::from(MODULE.replace('.', "/"));
        let source = dir.join(&relative).with_extension("lean");
        let olean = dir.join(".lake/build/lib/lean").join(&relative).with_extension("olean");
        for path in [&source, &olean] {
            let parent = path.parent().expect("a file is in a directory");
            std::fs::create_dir_all(parent).map_err(|e| io(parent, e))?;
        }
        std::fs::write(&source, text).map_err(|e| io(&source, e))?;
        let options = crate::statements::lean_options(&self.workspace, MODULE);
        let messages = self.host.compile_file(&self.workspace, &dir, &source, &olean, &options, self.timeout)?;
        let errors: Vec<(usize, String)> = messages.iter().filter(|m| m.error).map(|m| (m.line, m.text.clone())).collect();
        if !errors.is_empty() {
            return Ok(Answer { errors, files: None, seconds: started.elapsed().as_secs_f64() });
        }
        if !olean.is_file() {
            return Err(HostError("the host wrote no module and gave no error for it".into()));
        }
        let mut workspace = self.workspace.clone();
        workspace.packages.push(Package { name: "shomei-fallback".into(), dir: dir.clone(), rev: None });
        let request = ExportRequest { roots: vec![MODULE.into()], only: Some(vec![MODULE.into()]), ..ExportRequest::default() };
        let decls = self.host.export_decls(&workspace, &request, &dir.join("decls"), self.timeout)?;
        let meta = dir.join("elab-meta");
        self.host.export_elab_meta(&workspace, &request, &meta, self.timeout)?;
        let listed = std::fs::read_to_string(meta.join("modules.txt")).map_err(|e| io(&meta, e))?;
        let index = listed.lines().position(|m| m == MODULE).ok_or_else(|| HostError("the host wrote nothing about the module".into()))?;
        Ok(Answer { errors, files: Some(Files { decls, records: meta.join(format!("{index}.jsonl")) }), seconds: started.elapsed().as_secs_f64() })
    }
}

impl Drop for Side {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}
