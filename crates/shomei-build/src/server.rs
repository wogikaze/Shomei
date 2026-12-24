//! The server (`toolchain/server-api.md`): snapshots of an environment, checks of source fragments on them, and
//! queries, behind JSON-RPC.
//!
//! A snapshot is what cannot change: a pack, and the text of a file read so far (the imports, then every
//! fragment that was kept).  The state that elaborating that text gives lives in workers, each a thread with its
//! own reader, elaborator and kernel, positioned at one snapshot at a time.  A worker that is asked about a
//! snapshot it is not at elaborates the snapshot's text first.  A fragment that is only checked leaves the
//! worker where it was (what the fragment added to the environment is given up); a fragment that is kept moves
//! the worker to the new snapshot.  So a snapshot never changes under a request, however many requests are about
//! it at once, and what one candidate does (fail, run out of budget) is nothing to another.
//!
//! What a check does itself is what Shomei elaborates itself.  The server does not call the host yet: a
//! declaration that needs it is reported as unsupported.
use crate::kernel::{Checker, Outcome, mentioned};
use crate::statements::{first_line, innermost, kind_name, last_end};
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::{Value, json};
use shomei_elab::display::Form;
use shomei_elab::driver::{FileElab, ImportOf, Syntax};
use shomei_elab::front::Session;
use shomei_store::{Decl, NameId, env::View, pack};
use std::io::{BufRead, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::mpsc::{Receiver, Sender, channel};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

/// The name of the file a snapshot's text is read as.
const MODULE: &str = "ShomeiServer.Session";

/// What a check may use.
#[derive(Clone, Debug, Default)]
pub struct Limits {
    /// Thousands of steps of the elaborator for one command (Lean's `maxHeartbeats`); none: Lean's default.
    pub steps: Option<u64>,
    /// Steps of the kernel for one declaration.
    pub kernel_fuel: Option<usize>,
    /// The time one fragment may take.
    pub time: Option<Duration>,
}

/// The state of a declaration (`toolchain/server-api.md`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    /// The kernel accepted it.
    Checked,
    /// It is in error.
    Failed,
    /// It needs something Shomei does not support.
    Unsupported,
    /// It has `sorry` in it, or depends on a declaration that has; the kernel accepted the rest.
    Incomplete,
    /// The budget of the request ran out.
    Cutoff,
    /// The kernel could not decide within its budget.
    Undecided,
}

impl Status {
    pub fn name(self) -> &'static str {
        match self {
            Status::Checked => "checked",
            Status::Failed => "failed",
            Status::Unsupported => "unsupported",
            Status::Incomplete => "incomplete",
            Status::Cutoff => "cutoff",
            Status::Undecided => "undecided",
        }
    }
}

/// What a check found of one command of a fragment.
#[derive(Clone, Debug)]
pub struct Declared {
    /// The declarations the command made, or what it is when it made none.
    pub names: Vec<String>,
    pub kind: String,
    pub status: Status,
    /// Where it comes from: Shomei's own elaboration.
    pub origin: &'static str,
    /// The axioms the declarations depend on.
    pub axioms: Vec<String>,
    pub messages: Vec<String>,
    pub seconds: f64,
}

/// What a check of a fragment found.
#[derive(Clone, Debug)]
pub struct Checked {
    /// The snapshot with the fragment, when it was asked to be kept.
    pub snapshot: Option<u64>,
    pub commands: Vec<Declared>,
    pub seconds: f64,
}

impl Checked {
    /// The state of the fragment as a whole: that of its command that is furthest from checked.
    pub fn status(&self) -> Status {
        let rank = |s: Status| match s {
            Status::Checked => 0,
            Status::Incomplete => 1,
            Status::Undecided => 2,
            Status::Unsupported => 3,
            Status::Cutoff => 4,
            Status::Failed => 5,
        };
        self.commands.iter().map(|c| c.status).max_by_key(|s| rank(*s)).unwrap_or(Status::Checked)
    }
}

/// The type of a term, as text.
#[derive(Clone, Debug)]
pub struct TypeOf {
    /// For a reader.
    pub readable: String,
    /// Written to read back, and whether it does (it was read back and gave the type).
    pub reparsable: String,
    pub reads_back: bool,
}

/// What is known of a declaration.
#[derive(Clone, Debug)]
pub struct DeclInfo {
    pub name: String,
    pub kind: &'static str,
    pub levels: Vec<String>,
    pub readable: String,
}

struct SnapshotData {
    pack: PathBuf,
    /// The imports, then every fragment kept so far.
    text: String,
}

enum Ask {
    Check { source: String, limits: Limits, keep: Option<u64>, cancel: Arc<AtomicBool> },
    TypeOf { term: String },
    Decl { name: String },
    Search { pattern: String, limit: usize },
}

enum Answer {
    Checked(Checked),
    TypeOf(TypeOf),
    Decl(Option<DeclInfo>),
    Found(Vec<String>),
}

struct Job {
    snapshot: u64,
    data: Arc<SnapshotData>,
    ask: Ask,
    reply: Sender<Result<Answer, String>>,
}

struct WorkerHandle {
    jobs: Sender<Job>,
    /// The snapshot the worker is at (0: none), and the jobs it has not finished.
    at: Arc<AtomicU64>,
    waiting: Arc<AtomicUsize>,
}

/// The server: its snapshots and its workers.
pub struct Server {
    snapshots: Mutex<FxHashMap<u64, Arc<SnapshotData>>>,
    next: AtomicU64,
    workers: Vec<WorkerHandle>,
    /// The checks in progress, by the request that asked for them, to cancel.
    running: Mutex<FxHashMap<String, Arc<AtomicBool>>>,
    /// The pack `env/open` opens when the request names none.
    pack: Option<PathBuf>,
}

impl Server {
    /// A server with `workers` threads; `pack` is the pack a request that names none is about.
    pub fn new(workers: usize, pack: Option<PathBuf>) -> Arc<Server> {
        let handles = (0..workers.max(1))
            .map(|i| {
                let (jobs, inbox) = channel::<Job>();
                let (at, waiting) = (Arc::new(AtomicU64::new(0)), Arc::new(AtomicUsize::new(0)));
                let (at_too, waiting_too) = (at.clone(), waiting.clone());
                std::thread::Builder::new()
                    .name(format!("shomei-worker-{i}"))
                    .stack_size(shomei_elab::stack::STACK_BYTES)
                    .spawn(move || Worker::default().run(inbox, at_too, waiting_too))
                    .expect("spawn a worker");
                WorkerHandle { jobs, at, waiting }
            })
            .collect();
        Arc::new(Server { snapshots: Mutex::new(FxHashMap::default()), next: AtomicU64::new(1), workers: handles, running: Mutex::new(FxHashMap::default()), pack })
    }

    fn fresh(&self) -> u64 {
        self.next.fetch_add(1, Ordering::Relaxed)
    }

    /// `env/open`: a snapshot of the pack at `pack` with the modules `imports` imported.
    pub fn open(&self, pack: &Path, imports: &[String]) -> Result<u64, String> {
        if !pack.is_file() {
            return Err(format!("{}: no such pack (`shomei env build` makes the pack of a project)", pack.display()));
        }
        let text: String = imports.iter().map(|m| format!("import {m}\n")).collect();
        let id = self.fresh();
        self.snapshots.lock().unwrap().insert(id, Arc::new(SnapshotData { pack: pack.to_path_buf(), text }));
        Ok(id)
    }

    /// `snapshot/release`.
    pub fn release(&self, snapshot: u64) -> bool {
        self.snapshots.lock().unwrap().remove(&snapshot).is_some()
    }

    fn data(&self, snapshot: u64) -> Result<Arc<SnapshotData>, String> {
        self.snapshots.lock().unwrap().get(&snapshot).cloned().ok_or_else(|| format!("no snapshot {snapshot}"))
    }

    /// Give a job to a worker: one that is at the snapshot when there is one that is not busier than the
    /// others, else the one with the fewest jobs.
    fn send(&self, snapshot: u64, ask: Ask) -> Result<Receiver<Result<Answer, String>>, String> {
        let data = self.data(snapshot)?;
        let load = |w: &WorkerHandle| w.waiting.load(Ordering::Relaxed);
        let least = self.workers.iter().map(load).min().unwrap_or(0);
        let chosen = self
            .workers
            .iter()
            .find(|w| w.at.load(Ordering::Relaxed) == snapshot && load(w) == least)
            .or_else(|| self.workers.iter().min_by_key(|w| load(w)))
            .expect("a server has a worker");
        let (reply, answer) = channel();
        chosen.waiting.fetch_add(1, Ordering::Relaxed);
        chosen.jobs.send(Job { snapshot, data, ask, reply }).map_err(|_| "a worker is gone".to_string())?;
        Ok(answer)
    }

    fn wait(answer: Receiver<Result<Answer, String>>) -> Result<Answer, String> {
        answer.recv().map_err(|_| "a worker stopped without an answer".to_string())?
    }

    /// `check`: the fragment `source` on `snapshot`.  With `keep`, the snapshot with the fragment is made.
    pub fn check(&self, snapshot: u64, source: &str, limits: &Limits, keep: bool) -> Result<Checked, String> {
        self.check_as(None, snapshot, source, limits, keep)
    }

    fn check_as(&self, request: Option<&str>, snapshot: u64, source: &str, limits: &Limits, keep: bool) -> Result<Checked, String> {
        let data = self.data(snapshot)?;
        let kept = keep.then(|| self.fresh());
        if let Some(id) = kept {
            let text = format!("{}{}\n", data.text, source.trim_end());
            self.snapshots.lock().unwrap().insert(id, Arc::new(SnapshotData { pack: data.pack.clone(), text }));
        }
        let cancel = Arc::new(AtomicBool::new(false));
        if let Some(request) = request {
            self.running.lock().unwrap().insert(request.to_string(), cancel.clone());
        }
        let answer = self.send(snapshot, Ask::Check { source: source.to_string(), limits: limits.clone(), keep: kept, cancel }).and_then(Self::wait);
        if let Some(request) = request {
            self.running.lock().unwrap().remove(request);
        }
        let checked = match answer {
            Ok(Answer::Checked(checked)) => Ok(checked),
            Ok(_) => Err("a worker answered another question".to_string()),
            Err(e) => Err(e),
        };
        // The snapshot that was to be made and was not.
        if let Some(id) = kept
            && !checked.as_ref().is_ok_and(|c| c.snapshot == Some(id))
        {
            self.snapshots.lock().unwrap().remove(&id);
        }
        checked
    }

    /// `check/batch`: each of `sources` on `snapshot`, at once; none is kept.
    pub fn check_batch(&self, snapshot: u64, sources: &[String], limits: &Limits) -> Result<Vec<Checked>, String> {
        self.check_batch_as(None, snapshot, sources, limits)
    }

    fn check_batch_as(&self, request: Option<&str>, snapshot: u64, sources: &[String], limits: &Limits) -> Result<Vec<Checked>, String> {
        let cancel = Arc::new(AtomicBool::new(false));
        if let Some(request) = request {
            self.running.lock().unwrap().insert(request.to_string(), cancel.clone());
        }
        let waiting: Vec<_> = sources
            .iter()
            .map(|source| self.send(snapshot, Ask::Check { source: source.clone(), limits: limits.clone(), keep: None, cancel: cancel.clone() }))
            .collect();
        let answers: Result<Vec<Checked>, String> = waiting
            .into_iter()
            .map(|answer| match answer.and_then(Self::wait)? {
                Answer::Checked(checked) => Ok(checked),
                _ => Err("a worker answered another question".into()),
            })
            .collect();
        if let Some(request) = request {
            self.running.lock().unwrap().remove(request);
        }
        answers
    }

    /// `cancel`: the check the request `request` asked for stops where it is.
    pub fn cancel(&self, request: &str) -> bool {
        match self.running.lock().unwrap().get(request) {
            Some(flag) => {
                flag.store(true, Ordering::Relaxed);
                true
            }
            None => false,
        }
    }

    /// `query/type`: the type of the term `term` on `snapshot`.
    pub fn query_type(&self, snapshot: u64, term: &str) -> Result<TypeOf, String> {
        match Self::wait(self.send(snapshot, Ask::TypeOf { term: term.to_string() })?)? {
            Answer::TypeOf(found) => Ok(found),
            _ => Err("a worker answered another question".into()),
        }
    }

    /// `query/decl`: the declaration named `name` on `snapshot`.
    pub fn query_decl(&self, snapshot: u64, name: &str) -> Result<Option<DeclInfo>, String> {
        match Self::wait(self.send(snapshot, Ask::Decl { name: name.to_string() })?)? {
            Answer::Decl(found) => Ok(found),
            _ => Err("a worker answered another question".into()),
        }
    }

    /// `query/search`: the declarations of `snapshot` whose names have `pattern` in them, at most `limit`.
    pub fn query_search(&self, snapshot: u64, pattern: &str, limit: usize) -> Result<Vec<String>, String> {
        match Self::wait(self.send(snapshot, Ask::Search { pattern: pattern.to_string(), limit })?)? {
            Answer::Found(found) => Ok(found),
            _ => Err("a worker answered another question".into()),
        }
    }

    // JSON-RPC.

    /// Answer one request of JSON-RPC 2.0; none for a notification.
    pub fn handle(&self, request: &Value) -> Option<Value> {
        let id = request.get("id").cloned();
        let method = request.get("method").and_then(Value::as_str).unwrap_or_default();
        let params = request.get("params").cloned().unwrap_or(Value::Null);
        let text = |key: &str| params.get(key).and_then(Value::as_str).map(str::to_string);
        let number = |key: &str| params.get(key).and_then(Value::as_u64);
        let snapshot = || number("snapshot").ok_or_else(|| "`snapshot` is missing".to_string());
        let limits = || {
            let of = params.get("limits");
            let field = |key: &str| of.and_then(|l| l.get(key)).and_then(Value::as_u64);
            Limits { steps: field("steps"), kernel_fuel: field("kernelSteps").map(|n| n as usize), time: field("milliseconds").map(Duration::from_millis) }
        };
        let request_key = id.as_ref().map(Value::to_string);
        let result: Result<Value, String> = match method {
            "initialize" => Ok(json!({
                "shomei": env!("CARGO_PKG_VERSION"),
                "lean": shomei_host::toolchain::LEAN_VERSION,
                "kernel": format!("shomei-aitp {}", shomei_aitp::VERSION),
                // The server does not call a host yet: what Shomei does not support is reported as unsupported.
                "host": Value::Null,
                "workers": self.workers.len(),
                "methods": ["initialize", "env/open", "snapshot/release", "cancel", "check", "check/batch", "query/type", "query/decl", "query/search"],
                "fallback": ["none"],
            })),
            "env/open" => (|| {
                let pack = text("pack").map(PathBuf::from).or_else(|| self.pack.clone()).ok_or_else(|| "`pack` is missing: the path of an environment pack".to_string())?;
                let imports: Vec<String> = params.get("imports").and_then(Value::as_array).map(|a| a.iter().filter_map(Value::as_str).map(str::to_string).collect()).unwrap_or_default();
                Ok(json!({ "snapshot": self.open(&pack, &imports)? }))
            })(),
            "snapshot/release" => snapshot().map(|s| json!({ "released": self.release(s) })),
            "cancel" => Ok(json!({ "cancelled": params.get("id").map(Value::to_string).is_some_and(|key| self.cancel(&key)) })),
            "check" => (|| {
                let source = text("source").ok_or_else(|| "`source` is missing".to_string())?;
                let keep = params.get("keep").and_then(Value::as_bool).unwrap_or(false);
                let checked = self.check_as(request_key.as_deref(), snapshot()?, &source, &limits(), keep)?;
                Ok(checked_json(&checked))
            })(),
            "check/batch" => (|| {
                let sources: Vec<String> = params.get("sources").and_then(Value::as_array).map(|a| a.iter().filter_map(Value::as_str).map(str::to_string).collect()).ok_or_else(|| "`sources` is missing".to_string())?;
                let checked = self.check_batch_as(request_key.as_deref(), snapshot()?, &sources, &limits())?;
                Ok(json!({ "results": checked.iter().map(checked_json).collect::<Vec<_>>() }))
            })(),
            "query/type" => (|| {
                let term = text("term").ok_or_else(|| "`term` is missing".to_string())?;
                let found = self.query_type(snapshot()?, &term)?;
                Ok(json!({ "type": found.readable, "reparsable": found.reparsable, "readsBack": found.reads_back }))
            })(),
            "query/decl" => (|| {
                let name = text("name").ok_or_else(|| "`name` is missing".to_string())?;
                Ok(match self.query_decl(snapshot()?, &name)? {
                    Some(decl) => json!({ "name": decl.name, "kind": decl.kind, "levels": decl.levels, "type": decl.readable }),
                    None => Value::Null,
                })
            })(),
            "query/search" => (|| {
                let pattern = text("pattern").ok_or_else(|| "`pattern` is missing".to_string())?;
                let limit = number("limit").unwrap_or(50) as usize;
                Ok(json!({ "names": self.query_search(snapshot()?, &pattern, limit)? }))
            })(),
            other => Err(format!("no method `{other}`")),
        };
        let id = id?;
        Some(match result {
            Ok(result) => json!({ "jsonrpc": "2.0", "id": id, "result": result }),
            Err(message) => {
                let code = if method.is_empty() || message.starts_with("no method") { -32601 } else { -32000 };
                json!({ "jsonrpc": "2.0", "id": id, "error": { "code": code, "message": message } })
            }
        })
    }

    /// Serve requests read from `input`, one JSON object a line, answering on `output`, one a line.  A check or
    /// a query is answered on a thread of its own: the answers come as they are ready.
    pub fn serve(self: &Arc<Self>, input: impl BufRead, output: impl Write + Send + 'static) {
        let output = Arc::new(Mutex::new(output));
        let mut threads = Vec::new();
        for line in input.lines() {
            let Ok(line) = line else { break };
            if line.trim().is_empty() {
                continue;
            }
            let (server, output) = (self.clone(), output.clone());
            let request = serde_json::from_str::<Value>(&line);
            let about_session = matches!(request.as_ref().ok().and_then(|r| r.get("method")).and_then(Value::as_str), Some("initialize" | "env/open" | "snapshot/release" | "cancel"));
            let answer = move || {
                let answer = match request {
                    Ok(request) => server.handle(&request),
                    Err(e) => Some(json!({ "jsonrpc": "2.0", "id": Value::Null, "error": { "code": -32700, "message": e.to_string() } })),
                };
                if let Some(answer) = answer {
                    let mut out = output.lock().unwrap();
                    let _ = writeln!(out, "{answer}");
                    let _ = out.flush();
                }
            };
            // What is about the session (its snapshots, a cancellation) is done where the requests are read, in
            // their order: a snapshot is there for the requests that come after the one that opened it.  The
            // work on a snapshot goes to a thread.
            match about_session {
                true => answer(),
                false => threads.push(std::thread::spawn(answer)),
            }
        }
        for thread in threads {
            let _ = thread.join();
        }
    }
}

fn checked_json(checked: &Checked) -> Value {
    json!({
        "snapshot": checked.snapshot,
        "status": checked.status().name(),
        "seconds": checked.seconds,
        "declarations": checked.commands.iter().map(|c| json!({
            "names": c.names,
            "kind": c.kind,
            "status": c.status.name(),
            "origin": c.origin,
            "axioms": c.axioms,
            "messages": c.messages,
            "seconds": c.seconds,
        })).collect::<Vec<_>>(),
    })
}

/// What a worker has open of a pack.
struct Loaded {
    env: Arc<shomei_store::env::Env>,
    info: shomei_elab::info::Info,
    session: Session,
}

/// A worker at a snapshot: the elaborator and the kernel after the snapshot's text.
struct Position {
    snapshot: u64,
    pack: PathBuf,
    text: String,
    /// The commands of the text.
    done: usize,
    elab: FileElab,
    checker: Checker,
    /// The axioms each declaration made on the way here depends on.
    axioms: FxHashMap<NameId, Vec<NameId>>,
    /// The declarations of the fragment being checked, to forget when it is not kept.
    passing: Vec<NameId>,
    /// The kernel could not be brought back to where it was: the position is given up.
    broken: bool,
}

#[derive(Default)]
struct Worker {
    packs: FxHashMap<PathBuf, Loaded>,
    position: Option<Position>,
}

impl Worker {
    fn run(mut self, inbox: Receiver<Job>, at: Arc<AtomicU64>, waiting: Arc<AtomicUsize>) {
        for job in inbox {
            let answer = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| self.answer(&job)));
            let answer = match answer {
                Ok(answer) => answer,
                Err(_) => {
                    // What the worker was at is not to be trusted after a panic.
                    self.position = None;
                    Err("the worker stopped on this request with a panic".to_string())
                }
            };
            at.store(self.position.as_ref().map_or(0, |p| p.snapshot), Ordering::Relaxed);
            waiting.fetch_sub(1, Ordering::Relaxed);
            let _ = job.reply.send(answer);
        }
    }

    fn loaded(&mut self, pack: &Path) -> Result<&mut Loaded, String> {
        if !self.packs.contains_key(pack) {
            let opened = pack::open(pack).map_err(|e| format!("{}: {e}", pack.display()))?;
            let info = crate::elab_data::open(pack, &opened.info).map_err(|e| e.0)?;
            crate::catalog::enforce(&opened.env, pack, false);
            let pack::Pack { env, parser, macros, .. } = opened;
            let env = Arc::new(env);
            let session = Session::of_pack(env.clone(), parser.as_slice(), macros.as_slice())?;
            self.packs.insert(pack.to_path_buf(), Loaded { env, info, session });
        }
        Ok(self.packs.get_mut(pack).expect("the pack was opened"))
    }

    /// Be at the snapshot: elaborate its text when the worker is elsewhere.
    fn go_to(&mut self, snapshot: u64, data: &SnapshotData) -> Result<(), String> {
        if self.position.as_ref().is_some_and(|p| p.snapshot == snapshot) {
            return Ok(());
        }
        // A thread has one kernel at a time.
        self.position = None;
        let loaded = self.loaded(&data.pack)?;
        let parsed = loaded.session.read(MODULE, &data.text);
        if let Some(shomei_elab::front::Note::ParseError { message, .. }) = parsed.notes.iter().find(|n| matches!(n, shomei_elab::front::Note::ParseError { .. })) {
            return Err(format!("the snapshot's text does not read: {}", first_line(message)));
        }
        let imports: Vec<ImportOf> = parsed.interface.imports.iter().map(|i| ImportOf { module: i.module.clone(), public: i.exported, all: i.all, meta: false }).collect();
        // A file that is not a `prelude` imports `Init`.
        let mut imports = imports;
        if !imports.iter().any(|i| i.module == "Init") && loaded.env.store.names.find_dotted("Init").is_some_and(|n| loaded.env.module_index(n).is_some()) {
            imports.insert(0, ImportOf { module: "Init".into(), public: true, all: false, meta: false });
        }
        let elab = FileElab::new(loaded.env.clone(), loaded.info.clone(), MODULE, parsed.is_module, &imports, &data.text, &[])?;
        let checker = Checker::new(loaded.env.clone())?;
        let mut position = Position { snapshot, pack: data.pack.clone(), text: String::new(), done: 0, elab, checker, axioms: FxHashMap::default(), passing: Vec::new(), broken: false };
        // The fragments kept before: elaborated again, kept again.
        let everything = View::everything(loaded.env.module_count());
        for command in &parsed.commands {
            let _ = command_of_fragment(&loaded.env, &everything, &mut position, command, &Limits::default(), true);
        }
        position.passing.clear();
        position.text = data.text.clone();
        position.done = parsed.commands.len();
        self.position = Some(position);
        Ok(())
    }

    fn answer(&mut self, job: &Job) -> Result<Answer, String> {
        self.go_to(job.snapshot, &job.data)?;
        let mut position = self.position.take().expect("the worker is at the snapshot");
        // The limits of the request before (one that ended in a panic leaves them) are not this one's.
        shomei_elab::lsp::set_limits(None, None);
        let loaded = self.packs.get_mut(&position.pack).expect("the pack of the position is open");
        let answer = match &job.ask {
            Ask::Check { source, limits, keep, cancel } => check(loaded, &mut position, source, limits, *keep, cancel).map(Answer::Checked),
            Ask::TypeOf { term } => type_of(loaded, &mut position, term).map(Answer::TypeOf),
            Ask::Decl { name } => Ok(Answer::Decl(decl_info(loaded, &mut position, name))),
            Ask::Search { pattern, limit } => Ok(Answer::Found(search(&position, pattern, *limit))),
        };
        // A position that a fragment left changed without being kept is not the snapshot's any more.
        if position.snapshot != 0 && !position.broken {
            self.position = Some(position);
        }
        answer
    }
}

/// Whether a message is of a computation that was cut off by its budget.
fn is_cutoff(message: &str) -> bool {
    message.contains("(deterministic) timeout") || message.contains("maximum recursion depth has been reached")
}

/// Elaborate and check one command of a fragment.  `commit`: what it declares stays in the kernel's session
/// (for the commands after it); otherwise the kernel only answers.
fn command_of_fragment(
    env: &Arc<shomei_store::env::Env>,
    everything: &View,
    position: &mut Position,
    command: &shomei_elab::front::Command,
    limits: &Limits,
    commit: bool,
) -> (Declared, bool) {
    let started = Instant::now();
    let syntax: Syntax = Some(Arc::new(command.syntax.clone()));
    let kind = {
        let names = position.elab.names();
        let inner = innermost(names, &command.stx);
        let kind = kind_name(names, inner);
        match kind.as_str() {
            "Lean.Parser.Command.declaration" => inner.args().get(1).map(|d| kind_name(names, d)).unwrap_or(kind),
            _ => kind,
        }
    };
    let kind = kind.rsplit('.').next().unwrap_or_default().to_string();
    position.elab.set_step_budget(limits.steps);
    position.checker.set_fuel(limits.kernel_fuel);
    // What the command adds stays only when the kernel takes all of it.
    let before = position.elab.checkpoint();
    let (mark, passing) = (position.checker.mark(), position.passing.len());
    let outcome = position.elab.command(&command.stx, syntax);
    let cut = shomei_elab::lsp::was_cut();
    let mut messages: Vec<String> = outcome.errors.iter().map(|e| first_line(e).to_string()).collect();
    let mut names = Vec::new();
    let mut axioms: Vec<NameId> = Vec::new();
    let status = if cut {
        // What the elaborator said on its way out is about the stop, not about the command.
        messages = vec!["the time the request may take ran out, or the request was cancelled".to_string()];
        Status::Cutoff
    } else if outcome.errors.iter().any(|e| is_cutoff(e)) {
        messages.retain(|m| is_cutoff(m));
        Status::Cutoff
    } else if !outcome.unsupported.is_empty() {
        messages = outcome.unsupported.iter().map(|u| format!("unsupported: {u}")).collect();
        Status::Unsupported
    } else if outcome.errors.iter().any(|e| e.starts_with("command not supported")) {
        // A command the elaborator has nothing for.
        Status::Unsupported
    } else if !outcome.errors.is_empty() {
        Status::Failed
    } else {
        // What the command made, to the kernel.
        let decls = position.elab.declarations(&outcome.consts);
        let mut status = Status::Checked;
        let count = decls.len();
        for (i, (constant, decl)) in outcome.consts.iter().zip(decls).enumerate() {
            // The declarations a command makes before its last (auxiliary ones) are there for the last to
            // mention: the kernel keeps them, at least until the command is over.
            let commit = commit || i + 1 < count;
            names.push(position.elab.display(constant.name));
            let Some(decl) = decl else {
                messages.push(format!("unsupported: the kernel is not given `{}` (a declaration of this kind is not checked here yet)", position.elab.display(constant.name)));
                status = Status::Unsupported;
                continue;
            };
            let verdict = if commit { position.checker.check(everything, &decl) } else { position.checker.check_dry(everything, &decl) };
            match verdict {
                Outcome::Accepted => {
                    let depends = axioms_of_decl(env, everything, &decl, &position.axioms);
                    if depends.iter().any(|a| Some(*a) == env.store.names.find_dotted("sorryAx")) && status == Status::Checked {
                        status = Status::Incomplete;
                    }
                    axioms.extend(depends.iter().copied());
                    if commit {
                        for made in decl.consts() {
                            position.axioms.insert(made.name, depends.clone());
                            position.passing.push(made.name);
                        }
                    }
                }
                Outcome::Rejected(message) => {
                    messages.push(format!("the kernel rejects `{}`: {}", position.elab.display(constant.name), first_line(&message)));
                    status = Status::Failed;
                }
                Outcome::Undecided(message) => {
                    messages.push(format!("the kernel has no verdict on `{}`: {}", position.elab.display(constant.name), first_line(&message)));
                    if status != Status::Failed {
                        status = Status::Undecided;
                    }
                }
                Outcome::Refused(_) => {
                    messages.push(format!("`{}` mentions a constant the kernel does not have", position.elab.display(constant.name)));
                    status = Status::Failed;
                }
            }
        }
        status
    };
    if !matches!(status, Status::Checked | Status::Incomplete) {
        if !outcome.consts.is_empty() {
            position.elab.restore(&before);
        }
        // The declarations of the command that the kernel took before it came to the one it did not.
        if position.passing.len() > passing {
            for name in position.passing.split_off(passing) {
                position.axioms.remove(&name);
            }
            if position.checker.rewind(&mark).is_err() {
                position.broken = true;
            }
        }
    }
    axioms.sort_by_key(|a| env.store.names.display(*a).to_string());
    axioms.dedup();
    let axioms = axioms.iter().map(|a| env.store.names.display(*a).to_string()).collect();
    // Whether the kernel holds something of the command now.
    let held = position.passing.len() > passing;
    (Declared { names, kind, status, origin: "own", axioms, messages, seconds: started.elapsed().as_secs_f64() }, held)
}

/// The axioms a declaration depends on: those of what it mentions, the proofs included.
fn axioms_of_decl(env: &Arc<shomei_store::env::Env>, view: &View, decl: &Decl, own: &FxHashMap<NameId, Vec<NameId>>) -> Vec<NameId> {
    let (mut seen, mut names) = (FxHashSet::default(), Vec::new());
    for e in decl.exprs() {
        mentioned(env, e, &mut seen, &mut names);
    }
    let mut once = FxHashSet::default();
    names.retain(|n| once.insert(*n));
    crate::project::axioms_of(env, view, decl, &names, own)
}

/// The commands that declare something and change nothing else: a fragment of these alone leaves the scope as it
/// was.
fn only_declares(position: &Position, command: &shomei_elab::front::Command) -> bool {
    let names = position.elab.names();
    matches!(kind_name(names, innermost(names, &command.stx)).as_str(), "Lean.Parser.Command.declaration" | "lemma")
}

fn check(loaded: &mut Loaded, position: &mut Position, source: &str, limits: &Limits, keep: Option<u64>, cancel: &Arc<AtomicBool>) -> Result<Checked, String> {
    let started = Instant::now();
    let text = format!("{}{}\n", position.text, source.trim_end());
    let parsed = loaded.session.read(MODULE, &text);
    // The fragment is commands of its own: the command before it ends where it ended, and nothing of the
    // fragment is read as more of that command (a term on the next line can be).
    let before = position.text.len();
    let continued = position.done.checked_sub(1).and_then(|last| parsed.commands.get(last)).is_some_and(|c| last_end(&c.stx).is_some_and(|end| end > before));
    if parsed.commands.len() < position.done || continued {
        return Err("the fragment is read as more of the command before it: it does not begin a command".into());
    }
    let everything = View::everything(loaded.env.module_count());
    let fragment = &parsed.commands[position.done..];
    let saved = position.elab.checkpoint();
    let mark = position.checker.mark();
    shomei_elab::lsp::set_limits(limits.time.map(|t| started + t), Some(cancel.clone()));
    let mut commands = Vec::new();
    // What the reader could not read is no command to elaborate.
    // (The snapshot's own text reads: a fragment that does not is not kept.)
    for note in &parsed.notes {
        if let shomei_elab::front::Note::ParseError { message, .. } = note {
            commands.push(Declared { names: Vec::new(), kind: "syntax".into(), status: Status::Failed, origin: "own", axioms: Vec::new(), messages: vec![first_line(message).to_string()], seconds: 0.0 });
        }
    }
    let unread = !commands.is_empty();
    let mut committed = false;
    for (k, command) in fragment.iter().enumerate() {
        if unread {
            break;
        }
        // The last declaration of a fragment that is not kept is only asked about; the ones before it stay
        // for it to use.
        let commit = keep.is_some() || k + 1 < fragment.len();
        let (declared, held) = command_of_fragment(&loaded.env, &everything, position, command, limits, commit);
        committed |= held;
        commands.push(declared);
    }
    shomei_elab::lsp::set_limits(None, None);
    // A snapshot is its text: what the text gives must not depend on the limits of the request that made it.  A
    // fragment that was cut off, or that the kernel did not decide, is not kept.
    let settled = !unread && commands.iter().all(|c| !matches!(c.status, Status::Cutoff | Status::Undecided));
    match keep {
        Some(id) if settled => {
            position.passing.clear();
            position.snapshot = id;
            position.text = text;
            position.done = parsed.commands.len();
        }
        _ => {
            // Nothing of the fragment stays.  A fragment that changed the scope, or left the kernel elsewhere,
            // costs the worker its place: the snapshot is elaborated again when it is asked for.
            let clean = fragment.iter().all(|c| only_declares(position, c));
            position.elab.restore(&saved);
            for name in std::mem::take(&mut position.passing) {
                position.axioms.remove(&name);
            }
            if committed && position.checker.rewind(&mark).is_err() || !clean {
                position.snapshot = 0;
            }
        }
    }
    Ok(Checked { snapshot: keep.filter(|_| settled), commands, seconds: started.elapsed().as_secs_f64() })
}

/// The tree of a term, read as the value of an `example` after the snapshot's text, and the syntax in force
/// there.
fn term_tree(loaded: &mut Loaded, position: &Position, term: &str) -> Result<(shomei_elab::parse::stx::Stx, shomei_elab::front::macros::Snapshot), String> {
    let text = format!("{}example := ({})\n", position.text, term.replace('\n', " "));
    let parsed = loaded.session.read(MODULE, &text);
    if let Some(shomei_elab::front::Note::ParseError { message, .. }) = parsed.notes.iter().find(|n| matches!(n, shomei_elab::front::Note::ParseError { .. })) {
        return Err(first_line(message).to_string());
    }
    let command = parsed.commands.get(position.done).ok_or("the term does not read as a term")?;
    // declaration: modifiers, `example` optDeclSig declValSimple; declValSimple: `:=` `(` term `)`
    let tree = command.stx.args().get(1).and_then(|e| e.args().get(2)).and_then(|v| v.args().get(1)).and_then(|p| p.args().get(1)).cloned().ok_or("the term does not read as a term")?;
    Ok((tree, command.syntax.clone()))
}

fn type_of(loaded: &mut Loaded, position: &mut Position, term: &str) -> Result<TypeOf, String> {
    let (tree, syntax) = term_tree(loaded, position, term)?;
    let view = |syntax: &shomei_elab::front::macros::Snapshot| -> Syntax { Some(Arc::new(syntax.clone())) };
    let saved = position.elab.checkpoint();
    let (made, outcome) = position.elab.term(&tree, &[], false, view(&syntax));
    let Some(made) = made else {
        position.elab.restore(&saved);
        return Err(outcome.errors.first().or(outcome.unsupported.first()).map_or_else(|| "the term has no type here".to_string(), |e| first_line(e).to_string()));
    };
    let Some(ty) = position.elab.type_of(made) else {
        position.elab.restore(&saved);
        return Err("the term has no type here".into());
    };
    let notations = position.elab.notations(&syntax);
    let readable = position.elab.readable(ty, &notations);
    // The type as text that reads back: the short form when that reads back, else with everything written.
    // Whether a text reads back is seen by reading it: it is read, and what comes out is the type, up to the names
    // of its binders (D24).  A binder whose name the reader takes for a token is written again with the name
    // between `«` and `»`.
    position.elab.set_step_budget(Some(crate::display::READ_BACK_STEPS));
    let mut reparsable: Option<(String, bool)> = None;
    for form in [Form::Short, Form::Plain, Form::Explicit] {
        let mut escaped = FxHashSet::default();
        let found = loop {
            let written = position.elab.written(ty, form, &notations, true, &escaped, crate::display::TEXT_LIMIT);
            if written.too_long {
                break None;
            }
            match term_tree(loaded, position, &written.text) {
                Ok((tree, syntax)) => {
                    let (read, _) = position.elab.term(&tree, &[], true, view(&syntax));
                    let is_theorem = |_: NameId| false;
                    let same = read.is_some_and(|read| read == ty || shomei_store::s2::Comparison::new(&loaded.env.store, &is_theorem).reads_back_closed(ty, read));
                    break Some((written.text, same));
                }
                Err(message) => match shomei_elab::display::unexpected_word(&message) {
                    Some(word) if !escaped.contains(&word) => {
                        escaped.insert(word);
                    }
                    _ => break Some((written.text, false)),
                },
            }
        };
        match found {
            Some((text, true)) => {
                reparsable = Some((text, true));
                break;
            }
            // A text that does not read back is given, unmarked, when there is no other.
            Some(unmarked) if reparsable.is_none() => reparsable = Some(unmarked),
            _ => {}
        }
    }
    let (reparsable, reads_back) = reparsable.unwrap_or_default();
    position.elab.set_step_budget(None);
    // What elaborating the terms left in the environment (auxiliary declarations) is given up.
    position.elab.restore(&saved);
    Ok(TypeOf { readable, reparsable, reads_back })
}

fn decl_info(loaded: &mut Loaded, position: &mut Position, name: &str) -> Option<DeclInfo> {
    let (kind, levels, ty) = position.elab.constant(name)?;
    let parsed = loaded.session.read(MODULE, &position.text);
    let notations = parsed.commands.last().map(|c| position.elab.notations(&c.syntax)).unwrap_or_default();
    Some(DeclInfo { name: name.to_string(), kind, levels, readable: position.elab.readable(ty, &notations) })
}

fn search(position: &Position, pattern: &str, limit: usize) -> Vec<String> {
    position.elab.search(pattern, limit)
}
