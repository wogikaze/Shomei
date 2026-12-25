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
//! A check is first what Shomei elaborates itself.  What it does not support of a fragment is given to the host, when
//! there is one and the request does not say otherwise (`fallback.rs`), and judged by the kernel all the same.
use crate::fallback::{Files, Policy, Side};
use crate::kernel::{Checker, Outcome, mentioned};
use crate::statements::{first_line, innermost, kind_name, last_end};
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::{Value, json};
use shomei_elab::display::Form;
use shomei_elab::driver::{FileElab, ImportOf, Syntax};
use shomei_elab::front::{Session, again::Reading};
use shomei_store::{Decl, NameId, env::View, pack};
use std::io::{BufRead, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::mpsc::{Receiver, Sender, channel};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

/// The name of the file a snapshot's text is read as.
pub(crate) const MODULE: &str = "ShomeiServer.Session";

/// What a check may use.
#[derive(Clone, Debug, Default)]
pub struct Limits {
    /// Thousands of steps of the elaborator for one command (Lean's `maxHeartbeats`); none: Lean's default.
    pub steps: Option<u64>,
    /// Steps of the kernel for one declaration.
    pub kernel_fuel: Option<usize>,
    /// The time one fragment may take.
    pub time: Option<Duration>,
    /// Elaborate every proof from its beginning, whatever is kept of the proofs before.  The result is the same.
    pub apart: bool,
    /// What goes to the host, when the server has one.
    pub fallback: Policy,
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
    /// Where it comes from: Shomei's own elaboration (`own`), or the host's (`fallback`).
    pub origin: &'static str,
    /// Of a declaration of the host's: why it went there, and how long the host took for the fragment.
    pub reason: Option<String>,
    pub host_seconds: Option<f64>,
    /// The statement the host made is not the one Shomei made (S2): the verdict is about the host's.
    pub differs: bool,
    /// What it stands in of the text, in lines from 1.
    pub(crate) lines: (usize, usize),
    /// Of the host's errors: the line of each message, from the first line of the command (0).
    pub error_lines: Vec<usize>,
    /// The axioms the declarations depend on.
    pub axioms: Vec<String>,
    pub messages: Vec<String>,
    /// The terms the kernel was given, in the worker's store: for comparing two checks one worker made.
    pub terms: Vec<shomei_store::ExprId>,
    pub seconds: f64,
}

/// What a check of a fragment found.
#[derive(Clone, Debug)]
pub struct Checked {
    /// The snapshot with the fragment, when it was asked to be kept.
    pub snapshot: Option<u64>,
    pub commands: Vec<Declared>,
    /// How many tactics were taken from the states kept of proofs before, and how many were run.
    pub steps: (usize, usize),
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

pub(crate) struct SnapshotData {
    pack: PathBuf,
    /// The imports, then every fragment kept so far.
    text: String,
    /// The commands of the text that are the host's: the line each begins on, and what the host made of the text.
    adopted: Vec<(usize, Files)>,
    /// The lines of the commands of the text that are in error: they declare nothing here, and the host is given the
    /// text without them, which it would have nothing to say of otherwise.
    failed: Vec<(usize, usize)>,
}

/// How many states of proofs a worker keeps for the proofs that begin alike.
const KEPT_STATES: usize = 2000;

/// How many proofs a worker is remembered to have states of.
const REMEMBERED: usize = 32;

pub(crate) enum Ask {
    /// The goals after the last tactic of the proof `source`; `last` is where that tactic begins.
    Look { source: String, last: usize, reparsable: bool, limits: Limits, cancel: Arc<AtomicBool> },
    /// Where the proof of `source` ends in a `sorry` that a tactic may stand for.
    Open { source: String },
    /// What the kernel says of the host's declarations for the commands of the fragment that begin on the lines
    /// `wanted` of the text.
    Judge { text: String, files: Files, wanted: Vec<usize>, limits: Limits },
    Check { source: String, limits: Limits, keep: Option<u64>, cancel: Arc<AtomicBool> },
    TypeOf { term: String },
    Decl { name: String },
    Search { pattern: String, limit: usize },
}

pub(crate) enum Answer {
    Checked(Checked),
    Judged(Vec<Judged>),
    Looked(crate::proofs::Looked),
    Opened(crate::proofs::Opened),
    TypeOf(TypeOf),
    Decl(Option<DeclInfo>),
    Found(Vec<String>),
}

/// What the kernel said of what the host made of a command.
#[derive(Clone, Debug)]
pub(crate) struct Judged {
    line: usize,
    names: Vec<String>,
    status: Status,
    axioms: Vec<String>,
    messages: Vec<String>,
    terms: Vec<shomei_store::ExprId>,
    differs: bool,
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
    /// The proofs it has worked on last: it may have states of them.
    recent: Mutex<std::collections::VecDeque<u64>>,
}

/// The server: its snapshots and its workers.
pub struct Server {
    snapshots: Mutex<FxHashMap<u64, Arc<SnapshotData>>>,
    /// The states of proofs, by their numbers.
    pub(crate) proofs: Mutex<FxHashMap<u64, Arc<crate::proofs::ProofState>>>,
    next: AtomicU64,
    workers: Vec<WorkerHandle>,
    /// The checks in progress, by the request that asked for them, to cancel.
    running: Mutex<FxHashMap<String, Arc<AtomicBool>>>,
    /// The pack `env/open` opens when the request names none.
    pack: Option<PathBuf>,
    host: std::sync::OnceLock<Side>,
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
                WorkerHandle { jobs, at, waiting, recent: Mutex::default() }
            })
            .collect();
        Arc::new(Server { snapshots: Mutex::new(FxHashMap::default()), proofs: Mutex::default(), next: AtomicU64::new(1), workers: handles, running: Mutex::new(FxHashMap::default()), pack, host: std::sync::OnceLock::new() })
    }

    /// Give the server a host for what Shomei does not support.  A server has one host for good.
    pub fn set_host(&self, side: Side) -> bool {
        self.host.set(side).is_ok()
    }

    pub(crate) fn fresh(&self) -> u64 {
        self.next.fetch_add(1, Ordering::Relaxed)
    }

    /// `env/open`: a snapshot of the pack at `pack` with the modules `imports` imported.
    pub fn open(&self, pack: &Path, imports: &[String]) -> Result<u64, String> {
        if !pack.is_file() {
            return Err(format!("{}: no such pack (`shomei env build` makes the pack of a project)", pack.display()));
        }
        let text: String = imports.iter().map(|m| format!("import {m}\n")).collect();
        let id = self.fresh();
        self.snapshots.lock().unwrap().insert(id, Arc::new(SnapshotData { pack: pack.to_path_buf(), text, adopted: Vec::new(), failed: Vec::new() }));
        Ok(id)
    }

    /// `snapshot/release`.
    pub fn release(&self, snapshot: u64) -> bool {
        self.snapshots.lock().unwrap().remove(&snapshot).is_some()
    }

    pub(crate) fn data(&self, snapshot: u64) -> Result<Arc<SnapshotData>, String> {
        self.snapshots.lock().unwrap().get(&snapshot).cloned().ok_or_else(|| format!("no snapshot {snapshot}"))
    }

    /// Give a job to a worker: of those with the fewest jobs one that has worked on the same proof (`about`), else one
    /// that is at the snapshot, else any.
    pub(crate) fn send(&self, snapshot: u64, data: Arc<SnapshotData>, about: Option<u64>, ask: Ask) -> Result<Receiver<Result<Answer, String>>, String> {
        let load = |w: &WorkerHandle| w.waiting.load(Ordering::Relaxed);
        let least = self.workers.iter().map(load).min().unwrap_or(0);
        let idle = || self.workers.iter().filter(|w| load(w) == least);
        let chosen = about
            .and_then(|about| idle().find(|w| w.recent.lock().unwrap().contains(&about)))
            .or_else(|| idle().find(|w| w.at.load(Ordering::Relaxed) == snapshot))
            .or_else(|| self.workers.iter().min_by_key(|w| load(w)))
            .expect("a server has a worker");
        if let Some(about) = about {
            let mut recent = chosen.recent.lock().unwrap();
            recent.retain(|&a| a != about);
            recent.push_back(about);
            if recent.len() > REMEMBERED {
                recent.pop_front();
            }
        }
        let (reply, answer) = channel();
        chosen.waiting.fetch_add(1, Ordering::Relaxed);
        chosen.jobs.send(Job { snapshot, data, ask, reply }).map_err(|_| "a worker is gone".to_string())?;
        Ok(answer)
    }

    /// `f` with a flag that a request to cancel `request` raises.
    pub(crate) fn cancellable<T>(&self, request: Option<&str>, f: impl FnOnce(Arc<AtomicBool>) -> T) -> T {
        let cancel = Arc::new(AtomicBool::new(false));
        if let Some(request) = request {
            self.running.lock().unwrap().insert(request.to_string(), cancel.clone());
        }
        let result = f(cancel);
        if let Some(request) = request {
            self.running.lock().unwrap().remove(request);
        }
        result
    }

    pub(crate) fn wait(answer: Receiver<Result<Answer, String>>) -> Result<Answer, String> {
        answer.recv().map_err(|_| "a worker stopped without an answer".to_string())?
    }

    /// `check`: the fragment `source` on `snapshot`.  With `keep`, the snapshot with the fragment is made.
    pub fn check(&self, snapshot: u64, source: &str, limits: &Limits, keep: bool) -> Result<Checked, String> {
        self.check_as(None, snapshot, source, limits, keep)
    }

    pub(crate) fn check_as(&self, request: Option<&str>, snapshot: u64, source: &str, limits: &Limits, keep: bool) -> Result<Checked, String> {
        self.check_on(request, snapshot, self.data(snapshot)?, source, limits, keep)
    }

    /// A check on a snapshot whose data are at hand (it may have been released).
    pub(crate) fn check_on(&self, request: Option<&str>, snapshot: u64, data: Arc<SnapshotData>, source: &str, limits: &Limits, keep: bool) -> Result<Checked, String> {
        let own = self.check_own(request, snapshot, data.clone(), source, limits, keep)?;
        Ok(self.settle(snapshot, data, source, limits, keep, own))
    }

    /// Whether something of what was found goes to the host.  What ran out of its budget does not: a request that
    /// gives little time wants its answer soon.
    fn goes_to_host(&self, command: &Declared, limits: &Limits) -> bool {
        self.host.get().is_some()
            && command.origin == "own"
            && match limits.fallback {
                Policy::None => false,
                Policy::Unsupported => command.status == Status::Unsupported,
                Policy::All => matches!(command.status, Status::Unsupported | Status::Failed),
            }
            && command.kind != "syntax"
    }

    /// `own` with what Shomei could not do itself done by the host, and judged by the kernel.
    fn settle(&self, snapshot: u64, data: Arc<SnapshotData>, source: &str, limits: &Limits, keep: bool, mut own: Checked) -> Checked {
        let Some(side) = self.host.get() else { return own };
        let mut wanted: Vec<usize> = (0..own.commands.len()).filter(|&i| self.goes_to_host(&own.commands[i], limits)).collect();
        if wanted.is_empty() {
            return own;
        }
        let started = Instant::now();
        let whole = format!("{}{}\n", data.text, source.trim_end());
        let mut text = data.failed.iter().fold(for_the_host(&whole, &own.commands), |text, &lines| without_lines(&text, lines));
        let mut found_files = None;
        for &i in &wanted {
            own.commands[i].reason = own.commands[i].messages.first().cloned();
        }
        // A command the host has an error for is in error; the others are asked about once more without it.
        for _ in 0..4 {
            let answer = match side.ask(&text) {
                Ok(answer) => answer,
                Err(message) => {
                    for &i in &wanted {
                        own.commands[i].messages.push(format!("the host gave no answer: {}", first_line(&message)));
                    }
                    break;
                }
            };
            for &i in &wanted {
                let command = &mut own.commands[i];
                command.host_seconds = Some(command.host_seconds.unwrap_or(0.0) + answer.seconds);
            }
            if let Some(files) = &answer.files {
                found_files = Some(files.clone());
                let lines = wanted.iter().map(|&i| own.commands[i].lines.0).collect();
                let ask = Ask::Judge { text: whole.clone(), files: files.clone(), wanted: lines, limits: limits.clone() };
                match self.send(snapshot, data.clone(), Some(proof_of(snapshot, source)), ask).and_then(Self::wait) {
                    Ok(Answer::Judged(judged)) => {
                        for judged in judged {
                            let Some(command) = own.commands.iter_mut().find(|c| c.lines.0 == judged.line) else { continue };
                            command.origin = "fallback";
                            command.status = judged.status;
                            command.names = judged.names;
                            command.axioms = judged.axioms;
                            command.messages = judged.messages;
                            command.terms = judged.terms;
                            command.differs = judged.differs;
                        }
                    }
                    Ok(_) => {}
                    Err(message) => own.commands[wanted[0]].messages.push(message),
                }
                break;
            }
            let mut in_error: Vec<usize> = Vec::new();
            for (line, message) in &answer.errors {
                let Some(i) = own.commands.iter().rposition(|c| c.lines.0 <= *line) else { continue };
                if wanted.contains(&i) {
                    let command = &mut own.commands[i];
                    if command.origin == "own" {
                        command.messages.clear();
                    }
                    (command.origin, command.status) = ("fallback", Status::Failed);
                    command.messages.push(first_line(message).to_string());
                    command.error_lines.push(line - command.lines.0);
                }
                if !in_error.contains(&i) {
                    in_error.push(i);
                }
            }
            wanted.retain(|i| !in_error.contains(i));
            if wanted.is_empty() || in_error.is_empty() {
                break;
            }
            for i in in_error {
                text = without_lines(&text, own.commands[i].lines);
            }
        }
        // The snapshot with the fragment has the host's declarations where Shomei has none.
        if keep {
            if let Some(id) = own.snapshot.take() {
                self.release(id);
            }
            let settled = own.commands.iter().all(|c| !matches!(c.status, Status::Cutoff | Status::Undecided)) && own.commands.iter().all(|c| c.kind != "syntax");
            if settled {
                let mut adopted = data.adopted.clone();
                if let Some(files) = found_files {
                    adopted.extend(own.commands.iter().filter(|c| c.origin == "fallback" && matches!(c.status, Status::Checked | Status::Incomplete)).map(|c| (c.lines.0, files.clone())));
                }
                let id = self.fresh();
                self.snapshots.lock().unwrap().insert(id, Arc::new(SnapshotData { pack: data.pack.clone(), text: whole, adopted, failed: failed_after(&data, &own) }));
                own.snapshot = Some(id);
            }
        }
        own.seconds += started.elapsed().as_secs_f64();
        own
    }

    fn check_own(&self, request: Option<&str>, snapshot: u64, data: Arc<SnapshotData>, source: &str, limits: &Limits, keep: bool) -> Result<Checked, String> {
        let kept = keep.then(|| self.fresh());
        if let Some(id) = kept {
            let text = format!("{}{}\n", data.text, source.trim_end());
            self.snapshots.lock().unwrap().insert(id, Arc::new(SnapshotData { pack: data.pack.clone(), text, adopted: data.adopted.clone(), failed: data.failed.clone() }));
        }
        let answer = self.cancellable(request, |cancel| self.send(snapshot, data.clone(), Some(proof_of(snapshot, source)), Ask::Check { source: source.to_string(), limits: limits.clone(), keep: kept, cancel }).and_then(Self::wait));
        let checked = match answer {
            Ok(Answer::Checked(checked)) => Ok(checked),
            Ok(_) => Err("a worker answered another question".to_string()),
            Err(e) => Err(e),
        };
        if let Some(id) = kept
            && let Ok(checked) = &checked
            && let Some(made) = self.snapshots.lock().unwrap().get_mut(&id)
        {
            *made = Arc::new(SnapshotData { pack: made.pack.clone(), text: made.text.clone(), adopted: made.adopted.clone(), failed: failed_after(&data, checked) });
        }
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
        let own = self.check_batch_own(request, snapshot, sources, limits)?;
        let data = self.data(snapshot)?;
        Ok(self.settle_all(snapshot, &data, sources, limits, own, &|_, _| {}))
    }

    /// Each of `own` settled ([`Server::settle`]), side by side; `each` is told of the ones the host had a part in.
    fn settle_all(&self, snapshot: u64, data: &Arc<SnapshotData>, sources: &[String], limits: &Limits, own: Vec<Checked>, each: &(dyn Fn(usize, &Checked) + Sync)) -> Vec<Checked> {
        std::thread::scope(|scope| {
            let settling: Vec<_> = own
                .into_iter()
                .zip(sources)
                .enumerate()
                .map(|(i, (own, source))| {
                    if !own.commands.iter().any(|c| self.goes_to_host(c, limits)) {
                        return Err(own);
                    }
                    Ok(scope.spawn(move || {
                        let settled = self.settle(snapshot, data.clone(), source, limits, false, own);
                        each(i, &settled);
                        settled
                    }))
                })
                .collect();
            settling.into_iter().map(|s| s.map_or_else(|own| own, |thread| thread.join().expect("asking the host does not panic"))).collect()
        })
    }

    fn check_batch_own(&self, request: Option<&str>, snapshot: u64, sources: &[String], limits: &Limits) -> Result<Vec<Checked>, String> {
        let data = self.data(snapshot)?;
        self.cancellable(request, |cancel| {
            let waiting: Vec<_> = sources
                .iter()
                .map(|source| self.send(snapshot, data.clone(), Some(proof_of(snapshot, source)), Ask::Check { source: source.clone(), limits: limits.clone(), keep: None, cancel: cancel.clone() }))
                .collect();
            waiting
                .into_iter()
                .map(|answer| match answer.and_then(Self::wait)? {
                    Answer::Checked(checked) => Ok(checked),
                    _ => Err("a worker answered another question".into()),
                })
                .collect()
        })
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
        match Self::wait(self.send(snapshot, self.data(snapshot)?, None, Ask::TypeOf { term: term.to_string() })?)? {
            Answer::TypeOf(found) => Ok(found),
            _ => Err("a worker answered another question".into()),
        }
    }

    /// `query/decl`: the declaration named `name` on `snapshot`.
    pub fn query_decl(&self, snapshot: u64, name: &str) -> Result<Option<DeclInfo>, String> {
        match Self::wait(self.send(snapshot, self.data(snapshot)?, None, Ask::Decl { name: name.to_string() })?)? {
            Answer::Decl(found) => Ok(found),
            _ => Err("a worker answered another question".into()),
        }
    }

    /// `query/search`: the declarations of `snapshot` whose names have `pattern` in them, at most `limit`.
    pub fn query_search(&self, snapshot: u64, pattern: &str, limit: usize) -> Result<Vec<String>, String> {
        match Self::wait(self.send(snapshot, self.data(snapshot)?, None, Ask::Search { pattern: pattern.to_string(), limit })?)? {
            Answer::Found(found) => Ok(found),
            _ => Err("a worker answered another question".into()),
        }
    }

    // JSON-RPC.

    /// Answer one request of JSON-RPC 2.0; none for a notification.
    pub fn handle(&self, request: &Value) -> Option<Value> {
        self.handle_telling(request, None)
    }

    /// What is asked of the host settles later: the answer says `pending` of it, and `tell` is given a notification
    /// `check/settled` with the request's id when it is known.  Without `tell`, or with `wait`, the answer waits.
    fn handle_telling(&self, request: &Value, tell: Option<&(dyn Fn(Value) + Sync)>) -> Option<Value> {
        let id = request.get("id").cloned();
        let method = request.get("method").and_then(Value::as_str).unwrap_or_default();
        let params = request.get("params").cloned().unwrap_or(Value::Null);
        let text = |key: &str| params.get(key).and_then(Value::as_str).map(str::to_string);
        let number = |key: &str| params.get(key).and_then(Value::as_u64);
        let snapshot = || number("snapshot").ok_or_else(|| "`snapshot` is missing".to_string());
        let limits = || {
            let of = params.get("limits");
            let field = |key: &str| of.and_then(|l| l.get(key)).and_then(Value::as_u64);
            Limits { steps: field("steps"), kernel_fuel: field("kernelSteps").map(|n| n as usize), time: field("milliseconds").map(Duration::from_millis), apart: of.and_then(|l| l.get("apart")).and_then(Value::as_bool).unwrap_or(false), fallback: Policy::default() }
        };
        let limits = || -> Result<Limits, String> {
            let policy = match params.get("fallback").and_then(Value::as_str) {
                None => Policy::default(),
                Some(name) => Policy::from_name(name).ok_or_else(|| format!("`fallback` is `none`, `unsupported` or `all`, not `{name}`"))?,
            };
            Ok(Limits { fallback: policy, ..limits() })
        };
        let tell = tell.filter(|_| !params.get("wait").and_then(Value::as_bool).unwrap_or(false));
        let settled = |index: Option<usize>, checked: &Checked| json!({ "jsonrpc": "2.0", "method": "check/settled", "params": { "id": id, "index": index, "result": checked_json(checked) } });
        let request_key = id.as_ref().map(Value::to_string);
        let result: Result<Value, String> = match method {
            "initialize" => Ok(json!({
                "shomei": env!("CARGO_PKG_VERSION"),
                "lean": shomei_host::toolchain::LEAN_VERSION,
                "kernel": format!("shomei-aitp {}", shomei_aitp::VERSION),
                // Without a host, what Shomei does not support is reported as unsupported.
                "host": self.host.get().map(Side::name),
                "workers": self.workers.len(),
                "methods": ["initialize", "env/open", "snapshot/release", "cancel", "check", "check/batch", "proof/start", "proof/tactic", "proof/tactic/batch", "proof/finish", "proof/release", "query/type", "query/decl", "query/search"],
                "fallback": if self.host.get().is_some() { Policy::NAMES.to_vec() } else { vec!["none"] },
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
                let (snapshot, limits) = (snapshot()?, limits()?);
                let data = self.data(snapshot)?;
                let own = self.check_own(request_key.as_deref(), snapshot, data.clone(), &source, &limits, keep)?;
                if let Some(tell) = tell
                    && let Some(id) = &id
                    && own.commands.iter().any(|c| self.goes_to_host(c, &limits))
                {
                    // The snapshot, when one is to be kept, comes with the notification.
                    tell(json!({ "jsonrpc": "2.0", "id": id, "result": self.pending_json(&own, &limits) }));
                    tell(settled(None, &self.settle(snapshot, data, &source, &limits, keep, own)));
                    return Ok(Value::Null);
                }
                Ok(checked_json(&self.settle(snapshot, data, &source, &limits, keep, own)))
            })(),
            "check/batch" => (|| {
                let sources: Vec<String> = params.get("sources").and_then(Value::as_array).map(|a| a.iter().filter_map(Value::as_str).map(str::to_string).collect()).ok_or_else(|| "`sources` is missing".to_string())?;
                let (snapshot, limits) = (snapshot()?, limits()?);
                let data = self.data(snapshot)?;
                let own = self.check_batch_own(request_key.as_deref(), snapshot, &sources, &limits)?;
                if let Some(tell) = tell
                    && let Some(id) = &id
                    && own.iter().flat_map(|c| &c.commands).any(|c| self.goes_to_host(c, &limits))
                {
                    let results: Vec<Value> = own.iter().map(|c| if c.commands.iter().any(|c| self.goes_to_host(c, &limits)) { self.pending_json(c, &limits) } else { checked_json(c) }).collect();
                    tell(json!({ "jsonrpc": "2.0", "id": id, "result": { "results": results } }));
                    self.settle_all(snapshot, &data, &sources, &limits, own, &|i, checked| tell(settled(Some(i), checked)));
                    return Ok(Value::Null);
                }
                let checked = self.settle_all(snapshot, &data, &sources, &limits, own, &|_, _| {});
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
            _ if method.starts_with("proof/") => limits().and_then(|limits| self.handle_proof(method, &params, request_key.as_deref(), &limits)),
            other => Err(format!("no method `{other}`")),
        };
        let id = id.clone()?;
        Some(match result {
            // The answer went out already.
            Ok(Value::Null) if tell.is_some() && matches!(method, "check" | "check/batch") => return None,
            Ok(result) => json!({ "jsonrpc": "2.0", "id": id, "result": result }),
            Err(message) => {
                let code = if method.is_empty() || message.starts_with("no method") { -32601 } else { -32000 };
                json!({ "jsonrpc": "2.0", "id": id, "error": { "code": code, "message": message } })
            }
        })
    }

    /// `own` as it is before the host has answered: what goes there is `pending`.
    fn pending_json(&self, own: &Checked, limits: &Limits) -> Value {
        let mut out = checked_json(own);
        (out["status"], out["snapshot"]) = ("pending".into(), Value::Null);
        for (i, command) in own.commands.iter().enumerate() {
            if self.goes_to_host(command, limits) {
                out["declarations"][i]["status"] = "pending".into();
            }
        }
        out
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
            let about_session = matches!(request.as_ref().ok().and_then(|r| r.get("method")).and_then(Value::as_str), Some("initialize" | "env/open" | "snapshot/release" | "proof/release" | "cancel"));
            let answer = move || {
                let tell = |message: Value| {
                    let mut out = output.lock().unwrap();
                    let _ = writeln!(out, "{message}");
                    let _ = out.flush();
                };
                let answer = match request {
                    Ok(request) => server.handle_telling(&request, Some(&tell)),
                    Err(e) => Some(json!({ "jsonrpc": "2.0", "id": Value::Null, "error": { "code": -32700, "message": e.to_string() } })),
                };
                if let Some(answer) = answer {
                    tell(answer);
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

pub(crate) fn checked_json(checked: &Checked) -> Value {
    json!({
        "snapshot": checked.snapshot,
        "status": checked.status().name(),
        "seconds": checked.seconds,
        "declarations": checked.commands.iter().map(|c| json!({
            "names": c.names,
            "kind": c.kind,
            "status": c.status.name(),
            "origin": c.origin,
            "reason": c.reason,
            "hostSeconds": c.host_seconds,
            "differs": c.differs,
            "axioms": c.axioms,
            "messages": c.messages,
            "seconds": c.seconds,
        })).collect::<Vec<_>>(),
    })
}

/// What a worker has open of a pack.
pub(crate) struct Loaded {
    pub(crate) env: Arc<shomei_store::env::Env>,
    pub(crate) info: shomei_elab::info::Info,
    pub(crate) session: Session,
}

impl Loaded {
    pub(crate) fn open(path: &Path) -> Result<Loaded, String> {
        if !path.is_file() {
            return Err(format!("{}: no such pack", path.display()));
        }
        // Nobody makes the pack while it is opened with the data beside it.
        let (opened, info) = crate::elab_data::reading(path, || {
            let opened = pack::open(path).map_err(|e| shomei_host::HostError(format!("{}: {e}", path.display())))?;
            let info = crate::elab_data::open(path, &opened.info)?;
            Ok((opened, info))
        })
        .map_err(|e| e.0)?;
        crate::catalog::enforce(&opened.env, path, false);
        let pack::Pack { env, parser, macros, .. } = opened;
        let env = Arc::new(env);
        let session = Session::of_pack(env.clone(), parser.as_slice(), macros.as_slice())?;
        Ok(Loaded { env, info, session })
    }
}

/// A worker at a snapshot: the elaborator and the kernel after the snapshot's text.
pub(crate) struct Position {
    pub(crate) snapshot: u64,
    pack: PathBuf,
    pub(crate) text: String,
    /// The lines of its commands that are the host's.
    pub(crate) adopted: Vec<usize>,
    /// The text as read.
    pub(crate) reading: Reading,
    pub(crate) elab: FileElab,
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
            self.packs.insert(pack.to_path_buf(), Loaded::open(pack)?);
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
        let reading = loaded.session.read_again(MODULE, &data.text, None);
        if let Some((_, message)) = reading.parse_errors(0).first() {
            return Err(format!("the snapshot's text does not read: {}", first_line(message)));
        }
        let imports: Vec<ImportOf> = reading.imports().iter().map(|i| ImportOf { module: i.module.clone(), public: i.exported, all: i.all, meta: false }).collect();
        // A file that is not a `prelude` imports `Init`.
        let mut imports = imports;
        if !imports.iter().any(|i| i.module == "Init") && loaded.env.store.names.find_dotted("Init").is_some_and(|n| loaded.env.module_index(n).is_some()) {
            imports.insert(0, ImportOf { module: "Init".into(), public: true, all: false, meta: false });
        }
        let mut elab = FileElab::new(loaded.env.clone(), loaded.info.clone(), MODULE, reading.is_module(), &imports, &data.text, &[])?;
        elab.keep_steps(KEPT_STATES);
        let checker = Checker::new(loaded.env.clone())?;
        let mut position = Position { snapshot, pack: data.pack.clone(), text: data.text.clone(), adopted: data.adopted.iter().map(|(line, _)| *line).collect(), reading: reading.clone(), elab, checker, axioms: FxHashMap::default(), passing: Vec::new(), broken: false };
        // The fragments kept before: elaborated again, kept again.
        let everything = View::everything(loaded.env.module_count());
        for (i, (command, _)) in reading.commands().iter().enumerate() {
            position.elab.enter_place(0);
            let line = line_of(&data.text, reading.range(i).start);
            if let Some((_, files)) = data.adopted.iter().find(|(l, _)| *l == line) {
                let next = reading.commands().get(i + 1).map_or(usize::MAX, |_| line_of(&data.text, reading.range(i + 1).start));
                adopt_host(&loaded.env, &everything, &mut position, &command.command.stx, files, line..next)?;
                continue;
            }
            let _ = command_of_fragment(&loaded.env, &everything, &mut position, &command.command, &Limits::default(), true);
        }
        position.passing.clear();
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
            Ask::Judge { text, files, wanted, limits } => judge_host(loaded, &mut position, text, files, wanted, limits).map(Answer::Judged),
            Ask::Look { source, last, reparsable, limits, cancel } => crate::proofs::look(loaded, &mut position, source, *last, *reparsable, limits, cancel).map(Answer::Looked),
            Ask::Open { source } => crate::proofs::open(loaded, &position, source).map(Answer::Opened),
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
pub(crate) fn is_cutoff(message: &str) -> bool {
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
    let mut terms = Vec::new();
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
            terms.extend(decl.exprs());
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
    (Declared { names, kind, status, origin: "own", reason: None, host_seconds: None, differs: false, error_lines: Vec::new(), lines: (0, 0), axioms, messages, terms, seconds: started.elapsed().as_secs_f64() }, held)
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

/// Which proof a source is about, for giving it to a worker that has states of it: what is before the proof.
pub(crate) fn proof_of(snapshot: u64, source: &str) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut hasher = rustc_hash::FxHasher::default();
    let statement = source.find(":= by").map_or(source, |at| &source[..at]);
    (snapshot, statement.trim_end()).hash(&mut hasher);
    hasher.finish()
}

/// The environment that the text `before` gives under `limits`, as a number: never 0, which stands for one that is
/// not told apart.  `adopted`: the lines of the commands of the text that are the host's.
pub(crate) fn place(adopted: &[usize], before: &str, limits: &Limits) -> u64 {
    use sha2::Digest;
    let mut hash = sha2::Sha256::new();
    hash.update(format!("{:?} {:?} {adopted:?}\n", limits.steps, limits.kernel_fuel));
    hash.update(before);
    u64::from_le_bytes(hash.finalize()[..8].try_into().expect("eight bytes")).max(1)
}

/// The text of the position with `source` after it, as read.  An error when the source does not begin a command.
pub(crate) fn read_fragment(loaded: &mut Loaded, position: &Position, source: &str) -> Result<(String, Reading), String> {
    let text = format!("{}{}\n", position.text, source.trim_end());
    let reading = loaded.session.read_again(MODULE, &text, Some(&position.reading));
    // The fragment is commands of its own: the command before it ends where it ended, and nothing of the
    // fragment is read as more of that command (a term on the next line can be).
    let (before, done) = (position.text.len(), position.reading.commands().len());
    let continued = done.checked_sub(1).and_then(|last| reading.commands().get(last)).is_some_and(|(c, _)| last_end(&c.command.stx).is_some_and(|end| end > before));
    if reading.commands().len() < done || continued {
        return Err("the fragment is read as more of the command before it: it does not begin a command".into());
    }
    Ok((text, reading))
}

fn check(loaded: &mut Loaded, position: &mut Position, source: &str, limits: &Limits, keep: Option<u64>, cancel: &Arc<AtomicBool>) -> Result<Checked, String> {
    let started = Instant::now();
    let (text, reading) = read_fragment(loaded, position, source)?;
    let done = position.reading.commands().len();
    let everything = View::everything(loaded.env.module_count());
    let fragment: Vec<_> = reading.commands()[done..].iter().map(|(command, _)| command.clone()).collect();
    let saved = position.elab.checkpoint();
    let mark = position.checker.mark();
    shomei_elab::lsp::set_limits(limits.time.map(|t| started + t), Some(cancel.clone()));
    let mut commands = Vec::new();
    // What the reader could not read is no command to elaborate.
    // (The snapshot's own text reads: a fragment that does not is not kept.)
    for (_, message) in reading.parse_errors(done) {
        commands.push(Declared { names: Vec::new(), kind: "syntax".into(), status: Status::Failed, origin: "own", reason: None, host_seconds: None, differs: false, error_lines: Vec::new(), lines: (0, 0), axioms: Vec::new(), messages: vec![first_line(&message).to_string()], terms: Vec::new(), seconds: 0.0 });
    }
    let unread = !commands.is_empty();
    let (mut committed, mut taken) = (false, (0, 0));
    let defaults = Limits::default();
    for (k, command) in fragment.iter().enumerate() {
        if unread {
            break;
        }
        // The last declaration of a fragment that is not kept is only asked about; the ones before it stay
        // for it to use.
        let commit = keep.is_some() || k + 1 < fragment.len();
        // The states of proofs kept are of the environment here, which the text before the command and the limits it
        // was elaborated under give, unless a clock or a cancellation had a say in it.
        let timed = commands.iter().any(|c: &Declared| c.status == Status::Cutoff);
        let under = if k == 0 { &defaults } else { limits };
        position.elab.enter_place(if timed || limits.apart { 0 } else { place(&position.adopted, &text[..reading.range(done + k).start], under) });
        let (declared, held) = command_of_fragment(&loaded.env, &everything, position, &command.command, limits, commit);
        let steps = position.elab.steps();
        (taken.0, taken.1) = (taken.0 + steps.0, taken.1 + steps.1);
        committed |= held;
        let range = reading.range(done + k);
        let last = last_end(&command.command.stx).unwrap_or(range.start);
        commands.push(Declared { lines: (line_of(&text, range.start), line_of(&text, last)), ..declared });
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
            position.reading = reading;
        }
        _ => {
            // Nothing of the fragment stays.  A fragment that changed the scope, or left the kernel elsewhere,
            // costs the worker its place: the snapshot is elaborated again when it is asked for.
            let clean = fragment.iter().all(|c| only_declares(position, &c.command));
            position.elab.restore(&saved);
            for name in std::mem::take(&mut position.passing) {
                position.axioms.remove(&name);
            }
            if committed && position.checker.rewind(&mark).is_err() || !clean {
                position.snapshot = 0;
            }
        }
    }
    Ok(Checked { snapshot: keep.filter(|_| settled), commands, steps: taken, seconds: started.elapsed().as_secs_f64() })
}

/// The line of the byte `at`, from 1.
fn line_of(text: &str, at: usize) -> usize {
    1 + text.as_bytes()[..at.min(text.len())].iter().filter(|b| **b == b'\n').count()
}

/// The lines in error of the text of `data` with the fragment that `checked` is about.
fn failed_after(data: &SnapshotData, checked: &Checked) -> Vec<(usize, usize)> {
    data.failed.iter().copied().chain(checked.commands.iter().filter(|c| c.status == Status::Failed).map(|c| c.lines)).collect()
}

/// `text` with the lines from the first to the second of `lines` left empty.
fn without_lines(text: &str, lines: (usize, usize)) -> String {
    let kept: Vec<&str> = text.split('\n').enumerate().map(|(i, line)| if (lines.0..=lines.1).contains(&(i + 1)) { "" } else { line }).collect();
    kept.join("\n")
}

/// The text as the host is given it: an `example` leaves nothing in the module the host writes, so that it is given
/// as a theorem.  (One that gives data instead of a proof is an error there, and stays unsupported.)
fn for_the_host(text: &str, commands: &[Declared]) -> String {
    let mut lines: Vec<String> = text.split('\n').map(str::to_string).collect();
    for (i, command) in commands.iter().enumerate() {
        if command.kind == "example"
            && let Some(line) = lines.get_mut(command.lines.0 - 1)
            && let Some(at) = line.find("example")
        {
            line.replace_range(at..at + "example".len(), &format!("theorem _root_.{MODULE}.example_{i}"));
        }
    }
    lines.join("\n")
}

/// The host's declarations with the line each stands on by its record, in the order the host wrote them, and the
/// records.  One without a place of its own belongs to the one that comes after it, which it was made for.
fn host_decls(env: &Arc<shomei_store::env::Env>, elab: &mut FileElab, files: &Files) -> Result<(Vec<(usize, Decl)>, Vec<shomei_elab::record::Record>), String> {
    use shomei_elab::record::Record;
    let mut decls: Vec<Decl> = Vec::new();
    shomei_host::read::read_decls(&env.store, &files.decls, |_, decl| {
        decls.push(decl);
        Ok(())
    })
    .map_err(|e| e.0)?;
    let bytes = std::fs::read(&files.records).map_err(|e| format!("{}: {e}", files.records.display()))?;
    let records = shomei_elab::driver::read_records(&mut elab.store().names, &bytes)?;
    let line: FxHashMap<NameId, usize> = records.iter().filter_map(|r| if let Record::DeclRanges { name, range, .. } = r { Some((name.id(), range[0] as usize)) } else { None }).collect();
    let own: Vec<Option<usize>> = decls.iter().map(|d| d.consts().iter().find_map(|c| line.get(&c.name).copied())).collect();
    let mut placed = Vec::with_capacity(decls.len());
    for (i, decl) in decls.into_iter().enumerate() {
        let at = own[i].or_else(|| own[i..].iter().flatten().next().copied()).or_else(|| own[..i].iter().rev().flatten().next().copied()).unwrap_or(0);
        placed.push((at, decl));
    }
    Ok((placed, records))
}

/// What the kernel says of the host's declarations for the commands on the lines `wanted`.  The declarations of the
/// fragment before them go to it too; nothing stays.
fn judge_host(loaded: &mut Loaded, position: &mut Position, text: &str, files: &Files, wanted: &[usize], limits: &Limits) -> Result<Vec<Judged>, String> {
    let env = loaded.env.clone();
    let everything = View::everything(env.module_count());
    let (decls, _) = host_decls(&env, &mut position.elab, files)?;
    let source = &text[position.text.len()..];
    let (_, reading) = read_fragment(loaded, position, source)?;
    let done = position.reading.commands().len();
    let begins: Vec<usize> = (done..reading.commands().len()).map(|i| line_of(text, reading.range(i).start)).collect();
    let command_of = |line: usize| begins.iter().rev().find(|&&b| b <= line).copied();
    // The statement as Shomei makes it, where it can: of the first command, which stands on the snapshot itself.
    let mut stated: FxHashMap<NameId, shomei_store::ExprId> = FxHashMap::default();
    if let Some((first, _)) = reading.commands().get(done)
        && let Some(stub) = crate::statements::without_proof(position.elab.names(), &first.command.stx)
    {
        let saved = position.elab.checkpoint();
        let (made, outcome) = position.elab.statement(&stub, Some(Arc::new(first.command.syntax.clone())), false);
        position.elab.restore(&saved);
        if outcome.errors.is_empty() && outcome.unsupported.is_empty() {
            stated.extend(made.into_iter().map(|s| (s.name, s.ty)));
        }
    }
    position.checker.set_fuel(limits.kernel_fuel);
    let mark = position.checker.mark();
    let mut own: FxHashMap<NameId, Vec<NameId>> = position.axioms.clone();
    let mut out: Vec<Judged> = wanted.iter().map(|&line| Judged { line, names: Vec::new(), status: Status::Checked, axioms: Vec::new(), messages: Vec::new(), terms: Vec::new(), differs: false }).collect();
    let mut axioms: Vec<Vec<NameId>> = vec![Vec::new(); wanted.len()];
    let sorry = env.store.names.find_dotted("sorryAx");
    for (line, decl) in &decls {
        // What the snapshot holds itself.
        if decl.consts().iter().all(|c| position.axioms.contains_key(&c.name)) {
            continue;
        }
        let slot = command_of(*line).and_then(|begin| wanted.iter().position(|&w| w == begin));
        let verdict = position.checker.check(&everything, decl);
        let depends = axioms_of_decl(&env, &everything, decl, &own);
        for made in decl.consts() {
            own.insert(made.name, depends.clone());
        }
        let Some(slot) = slot else { continue };
        let judged = &mut out[slot];
        judged.names.extend(decl.consts().iter().map(|c| env.store.names.display(c.name).to_string()));
        judged.terms.extend(decl.exprs());
        if let Some(ty) = stated.get(&decl.main_name())
            && let Decl::Thm { val, .. } = decl
            && val.ty != *ty
        {
            judged.differs = true;
            judged.messages.push("the statement the host made is not the one Shomei made".into());
        }
        let refused = match verdict {
            Outcome::Accepted => None,
            Outcome::Rejected(message) => Some((Status::Failed, format!("the kernel rejects what the host made: {}", first_line(&message)))),
            Outcome::Undecided(message) => Some((Status::Undecided, format!("the kernel has no verdict on what the host made: {}", first_line(&message)))),
            Outcome::Refused(_) => Some((Status::Failed, "what the host made mentions a constant the kernel does not have".to_string())),
        };
        if let Some((status, message)) = refused {
            judged.messages.push(message);
            if judged.status != Status::Failed {
                judged.status = status;
            }
        } else if depends.iter().any(|a| Some(*a) == sorry) && judged.status == Status::Checked {
            judged.status = Status::Incomplete;
        }
        axioms[slot].extend(depends);
    }
    if position.checker.rewind(&mark).is_err() {
        position.broken = true;
    }
    for (judged, mut axioms) in out.iter_mut().zip(axioms) {
        // A command the host declared nothing for was judged by nobody.
        if judged.names.is_empty() {
            judged.status = Status::Unsupported;
            judged.messages.push("the host declares nothing for the command: there is nothing for the kernel to judge".into());
        }
        axioms.sort_by_key(|a| env.store.names.display(*a).to_string());
        axioms.dedup();
        judged.axioms = axioms.iter().map(|a| env.store.names.display(*a).to_string()).collect();
    }
    Ok(out)
}

/// Take up what the host made of the command `stx`, which stands on `lines`: a part of a snapshot, judged when the
/// snapshot was made, and by the kernel again here.
fn adopt_host(env: &Arc<shomei_store::env::Env>, everything: &View, position: &mut Position, stx: &shomei_elab::parse::stx::Stx, files: &Files, lines: std::ops::Range<usize>) -> Result<(), String> {
    let (decls, records) = host_decls(env, &mut position.elab, files)?;
    let mut consts = Vec::new();
    let mut names = FxHashSet::default();
    for (_, decl) in decls.iter().filter(|(line, _)| lines.contains(line)) {
        if !position.checker.check(everything, decl).is_accepted() {
            return Err(format!("the kernel does not accept `{}` of the host any more", env.store.names.display(decl.main_name())));
        }
        let depends = axioms_of_decl(env, everything, decl, &position.axioms);
        for made in decl.consts() {
            position.axioms.insert(made.name, depends.clone());
            position.passing.push(made.name);
            names.insert(made.name);
            consts.extend(shomei_elab::env::const_of_decl(decl, made.name.into(), false).map(|c| (c, shomei_elab::modules::Exported::AsIs)));
        }
    }
    let about: Vec<shomei_elab::record::Record> = records.into_iter().filter(|r| crate::statements::subject(r).is_some_and(|n| names.contains(&n.id()))).collect();
    position.elab.adopt(stx, consts, &about)
}

/// The tree of a term, read as the value of an `example` after the snapshot's text, and the syntax in force
/// there.
pub(crate) fn term_tree(loaded: &mut Loaded, position: &Position, term: &str) -> Result<(shomei_elab::parse::stx::Stx, shomei_elab::front::macros::Snapshot), String> {
    let (_, reading) = read_fragment(loaded, position, &format!("example := ({})", term.replace('\n', " ")))?;
    let done = position.reading.commands().len();
    if let Some((_, message)) = reading.parse_errors(done).first() {
        return Err(first_line(message).to_string());
    }
    let (command, _) = reading.commands().get(done).ok_or("the term does not read as a term")?;
    // declaration: modifiers, `example` optDeclSig declValSimple; declValSimple: `:=` `(` term `)`
    let tree = command.command.stx.args().get(1).and_then(|e| e.args().get(2)).and_then(|v| v.args().get(1)).and_then(|p| p.args().get(1)).cloned().ok_or("the term does not read as a term")?;
    Ok((tree, command.command.syntax.clone()))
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
    let (reparsable, reads_back) = closed_text(loaded, position, ty, &notations);
    // What elaborating the terms left in the environment (auxiliary declarations) is given up.
    position.elab.restore(&saved);
    Ok(TypeOf { readable, reparsable, reads_back })
}

/// The closed type `ty` as text that reads back, and whether it does: the short form when that reads back, else with
/// everything written.  Whether a text reads back is seen by reading it: it is read, and what comes out is the type,
/// up to the names of its binders (D24).  A binder whose name the reader takes for a token is written again with the
/// name between `«` and `»`.  The caller gives up what this leaves in the environment.
pub(crate) fn closed_text(loaded: &mut Loaded, position: &mut Position, ty: shomei_store::ExprId, notations: &shomei_elab::display::Notations) -> (String, bool) {
    let view = |syntax: &shomei_elab::front::macros::Snapshot| -> Syntax { Some(Arc::new(syntax.clone())) };
    let levels: Vec<NameId> = {
        let mut levels: Vec<NameId> = shomei_elab::display::level_params(position.elab.store(), ty.into()).into_iter().map(|n| n.id()).collect();
        levels.sort_unstable_by_key(|n| n.0);
        levels
    };
    position.elab.set_step_budget(Some(crate::display::READ_BACK_STEPS));
    let mut reparsable: Option<(String, bool)> = None;
    for form in [Form::Short, Form::Plain, Form::Explicit] {
        let mut escaped = FxHashSet::default();
        let found = loop {
            let written = position.elab.written(ty, form, notations, true, &escaped, crate::display::TEXT_LIMIT);
            if written.too_long {
                break None;
            }
            match term_tree(loaded, position, &written.text) {
                Ok((tree, syntax)) => {
                    let (read, _) = position.elab.term(&tree, &levels, true, view(&syntax));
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
    position.elab.set_step_budget(None);
    reparsable.unwrap_or_default()
}

fn decl_info(loaded: &mut Loaded, position: &mut Position, name: &str) -> Option<DeclInfo> {
    let (kind, levels, ty) = position.elab.constant(name)?;
    let _ = loaded;
    let last = position.reading.commands().last().map(|(c, _)| c.clone());
    let notations = last.map(|c| position.elab.notations(&c.command.syntax)).unwrap_or_default();
    Some(DeclInfo { name: name.to_string(), kind, levels, readable: position.elab.readable(ty, &notations) })
}

fn search(position: &Position, pattern: &str, limit: usize) -> Vec<String> {
    position.elab.search(pattern, limit)
}
