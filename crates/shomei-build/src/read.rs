//! Reading source files with Shomei's parser, before any of them is
//! elaborated (`roadmap/milestones.md`, M1.1): the files of a project, in
//! import order, or the sources of a pack's modules.
//!
//! The parser is `shomei_elab::front`; this module finds the files, orders
//! them, and keeps what was found about each.

use shomei_elab::front::{Note, Recorded, Session};
use shomei_host::HostError;
use shomei_store::pack;
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
    sync::Arc,
    time::Instant,
};

type Result<T> = std::result::Result<T, HostError>;

/// What reading one file found.
#[derive(Clone, Debug)]
pub struct FileRead {
    pub module: String,
    pub path: PathBuf,
    pub commands: usize,
    pub notes: Vec<Note>,
    /// For the source of a module of the pack: how the reading compares
    /// with the host's record of the module.
    pub recorded: Option<Recorded>,
}

impl FileRead {
    pub fn parse_errors(&self) -> usize {
        self.notes.iter().filter(|n| matches!(n, Note::ParseError { .. })).count()
    }

    /// Whether the file uses nothing but what Shomei follows from the
    /// text: no command or parser that is code, and, for a module of the
    /// pack, the syntax it adds as the host recorded it.
    pub fn is_declarative(&self) -> bool {
        self.notes.iter().all(|n| matches!(n, Note::ParseError { .. })) && self.recorded.is_none_or(|r| r.agrees)
    }
}

/// What reading a set of files found.
#[derive(Clone, Debug, Default)]
pub struct Reading {
    pub files: Vec<FileRead>,
    /// Modules that have no source file.
    pub without_source: usize,
    pub seconds: f64,
    /// The parser declarations that could not be read, with why.
    pub failures: Vec<(String, String)>,
    /// The macros the files declare for importers: the ones that expand
    /// without running code, and the ones that are code.
    pub macros: (usize, usize),
}

impl Reading {
    pub fn commands(&self) -> usize {
        self.files.iter().map(|f| f.commands).sum()
    }

    pub fn parse_errors(&self) -> usize {
        self.files.iter().map(FileRead::parse_errors).sum()
    }

    /// The files that use nothing beyond what Shomei follows, and that
    /// read with nothing missing: nothing explains a parse error in one of
    /// them.  The source of a module of the pack reads with the host's
    /// record of what it imports; another file, with what reading the files
    /// it imports gave, so those have to be such files too.
    pub fn declarative(&self) -> BTreeSet<String> {
        let by_module: BTreeMap<&str, &FileRead> = self.files.iter().map(|f| (f.module.as_str(), f)).collect();
        let mut out: BTreeSet<String> = BTreeSet::new();
        // The files are in import order: a file's imports are decided before it.
        for file in &self.files {
            let imports_ok = file.recorded.is_some()
                || imports_of(&file.path).iter().all(|m| !by_module.contains_key(m.as_str()) || out.contains(m));
            if file.is_declarative() && imports_ok {
                out.insert(file.module.clone());
            }
        }
        out
    }

    /// What the notes say, without their places, each with how many times,
    /// the most frequent first.
    pub fn tally(&self) -> Vec<(String, usize)> {
        let mut counts: BTreeMap<String, usize> = BTreeMap::new();
        for note in self.files.iter().flat_map(|f| &f.notes) {
            let first = |message: &str| message.lines().next().unwrap_or("").to_string();
            let gist = match note {
                Note::ParseError { message, .. } => format!("parse error: {}", first(message)),
                Note::Opaque { kind } => format!("opaque: {kind}"),
                Note::UnknownEffect { kind } => format!("unknown effect: {kind}"),
                Note::Syntax { message, .. } => format!("syntax command: {}", first(message)),
                Note::Parser { decl, .. } => format!("parser that is code: {decl}"),
                Note::Namespace { name } => format!("unknown namespace: {name}"),
                Note::Import { module } => format!("import: {module}"),
            };
            *counts.entry(gist).or_default() += 1;
        }
        let mut out: Vec<(String, usize)> = counts.into_iter().collect();
        out.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        out
    }

    pub fn summary(&self) -> String {
        let with_errors = self.files.iter().filter(|f| f.parse_errors() > 0).count();
        let as_recorded = self.files.iter().filter(|f| f.recorded.is_some_and(|r| r.agrees)).count();
        let from_record = self.files.iter().filter(|f| f.recorded.is_some_and(|r| !r.agrees && r.settled)).count();
        let unsettled = self.files.iter().filter(|f| f.recorded.is_some_and(|r| !r.settled)).count();
        let mut text = format!(
            "{} files, {} commands in {:.1} s: {} parse errors in {} files",
            self.files.len(),
            self.commands(),
            self.seconds,
            self.parse_errors(),
            with_errors
        );
        if self.files.iter().any(|f| f.recorded.is_some()) {
            text.push_str(&format!(
                "; syntax as the host recorded in {as_recorded} modules, taken from the record in {from_record}, not settled in {unsettled}"
            ));
        }
        text
    }
}

/// One file to read: its module, its path, and the files among the ones
/// being read that it imports (by their place in the list).
struct Job {
    module: String,
    path: PathBuf,
    imports: Vec<usize>,
}

/// How the readers of a set of files stand to each other.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Readers {
    /// Each opens the pack for itself.  What one reads reaches the others
    /// spelled out, and nothing any of them makes depends on what another
    /// did first: for the sources of a pack's own modules, whose reading
    /// goes into the pack.
    Apart,
    /// All work in one environment, so that the constants a file's syntax
    /// makes are terms its importers can read: for the files of a project.
    Together,
}

/// What the readers share: which files are ready, and what was read.
struct Shared {
    /// The files whose imports are read, the last to become ready on top.
    ready: Vec<usize>,
    /// For each file, how many of its imports are not read yet.
    waiting: Vec<usize>,
    /// What reading gave importers, in the order it was finished.
    log: Vec<(usize, Arc<Vec<u8>>)>,
    results: Vec<Option<FileRead>>,
    /// The macros that expand here, and the ones that are code.
    macros: (usize, usize),
    /// What each file gives importers, as bytes.
    interfaces: Vec<Option<Arc<Vec<u8>>>>,
    left: usize,
    failures: Vec<(String, String)>,
    failed: Option<String>,
}

/// Run `work` on a thread whose stack is deep enough for the parser's
/// recursion on deeply nested syntax.
fn deep_stack() -> std::thread::Builder {
    std::thread::Builder::new().stack_size(1 << 30)
}

/// Read `jobs`, each after the files it imports, on `threads` threads.
/// Returns what was found about each file, and what each gives its
/// importers ([`shomei_elab::front::Interface::to_bytes`]; `None` for
/// nothing).
fn read_all(pack: &Path, jobs: Vec<Job>, readers: Readers, threads: usize) -> Result<(Reading, Vec<Option<Arc<Vec<u8>>>>)> {
    use std::sync::{Condvar, Mutex};
    let started = Instant::now();
    let n = jobs.len();
    let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (i, job) in jobs.iter().enumerate() {
        for &import in &job.imports {
            dependents[import].push(i);
        }
    }
    let waiting: Vec<usize> = jobs.iter().map(|j| j.imports.len()).collect();
    // The first files first: they are the ones the most others wait for.
    let ready: Vec<usize> = (0..n).rev().filter(|&i| waiting[i] == 0).collect();
    let shared = Mutex::new(Shared {
        ready,
        waiting,
        log: Vec::new(),
        results: (0..n).map(|_| None).collect(),
        macros: (0, 0),
        interfaces: vec![None; n],
        left: n,
        failures: Vec::new(),
        failed: None,
    });
    let wake = Condvar::new();
    // One environment for all, or one for each.
    let together = match readers {
        Readers::Together => {
            let opened = pack::open(pack).map_err(|e| HostError(format!("{}: {e}", pack.display())))?;
            crate::catalog::enforce(&opened.env, pack, false);
            Some(opened)
        }
        Readers::Apart => None,
    };
    let together = together.map(|opened| (Arc::new(opened.env), opened.parser, opened.macros));
    let threads = threads.clamp(1, n.max(1));
    let (jobs, dependents) = (&jobs, &dependents);
    let work = |shared: &Mutex<Shared>, wake: &Condvar| -> std::result::Result<(), String> {
        let mut session = match &together {
            Some((env, parser, macros)) => Session::of_pack(env.clone(), parser.as_slice(), macros.as_slice())?,
            None => {
                let opened = pack::open(pack).map_err(|e| format!("{}: {e}", pack.display()))?;
                crate::catalog::enforce(&opened.env, pack, false);
                Session::of_pack(Arc::new(opened.env), opened.parser.as_slice(), opened.macros.as_slice())?
            }
        };
        // How much of the log this reader has taken, and the files it read itself.
        let (mut taken, mut own) = (0usize, BTreeSet::new());
        loop {
            let (job, news) = {
                let mut state = shared.lock().unwrap_or_else(|p| p.into_inner());
                loop {
                    if state.failed.is_some() || state.left == 0 {
                        state.failures.extend(session.failures().iter().cloned());
                        return Ok(());
                    }
                    if let Some(job) = state.ready.pop() {
                        let news: Vec<(usize, Arc<Vec<u8>>)> = state.log[taken..].to_vec();
                        taken = state.log.len();
                        break (job, news);
                    }
                    state = wake.wait(state).unwrap_or_else(|p| p.into_inner());
                }
            };
            for (other, bytes) in news {
                if !own.contains(&other) {
                    session.add_module_bytes(&jobs[other].module, &bytes)?;
                }
            }
            let Job { module, path, .. } = &jobs[job];
            let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
            let parsed = session.read(module, &text);
            session.add_module(module, &parsed.interface);
            own.insert(job);
            let templates = parsed.interface.macros.iter().filter(|(_, m)| m.native.is_some()).count();
            let code = parsed.interface.macros.len() - templates;
            // Of a module of the pack, the pack has all but the macros; of
            // another file, its importers need all of it, its imports too.
            let (interface, send) = match parsed.recorded {
                Some(_) => {
                    let beyond = parsed.interface.beyond_the_record();
                    let send = !beyond.is_empty();
                    (beyond, send)
                }
                None => (parsed.interface, true),
            };
            let bytes = send.then(|| Arc::new(session.interface_bytes(&interface, readers == Readers::Together)));
            let file = FileRead {
                module: module.clone(),
                path: path.clone(),
                commands: parsed.commands.len(),
                notes: parsed.notes,
                recorded: parsed.recorded,
            };
            let mut state = shared.lock().unwrap_or_else(|p| p.into_inner());
            state.results[job] = Some(file);
            state.macros.0 += templates;
            state.macros.1 += code;
            if let Some(bytes) = &bytes {
                state.log.push((job, bytes.clone()));
            }
            state.interfaces[job] = bytes;
            state.left -= 1;
            for &dependent in &dependents[job] {
                state.waiting[dependent] -= 1;
                if state.waiting[dependent] == 0 {
                    state.ready.push(dependent);
                }
            }
            drop(state);
            wake.notify_all();
        }
    };
    std::thread::scope(|scope| {
        let handles: Vec<_> = (0..threads)
            .map(|_| {
                let (shared, wake, work) = (&shared, &wake, &work);
                deep_stack().spawn_scoped(scope, move || {
                    let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| work(shared, wake)));
                    let problem = match outcome {
                        Ok(Ok(())) => None,
                        Ok(Err(message)) => Some(message),
                        Err(_) => Some("a reader stopped on an internal error".to_string()),
                    };
                    if let Some(problem) = problem {
                        shared.lock().unwrap_or_else(|p| p.into_inner()).failed.get_or_insert(problem);
                        wake.notify_all();
                    }
                })
            })
            .collect();
        for handle in handles {
            match handle {
                Ok(handle) => {
                    let _ = handle.join();
                }
                Err(e) => {
                    shared.lock().unwrap_or_else(|p| p.into_inner()).failed.get_or_insert(format!("cannot start a reader: {e}"));
                    wake.notify_all();
                }
            }
        }
    });
    let state = shared.into_inner().unwrap_or_else(|p| p.into_inner());
    if let Some(problem) = state.failed {
        return Err(HostError(format!("reading the sources: {problem}")));
    }
    if state.left != 0 {
        return Err(HostError("reading the sources: files import each other in a circle".into()));
    }
    let mut failures = state.failures;
    failures.sort();
    failures.dedup();
    let reading = Reading {
        files: state.results.into_iter().flatten().collect(),
        without_source: 0,
        seconds: started.elapsed().as_secs_f64(),
        failures,
        macros: state.macros,
    };
    Ok((reading, state.interfaces))
}

/// The number of readers to use: the cores there are.
pub fn default_threads() -> usize {
    std::thread::available_parallelism().map_or(1, |n| n.get())
}

/// Read the source of every module of the pack that has one under `roots`,
/// each after the modules it imports.  Returns what was found, and what
/// reading gave beyond the host's record, by module in the pack's order.
pub fn read_pack_sources(pack: &Path, roots: &[PathBuf], threads: usize) -> Result<(Reading, Vec<(String, Vec<u8>)>)> {
    let opened = pack::open(pack).map_err(|e| HostError(format!("{}: {e}", pack.display())))?;
    let env = &opened.env;
    // The modules that have a source, and for each module of the pack its
    // place among them.
    let mut jobs: Vec<Job> = Vec::new();
    let mut place: Vec<Option<usize>> = Vec::with_capacity(env.module_count());
    let mut without_source = 0usize;
    for index in 0..env.module_count() as u32 {
        let row = env.module(index);
        let module = env.store.names.display(row.name);
        let Some(path) = find_source(roots, &module) else {
            without_source += 1;
            place.push(None);
            continue;
        };
        // Modules come in import order: an import is before its importer.
        let mut imports: Vec<usize> =
            env.list_items(row.imports).chunks_exact(2).filter_map(|pair| place.get(pair[0] as usize).copied().flatten()).collect();
        imports.sort_unstable();
        imports.dedup();
        place.push(Some(jobs.len()));
        jobs.push(Job { module, path, imports });
    }
    drop(opened);
    let modules: Vec<String> = jobs.iter().map(|j| j.module.clone()).collect();
    let (mut reading, interfaces) = read_all(pack, jobs, Readers::Apart, threads)?;
    reading.without_source = without_source;
    let beyond = modules
        .into_iter()
        .zip(interfaces)
        .filter_map(|(module, bytes)| bytes.map(|b| (module, b.as_ref().clone())))
        .collect();
    Ok((reading, beyond))
}

/// The source of `module` under one of `roots`.
pub fn find_source(roots: &[PathBuf], module: &str) -> Option<PathBuf> {
    let relative = PathBuf::from(module.replace('.', "/")).with_extension("lean");
    roots.iter().map(|r| r.join(&relative)).find(|p| p.is_file())
}

/// The modules the file at `path` imports.
pub fn imports_of(path: &Path) -> Vec<String> {
    let Ok(text) = std::fs::read_to_string(path) else { return Vec::new() };
    shomei_syntax::scan::read_header(&text).imports.into_iter().map(|i| i.module).collect()
}

/// `modules` in an order in which each comes after the ones it imports.
pub fn import_order(modules: &BTreeMap<String, PathBuf>) -> Vec<String> {
    let imports: BTreeMap<&str, Vec<String>> = modules
        .iter()
        .map(|(m, path)| (m.as_str(), imports_of(path).into_iter().filter(|i| modules.contains_key(i)).collect()))
        .collect();
    let mut order: Vec<String> = Vec::with_capacity(modules.len());
    let mut done: BTreeSet<&str> = BTreeSet::new();
    // Depth first, in the order of the names: the order is the same every time.
    for start in modules.keys() {
        let mut stack: Vec<(&str, usize)> = vec![(start.as_str(), 0)];
        while let Some((module, at)) = stack.pop() {
            if done.contains(module) {
                continue;
            }
            match imports[module].get(at) {
                Some(next) => {
                    stack.push((module, at + 1));
                    // An import cycle is the host's to report: the file is read where it is reached.
                    if !done.contains(next.as_str()) && !stack.iter().any(|(m, _)| *m == next.as_str()) {
                        stack.push((modules.get_key_value(next).expect("a module").0.as_str(), 0));
                    }
                }
                None => {
                    done.insert(module);
                    order.push(module.to_string());
                }
            }
        }
    }
    order
}

/// Read the files `modules` (of a project, and of its dependencies outside
/// the pack) over the pack, each after the ones it imports.
pub fn read_project_sources(pack: &Path, modules: &BTreeMap<String, PathBuf>, threads: usize) -> Result<Reading> {
    let order = import_order(modules);
    let place: BTreeMap<&str, usize> = order.iter().enumerate().map(|(i, m)| (m.as_str(), i)).collect();
    let jobs: Vec<Job> = order
        .iter()
        .map(|module| {
            let path = modules[module].clone();
            let mut imports: Vec<usize> = imports_of(&path).iter().filter_map(|i| place.get(i.as_str()).copied()).collect();
            imports.sort_unstable();
            imports.dedup();
            // A file that imports itself, or a later one, is the host's to report.
            imports.retain(|&i| i < place[module.as_str()]);
            Job { module: module.clone(), path, imports }
        })
        .collect();
    Ok(read_all(pack, jobs, Readers::Together, threads)?.0)
}
