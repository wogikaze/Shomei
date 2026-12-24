//! The goals after each tactic, compared with the host's (`quality/conformance.md`, 証明状態の比較; M2.1).
//!
//! A tactic that hands its goals to the tactics after it has to leave the goals Lean leaves: as many, in the
//! same order, with the same hypotheses (names and types) and the same target.  Whether a proof is accepted in
//! the end does not show this: a difference on the way can be swallowed by what comes after.
//!
//! The host elaborates a file and writes, for each tactic that is written in it, the goals after the tactic,
//! each as a closed term (the target under its hypotheses; premise V5).  Shomei records the same while it
//! elaborates the proofs ([`shomei_elab::tactic_dump`]).  The two records are matched by the place of the
//! tactic's syntax and its kind, and the goals are compared as terms (`shomei_store::s2`).
use crate::statements::{ModuleWork, Proof, StatementOptions, StatementReport, elaborate_module, first_line, lean_options, prepare};
use rustc_hash::FxHashMap;
use sha2::{Digest, Sha256};
use shomei_host::{Host, HostError, Workspace};
use shomei_store::{ExprId, NameId};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

type Result<T> = std::result::Result<T, HostError>;

/// A tactic step as the host wrote it: see [`shomei_elab::tactic_dump::Step`].
#[derive(Clone, Debug)]
struct HostStep {
    start: u32,
    stop: u32,
    kind: String,
    goals: Vec<Option<ExprId>>,
}

/// What comparing the goals found.
#[derive(Clone, Debug, Default)]
pub struct GoalReport {
    pub modules: usize,
    /// The theorems Shomei proved itself, and those among them all of whose compared steps agree.
    pub theorems: usize,
    pub theorems_agreeing: usize,
    /// Those whose goals mention constants the proof made for itself under other names than the host's: compared
    /// with the names paired one for one.
    pub theorems_paired: usize,
    /// The tactic steps of those theorems that both sides recorded the same number of times (a step is a tactic
    /// at a place; a tactic that runs on several goals is recorded once for each), and those that agree.
    pub steps: usize,
    pub agreeing: usize,
    /// Steps one side recorded more often than the other: not compared.
    pub uneven: usize,
    /// Steps the host has none of (a tactic the host's elaboration records under another node).
    pub without_host: usize,
    /// Steps of tactics that failed where the proof went on: on both sides, not compared.
    pub failed: usize,
    /// Goals not compared: something in them was not determined on one side.
    pub open_goals: usize,
    /// The first step that differs in each theorem that has one, by the kind of the tactic, with how many (what
    /// follows a step that differs differs with it); and the first of each kind.
    pub differing: BTreeMap<String, usize>,
    pub examples: BTreeMap<String, Vec<String>>,
    /// The kinds of the steps that were not compared, with how many: recorded unevenly, and without the host's.
    pub uneven_kinds: BTreeMap<String, usize>,
    pub without_host_kinds: BTreeMap<String, usize>,
    /// The first steps of each of those kinds, with their places.
    pub unmatched_examples: Vec<String>,
    pub seconds: f64,
}

impl GoalReport {
    pub fn summary(&self) -> String {
        format!(
            "{} theorems of {} modules, {} with every step as the host's ({} up to the names of constants the proof makes for itself); {} steps compared, {} agree, {} differ; not compared: {} steps recorded unevenly, {} the host has none of, {} of tactics that failed; {} goals with something not determined; {:.1} s",
            self.theorems,
            self.modules,
            self.theorems_agreeing,
            self.theorems_paired,
            self.steps,
            self.agreeing,
            self.steps - self.agreeing,
            self.uneven,
            self.without_host,
            self.failed,
            self.open_goals,
            self.seconds
        )
    }
}

fn hex(digest: impl AsRef<[u8]>) -> String {
    digest.as_ref().iter().map(|b| format!("{b:02x}")).collect()
}

/// The host's file of the goals of the module at `source`: written again when the source, the options, the
/// project's configuration or the program that writes it have changed.
fn host_goals(host: &Host, workspace: &Workspace, module: &str, source: &Path, text: &str, lean: &[(String, String)], timeout: Duration) -> Result<PathBuf> {
    let dir = workspace.root.join(".lake/shomei/goals");
    std::fs::create_dir_all(&dir).map_err(|e| HostError(format!("{}: {e}", dir.display())))?;
    let (file, note) = (dir.join(format!("{module}.ndjson")), dir.join(format!("{module}.ok")));
    let mut hasher = Sha256::new();
    hasher.update(shomei_host::tool::goals_version_id().as_bytes());
    hasher.update(text.as_bytes());
    for (name, value) in lean {
        hasher.update(format!("\0{name}={value}").as_bytes());
    }
    for name in ["lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json"] {
        if let Ok(bytes) = std::fs::read(workspace.root.join(name)) {
            hasher.update(name.as_bytes());
            hasher.update([0]);
            hasher.update(&bytes);
        }
    }
    let key = hex(hasher.finalize());
    if file.is_file() && std::fs::read_to_string(&note).is_ok_and(|k| k == key) {
        return Ok(file);
    }
    let _ = std::fs::remove_file(&note);
    host.export_goals(workspace, source, module, lean, &file, timeout)?;
    std::fs::write(&note, key).map_err(|e| HostError(format!("{}: {e}", note.display())))?;
    Ok(file)
}

fn read_host_steps(store: &shomei_store::Store, path: &Path) -> Result<Vec<HostStep>> {
    let text = std::fs::read_to_string(path).map_err(|e| HostError(format!("{}: {e}", path.display())))?;
    let bad = |what: &str| HostError(format!("{}: {what}", path.display()));
    let mut reader = shomei_store::ndjson::Reader::without_header(store);
    let mut steps = Vec::new();
    for line in text.lines() {
        if !line.starts_with("{\"step\":") {
            reader.line(line).map_err(|e| bad(&e.to_string()))?;
            continue;
        }
        let value: serde_json::Value = serde_json::from_str(line).map_err(|e| bad(&e.to_string()))?;
        let step = &value["step"];
        let number = |key: &str| step[key].as_u64().map(|n| n as u32).ok_or_else(|| bad("a step without its place"));
        let kind: Vec<String> = step["kind"]
            .as_array()
            .map(|parts| parts.iter().map(|p| p.as_str().map_or_else(|| p.to_string(), str::to_string)).collect())
            .unwrap_or_default();
        let goals = step["goals"].as_array().map(|goals| goals.iter().map(|g| g.as_u64().and_then(|i| reader.expr(i))).collect()).unwrap_or_default();
        steps.push(HostStep { start: number("start")?, stop: number("stop")?, kind: kind.join("."), goals });
    }
    Ok(steps)
}

/// Compare the goals after each tactic of the proofs Shomei makes of the project at `workspace` with the host's.
/// `jobs`: the host's files of several modules are written at once.
pub fn check_goals(host: &Host, workspace: &Workspace, options: &StatementOptions, jobs: usize) -> Result<GoalReport> {
    let started = Instant::now();
    let mut prepared = prepare(host, workspace, options)?;
    let mut report = GoalReport::default();
    let modules = std::mem::take(&mut prepared.modules);
    let wanted: rustc_hash::FxHashSet<String> = modules
        .iter()
        .map(|m| m.display.clone())
        .filter(|display| prepared.project.contains_key(display) && (options.only.is_empty() || options.only.iter().any(|p| display.starts_with(p.as_str()))))
        .collect();

    // The host's goals of the modules asked for.
    let asked: Vec<(String, PathBuf, String, Vec<(String, String)>)> = modules
        .iter()
        .filter(|m| wanted.contains(&m.display))
        .filter_map(|m| {
            let path = prepared.sources.get(&m.display)?.clone();
            let text = std::fs::read_to_string(&path).ok()?;
            Some((m.display.clone(), path, text, lean_options(workspace, &m.display)))
        })
        .collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let written: std::sync::Mutex<FxHashMap<String, Result<PathBuf>>> = Default::default();
    std::thread::scope(|scope| {
        for _ in 0..jobs.clamp(1, asked.len().max(1)) {
            scope.spawn(|| {
                loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some((module, path, text, lean)) = asked.get(i) else { break };
                    let file = host_goals(host, workspace, module, path, text, lean, options.timeout);
                    written.lock().unwrap().insert(module.clone(), file);
                }
            });
        }
    });
    let mut written = written.into_inner().unwrap();

    for module in &modules {
        let records_bytes = prepared.records_bytes(module);
        let own = prepared.project.contains_key(&module.display);
        let compare = wanted.contains(&module.display);
        if let Some(text) = prepared.sources.get(&module.display).and_then(|path| std::fs::read_to_string(path).ok()) {
            let parsed = prepared.session.read(&module.display, &text);
            let mut interface = parsed.interface.clone();
            let lean = if own { lean_options(workspace, &module.display) } else { Vec::new() };
            let work = ModuleWork {
                env: &prepared.env,
                extent: None,
                info: &prepared.info,
                module,
                text: &text,
                parsed: &parsed,
                records_bytes: &records_bytes,
                options: &lean,
                judge: compare,
                marked: None,
                native: false,
                holes: false,
                optimistic: None,
                proofs: compare,
                ahead: &[],
                parts: None,
            };
            let mut statements = StatementReport::default();
            if compare {
                shomei_elab::tactic_dump::begin();
            }
            let finished = elaborate_module(&work, &mut prepared.names, &mut statements);
            let steps = shomei_elab::tactic_dump::take();
            let finished = finished?.macros;
            for (_, def) in &mut interface.macros {
                if let Some(done) = finished.get(&def.decl) {
                    *def = done.clone();
                }
            }
            if compare {
                let file = written.remove(&module.display).unwrap_or_else(|| Err(HostError(format!("{}: the host wrote no goals", module.display))))?;
                let host_steps = read_host_steps(&prepared.env.store, &file)?;
                // The spans of the commands whose theorems Shomei proved itself.
                let proved: Vec<(usize, usize, &str)> = statements
                    .theorems
                    .iter()
                    .filter(|t| matches!(t.proof, Proof::Own { .. }))
                    .filter_map(|t| parsed.commands.get(t.command).map(|c| (c.start as usize, c.end as usize, t.name.as_str())))
                    .collect();
                compare_module(&prepared.env.store, &module.display, &text, &proved, &steps, &host_steps, &mut report);
                report.modules += 1;
            }
            prepared.session.add_module(&module.display, &interface);
        }
        prepared.join(module, &records_bytes)?;
    }
    report.seconds = started.elapsed().as_secs_f64();
    Ok(report)
}

/// Match the steps of one module and count.
fn compare_module(
    store: &shomei_store::Store,
    module: &str,
    text: &str,
    proved: &[(usize, usize, &str)],
    steps: &[shomei_elab::tactic_dump::Step],
    host_steps: &[HostStep],
    report: &mut GoalReport,
) {
    type Key = (u32, u32, String);
    let mut hosts: FxHashMap<Key, Vec<&HostStep>> = FxHashMap::default();
    for step in host_steps {
        hosts.entry((step.start, step.stop, step.kind.clone())).or_default().push(step);
    }
    // Shomei's steps by theorem, in the order of the file, each key with its recordings in the order they finished.
    let mut ours: BTreeMap<usize, BTreeMap<Key, Vec<&shomei_elab::tactic_dump::Step>>> = BTreeMap::new();
    for step in steps {
        let Some(theorem) = proved.iter().position(|&(start, end, _)| start <= step.start as usize && (step.stop as usize) <= end) else { continue };
        ours.entry(theorem).or_default().entry((step.start, step.stop, step.kind.clone())).or_default().push(step);
    }
    let is_theorem = |_: NameId| false;
    let alike = |a: NameId, b: NameId| auxiliaries_alike(store, a, b);
    for (index, &(_, _, name)) in proved.iter().enumerate() {
        report.theorems += 1;
        // For finding out where a proof parts from the host's: every step of the theorems named, both sides.
        if std::env::var("SHOMEI_DEBUG_GOALS").is_ok_and(|wanted| name.ends_with(&wanted)) {
            let (start, end, _) = proved[index];
            let mut keys: Vec<&Key> = ours.get(&index).into_iter().flatten().map(|(key, _)| key).collect();
            let mut theirs: Vec<&Key> = hosts.keys().filter(|key| start <= key.0 as usize && key.1 as usize <= end).collect();
            theirs.retain(|key| !keys.contains(key));
            keys.extend(theirs);
            keys.sort();
            for key in keys {
                let written: String = text.get(key.0 as usize..key.1 as usize).unwrap_or_default().chars().take(60).collect();
                let line = text[..(key.0 as usize).min(text.len())].matches('\n').count() + 1;
                let mine: Vec<usize> = ours.get(&index).and_then(|steps| steps.get(key)).into_iter().flatten().map(|step| step.goals.len()).collect();
                let host: Vec<usize> = hosts.get(key).into_iter().flatten().map(|step| step.goals.len()).collect();
                eprintln!("[debug] {name}:{line}: {} `{}`: goals {mine:?}, the host's {host:?}", key.2.rsplit('.').next().unwrap_or_default(), written.replace('\n', " "));
            }
        }
        // The steps both sides recorded as often, in the order of their places.
        let mut matched: Vec<(&Key, &shomei_elab::tactic_dump::Step, &HostStep)> = Vec::new();
        for (key, mine) in ours.get(&index).into_iter().flatten() {
            let place = |key: &Key| {
                let written: String = text.get(key.0 as usize..key.1 as usize).unwrap_or_default().chars().take(70).collect();
                let line = text[..(key.0 as usize).min(text.len())].matches('\n').count() + 1;
                format!("{module}:{line}: {name}: `{}`", written.replace('\n', " "))
            };
            let Some(theirs) = hosts.get(key) else {
                report.without_host += mine.len();
                let kind = report.without_host_kinds.entry(key.2.clone()).or_default();
                *kind += mine.len();
                if *kind <= 3 * mine.len() {
                    report.unmatched_examples.push(format!("the host has none of {}: {}", key.2, place(key)));
                }
                continue;
            };
            if theirs.len() != mine.len() {
                report.uneven += mine.len();
                let kind = report.uneven_kinds.entry(format!("{} ({} for the host's {})", key.2, mine.len(), theirs.len())).or_default();
                *kind += 1;
                if *kind <= 3 {
                    report.unmatched_examples.push(format!("{} recorded {} times, by the host {}: {}", key.2, mine.len(), theirs.len(), place(key)));
                }
                continue;
            }
            // A tactic that failed (inside `first`, `try`, `<;>`) has its node on both sides, with the goals it
            // failed with: how far it had come is not compared.
            report.failed += mine.iter().filter(|step| step.failed).count();
            matched.extend(mine.iter().zip(theirs).filter(|(mine, _)| !mine.failed).map(|(mine, theirs)| (key, *mine, *theirs)));
        }
        report.steps += matched.len();
        // How a step differs from the host's, and the goals of it that were not compared.
        let difference = |comparison: &mut shomei_store::s2::Comparison, step: &shomei_elab::tactic_dump::Step, host_step: &HostStep| -> (Option<String>, usize) {
            if step.goals.len() != host_step.goals.len() {
                return (Some(format!("{} goals, the host has {}", step.goals.len(), host_step.goals.len())), 0);
            }
            let mut open = 0;
            for (position, (mine, theirs)) in step.goals.iter().zip(&host_step.goals).enumerate() {
                let (Some(mine), Some(theirs)) = (mine, theirs) else {
                    open += 1;
                    continue;
                };
                if !comparison.types_agree(*mine, *theirs) {
                    let how = shomei_store::s2::first_difference(store, *mine, *theirs).unwrap_or_else(|| "the goals differ".into());
                    return (Some(format!("goal {}: {}", position + 1, first_line(&how))), open);
                }
            }
            (None, open)
        };
        // The constants a proof makes for itself are paired with the host's, one for one.
        let mut comparison = shomei_store::s2::Comparison::new(store, &is_theorem).pairing(&alike);
        let mut differences: Vec<Option<String>> = Vec::with_capacity(matched.len());
        for (_, step, host_step) in &matched {
            let (how, open) = difference(&mut comparison, step, host_step);
            report.open_goals += open;
            differences.push(how);
        }
        let pairs = comparison.pairs();
        if !pairs.is_empty() {
            // Read again under the pairs found: a paired constant has to meet its partner everywhere.
            report.theorems_paired += 1;
            let mut again = shomei_store::s2::Comparison::new(store, &is_theorem).paired(&pairs);
            for ((_, step, host_step), how) in matched.iter().zip(&mut differences) {
                if how.is_none() {
                    *how = difference(&mut again, step, host_step).0.map(|how| format!("{how} (the constants the proof makes are not the host's one for one)"));
                }
            }
        }
        report.agreeing += differences.iter().filter(|d| d.is_none()).count();
        // The first step that differs: the steps are in the order of their places.
        if let Some(((key, _, _), Some(how))) = matched.iter().zip(&differences).find(|(_, d)| d.is_some()) {
            let kind = key.2.rsplit('.').next().unwrap_or_default().to_string();
            *report.differing.entry(kind.clone()).or_default() += 1;
            let examples = report.examples.entry(kind).or_default();
            if examples.len() < 6 {
                let written: String = text.get(key.0 as usize..key.1 as usize).unwrap_or_default().chars().take(100).collect();
                let line = text[..(key.0 as usize).min(text.len())].matches('\n').count() + 1;
                examples.push(format!("{module}:{line}: {name}: `{}`: {how}", written.replace('\n', " ")));
            }
        } else {
            report.theorems_agreeing += 1;
        }
    }
}

/// Whether two constants are both of a declaration's own making, of one kind: `T.match_1_2` and `T.match_1_5`,
/// `T._proof_1_3` and `T._proof_1_1`.  The numbers count what the elaborator made before them, and the host counts
/// more than Shomei can see (what the proofs of other theorems of the file made on demand); nothing outside the
/// declaration refers to such a constant, and its name is not part of what has to agree
/// (`language/subset-guarantee.md`, S2).
fn auxiliaries_alike(store: &shomei_store::Store, a: NameId, b: NameId) -> bool {
    let split = |name: NameId| -> Option<(String, String)> {
        let full = store.names.display(name).to_string();
        let (prefix, last) = full.rsplit_once('.')?;
        let mut stem = last;
        while let Some((head, digits)) = stem.rsplit_once('_')
            && !digits.is_empty()
            && digits.bytes().all(|b| b.is_ascii_digit())
        {
            stem = head;
        }
        (stem.len() < last.len() && (stem == "match" || stem.starts_with('_'))).then(|| (prefix.to_string(), stem.to_string()))
    };
    matches!((split(a), split(b)), (Some(a), Some(b)) if a == b)
}
