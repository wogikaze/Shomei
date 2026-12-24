//! M2.4 gate over real theorems: proofs of files that import Mathlib, step by step and at once; a file of a corpus
//! open in the language server's engine while its proofs are edited; and how long a candidate takes.
//!
//! They want the pack of Mathlib, which the gate of M2.2 leaves (`SHOMEI_CORPORA`: the checkouts, or `SHOMEI_PACK`),
//! and are `#[ignore]`d.  `SHOMEI_FILES` names other files (separated by commas; `MTac/…` is the fixture
//! `mathlib-tactics`, anything else stands under the checkout of PFR).  With `SHOMEI_LATENCY_OUT` the times go into
//! that file too, as JSON, for the measurement gate.

use serde_json::{Value, json};
use shomei_build::{
    lsp::document::{Document, Report, Work},
    pack_build::locate,
    server::{Checked, Limits, Server, Status},
};
use shomei_elab::editor::Weight;
use shomei_host::{Host, HostKind, Workspace};
use std::{
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

fn corpora_dir() -> PathBuf {
    match std::env::var_os("SHOMEI_CORPORA") {
        Some(dir) => PathBuf::from(dir),
        None => PathBuf::from(std::env::var_os("HOME").unwrap()).join(".cache/shomei/corpora"),
    }
}

fn pack() -> PathBuf {
    if let Some(pack) = std::env::var_os("SHOMEI_PACK") {
        return pack.into();
    }
    let host = Host::discover(Some(HostKind::Lean)).expect("the official Lean toolchain is required");
    let ws = Workspace::resolve(&corpora_dir().join("pfr"), &host.lean).expect("the checkout of PFR is required (scripts/corpus.sh pfr)");
    let roots: Vec<String> = ["Lean", "Mathlib", "Std"].map(String::from).to_vec();
    let pack = locate(&ws, &roots).unwrap().pack;
    assert!(pack.is_file(), "{}: the gate of M2.2 leaves the pack of Mathlib", pack.display());
    pack
}

/// The files asked for: their names and their texts.
fn files(default: &[&str]) -> Vec<(String, String)> {
    let names = match std::env::var("SHOMEI_FILES") {
        Ok(names) => names.split(',').map(str::to_string).collect(),
        Err(_) => default.iter().map(|s| s.to_string()).collect::<Vec<_>>(),
    };
    names
        .into_iter()
        .map(|name| {
            let root = match name.starts_with("MTac/") {
                true => Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/mathlib-tactics"),
                false => corpora_dir().join("pfr"),
            };
            let path = root.join(&name);
            let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            (name, text)
        })
        .collect()
}

/// A file as its imports and its commands, by its layout: a command begins at the margin after an empty line.
fn parts(text: &str) -> (Vec<String>, Vec<String>) {
    let (mut imports, mut commands): (Vec<String>, Vec<String>) = (Vec::new(), Vec::new());
    let mut fresh = true;
    for line in text.lines() {
        if line.trim() == "module" {
            continue;
        }
        if let Some(module) = line.trim_start_matches("public ").strip_prefix("import ") {
            imports.push(module.trim().to_string());
            fresh = true;
            continue;
        }
        // Outside of a `module` everything is public.
        let line = line.strip_prefix("public ").or_else(|| line.strip_prefix("@[expose] public ")).unwrap_or(line);
        if fresh && !line.is_empty() && !line.starts_with(char::is_whitespace) {
            commands.push(String::new());
        }
        if let Some(command) = commands.last_mut() {
            command.push_str(line);
            command.push('\n');
        }
        fresh = line.is_empty();
    }
    (imports, commands.into_iter().map(|c| c.trim_end().to_string()).collect())
}

/// A theorem as its statement and the tactics of its proof, by its layout; none when it has another.
fn steps(command: &str) -> Option<(String, Vec<String>)> {
    if !command.lines().any(|l| l.starts_with("theorem ") || l.starts_with("lemma ")) {
        return None;
    }
    let (statement, proof) = command.split_once(" := by\n")?;
    let mut tactics: Vec<String> = Vec::new();
    for line in proof.lines() {
        // Under the first line of the tactic, where the server puts it.
        let empty = line.trim().is_empty();
        let (indent, line) = (line.len() - line.trim_start().len(), line.get(2..).unwrap_or_default());
        match tactics.last_mut() {
            _ if indent < 2 && !empty => return None,
            // What goes on with the tactic before it.
            Some(last) if indent != 2 || line.trim_start().starts_with("<;>") || line.trim_start().starts_with('|') => {
                last.push('\n');
                last.push_str(line);
            }
            _ => tactics.push(line.to_string()),
        }
    }
    (!tactics.is_empty()).then(|| (statement.to_string(), tactics))
}

/// The tactics as the lines of a block again.
fn whole(tactics: &[String]) -> String {
    let lines: Vec<String> = tactics.iter().flat_map(|t| t.split('\n')).map(|l| if l.is_empty() { String::new() } else { format!("  {l}") }).collect();
    lines.join("\n")
}

fn shown(checked: &Checked) -> Vec<(Vec<String>, Status, Vec<String>, Vec<String>)> {
    checked.commands.iter().map(|c| (c.names.clone(), c.status, c.axioms.clone(), c.messages.clone())).collect()
}

const FILES: [&str; 6] =
    ["MTac/Cases.lean", "MTac/GRewrite.lean", "MTac/Linear.lean", "MTac/Small2.lean", "MTac/Split.lean", "PFR/Mathlib/Analysis/SpecialFunctions/NegMulLog.lean"];

/// Each theorem of the files is taken step by step; what is finished is what a check from the beginning gives, down
/// to the terms.  A theorem Shomei does not support is one either way.
#[test]
#[ignore = "wants the pack of Mathlib"]
fn real_proofs_step_by_step_are_the_proofs_of_a_check() {
    let server = Server::new(1, Some(pack()));
    let pack = pack();
    let limits = Limits::default();
    let apart = Limits { apart: true, ..limits.clone() };
    let (mut proofs, mut taken, mut other) = (0, 0, 0);
    for (name, text) in files(&FILES) {
        let (imports, commands) = parts(&text);
        let mut snapshot = server.open(&pack, &imports).unwrap();
        for command in &commands {
            let whole = server.check(snapshot, command, &apart, false).unwrap();
            if let Some((statement, tactics)) = steps(command) {
                let start = server.proof_start(None, snapshot, &statement, false, &limits).unwrap();
                let mut at = start.proof;
                let mut failed = None;
                for tactic in &tactics {
                    let Some(proof) = at else { break };
                    let step = server.proof_tactic(None, proof, tactic, false, &limits).unwrap();
                    if step.proof.is_none() {
                        failed = Some((tactic.clone(), step.looked.status, step.looked.messages.clone()));
                    }
                    at = step.proof;
                }
                match at {
                    Some(proof) => {
                        assert_eq!(server.proof_source(proof).unwrap(), *command, "{name}: the text of the proof");
                        let finished = server.proof_finish(None, proof, &limits, false).unwrap();
                        assert_eq!(shown(&finished), shown(&whole), "{name}\n{command}");
                        assert_eq!(finished.commands[0].terms, whole.commands[0].terms, "{name}: another proof\n{command}");
                        assert_eq!(finished.steps.1, 0, "{name}: tactics were run again\n{command}");
                        proofs += 1;
                        taken += tactics.len();
                        server.proof_release(proof);
                    }
                    None => {
                        // A proof that stands is never lost on the way.
                        assert_ne!(whole.status(), Status::Checked, "{name}: {failed:?}\n{command}\n{:?}", start.looked);
                        println!("[interactive] {name}: {} ({failed:?})", whole.status().name());
                        other += 1;
                    }
                }
            }
            snapshot = server.check(snapshot, command, &limits, true).unwrap().snapshot.unwrap_or(snapshot);
        }
        println!("[interactive] {name}: {proofs} proofs so far");
    }
    println!("[interactive] {proofs} proofs step by step ({taken} tactics) are the proofs of a whole check; {other} are not supported or in error either way");
    assert!(proofs > 0);
}

fn errors(document: &Document) -> Vec<Report> {
    document.reports().into_iter().filter(|r| r.weight != Weight::Information).collect()
}

/// The proofs of a file of a corpus edited: the diagnostics are those of the file opened anew, one theorem is
/// elaborated again, and that from the tactic edited.
#[test]
#[ignore = "wants the pack of Mathlib"]
fn a_file_of_a_corpus_edited() {
    let pack = pack();
    for (name, text) in files(&["PFR/Mathlib/Analysis/SpecialFunctions/NegMulLog.lean", "MTac/Split.lean"]) {
        let module = name.trim_end_matches(".lean").replace('/', ".");
        let anew = |text: &str| {
            let mut document = Document::open(&pack, &module, Vec::new()).unwrap();
            let started = Instant::now();
            document.edit(text);
            document.finish();
            (errors(&document), started.elapsed(), document)
        };
        let (found, opening, mut document) = anew(&text);
        println!("[interactive] {name}: opened in {:.2} s, {} commands, reports: {found:?}", opening.as_secs_f64(), document.progress().0);
        // After the last and in the middle of the longest proof, by its layout.
        let (_, commands) = parts(&text);
        let longest = commands.iter().filter_map(|c| steps(c).map(|(_, s)| s)).max_by_key(Vec::len).expect("the file has a proof");
        let places: Vec<(&str, &String)> = vec![("the end", longest.last().unwrap()), ("the middle", &longest[longest.len() / 2])];
        // The first edit of a theorem far back in the file may run its proof from the beginning: the answers to
        // instance problems that the file had there are not kept past what came after it.  The ones after it do not.
        let mut first = true;
        for (place, tactic) in places {
            let at = text.find(&format!("\n{}\n", whole(std::slice::from_ref(tactic)))).expect("the tactic is in the file") + 1;
            for (what, insert) in [("skip", "  skip\n"), ("a tactic in error", "  exact Nat.zero\n"), ("nothing", "")] {
                let edited = format!("{}{insert}{}", &text[..at], &text[at..]);
                document.work = Work::default();
                let started = Instant::now();
                document.edit(&edited);
                document.finish();
                let took = started.elapsed();
                println!("[interactive] {name}: {what} at {place}: {:.3} s, {:?}", took.as_secs_f64(), document.work);
                assert_eq!(document.work.checked, 1, "{name}: an edit in a proof is about one theorem");
                assert!(document.work.taken > 0 || longest.len() < 3 || first, "{name}: nothing was taken from the states before the edit");
                assert_eq!(errors(&document), anew(&edited).0, "{name}: {what} at {place}");
                first = false;
            }
        }
    }
}

struct Times(Vec<f64>);

impl Times {
    fn at(&self, share: f64) -> f64 {
        let mut sorted = self.0.clone();
        sorted.sort_by(f64::total_cmp);
        // The nearest rank.
        sorted.get(((sorted.len() as f64 * share).ceil() as usize).clamp(1, sorted.len().max(1)) - 1).copied().unwrap_or(f64::NAN)
    }

    fn json(&self) -> Value {
        json!({ "count": self.0.len(), "medianMilliseconds": self.at(0.5) * 1e3, "p95Milliseconds": self.at(0.95) * 1e3 })
    }
}

/// How long a client waits for one candidate on a warm worker: candidates that stand and ones that do not (a proof
/// that stops short of its end, a tactic in error at its end, one in error at its beginning), each from its beginning
/// and with the states of the proof before; and for one step.
#[test]
#[ignore = "wants the pack of Mathlib; a measurement"]
fn latency_of_candidates() {
    let pack = pack();
    let server = Server::new(1, None);
    let (own, apart) = (Limits::default(), Limits { apart: true, ..Limits::default() });
    let kinds = ["passing, from its beginning", "failing, from its beginning", "passing, states kept", "failing, states kept", "one step of a proof"];
    let mut times: Vec<Times> = kinds.iter().map(|_| Times(Vec::new())).collect();
    let mut theorems = 0;
    for (_, text) in files(&FILES) {
        let (imports, commands) = parts(&text);
        let mut snapshot = server.open(&pack, &imports).unwrap();
        for command in &commands {
            if let Some((statement, tactics)) = steps(command)
                && server.check(snapshot, command, &apart, false).unwrap().status() == Status::Checked
            {
                theorems += 1;
                let short = format!("{statement} := by\n{}", if tactics.len() > 1 { whole(&tactics[..tactics.len() - 1]) } else { "  skip".into() });
                let last = format!("{command}\n  exact Nat.zero");
                let first = format!("{statement} := by\n  exact Shomei.no_such_name\n{}", whole(&tactics));
                let mut time = |kind: usize, source: &str, limits: &Limits, stands: bool| {
                    let started = Instant::now();
                    let found = server.check(snapshot, source, limits, false).unwrap();
                    times[kind].0.push(started.elapsed().as_secs_f64());
                    assert_eq!(found.status() == Status::Checked, stands, "{source}\n{found:?}");
                };
                time(0, command, &apart, true);
                for wrong in [&short, &last, &first] {
                    time(1, wrong, &apart, false);
                }
                // The states are there after the first run, as when a client varies one proof.
                server.check(snapshot, command, &own, false).unwrap();
                time(2, command, &own, true);
                for wrong in [&short, &last, &first] {
                    time(3, wrong, &own, false);
                }
                if let Some(mut proof) = server.proof_start(None, snapshot, &statement, false, &own).unwrap().proof {
                    for tactic in &tactics {
                        let started = Instant::now();
                        let step = server.proof_tactic(None, proof, tactic, false, &own).unwrap();
                        times[4].0.push(started.elapsed().as_secs_f64());
                        server.proof_release(proof);
                        match step.proof {
                            Some(next) => proof = next,
                            None => break,
                        }
                    }
                }
            }
            snapshot = server.check(snapshot, command, &own, true).unwrap().snapshot.unwrap_or(snapshot);
        }
    }
    println!("[latency] {theorems} theorems, one worker");
    for (kind, times) in kinds.iter().zip(&times) {
        println!("[latency] {kind}: {} runs, median {:.1} ms, p95 {:.1} ms", times.0.len(), times.at(0.5) * 1e3, times.at(0.95) * 1e3);
    }
    if let Some(out) = std::env::var_os("SHOMEI_LATENCY_OUT") {
        let found: serde_json::Map<String, Value> = kinds.iter().zip(&times).map(|(kind, times)| (kind.to_string(), times.json())).collect();
        std::fs::write(&out, format!("{}\n", json!({ "theorems": theorems, "workers": 1, "latency": found }))).unwrap();
    }
    assert!(theorems > 0 && times[0].at(0.95) < Duration::from_secs(60).as_secs_f64());
}
