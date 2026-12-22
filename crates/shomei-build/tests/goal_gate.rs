//! M2.1 gate (`roadmap/milestones.md`): the goals after each tactic are the host's.
//!
//! The host writes the goals after each tactic of a file as terms (premise V5), Shomei records its own while it
//! elaborates the proofs, and the two are compared step by step: as many goals, in the same order, with the same
//! hypotheses and the same target.
//!
//! The official Lean toolchain is required: it builds the projects and writes the goals.

use shomei_build::{
    ProjectOptions, check_project,
    goals::{GoalReport, check_goals},
    project::KernelPolicy,
    statements::StatementOptions,
};
use shomei_host::{Host, HostKind, Workspace};
use std::{
    path::{Path, PathBuf},
    time::Duration,
};

const TIMEOUT: Duration = Duration::from_secs(4 * 3600);

fn required() -> bool {
    std::env::var_os("SHOMEI_REQUIRE_GATES").is_some()
}

fn host() -> Option<Host> {
    match Host::discover(Some(HostKind::Lean)) {
        Ok(host) => Some(host),
        Err(e) => {
            assert!(!required(), "the official Lean toolchain is required: {e}");
            eprintln!("[goals] NOT RUN: {e}");
            None
        }
    }
}

fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_dir(&entry.path(), &target);
        } else {
            std::fs::copy(entry.path(), &target).unwrap();
        }
    }
}

fn show(what: &str, report: &GoalReport) {
    println!("[goals] {what}: {}", report.summary());
    let mut kinds: Vec<(&String, &usize)> = report.differing.iter().collect();
    kinds.sort_by(|a, b| b.1.cmp(a.1));
    for (kind, count) in kinds.iter().take(20) {
        println!("[goals] {what}: {count:6} steps of `{kind}` differ");
        for example in report.examples.get(*kind).into_iter().flatten() {
            println!("[goals] {what}:     {example}");
        }
    }
    for example in report.unmatched_examples.iter().take(40) {
        println!("[goals] {what}:     {example}");
    }
    for (label, kinds) in [("recorded unevenly", &report.uneven_kinds), ("the host has none of", &report.without_host_kinds)] {
        let mut kinds: Vec<(&String, &usize)> = kinds.iter().collect();
        kinds.sort_by(|a, b| b.1.cmp(a.1));
        for (kind, count) in kinds.iter().take(8) {
            println!("[goals] {what}: {count:6} × {label}: {kind}");
        }
    }
}

/// The tactics of the first tier on a small project: every step of every proof leaves the goals Lean leaves.
#[test]
fn the_goals_after_each_step_are_the_hosts() {
    let Some(host) = host() else { return };
    let dir = std::env::temp_dir().join(format!("shomei-m21-goals-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    copy_dir(&Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/tactics"), &dir);
    let ws = Workspace::resolve(&dir, &host.lean).unwrap();
    let checked = check_project(&host, &ws, &ProjectOptions { kernel: KernelPolicy::EachDecl, reuse_modules: false, ..ProjectOptions::default() }).unwrap();
    for decl in checked.modules.iter().flat_map(|m| &m.decls).filter(|d| d.origin.name() == "proofBody") {
        println!("[goals] fixture: the host's proof stands for {}: {}", decl.name, decl.reason.as_deref().unwrap_or(""));
    }
    assert!(checked.discrepancies.is_empty(), "{:?}", checked.discrepancies);
    let report = check_goals(&host, &ws, &StatementOptions { timeout: TIMEOUT, ..StatementOptions::default() }, 2).unwrap();
    show("fixture", &report);
    assert_eq!(report.steps - report.agreeing, 0, "a step leaves other goals than Lean's");
    // Every theorem of the two files is proved by Shomei, and its steps are found in the host's record.
    assert_eq!(checked.totals().own, 84, "{}", checked.summary());
    assert_eq!(report.theorems, 84);
    assert_eq!(report.theorems_agreeing, report.theorems);
    assert_eq!(report.theorems_paired, 0, "a constant a proof makes has another name than the host's");
    assert!(report.steps >= 600, "{}", report.steps);
    // The steps are the nodes of the info trees, which are Lean's: both sides record the same tactics, as often.
    assert_eq!((report.uneven, report.without_host), (0, 0), "the tactics recorded are not the host's");
    assert!(report.failed >= 3, "{}", report.failed);
    let _ = std::fs::remove_dir_all(&dir);
}

/// `n` rewrites of one shape by one `simp`: a balanced tree of conjunctions of `(a + i) + 0 = a + i`.
fn rewrites(n: usize) -> String {
    fn tree(from: usize, to: usize) -> String {
        if to - from == 1 {
            return format!("a + {from} + 0 = a + {from}");
        }
        let middle = (from + to) / 2;
        format!("({}) ∧ ({})", tree(from, middle), tree(middle, to))
    }
    format!("theorem Tac.many (a : Nat) : {} := by simp only [Nat.add_zero, and_self]", tree(0, n))
}

/// `simp` on rewrites of one shape repeated: the time grows with their number, not faster.
#[test]
fn simp_takes_time_in_proportion_to_the_rewrites() {
    use shomei_build::{pack_build::locate, project::{dependency_roots, project_modules}, server::{Limits, Server, Status}};
    let Some(host) = host() else { return };
    let dir = std::env::temp_dir().join(format!("shomei-m21-simp-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    copy_dir(&Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/tactics"), &dir);
    let ws = Workspace::resolve(&dir, &host.lean).unwrap();
    check_project(&host, &ws, &ProjectOptions { kernel: KernelPolicy::Skip, ..ProjectOptions::default() }).unwrap();
    let pack = locate(&ws, &dependency_roots(&ws, &host, &project_modules(&ws, &[]).unwrap()).unwrap()).unwrap().pack;
    let _ = std::fs::remove_dir_all(&dir);
    let server = Server::new(1, None);
    let snapshot = server.open(&pack, &[]).unwrap();
    // Warm: the first request elaborates the snapshot's text and loads what `simp` needs.
    assert_eq!(server.check(snapshot, &rewrites(8), &Limits::default(), false).unwrap().status(), Status::Checked);
    let time = |n: usize| -> f64 {
        let source = rewrites(n);
        let best = (0..3)
            .map(|_| {
                let checked = server.check(snapshot, &source, &Limits::default(), false).unwrap();
                assert_eq!(checked.status(), Status::Checked, "{n} rewrites: {:?}", checked.commands.iter().flat_map(|c| &c.messages).take(2).collect::<Vec<_>>());
                checked.seconds
            })
            .fold(f64::INFINITY, f64::min);
        println!("[goals] simp: {n:5} rewrites in {:.1} ms ({:.1} µs a rewrite)", best * 1e3, best * 1e6 / n as f64);
        best
    };
    let (small, large) = (time(256), time(2048));
    time(1024);
    // Eight times the rewrites: eight times the time, with room for the noise of small numbers; sixty-four
    // times would be the square.
    assert!(large < small * 20.0, "{:.1} ms for 256 rewrites, {:.1} ms for 2048", small * 1e3, large * 1e3);
}

fn corpora_dir() -> PathBuf {
    match std::env::var_os("SHOMEI_CORPORA") {
        Some(dir) => PathBuf::from(dir),
        None => PathBuf::from(std::env::var_os("HOME").unwrap()).join(".cache/shomei/corpora"),
    }
}

fn corpora() -> Vec<String> {
    match std::env::var("SHOMEI_CORPUS") {
        Ok(list) => list.split(',').map(str::to_string).collect(),
        Err(_) => ["cedar", "con-nf", "pfr", "flt", "pnt"].map(str::to_string).to_vec(),
    }
}

fn pack_roots(dir: &Path) -> Option<Vec<String>> {
    let manifest = std::fs::read_to_string(dir.join("lake-manifest.json")).ok()?;
    manifest.contains("\"mathlib\"").then(|| vec!["Lean".to_string(), "Mathlib".to_string(), "Std".to_string()])
}

/// The same over the corpora, for the theorems Shomei proves itself.
#[test]
#[ignore = "has the host elaborate whole projects once more; run by scripts/gate.sh M2.1"]
fn the_goals_of_the_corpora_are_the_hosts() {
    let Some(host) = host() else { return };
    let (mut steps, mut agreeing) = (0, 0);
    for name in corpora() {
        let dir = corpora_dir().join(&name);
        if !dir.is_dir() {
            assert!(!required(), "the corpus {name} is not at {}", dir.display());
            println!("[goals] {name}: NOT RUN: no checkout at {}", dir.display());
            continue;
        }
        let ws = Workspace::resolve(&dir, &host.lean).unwrap();
        let roots = pack_roots(&dir);
        check_project(&host, &ws, &ProjectOptions { kernel: KernelPolicy::Skip, stages: false, reuse_modules: false, pack_roots: roots.clone(), timeout: TIMEOUT, ..ProjectOptions::default() }).unwrap();
        let only = std::env::var("SHOMEI_ONLY").map(|v| v.split(',').map(str::to_string).collect()).unwrap_or_default();
        let jobs = std::env::var("SHOMEI_JOBS").ok().and_then(|j| j.parse().ok()).unwrap_or(6);
        let report = check_goals(&host, &ws, &StatementOptions { pack_roots: roots, only, timeout: TIMEOUT, ..StatementOptions::default() }, jobs).unwrap();
        show(&name, &report);
        steps += report.steps;
        agreeing += report.agreeing;
    }
    println!("[goals] all: {steps} steps compared, {agreeing} agree, {} differ", steps - agreeing);
    assert_eq!(steps - agreeing, 0, "a step leaves other goals than Lean's");
}
