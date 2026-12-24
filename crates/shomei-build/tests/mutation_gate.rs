//! M2.2 gate (`roadmap/milestones.md`, 証明破壊による過剰受理の検査): Shomei does not take for its own a theorem
//! whose proof was changed so that the official Lean rejects it (S1).
//!
//! The proofs that pass are changed one step at a time (a tactic left out, a relation or a number changed, an
//! item taken from a list, a name put for another or for its sibling, a hypothesis cleared, another claim put to the
//! same tactic), the official Lean judges every changed proof, and Shomei
//! checks the project with the changed texts (`shomei_build::mutation`).
//!
//! The official Lean toolchain is required.

use shomei_build::{ProjectOptions, check_project, mutation::check_mutations, project::KernelPolicy};
use shomei_host::{Host, HostKind, Workspace};
use std::{
    path::{Path, PathBuf},
    time::Duration,
};

mod support;

const TIMEOUT: Duration = Duration::from_secs(4 * 3600);

fn required() -> bool {
    std::env::var_os("SHOMEI_REQUIRE_GATES").is_some()
}

fn host() -> Option<Host> {
    match Host::discover(Some(HostKind::Lean)) {
        Ok(host) => Some(host),
        Err(e) => {
            assert!(!required(), "the official Lean toolchain is required: {e}");
            eprintln!("[mutants] NOT RUN: {e}");
            None
        }
    }
}

fn show(what: &str, report: &shomei_build::mutation::MutationReport) {
    println!("[mutants] {what}: {}", report.summary());
    for (kind, (made, rejected)) in &report.kinds {
        println!("[mutants] {what}: {made:6} × {kind}, {rejected} rejected by the host");
    }
    for example in report.unmatched_examples.iter().take(20) {
        println!("[mutants] {what}: not told apart: {example}");
    }
    let mut weaker: Vec<_> = report.host_only.iter().collect();
    weaker.sort_by_key(|(_, (count, _))| std::cmp::Reverse(*count));
    for (reason, (count, example)) in weaker {
        println!("[mutants] {what}: the host alone: {count:5} × {reason}   (e.g. {example})");
    }
    for violation in report.violations.iter() {
        println!("[mutants] {what}: TAKEN THOUGH REJECTED {violation}");
    }
}

/// The tactics of the first tier on the small project: of the changed proofs Lean rejects, Shomei takes none.
#[test]
fn a_broken_proof_of_the_fixture_is_not_taken() {
    let Some(host) = host() else { return };
    let dir = support::fixture("mutants-tactics", "crates/shomei-build/tests/fixtures/tactics");
    let ws = Workspace::resolve(&dir, &host.lean).unwrap();
    let options = ProjectOptions { kernel: KernelPolicy::EachDecl, reuse_modules: false, timeout: TIMEOUT, ..ProjectOptions::default() };
    check_project(&host, &ws, &options).unwrap();
    let report = check_mutations(&host, &ws, &options, 8, 3).unwrap();
    show("fixture", &report);
    assert!(report.violations.is_empty(), "Shomei takes a proof the host rejects");
    // The changes do break proofs, and the theorems are found in both results.
    assert!(report.mutants >= 300, "{}", report.mutants);
    assert!(report.host_rejects * 2 >= report.mutants, "{} of {} rejected", report.host_rejects, report.mutants);
    assert_eq!(report.unmatched, 0);
}

fn corpora_dir() -> PathBuf {
    match std::env::var_os("SHOMEI_CORPORA") {
        Some(dir) => PathBuf::from(dir),
        None => PathBuf::from(std::env::var_os("HOME").unwrap()).join(".cache/shomei/corpora"),
    }
}

fn pack_roots(dir: &Path) -> Option<Vec<String>> {
    let manifest = std::fs::read_to_string(dir.join("lake-manifest.json")).ok()?;
    manifest.contains("\"mathlib\"").then(|| vec!["Lean".to_string(), "Mathlib".to_string(), "Std".to_string()])
}

fn rounds_and_jobs(rounds: usize) -> (usize, usize) {
    let number = |name: &str| std::env::var(name).ok().and_then(|n| n.parse().ok());
    (number("SHOMEI_ROUNDS").unwrap_or(rounds), number("SHOMEI_JOBS").unwrap_or(6))
}

/// The decision procedures, on the project of `mathlib_gate`: every kind of change to every theorem.
#[test]
#[ignore = "needs a built checkout of a corpus that imports Mathlib; run by scripts/gate.sh M2.2"]
fn a_broken_proof_of_the_mathlib_fixture_is_not_taken() {
    let Some(host) = host() else { return };
    if !corpora_dir().join("pfr/.lake/packages/mathlib").is_dir() {
        assert!(!required(), "no built checkout of PFR under {}", corpora_dir().display());
        println!("[mutants] mathlib: NOT RUN: no built checkout of PFR under {}", corpora_dir().display());
        return;
    }
    let dir = support::cache_dir("mathlib-tactics");
    let made = std::process::Command::new("bash").arg(support::repository().join("scripts/mathlib-fixture.sh")).arg(&dir).arg("--copy").output().unwrap();
    assert!(made.status.success(), "{}", String::from_utf8_lossy(&made.stderr));
    let ws = Workspace::resolve(&dir, &host.lean).unwrap();
    let targets: Vec<String> = std::env::var("SHOMEI_ONLY").map(|v| v.split(',').map(str::to_string).collect()).unwrap_or_default();
    let options = ProjectOptions { kernel: KernelPolicy::EachDecl, reuse_modules: false, pack_roots: pack_roots(&dir), timeout: TIMEOUT, targets, ..ProjectOptions::default() };
    check_project(&host, &ws, &options).unwrap();
    let (rounds, jobs) = rounds_and_jobs(8);
    let report = check_mutations(&host, &ws, &options, rounds, jobs).unwrap();
    show("mathlib", &report);
    assert!(report.violations.is_empty(), "Shomei takes a proof the host rejects");
    assert_eq!(report.unmatched, 0);
}

/// The same over the corpora (`SHOMEI_CORPUS`, `SHOMEI_ROUNDS`, `SHOMEI_ONLY`).
#[test]
#[ignore = "has the host judge every file of whole projects several times; run by scripts/gate.sh M2.2"]
fn a_broken_proof_of_the_corpora_is_not_taken() {
    let Some(host) = host() else { return };
    let names = match std::env::var("SHOMEI_CORPUS") {
        Ok(list) => list.split(',').map(str::to_string).collect(),
        Err(_) => ["cedar", "con-nf", "pfr", "flt", "pnt"].map(str::to_string).to_vec(),
    };
    let (rounds, jobs) = rounds_and_jobs(8);
    let mut violations = 0;
    for name in names {
        let dir = corpora_dir().join(&name);
        if !dir.is_dir() {
            assert!(!required(), "the corpus {name} is not at {}", dir.display());
            println!("[mutants] {name}: NOT RUN: no checkout at {}", dir.display());
            continue;
        }
        let ws = Workspace::resolve(&dir, &host.lean).unwrap();
        let targets: Vec<String> = std::env::var("SHOMEI_ONLY").map(|v| v.split(',').map(str::to_string).collect()).unwrap_or_default();
        let options = ProjectOptions { allow_compiler_trust: true, pack_roots: pack_roots(&dir), timeout: TIMEOUT, reuse_modules: false, targets, ..ProjectOptions::default() };
        check_project(&host, &ws, &options).unwrap();
        let report = check_mutations(&host, &ws, &options, rounds, jobs).unwrap();
        show(&name, &report);
        violations += report.violations.len();
    }
    assert_eq!(violations, 0, "Shomei takes a proof the host rejects");
}

/// For looking into one changed file: `SHOMEI_CHANGED=MODULE=PATH` puts the text at `PATH` in the place of the
/// module's source in the project of `SHOMEI_PROJECT`, and what becomes of its theorems is printed.
#[test]
#[ignore = "for looking into one changed file"]
fn one_changed_file() {
    let (Some(host), Ok(changed), Ok(dir)) = (host(), std::env::var("SHOMEI_CHANGED"), std::env::var("SHOMEI_PROJECT")) else { return };
    let (module, path) = changed.split_once('=').unwrap();
    let ws = Workspace::resolve(Path::new(&dir), &host.lean).unwrap();
    let options = ProjectOptions { allow_compiler_trust: true, pack_roots: pack_roots(Path::new(&dir)), timeout: TIMEOUT, targets: vec![module.to_string()], ..ProjectOptions::default() };
    check_project(&host, &ws, &options).unwrap();
    let overlay = [(module.to_string(), std::fs::read_to_string(path).unwrap())].into_iter().collect();
    let report = check_project(&host, &ws, &ProjectOptions { overlay: Some(std::sync::Arc::new(overlay)), reuse_modules: false, ..options }).unwrap();
    for d in report.modules.iter().filter(|m| m.name == module).flat_map(|m| &m.decls).filter(|d| d.kind == "thm") {
        println!("{} {} {}", d.origin.name(), d.name, d.reason.as_deref().unwrap_or(""));
    }
}
