//! M1.2 gate (`roadmap/milestones.md`): the statements of theorems are
//! elaborated by Shomei and are the host's.
//!
//! - A small project (`tests/fixtures/statements`) is elaborated theorem
//!   by theorem: every statement Shomei makes is the statement the host
//!   made, with the same universe parameters, binder names and binder
//!   kinds (S2), and Shomei makes no statement the host has none for (S1).
//! - The same over the group-1 corpora (ignored: `scripts/gate.sh M1.2`),
//!   where what Shomei does not support yet is counted and no statement
//!   may differ.
//!
//! The official Lean toolchain is required: it builds the projects and
//! writes what the statements are compared with.

use shomei_build::{
    ProjectOptions, check_project,
    project::KernelPolicy,
    statements::{StatementOptions, StatementReport, Verdict, check_statements},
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
            eprintln!("[statements] NOT RUN: {e}");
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

fn show(what: &str, report: &StatementReport) {
    println!("[statements] {what}: {}", report.summary());
    for (reason, count) in report.reasons().iter().take(40) {
        println!("[statements] {what}: {count:6} × {}", reason.chars().take(200).collect::<String>());
    }
    let limit: usize = std::env::var("SHOMEI_SHOW_ERRORS").ok().and_then(|v| v.parse().ok()).unwrap_or(20);
    for theorem in report.theorems.iter().filter(|t| matches!(t.verdict, Verdict::Differs(_) | Verdict::NotInHost)).take(limit) {
        println!("[statements] {what}: {}:{}: {}: {:?}", theorem.module, theorem.line, theorem.name, theorem.verdict);
    }
    for error in report.scope_errors.iter().take(limit) {
        println!("[statements] {what}: scope command: {error}");
    }
    for error in report.adoption_errors.iter().take(limit) {
        println!("[statements] {what}: adoption: {error}");
    }
    println!(
        "[statements] {what}: of the host's, {} constants and {} records had no command found for them",
        report.unplaced_constants, report.unplaced_records
    );
}

#[test]
fn the_statements_of_a_project_are_the_hosts() {
    let Some(host) = host() else { return };
    let dir = std::env::temp_dir().join(format!("shomei-m12-statements-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    copy_dir(&Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/statements"), &dir);
    let ws = Workspace::resolve(&dir, &host.lean).unwrap();
    // The host builds the project and writes what its modules hold.
    let options = ProjectOptions { kernel: KernelPolicy::Skip, ..ProjectOptions::default() };
    check_project(&host, &ws, &options).unwrap();
    let report = check_statements(&host, &ws, &StatementOptions { timeout: TIMEOUT, ..StatementOptions::default() }).unwrap();
    show("fixture", &report);
    for theorem in &report.theorems {
        if theorem.verdict != Verdict::Agrees {
            let verdict = match &theorem.verdict {
                Verdict::Differs(d) => format!("differs: {d}"),
                other => format!("{other:?}"),
            };
            println!("[statements] fixture: {}:{}: {}: {verdict}", theorem.module, theorem.line, theorem.name);
        }
    }
    let tally = report.tally();
    assert_eq!(tally.differs, 0, "a statement differs from the host's (S2)");
    assert_eq!(tally.not_in_host, 0, "a statement the host has none for (S1)");
    assert!(report.scope_errors.is_empty(), "a scope command ended in an error");
    assert!(report.adoption_errors.is_empty(), "something of the host's could not be taken up");
    assert_eq!(report.modules, 3);
    assert_eq!(tally.agrees, report.theorems.len(), "every statement of the fixture is within what Shomei supports");
    assert_eq!(report.theorems.len(), 35);
    let _ = std::fs::remove_dir_all(&dir);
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
    dir.join("lake-manifest.json").is_file().then(|| ()).and_then(|()| {
        let manifest = std::fs::read_to_string(dir.join("lake-manifest.json")).ok()?;
        manifest.contains("\"mathlib\"").then(|| vec!["Lean".to_string(), "Mathlib".to_string(), "Std".to_string()])
    })
}

#[test]
#[ignore = "elaborates the statements of whole projects; run by scripts/gate.sh M1.2"]
fn the_statements_of_the_corpora_are_the_hosts() {
    let Some(host) = host() else { return };
    let mut total = shomei_build::statements::Tally::default();
    let mut theorems = 0;
    for name in corpora() {
        let dir = corpora_dir().join(&name);
        if !dir.is_dir() {
            assert!(!required(), "the corpus {name} is not at {}", dir.display());
            println!("[statements] {name}: NOT RUN: no checkout at {}", dir.display());
            continue;
        }
        let ws = Workspace::resolve(&dir, &host.lean).unwrap();
        let roots = pack_roots(&dir);
        let project = ProjectOptions { kernel: KernelPolicy::Skip, pack_roots: roots.clone(), timeout: TIMEOUT, ..ProjectOptions::default() };
        check_project(&host, &ws, &project).unwrap();
        let only = std::env::var("SHOMEI_ONLY").map(|v| v.split(',').map(str::to_string).collect()).unwrap_or_default();
        let options = StatementOptions { pack_roots: roots, only, timeout: TIMEOUT, ..StatementOptions::default() };
        let report = check_statements(&host, &ws, &options).unwrap();
        show(&name, &report);
        let tally = report.tally();
        total.agrees += tally.agrees;
        total.differs += tally.differs;
        total.unsupported += tally.unsupported;
        total.failed += tally.failed;
        total.not_in_host += tally.not_in_host;
        theorems += report.theorems.len();
    }
    println!(
        "[statements] all: {theorems} theorems: {} agree ({:.1} %), {} differ, {} not in the host, {} unsupported, {} failed",
        total.agrees,
        100.0 * total.agrees as f64 / theorems.max(1) as f64,
        total.differs,
        total.not_in_host,
        total.unsupported,
        total.failed
    );
    assert_eq!(total.differs, 0, "a statement differs from the host's (S2)");
    assert_eq!(total.not_in_host, 0, "a statement the host has none for (S1)");
}
