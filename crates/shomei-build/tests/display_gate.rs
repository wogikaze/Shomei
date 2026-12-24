//! M1.4 gate (`roadmap/milestones.md`): terms written out read back as
//! the terms they are.
//!
//! The statements of theorems and parts of them are written in the form
//! that is meant to read back, read back, and marked when what comes out
//! is the term.  A marked text is read by a second reader, which must find
//! the same term.  What is measured is the share of texts that are marked
//! (premise V12).
//!
//! The official Lean toolchain is required: it builds the projects.

use shomei_build::{
    ProjectOptions, check_project,
    display::{DisplayReport, check_display},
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
            eprintln!("[display] NOT RUN: {e}");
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

fn show(what: &str, report: &DisplayReport) {
    println!("[display] {what}: {}", report.summary());
    let mut reasons: Vec<(&String, &usize)> = report.reasons.iter().collect();
    reasons.sort_by(|a, b| b.1.cmp(a.1));
    for (reason, count) in reasons.iter().take(12) {
        println!("[display] {what}: {count:6} × not marked: {reason}");
        if std::env::var_os("SHOMEI_SHOW_ERRORS").is_some() {
            for example in report.examples.get(*reason).into_iter().flatten() {
                println!("[display] {what}:     {example}");
            }
        }
    }
    let mut reasons: Vec<(&String, &usize)> = report.short_reasons.iter().collect();
    reasons.sort_by(|a, b| b.1.cmp(a.1));
    for (reason, count) in reasons.iter().take(12) {
        println!("[display] {what}: {count:6} × the short form does not read back: {reason}");
        if std::env::var_os("SHOMEI_SHOW_ERRORS").is_some() {
            for example in report.short_examples.get(*reason).into_iter().flatten() {
                println!("[display] {what}:     {example}");
            }
        }
    }
    for violation in report.violations.iter().take(10) {
        println!("[display] {what}: VIOLATION {violation}");
    }
}

/// The statements of a small project and their parts read back.
#[test]
fn statements_written_out_read_back() {
    let Some(host) = host() else { return };
    let dir = std::env::temp_dir().join(format!("shomei-m14-display-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    copy_dir(&Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/statements"), &dir);
    let ws = Workspace::resolve(&dir, &host.lean).unwrap();
    check_project(&host, &ws, &ProjectOptions { kernel: KernelPolicy::Skip, ..ProjectOptions::default() }).unwrap();
    let report = check_display(&host, &ws, &StatementOptions { timeout: TIMEOUT, ..StatementOptions::default() }, 6).unwrap();
    show("fixture", &report);
    assert!(report.violations.is_empty(), "a marked text did not read back as its term");
    assert!(report.statements >= 45, "{}", report.statements);
    assert!(report.statements_marked * 10 >= report.statements * 8, "{} of {} statements read back", report.statements_marked, report.statements);
    assert!(report.parts_marked * 10 >= report.parts * 8, "{} of {} parts read back", report.parts_marked, report.parts);
    // The theorems the sources declare are told from the ones made for definitions.
    assert!(report.written >= 40 && report.written <= report.statements, "{} of {} written in the sources", report.written, report.statements);
    assert!(report.written_marked * 10 >= report.written * 9, "{} of {} written statements read back", report.written_marked, report.written);
    // For a reader: declared notations are written as notations, implicit arguments are left out.
    let readable = |name: &str| report.readable.iter().find(|(n, _)| n == name).map(|(_, text)| text.as_str()).unwrap_or_else(|| panic!("no statement {name}"));
    for name in ["add_comm'", "Stm.Point.add_x", "Stm.oplus_x", "and_swap'", "Stm.weight_later"] {
        println!("[display] fixture: {name} : {}", readable(name));
    }
    assert_eq!(readable("add_comm'"), "∀ (a : Nat), ∀ (b : Nat), a + b = b + a");
    assert_eq!(readable("and_swap'"), "∀ {p : Prop}, ∀ {q : Prop}, p ∧ q → q ∧ p");
    assert!(readable("Stm.oplus_x").contains("p ⊕ₚ q"), "{}", readable("Stm.oplus_x"));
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
    let manifest = std::fs::read_to_string(dir.join("lake-manifest.json")).ok()?;
    manifest.contains("\"mathlib\"").then(|| vec!["Lean".to_string(), "Mathlib".to_string(), "Std".to_string()])
}

/// The same over the corpora: no marked text reads back as another term, and the share of marked texts is
/// reported.
#[test]
#[ignore = "writes out and reads back the statements of whole projects; run by scripts/gate.sh M1.4"]
fn the_statements_of_the_corpora_read_back() {
    let Some(host) = host() else { return };
    let (mut statements, mut marked, mut parts, mut parts_marked, mut violations) = (0, 0, 0, 0, 0);
    let (mut written, mut written_marked, mut unwritable) = (0, 0, 0);
    for name in corpora() {
        let dir = corpora_dir().join(&name);
        if !dir.is_dir() {
            assert!(!required(), "the corpus {name} is not at {}", dir.display());
            println!("[display] {name}: NOT RUN: no checkout at {}", dir.display());
            continue;
        }
        let ws = Workspace::resolve(&dir, &host.lean).unwrap();
        let roots = pack_roots(&dir);
        check_project(&host, &ws, &ProjectOptions { kernel: KernelPolicy::Skip, stages: false, reuse_modules: false, pack_roots: roots.clone(), timeout: TIMEOUT, ..ProjectOptions::default() }).unwrap();
        let only = std::env::var("SHOMEI_ONLY").map(|v| v.split(',').map(str::to_string).collect()).unwrap_or_default();
        let report = check_display(&host, &ws, &StatementOptions { pack_roots: roots, only, timeout: TIMEOUT, ..StatementOptions::default() }, 6).unwrap();
        show(&name, &report);
        statements += report.statements;
        marked += report.statements_marked;
        parts += report.parts;
        parts_marked += report.parts_marked;
        violations += report.violations.len();
        written += report.written;
        written_marked += report.written_marked;
        unwritable += report.unwritable;
    }
    println!(
        "[display] all: {statements} statements, {marked} read back ({:.1} %), of the {written} written in the sources {written_marked} ({:.1} %); {parts} parts, {parts_marked} read back ({:.1} %); {unwritable} texts not marked have what no text can write; {violations} violations",
        100.0 * marked as f64 / statements.max(1) as f64,
        100.0 * written_marked as f64 / written.max(1) as f64,
        100.0 * parts_marked as f64 / parts.max(1) as f64
    );
    assert_eq!(violations, 0, "a marked text did not read back as its term");
}

/// Goals with the frequent notations are shown as Lean shows them, and read back (D31, M4.1).
#[test]
#[ignore = "needs a corpus that imports Mathlib; run by scripts/gate.sh M4.1"]
fn goals_are_shown_as_lean_shows_them() {
    let Some(host) = host() else { return };
    let ws = Workspace::resolve(&corpora_dir().join("pfr"), &host.lean).unwrap();
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/display/Goals.lean");
    let text = std::fs::read_to_string(&file).unwrap();
    // What Lean shows: a message for each goal, in order.
    let messages = host.elaborate_file(&ws, &file, &[], TIMEOUT).unwrap();
    let lean: Vec<&str> = messages.iter().map(|m| m.text.trim_end()).collect();
    let goals: Vec<&str> = text.lines().filter_map(|l| l.strip_prefix("#goal ")).collect();
    assert_eq!(goals.len(), lean.len(), "{lean:?}");

    // What Shomei shows, over the pack of Mathlib.
    let roots = ["Lean", "Mathlib", "Std"].map(String::from);
    let pack = shomei_build::pack_build::locate(&ws, &roots).unwrap().pack;
    if !pack.is_file() {
        shomei_build::pack_build::build_pack(&host, &ws, &roots, &pack, &Default::default()).unwrap();
    }
    shomei_build::catalog::read_or_make(&ws, &pack, shomei_build::read::default_threads()).unwrap();
    let server = shomei_build::server::Server::new(1, None);
    let root = server.open(&pack, &["Mathlib".to_string()]).unwrap();
    let opened = server.check(root, "open MeasureTheory Filter Topology", &Default::default(), true).unwrap();
    let snapshot = opened.snapshot.expect("the scope is kept");
    let (mut different, mut lost) = (Vec::new(), Vec::new());
    for (goal, lean) in goals.iter().zip(&lean) {
        let shown = server.query_type(snapshot, &format!("(sorry : {goal})")).unwrap();
        if shown.readable != *lean {
            different.push(format!("{goal}\n    Lean:   {lean}\n    Shomei: {}", shown.readable));
        }
        if !shown.reads_back {
            lost.push(format!("{goal}\n    {}", shown.reparsable));
        }
        println!("[display] {}", shown.reparsable);
    }
    println!("[display] {} goals: {} shown as Lean shows them, {} read back", goals.len(), goals.len() - different.len(), goals.len() - lost.len());
    for line in different.iter().chain(&lost) {
        println!("[display] {line}");
    }
    assert!(different.is_empty() && lost.is_empty(), "{} goals shown differently, {} not read back", different.len(), lost.len());
}
