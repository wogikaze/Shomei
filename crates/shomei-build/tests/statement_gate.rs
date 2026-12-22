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
    rejections::{MutantOptions, MutantReport, OfficialReport, check_mutants, check_official, lean_files},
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
    for theorem in report.theorems.iter().filter(|t| matches!(t.verdict, Verdict::Failed(_))).take(limit) {
        let Verdict::Failed(reason) = &theorem.verdict else { continue };
        println!("[statements] {what}: failed: {}:{}: {}: {}", theorem.module, theorem.line, theorem.name, reason.lines().next().unwrap_or(""));
    }
    for error in report.scope_errors.iter().take(limit) {
        println!("[statements] {what}: scope command: {error}");
    }
    for error in report.adoption_errors.iter().take(limit) {
        println!("[statements] {what}: adoption: {error}");
    }
    println!("[statements] {what}: {} files have statements left out after a command that was not followed", report.taints.len());
    for taint in report.taints.iter().take(limit) {
        println!("[statements] {what}: left out after {taint}");
    }
    if report.tactic_attribute_errors != 0 {
        println!("[statements] {what}: {} local attributes that only tactics read were not applied", report.tactic_attribute_errors);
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
    assert_eq!(report.modules, 5);
    // A command that runs code: the statements after it in its file are left to the host.
    let after_code = report.theorems.iter().find(|t| t.name == "after_code").expect("the theorem after `run_cmd`");
    assert!(matches!(&after_code.verdict, Verdict::Unsupported(why) if why.contains("runs code")), "{:?}", after_code.verdict);
    assert_eq!(report.taints.len(), 1, "{:?}", report.taints);
    assert_eq!(tally.agrees, report.theorems.len() - 1, "every other statement of the fixture is within what Shomei supports");
    assert_eq!(report.theorems.len(), 49);

    // The statements that pass, broken: what the host rejects of them, Shomei does not accept.
    let plan = MutantOptions { modules: 10, theorems: 100, each: 3, ..MutantOptions::default() };
    let broken = check_mutants(&host, &ws, &StatementOptions { timeout: TIMEOUT, ..StatementOptions::default() }, &report, &plan).unwrap();
    show_mutants("fixture", &broken);
    assert!(broken.violations().is_empty(), "Shomei accepted a statement the host rejects (S1)");
    assert_eq!(broken.not_read, 0, "the statements put into a file are read as they were put in");
    assert_eq!(broken.not_placed, 0, "the host accepts each statement as written where it was put");
    let rejected = broken.broken().filter(|m| m.host_rejects).count();
    assert!(rejected >= 40, "the host rejects {rejected} of the broken statements: too few to say anything");
    // Each statement as written is the statement Shomei made before: accepted where it was put.
    let written: Vec<_> = broken.mutants.iter().filter(|m| m.change == "as written").collect();
    assert!(written.len() >= 40 && written.iter().all(|m| m.shomei == shomei_build::rejections::Taken::Accepted), "{written:?}");
    let _ = std::fs::remove_dir_all(&dir);
}

fn show_mutants(what: &str, report: &MutantReport) {
    println!("[rejections] {what}: {}", report.summary());
    let mut by_change: std::collections::BTreeMap<&str, (usize, usize)> = Default::default();
    for mutant in report.broken() {
        let entry = by_change.entry(mutant.change).or_default();
        entry.0 += 1;
        entry.1 += usize::from(mutant.host_rejects);
    }
    for (change, (made, rejected)) in by_change {
        println!("[rejections] {what}: {made:5} × {change}: the host rejects {rejected}");
    }
    for mutant in report.violations() {
        println!("[rejections] {what}: ACCEPTED {}:{}: {} ({}): {}", mutant.module, mutant.line, mutant.theorem, mutant.change, mutant.text);
    }
}

fn show_official(report: &OfficialReport) {
    println!("[rejections] lean tests: {}", report.summary());
    for case in report.violations() {
        println!("[rejections] lean tests: ACCEPTED {}:{}: {}", case.file, case.line, case.name);
    }
    for file in &report.crashes {
        println!("[rejections] lean tests: CRASH {file}");
    }
}

/// A project of classes that inherit in diamonds, `depth` of them stacked: `A k` extends `B k` and `C k`, which
/// both extend `A (k - 1)`.  From an instance of `A k` there are `2 ^ k` paths down to `A 0`.  For each depth of
/// `depths` there are theorems whose statements need an instance of `A 0` from one of `A depth`.
fn diamonds(dir: &Path, depth: usize, depths: &[usize], each: usize) {
    let mut text = String::from("class A0 (α : Type) where\n  a0 : α\n\n");
    for k in 1..=depth {
        let below = k - 1;
        text.push_str(&format!("class B{k} (α : Type) extends A{below} α where\n  b{k} : α\n\n"));
        text.push_str(&format!("class C{k} (α : Type) extends A{below} α where\n  c{k} : α\n\n"));
        text.push_str(&format!("class A{k} (α : Type) extends B{k} α, C{k} α where\n  a{k} : α\n\n"));
    }
    for &d in depths {
        for i in 0..each {
            text.push_str(&format!("theorem down_{d}_{i} (α : Type) [A{d} α] : (A0.a0 : α) = A0.a0 := rfl\n\n"));
        }
    }
    std::fs::create_dir_all(dir).unwrap();
    std::fs::write(dir.join("Dia.lean"), text).unwrap();
    std::fs::write(dir.join("lakefile.toml"), "name = \"dia\"\ndefaultTargets = [\"Dia\"]\n\n[[lean_lib]]\nname = \"Dia\"\n").unwrap();
    std::fs::copy(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/statements/lean-toolchain"), dir.join("lean-toolchain")).unwrap();
}

/// M1.2: with tabled resolution, finding an instance through stacked diamonds takes time linear in their number,
/// not in the number of paths.
#[test]
fn instances_through_diamonds_are_found_in_linear_time() {
    let Some(host) = host() else { return };
    let dir = std::env::temp_dir().join(format!("shomei-m12-diamonds-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let depths = [6usize, 12, 24];
    let each = 9;
    diamonds(&dir, 24, &depths, each);
    let ws = Workspace::resolve(&dir, &host.lean).unwrap();
    let options = ProjectOptions { kernel: KernelPolicy::Skip, ..ProjectOptions::default() };
    check_project(&host, &ws, &options).unwrap();
    let report = check_statements(&host, &ws, &StatementOptions { timeout: TIMEOUT, ..StatementOptions::default() }).unwrap();
    show("diamonds", &report);
    let tally = report.tally();
    assert_eq!(tally.agrees, depths.len() * each, "every statement is the host's");
    // The median time of the statements of each depth.
    let median = |depth: usize| -> f64 {
        let prefix = format!("down_{depth}_");
        let mut times: Vec<f64> = report.theorems.iter().filter(|t| t.name.starts_with(&prefix)).map(|t| t.seconds).collect();
        times.sort_by(|a, b| a.partial_cmp(b).unwrap());
        times[times.len() / 2]
    };
    let times: Vec<f64> = depths.iter().map(|&d| median(d)).collect();
    for (depth, time) in depths.iter().zip(&times) {
        println!("[statements] diamonds: depth {depth:2}: {:.3} ms a statement, {} paths", time * 1e3, 1u64 << depth);
    }
    // Twice the depth is 64 and then 4096 times the paths.  Linear would be twice the time; what is asked is that
    // the time stays within a small multiple of that (the classes get wider with the depth, so each step costs more).
    assert!(times[1] < times[0] * 8.0 + 2e-3, "depth 12 takes {:.2} times depth 6", times[1] / times[0]);
    assert!(times[2] < times[1] * 8.0 + 2e-3, "depth 24 takes {:.2} times depth 12", times[2] / times[1]);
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

/// M1.2, the test of rejection on the corpora: statements that pass are broken mechanically, and what the host
/// rejects of them Shomei does not accept.
#[test]
#[ignore = "elaborates the statements of whole projects twice and has the host elaborate files; run by scripts/gate.sh M1.2"]
fn what_the_host_rejects_of_broken_statements_is_not_accepted() {
    let Some(host) = host() else { return };
    let (mut made, mut rejected, mut violations, mut run) = (0, 0, 0, 0);
    for name in corpora() {
        let dir = corpora_dir().join(&name);
        if !dir.is_dir() {
            assert!(!required(), "the corpus {name} is not at {}", dir.display());
            println!("[rejections] {name}: NOT RUN: no checkout at {}", dir.display());
            continue;
        }
        let ws = Workspace::resolve(&dir, &host.lean).unwrap();
        let roots = pack_roots(&dir);
        let project = ProjectOptions { kernel: KernelPolicy::Skip, pack_roots: roots.clone(), timeout: TIMEOUT, ..ProjectOptions::default() };
        check_project(&host, &ws, &project).unwrap();
        let options = StatementOptions { pack_roots: roots, timeout: TIMEOUT, ..StatementOptions::default() };
        let report = check_statements(&host, &ws, &options).unwrap();
        let broken = check_mutants(&host, &ws, &options, &report, &MutantOptions::default()).unwrap();
        show_mutants(&name, &broken);
        run += 1;
        made += broken.broken().count();
        rejected += broken.broken().filter(|m| m.host_rejects).count();
        violations += broken.violations().len();
    }
    println!("[rejections] all: {made} broken statements, the host rejects {rejected}, Shomei accepts {violations} of those");
    assert_eq!(violations, 0, "Shomei accepted a statement the host rejects (S1)");
    assert!(!required() || rejected >= 200 * run, "the host rejects {rejected} broken statements of {run} projects: too few to say anything");
}

/// Lean's own tests of errors (`tests/elab_fail` of the toolchain's revision; `scripts/corpus.sh` fetches them).
fn lean_tests() -> PathBuf {
    match std::env::var_os("SHOMEI_LEAN_TESTS") {
        Some(dir) => PathBuf::from(dir),
        None => corpora_dir().join("lean4-tests/tests/elab_fail"),
    }
}

/// M1.2, the test of rejection on Lean's tests: as far as Shomei elaborates a test file itself, a statement the
/// host has an error for is not one Shomei makes.
#[test]
#[ignore = "has the host elaborate Lean's tests of errors; run by scripts/gate.sh M1.2"]
fn what_the_host_rejects_of_leans_tests_is_not_accepted() {
    let Some(host) = host() else { return };
    let tests = lean_tests();
    let files = lean_files(&tests);
    if files.is_empty() {
        assert!(!required(), "Lean's tests are not at {}", tests.display());
        println!("[rejections] lean tests: NOT RUN: nothing at {}", tests.display());
        return;
    }
    // A project of nothing: its pack is Lean's own libraries.
    let dir = std::env::temp_dir().join(format!("shomei-m12-official-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Empty.lean"), "import Lean
").unwrap();
    std::fs::write(dir.join("lakefile.toml"), "name = \"empty\"\ndefaultTargets = [\"Empty\"]\n\n[[lean_lib]]\nname = \"Empty\"\n").unwrap();
    std::fs::copy(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/statements/lean-toolchain"), dir.join("lean-toolchain")).unwrap();
    let ws = Workspace::resolve(&dir, &host.lean).unwrap();
    check_project(&host, &ws, &ProjectOptions { kernel: KernelPolicy::Skip, ..ProjectOptions::default() }).unwrap();
    let options = StatementOptions { timeout: TIMEOUT, ..StatementOptions::default() };
    let report = check_official(&host, &ws, &options, &files, 8, Duration::from_secs(120)).unwrap();
    show_official(&report);
    assert!(report.violations().is_empty(), "Shomei accepted a statement the host rejects (S1)");
    assert!(report.crashes.is_empty(), "Shomei stopped with a panic");
    let _ = std::fs::remove_dir_all(&dir);
}
