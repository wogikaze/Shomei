//! M3 gates (`roadmap/milestones.md`): the declarations that are no theorems, as Shomei makes them.
//!
//! Every command that declares something is elaborated by Shomei, and all it made (the constants with their universe
//! parameters, types and values up to proofs, how importers see them, what else the environment records) is held
//! against what the host made of the command.  What is not the same is a discrepancy, of which there must be none.
//!
//! The official Lean toolchain is required: it builds the projects.

mod support;

use shomei_build::statements::{DefinitionRecord, Made};
use shomei_build::{ProjectOptions, check_project, project::ProjectReport};
use shomei_host::{Host, HostKind, Workspace};
use std::{
    collections::BTreeMap,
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
            eprintln!("[definitions] NOT RUN: {e}");
            None
        }
    }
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

/// A reason without what is particular to the declaration: what is in quotes after the first, numbers.
fn kind_of(reason: &str) -> String {
    let mut parts = reason.split('`');
    let mut out = parts.next().unwrap_or_default().to_string();
    if let Some(first) = parts.next() {
        out.push('`');
        out.push_str(first);
        out.push('`');
    }
    out.chars().take(130).collect()
}

/// The commands of a project by kind and by what came of them, and why the ones that are not Shomei's are not.
fn census(what: &str, report: &ProjectReport) -> (usize, usize) {
    let definitions: &[DefinitionRecord] = &report.definitions;
    let mut kinds: BTreeMap<&str, [usize; 5]> = BTreeMap::new();
    let mut reasons: BTreeMap<String, (usize, String)> = BTreeMap::new();
    for d in definitions {
        let slot = match &d.made {
            Made::Own => 0,
            Made::Unsupported(_) => 1,
            Made::Failed(_) => 2,
            Made::Differs(_) => 3,
            Made::Inner(_) => 4,
        };
        kinds.entry(&d.kind).or_default()[slot] += 1;
        if let (Some(reason), true) = (d.made.reason(), slot < 3) {
            let entry = reasons.entry(kind_of(&reason)).or_insert((0, format!("{}:{} {}", d.module, d.line, d.name)));
            entry.0 += 1;
        }
    }
    for (kind, [own, unsupported, failed, differ, inner]) in &kinds {
        println!("[definitions] {what}: {kind:28} {own:5} own, {unsupported:4} unsupported, {failed:4} failed, {differ:4} differ, {inner:4} differ in inner lemmas");
    }
    let mut reasons: Vec<(String, (usize, String))> = reasons.into_iter().collect();
    reasons.sort_by(|a, b| b.1.0.cmp(&a.1.0));
    let shown: usize = std::env::var("SHOMEI_SHOW_REASONS").ok().and_then(|n| n.parse().ok()).unwrap_or(60);
    for (reason, (count, example)) in reasons.iter().take(shown) {
        println!("[definitions] {what}: {count:6} × {reason}   (e.g. {example})");
    }
    let differing = definitions.iter().filter_map(|d| match &d.made {
        Made::Differs(how) => Some((d, how, "DIFFERS")),
        Made::Inner(how) => Some((d, how, "inner lemmas differ")),
        _ => None,
    });
    let limit: usize = std::env::var("SHOMEI_SHOW_DIFFERENCES").ok().and_then(|n| n.parse().ok()).unwrap_or(60);
    for (d, how, word) in differing.take(limit) {
        println!("[definitions] {what}: {word} {}:{} {} ({}):", d.module, d.line, d.name, d.kind);
        how.lines().take(4).for_each(|l| println!("      {}", l.chars().take(400).collect::<String>()));
    }
    for discrepancy in report.discrepancies.iter().filter(|d| !d.contains("what Shomei made is not the host's")).take(20) {
        println!("[definitions] {what}: DISCREPANCY {discrepancy}");
    }
    let own = definitions.iter().filter(|d| d.made == Made::Own).count();
    let seconds: f64 = definitions.iter().map(|d| d.seconds).sum();
    println!("[definitions] {what}: {own} of {} commands are Shomei's own ({:.1} %), made in {seconds:.1} s", definitions.len(), 100.0 * own as f64 / definitions.len().max(1) as f64);
    (own, definitions.len())
}

fn check(host: &Host, dir: &Path, targets: Vec<String>) -> ProjectReport {
    let ws = Workspace::resolve(dir, &host.lean).unwrap();
    let options = ProjectOptions { allow_compiler_trust: true, pack_roots: pack_roots(dir), timeout: TIMEOUT, reuse_modules: false, targets, ..ProjectOptions::default() };
    check_project(host, &ws, &options).unwrap()
}

/// Definitions, instances, structures and classes on a small project: every one is Shomei's own.
#[test]
fn the_definitions_of_a_small_project() {
    let Some(host) = host() else { return };
    let dir = support::fixture("definitions", "crates/shomei-build/tests/fixtures/definitions");
    let report = check(&host, &dir, Vec::new());
    let (own, all) = census("fixture", &report);
    assert!(report.discrepancies.is_empty(), "{:?}", report.discrepancies);
    assert_eq!(report.totals().failed, 0, "{:?}", report.problems());
    assert_eq!(own, all, "a declaration of the fixture is not Shomei's");
}

/// The definitions, the structures, the inductive types of the corpora: how many commands are Shomei's own, and what
/// stands in the way of the others.  Nothing Shomei made may be other than the host's.
#[test]
#[ignore = "checks whole projects; run by scripts/gate.sh M3.1"]
fn the_definitions_of_the_corpora() {
    let Some(host) = host() else { return };
    let (mut own, mut all, mut discrepancies) = (0, 0, 0);
    for name in corpora() {
        let dir = corpora_dir().join(&name);
        if !dir.is_dir() {
            assert!(!required(), "the corpus {name} is not at {}", dir.display());
            println!("[definitions] {name}: NOT RUN: no checkout at {}", dir.display());
            continue;
        }
        let targets = std::env::var("SHOMEI_ONLY").map(|v| v.split(',').map(str::to_string).collect()).unwrap_or_default();
        let report = check(&host, &dir, targets);
        println!("[definitions] {name}:\n{}", report.summary().lines().filter(|l| !l.starts_with("discrepancy")).collect::<Vec<_>>().join("\n"));
        let (o, n) = census(&name, &report);
        own += o;
        all += n;
        discrepancies += report.discrepancies.len();
        assert_eq!(report.totals().failed, 0, "{:?}", report.problems().iter().take(5).collect::<Vec<_>>());
    }
    println!("[definitions] all: {own} of {all} commands are Shomei's own ({:.1} %), {discrepancies} discrepancies", 100.0 * own as f64 / all.max(1) as f64);
    assert_eq!(discrepancies, 0, "something Shomei made is not the host's");
}
