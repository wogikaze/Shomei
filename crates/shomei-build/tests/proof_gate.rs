//! M2.1 gate (`roadmap/milestones.md`): proofs Shomei makes itself.
//!
//! A theorem whose statement is Shomei's is elaborated with its proof.  When the kernel accepts the theorem as
//! Shomei proved it, the theorem is Shomei's own; otherwise the host's proof stands for it (the proof-body stage),
//! with the reason Shomei's did not.
//!
//! The official Lean toolchain is required: it builds the projects.

use shomei_build::{ProjectOptions, check_project, project::ProjectReport};
use shomei_host::{Host, HostKind, Workspace};
use std::{
    collections::BTreeMap,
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
            eprintln!("[proofs] NOT RUN: {e}");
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
    out.chars().take(110).collect()
}

/// The theorems of a project by where their proofs come from, and why the ones that are not Shomei's are not.
fn census(what: &str, report: &ProjectReport) -> (usize, usize) {
    let (mut own, mut host) = (0, 0);
    let (mut kernel, mut making) = (Duration::ZERO, Duration::ZERO);
    let mut reasons: BTreeMap<String, (usize, String)> = BTreeMap::new();
    for decl in report.modules.iter().filter(|m| !m.dependency).flat_map(|m| &m.decls) {
        match decl.origin.name() {
            "own" => {
                own += 1;
                if let Some(cost) = decl.proof_cost {
                    kernel += cost.kernel;
                    making += cost.making;
                }
            }
            "proofBody" => {
                host += 1;
                let reason = decl.reason.as_deref().unwrap_or("the proof was not elaborated");
                let entry = reasons.entry(kind_of(reason)).or_insert((0, decl.name.clone()));
                entry.0 += 1;
            }
            _ => {}
        }
    }
    println!(
        "[proofs] {what}: of {} theorems whose statements are Shomei's, {own} are its own ({:.1} %), {host} take the host's proof",
        own + host,
        100.0 * own as f64 / (own + host).max(1) as f64
    );
    println!(
        "[proofs] {what}: the kernel checks the proofs Shomei made in {:.2} s; making them takes {:.2} s",
        kernel.as_secs_f64(),
        making.as_secs_f64()
    );
    let mut reasons: Vec<(String, (usize, String))> = reasons.into_iter().collect();
    reasons.sort_by(|a, b| b.1.0.cmp(&a.1.0));
    let shown: usize = std::env::var("SHOMEI_SHOW_REASONS").ok().and_then(|n| n.parse().ok()).unwrap_or(40);
    for (reason, (count, example)) in reasons.iter().take(shown) {
        println!("[proofs] {what}: {count:6} × {reason}   (e.g. {example})");
    }
    // What the host still does, by its time: the largest first.
    if let Some(rate) = report.self_rate_by_time() {
        println!("[proofs] {what}: {:.1} % of the declarations are Shomei's own by the host's time", 100.0 * rate);
        let mut left: BTreeMap<String, (Duration, usize, String)> = BTreeMap::new();
        for decl in report.modules.iter().filter(|m| !m.dependency).flat_map(|m| &m.decls).filter(|d| d.origin.name() != "own") {
            let Some(time) = decl.host_time else { continue };
            let reason = format!("{}: {}", decl.origin.name(), kind_of(decl.reason.as_deref().unwrap_or("")));
            let entry = left.entry(reason).or_insert((Duration::ZERO, 0, decl.name.clone()));
            entry.0 += time;
            entry.1 += 1;
        }
        let mut left: Vec<_> = left.into_iter().collect();
        left.sort_by(|a, b| b.1.0.cmp(&a.1.0));
        for (reason, (time, count, example)) in left.iter().take(shown) {
            println!("[proofs] {what}: {:8.2} s in {count:5} × {reason}   (e.g. {example})", time.as_secs_f64());
        }
    }
    for discrepancy in report.discrepancies.iter().take(20) {
        println!("[proofs] {what}: DISCREPANCY {discrepancy}");
    }
    (own, host)
}

/// The proofs of the corpora: how many theorems are Shomei's own, and what stands in the way of the others.  No
/// proof Shomei made may be turned down by the kernel, and no declaration may fail.
#[test]
#[ignore = "checks whole projects; run by scripts/gate.sh M2.1"]
fn the_proofs_of_the_corpora() {
    let Some(host) = host() else { return };
    let (mut own, mut other) = (0, 0);
    let mut over_budget = Vec::new();
    for name in corpora() {
        let dir = corpora_dir().join(&name);
        if !dir.is_dir() {
            assert!(!required(), "the corpus {name} is not at {}", dir.display());
            println!("[proofs] {name}: NOT RUN: no checkout at {}", dir.display());
            continue;
        }
        let ws = Workspace::resolve(&dir, &host.lean).unwrap();
        let targets: Vec<String> = std::env::var("SHOMEI_ONLY").map(|v| v.split(',').map(str::to_string).collect()).unwrap_or_default();
        // The weights of the self rate: the time of the host for each declaration (kept, as long as the source is the same).
        let host_times = std::env::var("SHOMEI_HOST_TIMES").ok().and_then(|n| n.parse().ok());
        let options = ProjectOptions { allow_compiler_trust: true, pack_roots: pack_roots(&dir), timeout: TIMEOUT, reuse_modules: false, targets: targets.clone(), host_times, ..ProjectOptions::default() };
        let report = check_project(&host, &ws, &options).unwrap();
        let totals = report.totals();
        println!("[proofs] {name}:\n{}", report.summary());
        let (o, h) = census(&name, &report);
        let over = support::show_costs("proofs", &shomei_build::costs::by_procedure(&ws, &targets, &report).unwrap());
        for what in &over {
            println!("[proofs] {name}: OVER THE BUDGET {what}");
        }
        over_budget.extend(over);
        own += o;
        other += h;
        // For finding out why the kernel turns down a proof Shomei made: the environment with the theorems as
        // Shomei proved them in the places of the host's, for a kernel that says more (`leanchecker --from-export`).
        if let (Some(out), false) = (std::env::var_os("SHOMEI_WRITE_REJECTED"), report.rejected.is_empty()) {
            let dependencies = shomei_build::pack_build::full_decls(&host, &ws, &report.roots, &report.pack_exports, TIMEOUT).unwrap();
            let summary = shomei_build::export::write_environment_with(&report, &dependencies, Path::new(&out), shomei_build::export::Format::Ndjson, &report.rejected).unwrap();
            println!("[proofs] {name}: {} declarations written to {} with {} as Shomei proved them", summary.project_decls, Path::new(&out).display(), report.rejected.len());
        }
        assert!(report.discrepancies.is_empty(), "the kernel turned down a proof Shomei made, or a statement is not the host's");
        assert_eq!(totals.failed, 0, "{:?}", report.problems().iter().take(5).collect::<Vec<_>>());
    }
    assert!(over_budget.is_empty(), "{over_budget:?}");
    println!("[proofs] all: {own} of {} theorems are Shomei's own ({:.1} %)", own + other, 100.0 * own as f64 / (own + other).max(1) as f64);
}
