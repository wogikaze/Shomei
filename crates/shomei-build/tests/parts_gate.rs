//! M2.3 gate (`roadmap/milestones.md`): the parts of proofs.
//!
//! The premise V10 (`overview/open-questions.md`): the proofs of a project are elaborated in one piece on one
//! thread, and taken apart with the parts shared by several elaborators.  Which theorems are Shomei's own, why the
//! others are not, and what the project's declarations come to must be the same, and the elaborators must agree
//! on everything but the parts themselves.
//!
//! The official Lean toolchain is required: it builds the projects.

use shomei_build::{ProjectOptions, check_project, parts::Parts, project::ProjectReport};
use shomei_host::{Host, HostKind, Workspace};
use std::{
    path::{Path, PathBuf},
    time::Duration,
};

const TIMEOUT: Duration = Duration::from_secs(4 * 3600);

fn required() -> bool {
    std::env::var_os("SHOMEI_REQUIRE_GATES").is_some()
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

/// What a declaration came to, without the times.
fn outcomes(report: &ProjectReport) -> Vec<(String, String)> {
    report
        .modules
        .iter()
        .filter(|m| !m.dependency)
        .flat_map(|m| m.decls.iter().map(|d| (format!("{}: {}", m.name, d.name), format!("{} {:?} {:?} {:?}", d.origin.name(), d.reason, d.status, d.axioms))))
        .collect()
}

/// The time elaborating the project's modules took.
fn elaboration(report: &ProjectReport) -> f64 {
    report.stages.iter().filter(|s| s.name.contains("elaborat")).map(|s| s.wall.as_secs_f64()).sum()
}

#[test]
#[ignore = "elaborates whole projects several times; run by scripts/gate.sh M2.3"]
fn proofs_taken_apart_come_to_the_same() {
    let host = match Host::discover(Some(HostKind::Lean)) {
        Ok(host) => host,
        Err(e) => {
            assert!(!required(), "the official Lean toolchain is required: {e}");
            eprintln!("[parts] NOT RUN: {e}");
            return;
        }
    };
    let corpora = std::env::var("SHOMEI_CORPUS").unwrap_or_else(|_| "cedar,con-nf,pfr".into());
    let workers: usize = std::env::var("SHOMEI_JOBS").ok().and_then(|n| n.parse().ok()).unwrap_or(4);
    let targets: Vec<String> = std::env::var("SHOMEI_ONLY").map(|v| v.split(',').map(str::to_string).collect()).unwrap_or_default();
    let mut different = 0;
    for name in corpora.split(',') {
        let dir = if Path::new(name).is_absolute() { PathBuf::from(name) } else { corpora_dir().join(name) };
        if !dir.is_dir() {
            assert!(!required(), "the corpus {name} is not at {}", dir.display());
            println!("[parts] {name}: NOT RUN: no checkout at {}", dir.display());
            continue;
        }
        let ws = Workspace::resolve(&dir, &host.lean).unwrap();
        let run = |parts: Option<Parts>| {
            let options = ProjectOptions {
                allow_compiler_trust: true,
                pack_roots: pack_roots(&dir),
                timeout: TIMEOUT,
                reuse_modules: false,
                targets: targets.clone(),
                parts,
                ..ProjectOptions::default()
            };
            check_project(&host, &ws, &options).unwrap()
        };
        let whole = run(None);
        let expected = outcomes(&whole);
        println!("{}", whole.summary());
        assert!(whole.staged && whole.totals().own > 0, "Shomei elaborated nothing of {name}");
        println!("[parts] {name}: in one piece: {} declarations, elaborated in {:.1} s", expected.len(), elaboration(&whole));
        // Small parts too: what is asked about is whether taking apart changes anything, not what it saves.
        for (what, parts) in [("apart on one thread", Parts { workers: 1, least: 6, split: 40 }), ("apart, shared", Parts { workers, least: 6, split: 40 })] {
            let report = run(Some(parts));
            let found = outcomes(&report);
            assert_eq!(found.len(), expected.len());
            let (mut theorems, mut taken) = (0, 0);
            for d in report.modules.iter().filter(|m| !m.dependency).flat_map(|m| &m.decls).filter(|d| !d.parts.is_empty()) {
                theorems += 1;
                taken += d.parts.len();
            }
            println!("[parts] {name}: {what} ({} elaborators): {taken} parts of {theorems} theorems, elaborated in {:.1} s", parts.workers, elaboration(&report));
            let mut shown = 0;
            for (a, b) in expected.iter().zip(&found).filter(|(a, b)| a != b) {
                different += 1;
                shown += 1;
                if shown <= 40 {
                    println!("[parts] {name}: DIFFERENT {}\n  in one piece: {}\n  {what}: {}", a.0, a.1, b.1);
                }
            }
            assert!(report.discrepancies.is_empty(), "{:?}", report.discrepancies);
        }
    }
    assert_eq!(different, 0, "taking proofs apart changed what became of declarations");
}
