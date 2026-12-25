//! The tactics of libraries that Shomei has its own versions of (`simp_rw`, `by_contra`, and from M2.2 the
//! decision procedures), on a small project that imports Mathlib (`tests/fixtures/mathlib-tactics`).
//!
//! Every theorem of the project is one Shomei proves itself: the kernel accepts the proof it makes, and the goals
//! after each tactic are the host's.
//!
//! The project is made next to a built checkout of a corpus that imports Mathlib (PFR, `scripts/corpus.sh`), whose
//! packages it links (`scripts/mathlib-fixture.sh`): only the fixture's files are built.  The official Lean
//! toolchain is required.

use shomei_build::{ProjectOptions, check_project, goals::check_goals, project::KernelPolicy, statements::StatementOptions};
use shomei_host::{Host, HostKind, Workspace};
use std::{
    path::{Path, PathBuf},
    time::Duration,
};

mod support;

const TIMEOUT: Duration = Duration::from_secs(3600);

fn required() -> bool {
    std::env::var_os("SHOMEI_REQUIRE_GATES").is_some()
}

fn corpora_dir() -> PathBuf {
    match std::env::var_os("SHOMEI_CORPORA") {
        Some(dir) => PathBuf::from(dir),
        None => PathBuf::from(std::env::var_os("HOME").unwrap()).join(".cache/shomei/corpora"),
    }
}

/// The theorems the sources declare: lines that begin with `theorem`.
fn theorems_written(dir: &Path) -> usize {
    let mut count = 0;
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            count += theorems_written(&path);
        } else if path.extension().is_some_and(|e| e == "lean") {
            count += std::fs::read_to_string(&path).unwrap().lines().filter(|l| l.starts_with("theorem ")).count();
        }
    }
    count
}

#[test]
#[ignore = "builds a project that imports Mathlib next to a corpus checkout; run by scripts/gate.sh M2.2"]
fn the_library_tactics_shomei_has_prove_the_fixture() {
    let host = match Host::discover(Some(HostKind::Lean)) {
        Ok(host) => host,
        Err(e) => {
            assert!(!required(), "the official Lean toolchain is required: {e}");
            eprintln!("[mathlib] NOT RUN: {e}");
            return;
        }
    };
    if !corpora_dir().join("pfr/.lake/packages/mathlib").is_dir() {
        assert!(!required(), "no built checkout of PFR under {}", corpora_dir().display());
        eprintln!("[mathlib] NOT RUN: no built checkout of PFR under {}", corpora_dir().display());
        return;
    }
    let repository = support::repository();
    let dir = support::cache_dir("mathlib-tactics");
    let made = std::process::Command::new("bash").arg(repository.join("scripts/mathlib-fixture.sh")).arg(&dir).arg("--copy").output().unwrap();
    assert!(made.status.success(), "{}", String::from_utf8_lossy(&made.stderr));
    let written = theorems_written(&dir.join("MTac"));

    let ws = Workspace::resolve(&dir, &host.lean).unwrap();
    let roots = Some(vec!["Lean".to_string(), "Mathlib".to_string(), "Std".to_string()]);
    let options = ProjectOptions { kernel: KernelPolicy::EachDecl, reuse_modules: false, pack_roots: roots.clone(), timeout: TIMEOUT, ..ProjectOptions::default() };
    let checked = check_project(&host, &ws, &options).unwrap();
    let mut own = 0;
    // What the kernel takes to check the proofs the procedures make, against what making them takes.
    let (mut kernel, mut making, mut slowest) = (Duration::ZERO, Duration::ZERO, (Duration::ZERO, String::new()));
    for decl in checked.modules.iter().filter(|m| !m.dependency).flat_map(|m| &m.decls) {
        match decl.origin.name() {
            "own" => {
                // (A definition, and a lemma that is a part of one, have no proof of their own.)
                let Some(cost) = decl.proof_cost else { continue };
                own += 1;
                kernel += cost.kernel;
                making += cost.making;
                slowest = slowest.max((cost.kernel, decl.name.clone()));
            }
            "proofBody" => println!("[mathlib] the host's proof stands for {}: {}", decl.name, decl.reason.as_deref().unwrap_or("")),
            origin => {
                if let Some(reason) = &decl.reason {
                    println!("[mathlib] {} is of origin {origin}: {reason}", decl.name);
                }
            }
        }
    }
    let over = support::show_costs("mathlib", &shomei_build::costs::by_procedure(&ws, &[], &checked).unwrap());
    assert!(over.is_empty(), "over the budget: {over:?}");
    println!("[mathlib] {}", checked.summary().lines().nth(2).unwrap_or_default());
    assert!(checked.discrepancies.is_empty(), "{:?}", checked.discrepancies);
    assert_eq!(checked.totals().failed, 0, "{}", checked.summary());
    assert_eq!(own, written, "of the {written} theorems written, {own} are Shomei's own");

    println!(
        "[mathlib] the kernel checks Shomei's proofs in {:.2} s, {:.1} % of the {:.2} s they are made in; the slowest is {} ({:.0} ms)",
        kernel.as_secs_f64(),
        100.0 * kernel.as_secs_f64() / making.as_secs_f64(),
        making.as_secs_f64(),
        slowest.1,
        slowest.0.as_secs_f64() * 1e3
    );
    assert!(kernel < making / 2, "checking the proofs weighs on what a declaration may take");

    let report = check_goals(&host, &ws, &StatementOptions { pack_roots: roots, timeout: TIMEOUT, ..StatementOptions::default() }, 2).unwrap();
    println!("[mathlib] {}", report.summary());
    for examples in report.examples.values() {
        for example in examples {
            println!("[mathlib]     {example}");
        }
    }
    for example in report.unmatched_examples.iter().take(20) {
        println!("[mathlib]     {example}");
    }
    assert_eq!(report.steps - report.agreeing, 0, "a step leaves other goals than Lean's");
    assert_eq!((report.uneven, report.without_host), (0, 0), "the tactics recorded are not the host's");
    assert_eq!(report.theorems, written);
}
