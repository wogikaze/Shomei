//! M4.2 gate (`roadmap/milestones.md`): which builtins are in force (`language/catalog.md`, 上流の定義との照合; D32).
//!
//! A builtin that stands for the code of a library is in force only over a library whose code has a registered
//! fingerprint.  A small project depends on a copy of a file of Batteries: with the file as it is, or changed in its
//! white space and comments only, the theorems that use its tactics are Shomei's own; with a tactic's body changed
//! they are the host's, unless the user asks for the unregistered builtins.  Over the corpora, every module of code of
//! their libraries has a registered fingerprint, and what the comparison costs is measured.
//!
//! The official Lean toolchain is required: it builds the project.

use shomei_build::{
    ProjectOptions, ProjectReport,
    catalog::{self, Fingerprints},
    check_project,
};
use shomei_host::{Host, HostKind, Workspace};
use std::{
    path::{Path, PathBuf},
    time::Instant,
};

fn required() -> bool {
    std::env::var_os("SHOMEI_REQUIRE_GATES").is_some()
}

fn host() -> Option<Host> {
    match Host::discover(Some(HostKind::Lean)) {
        Ok(host) => Some(host),
        Err(e) => {
            assert!(!required(), "the official Lean toolchain is required: {e}");
            eprintln!("[catalog] NOT RUN: {e}");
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

const LIBRARY_FILE: &str = "batteries/Batteries/Tactic/PermuteGoals.lean";
const MODULE: &str = "Batteries.Tactic.PermuteGoals";

/// The project over the library's file as `change` makes it, checked.
fn checked(host: &Host, what: &str, change: &dyn Fn(&str) -> String, unregistered_builtins: bool) -> ProjectReport {
    let dir = std::env::temp_dir().join(format!("shomei-m42-{what}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    copy_dir(&Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/catalog"), &dir);
    let file = dir.join(LIBRARY_FILE);
    let text = std::fs::read_to_string(&file).unwrap();
    std::fs::write(&file, change(&text)).unwrap();
    let workspace = Workspace::resolve(&dir, &host.lean).unwrap();
    let options = ProjectOptions { unregistered_builtins, ..ProjectOptions::default() };
    let report = check_project(host, &workspace, &options).unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    for d in report.modules.iter().flat_map(|m| &m.decls) {
        println!("[catalog] {what}: {:10} {} {}", d.origin.name(), d.name, d.reason.as_deref().unwrap_or(""));
    }
    // Whatever is in force, what comes out is accepted.
    assert_eq!(report.exit_code(), 0, "{what}");
    report
}

fn origin<'r>(report: &'r ProjectReport, name: &str) -> (&'r str, &'r str) {
    let d = report.modules.iter().flat_map(|m| &m.decls).find(|d| d.name == name).unwrap();
    (d.origin.name(), d.reason.as_deref().unwrap_or(""))
}

const USES: [&str; 2] = ["Use.swapped", "Use.on_goals"];

#[test]
fn a_builtin_is_in_force_only_over_the_code_it_stands_for() {
    let Some(host) = host() else { return };

    // The file as Batteries has it.
    let report = checked(&host, "as-it-is", &|text| text.to_string(), false);
    assert_eq!(report.builtins.unregistered, Vec::<String>::new());
    assert!(report.builtins.in_force.iter().any(|m| m == MODULE));
    for name in USES.into_iter().chain(["Use.without"]) {
        assert_eq!(origin(&report, name).0, "own", "{name}");
    }

    // White space and comments: the same code.
    let spaced = |text: &str| {
        let text = text.replace("  setGoals $ g :: (gl ++ gr)", "  -- The goal comes to the front.\n  setGoals   $ g ::\n    (gl ++ gr) /- and the others after it -/");
        assert!(text.contains("comes to the front"));
        text.replace("`swap` is a shortcut", "`swap` is another word") + "\n-- The end.\n"
    };
    let report = checked(&host, "spaced", &spaced, false);
    assert_eq!(report.builtins.unregistered, Vec::<String>::new());
    for name in USES {
        assert_eq!(origin(&report, name).0, "own", "{name}");
    }

    // A tactic's body changed (to the same effect, so that the host's proofs go through still).
    let changed = |text: &str| {
        let new = text.replace("setGoals newGoals.toList", "setGoals (newGoals.toList ++ [])");
        assert_ne!(text, new);
        new
    };
    let report = checked(&host, "changed", &changed, false);
    assert!(report.builtins.unregistered.iter().any(|m| m == MODULE));
    assert!(!report.unregistered_builtins && report.to_json().contains("\"unregisteredTaken\":false"));
    for name in USES {
        let (origin, reason) = origin(&report, name);
        assert_ne!(origin, "own", "{name}");
        assert!(reason.contains("no registered fingerprint"), "{name}: {reason}");
    }
    // What uses none of it is Shomei's own still.
    assert_eq!(origin(&report, "Use.without").0, "own");

    // The same, with the unregistered builtins asked for: the report says so.
    let report = checked(&host, "asked-for", &changed, true);
    assert!(report.builtins.unregistered.iter().any(|m| m == MODULE));
    assert!(report.unregistered_builtins && report.to_json().contains("\"unregisteredTaken\":true"));
    for name in USES {
        assert_eq!(origin(&report, name).0, "own", "{name}");
    }
}

fn corpora() -> PathBuf {
    match std::env::var_os("SHOMEI_CORPORA") {
        Some(dir) => PathBuf::from(dir),
        None => PathBuf::from(std::env::var_os("HOME").unwrap()).join(".cache/shomei/corpora"),
    }
}

#[test]
#[ignore = "needs the corpora (scripts/gate.sh M4.2)"]
fn the_code_of_the_libraries_under_the_corpora_is_registered() {
    let Some(host) = host() else { return };
    for corpus in ["cedar", "con-nf", "pfr", "flt", "pnt"] {
        let workspace = Workspace::resolve(&corpora().join(corpus), &host.lean).unwrap();
        let dirs: Vec<PathBuf> = workspace.packages.iter().map(|p| p.dir.clone()).collect();
        let began = Instant::now();
        let made = Fingerprints::of_sources(&dirs, shomei_build::read::default_threads()).unwrap();
        let computing = began.elapsed();
        let began = Instant::now();
        let verdict = made.check();
        println!(
            "[catalog] {corpus}: {} modules of code registered, {} not; computed in {:.2} s when a pack is made, compared in {:.2} ms when one is opened",
            verdict.in_force.len(),
            verdict.unregistered.len(),
            computing.as_secs_f64(),
            began.elapsed().as_secs_f64() * 1000.0
        );
        assert_eq!(verdict.unregistered, Vec::<String>::new(), "{corpus}");
        assert!(!verdict.in_force.is_empty(), "{corpus}");
    }
    assert!(!catalog::Table::registered().of.is_empty());
}
