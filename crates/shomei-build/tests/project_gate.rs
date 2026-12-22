//! M0.4 gate (`roadmap/milestones.md`): projects checked end to end with
//! every module taken from the host.
//!
//! - A small project (`tests/fixtures/project`) goes through the module
//!   stage: the kernel's verdict and the axioms decide each declaration's
//!   state, the environment is written out and accepted again, and a
//!   declaration the kernel rejects takes what builds on it down with it.
//! - The group-1 corpora that build with Lean v4.36.0 on the reference
//!   Mathlib go through the same way; the bundled kernel and independent
//!   ones accept the written environments (ignored: `scripts/gate.sh M0.4`).
//! - Leap builds the same corpora, and what it makes is compared with what
//!   the official Lean makes (premise V9; ignored as well).  The premise
//!   does not hold: the differences are recorded, and the official Lean's
//!   result is the answer the differential tests compare with.
//!
//! The official Lean toolchain is required.  `SHOMEI_EXTERNAL_KERNELS`
//! names the kernels outside Shomei, one `name=command` per line, where
//! `{}` in the command stands for the file (`scripts/gate.sh M0.4` sets it
//! to the official kernel and Gruszka).

use shomei_build::{
    ProjectOptions, ProjectReport, check_project,
    diff::{Side, diff_aux, diff_decls},
    export::{Format, check_externally, check_written, write_environment},
    pack_build::full_decls,
    project::{KernelPolicy, Status},
};
use shomei_host::{DeclFiles, Host, HostKind, Workspace};
use shomei_store::{Store, aux::Entry};
use std::{
    path::{Path, PathBuf},
    time::{Duration, Instant},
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
            eprintln!("[project] NOT RUN: {e}");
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

/// The kernels outside Shomei to hand written environments to
/// (`SHOMEI_EXTERNAL_KERNELS`).  They take minutes on an environment the
/// size of Lean's core, so there are none unless they are asked for.
fn external_kernels() -> Vec<(String, String)> {
    let Ok(list) = std::env::var("SHOMEI_EXTERNAL_KERNELS") else {
        eprintln!("[project] NOT RUN: kernels outside Shomei (set SHOMEI_EXTERNAL_KERNELS)");
        return Vec::new();
    };
    list.lines()
        .filter_map(|line| line.trim().split_once('='))
        .map(|(name, command)| (name.trim().to_string(), command.trim().to_string()))
        .collect()
}

fn status<'r>(report: &'r ProjectReport, name: &str) -> &'r Status {
    let found: Vec<_> = report.modules.iter().flat_map(|m| &m.decls).filter(|d| d.name == name).collect();
    assert_eq!(found.len(), 1, "{name} is declared {} times", found.len());
    &found[0].status
}

fn axioms<'r>(report: &'r ProjectReport, name: &str) -> &'r [String] {
    &report.modules.iter().flat_map(|m| &m.decls).find(|d| d.name == name).unwrap().axioms
}

#[test]
fn a_project_is_checked_through_the_module_stage() {
    let Some(host) = host() else { return };
    let dir = std::env::temp_dir().join(format!("shomei-m04-project-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    copy_dir(&Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/project"), &dir);
    let ws = Workspace::resolve(&dir, &host.lean).unwrap();

    // The whole project, with the defaults.
    let report = check_project(&host, &ws, &ProjectOptions::default()).unwrap();
    let modules: Vec<&str> = report.modules.iter().map(|m| m.name.as_str()).collect();
    assert_eq!(modules, ["Demo.Basic", "Demo.Proofs", "Demo.Gaps", "Demo"]);
    assert!(report.pack.checked && !report.reused_exports);
    // The libraries that come with Lean are the pack of a project that
    // depends on nothing else.
    assert_eq!(report.roots, ["Lean", "Std"]);
    for name in ["Demo.Point", "Demo.Tree", "Demo.Tree.size", "Demo.sumTo", "Demo.Point.add_comm", "Demo.Tree.size_mirror", "Demo.sumTo_formula", "Demo.two_eq", "Demo.uses_two_eq", "Demo.honest"] {
        assert_eq!(status(&report, name), &Status::Checked, "{name}");
    }
    assert!(axioms(&report, "Demo.two_eq").is_empty());
    // In the order Lean prints them (`#print axioms`).
    assert_eq!(axioms(&report, "Demo.classical_fact"), ["propext", "Classical.choice", "Quot.sound"]);
    // A proof with a hole is accepted by the kernel and is not complete.
    assert_eq!(status(&report, "Demo.unfinished"), &Status::Incomplete);
    assert_eq!(axioms(&report, "Demo.unfinished"), ["sorryAx"]);
    // An axiom of the project, and what depends on it, is not allowed
    // unless the user says so.
    assert!(matches!(status(&report, "Demo.assumed"), Status::Disallowed(_)));
    assert!(matches!(status(&report, "Demo.uses_assumed"), Status::Disallowed(m) if m.contains("Demo.assumed")));
    assert_eq!(axioms(&report, "Demo.uses_assumed"), ["Demo.assumed"]);
    // So is an axiom that trusts the compiler.
    assert!(matches!(status(&report, "Demo.by_computation"), Status::Disallowed(_)));
    assert!(report.modules.iter().flat_map(|m| &m.decls).any(|d| d.name == "Demo.by_computation" && d.compiler_trust));
    let totals = report.totals();
    assert_eq!((totals.failed, totals.undecided, totals.unverified, totals.incomplete), (0, 0, 0, 1));
    // The theorems Shomei proves itself (M2.1): the statement and the proof are its own, and the kernel accepts
    // them as it made them.  A definition, a structure, an inductive type are the host's still.
    for d in report.modules.iter().flat_map(|m| &m.decls).filter(|d| !matches!(d.origin.name(), "declaration")) {
        println!("[project] {:10} {} {}", d.origin.name(), d.name, d.reason.as_deref().unwrap_or(""));
    }
    let origin = |name: &str| report.modules.iter().flat_map(|m| &m.decls).find(|d| d.name == name).unwrap().origin.name();
    for own in ["Demo.two_eq", "Demo.uses_two_eq", "Demo.classical_fact", "Demo.Point.add_x", "Demo.Tree.size_mirror"] {
        assert_eq!(origin(own), "own", "{own}");
    }
    for hosts in ["Demo.Point", "Demo.Tree", "Demo.Tree.size", "Demo.sumTo"] {
        assert_eq!(origin(hosts), "declaration", "{hosts}");
    }
    // `native_decide` is not done here: the theorem takes the host's proof.
    assert_eq!(origin("Demo.by_computation"), "proofBody");
    assert!(totals.own >= 5 && totals.own == report.modules.iter().flat_map(|m| &m.decls).filter(|d| d.origin.name() == "own").count());
    assert_eq!(report.exit_code(), 1);
    assert!(report.to_json().contains("\"selfRate\":{\"byCount\":"));
    assert!(report.stages.iter().any(|s| s.name == "kernel: project declarations"));

    // Allowed axioms let their dependents through; the hole stays.  The
    // host's files of the first run are used again.
    let lenient = ProjectOptions {
        allowed_axioms: vec!["Demo.assumed".to_string()],
        allow_compiler_trust: true,
        ..ProjectOptions::default()
    };
    let second = check_project(&host, &ws, &lenient).unwrap();
    assert!(second.reused_exports);
    for name in ["Demo.assumed", "Demo.uses_assumed", "Demo.by_computation"] {
        assert_eq!(status(&second, name), &Status::Checked, "{name}");
    }
    assert_eq!(status(&second, "Demo.unfinished"), &Status::Incomplete);
    assert_eq!(second.totals().decls, totals.decls);

    // Without the kernel nothing is verified.
    let unverified = check_project(&host, &ws, &ProjectOptions { kernel: KernelPolicy::Skip, ..lenient.clone() }).unwrap();
    assert_eq!(unverified.totals().unverified, totals.decls);
    assert_eq!(unverified.exit_code(), 2);

    // A target: the module and what it imports, all checked.  Its
    // environment is written out and accepted again as a whole, by the
    // bundled kernel and by the ones outside.
    let exports = dir.join("proofs-exports");
    let proofs = ProjectOptions { targets: vec!["Demo.Proofs".to_string()], exports: Some(exports.clone()), ..ProjectOptions::default() };
    let clean = check_project(&host, &ws, &proofs).unwrap();
    assert_eq!(clean.modules.iter().map(|m| m.name.as_str()).collect::<Vec<_>>(), ["Demo.Basic", "Demo.Proofs"]);
    assert_eq!(clean.exit_code(), 0);
    let dependencies = full_decls(&host, &ws, &clean.roots, &clean.pack_exports, TIMEOUT).unwrap();
    let written = dir.join("proofs.ndjson");
    let summary = write_environment(&clean, &dependencies, &written, Format::Ndjson).unwrap();
    assert_eq!(summary.project_decls, clean.totals().decls);
    assert!(summary.dependency_bytes > 100 << 20, "Init is in the environment");
    let accepted = check_written(&written).unwrap();
    assert!(accepted > 30_000, "{accepted} declarations");
    let packed = dir.join("proofs.susz");
    write_environment(&clean, &dependencies, &packed, Format::Susz).unwrap();
    assert_eq!(check_written(&packed).unwrap(), accepted);
    assert!(std::fs::metadata(&packed).unwrap().len() < std::fs::metadata(&written).unwrap().len() / 4);
    for (name, command) in external_kernels() {
        let started = Instant::now();
        let (accepts, said) = check_externally(&command, &written, TIMEOUT).unwrap();
        assert!(accepts, "{name} rejects the written environment:\n{said}");
        eprintln!("[project] {name} accepts the written environment ({:.1} s)", started.elapsed().as_secs_f64());
    }
    // Written again, it is the same bytes.
    let again = dir.join("proofs-again.ndjson");
    write_environment(&clean, &dependencies, &again, Format::Ndjson).unwrap();
    assert!(std::fs::read(&written).unwrap() == std::fs::read(&again).unwrap());

    // The host is not trusted: when the proof it hands over is not one,
    // the kernel rejects the declaration, and what builds on it fails too.
    let file = exports.join("decls.ndjson");
    let text = std::fs::read_to_string(&file).unwrap();
    let name_index = text
        .lines()
        .find(|l| l.contains("\"str\":\"two_eq\"}}"))
        .and_then(|l| l.strip_prefix("{\"in\":")?.split(',').next()?.parse::<u32>().ok())
        .expect("the name record of two_eq");
    let record = text
        .lines()
        .find(|l| l.starts_with("{\"thm\":") && l.contains(&format!("\"name\":{name_index},")))
        .expect("the theorem record of two_eq");
    let field = |key: &str| record.split(&format!("\"{key}\":")).nth(1).unwrap().trim_end_matches('}').split([',', '}']).next().unwrap().to_string();
    let forged = record.replace(&format!("\"value\":{}", field("value")), &format!("\"value\":{}", field("type")));
    assert_ne!(forged, record);
    std::fs::write(&file, text.replace(record, &forged)).unwrap();
    let forged_report = check_project(&host, &ws, &proofs).unwrap();
    assert!(forged_report.reused_exports);
    assert!(matches!(status(&forged_report, "Demo.two_eq"), Status::Failed(m) if m.contains("the kernel rejects")));
    assert!(matches!(status(&forged_report, "Demo.uses_two_eq"), Status::Failed(m) if m.contains("Demo.two_eq")));
    assert_eq!(status(&forged_report, "Demo.sumTo_formula"), &Status::Checked);
    assert_eq!(forged_report.totals().failed, 2);
    assert_eq!(forged_report.exit_code(), 1);
    // What failed is not in the environment that would be written.
    let partial = dir.join("partial.ndjson");
    let partial_summary = write_environment(&forged_report, &dependencies, &partial, Format::Ndjson).unwrap();
    assert_eq!(partial_summary.project_decls, summary.project_decls - 2);
    assert_eq!(check_written(&partial).unwrap(), accepted - 2);

    drop((report, second, unverified, clean, forged_report));
    let _ = std::fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------
// The corpora.

fn corpora_dir() -> PathBuf {
    std::env::var_os("SHOMEI_CORPORA")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(std::env::var_os("HOME").expect("HOME")).join(".cache/shomei/corpora"))
}

/// The corpora to run: `SHOMEI_CORPUS` (names separated by commas), or all
/// that `scripts/corpus.sh` prepares.
fn corpora() -> Vec<String> {
    match std::env::var("SHOMEI_CORPUS") {
        Ok(list) => list.split(',').map(str::trim).filter(|s| !s.is_empty()).map(String::from).collect(),
        Err(_) => ["cedar", "con-nf", "pfr", "flt", "pnt"].map(String::from).to_vec(),
    }
}

/// The modules whose closure is the pack a corpus is checked on.  The
/// corpora on Mathlib share the pack of Mathlib (the one the gate of M0.3
/// makes); the other libraries some of them add are taken from the host
/// module by module.
fn pack_roots(dir: &Path) -> Option<Vec<String>> {
    let manifest = std::fs::read_to_string(dir.join("lake-manifest.json")).unwrap_or_default();
    manifest.contains("\"mathlib\"").then(|| ["Lean", "Mathlib", "Std"].map(String::from).to_vec())
}

fn print_stages(what: &str, report: &ProjectReport) {
    let t = report.totals();
    let outside: Vec<_> = report.modules.iter().filter(|m| m.dependency).collect();
    eprintln!(
        "[corpus] {what}: pack of {} ({}); {} modules of the dependencies outside it ({} declarations)",
        report.roots.join(" "),
        &report.pack.identity_hex()[..16],
        outside.len(),
        outside.iter().map(|m| m.decls.len()).sum::<usize>()
    );
    eprintln!(
        "[corpus] {what}: {} modules, {} declarations: {} checked, {} failed, {} disallowed, {} incomplete, {} undecided; {} units of the dependencies registered",
        report.modules.len() - outside.len(),
        t.decls,
        t.checked,
        t.failed,
        t.disallowed,
        t.incomplete,
        t.undecided,
        report.dependency_units
    );
    for stage in &report.stages {
        eprintln!(
            "[corpus]   {}: {:.1} s (cpu {:.1} s{})",
            stage.name,
            stage.wall.as_secs_f64(),
            stage.cpu.as_secs_f64(),
            stage.instructions.map_or(String::new(), |n| format!(", {:.3e} instructions", n as f64))
        );
    }
}

#[test]
#[ignore = "runs whole projects through the host; run by scripts/gate.sh M0.4"]
fn the_corpora_pass_end_to_end_through_the_host() {
    let host = Host::discover(Some(HostKind::Lean)).expect("the official Lean toolchain");
    let kernels = external_kernels();
    assert!(!kernels.is_empty(), "no kernel outside Shomei is configured (SHOMEI_EXTERNAL_KERNELS)");
    for corpus in corpora() {
        let dir = corpora_dir().join(&corpus);
        assert!(dir.join("lean-toolchain").is_file(), "{}: run scripts/corpus.sh {corpus}", dir.display());
        let ws = Workspace::resolve(&dir, &host.lean).unwrap();
        // The proofs of the corpora use `native_decide`; a project's own
        // axioms and holes are reported and do not stop the run.
        let options =
            ProjectOptions { allow_compiler_trust: true, pack_roots: pack_roots(&dir), ..ProjectOptions::default() };
        let report = check_project(&host, &ws, &options).unwrap();
        print_stages(&corpus, &report);
        let t = report.totals();
        // The kernel accepts every declaration, the dependencies' included.
        let rejected: Vec<String> = report
            .modules
            .iter()
            .flat_map(|m| m.decls.iter().map(move |d| (m, d)))
            .filter(|(_, d)| matches!(d.status, Status::Failed(_) | Status::Undecided(_)))
            .map(|(m, d)| format!("{}: {}: {:?}", m.name, d.name, d.status))
            .collect();
        assert!(rejected.is_empty(), "{corpus}:\n{}", rejected.join("\n"));
        assert!(report.pack.checked);
        let written_decls: usize = report.modules.iter().map(|m| m.decls.len()).sum();

        let dependencies = full_decls(&host, &ws, &report.roots, &report.pack_exports, TIMEOUT).unwrap();
        let written = dir.join(".lake/shomei/environment.ndjson");
        let started = Instant::now();
        let summary = write_environment(&report, &dependencies, &written, Format::Ndjson).unwrap();
        eprintln!(
            "[corpus] {corpus}: environment written in {:.1} s: {} declarations of the project, {:.2} GiB",
            started.elapsed().as_secs_f64(),
            summary.project_decls,
            summary.bytes as f64 / (1u64 << 30) as f64
        );
        assert_eq!(summary.project_decls, written_decls);
        assert!(t.decls > 0 && t.checked + t.incomplete + t.disallowed == t.decls);
        drop(report);
        let started = Instant::now();
        let accepted = check_written(&written).unwrap();
        eprintln!("[corpus] {corpus}: the bundled kernel accepts all {accepted} declarations ({:.1} s)", started.elapsed().as_secs_f64());
        for (name, command) in &kernels {
            let started = Instant::now();
            let (accepts, said) = check_externally(command, &written, TIMEOUT).unwrap();
            assert!(accepts, "{corpus}: {name} rejects the written environment:\n{said}");
            eprintln!("[corpus] {corpus}: {name} accepts the written environment ({:.1} s)", started.elapsed().as_secs_f64());
        }
        let _ = std::fs::remove_file(&written);
    }
}

#[test]
#[ignore = "builds the corpora with both hosts; run by scripts/gate.sh M0.4"]
fn leap_is_compared_with_lean_on_the_corpora() {
    let lean = Host::discover(Some(HostKind::Lean)).expect("the official Lean toolchain");
    let leap = lean.with_kind(HostKind::Leap).expect("Leap (set SHOMEI_LEAP)");
    for corpus in corpora() {
        // Each host builds its own checkout: both write under `.lake`.
        let export = |host: &Host, dir: PathBuf| -> Result<(PathBuf, Vec<String>), String> {
            assert!(dir.join("lean-toolchain").is_file(), "{}: run scripts/corpus.sh", dir.display());
            let ws = Workspace::resolve(&dir, &host.lean).unwrap();
            let options =
                ProjectOptions { kernel: KernelPolicy::Skip, pack_roots: pack_roots(&dir), ..ProjectOptions::default() };
            let report = check_project(host, &ws, &options).map_err(|e| e.to_string())?;
            print_stages(&format!("{corpus} ({})", host.kind.name()), &report);
            Ok((dir.join(".lake/shomei"), report.modules.iter().map(|m| m.name.clone()).collect()))
        };
        // The official Lean's result is the answer the differential tests
        // compare with; it has to be there.
        let (lean_files, lean_modules) = export(&lean, corpora_dir().join(&corpus)).unwrap();
        let record_path = lean_files.join("leap-differences.txt");
        let (leap_files, leap_modules) = match export(&leap, corpora_dir().join(format!("{corpus}-leap"))) {
            Ok(exported) => exported,
            Err(why) => {
                // Leap does not build every project the official Lean builds.
                let last: Vec<&str> = why.lines().rev().filter(|l| !l.trim().is_empty()).take(12).collect();
                let last: Vec<&str> = last.into_iter().rev().collect();
                eprintln!("[corpus] {corpus}: Leap does not get through the project:");
                for line in &last {
                    eprintln!("[corpus]   {line}");
                }
                std::fs::write(&record_path, format!("Leap does not get through {corpus}:\n{}\n", last.join("\n"))).unwrap();
                continue;
            }
        };
        if lean_modules != leap_modules {
            eprintln!("[corpus] {corpus}: the hosts list different modules");
        }

        let store = Store::new();
        let project = |module: &str| lean_modules.iter().any(|m| m == module);
        let files = |dir: &Path| DeclFiles { decls: dir.join("decls.ndjson"), modules: dir.join("decls.modules.ndjson"), axioms: None };
        let (a, b) = (Side::read(&store, &files(&lean_files), &project).unwrap(), Side::read(&store, &files(&leap_files), &project).unwrap());
        // Whether a constant of the dependencies is a theorem is not known
        // here; taking it for none makes the comparison the stricter one.
        let decls = diff_decls(&store, &a, &b, &|_| false);
        eprintln!("[corpus] {corpus}: Lean and Leap: {}", decls.summary());
        // Leap does not give access to Lean's registry of namespaces.
        let is_namespace = |e: &Entry| matches!(e, Entry::Namespace(_));
        let aux = diff_aux(&store, &lean_files.join("aux.private.ndjson"), &leap_files.join("aux.private.ndjson"), &project, &is_namespace).unwrap();
        eprintln!(
            "[corpus] {corpus}: Lean and Leap: {} entries of auxiliary information compared, {} only Lean, {} only Leap",
            aux.compared,
            aux.only_left.len(),
            aux.only_right.len()
        );
        // Where the hosts part is the record of this premise: the answers
        // of the differential tests are the official Lean's, and what Leap
        // makes differently is listed next to them.
        let mut record = format!("Lean and Leap on {corpus}: {}\n", decls.summary());
        for line in &decls.only_left {
            record.push_str(&format!("only Lean: {line}\n"));
        }
        for line in &decls.only_right {
            record.push_str(&format!("only Leap: {line}\n"));
        }
        for difference in &decls.differences {
            record.push_str(&format!("differs: {}: {}: {}\n", difference.module, difference.name, difference.what.join("; ")));
        }
        record.push_str(&format!(
            "auxiliary information: {} entries compared, {} only Lean, {} only Leap\n",
            aux.compared,
            aux.only_left.len(),
            aux.only_right.len()
        ));
        for line in &aux.only_left {
            record.push_str(&format!("only Lean: {line}\n"));
        }
        for line in &aux.only_right {
            record.push_str(&format!("only Leap: {line}\n"));
        }
        std::fs::write(&record_path, &record).unwrap();
        for line in record.lines().skip(1).take(12) {
            eprintln!("[corpus]   {line}");
        }
        eprintln!("[corpus] {corpus}: the differences are listed in {}", record_path.display());
        // What is established is how far the hosts agree, not that they
        // do: the comparison has to have had something to compare.
        assert!(decls.compared > 0, "{corpus}: nothing to compare");
    }
}
