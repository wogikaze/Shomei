//! Several modules of a project at once (`architecture/pipeline.md`): whatever the number of threads, the report says
//! the same of every declaration, and the environment is the same, row by row.
//!
//! The projects are small ones (among them one whose modules declare the same constants without importing each
//! other), one of them also with a proof of the host's that the kernel rejects, which only a run in order can say
//! everything of; and the corpora.  The official Lean toolchain is required.

use shomei_build::{ProjectOptions, check_project, project::{ProjectReport, Status}};
use shomei_host::{Host, HostKind, Workspace};
use shomei_store::ndjson::Writer;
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
            eprintln!("[modules] NOT RUN: {e}");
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
            std::fs::copy(entry.path(), target).unwrap();
        }
    }
}

/// All the report says but the times.
fn said(report: &ProjectReport) -> Vec<String> {
    let mut out = Vec::new();
    for m in &report.modules {
        out.push(format!("module {} {} {}", m.name, m.dependency, m.uses_module_system));
        for d in &m.decls {
            let parts: Vec<String> = d.parts.iter().map(|p| format!("{} {:?}", p.name, p.outcome)).collect();
            out.push(format!("{}: {} {} {} {:?} {:?} {:?} {} {parts:?}", m.name, d.kind, d.name, d.origin.name(), d.reason, d.status, d.axioms, d.compiler_trust));
        }
    }
    out.extend(report.discrepancies.iter().map(|d| format!("discrepancy {d}")));
    let mut writer = Writer::new(&report.env.store);
    out.extend(report.rejected.iter().map(|d| {
        let mut bytes = Vec::new();
        writer.decl(d, &mut bytes);
        format!("rejected {}", String::from_utf8_lossy(&bytes))
    }));
    out
}

/// The project's part of the environment: its declarations as they are written out, and which module holds which
/// constant, how it shows it, in the order of the tables.
fn environment(report: &ProjectReport) -> Vec<String> {
    let env = &report.env;
    let mut writer = Writer::new(&env.store);
    let mut out = Vec::new();
    let mut first_row = env.const_count() as u32;
    for &index in &report.module_indices {
        let module = env.module(index);
        first_row = first_row.min(module.first_const);
        out.push(format!("module {index} {} {}", env.store.names.display(module.name), module.flags));
        for unit in module.first_unit..module.first_unit + module.units {
            let mut bytes = Vec::new();
            writer.decl(&env.decl(unit), &mut bytes);
            out.push(String::from_utf8_lossy(&bytes).into_owned());
        }
    }
    for index in first_row..env.const_count() as u32 {
        let row = env.const_row(index);
        out.push(format!("{index} {} in {} unit {} kind {} flags {}", env.store.names.display(row.name), row.module, row.unit, row.kind, row.flags));
    }
    out
}

fn same(what: &str, one: &[String], other: &[String]) {
    let differs = one.iter().zip(other).filter(|(a, b)| a != b).take(5);
    for (a, b) in differs {
        println!("[modules] {what}:\n  in order: {:.400}\n  at once:  {:.400}", a, b);
    }
    assert!(one == other, "{what}: {} lines in order, {} at once", one.len(), other.len());
}

fn compare(what: &str, in_order: &ProjectReport, at_once: &ProjectReport) {
    same(&format!("{what}: the report"), &said(in_order), &said(at_once));
    same(&format!("{what}: the environment"), &environment(in_order), &environment(at_once));
}

/// Put the statement of the theorem `name` where its proof is, in what the host wrote.
fn forge(file: &Path, name: &str) {
    let text = std::fs::read_to_string(file).unwrap();
    let index = text
        .lines()
        .find(|l| l.contains(&format!("\"str\":\"{name}\"}}}}")))
        .and_then(|l| l.strip_prefix("{\"in\":")?.split(',').next()?.parse::<u32>().ok())
        .expect("the name's record");
    let record = text.lines().find(|l| l.starts_with("{\"thm\":") && l.contains(&format!("\"name\":{index},"))).expect("the theorem's record");
    let field = |key: &str| record.split(&format!("\"{key}\":")).nth(1).unwrap().split([',', '}']).next().unwrap().to_string();
    let forged = record.replace(&format!("\"value\":{}", field("value")), &format!("\"value\":{}", field("type")));
    assert_ne!(forged, record);
    std::fs::write(file, text.replace(record, &forged)).unwrap();
}

#[test]
fn modules_at_once_come_to_the_same() {
    let Some(host) = host() else { return };
    for fixture in ["project", "independent", "stages", "tactics"] {
        let dir = std::env::temp_dir().join(format!("shomei-modules-{fixture}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        copy_dir(&Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures").join(fixture), &dir);
        let ws = Workspace::resolve(&dir, &host.lean).unwrap();
        let options = ProjectOptions { reuse_modules: false, timeout: TIMEOUT, ..ProjectOptions::default() };
        let in_order = check_project(&host, &ws, &options).unwrap();
        assert!(in_order.staged);
        for jobs in [2, 4] {
            let at_once = check_project(&host, &ws, &ProjectOptions { jobs, ..options.clone() }).unwrap();
            assert!(at_once.stages.iter().any(|s| s.name == "modules: elaborated and checked"), "{fixture}: several modules at once");
            compare(&format!("{fixture} with {jobs} threads"), &in_order, &at_once);
        }
        // What the first run left is what the second one finds, whichever way each goes.
        let kept = ProjectOptions { reuse_modules: true, ..options.clone() };
        let first = check_project(&host, &ws, &ProjectOptions { jobs: 4, ..kept.clone() }).unwrap();
        for jobs in [1, 4] {
            let again = check_project(&host, &ws, &ProjectOptions { jobs, ..kept.clone() }).unwrap();
            assert!(again.modules.iter().all(|m| m.reused), "{fixture}: the modules are as an earlier run found them");
            same(&format!("{fixture} again with {jobs} threads: the environment"), &environment(&first), &environment(&again));
        }
        if fixture == "project" {
            // A proof the host hands over that is none: nothing that builds on it counts, at once as in order.
            forge(&dir.join(".lake/shomei/decls.ndjson"), "two_eq");
            let in_order = check_project(&host, &ws, &options).unwrap();
            assert!(in_order.reused_exports);
            let at_once = check_project(&host, &ws, &ProjectOptions { jobs: 4, ..options.clone() }).unwrap();
            let status = |name: &str| &at_once.modules.iter().flat_map(|m| &m.decls).find(|d| d.name == name).unwrap().status;
            assert!(matches!(status("Demo.two_eq"), Status::Failed(m) if m.contains("the kernel rejects")));
            assert!(matches!(status("Demo.uses_two_eq"), Status::Failed(m) if m.contains("Demo.two_eq")));
            assert!(at_once.stages.iter().all(|s| s.name != "modules: elaborated and checked"), "done again in order");
            compare("project with a forged proof", &in_order, &at_once);
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// Two checks of one project at the same time, the second after an edit: neither reads what the other writes.
#[test]
fn checks_of_one_project_take_turns() {
    let Some(host) = host() else { return };
    let dir = std::env::temp_dir().join(format!("shomei-modules-turns-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    copy_dir(&Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/stages"), &dir);
    let ws = Workspace::resolve(&dir, &host.lean).unwrap();
    // Each makes the host's files anew.
    let options = ProjectOptions { reuse_modules: false, reuse_exports: false, timeout: TIMEOUT, ..ProjectOptions::default() };
    let alone = said(&check_project(&host, &ws, &options).unwrap());
    let run = || said(&check_project(&host, &ws, &options).unwrap());
    let (one, other) = std::thread::scope(|scope| {
        let other = scope.spawn(run);
        (run(), other.join().unwrap())
    });
    same("one of two checks at once", &alone, &one);
    same("the other", &alone, &other);
    let _ = std::fs::remove_dir_all(&dir);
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

/// `SHOMEI_CORPUS`: the corpora (default: con-nf, pfr); `SHOMEI_ONLY`: the modules to check, with what they import;
/// `SHOMEI_JOBS`: the threads (default 4).
#[test]
#[ignore = "elaborates whole projects twice"]
fn modules_of_the_corpora_at_once_come_to_the_same() {
    let Some(host) = host() else { return };
    let list = |name: &str, default: &str| -> Vec<String> { std::env::var(name).unwrap_or_else(|_| default.into()).split(',').filter(|s| !s.is_empty()).map(str::to_string).collect() };
    let jobs = std::env::var("SHOMEI_JOBS").ok().and_then(|n| n.parse().ok()).unwrap_or(4);
    for corpus in list("SHOMEI_CORPUS", "con-nf,pfr") {
        let dir = corpora_dir().join(&corpus);
        if !dir.is_dir() {
            assert!(!required(), "the corpus {corpus} is not at {}", dir.display());
            println!("[modules] {corpus}: NOT RUN: no checkout at {}", dir.display());
            continue;
        }
        let ws = Workspace::resolve(&dir, &host.lean).unwrap();
        let options = ProjectOptions { allow_compiler_trust: true, pack_roots: pack_roots(&dir), timeout: TIMEOUT, reuse_modules: false, targets: list("SHOMEI_ONLY", ""), ..ProjectOptions::default() };
        let run = |jobs: usize| {
            let report = check_project(&host, &ws, &ProjectOptions { jobs, ..options.clone() }).unwrap();
            for stage in &report.stages {
                println!("[modules] {corpus}, {jobs} threads: {}: {:.1} s, processor {:.1} s", stage.name, stage.wall.as_secs_f64(), stage.cpu.as_secs_f64());
            }
            let totals = report.totals();
            println!("[modules] {corpus}, {jobs} threads: {} declarations, {} own, {} failed; largest resident set {:.1} GiB", totals.decls, totals.own, totals.failed, shomei_build::measure::peak_memory() as f64 / (1u64 << 30) as f64);
            (said(&report), environment(&report))
        };
        let (in_order, at_once) = (run(1), run(jobs));
        same(&format!("{corpus}: the report"), &in_order.0, &at_once.0);
        same(&format!("{corpus}: the environment"), &in_order.1, &at_once.1);
    }
}
