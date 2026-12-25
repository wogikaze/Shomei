//! M1.3 gate (`roadmap/milestones.md`): the proof-body and declaration
//! stages of the fallback, read sets, and what an edit makes run again.
//!
//! The official Lean toolchain is required: it is the host.

use shomei_build::{
    ProjectOptions, check_project,
    diff::{Side, diff_decls},
    project::KernelPolicy,
    statements::{StatementOptions, Verdict, check_statements},
    stub::stubbed_project,
};
use shomei_host::DeclFiles;
use shomei_store::{Decl, Store};
use std::collections::{BTreeMap, BTreeSet};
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
            eprintln!("[stages] NOT RUN: {e}");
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

fn sorted(names: &[String]) -> Vec<&str> {
    let mut names: Vec<&str> = names.iter().map(String::as_str).collect();
    names.sort();
    names
}

/// A copy of the fixture project in a directory of its own.
fn fixture(what: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("shomei-m13-{what}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    copy_dir(&Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/stages"), &dir);
    dir
}

/// M1.3: a statement elaborated before the host's part of its file was there stands when what it read is not
/// what arrived, and is made again otherwise; either way the statements end up the host's.
#[test]
fn statements_made_before_the_host_stand_unless_they_read_what_arrives() {
    let Some(host) = host() else { return };
    let dir = fixture("reads");
    let ws = Workspace::resolve(&dir, &host.lean).unwrap();
    check_project(&host, &ws, &ProjectOptions { kernel: KernelPolicy::Skip, ..ProjectOptions::default() }).unwrap();
    let options = StatementOptions { optimistic: true, only: vec!["Stg.Fill".into()], timeout: TIMEOUT, ..StatementOptions::default() };
    let report = check_statements(&host, &ws, &options).unwrap();
    println!("[stages] reads: {}", report.summary());
    println!("[stages] reads: kept {:?}", report.kept);
    println!("[stages] reads: made again {:?}", report.remade);
    for theorem in &report.theorems {
        assert_eq!(theorem.verdict, Verdict::Agrees, "{}: {:?}", theorem.name, theorem.verdict);
    }
    assert_eq!(report.theorems.len(), 9);
    assert_eq!(sorted(&report.kept), ["apart", "apart_again", "apart_in_section", "apart_last", "before_all"]);
    assert_eq!(sorted(&report.remade), ["on_base", "on_default", "on_shifted", "on_tag"]);
    let _ = std::fs::remove_dir_all(&dir);
}

fn origins(report: &shomei_build::project::ProjectReport) -> Vec<(String, &'static str, &'static str)> {
    report.modules.iter().flat_map(|m| m.decls.iter().map(|d| (d.name.clone(), d.origin.name(), d.status.name()))).collect()
}

/// M1.3: a project goes through the stages of the fallback.  A theorem whose statement Shomei makes takes its
/// proof from the host; every other declaration is the host's; the kernel accepts them all.  M2.1: with proofs
/// asked for, a theorem whose proof Shomei makes too, and the kernel accepts as Shomei made it, is Shomei's own.
#[test]
fn a_project_goes_through_the_stages() {
    let Some(host) = host() else { return };
    let dir = fixture("stages");
    let ws = Workspace::resolve(&dir, &host.lean).unwrap();
    for (optimistic, proofs) in [(false, false), (true, false), (false, true), (true, true)] {
        let options = ProjectOptions { optimistic, proofs, reuse_modules: false, ..ProjectOptions::default() };
        let report = check_project(&host, &ws, &options).unwrap();
        println!("[stages] project (optimistic: {optimistic}, proofs: {proofs}):\n{}", report.summary());
        for decl in report.modules.iter().flat_map(|m| &m.decls).filter(|d| d.origin.name() != "declaration") {
            println!("[stages]   {:10} {} {}", decl.origin.name(), decl.name, decl.reason.as_deref().unwrap_or(""));
        }
        assert!(report.staged);
        assert!(report.discrepancies.is_empty(), "{:?}", report.discrepancies);
        assert_eq!(report.exit_code(), 0, "{:?}", report.problems());
        let totals = report.totals();
        assert_eq!(totals.checked, totals.decls);
        assert_eq!(totals.module, 0);
        // The theorems written in the files: their statements are Shomei's.
        let origins = origins(&report);
        let origin_of = |name: &str| origins.iter().find(|(n, ..)| n == name).unwrap_or_else(|| panic!("no declaration {name}")).1;
        // (Their proofs are terms and `rfl`: Shomei makes them all.)
        for theorem in ["before_all", "apart", "on_base", "on_tag", "on_default", "on_shifted", "double_eq", "double_zero", "double_comm", "double_two", "named_nat", "quadruple_eq"] {
            assert_eq!(origin_of(theorem), if proofs { "own" } else { "proofBody" }, "{theorem}");
        }
        for other in ["base", "Tag", "instTagNat", "preferred", "shifted", "double", "Named", "quadruple"] {
            assert_eq!(origin_of(other), if proofs { "own" } else { "declaration" }, "{other}");
        }
        assert_eq!((totals.own, totals.proof_body), if proofs { (40, 0) } else { (0, 15) });
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// M1.3: what an edit makes run again.  A module is processed again when its source or what the modules it
/// imports show has changed; a proof is not shown.
#[test]
fn an_edit_of_a_proof_leaves_the_modules_downstream_alone() {
    let Some(host) = host() else { return };
    let dir = fixture("edits");
    let ws = Workspace::resolve(&dir, &host.lean).unwrap();
    let run = |what: &str| {
        let report = check_project(&host, &ws, &ProjectOptions::default()).unwrap();
        assert_eq!(report.exit_code(), 0, "{what}: {:?}", report.problems());
        let reused: Vec<String> = report.modules.iter().filter(|m| m.reused).map(|m| m.name.clone()).collect();
        println!("[stages] {what}: taken as found before: {reused:?}");
        (sorted(&reused).into_iter().map(str::to_string).collect::<Vec<_>>(), origins(&report))
    };
    let (reused, first) = run("first run");
    assert!(reused.is_empty());
    let (reused, again) = run("nothing changed");
    assert_eq!(reused, ["Stg", "Stg.Down", "Stg.Fill", "Stg.Up"]);
    assert_eq!(first, again, "what was found before is what is reported");

    // The proof of a theorem of the module above, and nothing else.
    let up = dir.join("Stg/Up.lean");
    let text = std::fs::read_to_string(&up).unwrap();
    // (Not a proof by `rfl`: Lean marks a theorem proved so for `dsimp`, which the modules below can tell.)
    let edited = text.replace(":= Nat.add_comm _ _", ":= Nat.add_comm (double a) (double b)");
    assert_ne!(text, edited);
    std::fs::write(&up, &edited).unwrap();
    let (reused, after_proof) = run("a proof edited above");
    assert_eq!(reused, ["Stg", "Stg.Down", "Stg.Fill"], "only the module edited is processed again");
    assert_eq!(first, after_proof);

    // Something the module above shows: an instance more.
    std::fs::write(&up, format!("{edited}\ninstance : Named Bool := ⟨\"Bool\"⟩\n")).unwrap();
    let (reused, _) = run("an instance added above");
    assert_eq!(reused, ["Stg.Fill"], "the modules below are processed again");
    let _ = std::fs::remove_dir_all(&dir);
}


/// What leaving the proofs out of a project changed in what the host makes of it.
#[derive(Debug, Default)]
struct Stubbing {
    /// Theorems whose proofs were left out, and the declarations compared.
    stubbed: usize,
    compared: usize,
    /// Declarations that are there both ways and are not the same: what a proof makes for itself or Lean makes
    /// when something is first used (they are numbered in the order they are made), and anything else.
    auxiliary_differ: usize,
    differences: Vec<String>,
    /// Declarations made only with the proofs, or only without: what a proof makes for itself (named under its
    /// theorem), what Lean makes when it is first used (an equation lemma, a matcher's splitter), and anything
    /// else.
    of_proofs: usize,
    on_demand: usize,
    others: Vec<String>,
    /// Declarations that the host wrote with one module with the proofs and with another without (a
    /// declaration is written once, with the first module that holds it).
    moved: usize,
    /// Records of the elaboration data on one side only, by kind: those about a theorem itself (what Lean
    /// tells from its proof), and those about anything else that is not auxiliary.
    of_theorems: BTreeMap<String, usize>,
    records: BTreeMap<String, usize>,
    record_examples: Vec<String>,
}

/// Build the project at `dir` with the proofs of its theorems left out, in a copy at `copy`, and compare what the
/// host makes of the two (premise V4).
fn stub_and_compare(host: &Host, dir: &Path, copy: &Path, pack_roots: Option<Vec<String>>) -> Stubbing {
    let ws = Workspace::resolve(dir, &host.lean).unwrap();
    let project =
        ProjectOptions { kernel: KernelPolicy::Skip, stages: false, reuse_modules: false, pack_roots: pack_roots.clone(), timeout: TIMEOUT, ..ProjectOptions::default() };
    check_project(host, &ws, &project).unwrap();
    let options = StatementOptions { pack_roots, timeout: TIMEOUT, ..StatementOptions::default() };
    // The elaboration data of the original (the statements' check writes it; no module's statements are asked).
    let none = StatementOptions { only: vec!["\u{0}".into()], ..options.clone() };
    check_statements(host, &ws, &none).unwrap();
    let _ = std::fs::remove_dir_all(copy);
    let stubbed = stubbed_project(host, &ws, &options, copy).unwrap();
    let ws2 = Workspace::resolve(copy, &host.lean).unwrap();
    check_project(host, &ws2, &project).unwrap();
    check_statements(host, &ws2, &none).unwrap();

    let files = |root: &Path| {
        let exports = root.join(".lake/shomei");
        DeclFiles { decls: exports.join("decls.ndjson"), modules: exports.join("decls.modules.ndjson"), axioms: None }
    };
    let store = Store::new();
    let everything = |_: &str| true;
    let (left, right) = (Side::read(&store, &files(dir), &everything).unwrap(), Side::read(&store, &files(copy), &everything).unwrap());
    // A private name without what makes it private: `_private.M.0.T.match_1` is `T.match_1`.
    let public = |name: &str| match name.strip_prefix("_private.").and_then(|rest| rest.split_once(".0.")) {
        Some((_, public)) => public.to_string(),
        None => name.to_string(),
    };
    let theorems: BTreeSet<String> = left.decls.iter().filter(|(_, d)| matches!(d, Decl::Thm { .. })).map(|(_, d)| public(&store.names.display(d.main_name()))).collect();
    let diff = diff_decls(&store, &left, &right, &|_| false);
    // A name under a theorem's: `T._proof_1`.
    let under_theorem = |name: &str| {
        let name = public(name);
        name.match_indices('.').any(|(i, _)| theorems.contains(&name[..i]))
    };
    // A name Lean gives to what it makes when something is first used, or to a part of such a thing.
    let made_on_demand = |last: &str| {
        let numbered = |prefix: &str| last.strip_prefix(prefix).is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit() || b == b'_'));
        ["eq_", "_simp_", "match_", "_sparseCasesOn_", "_proof_", "_unary", "hcongr_", "_at_", "_spec_", "_cstage", "_lambda_", "_elam_", "_redArg", "_closed_"].iter().any(|p| numbered(p) || last.starts_with(p))
            || matches!(last, "congr_simp" | "splitter" | "eq_def" | "else_eq" | "_arg_pusher" | "hcongr" | "fun_cases" | "induct" | "induct_unfolding" | "fun_cases_unfolding" | "_unsafe_rec" | "_mutual" | "mutual_induct" | "_boxed" | "_override" | "_impl")
    };
    let on_demand = |name: &str| public(name).split('.').any(made_on_demand);
    let mut out = Stubbing { stubbed: stubbed.len(), compared: diff.compared, ..Stubbing::default() };
    for difference in &diff.differences {
        if under_theorem(&difference.name) || on_demand(&difference.name) {
            out.auxiliary_differ += 1;
        } else {
            out.differences.push(format!("{}: {}: {}", difference.module, difference.name, difference.what.join("; ")));
        }
    }
    let name_of = |entry: &str| entry.split_once(": ").map_or(entry, |(_, name)| name).to_string();
    let (only_with, only_without): (BTreeSet<String>, BTreeSet<String>) = (diff.only_left.iter().map(|e| name_of(e)).collect(), diff.only_right.iter().map(|e| name_of(e)).collect());
    for (side, entries) in [("with proofs only", &diff.only_left), ("without proofs only", &diff.only_right)] {
        for entry in entries {
            let name = &name_of(entry);
            if only_with.contains(name) && only_without.contains(name) {
                out.moved += 1;
            } else if under_theorem(name) {
                out.of_proofs += 1;
            } else if on_demand(name) {
                out.on_demand += 1;
            } else {
                out.others.push(format!("{side}: {entry}"));
            }
        }
    }
    // The records of the elaboration data (what is registered about the declarations: instances, simp sets,
    // reducibility, …), module by module, but the places of declarations.
    let records = |root: &Path| -> BTreeMap<String, BTreeSet<String>> {
        let meta = root.join(".lake/shomei/elab-meta");
        let listed = std::fs::read_to_string(meta.join("modules.txt")).unwrap_or_default();
        listed
            .lines()
            .enumerate()
            .map(|(i, module)| {
                let lines = std::fs::read_to_string(meta.join(format!("{i}.jsonl"))).unwrap_or_default();
                (module.to_string(), lines.lines().filter(|l| !l.starts_with("{\"declRanges\"")).map(str::to_string).collect())
            })
            .collect()
    };
    let (with, without) = (records(dir), records(copy));
    let spelled = |value: Option<&serde_json::Value>| -> String {
        let parts = value.and_then(|v| v.as_array()).cloned().unwrap_or_default();
        parts.iter().map(|p| p.as_str().map_or_else(|| p.to_string(), str::to_string)).collect::<Vec<_>>().join(".")
    };
    for (module, lines) in &with {
        let other = without.get(module).cloned().unwrap_or_default();
        for line in lines.symmetric_difference(&other) {
            // The name the record is about: the first value of the record, or the theorem of a simp lemma.
            let value: serde_json::Value = serde_json::from_str(line).unwrap_or_default();
            let Some((kind, about)) = value.as_object().and_then(|o| o.iter().next()) else { continue };
            let about = match value.get("thm") {
                Some(thm) if !thm.is_null() => spelled(Some(thm)),
                _ => spelled(Some(about)),
            };
            if under_theorem(&about) || on_demand(&about) || kind == "namespace" {
                continue;
            }
            if theorems.contains(&public(&about)) {
                *out.of_theorems.entry(kind.clone()).or_default() += 1;
                continue;
            }
            *out.records.entry(kind.clone()).or_default() += 1;
            if out.record_examples.len() < 8 {
                out.record_examples.push(format!("{module}: {}", line.chars().take(200).collect::<String>()));
            }
        }
    }
    out
}

fn show_stubbing(what: &str, found: &Stubbing) {
    println!(
        "[stages] stubs, {what}: {} proofs left out, {} declarations compared: {} differ ({} more among what proofs and first uses make); made on one side only: {} for a proof, {} on demand, {} others ({} written with another module); records on one side only: of theorems {:?}, of others {:?}",
        found.stubbed,
        found.compared,
        found.differences.len(),
        found.auxiliary_differ,
        found.of_proofs,
        found.on_demand,
        found.others.len(),
        found.moved / 2,
        found.of_theorems,
        found.records
    );
    for line in found.differences.iter().chain(&found.others).chain(&found.record_examples).take(24) {
        println!("[stages] stubs, {what}: {line}");
    }
}

/// M1.3, premise V4: with the proofs of its theorems left out, the host makes the same other declarations of a
/// project.
#[test]
fn leaving_proofs_out_changes_no_other_declaration() {
    let Some(host) = host() else { return };
    let dir = fixture("stubs");
    let copy = std::env::temp_dir().join(format!("shomei-m13-stubbed-{}", std::process::id()));
    let found = stub_and_compare(&host, &dir, &copy, None);
    show_stubbing("fixture", &found);
    assert!(found.stubbed >= 4, "{found:?}");
    assert!(found.differences.is_empty() && found.others.is_empty() && found.records.is_empty() && found.of_theorems.is_empty(), "{found:?}");
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&copy);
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

/// M1.3, premise V4 on the corpora: each is built again with the proofs of its theorems left out, and what the
/// host makes of it is compared with what it makes of the project as written.
#[test]
#[ignore = "has the host build the corpora again without their proofs; run by scripts/gate.sh M1.3"]
fn leaving_proofs_out_of_the_corpora_changes_no_other_declaration() {
    let Some(host) = host() else { return };
    for name in corpora() {
        let dir = corpora_dir().join(&name);
        if !dir.is_dir() {
            assert!(!required(), "the corpus {name} is not at {}", dir.display());
            println!("[stages] stubs, {name}: NOT RUN: no checkout at {}", dir.display());
            continue;
        }
        let copy = corpora_dir().join(format!(".{name}-without-proofs"));
        let started = std::time::Instant::now();
        let found = stub_and_compare(&host, &dir, &copy, pack_roots(&dir));
        show_stubbing(&name, &found);
        println!("[stages] stubs, {name}: {:.0} s", started.elapsed().as_secs_f64());
        assert!(found.differences.is_empty(), "a declaration is not the same without the proofs");
        assert!(found.others.is_empty(), "a declaration that no proof made is made on one side only");
        let _ = std::fs::remove_dir_all(&copy);
    }
}


fn stage_time(report: &shomei_build::project::ProjectReport, name: &str) -> f64 {
    report.stages.iter().filter(|s| s.name == name).map(|s| s.wall.as_secs_f64()).sum()
}

/// M1.3 on the corpora: each goes through the stages of the fallback, and a second run finds every module as
/// the first left it.
#[test]
#[ignore = "checks whole projects; run by scripts/gate.sh M1.3"]
fn the_corpora_go_through_the_stages() {
    let Some(host) = host() else { return };
    for name in corpora() {
        let dir = corpora_dir().join(&name);
        if !dir.is_dir() {
            assert!(!required(), "the corpus {name} is not at {}", dir.display());
            println!("[stages] {name}: NOT RUN: no checkout at {}", dir.display());
            continue;
        }
        let ws = Workspace::resolve(&dir, &host.lean).unwrap();
        let options = ProjectOptions { allow_compiler_trust: true, pack_roots: pack_roots(&dir), timeout: TIMEOUT, ..ProjectOptions::default() };
        // What an earlier run left is put aside: the first run processes every module.
        let _ = std::fs::remove_dir_all(dir.join(".lake/shomei/modules"));
        let first = check_project(&host, &ws, &options).unwrap();
        let totals = first.totals();
        println!(
            "[stages] {name}: {} declarations in {} modules: proof body {}, declaration {}, module {}; {} checked, {} failed, {} disallowed, {} incomplete; statements {:.1} s, kernel {:.1} s; {} discrepancies",
            totals.decls,
            first.modules.iter().filter(|m| !m.dependency).count(),
            totals.proof_body,
            totals.declaration,
            totals.module,
            totals.checked,
            totals.failed,
            totals.disallowed,
            totals.incomplete,
            stage_time(&first, "elaborate: statements"),
            stage_time(&first, "kernel: project declarations"),
            first.discrepancies.len()
        );
        for discrepancy in first.discrepancies.iter().take(10) {
            println!("[stages] {name}: discrepancy: {discrepancy}");
        }
        assert!(first.staged);
        assert!(first.discrepancies.is_empty(), "a statement Shomei made is not the host's (S2)");
        assert_eq!(totals.failed, 0, "{:?}", first.problems().iter().take(5).collect::<Vec<_>>());
        assert_eq!(totals.module, 0);
        assert!(first.modules.iter().all(|m| !m.reused));

        let again = check_project(&host, &ws, &options).unwrap();
        println!(
            "[stages] {name}: again: {} of {} modules as found before; statements {:.1} s, kernel {:.1} s",
            again.modules.iter().filter(|m| m.reused).count(),
            again.modules.len(),
            stage_time(&again, "elaborate: statements"),
            stage_time(&again, "kernel: project declarations")
        );
        assert!(again.modules.iter().all(|m| m.reused), "a module was processed again though nothing changed");
        assert_eq!(origins(&first), origins(&again), "what was found before is what is reported");
    }
}

/// M1.3, premise V7: what one fallback costs at least.  The host elaborates a file that imports what the
/// project is built on and states one trivial theorem; nothing the host is asked can take less.
#[test]
#[ignore = "times the host on the corpora; run by scripts/gate.sh M1.3"]
fn the_host_takes_this_long_for_one_fallback() {
    let Some(host) = host() else { return };
    for name in corpora() {
        let dir = corpora_dir().join(&name);
        if !dir.is_dir() {
            assert!(!required(), "the corpus {name} is not at {}", dir.display());
            continue;
        }
        let ws = Workspace::resolve(&dir, &host.lean).unwrap();
        // What the project is built on: the roots of its pack (a library the project imports a part of has no
        // root that is built).
        let roots = match pack_roots(&dir) {
            Some(roots) => roots,
            None => {
                let project = shomei_build::project::project_modules(&ws, &[]).unwrap();
                shomei_build::project::dependency_roots(&ws, &host, &project).unwrap()
            }
        };
        let imports: String = roots.iter().map(|root| format!("import {root}\n")).collect();
        let file = dir.join(".lake/shomei/fallback-latency.lean");
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(&file, format!("{imports}\ntheorem shomei_fallback_latency : True := trivial\n")).unwrap();
        let mut times = Vec::new();
        for _ in 0..5 {
            let started = std::time::Instant::now();
            let messages = host.elaborate_file(&ws, &file, &[], TIMEOUT).unwrap();
            assert!(messages.iter().all(|m| !m.error), "{messages:?}");
            times.push(started.elapsed().as_secs_f64());
        }
        times.sort_by(|a, b| a.partial_cmp(b).unwrap());
        println!("[stages] fallback, {name}: the host takes at least {:.2} s (median {:.2} s of 5) for a file that imports {}", times[0], times[2], roots.join(", "));
        let _ = std::fs::remove_file(&file);
        assert!(times[0] > 0.05, "the host answered in {:.3} s: it cannot have loaded what the file imports", times[0]);
    }
}
