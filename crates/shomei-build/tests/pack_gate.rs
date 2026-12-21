//! M0.3 gate (`roadmap/milestones.md`): environment packs made from the
//! host's view of real libraries.
//!
//! - Import closure isolation: a pack with two modules that do not import
//!   each other; a file that imports one sees nothing of the other.
//! - The Mathlib pack: every declaration checked by the kernel when the
//!   pack is made, and the pack opened and answering in under 100 ms.
//!
//! Both need the official Lean toolchain and minutes of host work, so they
//! run under `scripts/gate.sh M0.3` (`--include-ignored`).

use shomei_build::{PackOptions, PackReport, build_pack};
use shomei_host::{Host, HostKind, Workspace};
use shomei_store::{
    NameId,
    aux::{ConstKind, Key},
    env::{Env, ImportOf, View, fact},
    pack::{self, Pack, TRIE_INSTANCES, TRIE_SIMP_POST, key_rows},
};
use std::{
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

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

fn print_report(what: &str, report: &PackReport) {
    eprintln!(
        "[pack] {what}: {} modules, {} constants ({} marked as for metaprograms only; {} unsafe or partial ones not in it), {} terms, {} instances, {} simp entries, {} syntax entries ({} modules without source), {:.1} MiB, identity {}",
        report.modules,
        report.constants,
        report.meta_only,
        report.not_exported,
        report.terms,
        report.instances,
        report.simp_entries,
        report.syntax_entries,
        report.modules_without_source,
        report.bytes as f64 / (1 << 20) as f64,
        &report.info.identity_hex()[..16],
    );
    for stage in &report.timings {
        eprintln!("[pack]   {}: {:.1} s", stage.name, stage.wall.as_secs_f64());
    }
}

fn import(env: &Env, module: &str) -> ImportOf {
    ImportOf { module: env.store.names.dotted(module), all: false, exported: false }
}

/// The instances and simp theorems a view sees, through the pack's trees.
fn through_trees(pack: &Pack, view: &View, instance_path: &[Key], simp_path: &[Key]) -> (Vec<String>, Vec<String>) {
    let env = &pack.env;
    let closed = |_: NameId| false;
    let instances = pack
        .tries
        .exact(pack.tries.root(TRIE_INSTANCES, NameId::ANON).unwrap(), &key_rows(&env.store, instance_path))
        .iter()
        .map(|&row| env.instance(row))
        .filter(|row| env.instance_visible(view, row, &closed))
        .map(|row| env.store.names.display(row.name))
        .collect();
    let simp_root = pack.tries.root(TRIE_SIMP_POST, env.store.names.dotted("simp")).unwrap();
    let simps = pack
        .tries
        .exact(simp_root, &key_rows(&env.store, simp_path))
        .iter()
        .map(|&row| env.simp(row))
        .filter(|row| env.simp_visible(view, row, &closed))
        .map(|row| env.store.names.display(row.decl))
        .collect();
    (instances, simps)
}

#[test]
#[ignore = "builds a pack with the host; run by scripts/gate.sh M0.3"]
fn a_file_sees_only_its_import_closure_of_a_pack() {
    let host = Host::discover(Some(HostKind::Lean)).expect("the official Lean toolchain");
    let dir = std::env::temp_dir().join(format!("shomei-m03-independent-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    copy_dir(&Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/independent"), &dir);
    let ws = Workspace::resolve(&dir, &host.lean).unwrap();
    let built = host.build(&ws, &[], Duration::from_secs(900)).unwrap();
    assert!(built.success, "{}", built.diagnostics());

    let out = dir.join("independent.pack");
    let options = PackOptions { exports: Some(dir.join("exports")), ..PackOptions::default() };
    let roots = ["Left".to_string(), "Right".to_string()];
    let report = build_pack(&host, &ws, &roots, &out, &options).unwrap();
    print_report("two independent modules over Init", &report);
    assert!(report.info.checked);
    // Made again from the same host files, the pack is the same bytes.
    let again = dir.join("again.pack");
    let second = build_pack(&host, &ws, &roots, &again, &options).unwrap();
    assert_eq!(second.info, report.info);
    assert!(std::fs::read(&out).unwrap() == std::fs::read(&again).unwrap(), "the pack is not deterministic");

    let pack = pack::open(&out).unwrap();
    let env = &pack.env;
    let n = |s: &str| env.store.names.dotted(s);
    assert_eq!(pack.info, report.info);
    let left = env.view(false, &[import(env, "Left")]).unwrap();
    let right = env.view(false, &[import(env, "Right")]).unwrap();
    let both = env.view(false, &[import(env, "Left"), import(env, "Right")]).unwrap();
    let neither = env.view(false, &[import(env, "Common")]).unwrap();

    // Declarations.
    for (view, sees_left, sees_right) in [(&left, true, false), (&right, false, true), (&both, true, true), (&neither, false, false)] {
        for (name, expected) in [
            ("leftValue", sees_left),
            ("leftValue_eq", sees_left),
            ("instMarkedNatLeft", sees_left),
            ("rightValue", sees_right),
            ("rightValue_eq", sees_right),
            ("instMarkedNatRight", sees_right),
        ] {
            assert_eq!(env.find_const(view, n(name)).is_some(), expected, "{name}");
        }
        // What both import is seen by all, Init included.
        assert!(env.find_const(view, n("Marked")).is_some());
        assert!(env.find_const(view, n("Nat.add")).is_some());
        assert!(env.has_fact(view, n("Marked"), fact::CLASS));
        assert_eq!(env.has_fact(view, n("instMarkedNatLeft"), fact::INSTANCE), sees_left);
    }
    let left_value = env.find_const(&left, n("leftValue")).unwrap();
    assert_eq!(left_value.kind(), ConstKind::Def);
    assert!(left_value.value().is_some());
    // A theorem is in the pack with its statement only.
    let thm = env.find_const(&left, n("leftValue_eq")).unwrap();
    assert_eq!(thm.kind(), ConstKind::Thm);
    assert_eq!(thm.row.value, shomei_store::env::NONE);

    // Instances and simp theorems, through the trees built with the pack.
    let instance_path = [Key::Const(n("Marked"), 1), Key::Const(n("Nat"), 0)];
    let simp_left = [Key::Const(n("leftValue"), 0)];
    let simp_right = [Key::Const(n("rightValue"), 0)];
    assert_eq!(through_trees(&pack, &left, &instance_path, &simp_left), (vec!["instMarkedNatLeft".into()], vec!["leftValue_eq".into()]));
    assert_eq!(through_trees(&pack, &left, &instance_path, &simp_right), (vec!["instMarkedNatLeft".into()], vec![]));
    assert_eq!(through_trees(&pack, &right, &instance_path, &simp_right), (vec!["instMarkedNatRight".into()], vec!["rightValue_eq".into()]));
    assert_eq!(through_trees(&pack, &right, &instance_path, &simp_left), (vec!["instMarkedNatRight".into()], vec![]));
    assert_eq!(through_trees(&pack, &both, &instance_path, &simp_left).0, ["instMarkedNatLeft", "instMarkedNatRight"]);
    assert!(through_trees(&pack, &neither, &instance_path, &simp_left).0.is_empty());

    // The syntax table: the notations of the two modules, with their scope,
    // and those of Init.
    let syntax = String::from_utf8_lossy(pack.syntax.as_slice()).into_owned();
    let of_module = |module: &str| -> Vec<&str> {
        syntax.lines().filter(|l| l.starts_with(&format!("{{\"module\":\"{module}\","))).collect()
    };
    assert_eq!(of_module("Left").len(), 1);
    assert!(of_module("Left")[0].contains("\"keyword\":\"infixl\"") && of_module("Left")[0].contains("\"attr\":\"global\""));
    assert!(of_module("Right")[0].contains("\"attr\":\"scoped\"") && of_module("Right")[0].contains("\"namespace\":\"Right\""));
    assert!(of_module("Init.Prelude").len() > 20 || of_module("Init.Core").len() > 10);
    assert!(report.modules_without_source < report.modules / 10);
    drop(pack);
    let _ = std::fs::remove_dir_all(&dir);
}

fn mathlib_checkout() -> PathBuf {
    std::env::var_os("SHOMEI_MATHLIB").map(PathBuf::from).unwrap_or_else(|| {
        PathBuf::from(std::env::var_os("HOME").expect("HOME")).join("wgkz/lean-kernel-arena/_build/tests/work/mathlib/src")
    })
}


#[test]
#[ignore = "exports and checks all of Mathlib (minutes, gigabytes); run by scripts/gate.sh M0.3"]
fn the_mathlib_pack_is_checked_and_opens_in_100_ms() {
    let host = Host::discover(Some(HostKind::Lean)).expect("the official Lean toolchain");
    let checkout = mathlib_checkout();
    assert!(checkout.join("Mathlib.lean").is_file(), "no Mathlib checkout at {} (set SHOMEI_MATHLIB)", checkout.display());
    let ws = Workspace::resolve(&checkout, &host.lean).unwrap();
    assert_eq!(ws.package, "mathlib");
    // The place a project that depends on this Mathlib looks for its pack:
    // made here, it is shared with the gates that check such projects.
    let roots = ["Lean", "Mathlib", "Std"].map(String::from);
    let location = shomei_build::pack_build::locate(&ws, &roots).unwrap();
    eprintln!("[pack] {} (host files in {})", location.pack.display(), location.exports.display());
    let out = location.pack.clone();
    let options = PackOptions { exports: Some(location.exports.clone()), ..PackOptions::default() };
    let report = build_pack(&host, &ws, &roots, &out, &options).unwrap();
    assert!(shomei_build::pack_build::is_current(&report.info));
    assert_eq!(shomei_build::pack_build::manifest_field(&report.info, "packages").map(|p| p.matches("mathlib@fc4f59e577fe").count()), Some(1));
    print_report("Mathlib fc4f59e577fe", &report);
    // Every declaration was checked by the kernel when the pack was made.
    assert!(report.info.checked);
    assert!(report.info.manifest.contains("\"checked\":\"true\""));
    assert!(report.modules > 8000 && report.constants > 400_000, "{report:?}");

    // Opening the pack and answering a first request, with the file in memory.
    let request = |pack: &Pack| {
        let env = &pack.env;
        let n = |s: &str| env.store.names.dotted(s);
        let view = env.view(true, &[ImportOf { module: n("Mathlib"), all: false, exported: false }]).unwrap();
        let add_comm = env.find_const(&view, n("add_comm")).expect("add_comm");
        assert_eq!(add_comm.kind(), ConstKind::Axiom, "a theorem is an axiom to importers");
        assert!(env.find_const(&view, n("Real")).is_some());
        assert!(env.has_fact(&view, n("Monoid"), fact::CLASS));
        // An instance through the tree: `Add ℕ`.
        let root = pack.tries.root(TRIE_INSTANCES, NameId::ANON).unwrap();
        let rows = pack.tries.exact(root, &key_rows(&env.store, &[Key::Const(n("Add"), 1), Key::Const(n("Nat"), 0)]));
        let found = rows.iter().any(|&r| {
            let row = env.instance(r);
            env.instance_visible(&view, &row, &|_| false) && row.name == n("instAddNat")
        });
        assert!(found, "instAddNat");
        view.len()
    };
    let warm = pack::open(&out).unwrap();
    let visible = request(&warm);
    assert!(visible > 7000, "import Mathlib sees {visible} modules");
    drop(warm);
    let mut times: Vec<Duration> = (0..9)
        .map(|_| {
            let start = Instant::now();
            let pack = pack::open(&out).unwrap();
            request(&pack);
            start.elapsed()
        })
        .collect();
    times.sort();
    eprintln!(
        "[pack] open and first request: median {:.1} ms, max {:.1} ms over {} runs",
        times[times.len() / 2].as_secs_f64() * 1e3,
        times.last().unwrap().as_secs_f64() * 1e3,
        times.len()
    );
    assert!(times[times.len() / 2] < Duration::from_millis(100), "{times:?}");
}
