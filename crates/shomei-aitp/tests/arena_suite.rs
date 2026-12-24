//! M0.1 gate, kernel part (`roadmap/milestones.md`, `quality/conformance.md`):
//! every Lean Kernel Arena case, both the ones to accept and the ones to
//! reject, goes through the bundled kernel in three ways that must agree
//! with each other and with the expected outcome:
//!
//! 1. the command (`shomei-aitp-cli`), in its own process;
//! 2. the batch checker in this process (`scheduler::check_file`);
//! 3. the embedding API: the export is read into the term store, and each
//!    declaration is written out again as a bundle and checked by a session
//!    that carries the environment from one declaration to the next.
//!
//! Accepted environments are also written back as NDJSON and as susz and
//! checked again by the command.
//!
//! The Arena is an external checkout: `SHOMEI_ARENA` or
//! `~/wgkz/lean-kernel-arena`, with its tests built under `_build/tests`.
//! Without it the tests report that they did not run; set
//! `SHOMEI_REQUIRE_GATES=1` to make that a failure.

use shomei_aitp::embed::{self, Base, Bundle, Replay, Session, Snapshot, Verdict};
use shomei_store::{Decl, Store, ndjson};
use std::{
    fs::File,
    io::BufReader,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::{Arc, Mutex},
};

/// Registers a declaration again from the store, so that a snapshot holds
/// no text.
struct FromStore(Arc<Store>, Decl);

impl Replay for FromStore {
    fn records(&self) -> Vec<u8> {
        ndjson::bundle(&self.0, &self.1)
    }
}

fn bundle_of(store: &Arc<Store>, decl: &Decl) -> Bundle {
    Bundle::with_replay(ndjson::bundle(store, decl), Arc::new(FromStore(store.clone(), decl.clone())))
}

fn arena_tests() -> Option<PathBuf> {
    let root = std::env::var_os("SHOMEI_ARENA").map(PathBuf::from).or_else(|| {
        std::env::var_os("HOME").map(|h| PathBuf::from(h).join("wgkz/lean-kernel-arena"))
    })?;
    let built = root.join("_build/tests");
    if built.is_dir() {
        return Some(built);
    }
    assert!(
        std::env::var_os("SHOMEI_REQUIRE_GATES").is_none(),
        "the Lean Kernel Arena is required but {} does not exist",
        built.display()
    );
    eprintln!("[arena] NOT RUN: {} does not exist", built.display());
    None
}

struct Case {
    name: String,
    ndjson: PathBuf,
    accept: bool,
}

/// The cases of a directory of built tests: one `<name>.stats.json` with the
/// expected outcome next to each `<name>.ndjson`.
fn cases_in(dir: &Path, group: &str) -> Vec<Case> {
    let mut out = Vec::new();
    let Ok(entries) = std::fs::read_dir(dir) else {
        return out;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        let Some(stem) = path.file_name().and_then(|n| n.to_str()).and_then(|n| n.strip_suffix(".stats.json"))
        else {
            continue;
        };
        let stats: serde_json::Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
        let accept = match stats["outcome"].as_str() {
            Some("accept") => true,
            Some("reject") => false,
            other => panic!("{}: unknown outcome {other:?}", path.display()),
        };
        let ndjson = dir.join(format!("{stem}.ndjson"));
        assert!(ndjson.is_file(), "{} has no export", path.display());
        out.push(Case { name: format!("{group}{stem}"), ndjson, accept });
    }
    out.sort_by(|a, b| a.name.cmp(&b.name));
    out
}

fn cli_accepts(input: &Path) -> bool {
    let status = Command::new(env!("CARGO_BIN_EXE_shomei-aitp-cli"))
        .arg(input)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .expect("run shomei-aitp-cli");
    status.code() == Some(0)
}

fn batch_accepts(input: &Path) -> bool {
    let file = File::open(input).unwrap();
    let len = file.metadata().unwrap().len();
    shomei_aitp::scheduler::set_size_hint(len);
    shomei_aitp::scheduler::check_file(file, len).is_ok()
}

/// Read the export into a store and check it one declaration at a time.
/// On acceptance the environment is written back as NDJSON to `export_to`.
fn session_accepts(input: &Path, export_to: Option<&Path>) -> Result<(), String> {
    use std::io::Write as _;
    let store = Arc::new(Store::new());
    let mut session = Session::new(&Snapshot::new(Base::empty())).map_err(|e| e.message)?;
    let mut export = export_to.map(|path| {
        let mut out = std::io::BufWriter::new(File::create(path).unwrap());
        out.write_all(ndjson::header().as_bytes()).unwrap();
        (out, ndjson::Writer::new(&store), Vec::new())
    });
    let mut count = 0usize;
    ndjson::read(&store, BufReader::new(File::open(input).unwrap()), |decl| {
        let bundle = bundle_of(&store, &decl);
        match session.check(&bundle, true) {
            Verdict::Accepted => {
                count += 1;
                if let Some((out, writer, buffer)) = &mut export {
                    buffer.clear();
                    writer.decl(&decl, buffer);
                    out.write_all(buffer).unwrap();
                }
                Ok(())
            }
            Verdict::Rejected(e) | Verdict::Undecided(e) => Err(e.message),
        }
    })
    .map_err(|e| e.to_string())?;
    if let Some((mut out, ..)) = export {
        out.flush().unwrap();
    }
    assert_eq!(session.at().len(), count);
    assert_eq!(session.rebuilds(), 0);
    Ok(())
}

/// Exports beyond this size are checked but not written back: the writer's
/// tables for a whole library of that size do not fit beside the kernel.
const WRITE_BACK_LIMIT: u64 = 2 << 30;

struct Report {
    total: usize,
    unsound: Vec<String>,
    mismatches: Vec<String>,
}

fn run(cases: Vec<Case>, jobs: usize) -> Report {
    // The tests of this file run beside one another, each with files of its own.
    static RUNS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let run = RUNS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let scratch = std::env::temp_dir().join(format!("shomei-arena-{}-{run}", std::process::id()));
    std::fs::create_dir_all(&scratch).unwrap();
    let total = cases.len();
    let queue = Mutex::new(cases.into_iter());
    let report = Mutex::new(Report { total, unsound: Vec::new(), mismatches: Vec::new() });
    std::thread::scope(|scope| {
        for worker in 0..jobs {
            let (queue, report, scratch) = (&queue, &report, &scratch);
            scope.spawn(move || {
                loop {
                    let Some(case) = queue.lock().unwrap().next() else {
                        break;
                    };
                    let cli = cli_accepts(&case.ndjson);
                    // Each check gets a fresh thread: the kernel's tables are per thread.
                    let batch = embed::with_stack(|| batch_accepts(&case.ndjson));
                    let nd = scratch.join(format!("{worker}.ndjson"));
                    let sz = scratch.join(format!("{worker}.susz"));
                    let write_back = std::fs::metadata(&case.ndjson).unwrap().len() < WRITE_BACK_LIMIT;
                    let session =
                        embed::with_stack(|| session_accepts(&case.ndjson, write_back.then_some(nd.as_path())));
                    let mut notes = Vec::new();
                    if cli != case.accept {
                        notes.push(format!("command says {cli}"));
                    }
                    if batch != cli {
                        notes.push(format!("batch checker says {batch}"));
                    }
                    if session.is_ok() != cli {
                        notes.push(format!("sessions say {session:?}"));
                    }
                    if session.is_ok() && write_back {
                        // The environment written back is checked by the command, as NDJSON and as susz.
                        if !cli_accepts(&nd) {
                            notes.push("the NDJSON written back is rejected".into());
                        }
                        let opts = susz::pack::Options { threads: 1 };
                        match susz::pack::pack_file(nd.to_str().unwrap(), sz.to_str().unwrap(), &opts) {
                            Ok(_) if cli_accepts(&sz) => {}
                            Ok(_) => notes.push("the susz written back is rejected".into()),
                            Err(e) => notes.push(format!("packing to susz failed: {e:?}")),
                        }
                    }
                    let mut report = report.lock().unwrap();
                    if !case.accept && (cli || batch || session.is_ok()) {
                        report.unsound.push(case.name.clone());
                    }
                    if !notes.is_empty() {
                        report.mismatches.push(format!(
                            "{} (expected {}): {}",
                            case.name,
                            if case.accept { "accept" } else { "reject" },
                            notes.join("; ")
                        ));
                    }
                }
            });
        }
    });
    let _ = std::fs::remove_dir_all(&scratch);
    let mut report = report.into_inner().unwrap();
    report.mismatches.sort();
    report
}

fn assert_clean(report: &Report, what: &str) {
    assert!(report.unsound.is_empty(), "{what}: ACCEPTED A CASE TO REJECT: {:?}", report.unsound);
    assert!(
        report.mismatches.is_empty(),
        "{what}: {} of {} cases disagree:\n{}",
        report.mismatches.len(),
        report.total,
        report.mismatches.join("\n")
    );
    eprintln!("[arena] {what}: {} cases, the three checkers agree with the expected outcomes", report.total);
}

/// The generated and hand-written cases, and the small library exports.
#[test]
fn arena_cases_agree_across_command_batch_and_sessions() {
    let Some(built) = arena_tests() else { return };
    let mut cases = Vec::new();
    for group in ["bugs", "corner-cases", "other", "tutorial", "perf"] {
        cases.extend(cases_in(&built.join(group), &format!("{group}/")));
    }
    cases.extend(
        cases_in(&built, "").into_iter().filter(|c| matches!(c.name.as_str(), "init-prelude" | "reachability")),
    );
    // The command's own suite leaves this one out: it is built to run for
    // a very long time before the rejection is reached.
    cases.retain(|c| !c.name.starts_with("perf/ite-taken-branch-bad"));
    assert!(cases.len() >= 230, "only {} Arena cases found", cases.len());
    let rejects = cases.iter().filter(|c| !c.accept).count();
    assert!(rejects >= 90, "only {rejects} cases to reject found");
    let jobs = std::thread::available_parallelism().map_or(4, |n| n.get()).min(8);
    assert_clean(&run(cases, jobs), "generated cases and small libraries");
}

/// The cases AITP keeps with its own source (wrong verdicts of the past, edge cases of the specification checked
/// against the official kernel) in the same three ways: AITP's own tests run the batch checker alone.
#[test]
fn the_cases_of_aitp_agree_across_command_batch_and_sessions() {
    let tests = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests");
    let mut cases = Vec::new();
    for group in ["soundness", "spec-diff/fixtures"] {
        for (verdict, accept) in [("accept", true), ("reject", false)] {
            for entry in std::fs::read_dir(tests.join(group).join(verdict)).unwrap() {
                let ndjson = entry.unwrap().path();
                // The store reads the format of Lean 4.36 (3.1); a few cases are in the one of Lean 4.38.
                let lean_4_38 = || {
                    let mut header = String::new();
                    std::io::BufRead::read_line(&mut BufReader::new(File::open(&ndjson).unwrap()), &mut header).unwrap();
                    header.contains("\"3.2.0\"")
                };
                if ndjson.extension().is_some_and(|e| e == "ndjson") && !lean_4_38() {
                    let name = format!("{group}/{verdict}/{}", ndjson.file_name().unwrap().to_string_lossy());
                    cases.push(Case { name, ndjson, accept });
                }
            }
        }
    }
    cases.sort_by(|a, b| a.name.cmp(&b.name));
    assert!(cases.len() >= 200, "only {} cases found", cases.len());
    assert_clean(&run(cases, 6), "AITP's own cases");
}

/// The large library exports (Init, Std, Cedar, Mathlib).  Minutes of work
/// and gigabytes of memory: run with `--release -- --ignored`.
#[test]
#[ignore = "large Arena library exports; run by scripts/gate.sh M0.1"]
fn arena_libraries_agree_across_command_batch_and_sessions() {
    let Some(built) = arena_tests() else { return };
    let skip: Vec<String> =
        std::env::var("SHOMEI_ARENA_SKIP").unwrap_or_default().split(',').map(str::to_string).collect();
    let cases: Vec<Case> = cases_in(&built, "")
        .into_iter()
        .filter(|c| !matches!(c.name.as_str(), "init-prelude" | "reachability") && !skip.contains(&c.name))
        .collect();
    assert!(!cases.is_empty());
    assert_clean(&run(cases, 1), "library exports");
}

/// Snapshots branch in constant time and sessions follow them.
#[test]
fn snapshots_branch_and_sessions_follow() {
    embed::with_stack(|| {
        let store = Store::new();
        let text = std::fs::read_to_string(
            Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/k_like/cast_good.ndjson"),
        )
        .unwrap();
        let mut decls = Vec::new();
        ndjson::read(&store, text.as_bytes(), |d| {
            decls.push(d);
            Ok(())
        })
        .unwrap();
        assert!(decls.len() >= 4);
        let bundles: Vec<Bundle> = decls.iter().map(|d| Bundle::new(ndjson::bundle(&store, d))).collect();
        let (last, prefix) = bundles.split_last().unwrap();

        let root = Snapshot::new(Base::empty());
        let mut session = Session::new(&root).unwrap();
        for b in prefix {
            assert!(session.check(b, true).is_accepted());
        }
        let before_last = session.at().clone();
        assert_eq!(before_last.len(), prefix.len());
        assert!(root.is_prefix_of(&before_last) && !before_last.is_prefix_of(&root));

        // A dependent declaration is rejected on the root and accepted where
        // its dependencies are; the root snapshot is unchanged by either.
        let mut on_root = Session::new(&root).unwrap();
        assert!(matches!(on_root.check(last, true), Verdict::Rejected(_)));
        assert_eq!(on_root.at().len(), 0);
        assert!(session.check(last, true).is_accepted());
        let full = session.at().clone();
        assert_eq!(full.len(), bundles.len());
        assert_eq!(before_last.len(), prefix.len(), "extending a snapshot does not change it");

        // The same declaration twice is a duplicate on the extended
        // snapshot, and fine again on the snapshot before it.
        assert!(matches!(session.check(last, true), Verdict::Rejected(_)));
        session.goto(&before_last).unwrap();
        assert!(session.check(last, true).is_accepted());

        // Two continuations of one snapshot do not see each other: after
        // checking without committing, the session is still at the snapshot.
        let mut branch = Session::new(&before_last).unwrap();
        assert!(branch.check(last, false).is_accepted());
        assert_eq!(branch.at().len(), prefix.len());
        assert!(branch.check(last, false).is_accepted(), "a dry run registers nothing");
        assert!(branch.check(last, true).is_accepted());
        assert_eq!(branch.at().len(), bundles.len());

        // A session that was somewhere else rebuilds itself to follow.
        let mut wanderer = Session::new(&full).unwrap();
        wanderer.goto(&root).unwrap();
        assert!(wanderer.rebuilds() >= 1);
        assert!(matches!(wanderer.check(last, false), Verdict::Rejected(_)));
        wanderer.goto(&full).unwrap();
        assert!(matches!(wanderer.check(last, false), Verdict::Rejected(_)), "duplicate on the full snapshot");

        // An unknown base is refused.
        let other = Snapshot::new(Base::empty());
        assert!(wanderer.goto(&other).is_err());
    });
}

/// Several sessions check declarations at once, each following the shared
/// snapshots on its own thread.
#[test]
fn sessions_check_in_parallel_on_shared_snapshots() {
    let Some(built) = arena_tests() else { return };
    let input = built.join("init-prelude.ndjson");
    // One session builds the chain of snapshots: `snapshots[i]` is the
    // environment in front of declaration `i`.
    let (bundles, snapshots) = embed::with_stack(|| {
        let store = Arc::new(Store::new());
        let mut session = Session::new(&Snapshot::new(Base::empty())).unwrap();
        let (mut bundles, mut snapshots) = (Vec::new(), Vec::new());
        ndjson::read(&store, BufReader::new(File::open(&input).unwrap()), |decl| {
            if bundles.len() < 2000 {
                let bundle = bundle_of(&store, &decl);
                snapshots.push(session.at().clone());
                assert!(session.check(&bundle, true).is_accepted());
                bundles.push((bundle, matches!(decl, shomei_store::Decl::Thm { .. })));
            }
            Ok(())
        })
        .unwrap();
        (bundles, snapshots)
    });
    let theorems = bundles.iter().filter(|(_, thm)| *thm).count();
    assert!(theorems > 100, "{theorems} theorems");
    const THREADS: usize = 4;
    let checked: usize = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..THREADS)
            .map(|t| {
                let (bundles, snapshots) = (&bundles, &snapshots);
                std::thread::Builder::new()
                    .stack_size(embed::STACK_SIZE)
                    .spawn_scoped(scope, move || {
                        let mut session = Session::new(&snapshots[0]).unwrap();
                        let mut checked = 0;
                        for i in (t..bundles.len()).step_by(THREADS) {
                            let (bundle, is_theorem) = &bundles[i];
                            if !is_theorem {
                                continue;
                            }
                            session.goto(&snapshots[i]).unwrap();
                            assert!(session.check(bundle, false).is_accepted(), "declaration {i}");
                            // In front of its dependencies the same theorem does not check.
                            checked += 1;
                        }
                        assert_eq!(session.rebuilds(), 0, "following forward never rebuilds");
                        checked
                    })
                    .unwrap()
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).sum()
    });
    assert_eq!(checked, theorems);
}

/// A check that runs out of its budget is undecided, not rejected, and the
/// session stays usable.
#[test]
fn an_exhausted_budget_is_undecided() {
    let Some(built) = arena_tests() else { return };
    embed::with_stack(move || {
        let input = built.join("init-prelude.ndjson");
        let store = Store::new();
        let mut session = Session::new(&Snapshot::new(Base::empty())).unwrap();
        let mut undecided = 0usize;
        let mut accepted_after = 0usize;
        let mut seen = 0usize;
        ndjson::read(&store, BufReader::new(File::open(&input).unwrap()), |decl| {
            seen += 1;
            let bundle = Bundle::new(ndjson::bundle(&store, &decl));
            if seen > 400 {
                // Enough samples: the rest only has to stay consistent.
                return if session.check(&bundle, true).is_accepted() { Ok(()) } else { Err("rejected".into()) };
            }
            // First with a budget of a single step, then with the default.
            session.set_fuel(Some(1));
            let starved = session.check(&bundle, false);
            session.set_fuel(None);
            match starved {
                Verdict::Undecided(_) => {
                    undecided += 1;
                    if session.check(&bundle, true).is_accepted() {
                        accepted_after += 1;
                    } else {
                        return Err("rejected with the default budget".into());
                    }
                }
                Verdict::Accepted => {
                    if !session.check(&bundle, true).is_accepted() {
                        return Err("accepted with one step but not with the default budget".into());
                    }
                }
                Verdict::Rejected(e) => return Err(format!("rejected instead of undecided: {}", e.message)),
            }
            Ok(())
        })
        .unwrap();
        assert!(undecided > 50, "only {undecided} declarations ran out of a one-step budget");
        assert_eq!(undecided, accepted_after);
    });
}

/// A base built from an export behaves like the same declarations checked
/// one by one, whether its declarations are checked or trusted.
#[test]
fn bases_from_exports() {
    use shomei_aitp::embed::Trust;
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests");
    for trust in [Trust::Check, Trust::Trusted] {
        let dir = dir.clone();
        embed::with_stack(move || {
            let good = std::fs::read(dir.join("k_like/cast_good.ndjson")).unwrap();
            let base = Base::from_ndjson(&good[..], trust).unwrap();
            assert!(base.declarations() >= 4);
            // Its declarations are there: adding one again is a duplicate.
            let store = Store::new();
            let mut decls = Vec::new();
            ndjson::read(&store, &good[..], |d| {
                decls.push(d);
                Ok(())
            })
            .unwrap();
            let mut session = Session::new(&Snapshot::new(base)).unwrap();
            let again = Bundle::new(ndjson::bundle(&store, decls.last().unwrap()));
            match session.check(&again, false) {
                Verdict::Rejected(e) => assert!(e.message.contains("duplicate"), "{}", e.message),
                other => panic!("expected a duplicate, got {other:?}"),
            }
        });
    }
    // A bad export is rejected when checked.
    embed::with_stack(move || {
        let bad = std::fs::read(dir.join("k_like/cast_bad.ndjson")).unwrap();
        assert!(Base::from_ndjson(&bad[..], Trust::Check).is_err());
    });
}
