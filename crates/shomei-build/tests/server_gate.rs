//! M1.4 gate (`roadmap/milestones.md`): the server answers requests about
//! one snapshot at once, and what one candidate does is nothing to another.
//!
//! A snapshot is opened on the pack of a project's dependencies and grown
//! by a lemma.  Then a candidate that stands, one with a type error, one
//! with `sorry` and one that runs out of its step budget are given to
//! `check/batch` together, on one worker and on several: each has its own
//! state, the snapshot is what it was, and nothing depends on how the
//! candidates were spread over the workers.
//!
//! The official Lean toolchain is required: it builds the pack.

use serde_json::{Value, json};
use shomei_build::{
    ProjectOptions, check_project,
    pack_build::locate,
    project::{KernelPolicy, dependency_roots, project_modules},
    server::{Limits, Server, Status},
};
use shomei_host::{Host, HostKind, Workspace};
use std::{
    io::Cursor,
    path::{Path, PathBuf},
    sync::{Arc, Mutex, OnceLock},
    time::{Duration, Instant},
};

fn required() -> bool {
    std::env::var_os("SHOMEI_REQUIRE_GATES").is_some()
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

/// The pack of the libraries that come with Lean: the one the fixture project is checked on.
fn pack() -> Option<PathBuf> {
    static PACK: OnceLock<Option<PathBuf>> = OnceLock::new();
    PACK.get_or_init(|| {
        let host = match Host::discover(Some(HostKind::Lean)) {
            Ok(host) => host,
            Err(e) => {
                assert!(!required(), "the official Lean toolchain is required: {e}");
                eprintln!("[server] NOT RUN: {e}");
                return None;
            }
        };
        let dir = std::env::temp_dir().join(format!("shomei-m14-server-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        copy_dir(&Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/statements"), &dir);
        let ws = Workspace::resolve(&dir, &host.lean).unwrap();
        check_project(&host, &ws, &ProjectOptions { kernel: KernelPolicy::Skip, ..ProjectOptions::default() }).unwrap();
        let roots = dependency_roots(&ws, &host, &project_modules(&ws, &[]).unwrap()).unwrap();
        let pack = locate(&ws, &roots).unwrap().pack;
        let _ = std::fs::remove_dir_all(&dir);
        assert!(pack.is_file(), "{}: the project's check leaves the pack", pack.display());
        Some(pack)
    })
    .clone()
}

const LEMMA: &str = "theorem Shomei.base (a b : Nat) : a + b = b + a := Nat.add_comm a b";
const STANDS: &str = "theorem Shomei.cand (a b : Nat) : a + b + 0 = b + a := Shomei.base a b";
const TYPE_ERROR: &str = "theorem Shomei.cand (a b : Nat) : a + b + 0 = b + a := Nat.mul_comm a b";
const UNFINISHED: &str = "theorem Shomei.cand (a b : Nat) : a + b + 0 = b + a := (sorry : a + b = b + a)";

/// A proof by computation in `parts` parts, each small and none like another (`(List.replicate 100 i).length =
/// 100` by `Eq.refl`), joined as a balanced tree of conjunctions: the steps it takes grow with the parts, and
/// nothing in it is nested deeply enough to run into another limit.
fn computation(parts: usize) -> String {
    fn tree(from: usize, to: usize) -> (String, String) {
        if to - from == 1 {
            return (format!("(List.replicate 100 {from}).length = 100"), "Eq.refl 100".to_string());
        }
        let middle = (from + to) / 2;
        let ((left, left_proof), (right, right_proof)) = (tree(from, middle), tree(middle, to));
        (format!("({left}) ∧ ({right})"), format!("⟨{left_proof}, {right_proof}⟩"))
    }
    let (statement, proof) = tree(0, parts);
    format!("theorem Shomei.cand : {statement} := {proof}")
}

/// The candidate that is correct and beyond the step budget of the batch.
fn beyond() -> String {
    computation(64)
}

/// The step budget of the batch (thousands of steps a command): room for the small candidates, not for the
/// computation.
fn limits() -> Limits {
    Limits { steps: Some(50), ..Limits::default() }
}

fn states(server: &Server, snapshot: u64, limits: &Limits, heavy: &str) -> Vec<Status> {
    let sources: Vec<String> = [STANDS, TYPE_ERROR, UNFINISHED, heavy].iter().map(|s| s.to_string()).collect();
    let started = Instant::now();
    let checked = server.check_batch(snapshot, &sources, limits).unwrap();
    println!("[server] batch of {} in {:.2} s", sources.len(), started.elapsed().as_secs_f64());
    for (source, result) in sources.iter().zip(&checked) {
        let messages: Vec<&str> = result.commands.iter().flat_map(|c| c.messages.iter().map(String::as_str)).collect();
        println!("[server]   {:11} {:.3} s  {}  {}", result.status().name(), result.seconds, &source[..source.len().min(70)], messages.join(" | ").chars().take(160).collect::<String>());
        assert!(result.snapshot.is_none(), "a candidate of a batch leaves no snapshot");
    }
    checked.iter().map(|c| c.status()).collect()
}

/// A normal candidate, a type error, an unfinished proof and one beyond its budget, together on one snapshot.
#[test]
fn candidates_at_once_on_one_snapshot() {
    let Some(pack) = pack() else { return };
    let expected = vec![Status::Checked, Status::Failed, Status::Incomplete, Status::Cutoff];
    for workers in [1, 4] {
        let server = Server::new(workers, None);
        let root = server.open(&pack, &[]).unwrap();
        // The snapshot the candidates are about: the imports and a lemma.
        let grown = server.check(root, LEMMA, &Limits::default(), true).unwrap();
        assert_eq!(grown.status(), Status::Checked, "{grown:?}");
        assert_eq!(grown.commands[0].names, ["Shomei.base"]);
        assert!(grown.commands[0].axioms.is_empty(), "Nat.add_comm needs no axiom: {:?}", grown.commands[0].axioms);
        let snapshot = grown.snapshot.expect("the lemma was kept");
        assert_ne!(snapshot, root);

        let beyond = beyond();
        let first = states(&server, snapshot, &limits(), &beyond);
        assert_eq!(first, expected, "{workers} workers");
        // It is the budget that stops the computation: the message says so, and with Lean's own budget the same
        // candidate is checked.
        let cut = server.check(snapshot, &beyond, &limits(), false).unwrap();
        assert!(cut.commands[0].messages.iter().any(|m| m.contains("maximum number of heartbeats (50)")), "{:?}", cut.commands[0].messages);
        assert_eq!(server.check(snapshot, &beyond, &Limits::default(), false).unwrap().status(), Status::Checked);
        // The snapshot is what it was: no candidate's theorem is in it, the lemma is, and the same candidates
        // come out the same again (a theorem left behind would be declared twice).
        assert!(server.query_decl(snapshot, "Shomei.cand").unwrap().is_none(), "a candidate stayed in the snapshot");
        let lemma = server.query_decl(snapshot, "Shomei.base").unwrap().expect("the lemma is in the snapshot");
        assert_eq!((lemma.kind, lemma.readable.as_str()), ("theorem", "∀ (a : Nat), ∀ (b : Nat), a + b = b + a"));
        assert!(server.query_decl(root, "Shomei.base").unwrap().is_none(), "the lemma is in the snapshot it was not kept on");
        let again = states(&server, snapshot, &limits(), &beyond);
        assert_eq!(again, expected, "{workers} workers, again");
        // The candidates in another order, and many times over: each still has its own state.
        let mut many: Vec<String> = Vec::new();
        for _ in 0..3 {
            many.extend([beyond.as_str(), UNFINISHED, STANDS, beyond.as_str(), TYPE_ERROR, STANDS].iter().map(|s| s.to_string()));
        }
        let checked = server.check_batch(snapshot, &many, &limits()).unwrap();
        let wanted: Vec<Status> = many
            .iter()
            .map(|s| match s.as_str() {
                STANDS => Status::Checked,
                TYPE_ERROR => Status::Failed,
                UNFINISHED => Status::Incomplete,
                _ => Status::Cutoff,
            })
            .collect();
        assert_eq!(checked.iter().map(|c| c.status()).collect::<Vec<_>>(), wanted, "{workers} workers, mixed");
        // The unfinished candidate depends on `sorryAx`, and says so.
        let unfinished = server.check(snapshot, UNFINISHED, &limits(), false).unwrap();
        assert_eq!(unfinished.commands[0].axioms, ["sorryAx"]);
        // A candidate kept on the snapshot makes another snapshot; the one it was kept on stays.
        let kept = server.check(snapshot, STANDS, &limits(), true).unwrap();
        let after = kept.snapshot.expect("the candidate was kept");
        assert!(server.query_decl(after, "Shomei.cand").unwrap().is_some());
        assert!(server.query_decl(snapshot, "Shomei.cand").unwrap().is_none());
        assert_eq!(server.check(after, STANDS, &limits(), false).unwrap().status(), Status::Failed, "the theorem is declared in the later snapshot");
        assert_eq!(server.check(snapshot, STANDS, &limits(), false).unwrap().status(), Status::Checked);
        // What is built on an unfinished declaration is unfinished.
        let hole = server.check(snapshot, "theorem Shomei.hole (a : Nat) : a + 0 = a := sorry", &limits(), true).unwrap();
        assert_eq!(hole.status(), Status::Incomplete);
        let on_hole = server.check(hole.snapshot.unwrap(), "theorem Shomei.on_hole : 5 + 0 = 5 := Shomei.hole 5", &limits(), false).unwrap();
        assert_eq!(on_hole.status(), Status::Incomplete, "{on_hole:?}");
        // A candidate that was cut off is not kept: what its text gives would depend on the budget.  One in
        // error is: the snapshot after it is the one before it, as in a file that goes on after an error.
        let cut = server.check(snapshot, &beyond, &limits(), true).unwrap();
        assert_eq!((cut.status(), cut.snapshot), (Status::Cutoff, None));
        let wrong = server.check(snapshot, TYPE_ERROR, &limits(), true).unwrap();
        assert_eq!(wrong.status(), Status::Failed);
        let after_wrong = wrong.snapshot.expect("a fragment in error is kept");
        assert!(server.query_decl(after_wrong, "Shomei.cand").unwrap().is_none(), "a theorem in error stayed");
        assert_eq!(server.check(after_wrong, STANDS, &limits(), false).unwrap().status(), Status::Checked);
        // A fragment that would be read as more of the command before it is refused.
        // A fragment that is no command is not read, and nothing is kept of it.
        let more = server.check(snapshot, "a", &limits(), true).unwrap();
        assert_eq!((more.status(), more.snapshot, more.commands[0].kind.as_str()), (Status::Failed, None, "syntax"), "{more:?}");
        let tail = server.check(snapshot, &format!("{STANDS}\n)"), &limits(), false).unwrap();
        assert_eq!(tail.status(), Status::Failed, "what follows the last command and is no command: {tail:?}");
        // A command Shomei has nothing for is said to be that, not to be in error.
        assert_eq!(server.check(snapshot, "#check Shomei.base", &limits(), false).unwrap().status(), Status::Unsupported);
        // Several commands in one fragment: the later ones see the earlier ones, and nothing stays.
        let two = server.check(snapshot, "theorem Shomei.one : 1 + 1 = 2 := rfl\ntheorem Shomei.two : 1 + 1 = 2 := Shomei.one", &limits(), false).unwrap();
        assert_eq!(two.commands.iter().map(|c| c.status).collect::<Vec<_>>(), [Status::Checked, Status::Checked], "{two:?}");
        assert!(server.query_decl(snapshot, "Shomei.one").unwrap().is_none());
        assert!(server.release(after));
        assert!(server.check(after, STANDS, &limits(), false).is_err(), "a released snapshot is gone");
    }
}

/// The time a request may take is its own: a candidate that is cut off by the clock leaves the others be.
#[test]
fn a_time_limit_cuts_one_candidate() {
    let Some(pack) = pack() else { return };
    let server = Server::new(2, None);
    let snapshot = server.check(server.open(&pack, &[]).unwrap(), LEMMA, &Limits::default(), true).unwrap().snapshot.unwrap();
    // Warm: the first request on a worker elaborates the snapshot's text.
    for _ in 0..2 {
        states(&server, snapshot, &limits(), &beyond());
    }
    // A computation of the better part of a minute, within Lean's own step budget.
    let long = computation(4096);
    let limits = Limits { time: Some(Duration::from_millis(300)), ..Limits::default() };
    let started = Instant::now();
    let found = states(&server, snapshot, &limits, &long);
    assert_eq!(found, [Status::Checked, Status::Failed, Status::Incomplete, Status::Cutoff]);
    assert!(started.elapsed() < Duration::from_secs(20), "the clock did not stop the computation: {:?}", started.elapsed());
    let cut = server.check(snapshot, &long, &limits, false).unwrap();
    assert!(cut.commands[0].messages[0].contains("the time the request may take ran out"), "{:?}", cut.commands[0].messages);
    // The worker that was cut off is where it was.
    assert_eq!(server.check(snapshot, STANDS, &Limits::default(), false).unwrap().status(), Status::Checked);
}

/// Terms are asked about on a snapshot: their types, for a reader and to read back.
#[test]
fn queries_on_a_snapshot() {
    let Some(pack) = pack() else { return };
    let server = Server::new(1, None);
    let root = server.open(&pack, &[]).unwrap();
    let snapshot = server.check(root, LEMMA, &Limits::default(), true).unwrap().snapshot.unwrap();
    let of = server.query_type(snapshot, "Shomei.base 1").unwrap();
    assert_eq!(of.readable, "∀ (b : Nat), 1 + b = b + 1");
    assert!(of.reads_back, "{}", of.reparsable);
    println!("[server] the type of `Shomei.base 1`, to read back: {}", of.reparsable);
    assert_eq!(of.reparsable, "∀ (b : Nat), (1 : Nat) + b = b + (1 : Nat)");
    let of = server.query_type(snapshot, "fun (p q : Prop) (h : p ∧ q) => h.2").unwrap();
    assert_eq!(of.readable, "∀ (p : Prop), ∀ (q : Prop), p ∧ q → q");
    assert!(of.reads_back);
    assert!(server.query_type(snapshot, "Shomei.base 1 +").is_err(), "a text that is no term");
    assert!(server.query_type(snapshot, "Shomei.nothing").is_err(), "an unknown name");
    assert!(server.query_type(root, "Shomei.base").is_err(), "the lemma is not in the first snapshot");
    let found = server.query_search(snapshot, "Nat.add_com", 10).unwrap();
    assert!(found.contains(&"Nat.add_comm".to_string()), "{found:?}");
    assert!(server.query_search(snapshot, "Shomei.ba", 10).unwrap().contains(&"Shomei.base".to_string()));
    assert!(server.query_search(root, "Shomei.ba", 10).unwrap().is_empty());
    let nat = server.query_decl(snapshot, "Nat.succ").unwrap().unwrap();
    assert_eq!((nat.kind, nat.readable.as_str()), ("constructor", "Nat → Nat"));
}

/// The requests as JSON-RPC, a line each; the answers come with the ids of the requests.
#[test]
fn requests_over_json_rpc() {
    let Some(pack) = pack() else { return };
    let server = Server::new(2, None);
    let ask = |request: Value| -> Value { server.handle(&request).expect("a request with an id is answered") };
    let hello = ask(json!({"jsonrpc": "2.0", "id": 1, "method": "initialize"}));
    assert_eq!(hello["result"]["kernel"], format!("shomei-aitp {}", shomei_aitp::VERSION));
    assert!(hello["result"]["methods"].as_array().unwrap().iter().any(|m| m == "check/batch"));
    let opened = ask(json!({"jsonrpc": "2.0", "id": 2, "method": "env/open", "params": {"pack": pack, "imports": ["Init"]}}));
    let root = opened["result"]["snapshot"].as_u64().expect("a snapshot");
    let kept = ask(json!({"jsonrpc": "2.0", "id": 3, "method": "check", "params": {"snapshot": root, "source": LEMMA, "keep": true}}));
    assert_eq!(kept["result"]["status"], "checked", "{kept}");
    let snapshot = kept["result"]["snapshot"].as_u64().expect("a snapshot");
    let batch = ask(json!({"jsonrpc": "2.0", "id": "b", "method": "check/batch", "params": {
        "snapshot": snapshot, "sources": [STANDS, TYPE_ERROR, UNFINISHED, beyond()], "limits": {"steps": 50}}}));
    let found: Vec<&str> = batch["result"]["results"].as_array().unwrap().iter().map(|r| r["status"].as_str().unwrap()).collect();
    assert_eq!(found, ["checked", "failed", "incomplete", "cutoff"]);
    assert_eq!(batch["id"], "b");
    assert_eq!(batch["result"]["results"][0]["declarations"][0]["names"][0], "Shomei.cand");
    assert_eq!(batch["result"]["results"][0]["declarations"][0]["origin"], "own");
    let of = ask(json!({"jsonrpc": "2.0", "id": 5, "method": "query/type", "params": {"snapshot": snapshot, "term": "Shomei.base"}}));
    assert_eq!(of["result"]["type"], "∀ (a : Nat), ∀ (b : Nat), a + b = b + a");
    assert_eq!(of["result"]["readsBack"], true);
    // Errors: a method that is not there, a snapshot that is not there; a notification has no answer.
    assert_eq!(ask(json!({"jsonrpc": "2.0", "id": 6, "method": "proof/start"}))["error"]["code"], -32601);
    assert!(ask(json!({"jsonrpc": "2.0", "id": 7, "method": "check", "params": {"snapshot": 999, "source": STANDS}}))["error"]["message"].as_str().unwrap().contains("no snapshot"));
    assert!(server.handle(&json!({"jsonrpc": "2.0", "method": "snapshot/release", "params": {"snapshot": root}})).is_none());

    // The same over a stream: the answers are lines, one for each request with an id.
    struct Shared(Arc<Mutex<Vec<u8>>>);
    impl std::io::Write for Shared {
        fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
            self.0.lock().unwrap().extend_from_slice(bytes);
            Ok(bytes.len())
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }
    let input = [
        json!({"jsonrpc": "2.0", "id": 1, "method": "check", "params": {"snapshot": snapshot, "source": STANDS}}),
        json!({"jsonrpc": "2.0", "id": 2, "method": "check", "params": {"snapshot": snapshot, "source": TYPE_ERROR}}),
        json!({"jsonrpc": "2.0", "id": 3, "method": "query/decl", "params": {"snapshot": snapshot, "name": "Shomei.cand"}}),
    ]
    .iter()
    .map(|r| format!("{r}\n"))
    .collect::<String>()
        + "not json\n";
    let written = Arc::new(Mutex::new(Vec::new()));
    server.serve(Cursor::new(input), Shared(written.clone()));
    let text = String::from_utf8(written.lock().unwrap().clone()).unwrap();
    let mut answers: Vec<Value> = text.lines().map(|l| serde_json::from_str(l).unwrap()).collect();
    answers.sort_by_key(|a| a["id"].as_u64().unwrap_or(0));
    assert_eq!(answers.len(), 4);
    assert_eq!(answers[0]["error"]["code"], -32700);
    assert_eq!(answers[1]["result"]["status"], "checked");
    assert_eq!(answers[2]["result"]["status"], "failed");
    assert_eq!(answers[3]["result"], Value::Null);
}
