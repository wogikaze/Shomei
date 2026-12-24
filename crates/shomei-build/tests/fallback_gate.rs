//! M2.4 gate, the server's fallback (`architecture/fallback.md`, サーバでのフォールバック): what Shomei does not
//! support of a fragment is made by the host, and the kernel here has the last word on it.
//!
//! The official Lean toolchain is required.

use serde_json::{Value, json};
use shomei_build::{
    ProjectOptions, check_project,
    fallback::{Policy, Side},
    pack_build::locate,
    project::{KernelPolicy, dependency_roots, project_modules},
    server::{Limits, Server, Status},
};
use shomei_host::{Host, HostKind, Workspace};
use std::{
    io::Cursor,
    path::{Path, PathBuf},
    sync::{Arc, Mutex},
    time::Duration,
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

struct Project {
    dir: PathBuf,
    host: Host,
    ws: Workspace,
    pack: PathBuf,
}

impl Drop for Project {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

fn project(name: &str) -> Option<Project> {
    let host = match Host::discover(Some(HostKind::Lean)) {
        Ok(host) => host,
        Err(e) => {
            assert!(std::env::var_os("SHOMEI_REQUIRE_GATES").is_none(), "the official Lean toolchain is required: {e}");
            eprintln!("[fallback] NOT RUN: {e}");
            return None;
        }
    };
    let dir = std::env::temp_dir().join(format!("shomei-m24-fallback-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    copy_dir(&Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/statements"), &dir);
    let ws = Workspace::resolve(&dir, &host.lean).unwrap();
    check_project(&host, &ws, &ProjectOptions { kernel: KernelPolicy::Skip, ..ProjectOptions::default() }).unwrap();
    let roots = dependency_roots(&ws, &host, &project_modules(&ws, &[]).unwrap()).unwrap();
    let pack = locate(&ws, &roots).unwrap().pack;
    Some(Project { dir, host, ws, pack })
}

impl Project {
    fn server(&self, workers: usize) -> Arc<Server> {
        let server = Server::new(workers, None);
        assert!(server.set_host(Side::new(&self.host, &self.ws, 2, Duration::from_secs(300)).unwrap()));
        server
    }
}

/// A proof Shomei has nothing for: it runs Lean code (`native_decide`).
const FOREIGN: &str = "theorem Shomei.foreign : 10 + 10 = 20 := by native_decide";
/// The same with a tactic made in the fragment, and no axiom.
const MADE_THERE: &str = "theorem Shomei.made (a b : Nat) : a + b = b + a := by\n  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| exact Nat.add_comm _ _))";
const FOREIGN_WRONG: &str = "theorem Shomei.wrong : 10 + 10 = 21 := by native_decide";
const STANDS: &str = "theorem Shomei.cand (a b : Nat) : a + b + 0 = b + a := Nat.add_comm a b";
const TYPE_ERROR: &str = "theorem Shomei.cand (a b : Nat) : a + b + 0 = b + a := Nat.mul_comm a b";

fn with(fallback: Policy) -> Limits {
    Limits { fallback, ..Limits::default() }
}

#[test]
fn what_shomei_does_not_support_is_made_by_the_host_and_judged_here() {
    let Some(project) = project("judged") else { return };
    let server = project.server(2);
    let root = server.open(&project.pack, &["Lean".into()]).unwrap();

    // Without the host it is unsupported, and nothing is claimed.
    for source in [FOREIGN, MADE_THERE, FOREIGN_WRONG] {
        let alone = server.check(root, source, &with(Policy::None), false).unwrap();
        assert_eq!((alone.status(), alone.commands[0].origin), (Status::Unsupported, "own"), "{alone:?}");
    }
    // With it the kernel here judges, and the answer says where it comes from and why.
    let made = server.check(root, MADE_THERE, &Limits::default(), false).unwrap();
    println!("[fallback] {made:?}");
    let command = &made.commands[0];
    assert_eq!((made.status(), command.origin), (Status::Checked, "fallback"), "{made:?}");
    assert_eq!(command.names, ["Shomei.made"]);
    assert!(command.axioms.is_empty() && !command.differs && command.reason.is_some() && command.host_seconds.is_some(), "{made:?}");
    // `native_decide` trusts the compiler: the axioms say so.
    let foreign = server.check(root, FOREIGN, &Limits::default(), false).unwrap();
    assert_eq!((foreign.status(), foreign.commands[0].origin), (Status::Checked, "fallback"), "{foreign:?}");
    assert!(!foreign.commands[0].axioms.is_empty(), "{foreign:?}");
    // What the host has an error for is in error, with the host's message.
    let wrong = server.check(root, FOREIGN_WRONG, &Limits::default(), false).unwrap();
    assert_eq!((wrong.status(), wrong.commands[0].origin), (Status::Failed, "fallback"), "{wrong:?}");
    assert!(!wrong.commands[0].messages.is_empty());
    // What Shomei can judge does not go there, unless everything in error is asked to.
    for source in [STANDS, TYPE_ERROR] {
        let own = server.check(root, source, &Limits::default(), false).unwrap();
        assert_eq!((own.commands[0].origin, own.commands[0].host_seconds), ("own", None), "{own:?}");
    }
    let all = server.check(root, TYPE_ERROR, &with(Policy::All), false).unwrap();
    assert_eq!((all.status(), all.commands[0].origin), (Status::Failed, "fallback"), "{all:?}");
    // Nothing of it stays in the snapshot.
    assert!(server.query_decl(root, "Shomei.made").unwrap().is_none());
    assert!(server.query_decl(root, "Shomei.foreign").unwrap().is_none());
}

#[test]
fn a_fragment_of_several_commands_and_a_snapshot_made_of_it() {
    let Some(project) = project("kept") else { return };
    let server = project.server(2);
    let root = server.open(&project.pack, &["Lean".into()]).unwrap();
    // One in error among the others: each has its own state.
    let source = format!("{MADE_THERE}\n{FOREIGN_WRONG}\n{STANDS}");
    let mixed = server.check(root, &source, &Limits::default(), true).unwrap();
    let found: Vec<(Status, &str)> = mixed.commands.iter().map(|c| (c.status, c.origin)).collect();
    assert_eq!(found, [(Status::Checked, "fallback"), (Status::Failed, "fallback"), (Status::Checked, "own")], "{mixed:?}");
    // The snapshot with it has the host's theorem: what is built on it is Shomei's own.
    let after = mixed.snapshot.expect("the fragment was kept");
    assert!(server.query_decl(after, "Shomei.made").unwrap().is_some());
    assert!(server.query_decl(after, "Shomei.wrong").unwrap().is_none());
    let on_it = server.check(after, "theorem Shomei.on (a : Nat) : a + 1 = 1 + a := Shomei.made a 1", &with(Policy::None), true).unwrap();
    assert_eq!((on_it.status(), on_it.commands[0].origin), (Status::Checked, "own"), "{on_it:?}");
    // Further on too, and an axiom under the host's theorem is seen by what stands on it.
    let kept = server.check(on_it.snapshot.unwrap(), FOREIGN, &Limits::default(), true).unwrap();
    // (The command in error that the snapshot's text has does not keep the host from it.)
    assert_eq!((kept.status(), kept.commands[0].origin), (Status::Checked, "fallback"), "{kept:?}");
    let axioms = kept.commands[0].axioms.clone();
    assert!(!axioms.is_empty());
    let above = server.check(kept.snapshot.unwrap(), "theorem Shomei.above : 10 + 10 = 20 ∧ 1 + 1 = 1 + 1 := ⟨Shomei.foreign, Shomei.on 1⟩", &with(Policy::None), false).unwrap();
    assert_eq!((above.status(), &above.commands[0].axioms), (Status::Checked, &axioms), "{above:?}");
    // The host's theorem is declared: another of the name is in error.
    assert_eq!(server.check(after, "theorem Shomei.made : True := trivial", &with(Policy::None), false).unwrap().status(), Status::Failed);
}

/// The answers to the other candidates do not wait for the host.
#[test]
fn what_the_host_does_settles_later() {
    let Some(project) = project("later") else { return };
    let server = project.server(2);
    let root = server.open(&project.pack, &["Lean".into()]).unwrap();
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
    let input: String = [
        json!({"jsonrpc": "2.0", "id": 1, "method": "check/batch", "params": {"snapshot": root, "sources": [STANDS, MADE_THERE, TYPE_ERROR]}}),
        json!({"jsonrpc": "2.0", "id": 2, "method": "check", "params": {"snapshot": root, "source": FOREIGN_WRONG}}),
        json!({"jsonrpc": "2.0", "id": 3, "method": "check", "params": {"snapshot": root, "source": MADE_THERE, "wait": true}}),
        json!({"jsonrpc": "2.0", "id": 4, "method": "check", "params": {"snapshot": root, "source": MADE_THERE, "fallback": "none"}}),
    ]
    .iter()
    .map(|r| format!("{r}\n"))
    .collect();
    let written = Arc::new(Mutex::new(Vec::new()));
    server.serve(Cursor::new(input), Shared(written.clone()));
    let text = String::from_utf8(written.lock().unwrap().clone()).unwrap();
    let said: Vec<Value> = text.lines().map(|l| serde_json::from_str(l).unwrap()).collect();
    let answer = |id: u64| said.iter().position(|m| m["id"] == id).unwrap_or_else(|| panic!("no answer to {id}: {text}"));
    let settled = |id: u64| said.iter().position(|m| m["method"] == "check/settled" && m["params"]["id"] == id);
    let first = &said[answer(1)]["result"]["results"];
    assert_eq!([&first[0]["status"], &first[1]["status"], &first[2]["status"]], ["checked", "pending", "failed"], "{first}");
    let later = settled(1).expect("the pending candidate settles");
    assert!(later > answer(1), "the answer comes first");
    assert_eq!((&said[later]["params"]["index"], &said[later]["params"]["result"]["status"]), (&json!(1), &json!("checked")));
    assert_eq!(said[answer(2)]["result"]["status"], "pending");
    assert_eq!(said[settled(2).expect("it settles")]["params"]["result"]["status"], "failed");
    assert_eq!(said[answer(3)]["result"]["status"], "checked");
    assert!(settled(3).is_none() && settled(4).is_none());
    assert_eq!(said[answer(4)]["result"]["status"], "unsupported");
}

/// In an editor: what the host made is told when it is there, and its errors stand at their places.
#[test]
fn an_open_file_is_told_what_the_host_made() {
    use std::io::{BufReader, Write};
    let Some(project) = project("editor") else { return };
    let (mut to, input) = std::os::unix::net::UnixStream::pair().unwrap();
    let (output, from) = std::os::unix::net::UnixStream::pair().unwrap();
    from.set_read_timeout(Some(Duration::from_secs(600))).unwrap();
    let settings = shomei_build::lsp::Settings { pack: project.pack.clone(), workspace: Some(project.ws.clone()), sources: Vec::new(), host: Some(project.host.clone()) };
    let server = std::thread::spawn(move || shomei_build::lsp::serve(settings, BufReader::new(input), output));
    let mut from = BufReader::new(from);
    let mut notify = |method: &str, params: Value| {
        let text = json!({ "jsonrpc": "2.0", "method": method, "params": params }).to_string();
        write!(to, "Content-Length: {}\r\n\r\n{text}", text.len()).unwrap();
    };
    let mut until = |wanted: &dyn Fn(&Vec<Value>) -> bool| -> Vec<Value> {
        loop {
            let message = shomei_build::lsp::read_message(&mut from).expect("the diagnostics that were waited for");
            if message["method"] == "textDocument/publishDiagnostics" {
                let found = message["params"]["diagnostics"].as_array().unwrap().clone();
                if wanted(&found) {
                    return found;
                }
            }
        }
    };
    let uri = "file:///nowhere/Edited.lean";
    let text = format!("import Lean\n\n{STANDS}\n\n{MADE_THERE}\n\ntheorem Shomei.wrong (a b : Nat) : a + b = b + a := by\n  run_tac pure ()\n  exact Nat.mul_comm a b\n");
    notify("textDocument/didOpen", json!({ "textDocument": { "uri": uri, "languageId": "lean4", "version": 1, "text": text } }));
    let first = until(&|found| found.len() == 2);
    assert!(first.iter().all(|d| d["code"] == "unsupported" && d["severity"] == 2), "{first:?}");
    let later = until(&|found| found.iter().any(|d| d["code"] == "fallback"));
    assert_eq!(later.len(), 2, "{later:?}");
    let of = |d: &Value| (d["severity"].as_u64().unwrap(), d["code"].as_str().unwrap().to_string(), d["range"]["start"]["line"].as_u64().unwrap());
    assert_eq!(later.iter().map(of).collect::<Vec<_>>(), [(3, "fallback".into(), 4), (1, "fallback".into(), 9)], "{later:?}");
    // An edit after the commands leaves the verdicts where they are, without the host.
    notify("textDocument/didChange", json!({ "textDocument": { "uri": uri, "version": 2 }, "contentChanges": [{ "text": format!("{text}\ntheorem more : True := by trivial\n") }] }));
    let after = until(&|_| true);
    assert_eq!(after, later);
    notify("exit", Value::Null);
    server.join().unwrap();
}
