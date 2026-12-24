//! M2.4 gate (`roadmap/milestones.md`), the editor's side: after an edit only what it reaches is done again, from the
//! state before the tactic that was edited, and the diagnostics are the ones of a run from the beginning.
//!
//! The official Lean toolchain is required: it builds the pack of its libraries.

use serde_json::{Value, json};
use shomei_build::{
    ProjectOptions, check_project,
    lsp::document::{Document, Report, Work},
    lsp::{Settings, read_message, serve},
    pack_build::locate,
    project::{KernelPolicy, dependency_roots, project_modules},
};
use shomei_host::{Host, HostKind, Workspace};
use std::{
    io::{BufReader, Read, Write},
    path::{Path, PathBuf},
    sync::{Mutex, OnceLock, mpsc},
    time::{Duration, Instant},
};

mod support;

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

/// The pack of the libraries that come with Lean, and where their sources are.
fn pack() -> Option<(PathBuf, Vec<PathBuf>)> {
    static PACK: OnceLock<Option<(PathBuf, Vec<PathBuf>)>> = OnceLock::new();
    PACK.get_or_init(|| {
        let host = match Host::discover(Some(HostKind::Lean)) {
            Ok(host) => host,
            Err(e) => {
                assert!(!required(), "the official Lean toolchain is required: {e}");
                eprintln!("[lsp] NOT RUN: {e}");
                return None;
            }
        };
        let dir = std::env::temp_dir().join(format!("shomei-m24-lsp-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        copy_dir(&Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/statements"), &dir);
        let ws = Workspace::resolve(&dir, &host.lean).unwrap();
        check_project(&host, &ws, &ProjectOptions { kernel: KernelPolicy::Skip, ..ProjectOptions::default() }).unwrap();
        let roots = dependency_roots(&ws, &host, &project_modules(&ws, &[]).unwrap()).unwrap();
        let pack = locate(&ws, &roots).unwrap().pack;
        let _ = std::fs::remove_dir_all(&dir);
        Some((pack, vec![host.lean.root.join("src/lean")]))
    })
    .clone()
}

/// What the kernel and the elaborator need of the stack.
fn on_a_deep_stack(f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new().stack_size(shomei_elab::stack::STACK_BYTES).spawn(f).unwrap().join().unwrap();
}

/// What a run from the beginning tells of the text.
fn afresh(pack: &Path, text: &str) -> Vec<Report> {
    // On a thread of its own, as every open file is: what elaboration keeps by thread is the file's.
    std::thread::scope(|scope| {
        let run = || {
            let mut document = Document::open(pack, "Main", Vec::new()).unwrap();
            document.edit(text);
            document.finish();
            document.reports()
        };
        std::thread::Builder::new().stack_size(shomei_elab::stack::STACK_BYTES).spawn_scoped(scope, run).unwrap().join().unwrap()
    })
}

/// The work done by `f`.
fn work(document: &mut Document, f: impl FnOnce(&mut Document)) -> (Work, Duration) {
    document.work = Work::default();
    let started = Instant::now();
    f(document);
    (document.work, started.elapsed())
}

/// A proof of `steps` tactics, each of which counts.
fn long_proof(name: &str, steps: usize) -> String {
    let mut text = format!("theorem {name} (a b : Nat) (h : a ≤ b) : a ≤ b + {steps} := by\n");
    for i in 0..steps {
        let before = if i == 0 { "h".to_string() } else { format!("h{}", i - 1) };
        text.push_str(&format!("  have h{i} : a ≤ b + {} := Nat.le_succ_of_le {before}\n", i + 1));
    }
    text.push_str(&format!("  exact h{}\n", steps - 1));
    text
}

fn unrelated(count: usize) -> String {
    (0..count).map(|i| format!("theorem other{i} (n : Nat) (h : n = {i}) : {i} = n := by\n  rw [h]\n\n")).collect()
}

/// The end and the middle of a long proof are edited: the tactics before the edit are not run again, nothing else
/// of the file is done again, what is told is what a run from the beginning tells, and the time does not grow with
/// what else is in the file.
#[test]
fn an_edit_in_a_long_proof_resumes_before_it() {
    let Some((pack, _)) = pack() else { return };
    on_a_deep_stack(move || {
        const STEPS: usize = 120;
        let mut times: Vec<(usize, Duration, Duration, Duration)> = Vec::new();
        for others in [10, 100, 400] {
            let text = format!("{}{}\n{}", unrelated(others), long_proof("long", STEPS), unrelated(others).replace("other", "after"));
            let mut document = Document::open(&pack, "Main", Vec::new()).unwrap();
            let (first, whole) = work(&mut document, |d| {
                d.edit(&text);
                d.finish();
            });
            assert_eq!(document.reports(), [], "the file is right");
            assert_eq!(first.checked, 2 * others + 1);
            // The first edit in the theorem brings the elaborator back to it; the ones after it find it there.
            let settle = text.replace("  exact h119\n", "  exact  h119\n");
            document.edit(&settle);
            document.finish();
            let mut measured = Vec::new();
            for (what, before, edited) in [
                ("the end", STEPS, settle.replace("  exact  h119\n", "  exact h118\n")),
                ("the middle", STEPS / 2, settle.replace("have h60 : a ≤ b + 61 := Nat.le_succ_of_le h59", "have h60 : a ≤ b + 61 := Nat.le_succ_of_le h58")),
                ("the middle, right", STEPS / 2, settle.replace("have h60 : a ≤ b + 61 := Nat.le_succ_of_le h59", "have h60 : a ≤ b + 61 := by omega")),
            ] {
                assert_ne!(edited, settle);
                let (done, time) = work(&mut document, |d| {
                    d.edit(&edited);
                    d.finish();
                });
                println!("[lsp] {others} declarations before and after: edit of {what}: {done:?}, {:.1} ms", time.as_secs_f64() * 1e3);
                assert_eq!(done.checked, 1, "only the theorem is done again: {done:?}");
                assert_eq!(done.replayed, 0, "{done:?}");
                assert_eq!((done.taken, done.run), (before, STEPS + 1 - before), "{what}");
                assert!(done.read <= 3, "{done:?}");
                assert_eq!(document.reports(), afresh(&pack, &edited), "{what}: a run from the beginning tells something else");
                assert_eq!(document.reports().is_empty(), what == "the middle, right");
                measured.push(time);
                // And back.
                document.edit(&settle);
                document.finish();
                assert_eq!(document.reports(), []);
            }
            times.push((others, whole, measured[0], measured[1]));
        }
        for (others, whole, end, middle) in &times {
            println!("[lsp] {others:4} declarations before and after: from the beginning {:.1} ms, edit of the end {:.1} ms, of the middle {:.1} ms", whole.as_secs_f64() * 1e3, end.as_secs_f64() * 1e3, middle.as_secs_f64() * 1e3);
        }
        // Forty times the declarations: far from forty times the time.
        let (least, most) = (&times[0], &times[2]);
        assert!(most.2 < least.2 * 4 + Duration::from_millis(100) && most.3 < least.3 * 4 + Duration::from_millis(100), "the time of an edit grows with the file: {times:?}");
    });
}

/// Edits of every kind, one after another: after each the diagnostics are the ones of a run from the beginning.
#[test]
fn edits_tell_what_a_run_from_the_beginning_tells() {
    let Some((pack, _)) = pack() else { return };
    on_a_deep_stack(move || {
        let start = "\
def two : Nat := 2

namespace A

theorem one (n : Nat) : two + n = n + two := by
  have h := Nat.add_comm two n
  exact h

@[simp] theorem two_eq : two = 2 := rfl

theorem uses : two + 1 = 3 := by
  simp

theorem later (n : Nat) (h : n = two) : n = 2 := by
  rw [h]
  exact two_eq

end A

open A in
theorem outside : two = 2 := by
  exact two_eq

variable (k : Nat)

theorem withVariable : k = k := by
  rfl

instance : Inhabited Nat := ⟨two⟩

theorem last : 1 + 1 = 2 := by
  decide
";
        // Each edit: what is replaced in the text as it is then, and by what.
        let edits: &[(&str, &str)] = &[
            ("  exact h\n\n@[simp]", "  exact h.symm\n\n@[simp]"),
            ("  exact h.symm\n", "  exact h\n"),
            // The definition everything is about.
            ("def two : Nat := 2", "def two : Nat := 3"),
            ("def two : Nat := 3", "def two : Nat := 1 + 1"),
            ("def two : Nat := 1 + 1", "def three : Nat := 2"),
            ("def three : Nat := 2", "def two : Nat := 2"),
            // A `simp` theorem: its attribute, its name, its proof.
            ("@[simp] theorem two_eq", "theorem two_eq"),
            ("theorem two_eq : two = 2 := rfl", "@[simp] theorem two_eq : two = 2 := by\n  rfl"),
            ("theorem two_eq", "theorem two_is"),
            ("theorem two_is", "theorem two_eq"),
            // A statement.
            ("theorem one (n : Nat) : two + n = n + two", "theorem one (n : Nat) : n + two = two + n"),
            // Scopes.
            ("namespace A\n", "namespace B\n"),
            ("end A\n", "end B\n"),
            ("open A in", "open B in"),
            ("variable (k : Nat)", "variable (k : Nat) (j : Nat)"),
            ("variable (k : Nat) (j : Nat)\n\n", ""),
            ("theorem withVariable", "variable (k : Nat)\n\ntheorem withVariable"),
            // Text that does not read, inside a proof, and between commands.
            ("  rw [h]\n", "  rw [h\n"),
            ("  rw [h\n", "  rw [h]\n"),
            ("  have h := Nat.add_comm two n\n", "  have h := \n"),
            ("  have h := \n", "  have h := Nat.add_comm n two\n"),
            ("open B in", ") open B in"),
            (") open B in", "open B in"),
            // Commands put in, taken out, moved.
            ("instance : Inhabited", "theorem new : two = 2 := by\n  unfold two\n  rfl\n\ninstance : Inhabited"),
            ("theorem new : two = 2 := by\n  unfold two\n  rfl\n\n", ""),
            ("theorem last : 1 + 1 = 2 := by\n  decide\n", ""),
            ("def two : Nat := 2\n\n", "def two : Nat := 2\n\ntheorem last : 1 + 1 = 2 := by\n  decide\n\n"),
            // A comment moves everything.
            ("def two", "/-! About two: 2 ≠ 𝟚. -/\ndef two"),
            ("  exact two_eq\n\nvariable", "  sorry\n\nvariable"),
            ("  sorry\n\nvariable", "  exact two_eq\n\nvariable"),
            // The same name twice, then once.
            ("theorem withVariable", "theorem outside : True := trivial\n\ntheorem withVariable"),
            ("theorem outside : True := trivial\n\n", ""),
        ];
        let mut document = Document::open(&pack, "Main", Vec::new()).unwrap();
        let mut text = start.to_string();
        document.edit(&text);
        document.finish();
        assert_eq!(document.reports(), afresh(&pack, &text), "the text as it is at first");
        let mut again = 0;
        for (from, to) in edits {
            assert!(text.contains(from), "the edit {from:?} has nothing to be about in\n{text}");
            text = text.replacen(from, to, 1);
            let (done, _) = work(&mut document, |d| {
                d.edit(&text);
                d.finish();
            });
            let (found, wanted) = (document.reports(), afresh(&pack, &text));
            println!("[lsp] {from:?} -> {to:?}: {} commands done again, {} reports", done.checked, found.len());
            assert_eq!(found, wanted, "after {from:?} -> {to:?} in\n{text}");
            again += done.checked;
        }
        println!("[lsp] {} edits, {again} commands done again", edits.len());
        // An edit while the file is still being gone through.
        let never = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let mut document = Document::open(&pack, "Main", Vec::new()).unwrap();
        let mut text = start.to_string();
        document.edit(&text);
        document.finish();
        for (from, to) in edits {
            text = text.replacen(from, to, 1);
            document.edit(&text);
            for _ in 0..2 {
                document.advance(&never);
            }
        }
        document.finish();
        assert_eq!(document.reports(), afresh(&pack, &text), "after edits that did not wait for one another");
    });
}

/// The goals at places in proofs, as Lean's language server gives them.
#[test]
fn goals_at_a_place() {
    let Some((pack, _)) = pack() else { return };
    on_a_deep_stack(move || {
        let text = "theorem g (p q : Prop) (hp : p) (hq : q) : p ∧ q := by\n  constructor\n  · exact hp\n  · have h := hq\n    exact h\n\ntheorem broken (n : Nat) : n = n + 0 := by\n  induction n with\n  | zero => \n    rfl\n  | succ n ih =>\n    skip\n    exact ih\n";
        let mut document = Document::open(&pack, "Main", Vec::new()).unwrap();
        document.edit(text);
        document.finish();
        let mut at = |needle: &str, after: usize| -> Option<Vec<String>> {
            let at = text.find(needle).unwrap() + after;
            document.goals_at(at).unwrap().map(|goals| goals.iter().map(|g| g.text()).collect())
        };
        let context = "p : Prop\nq : Prop\nhp : p\nhq : q\n";
        assert_eq!(at("constructor", 0).unwrap(), [format!("{context}⊢ p ∧ q")]);
        assert_eq!(at("constructor", "constructor".len()).unwrap(), [format!("case left\n{context}⊢ p"), format!("case right\n{context}⊢ q")]);
        assert_eq!(at("exact hp", 0).unwrap(), [format!("case left\n{context}⊢ p")]);
        assert_eq!(at("exact hp", "exact hp".len()).unwrap(), [""; 0]);
        assert_eq!(at("exact h\n", 0).unwrap(), [format!("case right\n{context}h : q\n⊢ q")]);
        assert_eq!(at("theorem g", 2), None);
        // A proof with an error in it has its goals.
        assert_eq!(at("skip", 0).unwrap(), ["case succ\nn : Nat\nih : n = n + 0\n⊢ n + 1 = n + 1 + 0"]);
    });
}

/// A client of the server over pipes.
struct Client {
    to: std::os::unix::net::UnixStream,
    inbox: mpsc::Receiver<Value>,
    aside: Mutex<Vec<Value>>,
    next: u64,
    server: Option<std::thread::JoinHandle<()>>,
}

impl Client {
    fn new(settings: Settings) -> Client {
        let (to, input) = std::os::unix::net::UnixStream::pair().unwrap();
        let (output, from) = std::os::unix::net::UnixStream::pair().unwrap();
        let server = std::thread::spawn(move || serve(settings, BufReader::new(input), output));
        let (messages, inbox) = mpsc::channel();
        std::thread::spawn(move || {
            let mut from = BufReader::new(from);
            while let Some(message) = read_message(&mut from) {
                if messages.send(message).is_err() {
                    break;
                }
            }
        });
        Client { to, inbox, aside: Mutex::default(), next: 1, server: Some(server) }
    }

    fn send(&mut self, message: &Value) {
        let text = message.to_string();
        write!(self.to, "Content-Length: {}\r\n\r\n{text}", text.len()).unwrap();
    }

    fn notify(&mut self, method: &str, params: Value) {
        self.send(&json!({ "jsonrpc": "2.0", "method": method, "params": params }));
    }

    fn ask(&mut self, method: &str, params: Value) -> Value {
        let id = self.next;
        self.next += 1;
        self.send(&json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }));
        loop {
            let message = self.inbox.recv_timeout(Duration::from_secs(300)).expect("an answer");
            if message["id"] == id {
                assert!(message.get("error").is_none(), "{method}: {message}");
                return message["result"].clone();
            }
            self.aside.lock().unwrap().push(message);
        }
    }

    /// The last diagnostics sent, once the file is done.
    fn diagnostics(&mut self, uri: &str) -> Vec<Value> {
        self.ask("textDocument/waitForDiagnostics", json!({ "uri": uri, "version": 0 }));
        let aside = self.aside.lock().unwrap();
        let last = aside.iter().rev().find(|m| m["method"] == "textDocument/publishDiagnostics" && m["params"]["uri"] == uri).expect("diagnostics");
        last["params"]["diagnostics"].as_array().unwrap().clone()
    }
}

/// The protocol: a file is opened, edited, asked about, closed.
#[test]
fn an_editor_over_the_protocol() {
    let Some((pack, sources)) = pack() else { return };
    let mut client = Client::new(Settings { pack, sources, workspace: None, host: None });
    let capabilities = client.ask("initialize", json!({ "capabilities": {} }));
    assert_eq!(capabilities["capabilities"]["hoverProvider"], true);
    client.notify("initialized", json!({}));
    let uri = "file:///tmp/a%20file/Main.lean";
    let text = "/-- Twice 𝟚. -/\ndef double (n : Nat) : Nat := n + n\n\ntheorem double_zero : double 0 = 0 := by\n  rfl\n\ntheorem t (a : Nat) : double a = a + a := by\n  have h := Nat.add_comm a a\n  exact h\n\nnamespace Foo\ntheorem bar : True := trivial\nend Foo\n";
    client.notify("textDocument/didOpen", json!({ "textDocument": { "uri": uri, "languageId": "lean4", "version": 1, "text": text } }));
    assert_eq!(client.diagnostics(uri), [] as [Value; 0]);
    let doc = json!({ "uri": uri });
    let at = |line: usize, character: usize| json!({ "textDocument": doc, "position": { "line": line, "character": character } });
    // Goals.
    let goal = client.ask("$/lean/plainGoal", at(8, 2));
    assert_eq!(goal["goals"], json!(["a : Nat\nh : a + a = a + a\n⊢ double a = a + a"]), "{goal}");
    assert_eq!(client.ask("$/lean/plainGoal", at(8, 9))["rendered"], "no goals");
    assert_eq!(client.ask("$/lean/plainGoal", at(1, 2)), Value::Null);
    // Hovering: a constant of the file, one of a library, a hypothesis.
    let hover = client.ask("textDocument/hover", at(3, 24));
    assert!(hover["contents"]["value"].as_str().unwrap().starts_with("```lean\ndouble : Nat → Nat\n```\n***\nTwice 𝟚."), "{hover}");
    let hover = client.ask("textDocument/hover", at(7, 18));
    let shown = hover["contents"]["value"].as_str().unwrap();
    assert!(shown.starts_with("```lean\nNat.add_comm : ∀ (n : Nat), ∀ (m : Nat), n + m = m + n\n```") && shown.contains("*import Init."), "{shown}");
    let hover = client.ask("textDocument/hover", at(8, 8));
    assert_eq!(hover["contents"]["value"], "```lean\nh : a + a = a + a\n```", "{hover}");
    // Definitions.
    let place = client.ask("textDocument/definition", at(3, 24));
    assert_eq!((place[0]["uri"].as_str(), place[0]["range"]["start"]["line"].as_u64()), (Some(uri), Some(1)), "{place}");
    let place = client.ask("textDocument/definition", at(7, 18));
    let source = place[0]["uri"].as_str().unwrap();
    assert!(source.contains("/src/lean/Init/"), "{place}");
    let mut found = String::new();
    std::fs::File::open(shomei_build::lsp::path_of(source)).unwrap().read_to_string(&mut found).unwrap();
    let line = found.lines().nth(place[0]["range"]["start"]["line"].as_u64().unwrap() as usize).unwrap();
    assert!(line.contains("theorem") && line.contains("add_comm"), "{line}");
    // Symbols and completion.
    let symbols = client.ask("textDocument/documentSymbol", json!({ "textDocument": doc }));
    let names: Vec<&str> = symbols.as_array().unwrap().iter().map(|s| s["name"].as_str().unwrap()).collect();
    assert_eq!(names, ["double", "double_zero", "t", "Foo.bar"]);
    let offered = client.ask("textDocument/completion", at(7, 21));
    assert!(offered["items"].as_array().unwrap().iter().any(|i| i["label"] == "Nat.add_comm"), "{offered}");
    // An edit that breaks the proof, in UTF-16 columns; the goals stay.
    let change = |range: Value, text: &str, version: u64| json!({ "textDocument": { "uri": uri, "version": version }, "contentChanges": [{ "range": range, "text": text }] });
    let range = |line: usize, from: usize, to: usize| json!({ "start": { "line": line, "character": from }, "end": { "line": line, "character": to } });
    client.notify("textDocument/didChange", change(range(8, 8, 9), "a", 2));
    let found = client.diagnostics(uri);
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!((found[0]["severity"].as_u64(), found[0]["range"]["start"]["line"].as_u64()), (Some(1), Some(8)), "{found:?}");
    assert_eq!(client.ask("$/lean/plainGoal", at(8, 2))["goals"].as_array().unwrap().len(), 1);
    client.notify("textDocument/didChange", change(range(8, 8, 9), "h", 3));
    assert_eq!(client.diagnostics(uri), [] as [Value; 0]);
    // Something Shomei does not support: said to be that, and no goals are shown.
    client.notify("textDocument/didChange", change(range(8, 2, 9), "run_tac pure ()", 4));
    let found = client.diagnostics(uri);
    assert!(found.len() == 1 && found[0]["code"] == "unsupported" && found[0]["severity"] == 2, "{found:?}");
    assert!(client.ask("$/lean/plainGoal", at(8, 2))["rendered"].as_str().unwrap().contains("does not support"));
    client.notify("textDocument/didClose", json!({ "textDocument": doc }));
    client.ask("shutdown", Value::Null);
    client.notify("exit", Value::Null);
    client.server.take().unwrap().join().unwrap();
    let _ = support::repository();
}
