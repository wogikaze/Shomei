//! M2.4 gate (`roadmap/milestones.md`), the server's side: a proof taken one step at a time is the proof a check of
//! the whole gives, what is kept of proofs changes no result, and a state of a proof stays what it is.
//!
//! The official Lean toolchain is required: it builds the pack of its libraries.  `interactive_gate.rs` has the same
//! over theorems on Mathlib.

use serde_json::{Value, json};
use shomei_build::{
    ProjectOptions, check_project,
    pack_build::locate,
    project::{KernelPolicy, dependency_roots, project_modules},
    server::{Checked, Limits, Server, Status},
};
use shomei_host::{Host, HostKind, Workspace};
use std::{
    path::{Path, PathBuf},
    sync::{Arc, OnceLock},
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

/// The pack of the libraries that come with Lean: the one the fixture project is checked on.
fn pack() -> Option<PathBuf> {
    static PACK: OnceLock<Option<PathBuf>> = OnceLock::new();
    PACK.get_or_init(|| {
        let host = match Host::discover(Some(HostKind::Lean)) {
            Ok(host) => host,
            Err(e) => {
                assert!(!required(), "the official Lean toolchain is required: {e}");
                eprintln!("[proofs] NOT RUN: {e}");
                return None;
            }
        };
        let dir = std::env::temp_dir().join(format!("shomei-m24-proofs-{}", std::process::id()));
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

/// A server with one worker, and a snapshot with nothing but `Init` on it.
fn server(workers: usize) -> Option<(Arc<Server>, u64)> {
    let pack = pack()?;
    let server = Server::new(workers, None);
    let snapshot = server.open(&pack, &["Init".into()]).unwrap();
    Some((server, snapshot))
}

/// What a client sees of a check, without the times.
fn shown(checked: &Checked) -> Vec<(Vec<String>, Status, Vec<String>, Vec<String>)> {
    checked.commands.iter().map(|c| (c.names.clone(), c.status, c.axioms.clone(), c.messages.clone())).collect()
}

/// Proofs with tactics that leave states of all sorts: hypotheses named and unnamed, `let`s, case tags, universe and
/// term metavariables shared by goals, auxiliary lemmas (`omega`, `decide`, `simp`), nested blocks.
const PROOFS: &[(&str, &[&str])] = &[
    ("theorem P.and (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p", &["constructor", "exact hp", "constructor", "exact hq", "exact hp"]),
    ("theorem P.zero_add (n : Nat) : 0 + n = n", &["induction n", "rfl", "rename_i n ih", "rw [← Nat.add_assoc, ih]"]),
    ("theorem P.ex : ∃ n : Nat, n * 2 = 10 ∧ n ≤ 5", &["refine ⟨?n, ?eq, ?le⟩", "case n => exact 5", "all_goals decide"]),
    ("theorem P.omega (a b c : Nat) (h : a < b) (h' : b < c) : a + 1 < c + 1", &["have h₁ : a < c := by\n  omega", "omega"]),
    ("theorem P.let_ (a : Nat) (h : a = 2) : a * a = 4", &["let b := a", "have hb : b = 2 := h", "subst h", "simp"]),
    ("theorem P.or (p q : Prop) : p ∨ q → q ∨ p", &["intro h", "cases h with\n| inl h => exact Or.inr h\n| inr h => exact Or.inl h"]),
    ("theorem P.simp (xs ys : List Nat) : (xs ++ ys).length = ys.length + xs.length", &["simp", "omega"]),
    ("theorem P.fn {α : Type u} {β : Type v} (f g : α → β) (h : ∀ x, f x = g x) : f = g", &["funext x", "have := h x", "exact this"]),
    ("theorem P.exists_ (p : Nat → Prop) (h : ∃ n, p n) : ∃ m, p m", &["obtain ⟨n, hn⟩ := h", "exact ⟨_, hn⟩"]),
    ("theorem P.mvar (a b c : Nat) (h₁ : a = b) (h₂ : b = c) : a = c", &["apply Eq.trans", "exact h₁", "exact h₂"]),
];

fn whole(statement: &str, tactics: &[&str]) -> String {
    format!("{statement} := by\n  {}", tactics.join("\n").replace('\n', "\n  "))
}

/// Each proof step by step, then at once: with the kept states and from its beginning, the same proof.
#[test]
fn a_proof_step_by_step_is_the_proof_of_a_check() {
    let Some((server, snapshot)) = server(1) else { return };
    let limits = Limits::default();
    for (statement, tactics) in PROOFS {
        let start = server.proof_start(None, snapshot, statement, false, &limits).unwrap();
        assert_eq!(start.looked.status, Status::Checked, "{statement}: {:?}", start.looked.messages);
        assert_eq!(start.looked.goals.len(), 1);
        let mut at = start.proof.unwrap();
        for (i, tactic) in tactics.iter().enumerate() {
            let step = server.proof_tactic(None, at, tactic, false, &limits).unwrap();
            assert_eq!(step.looked.status, Status::Checked, "{statement}\n{tactic}\n{:?}", step.looked.messages);
            // Only the tactic was run: the ones before it were there.
            assert_eq!(step.looked.steps, (i, 1), "{statement}\n{tactic}");
            // The goals do not depend on what is kept.
            let apart = server.proof_tactic(None, at, tactic, false, &Limits { apart: true, ..limits.clone() }).unwrap();
            assert_eq!(apart.looked.steps, (0, 0), "{statement}\n{tactic}");
            let text = |s: &shomei_build::proofs::Step| s.looked.goals.iter().map(|g| format!("{}\n{:?}", g.text(), g.statement)).collect::<Vec<_>>();
            assert_eq!(text(&step), text(&apart), "{statement}\n{tactic}");
            assert_eq!(step.looked.goals.is_empty(), i + 1 == tactics.len(), "{statement}\n{tactic}\n{:?}", text(&step));
            at = step.proof.unwrap();
        }
        let source = whole(statement, tactics);
        assert_eq!(server.proof_source(at).unwrap(), source);
        let finished = server.proof_finish(None, at, &limits, false).unwrap();
        assert_eq!(finished.status(), Status::Checked, "{finished:?}");
        assert_eq!(finished.steps, (tactics.len(), 0), "{statement}: the finished proof is there");
        // From the beginning: the same terms, down to the names of the auxiliary lemmas.
        let apart = server.check(snapshot, &source, &Limits { apart: true, ..limits.clone() }, false).unwrap();
        assert_eq!(shown(&finished), shown(&apart), "{statement}");
        assert_eq!(finished.commands[0].terms, apart.commands[0].terms, "{statement}: another proof");
        println!("[proofs] {}: {} steps, {} terms", statement.chars().take(50).collect::<String>(), tactics.len(), apart.commands[0].terms.len());
    }
}

/// Several tactics from one state, in any order; a state is what it was after others were made from it.
#[test]
fn a_state_is_a_place_to_branch_from() {
    for workers in [1, 3] {
        let Some((server, snapshot)) = server(workers) else { return };
        let limits = Limits::default();
        let start = server.proof_start(None, snapshot, "theorem T.b (p q : Prop) (hp : p) (hq : q) : (p ∧ q) ∨ q", false, &limits).unwrap();
        let root = start.proof.unwrap();
        assert_eq!(start.looked.goals[0].text(), "p : Prop\nq : Prop\nhp : p\nhq : q\n⊢ p ∧ q ∨ q");
        for _ in 0..3 {
            let tactics: Vec<String> = ["left", "right", "exact hp", "nonsense_tactic", "exact Or.inr hq", "left; constructor", "run_tac pure ()", "trivial\ntrivial", "rotate_left"].map(str::to_string).to_vec();
            let steps = server.proof_tactics(None, root, &tactics, false, &limits).unwrap();
            let found: Vec<(Status, usize)> = steps.iter().map(|s| (s.looked.status, s.looked.goals.len())).collect();
            assert_eq!(found[0], (Status::Checked, 1));
            assert_eq!(found[1], (Status::Checked, 1));
            assert_eq!(found[2].0, Status::Failed, "{:?}", steps[2].looked);
            assert_eq!(found[3].0, Status::Failed, "{:?}", steps[3].looked);
            assert_eq!(found[4], (Status::Checked, 0));
            assert_eq!(found[5], (Status::Checked, 2));
            // Code in a proof is not run here: that is said to be unsupported, not failed.
            assert_eq!(found[6].0, Status::Unsupported, "{:?}", steps[6].looked);
            assert_eq!(found[7].0, Status::Failed, "{:?}", steps[7].looked);
            assert!(steps.iter().all(|s| s.proof.is_some() == (s.looked.status == Status::Checked)));
            assert_eq!(steps[0].looked.goals[0].target.text, "p ∧ q");
            assert_eq!(steps[1].looked.goals[0].target.text, "q");
            // Two ways on, both to the end.
            let left = server.proof_tactic(None, steps[0].proof.unwrap(), "exact ⟨hp, hq⟩", false, &limits).unwrap();
            let right = server.proof_tactic(None, steps[1].proof.unwrap(), "exact hq", false, &limits).unwrap();
            for done in [&left, &right, &steps[4]] {
                assert_eq!(server.proof_finish(None, done.proof.unwrap(), &limits, false).unwrap().status(), Status::Checked);
            }
            assert!(server.proof_finish(None, steps[0].proof.unwrap(), &limits, false).is_err(), "a proof with an open goal is not finished");
            for step in steps {
                if let Some(proof) = step.proof {
                    assert!(server.proof_release(proof));
                    assert!(!server.proof_release(proof));
                    assert!(server.proof_tactic(None, proof, "trivial", false, &limits).is_err(), "a released state is gone");
                }
            }
        }
        // A state holds what it needs of the snapshot.
        assert!(server.release(snapshot));
        assert_eq!(server.proof_tactic(None, root, "exact Or.inr hq", false, &limits).unwrap().looked.goals.len(), 0);
    }
}

/// A proof is begun from its statement, from a declaration without a proof, and from one that ends in `sorry`.
#[test]
fn proofs_are_begun_from_statements_and_from_holes() {
    let Some((server, snapshot)) = server(1) else { return };
    let limits = Limits::default();
    for source in ["theorem B.a (n : Nat) : n = n", "theorem B.a (n : Nat) : n = n := by", "theorem B.a (n : Nat) : n = n :=", "theorem B.a (n : Nat) : n = n := sorry", "theorem B.a (n : Nat) : n = n := by sorry", "theorem B.a (n : Nat) : n = n := by\n  sorry"] {
        let start = server.proof_start(None, snapshot, source, false, &limits).unwrap();
        assert_eq!(start.looked.goals.len(), 1, "{source}: {:?}", start.looked);
        let done = server.proof_tactic(None, start.proof.unwrap(), "rfl", false, &limits).unwrap();
        let finished = server.proof_finish(None, done.proof.unwrap(), &limits, false).unwrap();
        assert_eq!(finished.status(), Status::Checked, "{source}");
        assert_eq!(finished.commands[0].names, ["B.a"]);
    }
    // In the middle of a proof: the tactics before the hole have been run.
    let source = "theorem B.b (p q : Prop) (h : p ∧ q) : q ∧ p := by\n  obtain ⟨hp, hq⟩ := h\n  constructor\n  · exact hq\n  sorry";
    let start = server.proof_start(None, snapshot, source, false, &limits).unwrap();
    assert_eq!(start.looked.goals.iter().map(|g| g.text()).collect::<Vec<_>>(), ["case right\np : Prop\nq : Prop\nhp : p\nhq : q\n⊢ p"]);
    let done = server.proof_tactic(None, start.proof.unwrap(), "first\n| exact hq\n| exact hp", false, &limits).unwrap();
    assert_eq!(done.looked.status, Status::Checked, "{:?}", done.looked.messages);
    assert_eq!(server.proof_source(done.proof.unwrap()).unwrap(), source.replace("sorry", "first\n  | exact hq\n  | exact hp"));
    assert_eq!(server.proof_finish(None, done.proof.unwrap(), &limits, false).unwrap().status(), Status::Checked);
    // What is no place to go on from is said to be none.
    for source in ["theorem B.c : 1 = 1 := by rfl", "theorem B.c : 1 = 1 := by\n  have h : 2 = 2 := sorry\n  rfl", "def x := 1 +", "theorem B.c : 1 = 1\ntheorem B.d : 1 = 1"] {
        assert!(server.proof_start(None, snapshot, source, false, &limits).is_err(), "{source}");
    }
    let wrong = server.proof_start(None, snapshot, "theorem B.c : (1 : Nat) = \"a\"", false, &limits).unwrap();
    assert_eq!((wrong.looked.status, wrong.proof), (Status::Failed, None), "{:?}", wrong.looked);
    // A `sorry` in a step: the proof is unfinished, and says so at its end.
    let start = server.proof_start(None, snapshot, "theorem B.e : 1 = 1", false, &limits).unwrap();
    let hole = server.proof_tactic(None, start.proof.unwrap(), "sorry", false, &limits).unwrap();
    assert_eq!(server.proof_finish(None, hole.proof.unwrap(), &limits, false).unwrap().status(), Status::Incomplete);
    // A finished proof can be kept: the snapshot after it has the theorem.
    let done = server.proof_tactic(None, start.proof.unwrap(), "rfl", false, &limits).unwrap();
    let kept = server.proof_finish(None, done.proof.unwrap(), &limits, true).unwrap();
    assert!(server.query_decl(kept.snapshot.unwrap(), "B.e").unwrap().is_some());
    assert!(server.query_decl(snapshot, "B.e").unwrap().is_none());
}

/// The goals as texts that read back: marked when they do, in the goal's context and as statements of their own.
#[test]
fn goals_are_shown_to_read_back() {
    let Some((server, snapshot)) = server(1) else { return };
    let limits = Limits::default();
    let (mut terms, mut statements) = ((0, 0), (0, 0));
    for (statement, tactics) in PROOFS {
        let mut step = server.proof_start(None, snapshot, statement, true, &limits).unwrap();
        for tactic in tactics.iter().map(Some).chain([None]) {
            for goal in &step.looked.goals {
                for text in goal.hypotheses.iter().flat_map(|(_, _, ty, value)| std::iter::once(ty).chain(value)).chain([&goal.target]) {
                    terms.0 += 1;
                    terms.1 += usize::from(text.reads_back == Some(true));
                    // What does not is what no text can say: a metavariable, a variable without a name to write.
                    let writable = !text.text.contains("?m") && !text.text.contains('✝');
                    assert_eq!(text.reads_back == Some(true), writable, "{} (in {statement})", text.text);
                }
                statements.0 += 1;
                let Some(closed) = &goal.statement else {
                    assert!(goal.text().contains("?m"), "no statement: {} (in {statement})", goal.text());
                    continue;
                };
                assert_eq!(closed.reads_back, Some(true), "{} (in {statement})", closed.text);
                statements.1 += 1;
                // It is a statement of its own on the snapshot: one can go on from it.
                let own = server.proof_start(None, snapshot, &format!("theorem Own.{} : {}", "it", closed.text), false, &limits).unwrap();
                assert!(own.proof.is_some() || closed.text.contains("Type u") || closed.text.contains("Sort"), "{}: {:?}", closed.text, own.looked.messages);
            }
            if let Some(tactic) = tactic {
                step = server.proof_tactic(None, step.proof.unwrap(), tactic, true, &limits).unwrap();
            }
        }
    }
    println!("[proofs] terms of goals: {} of {} read back; goals as statements: {} of {}", terms.1, terms.0, statements.1, statements.0);
    assert!(terms.1 > 100 && statements.1 > 30);
    // A hypothesis no text can name is not marked where it is mentioned; the statement binds it anew.
    let start = server.proof_start(None, snapshot, "theorem R.h : ∀ n : Nat, n = n", true, &limits).unwrap();
    let step = server.proof_tactic(None, start.proof.unwrap(), "intro", true, &limits).unwrap();
    let goal = &step.looked.goals[0];
    assert!(!goal.hypotheses[0].1, "{goal:?}");
    assert_eq!(goal.target.reads_back, Some(false), "{goal:?}");
    assert_eq!(goal.statement.as_ref().unwrap().reads_back, Some(true), "{goal:?}");
}

/// Candidates that begin alike share what they begin with, and come out as they do apart.
#[test]
fn candidates_share_their_beginnings() {
    let Some((server, snapshot)) = server(1) else { return };
    let statement = "theorem S.c (a b c : Nat) (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c ∧ a ≤ c + 1";
    let begin = ["have h : a ≤ c := by omega", "have h' : a ≤ c + 1 := by omega", "constructor"];
    let ends: &[&[&str]] = &[
        &["exact h", "exact h'"],
        &["exact h", "exact h"],
        &["exact h'"],
        &["all_goals omega"],
        &["· exact h\n· exact h'"],
        &["· exact h'\n· exact h'"],
        &["exact h", "sorry"],
        &["run_tac pure ()"],
        &["exact h"],
        &["exact h", "exact h'", "rfl"],
    ];
    let mut sources: Vec<String> = ends.iter().map(|e| whole(statement, &[&begin[..], e].concat())).collect();
    // One that begins otherwise, one with another statement, one with the same tactics at other places.
    sources.push(whole(statement, &["exact ⟨by omega, by omega⟩"]));
    sources.push(whole(&statement.replace("a ≤ c + 1", "a ≤ c + 2"), &[&begin[..], ends[0]].concat()));
    sources.push(whole(statement, &[&begin[..], ends[0]].concat()).replace("  constructor", "\n  constructor"));
    let apart: Vec<shomei_build::server::Checked> = sources.iter().map(|s| server.check(snapshot, s, &Limits { apart: true, ..Limits::default() }, false).unwrap()).collect();
    assert!(apart.iter().all(|c| c.steps == (0, 0)));
    for round in 0..3 {
        let together = server.check_batch(snapshot, &sources, &Limits::default()).unwrap();
        for ((source, a), b) in sources.iter().zip(&apart).zip(&together) {
            assert_eq!(shown(a), shown(b), "{source}");
            assert_eq!(a.commands[0].terms, b.commands[0].terms, "{source}");
        }
        let taken: usize = together.iter().map(|c| c.steps.0).sum();
        let run: usize = together.iter().map(|c| c.steps.1).sum();
        println!("[proofs] round {round}: {taken} tactics taken from kept states, {run} run");
        assert!(taken >= 9 * begin.len(), "the candidates share nothing: {taken} taken, {run} run");
    }
    let statuses: Vec<Status> = apart.iter().map(|c| c.status()).collect();
    use Status::*;
    assert_eq!(statuses, [Checked, Failed, Failed, Checked, Checked, Failed, Incomplete, Unsupported, Failed, Failed, Checked, Failed, Checked]);
}

/// The step budget counts what was taken from kept states: a proof beyond it is beyond it either way.
#[test]
fn a_budget_counts_the_steps_taken_over() {
    let Some((server, snapshot)) = server(1) else { return };
    let heavy: Vec<String> = (0..12).map(|i| format!("have h{i} : (List.replicate 60 {i}).length = 60 := by decide")).collect();
    let source = format!("theorem H.c : True := by\n  {}\n  trivial", heavy.join("\n  "));
    let mut least = None;
    for steps in [20, 40, 80, 160, 320, 640, 1280, 2560] {
        let limits = Limits { steps: Some(steps), ..Limits::default() };
        let apart = server.check(snapshot, &source, &Limits { apart: true, ..limits.clone() }, false).unwrap();
        let first = server.check(snapshot, &source, &limits, false).unwrap();
        let again = server.check(snapshot, &source, &limits, false).unwrap();
        println!("[proofs] {steps} thousand steps: {} apart, {} and {} with kept states ({:?})", apart.status().name(), first.status().name(), again.status().name(), again.steps);
        assert_eq!((first.status(), again.status()), (apart.status(), apart.status()), "{steps}");
        if apart.status() == Status::Checked {
            least.get_or_insert(steps);
        }
    }
    assert!(least.is_some_and(|l| l > 20), "the budgets tell nothing apart: {least:?}");
    // The clock: a step that is stopped is not a state.
    let start = server.proof_start(None, snapshot, "theorem H.d : True", false, &Limits::default()).unwrap();
    let long = format!("have h : {} := by decide", (0..3000).map(|i| format!("(List.replicate 90 {i}).length = 90")).collect::<Vec<_>>().join(" ∧ "));
    let cut = server.proof_tactic(None, start.proof.unwrap(), &long, false, &Limits { time: Some(Duration::from_millis(200)), ..Limits::default() }).unwrap();
    assert_eq!((cut.looked.status, cut.proof), (Status::Cutoff, None), "{:?}", cut.looked.messages);
    assert_eq!(server.proof_tactic(None, start.proof.unwrap(), "trivial", false, &Limits::default()).unwrap().looked.goals.len(), 0);
}

/// Clients at once on one server, each with its own proof and its own candidates.
#[test]
fn clients_at_once() {
    let Some((server, snapshot)) = server(3) else { return };
    std::thread::scope(|scope| {
        for client in 0..6 {
            let server = server.clone();
            scope.spawn(move || {
                let limits = Limits::default();
                for round in 0..3 {
                    let (statement, tactics) = PROOFS[(client + round * 5) % PROOFS.len()];
                    let mut at = server.proof_start(None, snapshot, statement, false, &limits).unwrap().proof.unwrap();
                    for tactic in tactics {
                        let steps = server.proof_tactics(None, at, &["exact nothing_like_this".to_string(), tactic.to_string()], false, &limits).unwrap();
                        assert_eq!(steps[0].looked.status, Status::Failed);
                        assert_eq!(steps[1].looked.status, Status::Checked, "{statement}\n{tactic}\n{:?}", steps[1].looked.messages);
                        at = steps[1].proof.unwrap();
                    }
                    assert_eq!(server.proof_finish(None, at, &limits, false).unwrap().status(), Status::Checked, "{statement}");
                    let wrong = whole(statement, &["exact nothing_like_this"]);
                    let found = server.check_batch(snapshot, &[whole(statement, tactics), wrong], &limits).unwrap();
                    assert_eq!([found[0].status(), found[1].status()], [Status::Checked, Status::Failed]);
                }
            });
        }
    });
}

/// The methods over JSON-RPC.
#[test]
fn steps_over_json_rpc() {
    let Some((server, snapshot)) = server(1) else { return };
    let ask = |method: &str, params: Value| -> Value { server.handle(&json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params})).unwrap() };
    let start = ask("proof/start", json!({"snapshot": snapshot, "statement": "theorem J.a (n : Nat) (h : 0 < n) : n ≠ 0", "display": "reparsable"}));
    let goal = &start["result"]["goals"][0];
    assert_eq!(goal["hypotheses"][1]["name"], "h", "{start}");
    assert_eq!(goal["hypotheses"][1]["type"]["readsBack"], true, "{start}");
    assert_eq!(goal["target"]["readsBack"], true, "{start}");
    assert_eq!(goal["statement"]["readsBack"], true, "{start}");
    let proof = start["result"]["proof"].as_u64().unwrap();
    let batch = ask("proof/tactic/batch", json!({"proof": proof, "tactics": ["intro e", "rfl", "omega", "run_tac pure ()"]}));
    let found: Vec<&str> = batch["result"]["results"].as_array().unwrap().iter().map(|r| r["status"].as_str().unwrap()).collect();
    assert_eq!(found, ["ok", "failed", "ok", "unsupported"], "{batch}");
    assert_eq!(batch["result"]["results"][2]["closed"], true);
    assert_eq!(batch["result"]["results"][0]["goals"][0]["text"], "n : Nat\nh : 0 < n\ne : n = 0\n⊢ False");
    let open = ask("proof/finish", json!({"proof": batch["result"]["results"][0]["proof"]}));
    assert!(open["error"]["message"].as_str().unwrap().contains("open goal"), "{open}");
    let done = ask("proof/finish", json!({"proof": batch["result"]["results"][2]["proof"]}));
    assert_eq!(done["result"]["status"], "checked", "{done}");
    // The theorem after the lemmas made for it.
    assert_eq!(done["result"]["declarations"][0]["names"].as_array().unwrap().last().unwrap(), "J.a");
    assert_eq!(done["result"]["source"], "theorem J.a (n : Nat) (h : 0 < n) : n ≠ 0 := by\n  omega");
    assert_eq!(ask("proof/release", json!({"proof": proof}))["result"]["released"], true);
    assert!(ask("proof/tactic", json!({"proof": proof, "tactic": "omega"}))["error"]["message"].as_str().unwrap().contains("no proof state"));
    assert!(ask("proof/start", json!({"snapshot": snapshot}))["error"]["message"].as_str().unwrap().contains("missing"));
    let _ = (Instant::now(), support::repository());
}
