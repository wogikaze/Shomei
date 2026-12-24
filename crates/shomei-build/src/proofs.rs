//! Proofs taken one step at a time (`toolchain/server-api.md`, 証明の逐次実行).
//!
//! A state of a proof is the text that leads to it: the declaration's statement and the tactics so far, on a
//! snapshot.  It never changes, and stays until it is released.  A tactic is tried by elaborating the declaration
//! with the tactic after the others.  The elaborator keeps the states it was in after each tactic
//! (`shomei_elab::elab::steps`), so that this costs the tactic alone where the worker has the state, and gives the
//! same result where it does not.  A finished proof is checked as [`Server::check`] checks its text.
use crate::server::{Answer, Ask, Limits, Loaded, Position, Server, SnapshotData, Status, checked_json, closed_text, is_cutoff, place, proof_of, read_fragment};
use crate::statements::{first_line, innermost, kind_name, last_end, span};
use serde_json::{Value, json};
use shomei_elab::elab::steps::{GoalView, Look, Probe, Which};
use shomei_elab::parse::stx::Stx;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::time::Instant;

/// A state of a proof.
pub(crate) struct ProofState {
    snapshot: u64,
    data: Arc<SnapshotData>,
    /// The declaration up to and with the last tactic.
    source: String,
    /// The proof has no tactic yet: `source` ends in one that does nothing, from this byte on.
    blank: Option<usize>,
    /// The column the tactics of the proof stand in.
    column: usize,
    /// How many goals are open.
    open: usize,
}

/// A text on a goal's terms, and whether it reads back as the term.
#[derive(Clone, Debug, Default)]
pub struct Text {
    pub text: String,
    /// None when it was not asked for.
    pub reads_back: Option<bool>,
}

/// A goal as it is given to a client.
#[derive(Clone, Debug)]
pub struct Goal {
    pub tag: Option<String>,
    /// Each hypothesis: its name, whether a tactic can refer to it, its type, its value.
    pub hypotheses: Vec<(String, bool, Text, Option<Text>)>,
    pub target: Text,
    /// The goal as a closed statement; none when something in it is still open.
    pub statement: Option<Text>,
}

/// What came of a look at the goals of a proof.
#[derive(Clone, Debug)]
pub struct Looked {
    /// `Checked`: the last tactic was reached and did what it says; else why not.
    pub status: Status,
    pub goals: Vec<Goal>,
    pub messages: Vec<String>,
    /// How many tactics were taken from kept states, and how many were run.
    pub steps: (usize, usize),
    pub seconds: f64,
}

/// Where a proof that is to be gone on with is open.
#[derive(Clone, Debug)]
pub(crate) enum Opened {
    /// The declaration has no proof: its text up to where one would begin.
    Statement(String),
    /// The text up to the `sorry` at the end of its `by` block, and the column of the block.
    Block { before: String, column: usize, empty: bool },
}

/// A step of a proof as [`Server::proof_start`] and [`Server::proof_tactic`] give it.
#[derive(Clone, Debug)]
pub struct Step {
    /// The new state, when the tactic did what it says.
    pub proof: Option<u64>,
    pub looked: Looked,
}

/// The `by` block that is the proof of the declaration `stx`: its items.
fn block<'a>(names: &shomei_elab::name::Names, stx: &'a Stx) -> Option<(&'a Stx, &'a [Stx])> {
    let value = find(names, innermost(names, stx), "Lean.Parser.Command.declValSimple")?;
    let by = value.args().get(1).filter(|by| kind_name(names, by) == "Lean.Parser.Term.byTactic")?;
    let block = by.args().get(1)?.args().first().filter(|b| kind_name(names, b) == "Lean.Parser.Tactic.tacticSeq1Indented")?;
    Some((by, block.args().first()?.args()))
}

/// The node of the kind `kind` nearest to the root, not looking into terms.
fn find<'a>(names: &shomei_elab::name::Names, stx: &'a Stx, kind: &str) -> Option<&'a Stx> {
    let own = kind_name(names, stx);
    if own == kind {
        return Some(stx);
    }
    if own.starts_with("Lean.Parser.Term.") {
        return None;
    }
    stx.args().iter().find_map(|a| find(names, a, kind))
}

fn column(text: &str, at: usize) -> usize {
    text[..at].rfind('\n').map_or(at, |n| text[n + 1..at].chars().count())
}

/// The one command that `source` is, after the snapshot's text: its syntax and the syntax in force, and where in the
/// whole text `source` begins.
fn the_command(loaded: &mut Loaded, position: &Position, source: &str) -> Result<(String, Stx, shomei_elab::front::macros::Snapshot), String> {
    let (text, reading) = read_fragment(loaded, position, source)?;
    let done = position.reading.commands().len();
    if let Some((at, message)) = reading.parse_errors(done).first() {
        let at = (*at as usize).saturating_sub(position.text.len());
        let line = source.as_bytes().iter().take(at).filter(|b| **b == b'\n').count() + 1;
        return Err(format!("line {line}: {}", first_line(message)));
    }
    match &reading.commands()[done..] {
        [(command, _)] => Ok((text, command.command.stx.clone(), command.command.syntax.clone())),
        [] => Err("the source is no declaration".into()),
        _ => Err("the source has more than one command: a proof is of one declaration".into()),
    }
}

pub(crate) fn open(loaded: &mut Loaded, position: &Position, source: &str) -> Result<Opened, String> {
    let source = source.trim();
    let bare = source.strip_suffix("by").map(str::trim_end).and_then(|s| s.strip_suffix(":=")).or_else(|| source.strip_suffix(":=")).unwrap_or(source).trim_end();
    // A statement on its own: with a proof it reads as a declaration.
    let whole = the_command(loaded, position, &format!("{bare} := by\n  skip"));
    if let Ok((_, stx, _)) = &whole
        && block(position.elab.names(), stx).is_some_and(|(by, items)| items.len() == 1 && span(by).is_some_and(|(at, _)| at == position.text.len() + bare.len() + 4))
    {
        return Ok(Opened::Statement(bare.to_string()));
    }
    let (_, stx, _) = the_command(loaded, position, source).map_err(|e| if source.contains("sorry") { e } else { whole.err().unwrap_or(e) })?;
    let names = position.elab.names();
    let start = position.text.len();
    let value = find(names, innermost(names, &stx), "Lean.Parser.Command.declValSimple").ok_or("the source has no proof to go on with: a declaration `… := by …` is needed")?;
    if let Some(proof) = value.args().get(1)
        && kind_name(names, proof) == "Lean.Parser.Term.sorry"
        && let Some((at, _)) = span(proof)
    {
        let before = source[..at - start].trim_end();
        return Ok(Opened::Statement(before.strip_suffix(":=").unwrap_or(before).trim_end().to_string()));
    }
    let (_, items) = block(names, &stx).ok_or("the proof is not a `by` block")?;
    let tactics: Vec<&Stx> = items.iter().step_by(2).filter(|t| last_end(t).is_some()).collect();
    let last = tactics.last().ok_or("the proof has no tactic")?;
    if kind_name(names, last) != "Lean.Parser.Tactic.tacticSorry" {
        return Err("the `by` block does not end in `sorry`: a proof is gone on with where its last tactic is `sorry`".into());
    }
    let (first, _) = span(tactics[0]).ok_or("the proof has no place")?;
    let (at, _) = span(last).ok_or("the proof has no place")?;
    let (first, at) = (first - start, at - start);
    Ok(Opened::Block { before: source[..at].to_string(), column: column(source, first), empty: tactics.len() == 1 })
}

/// The goals after the last tactic of the proof `source`, on the snapshot the position is at.
pub(crate) fn look(loaded: &mut Loaded, position: &mut Position, source: &str, last: usize, reparsable: bool, limits: &Limits, cancel: &Arc<AtomicBool>) -> Result<Looked, String> {
    let started = Instant::now();
    let failed = |status: Status, messages: Vec<String>| Looked { status, goals: Vec::new(), messages, steps: (0, 0), seconds: started.elapsed().as_secs_f64() };
    let (text, stx, syntax) = match the_command(loaded, position, source) {
        Ok(read) => read,
        Err(message) => return Ok(failed(Status::Failed, vec![message])),
    };
    let at = position.text.len() + last;
    let begins = block(position.elab.names(), &stx).is_some_and(|(_, items)| items.iter().step_by(2).any(|t| span(t).is_some_and(|(start, _)| start == at)));
    if !begins {
        return Ok(failed(Status::Failed, vec!["the text is not read as a tactic of its own after the ones before it".into()]));
    }
    shomei_elab::lsp::set_limits(limits.time.map(|t| started + t), Some(cancel.clone()));
    position.elab.set_step_budget(limits.steps);
    let begin = position.text.len();
    position.elab.enter_place(if limits.apart { 0 } else { place(&position.adopted, &text[..begin], &Limits::default()) });
    let notations = position.elab.notations(&syntax);
    let view: shomei_elab::driver::Syntax = Some(Arc::new(syntax));
    let mut found = position.elab.look(&stx, view.clone(), Look { notations: notations.clone(), reparsable, ..Look::default() });
    let steps = position.elab.steps();
    let cut = shomei_elab::lsp::was_cut();
    let messages: Vec<String> = found.errors.iter().map(|e| e.trim_end().to_string()).collect();
    let unsupported: Vec<String> = found.unsupported.iter().map(|u| format!("unsupported: {u}")).collect();
    let reached = found.reached.take().filter(|r| r.sound && !cut);
    let Some(reached) = reached else {
        shomei_elab::lsp::set_limits(None, None);
        position.elab.set_step_budget(None);
        let mut looked = if cut {
            failed(Status::Cutoff, vec!["the time the request may take ran out, or the request was cancelled".into()])
        } else if messages.iter().any(|m| is_cutoff(m)) {
            failed(Status::Cutoff, messages.into_iter().filter(|m| is_cutoff(m)).collect())
        } else if !unsupported.is_empty() || messages.iter().any(|m| m.starts_with("command not supported")) {
            failed(Status::Unsupported, if unsupported.is_empty() { messages } else { unsupported })
        } else {
            failed(Status::Failed, if messages.is_empty() { vec!["the declaration has no `by` block whose tactics are run one by one".into()] } else { messages })
        };
        looked.steps = steps;
        return Ok(looked);
    };
    let mut goals: Vec<Goal> = reached.goals.iter().map(readable).collect();
    if reparsable {
        write_back(loaded, position, &stx, &view, &notations, &reached.goals, &mut goals);
        let saved = position.elab.checkpoint();
        for (goal, view) in goals.iter_mut().zip(&reached.goals) {
            goal.statement = view.closed.map(|closed| {
                let (text, reads_back) = closed_text(loaded, position, closed, &notations);
                Text { text, reads_back: Some(reads_back) }
            });
        }
        position.elab.restore(&saved);
    } else {
        for (goal, view) in goals.iter_mut().zip(&reached.goals) {
            goal.statement = view.closed.map(|closed| Text { text: position.elab.readable(closed, &notations), reads_back: None });
        }
    }
    shomei_elab::lsp::set_limits(None, None);
    position.elab.set_step_budget(None);
    Ok(Looked { status: Status::Checked, goals, messages: Vec::new(), steps, seconds: started.elapsed().as_secs_f64() })
}

/// A goal in the readable form.
pub(crate) fn readable(view: &GoalView) -> Goal {
    let text = |text: &str| Text { text: text.to_string(), reads_back: None };
    Goal {
        tag: view.tag.clone(),
        hypotheses: view.hypotheses.iter().map(|h| (h.name.clone(), h.accessible, text(&h.ty.readable), h.value.as_ref().map(|v| text(&v.readable)))).collect(),
        target: text(&view.target.readable),
        statement: None,
    }
}

/// Give the terms of the goals as texts that read back where they stand: each text is read and elaborated in the
/// goal's context, and marked when the term comes out of it.
fn write_back(loaded: &mut Loaded, position: &mut Position, stx: &Stx, syntax: &shomei_elab::driver::Syntax, notations: &rustc_hash::FxHashMap<shomei_elab::name::Name, shomei_elab::display::Notation>, views: &[GoalView], goals: &mut [Goal]) {
    let mut wanted: Vec<(usize, Which)> = Vec::new();
    for (g, view) in views.iter().enumerate() {
        for (i, h) in view.hypotheses.iter().enumerate() {
            wanted.push((g, Which::Type(i)));
            if h.value.is_some() {
                wanted.push((g, Which::Value(i)));
            }
        }
        wanted.push((g, Which::Target));
    }
    let slot = |goals: &mut [Goal], (g, which): (usize, Which), text: Text| match which {
        Which::Type(i) => goals[g].hypotheses[i].2 = text,
        Which::Value(i) => goals[g].hypotheses[i].3 = Some(text),
        Which::Target => goals[g].target = text,
    };
    for explicit in [false, true] {
        let (mut probes, mut tried) = (Vec::new(), Vec::new());
        wanted.retain(|&(g, which)| {
            let shown = match which {
                Which::Type(i) => &views[g].hypotheses[i].ty,
                Which::Value(i) => views[g].hypotheses[i].value.as_ref().expect("a value"),
                Which::Target => &views[g].target,
            };
            let written = if explicit { &shown.explicit } else { &shown.short };
            let Some(text) = written else {
                // Nothing a source can say: the readable form, not marked.
                if explicit {
                    slot(goals, (g, which), Text { text: shown.readable.clone(), reads_back: Some(false) });
                }
                return !explicit;
            };
            if explicit {
                slot(goals, (g, which), Text { text: text.clone(), reads_back: Some(false) });
            }
            if let Ok((tree, _)) = crate::server::term_tree(loaded, position, text) {
                probes.push(Probe { goal: g, which, text: tree });
                tried.push(((g, which), text.clone()));
            }
            true
        });
        if probes.is_empty() {
            continue;
        }
        let found = position.elab.look(stx, syntax.clone(), Look { notations: notations.clone(), probes, ..Look::default() });
        for ((at, text), _) in tried.into_iter().zip(&found.agreed).filter(|(_, agreed)| **agreed) {
            slot(goals, at, Text { text, reads_back: Some(true) });
            wanted.retain(|w| *w != at);
        }
        if wanted.is_empty() {
            break;
        }
    }
}

impl Goal {
    /// The goal as Lean shows one.
    pub fn text(&self) -> String {
        let mut out = String::new();
        if let Some(tag) = &self.tag {
            out.push_str(&format!("case {tag}\n"));
        }
        for (name, _, ty, value) in &self.hypotheses {
            match value {
                Some(value) => out.push_str(&format!("{name} : {} := {}\n", ty.text, value.text)),
                None => out.push_str(&format!("{name} : {}\n", ty.text)),
            }
        }
        out.push_str(&format!("⊢ {}", self.target.text));
        out
    }

    pub(crate) fn json(&self) -> Value {
        let text = |t: &Text| match t.reads_back {
            None => json!({ "text": t.text }),
            Some(reads_back) => json!({ "text": t.text, "readsBack": reads_back }),
        };
        json!({
            "case": self.tag,
            "hypotheses": self.hypotheses.iter().map(|(name, accessible, ty, value)| json!({ "name": name, "accessible": accessible, "type": text(ty), "value": value.as_ref().map(text) })).collect::<Vec<_>>(),
            "target": text(&self.target),
            "statement": self.statement.as_ref().map(text),
            "text": self.text(),
        })
    }
}

fn step_json(step: &Step) -> Value {
    let looked = &step.looked;
    json!({
        "proof": step.proof,
        "status": match looked.status { Status::Checked => "ok", other => other.name() },
        "closed": step.proof.is_some() && looked.goals.is_empty(),
        "goals": looked.goals.iter().map(Goal::json).collect::<Vec<_>>(),
        "messages": looked.messages,
        "seconds": looked.seconds,
    })
}

/// `tactic` with its lines after the first moved to stand under a first line in the column `column`.
fn indented(tactic: &str, column: usize) -> String {
    let mut out = String::new();
    for (i, line) in tactic.trim().lines().enumerate() {
        if i > 0 {
            out.push('\n');
            if !line.trim().is_empty() {
                out.push_str(&" ".repeat(column));
            }
        }
        out.push_str(line);
    }
    out
}

impl ProofState {
    /// The source with `tactic` after the tactics so far, and where it begins.
    fn with(&self, tactic: &str) -> (String, usize) {
        let mut source = match self.blank {
            Some(at) => self.source[..at].to_string(),
            None => format!("{}\n{}", self.source, " ".repeat(self.column)),
        };
        let at = source.len();
        source.push_str(&indented(tactic, self.column));
        (source, at)
    }
}

impl Server {
    fn state(&self, proof: u64) -> Result<Arc<ProofState>, String> {
        self.proofs.lock().unwrap().get(&proof).cloned().ok_or_else(|| format!("no proof state {proof}"))
    }

    fn keep(&self, state: ProofState, looked: Looked) -> Step {
        let proof = (looked.status == Status::Checked).then(|| {
            let id = self.fresh();
            self.proofs.lock().unwrap().insert(id, Arc::new(ProofState { open: looked.goals.len(), ..state }));
            id
        });
        Step { proof, looked }
    }

    fn ask_look(&self, state: &ProofState, last: usize, reparsable: bool, limits: &Limits, cancel: Arc<AtomicBool>) -> Result<std::sync::mpsc::Receiver<Result<Answer, String>>, String> {
        self.send(state.snapshot, state.data.clone(), Some(proof_of(state.snapshot, &state.source)), Ask::Look { source: state.source.clone(), last, reparsable, limits: limits.clone(), cancel })
    }

    /// `proof/start`: the first state of a proof of `source` on `snapshot`, a declaration without its proof, or one
    /// whose proof ends in `sorry`.
    pub fn proof_start(&self, request: Option<&str>, snapshot: u64, source: &str, reparsable: bool, limits: &Limits) -> Result<Step, String> {
        let data = self.data(snapshot)?;
        let opened = match Self::wait(self.send(snapshot, data.clone(), Some(proof_of(snapshot, source)), Ask::Open { source: source.to_string() })?)? {
            Answer::Opened(opened) => opened,
            _ => return Err("a worker answered another question".into()),
        };
        let (state, last) = match opened {
            Opened::Statement(statement) => {
                let source = format!("{statement} := by\n  skip");
                let at = source.len() - "skip".len();
                (ProofState { snapshot, data, source, blank: Some(at), column: 2, open: 0 }, at)
            }
            Opened::Block { before, column, empty: true } => {
                let at = before.len();
                (ProofState { snapshot, data, source: format!("{before}skip"), blank: Some(at), column, open: 0 }, at)
            }
            // The `skip` is there to be looked after: the state is the one before it.
            Opened::Block { before, column, .. } => {
                let at = before.len();
                (ProofState { snapshot, data, source: format!("{before}skip"), blank: Some(at), column, open: 0 }, at)
            }
        };
        let answer = self.cancellable(request, |cancel| self.ask_look(&state, last, reparsable, limits, cancel).and_then(Self::wait))?;
        match answer {
            Answer::Looked(looked) => Ok(self.keep(state, looked)),
            _ => Err("a worker answered another question".into()),
        }
    }

    /// `proof/tactic`: the state after `tactic`.
    pub fn proof_tactic(&self, request: Option<&str>, proof: u64, tactic: &str, reparsable: bool, limits: &Limits) -> Result<Step, String> {
        Ok(self.proof_tactics(request, proof, &[tactic.to_string()], reparsable, limits)?.remove(0))
    }

    /// `proof/tactic/batch`: the state after each of `tactics`, tried at once.
    pub fn proof_tactics(&self, request: Option<&str>, proof: u64, tactics: &[String], reparsable: bool, limits: &Limits) -> Result<Vec<Step>, String> {
        let state = self.state(proof)?;
        self.cancellable(request, |cancel| {
            let asked: Vec<_> = tactics
                .iter()
                .map(|tactic| {
                    if tactic.trim().is_empty() {
                        return Err("the tactic is empty".to_string());
                    }
                    let (source, last) = state.with(tactic);
                    let next = ProofState { snapshot: state.snapshot, data: state.data.clone(), source, blank: None, column: state.column, open: 0 };
                    let answer = self.ask_look(&next, last, reparsable, limits, cancel.clone())?;
                    Ok((next, answer))
                })
                .collect();
            asked
                .into_iter()
                .map(|asked| {
                    let (next, answer) = asked?;
                    match Self::wait(answer)? {
                        Answer::Looked(looked) => Ok(self.keep(next, looked)),
                        _ => Err("a worker answered another question".into()),
                    }
                })
                .collect()
        })
    }

    /// The source a state stands for: the declaration with the tactics so far.
    pub fn proof_source(&self, proof: u64) -> Result<String, String> {
        Ok(self.state(proof)?.source.clone())
    }

    /// `proof/finish`: the proof of a state without goals, as `check` judges it.  With `keep`, the snapshot with the
    /// declaration is made.
    pub fn proof_finish(&self, request: Option<&str>, proof: u64, limits: &Limits, keep: bool) -> Result<crate::server::Checked, String> {
        let state = self.state(proof)?;
        if state.open > 0 {
            return Err(format!("the proof has {} open goal{}", state.open, if state.open == 1 { "" } else { "s" }));
        }
        self.check_on(request, state.snapshot, state.data.clone(), &state.source, limits, keep)
    }

    /// `proof/release`.
    pub fn proof_release(&self, proof: u64) -> bool {
        self.proofs.lock().unwrap().remove(&proof).is_some()
    }

    pub(crate) fn handle_proof(&self, method: &str, params: &Value, request: Option<&str>, limits: &Limits) -> Result<Value, String> {
        let text = |key: &str| params.get(key).and_then(Value::as_str).map(str::to_string);
        let number = |key: &str| params.get(key).and_then(Value::as_u64);
        let proof = || number("proof").ok_or_else(|| "`proof` is missing".to_string());
        let reparsable = match params.get("display").and_then(Value::as_str) {
            None | Some("readable") => false,
            Some("reparsable") => true,
            Some(other) => return Err(format!("`display` is `readable` or `reparsable`, not `{other}`")),
        };
        match method {
            "proof/start" => {
                let snapshot = number("snapshot").ok_or("`snapshot` is missing")?;
                let source = text("statement").or_else(|| text("source")).ok_or("`statement` or `source` is missing")?;
                Ok(step_json(&self.proof_start(request, snapshot, &source, reparsable, limits)?))
            }
            "proof/tactic" => {
                let tactic = text("tactic").ok_or("`tactic` is missing")?;
                Ok(step_json(&self.proof_tactic(request, proof()?, &tactic, reparsable, limits)?))
            }
            "proof/tactic/batch" => {
                let tactics: Vec<String> = params.get("tactics").and_then(Value::as_array).map(|a| a.iter().filter_map(Value::as_str).map(str::to_string).collect()).ok_or("`tactics` is missing")?;
                let steps = self.proof_tactics(request, proof()?, &tactics, reparsable, limits)?;
                Ok(json!({ "results": steps.iter().map(step_json).collect::<Vec<_>>() }))
            }
            "proof/finish" => {
                let keep = params.get("keep").and_then(Value::as_bool).unwrap_or(false);
                let (id, checked) = (proof()?, self.proof_finish(request, proof()?, limits, keep)?);
                let mut answer = checked_json(&checked);
                answer["source"] = self.proof_source(id).map_or(Value::Null, Value::String);
                Ok(answer)
            }
            "proof/release" => Ok(json!({ "released": self.proof_release(proof()?) })),
            other => Err(format!("no method `{other}`")),
        }
    }
}
