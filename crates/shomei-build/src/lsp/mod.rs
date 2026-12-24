//! The language server (`toolchain/lsp.md`): diagnostics as a file is edited, the goals at a place, hovering, going to
//! a definition, the symbols of a file, completion.
//!
//! Each open file has a thread, with an elaborator and a kernel of its own ([`document::Document`]).  The thread
//! goes through the file command by command and looks between two commands whether something was asked; an edit also
//! stops the command being elaborated.  A request about a place waits until the commands up to it are done.
//!
//! The goals are given as Lean's language server gives them (`$/lean/plainGoal`), and so is the progress
//! (`$/lean/fileProgress`), so that what shows them for Lean can show them for Shomei.
pub mod document;
pub mod settle;
pub mod source;

use crate::server::{Loaded, Status};
use document::{Advance, Document, Report, Symbol};
use serde_json::{Value, json};
use shomei_elab::editor::Weight;
use shomei_host::{Host, Workspace};
use source::Sources;
use std::collections::HashMap;
use std::io::{BufRead, Read, Write};
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{Receiver, Sender, TryRecvError, channel};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

/// What the server is about.
#[derive(Clone, Debug, Default)]
pub struct Settings {
    /// The environment pack files are checked on.
    pub pack: PathBuf,
    /// The project: for the names of its modules and the options of its libraries.
    pub workspace: Option<Workspace>,
    /// Where the sources of modules are looked for.
    pub sources: Vec<PathBuf>,
    /// Who makes what Shomei does not support, for the kernel here to judge.  It needs a project.
    pub host: Option<Host>,
}

/// How often the diagnostics are sent while a file is being gone through.
const EVERY: Duration = Duration::from_millis(300);

/// How many names a completion offers.
const OFFERED: usize = 100;

/// The lines of a text, for places as the protocol counts them: from 0, columns in units of UTF-16.
pub struct Lines {
    text: Arc<str>,
    starts: Vec<usize>,
}

impl Lines {
    pub fn new(text: &Arc<str>) -> Lines {
        Lines { text: text.clone(), starts: std::iter::once(0).chain(text.match_indices('\n').map(|(i, _)| i + 1)).collect() }
    }

    pub fn position(&self, at: usize) -> (usize, usize) {
        let at = at.min(self.text.len());
        let line = self.starts.partition_point(|&s| s <= at) - 1;
        (line, self.text[self.starts[line]..at].encode_utf16().count())
    }

    pub fn offset(&self, line: usize, column: usize) -> usize {
        let Some(&start) = self.starts.get(line) else { return self.text.len() };
        let end = self.starts.get(line + 1).map_or(self.text.len(), |&next| next - 1);
        let mut left = column;
        for (i, c) in self.text[start..end].char_indices() {
            if left == 0 {
                return start + i;
            }
            left = left.saturating_sub(c.len_utf16());
        }
        end
    }

    fn json(&self, range: &Range<usize>) -> Value {
        let ((a, b), (c, d)) = (self.position(range.start), self.position(range.end));
        json!({ "start": { "line": a, "character": b }, "end": { "line": c, "character": d } })
    }
}

/// Something asked of the thread of a file.
enum Ask {
    Edit { text: String, version: Value },
    At { id: Value, what: What, line: usize, column: usize },
    Symbols { id: Value },
    /// Answered when the file is done.
    Wait { id: Value },
    Cancel { id: Value },
    /// What came from the host.
    Settled(Vec<(settle::Key, settle::Settled)>),
    Close,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum What {
    Goal,
    Hover,
    Definition,
    Completion,
}

struct Open {
    asks: Sender<Ask>,
    stop: Arc<AtomicBool>,
    text: Arc<str>,
    thread: std::thread::JoinHandle<()>,
}

/// Where messages go.
#[derive(Clone)]
struct Client(Arc<Mutex<dyn Write + Send>>);

impl Client {
    fn send(&self, message: &Value) {
        let text = message.to_string();
        let mut out = self.0.lock().unwrap_or_else(|e| e.into_inner());
        let _ = write!(out, "Content-Length: {}\r\n\r\n{text}", text.len());
        let _ = out.flush();
    }

    fn answer(&self, id: &Value, result: Value) {
        self.send(&json!({ "jsonrpc": "2.0", "id": id, "result": result }));
    }

    fn refuse(&self, id: &Value, code: i64, message: &str) {
        self.send(&json!({ "jsonrpc": "2.0", "id": id, "error": { "code": code, "message": message } }));
    }

    fn notify(&self, method: &str, params: Value) {
        self.send(&json!({ "jsonrpc": "2.0", "method": method, "params": params }));
    }
}

/// One message of the protocol; none at the end of the input.
pub fn read_message(input: &mut impl BufRead) -> Option<Value> {
    loop {
        let mut length = None;
        loop {
            let mut line = String::new();
            if input.read_line(&mut line).ok()? == 0 {
                return None;
            }
            let line = line.trim();
            if line.is_empty() {
                break;
            }
            if let Some((key, value)) = line.split_once(':')
                && key.eq_ignore_ascii_case("content-length")
            {
                length = value.trim().parse::<usize>().ok();
            }
        }
        let Some(length) = length else { continue };
        let mut body = vec![0; length];
        input.read_exact(&mut body).ok()?;
        if let Ok(message) = serde_json::from_slice(&body) {
            return Some(message);
        }
    }
}

/// The path of a `file:` URI.
pub fn path_of(uri: &str) -> PathBuf {
    let raw = uri.strip_prefix("file://").unwrap_or(uri).as_bytes();
    let mut out = Vec::with_capacity(raw.len());
    let mut i = 0;
    while i < raw.len() {
        let hex = raw.get(i + 1..i + 3).and_then(|h| std::str::from_utf8(h).ok()).and_then(|h| u8::from_str_radix(h, 16).ok());
        match (raw[i], hex) {
            (b'%', Some(byte)) => {
                out.push(byte);
                i += 3;
            }
            (byte, _) => {
                out.push(byte);
                i += 1;
            }
        }
    }
    PathBuf::from(String::from_utf8_lossy(&out).into_owned())
}

pub fn uri_of(path: &Path) -> String {
    let mut out = String::from("file://");
    for byte in path.to_string_lossy().bytes() {
        match byte {
            b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'/' | b'-' | b'_' | b'.' | b'~' => out.push(byte as char),
            other => out.push_str(&format!("%{other:02X}")),
        }
    }
    out
}

impl Settings {
    /// The module a file is, by the libraries of the project.
    fn module(&self, path: &Path) -> String {
        let of = |root: &Path| -> Option<String> {
            let relative = path.strip_prefix(root).ok()?.with_extension("");
            let parts: Vec<String> = relative.iter().map(|p| p.to_string_lossy().into_owned()).collect();
            (!parts.is_empty()).then(|| parts.join("."))
        };
        let in_project = self.workspace.as_ref().and_then(|w| w.libs.iter().find_map(|lib| of(&lib.src_dir).filter(|m| lib.covers(m))));
        in_project.unwrap_or_else(|| path.file_stem().map_or_else(|| "Untitled".to_string(), |s| s.to_string_lossy().into_owned()))
    }

    fn options(&self, module: &str) -> Vec<(String, String)> {
        self.workspace.as_ref().map(|w| crate::statements::lean_options(w, module)).unwrap_or_default()
    }
}

/// Serve one client until it says `exit` or the input ends.
pub fn serve(settings: Settings, mut input: impl BufRead, output: impl Write + Send + 'static) {
    let client = Client(Arc::new(Mutex::new(output)));
    let mut open: HashMap<String, Open> = HashMap::new();
    while let Some(message) = read_message(&mut input) {
        let method = message.get("method").and_then(Value::as_str).unwrap_or_default();
        let id = message.get("id").cloned();
        let params = message.get("params").cloned().unwrap_or(Value::Null);
        let uri = params["textDocument"]["uri"].as_str().unwrap_or_default().to_string();
        match (method, id) {
            ("initialize", Some(id)) => client.answer(
                &id,
                json!({
                    "capabilities": {
                        "positionEncoding": "utf-16",
                        "textDocumentSync": { "openClose": true, "change": 2 },
                        "hoverProvider": true,
                        "definitionProvider": true,
                        "documentSymbolProvider": true,
                        "completionProvider": { "triggerCharacters": ["."] },
                    },
                    "serverInfo": { "name": "shomei", "version": env!("CARGO_PKG_VERSION") },
                }),
            ),
            ("shutdown", Some(id)) => client.answer(&id, Value::Null),
            ("exit", _) => break,
            ("textDocument/didOpen", _) => {
                let text = params["textDocument"]["text"].as_str().unwrap_or_default().to_string();
                let version = params["textDocument"]["version"].clone();
                let (asks, inbox) = channel();
                let stop = Arc::new(AtomicBool::new(false));
                let (settings, client, stop_too, uri_too, itself) = (settings.clone(), client.clone(), stop.clone(), uri.clone(), asks.clone());
                let thread = std::thread::Builder::new()
                    .name("shomei-file".into())
                    .stack_size(shomei_elab::stack::STACK_BYTES)
                    .spawn(move || file(&settings, &client, &uri_too, &inbox, &itself, &stop_too))
                    .expect("spawn the thread of a file");
                let _ = asks.send(Ask::Edit { text: text.clone(), version });
                open.insert(uri, Open { asks, stop, text: text.into(), thread });
            }
            ("textDocument/didChange", _) => {
                let Some(file) = open.get_mut(&uri) else { continue };
                let mut text = file.text.to_string();
                for change in params["contentChanges"].as_array().into_iter().flatten() {
                    let new = change["text"].as_str().unwrap_or_default();
                    match change.get("range") {
                        Some(range) if range.is_object() => {
                            let lines = Lines::new(&text.as_str().into());
                            let at = |end: &str| lines.offset(range[end]["line"].as_u64().unwrap_or(0) as usize, range[end]["character"].as_u64().unwrap_or(0) as usize);
                            let (from, to) = (at("start"), at("end"));
                            text.replace_range(from..to.max(from), new);
                        }
                        _ => text = new.to_string(),
                    }
                }
                file.text = text.as_str().into();
                let _ = file.asks.send(Ask::Edit { text, version: params["textDocument"]["version"].clone() });
                // After the edit is in the inbox: whoever sees the flag finds it there.
                file.stop.store(true, Ordering::Relaxed);
            }
            ("textDocument/didClose", _) => {
                if let Some(file) = open.remove(&uri) {
                    file.close();
                    client.notify("textDocument/publishDiagnostics", json!({ "uri": uri, "diagnostics": [] }));
                }
            }
            ("$/cancelRequest", _) => {
                for file in open.values() {
                    let _ = file.asks.send(Ask::Cancel { id: params["id"].clone() });
                }
            }
            (_, Some(id)) => {
                let position = &params["position"];
                let (line, column) = (position["line"].as_u64().unwrap_or(0) as usize, position["character"].as_u64().unwrap_or(0) as usize);
                let at = |what: What| Ask::At { id: id.clone(), what, line, column };
                let ask = match method {
                    "$/lean/plainGoal" => at(What::Goal),
                    "textDocument/hover" => at(What::Hover),
                    "textDocument/definition" => at(What::Definition),
                    "textDocument/completion" => at(What::Completion),
                    "textDocument/documentSymbol" => Ask::Symbols { id: id.clone() },
                    "textDocument/waitForDiagnostics" => Ask::Wait { id: id.clone() },
                    _ => {
                        client.refuse(&id, -32601, &format!("no method `{method}`"));
                        continue;
                    }
                };
                // `waitForDiagnostics` names the file by its URI alone.
                let file = open.get(&uri).or_else(|| params["uri"].as_str().and_then(|u| open.get(u)));
                match file {
                    Some(file) if file.asks.send(ask).is_ok() => {}
                    Some(_) => client.refuse(&id, -32603, "the file's thread is gone"),
                    None => client.refuse(&id, -32602, "the file is not open"),
                }
            }
            _ => {}
        }
    }
    for (_, file) in open {
        file.close();
    }
}

impl Open {
    fn close(self) {
        let _ = self.asks.send(Ask::Close);
        self.stop.store(true, Ordering::Relaxed);
        let _ = self.thread.join();
    }
}

/// The thread of a file.
fn file(settings: &Settings, client: &Client, uri: &str, inbox: &Receiver<Ask>, itself: &Sender<Ask>, stop: &Arc<AtomicBool>) {
    let module = settings.module(&path_of(uri));
    let loaded = Loaded::open(&settings.pack);
    let mut file = match loaded {
        Ok(loaded) => File { client, uri, document: Document::new(loaded, &module, settings.options(&module)), lines: Lines::new(&"".into()), version: Value::Null, sources: Sources::new(settings.sources.clone()), names: None, sent: Instant::now(), settled: HashMap::new(), asked: None },
        Err(message) => {
            // Without an environment there is nothing to say of the file but that.
            while let Ok(ask) = inbox.recv() {
                match ask {
                    Ask::Edit { version, .. } => client.notify(
                        "textDocument/publishDiagnostics",
                        json!({ "uri": uri, "version": version, "diagnostics": [{ "range": { "start": { "line": 0, "character": 0 }, "end": { "line": 0, "character": 1 } }, "severity": 1, "source": "shomei", "message": message }] }),
                    ),
                    Ask::At { id, .. } | Ask::Symbols { id } | Ask::Wait { id } => client.answer(&id, Value::Null),
                    Ask::Cancel { .. } | Ask::Settled(_) => {}
                    Ask::Close => return,
                }
            }
            return;
        }
    };
    let mut host: Option<Sender<settle::Question>> = None;
    let (mut waiting, mut done): (Vec<Ask>, bool) = (Vec::new(), true);
    loop {
        // Everything asked so far, then one command more.
        let ask = if done && waiting.is_empty() { inbox.recv().map_err(|_| TryRecvError::Disconnected) } else { inbox.try_recv() };
        match ask {
            Ok(Ask::Edit { text, version }) => {
                file.edit(&text, version);
                done = false;
                continue;
            }
            Ok(Ask::Cancel { id }) => {
                waiting.retain(|ask| {
                    let (Ask::At { id: asked, .. } | Ask::Wait { id: asked } | Ask::Symbols { id: asked }) = ask else { return true };
                    if *asked == id {
                        client.refuse(&id, -32800, "cancelled");
                    }
                    *asked != id
                });
                continue;
            }
            Ok(Ask::Settled(settled)) => {
                file.settled.extend(settled);
                file.publish(done);
                continue;
            }
            Ok(Ask::Close) => return,
            Ok(ask) => {
                waiting.push(ask);
                continue;
            }
            Err(TryRecvError::Disconnected) => return,
            Err(TryRecvError::Empty) => {}
        }
        let mut later = Vec::new();
        for ask in std::mem::take(&mut waiting) {
            if done || file.can_answer(&ask) { file.answer(&ask) } else { later.push(ask) }
        }
        waiting = later;
        if done {
            continue;
        }
        stop.store(false, Ordering::Relaxed);
        match file.document.advance(stop) {
            Advance::Finished => {
                done = true;
                file.publish(true);
                if let (Some(with), Some(workspace)) = (&settings.host, &settings.workspace)
                    && let Some(question) = file.question()
                {
                    let host = host.get_or_insert_with(|| {
                        let itself = itself.clone();
                        settle::begin(&settings.pack, with.clone(), workspace.clone(), move |settled| {
                            let _ = itself.send(Ask::Settled(settled));
                        })
                    });
                    let _ = host.send(question);
                }
            }
            Advance::Going if file.sent.elapsed() > EVERY => file.publish(false),
            Advance::Going | Advance::Stopped => {}
        }
    }
}

struct File<'a> {
    client: &'a Client,
    uri: &'a str,
    document: Document,
    lines: Lines,
    version: Value,
    sources: Sources,
    /// The names of the environment, once something was completed.
    names: Option<Vec<String>>,
    sent: Instant,
    /// What the host made of commands, by the text to their end.
    settled: HashMap<settle::Key, settle::Settled>,
    /// The body of the question asked last.
    asked: Option<String>,
}

impl File<'_> {
    fn edit(&mut self, text: &str, version: Value) {
        self.document.edit(text);
        self.lines = Lines::new(self.document.text());
        self.version = version;
        if !self.document.has_state() {
            self.names = None;
        }
    }

    /// Whether the commands the question is about are done.
    fn can_answer(&self, ask: &Ask) -> bool {
        match ask {
            Ask::At { what: What::Completion, .. } | Ask::Symbols { .. } => true,
            Ask::At { line, column, .. } => self.document.command_at(self.lines.offset(*line, *column)).is_none_or(|i| i < self.document.progress().1),
            _ => false,
        }
    }

    fn answer(&mut self, ask: &Ask) {
        let (id, result) = match ask {
            Ask::At { id, what, line, column } => {
                let at = self.lines.offset(*line, *column);
                let result = match what {
                    What::Goal => self.goal(at),
                    What::Hover => self.hover(at),
                    What::Definition => self.definition(at),
                    What::Completion => self.completion(at),
                };
                (id, result)
            }
            Ask::Symbols { id } => (id, self.symbols()),
            Ask::Wait { id } => (id, json!({})),
            Ask::Edit { .. } | Ask::Cancel { .. } | Ask::Settled(_) | Ask::Close => return,
        };
        self.client.answer(id, result);
    }

    /// What the host is to be asked now, when it was not.
    fn question(&mut self) -> Option<settle::Question> {
        let question = self.document.question(|key| self.settled.contains_key(key))?;
        if self.asked.as_ref() == Some(&question.body) {
            return None;
        }
        self.asked = Some(question.body.clone());
        Some(question)
    }

    /// The report with what the host and the kernel made of it, when that is known.
    fn with_host(&self, report: Report) -> Vec<Report> {
        if report.code != Some("unsupported") {
            return vec![report];
        }
        let Some(settled) = self.document.key_at(report.range.start).and_then(|key| self.settled.get(&key)) else { return vec![report] };
        let why = report.message.strip_prefix("not checked: ").unwrap_or(&report.message).to_string();
        let said = settled.messages.join("\n");
        let (weight, message) = match settled.status {
            Status::Checked => (Weight::Information, format!("checked by way of the host: the kernel accepts what it made ({why})")),
            Status::Incomplete => (Weight::Warning, format!("made by the host, and it depends on `sorry` ({why})")),
            // The host's errors stand where they are.
            Status::Failed if !settled.lines.is_empty() => {
                let first = self.lines.position(report.range.start).0;
                let place = |line: usize| self.lines.offset(first + line, 0)..self.lines.offset(first + line, usize::MAX);
                return settled.messages.iter().zip(&settled.lines).map(|(message, &line)| Report { weight: Weight::Error, range: place(line), message: format!("the host: {message}"), code: Some("fallback") }).collect();
            }
            Status::Failed => (Weight::Error, said),
            _ => return vec![Report { message: format!("{}; {said}", report.message), ..report }],
        };
        vec![Report { weight, message, code: Some("fallback"), ..report }]
    }

    fn publish(&mut self, done: bool) {
        self.sent = Instant::now();
        let diagnostics: Vec<Value> = self.document.reports().into_iter().flat_map(|r| self.with_host(r)).map(|r| self.diagnostic(&r)).collect();
        self.client.notify("textDocument/publishDiagnostics", json!({ "uri": self.uri, "version": self.version, "diagnostics": diagnostics }));
        let processing = match done {
            true => json!([]),
            false => json!([{ "range": self.lines.json(&(self.document.done_to()..self.document.text().len())), "kind": 1 }]),
        };
        self.client.notify("$/lean/fileProgress", json!({ "textDocument": { "uri": self.uri, "version": self.version }, "processing": processing }));
    }

    fn diagnostic(&self, report: &Report) -> Value {
        let severity = match report.weight {
            Weight::Error => 1,
            Weight::Warning => 2,
            Weight::Information => 3,
        };
        json!({ "range": self.lines.json(&report.range), "severity": severity, "source": "shomei", "code": report.code, "message": report.message })
    }

    fn goal(&mut self, at: usize) -> Value {
        match self.document.goals_at(at) {
            Ok(None) => Value::Null,
            Ok(Some(goals)) => {
                let goals: Vec<String> = goals.iter().map(|g| g.text()).collect();
                let rendered = if goals.is_empty() { "no goals".to_string() } else { goals.iter().map(|g| format!("```lean\n{g}\n```")).collect::<Vec<_>>().join("\n---\n") };
                json!({ "rendered": rendered, "goals": goals })
            }
            Err(why) => json!({ "rendered": why, "goals": [] }),
        }
    }

    /// Where the constant `name` is declared: the file (none: this one), the lines of its text, the place, and
    /// whether it is the constant's own.
    fn declared(&mut self, name: &str) -> Option<(Option<PathBuf>, Arc<str>, source::Place, bool)> {
        let text = self.document.text().clone();
        let own = source::Source { path: PathBuf::new(), text: text.clone(), places: source::places(&text) };
        let here = own.find(name).map(|(place, exact)| (place.clone(), exact));
        if let Some((place, true)) = &here {
            return Some((None, text, place.clone(), true));
        }
        if let Some(module) = self.document.module_of(name)
            && let Some(source) = self.sources.module(&module)
        {
            let found = source.find(name).map(|(place, exact)| (place.clone(), exact));
            // One that no name in the source stands for: the module.
            let (place, exact) = found.unwrap_or((source::Place { range: 0..0, doc: None }, false));
            return Some((Some(source.path.clone()), source.text.clone(), place, exact));
        }
        here.map(|(place, exact)| (None, text, place, exact))
    }

    fn hover(&mut self, at: usize) -> Value {
        let Some(hover) = self.document.hover_at(at) else { return Value::Null };
        let mut text = format!("```lean\n{} : {}\n```", hover.name, hover.ty);
        if hover.constant {
            if let Some((_, _, source::Place { doc: Some(doc), .. }, true)) = self.declared(&hover.name) {
                text.push_str(&format!("\n***\n{doc}"));
            }
            if let Some(module) = self.document.module_of(&hover.name) {
                text.push_str(&format!("\n***\n*import {module}*"));
            }
        }
        json!({ "contents": { "kind": "markdown", "value": text }, "range": self.lines.json(&hover.range) })
    }

    fn definition(&mut self, at: usize) -> Value {
        let Some(hover) = self.document.hover_at(at).filter(|h| h.constant) else { return Value::Null };
        let Some((path, text, place, _)) = self.declared(&hover.name) else { return Value::Null };
        let uri = path.map_or_else(|| self.uri.to_string(), |p| uri_of(&p));
        json!([{ "uri": uri, "range": Lines::new(&text).json(&place.range) }])
    }

    fn symbols(&self) -> Value {
        // `SymbolKind`: class 5, method 6, constructor 9, enum 10, function 12, constant 14, struct 23.
        let kind = |word: &str| match word {
            "structure" => 23,
            "class" | "classInductive" => 5,
            "inductive" | "coinductive" => 10,
            "theorem" | "axiom" => 14,
            "instance" => 6,
            _ => 12,
        };
        let of = |s: &Symbol| json!({ "name": s.name, "detail": s.kind, "kind": kind(&s.kind), "range": self.lines.json(&s.range), "selectionRange": self.lines.json(&s.selection) });
        json!(self.document.symbols().iter().map(of).collect::<Vec<_>>())
    }

    /// The constants whose names go on from the word before `at`, by the namespaces open there.
    fn completion(&mut self, at: usize) -> Value {
        let text = self.document.text().clone();
        let word = |c: char| c.is_alphanumeric() || matches!(c, '_' | '\'' | '.' | '!' | '?') || shomei_syntax::chars::is_letter_like(c) || shomei_syntax::chars::is_subscript_alnum(c);
        let start = text[..at].char_indices().rev().take_while(|(_, c)| word(*c)).last().map_or(at, |(i, _)| i);
        let typed = &text[start..at];
        if typed.is_empty() {
            return json!({ "isIncomplete": true, "items": [] });
        }
        let names = self.names.get_or_insert_with(|| self.document.imported_names());
        let own: Vec<String> = self.document.symbols().into_iter().map(|s| s.name).collect();
        let mut items: Vec<String> = Vec::new();
        for ns in self.document.namespaces_at(at) {
            let whole = if ns.is_empty() { typed.to_string() } else { format!("{ns}.{typed}") };
            let from = names.partition_point(|n| n.as_str() < whole.as_str());
            let matching = names[from..].iter().take_while(|n| n.starts_with(&whole)).chain(own.iter().filter(|n| n.starts_with(&whole)));
            for name in matching {
                let short = if ns.is_empty() { name.as_str() } else { &name[ns.len() + 1..] };
                if items.len() < OFFERED && !items.iter().any(|i| i == short) {
                    items.push(short.to_string());
                }
            }
        }
        let range = self.lines.json(&(start..at));
        let items: Vec<Value> = items.iter().enumerate().map(|(i, name)| json!({ "label": name, "kind": 3, "sortText": format!("{i:04}"), "textEdit": { "range": range, "newText": name } })).collect();
        json!({ "isIncomplete": items.len() == OFFERED, "items": items })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn places_are_counted_in_utf16() {
        let lines = Lines::new(&"a𝔸b\nα → β\n".into());
        assert_eq!(lines.offset(0, 3), 5);
        assert_eq!(lines.position(5), (0, 3));
        assert_eq!(lines.offset(1, 4), "a𝔸b\nα → ".len());
        assert_eq!(lines.position(lines.offset(1, 4)), (1, 4));
        assert_eq!(lines.offset(9, 0), lines.text.len());
        assert_eq!(lines.offset(0, 99), 6);
    }

    #[test]
    fn uris_and_paths() {
        let path = Path::new("/tmp/a b/α.lean");
        assert_eq!(path_of(&uri_of(path)), path);
    }
}
