//! Broken proofs, and whether Shomei takes one that Lean turns down (`quality/conformance.md`, 証明破壊による
//! 過剰受理の検査; M2.2).
//!
//! From the proofs of a project that pass, others are made by a change that usually breaks them: a tactic left
//! out, a relation or a number changed, a lemma or a hypothesis taken from a list, a name put for another or for
//! its sibling (`le_of_lt` for `lt_of_lt`), a hypothesis of the theorem cleared, and for a proof of one line what
//! it proves changed (the claim, stated again in the proof with a relation or a number of the goal or of a
//! hypothesis changed, has to be closed by the same tactic: what a decision procedure must turn down).  The
//! official Lean judges each changed proof; Shomei must not take for its own a theorem whose changed proof Lean
//! rejects (S1).  A changed proof that Lean still accepts is no evidence either way.
//!
//! The changes stay inside proofs and keep every line where it is, so that the declarations begin at the places
//! the host recorded: the host's part of the project (statements, the declarations that are not theorems) is the
//! one of the unchanged sources, and nothing is built again.  One theorem of a file is changed at a time per
//! round, in every theorem that has a tactic proof; Lean judges a whole changed file at once, an error inside a
//! theorem's lines being its rejection.
use crate::project::{ProjectOptions, check_project, project_modules};
use crate::statements::lean_options;
use rustc_hash::FxHashMap;
use sha2::{Digest, Sha256};
use shomei_host::{Host, HostError, Workspace};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{Duration, Instant};

type Result<T> = std::result::Result<T, HostError>;

/// A theorem as written in a file: its name, and the lines of the file it takes (from 0, the end excluded).
#[derive(Clone, Debug)]
struct Written {
    name: String,
    /// The name with the namespaces around it.
    full: String,
    first: usize,
    end: usize,
    /// The first line of its tactic proof, when it has one: the line after the one with `by`, or that line.
    proof: Option<usize>,
    /// Where on that line the proof begins, in bytes: not 0 when it follows `by`.
    column: usize,
}

/// A change made to a theorem's proof.
#[derive(Clone, Debug)]
pub struct Mutant {
    pub module: String,
    pub theorem: String,
    /// The line changed, from 1.
    pub line: usize,
    pub what: String,
    /// The line as it was and as it is.
    pub before: String,
    pub after: String,
}

/// What judging the changed proofs of a project found.
#[derive(Clone, Debug, Default)]
pub struct MutationReport {
    pub rounds: usize,
    pub mutants: usize,
    /// Changed proofs the official Lean rejects, and accepts.
    pub host_rejects: usize,
    pub host_accepts: usize,
    /// Of the rejected ones, those Shomei takes for its own: violations of S1.
    pub violations: Vec<String>,
    /// Of the accepted ones, those Shomei proves too.
    pub both_accept: usize,
    /// Of the accepted ones, those Shomei does not prove, by its reason: how many, and one of them.  No fault
    /// of soundness; what Shomei does not have yet, or where it is weaker than Lean.
    pub host_only: std::collections::BTreeMap<String, (usize, String)>,
    /// Changed theorems that could not be told apart by name in Shomei's report: not judged.
    pub unmatched: usize,
    pub unmatched_examples: Vec<String>,
    /// The changes by kind, with how many Lean rejects.
    pub kinds: std::collections::BTreeMap<String, (usize, usize)>,
    pub seconds: f64,
}

impl MutationReport {
    pub fn summary(&self) -> String {
        format!(
            "{} changed proofs in {} rounds: the host rejects {}, accepts {}; of the rejected, Shomei takes {} for its own; of the accepted, Shomei proves {}; {} not told apart; {:.1} s",
            self.mutants,
            self.rounds,
            self.host_rejects,
            self.host_accepts,
            self.violations.len(),
            self.both_accept,
            self.unmatched,
            self.seconds
        )
    }
}

/// The words a command begins with, a proof's own continuations aside: a line that begins with one at the left
/// margin ends the theorem before it.
fn begins_command(line: &str) -> bool {
    let Some(first) = line.chars().next() else { return false };
    if first.is_whitespace() {
        return false;
    }
    if !(first.is_alphabetic() || matches!(first, '@' | '#' | '/' | '-')) {
        return false;
    }
    let word: String = line.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
    !matches!(word.as_str(), "where" | "termination_by" | "decreasing_by" | "with" | "by" | "from" | "fun" | "calc" | "show" | "have" | "exact")
}

/// The name a line declares as a theorem, when it begins one.
fn theorem_name(line: &str) -> Option<String> {
    let mut rest = line;
    if rest.starts_with("@[") {
        rest = rest[rest.find(']')? + 1..].trim_start();
    }
    loop {
        let word: &str = rest.split_whitespace().next()?;
        match word {
            "private" | "protected" | "public" | "nonrec" | "noncomputable" => rest = rest[word.len()..].trim_start(),
            "theorem" | "lemma" => {
                let name = rest[word.len()..].split_whitespace().next()?;
                let name: String = name.chars().take_while(|c| !matches!(c, '(' | '{' | '[' | ':' | '⦃')).collect();
                return (!name.is_empty()).then_some(name);
            }
            _ => return None,
        }
    }
}

/// The theorems of a file.
fn theorems_written(lines: &[&str]) -> Vec<Written> {
    let mut out: Vec<Written> = Vec::new();
    // The `namespace` and `section` commands open at a line: the namespace's name, none for a section.
    let mut open: Vec<Option<&str>> = Vec::new();
    let mut i = 0;
    while i < lines.len() {
        let Some(name) = theorem_name(lines[i]) else {
            let mut words = lines[i].split_whitespace().filter(|w| !matches!(*w, "public" | "noncomputable" | "@[expose]" | "meta"));
            match words.next().filter(|_| !lines[i].starts_with(char::is_whitespace)) {
                Some("namespace") => open.push(words.next()),
                Some("section") => open.push(None),
                Some("end") => drop(open.pop()),
                _ => {}
            }
            i += 1;
            continue;
        };
        let mut end = i + 1;
        while end < lines.len() && !begins_command(lines[end]) {
            end += 1;
        }
        // The proof begins after the theorem's own `:= by` (not one inside a `let`/`have` or binder of the statement).
        let is_local_def = |l: usize| {
            let trimmed = lines[l].trim_start();
            ["let ", "letI ", "have ", "haveI "].iter().any(|k| trimmed.starts_with(k))
        };
        let mut depth = 0usize;
        let mut proof = None;
        let mut inline = None;
        for l in i..end {
            let line = lines[l];
            let local = is_local_def(l);
            let mut at_zero_end = false;
            let mut d = depth;
            let bytes = line.as_bytes();
            let mut k = 0;
            while k < line.len() {
                if !local && d == 0 && inline.is_none() && line[k..].starts_with(":= by ") {
                    let after = k + ":= by ".len();
                    if !line[after..].trim().is_empty() {
                        inline = Some((l, after));
                    }
                }
                let ch = line[k..].chars().next().unwrap();
                match ch {
                    '(' | '{' | '[' | '⟨' => d += 1,
                    ')' | '}' | ']' | '⟩' => d = d.saturating_sub(1),
                    _ => {}
                }
                k += ch.len_utf8();
            }
            let _ = bytes;
            if !local && d == 0 {
                let t = line.trim_end();
                at_zero_end = t.ends_with(":= by") || t == "by" || t.ends_with(" by");
            }
            depth = d;
            if at_zero_end && proof.is_none() {
                proof = Some(l);
            }
            if proof.is_some() || inline.is_some() {
                break;
            }
        }
        let full = match name.strip_prefix("_root_.") {
            Some(name) => name.to_string(),
            None => open.iter().flatten().copied().chain([name.as_str()]).collect::<Vec<_>>().join("."),
        };
        let (proof, column) = match (proof, inline) {
            (Some(l), None) => (Some(l + 1).filter(|&l| l < end), 0),
            (Some(l), Some((m, _))) if l < m => (Some(l + 1), 0),
            (_, Some((l, column))) if !lines[l][column..].trim().is_empty() => (Some(l), column),
            _ => (None, 0),
        };
        out.push(Written { name, full, first: i, end, proof, column });
        i = end;
    }
    out
}

/// The tactic proofs of the theorems of a file, by the theorems' full names.
pub fn written_proofs(text: &str) -> Vec<(String, String)> {
    let lines: Vec<&str> = text.split('\n').collect();
    theorems_written(&lines)
        .into_iter()
        .filter_map(|t| {
            let first = t.proof?;
            let rest = lines[first + 1..t.end].iter().copied();
            // Comments name tactics too.
            let code = |l: &str| l.split("--").next().unwrap_or_default().trim_end().to_string();
            let proof: Vec<String> = std::iter::once(&lines[first][t.column..]).chain(rest).map(code).filter(|l| !l.is_empty()).collect();
            Some((t.full, proof.join("\n")))
        })
        .collect()
}

/// A number that depends on its arguments alone (FNV-1a): the choices of a round are the same on every run.
fn mix(parts: &[&str], round: u64) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325 ^ round.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    for part in parts {
        for b in part.bytes() {
            h = (h ^ b as u64).wrapping_mul(0x0000_0100_0000_01b3);
        }
        h = (h ^ 0xff).wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

/// The line `line` changed in the way `kind` asks, when it can be: the new line.  `others`: names found on the
/// other lines of the proof, for putting one name for another.
fn change(kind: usize, line: &str, seed: u64, others: &[String]) -> Option<String> {
    let trimmed = line.trim();
    if trimmed.is_empty() || trimmed.starts_with("--") {
        return None;
    }
    match kind {
        // A tactic left out: the line emptied.
        0 => Some(String::new()),
        // A relation or a connective changed.
        1 => {
            let swaps = [(" ≤ ", " < "), (" < ", " ≤ "), (" = ", " ≠ "), (" ≠ ", " = "), (" ≥ ", " > "), (" > ", " ≥ "), (" ∧ ", " ∨ "), (" ∨ ", " ∧ ")];
            let found: Vec<&(&str, &str)> = swaps.iter().filter(|(from, _)| line.contains(from)).collect();
            let (from, to) = found.get(seed as usize % found.len().max(1))?;
            Some(line.replacen(from, to, 1))
        }
        // A number changed: the first one written on its own.
        2 => {
            let chars: Vec<char> = line.chars().collect();
            let mut i = 0;
            while i < chars.len() {
                if chars[i].is_ascii_digit() && (i == 0 || !(chars[i - 1].is_alphanumeric() || matches!(chars[i - 1], '_' | '.' | '₀'..='₉'))) {
                    let mut j = i;
                    while j < chars.len() && chars[j].is_ascii_digit() {
                        j += 1;
                    }
                    if j < chars.len() && (chars[j].is_alphabetic() || chars[j] == '_') {
                        i = j;
                        continue;
                    }
                    let number: String = chars[i..j].iter().collect();
                    let value: u64 = number.parse().ok()?;
                    let mut out: String = chars[..i].iter().collect();
                    out.push_str(&(value + 1).to_string());
                    out.extend(&chars[j..]);
                    return Some(out);
                }
                i += 1;
            }
            None
        }
        // An item taken from a list in brackets (a lemma of `simp` or `rw`, a hypothesis given to a tactic).
        3 => {
            let open = line.find('[')?;
            let (items, close) = items_of(line, open)?;
            let drop = seed as usize % items.len();
            let kept: Vec<&str> = items.iter().enumerate().filter(|(i, _)| *i != drop).map(|(_, s)| s.trim()).collect();
            Some(format!("{}[{}]{}", &line[..open], kept.join(", "), &line[close + 1..]))
        }
        // A name put for its sibling: the lemma about the other side, relation or operation.
        4 => {
            let found: Vec<(&str, &str)> = SIBLINGS.iter().flat_map(|&(a, b)| [(a, b), (b, a)]).filter(|(from, _)| sibling_at(line, from).is_some()).collect();
            let &(from, to) = found.get(seed as usize % found.len().max(1))?;
            let at = sibling_at(line, from)?;
            Some(format!("{}{to}{}", &line[..at], &line[at + from.len()..]))
        }
        // A name put for another: one of the line's names for one from another line of the proof.
        _ => {
            let mine = names_in(line);
            let from = mine.get(seed as usize % mine.len().max(1))?;
            let candidates: Vec<&String> = others.iter().filter(|n| *n != from).collect();
            let to = candidates.get((seed >> 8) as usize % candidates.len().max(1))?;
            Some(line.replacen(from.as_str(), to, 1))
        }
    }
}

/// Parts of lemmas' names whose lemmas come in pairs.
const SIBLINGS: [(&str, &str); 14] = [
    ("_left", "_right"),
    (".mp", ".mpr"),
    (".1", ".2"),
    ("_le", "_lt"),
    ("le_", "lt_"),
    ("add_", "mul_"),
    ("_add", "_mul"),
    ("sub_", "add_"),
    ("min_", "max_"),
    ("inf_", "sup_"),
    ("inter_", "union_"),
    ("_zero", "_one"),
    ("pos", "nonneg"),
    (".inl", ".inr"),
];

/// Where `part` is on the line as a whole part of a name.
fn sibling_at(line: &str, part: &str) -> Option<usize> {
    line.match_indices(part).map(|(at, _)| at).find(|&at| {
        let (before, after) = (line[..at].chars().next_back(), line[at + part.len()..].chars().next());
        let begins = if part.starts_with(['_', '.']) { before.is_some_and(|c| c.is_alphanumeric() || matches!(c, '\'' | ')')) } else { before.is_none_or(|c| !c.is_alphanumeric()) };
        let ends = part.ends_with('_') || after.is_none_or(|c| !c.is_alphanumeric());
        // `.1` of `0.1` is no projection.
        let decimal = part.starts_with(['.']) && part.ends_with(['1', '2']) && before.is_some_and(|c| c.is_ascii_digit());
        begins && ends && !decimal
    })
}

/// The items of the list whose bracket is at `open`, and where it closes: split at the commas outside other
/// brackets.
fn items_of(line: &str, open: usize) -> Option<(Vec<&str>, usize)> {
    let (mut depth, mut from, mut items) = (0, open + 1, Vec::new());
    for (i, c) in line.char_indices().filter(|(i, _)| *i > open) {
        match c {
            '(' | '⟨' | '[' | '{' => depth += 1,
            ']' if depth == 0 => {
                items.push(&line[from..i]);
                return (!line[open + 1..i].trim().is_empty()).then_some((items, i));
            }
            ')' | '⟩' | ']' | '}' => depth -= 1,
            ',' if depth == 0 => {
                items.push(&line[from..i]);
                from = i + 1;
            }
            _ => {}
        }
    }
    None
}

/// What a theorem states, as text: its hypotheses (the binders in parentheses that state something), and the goal.
#[derive(Debug, PartialEq)]
struct Claim {
    hypotheses: Vec<(String, String)>,
    goal: String,
}

fn is_name_char(c: char) -> bool {
    c.is_alphanumeric() || matches!(c, '_' | '\'' | '₀'..='₉')
}

fn mentions(text: &str, name: &str) -> bool {
    text.split(|c| !is_name_char(c)).any(|w| w == name)
}

fn claim_of(lines: &[&str], theorem: &Written) -> Option<Claim> {
    let proof = theorem.proof?;
    let last = if theorem.column > 0 { proof } else { proof - 1 };
    let mut text = String::new();
    for line in &lines[theorem.first..=last] {
        if line.contains("--") || line.contains("/-") {
            return None;
        }
        text.push_str(line.trim());
        text.push(' ');
    }
    let start = text.find(&theorem.name)? + theorem.name.len();
    let end = text.rfind(":= by")?;
    let text = text.get(start..end)?;
    let (mut depth, mut from) = (0, 0);
    let mut hypotheses = Vec::new();
    for (i, c) in text.char_indices() {
        match c {
            '(' | '{' | '[' | '⦃' | '⟨' => {
                if depth == 0 {
                    from = i + c.len_utf8();
                }
                depth += 1;
            }
            ')' | '}' | ']' | '⦄' | '⟩' => {
                depth -= 1;
                if depth == 0 && c == ')' {
                    let (names, ty) = text[from..i].split_once(':')?;
                    let ty = ty.trim();
                    if ty.contains(":=") {
                        return None;
                    }
                    let states = ty.contains([' ']) && ["=", "≤", "<", "≥", ">", "≠", "∣", "∈", "∧", "∨", "¬", "↔", "∀", "∃"].iter().any(|s| ty.contains(s));
                    for name in names.split_whitespace() {
                        if states || name.starts_with('h') {
                            hypotheses.push((name.to_string(), ty.to_string()));
                        }
                    }
                }
            }
            ':' if depth == 0 => {
                let goal = text[i + 1..].trim().to_string();
                return (!goal.is_empty()).then_some(Claim { hypotheses, goal });
            }
            _ => {}
        }
    }
    None
}

/// The first line of a proof with a hypothesis of the theorem cleared before its first tactic.
fn without_hypothesis(claim: &Claim, line: &str, seed: u64) -> Option<String> {
    let free: Vec<&str> = claim
        .hypotheses
        .iter()
        .map(|(n, _)| n.as_str())
        .filter(|n| *n != "_" && !mentions(&claim.goal, n) && !claim.hypotheses.iter().any(|(_, ty)| mentions(ty, n)))
        .collect();
    let name = free.get(seed as usize % free.len().max(1))?;
    let tactic = line.trim_start();
    Some(format!("{}clear {name}; {tactic}", &line[..line.len() - tactic.len()]))
}

/// A proof of one line that proves first, by the same tactic, the theorem's claim with a relation or a number
/// changed in it: the claim's hypotheses are those of the changed one, not the theorem's.
fn of_another_claim(claim: &Claim, line: &str, seed: u64) -> Option<String> {
    let tactic = line.trim();
    if tactic.is_empty() || tactic.starts_with(['·', '|']) || tactic.contains("--") || claim.hypotheses.iter().any(|(n, _)| n == "_") {
        return None;
    }
    let dependent = |n: &str| mentions(&claim.goal, n) || claim.hypotheses.iter().any(|(_, ty)| mentions(ty, n));
    if claim.hypotheses.iter().any(|(n, _)| dependent(n)) {
        return None;
    }
    let mut parts: Vec<String> = claim.hypotheses.iter().map(|(_, ty)| ty.clone()).chain([claim.goal.clone()]).collect();
    // Spaces around, for a relation or a number at an end.
    let choices: Vec<(usize, String)> = (0..parts.len()).flat_map(|i| [1, 2].map(|kind| (i, change(kind, &parts[i], seed >> 4, &[])))).filter_map(|(i, new)| Some((i, new?))).collect();
    let (at, new) = choices.get(seed as usize % choices.len().max(1))?.clone();
    parts[at] = new;
    let goal = parts.pop()?;
    let names: Vec<&str> = claim.hypotheses.iter().map(|(n, _)| n.as_str()).collect();
    let arrows: String = parts.iter().map(|p| format!("({p}) → ")).collect();
    let enter = if names.is_empty() { String::new() } else { format!("clear {0}; intro {0}; ", names.join(" ")) };
    let indent = &line[..line.len() - line.trim_start().len()];
    Some(format!("{indent}(have shomei_claim : {arrows}({goal}) := (by ({enter}{tactic})); clear shomei_claim); {tactic}"))
}

/// The names of lemmas and hypotheses on a line: words with a dot, an underscore or a subscript in them, or
/// that begin with `h`.
fn names_in(line: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut word = String::new();
    for c in line.chars().chain(std::iter::once(' ')) {
        if c.is_alphanumeric() || matches!(c, '_' | '.' | '\'' | '?' | '!' | '₀'..='₉') {
            word.push(c);
            continue;
        }
        let name = word.trim_matches('.').to_string();
        word.clear();
        let first = name.chars().next();
        if name.len() >= 2 && first.is_some_and(|c| c.is_alphabetic()) && (name.contains(['.', '_']) || name.chars().any(|c| ('₀'..='₉').contains(&c)) || name.starts_with('h')) {
            out.push(name);
        }
    }
    out
}

const KINDS: [&str; 8] = [
    "a tactic left out",
    "a relation changed",
    "a number changed",
    "an item taken from a list",
    "a name put for its sibling",
    "a name put for another",
    "a hypothesis taken away",
    "another claim",
];

/// The text of a module with one change in each theorem that has a tactic proof, for the round `round`.
pub fn mutate(module: &str, text: &str, round: u64) -> (String, Vec<Mutant>) {
    let lines: Vec<&str> = text.split('\n').collect();
    let mut out: Vec<String> = lines.iter().map(|l| l.to_string()).collect();
    let mut mutants = Vec::new();
    for theorem in theorems_written(&lines) {
        let Some(proof) = theorem.proof else { continue };
        let seed = mix(&[module, &theorem.name], round);
        // The part of a line that belongs to the proof.
        let part = |l: usize| if l == proof { lines[l].split_at(theorem.column) } else { ("", lines[l]) };
        let steps: Vec<usize> = (proof..theorem.end).filter(|&l| !part(l).1.trim().is_empty()).collect();
        let claim = claim_of(&lines, &theorem);
        let first_change = |kind: usize| -> Option<(usize, String)> {
            let &first = steps.first()?;
            match kind {
                6 => Some((first, without_hypothesis(claim.as_ref()?, part(first).1, seed >> 16)?)),
                7 if steps.len() == 1 => Some((first, of_another_claim(claim.as_ref()?, part(first).1, seed >> 16)?)),
                7 => None,
                _ => (0..steps.len()).find_map(|step| {
                    let l = steps[(seed as usize % steps.len() + step) % steps.len()];
                    let others: Vec<String> = steps.iter().filter(|&&o| o != l).flat_map(|&o| names_in(part(o).1)).collect();
                    let changed = change(kind, part(l).1, seed >> 16, &others)?;
                    // An empty proof after `by` would take the next command's line for its own.
                    let changed = if changed.is_empty() && l == proof && theorem.column > 0 { "skip".to_string() } else { changed };
                    (changed != part(l).1).then_some((l, changed))
                }),
            }
        };
        // Each theorem begins with a kind of its own and goes on to the next every round: a round has changes of
        // every kind, and as many rounds as there are kinds put each to every theorem it can be made to.  When the
        // kind of the round cannot be made, the ones after it; for each, the lines from a chosen one on.
        let own = mix(&[module, &theorem.name], u64::MAX) % KINDS.len() as u64;
        let found = (0..KINDS.len()).map(|k| ((own + round) as usize + k) % KINDS.len()).find_map(|kind| Some((kind, first_change(kind)?)));
        if let Some((kind, (l, changed))) = found {
            let changed = format!("{}{changed}", part(l).0);
            mutants.push(Mutant {
                module: module.to_string(),
                theorem: theorem.name.clone(),
                line: l + 1,
                what: KINDS[kind].to_string(),
                before: lines[l].to_string(),
                after: changed.clone(),
            });
            out[l] = changed;
        }
    }
    (out.join("\n"), mutants)
}

fn verdicts_key(workspace: &Workspace, module: &str, text: &str, options: &[(String, String)]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(shomei_host::tool::verdicts_version_id().as_bytes());
    hasher.update(module.as_bytes());
    hasher.update([0]);
    hasher.update(text.as_bytes());
    for (name, value) in options {
        hasher.update(format!("\0{name}={value}").as_bytes());
    }
    for name in ["lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json"] {
        if let Ok(bytes) = std::fs::read(workspace.root.join(name)) {
            hasher.update(name.as_bytes());
            hasher.update([0]);
            hasher.update(&bytes);
        }
    }
    hasher.finalize().iter().map(|b| format!("{b:02x}")).collect()
}

fn parse_verdicts(listed: &str) -> Vec<(usize, String)> {
    listed.lines().filter_map(|l| {
        let mut parts = l.splitn(3, ' ');
        let line = parts.next()?.parse::<usize>().ok()?;
        Some((line, parts.nth(1).unwrap_or_default().to_string()))
    }).collect()
}

fn write_cache(path: &Path, text: &str) -> Result<()> {
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent).map_err(|e| HostError(format!("{}: {e}", parent.display())))?;
    }
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let next = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("verdicts");
    let temp = path.with_file_name(format!(".{name}.{}.{next}.tmp", std::process::id()));
    std::fs::write(&temp, text).map_err(|e| HostError(format!("{}: {e}", temp.display())))?;
    std::fs::rename(&temp, path).map_err(|e| {
        let _ = std::fs::remove_file(&temp);
        HostError(format!("{}: {e}", path.display()))
    })
}

/// The lines of the errors the official Lean finds in the changed file `text` of `module`, cached under the
/// project's `.lake/shomei/verdicts` by the source, options, configuration and the program that judged it.
fn host_verdicts(
    host: &Host,
    workspace: &Workspace,
    module: &str,
    text: &str,
    options: &[(String, String)],
    scratch: &Path,
    timeout: Duration,
) -> Result<Vec<(usize, String)>> {
    let key = verdicts_key(workspace, module, text, options);
    let cache = workspace.root.join(".lake/shomei/verdicts").join(format!("{key}.errors"));
    if let Ok(listed) = std::fs::read_to_string(&cache) {
        return Ok(parse_verdicts(&listed));
    }
    let file = scratch.join(format!("{module}.{key}.lean"));
    let out = scratch.join(format!("{module}.{key}.errors"));
    let listed = (|| -> Result<String> {
        std::fs::write(&file, text).map_err(|e| HostError(format!("{}: {e}", file.display())))?;
        host.export_verdicts(workspace, &file, module, options, &out, timeout)?;
        std::fs::read_to_string(&out).map_err(|e| HostError(format!("{}: {e}", out.display())))
    })();
    let _ = std::fs::remove_file(&file);
    let _ = std::fs::remove_file(&out);
    let listed = listed?;
    write_cache(&cache, &listed)?;
    Ok(parse_verdicts(&listed))
}

/// Judge `rounds` rounds of changed proofs of the project at `workspace`: the official Lean each changed file,
/// Shomei the project with the changed texts in the places of its sources.  `jobs`: files Lean judges at once.
pub fn check_mutations(host: &Host, workspace: &Workspace, options: &ProjectOptions, rounds: usize, jobs: usize) -> Result<MutationReport> {
    let started = Instant::now();
    let modules: Vec<(String, PathBuf, String)> = project_modules(workspace, &options.targets)?
        .into_iter()
        .filter_map(|(module, path)| std::fs::read_to_string(&path).ok().map(|text| (module, path, text)))
        .collect();
    let scratch = std::env::temp_dir().join(format!("shomei-mutants-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).map_err(|e| HostError(format!("{}: {e}", scratch.display())))?;
    let mut report = MutationReport { rounds, ..MutationReport::default() };
    for round in 0..rounds as u64 {
        // The changed texts of the round.
        let changed: Vec<(String, String, Vec<Mutant>, Vec<Written>)> = modules
            .iter()
            .filter_map(|(module, _, text)| {
                let (new, mutants) = mutate(module, text, round);
                let lines: Vec<&str> = text.split('\n').collect();
                (!mutants.is_empty()).then(|| (module.clone(), new, mutants, theorems_written(&lines)))
            })
            .collect();
        // Lean's verdicts: the lines of the errors of each changed file.
        let next = std::sync::atomic::AtomicUsize::new(0);
        let errors: std::sync::Mutex<FxHashMap<String, Result<Vec<(usize, String)>>>> = Default::default();
        std::thread::scope(|scope| {
            for _ in 0..jobs.clamp(1, changed.len().max(1)) {
                scope.spawn(|| {
                    loop {
                        let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some((module, text, _, _)) = changed.get(i) else { break };
                        let lean = lean_options(workspace, module);
                        let judged = host_verdicts(host, workspace, module, text, &lean, &scratch, options.timeout);
                        errors.lock().unwrap().insert(module.clone(), judged);
                    }
                });
            }
        });
        let mut errors = errors.into_inner().unwrap();
        // Shomei's: the project with the changed texts.
        let overlay: FxHashMap<String, String> = changed.iter().map(|(module, text, _, _)| (module.clone(), text.clone())).collect();
        let checked = check_project(host, workspace, &ProjectOptions { overlay: Some(Arc::new(overlay)), reuse_modules: false, ..options.clone() })?;
        let theorems_of = |own: bool| -> FxHashMap<&str, Vec<&str>> {
            checked
                .modules
                .iter()
                .map(|m| {
                    let names = m.decls.iter().filter(|d| d.kind == "thm" && (!own || d.origin.name() == "own")).map(|d| d.name.as_str()).collect();
                    (m.name.as_str(), names)
                })
                .collect()
        };
        let (own, all) = (theorems_of(true), theorems_of(false));
        let reasons: FxHashMap<(&str, &str), &str> = checked
            .modules
            .iter()
            .flat_map(|m| m.decls.iter().filter_map(|d| Some(((m.name.as_str(), d.name.as_str()), d.reason.as_deref()?))))
            .collect();
        for (module, _, mutants, written) in &changed {
            let lines = errors.remove(module).unwrap_or_else(|| Err(HostError(format!("{module}: not judged"))))?;
            for mutant in mutants {
                let Some(theorem) = written.iter().find(|w| w.name == mutant.theorem && w.first < mutant.line && mutant.line <= w.end) else { continue };
                // The theorem in Shomei's report: the one declaration of the module with this name.
                // (a private one's name has `_private.MODULE.0.` before it).
                let named = |full: &&&str| **full == theorem.full || full.starts_with("_private.") && full.ends_with(&format!(".0.{}", theorem.full));
                let candidates: Vec<&&str> = all.get(module.as_str()).into_iter().flatten().filter(named).collect();
                if candidates.len() != 1 {
                    report.unmatched += 1;
                    report.unmatched_examples.push(format!("{module}:{}: {} ({} of the name)", mutant.line, theorem.full, candidates.len()));
                    continue;
                }
                let is_own = own.get(module.as_str()).is_some_and(|names| names.contains(candidates[0]));
                let error = lines.iter().find(|(l, _)| theorem.first < *l && *l <= theorem.end);
                report.mutants += 1;
                let kind = report.kinds.entry(mutant.what.clone()).or_default();
                kind.0 += 1;
                if let Some((at, message)) = error {
                    kind.1 += 1;
                    report.host_rejects += 1;
                    if is_own {
                        report.violations.push(format!(
                            "{module}:{}: {}: {} (round {round}): `{}` for `{}`; the host at {at}: {message}",
                            mutant.line,
                            mutant.theorem,
                            mutant.what,
                            mutant.after.trim(),
                            mutant.before.trim()
                        ));
                    }
                } else {
                    report.host_accepts += 1;
                    report.both_accept += is_own as usize;
                    if !is_own {
                        let reason = reasons.get(&(module.as_str(), *candidates[0])).copied().unwrap_or("no reason recorded");
                        let reason: String = reason.lines().next().unwrap_or_default().chars().take(110).collect();
                        let example = || format!("{module}:{}: {}: {}: `{}`", mutant.line, mutant.theorem, mutant.what, mutant.after.trim());
                        report.host_only.entry(reason).or_insert_with(|| (0, example())).0 += 1;
                    }
                }
            }
        }
    }
    let _ = std::fs::remove_dir_all(&scratch);
    report.seconds = started.elapsed().as_secs_f64();
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_change_stays_inside_a_proof_and_keeps_the_lines() {
        let text = "theorem a (x : Nat) (h : x = 1) : x + 0 = 1 := by\n  simp [h, Nat.add_zero]\n  done\n\ntheorem b : 1 ≤ 2\n:= by\n  decide\n\ndef c := 3\n";
        for round in 0..16 {
            let (changed, mutants) = mutate("M", text, round);
            assert_eq!(changed.split('\n').count(), text.split('\n').count());
            assert_eq!(mutants.len(), 2, "{mutants:?}");
            let (before, after): (Vec<&str>, Vec<&str>) = (text.split('\n').collect(), changed.split('\n').collect());
            let differing: Vec<usize> = (0..before.len()).filter(|&i| before[i] != after[i]).collect();
            assert_eq!(differing.len(), 2);
            assert!(differing.iter().all(|&l| l == 1 || l == 2 || l == 6), "{differing:?}");
        }
    }

    #[test]
    fn let_by_in_statement_is_not_treated_as_proof() {
        let text = "theorem core_get_eq (n : Nat) :\n    letI hc : n = n := by rfl\n    n + 0 = n := by\n  simp\n";
        let lines: Vec<&str> = text.split('\n').collect();
        let found = theorems_written(&lines);
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].proof, Some(3));
        assert_eq!(found[0].column, 0);
    }

    #[test]
    fn a_proof_of_one_line_is_changed_after_by() {
        let text = "theorem a (x : Nat) (h : x < 1) : x = 0 := by omega\ntheorem b (x y : Nat) (h : x ≤ 1)\n    (h' : y ≤ 2) : x + y ≤ 3 := by\n  omega\n";
        let made: Vec<Mutant> = (0..8).flat_map(|round| mutate("M", text, round).1).collect();
        // Every kind of change that can be made is, in as many rounds as there are kinds.
        let of = |theorem: &str, what: &str| made.iter().find(|m| m.theorem == theorem && m.what == what).map(|m| m.after.clone()).unwrap();
        assert_eq!(of("a", "a tactic left out"), "theorem a (x : Nat) (h : x < 1) : x = 0 := by skip");
        assert_eq!(of("a", "a hypothesis taken away"), "theorem a (x : Nat) (h : x < 1) : x = 0 := by clear h; omega");
        assert!(["  clear h; omega", "  clear h'; omega"].contains(&of("b", "a hypothesis taken away").as_str()));
        let claim = of("b", "another claim");
        assert!(claim.starts_with("  (have shomei_claim : (") && claim.ends_with(" := (by (clear h h'; intro h h'; omega)); clear shomei_claim); omega"), "{claim}");
        assert_ne!(claim, "  (have shomei_claim : (x ≤ 1) → (y ≤ 2) → (x + y ≤ 3) := (by (clear h h'; intro h h'; omega)); clear shomei_claim); omega");
    }

    #[test]
    fn names_have_siblings() {
        let changed = |line: &str| change(4, line, 0, &[]);
        assert_eq!(changed("  exact add_le_add_left h c").as_deref(), Some("  exact add_le_add_right h c"));
        assert_eq!(changed("  exact h.1").as_deref(), Some("  exact h.2"));
        assert_eq!(changed("  norm_num [x * 0.1]"), None);
        assert_eq!(changed("  position x"), None);
    }

    #[test]
    fn theorems_are_found_with_their_proofs() {
        let text = "private theorem a : True := by\n  trivial\n@[simp] theorem b.c (x : Nat)\n  : x = x\n:= by\n  rfl\ntheorem d : True := trivial\n";
        let lines: Vec<&str> = text.split('\n').collect();
        let found = theorems_written(&lines);
        assert_eq!(found.iter().map(|w| w.name.as_str()).collect::<Vec<_>>(), ["a", "b.c", "d"]);
        let spaces = "namespace A\npublic section\nnamespace B.C\ntheorem x : True := trivial\nend B.C\ntheorem y : True := trivial\nend\nend A\ntheorem z : True := trivial";
        let found_in = theorems_written(&spaces.split('\n').collect::<Vec<_>>());
        assert_eq!(found_in.iter().map(|w| w.full.as_str()).collect::<Vec<_>>(), ["A.B.C.x", "A.y", "z"]);
        assert_eq!(found.iter().map(|w| w.proof).collect::<Vec<_>>(), [Some(1), Some(5), None]);
    }
}
