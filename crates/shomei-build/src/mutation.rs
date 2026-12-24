//! Broken proofs, and whether Shomei takes one that Lean turns down (`quality/conformance.md`, 証明破壊による
//! 過剰受理の検査; M2.2).
//!
//! From the proofs of a project that pass, others are made by a change that usually breaks them: a tactic left
//! out, a relation or a number changed, a lemma or a hypothesis taken from a list, a name put for another.  The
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
    /// The first line of its tactic proof after the line with `by`, when it has one.
    proof: Option<usize>,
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
    /// Changed theorems that could not be told apart by name in Shomei's report: not judged.
    pub unmatched: usize,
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
        // The proof begins after the first line that ends with `by` (after `:=`).
        let proof = (i..end).find(|&l| {
            let t = lines[l].trim_end();
            t.ends_with(":= by") || t == "by" || t.ends_with(" by")
        });
        let full = match name.strip_prefix("_root_.") {
            Some(name) => name.to_string(),
            None => open.iter().flatten().copied().chain([name.as_str()]).collect::<Vec<_>>().join("."),
        };
        out.push(Written { name, full, first: i, end, proof: proof.map(|l| l + 1).filter(|&l| l < end) });
        i = end;
    }
    out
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
            let close = open + line[open..].find(']')?;
            let items: Vec<&str> = line[open + 1..close].split(',').collect();
            if items.len() < 2 || items.iter().any(|i| i.contains(['(', '⟨', '['])) {
                return None;
            }
            let drop = seed as usize % items.len();
            let kept: Vec<&str> = items.iter().enumerate().filter(|(i, _)| *i != drop).map(|(_, s)| s.trim()).collect();
            Some(format!("{}[{}]{}", &line[..open], kept.join(", "), &line[close + 1..]))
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

const KINDS: [&str; 5] = ["a tactic left out", "a relation changed", "a number changed", "an item taken from a list", "a name put for another"];

/// The text of a module with one change in each theorem that has a tactic proof, for the round `round`.
pub fn mutate(module: &str, text: &str, round: u64) -> (String, Vec<Mutant>) {
    let lines: Vec<&str> = text.split('\n').collect();
    let mut out: Vec<String> = lines.iter().map(|l| l.to_string()).collect();
    let mut mutants = Vec::new();
    for theorem in theorems_written(&lines) {
        let Some(proof) = theorem.proof else { continue };
        let seed = mix(&[module, &theorem.name], round);
        let count = theorem.end - proof;
        // The kind of the round first, then the others; for each, the lines from a chosen one on.
        'found: for k in 0..KINDS.len() {
            let kind = (round as usize + k) % KINDS.len();
            for step in 0..count {
                let l = proof + (seed as usize + step) % count;
                let others: Vec<String> = (proof..theorem.end).filter(|&o| o != l).flat_map(|o| names_in(lines[o])).collect();
                if let Some(changed) = change(kind, lines[l], seed >> 16, &others)
                    && changed != lines[l]
                {
                    mutants.push(Mutant {
                        module: module.to_string(),
                        theorem: theorem.name.clone(),
                        line: l + 1,
                        what: KINDS[kind].to_string(),
                        before: lines[l].to_string(),
                        after: changed.clone(),
                    });
                    out[l] = changed;
                    break 'found;
                }
            }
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
        for round in 0..10 {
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
