//! Which builtins are in force (`language/catalog.md`, 上流の定義との照合; D32).
//!
//! A builtin stands for code of a library: a tactic, an elaborator of a notation, a simproc, an extension of
//! `norm_num` or `positivity`.  It has the meaning of the code it was made from, so it is in force only over a
//! library whose code is known to be that code.
//!
//! What is compared is by module.  The *own* fingerprint of a module of code is the hash of its text without white
//! space and comments (of a file of mathematics: of its commands that are code).  Its fingerprint is the hash of the
//! own ones of all modules of code it depends on: of what it imports, directly or not, the modules it mentions
//! something of.  The table `data/fingerprints.txt` has those of the libraries'
//! revisions that Shomei was checked against, and a builtin is in force when every module that declares its upstream
//! name has a fingerprint of the table.  Nothing in the table is by builtin: a new one is guarded as soon as it is
//! there, by the module its upstream name is declared in, and an upstream name that no module of the table declares
//! never has a builtin in force.  Lean's own libraries are fixed by the version of the toolchain.
//!
//! The fingerprints of the libraries under a pack are computed when the pack is made and kept beside it; opening the
//! pack compares them with the table.
use rustc_hash::{FxHashMap, FxHashSet};
use sha2::{Digest, Sha256};
use shomei_host::{HostError, Result, Workspace};
use shomei_store::env::Env;
use shomei_syntax::{code, scan::read_header};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// The libraries whose code Shomei has builtins for, by the root of their modules.
pub const LIBRARIES: [&str; 4] = ["Aesop", "Batteries", "Mathlib", "Qq"];

/// The version of how fingerprints are computed: the ones kept beside a pack are computed again under another.
const VERSION: u32 = 2;

/// The registered fingerprints: `module fingerprint`, a line for each fingerprint of a module.
const REGISTERED: &str = include_str!("../data/fingerprints.txt");

/// The fingerprint of each module of code of some libraries.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Fingerprints {
    pub of: BTreeMap<String, String>,
}

/// A module, as read.
struct Module {
    name: String,
    imports: Vec<String>,
    /// The hash of its code and the words in it; none for a module without code.
    code: Option<([u8; 32], code::Words)>,
}

/// Whether the modules under `name` are code as a whole: the directories of Mathlib for tactics and what they are made
/// of, and the libraries of tactics.
fn is_code_directory(name: &str) -> bool {
    let mut parts = name.split('.');
    match parts.next() {
        Some("Mathlib") => matches!(parts.next(), Some("Tactic" | "Util" | "Lean")),
        Some("Aesop" | "Batteries" | "Qq") => true,
        _ => false,
    }
}

/// Linters say something of a proof and are no part of it: nothing depends on them.  (Some modules of linters declare
/// syntax that stands in for Lean's own; that syntax has the module's fingerprint like any other.)
fn is_linter(name: &str) -> bool {
    name.split('.').any(|part| part == "Lint" || part == "Linter")
}

fn read_module(name: &str, src: &str) -> Module {
    let text = if is_code_directory(name) {
        code::normalized(src)
    } else if code::mentions_meta(src) {
        // (The search for the words is much faster than taking the text apart.)
        code::meta_commands(src)
    } else {
        String::new()
    };
    let imports = read_header(src).imports.into_iter().map(|i| i.module).collect();
    Module { name: name.to_string(), imports, code: (!text.is_empty()).then(|| (Sha256::digest(text.as_bytes()).into(), code::words(&text))) }
}

/// The files of the library `root` in the package at `dir`, by module.
fn files_of(dir: &Path, root: &str) -> Vec<(String, PathBuf)> {
    fn walk(dir: &Path, module: &str, out: &mut Vec<(String, PathBuf)>) {
        let Ok(entries) = std::fs::read_dir(dir) else { return };
        for entry in entries.flatten() {
            let (path, name) = (entry.path(), entry.file_name());
            let Some(name) = name.to_str() else { continue };
            if path.is_dir() {
                walk(&path, &format!("{module}.{name}"), out);
            } else if let Some(stem) = name.strip_suffix(".lean") {
                out.push((format!("{module}.{stem}"), path));
            }
        }
    }
    let mut out = Vec::new();
    walk(&dir.join(root), root, &mut out);
    let top = dir.join(format!("{root}.lean"));
    if top.is_file() {
        out.push((root.to_string(), top));
    }
    out.sort();
    out
}

/// A name that this many modules declare (`run`, `State`) says nothing of which one is meant.
const COMMON: usize = 3;

impl Fingerprints {
    /// Of the libraries in the packages at `dirs`: each library is taken from the first that has it.
    pub fn of_sources(dirs: &[PathBuf], threads: usize) -> Result<Fingerprints> {
        let mut files: Vec<(String, PathBuf)> = Vec::new();
        for root in LIBRARIES {
            if let Some(dir) = dirs.iter().find(|d| d.join(root).is_dir()) {
                files.extend(files_of(dir, root));
            }
        }
        let next = std::sync::atomic::AtomicUsize::new(0);
        let read = || -> std::result::Result<Vec<Module>, HostError> {
            let mut out = Vec::new();
            while let Some((name, path)) = files.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                let src = std::fs::read_to_string(path).map_err(|e| HostError(format!("{}: {e}", path.display())))?;
                out.push(read_module(name, &src));
            }
            Ok(out)
        };
        let mut modules: Vec<Module> = Vec::new();
        std::thread::scope(|scope| -> Result<()> {
            let readers: Vec<_> = (0..threads.max(1)).map(|_| scope.spawn(&read)).collect();
            for reader in readers {
                modules.extend(reader.join().map_err(|_| HostError("a reader of the libraries' code stopped".to_string()))??);
            }
            Ok(())
        })?;
        modules.sort_by(|a, b| a.name.cmp(&b.name));
        Ok(Self::of_modules(&modules))
    }

    /// Of files given by their modules' names and texts.
    pub fn of_texts<'a>(files: impl IntoIterator<Item = (&'a str, &'a str)>) -> Fingerprints {
        let mut modules: Vec<Module> = files.into_iter().map(|(name, src)| read_module(name, src)).collect();
        modules.sort_by(|a, b| a.name.cmp(&b.name));
        Self::of_modules(&modules)
    }

    fn of_modules(modules: &[Module]) -> Fingerprints {
        let index: FxHashMap<&str, usize> = modules.iter().enumerate().map(|(i, m)| (m.name.as_str(), i)).collect();
        // The modules of code that each module's imports reach.
        let words = modules.len().div_ceil(64);
        let mut reached: Vec<Option<Vec<u64>>> = vec![None; modules.len()];
        for start in 0..modules.len() {
            let mut stack = vec![(start, false)];
            while let Some((i, done)) = stack.pop() {
                if reached[i].is_some() {
                    continue;
                }
                let imports = || modules[i].imports.iter().filter_map(|m| index.get(m.as_str()).copied());
                if !done {
                    stack.push((i, true));
                    stack.extend(imports().filter(|&j| reached[j].is_none()).map(|j| (j, false)));
                    continue;
                }
                let mut all = vec![0u64; words];
                for j in imports() {
                    for (a, b) in all.iter_mut().zip(reached[j].as_deref().unwrap_or_default()) {
                        *a |= b;
                    }
                    if modules[j].code.is_some() && !is_linter(&modules[j].name) {
                        all[j / 64] |= 1 << (j % 64);
                    }
                }
                reached[i] = Some(all);
            }
        }
        let reaches = |i: usize, j: usize| reached[i].as_ref().is_some_and(|all| all[j / 64] >> (j % 64) & 1 == 1);
        let coded = || modules.iter().enumerate().filter_map(|(i, m)| m.code.as_ref().map(|(own, words)| (i, own, words)));
        let (mut declared, mut started): (FxHashMap<&str, Vec<usize>>, FxHashMap<&str, Vec<usize>>) = Default::default();
        for (i, _, words) in coded() {
            for name in &words.declares {
                declared.entry(name).or_default().push(i);
            }
            for word in &words.starts {
                started.entry(word).or_default().push(i);
            }
        }
        // What each module depends on: the modules of code it imports; the ones it reaches that declare something it
        // mentions, or syntax that starts with a word in it (a tactic reaches others through files of mathematics
        // that import them); and, for a module that declares syntax, the modules that say what the syntax means.
        let mut needs: Vec<FxHashSet<usize>> = vec![FxHashSet::default(); modules.len()];
        for (i, _, words) in coded() {
            needs[i].extend(modules[i].imports.iter().filter_map(|m| index.get(m.as_str())).filter(|&&j| reaches(i, j)));
            for word in &words.mentions {
                if let Some(at) = declared.get(word.as_str()).filter(|at| at.len() < COMMON && !at.contains(&i)) {
                    needs[i].extend(at.iter().filter(|&&j| reaches(i, j)));
                }
                needs[i].extend(started.get(word.as_str()).into_iter().flatten().filter(|&&j| reaches(i, j)));
            }
            for kind in &words.elaborates {
                for &j in declared.get(kind.as_str()).into_iter().flatten().filter(|&&j| reaches(i, j)) {
                    needs[j].insert(i);
                }
            }
        }
        let mut of = BTreeMap::new();
        for (i, _, _) in coded() {
            let module = &modules[i];
            let (mut seen, mut queue) = (vec![false; modules.len()], vec![i]);
            seen[i] = true;
            while let Some(j) = queue.pop() {
                for &k in &needs[j] {
                    if !std::mem::replace(&mut seen[k], true) {
                        queue.push(k);
                    }
                }
            }
            let mut hash = Sha256::new();
            let mut count = 0;
            for (j, _) in seen.iter().enumerate().filter(|(_, s)| **s) {
                hash.update(modules[j].name.as_bytes());
                hash.update([0]);
                hash.update(modules[j].code.as_ref().expect("a module of code").0);
                count += 1;
            }
            if std::env::var_os("SHOMEI_DEBUG_CATALOG").is_some() {
                let names: Vec<&str> = seen.iter().enumerate().filter(|(_, s)| **s).map(|(j, _)| modules[j].name.as_str()).collect();
                eprintln!("[catalog] {} needs {count}: {}", module.name, names.join(" "));
            }
            let digest = hash.finalize();
            of.insert(module.name.clone(), digest[..16].iter().map(|b| format!("{b:02x}")).collect());
        }
        Fingerprints { of }
    }

    fn to_text(&self) -> String {
        let mut out = format!("shomei catalog {VERSION}\n");
        for (module, fingerprint) in &self.of {
            out.push_str(&format!("{module} {fingerprint}\n"));
        }
        out
    }

    fn from_text(text: &str) -> Option<Fingerprints> {
        let (head, lines) = text.split_once('\n')?;
        if head != format!("shomei catalog {VERSION}") {
            return None;
        }
        let of = lines.lines().map(|l| l.split_once(' ').map(|(m, f)| (m.to_string(), f.to_string()))).collect::<Option<_>>()?;
        Some(Fingerprints { of })
    }

    /// Whether each module's fingerprint is registered.
    pub fn check(&self) -> Verdict {
        let mut verdict = Verdict::default();
        let table = Table::registered();
        for (module, fingerprint) in &self.of {
            if table.has(module, fingerprint) {
                verdict.in_force.push(module.clone());
            } else {
                verdict.unregistered.push(module.clone());
            }
        }
        verdict
    }
}

/// The modules of code of a pack's libraries, by whether their fingerprints are registered.
#[derive(Clone, Debug, Default)]
pub struct Verdict {
    pub in_force: Vec<String>,
    /// The builtins of these modules are out of force: what uses them is the host's.
    pub unregistered: Vec<String>,
}

impl Verdict {
    /// What it comes to, in a line.
    pub fn describe(&self, all: bool) -> String {
        if self.in_force.is_empty() && self.unregistered.is_empty() {
            return "catalog: the libraries have no code that Shomei stands for".to_string();
        }
        let mut out = format!("catalog: {} modules of code with a registered fingerprint, {} without", self.in_force.len(), self.unregistered.len());
        if !self.unregistered.is_empty() {
            let first: Vec<&str> = self.unregistered.iter().take(5).map(String::as_str).collect();
            let more = if self.unregistered.len() > first.len() { ", …" } else { "" };
            let how = if all { "their builtins are taken all the same, as asked" } else { "what uses them is the host's" };
            out.push_str(&format!(" ({}{more}): {how}", first.join(", ")));
        }
        out
    }
}

/// The registered fingerprints of the modules of code.
#[derive(Clone, Debug, Default)]
pub struct Table {
    pub of: BTreeMap<String, Vec<String>>,
}

impl Table {
    pub fn registered() -> &'static Table {
        static TABLE: std::sync::OnceLock<Table> = std::sync::OnceLock::new();
        TABLE.get_or_init(|| Table::from_text(REGISTERED))
    }

    pub fn from_text(text: &str) -> Table {
        let mut table = Table::default();
        for line in text.lines().filter(|l| !l.starts_with('#')) {
            if let Some((module, fingerprint)) = line.split_once(' ') {
                table.add(module, fingerprint);
            }
        }
        table
    }

    pub fn has(&self, module: &str, fingerprint: &str) -> bool {
        self.of.get(module).is_some_and(|all| all.iter().any(|f| f == fingerprint))
    }

    /// Returns whether the fingerprint is new.
    pub fn add(&mut self, module: &str, fingerprint: &str) -> bool {
        let all = self.of.entry(module.to_string()).or_default();
        let new = !all.iter().any(|f| f == fingerprint);
        if new {
            all.push(fingerprint.to_string());
        }
        new
    }

    pub fn to_text(&self) -> String {
        self.of.iter().flat_map(|(module, all)| all.iter().map(move |f| format!("{module} {f}\n"))).collect()
    }
}

/// Where the fingerprints of the libraries under the pack at `pack` are kept.
pub fn file_of(pack: &Path) -> PathBuf {
    pack.with_extension("catalog")
}

/// The fingerprints kept beside the pack at `pack`, if they are there and of this version.
pub fn read(pack: &Path) -> Option<Fingerprints> {
    Fingerprints::from_text(&std::fs::read_to_string(file_of(pack)).ok()?)
}

/// Compute the fingerprints of the libraries of a workspace and keep them beside the pack at `pack`.
pub fn make(workspace: &Workspace, pack: &Path, threads: usize) -> Result<Fingerprints> {
    let mut dirs: Vec<PathBuf> = workspace.packages.iter().map(|p| p.dir.clone()).collect();
    dirs.push(workspace.root.clone());
    let made = Fingerprints::of_sources(&dirs, threads)?;
    let file = file_of(pack);
    // Another process may be reading or writing the same file.
    let draft = file.with_extension(format!("catalog{}", std::process::id()));
    std::fs::write(&draft, made.to_text()).and_then(|()| std::fs::rename(&draft, &file)).map_err(|e| HostError(format!("{}: {e}", file.display())))?;
    Ok(made)
}

/// [`read`], or [`make`] when there is nothing to read.
pub fn read_or_make(workspace: &Workspace, pack: &Path, threads: usize) -> Result<Fingerprints> {
    match read(pack) {
        Some(found) => Ok(found),
        None => make(workspace, pack, threads),
    }
}

/// Put the builtins in force in the environment of a pack that `verdict` says are, and with `all` every one of them (which the
/// user has to ask for).
fn install(env: &Env, verdict: &Verdict, all: bool) {
    let mut modules: Vec<&String> = verdict.in_force.iter().collect();
    if all {
        modules.extend(&verdict.unregistered);
    }
    env.set_code_in_force(modules.into_iter().map(|m| env.store.names.dotted(m)).collect());
}

/// Put the builtins in force in the environment of the pack at `pack`, just opened, by the fingerprints kept beside it: none when
/// there are none.
pub fn enforce(env: &Env, pack: &Path, all: bool) -> Verdict {
    let verdict = read(pack).map(|f| f.check()).unwrap_or_default();
    install(env, &verdict, all);
    verdict
}

/// What stands for the builtins in force over the libraries of `verdict`: results found with other ones are not to
/// be used again.
pub fn stamp(verdict: &Verdict, all: bool) -> String {
    let mut hash = Sha256::new();
    hash.update([u8::from(all)]);
    for list in [&verdict.in_force, &verdict.unregistered] {
        for module in list {
            hash.update(module.as_bytes());
            hash.update([0]);
        }
        hash.update([1]);
    }
    hash.finalize()[..16].iter().map(|b| format!("{b:02x}")).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    const HELPER: &str = "import Lean\nnamespace Mathlib.Tactic\ndef helperOfFoo (g : MVarId) : MetaM Nat := pure 1\nend Mathlib.Tactic\n";
    const TACTIC: &str = "import Mathlib.Tactic.Helper\n/-- Foo. -/\nelab \"foo\" : tactic => do\n  let n ← helperOfFoo (← getMainGoal)\n  logInfo m!\"{n}\"\n";
    const OTHER: &str = "import Lean\nelab \"bar\" : tactic => pure ()\n";

    fn of(helper: &str, tactic: &str) -> Fingerprints {
        Fingerprints::of_texts([("Mathlib.Tactic.Helper", helper), ("Mathlib.Tactic.Foo", tactic), ("Mathlib.Tactic.Bar", OTHER)])
    }

    #[test]
    fn white_space_and_comments_are_nothing_to_a_fingerprint() {
        let spaced = TACTIC.replace("/-- Foo. -/", "/-- Another\ntext. -/ -- and more").replace("  logInfo", "  /- say it -/\n  logInfo");
        assert_ne!(spaced, TACTIC);
        assert_eq!(of(HELPER, TACTIC), of(HELPER, &spaced));
    }

    #[test]
    fn a_changed_body_changes_the_fingerprints_of_what_depends_on_it() {
        let before = of(HELPER, TACTIC);
        let changed = |after: &Fingerprints| -> Vec<String> { before.of.iter().filter(|(m, f)| after.of.get(*m) != Some(f)).map(|(m, _)| m.clone()).collect() };
        assert_eq!(changed(&of(HELPER, &TACTIC.replace("{n}", "{n + 1}"))), ["Mathlib.Tactic.Foo"]);
        assert_eq!(changed(&of(&HELPER.replace("pure 1", "pure 2"), TACTIC)), ["Mathlib.Tactic.Foo", "Mathlib.Tactic.Helper"]);
    }

    #[test]
    fn a_module_may_have_several_registered_fingerprints() {
        let mut table = Table::from_text("# a comment\nA 1\nA 2\nB 3\n");
        assert!(table.has("A", "1") && table.has("A", "2") && !table.has("B", "1") && !table.has("C", "1"));
        assert!(!table.add("A", "2") && table.add("B", "1"));
        assert_eq!(table.to_text(), "A 1\nA 2\nB 3\nB 1\n");
    }
}
