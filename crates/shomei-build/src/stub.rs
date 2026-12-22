//! Proofs left out of the copy of a source file that is given to the host (`architecture/fallback.md`,
//! 証明のスタブ化).
//!
//! When the host is asked for something of a module, it elaborates the module's whole file.  The proofs Shomei
//! has no use for (the ones it made itself, or the ones nobody asked for) cost the host what they cost Lean.  In
//! the copy the host is given, the body of such a theorem is `sorry`: a theorem's proof says nothing to the
//! declarations after it (premise V4; [`stubbed_project`] makes the copy that the test of the premise builds).
//!
//! A body is replaced when it is a term or a tactic block after `:=`, without declarations of its own
//! (`where`): those are declarations others may use.  A proof by `rfl` stays: Lean marks the theorem for
//! `dsimp`, which the declarations after it can tell.  A guard on a command's messages (`#guard_msgs in`) is
//! taken off, since the messages of a file without its proofs are not those of the file (`#print axioms` under
//! a guard is how a project states what its main theorems rest on).  Every line of the file stays where it is (the replaced
//! lines are left empty), so that the places the host records for the declarations are the places of the
//! original.
use crate::statements::{StatementOptions, declared_ident, first_pos, innermost, is_theorem, kind_name, last_end, prepare};
use shomei_elab::front::ParsedFile;
use shomei_elab::name::Names;
use shomei_host::{Host, HostError, Workspace};
use std::path::Path;

type Result<T> = std::result::Result<T, HostError>;

/// The text of a file with the proofs of its theorems left out, except those of the theorems `keep` says to keep
/// (by the name as written); and the names, as written, of the theorems whose proofs were left out.
pub fn stub_proofs(names: &Names, text: &str, parsed: &ParsedFile, keep: &dyn Fn(&str) -> bool) -> (String, Vec<String>) {
    // The pieces of the text that are replaced, each with what replaces it (the line breaks of the piece follow).
    let mut edits: Vec<(usize, usize, &str)> = Vec::new();
    let mut stubbed = Vec::new();
    for command in &parsed.commands {
        // A guard on the messages of a command (`#guard_msgs in`) is taken off: with proofs left out, Lean has
        // other things to say (which axioms a theorem depends on, for one).  The command itself stays.
        let mut at = &command.stx;
        let mut guarded = false;
        while matches!(kind_name(names, at).as_str(), "Lean.Parser.Command.in" | "Lean.guardMsgsCmd") {
            let guard = kind_name(names, at) == "Lean.guardMsgsCmd";
            let Some(next) = at.args().last() else { break };
            if guard
                && let (Some(start), Some(end)) = (first_pos(at), first_pos(next))
                && start < end
            {
                edits.push((start, end, ""));
                guarded = true;
            }
            at = next;
        }
        let inner = innermost(names, &command.stx);
        // What was written under a guard may be there to fail.
        if guarded || !is_theorem(names, inner) {
            continue;
        }
        // `theorem` declId declSig declVal; declValSimple: `:=` term (termination hints) (`where` declarations)?
        let Some(value) = inner.args().get(1).and_then(|theorem| theorem.args().get(3)) else { continue };
        if kind_name(names, value) != "Lean.Parser.Command.declValSimple" {
            continue;
        }
        let parts = value.args();
        if parts.len() < 4 || !parts[3].args().is_empty() {
            continue;
        }
        let (Some(start), Some(end)) = (first_pos(&parts[1]), last_end(value)) else { continue };
        let Some(declared) = declared_ident(names, &command.stx).map(|d| names.display(d).to_string()) else { continue };
        if keep(&declared) || start >= end || is_rfl(&text[start..end]) {
            continue;
        }
        edits.push((start, end, "sorry"));
        stubbed.push(declared);
    }
    let mut out = String::with_capacity(text.len());
    let mut from = 0;
    for (start, end, with) in edits {
        out.push_str(&text[from..start]);
        out.push_str(with);
        out.extend(text[start..end].matches('\n'));
        from = end;
    }
    out.push_str(&text[from..]);
    (out, stubbed)
}

/// Whether a proof, as written, is one by reflexivity.  Lean marks a theorem proved so (`@[defeq]`, inferred
/// from the proof term) for `dsimp` and `simp` to rewrite with by definitional unfolding: such a proof is seen
/// from outside, and stays.  (What is told from the text is the plain cases; a proof that only elaborates to one
/// by reflexivity is not told apart here.)
fn is_rfl(proof: &str) -> bool {
    let proof = proof.trim();
    let proof = proof.strip_prefix("by").map_or(proof, |tactic| tactic.trim().strip_prefix("exact").map_or(tactic.trim(), str::trim));
    matches!(proof, "rfl" | ".rfl" | "Eq.refl _" | "Iff.rfl" | "HEq.rfl" | "Eq.rfl") || proof.starts_with("Eq.refl ") || proof.starts_with("rfl ")
}

/// A copy of the project at `workspace` in `to` with the proofs of its theorems left out: the sources of its
/// modules stubbed, the rest of what the project is built from as it is, and its dependencies shared (their
/// builds are the original's).  The project check must have run on the original (the files are read with the
/// syntax of the pack).  The names of the theorems whose proofs were left out, each with its module.
pub fn stubbed_project(host: &Host, workspace: &Workspace, options: &StatementOptions, to: &Path) -> Result<Vec<(String, String)>> {
    let io = |path: &Path, e: std::io::Error| HostError(format!("{}: {e}", path.display()));
    let mut prepared = prepare(host, workspace, options)?;
    std::fs::create_dir_all(to).map_err(|e| io(to, e))?;
    // What configures the build.
    for entry in std::fs::read_dir(&workspace.root).map_err(|e| io(&workspace.root, e))? {
        let entry = entry.map_err(|e| io(&workspace.root, e))?;
        let name = entry.file_name();
        let keep = entry.file_type().is_ok_and(|t| t.is_file())
            && matches!(name.to_string_lossy().as_ref(), "lakefile.toml" | "lakefile.lean" | "lake-manifest.json" | "lean-toolchain");
        if keep {
            std::fs::copy(entry.path(), to.join(&name)).map_err(|e| io(&entry.path(), e))?;
        }
    }
    let packages = workspace.root.join(".lake/packages");
    if packages.is_dir() {
        std::fs::create_dir_all(to.join(".lake")).map_err(|e| io(to, e))?;
        let link = to.join(".lake/packages");
        if !link.exists() {
            let target = std::fs::canonicalize(&packages).map_err(|e| io(&packages, e))?;
            std::os::unix::fs::symlink(&target, &link).map_err(|e| io(&link, e))?;
        }
    }
    let root = std::fs::canonicalize(&workspace.root).map_err(|e| io(&workspace.root, e))?;
    let mut stubbed = Vec::new();
    let modules = std::mem::take(&mut prepared.modules);
    for module in &modules {
        let Some(path) = prepared.sources.get(&module.display) else { continue };
        let Ok(text) = std::fs::read_to_string(path) else { continue };
        let parsed = prepared.session.read(&module.display, &text);
        prepared.session.add_module(&module.display, &parsed.interface);
        // Only the project's own files are copied: a dependency outside the pack is built where it is.
        if !prepared.project.contains_key(&module.display) {
            continue;
        }
        let canonical = std::fs::canonicalize(path).map_err(|e| io(path, e))?;
        let Ok(relative) = canonical.strip_prefix(&root) else { continue };
        let (text, names) = stub_proofs(&prepared.names, &text, &parsed, &|_| false);
        let target = to.join(relative);
        if let Some(parent) = target.parent() {
            std::fs::create_dir_all(parent).map_err(|e| io(parent, e))?;
        }
        std::fs::write(&target, text).map_err(|e| io(&target, e))?;
        stubbed.extend(names.into_iter().map(|name| (module.display.clone(), name)));
    }
    Ok(stubbed)
}
