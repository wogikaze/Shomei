//! M1.1 gate (`roadmap/milestones.md`): files are read whole, with the
//! declarative syntax extensions followed from the text.
//!
//! - A small project (`tests/fixtures/syntax`) is read by Shomei alone, and
//!   what each of its files adds to the parser state is what the host
//!   recorded when it elaborated the file: the same tokens, node kinds,
//!   categories and parsers, under the same names, in the same order.
//!   Template macros expand, the newest rule first.
//! - Macro expansion takes time proportional to the syntax written, not to
//!   the syntax written out: a macro that doubles its argument, nested
//!   deep, expands in as many steps as it is nested.
//! - Every source of the Mathlib pack and every file of the group-1 corpora
//!   is read (ignored: `scripts/gate.sh M1.1`).
//!
//! The official Lean toolchain is required: it builds the pack the parsers
//! are read from, and the fixture project.

use shomei_build::{
    ProjectOptions, check_project,
    pack_build::{locate, source_roots},
    project::{KernelPolicy, project_modules},
    read::{Reading, default_threads, find_source, read_pack_sources, read_project_sources},
};
use shomei_elab::front::{Note, ParsedFile, Session};
use shomei_host::{Host, HostKind, Workspace};
use shomei_store::pack;
use std::{
    collections::BTreeSet,
    path::{Path, PathBuf},
    sync::{Arc, OnceLock},
    time::{Duration, Instant},
};

const TIMEOUT: Duration = Duration::from_secs(4 * 3600);

fn required() -> bool {
    std::env::var_os("SHOMEI_REQUIRE_GATES").is_some()
}

fn host() -> Option<Host> {
    match Host::discover(Some(HostKind::Lean)) {
        Ok(host) => Some(host),
        Err(e) => {
            assert!(!required(), "the official Lean toolchain is required: {e}");
            eprintln!("[parse] NOT RUN: {e}");
            None
        }
    }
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

/// The fixture project, built by the host, with the pack of the libraries
/// that come with Lean: its directory and the pack's file.  Made once for
/// the tests of this file.
fn fixture(host: &Host) -> &'static (PathBuf, PathBuf) {
    static FIXTURE: OnceLock<(PathBuf, PathBuf)> = OnceLock::new();
    FIXTURE.get_or_init(|| {
        let dir = std::env::temp_dir().join(format!("shomei-m11-syntax-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        copy_dir(&Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/syntax"), &dir);
        let ws = Workspace::resolve(&dir, &host.lean).unwrap();
        // The host builds the project and, when there is none yet, the pack.
        let options = ProjectOptions { kernel: KernelPolicy::Skip, ..ProjectOptions::default() };
        let report = check_project(host, &ws, &options).unwrap();
        assert_eq!(report.roots, ["Lean", "Std"]);
        let pack = locate(&ws, &report.roots).unwrap().pack;
        (dir, pack)
    })
}

/// A session over the pack of the libraries that come with Lean.
fn session(pack: &Path) -> Session {
    let opened = pack::open(pack).unwrap();
    Session::of_pack(Arc::new(opened.env), opened.parser.as_slice(), opened.macros.as_slice()).unwrap()
}

/// The text of the command of `parsed` that has `needle` in it.
fn command_with<'p>(session: &Session, parsed: &'p ParsedFile, text: &str, needle: &str) -> &'p shomei_elab::parse::stx::Stx {
    let found: Vec<_> = parsed.commands.iter().filter(|c| text[c.start as usize..c.end as usize].contains(needle)).collect();
    assert_eq!(found.len(), 1, "{needle}: {} commands of {}", found.len(), session.names().display(parsed.module));
    &found[0].stx
}

#[test]
fn a_project_is_read_with_its_syntax_extensions() {
    let Some(host) = host() else { return };
    let (dir, pack) = fixture(&host);
    let mut session = session(pack);

    // What the host registered when it elaborated the project's modules.
    let ws = Workspace::resolve(dir, &host.lean).unwrap();
    let record = dir.join(".lake/shomei/parser.ndjson");
    host.export_parser(&ws, &["Syn".to_string()], &record, TIMEOUT).unwrap();
    let record = std::fs::read_to_string(&record).unwrap();

    let mut read: Vec<(&str, String, ParsedFile)> = Vec::new();
    for (module, file) in [("Syn.Basic", "Syn/Basic.lean"), ("Syn.Use", "Syn/Use.lean"), ("Syn", "Syn.lean")] {
        let text = std::fs::read_to_string(dir.join(file)).unwrap();
        let parsed = session.read(module, &text);
        // Nothing in the fixture is beyond what Shomei follows.
        assert_eq!(parsed.notes, Vec::<Note>::new(), "{module}");
        assert!(parsed.recorded.is_none(), "{module} is no module of the pack");
        let ours: Vec<String> = parsed.interface.entries.iter().map(|e| session.describe(e)).collect();
        let recorded = session.entries_in(&record, module).expect("the host's record of the module");
        let theirs: Vec<String> = recorded.iter().map(|e| session.describe(e)).collect();
        assert_eq!(ours, theirs, "{module}: the parser entries");
        session.add_module(module, &parsed.interface);
        read.push((module, text, parsed));
    }
    let (_, basic_text, basic) = &read[0];
    let (_, use_text, used) = &read[1];
    assert!(basic.interface.entries.len() > 40 && !used.interface.entries.is_empty());
    // Local syntax stays in its section: its parser is not among what
    // importers get (its node kind is, as for Lean).
    assert!(!basic.interface.entries.iter().any(|e| session.describe(e).starts_with("parser") && session.describe(e).contains("termOne")));
    assert!(basic.interface.entries.iter().any(|e| session.describe(e).starts_with("kind") && session.describe(e).contains("termOne")));
    // Scoped syntax is, under its namespace.
    assert!(basic.interface.entries.iter().any(|e| session.describe(e).contains("scoped to Syn.Geo")));

    // Template macros expand; of the rules for one kind, the newest first.
    let expanded = |session: &mut Session, modules: &[&str], stx| {
        let macros = session.macros_of(modules);
        let out = session.expand(&macros, "Test", stx);
        (out.syntax.text(session.names()), out.opaque.len(), out.steps)
    };
    let seg = command_with(&session, basic, basic_text, "shape% seg 1 2");
    let (text, opaque, _) = expanded(&mut session, &["Syn.Basic"], seg);
    assert!(text.contains("1 + 2") && opaque == 0, "{text}");
    let seg = command_with(&session, used, use_text, "shape% seg 2 3");
    let (text, _, _) = expanded(&mut session, &["Syn.Basic", "Syn.Use"], seg);
    assert!(text.contains("2 * 3"), "{text}");
    // Without the importer's rule, the imported one applies to the same syntax.
    let (text, _, _) = expanded(&mut session, &["Syn.Basic"], seg);
    assert!(text.contains("2 + 3"), "{text}");
    // A repetition with its separators, and an optional part that is left out.
    let sum = command_with(&session, basic, basic_text, "example : Nat := sum% 1, 2, 3");
    let (text, _, _) = expanded(&mut session, &["Syn.Basic"], sum);
    assert!(text.contains("[ 1 , 2 , 3 ]") && text.contains("foldl"), "{text}");
    let opt = command_with(&session, basic, basic_text, "opt% 1 else 2");
    let (text, _, steps) = expanded(&mut session, &["Syn.Basic"], opt);
    assert!(text.ends_with(":= 1") && steps == 1, "{text}");
    // A tactic macro: the rule declared last is the one tried first.
    let close = command_with(&session, basic, basic_text, "example : True := by close");
    let (text, _, _) = expanded(&mut session, &["Syn.Basic"], close);
    assert!(text.ends_with("by trivial"), "{text}");
}

#[test]
fn macro_expansion_is_linear_in_shared_syntax() {
    let Some(host) = host() else { return };
    let (_, pack) = fixture(&host);
    let pack = pack.clone();
    // Deeply nested syntax is parsed and walked by recursion.
    let work = std::thread::Builder::new().stack_size(1 << 30).spawn(move || {
        let mut session = session(&pack);
        // A macro that mentions its argument twice: written out, the
        // expansion of `n` nested uses has 2^n copies of the innermost term.
        let nested = |n: usize| {
            format!(
                "macro \"dup(\" x:term \")\" : term => `(($x, $x))\nexample := {}0{}\n",
                "dup(".repeat(n),
                ")".repeat(n)
            )
        };
        let mut run = |n: usize| {
            let module = format!("Dup{n}");
            let text = nested(n);
            let parsed = session.read(&module, &text);
            assert_eq!(parsed.notes, Vec::<Note>::new());
            session.add_module(&module, &parsed.interface);
            let macros = session.macros_of(&[&module]);
            let started = Instant::now();
            let out = session.expand(&macros, &module, &parsed.commands[1].stx);
            let elapsed = started.elapsed();
            assert!(out.opaque.is_empty());
            (out.steps, elapsed)
        };
        // Written out, this is 2^200 terms.
        let (steps, _) = run(200);
        assert_eq!(steps, 200);
        // Four times the nesting is four times the steps, and about four
        // times the time.
        let (small_steps, small) = run(2_000);
        let (large_steps, large) = run(8_000);
        assert_eq!((small_steps, large_steps), (2_000, 8_000));
        eprintln!("[parse] expansion of 2,000 nested uses: {small:?}; of 8,000: {large:?}");
        assert!(
            large < small * 16 + Duration::from_millis(50),
            "expansion is not linear: {small:?} for 2,000 nested uses, {large:?} for 8,000"
        );
    });
    work.unwrap().join().unwrap();
}

fn corpora_dir() -> PathBuf {
    match std::env::var_os("SHOMEI_CORPORA") {
        Some(dir) => PathBuf::from(dir),
        None => PathBuf::from(std::env::var_os("HOME").expect("HOME")).join(".cache/shomei/corpora"),
    }
}

/// The corpora to read: `SHOMEI_CORPUS` (names separated by commas), or
/// all five.
fn corpora() -> Vec<String> {
    let names = std::env::var("SHOMEI_CORPUS").unwrap_or_else(|_| "cedar,con-nf,pfr,flt,pnt".to_string());
    names.split(',').map(|n| n.trim().to_string()).filter(|n| !n.is_empty()).collect()
}

/// Print what a reading found, and hold it to the gate: a file that uses
/// only what Shomei follows from the text reads without a parse error.
fn judge(what: &str, reading: &Reading) {
    let declarative = reading.declarative();
    eprintln!("[parse] {what}: {}", reading.summary());
    eprintln!(
        "[parse] {what}: {} files use only what is followed from the text; {} have syntax beyond it, or import such a file",
        declarative.len(),
        reading.files.len() - declarative.len()
    );
    for (gist, n) in reading.tally().iter().take(25) {
        eprintln!("[parse]   {n} × {gist}");
    }
    let broken: Vec<String> = reading
        .files
        .iter()
        .filter(|f| declarative.contains(&f.module) && f.parse_errors() > 0)
        .map(|f| {
            let first = f.notes.iter().find_map(|n| match n {
                shomei_elab::front::Note::ParseError { pos, message } => {
                    let text = std::fs::read_to_string(&f.path).unwrap_or_default();
                    let line = text[..(*pos as usize).min(text.len())].matches('\n').count() + 1;
                    Some(format!("{}:{line}: {}", f.path.display(), message.lines().next().unwrap_or("")))
                }
                _ => None,
            });
            first.unwrap_or_default()
        })
        .collect();
    for line in broken.iter().take(40) {
        eprintln!("[parse]   NOT READ: {line}");
    }
    // With `SHOMEI_SHOW_ERRORS=N`, the first parse errors of the files that have some, for finding their causes.
    let show: usize = std::env::var("SHOMEI_SHOW_ERRORS").ok().and_then(|n| n.parse().ok()).unwrap_or(0);
    for file in reading.files.iter().filter(|f| f.parse_errors() > 0).take(show) {
        let text = std::fs::read_to_string(&file.path).unwrap_or_default();
        if let Some(shomei_elab::front::Note::ParseError { pos, message }) =
            file.notes.iter().find(|n| matches!(n, shomei_elab::front::Note::ParseError { .. }))
        {
            let line = text[..(*pos as usize).min(text.len())].matches('\n').count() + 1;
            eprintln!("[parse]   error: {}:{line}: {}", file.path.display(), message.lines().next().unwrap_or(""));
        }
    }
    assert!(broken.is_empty(), "{what}: {} files that use only declarative syntax have parse errors", broken.len());
}

#[test]
#[ignore = "reads every source of the Mathlib pack and of the corpora; run by scripts/gate.sh M1.1"]
fn the_corpora_and_their_dependencies_are_read() {
    let host = host().expect("the official Lean toolchain");
    let mut packs_read: BTreeSet<PathBuf> = BTreeSet::new();
    for corpus in corpora() {
        let dir = corpora_dir().join(&corpus);
        assert!(dir.join("lean-toolchain").is_file(), "{}: run scripts/corpus.sh", dir.display());
        let ws = Workspace::resolve(&dir, &host.lean).unwrap();
        // The corpora on Mathlib share a pack.
        let manifest = std::fs::read_to_string(dir.join("lake-manifest.json")).unwrap_or_default();
        let pack_roots = manifest.contains("\"mathlib\"").then(|| vec!["Lean".to_string(), "Mathlib".to_string(), "Std".to_string()]);
        let options = ProjectOptions { kernel: KernelPolicy::Skip, pack_roots, ..ProjectOptions::default() };
        let report = check_project(&host, &ws, &options).unwrap();
        let pack = locate(&ws, &report.roots).unwrap().pack;
        let roots = source_roots(&ws, &host);

        // The dependencies: every module of the pack that has a source.
        if packs_read.insert(pack.clone()) {
            let (reading, _) = read_pack_sources(&pack, &roots, default_threads()).unwrap();
            assert!(reading.without_source * 10 < reading.files.len(), "{} modules of the pack have no source", reading.without_source);
            judge(&format!("the pack of {}", report.roots.join(" ")), &reading);
        }

        // The project: its modules, and the modules of its dependencies that the pack does not hold.
        let mut modules = project_modules(&ws, &[]).unwrap();
        for module in report.modules.iter().filter(|m| m.dependency) {
            let path = find_source(&roots, &module.name).unwrap_or_else(|| panic!("{}: no source", module.name));
            modules.insert(module.name.clone(), path);
        }
        let reading = read_project_sources(&pack, &modules, default_threads()).unwrap();
        assert_eq!(reading.files.len(), modules.len(), "{corpus}: files that could not be read");
        judge(&corpus, &reading);
    }
}
