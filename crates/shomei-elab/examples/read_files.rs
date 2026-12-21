//! Read Lean sources with Shomei's parser, from a pack.
//!
//!   read_files PACK [--compare] [--show N] [--only PREFIX] ROOT... [-- FILE...]
//!
//! Every module of the pack whose source is under one of the ROOT
//! directories is read, in import order: a module is read with the macros of
//! the modules before it.  With `--compare`, what a source adds to the parser
//! state is compared with what the host recorded for its module in the pack.
//! The FILEs after `--` are read after the pack's modules, in the order
//! given; each is the module its path under a ROOT names.
use shomei_elab::front::{Note, Session};
use shomei_store::pack;
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
    sync::Arc,
    time::Instant,
};

fn main() {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let mut flag = |name: &str| args.iter().position(|a| a == name).map(|i| args.remove(i)).is_some();
    let compare = flag("--compare");
    let mut option = |name: &str| {
        args.iter().position(|a| a == name).map(|i| {
            args.remove(i);
            args.remove(i)
        })
    };
    let show: usize = option("--show").map_or(20, |n| n.parse().expect("a number"));
    let only = option("--only");
    let extra: Vec<String> = match args.iter().position(|a| a == "--") {
        Some(i) => {
            let files = args.split_off(i + 1);
            args.pop();
            files
        }
        None => Vec::new(),
    };
    let started = Instant::now();
    let opened = pack::open(Path::new(&args[0])).expect("pack");
    let mut session =
        Session::of_pack(Arc::new(opened.env), opened.parser.as_slice(), opened.macros.as_slice()).expect("session");
    eprintln!("pack and builtin parsers ready in {:.2} s", started.elapsed().as_secs_f64());

    let roots: Vec<PathBuf> = args[1..].iter().map(PathBuf::from).collect();
    let source_of = |module: &str| -> Option<PathBuf> {
        let relative = PathBuf::from(module.replace('.', "/")).with_extension("lean");
        roots.iter().map(|root| root.join(&relative)).find(|p| p.is_file())
    };
    let module_of = |path: &str| -> String {
        roots
            .iter()
            .find_map(|root| Path::new(path).strip_prefix(root).ok())
            .map(|p| p.with_extension("").to_string_lossy().replace('/', "."))
            .unwrap_or_default()
    };
    let mut work: Vec<(String, PathBuf)> = Vec::new();
    let mut without_source = 0usize;
    for module in session.modules() {
        if only.as_deref().is_some_and(|prefix| !module.starts_with(prefix)) {
            continue;
        }
        match source_of(&module) {
            Some(path) => work.push((module, path)),
            None => without_source += 1,
        }
    }
    work.extend(extra.iter().map(|path| (module_of(path), PathBuf::from(path))));

    let (mut files, mut commands, mut with_errors, mut errors, mut unclean) = (0usize, 0usize, 0usize, 0usize, 0usize);
    let mut kinds: BTreeMap<String, usize> = BTreeMap::new();
    let mut opaque: BTreeMap<String, usize> = BTreeMap::new();
    // What the notes of each kind say, without the place, with how often.
    let mut said: BTreeMap<(String, String), usize> = BTreeMap::new();
    let (mut entries_same, mut entries_settled, mut entries_differ, mut passes) = (0usize, 0usize, 0usize, 0usize);
    let mut shown = 0usize;
    let started = Instant::now();
    for (module, path) in &work {
        let Ok(text) = std::fs::read_to_string(path) else { continue };
        let path = path.display();
        let parsed = session.read(module, &text);
        files += 1;
        commands += parsed.commands.len();
        let n = parsed.parse_errors();
        errors += n;
        with_errors += (n > 0) as usize;
        unclean += !parsed.is_clean() as usize;
        let line_of = |pos: u32| text[..(pos as usize).min(text.len())].matches('\n').count() + 1;
        for note in &parsed.notes {
            let first = |message: &str| message.lines().next().unwrap_or("").to_string();
            let gist = match note {
                Note::ParseError { message, .. } | Note::Syntax { message, .. } => first(message),
                Note::Parser { decl, .. } => decl.clone(),
                Note::Namespace { name } => name.clone(),
                Note::UnknownEffect { kind } => kind.clone(),
                Note::Import { module } => module.clone(),
                Note::Opaque { .. } => String::new(),
            };
            let (label, detail) = match note {
                Note::ParseError { pos, message } => ("parse error", format!("{path}:{}: {}", line_of(*pos), first(message))),
                Note::Opaque { kind } => {
                    *opaque.entry(kind.clone()).or_default() += 1;
                    ("opaque", kind.clone())
                }
                Note::UnknownEffect { kind } => ("unknown effect", format!("{path}: {kind}")),
                Note::Syntax { pos, message } => ("syntax command", format!("{path}:{}: {}", line_of(*pos), first(message))),
                Note::Parser { decl, message } => ("parser", format!("{path}: {decl}: {}", first(message))),
                Note::Namespace { name } => ("namespace", format!("{path}: {name}")),
                Note::Import { module } => ("import", format!("{path}: {module}")),
            };
            *kinds.entry(label.to_string()).or_default() += 1;
            if !matches!(note, Note::Opaque { .. }) {
                *said.entry((label.to_string(), gist)).or_default() += 1;
            }
            if !matches!(note, Note::Opaque { .. }) && shown < show {
                shown += 1;
                println!("{label}: {detail}");
            }
        }
        if let Some(recorded) = parsed.recorded {
            if recorded.agrees {
                entries_same += 1;
            } else if recorded.settled {
                entries_settled += 1;
            } else {
                entries_differ += 1;
            }
            passes += recorded.passes as usize;
            if compare && !recorded.agrees && shown < show {
                shown += 1;
                println!(
                    "entries from the record: {module}: read {} times, {}",
                    recorded.passes,
                    if recorded.settled { "settled" } else { "not settled" }
                );
            }
        }
        session.add_module(module, &parsed.interface);
    }
    println!(
        "{files} files ({without_source} modules without a source), {commands} commands in {:.1} s: {errors} parse errors in {with_errors} files; {unclean} files not Shomei's to read alone",
        started.elapsed().as_secs_f64()
    );
    for (label, n) in &kinds {
        println!("  {label}: {n}");
    }
    let mut by_count: Vec<(&(String, String), &usize)> = said.iter().collect();
    by_count.sort_by_key(|(_, n)| std::cmp::Reverse(**n));
    for ((label, gist), n) in by_count.iter().take(show) {
        println!("    {label}: {n} × {gist}");
    }
    let mut by_count: Vec<(&String, &usize)> = opaque.iter().collect();
    by_count.sort_by_key(|(_, n)| std::cmp::Reverse(**n));
    for (kind, n) in by_count.iter().take(show) {
        println!("    opaque {kind}: {n}");
    }
    println!(
        "  parser entries: {entries_same} modules as the host recorded, {entries_settled} with entries taken from the record, {entries_differ} not settled ({passes} readings)"
    );
    for (decl, why) in session.failures().iter().take(show) {
        println!("  not read: {decl}: {}", why.lines().next().unwrap_or(""));
    }
}
