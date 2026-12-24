//! Elaborate a Lean file with Shomei's elaborator over a pack, and print what each command made.
//!
//!   elab_probe PACK ELAB_META_DIR FILE [MODULE]
//!
//! ELAB_META_DIR is what the host tool's `elab-meta` wrote for the pack's modules.
use shomei_elab::driver::{FileElab, ImportOf, load_info};
use shomei_elab::front::Session;
use shomei_store::pack;
use std::{path::Path, sync::Arc, time::Instant};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let started = Instant::now();
    let opened = pack::open(Path::new(&args[0])).expect("pack");
    let store = Arc::new(opened.env);
    let mut session = Session::of_pack(store.clone(), opened.parser.as_slice(), opened.macros.as_slice()).expect("session");
    eprintln!("pack and parsers ready in {:.2} s", started.elapsed().as_secs_f64());

    let started = Instant::now();
    let mut info = shomei_elab::info::Info::default();
    let names_of: std::collections::HashMap<String, u32> =
        (0..store.module_count() as u32).map(|m| (store.store.names.display(store.module(m).name).to_string(), m)).collect();
    let mut names = shomei_elab::name::Names::new(store.clone());
    let loaded = load_info(&mut info, &mut names, Path::new(&args[1]), |module| names_of.get(module).copied(), true).expect("elaboration data");
    info.view(&names, |_, _| true);
    eprintln!("elaboration data of {loaded} modules loaded in {:.2} s", started.elapsed().as_secs_f64());
    // The same data from the files a pack keeps it in.
    let info = if std::env::var_os("SHOMEI_PROBE_FLAT").is_some() {
        let dir = std::env::temp_dir().join("shomei-probe-flat");
        std::fs::create_dir_all(&dir).expect("directory");
        let started = Instant::now();
        info.save(&dir, 1).expect("save");
        eprintln!("saved in {:.2} s", started.elapsed().as_secs_f64());
        let started = Instant::now();
        let read = shomei_elab::info::Info::read(&dir, 1);
        eprintln!("read back in {:.3} s", started.elapsed().as_secs_f64());
        read
    } else {
        info
    };

    let text = std::fs::read_to_string(&args[2]).expect("file");
    let module = args.get(3).cloned().unwrap_or_else(|| "Probe".to_string());
    let parsed = session.read(&module, &text);
    for note in &parsed.notes {
        eprintln!("note: {note:?}");
    }
    let imports: Vec<ImportOf> = parsed
        .interface
        .imports
        .iter()
        .map(|i| ImportOf { module: i.module.clone(), public: i.exported, all: i.all, meta: false })
        .collect();
    eprintln!("imports: {:?}", imports.iter().map(|i| i.module.as_str()).collect::<Vec<_>>());
    let started = Instant::now();
    let mut elab = FileElab::new(store.clone(), info, &module, parsed.is_module, &imports, &text, &[]).expect("elaborator");
    eprintln!("elaborator ready in {:.2} s", started.elapsed().as_secs_f64());
    for command in &parsed.commands {
        let source = text[command.start as usize..command.end as usize].trim();
        let first = source.lines().next().unwrap_or("");
        let started = Instant::now();
        let syntax: shomei_elab::driver::Syntax = Some(std::sync::Arc::new(command.syntax.clone()));
        let outcome = elab.command(&command.stx, syntax);
        println!("-- {first}   [{:.1} ms]", started.elapsed().as_secs_f64() * 1e3);
        for c in &outcome.consts {
            println!("   {} : {}", elab.display(c.name), elab.show(c.ty));
        }
        for e in &outcome.errors {
            println!("   error: {}", e.lines().next().unwrap_or(""));
        }
        for u in &outcome.unsupported {
            println!("   unsupported: {u}");
        }
    }
}
