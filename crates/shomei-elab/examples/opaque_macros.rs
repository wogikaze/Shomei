//! The macros of a pack whose definitions are code, by syntax kind.
//!
//!   opaque_macros PACK [MODULE_PREFIX]
use shomei_elab::front::{DependencySyntax, Interface};
use shomei_store::pack;
use std::{collections::BTreeMap, path::Path, sync::Arc};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let opened = pack::open(Path::new(&args[0])).expect("pack");
    let store = Arc::new(opened.env);
    let names = shomei_elab::name::Names::new(store.clone());
    let syntax = DependencySyntax::from_bytes(opened.macros.as_slice()).expect("macros");
    let prefix = args.get(1).cloned().unwrap_or_default();
    let (mut templates, mut opaque) = (0usize, 0usize);
    let mut kinds: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut elabs: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (module, bytes) in &syntax.modules {
        if !module.starts_with(&prefix) {
            continue;
        }
        let interface = Interface::from_bytes(&names, bytes).expect("interface");
        for (_, def) in &interface.macros {
            if def.native.is_some() {
                templates += 1;
            } else {
                opaque += 1;
                kinds.entry(names.display(def.kind).to_string()).or_default().push(module.clone());
            }
        }
        for (_, kind) in &interface.elabs {
            elabs.entry(names.display(*kind).to_string()).or_default().push(module.clone());
        }
    }
    println!("{templates} template macros, {opaque} macros that are code, of {} kinds; {} kinds with elaborators that are code", kinds.len(), elabs.len());
    for (kind, modules) in &kinds {
        println!("macro  {kind}  ({})", modules.first().unwrap());
    }
    for (kind, modules) in &elabs {
        println!("elab   {kind}  ({})", modules.first().unwrap());
    }
}
