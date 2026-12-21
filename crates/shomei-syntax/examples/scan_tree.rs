//! Scan every `.lean` file under the given directories and report how many
//! syntax commands of each kind were found.
//!
//!     cargo run --release -p shomei-syntax --example scan_tree -- DIR...

use shomei_syntax::scan::{AttrKind, SyntaxKind, scan};
use std::{collections::BTreeMap, path::PathBuf, time::Instant};

fn collect(dir: &PathBuf, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            if path.file_name().is_some_and(|n| n != ".lake" && n != ".git") {
                collect(&path, out);
            }
        } else if path.extension().is_some_and(|e| e == "lean") {
            out.push(path);
        }
    }
}

fn main() {
    let mut files = Vec::new();
    for dir in std::env::args().skip(1) {
        collect(&PathBuf::from(dir), &mut files);
    }
    files.sort();
    let start = Instant::now();
    let (mut bytes, mut commands, mut imports, mut modules) = (0usize, 0usize, 0usize, 0usize);
    let mut kinds: BTreeMap<(SyntaxKind, &'static str), (usize, usize)> = BTreeMap::new();
    for path in &files {
        let Ok(src) = std::fs::read_to_string(path) else { continue };
        let result = scan(&src);
        bytes += src.len();
        commands += result.commands;
        imports += result.header.imports.len();
        modules += result.header.is_module as usize;
        let mut seen = std::collections::BTreeSet::new();
        for entry in &result.entries {
            let attr = match entry.attr_kind {
                AttrKind::Global => "global",
                AttrKind::Local => "local",
                AttrKind::Scoped(_) => "scoped",
            };
            let slot = kinds.entry((entry.kind, attr)).or_default();
            slot.0 += 1;
            if seen.insert((entry.kind, attr)) {
                slot.1 += 1;
            }
        }
    }
    let elapsed = start.elapsed();
    println!(
        "{} files ({} with `module`), {:.1} MB, {} commands, {} imports, {:.2} s ({:.0} MB/s)",
        files.len(),
        modules,
        bytes as f64 / 1e6,
        commands,
        imports,
        elapsed.as_secs_f64(),
        bytes as f64 / 1e6 / elapsed.as_secs_f64()
    );
    for ((kind, attr), (count, in_files)) in kinds {
        println!("{kind:?} {attr}: {count} in {in_files} files");
    }
}
