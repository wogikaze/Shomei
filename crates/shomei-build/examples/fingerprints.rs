//! Register the fingerprints of the libraries' code in given checkouts (`shomei_build::catalog`):
//!
//!     cargo run --release -p shomei-build --example fingerprints -- [--fresh] PACKAGES…
//!
//! Each argument is a directory of packages (`.lake/packages` of a project), whose Aesop, Batteries, Mathlib and Qq
//! are read.  What the table `data/fingerprints.txt` has stays, unless `--fresh` is given.  A revision is to be
//! registered after the gates over a project that uses it pass (D32); the table says which ones are.
use shomei_build::catalog::{Fingerprints, LIBRARIES, Table};
use std::path::{Path, PathBuf};

fn revision(dir: &Path) -> String {
    let out = std::process::Command::new("git").arg("-C").arg(dir).args(["rev-parse", "HEAD"]).output();
    out.ok().filter(|o| o.status.success()).map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string()).unwrap_or_else(|| "unknown".into())
}

fn main() {
    let table_file = Path::new(env!("CARGO_MANIFEST_DIR")).join("data/fingerprints.txt");
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let fresh = args.iter().any(|a| a == "--fresh");
    args.retain(|a| a != "--fresh");
    let old = if fresh { String::new() } else { std::fs::read_to_string(&table_file).unwrap_or_default() };
    let mut table = Table::from_text(&old);
    let mut heads: Vec<String> = old.lines().filter(|l| l.starts_with("# registered: ")).map(String::from).collect();
    for packages in &args {
        let mut dirs: Vec<PathBuf> = std::fs::read_dir(packages).expect("a directory of packages").flatten().map(|e| e.path()).filter(|p| p.is_dir()).collect();
        dirs.sort();
        let began = std::time::Instant::now();
        let made = Fingerprints::of_sources(&dirs, shomei_build::read::default_threads()).unwrap_or_else(|e| panic!("{}", e.0));
        let seconds = began.elapsed().as_secs_f64();
        let new = made.of.iter().filter(|(module, fingerprint)| table.add(module, fingerprint)).count();
        eprintln!("{packages}: {} modules of code in {seconds:.2} s, {new} fingerprints new", made.of.len());
        let revisions: Vec<String> = LIBRARIES
            .iter()
            .filter_map(|root| dirs.iter().find(|d| d.join(root).is_dir()).map(|d| format!("{root} {}", revision(d))))
            .collect();
        let head = format!("# registered: {}", revisions.join(", "));
        if !heads.contains(&head) {
            heads.push(head);
        }
    }
    let text = format!(
        "# The fingerprints of the libraries' code that the builtins of Shomei were made from and checked against\n# (`shomei_build::catalog`; made by the example `fingerprints`).  A line: a module, one of its fingerprints.\n{}\n{}",
        heads.join("\n"),
        table.to_text()
    );
    std::fs::write(&table_file, text).expect("the table is written");
}
