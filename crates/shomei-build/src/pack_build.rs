//! Making an environment pack from the host's view of the dependencies
//! (`architecture/environment-import.md`, "作成の手順").
//!
//! 1. The host writes every declaration of the import closure.
//! 2. The bundled kernel checks them.
//! 3. The host writes the declarations again without the proofs of
//!    theorems, and the auxiliary information in both views.
//! 4. The sources of the modules are scanned for the syntax table, and
//!    read for the macros that expand without running code.
//! 5. Everything is put into the tables of an environment and written as a
//!    pack.
//!
//! The host's files are kept in the cache directory, so a pack can be made
//! again (after a change of its format, say) without asking the host again.

use crate::measure::{Meter, Stage};
use rustc_hash::{FxHashMap, FxHashSet};
use sha2::{Digest, Sha256};
use shomei_elab::front::{DependencyStats, DependencySyntax};
use shomei_host::{
    ExportRequest, Host, HostError, Level, Workspace,
    read::{read_aux, read_axioms, read_decls, read_modules},
    tool,
    toolchain::LEAN_VERSION,
};
use shomei_store::{
    Decl, NameId, Store,
    aux::{AuxInfo, ConstKind, Entry, SimpEntry},
    env::{Env, ModuleAux},
    pack::{self, PackInfo},
};
use std::{
    path::{Path, PathBuf},
    time::Duration,
};

type Result<T> = std::result::Result<T, HostError>;

fn fail<T>(message: impl Into<String>) -> Result<T> {
    Err(HostError(message.into()))
}

/// How a pack is made.
#[derive(Clone, Debug)]
pub struct PackOptions {
    /// Check every declaration with the kernel (the default).  Without it
    /// the pack records that its declarations were not checked.
    pub check: bool,
    /// Where the host's files are kept.  The default is a directory of the
    /// cache named after the request.
    pub exports: Option<PathBuf>,
    /// Use the host's files that are already there instead of asking again.
    pub reuse_exports: bool,
    /// The limit for each run of the host.
    pub timeout: Duration,
    /// How many readers read the sources of the modules side by side.
    pub threads: usize,
}

impl Default for PackOptions {
    fn default() -> Self {
        Self {
            check: true,
            exports: None,
            reuse_exports: true,
            timeout: Duration::from_secs(4 * 3600),
            threads: crate::read::default_threads(),
        }
    }
}

/// What making a pack did.
#[derive(Clone, Debug)]
pub struct PackReport {
    pub info: PackInfo,
    pub modules: usize,
    pub constants: usize,
    /// Constants marked as for metaprograms only (D25).  They are in the
    /// tables, for the proofs that mention them.
    pub meta_only: usize,
    /// Constants the host lists and does not write: unsafe and partial ones.
    pub not_exported: usize,
    pub terms: usize,
    pub instances: usize,
    pub simp_entries: usize,
    pub syntax_entries: usize,
    /// Modules whose source file was not found: they contribute no syntax.
    pub modules_without_source: usize,
    /// What reading the sources of the modules gave: their commands, and
    /// the macros that expand without running code.
    pub sources: DependencyStats,
    pub bytes: u64,
    /// The stages and how long each took.
    pub timings: Vec<Stage>,
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

pub(crate) fn file_hash(path: &Path) -> Result<[u8; 32]> {
    use std::io::Read;
    let at = |e: std::io::Error| HostError(format!("{}: {e}", path.display()));
    let mut file = std::fs::File::open(path).map_err(at)?;
    let (mut hash, mut buffer) = (Sha256::new(), vec![0u8; 1 << 20]);
    loop {
        let n = file.read(&mut buffer).map_err(at)?;
        if n == 0 {
            break;
        }
        hash.update(&buffer[..n]);
    }
    Ok(hash.finalize().into())
}

/// Where the sources of modules may be: the project's libraries, the
/// dependencies' directories, and the toolchain's `src`.
/// Where the sources of the modules of a workspace and of its dependencies
/// are looked for.
pub fn source_roots(workspace: &Workspace, host: &Host) -> Vec<PathBuf> {
    let mut roots: Vec<PathBuf> = workspace.libs.iter().map(|l| l.src_dir.clone()).collect();
    roots.push(workspace.root.clone());
    roots.extend(workspace.packages.iter().map(|p| p.dir.clone()));
    roots.push(host.lean.root.join("src/lean"));
    roots.push(host.lean.root.join("src/lean/lake"));
    roots.dedup();
    roots
}

/// Read the sources of the modules of a pack for what they give importers
/// beyond the host's record: the macros that expand without running code
/// (`shomei_elab::front`).  The pack at `draft` is the one being made,
/// written without them.  Readers work side by side, each on the draft
/// alone, and what they find is spelled out: the result is the same bytes
/// however the work was divided.
fn read_sources(draft: &Path, roots: &[PathBuf], threads: usize) -> Result<(Vec<u8>, DependencyStats)> {
    let (reading, beyond) = crate::read::read_pack_sources(draft, roots, threads)?;
    let mut stats = DependencyStats {
        modules: reading.files.len() + reading.without_source,
        without_source: reading.without_source,
        commands: reading.commands(),
        parse_errors: reading.parse_errors(),
        as_recorded: reading.files.iter().filter(|f| f.recorded.is_some_and(|r| r.agrees)).count(),
        ..DependencyStats::default()
    };
    (stats.templates, stats.opaque_macros) = reading.macros;
    Ok((DependencySyntax::of_modules(beyond).to_bytes(), stats))
}

/// The syntax entries of the modules, serialized one JSON object per line.
fn syntax_table(store: &Store, modules: &[NameId], roots: &[PathBuf]) -> (Vec<u8>, usize, usize) {
    use shomei_store::json::write_string;
    use shomei_syntax::scan::{AttrKind, scan};
    let mut out = Vec::new();
    let (mut entries, mut missing) = (0usize, 0usize);
    for &module in modules {
        let name = store.names.display(module);
        let relative = PathBuf::from(name.replace('.', "/")).with_extension("lean");
        let Some(source) = roots.iter().find_map(|r| std::fs::read_to_string(r.join(&relative)).ok()) else {
            missing += 1;
            continue;
        };
        for entry in scan(&source).entries {
            let (attr, scoped_ns) = match &entry.attr_kind {
                AttrKind::Global => ("global", None),
                // Local syntax ends with its section: importers never see it.
                AttrKind::Local => continue,
                AttrKind::Scoped(ns) => ("scoped", ns.clone()),
            };
            entries += 1;
            let mut field = |key: &str, value: &str, first: bool| {
                out.extend_from_slice(if first { b"{\"" } else { b",\"" });
                out.extend_from_slice(key.as_bytes());
                out.extend_from_slice(b"\":");
                write_string(value, &mut out);
            };
            field("module", &name, true);
            field("keyword", &entry.keyword, false);
            field("attr", attr, false);
            if let Some(ns) = &scoped_ns {
                field("scopedIn", ns, false);
            }
            field("namespace", &entry.namespace, false);
            field("opens", &entry.opens.join("\n"), false);
            field("text", &entry.text, false);
            out.extend_from_slice(format!(",\"line\":{}}}\n", entry.line).as_bytes());
        }
    }
    (out, entries, missing)
}

/// The entries of each module of an auxiliary export, by the module's name.
fn entries_by_module(aux: AuxInfo) -> FxHashMap<NameId, Vec<Entry>> {
    let mut by: FxHashMap<NameId, Vec<Entry>> = FxHashMap::default();
    for (module, entry) in aux.entries {
        by.entry(aux.modules[module as usize].name).or_default().push(entry);
    }
    by
}

/// The name an entry is about, when leaving that name out of the
/// environment makes the entry meaningless.
fn subject(entry: &Entry) -> Option<NameId> {
    match entry {
        Entry::Instance(i) => Some(i.name),
        Entry::DefaultInstance { instance, .. } => Some(*instance),
        Entry::Simp { entry: SimpEntry::Thm(t), .. } => t.proof,
        Entry::Simp { entry: SimpEntry::ToUnfold(decl) | SimpEntry::ToUnfoldThms(decl, _), .. } => Some(*decl),
        Entry::Class { name, .. } | Entry::Reducibility { name, .. } | Entry::Structure { name, .. } => Some(*name),
        Entry::Protected(name) => Some(*name),
        Entry::Alias { target, .. } => Some(*target),
        Entry::Axioms { name, .. } => Some(*name),
        Entry::Consts { .. } | Entry::Meta(_) | Entry::Namespace(_) => None,
    }
}

/// Keeps a directory of host files to one process at a time: two runs that
/// need the same dependencies wait for each other instead of writing the
/// same files.  The lock goes with the value.
struct DirLock {
    /// Closing the file releases the lock.
    _file: std::fs::File,
}

impl DirLock {
    fn hold(dir: &Path) -> Result<Self> {
        use std::os::fd::AsRawFd;
        let at = |e: std::io::Error| HostError(format!("{}: {e}", dir.display()));
        std::fs::create_dir_all(dir).map_err(at)?;
        let file = std::fs::OpenOptions::new().create(true).truncate(false).write(true).open(dir.join(".lock")).map_err(at)?;
        if unsafe { libc::flock(file.as_raw_fd(), libc::LOCK_EX) } != 0 {
            return Err(at(std::io::Error::last_os_error()));
        }
        Ok(Self { _file: file })
    }
}

/// The packages the roots' modules can come from, each as its name and
/// what stands for its contents (the revision, or the place of a package
/// that has none): the packages that hold a root, and the packages those
/// depend on (by their own manifests).  A package that holds no root and is
/// not a dependency of one that does is not part of the dependencies'
/// environment.
///
/// The project itself counts when a root is one of its own modules; then
/// it is named like a project that depends on it would name it, so that
/// both come to the same pack.
pub fn dependency_packages(workspace: &Workspace, roots: &[String]) -> Vec<(String, String)> {
    struct Candidate<'w> {
        name: &'w str,
        dir: &'w Path,
        rev: Option<String>,
    }
    let head = std::process::Command::new("git")
        .arg("-C")
        .arg(&workspace.root)
        .args(["rev-parse", "HEAD"])
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string());
    let mut candidates = vec![Candidate { name: &workspace.package, dir: &workspace.root, rev: head }];
    candidates.extend(workspace.packages.iter().map(|p| Candidate { name: &p.name, dir: &p.dir, rev: p.rev.clone() }));
    let holds_root = |c: &Candidate| {
        roots.iter().any(|root| {
            let top = root.split('.').next().unwrap_or(root);
            c.dir.join(format!("{top}.lean")).is_file() || c.dir.join(top).is_dir()
        })
    };
    let mut chosen: Vec<usize> = Vec::new();
    let mut queue: Vec<usize> = (0..candidates.len()).filter(|&i| holds_root(&candidates[i])).collect();
    while let Some(index) = queue.pop() {
        if chosen.contains(&index) {
            continue;
        }
        chosen.push(index);
        let Ok(text) = std::fs::read_to_string(candidates[index].dir.join("lake-manifest.json")) else { continue };
        // A package's manifest names every package below it.
        for (other, candidate) in candidates.iter().enumerate().skip(1) {
            let name = candidate.name;
            if text.contains(&format!("\"name\": \"{name}\"")) || text.contains(&format!("\"name\":\"{name}\"")) {
                queue.push(other);
            }
        }
    }
    let mut packages: Vec<(String, String)> = chosen
        .into_iter()
        .map(|i| {
            let c = &candidates[i];
            (c.name.to_string(), c.rev.clone().unwrap_or_else(|| format!("at {}", c.dir.display())))
        })
        .collect();
    packages.sort();
    packages
}

/// Where the pack of some dependencies and the host's files it is made
/// from are kept.
#[derive(Clone, Debug)]
pub struct PackLocation {
    /// Names the dependencies: the Lean version, the roots, and the
    /// revisions of the packages the roots come from.
    pub key: String,
    pub pack: PathBuf,
    pub exports: PathBuf,
}

/// The default place of the pack for `roots` in this workspace.  Projects
/// with the same dependencies share it.
pub fn locate(workspace: &Workspace, roots: &[String]) -> Result<PackLocation> {
    let mut h = Sha256::new();
    h.update(LEAN_VERSION.as_bytes());
    for root in roots {
        h.update([0]);
        h.update(root.as_bytes());
    }
    for (name, contents) in dependency_packages(workspace, roots) {
        h.update([1]);
        h.update(name.as_bytes());
        h.update([0]);
        h.update(contents.as_bytes());
    }
    let key = hex(&h.finalize()[..12]);
    let cache = tool::cache_dir()?;
    Ok(PackLocation { pack: cache.join("packs").join(format!("{key}.pack")), exports: cache.join("exports").join(&key), key })
}

/// The host's file of the dependencies' declarations in full, the one a
/// pack is checked from.  It is written again when it is gone or was made
/// by another version of the host tool.
pub fn full_decls(host: &Host, workspace: &Workspace, roots: &[String], exports: &Path, timeout: Duration) -> Result<PathBuf> {
    let (path, note, version) = (exports.join("decls.ndjson"), exports.join("decls.ok"), tool::decls_version_id());
    let _lock = DirLock::hold(exports)?;
    if !(path.is_file() && std::fs::read_to_string(&note).is_ok_and(|v| v == version)) {
        let _ = std::fs::remove_file(&note);
        let request = ExportRequest { roots: roots.to_vec(), axioms: true, ..ExportRequest::default() };
        host.export_decls(workspace, &request, exports, timeout)?;
        std::fs::write(&note, &version).map_err(|e| HostError(format!("{}: {e}", note.display())))?;
    }
    Ok(path)
}

/// A field of a pack's manifest.
pub fn manifest_field(info: &PackInfo, key: &str) -> Option<String> {
    let fields = shomei_store::json::object(&info.manifest).ok()?;
    let value = fields.get(key)?;
    shomei_store::json::string(value).ok().map(|s| s.into_owned())
}

/// Whether a pack was made by this version of Shomei and of the host tool.
pub fn is_current(info: &PackInfo) -> bool {
    manifest_field(info, "shomei").as_deref() == Some(env!("CARGO_PKG_VERSION"))
        && manifest_field(info, "aitp").as_deref() == Some(shomei_aitp::VERSION)
        && manifest_field(info, "hostTool").as_deref() == Some(tool::version_id().as_str())
        && manifest_field(info, "packFormat").as_deref() == Some(pack::FORMAT_VERSION.to_string().as_str())
        && manifest_field(info, "syntaxVersion").as_deref() == Some(shomei_elab::front::SYNTAX_VERSION.to_string().as_str())
        && manifest_field(info, "elabData").is_some()
}

/// Make the pack of the import closure of `roots` (modules of `workspace`
/// or of its dependencies, built by the host) at `out`.
pub fn build_pack(
    host: &Host,
    workspace: &Workspace,
    roots: &[String],
    out: &Path,
    options: &PackOptions,
) -> Result<PackReport> {
    let mut meter = Meter::start();

    // The host's files.  Each is kept with a note of the version of the
    // tool that wrote it, and written again when the tool has changed.
    let exports = match &options.exports {
        Some(dir) => dir.clone(),
        None => locate(workspace, roots)?.exports,
    };
    let _lock = DirLock::hold(&exports)?;
    let current = |note: &str, version: &str| {
        options.reuse_exports && std::fs::read_to_string(exports.join(note)).is_ok_and(|v| v == version)
    };
    let mark = |note: &str, version: &str| {
        std::fs::write(exports.join(note), version).map_err(|e| HostError(format!("{}: {e}", exports.display())))
    };
    let request = ExportRequest { roots: roots.to_vec(), ..ExportRequest::default() };
    let full = shomei_host::DeclFiles {
        decls: exports.join("decls.ndjson"),
        modules: exports.join("decls.modules.ndjson"),
        axioms: Some(exports.join("decls.axioms.ndjson")),
    };
    let statements = shomei_host::DeclFiles {
        decls: exports.join("statements.ndjson"),
        modules: exports.join("statements.modules.ndjson"),
        axioms: None,
    };
    let (aux_private, aux_exported) = (exports.join("aux.private.ndjson"), exports.join("aux.exported.ndjson"));
    let parser = exports.join("parser.ndjson");
    let (decls_version, aux_version, parser_version) =
        (tool::decls_version_id(), tool::aux_version_id(), tool::parser_version_id());
    let mut checked_before = current("checked.ok", &decls_version) && exports.join("decls.sha256").is_file();
    // A project need not import the roots themselves, and the host builds
    // what is imported: before it is asked for their closure, it builds
    // the roots that come from the project's packages.
    let stale = (options.check && !current("decls.ok", &decls_version))
        || !current("statements.ok", &decls_version)
        || !current("aux.ok", &aux_version)
        || !current("parser.ok", &parser_version);
    if stale {
        let targets: Vec<String> = roots
            .iter()
            .filter(|root| {
                let relative = PathBuf::from(root.replace('.', "/")).with_extension("lean");
                workspace.packages.iter().any(|p| p.dir.join(&relative).is_file())
            })
            .map(|root| format!("+{root}"))
            .collect();
        if !targets.is_empty() {
            let built = host.build(workspace, &targets, options.timeout)?;
            if !built.success {
                return fail(format!("the host failed to build the dependencies:\n{}", built.diagnostics()));
            }
            meter.lap("host: build of the roots");
        }
    }
    if options.check && !current("decls.ok", &decls_version) {
        let _ = std::fs::remove_file(exports.join("decls.ok"));
        host.export_decls(workspace, &ExportRequest { axioms: true, ..request.clone() }, &exports, options.timeout)?;
        mark("decls.ok", &decls_version)?;
        checked_before = false;
        meter.lap("host: declarations");
    }
    if !current("statements.ok", &decls_version) {
        let _ = std::fs::remove_file(exports.join("statements.ok"));
        host.export_decls(workspace, &ExportRequest { statements: true, ..request.clone() }, &exports, options.timeout)?;
        mark("statements.ok", &decls_version)?;
        meter.lap("host: statements");
    }
    if !current("aux.ok", &aux_version) {
        let _ = std::fs::remove_file(exports.join("aux.ok"));
        host.export_aux(workspace, &request, Level::Private, &aux_private, options.timeout)?;
        // The exported view exists for the files of the module system; a
        // module is asked for directly, since importers may not reach it
        // through public imports alone.
        let scratch = Store::new();
        let module_roots: Vec<String> = read_modules(&scratch, &statements.modules)?
            .iter()
            .filter(|m| m.info.is_module)
            .map(|m| scratch.names.display(m.info.name))
            .collect();
        if module_roots.is_empty() {
            std::fs::write(&aux_exported, b"").map_err(|e| HostError(e.to_string()))?;
        } else {
            let exported = ExportRequest { roots: module_roots, ..ExportRequest::default() };
            host.export_aux(workspace, &exported, Level::Exported, &aux_exported, options.timeout)?;
        }
        mark("aux.ok", &aux_version)?;
        meter.lap("host: auxiliary information");
    }
    if !current("parser.ok", &parser_version) {
        let _ = std::fs::remove_file(exports.join("parser.ok"));
        host.export_parser(workspace, roots, &parser, options.timeout)?;
        mark("parser.ok", &parser_version)?;
        meter.lap("host: parser state");
    }
    let elab_meta = exports.join("elab-meta");
    let elab_meta_version = tool::elab_meta_version_id();
    if !current("elab-meta.ok", &elab_meta_version) || !elab_meta.join("modules.txt").is_file() {
        let _ = std::fs::remove_file(exports.join("elab-meta.ok"));
        let _ = std::fs::remove_dir_all(&elab_meta);
        host.export_elab_meta(workspace, &request, &elab_meta, options.timeout)?;
        mark("elab-meta.ok", &elab_meta_version)?;
        meter.lap("host: elaboration data");
    }

    // The kernel's verdict on every declaration.
    if options.check && !checked_before {
        let path = full.decls.clone();
        let verdict = shomei_aitp::embed::with_stack(move || {
            let file = std::fs::File::open(&path).map_err(|e| format!("{}: {e}", path.display()))?;
            let len = file.metadata().map_err(|e| e.to_string())?.len();
            shomei_aitp::scheduler::set_size_hint(len);
            shomei_aitp::scheduler::check_file(file, len).map_err(|e| e.message)
        });
        if let Err(message) = verdict {
            return fail(format!("the kernel rejects the dependencies' environment: {message}"));
        }
        // What was checked, for the day the environment is written out
        // with these declarations in it.
        mark("decls.sha256", &hex(&file_hash(&full.decls)?))?;
        mark("checked.ok", &decls_version)?;
        meter.lap("kernel: every declaration");
    }

    // The environment, from the statements.
    let env = std::sync::Arc::new(Env::new());
    let store = &env.store;
    let mut decls: Vec<(u32, Decl)> = Vec::new();
    let modules = read_decls(store, &statements, |module, decl| {
        decls.push((module, decl));
        Ok(())
    })?;
    meter.lap("read: statements");
    let private = read_aux(store, &aux_private)?;
    let exported = read_aux(store, &aux_exported)?;
    if private.modules.len() != modules.len() || private.modules.iter().zip(&modules).any(|(a, b)| a.name != b.info.name) {
        return fail("the host's declarations and auxiliary information list different modules");
    }
    let mut private_entries = entries_by_module(private);
    let mut exported_entries = entries_by_module(exported);
    // The axioms behind each constant come from the full declarations,
    // whose proofs the pack does not keep.
    let mut axioms_known = false;
    if let Some(path) = full.axioms.as_deref().filter(|p| options.check && p.is_file()) {
        for (module, entry) in read_axioms(store, path)? {
            let Some(module) = modules.get(module as usize) else {
                return fail("the axioms file names a module that the declarations do not");
            };
            private_entries.entry(module.info.name).or_default().push(entry.clone());
            exported_entries.entry(module.info.name).or_default().push(entry);
        }
        axioms_known = true;
    }
    meter.lap("read: auxiliary information");

    // Constants for metaprograms only (D25) stay in the tables, marked:
    // Lean's own proofs mention some of them (the instances of
    // `Lean.Meta.FastSubsingleton` in congruence proofs, for one), so the
    // kernel has to be able to find them when a proof of the project does.
    // What reads the environment to elaborate skips the marked ones.
    let mut meta: FxHashSet<NameId> = FxHashSet::default();
    for entries in private_entries.values() {
        for entry in entries {
            if let Entry::Meta(names) = entry {
                meta.extend(names.iter().copied());
            }
        }
    }
    let keep: Vec<bool> = vec![true; decls.len()];
    // The constants the host lists and does not write (unsafe and partial
    // ones) are found below, module by module.
    let mut left_out: FxHashSet<NameId> = FxHashSet::default();
    meter.lap("select: declarations for metaprograms only");

    // Module by module into the tables.
    let mut per_module: Vec<Vec<Decl>> = vec![Vec::new(); modules.len()];
    let mut dropped: Vec<Vec<NameId>> = vec![Vec::new(); modules.len()];
    for (i, (module, decl)) in decls.into_iter().enumerate() {
        if keep[i] {
            per_module[module as usize].push(decl);
        } else {
            dropped[module as usize].extend(decl.consts().iter().map(|c| c.name));
        }
    }
    // The constants that stay, whichever module declares them.
    let kept: FxHashSet<NameId> =
        per_module.iter().flatten().flat_map(|d| d.consts().into_iter().map(|c| c.name)).collect();
    for (index, module) in modules.iter().enumerate() {
        let name = module.info.name;
        let mut entries: Vec<Entry> = private_entries.remove(&name).unwrap_or_default();
        let shown = exported_entries.remove(&name);
        // The host lists every constant of the module.  One without a
        // declaration here is either declared by a module before this one
        // (Lean makes some auxiliary constants in every module that refers
        // to them, and the export writes each once), or not part of the
        // environment (unsafe and partial ones, which the export leaves
        // out).
        let declared: FxHashSet<NameId> =
            per_module[index].iter().flat_map(|d| d.consts().into_iter().map(|c| c.name)).collect();
        let mut also_holds: Vec<NameId> = Vec::new();
        for entry in &entries {
            if let Entry::Consts { names, .. } = entry {
                for &constant in names {
                    if declared.contains(&constant) {
                        continue;
                    }
                    if kept.contains(&constant) {
                        also_holds.push(constant);
                    } else if !left_out.contains(&constant) {
                        left_out.insert(constant);
                        dropped[index].push(constant);
                    }
                }
            }
        }
        let about_kept = |entry: &Entry| subject(entry).is_none_or(|name| !left_out.contains(&name));
        // One mark for the constants the module declares for metaprograms
        // and the ones it lists that are not in the environment at all.
        let mut marked: Vec<NameId> = std::mem::take(&mut dropped[index]);
        for entry in &entries {
            if let Entry::Meta(names) = entry {
                marked.extend(names.iter().copied());
            }
        }
        entries.retain(|e| !matches!(e, Entry::Consts { .. } | Entry::Meta(_)) && about_kept(e));
        if !marked.is_empty() {
            entries.push(Entry::Meta(marked));
        }
        let aux = if module.info.is_module {
            // What importers see: the constants of the exported view with
            // their kinds there, and the entries that are in it.
            let shown = shown.unwrap_or_default();
            let mut kinds: FxHashMap<NameId, ConstKind> = FxHashMap::default();
            for entry in &shown {
                if let Entry::Consts { names, kinds: k } = entry {
                    kinds.extend(names.iter().copied().zip(k.iter().copied()));
                }
            }
            // The names left out stay taken in both views.
            let mut exported_entries: Vec<Entry> =
                shown.into_iter().filter(|e| !matches!(e, Entry::Consts { .. } | Entry::Meta(_))).collect();
            exported_entries.extend(entries.iter().filter(|e| matches!(e, Entry::Meta(_))).cloned());
            ModuleAux { exported: Some(kinds), entries, exported_entries: Some(exported_entries), also_holds }
        } else {
            ModuleAux { exported: None, entries, exported_entries: None, also_holds }
        };
        env.add_module(name, module.info.is_module, &module.info.imports, &per_module[index], &aux).map_err(HostError)?;
        per_module[index] = Vec::new();
    }
    meter.lap("build: tables");

    // The data elaboration reads, beside the pack: the names it mentions enter the environment's table before the
    // pack is written.
    if let Some(parent) = out.parent() {
        std::fs::create_dir_all(parent).map_err(|e| HostError(format!("{}: {e}", parent.display())))?;
    }
    let elab_stamp = crate::elab_data::stamp_of(&elab_meta)?;
    crate::elab_data::build(&env, &elab_meta, &crate::elab_data::dir_of(out), elab_stamp)?;
    meter.lap("build: elaboration data");

    let module_names: Vec<NameId> = modules.iter().map(|m| m.info.name).collect();
    let (syntax, syntax_entries, modules_without_source) =
        syntax_table(store, &module_names, &source_roots(workspace, host));
    meter.lap("scan: syntax of the sources");

    // The sources of the modules, read for their macros.  The readers take
    // the pack as it is so far from a draft of it.
    let parser_state = std::fs::read(&parser).map_err(|e| HostError(format!("{}: {e}", parser.display())))?;
    if let Some(parent) = out.parent() {
        std::fs::create_dir_all(parent).map_err(|e| HostError(format!("{}: {e}", parent.display())))?;
    }
    let draft = out.with_extension(format!("draft{}", std::process::id()));
    let unfinished = PackInfo { identity: [0; 32], checked: false, manifest: "{}".to_string() };
    pack::write(&env, &unfinished, pack::Extras { syntax: &syntax, parser: &parser_state, macros: &[] }, &draft)
        .map_err(|e| HostError(format!("{}: {e}", draft.display())))?;
    // The commands of libraries that define notations are read as Shomei knows them where their code is known.
    let known = crate::catalog::make(workspace, out, options.threads)
        .and_then(|_| std::fs::copy(crate::catalog::file_of(out), crate::catalog::file_of(&draft)).map_err(|e| HostError(format!("{}: {e}", draft.display()))));
    let read = known.and_then(|_| read_sources(&draft, &source_roots(workspace, host), options.threads));
    let _ = std::fs::remove_file(&draft);
    let _ = std::fs::remove_file(crate::catalog::file_of(&draft));
    let (macros, sources) = read?;
    meter.lap("read: sources of the dependencies");

    // What the pack was made from.
    let mut identity = Sha256::new();
    let mut manifest = String::from("{");
    let mut field = |key: &str, value: &str, manifest: &mut String| {
        identity.update(key.as_bytes());
        identity.update([0]);
        identity.update(value.as_bytes());
        identity.update([0]);
        if manifest.len() > 1 {
            manifest.push(',');
        }
        let mut quoted = Vec::new();
        shomei_store::json::write_string(value, &mut quoted);
        manifest.push_str(&format!("\"{key}\":{}", String::from_utf8_lossy(&quoted)));
    };
    field("lean", LEAN_VERSION, &mut manifest);
    field("shomei", env!("CARGO_PKG_VERSION"), &mut manifest);
    // The kernel that checked the declarations: a pack another version of it checked is made again.
    field("aitp", shomei_aitp::VERSION, &mut manifest);
    field("packFormat", &pack::FORMAT_VERSION.to_string(), &mut manifest);
    field("syntaxVersion", &shomei_elab::front::SYNTAX_VERSION.to_string(), &mut manifest);
    field("hostTool", &tool::version_id(), &mut manifest);
    field("host", host.kind.name(), &mut manifest);
    field("roots", &roots.join(" "), &mut manifest);
    let packages: Vec<String> =
        dependency_packages(workspace, roots).iter().map(|(name, contents)| format!("{name}@{contents}")).collect();
    field("packages", &packages.join(" "), &mut manifest);
    field("modules", &hex(&file_hash(&statements.modules)?), &mut manifest);
    field("statements", &hex(&file_hash(&statements.decls)?), &mut manifest);
    field("auxPrivate", &hex(&file_hash(&aux_private)?), &mut manifest);
    field("auxExported", &hex(&file_hash(&aux_exported)?), &mut manifest);
    field("parser", &hex(&file_hash(&parser)?), &mut manifest);
    field("macros", &hex(&Sha256::digest(&macros)), &mut manifest);
    field("elabData", &format!("{elab_stamp:016x}"), &mut manifest);
    field("checked", if options.check { "true" } else { "false" }, &mut manifest);
    let checked_decls = if options.check { std::fs::read_to_string(exports.join("decls.sha256")).ok() } else { None };
    field("decls", checked_decls.as_deref().unwrap_or("unchecked"), &mut manifest);
    field("axioms", if axioms_known { "recorded" } else { "unknown" }, &mut manifest);
    manifest.push('}');
    let info = PackInfo { identity: identity.finalize().into(), checked: options.check, manifest };

    pack::write(&env, &info, pack::Extras { syntax: &syntax, parser: &parser_state, macros: &macros }, out)
        .map_err(|e| HostError(format!("{}: {e}", out.display())))?;
    meter.lap("write: pack");

    Ok(PackReport {
        info,
        modules: env.module_count(),
        constants: env.const_count(),
        meta_only: meta.len(),
        not_exported: left_out.len(),
        terms: env.store.persistent_len(),
        instances: env.instance_count(),
        simp_entries: env.simp_count(),
        syntax_entries,
        modules_without_source,
        sources,
        bytes: std::fs::metadata(out).map(|m| m.len()).unwrap_or(0),
        timings: meter.stages,
    })
}
