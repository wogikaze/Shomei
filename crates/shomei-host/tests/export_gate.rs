//! M0.2 gate (`roadmap/milestones.md`): determinism of the host's exports
//! and what they say about visibility and scope.
//!
//! A small Lake project (`tests/fixtures/visibility`) with `module` files,
//! private declarations, exposed and unexposed bodies, global, scoped and
//! local instances and a named simp set is built by the host and exported
//! twice.  The exports must be the same bytes, and carry the visibility and
//! scope of every such declaration.
//!
//! The official Lean toolchain is required (`elan toolchain install
//! leanprover/lean4:v4.36.0`, or `SHOMEI_LEAN_HOME`).  Leap is used as well
//! when `SHOMEI_LEAP` names its binary.

use shomei_aitp::embed::{self, Base, Trust};
use shomei_host::{
    ExportRequest, Host, HostKind, Level, Workspace,
    read::{nat_key, read_aux, read_decls},
    workspace::{Glob, OptionValue},
};
use shomei_store::{
    Decl, NameId, Store,
    aux::{AuxInfo, ConstKind, Entry, Key, Reducibility, Scope, SimpEntry, SimpOrigin},
};
use std::{
    collections::{BTreeMap, HashMap},
    path::{Path, PathBuf},
    time::Duration,
};

const TIMEOUT: Duration = Duration::from_secs(900);

fn required() -> bool {
    std::env::var_os("SHOMEI_REQUIRE_GATES").is_some()
}

fn host() -> Option<Host> {
    match Host::discover(Some(HostKind::Lean)) {
        Ok(host) => Some(host),
        Err(e) => {
            assert!(!required(), "the official Lean toolchain is required: {e}");
            eprintln!("[host] NOT RUN: {e}");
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

/// A fresh copy of the fixture project, removed when dropped.
struct Project {
    dir: PathBuf,
}

impl Project {
    fn new(tag: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("shomei-m02-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        copy_dir(&Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/visibility"), &dir);
        Self { dir }
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

fn project_modules() -> Vec<String> {
    ["Vis", "Vis.Attr", "Vis.Basic", "Classic"].map(String::from).to_vec()
}

fn roots() -> Vec<String> {
    vec!["Vis".to_string(), "Classic".to_string()]
}

fn same_bytes(a: &Path, b: &Path) {
    let (x, y) = (std::fs::read(a).unwrap(), std::fs::read(b).unwrap());
    assert!(!x.is_empty(), "{} is empty", a.display());
    assert!(x == y, "{} and {} differ", a.display(), b.display());
}

struct Names<'s>(&'s Store);

impl Names<'_> {
    fn n(&self, dotted: &str) -> NameId {
        self.0.names.dotted(dotted)
    }

    /// The name Lean gives a private declaration of a module.
    fn private(&self, module: &str, name: &str) -> NameId {
        let names = &self.0.names;
        let prefix = names.num(names.append(names.dotted("_private"), names.dotted(module)), 0);
        names.append(prefix, names.dotted(name))
    }
}

fn consts_of(aux: &AuxInfo, module: NameId) -> HashMap<NameId, ConstKind> {
    let index = aux.module_index(module).expect("module");
    aux.entries_of(index)
        .find_map(|e| match e {
            Entry::Consts { names, kinds } => Some(names.iter().copied().zip(kinds.iter().copied()).collect()),
            _ => None,
        })
        .expect("constants of the module")
}

#[test]
fn the_project_is_resolved_from_its_configuration() {
    let Some(host) = host() else { return };
    let project = Project::new("resolve");
    let ws = Workspace::resolve(&project.dir, &host.lean).unwrap();
    assert_eq!(ws.package, "visibility");
    assert_eq!(ws.default_targets, ["Vis", "Classic"]);
    assert_eq!(ws.libs.iter().map(|l| l.name.as_str()).collect::<Vec<_>>(), ["Vis", "Classic"]);
    let vis = &ws.libs[0];
    assert_eq!(vis.globs, [Glob::One("Vis".into())]);
    // The package's options, then the library's own.
    assert_eq!(vis.options.get("autoImplicit"), Some(&OptionValue::Bool(false)));
    assert_eq!(vis.options.get("maxSynthPendingDepth"), Some(&OptionValue::Nat(3)));
    assert_eq!(ws.libs[1].options.get("maxSynthPendingDepth"), None);
    // A library's modules are its roots and what they import inside the project.
    let modules = ws.lib_modules(vis).unwrap();
    assert_eq!(modules.keys().map(String::as_str).collect::<Vec<_>>(), ["Vis", "Vis.Attr", "Vis.Basic"]);
    assert_eq!(ws.find_module("Vis.Basic").unwrap().1, ws.root.join("Vis/Basic.lean"));
    assert_eq!(ws.find_module("Classic").unwrap().0.name, "Classic");
    assert!(ws.find_module("Lean.Meta").is_none());

    // A configuration written in Lean is a program: the host evaluates it,
    // and the answer is the same project.
    let lean_config = Project::new("resolve-lean");
    std::fs::remove_file(lean_config.dir.join("lakefile.toml")).unwrap();
    std::fs::write(
        lean_config.dir.join("lakefile.lean"),
        r#"import Lake
open Lake DSL

package visibility where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib Vis where
  leanOptions := #[⟨`maxSynthPendingDepth, .ofNat 3⟩]

@[default_target]
lean_lib Classic
"#,
    )
    .unwrap();
    let from_lean = Workspace::resolve(&lean_config.dir, &host.lean).unwrap();
    assert_eq!(from_lean.package, ws.package);
    assert_eq!(from_lean.default_targets, ws.default_targets);
    assert_eq!(from_lean.libs.len(), 2);
    for (a, b) in from_lean.libs.iter().zip(&ws.libs) {
        assert_eq!((&a.name, &a.roots, &a.globs, &a.options), (&b.name, &b.roots, &b.globs, &b.options));
    }

    // Another Lean version is refused before anything is run.
    std::fs::write(project.dir.join("lean-toolchain"), "leanprover/lean4:v4.35.0\n").unwrap();
    let e = Workspace::resolve(&project.dir, &host.lean).unwrap_err();
    assert!(e.0.contains("supports `leanprover/lean4:v4.36.0` only"), "{e}");
}

#[test]
fn exports_are_deterministic_and_carry_visibility_and_scope() {
    let Some(host) = host() else { return };
    let project = Project::new("lean");
    let ws = Workspace::resolve(&project.dir, &host.lean).unwrap();
    let built = host.build(&ws, &[], TIMEOUT).unwrap();
    assert!(built.success, "the host failed to build the fixture:\n{}", built.diagnostics());

    let request = ExportRequest { roots: roots(), only: Some(project_modules()), ..ExportRequest::default() };
    let out = project.dir.join("out");
    let mut runs = Vec::new();
    for run in ["a", "b"] {
        let dir = out.join(run);
        let files = host.export_decls(&ws, &request, &dir, TIMEOUT).unwrap();
        let exported = dir.join("aux.exported.ndjson");
        let private = dir.join("aux.private.ndjson");
        // The exported view exists for files of the module system only: a
        // file outside of it cannot be imported by a `module`, and shows
        // everything to the files that can import it.
        let modules_only = ExportRequest { roots: vec!["Vis".to_string()], ..request.clone() };
        host.export_aux(&ws, &modules_only, Level::Exported, &exported, TIMEOUT).unwrap();
        let e = host.export_aux(&ws, &request, Level::Exported, &dir.join("refused.ndjson"), TIMEOUT).unwrap_err();
        assert!(e.0.contains("cannot import non-`module` Classic from `module`"), "{e}");
        host.export_aux(&ws, &request, Level::Private, &private, TIMEOUT).unwrap();
        runs.push((files, exported, private));
    }
    // Twice the same bytes: declarations, modules, and both views.
    same_bytes(&runs[0].0.decls, &runs[1].0.decls);
    same_bytes(&runs[0].0.modules, &runs[1].0.modules);
    same_bytes(&runs[0].1, &runs[1].1);
    same_bytes(&runs[0].2, &runs[1].2);

    let store = Store::new();
    let names = Names(&store);
    let (files, exported, private) = &runs[0];

    // The declarations: every constant of the project, private ones and
    // bodies included, each attributed to its module.
    let mut by_module: BTreeMap<u32, Vec<Decl>> = BTreeMap::new();
    let modules = read_decls(&store, files, |module, decl| {
        by_module.entry(module).or_default().push(decl);
        Ok(())
    })
    .unwrap();
    let index_of = |name: &str| modules.iter().position(|m| m.info.name == names.n(name)).unwrap() as u32;
    let (basic, attr, classic, vis) = (index_of("Vis.Basic"), index_of("Vis.Attr"), index_of("Classic"), index_of("Vis"));
    assert_eq!(by_module.keys().copied().collect::<Vec<_>>().len(), 3, "Vis itself declares nothing");
    assert!(by_module.contains_key(&attr) && !by_module.contains_key(&vis));
    assert!(modules[basic as usize].info.is_module && !modules[classic as usize].info.is_module);
    let import = &modules[basic as usize].info.imports;
    assert!(import.iter().any(|i| i.module == names.n("Vis.Attr") && i.exported && !i.all && !i.meta));
    // Modules outside the request contribute no records but are listed.
    let init = index_of("Init.Prelude");
    assert_eq!(modules[init as usize].records, 0);
    assert!(modules[init as usize].constants > 1000);

    let find = |module: u32, name: NameId| {
        by_module[&module].iter().find(|d| d.consts().iter().any(|c| c.name == name)).cloned()
    };
    let secret = names.private("Vis.Basic", "secretConst");
    assert!(matches!(find(basic, secret), Some(Decl::Def { .. })), "the private definition is exported in full");
    assert!(matches!(find(basic, names.n("hiddenInc")), Some(Decl::Def { .. })));
    assert!(matches!(find(basic, names.n("hiddenInc_self")), Some(Decl::Thm { .. })));
    assert!(matches!(find(basic, names.n("Point.rec")), Some(Decl::Inductive { .. })));
    assert!(matches!(find(basic, names.private("Vis.Basic", "notPublic")), Some(Decl::Def { .. })));
    assert!(matches!(find(classic, names.private("Classic", "classicSecret")), Some(Decl::Def { .. })));
    // Binder names and binder information survive (they are part of S2).
    let Some(Decl::Thm { val, .. }) = find(basic, names.n("exposedInc_eq")) else { panic!() };
    let terms = shomei_store::Terms::new(&store);
    assert!(shomei_store::debug_expr(&terms, val.ty).starts_with("(∀ (n : Nat), "));

    // The exported view: what importers see.
    let pub_aux = read_aux(&store, exported).unwrap();
    let priv_aux = read_aux(&store, private).unwrap();
    let pub_consts = consts_of(&pub_aux, names.n("Vis.Basic"));
    let priv_consts = consts_of(&priv_aux, names.n("Vis.Basic"));
    // Private declarations are absent from it.
    assert!(!pub_consts.contains_key(&secret) && priv_consts.contains_key(&secret));
    assert!(!pub_consts.contains_key(&names.private("Vis.Basic", "notPublic")));
    assert!(!pub_consts.contains_key(&names.private("Vis.Basic", "secret_eq")));
    // A definition without `@[expose]` and a theorem are axioms to importers.
    assert_eq!(pub_consts[&names.n("hiddenInc")], ConstKind::Axiom);
    assert_eq!(priv_consts[&names.n("hiddenInc")], ConstKind::Def);
    assert_eq!(pub_consts[&names.n("hiddenInc_self")], ConstKind::Axiom);
    assert_eq!(priv_consts[&names.n("hiddenInc_self")], ConstKind::Thm);
    // Exposed bodies, abbreviations, instances and projections stay definitions.
    for exposed in ["exposedInc", "abbrevInc", "instTagNat", "Point.x", "Scoped.instTagBool"] {
        assert_eq!(pub_consts[&names.n(exposed)], ConstKind::Def, "{exposed}");
    }
    assert_eq!(pub_consts[&names.n("Point")], ConstKind::Induct);
    // A file outside the module system shows everything, in its only view.
    assert!(pub_aux.module_index(names.n("Classic")).is_none());
    let classic_pub = consts_of(&priv_aux, names.n("Classic"));
    assert_eq!(classic_pub[&names.n("classicInc")], ConstKind::Def);
    assert_eq!(classic_pub[&names.n("classicInc_pos")], ConstKind::Thm);
    assert_eq!(classic_pub[&names.private("Classic", "classicSecret")], ConstKind::Def);

    let entries = |aux: &AuxInfo, module: &str| -> Vec<Entry> {
        aux.entries_of(aux.module_index(names.n(module)).unwrap()).cloned().collect()
    };
    let basic_pub = entries(&pub_aux, "Vis.Basic");
    let basic_priv = entries(&priv_aux, "Vis.Basic");

    // Instances: the global ones with their priorities, the scoped one with
    // its namespace, and no entry for the local one.
    let instances: BTreeMap<String, (u32, Scope, Vec<Key>)> = basic_pub
        .iter()
        .filter_map(|e| match e {
            Entry::Instance(i) => Some((store.names.display(i.name), (i.priority, i.scope, i.keys.clone()))),
            _ => None,
        })
        .collect();
    assert_eq!(instances["instTagNat"].0, 1000);
    assert_eq!(instances["instTagNat"].1, Scope::Global);
    assert_eq!(instances["instTagNat"].2, [Key::Const(names.n("Tag"), 1), Key::Const(names.n("Nat"), 0)]);
    assert_eq!(instances["instTagNatLow"].0, 100, "`priority := low`");
    assert_eq!(instances["Scoped.instTagBool"].1, Scope::Namespace(names.n("Scoped")));
    assert!(!instances.contains_key("instTagUnit"), "a local instance is not registered for importers");
    assert!(pub_consts.contains_key(&names.n("instTagUnit")), "but its constant exists");
    let classic_instances: Vec<Vec<Key>> = entries(&priv_aux, "Classic")
        .iter()
        .filter_map(|e| match e {
            Entry::Instance(i) => Some(i.keys.clone()),
            _ => None,
        })
        .collect();
    assert_eq!(classic_instances, [vec![Key::Const(names.n("Inhabited"), 1), Key::Const(names.n("Fin"), 1), nat_key(3)]]);

    // Simp sets: the default one and the named one, each with its own
    // theorems; the private theorem only in the private view.
    let simp = |entries: &[Entry], set: &str| -> Vec<String> {
        let mut out: Vec<String> = entries
            .iter()
            .filter_map(|e| match e {
                Entry::Simp { set: s, scope: Scope::Global, entry: SimpEntry::Thm(t) } if *s == names.n(set) => {
                    match t.origin {
                        Some(SimpOrigin::Decl { name, post: true, inv: false }) => Some(store.names.display(name)),
                        _ => None,
                    }
                }
                _ => None,
            })
            .collect();
        out.sort();
        out
    };
    assert_eq!(simp(&basic_pub, "vis_simp"), ["tag_nat"]);
    assert!(simp(&basic_pub, "simp").contains(&"exposedInc_eq".to_string()));
    assert!(!simp(&basic_pub, "simp").contains(&"tag_nat".to_string()));
    let secret_eq = store.names.display(names.private("Vis.Basic", "secret_eq"));
    assert!(!simp(&basic_pub, "simp").contains(&secret_eq));
    assert!(simp(&basic_priv, "simp").contains(&secret_eq));
    let exposed_eq = basic_pub
        .iter()
        .find_map(|e| match e {
            Entry::Simp { entry: SimpEntry::Thm(t), .. } if t.proof == Some(names.n("exposedInc_eq")) => Some(t.clone()),
            _ => None,
        })
        .unwrap();
    assert_eq!(exposed_eq.keys, [Key::Const(names.n("exposedInc"), 1), Key::Star]);
    assert!(exposed_eq.rfl && exposed_eq.post && !exposed_eq.perm && exposed_eq.priority == 1000);

    // Reducibility, classes, structures, protected names and namespaces.
    let has = |entries: &[Entry], wanted: &Entry| entries.iter().any(|e| e == wanted);
    assert!(has(&basic_pub, &Entry::Reducibility { name: names.n("abbrevInc"), status: Reducibility::Reducible }));
    assert!(has(&basic_pub, &Entry::Reducibility { name: names.n("hiddenInc"), status: Reducibility::Irreducible }));
    assert!(has(&basic_pub, &Entry::Reducibility { name: names.n("instTagNat"), status: Reducibility::InstanceReducible }));
    assert!(has(&basic_pub, &Entry::Class { name: names.n("Tag"), out_params: vec![] }));
    assert!(has(&basic_pub, &Entry::Namespace(names.n("Scoped"))));
    let point = basic_pub
        .iter()
        .find_map(|e| match e {
            Entry::Structure { name, field_names, fields, parents } if *name == names.n("Point") => {
                Some((field_names.clone(), fields.clone(), parents.clone()))
            }
            _ => None,
        })
        .unwrap();
    assert_eq!(point.0, [names.n("x"), names.n("y")]);
    assert!(point.1.iter().any(|f| f.name == names.n("y") && f.proj == names.n("Point.y")));
    assert!(point.2.is_empty());
    assert!(has(&entries(&priv_aux, "Classic"), &Entry::Protected(names.n("Nat.classic_zero_lt_one"))));
}

/// V1: chosen declarations are exported with the declarations they depend
/// on, deterministically, as an environment a kernel accepts on its own.
#[test]
fn chosen_declarations_are_exported_with_their_dependencies() {
    let Some(host) = host() else { return };
    let project = Project::new("targets");
    let ws = Workspace::resolve(&project.dir, &host.lean).unwrap();
    let built = host.build(&ws, &[], TIMEOUT).unwrap();
    assert!(built.success, "{}", built.diagnostics());

    // `funext` brings in the quotient, whose four constants the kernel
    // takes in a fixed order.
    let targets = ["exposedInc_eq", "classicInc_pos", "Point.rec", "funext"]
        .map(|n| format!("[{}]", n.split('.').map(|p| format!("\"{p}\"")).collect::<Vec<_>>().join(",")))
        .to_vec();
    let request = ExportRequest { roots: roots(), targets: Some(targets), ..ExportRequest::default() };
    let a = host.export_decls(&ws, &request, &project.dir.join("out/a"), TIMEOUT).unwrap();
    let b = host.export_decls(&ws, &request, &project.dir.join("out/b"), TIMEOUT).unwrap();
    same_bytes(&a.decls, &b.decls);

    let store = Store::new();
    let names = Names(&store);
    let mut declared = Vec::new();
    read_decls(&store, &a, |_, decl| {
        declared.extend(decl.consts().iter().map(|c| c.name));
        Ok(())
    })
    .unwrap();
    for wanted in
        ["exposedInc_eq", "exposedInc", "classicInc_pos", "classicInc", "Point", "Point.mk", "Point.rec", "Nat", "Eq", "Quot.lift"]
    {
        assert!(declared.contains(&names.n(wanted)), "{wanted} is missing from the closure");
    }
    // Nothing the targets do not depend on.
    assert!(!declared.contains(&names.n("hiddenInc")) && !declared.contains(&names.n("Tag")));
    assert!(declared.len() < 2000, "the closure has {} constants", declared.len());

    // The closure is a complete environment: the kernel accepts it by itself.
    let text = std::fs::read(&a.decls).unwrap();
    let count = embed::with_stack(move || Base::from_ndjson(&text[..], Trust::Check).map(|b| b.declarations()))
        .unwrap_or_else(|e| panic!("the kernel rejects the exported closure: {}", e.message));
    assert!(count > 20);

    // An unknown name is an error, not an empty export.
    let bad = ExportRequest { roots: roots(), targets: Some(vec![r#"["noSuchConstant"]"#.to_string()]), ..ExportRequest::default() };
    let e = host.export_decls(&ws, &bad, &project.dir.join("out/c"), TIMEOUT).unwrap_err();
    assert!(e.0.contains("unknown constant noSuchConstant"), "{e}");
}

/// V2 and V9 on the fixture: Leap builds the project, runs the same host
/// tool, and writes the same declarations and auxiliary information as the
/// official toolchain.
#[test]
fn leap_exports_what_lean_exports() {
    let Some(lean) = host() else { return };
    let Ok(leap) = lean.with_kind(HostKind::Leap) else {
        assert!(!required(), "Leap is required: set SHOMEI_LEAP to its binary");
        eprintln!("[host] NOT RUN: Leap is not installed (set SHOMEI_LEAP)");
        return;
    };
    let store = Store::new();
    let export = |host: &Host, tag: &str| {
        let project = Project::new(tag);
        let ws = Workspace::resolve(&project.dir, &host.lean).unwrap();
        let built = host.build(&ws, &[], TIMEOUT).unwrap();
        assert!(built.success, "{} failed to build the fixture:\n{}", host.kind.name(), built.diagnostics());
        let request = ExportRequest { roots: roots(), only: Some(project_modules()), ..ExportRequest::default() };
        let out = project.dir.join("out");
        let files = host.export_decls(&ws, &request, &out, TIMEOUT).unwrap();
        let mut decls: Vec<(NameId, Decl)> = Vec::new();
        let modules = read_decls(&store, &files, |module, decl| {
            decls.push((NameId(module), decl));
            Ok(())
        })
        .unwrap();
        // Key each declaration by the name of its module: indices differ
        // between hosts, which load different sets of modules.
        let decls: Vec<(NameId, Decl)> =
            decls.into_iter().map(|(m, d)| (modules[m.0 as usize].info.name, d)).collect();
        let aux_path = out.join("aux.private.ndjson");
        host.export_aux(&ws, &request, Level::Private, &aux_path, TIMEOUT).unwrap();
        let aux = read_aux(&store, &aux_path).unwrap();
        let mut entries: Vec<(NameId, Entry)> =
            aux.entries.iter().map(|(m, e)| (aux.modules[*m as usize].name, e.clone())).collect();
        entries.sort_by_key(|(m, e)| (m.0, format!("{e:?}")));
        (decls, entries)
    };
    let (lean_decls, lean_aux) = export(&lean, "v9-lean");
    let (leap_decls, leap_aux) = export(&leap, "v9-leap");
    // The comparison of the subset guarantee: names, kinds, universe
    // parameters, types with their binders, and values up to proofs.  The
    // proofs of theorems may differ, and do (in the names of some binders).
    assert_eq!(lean_decls.len(), leap_decls.len());
    let theorems: std::collections::HashSet<NameId> = lean_decls
        .iter()
        .chain(&leap_decls)
        .filter_map(|(_, d)| matches!(d, Decl::Thm { .. }).then(|| d.main_name()))
        .collect();
    let is_theorem = |c: NameId| theorems.contains(&c);
    let mut comparison = shomei_store::s2::Comparison::new(&store, &is_theorem);
    let mut differing_proofs = 0;
    for ((module_a, a), (module_b, b)) in lean_decls.iter().zip(&leap_decls) {
        assert_eq!(module_a, module_b);
        let mismatches = comparison.compare(a, b);
        assert!(mismatches.is_empty(), "{}: {mismatches:?}", store.names.display(a.main_name()));
        differing_proofs += (a != b) as usize;
    }
    eprintln!("[host] {} declarations agree between Lean and Leap; {differing_proofs} proofs differ", lean_decls.len());
    // Leap does not give access to the entries of Lean's namespace registry
    // (an extension private to Lean, which the tool reads by its saved
    // name).  Every other kind of entry is the same.
    let is_namespace = |e: &(NameId, Entry)| matches!(e.1, Entry::Namespace(_));
    assert!(lean_aux.iter().any(is_namespace) && !leap_aux.iter().any(is_namespace));
    let lean_aux: Vec<_> = lean_aux.into_iter().filter(|e| !is_namespace(e)).collect();
    assert!(lean_aux.len() > 40);
    let render = |(module, entry): &(NameId, Entry)| format!("{}: {entry:?}", store.names.display(*module));
    let only_lean: Vec<String> = lean_aux.iter().filter(|e| !leap_aux.contains(e)).map(render).collect();
    let only_leap: Vec<String> = leap_aux.iter().filter(|e| !lean_aux.contains(e)).map(render).collect();
    assert!(
        only_lean.is_empty() && only_leap.is_empty(),
        "the hosts disagree on the auxiliary information\n only Lean:\n  {}\n only Leap:\n  {}",
        only_lean.join("\n  "),
        only_leap.join("\n  ")
    );
}
