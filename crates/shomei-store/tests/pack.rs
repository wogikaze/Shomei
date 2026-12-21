//! M0.3 gate, isolation part (`roadmap/milestones.md`): a file sees the
//! declarations, instances and simp theorems of its import closure and
//! nothing else, also after the environment went through a pack.

use rustc_hash::FxHashMap;
use shomei_store::{
    BinderInfo, Decl, ExprId, NameId, Store, Terms,
    aux::{ConstKind, Entry, Import, Instance, Key, Reducibility, Scope, SimpEntry, SimpOrigin, SimpTheorem},
    decl::{ConstVal, Hints, Safety},
    env::{Access, Env, ImportOf, ModuleAux, fact},
    ndjson,
    pack::{self, PackInfo, TRIE_INSTANCES, TRIE_SIMP_POST, key_rows},
};
use std::path::PathBuf;

struct Build<'e> {
    env: &'e Env,
}

impl Build<'_> {
    fn n(&self, dotted: &str) -> NameId {
        self.env.store.names.dotted(dotted)
    }

    fn store(&self) -> &Store {
        &self.env.store
    }

    fn constant(&self, name: &str) -> ExprId {
        let mut t = Terms::new(self.store());
        let e = t.const_with(self.n(name), &[]);
        t.promote(e)
    }

    fn sort(&self, level: u32) -> ExprId {
        let mut t = Terms::new(self.store());
        let e = t.sort(self.store().levels.of_nat(level));
        t.promote(e)
    }

    fn app(&self, f: ExprId, x: ExprId) -> ExprId {
        let mut t = Terms::new(self.store());
        let e = t.app(f, x);
        t.promote(e)
    }

    fn axiom(&self, name: &str, ty: ExprId) -> Decl {
        Decl::Axiom { val: ConstVal { name: self.n(name), lparams: vec![], ty }, is_unsafe: false }
    }

    fn def(&self, name: &str, ty: ExprId, value: ExprId) -> Decl {
        Decl::Def {
            val: ConstVal { name: self.n(name), lparams: vec![], ty },
            value,
            hints: Hints::Regular(1),
            safety: Safety::Safe,
            all: vec![self.n(name)],
        }
    }

    fn thm(&self, name: &str, ty: ExprId, value: ExprId) -> Decl {
        Decl::Thm { val: ConstVal { name: self.n(name), lparams: vec![], ty }, value: Some(value), all: vec![self.n(name)] }
    }

    fn instance(&self, name: &str, class: &str, arg: &str, scope: Scope) -> Entry {
        Entry::Instance(Instance {
            name: self.n(name),
            priority: 1000,
            keys: vec![Key::Const(self.n(class), 1), Key::Const(self.n(arg), 0)],
            synth_order: vec![],
            scope,
        })
    }

    fn simp(&self, thm: &str, head: &str) -> Entry {
        Entry::Simp {
            set: self.n("simp"),
            scope: Scope::Global,
            entry: SimpEntry::Thm(SimpTheorem {
                keys: vec![Key::Const(self.n(head), 0)],
                lparams: vec![],
                proof: Some(self.n(thm)),
                priority: 1000,
                post: true,
                perm: false,
                origin: Some(SimpOrigin::Decl { name: self.n(thm), post: true, inv: false }),
                rfl: false,
                backward_rfl: false,
            }),
        }
    }

    fn import(&self, module: &str, exported: bool, all: bool) -> Import {
        Import { module: self.n(module), all, exported, meta: false }
    }
}

/// An environment of a common base and two modules that do not know each
/// other, plus a chain of module-system files for the visibility rules.
fn build(env: &Env) {
    let b = Build { env };
    let ty = b.sort(1);
    let nat = b.constant("Nat");
    let tag = b.constant("Tag");
    let tag_nat = b.app(tag, nat);
    let prop = b.sort(0);

    // Base: outside the module system.
    let base = vec![
        b.axiom("Nat", ty),
        b.axiom("Nat.zero", nat),
        b.axiom("Tag", {
            let mut t = Terms::new(b.store());
            let e = t.pi(b.n("α"), BinderInfo::Default, ty, ty);
            t.promote(e)
        }),
        b.axiom("P", prop),
    ];
    let base_aux = ModuleAux {
        exported: None,
        entries: vec![Entry::Class { name: b.n("Tag"), out_params: vec![] }, Entry::Namespace(b.n("Nat"))],
        exported_entries: None,
        also_holds: vec![],
    };
    env.add_module(b.n("Base"), false, &[], &base, &base_aux).unwrap();

    // A and B import Base and nothing of each other.  Both declare `clash`.
    for (module, tag_inst) in [("A", "instTagA"), ("B", "instTagB")] {
        let lower = module.to_lowercase();
        let decls = vec![
            b.def(&lower, nat, b.constant("Nat.zero")),
            b.axiom(tag_inst, tag_nat),
            b.axiom(&format!("{lower}_eq"), b.constant("P")),
            b.def("clash", if module == "A" { nat } else { prop }, if module == "A" { b.constant("Nat.zero") } else { b.constant("P") }),
        ];
        let aux = ModuleAux {
            exported: None,
            entries: vec![
                b.instance(tag_inst, "Tag", "Nat", Scope::Global),
                b.simp(&format!("{lower}_eq"), &lower),
                Entry::Reducibility { name: b.n(&lower), status: Reducibility::Reducible },
            ],
            exported_entries: None,
            also_holds: vec![],
        };
        env.add_module(b.n(module), false, &[b.import("Base", true, false)], &decls, &aux).unwrap();
    }
    // Holder imports Base alone and holds the constant `a` that A declared
    // (as Lean makes an equation lemma again in every module that refers
    // to it): `a` is seen through Holder as well, as the same unit.
    let holder_aux = ModuleAux { also_holds: vec![b.n("a"), b.n("nowhere")], ..ModuleAux::default() };
    env.add_module(b.n("Holder"), false, &[b.import("Base", true, false)], &[], &holder_aux).unwrap();
    {
        let through = |module: &str| {
            let view = env.view(false, &[ImportOf { module: b.n(module), all: false, exported: false }]).unwrap();
            env.find_const(&view, b.n("a")).map(|c| c.row.unit)
        };
        assert_eq!(through("Base"), None);
        assert!(through("A").is_some());
        assert_eq!(through("Holder"), through("A"));
        assert_eq!(through("B"), None);
        let view = env.view(false, &[ImportOf { module: b.n("Holder"), all: false, exported: false }]).unwrap();
        assert!(env.find_const(&view, b.n("nowhere")).is_none());
    }

    // M1: a `module` file with a private constant, a definition whose body
    // is not exposed, a theorem, a scoped instance and a private simp theorem.
    let m1 = vec![
        b.def("M1.exposed", nat, b.constant("Nat.zero")),
        b.def("M1.hidden", nat, b.constant("Nat.zero")),
        b.def("_private.M1.0.secret", nat, b.constant("Nat.zero")),
        b.thm("M1.thm", b.constant("P"), b.constant("P")),
        b.axiom("M1.Scoped.inst", tag_nat),
        b.axiom("_private.M1.0.secret_eq", b.constant("P")),
    ];
    let exported: FxHashMap<NameId, ConstKind> = [
        ("M1.exposed", ConstKind::Def),
        ("M1.hidden", ConstKind::Axiom),
        ("M1.thm", ConstKind::Axiom),
        ("M1.Scoped.inst", ConstKind::Axiom),
    ]
    .map(|(n, k)| (b.n(n), k))
    .into_iter()
    .collect();
    let scoped = b.instance("M1.Scoped.inst", "Tag", "Nat", Scope::Namespace(b.n("M1.Scoped")));
    let secret_simp = b.simp("_private.M1.0.secret_eq", "_private.M1.0.secret");
    let m1_aux = ModuleAux {
        exported: Some(exported),
        entries: vec![scoped.clone(), secret_simp],
        exported_entries: Some(vec![scoped]),
        also_holds: vec![],
    };
    env.add_module(b.n("M1"), true, &[], &m1, &m1_aux).unwrap();
    // M2 imports M1 privately, M3 imports M2 publicly, M4 imports M3 publicly.
    let empty = ModuleAux { exported: Some(FxHashMap::default()), ..ModuleAux::default() };
    env.add_module(b.n("M2"), true, &[b.import("M1", false, false)], &[], &empty).unwrap();
    env.add_module(b.n("M3"), true, &[b.import("M2", true, false)], &[], &empty).unwrap();
    env.add_module(b.n("M4"), true, &[b.import("M3", true, false)], &[], &empty).unwrap();
}

fn import(env: &Env, module: &str) -> ImportOf {
    ImportOf { module: env.store.names.dotted(module), all: false, exported: false }
}

/// The names of the instances and simp theorems a view sees.
fn visible(env: &Env, view: &shomei_store::env::View, open: &[&str]) -> (Vec<String>, Vec<String>) {
    let open: Vec<NameId> = open.iter().map(|n| env.store.names.dotted(n)).collect();
    let is_open = |ns: NameId| open.contains(&ns);
    let mut instances: Vec<String> = (0..env.instance_count() as u32)
        .map(|i| env.instance(i))
        .filter(|row| env.instance_visible(view, row, &is_open))
        .map(|row| env.store.names.display(row.name))
        .collect();
    let mut simps: Vec<String> = (0..env.simp_count() as u32)
        .map(|i| env.simp(i))
        .filter(|row| env.simp_visible(view, row, &is_open))
        .map(|row| env.store.names.display(row.decl))
        .collect();
    instances.sort();
    simps.sort();
    (instances, simps)
}

fn check_isolation(env: &Env) {
    let n = |s: &str| env.store.names.dotted(s);
    let view_a = env.view(false, &[import(env, "A")]).unwrap();
    let view_b = env.view(false, &[import(env, "B")]).unwrap();

    // Importing A: A and Base, nothing of B.
    assert_eq!(view_a.len(), 2);
    assert!(env.find_const(&view_a, n("a")).is_some());
    assert!(env.find_const(&view_a, n("Nat")).is_some());
    assert!(env.find_const(&view_a, n("b")).is_none());
    assert!(env.find_const(&view_a, n("instTagB")).is_none());
    assert!(env.find_const(&view_a, n("b_eq")).is_none());
    assert_eq!(visible(env, &view_a, &[]), (vec!["instTagA".to_string()], vec!["a_eq".to_string()]));
    assert_eq!(env.reducibility(&view_a, n("a")), Reducibility::Reducible);
    assert_eq!(env.reducibility(&view_a, n("b")), Reducibility::Semireducible);

    // And the other way around.
    assert!(env.find_const(&view_b, n("b")).is_some());
    assert!(env.find_const(&view_b, n("a")).is_none());
    assert_eq!(visible(env, &view_b, &[]), (vec!["instTagB".to_string()], vec!["b_eq".to_string()]));

    // A name both declare is, in each view, the one of the module it sees.
    let clash_a = env.find_const(&view_a, n("clash")).unwrap();
    let clash_b = env.find_const(&view_b, n("clash")).unwrap();
    assert_ne!(clash_a.row.ty, clash_b.row.ty);
    assert_eq!(env.module(clash_a.row.module).name, n("A"));
    assert_eq!(env.module(clash_b.row.module).name, n("B"));

    // Facts follow the same rule.
    assert!(env.has_fact(&view_a, n("Tag"), fact::CLASS));
    assert!(env.has_fact(&view_a, n("instTagA"), fact::INSTANCE));
    assert!(!env.has_fact(&view_a, n("instTagB"), fact::INSTANCE));
    assert!(env.has_fact(&view_a, n("Nat"), fact::NAMESPACE));
    let nothing = env.view(false, &[]).unwrap();
    assert!(nothing.is_empty() && env.find_const(&nothing, n("Nat")).is_none());
    assert!(env.view(false, &[import(env, "NoSuchModule")]).is_err());
}

fn check_module_system(env: &Env) {
    let n = |s: &str| env.store.names.dotted(s);
    let secret = n("_private.M1.0.secret");

    // A file outside the module system sees everything it imports, however indirectly.
    let classic = env.view(false, &[import(env, "M4")]).unwrap();
    for module in ["M1", "M2", "M3", "M4"] {
        assert_eq!(classic.access(env.module_index(n(module)).unwrap()), Access::All, "{module}");
    }
    assert!(env.find_const(&classic, secret).is_some());
    let hidden = env.find_const(&classic, n("M1.hidden")).unwrap();
    assert!(!hidden.body_hidden && hidden.value().is_some() && hidden.kind() == ConstKind::Def);
    assert_eq!(env.find_const(&classic, n("M1.thm")).unwrap().kind(), ConstKind::Thm);
    assert_eq!(visible(env, &classic, &[]).1, ["_private.M1.0.secret_eq"]);

    // A `module` file sees what M1 exports: no private constant, no body
    // that is not exposed, theorems as axioms, no private simp theorem.
    let direct = env.view(true, &[import(env, "M1")]).unwrap();
    assert_eq!(direct.access(env.module_index(n("M1")).unwrap()), Access::Exported);
    assert!(env.find_const(&direct, secret).is_none());
    let hidden = env.find_const(&direct, n("M1.hidden")).unwrap();
    assert!(hidden.body_hidden && hidden.value().is_none() && hidden.kind() == ConstKind::Axiom);
    let exposed = env.find_const(&direct, n("M1.exposed")).unwrap();
    assert!(!exposed.body_hidden && exposed.value().is_some());
    assert_eq!(env.find_const(&direct, n("M1.thm")).unwrap().kind(), ConstKind::Axiom);
    assert!(visible(env, &direct, &[]).1.is_empty());
    // A scoped instance applies where its namespace is open.
    assert!(visible(env, &direct, &[]).0.is_empty());
    assert_eq!(visible(env, &direct, &["M1.Scoped"]).0, ["M1.Scoped.inst"]);

    // `import all` shows the private part of that module.
    let all = env.view(true, &[ImportOf { module: n("M1"), all: true, exported: false }]).unwrap();
    assert_eq!(all.access(env.module_index(n("M1")).unwrap()), Access::All);
    assert!(env.find_const(&all, secret).is_some());

    // Beyond the first step only public imports are followed: M4 reaches
    // M3 and M2, but M2 imports M1 privately.
    let chain = env.view(true, &[import(env, "M4")]).unwrap();
    let access = |m: &str| chain.access(env.module_index(n(m)).unwrap());
    assert_eq!((access("M4"), access("M3"), access("M2"), access("M1")), (Access::Exported, Access::Exported, Access::Exported, Access::None));
    assert!(env.find_const(&chain, n("M1.exposed")).is_none());

    // A `module` cannot import a file outside the module system.
    let e = env.view(true, &[import(env, "A")]).unwrap_err();
    assert!(e.contains("cannot import non-`module` A from `module`"), "{e}");
}

fn export(env: &Env) -> Vec<u8> {
    let mut out = Vec::new();
    let mut writer = ndjson::Writer::new(&env.store);
    for unit in 0..env.unit_count() as u32 {
        writer.decl(&env.decl(unit), &mut out);
    }
    out
}

fn temp(name: &str) -> PathBuf {
    std::env::temp_dir().join(format!("shomei-pack-{name}-{}.pack", std::process::id()))
}

#[test]
fn a_view_is_limited_to_its_import_closure() {
    let env = Env::new();
    build(&env);
    check_isolation(&env);
    check_module_system(&env);
    assert!(env.add_module(env.store.names.dotted("A"), false, &[], &[], &ModuleAux::default()).is_err());
}

#[test]
fn a_pack_holds_the_same_environment() {
    let env = Env::new();
    build(&env);
    let info = PackInfo { identity: [7; 32], checked: true, manifest: "{\"lean\":\"4.36.0\"}".to_string() };
    let path = temp("roundtrip");
    pack::write(&env, &info, pack::Extras { syntax: b"syntax table bytes", parser: b"parser state bytes", macros: b"macro bytes" }, &path).unwrap();

    let opened = pack::open(&path).unwrap();
    assert_eq!(opened.info, info);
    assert_eq!(opened.info.identity_hex(), "07".repeat(32));
    assert_eq!(opened.syntax.as_slice(), b"syntax table bytes");
    let penv = &opened.env;
    // Nothing is copied when a pack is opened: every term and name is the pack's.
    assert_eq!(penv.store.persistent_len(), penv.store.exprs().base_len() as usize);
    assert_eq!(penv.store.persistent_len(), env.store.persistent_len());
    assert_eq!(penv.store.names.len(), penv.store.names.nodes().base_len() as usize);
    assert_eq!(penv.module_count(), env.module_count());
    assert_eq!(penv.const_count(), env.const_count());

    // The same views of the same environment.
    check_isolation(penv);
    check_module_system(penv);
    // The same declarations, to the byte of their export.
    assert_eq!(export(penv), export(&env));
    // Reading declarations back interns no term.
    assert_eq!(penv.store.persistent_len(), penv.store.exprs().base_len() as usize);

    // The discrimination trees were built when the pack was written.
    let n = |s: &str| penv.store.names.dotted(s);
    let tries = &opened.tries;
    let root = tries.root(TRIE_INSTANCES, NameId::ANON).unwrap();
    let path_keys = key_rows(&penv.store, &[Key::Const(n("Tag"), 1), Key::Const(n("Nat"), 0)]);
    let found: Vec<String> =
        tries.exact(root, &path_keys).iter().map(|&row| penv.store.names.display(penv.instance(row).name)).collect();
    assert_eq!(found, ["instTagA", "instTagB", "M1.Scoped.inst"], "in registration order");
    // The rows a tree returns are filtered by the view like any other.
    let view_a = penv.view(false, &[import(penv, "A")]).unwrap();
    let seen: Vec<String> = tries
        .exact(root, &path_keys)
        .iter()
        .map(|&row| penv.instance(row))
        .filter(|row| penv.instance_visible(&view_a, row, &|_| false))
        .map(|row| penv.store.names.display(row.name))
        .collect();
    assert_eq!(seen, ["instTagA"]);
    assert!(tries.exact(root, &key_rows(&penv.store, &[Key::Const(n("Tag"), 1), Key::Star])).is_empty());
    let simp_root = tries.root(TRIE_SIMP_POST, n("simp")).unwrap();
    let rows = tries.exact(simp_root, &key_rows(&penv.store, &[Key::Const(n("a"), 0)]));
    assert_eq!(rows.iter().map(|&r| penv.store.names.display(penv.simp(r).decl)).collect::<Vec<_>>(), ["a_eq"]);
    assert_eq!(tries.simp_sets(), [n("simp")]);

    // A session continues on top of the pack: a new module is added
    // behind its rows, and terms it shares with the pack are the pack's.
    let b = Build { env: penv };
    let nat = b.constant("Nat");
    assert!(nat.is_persistent() && nat.0 < penv.store.exprs().base_len());
    let decls = vec![b.def("c", nat, b.constant("Nat.zero")), b.def("clash", nat, b.constant("a"))];
    let aux = ModuleAux { entries: vec![b.simp("a_eq", "c")], ..ModuleAux::default() };
    penv.add_module(n("C"), false, &[b.import("A", true, false)], &decls, &aux).unwrap();
    let view_c = penv.view(false, &[import(penv, "C")]).unwrap();
    assert_eq!(view_c.len(), 3);
    assert!(penv.find_const(&view_c, n("c")).is_some() && penv.find_const(&view_c, n("a")).is_some());
    assert!(penv.find_const(&view_c, n("b")).is_none());
    // The newest declaration of a name the view sees wins.
    assert_eq!(penv.module(penv.find_const(&view_c, n("clash")).unwrap().row.module).name, n("C"));
    // Views made before the module was added do not see it.
    assert!(penv.find_const(&view_a, n("c")).is_none());
    assert_eq!(penv.module(penv.find_const(&view_a, n("clash")).unwrap().row.module).name, n("A"));

    // A file that is not a pack, or a pack of another format, is refused.
    let bogus = temp("bogus");
    std::fs::write(&bogus, vec![0u8; 8192]).unwrap();
    assert!(pack::open(&bogus).err().unwrap().to_string().contains("not an environment pack"));
    let mut bytes = std::fs::read(&path).unwrap();
    bytes[8] = 99;
    std::fs::write(&bogus, &bytes).unwrap();
    assert!(pack::open(&bogus).err().unwrap().to_string().contains("format version 99"));
    let _ = std::fs::remove_file(&bogus);
    drop(opened);
    let _ = std::fs::remove_file(&path);
}
