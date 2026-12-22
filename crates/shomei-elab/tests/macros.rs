//! Template macros without a parser: patterns as Lean's syntax match tests
//! them, templates with their optional parts and repetitions, hygiene, the
//! order macros are tried in, and the bytes an interface travels as.

use shomei_elab::{
    elab::syntax_cmds::native_macro::{Binds, NativeMacro, Pat, Tmpl, Val, instantiate, matches},
    env::Store,
    front::{
        Interface,
        macros::{Expansion, MacroDef, Macros, Scopes, expand_all, expand_with},
    },
    name::Name,
    parse::module::Kind,
    syntax::{Info, Node, Syntax},
};

fn atom(s: &str) -> Syntax {
    Syntax::atom(s)
}

fn node(kind: Name, args: Vec<Syntax>) -> Syntax {
    Syntax::node(kind, args)
}

/// The elements `xs` with `sep` between them, as a `sepBy` parser makes them.
fn separated(null: Name, xs: &[&str], sep: &str) -> Syntax {
    let mut args = Vec::new();
    for (i, x) in xs.iter().enumerate() {
        if i > 0 {
            args.push(atom(sep));
        }
        args.push(atom(x));
    }
    node(null, args)
}

fn text(st: &Store, s: &Syntax) -> String {
    s.text(&st.names)
}

#[test]
fn repetitions_and_optional_parts_are_matched_and_built() {
    let mut st = Store::empty();
    let (null, k, list) = (st.names.of("null"), st.names.of("sum"), st.names.of("list"));
    let (xs, y) = (st.names.of("xs"), st.names.of("y"));
    let null_of = |args: Vec<Syntax>| node(null, args);
    let run = |st: &mut Store, pat: &Pat, template: &Tmpl, input: &Syntax| -> Option<String> {
        let mut binds = Binds::new();
        if !matches(&mut st.names, pat, input, &mut binds) {
            return None;
        }
        let out = instantiate(template, &binds, Info::None, null, &mut |n| n)?;
        Some(text(st, &out))
    };
    let input = node(k, vec![atom("sum%"), separated(null, &["a", "b", "c"], ",")]);

    // `$xs,*` keeps the separators as they were written; `$xs*` of the same
    // variable gives the elements alone.
    let pat = Pat::Node(k, vec![Pat::Any(None), Pat::Sep(Some(xs))]);
    let sep = Tmpl::Node(list, vec![Tmpl::Atom("[".into()), Tmpl::Node(null, vec![Tmpl::Sep(xs, ";".into())]), Tmpl::Atom("]".into())]);
    assert_eq!(run(&mut st, &pat, &sep, &input).unwrap(), "[ a , b , c ]");
    let many = Tmpl::Node(list, vec![Tmpl::Node(null, vec![Tmpl::Many(xs)])]);
    assert_eq!(run(&mut st, &pat, &many, &input).unwrap(), "a b c");

    // `$xs*` binds the arguments as they are; `$xs,*` of it puts the
    // template's separator between them.
    let plain = node(k, vec![atom("sum%"), null_of(vec![atom("a"), atom("b")])]);
    let pat_many = Pat::Node(k, vec![Pat::Any(None), Pat::Many(Some(xs))]);
    assert_eq!(run(&mut st, &pat_many, &sep, &plain).unwrap(), "[ a ; b ]");

    // `$[…],*` gives its contents once for each element, with its separator.
    let each = Tmpl::Node(list, vec![Tmpl::Atom("(".into()), Tmpl::Var(xs, None), Tmpl::Atom(")".into())]);
    let scope = Tmpl::Node(null, vec![Tmpl::ManyScope { each: Box::new(each), ids: vec![xs], sep: Some("+".into()) }]);
    assert_eq!(run(&mut st, &pat, &scope, &input).unwrap(), "( a ) + ( b ) + ( c )");

    // An optional part: there, or not.
    let pat_opt = Pat::Node(k, vec![Pat::Any(None), Pat::Opt(Some(y))]);
    let opt = Tmpl::Node(list, vec![Tmpl::Atom("<".into()), Tmpl::Node(null, vec![Tmpl::Opt(y)]), Tmpl::Atom(">".into())]);
    let with = node(k, vec![atom("opt%"), null_of(vec![atom("z")])]);
    let without = node(k, vec![atom("opt%"), null_of(vec![])]);
    assert_eq!(run(&mut st, &pat_opt, &opt, &with).unwrap(), "< z >");
    assert_eq!(run(&mut st, &pat_opt, &opt, &without).unwrap(), "< >");

    // `$[else $y]?`: the contents when the part is there.
    let contents = Pat::Null(vec![Pat::Any(None), Pat::Any(Some(y))]);
    let pat_scope = Pat::Node(k, vec![Pat::Any(None), Pat::OptScope(Box::new(contents), vec![y])]);
    let scope = Tmpl::Node(null, vec![Tmpl::OptScope(vec![Tmpl::Atom("or".into()), Tmpl::Var(y, None)], vec![y])]);
    let with = node(k, vec![atom("opt%"), null_of(vec![atom("else"), atom("z")])]);
    assert_eq!(run(&mut st, &pat_scope, &scope, &with).unwrap(), "or z");
    assert_eq!(run(&mut st, &pat_scope, &scope, &without).unwrap(), "");

    // A repetition between other arguments takes what they leave.
    let slice = Pat::Slice { prefix: vec![Pat::Any(None)], slice: Box::new(Pat::Many(Some(xs))), suffix: vec![Pat::Any(Some(y))] };
    let flat = node(k, vec![atom("f"), atom("a"), atom("b"), atom("z")]);
    let out = Tmpl::Node(list, vec![Tmpl::Var(y, None), Tmpl::Node(null, vec![Tmpl::Many(xs)])]);
    assert_eq!(run(&mut st, &slice, &out, &flat).unwrap(), "z a b");
    assert!(run(&mut st, &slice, &out, &node(k, vec![atom("f")])).is_none());

    // A variable used as what it is not bound to does not build.
    let wrong = Tmpl::Node(list, vec![Tmpl::Var(xs, None)]);
    let mut binds = Binds::new();
    assert!(matches(&mut st.names, &pat, &input, &mut binds));
    assert!(matches!(binds[0].1, Val::Sep(_)));
    assert!(instantiate(&wrong, &binds, Info::None, null, &mut |n| n).is_none());
}

/// A macro of kind `kind` with one rule.
fn rule(st: &mut Store, kind: Name, decl: &str, pat: Pat, template: Tmpl) -> MacroDef {
    let decl = st.names.of(decl);
    MacroDef { kind, decl, native: Some(NativeMacro { decl, kind, alts: vec![(pat, template)] }), toolchain: false }
}

#[test]
fn macros_are_tried_newest_first_and_expansions_are_hygienic() {
    let mut st = Store::empty();
    let (k, plus, times, x, y) = (st.names.of("op"), st.names.of("plus"), st.names.of("times"), st.names.of("x"), st.names.of("y"));
    let module = st.names.of("Test");
    let input = node(k, vec![atom("op%"), atom("1")]);
    let pat = || Pat::Node(k, vec![Pat::Any(None), Pat::Any(Some(x))]);
    let to = |kind: Name, word: &str| Tmpl::Node(kind, vec![Tmpl::Var(x, None), Tmpl::Atom(word.into()), Tmpl::Var(x, None)]);

    let mut macros = Macros::default();
    let first = rule(&mut st, k, "first", pat(), to(plus, "+"));
    macros.add_macro(Kind::Global, first);
    let expanded = |st: &mut Store, macros: &Macros| {
        let out = expand_all(&mut st.names, macros, &input, &mut Scopes::new(module));
        (out.syntax.text(&st.names), out.steps)
    };
    assert_eq!(expanded(&mut st, &macros), ("1 + 1".to_string(), 1));
    // A rule registered later is tried first.
    let second = rule(&mut st, k, "second", pat(), to(times, "*"));
    macros.add_macro(Kind::Global, second);
    assert_eq!(expanded(&mut st, &macros), ("1 * 1".to_string(), 1));
    // When the newest declines the syntax, the one before it is asked.
    let literal = st.names.of("num");
    let declining = rule(&mut st, k, "third", Pat::Node(k, vec![Pat::Any(None), Pat::Kinds(vec![literal], Some(x))]), to(plus, "-"));
    macros.add_macro(Kind::Global, declining);
    assert_eq!(expanded(&mut st, &macros), ("1 * 1".to_string(), 1));
    // A macro that is code stops the search: what it would do is not known.
    let opaque = st.names.of("opaque");
    macros.add_macro(Kind::Global, MacroDef { kind: k, decl: opaque, native: None, toolchain: false });
    let defs = macros.of_kind(k);
    assert!(matches!(expand_with(&mut st.names, &defs, &input, &mut Scopes::new(module)), Expansion::Opaque(d) if d == opaque));

    // Scoped and local macros: in force where their namespace is open, or until the scope ends.
    let mut macros = Macros::default();
    let ns = st.names.of("Geo");
    let scoped = rule(&mut st, k, "scoped", pat(), to(plus, "+"));
    macros.add_macro(Kind::Scoped(ns), scoped);
    assert!(!macros.has_macro(k));
    macros.push();
    macros.activate(ns);
    assert!(macros.has_macro(k));
    let other = st.names.of("other");
    let local = rule(&mut st, other, "local", pat(), to(times, "*"));
    macros.add_macro(Kind::Local, local);
    assert!(macros.has_macro(other));
    macros.pop();
    assert!(!macros.has_macro(k) && !macros.has_macro(other));

    // Hygiene: an identifier the template introduces is not the one the
    // user wrote, and two expansions do not share theirs.
    let mut macros = Macros::default();
    let bind = st.names.of("bind");
    let template = Tmpl::Node(bind, vec![Tmpl::Ident(y, Vec::new(), true), Tmpl::Var(x, None)]);
    let hygienic = rule(&mut st, k, "hygienic", pat(), template);
    macros.add_macro(Kind::Global, hygienic);
    let users = node(bind, vec![node(k, vec![atom("op%"), Syntax::ident(y)]), node(k, vec![atom("op%"), Syntax::ident(y)])]);
    let out = expand_all(&mut st.names, &macros, &users, &mut Scopes::new(module));
    assert_eq!(out.steps, 2);
    let mut idents = Vec::new();
    fn collect(s: &Syntax, out: &mut Vec<Name>) {
        match &*s.0 {
            Node::Ident(n, _) => out.push(*n),
            Node::Node(_, args) => args.iter().for_each(|a| collect(a, out)),
            _ => {}
        }
    }
    collect(&out.syntax, &mut idents);
    let [a_macro, a_user, b_macro, b_user] = idents[..] else { panic!("four identifiers, got {idents:?}") };
    assert_eq!((a_user, b_user), (y, y));
    assert!(st.names.has_macro_scopes(a_macro) && st.names.has_macro_scopes(b_macro));
    assert_eq!(st.names.erase_macro_scopes(a_macro), y);
    assert_ne!(a_macro, b_macro);
}

#[test]
fn an_interface_travels_by_the_spelling_of_its_names() {
    let mut st = Store::empty();
    let (k, x, ns) = (st.names.of("Syn.termFoo_"), st.names.of("x"), st.names.of("Syn.Geo"));
    let decl = st.names.of("Syn._aux_M___macroRules_Syn_termFoo__1");
    let def = rule(&mut st, k, "Syn._aux_M___macroRules_Syn_termFoo__1", Pat::Node(k, vec![Pat::Any(None), Pat::Any(Some(x))]), Tmpl::Var(x, None));
    let interface = Interface { macros: vec![(Some(ns), def)], elabs: vec![(None, k)], namespaces: vec![ns], ..Interface::default() };
    let bytes = interface.to_bytes(&st.names, false);

    // Another reader, with names of its own numbered before these.
    let other = Store::empty();
    for filler in ["A", "B.c", "D.e.f"] {
        other.names.of(filler);
    }
    let read = Interface::from_bytes(&other.names, &bytes).unwrap();
    let (scope, macro_def) = &read.macros[0];
    assert_eq!(other.names.display(scope.unwrap()), "Syn.Geo");
    assert_eq!(other.names.display(macro_def.kind), "Syn.termFoo_");
    assert_eq!(other.names.display(macro_def.decl), st.names.display(decl));
    assert_eq!(other.names.display(read.elabs[0].1), "Syn.termFoo_");
    assert_eq!(read.namespaces.iter().map(|n| other.names.display(*n)).collect::<Vec<_>>(), ["Syn.Geo"]);
    // The bytes do not depend on how the reader that made them numbers names.
    assert_eq!(read.to_bytes(&other.names, false), bytes);
}
