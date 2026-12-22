//! The elaboration of one file, command by command: Shomei's driver of the ported elaborator.
//!
//! A file's elaborator is made over the environment (an environment pack, and the modules added to it in this
//! session) with the file's imports deciding what it sees, and is given the file's commands in order.  What a
//! command made is handed back: the constants it added, the errors it logged, and what it met that Shomei does not
//! support.  Nothing here judges a declaration: that is the kernel's (D9).
use crate::elab::Elab;
use crate::elab::command::HandlerCommand;
use crate::env::{Const, Env, Store};
use crate::info::Info;
use crate::meta::Meta;
use crate::modules::Modules;
use crate::name::Name;
use crate::parse::stx::Stx;
use shomei_store::env::{Access, Env as StoreEnv, View};
use std::rc::Rc;
use std::sync::Arc;

/// An import of a file: the module, whether it is `public`, `import all`, `meta`.
#[derive(Clone, Debug)]
pub struct ImportOf {
    pub module: String,
    pub public: bool,
    pub all: bool,
    pub meta: bool,
}

/// A theorem's statement as the elaborator made it: its name, its universe parameters, and its type, a lasting
/// term of the environment's store.
#[derive(Clone, Debug)]
pub struct Stated {
    pub name: shomei_store::name::NameId,
    pub lparams: Vec<shomei_store::name::NameId>,
    pub ty: shomei_store::ExprId,
}

/// The view of syntax a command is elaborated with: the reader's.
pub type Syntax = Option<Rc<dyn crate::elab::lean_meta::SyntaxView>>;

/// The records of the host tool's `elab-meta` in `bytes` (one module's file).
pub fn read_records(names: &mut crate::name::Names, bytes: &[u8]) -> Result<Vec<crate::record::Record>, String> {
    let text = std::str::from_utf8(bytes).map_err(|e| e.to_string())?;
    let mut records = Vec::new();
    for line in text.lines().filter(|l| !l.is_empty()) {
        let v = crate::json::J::parse(line);
        records.push(crate::record::Record::from_json(names, &v)?);
    }
    Ok(records)
}

/// What a command made.
pub struct Outcome {
    /// The constants the command added to the environment, in order.
    pub consts: Vec<Const>,
    /// The errors it logged.
    pub errors: Vec<String>,
    /// What it met that is not supported; empty when its errors are errors in the command itself.
    pub unsupported: Vec<String>,
}

/// The elaborator of one file.
pub struct FileElab {
    e: Elab<Meta>,
    src: Rc<str>,
    /// What the whole file is elaborated under that is not supported (an option of the project that the engine
    /// has no setting for): said of every command.
    always: Vec<String>,
}

/// The elaboration data of the modules of the environment: `dir` holds what the host tool's `elab-meta` wrote
/// (`modules.txt`, `head.jsonl`, and `i.jsonl` for the `i`-th module listed), and `index_of` gives the index a module
/// has in the environment (none: its data is not taken).
pub fn load_info(info: &mut Info, names: &mut crate::name::Names, dir: &std::path::Path, index_of: impl Fn(&str) -> Option<u32>, head: bool) -> Result<usize, String> {
    let read = |file: &str| std::fs::read(dir.join(file)).map_err(|e| format!("{}: {e}", dir.join(file).display()));
    let listed = String::from_utf8(read("modules.txt")?).map_err(|e| format!("modules.txt: {e}"))?;
    if head {
        info.load_bytes(names, &read("head.jsonl")?, crate::info::ALWAYS, "head.jsonl");
    }
    // In the order of the environment's modules: a module's entries follow those of the modules it imports.
    let mut found: Vec<(u32, usize)> = listed.lines().enumerate().filter_map(|(i, module)| index_of(module).map(|index| (index, i))).collect();
    found.sort_unstable();
    for &(index, i) in &found {
        let file = format!("{i}.jsonl");
        if !dir.join(&file).is_file() {
            continue;
        }
        info.load_bytes(names, &read(&file)?, index, &file);
    }
    Ok(found.len())
}

/// Take up the records of one module (the host tool's `elab-meta` file of it), which has the index `index` in the
/// environment.
pub fn add_module_records(info: &mut Info, names: &mut crate::name::Names, bytes: &[u8], index: u32, label: &str) {
    if !bytes.is_empty() {
        info.load_bytes(names, bytes, index, label);
    }
}

/// The view of the environment's tables for what `visible` sees.
fn store_view(store: &StoreEnv, visible: &crate::modules::ModuleSet) -> View {
    let mut view = View::empty(store.module_count());
    for module in 0..store.module_count() as u32 {
        if visible.private(module) {
            view.set(module, Access::All);
        } else if visible.contains(module) {
            view.set(module, Access::Exported);
        }
    }
    view
}

impl FileElab {
    /// The elaborator of the file `module` with the text `src`, which imports `imports`, over the environment
    /// `store` with the elaboration data `info`.
    ///
    /// `options` are the Lean options the file is built with (the project's configuration gives them), as name and
    /// value; `Elab.async` is on unless they say otherwise, as Lean's frontend sets it.
    pub fn new(store: Arc<StoreEnv>, info: Info, module: &str, is_module: bool, imports: &[ImportOf], src: &str, options: &[(String, String)]) -> Result<Self, String> {
        let st = Store::new(store.clone());
        let env = Env::of_store(store.clone());
        let mut m = Meta::new(st, env, info);
        crate::elab::lean_meta::take_unsupported();
        m.project_opts = Default::default();
        m.project_opts.set("Elab.async", "true");
        for (name, value) in options {
            // An option given as `weak.name` is set when `name` is an option: here every name is taken.
            m.project_opts.set(name.strip_prefix("weak.").unwrap_or(name), value);
        }
        m.opts = m.project_opts;
        let always = crate::elab::lean_meta::take_unsupported();
        let mut modules = Modules::from_store(&store);
        let mut imported = Vec::with_capacity(imports.len());
        for import in imports {
            let name = crate::meta::discr::parse_name(&mut m.st.names, &import.module);
            let Some(index) = modules.index(name) else { return Err(format!("unknown module {}", import.module)) };
            imported.push((index, import.public, import.all, import.meta));
        }
        let name = crate::meta::discr::parse_name(&mut m.st.names, module);
        if modules.index(name).is_some() {
            return Err(format!("the environment already has a module {module}"));
        }
        modules.add_module(name, &imported, is_module);
        m.modules = Some(modules);
        m.enter_module(name);
        let view = store_view(&store, m.visible.as_ref().expect("the view of the module entered"));
        m.env.point_at(Some(view));
        let mut e = Elab::new(m);
        e.project_options = options.to_vec();
        e.new_file(name, is_module);
        let src: Rc<str> = src.into();
        e.file_text = src.clone();
        e.file_lines = std::iter::once(0).chain(src.match_indices('\n').map(|(i, _)| i as u32 + 1)).collect();
        crate::elab::lean_meta::set_file_source(src.clone());
        crate::elab::lean_meta::begin_file_macros();
        Ok(FileElab { e, src, always })
    }

    /// Elaborate the theorem command `stx` for its statement, keeping nothing of it in the environment: the
    /// theorems it made, with what else it had to say.  The caller decides what stands for the command in the
    /// environment (`adopt`).
    ///
    /// `keep`: a theorem made without an error or anything unsupported stays in the environment, with `sorry` for
    /// its proof, for the statements after it (a file elaborated with nothing of the host's to take up).
    pub fn statement(&mut self, stx: &Stx, syntax: Syntax, keep: bool) -> (Vec<Stated>, Outcome) {
        crate::elab::lean_meta::set_syntax_view(syntax);
        crate::elab::lean_meta::take_unsupported();
        let e = &mut self.e;
        e.enter_top_level_command(stx, &self.src);
        e.suppress_elab_errors = false;
        let top = stx.to_syntax();
        let mut stated = Vec::new();
        // What the command adds is given up once its statements are read.
        let before = e.m.environment_checkpoint();
        let kept = e.kept_mark();
        let namespaces = (e.file_namespaces.clone(), e.new_namespaces.len());
        let result = e.run_handler_command(HandlerCommand::Elaborate(stx.clone()), None);
        let made: Vec<Const> = e.made_consts().to_vec();
        for c in &made {
            // A theorem whose type is not closed is no statement (its declaration was refused).
            let closed = !e.m.st.ex.has_fvar(c.ty) && !e.m.st.ex.has_any_mvar(c.ty);
            if matches!(c.kind, crate::env::Kind::Thm { .. })
                && closed
                && let Some(ty) = e.m.st.persist(c.ty)
            {
                stated.push(Stated { name: c.name.id(), lparams: c.lparams.iter().map(|n| n.id()).collect(), ty: ty.into() });
            }
        }
        let mut errors = Vec::new();
        if let Err(x) = result {
            let text = e.ex_text(&x);
            if e.with_ref(&top, |e| e.log_command_exception(x)).is_err() {
                errors.push(text);
            }
        }
        let _ = e.take_effects();
        e.leave_top_level_command();
        errors.extend(e.logged_errors());
        let mut unsupported = crate::elab::lean_meta::take_unsupported();
        unsupported.extend(self.always.iter().cloned());
        if !(keep && errors.is_empty() && unsupported.is_empty() && !stated.is_empty()) {
            e.m.restore_environment(&before);
            e.forget_kept_since(kept);
            e.file_namespaces = namespaces.0;
            e.new_namespaces.truncate(namespaces.1);
        }
        crate::elab::lean_meta::set_syntax_view(None);
        (stated, Outcome { consts: made, errors, unsupported })
    }

    /// Take up what the host made of the command `stx`: its constants, each shown to importers as given, and the
    /// records of what else the environment holds about them.
    pub fn adopt(&mut self, stx: &Stx, consts: Vec<(Const, crate::modules::Exported)>, records: &[crate::record::Record]) -> Result<(), String> {
        let e = &mut self.e;
        e.enter_top_level_command(stx, &self.src);
        let mut failure = None;
        let names: Vec<Name> = consts.iter().map(|(c, _)| c.name).collect();
        for (c, export) in consts {
            if let Err(x) = e.adopt_const(c, export) {
                failure.get_or_insert(e.ex_text(&x));
            }
        }
        for record in records {
            e.m.add_entry(record);
        }
        e.adopt_matchers(&names);
        let effects = e.take_effects();
        e.module_records.extend(effects.entries.into_records());
        e.leave_top_level_command();
        failure.map_or(Ok(()), Err)
    }

    /// Whether the file sees a constant named `name` (through its imports, or among what was taken up or made).
    pub fn sees(&self, name: shomei_store::name::NameId) -> bool {
        self.e.m.sees_name_in_view(name.into())
    }

    /// Register the instance `name` that the `local instance` command `stx` declared (its constants taken up
    /// already) for the rest of its section.
    pub fn local_instance(&mut self, stx: &Stx, name: shomei_store::name::NameId) -> Result<(), String> {
        let e = &mut self.e;
        let command = stx.to_syntax();
        e.adopt_local_instance(name.into(), &command).map_err(|x| e.ex_text(&x))
    }

    /// Finish the macros a command of the file defines ([`crate::front::Command::defined`]): the identifiers of
    /// their templates are resolved in the scope of the command, with the file's declarations so far.  The macros
    /// as finished, for the file's interface.
    pub fn finish_macros(&mut self, defs: &[Rc<crate::front::macros::MacroDef>]) -> Vec<crate::front::macros::MacroDef> {
        self.e.finish_macros(defs)
    }

    /// Elaborate the command `stx`.
    pub fn command(&mut self, stx: &Stx, syntax: Syntax) -> Outcome {
        crate::elab::lean_meta::set_syntax_view(syntax);
        crate::elab::lean_meta::take_unsupported();
        let e = &mut self.e;
        e.enter_top_level_command(stx, &self.src);
        e.suppress_elab_errors = false;
        let top = stx.to_syntax();
        let result = e.run_handler_command(HandlerCommand::Elaborate(stx.clone()), None);
        let mut errors = Vec::new();
        if let Err(x) = result {
            let text = e.ex_text(&x);
            if e.with_ref(&top, |e| e.log_command_exception(x)).is_err() {
                errors.push(text);
            }
        }
        let effects = e.take_effects();
        e.module_records.extend(effects.entries.into_records());
        e.leave_top_level_command();
        errors.extend(e.logged_errors());
        crate::elab::lean_meta::set_syntax_view(None);
        let mut unsupported = crate::elab::lean_meta::take_unsupported();
        unsupported.extend(self.always.iter().cloned());
        Outcome { consts: effects.consts, errors, unsupported }
    }

    /// Elaborate the term `stx` in the scope the next command is elaborated in, with the universe parameters
    /// `levels` and nothing in the local context: the term (a type, when `as_type`), as a lasting term of the
    /// environment's store, and what else there was to say.  Nothing of it stays in the environment.
    pub fn term(&mut self, stx: &Stx, levels: &[shomei_store::name::NameId], as_type: bool, syntax: Syntax) -> (Option<shomei_store::ExprId>, Outcome) {
        crate::elab::lean_meta::set_syntax_view(syntax);
        crate::elab::lean_meta::take_unsupported();
        let e = &mut self.e;
        e.enter_top_level_command(stx, &self.src);
        e.suppress_elab_errors = false;
        let top = stx.to_syntax();
        let before = e.m.environment_checkpoint();
        let kept = e.kept_mark();
        let namespaces = (e.file_namespaces.clone(), e.new_namespaces.len());
        let outer_levels = std::mem::replace(&mut e.level_names, levels.iter().map(|&n| Name::from(n)).collect());
        let result = e.with_ref(&top, |e| {
            let term = e.with_synthesize(|e| if as_type { e.elab_type(&top) } else { e.elab_term(&top, None, true, true) })?;
            Ok(e.m.instantiate_mvars(term))
        });
        e.level_names = outer_levels;
        let mut errors = Vec::new();
        let mut made = None;
        match result {
            Ok(term) => {
                let closed = !e.m.st.ex.has_fvar(term) && !e.m.st.ex.has_any_mvar(term);
                match closed.then(|| e.m.st.persist(term)).flatten() {
                    Some(term) => made = Some(term.into()),
                    None => errors.push("the term is not closed: something in it was left for later".to_string()),
                }
            }
            Err(x) => {
                let text = e.ex_text(&x);
                if e.with_ref(&top, |e| e.log_command_exception(x)).is_err() {
                    errors.push(text);
                }
            }
        }
        let _ = e.take_effects();
        e.leave_top_level_command();
        errors.extend(e.logged_errors());
        e.m.restore_environment(&before);
        e.forget_kept_since(kept);
        e.file_namespaces = namespaces.0;
        e.new_namespaces.truncate(namespaces.1);
        crate::elab::lean_meta::set_syntax_view(None);
        let mut unsupported = crate::elab::lean_meta::take_unsupported();
        unsupported.extend(self.always.iter().cloned());
        if !errors.is_empty() || !unsupported.is_empty() {
            made = None;
        }
        (made, Outcome { consts: Vec::new(), errors, unsupported })
    }

    /// The type of the closed term `term`, as a lasting term of the store; none when it has none (it is not
    /// well typed here).
    pub fn type_of(&mut self, term: shomei_store::ExprId) -> Option<shomei_store::ExprId> {
        let e = &mut self.e;
        let ty = e.m.infer(term.into()).ok()?;
        let ty = e.m.instantiate_mvars(ty);
        let closed = !e.m.st.ex.has_fvar(ty) && !e.m.st.ex.has_any_mvar(ty);
        closed.then(|| e.m.st.persist(ty)).flatten().map(Into::into)
    }

    /// The commands the command `stx` stands for when a macro expands it: one step of expansion, a sequence given
    /// as its commands.  `None` when no macro applies; an error when the macro in force is code.
    pub fn expand_command(&mut self, stx: &Stx, syntax: Syntax) -> Result<Option<Vec<Stx>>, String> {
        crate::elab::lean_meta::set_syntax_view(syntax);
        crate::elab::lean_meta::take_unsupported();
        let e = &mut self.e;
        e.enter_top_level_command(stx, &self.src);
        let expansion = e.lean_meta_expand_macro(&stx.to_syntax());
        let result = match expansion {
            None => Ok(None),
            Some(Err(x)) => Err(e.ex_text(&x)),
            Some(Ok(x)) => {
                let expanded = Stx::of_syntax(&x);
                let null = e.m.st.names.of("null");
                Ok(Some(if expanded.node_kind() == Some(null) { expanded.args().to_vec() } else { vec![expanded] }))
            }
        };
        let _ = e.take_effects();
        e.leave_top_level_command();
        let _ = e.logged_errors();
        crate::elab::lean_meta::set_syntax_view(None);
        // What a macro that is code would have made is reported where the expansion is asked for.
        let unsupported = crate::elab::lean_meta::take_unsupported();
        match (result, unsupported.first()) {
            (Err(error), _) => Err(error),
            (Ok(_), Some(what)) => Err(format!("unsupported: {what}")),
            (Ok(commands), None) => Ok(commands),
        }
    }

    /// Apply the attributes `instances` (each an `attrInstance` as written in `@[…]`) of the command `stx` to the
    /// declaration `decl`, whose constants were taken up: what the command does besides declaring it, for the
    /// attributes the host's records do not hold (`local` ones).
    pub fn attributes(&mut self, stx: &Stx, decl: shomei_store::name::NameId, instances: &[Stx], syntax: Syntax) -> Outcome {
        crate::elab::lean_meta::set_syntax_view(syntax);
        crate::elab::lean_meta::take_unsupported();
        let e = &mut self.e;
        e.enter_top_level_command(stx, &self.src);
        e.suppress_elab_errors = false;
        let top = stx.to_syntax();
        let mut errors = Vec::new();
        for instance in instances {
            let result = e.run_handler_command(HandlerCommand::Attribute { decl: decl.into(), inst: instance.to_syntax() }, None);
            if let Err(x) = result {
                let text = e.ex_text(&x);
                if e.with_ref(&top, |e| e.log_command_exception(x)).is_err() {
                    errors.push(text);
                }
            }
        }
        let effects = e.take_effects();
        e.module_records.extend(effects.entries.into_records());
        e.leave_top_level_command();
        errors.extend(e.logged_errors());
        crate::elab::lean_meta::set_syntax_view(None);
        let mut unsupported = crate::elab::lean_meta::take_unsupported();
        unsupported.extend(self.always.iter().cloned());
        Outcome { consts: effects.consts, errors, unsupported }
    }

    /// What is open in the scope the next command is elaborated in.
    pub fn opens(&self) -> &[crate::elab::OpenDecl] {
        &self.e.scope.opens
    }

    /// The notations in force with `syntax` (the reader's macros at a command), turned around for display: for
    /// each constant that a notation's template applies to the notation's terms, the notation.
    pub fn notations(&mut self, syntax: &crate::front::macros::Snapshot) -> rustc_hash::FxHashMap<Name, crate::display::Notation> {
        let mut out = rustc_hash::FxHashMap::default();
        for def in syntax.newest() {
            // The parser of a notation is declared under the name of its kind.
            let Some(value) = self.e.m.env.get_eager(def.kind).and_then(|c| c.value_if_ready()) else { continue };
            let Some(shape) = crate::display::parser_shape(&self.e.m.st, value) else { continue };
            if let Some((constant, notation)) = crate::display::notation_of(def, &shape) {
                out.insert(constant, notation);
            }
        }
        out
    }

    /// The term as text for a reader: notations for the constants that have one, implicit arguments left out.
    pub fn readable(&mut self, term: shomei_store::ExprId, notations: &rustc_hash::FxHashMap<Name, crate::display::Notation>) -> String {
        // The binder kinds of a constant's arguments, from its type.
        let kinds = {
            let m = &self.e.m;
            move |c: Name| -> Vec<crate::expr::BI> {
                let mut out = Vec::new();
                let Some(constant) = m.env.get_eager(c) else { return out };
                let mut ty = constant.ty;
                while let crate::expr::E::Pi(_, bi, _, body) = m.st.get(ty) {
                    out.push(bi);
                    ty = body;
                }
                out
            }
        };
        crate::display::Display::new(&self.e.m.st).with_notations(notations, &kinds).readable(term.into())
    }

    /// The term as text that is meant to read back as the term (whether it does is for the caller to see).
    pub fn reparsable(&self, term: shomei_store::ExprId) -> String {
        crate::display::Display::new(&self.e.m.st).reparsable(term.into())
    }

    /// The names of the session.
    pub fn display(&self, n: Name) -> String {
        self.e.m.st.names.display(n).to_string()
    }

    /// A term as text, for people.
    pub fn show(&self, e: crate::expr::Expr) -> String {
        crate::pp::pp(&self.e.m, e, 64)
    }

    /// Where two terms first differ, binder names and binder kinds aside (for diagnosis).
    pub fn eqv_difference(&self, a: crate::expr::Expr, b: crate::expr::Expr) -> Option<String> {
        use crate::expr::E;
        let st = &self.e.m.st;
        let mut work = vec![(a, b, String::new())];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some((a, b, path)) = work.pop() {
            if a == b || !seen.insert((a, b)) {
                continue;
            }
            match (st.get(a), st.get(b)) {
                (E::App(f, x), E::App(g, y)) => {
                    work.push((x, y, format!("{path}.arg")));
                    work.push((f, g, format!("{path}.fn")));
                }
                (E::Lam(_, _, t, u), E::Lam(_, _, v, w)) | (E::Pi(_, _, t, u), E::Pi(_, _, v, w)) => {
                    work.push((u, w, format!("{path}.body")));
                    work.push((t, v, format!("{path}.type")));
                }
                (E::Let(_, t, v, u, _), E::Let(_, t2, v2, u2, _)) => {
                    work.push((u, u2, format!("{path}.body")));
                    work.push((v, v2, format!("{path}.value")));
                    work.push((t, t2, format!("{path}.type")));
                }
                (E::MData(_, x), _) => work.push((x, b, format!("{path}.mdata(left)"))),
                (_, E::MData(_, y)) => work.push((a, y, format!("{path}.mdata(right)"))),
                (E::Proj(s, i, x), E::Proj(t, j, y)) if s == t && i == j => work.push((x, y, format!("{path}.proj"))),
                (E::Const(n, us), E::Const(m, vs)) if n == m => {
                    if us != vs {
                        let show = |l: crate::level::Levels| st.lv.list_get(l).iter().map(|&u| st.lv.display(&st.names, u)).collect::<Vec<_>>().join(", ");
                        return Some(format!("{path}: the levels of `{}`: [{}] and [{}]", st.names.display(n), show(us), show(vs)));
                    }
                }
                (E::Sort(u), E::Sort(v)) => {
                    if u != v {
                        return Some(format!("{path}: Sort {} and Sort {}", st.lv.display(&st.names, u), st.lv.display(&st.names, v)));
                    }
                }
                (x, y) => return Some(format!("{path}: {x:?} and {y:?}")),
            }
        }
        None
    }

    pub fn store(&mut self) -> &mut Store {
        &mut self.e.m.st
    }

    pub fn names(&self) -> &crate::name::Names {
        &self.e.m.st.names
    }
}
