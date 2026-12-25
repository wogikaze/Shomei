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
use shomei_store::env::{Access, Env as StoreEnv, Extent, View};
use std::sync::Arc;

mod declared;
pub use declared::Declared;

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
pub type Syntax = Option<Arc<dyn crate::elab::lean_meta::SyntaxView>>;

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

/// A term written to read back ([`FileElab::written`]).
#[derive(Clone, Debug, Default)]
pub struct Written {
    pub text: String,
    /// What the text has `_` for, when the term has something no text can write.
    pub unwritable: Option<&'static str>,
    /// The text was cut short: it would be longer than it may be.
    pub too_long: bool,
}

/// A point of a file's elaboration to come back to ([`FileElab::checkpoint`]).
pub struct Saved {
    environment: crate::meta::realize::Checkpoint,
    kept: crate::elab::lean_meta::KeptMark,
    namespaces: (crate::elab::PersistentSet<Name>, usize),
    /// The instance answers kept for later declarations so far.
    answers: u64,
    /// What the names a command makes for itself depend on.
    quotations: crate::elab::hygiene::TakenQuotations,
    fresh: (u64, u64),
    app_builder: u64,
}

/// The bytes a text of a goal may have.
pub const TEXT_LIMIT: usize = 1 << 14;

/// The binder kinds of a constant's arguments, from its type.
pub(crate) fn binder_kinds(m: &Meta, c: Name) -> Vec<crate::expr::BI> {
    let mut out = Vec::new();
    let Some(constant) = m.env.get_eager(c) else { return out };
    let mut ty = constant.ty;
    while let crate::expr::E::Pi(_, bi, _, body) = m.st.get(ty) {
        out.push(bi);
        ty = body;
    }
    out
}

/// What a look at the goals of a proof gave ([`FileElab::look`]).
pub struct Looked {
    /// The goals after the last tactic; none when it was not reached.
    pub reached: Option<crate::elab::steps::Reached>,
    /// Of each text tried, whether it reads as the term it was written for.
    pub agreed: Vec<bool>,
    pub errors: Vec<String>,
    pub unsupported: Vec<String>,
}

/// The elaborator of one file.
pub struct FileElab {
    pub(crate) e: Elab<Meta>,
    pub(crate) src: Arc<str>,
    /// What the whole file is elaborated under that is not supported (an option of the project that the engine
    /// has no setting for): said of every command.
    always: Vec<String>,
    /// The constants made on demand (`f.eq_1`, `f.congr_simp`) that what is taken up next was found to make on the
    /// module's own branch; none when nothing is known of it.
    demanded: Option<Vec<Name>>,
    /// Those taken up that no declaration has asked for yet.
    unasked: Vec<Name>,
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
        let extent = store.extent();
        Self::new_within(store, extent, info, module, is_module, imports, src, options)
    }

    /// [`FileElab::new`] over the environment as it was at `extent`, which `info` is of: what was added to it since
    /// is not there for the file.
    #[allow(clippy::too_many_arguments)]
    pub fn new_within(store: Arc<StoreEnv>, extent: Extent, info: Info, module: &str, is_module: bool, imports: &[ImportOf], src: &str, options: &[(String, String)]) -> Result<Self, String> {
        let st = Store::new(store.clone());
        let env = Env::of_store_within(store.clone(), extent);
        let mut m = Meta::new(st, env, info);
        crate::elab::lean_meta::take_unsupported();
        crate::elab::hygiene::begin_file();
        m.project_opts = Default::default();
        m.project_opts.set("Elab.async", "true");
        for (name, value) in options {
            // An option given as `weak.name` is set when `name` is an option: here every name is taken.
            m.project_opts.set(name.strip_prefix("weak.").unwrap_or(name), value);
        }
        m.opts = m.project_opts;
        let always = crate::elab::lean_meta::take_unsupported();
        let mut modules = Modules::from_store(&store, extent);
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
        let src: Arc<str> = src.into();
        e.file_text = src.clone();
        e.file_lines = std::iter::once(0).chain(src.match_indices('\n').map(|(i, _)| i as u32 + 1)).collect();
        crate::elab::lean_meta::set_file_source(src.clone());
        crate::elab::lean_meta::begin_file_macros();
        Ok(FileElab { e, src, always, demanded: Some(Vec::new()), unasked: Vec::new() })
    }

    /// Elaborate the theorem command `stx` for its statement, keeping nothing of it in the environment: the
    /// theorems it made, with what else it had to say.  The caller decides what stands for the command in the
    /// environment (`adopt`).
    ///
    /// `keep`: a theorem made without an error or anything unsupported stays in the environment, with `sorry` for
    /// its proof, for the statements after it (a file elaborated with nothing of the host's to take up).
    ///
    /// The instance answers the statement found stay, as Lean's do (`Environment.synthCache`): a later statement that
    /// asks for the same up to the names of binders gets the names of the first.
    pub fn statement(&mut self, stx: &Stx, syntax: Syntax, keep: bool) -> (Vec<Stated>, Outcome) {
        self.theorem_command(stx, syntax, keep, true)
    }

    /// Elaborate the theorem command `stx` with its proof, keeping nothing of it: Lean elaborates a proof on a branch
    /// of the environment, which nothing after it sees.
    pub fn proof(&mut self, stx: &Stx, syntax: Syntax) -> (Vec<Stated>, Outcome) {
        self.theorem_command(stx, syntax, false, false)
    }

    fn theorem_command(&mut self, stx: &Stx, syntax: Syntax, keep: bool, keep_answers: bool) -> (Vec<Stated>, Outcome) {
        crate::elab::lean_meta::set_syntax_view(syntax);
        crate::elab::lean_meta::take_unsupported();
        let e = &mut self.e;
        e.enter_top_level_command(stx, &self.src);
        e.suppress_elab_errors = false;
        let top = stx.to_syntax();
        let mut stated = Vec::new();
        // What the command adds is given up once its statements are read.
        let before = e.m.environment_checkpoint();
        let answered = e.m.xcache.stored;
        let kept = e.kept_mark();
        let namespaces = (e.file_namespaces.clone(), e.new_namespaces.len());
        let result = e.run_handler_command(HandlerCommand::Elaborate(stx.clone()), None);
        crate::tactic_dump::finish(e);
        let made: Vec<Const> = e.made_consts().to_vec();
        // For finding where a proof the kernel turns down goes wrong: the elaborator's own check of what it made.
        if let Ok(wanted) = std::env::var("SHOMEI_DEBUG_CHECK") {
            for c in &made {
                let name = e.m.st.names.display(c.name).to_string();
                if !name.ends_with(&wanted) {
                    continue;
                }
                let value = match &c.kind {
                    crate::env::Kind::Thm { value, .. } => value.get_ready(),
                    crate::env::Kind::Def { value, .. } => Some(*value),
                    _ => None,
                };
                let Some(value) = value else { continue };
                eprintln!("[check] {name} := {}", crate::pp::pp(&e.m, value, 60));
                let found = match e.m.check(value) {
                    Err(x) => format!("its value does not check: {}", e.ex_text(&x)),
                    Ok(()) => match e.m.infer(value) {
                        Err(x) => format!("its value has no type: {}", e.ex_text(&x)),
                        Ok(ty) => match e.m.with_transparency(crate::meta::Transparency::All, |m| m.is_def_eq(ty, c.ty)) {
                            Ok(true) => "its value checks and has its type".to_string(),
                            Ok(false) => format!("its value has the type\n  {}\nnot\n  {}", crate::pp::pp(&e.m, ty, 400), crate::pp::pp(&e.m, c.ty, 400)),
                            Err(x) => format!("the types could not be compared: {}", e.ex_text(&x)),
                        },
                    },
                };
                eprintln!("[check] {name}: {found}");
            }
        }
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
        // Where elaboration goes on after an error, a synthetic `sorry` stands in the term.  The kernel takes
        // `sorryAx` for the axiom it is, so such a term is never handed on, whether or not the error itself was
        // logged: it is only with one of the two that nothing slips through when the other fails.
        if errors.is_empty() && made.iter().any(|c| std::iter::once(c.ty).chain(c.value_if_ready()).any(|x| e.has_synthetic_sorry(x))) {
            errors.push("an error that was not logged: `sorry` stands in what was made".to_string());
        }
        let mut unsupported = crate::elab::lean_meta::take_unsupported();
        unsupported.extend(self.always.iter().cloned());
        if !(keep && errors.is_empty() && unsupported.is_empty() && !stated.is_empty()) {
            let mut answers = crate::core::Core::stash_xcache(&mut e.m);
            if !keep_answers {
                answers.keep_stored_by(answered);
            }
            e.m.restore_environment(&before);
            let now = crate::core::Core::stash_xcache(&mut e.m);
            e.m.xcache = answers.outlive(now, e.m.env.len());
            e.forget_kept_since(kept);
            e.file_namespaces = namespaces.0;
            e.new_namespaces.truncate(namespaces.1);
        }
        crate::elab::lean_meta::set_syntax_view(None);
        (stated, Outcome { consts: made, errors, unsupported })
    }

    /// Take the proofs of theorems apart from here on: the parts `share` gives this elaborator are theorems of their
    /// own, the others are left as axioms of their names.
    pub fn take_apart(&mut self, share: crate::elab::sub_proof::Share, least: usize, split: usize) {
        self.e.sub_proofs = Some(Box::new(crate::elab::sub_proof::SubProofs::new(share, least, split)));
    }

    /// The parts met since the last call.
    pub fn take_parts(&mut self) -> Vec<crate::elab::sub_proof::Part> {
        self.e.sub_proofs.as_mut().map(|s| std::mem::take(&mut s.parts)).unwrap_or_default()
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
        e.adopt_aux_lemmas(&names);
        e.adopt_realizations(&names);
        // A constant made on demand is taken up where it can stand, which is before what first asked for it: until a
        // declaration asks, it counts as made on the branch of a proof only, and the one that asks makes it again
        // (`realizeConst`), which takes an index of the names of its auxiliary declarations.
        if let Some(here) = self.demanded.take() {
            for &n in names.iter().filter(|n| !here.contains(n)) {
                if e.reserved_name(n).is_some() {
                    e.note_only_on_a_branch(n);
                    self.unasked.push(n);
                }
            }
        }
        let effects = e.take_effects();
        e.module_records.extend(effects.entries.into_records());
        e.leave_top_level_command();
        failure.map_or(Ok(()), Err)
    }

    /// How the file sees the module with the index `module` of the environment: not at all, its exported part
    /// (`Some(false)`), or all of it (`Some(true)`: the file imports all of it).
    pub fn sees_module(&self, module: u32) -> Option<bool> {
        let visible = self.e.m.visible.as_ref()?;
        visible.contains(module).then(|| visible.private(module))
    }

    /// Whether the file sees a constant named `name` (through its imports, or among what was taken up or made).
    pub fn sees(&self, name: shomei_store::name::NameId) -> bool {
        self.e.m.sees_name_in_view(name.into())
    }

    /// Whether a constant named `name` is there for the declarations of the file: one that a module it imports keeps to
    /// itself is not, though the file [`sees`](Self::sees) the module.
    pub fn finds(&self, name: shomei_store::name::NameId) -> bool {
        self.e.m.contains(name.into())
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
    pub fn finish_macros(&mut self, defs: &[Arc<crate::front::macros::MacroDef>]) -> Vec<crate::front::macros::MacroDef> {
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
        let answers = e.m.xcache.stored;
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
        let stored = e.m.xcache.stored;
        e.m.restore_environment(&before);
        // Nothing of it stays: the instance answers it found are not kept for what is elaborated after it either
        // (they would be found again equal, but with the names this term gave their binders, so that what a later
        // term comes out as would depend on the terms elaborated before it).
        e.m.xcache.keep_stored_by(answers);
        e.m.xcache.stored = e.m.xcache.stored.max(stored);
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

    /// The environment as it is now, to come back to ([`FileElab::restore`]): what commands add after this can be
    /// given up.  (The scope is not part of it: a command that changes the scope is not undone.)
    pub fn checkpoint(&mut self) -> Saved {
        // Between commands: what the command before left for its own use (auxiliary declarations) is gone, as it
        // is when the next command begins.
        self.e.reset();
        let e = &self.e;
        Saved { environment: e.m.environment_checkpoint(), kept: e.kept_mark(), namespaces: (e.file_namespaces.clone(), e.new_namespaces.len()), answers: e.m.xcache.stored, quotations: crate::elab::hygiene::taken_quotations(), fresh: e.m.fresh_counters(), app_builder: e.app_builder_fresh }
    }

    /// Give up what was added to the environment since `saved` was taken.
    pub fn restore(&mut self, saved: &Saved) {
        let e = &mut self.e;
        let stored = e.m.xcache.stored;
        e.m.restore_environment(&saved.environment);
        // (The answers an elaboration that added no constant left are not gone with the environment.  The count
        // of answers only grows, so that "stored after" stays what it says.)
        e.m.xcache.keep_stored_by(saved.answers);
        e.m.xcache.stored = e.m.xcache.stored.max(stored);
        e.forget_kept_since(saved.kept);
        e.file_namespaces = saved.namespaces.0.clone();
        e.new_namespaces.truncate(saved.namespaces.1);
        crate::elab::hygiene::return_quotations(&saved.quotations);
        e.m.set_fresh_counters(saved.fresh);
        e.app_builder_fresh = saved.app_builder;
    }

    /// Keep the states of proofs, at most `most`, for later elaborations to go on from ([`crate::elab::steps`]).
    /// The elaborations record no information for display: a state is kept without what was recorded on the way.
    pub fn keep_steps(&mut self, most: usize) {
        self.e.info.enabled = false;
        self.e.steps = Some(Box::new(crate::elab::steps::Steps::new(most)));
    }

    /// The elaborator is at the environment the caller numbers `place`: kept states are of the environment they were
    /// made in.
    pub fn enter_place(&mut self, place: u64) {
        if let Some(steps) = &mut self.e.steps {
            steps.enter(place);
        }
    }

    /// Of the proofs elaborated since [`FileElab::enter_place`]: how many tactics were taken from kept states, and
    /// how many were run.
    pub fn steps(&self) -> (usize, usize) {
        self.e.steps.as_ref().map_or((0, 0), |s| (s.taken, s.run))
    }

    /// The goals after the last tactic of the proof of the command `stx`, a declaration whose proof is a `by` block.
    /// Nothing of the command stays.
    pub fn look(&mut self, stx: &Stx, syntax: Syntax, look: crate::elab::steps::Look) -> Looked {
        self.e.steps.as_mut().expect("the states of proofs are kept").look = Some(look);
        let before = self.checkpoint();
        let outcome = self.command(stx, syntax);
        self.restore(&before);
        let look = self.e.steps.as_mut().and_then(|s| s.look.take());
        let (reached, agreed) = look.map(|l| (l.reached, l.agreed)).unwrap_or_default();
        Looked { reached, agreed, errors: outcome.errors, unsupported: outcome.unsupported }
    }

    /// Limit the elaboration of one command: `steps` thousands of the elaborator's steps (Lean's
    /// `maxHeartbeats`; none: Lean's default).  A command that takes more ends in an error that says so.
    pub fn set_step_budget(&mut self, steps: Option<u64>) {
        let value = steps.map_or_else(|| "200000".to_string(), |s| s.to_string());
        self.e.m.project_opts.set("maxHeartbeats", &value);
        self.e.m.opts.set("maxHeartbeats", &value);
    }

    /// The constants as declarations for the kernel, their terms lasting terms of the store: a theorem, a
    /// definition, an opaque constant or an axiom each on its own.  None for a constant that is a part of an
    /// inductive type, or whose terms are not closed.
    pub fn declarations(&mut self, consts: &[Const]) -> Vec<Option<shomei_store::Decl>> {
        consts.iter().map(|c| crate::env::decl_of_const(&mut self.e.m.st, c)).collect()
    }

    /// [`FileElab::declarations`] with the constants `scratch` (by name) kept apart from the ones of their names:
    /// each is declared, and mentioned in the others, under its name with `_shomei` after it.
    pub fn declarations_apart(&mut self, consts: &[Const], scratch: &[shomei_store::name::NameId], theorem: &str) -> Vec<Option<shomei_store::Decl>> {
        let internal: Vec<bool> = scratch.iter().map(|&n| self.is_internal_name(n)).collect();
        let st = &mut self.e.m.st;
        let renamed: rustc_hash::FxHashMap<Name, Name> = scratch
            .iter()
            .zip(internal)
            .map(|(&n, internal)| {
                // One that Lean names after another declaration can be made for more than one theorem.
                let base = if internal { Name::from(n) } else { st.names.str(Name::from(n), theorem) };
                (Name::from(n), st.names.str(base, "_shomei"))
            })
            .collect();
        consts.iter().map(|c| crate::env::decl_of_const_renamed(st, c, &renamed)).collect()
    }

    /// Whether the name is one Lean reserves for what it proves on demand of another declaration (`f.eq_1`,
    /// `f.congr_simp`): whoever refers to it has it made again.
    pub fn is_reserved_name(&mut self, name: shomei_store::name::NameId) -> bool {
        self.e.reserved_name(Name::from(name)).is_some()
    }

    /// Whether the name is one of Lean's own making that no source refers to: a private name, one with a part
    /// that begins with `_` (`_simp_1_2`, `_proof_3`), a matcher (`match_1`, `match_1_2`).  Two elaborations of a
    /// declaration need not make the same of these (S2 is about what a user can name).
    pub fn is_internal_name(&self, name: shomei_store::name::NameId) -> bool {
        let names = &self.e.m.st.names;
        let n = Name::from(name);
        if names.is_private(n) || names.is_internal(n) {
            return true;
        }
        let matcher = |part: &str| part.strip_prefix("match_").is_some_and(|rest| !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit() || b == b'_'));
        names.display(n).split('.').any(matcher)
    }

    /// What the file sees of the constant named `name`: its kind, its universe parameters, its type.
    pub fn constant(&mut self, name: &str) -> Option<(&'static str, Vec<String>, shomei_store::ExprId)> {
        let m = &mut self.e.m;
        let n = crate::meta::discr::parse_name(&mut m.st.names, name);
        if !m.sees_name_in_view(n) {
            return None;
        }
        let constant = m.env.get_eager(n)?;
        let kind = match constant.kind {
            crate::env::Kind::Axiom => "axiom",
            crate::env::Kind::Def { .. } => "definition",
            crate::env::Kind::Thm { .. } => "theorem",
            crate::env::Kind::Opaque { .. } => "opaque",
            crate::env::Kind::Quot(_) => "quotient",
            crate::env::Kind::Induct { .. } => "inductive",
            crate::env::Kind::Ctor { .. } => "constructor",
            crate::env::Kind::Rec { .. } => "recursor",
        };
        let (levels, ty) = (constant.lparams.clone(), constant.ty);
        let levels = levels.iter().map(|l| m.st.names.display(*l).to_string()).collect();
        let closed = !m.st.ex.has_fvar(ty) && !m.st.ex.has_any_mvar(ty);
        Some((kind, levels, closed.then(|| m.st.persist(ty)).flatten()?.into()))
    }

    /// The constants the file sees whose names have `pattern` in them, at most `limit`: the file's own first, then
    /// the imported ones in the order of the environment.  Private names and the ones made for internal use are
    /// left out.
    pub fn search(&self, pattern: &str, limit: usize) -> Vec<String> {
        let m = &self.e.m;
        let (all, imported) = (m.env.len(), m.env.imported_len());
        let mut found: Vec<String> = Vec::new();
        for i in (imported..all).chain(0..imported) {
            if found.len() >= limit {
                break;
            }
            let name = m.env.name_at(i);
            if m.st.names.is_private(name) || m.st.names.is_internal(name) {
                continue;
            }
            let text = m.st.names.display(name).to_string();
            if text.contains(pattern) && m.sees_name_in_view(name) && !found.contains(&text) {
                found.push(text);
            }
        }
        found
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
    pub fn notations(&mut self, syntax: &crate::front::macros::Snapshot) -> crate::display::Notations {
        let mut out = crate::display::Notations::default();
        for def in syntax.newest() {
            // The parser of a notation is declared under the name of its kind.
            let Some(value) = self.e.m.env.get_eager(def.kind).and_then(|c| c.value_if_ready()) else { continue };
            let Some(shape) = crate::display::parser_shape(&self.e.m.st, value) else { continue };
            if let Some((constant, notation)) = crate::display::notation_of(def, &shape) {
                out.declared.insert(constant, notation);
            }
        }
        // The builtins for the notations that code displays.
        let names = &self.e.m.st.names;
        let find = |name: &str| {
            let mut at = Name::ANON;
            for part in name.split('.') {
                at = names.find_str(at, part)?;
            }
            Some(at)
        };
        out.with_builtins(&find, &|n| names.builtin_in_force(n))
    }

    /// The term as text for a reader: notations for the constants that have one, implicit arguments left out.
    pub fn readable(&mut self, term: shomei_store::ExprId, notations: &crate::display::Notations) -> String {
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
        crate::display::Display::new(&self.e.m.st).with_notations(notations, &OfConstants(&self.e.m), &kinds).readable(term.into())
    }

    /// The term as text that is meant to read back as the term (whether it does is for the caller to see).
    pub fn reparsable(&self, term: shomei_store::ExprId) -> String {
        crate::display::Display::new(&self.e.m.st).reparsable(term.into())
    }

    /// The term as text that is meant to read back, in the form `form` (whether it does is for the caller to
    /// see).  `closed`: the text is read on its own, up to the names of its binders (a binder under another of
    /// its name is named anew).  `escaped`: the binder names to write between `«` and `»`, the words that are
    /// tokens where the text is read.  `limit`: the bytes the text may have.
    pub fn written(&self, term: shomei_store::ExprId, form: crate::display::Form, notations: &crate::display::Notations, closed: bool, escaped: &rustc_hash::FxHashSet<String>, limit: usize) -> Written {
        let m = &self.e.m;
        // The binder kinds of a constant's arguments, from its type.
        let kinds = move |c: Name| -> Vec<crate::expr::BI> {
            let mut out = Vec::new();
            let Some(constant) = m.env.get_eager(c) else { return out };
            let mut ty = constant.ty;
            while let crate::expr::E::Pi(_, bi, _, body) = m.st.get(ty) {
                out.push(bi);
                ty = body;
            }
            out
        };
        let follow = move |c: Name, applied: usize| -> bool { m.env.get_eager(c).is_some_and(|constant| crate::display::levels_follow(&m.st, &constant.lparams, constant.ty, applied)) };
        let known = OfConstants(m);
        let display = crate::display::Display::new(&m.st).escaping(escaped).limited(limit).with_notations(notations, &known, &kinds).with_levels(&follow);
        let display = if closed { display.renaming() } else { display };
        let text = match form {
            crate::display::Form::Short => display.short(term.into(), true),
            crate::display::Form::Plain => display.short(term.into(), false),
            crate::display::Form::Explicit => display.reparsable(term.into()),
        };
        Written { text, unwritable: display.unwritable(), too_long: display.too_long() }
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

/// What the elaborators of a file share, whatever thread they run on: what was read of it, and what the environment
/// holds beside its constants.
const _: () = {
    const fn shared<T: Send + Sync>() {}
    shared::<crate::front::ParsedFile>();
    shared::<Info>();
};

/// What the display asks of the constants of the environment.
pub(crate) struct OfConstants<'a>(pub(crate) &'a crate::meta::Meta);

impl crate::display::Known for OfConstants<'_> {
    fn constant(&self, c: Name) -> Option<(&[Name], crate::expr::Expr)> {
        self.0.env.get_eager(c).map(|c| (&c.lparams[..], c.ty))
    }

    fn coercion(&self, c: Name) -> Option<(crate::info::CoeKind, usize, usize)> {
        self.0.info.coes.get(&c).map(|i| (i.kind, i.num_args as usize, i.coercee as usize))
    }

    fn projection(&self, c: Name) -> Option<usize> {
        self.0.info.projections.get(&c).filter(|p| !p.from_class).map(|p| p.nparams as usize)
    }
}
