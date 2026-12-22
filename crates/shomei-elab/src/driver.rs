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
    pub fn new(store: Arc<StoreEnv>, info: Info, module: &str, is_module: bool, imports: &[ImportOf], src: &str) -> Result<Self, String> {
        let st = Store::new(store.clone());
        let env = Env::of_store(store.clone());
        let mut m = Meta::new(st, env, info);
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
        e.new_file(name, is_module);
        let src: Rc<str> = src.into();
        e.file_text = src.clone();
        e.file_lines = std::iter::once(0).chain(src.match_indices('\n').map(|(i, _)| i as u32 + 1)).collect();
        crate::elab::lean_meta::set_file_source(src.clone());
        Ok(FileElab { e, src })
    }

    /// Elaborate the command `stx`.
    pub fn command(&mut self, stx: &Stx) -> Outcome {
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
        Outcome { consts: effects.consts, errors, unsupported: crate::elab::lean_meta::take_unsupported() }
    }

    /// The names of the session.
    pub fn display(&self, n: Name) -> String {
        self.e.m.st.names.display(n).to_string()
    }

    /// A term as text, for people.
    pub fn show(&self, e: crate::expr::Expr) -> String {
        crate::pp::pp(&self.e.m, e, 64)
    }

    pub fn store(&mut self) -> &mut Store {
        &mut self.e.m.st
    }
}
