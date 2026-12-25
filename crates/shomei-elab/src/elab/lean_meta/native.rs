//! The operations of leap-elab's boundary to Lean code that have a native meaning: messages, macro expansion by
//! template macros, the options of equations.  Ported from the paths leap-elab takes without a Lean runtime.
use super::*;
use crate::elab::gcongr::grewrite::Form;
use crate::elab::log::{Message, MessageLog, Severity};
use crate::front::macros::MacroDef;
use crate::meta::{Postponed, PostponedOrigin, R};
use crate::syntax::Syntax as Stx;
use std::sync::Arc;

/// How much the elaborator kept at one point ([`Elab::kept_mark`]).
#[derive(Clone, Copy)]
pub struct KeptMark {
    pub(in crate::elab) matchers: usize,
    pub(in crate::elab) aux_lemmas: usize,
    aux_restore: usize,
    marked_meta: usize,
    entries: usize,
}

/// What the file's reader knows of the syntax in force at the command being elaborated: the reader follows the
/// commands that extend syntax before elaboration (`front`), for the file and for its imports.
pub trait SyntaxView {
    /// The macros of `kind` in force, newest first.  `active` tells which namespaces are open where the elaborator
    /// is, the ones that the command itself opened included.
    fn macros(&self, kind: Name, active: &dyn Fn(Name) -> bool) -> Vec<Arc<MacroDef>>;
    /// Whether a macro of `kind` in force is declared outside Lean's own libraries (`Init`, `Std`, `Lean`).
    fn outside_toolchain(&self, kind: Name, active: &dyn Fn(Name) -> bool) -> bool;
    /// Whether an elaborator of `kind` is declared whose definition is code.
    fn has_elab(&self, kind: Name, active: &dyn Fn(Name) -> bool) -> bool;
}

thread_local! {
    static SYNTAX_VIEW: std::cell::RefCell<Option<Arc<dyn SyntaxView>>> = const { std::cell::RefCell::new(None) };
    /// The macros of the file being elaborated as the elaborator finished them (`Elab::finish_macros`), by the
    /// declaration Lean makes for each.
    static FINISHED: std::cell::RefCell<rustc_hash::FxHashMap<Name, Arc<MacroDef>>> = std::cell::RefCell::new(Default::default());
}

/// Forget the macros finished for the file elaborated before.
pub fn begin_file_macros() {
    FINISHED.with(|f| f.borrow_mut().clear());
}

fn finished(def: &Arc<MacroDef>) -> Arc<MacroDef> {
    FINISHED.with(|f| f.borrow().get(&def.decl).cloned()).unwrap_or_else(|| def.clone())
}

/// Set the view of syntax for the commands this thread elaborates next.
pub fn set_syntax_view(view: Option<Arc<dyn SyntaxView>>) {
    SYNTAX_VIEW.with(|v| *v.borrow_mut() = view);
}

pub(in crate::elab) fn syntax_view() -> Option<Arc<dyn SyntaxView>> {
    SYNTAX_VIEW.with(|v| v.borrow().clone())
}

/// What trying the macros of a tactic's kind came to ([`Elab::tactic_macros`]).
pub(in crate::elab) enum TacticMacros<C: Core> {
    /// The expansion of one ran through.
    Done,
    /// Every one that took the tactic failed: the failure of the last.
    Failed(Box<MacroFailure<C>>),
    /// None took the tactic.
    None,
}

/// How the expansion of a tactic failed (Lean's `EvalTacticFailure`): the exception, and the state it left.
pub(in crate::elab) struct MacroFailure<C: Core> {
    caught: crate::meta::Caught,
    base: crate::elab::app::ElabSaved<C>,
    state: crate::elab::app::ElabBranch<C::Snap>,
    goals: crate::elab::tactic::Goals,
}

impl<C: Core> Elab<C> {
    // What a driver outside the elaborator needs of it.

    /// The constants the command has added so far.
    pub fn made_consts(&self) -> &[crate::env::Const] {
        &self.effects.consts
    }

    /// Run `f` and give up what it adds to the environment.
    pub fn giving_up_environment<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.with_discarded_environment(f)
    }

    /// Take up a constant something other than this elaborator made (the host's): it is in the environment from
    /// here on, shown to importers as `export` says.
    pub fn adopt_const(&mut self, c: crate::env::Const, export: crate::modules::Exported) -> R<()> {
        self.publish_lean_const(c, export, Default::default())
    }

    /// `enableRealizationsForConst` of the constants `names` that were taken up, which Lean's elaborators call for what
    /// they define: a lemma about one can be made for the declarations after it.
    pub fn adopt_realizations(&mut self, names: &[Name]) {
        use crate::env::Kind;
        for &n in names {
            if self.m.env_get(n).is_some_and(|c| matches!(c.kind, Kind::Def { .. } | Kind::Opaque { .. } | Kind::Induct { .. } | Kind::Ctor { .. })) {
                self.enable_realizations(n);
            }
        }
    }

    /// The `local instance` command `command` (a declaration whose constants were taken up, `name` its instance):
    /// the instance is registered for the rest of the section, as the command does besides declaring it.  The
    /// host's records hold no local registration.
    pub fn adopt_local_instance(&mut self, name: Name, command: &crate::syntax::Syntax) -> R<()> {
        // declaration: modifiers, `instance`: attrKind "instance" optNamedPrio (declId)? declSig declVal
        let instance = command.arg(1);
        let prio = instance.arg(2);
        let priority: u32 = if prio.nargs() == 0 {
            1000
        } else {
            // "(" "priority" ":=" prio ")"
            let n: num_bigint::BigUint = self.priority(&prio.arg(0).arg(3))?;
            u32::try_from(&n).unwrap_or(u32::MAX)
        };
        // Its transparency is among what the host's records say, and nothing of this is the next command's.
        let registered = self.add_instance(name, crate::elab::instances::AttrKind::Local, priority.into());
        self.take_effects();
        registered
    }

    /// What the elaborator keeps of a command's declarations beside the environment (the matchers and auxiliary
    /// lemmas it may use again, the names it marked): how much of it there is now.
    pub fn kept_mark(&self) -> KeptMark {
        KeptMark {
            matchers: self.module_matchers.len(),
            aux_lemmas: self.module_aux_lemmas.len(),
            aux_restore: self.aux_restore.len(),
            marked_meta: self.marked_meta.len(),
            entries: self.new_entries.len(),
        }
    }

    /// Forget what was kept since `mark`: of declarations that are given up with the environment they were in.
    pub fn forget_kept_since(&mut self, mark: KeptMark) {
        self.module_matchers.truncate(mark.matchers);
        self.module_aux_lemmas.truncate(mark.aux_lemmas);
        self.aux_restore.truncate(mark.aux_restore);
        self.marked_meta.truncate(mark.marked_meta);
        self.new_entries.truncate(mark.entries);
        self.aux_decls.clear();
    }

    /// Take the auxiliary lemmas among the constants `names` (Lean's `mkAuxLemma`: `decl._simp_i_j`,
    /// `decl._proof_i_j`), which were taken up from the host, for the lemmas of the module: a later declaration
    /// that needs a lemma of the same statement uses the one there is, as Lean does, and makes none of its own.
    pub fn adopt_aux_lemmas(&mut self, names: &[Name]) {
        for &name in names {
            let last = {
                let all = &self.m.st_ref().names;
                all.display(all.erase_macro_scopes(name)).rsplit('.').next().unwrap_or_default().to_string()
            };
            // `_simp_3`, `_proof_1`: made while the declaration itself was elaborated.  A lemma made inside the proof
            // of a theorem (`_simp_1_3`: the name generator of the proof's task is a child of the declaration's) is
            // known to that proof alone: Lean elaborates proofs apart from the file's main line, and what a proof
            // adds to the lemmas is not there for the declarations after it.
            let index = last.strip_prefix("_simp_").or_else(|| last.strip_prefix("_proof_"));
            if !index.is_some_and(|i| !i.is_empty() && i.bytes().all(|b| b.is_ascii_digit())) || self.module_aux_lemmas.iter().any(|l| l.name == name) {
                continue;
            }
            let Some(constant) = self.m.env_get(name) else { continue };
            if !matches!(constant.kind, crate::env::Kind::Thm { .. }) {
                continue;
            }
            let ty = constant.ty;
            let private = self.m.st_ref().names.is_private(name);
            // The lemma Lean asked for as one to tag `@[defeq]` is tagged; so is one it found to be a `rfl`
            // theorem without being asked, which is taken for the former here.
            let defeq = self.m.info().defeq.contains(&name);
            self.module_aux_lemmas.push(crate::elab::AuxLemma { name, ty, private, defeq, adopted: true });
        }
    }

    /// Among the constants taken up (`adopt_const`), the matchers and the sparse `casesOn` combinators: a later
    /// `match` whose matcher would be the same uses the one that is there, as Lean does with those of the module
    /// (`Match.Extension`, `sparseCasesOnCacheExt`).
    pub fn adopt_matchers(&mut self, names: &[Name]) {
        use crate::elab::matcher::{ModuleMatcher, ModuleMatcherKind};
        for &name in names {
            let reusable = self.m.info().matchers.contains_key(&name) || self.m.info().sparse_cases_on.contains_key(&name);
            if !reusable || self.module_matchers.iter().any(|m| m.name == name) {
                continue;
            }
            // `match_3`, `_sparseCasesOn_2`: made while the declaration itself was elaborated.  One made inside the
            // proof of a theorem (`match_1_3`: the name generator of the proof's task is a child of the
            // declaration's) or by a constant made on demand (`f.match_1.splitter._sparseCasesOn_2`) is known there
            // alone: Lean keeps what a proof or such a constant adds to the matchers apart from the file's main
            // line (`matcherExt`, `sparseCasesOnCacheExt`: `asyncMode := .local`).
            let (last, prefix, of_splitter) = {
                let all = &self.m.st_ref().names;
                let bare = all.erase_macro_scopes(name);
                let prefix = all.prefix(bare);
                // A splitter of another module's private matcher is not found reserved: the name of the matcher is not
                // told by its own.
                (all.display(bare).rsplit('.').next().unwrap_or_default().to_string(), prefix, all.last_str(prefix) == Some("splitter"))
            };
            let index = last.strip_prefix("match_").or_else(|| last.strip_prefix("_sparseCasesOn_"));
            if !index.is_some_and(|i| !i.is_empty() && i.bytes().all(|b| b.is_ascii_digit())) || of_splitter || self.reserved_name(prefix).is_some() {
                continue;
            }
            self.module_matchers.push(ModuleMatcher { name, kind: ModuleMatcherKind::Replay });
        }
    }

    // Messages.

    /// The texts of the errors logged since the last call: the log is taken.
    pub fn logged_errors(&mut self) -> Vec<String> {
        let log = std::mem::take(&mut self.messages);
        self.said = log.iter().filter(|m| !m.silent).map(|m| crate::editor::Said::of(m)).collect();
        log.iter().filter(|m| m.severity == Severity::Error).map(|m| m.text.get().cloned().unwrap_or_default()).collect()
    }

    /// The current message count in the enclosing command log.
    pub(in crate::elab) fn current_msg_len(&mut self) -> usize {
        self.messages.len()
    }

    /// Start the empty log of a speculative computation.
    pub(in crate::elab) fn isolate_messages(&mut self) -> R<()> {
        self.messages = MessageLog::default();
        Ok(())
    }

    /// Isolate the log of a snapshot task; whether the task's log is reported apart (never: there are no tasks).
    pub(in crate::elab) fn isolate_task_messages(&mut self) -> R<bool> {
        let mut log = MessageLog::default();
        log.reported_errors = has_errors(self)?;
        self.messages = log;
        Ok(false)
    }

    fn append_log(&mut self, branch: MessageLog) -> R<()> {
        for m in branch.iter() {
            self.messages.push_shared(m.clone());
        }
        Ok(())
    }

    /// Append the messages of an isolated log to the restored caller's log.
    pub(in crate::elab) fn append_messages(&mut self, branch: MessageLog) -> R<()> {
        self.append_log(branch)
    }

    /// Append the messages a snapshot task logged to the caller's log.
    pub(in crate::elab) fn append_task_messages(&mut self, task: MessageLog) -> R<()> {
        self.append_log(task)
    }

    /// Append the unreported warnings from an isolated log to the restored caller's log.
    pub(in crate::elab) fn append_warning_messages(&mut self, branch: MessageLog) -> R<()> {
        for m in branch.iter().filter(|m| m.severity == Severity::Warning) {
            self.messages.push_shared(m.clone());
        }
        Ok(())
    }

    /// Return a completed native task to its caller: its refusals; its messages are the caller's already.
    pub(in crate::elab) fn append_native_snapshot_task(&mut self, mut task: MessageLog, _marker_id: Option<u64>) -> R<()> {
        self.messages.suppressed_kernel_refusals.append(std::mem::take(&mut task.suppressed_kernel_refusals));
        Ok(())
    }

    pub(in crate::elab) fn replace_snapshot_tasks(&mut self, _ids: &[u64], _replacements: Vec<LeanMessageLog>, _reasons: Vec<String>) -> R<()> {
        Ok(())
    }

    /// Splice logged message fragments into `self.messages` at their recorded indices (sorted non-decreasing).
    pub(in crate::elab) fn splice_message_logs(&mut self, splices: Vec<(usize, MessageLog)>) -> R<()> {
        if splices.iter().all(|(_, l)| l.len() == 0) {
            return Ok(());
        }
        let orig = std::mem::take(&mut self.messages);
        let orig_items: Vec<_> = orig.iter().cloned().collect();
        let rep_count = orig_items.iter().take_while(|m| m.reported).count();
        self.messages.snapshot_tasks = orig.snapshot_tasks;
        self.messages.reported_errors = orig.reported_errors;
        self.messages.suppressed_kernel_refusals = orig.suppressed_kernel_refusals;
        let mut cursor = 0usize;
        for (pos, log) in splices {
            let target = pos.clamp(rep_count, orig_items.len());
            while cursor < target {
                self.messages.push_shared(orig_items[cursor].clone());
                cursor += 1;
            }
            for m in log.iter() {
                self.messages.push_shared(m.clone());
            }
        }
        while cursor < orig_items.len() {
            self.messages.push_shared(orig_items[cursor].clone());
            cursor += 1;
        }
        Ok(())
    }

    /// What kind of attribute `n` names: a simp set's (`mkSimpAttr`), or another.  The table of the attributes
    /// that exist is Lean's; here a name that is no simp set's is taken as another attribute's, and what is asked of
    /// an attribute that has no native handler is reported as unsupported where it is asked.
    pub fn dependency_attribute(&mut self, n: Name) -> Option<super::AttrKind> {
        let text = self.m.st_ref().names.display(n).to_string();
        if matches!(text.as_str(), "simp" | "seval") || self.m.simp_set(n).is_some() {
            Some(super::AttrKind::Simp)
        } else {
            Some(super::AttrKind::Other)
        }
    }

    /// The text of the file being elaborated: the parser's when a view of it is set, the driver's otherwise.
    pub(crate) fn source(&self) -> std::sync::Arc<str> {
        match &self.parser_view {
            Some(view) => view.src.clone(),
            None => self.file_text.clone(),
        }
    }

    /// A message at `start`, ending at `stop` when it has an end position, about `reference`.
    pub(in crate::elab) fn emit_range(
        &mut self,
        _reference: &crate::syntax::Syntax,
        start: u32,
        _stop: Option<u32>,
        severity: Severity,
        msg: crate::meta::ErrMsg,
        _linter: Option<Name>,
    ) -> R<()> {
        self.log_refused_exponents()?;
        // `CoreM`'s `logMessage` under `suppressElabErrors`: only a message with a tag it keeps.
        if self.suppress_elab_errors && !msg.kept_on_partial_syntax() {
            return Ok(());
        }
        let src = self.file_text.clone();
        let src: &str = &src;
        let pos = start as usize;
        let prefix = &src[..src.floor_char_boundary(pos.min(src.len()))];
        let line = 1 + prefix.bytes().filter(|&b| b == b'\n').count();
        let column = if pos > src.len() { pos - src.len() } else { prefix.rsplit('\n').next().unwrap_or("").chars().count() };
        let severity = if severity == Severity::Warning && self.scope_option("warningAsError").as_deref() == Some("true") {
            Severity::Error
        } else {
            severity
        };
        let text = msg.formatted().expect("every message is native").to_owned();
        self.messages.push(Message { line, column, end: None, name: None, severity, silent: false, flags: Default::default(), text: text.into(), lean: None, reported: false });
        Ok(())
    }

    /// A silent, tagged message (`goalsAccomplished` in server mode).  Nothing reads them.
    pub(in crate::elab) fn emit_silent_tagged_message(&mut self, _reference: &crate::syntax::Syntax, _severity: Severity, _tag_name: &str, _text: &str) -> R<()> {
        Ok(())
    }

    /// The error of a metavariable left unassigned.
    pub(in crate::elab) fn log_unassigned_mvar(
        &mut self,
        reference: &Stx,
        lead: &str,
        goal: u32,
        _ctx: crate::meta::Ctx,
        _app: Option<Expr>,
        _extra: Option<&crate::meta::msg_data::MsgData>,
    ) -> R<()> {
        let ty = self.m.mdecl(goal).ty;
        let ty = crate::pp::pp(&self.m, ty, 32);
        let msg: crate::meta::ErrMsg = format!("{lead}\n  ⊢ {ty}").into();
        self.emit_message(reference, Severity::Error, msg, None)
    }

    pub(in crate::elab) fn log_unassigned_levels_lean(&mut self, reference: &Stx, _ctx: crate::meta::Ctx, _data: Option<&crate::meta::msg_data::MsgData>, expr: Expr) -> R<()> {
        let e = crate::pp::pp(&self.m, expr, 32);
        let msg: crate::meta::ErrMsg = format!("don't know how to synthesize universe level metavariables in\n  {e}").into();
        self.emit_message(reference, Severity::Error, msg, None)
    }

    pub(in crate::elab) fn universe_constraint_reference(&mut self, entry: &Postponed) -> R<crate::syntax::Syntax> {
        match entry.origin.as_ref() {
            PostponedOrigin::Native { reference, .. } => Ok(reference.clone()),
            PostponedOrigin::Lean { .. } => unreachable!("no Lean code makes a universe constraint"),
        }
    }

    // Syntax.

    /// `stx` as the elaborator's tree.  A quotation or a `match` on syntax in it is code about syntax, which the
    /// elaborator that meets it reports as unsupported.
    pub fn command_syntax(&mut self, stx: &crate::parse::stx::Stx) -> R<crate::syntax::Syntax> {
        Ok(stx.to_syntax())
    }

    /// Expand term macros while preserving the original syntax for elaborators that inspect it.
    pub(crate) fn expand_term_macros(&mut self, stx: &Stx) -> R<Stx> {
        let names = &mut self.m.st().names;
        let unexpanded = ["Lean.Parser.Term.byTactic", "Lean.Parser.Term.byTactic'", "Lean.Parser.Term.do", "Lean.Parser.Term.precheckedQuot", "Lean.Parser.Tactic.quotSeq"].map(|s| names.of(s));
        expand_go(self, &unexpanded, stx)
    }

    /// Lean's `expandMacro?` on `stx`: the expansion by the latest macro of its kind that does not reject it as
    /// unsupported, `None` when no macro applies, the error a macro throws otherwise.
    pub(crate) fn lean_meta_expand_macro(&mut self, stx: &Stx) -> Option<R<Stx>> {
        self.lean_meta_expand_imported_macro(stx)
    }

    /// Run a term's macro dispatch when the file or a dependency provides a macro.  The outer `None` leaves dispatch
    /// to the native elaborator.
    pub(crate) fn lean_meta_expand_dependency_macro(&mut self, stx: &Stx) -> Option<R<Option<Stx>>> {
        if !self.has_dependency_macro_of(stx) {
            return None;
        }
        Some(self.expand_by_templates(stx).transpose())
    }

    /// Whether a macro declared outside Lean's own libraries is in force for `stx`'s kind.
    fn has_dependency_macro_of(&mut self, stx: &Stx) -> bool {
        let crate::syntax::Node::Node(kind, _) = &*stx.0 else { return false };
        syntax_view().is_some_and(|view| view.outside_toolchain(*kind, &|ns| self.scope.active.contains(&ns)))
    }

    /// The expansion by the macros in force: Lean's own macros of a kind ported natively expand natively when no
    /// other library declares one for it.
    pub(crate) fn lean_meta_expand_imported_macro(&mut self, stx: &Stx) -> Option<R<Stx>> {
        if let Some(r) = self.lean_meta_expand_core_macro(stx) {
            return r;
        }
        self.expand_by_templates(stx)
    }

    /// The native expansion by Lean's own macro of `stx`'s kind, when it is ported and no other library declares a
    /// macro for the kind.
    fn lean_meta_expand_core_macro(&mut self, stx: &Stx) -> Option<Option<R<Stx>>> {
        if !matches!(&*stx.0, crate::syntax::Node::Node(..)) || self.has_dependency_macro_of(stx) {
            return None;
        }
        Some(match self.core_macro(stx)? {
            Ok(Some(x)) => Some(Ok(x.with_quotation_info(stx.synth_info(), stx))),
            Ok(None) => None,
            Err(e) if e.is_error() || e.is_runtime() => Some(Err(e)),
            Err(_) => Some(crate::meta::err("core macro")),
        })
    }

    /// The expansion by the template macros in force, as Lean's `expandMacroImpl?` tries them: the newest first, each
    /// with a fresh macro scope, the first that takes the syntax deciding.  A macro whose definition is code cannot
    /// be tried: the term is then unsupported.
    fn expand_by_templates(&mut self, stx: &Stx) -> Option<R<Stx>> {
        let crate::syntax::Node::Node(kind, _) = &*stx.0 else { return None };
        let defs = syntax_view()?.macros(*kind, &|ns| self.scope.active.contains(&ns));
        let null = self.m.st().names.of("null");
        for def in &defs {
            let def = &finished(def);
            let Some(native) = &def.native else {
                if !def.toolchain
                    && let Err(e) = self.builtin_known(def.decl, || format!("a macro for `{}` whose definition is code", self.m.st_ref().names.display(*kind)))
                {
                    return Some(Err(e));
                }
                // A macro of a library whose definition is code, which Shomei knows the behaviour of.
                match self.known_term_macro(def.decl, stx) {
                    Some(Ok(())) => continue,
                    Some(Err(e)) => return Some(Err(e)),
                    None => {}
                }
                match self.mathlib_term_macro(def.decl, stx) {
                    Some(Ok(Some(expansion))) => return Some(Ok(expansion)),
                    Some(Ok(None)) => continue,
                    Some(Err(e)) => return Some(Err(e)),
                    None => {}
                }
                if std::env::var_os("SHOMEI_DEBUG_MACROS").is_some() {
                    eprintln!("[macros] code: {}", self.m.st_ref().names.display(def.decl));
                }
                let kind = self.m.st_ref().names.display(*kind);
                return Some(Err(unsupported(format!("a macro for `{kind}` whose definition is code"))));
            };
            let scope = self.fresh_macro_scope();
            for (pat, template) in &native.alts {
                let mut binds = Vec::new();
                if !crate::elab::syntax_cmds::native_macro::matches(&mut self.m.st().names, pat, stx, &mut binds) {
                    continue;
                }
                let mut scoped = |n: Name| self.add_scope(n, scope);
                return Some(match crate::elab::syntax_cmds::native_macro::instantiate(template, &binds, stx.synth_info(), null, &mut scoped) {
                    Some(expansion) => Ok(expansion),
                    None => {
                        let kind = self.m.st_ref().names.display(*kind);
                        Err(unsupported(format!("a macro for `{kind}` whose template does not fit its pattern")))
                    }
                });
            }
        }
        None
    }

    /// What a macro of a library does with the term `stx`, for the macros whose definitions are code and whose
    /// behaviour Shomei knows: `Some(Ok(()))` when the macro does not take the syntax
    /// (`Macro.throwUnsupported`: the next macro or the elaborator has it), an error when it would expand it in a
    /// way Shomei does not follow.  `None` for a macro Shomei does not know.
    ///
    /// - Qq's rule for `match` (`Qq/Match.lean`) takes a `match` one of whose patterns has `~q(…)` in it.
    fn known_term_macro(&mut self, decl: Name, stx: &Stx) -> Option<R<()>> {
        fn any_node(stx: &Stx, f: &mut dyn FnMut(&Stx) -> bool) -> bool {
            f(stx) || stx.args().iter().any(|a| any_node(a, f))
        }
        let shown = self.m.st_ref().names.display(decl).to_string();
        if shown.contains("_aux_Qq_Match___macroRules_Lean_Parser_Term_match") {
            // The patterns are the left-hand sides of the alternatives.
            let alts = stx.args().last().cloned().unwrap_or_else(Stx::missing);
            let names = &self.m.st_ref().names;
            let quoted = any_node(&alts, &mut |s| matches!(&*s.0, crate::syntax::Node::Node(k, _) if names.display(*k).starts_with("Qq.")));
            return Some(if quoted { Err(unsupported("a `match` on `~q(…)`")) } else { Ok(()) });
        }
        None
    }

    /// The macros of this file for `k` that the elaborator itself registered.  The reader registers them
    /// ([`SyntaxView`]): the elaborator holds none.
    pub(in crate::elab) fn module_macros_for(&self, _k: Name) -> Vec<Arc<crate::elab::syntax_cmds::native_macro::NativeMacro>> {
        Vec::new()
    }

    pub(in crate::elab) fn expand_module_macro_at(&mut self, m: &crate::elab::syntax_cmds::native_macro::NativeMacro, stx: &crate::syntax::Syntax, scope: u64) -> Option<crate::syntax::Syntax> {
        let null = self.m.st().names.of("null");
        for (p, t) in &m.alts {
            let mut binds = Vec::new();
            if crate::elab::syntax_cmds::native_macro::matches(&mut self.m.st().names, p, stx, &mut binds) {
                return crate::elab::syntax_cmds::native_macro::instantiate(t, &binds, stx.synth_info(), null, &mut |n| self.add_scope(n, scope));
            }
        }
        None
    }

    /// The macros `defs` a command of the file defines, with the identifiers of their templates resolved here: in
    /// the scope of the command and the environment before it, as Lean resolves the identifiers of a quotation
    /// where the quotation is written (`getPreresolved`).  The reader, which made `defs`, resolved them without the
    /// file's own declarations.  The macros as finished are the ones the commands after this one expand with.
    pub fn finish_macros(&mut self, defs: &[Arc<MacroDef>]) -> Vec<MacroDef> {
        use crate::elab::syntax_cmds::native_macro::Tmpl;
        fn walk<C: Core>(e: &mut Elab<C>, t: &mut Tmpl) {
            match t {
                Tmpl::Ident(name, pre, _) => {
                    let resolved = e.preresolve_here(*name);
                    if !resolved.is_empty() {
                        *pre = resolved;
                    }
                }
                Tmpl::Node(_, ts) | Tmpl::OptScope(ts, _) => ts.iter_mut().for_each(|t| walk(e, t)),
                Tmpl::ManyScope { each, .. } => walk(e, each),
                Tmpl::Atom(_) | Tmpl::AtomAt(..) | Tmpl::Var(..) | Tmpl::Many(_) | Tmpl::Sep(..) | Tmpl::Opt(_) => {}
            }
        }
        let mut out = Vec::with_capacity(defs.len());
        for def in defs {
            let mut def: MacroDef = (**def).clone();
            if let Some(native) = &mut def.native {
                for (_, template) in &mut native.alts {
                    walk(self, template);
                }
            }
            FINISHED.with(|f| f.borrow_mut().insert(def.decl, Arc::new(def.clone())));
            out.push(def);
        }
        out
    }

    /// What a quotation written here preresolves the identifier `val` to: the constants it resolves to with their
    /// fields, a section variable (or one followed by fields) by its unique name, the namespaces it names.
    fn preresolve_here(&mut self, val: Name) -> Vec<crate::syntax::Pre> {
        use crate::syntax::Pre;
        let ns = self.scope.ns;
        let mut pre: Vec<Pre> = crate::elab::resolve::resolve_global_name(self, ns, val)
            .into_iter()
            .map(|(c, fields)| {
                let fields: Vec<Arc<str>> = fields.iter().map(|f| Arc::from(self.m.st_ref().names.display(*f).to_string())).collect();
                Pre::Decl(c, fields)
            })
            .collect();
        // `v.field` too, by `v`'s name (`resolveSectionVariable`).
        let mut id = val;
        let mut fields: Vec<Arc<str>> = Vec::new();
        while let Some(last) = self.m.st_ref().names.last_str(id).map(Arc::<str>::from) {
            if let Some(var) = self.scope.vars.iter().rev().find(|v| !v.anonymous && v.name == id) {
                pre.push(Pre::Decl(var.uid, fields));
                break;
            }
            fields.insert(0, last);
            id = self.m.st_ref().names.prefix(id);
        }
        if let Ok(namespaces) = self.resolve_namespace(val) {
            pre.extend(namespaces.into_iter().map(Pre::Namespace));
        }
        pre
    }

    // Options of equations.

    /// Lean's `withEqnOptions decl`: `f` under the current options with `eqnAffectingOptions` reset to their defaults.
    pub(in crate::elab) fn with_eqn_options<T>(&mut self, _decl: Name, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let opts = *self.m.opts();
        let outer_scope = self.scope.options.clone();
        self.set_eqn_options(Vec::new());
        let result = f(self);
        self.scope.options = outer_scope;
        *self.m.opts_mut() = opts;
        result
    }

    /// `f` in the realization context of an equation of `decl`: the options `decl` was declared with.
    pub(in crate::elab) fn with_equation_options<T>(&mut self, decl: Name, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let opts = *self.m.opts();
        let outer_scope = self.scope.options.clone();
        if let Some((declared, scope)) = self.declaration_options.get(&decl).cloned() {
            *self.m.opts_mut() = declared;
            self.scope.options = scope;
        } else if self.is_imported_const(decl) {
            *self.m.opts_mut() = self.m.project_opts();
            self.scope.options = Default::default();
        }
        self.set_eqn_options(Vec::new());
        let result = f(self);
        self.scope.options = outer_scope;
        *self.m.opts_mut() = opts;
        result
    }

    fn set_eqn_options(&mut self, saved: Vec<(String, String)>) {
        const DEFAULTS: [(&str, &str); 3] =
            [("backward.eqns.nonrecursive", "true"), ("backward.eqns.deepRecursiveSplit", "true"), ("backward.defeqAttrib.useBackward", "false")];
        let defaults = DEFAULTS.iter().map(|&(k, v)| (k.to_owned(), v.to_owned()));
        for (key, value) in defaults.chain(saved) {
            self.m.opts_mut().set(&key, &value);
            self.scope.options.push((key, value));
        }
    }

    /// `Term.withoutModifyingElabMetaStateWithInfo`: discard temporary metavariables and term state on either exit.
    pub(in crate::elab) fn without_modifying_elab_meta_state_with_info<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let meta = self.m.save();
        let (pending, synth, synth_refs) = (self.pending.clone(), self.synth.clone(), self.synth_refs.clone());
        let (level_errors, mvar_errors) = (self.level_errors.clone(), self.mvar_errors.clone());
        let levels = self.level_names.len();
        let next = self.next_param_idx;
        let recs = self.let_recs_to_lift.len();
        let result = f(self);
        (self.pending, self.synth, self.synth_refs) = (pending, synth, synth_refs);
        (self.level_errors, self.mvar_errors) = (level_errors, mvar_errors);
        self.level_names.truncate(levels);
        self.next_param_idx = next;
        self.let_recs_to_lift.truncate(recs);
        self.m.restore(meta);
        result
    }

    // What the elaborator does not take itself.

    /// Nothing, when the builtin that stands for the code of a library declaring `name` is in force
    /// (`language/catalog.md`, 上流の定義との照合); else `what` is unsupported, with the reason when the name is of a
    /// library that Shomei has builtins for.
    pub(in crate::elab) fn builtin_known(&self, name: Name, what: impl Fn() -> String) -> R<()> {
        let names = &self.m.st_ref().names;
        if names.builtin_in_force(name) {
            return Ok(());
        }
        let why = if names.is_of_code_library(name) { " (its source has no registered fingerprint)" } else { "" };
        Err(unsupported(format!("{}{why}", what())))
    }

    /// The term elaborator's fallback for a syntax kind it does not support.  In leap-elab that is a term elaborator
    /// written in Lean; here the kind is unsupported.
    pub(in crate::elab) fn lean_meta_term(&mut self, stx: &Stx, expected: Option<Expr>) -> Option<R<Expr>> {
        let kind = self.m.st_ref().names.display(stx.kind()).to_string();
        if let Err(e) = self.builtin_known(stx.kind(), || format!("the term syntax `{kind}`")) {
            return Some(Err(e));
        }
        if let Some(result) = self.catalog_term(stx, expected) {
            return Some(result);
        }
        Some(Err(unsupported(format!("the term syntax `{kind}`"))))
    }

    /// A term elaborator of `stx`'s kind declared outside Lean's own libraries runs before the elaborator's own: it
    /// is code, so the term is unsupported.
    pub(in crate::elab) fn lean_meta_term_first(&mut self, stx: &Stx, expected: Option<Expr>) -> Option<R<Expr>> {
        if self.m.st_ref().names.builtin_in_force(stx.kind())
            && let Some(result) = self.catalog_term(stx, expected)
        {
            return Some(result);
        }
        let crate::syntax::Node::Node(kind, _) = &*stx.0 else { return None };
        if !syntax_view().is_some_and(|view| view.has_elab(*kind, &|ns| self.scope.active.contains(&ns))) {
            return None;
        }
        let kind = self.m.st_ref().names.display(*kind).to_string();
        Some(Err(unsupported(format!("a term elaborator for `{kind}` whose definition is code"))))
    }

    /// A tactic the elaborator does not take itself: the macros of its kind, as [`Elab::tactic_macros`] tries them.
    /// In leap-elab what is left is a tactic written in Lean; here it is unsupported.
    pub(in crate::elab) fn lean_meta_tactic(&mut self, stx: &Stx, goals: &mut crate::elab::tactic::Goals) -> Option<R<()>> {
        Some(match self.tactic_macros(stx, goals) {
            Ok(TacticMacros::Done) => Ok(()),
            Ok(TacticMacros::Failed(failure)) => Err(self.raise_macro_failure(*failure, goals)),
            Ok(TacticMacros::None) => {
                let kind = self.m.st_ref().names.display(stx.kind()).to_string();
                if let Err(e) = self.builtin_known(stx.kind(), || format!("the tactic `{kind}`")) {
                    return Some(Err(e));
                }
                // The tactics of libraries that Shomei has its own version of.
                match kind.as_str() {
                    "Mathlib.Tactic.tacticSimp_rw___" => self.tac_simp_rw(stx, goals),
                    "Mathlib.Tactic.normNum" | "Mathlib.Tactic.normNum1" => self.tac_norm_num(stx, goals),
                    "Mathlib.Tactic.Ring.ring1" => self.tac_ring1(stx.arg(1).nargs() > 0, goals),
                    "Mathlib.Tactic.RingNF.ringNF" => self.tac_ring_nf(stx, goals),
                    "Mathlib.Tactic.RingNF.ring1NF" => self.tac_ring1_nf(stx, goals),
                    "Mathlib.Tactic.Abel.abel1" => self.tac_abel1(stx, goals),
                    "Mathlib.Tactic.Abel.abelNF" => self.tac_abel_nf(stx, goals),
                    "Mathlib.Tactic.LinearCombination.linearCombination" => self.tac_linear_combination(stx, goals),
                    "Mathlib.Tactic.FieldSimp.fieldSimp" => self.tac_field_simp(stx, goals),
                    "Mathlib.Tactic.FieldSimp.field" => self.tac_field(stx, goals),
                    "Lean.Parser.Tactic.failIfSuccess" => self.tac_fail_if_success(stx, goals),
                    "Lean.Parser.Tactic.falseOrByContra" => self.tac_false_or_by_contra(goals),
                    "Batteries.Tactic.exacts" => self.tac_exacts(stx, goals),
                    "Mathlib.Tactic.wlog" => self.tac_wlog(stx, false, goals),
                    "Mathlib.Tactic.wlog!" => self.tac_wlog(stx, true, goals),
                    "Mathlib.Tactic.lift" => self.tac_lift(stx, goals),
                    "Mathlib.Linter.HaveILetI.tacticLetI__" => self.tac_let_i(stx, "Lean.Parser.Tactic.tacticLetI__", goals),
                    "Mathlib.Linter.HaveILetI.tacticHaveI__" => self.tac_let_i(stx, "Lean.Parser.Tactic.tacticHaveI__", goals),
                    "Mathlib.Tactic.tacticApply_At_" => self.tac_apply_at(stx, goals),
                    "Lean.Elab.Tactic.finCases" => self.tac_fin_cases(stx, goals),
                    "Mathlib.Tactic.splitIfs" => self.tac_split_ifs(stx, goals),
                    "Mathlib.Tactic.failIfNoProgress" => self.tac_fail_if_no_progress(stx, goals),
                    "Mathlib.Tactic.Choose.choose" => self.tac_choose(stx, goals),
                    "Batteries.Tactic.tacticTrans___" => self.tac_trans(stx, goals),
                    "Lean.Parser.Tactic.solveByElim" => self.tac_solve_by_elim(stx, goals),
                    "Lean.Parser.Tactic.applyRules" => self.tac_apply_rules(stx, false, goals),
                    "Lean.Parser.Tactic.applyAssumption" => self.tac_apply_rules(stx, true, goals),
                    "Mathlib.Tactic.casesM" => self.tac_cases_matching(stx, false, goals),
                    "Mathlib.Tactic.constructorM" => self.tac_cases_matching(stx, true, goals),
                    "Mathlib.Tactic.Tauto.tauto" => self.tac_tauto(stx, goals),
                    "Aesop.Frontend.Parser.aesopTactic" | "Aesop.Frontend.Parser.aesopTactic?" => self.tac_aesop(stx, goals),
                    "CategoryTheory.cat_disch" => self.tac_cat_disch(goals),
                    "CategoryTheory.sorryIfSorry" => self.tac_sorry_if_sorry(goals),
                    "Mathlib.Tactic.linarith" => self.tac_linarith(stx, false, goals),
                    "Mathlib.Tactic.nlinarith" => self.tac_linarith(stx, true, goals),
                    "Batteries.Tactic.tacticPick_goal_" => self.tac_pick_goal(stx, goals),
                    "Batteries.Tactic.tacticOn_goal_=>_" => self.tac_on_goal(stx, goals),
                    // Mathlib's `show`: Lean's, and a linter's warning.
                    "Mathlib.Linter.Style.show" => {
                        let show = self.stx(r#"(Lean.Parser.Tactic.show "show" $t)"#, &[("t", crate::elab::stx_tmpl::Bind::One(stx.arg(1)))]);
                        self.eval_tactic(&show, goals)
                    }
                    "Mathlib.Meta.FunProp.funPropTacStx" => self.tac_fun_prop(stx, goals),
                    "Mathlib.Tactic.inferOptParam" => self.tac_infer_param(goals),
                    "Mathlib.Tactic.filterUpwards" => self.tac_filter_upwards(stx, goals),
                    "Mathlib.Tactic.intervalCases" => self.tac_interval_cases(stx, goals),
                    "Mathlib.Tactic.GCongr.gcongr" => self.tac_gcongr(stx, goals),
                    "Mathlib.Tactic.GRewrite.grewriteSeq" => self.tac_grewrite(stx, Form::Plain, false, goals),
                    "Mathlib.Tactic.GCongr.gconvert" => self.tac_gconvert(stx, goals),
                    "Mathlib.Tactic.GCongr.tacticRel[_]" => self.tac_rel(stx, goals),
                    "Mathlib.Tactic.useSyntax" => self.tac_use(stx, false, goals),
                    "Mathlib.Tactic.tacticUse!___,,+" | "Mathlib.Tactic.tacticUse!___,," => self.tac_use(stx, true, goals),
                    "Mathlib.Tactic.setTactic" => self.tac_set(stx, goals),
                    "Mathlib.Tactic.Contrapose.contrapose" => self.tac_contrapose(goals),
                    "Mathlib.Tactic.Push.pushStx" => self.tac_push(stx, goals),
                    "Mathlib.Tactic.Push.push_neg" => self.tac_push_neg(&stx.arg(1), &stx.arg(2), true, goals),
                    "Congr!.congr!" => self.tac_congr_bang(stx, goals),
                    "Mathlib.Tactic.convert" => self.tac_convert(stx, goals),
                    "Mathlib.Tactic.convertTo" => self.tac_convert_to(stx, goals),
                    "Lean.Parser.Tactic.symm" => self.tac_symm(stx, goals),
                    _ if kind.ends_with("Mathlib.Tactic.Order.order_core") => self.tac_order_core(stx, goals),
                    // The local tactics that the macros of `contrapose!` and `by_cases!` run.
                    _ if kind.ends_with("Mathlib.Tactic.Contrapose.tacticTry_push_not_") => {
                        let here = Stx::node(self.k.null, vec![]);
                        self.tac_push_neg(&stx.arg(1), &here, false, goals)
                    }
                    _ if kind.contains("Mathlib.Tactic.ByCases.tacticTry_push_not_at") => self.tac_push_not_hyp(&stx.arg(1), &stx.arg(2), goals),
                    // A macro of a conv tactic comes back here with Lean's own.
                    _ if kind.starts_with("Lean.Parser.Tactic.Conv.") && kind != "Lean.Parser.Tactic.Conv.conv" && self.conv_native(&kind) => self.eval_conv_core(stx, goals),
                    // `conv' => s`: `s` on the goals of a conversion.
                    "Lean.Parser.Tactic.Conv.convTactic" => self.eval_conv(&stx.arg(2), goals),
                    "Lean.Parser.Tactic.funInduction" => self.tac_fun_induction(stx, false, goals),
                    "Lean.Parser.Tactic.funCases" => self.tac_fun_induction(stx, true, goals),
                    "Lean.Parser.Tactic.extractLets" => self.tac_extract_lets(stx, goals),
                    "Lean.Parser.Tactic.liftLets" => self.tac_lift_lets(stx, goals),
                    "Lean.Parser.Tactic.letToHave" => self.tac_let_to_have(stx, goals),
                    "Lean.Parser.Tactic.simpAutoUnfold" => self.tac_auto_unfold(stx, "Lean.Parser.Tactic.simp", "simp", goals),
                    "Lean.Parser.Tactic.simpAllAutoUnfold" => self.tac_auto_unfold(stx, "Lean.Parser.Tactic.simpAll", "simp_all", goals),
                    "Lean.Parser.Tactic.dsimpAutoUnfold" => self.tac_auto_unfold(stx, "Lean.Parser.Tactic.dsimp", "dsimp", goals),
                    "Mathlib.Tactic.Module.tacticMatch_scalars" => self.tac_match_scalars(goals),
                    "Mathlib.Tactic.Module.tacticModule" => self.tac_module(goals),
                    "Mathlib.Tactic.ComputeDegree.computeDegree" => self.tac_compute_degree(stx, goals),
                    "Lean.Parser.Tactic.normCast0" => self.tac_norm_cast0(stx, goals),
                    "Mathlib.Tactic.ModCases.tacticMod_cases_:_%_" => self.tac_mod_cases(stx, goals),
                    "Mathlib.Tactic.tacticWhnf__" => self.tac_def_eq(stx, "whnf", goals),
                    "Mathlib.Tactic.etaReduceStx" => self.tac_def_eq(stx, "eta_reduce", goals),
                    "Mathlib.Tactic.etaExpandStx" => self.tac_def_eq(stx, "eta_expand", goals),
                    "Mathlib.Tactic.refoldLetStx" => self.tac_def_eq(stx, "refold_let", goals),
                    "Mathlib.Tactic.convEta_reduce" => self.conv_def_eq(stx, "eta_reduce", goals),
                    "Mathlib.Tactic.convEta_expand" => self.conv_def_eq(stx, "eta_expand", goals),
                    "Mathlib.Tactic.convRefold_let_" => self.conv_def_eq(stx, "refold_let", goals),
                    "Batteries.Tactic.Conv.equals" => self.conv_equals(stx, goals),
                    "Batteries.Tactic.casePatt" => self.tac_case_patt(stx, true, goals),
                    "Batteries.Tactic.casePatt'" => self.tac_case_patt(stx, false, goals),
                    "Lean.Parser.Tactic.injections" => self.tac_injections(stx, goals),
                    "Lean.Parser.Tactic.clearValue" => self.tac_clear_value(stx, goals),
                    "Batteries.Tactic.tacticMap_tacs[_;]" => self.tac_map_tacs(stx, goals),
                    "Batteries.Tactic.generalizeProofsElab" => self.tac_generalize_proofs(stx, goals),
                    _ if kind.starts_with("Mathlib.Tactic.Push.convPush_neg") => self.conv_push_neg(stx, goals),
                    _ if kind.starts_with("Mathlib.Tactic.Push.convPush_") => self.conv_push(stx, goals),
                    // LeanArchitect's `/-- … -/ tac`: the text goes to an extension of the package, the proof is `tac`'s.
                    "Mathlib.MoveAdd.moveOperTac" => match stx.arg(1).ident_name() {
                        Some(op) => self.tac_move_oper(op, &stx.arg(2), goals),
                        None => crate::meta::err("move_oper: an operation expected"),
                    },
                    "Mathlib.MoveAdd.tacticMove_add_" => {
                        let op = self.m.n("HAdd.hAdd");
                        self.tac_move_oper(op, &stx.arg(1), goals)
                    }
                    "Mathlib.MoveAdd.tacticMove_mul_" => {
                        let op = self.m.n("HMul.hMul");
                        self.tac_move_oper(op, &stx.arg(1), goals)
                    }
                    "Architect.tacticDocComment" => {
                        let private = "_private.";
                        let name = self.decl_name;
                        if name == Name::ANON || self.m.st_ref().names.display(name).to_string().starts_with(private) {
                            return Some(crate::meta::err("a proof's text needs a declaration that is not private"));
                        }
                        self.eval_tactic(&stx.arg(1), goals)
                    }
                    "Mathlib.Tactic.DepRewrite.depRewriteSeq" => self.tac_dep_rewrite(stx, false, goals),
                    "Mathlib.Tactic.DepRewrite.depRwSeq" => self.tac_dep_rewrite(stx, true, goals),
                    "Mathlib.Tactic.DepRewrite.Conv.depRewrite" => self.conv_dep_rewrite(stx, false, goals),
                    "Mathlib.Tactic.DepRewrite.Conv.depRw" => self.conv_dep_rewrite(stx, true, goals),
                    "Mathlib.Tactic.betaReduceStx" => self.tac_beta_reduce(stx, goals),
                    "Mathlib.Tactic.applyFun" => self.tac_apply_fun(stx, goals),
                    "Mathlib.Tactic.Nontriviality.nontriviality" => self.tac_nontriviality(stx, goals),
                    "Mathlib.Tactic.congrM" => self.tac_congr_m(stx, goals),
                    "Mathlib.Tactic.Borelize.tacticBorelize___" => self.tac_borelize(stx, goals),
                    "Mathlib.Tactic.induction'" => self.tac_induction_names(stx, goals),
                    "Mathlib.Tactic.cases'" => self.tac_cases_names(stx, goals),
                    "Lean.Elab.Tactic.clearExceptTactic" => self.tac_clear_except(stx, goals),
                    "Lean.Elab.Tactic.inhabit" => self.tac_inhabit(stx, goals),
                    "Tactic.ReduceModChar.reduce_mod_char" => self.tac_reduce_mod_char(stx, false, goals),
                    "Tactic.ReduceModChar.reduce_mod_char!" => self.tac_reduce_mod_char(stx, true, goals),
                    "Mathlib.Tactic.Positivity.positivity" => self.tac_positivity(stx, goals),
                    // The suggestion it logs is no part of the proof.
                    "Mathlib.Tactic.tacticTry_this__" => self.eval_tactic(&stx.arg(1), goals),
                    _ => Err(unsupported(format!("the tactic `{kind}`"))),
                }
            }
            Err(e) => Err(e),
        })
    }

    /// Whether the macros of the tactic kind `k` are tried before the elaborator's own tactic of the kind: a
    /// library outside Lean's own declares one (Lean tries the macros of a kind, the newest first, before its
    /// builtin elaborators).
    pub(in crate::elab) fn tactic_macros_first(&self, k: Name) -> bool {
        syntax_view().is_some_and(|view| view.outside_toolchain(k, &|ns| self.scope.active.contains(&ns)))
    }

    /// Lean's `expandEval` over the macros of the kind of the tactic `stx`: each macro in force, the newest first,
    /// expands the tactic (by the first of its alternatives whose pattern takes it; a macro none of whose patterns
    /// does is passed over), and the expansion runs; one that fails is undone, and the next macro is tried.  The
    /// first that succeeds decides.  When all fail, the failure is the last one's, with the state it left behind
    /// (`throwExs`): the errors an aborted expansion logged are the only trace of why it failed.  A macro whose definition is
    /// code cannot be tried: the tactic is unsupported then (a macro before it that succeeded has decided already).
    pub(in crate::elab) fn tactic_macros(&mut self, stx: &Stx, goals: &mut crate::elab::tactic::Goals) -> R<TacticMacros<C>> {
        let crate::syntax::Node::Node(kind, _) = &*stx.0 else { return Ok(TacticMacros::None) };
        let kind = *kind;
        let defs = syntax_view().map(|view| view.macros(kind, &|ns| self.scope.active.contains(&ns))).unwrap_or_default();
        // A macro of a library whose definition is code, which Shomei has its own version of: taken when the
        // macro is the only one of its kind (a project that adds its own rules has changed the tactic).
        if defs.len() == 1 && finished(&defs[0]).native.is_none() {
            let node = kind;
            let kind = self.m.st_ref().names.display(kind).to_string();
            let code = || format!("a macro for `{kind}` whose definition is code");
            self.builtin_known(node, code)?;
            if !defs[0].toolchain {
                self.builtin_known(defs[0].decl, code)?;
            }
            match kind.as_str() {
                "Batteries.Tactic.byContra" => self.tac_by_contra(stx, goals)?,
                "Lean.Elab.Tactic.Ext.tacticExt1___" => self.tac_ext1(stx, goals)?,
                "Batteries.Tactic.congrConfigWith" => self.tac_congr_with(stx, goals)?,
                "Mathlib.Tactic.tacticNth_rw_____" => self.tac_nth_rewrite(stx, true, goals)?,
                "Mathlib.Tactic.GRewrite.grwSeq" => self.tac_grewrite(stx, Form::Plain, true, goals)?,
                "Mathlib.Tactic.GRewrite.applyRwSeq" => self.tac_grewrite(stx, Form::Apply, true, goals)?,
                "Mathlib.Tactic.GRewrite.tacticApply_rewrite___" => self.tac_grewrite(stx, Form::Apply, false, goals)?,
                "Mathlib.Tactic.GRewrite.tacticNth_grw_____" => self.tac_grewrite(stx, Form::Nth, true, goals)?,
                "Mathlib.Tactic.GRewrite.tacticNth_grewrite_____" => self.tac_grewrite(stx, Form::Nth, false, goals)?,
                "Mathlib.Tactic.tacticNth_rewrite_____" => self.tac_nth_rewrite(stx, false, goals)?,
                "Mathlib.Tactic.measurability" | "Mathlib.Tactic.measurability?" => self.tac_aesop_in("Measurable", goals)?,
                "tacticContinuity" | "tacticContinuity?" => self.tac_aesop_in("Continuous", goals)?,
                "CategoryTheory.aesop_cat" | "CategoryTheory.aesop_cat?" => self.tac_aesop_cat(stx, goals)?,
                "tacticBound[_]" => self.tac_bound(stx, goals)?,
                "finiteness" | "finiteness?" => self.tac_finiteness(stx, true, goals)?,
                "finiteness_nonterminal" => self.tac_finiteness(stx, false, goals)?,
                "Lean.Parser.Tactic.simpAutoUnfold" => self.tac_auto_unfold(stx, "Lean.Parser.Tactic.simp", "simp", goals)?,
                "Lean.Parser.Tactic.simpAllAutoUnfold" => self.tac_auto_unfold(stx, "Lean.Parser.Tactic.simpAll", "simp_all", goals)?,
                "Lean.Parser.Tactic.dsimpAutoUnfold" => self.tac_auto_unfold(stx, "Lean.Parser.Tactic.dsimp", "dsimp", goals)?,
                "ArithmeticFunction.arith_mult" => self.tac_arith_mult(stx, goals)?,
                "Lean.Parser.Tactic.constructorBang" => self.tac_constructor_bang(stx, goals)?,
                "Mathlib.Tactic.Zify.zify" => self.tac_cast_simp(stx, &["zify_simps", "push_cast"], goals)?,
                "Mathlib.Tactic.Qify.qify" => self.tac_cast_simp(stx, &["zify_simps", "qify_simps", "push_cast"], goals)?,
                "Mathlib.Tactic.Rify.rify" => self.tac_cast_simp(stx, &["zify_simps", "qify_simps", "rify_simps", "push_cast"], goals)?,
                "Lean.Parser.Tactic.tacticRw_mod_cast___" => self.tac_rw_mod_cast(stx, goals)?,
                "Mathlib.Tactic.ByCases.byCases!" => self.tac_by_cases_push(stx, goals)?,
                "Mathlib.Tactic.ByContra.byContra!" => self.tac_by_contra_push(stx, goals)?,
                _ => return Err(unsupported(format!("a macro for `{kind}` whose definition is code"))),
            }
            return Ok(TacticMacros::Done);
        }
        let null = self.m.st().names.of("null");
        let mut failure: Option<Box<MacroFailure<C>>> = None;
        for def in &defs {
            let def = &finished(def);
            let Some(native) = &def.native else {
                let kind = self.m.st_ref().names.display(kind);
                return Err(unsupported(format!("a macro for `{kind}` whose definition is code")));
            };
            let scope = self.fresh_macro_scope();
            let mut expansion = None;
            for (pat, template) in &native.alts {
                let mut binds = Vec::new();
                if !crate::elab::syntax_cmds::native_macro::matches(&mut self.m.st().names, pat, stx, &mut binds) {
                    continue;
                }
                let mut scoped = |n: Name| self.add_scope(n, scope);
                match crate::elab::syntax_cmds::native_macro::instantiate(template, &binds, stx.synth_info(), null, &mut scoped) {
                    Some(made) => expansion = Some(made),
                    None => {
                        let kind = self.m.st_ref().names.display(kind);
                        return Err(unsupported(format!("a macro for `{kind}` whose template does not fit its pattern")));
                    }
                }
                break;
            }
            let Some(expansion) = expansion else { continue };
            let base = self.save_elab();
            let (saved_goals, lctx) = (goals.clone(), self.m.lctx());
            match self.with_macro_scope(scope, |me| me.eval_tactic(&expansion, goals)) {
                Ok(()) => return Ok(TacticMacros::Done),
                Err(ex) => {
                    let caught = ex.into_caught().map_err(crate::meta::Runtime::raise)?;
                    let state = self.elab_branch(&base);
                    self.restore_elab(&base);
                    self.m.set_lctx(lctx);
                    let left = std::mem::replace(goals, saved_goals);
                    // The elaborator declining the syntax is no failure to report.
                    if !matches!(caught, crate::meta::Caught::UnsupportedSyntax) {
                        failure = Some(Box::new(MacroFailure { caught, base, state, goals: left }));
                    }
                }
            }
        }
        Ok(failure.map_or(TacticMacros::None, TacticMacros::Failed))
    }

    /// Lean's `throwExs`: the state the failed expansion left, and its exception.
    pub(in crate::elab) fn raise_macro_failure(&mut self, failure: MacroFailure<C>, goals: &mut crate::elab::tactic::Goals) -> crate::meta::Ex {
        self.goto_elab(&failure.base, &failure.state);
        *goals = failure.goals;
        failure.caught.raise()
    }

    /// A match the compilation of which is stuck: an error.
    pub(in crate::elab) fn throw_stuck_match(&mut self, _problem: &crate::elab::matcher::Problem) -> R<()> {
        crate::meta::err("failed to compile pattern matching, stuck")
    }

    /// The enclosing declaration's noncomputable tag.
    pub(in crate::elab) fn term_decl_noncomputable(&mut self) -> R<bool> {
        let name = self.decl_name;
        if name == Name::ANON {
            return Ok(false);
        }
        let tag = crate::record::Record::Tag(crate::record::Tag::Noncomputable, name);
        Ok(self.new_entries.contains(&tag) || self.effects.entries.contains(&tag))
    }

    /// Reject a declaration carrying metavariables before it is added (the kernel's `declHasMVars`): the text, and
    /// what stands for the declaration meanwhile.
    pub(in crate::elab) fn native_decl_term_refusal(&mut self, c: &crate::env::Const) -> R<Option<(String, PreliminaryConstant)>> {
        let st = self.m.st_ref();
        if !std::iter::once(c.ty).chain(c.value_if_ready()).any(|e| st.ex.has_any_mvar(e)) {
            return Ok(None);
        }
        let name = st.names.display(c.name).to_string();
        Ok(Some((format!("declaration has metavariables '{name}'"), PreliminaryConstant)))
    }

    /// Reject a declaration carrying metavariables or free variables before it is added (the kernel's
    /// `declHasMVars` and `declHasFVars`).
    pub(in crate::elab) fn native_decl_open_refusal(&mut self, c: &crate::env::Const) -> R<Option<crate::meta::Ex>> {
        let st = self.m.st_ref();
        let found = std::iter::once(c.ty).chain(c.value_if_ready()).find_map(|e| {
            if st.ex.has_any_mvar(e) {
                Some("declaration has metavariables")
            } else if st.ex.has_fvar(e) {
                Some("declaration has free variables")
            } else {
                None
            }
        });
        let Some(what) = found else { return Ok(None) };
        let name = st.names.display(c.name).to_string();
        Ok(Some(crate::meta::Ex::error(format!("(kernel) {what} '{name}'"))))
    }

    // Constants Lean code would add.

    fn sorry_axiom(&mut self, name: Name) -> crate::env::Const {
        let st = self.m.st();
        let sorry = st.names.of("sorryAx");
        let one = st.lv.succ(crate::level::LevelStore::ZERO);
        let f = st.cnst(sorry, &[one]);
        let prop = st.prop();
        let tt = st.names.of("Bool.true");
        let tt = st.cnst(tt, &[]);
        let ty = st.apps(f, &[prop, tt]);
        crate::env::Const { name, lparams: Vec::new(), ty, kind: crate::env::Kind::Axiom, unsafe_: false }
    }

    /// What stands for a declaration that cannot be one: an axiom of its type when the type is closed, else `sorry`.
    pub(in crate::elab) fn provisional_malformed_const(&mut self, d: &crate::env::Const) -> (crate::env::Const, crate::kernel::worker::Fallback, Option<crate::env::Const>) {
        use crate::env::Kind;
        use crate::kernel::worker::Fallback;
        let ty = d.ty;
        let clean_type = {
            let st = self.m.st_ref();
            !st.ex.has_any_mvar(ty) && !st.has_fvar(ty)
        };
        if !clean_type {
            let c = self.sorry_axiom(d.name);
            return (c.clone(), Fallback::Sorry, Some(c));
        }
        let c = crate::env::Const { name: d.name, lparams: d.lparams.clone(), ty, kind: Kind::Axiom, unsafe_: false };
        if matches!(d.kind, Kind::Def { .. } | Kind::Thm { .. }) {
            (c, Fallback::AtType, None)
        } else {
            let sorry = self.sorry_axiom(d.name);
            (c, Fallback::Sorry, Some(sorry))
        }
    }

    pub(in crate::elab) fn preliminary_decl_info(&mut self, _c: &crate::env::Const) -> R<PreliminaryConstant> {
        Ok(PreliminaryConstant)
    }

    pub(in crate::elab) fn publish_lean_const(&mut self, c: crate::env::Const, export: crate::modules::Exported, limit: crate::kernel::worker::CheckLimit) -> R<()> {
        self.publish_lean_const_inner(c, export, limit, None)
    }

    pub(in crate::elab) fn publish_lean_const_held(
        &mut self,
        c: crate::env::Const,
        export: crate::modules::Exported,
        limit: crate::kernel::worker::CheckLimit,
        replacement: crate::env::Const,
    ) -> R<()> {
        self.publish_lean_const_inner(c, export, limit, Some(replacement))
    }

    fn publish_lean_const_inner(
        &mut self,
        c: crate::env::Const,
        export: crate::modules::Exported,
        limit: crate::kernel::worker::CheckLimit,
        replacement: Option<crate::env::Const>,
    ) -> R<()> {
        let name = c.name;
        // The kernel's `alreadyDeclared`: a constant of the name this module sees.
        if self.m.sees_name_in_view(name) {
            return crate::meta::err(format!("(kernel) constant has already been declared '{}'", self.m.st_ref().names.display(name)));
        }
        match replacement {
            Some(axiom) => self.install_const_held_with_limit(c, export, limit, axiom)?,
            None => self.install_const_with_limit(c, export, limit)?,
        }
        self.register_name_prefixes(name)?;
        // The environment's copy, whose terms outlive this command's.
        let added = self.m.env_get(name).cloned().expect("a constant add_const added");
        self.effects.consts.push(added);
        Ok(())
    }
}

fn expand_go<C: Core>(e: &mut Elab<C>, unexpanded: &[Name], s: &Stx) -> R<Stx> {
    use crate::syntax::{Node, Syntax};
    let Node::Node(k, args) = &*s.0 else { return Ok(s.clone()) };
    // A quotation elaborates its own antiquotations. Its quoted syntax retains command and term macros as data.
    if unexpanded.contains(k) || crate::elab::syntax_cmds::quot::is_quotation_kind(&e.m.st_ref().names, *k) {
        return Ok(s.clone());
    }
    if let Some(expanded) = e.with_ref(s, |me| me.lean_meta_expand_macro(s).transpose())? {
        return expand_go(e, unexpanded, &expanded);
    }
    let args = args.iter().map(|a| expand_go(e, unexpanded, a)).collect::<Result<Vec<_>, _>>()?;
    Ok(Syntax::with_info(Node::Node(*k, args), s.1))
}
