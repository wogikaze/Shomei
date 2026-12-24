//! Where leap-elab's elaborator calls interpreted Lean code or mirrors its state in Lean's, and Shomei has neither
//! (D6): each operation takes the path leap-elab takes without a Lean runtime, or reports that what was asked for is
//! unsupported.  The signatures are leap-elab's.
#![allow(clippy::too_many_arguments)]
use super::*;
use crate::elab::log::MessageLog;
use crate::elab::simp::{SimpCfg, SimpCtx, Step};
use crate::elab::tactic::Goals;
use crate::meta::{Ctx, ErrMsg, Ex, HintSuggestion, Msg, Postponed, R, msg_data};
use crate::syntax::Syntax;
use crate::syntax::Syntax as Stx;
use crate::elab::do_elab::{ControlInfo, DoCont, DoCtx};
use crate::elab::matcher::Problem;
use crate::lean_rt::obj::Obj;
use std::sync::Arc;

impl<C: Core> Elab<C> {
    /// The active registrations in the second stage of Lean's custom eliminator map.
    pub(in crate::elab) fn active_custom_eliminator(&mut self, _induction: bool, _key: &[Name]) -> crate::meta::R<Option<Name>> {
        Ok(None)
    }

    /// Lean's `TryThis.addSuggestion`: the message and code action belong to `keyword`, and the edit replaces `original` with the pretty-printed tactic.
    pub(crate) fn add_tactic_suggestion( &mut self, _keyword: &crate::syntax::Syntax, _original: &crate::syntax::Syntax, _replacement: &crate::syntax::Syntax, ) -> R<()> {
        Ok(())
    }

    pub(in crate::elab) fn add_term_suggestion( &mut self, _keyword: &Stx, _original: Stx, _replacement: crate::expr::Expr, ) -> R<()> {
        Ok(())
    }

    /// Whether `record_extra_mod_use_from_decl decl is_meta` would add an entry the module does not have.
    pub(in crate::elab) fn adds_extra_mod_uses(&mut self, _decl: crate::name::Name, _is_meta: bool) -> R<bool> {
        Ok(false)
    }

    pub(in crate::elab) fn app_ambiguity(&mut self, messages: &[crate::meta::ErrMsg]) -> crate::meta::ErrMsg {
        format!("Ambiguous term with {} possible interpretations", messages.len()).into()
    }

    /// Append extra `SnapshotTask`s onto `self.messages.snapshot_tasks` (taking ownership for O(extra.len())).
    pub(in crate::elab) fn append_extra_snapshot_tasks(&mut self, _extra: Vec<SnapshotTaskObj>) -> R<()> {
        Ok(())
    }

    /// The module's `auxLemmasExt` state as a forked proof body starts, which the body's end restores ([`Self::restore_aux_lemma_cache`]).
    pub(in crate::elab) fn aux_lemma_cache_mark(&mut self) -> Option<AuxLemmaMark> {
        None
    }

    pub(in crate::elab) fn bind_meta_message(&mut self, _msg: &crate::meta::ErrMsg) -> R<()> {
        Ok(())
    }

    /// A native realization completed for Lean code adds its constants to the caller's environment together.
    pub(in crate::elab) fn bind_native_realization(&mut self, _made: &[Name]) {}

    /// Build a Lean `MessageLog` for a refusal task, optionally prepending `inherited.markAllReported`.
    pub(in crate::elab) fn build_refusal_message_log( &mut self, _task: MessageLog, _inherited: Option<LeanMessageLog>, ) -> R<Option<LeanMessageLog>> {
        Ok(None)
    }

    pub(in crate::elab) fn check_attribute_use(&mut self, _name: crate::name::Name) -> R<()> {
        Ok(())
    }

    /// Check all deferred `pending_kernel_markers` after `report_snapshot_tasks` has awaited every task in `snapshot_tasks`, pushing any genuinely discarded refusal in.
    pub(in crate::elab) fn check_pending_kernel_markers(&mut self) -> R<()> {
        Ok(())
    }

    /// Check only the resolution being elaborated, so speculative application branches own their messages.
    pub(in crate::elab) fn check_term_deprecation(&mut self, _reference: &Stx, _e: Expr, _component: Option<crate::elab::app::IdentComponent>, _allow_suggestion: bool) -> R<()> {
        Ok(())
    }

    /// Drop synchronous `addDecl` kernel-refusal tracking at the end of a top-level command.
    pub(in crate::elab) fn clear_sync_kernel_refusals(&mut self) {}

    /// Compile a published declaration group before elaborating its dependents.
    pub(in crate::elab) fn compile_published(&mut self, _names: &[Name]) -> R<()> {
        Ok(())
    }

    /// Lean's `compileDecls` on the first `n` definitions of the compile queue, with the code generation hints applied so far.
    pub(in crate::elab) fn compile_queued(&mut self, _n: usize) -> R<()> {
        Ok(())
    }

    /// Compile the executable part of recursive recovery within its synchronous attempt.
    pub(in crate::elab) fn compile_recovery(&mut self, _from: usize) -> R<()> {
        Ok(())
    }

    /// `constructor`'s configuration (`Parser.Tactic.ConstructorConfig`): whether the first matching constructor is
    /// taken without looking at the others.
    pub(in crate::elab) fn constructor_first(&mut self, cfg: &Stx, _goals: &[u32]) -> R<bool> {
        Ok(self.native_flags(cfg, "constructor", [("first", false)])?[0])
    }

    /// `copyExtraModUses`' entry: added when new to the module's `extraModUses`.
    pub(in crate::elab) fn copy_extra_mod_use(&mut self, _module: crate::name::Name, _exported: bool, _meta: bool) -> R<()> {
        Ok(())
    }


    /// `decide`'s configuration (`Parser.Tactic.DecideConfig`).
    pub(in crate::elab) fn decide_config(&mut self, cfg: &Stx, _goals: &[u32], native: bool) -> R<crate::elab::tactic_basic::DecideConfig> {
        let [kernel, native_code, zeta_reduce, revert] = self.native_flags(cfg, "decide", [("kernel", false), ("native", false), ("zetaReduce", true), ("revert", false)])?;
        let defaults = (kernel, native_code, zeta_reduce, revert) == (false, false, true, false);
        // The elaborator's `decide` reduces lets as the default does; `native_decide` with settings is not read here.
        if !zeta_reduce || (native && !defaults) {
            return Err(unsupported("a setting of `decide` that is not read here"));
        }
        Ok(crate::elab::tactic_basic::DecideConfig { kernel, native: native_code, revert })
    }

    /// Query the reserved-name predicates registered in the active environment, including native realizations.
    pub(in crate::elab) fn declaration_name_reserved(&mut self, _name: crate::name::Name) -> R<bool> {
        Ok(false)
    }

    /// Publish a kernel-checked inductive block in the current environment.
    pub(in crate::elab) fn declare_inductive(&mut self, block: &[crate::env::Const], nested: crate::env::NestedRecursors) -> Result<(), String> {
        self.m.declare_inductive(block, nested)
    }

    pub(in crate::elab) fn default_on_linter_enabled(&mut self, option: &str) -> R<bool> {
        Ok(self.scope_option(option).or_else(|| self.scope_option("linter.all")).as_deref() != Some("false"))
    }

    /// Lean's `findDeprecatedArg? env decl arg`'s new parameter: `None` when `arg` is no deprecated parameter of `decl`, `Some(None)` when it was removed.
    pub(in crate::elab) fn deprecated_arg_of(&mut self, _decl: Name, _arg: Name) -> R<Option<Option<Name>>> {
        Ok(None)
    }

    /// `decl`'s `[deprecated_arg]` entries (`deprecatedArgExt`): each deprecated parameter and its new parameter, read once per module (and again after its `[deprecate.
    pub(in crate::elab) fn deprecated_args_of(&mut self, _decl: Name) -> R<Vec<(Name, Option<Name>)>> {
        Ok(Vec::new())
    }

    /// `deprecatedSyntaxExt`'s entry for syntax kind `kind`: `None` when `kind` is not deprecated, else its deprecation text; without the meta layer no syntax is depre.
    pub(in crate::elab) fn deprecated_syntax_of(&mut self, _kind: Name) -> R<Option<Option<Arc<str>>>> {
        Ok(None)
    }

    pub(in crate::elab) fn do_elem_overrides_builtin(&mut self, _kind: Name) -> R<bool> {
        Ok(false)
    }

    /// `norm_cast`'s configuration `stx` (its `optConfig`, with items) as Lean's `elabNormCastConfig` elaborates it on `goals`: the simp configuration its passes run w.
    pub(in crate::elab) fn elab_norm_cast_config(&mut self, stx: &crate::syntax::Syntax, _goals: &[u32]) -> crate::meta::R<SimpCfg> {
        self.native_norm_cast_config(stx)
    }

    /// The configuration of `simp`, `simp_all` or `dsimp` (Lean's `elabSimpConfig`), read from its syntax; no user
    /// options.
    pub(in crate::elab) fn elab_simp_config( &mut self, stx: &crate::syntax::Syntax, _goals: &[u32], kind: crate::elab::simp_args::SimpKind, ) -> crate::meta::R<(SimpCfg, Option<LeanSimpOptions>)> {
        let mut cfg = self.native_simp_config(stx, kind)?;
        cfg.instances |= self.m.opts().dsimp_instances;
        if cfg.arith {
            let support = self.m.n("Nat.Internal.Linear.ExprCnstr.eq_of_toNormPoly_eq");
            cfg.arith = self.m.find(support).is_some();
        }
        Ok((cfg, None))
    }

    /// Log a previously constructed message at its reporting location.
    pub(in crate::elab) fn emit_message( &mut self, reference: &crate::syntax::Syntax, severity: crate::elab::log::Severity, msg: crate::meta::ErrMsg, linter: Option<crate::name::Name>, ) -> R<()> {
        let start = reference.head_pos().unwrap_or(0);
        let stop = reference.tail_end().unwrap_or(start);
        self.emit_range(reference, start, Some(stop), severity, msg, linter)
    }

    /// Native work whose environment is discarded afterwards (an `example`, which Lean elaborates without modifying the environment) runs at a constants epoch of its o.
    pub(in crate::elab) fn enter_discarded_branch(&mut self) -> Option<usize> {
        None
    }

    /// Query the error explanation extension, preserving an explanation with no removal version.
    pub(in crate::elab) fn error_explanation_version(&mut self, _name: crate::name::Name) -> R<Option<Option<String>>> {
        Ok(None)
    }

    /// The text of `msg`: a Lean exception's formatted, on first use, in the environment it was thrown in.
    pub(crate) fn error_text<'a>(&mut self, msg: &'a crate::meta::ErrMsg) -> &'a str {
        msg.formatted().expect("every message is native")
    }

    /// What `ex` says: an error's text, else the exception's name.
    pub(crate) fn ex_text(&mut self, ex: &crate::meta::Ex) -> String {
        match ex.message() {
            Some(msg) => self.error_text(msg).to_owned(),
            None => format!("{ex:?}"),
        }
    }


    /// `match_syntax.expand` on a term `match` with quotation patterns, made by the `do` elaborator: its patterns as written, its right-hand sides as they are.
    pub(crate) fn expand_syntax_match(&mut self, _m: &crate::syntax::Syntax) -> crate::meta::R<crate::syntax::Syntax> {
        Err(unsupported("a `match` on syntax"))
    }

    pub(crate) fn extra_mod_uses_in_scope(&mut self) -> R<Vec<(crate::name::Name, bool, bool)>> {
        Ok(Vec::new())
    }

    /// `decl`'s `[deprecated_arg]` entries change.
    pub(in crate::elab) fn forget_deprecated_args(&mut self, _decl: Name) {}

    /// The module's `deprecated_syntax` entries change.
    pub(in crate::elab) fn forget_deprecated_syntax(&mut self) {}

    pub(in crate::elab) fn freeze_diagnostics(&mut self) {}

    /// Whether a forwarded Lean caller's message scope is suspended above `self.messages` (`messages::enter`), so `self.messages.lean == None` falls back to `caller.ge.
    pub(in crate::elab) fn has_suspended_message_scope(&mut self) -> bool {
        false
    }

    /// Whether syntax of `kind` is of the parser category `category`, asked for `doElem` alone: the kinds of Lean's
    /// own parsers (`Lean/Parser/Do.lean`), and those that `syntax … : doElem` names by itself.
    pub(in crate::elab) fn imported_parser_category_contains(&mut self, category: Name, kind: Name) -> R<bool> {
        const BUILTIN: [&str; 30] = [
            "doLet", "doLetElse", "doLetExpr", "doLetMetaExpr", "doLetRec", "doLetArrow", "doErased", "doErasedArrow", "doReassign", "doReassignArrow", "doHave",
            "doIf", "doUnless", "doFor", "doMatch", "doMatchExpr", "doTry", "doBreak", "doContinue", "doReturn", "doDbgTrace", "doIdbg", "doAssert",
            "doDebugAssert", "doAssertion", "doRepeat", "doWhile", "doRepeatUntil", "doExpr", "doNested",
        ];
        debug_assert_eq!(category, self.k.do_elem_category);
        let shown = self.m.st_ref().names.display(kind).to_string();
        if let Some(own) = shown.strip_prefix("Lean.Parser.Term.") {
            return Ok(BUILTIN.contains(&own));
        }
        Ok(shown.rsplit('.').next().is_some_and(|last| last.trim_start_matches('«').starts_with("doElem")))
    }

    /// When a suspended Lean caller's message scope is active, install an explicit empty Lean `MessageLog` on `self.messages.lean` so `current(rt)` and `has_errors` se.
    pub(in crate::elab) fn init_isolated_lean_messages(&mut self) -> R<Option<LeanMessageLog>> {
        Ok(None)
    }

    /// Diagnostic goal rendering through the same Lean printer as unsolved-goal messages.
    pub(in crate::elab) fn instance_diagnostic(&mut self, diagnostic: crate::elab::instances::InstanceDiagnostic) -> R<String> {
        let _ = diagnostic;
        Ok("the instance problem cannot be shown".to_string())
    }

    /// Look up a lemma created by Lean code in its current environment's `auxLemmasExt`.
    pub(in crate::elab) fn interpreted_aux_lemma(&mut self, _ty: crate::expr::Expr, _private: bool, _defeq: bool) -> Option<Name> {
        None
    }

    /// Whether `name` is marked deprecated in Lean's `deprecatedAttr` extension (`Lean.Linter.isDeprecated`).
    pub(in crate::elab) fn is_deprecated_decl(&mut self, _name: Name) -> R<bool> {
        Ok(false)
    }

    /// `isMarkedMeta` for the native command's declarations and imported declarations.
    pub(in crate::elab) fn is_marked_meta(&mut self, n: crate::name::Name) -> R<bool> {
        Ok(self.marked_meta.contains(&n))
    }



    /// The exception Lean's synchronous `addDecl` raises for a kernel refusal.
    pub(in crate::elab) fn kernel_refusal_exception(&mut self, report: &crate::kernel::report::Report) -> R<crate::meta::Ex> {
        Ok(crate::meta::Ex::error(report.text.clone()))
    }

    /// The syntax before each of the `n` latest expansions of the macro stack (`MacroStackElem.before`), the latest first: the native expansions, then those of the int.
    pub(in crate::elab) fn latest_macro_befores(&mut self, _n: usize) -> crate::meta::R<Vec<Syntax>> {
        Ok(Vec::new())
    }

    /// Lean’s registered application time for this attribute.
    pub(in crate::elab) fn lean_attr_time(&mut self, _n: crate::name::Name) -> AttrTime {
        AttrTime::AfterTypeChecking
    }


    /// Run an interpreted builtin command on the native environment and retain its extension entries.
    pub(in crate::elab) fn lean_builtin_command(&mut self, decl: &str, label: &str, _core_tactic: bool, _stx: &crate::parse::stx::Stx) -> R<()> {
        // The doc strings of the constructors and fields: no declaration depends on them.
        if decl == "Leap.inductiveDocs" {
            return Ok(());
        }
        Err(unsupported(format!("the command elaborator `{decl}` ({label})")))
    }

    /// Lean's `isBuiltinSimproc` of `n`: whether the builtin initializers registered it (`builtinSimprocDeclsRef`).
    pub(in crate::elab) fn lean_builtin_simproc(&mut self, _n: crate::name::Name) -> bool {
        false
    }

    pub(in crate::elab) fn lean_builtin_tactic(&mut self, decl: &str, _goals: &mut Goals) -> R<()> {
        Err(unsupported(format!("the tactic `{decl}`")))
    }

    pub(in crate::elab) fn lean_builtin_term(&mut self, name: &str, _stx: &Stx, _expected: Option<crate::expr::Expr>) -> R<crate::expr::Expr> {
        Err(unsupported(format!("the term elaborator `{name}`")))
    }

    /// The cbv simproc `name` (Lean code) on `e`, in a `SimpM` of `cbvCore` with `max_steps` (`Leap.runCbvSimproc`): the new term and its proof (`None` for `.rfl`), wh.
    pub(in crate::elab) fn lean_cbv_simproc(&mut self, _name: Name, _e: Expr, _max_steps: u64) -> R<(Option<(Expr, Expr)>, bool, bool)> {
        Err(unsupported("a `cbv` simproc written in Lean"))
    }

    /// Run attribute `n`'s handler on `decl` through `LeapMeta.runAttribute`: the records of what it adds, `None` when it rejects its syntax.
    pub(crate) fn lean_code_aux(&mut self, _n: crate::name::Name) {}

    pub(in crate::elab) fn lean_do_is_pure(&mut self, _ops: &Obj, _e: Expr) -> R<Option<Expr>> {
        Err(unsupported("a `do` block of a monad whose operations are Lean code"))
    }

    pub(in crate::elab) fn lean_do_op(&mut self, _ctx: &DoCtx<C>, _op: DoOp) -> R<Expr> {
        Err(unsupported("a `do` block of a monad whose operations are Lean code"))
    }

    pub(in crate::elab) fn lean_legacy_do(&mut self, _stx: &Syntax, _expected: Option<Expr>) -> R<Expr> {
        Err(unsupported("the legacy `do` elaborator"))
    }

    /// Fast path for plain Markdown `moduleDoc` commands (`/-! .
    pub(in crate::elab) fn lean_meta_add_module_doc(&mut self, _doc: &str, _range: [u32; 6]) -> R<bool> {
        Ok(false)
    }

    /// `cbv`'s attribute data in the current module's environment as Lean code sees it (`Leap.cbvData`), as JSON.
    pub(crate) fn lean_meta_cbv_data(&mut self) -> R<String> {
        Err(unsupported("the data of `cbv`"))
    }

    /// Capture a scoped command's environment, options, namespace and opens for its info tree.
    pub(crate) fn lean_meta_command_info_context(&mut self) -> Option<Result<crate::elab::info_tree::LeanContext, String>> {
        None
    }


    /// Lean's `compileDecls` on the definitions the command compiles (`compile_queue`), now in the environment: in a file build, which runs their code; a corpus run ga.
    pub(in crate::elab) fn lean_meta_compile(&mut self) -> R<()> {
        Ok(())
    }

    /// Lean's delta deriving of the classes `classes` (`derivingClass` syntax) for the definition `decl`, run on the meta layer: it is Lean's elaborator's.
    pub(crate) fn lean_meta_def_deriving(&mut self, _decl: crate::name::Name, _classes: &[crate::syntax::Syntax]) -> R<()> {
        Err(unsupported("deriving for a definition"))
    }

    /// Lean's deriving handlers for `class` on `types` (`applyDerivingHandlers`), run as a command on the meta layer: what they declare and the records of what they ad.
    pub(crate) fn lean_meta_derive(&mut self, _class: crate::name::Name, _types: &[crate::name::Name]) -> R<()> {
        Err(unsupported("a deriving handler"))
    }

    /// Whether `class`'s deriving handlers are the toolchain's alone (`Leap.derivingHandlersAreToolchain`), which the native ports stand in for; without the meta layer.
    pub(crate) fn lean_meta_deriving_handlers_are_toolchain(&mut self, class: crate::name::Name) -> R<bool> {
        let _ = class;
        Ok(true)
    }

    pub(crate) fn lean_meta_discharge(&mut self, _h: &LeanDisch, _ctx: &mut SimpCtx, _ty: Expr) -> crate::meta::R<Option<Expr>> {
        Err(unsupported("a discharger written in Lean"))
    }


    /// `attribute [-attr] decl`'s erasure of Lean's attribute `attr` from `decl` (`stx`, the identifier), through `LeapMeta.runEraseAttribute`.
    pub(in crate::elab) fn lean_meta_erase_attribute(&mut self, _decl: crate::name::Name, _attr: crate::name::Name, _stx: &Stx) -> R<()> {
        Err(unsupported("erasing an attribute whose handler is Lean code"))
    }

    /// A native erasure of declaration `decl` from simp set `set` mirrored in Lean's local extension state.
    pub(in crate::elab) fn lean_meta_erase_local_simp(&mut self, _set: crate::name::Name, _decl: crate::name::Name) -> R<()> {
        Ok(())
    }




    /// Lean's own `grind` attribute `name` (`grind`, `lia` and their `?` and `!` forms) with a pattern kind applied to `decl` (`inst`, an `attrInstance`): Lean's handl.
    pub(in crate::elab) fn lean_meta_grind_attribute(&mut self, _decl: crate::name::Name, _inst: &Stx, _name: &str) -> R<()> {
        Err(unsupported("a local `grind` attribute"))
    }

    /// Lean's handler of the attribute `name`, whichever module registers it, applied to `decl` (`inst`, an `attrInstance`) through `LeapMeta.runAttribute`.
    pub(in crate::elab) fn lean_meta_handler(&mut self, _decl: crate::name::Name, _inst: &Stx, _name: &str) -> Option<R<()>> {
        None
    }

    /// [`Self::lean_meta_info_trees`], asynchronous theorems' proof trees kept behind their holes, in `info.lazy`.
    pub(crate) fn lean_meta_info_trees_lazy(&mut self, _ts: &[crate::elab::info_tree::Tree], _holes: &crate::elab::info_tree::InfoAssignment) -> Option<Result<Vec<crate::elab::info_tree::LeanTree>, String>> {
        None
    }

    /// Whether `n` is a simproc (Lean's `Simp.isSimproc`): a declaration with simproc keys, of the module or an imported one, or a builtin simproc.
    pub(crate) fn lean_meta_is_simproc(&mut self, _n: Name) -> crate::meta::R<bool> {
        Ok(false)
    }

    /// A `local` entry (`record`) mirrored in its extension's local scope in the current module's Lean environment by `add_local` (`Leap.addLocalInstanceEntry`, `Leap.
    pub(in crate::elab) fn lean_meta_local_entry(&mut self, _record: &crate::record::Record, _add_local: &str) -> R<()> {
        Ok(())
    }

    pub(in crate::elab) fn lean_meta_local_simp(&mut self, _set: crate::name::Name, _record: &crate::record::Record) -> R<()> {
        Ok(())
    }

    pub(crate) fn lean_meta_method(&mut self, _h: &LeanFn, _ctx: &mut SimpCtx, _e: Expr, _dsimp: bool) -> crate::meta::R<Step> {
        Err(unsupported("a simp method written in Lean"))
    }

    /// Lean's parser extension takes up the parser entries a command registered (each global, scoped or local), as Lean's syntax commands add them (`Leap.parserEntries.
    pub(crate) fn lean_meta_parser_entries(&mut self, _entries: &[(crate::parse::state::Entry, crate::parse::module::Kind)]) -> R<()> {
        Ok(())
    }

    /// A scope change mirrored on the scoped extensions of the current module's Lean environment.
    pub(crate) fn lean_meta_scope(&mut self, _op: ScopeOp) {}

    /// Whether Lean registers a simp extension (`getSimpExtension?`) or a simproc extension (`Simp.getSimprocExtension?`) under the name `n`: a simp set `simp`'s argum.
    pub(crate) fn lean_meta_simp_ext_registered(&mut self, n: Name) -> crate::meta::R<bool> {
        // A set that has only simprocs, as Mathlib's `field`.
        Ok(self.m.info().simprocs.iter().any(|s| s.set == n && self.m.visible_module(s.module)))
    }



    /// Apply pending scope changes to `macroAttribute` when already materialized so `open` and `namespace` pay for their own scoped macro activations instead of deferr.
    pub(crate) fn lean_meta_sync_macro_scopes(&mut self) {}




    /// Lean's `elabCommandUsing` with the command elaborators a dependency or the module declares for the kind of `stx`, which come before Lean's own (the native elabo.
    pub(in crate::elab) fn lean_meta_user_command(&mut self, _stx: &crate::parse::stx::Stx) -> Option<R<()>> {
        None
    }

    /// The extension's name of simp set `n` (Lean's `getSimpExtension?`), when one is registered.
    pub(crate) fn lean_simp_extension_name(&mut self, _n: Name) -> crate::meta::R<Option<Name>> {
        Ok(None)
    }

    pub(crate) fn lean_simp_fvar_name(&mut self, x: u32) -> Name {
        self.m.fdecl(x).name
    }

    /// The handler Lean's `expandEval` runs for a tactic of kind `kind` whose declaration it records: the latest macro of the kind (`true`), else its latest tactic ela.
    pub(in crate::elab) fn lean_tactic_handler(&mut self, _kind: crate::name::Name) -> R<Option<(crate::name::Name, bool)>> {
        Ok(None)
    }

    /// Elaborate a declaration's Verso doc comment (`Leap.runVersoDoc`) in the local context `lctx` captured before `addDecl`, matching Lean's `addPreDefDocs docCtx`.
    pub(in crate::elab) fn lean_verso_doc(&mut self, _lctx: crate::meta::Ctx, _stx: &crate::syntax::Syntax) -> R<()> {
        Ok(())
    }

    /// Log while the result's universe metavariable is still unassigned.
    pub(in crate::elab) fn log_inductive_universe_warning(&mut self, _levels: &[crate::level::Level], _src: &Stx) -> R<()> {
        Ok(())
    }

    /// The warnings of Lean's `checkExponent` for the exponents the engine refused since the last call, at the current reference, each kind once in the command's messa.
    pub(crate) fn log_refused_exponents(&mut self) -> R<()> {
        Ok(())
    }

    /// Wrap a native task's `MessageLog` (and optional child snapshot tasks) as a Lean `SnapshotTask`, preserving `reported`, `unreported`, and `loggedKinds` for async.
    pub(in crate::elab) fn make_native_snapshot_task( &mut self, _task: MessageLog, _inherited: Option<LeanMessageLog>, ) -> R<Option<SnapshotTaskObj>> {
        Ok(None)
    }

    /// Query the active layer of the scoped reflexivity extension, including local entries.
    /// The `@[refl]` lemmas whose relation matches `rel`, in the order of Lean's table (`reflExt`): the ones of the
    /// modules in view.  Scoped and local ones are not kept in the elaboration data.
    pub(in crate::elab) fn matching_refl_lemmas(&mut self, rel: crate::expr::Expr) -> R<Vec<Name>> {
        let lemmas: Vec<(Name, Vec<crate::meta::discr::Key>)> = self.m.info().refl_lemmas.iter().map(|(name, keys, _)| (*name, keys.clone())).collect();
        let mut trie = crate::meta::discr::Trie::new();
        for (i, (_, keys)) in lemmas.iter().enumerate() {
            trie.insert(keys, i as u32);
        }
        Ok(self.m.dt_get_match(&trie, rel)?.into_iter().map(|i| lemmas[i as usize].0).collect())
    }

    /// The message composed of `parts`.
    pub(crate) fn message_from_parts(&mut self, parts: Vec<crate::meta::msg_data::MsgData>) -> crate::meta::ErrMsg {
        self.msg(crate::meta::msg_data::MsgData::Compose(parts))
    }

    /// Whether error `msg`'s message has tag `tag` (`MessageData.hasTag`), read in Lean from its structure; a plain text has none.
    pub(crate) fn message_has_tag(&mut self, _msg: &crate::meta::ErrMsg, _tag: &str) -> crate::meta::R<bool> {
        Ok(false)
    }

    pub(in crate::elab) fn message_with_const(&mut self, before: impl Into<String>, name: crate::name::Name, after: impl Into<String>) -> crate::meta::ErrMsg {
        use crate::meta::msg_data::MsgData::{ConstName, Text};
        self.message_from_parts(vec![Text(before.into()), ConstName(name), Text(after.into())])
    }

    /// Whether the Lean meta runtime is loaded in this process.
    pub(crate) fn meta_loaded(&self) -> bool {
        false
    }


    pub(in crate::elab) fn native_decide_proof(&mut self, _name: Name, _target: crate::expr::Expr, _dec: crate::expr::Expr) -> R<crate::expr::Expr> {
        Err(unsupported("`native_decide`"))
    }



    /// `omega`'s configuration (`Meta.Omega.OmegaConfig`).
    pub(in crate::elab) fn omega_config(&mut self, cfg: &Stx, _goals: &[u32]) -> R<crate::elab::omega_tac::OmegaConfig> {
        let [split_disjunctions, split_nat_sub, split_nat_abs, split_min_max] =
            self.native_flags(cfg, "omega", [("splitDisjunctions", true), ("splitNatSub", true), ("splitNatAbs", true), ("splitMinMax", true)])?;
        Ok(crate::elab::omega_tac::OmegaConfig { split_disjunctions, split_nat_sub, split_nat_abs, split_min_max })
    }

    /// Lean's `ppExpr` followed by `Format.pretty`.
    pub(in crate::elab) fn pretty_diagnostic_term(&mut self, value: crate::expr::Expr) -> R<String> {
        Ok(crate::pp::pp(&self.m, value, 64))
    }

    /// Print a term for insertion into source, with metavariables delaborated as holes.
    pub(in crate::elab) fn pretty_hint_term(&mut self, value: crate::expr::Expr) -> R<String> {
        Ok(crate::pp::pp(&self.m, value, 64))
    }


    /// `elabAttr`'s record of the declaration registering attribute `name` with a regular `initialize`.
    pub(in crate::elab) fn record_attribute_use(&mut self, _name: crate::name::Name) -> R<()> {
        Ok(())
    }

    /// Lean's `recordExtraModUseFromDecl decl isMeta` under the current exporting view: the module declaring `decl` (none of the current module), as a `meta` dependenc.
    pub(in crate::elab) fn record_extra_mod_use_from_decl(&mut self, _decl: crate::name::Name, _is_meta: bool) -> R<()> {
        Ok(())
    }

    /// Lean's `recordExtraModUse module isMeta` under the current exporting view: none for the current module.
    pub(in crate::elab) fn record_extra_mod_use(&mut self, _module: crate::name::Name, _is_meta: bool) -> R<()> {
        Ok(())
    }

    /// Lean's `recordIndirectModUse kind decl`: attribute `kind` the module gave `decl` of another module, recorded once.
    pub(in crate::elab) fn record_indirect_mod_use(&mut self, _kind: String, _decl: crate::name::Name) {}

    /// `expandEval`'s record of the macro of tactic kind `kind` declared in `module`, for a native evaluation of the alternative that macro expands to, as it is about .
    pub(in crate::elab) fn record_macro_alternative(&mut self, _kind: crate::name::Name, _module: &str) -> R<()> {
        Ok(())
    }

    /// `liftMacroM`'s record of the macro `elabTermAux` expands the term `stx` with, before any elaborator of its kind, where the native elaborator takes the term itse.
    pub(in crate::elab) fn record_term_macro(&mut self, _stx: &Stx) -> R<()> {
        Ok(())
    }

    pub(in crate::elab) fn registered_do_control_info(&mut self, _stx: &Syntax) -> R<ControlInfo> {
        Err(unsupported("a `do` element elaborator written in Lean"))
    }

    pub(in crate::elab) fn registered_do_elem(&mut self, _ctx: &DoCtx<C>, _stx: &Syntax, _cont: DoCont<C>, _index: usize, _native_builtin: bool, _catch_postpone: bool, ) -> R<Expr> {
        Err(unsupported("a `do` element elaborator written in Lean"))
    }

    /// Pass a live module's equation query to the same registry Lean code uses.
    pub(in crate::elab) fn registered_eqns(&mut self, _name: Name) -> Option<crate::meta::R<Option<Vec<Name>>>> {
        None
    }

    /// Format the texts of the command's messages that have none yet (`messages::render_texts`).
    pub(crate) fn render_message_texts(&mut self) {}

    /// A native request found `n` made: the memoized realization that made it is replayed into the Lean environment the native elaborator works in, as Lean's `realizeC.
    pub(in crate::elab) fn replay_realization_of(&mut self, _n: crate::name::Name) {}

    pub(in crate::elab) fn report_reduction_diagnostics(&mut self) -> R<()> {
        Ok(())
    }

    /// Lean's `withSimpDiagnostics`: `Simp.reportDiag` of a simp tactic's counters `diag`, at the current reference.
    pub(in crate::elab) fn report_simp_diag(&mut self, _diag: &crate::elab::simp_stats::SimpDiag) -> R<()> {
        Ok(())
    }

    /// Lean's snapshot tasks `tasks` reported, each run to its end in the order logged: their trees' unreported messages added to the log (`SnapshotTree.runAndReport`).
    pub(in crate::elab) fn report_snapshot_tasks(&mut self, _tasks: LeanSnapshotTasks) -> Result<(), String> {
        Ok(())
    }

    /// Lean's `GuessLex.reportTerminationMeasures` (measure `fn_`) and `Structural.reportTermMeasure` (structural argument `rec_arg`) for the predefinition at `pre_ref.
    pub(in crate::elab) fn report_termination_measure( &mut self, _pre_ref: &Stx, _by_q: Option<&Stx>, _value: crate::expr::Expr, _fn_: crate::expr::Expr, _rec_arg: Option<usize>, _extra_params: usize, ) -> R<()> {
        Ok(())
    }

    /// Lean's `auxLemmasExt` as it was at `mark`: what Lean code added to it in a forked proof body stays on the body's branch (`asyncMode := .local`), as the native e.
    pub(in crate::elab) fn restore_aux_lemma_cache(&mut self, _mark: AuxLemmaMark) {}

    /// At the end of a command, before its records are the module's: the record layers its frames selected (`layers::restore_frame_selection`).
    pub(in crate::elab) fn restore_frame_selection(&mut self) {}

    pub(in crate::elab) fn retain_preliminary_decl(&mut self, _n: Name, _info: PreliminaryConstant, _exported: crate::modules::Exported) -> R<()> {
        Ok(())
    }

    /// The constants `names` of the discarded branch at constants epoch `epoch` leave with it: the environments Lean code keeps from it (a message's) keep them.
    pub(in crate::elab) fn retire_discarded(&mut self, _names: &[crate::name::Name], _epoch: usize) -> R<()> {
        Ok(())
    }

    /// `elabRewriteConfig` runs the registered configuration evaluators, including their completion info, field references and per-item error recovery.
    /// The configuration of `rw` and its kin (`Rewrite.Config`).
    pub(in crate::elab) fn rw_config(&mut self, cfg: &Stx, _goals: &[u32]) -> R<crate::elab::tactic::RewriteConfig> {
        self.native_rw_config(cfg)
    }

    pub(in crate::elab) fn search_library_for_term(&mut self, _goal: u32) -> R<Option<bool>> {
        Ok(None)
    }

    /// Enter the auxiliary lemma `name` the native elaborator made into the `auxLemmasExt` of the environment Lean code sees (the caller's in a Lean callback), so that.
    pub(in crate::elab) fn share_aux_lemma(&mut self, _name: Name, _lparams: &[Name], _ty: crate::expr::Expr, _private: bool, _defeq: bool) {}

    pub(in crate::elab) fn simp_loop_linter_enabled(&mut self) -> R<bool> {
        Ok(false)
    }

    /// `recordSimpUses` visits the persistent map of used origins.
    pub(in crate::elab) fn simp_use_decls(&mut self, _origins: &[crate::elab::simp_stats::Origin]) -> crate::meta::R<Vec<Name>> {
        Ok(Vec::new())
    }

    /// Lean's throwError captures the diagnostic before speculative elaboration can restore its state.
    pub(crate) fn structured_message(&mut self, text: String, msg: crate::meta::Msg) -> crate::meta::ErrMsg {
        let _ = msg;
        let mut message: crate::meta::ErrMsg = text.into();
        message.set_ref(&self.get_ref().clone());
        message
    }

    /// `supersede_hidden` of the constants the engine's view hides among `names`, which the elaborator adds next.
    pub(in crate::elab) fn supersede_hidden_names(&mut self, _names: &[crate::name::Name]) -> R<()> {
        Ok(())
    }

    /// A syntax-extending command, its effects added to the command's; `None` when `stx` is none of them.
    pub fn syntax_command(&mut self, _stx: &crate::parse::stx::Stx) -> Option<crate::meta::R<()>> {
        None
    }

    /// The registrations Lean code made in this term state, read into its registries where they were made among the native ones.
    pub(crate) fn take_lean_registrations(&mut self) -> crate::meta::R<()> {
        Ok(())
    }


    /// `stxQuot.expand` uses the scope already reserved by `elabTermAux`.
    pub(in crate::elab) fn term_quotation(&mut self, _stx: &crate::parse::stx::Stx) -> crate::meta::R<Syntax> {
        Err(unsupported("a syntax quotation in a term"))
    }


    pub(in crate::elab) fn warn_simp_loop( &mut self, _origin: &crate::elab::simp_stats::Origin, _used: &[crate::elab::simp_stats::Origin], _forced: bool, _exception: &crate::meta::Ex, ) -> R<()> {
        Ok(())
    }

    pub(crate) fn with_message_hint( &mut self, msg: crate::meta::ErrMsg, reference: Stx, text: crate::meta::msg_data::MsgData, suggestions: Vec<crate::meta::HintSuggestion>, ) -> crate::meta::ErrMsg {
        let _ = (reference, text, suggestions);
        msg
    }

    pub(in crate::elab) fn with_rewrite_diagnostic(&mut self, msg: crate::meta::ErrMsg, function: &'static str, roots: &[crate::expr::Expr], ) -> crate::meta::ErrMsg {
        let _ = (function, roots);
        msg
    }

    /// Push a distinct finished empty `SnapshotTask` marker (`id`) onto `self.messages.snapshot_tasks` by taking ownership of the array so `Array.push` stays O(1) amor.
    pub(in crate::elab) fn push_kernel_check_marker(&mut self, _id: u64) -> bool {
        false
    }
}
