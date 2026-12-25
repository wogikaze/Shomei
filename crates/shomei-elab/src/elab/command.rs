//! Lean's command elaboration (`Elab/Command`, `Elab/BuiltinCommand`): the commands of a file one at a time, with
//! the scope stack kept across them and their effects collected for the file-build driver.
use super::decl::Var;
use super::{AfterCompilation, Elab, Scope};
use crate::core::Core;
use crate::meta::{Ex, R, err};
use crate::name::Name;
use crate::parse::stx::Stx;
use crate::record::{RecordLayer, RecordLayerMask};
use crate::syntax::Syntax;

/// A change to the parser's state a command made, applied by the driver before the next command is parsed. The parser
/// state is the environment's (Lean's parser extension, a scoped extension whose scope stack `pushScope` and
/// `popScope` change in the environment): each change is in the environment layer it was taken in
/// (`crate::record::RecordLayer`), and leaves the parser state with the layers Lean code drops, while the commands'
/// scopes keep a `section` or `end` whose environment Lean code dropped.
#[derive(Clone)]
pub enum ParserEffect {
    Register(crate::parse::state::Entry, crate::parse::module::Kind, crate::record::RecordLayer),
    PushScope(crate::record::RecordLayer),
    PopScope(crate::record::RecordLayer),
    /// `end_local_scope depth`: the innermost `depth` scopes let local entries through (`setDelimitsLocal`).
    EndLocalScope(usize, crate::record::RecordLayer),
    /// The scoped entries of a namespace activated (Lean's `activateScoped`).
    Activate(Name, crate::record::RecordLayer),
}

impl ParserEffect {
    /// The environment layer the change was taken in.
    pub fn layer(&self) -> crate::record::RecordLayer {
        match *self {
            ParserEffect::Register(_, _, layer) | ParserEffect::Activate(_, layer) | ParserEffect::PushScope(layer)
            | ParserEffect::PopScope(layer) | ParserEffect::EndLocalScope(_, layer) => layer,
        }
    }
}

/// What a command added: constants (auxiliary ones included, in Lean's order), elaboration data records (as
/// `TermElab.lean meta` writes them) and parser state changes.
#[derive(Default)]
pub struct CommandEffects {
    pub consts: Vec<crate::env::Const>,
    pub entries: Entries,
    pub parser: Vec<ParserEffect>,
    /// Commands the command elaborates next in its scope (a deriving handler's `elabCommand`), each with whether the
    /// handler ran in a `meta` scope (`applyDerivingHandlers`' `withScope`).
    pub commands: Vec<(HandlerCommand, HandlerScope)>,
}

/// A command's records in publication order. Each carries the layer that logged it.
#[derive(Default)]
pub struct Entries {
    records: TaggedEntries,
    hidden: RecordLayerMask,
    pub layer: RecordLayer,
    /// Whether `layer` took a record.
    used: bool,
}

/// A record retained with its layer when Lean code selects an environment that does not see it.
#[derive(Clone)]
pub struct LayeredRecord {
    layer: RecordLayer,
    record: crate::record::Record,
}

pub type TaggedEntries = Vec<LayeredRecord>;
impl Entries {
    pub fn push(&mut self, r: crate::record::Record) {
        self.push_at(self.layer, r);
    }

    fn push_at(&mut self, layer: crate::record::RecordLayer, record: crate::record::Record) {
        self.records.push(LayeredRecord { layer, record });
        self.used |= layer == self.layer;
    }

    /// Take records in `layer` from now on: the layer before and whether it had taken one, for `leave_layer`.
    pub fn enter_layer(&mut self, layer: crate::record::RecordLayer) -> (crate::record::RecordLayer, bool) {
        (std::mem::replace(&mut self.layer, layer), std::mem::replace(&mut self.used, false))
    }

    /// Go back to the layer `enter_layer` left: whether the layer it entered took a record.
    pub fn leave_layer(&mut self, outer: (crate::record::RecordLayer, bool)) -> bool {
        self.layer = outer.0;
        std::mem::replace(&mut self.used, outer.1)
    }

    pub fn extend(&mut self, rs: impl IntoIterator<Item = crate::record::Record>) {
        for r in rs { self.push(r); }
    }

    /// A position in the log, valid across environment selection.
    pub fn len(&self) -> usize { self.records.len() }
    pub fn is_empty(&self) -> bool { self.iter().next().is_none() }
    pub fn truncate(&mut self, n: usize) { self.records.truncate(n); }
    pub fn clear(&mut self) {
        self.records.clear();
        self.hidden = RecordLayerMask::default();
    }
    pub fn contains(&self, r: &crate::record::Record) -> bool { self.iter().any(|p| p == r) }
    pub fn iter(&self) -> impl Iterator<Item = &crate::record::Record> { self.visible_since(0) }
    pub fn visible_since(&self, n: usize) -> impl Iterator<Item = &crate::record::Record> {
        self.records.get(n..).unwrap_or_default().iter().filter(|r| self.hidden.sees(r.layer)).map(|r| &r.record)
    }
    /// Records in the selected environment, with the layer that owns each one.
    pub(super) fn visible_tagged(&self) -> impl Iterator<Item = (RecordLayer, &crate::record::Record)> {
        self.records.iter().filter(|r| self.hidden.sees(r.layer)).map(|r| (r.layer, &r.record))
    }
    pub fn retain(&mut self, mut keep: impl FnMut(&crate::record::Record) -> bool) {
        self.records.retain(|r| self.hidden.sees(r.layer) && keep(&r.record));
    }

    /// The records from position `n` on, in either state of the layer.
    pub fn since(&self, n: usize) -> TaggedEntries {
        self.records.get(n..).unwrap_or_default().to_vec()
    }

    pub fn extend_tagged(&mut self, records: &[LayeredRecord]) {
        self.used |= records.iter().any(|r| r.layer == self.layer);
        self.records.extend_from_slice(records);
    }
    pub fn split_off(&mut self, n: usize) -> TaggedEntries {
        self.records.split_off(n)
    }

    /// Take up pending records the current environment has. Keep the pending entries of other environments.
    fn take_visible(&mut self) -> TaggedEntries {
        if self.hidden.is_empty() {
            return std::mem::take(&mut self.records);
        }
        self.records.extract_if(.., |r| self.hidden.sees(r.layer)).collect()
    }

    pub fn set_layer_visibility(&mut self, layer: RecordLayer, visible: bool) {
        self.hidden.set(layer, visible);
    }

    pub(super) fn save_visibility(&self) -> RecordLayerMask { self.hidden.clone() }

    pub(super) fn restore_visibility(&mut self, hidden: &RecordLayerMask) {
        self.hidden.clone_from(hidden);
    }

    pub fn discard_hidden(&mut self) {
        if !self.hidden.is_empty() {
            self.records.retain(|r| self.hidden.sees(r.layer));
            self.hidden = RecordLayerMask::default();
        }
    }

    pub fn into_records(mut self) -> Vec<crate::record::Record> {
        self.discard_hidden();
        self.records.into_iter().map(|r| r.record).collect()
    }
}

impl std::ops::Index<usize> for Entries {
    type Output = crate::record::Record;
    fn index(&self, i: usize) -> &Self::Output { &self.records[i].record }
}

impl std::ops::IndexMut<usize> for Entries {
    fn index_mut(&mut self, i: usize) -> &mut Self::Output { &mut self.records[i].record }
}

#[derive(Clone)]
pub enum HandlerCommand {
    Elaborate(Stx),
    /// Resume the handler after the preceding target's declarations have entered the environment, for the deriving
    /// clause's class `reference`.
    Derive { class: Name, targets: std::vec::IntoIter<Name>, reference: Syntax },
    FinishInductive { docs: Vec<Syntax>, attributes: Vec<(Name, Vec<Syntax>)>, binders: Vec<InductiveBinder> },
    /// An attribute a construction applies to its declaration `decl` itself (`attr.add`), not by a command.
    Attribute { decl: Name, inst: Syntax },
}

#[derive(Clone)]
pub struct InductiveBinder {
    name: Name,
    id: Syntax,
    constructor: bool,
}

/// The deriving handler's namespace and the visibility set by `applyDerivingHandlers`.
#[derive(Clone)]
pub struct HandlerScope {
    pub namespace: Name,
    pub meta: bool,
    pub public: bool,
    pub exporting: bool,
    pub expose: bool,
    quotation: super::hygiene::HandlerQuotation,
}

/// An enclosing scope (Lean's `Command.Scope` below the current one): the `namespace` or `section` component that
/// opened the current one (`Name::ANON` for an anonymous section), and the scope it replaced.
#[derive(Clone)]
pub struct OuterScope {
    pub id: u64,
    pub header: Name,
    pub saved: Scope,
}

/// The current namespace and `open`s as the parser asks for them (`open … in` inside a command, parser names in
/// `parserOfStack`): the scope and the environment's namespaces, borrowed apart from the rest of the elaborator so
/// that the parser can intern names meanwhile.
pub struct NsView<'a> {
    pub scope: &'a Scope,
    pub namespaces: &'a crate::name::NameSet,
    /// The namespaces the file's `namespace` and `section` commands registered.
    pub file: &'a super::PersistentSet<Name>,
}

impl crate::parse::eval::NsScope for NsView<'_> {
    fn current(&self) -> Name {
        self.scope.ns
    }
    fn opened(&self) -> Vec<Name> {
        (self.scope.opens.iter())
            .map(|o| match o {
                super::OpenDecl::Simple(ns, _) => *ns,
                super::OpenDecl::Explicit(_, n) => *n,
            })
            .collect()
    }
    fn is_namespace(&self, n: Name) -> bool {
        crate::reads::namespace(n);
        self.namespaces.contains(&n) || self.file.contains(&n)
    }
}

impl<C: Core> Elab<C> {
    pub fn run_handler_command(&mut self, cmd: HandlerCommand, scope: Option<HandlerScope>) -> R<()> {
        let saved = (self.scope.ns, self.scope.meta, self.scope.public, self.scope.expose, self.exporting());
        if let Some(h) = &scope {
            self.scope.ns = h.namespace;
            self.scope.meta |= h.meta;
            self.scope.public = h.public;
            self.scope.expose = h.expose;
            self.set_exporting(h.exporting);
        }
        let run = |me: &mut Self| match cmd {
            HandlerCommand::Elaborate(stx) => me.elab_command(&stx),
            HandlerCommand::Attribute { decl, inst } => me.apply_attr(decl, &inst),
            HandlerCommand::FinishInductive { docs, attributes, binders } => {
                let reference = me.get_ref().clone();
                me.with_handler_traces(&reference, |me| me.finish_inductive(&docs, &attributes, &binders))
            }
            HandlerCommand::Derive { class, targets, reference } => {
                let outer = std::mem::replace(&mut me.deriving_ref, reference.clone());
                // The remaining handlers at their class, as `applyHandlers`' `withRef view.ref`.
                let r = me.with_handler_traces(&reference, |me| me.with_ref(&reference, |me| me.derive_targets(class, targets)));
                me.deriving_ref = outer;
                r
            }
        };
        let result = match &scope {
            Some(scope) => self.with_handler_quotation(scope.quotation.clone(), run),
            None => run(self),
        };
        if scope.is_some() {
            let exporting;
            (self.scope.ns, self.scope.meta, self.scope.public, self.scope.expose, exporting) = saved;
            self.set_exporting(exporting);
        }
        result
    }

    /// The rest of the command that queued a handler (Lean runs it within that command): `f`, then the command's
    /// end, the traces it captured logged as the command's.
    fn with_handler_traces(&mut self, reference: &Syntax, f: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        let outer = std::mem::take(&mut self.traces);
        let outer_floor = std::mem::replace(&mut self.trace_floor, 0);
        let r = f(self).and_then(|()| {
            self.retain_meta_traces()?;
            self.finish_command()
        });
        let traces = std::mem::replace(&mut self.traces, outer);
        self.trace_floor = outer_floor;
        self.flush_traces(reference, traces)?;
        r
    }

    /// Lean's nested `elabCommand` returns after its deriving handlers. The next sibling or the
    /// Lean caller can immediately refer to their declarations, in the enclosing command's scope.
    pub(super) fn elab_nested_command(&mut self, stx: &Stx) -> R<()> {
        let info_start = self.info.trees.len();
        let result = self.with_nested_command_handlers(|me| me.elab_command(stx));
        self.complete_command_info(info_start, &stx.to_syntax());
        result
    }

    /// `elabDeclaration` runs within the caller's command, on the syntax that reached its declaration elaborator.
    pub(super) fn elab_nested_declaration(&mut self, stx: &Stx, reference: &Syntax) -> R<()> {
        self.m.reset_command_caches();
        self.section_fvars.clear();
        let outer_work = self.take_command_work();
        self.commands_running += 1;
        let r = self.with_nested_command_handlers(|me| me.with_ref(reference, |me| {
            let result = me.with_declaration_syntax(stx, |me, c| {
                let c = me.with_decl_id_node(c);
                me.with_exporting(me.scope.public, |me| me.file_declaration(&c))
            }).and_then(|()| me.finish_command());
            me.report_reduction_diagnostics()?;
            result
        }));
        self.commands_running -= 1;
        if r.is_err() {
            self.clear_command_work();
        }
        self.restore_command_work(outer_work);
        r
    }

    /// Run a nested elaborator and its deriving handlers before returning to the caller.
    fn with_nested_command_handlers(&mut self, elaborate: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        let outer_records = self.begin_command_records();
        let outer = std::mem::take(&mut self.effects.commands);
        let result = elaborate(self).and_then(|()| {
            let mut pending: Vec<_> = self.effects.commands.drain(..).rev().collect();
            while let Some((cmd, scope)) = pending.pop() {
                self.run_handler_command(cmd, Some(scope))?;
                pending.extend(self.effects.commands.drain(..).rev());
            }
            Ok(())
        });
        self.effects.commands = outer;
        self.command_records = outer_records;
        result
    }

    /// A command begins, with the commands it elaborates next (its deriving handlers'): the records logged from now
    /// on are its (`command_records`). The previous command's revision, for a nested command's caller.
    pub(crate) fn begin_command_records(&mut self) -> usize {
        std::mem::replace(&mut self.command_records, crate::elab::lean_meta::record_revision())
    }

    pub(super) fn queue_handler_command(&mut self, cmd: HandlerCommand) {
        // The handler's quotations: the syntax has its reference's information where it has none of its own.
        let cmd = match cmd {
            HandlerCommand::Elaborate(stx) => match self.deriving_ref.synth_info() {
                crate::syntax::Info::Synth { pos, end, canonical } => {
                    HandlerCommand::Elaborate(stx.with_ref_info(crate::parse::stx::Info::Synth { pos, end, canonical }))
                }
                _ => HandlerCommand::Elaborate(stx),
            },
            cmd => cmd,
        };
        let scope = HandlerScope {
            namespace: self.scope.ns, meta: self.scope.meta, public: self.scope.public, expose: self.scope.expose,
            exporting: self.exporting(), quotation: self.handler_quotation(),
        };
        self.effects.commands.push((cmd, scope));
    }

    /// `elabCommandTopLevel` records parser dependencies after elaboration of the original
    /// syntax, including its generated commands. Builtin kinds have no import dependency.
    pub(crate) fn record_used_syntax_kinds(&mut self, stx: &Stx, builtin: &crate::name::NameSet) -> R<()> {
        fn visit<C: Core>(el: &Elab<C>, stx: &Stx, builtin: &crate::name::NameSet,
            seen: &mut rustc_hash::FxHashSet<Name>, kinds: &mut Vec<Syntax>) {
            if let Stx::Node(_, kind, args) = stx {
                if !builtin.contains(kind) && seen.insert(*kind) && el.m.module_of(*kind).is_some_and(|m| m != el.module) {
                    kinds.push(Syntax::ident(*kind));
                }
                for arg in args.iter() { visit(el, arg, builtin, seen, kinds); }
            }
        }
        let mut kinds = Vec::new();
        visit(self, stx, builtin, &mut Default::default(), &mut kinds);
        if kinds.is_empty() { return Ok(()); }
        let input = Syntax::node(self.k.null, kinds).to_stx();
        self.with_exporting(false, |me| me.lean_builtin_command("Leap.recordUsedSyntaxKinds", "parser dependencies", false, &input))
    }

    /// Lean's `elabCommand`: one command, its effects added to those `take_effects` returns. A command a syntax
    /// command expands to is elaborated by calling this again.
    pub fn elab_command(&mut self, stx: &Stx) -> R<()> {
        // A command elaborator starts in its caller's scope (outside the public one for a command of the file) and
        // outside any declaration (`declName?` none); declarations enter them (`elabDeclaration`).
        // A runtime exception swallowed outside any command would be raised in this one.
        debug_assert!(!crate::meta::has_pending(), "a runtime exception swallowed before the command");
        self.set_exporting(self.command_exporting);
        self.decl_name = Name::ANON;
        // Each command lifts term elaboration into a fresh Meta.State, even when it declares no constants.
        self.m.reset_command_caches();
        // A command of the file sees no auxiliary declaration of an earlier command's overlay, as a declaration starts
        // without one (`Meta::reset`): those the module keeps are its constants, the others left with the Lean
        // environments that had them (`#eval`'s matchers). A command Lean code runs keeps its caller's, which the
        // caller's messages may still show.
        if !super::lean_meta::in_forwarded_command::<C>() {
            self.m.truncate_aux(0);
        }
        // The section variables' locals are the declaration's (`runTermElabM`'s `sectionFVars`).
        self.section_fvars.clear();
        // `elabCommandUsing`'s `withInfoTreeContext`: the command's trees under its node, in its context.
        let s = stx.to_syntax();
        let el = super::info_tree::Elaborator::CommandKind(s.kind());
        let reference = s.clone();
        let outer_traces = std::mem::take(&mut self.traces);
        let outer_floor = std::mem::replace(&mut self.trace_floor, 0);
        let outer_work = self.take_command_work();
        let tasks = self.task_logs.len();
        self.commands_running += 1;
        let nested = self.commands_running > 1;
        let r = self.with_info_tree_context(
            |me| me.with_ref(&reference, |me| {
                let result = me.elab_command_core(stx, &reference).and_then(|()| {
                    me.retain_meta_traces()?;
                    me.finish_command()
                });
                me.report_reduction_diagnostics()?;
                result
            }),
            |_, cs| super::info_tree::Tree::Context(super::info_tree::Context::Command, Box::new(super::info_tree::Tree::Node(super::info_tree::Info::Command { elaborator: el, stx: s }, cs))),
        );
        // A nested command's tree keeps the scope it elaborated in when an enclosing `in` command closes it.
        let context_result = if nested && self.info_readers > 0 && self.info.enabled {
            match self.lean_meta_command_info_context() {
                Some(Ok(context)) => {
                    if let Some(super::info_tree::Tree::Context(slot, _)) = self.info.trees.last_mut() {
                        *slot = super::info_tree::Context::SavedCommand(context);
                    }
                    Ok(())
                }
                Some(Err(message)) => Err(Ex::error(message)),
                None => Ok(()),
            }
        } else {
            Ok(())
        };
        self.commands_running -= 1;
        let traces = std::mem::replace(&mut self.traces, outer_traces);
        self.trace_floor = outer_floor;
        let cleanup = (|| -> R<()> {
            self.flush_traces(&reference, traces)?;
            // A file command reports its tasks after the command's own messages, the output of its isolated streams last
            // among them (`doElab`). A nested command returns its tasks to its caller.
            if self.commands_running == 0 && !super::lean_meta::in_forwarded_command::<C>() {
                self.finish_output(None)?;
                if !self.defer_task_logs {
                    self.report_task_logs(tasks)?;
                }
            }
            Ok(())
        })();
        // A command that fails, also in compiling, leaves nothing for later commands to compile or apply.
        let r = cleanup.and(r).and(context_result);
        if r.is_err() {
            self.clear_command_work();
        }
        if self.commands_running == 0 {
            self.m.retract_all_pending_decide();
        }
        self.restore_command_work(outer_work);
        r
    }

    fn take_command_work(&mut self) -> super::SavedCommandWork {
        super::SavedCommandWork {
            compile_queue: std::mem::take(&mut self.compile_queue),
            after_compile: std::mem::take(&mut self.after_compile),
            after_compile_ranges: std::mem::take(&mut self.after_compile_ranges),
            decl_quotation: self.decl_quotation.take(),
            class_def_checks: std::mem::take(&mut self.class_def_checks),
            inline_marks: std::mem::take(&mut self.inline_marks),
            implemented_by: std::mem::take(&mut self.implemented_by),
            decl_doc_lctx: self.decl_doc_lctx.take(),
        }
    }

    fn restore_command_work(&mut self, work: super::SavedCommandWork) {
        self.compile_queue = work.compile_queue;
        self.after_compile = work.after_compile;
        self.after_compile_ranges = work.after_compile_ranges;
        self.decl_quotation = work.decl_quotation;
        self.class_def_checks = work.class_def_checks;
        self.inline_marks = work.inline_marks;
        self.implemented_by = work.implemented_by;
        self.decl_doc_lctx = work.decl_doc_lctx;
    }

    fn clear_command_work(&mut self) {
        self.compile_queue.clear();
        self.after_compile.clear();
        self.after_compile_ranges.clear();
        self.decl_quotation = None;
        self.class_def_checks.clear();
        self.inline_marks.clear();
        self.implemented_by.clear();
        self.decl_doc_lctx = None;
    }

    /// What a command leaves for its end, done in the scope it was elaborated in: the namespaces and records it
    /// registered, its definitions compiled, and what Lean does after compiling them.
    pub(super) fn finish_command(&mut self) -> R<()> {
        // The namespaces the command registered, for importers.
        for ns in std::mem::take(&mut self.new_namespaces) {
            let rec = crate::record::Record::Tag(crate::record::Tag::Namespace, ns);
            self.m.add_entry(&rec);
            self.effects.entries.push(rec);
        }
        self.publish_pending_entries();
        // Lean compiles once the declaration is done: its state goes first, so that realizations the compiler asks
        // for are of the earlier declarations they are for.
        if !self.compile_queue.is_empty() || !self.inline_marks.is_empty() || !self.implemented_by.is_empty() {
            self.report_reduction_diagnostics()?;
            self.reset();
        }
        self.after_compilation()
    }

    /// What Lean does once a declaration is added and its attributes applied, inside the environment it was added to
    /// (an `example`'s, before `withoutModifyingEnv` drops it): compile, run the after-compilation attributes in
    /// order, then check class definition reducibility.
    pub(super) fn after_compilation(&mut self) -> R<()> {
        // Within the declaration's `withInitQuotContext`, as `elabMutualDef` and `elabDeclaration` run them: the scopes
        // they take are the declaration's.
        match self.decl_quotation.take() {
            Some(context) => self.with_handler_quotation(context, |me| me.after_compilation_here()),
            None => self.after_compilation_here(),
        }
    }

    fn after_compilation_here(&mut self) -> R<()> {
        let ranges = std::mem::take(&mut self.after_compile_ranges);
        self.lean_meta_compile()?;
        self.publish_pending_entries();
        // Each in the context it was applied in, a declaration's continuing its name generator.
        let mut last: Option<(Name, Vec<usize>, usize)> = None;
        for work in std::mem::take(&mut self.after_compile) {
            let (decl, inst, ctx) = match work {
                AfterCompilation::Attribute(decl, inst, ctx) => (decl, inst, ctx),
                AfterCompilation::ParserEntries(entries) => {
                    self.lean_meta_parser_entries(&entries)?;
                    self.publish_pending_entries();
                    continue;
                }
                AfterCompilation::DeclarationRange(decl, range, selection) => {
                    self.add_declaration_ranges(decl, &range, &selection);
                    continue;
                }
            };
            let idx = match &last {
                Some((b, p, i)) if *b == ctx.aux_name_base && *p == ctx.aux_name_parents => (*i).max(ctx.aux_name_idx),
                _ => ctx.aux_name_idx,
            };
            let saved = (self.decl_attrs, self.check_deprecated, self.aux_name_base, self.aux_name_idx, std::mem::take(&mut self.aux_name_parents));
            (self.decl_attrs, self.check_deprecated, self.aux_name_base, self.aux_name_idx, self.aux_name_parents) =
                (ctx.decl_attrs, ctx.check_deprecated, ctx.aux_name_base, idx, ctx.aux_name_parents.clone());
            let before = self.aux_decls.len();
            let moved = ctx.ns != self.scope.ns || *ctx.active != *self.scope.active;
            let outer = moved.then(|| {
                let outer = (std::mem::replace(&mut self.scope.ns, ctx.ns), std::mem::replace(&mut self.scope.active, ctx.active.clone()));
                self.scope.sync(&mut self.m);
                outer
            });
            let r = self.apply_attr(decl, &inst).and_then(|()| self.commit_aux_since(before));
            if let Some((ns, active)) = outer {
                (self.scope.ns, self.scope.active) = (ns, active);
                self.scope.sync(&mut self.m);
            }
            last = Some((ctx.aux_name_base, ctx.aux_name_parents, self.aux_name_idx));
            (self.decl_attrs, self.check_deprecated, self.aux_name_base, self.aux_name_idx, self.aux_name_parents) = saved;
            r?;
            // What the attribute realized: `realizeConst` compiles the declarations it makes within the realization.
            if !self.compile_queue.is_empty() {
                self.lean_meta_compile()?;
            }
            self.publish_pending_entries();
        }
        for (decl, reference) in std::mem::take(&mut self.class_def_checks) {
            self.with_ref(&reference, |me| me.check_class_definition(decl))?;
        }
        for (decl, source) in ranges {
            self.add_builtin_declaration_ranges(decl, &source);
        }
        Ok(())
    }

    /// Publish native metadata for constants the command has committed.
    pub(super) fn publish_pending_entries(&mut self) {
        let entries = self.new_entries.take_visible();
        self.publish_entries(entries);
    }

    /// Take a queued record up natively in the layer that logged it.
    pub(super) fn publish_entries(&mut self, entries: TaggedEntries) {
        for entry in entries {
            self.m.add_logged_entry(entry.layer, &entry.record);
            self.effects.entries.push_at(entry.layer, entry.record);
        }
    }

    fn elab_command_core(&mut self, stx: &Stx, syntax: &Syntax) -> R<()> {
        self.m.set_unification_hint_scope(self.scope.unification_hint_scope.shared());
        self.m.set_reducibility_scope(self.scope.red_scope.shared());
        // `elabCommand` runs every command, a macro's expansion and each command of a sequence too, under
        // `withFreshMacroScope`: the command's quotations take that scope.
        let k = self.fresh_macro_scope();
        let outer = std::mem::replace(&mut self.command_scope, k);
        let r = self.with_command_trace(syntax, |me| me.with_inc_rec_depth(|me| me.elab_command_scoped(stx, syntax)));
        self.command_scope = outer;
        if stx.node_kind() == Some(self.k.deprecated_syntax_cmd) {
            self.forget_deprecated_syntax();
        }
        r
    }

    /// `elabCommand`'s `withTraceNode `Elab.command` with the command `stx` as its message (not for a sequence)
    /// around `f`, and `finally addTraceAsMessages`: the traces so far become messages at the end of each
    /// `elabCommand`.
    pub(crate) fn with_command_trace(&mut self, stx: &Syntax, f: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        let r = if self.m.opts().trace_elab_command && stx.kind() != self.k.null {
            self.with_trace_node("Elab.command", true, f, |me, node, _| node.emit(me, &[super::lean_meta::traces::Part::Syntax(stx)], None))
        } else {
            f(self)
        };
        let flushed = self.add_traces_as_messages(stx);
        r.and(flushed)
    }

    /// `elabCommand`'s `withLogging`: the command's exception logged (the native stack guard's failure is not Lean's),
    /// and a runtime exception the command swallowed, which Lean's would have ended it with.
    fn with_command_logging(&mut self, f: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        let r = crate::meta::raise_pending(f(self));
        match r {
            Err(ex) if !crate::stack::exceeded() => self.log_command_exception(ex),
            r => r,
        }
    }

    fn elab_command_scoped(&mut self, stx: &Stx, syntax: &Syntax) -> R<()> {
        // Lean's `elabChoice`: the alternatives in order, the next one only on `unsupportedSyntax`, which
        // `elabCommand` never lets out (no elaborator, or all of them declining, is an error of its own); so the
        // first alternative, its error the command's.
        if stx.node_kind() == Some(self.k.choice) {
            for (i, alt) in stx.args().iter().enumerate() {
                match self.elab_command_core(alt, &syntax.arg(i)) {
                    Err(ex) if ex.is_unsupported_syntax() => continue,
                    Ok(()) => {
                        self.push_info_leaf(super::info_tree::Info::ChoiceResolution { stx: syntax.clone(), chosen_alt_idx: i });
                        return Ok(());
                    }
                    r => return r,
                }
            }
            return Err(crate::meta::Ex::unsupported_syntax());
        }
        // A sequence of commands (a macro's expansion into several) is elaborated command by command, each under
        // its `elabCommand`'s `withLogging`.
        if stx.node_kind() == Some(self.k.null) {
            for c in stx.args() {
                self.with_command_logging(|me| me.elab_nested_command(c))?;
            }
            return Ok(());
        }
        self.check_deprecated_syntax(&stx.to_syntax())?;
        // The `Lean.Elab.ConfigEval` commands, ported natively.
        if let Some(r) = self.config_eval_command(syntax) {
            return r;
        }
        // `elabCommand`'s `expandMacroImpl?`: a command macro's expansion elaborated in its place, under its own
        // `elabCommand`'s `withLogging`. `mutual` blocks, `in` and the scope commands are elaborated as they are, and
        // declarations too unless `expandDefContract` applies (a definition with a `contractDeclVal` value).
        if let Some(k) = stx.node_kind() {
            let names = &mut self.m.st().names;
            let own = ["declaration", "mutual", "in", "open", "variable", "universe", "set_option", "include", "omit", "attribute"]
                .map(|c| names.of(&format!("Lean.Parser.Command.{c}")));
            let contract_val = names.of("Lean.Parser.Command.contractDeclVal");
            let contract = k == self.k.declaration && stx.args().get(1).is_some_and(|d| {
                d.node_kind() == Some(self.k.definition) && d.args().get(3).and_then(Stx::node_kind) == Some(contract_val)
            });
            if !own.contains(&k) || contract {
                match self.lean_meta_expand_macro(syntax) {
                    Some(Ok(x)) if matches!(&*x.0, crate::syntax::Node::Node(..)) => {
                        let expansion = Stx::of_syntax(&x);
                        return self.with_macro_expansion_info(syntax, &x, |me| {
                            me.with_command_logging(|me| me.elab_command_core(&expansion, &x))
                        });
                    }
                    Some(Err(e)) => return Err(e),
                    _ => {}
                }
            } else if k == self.k.declaration || k == self.k.mutual_cmd {
                // Lean's builtin macros of these kinds are the native elaborator's (`expandDefContract`,
                // `expandNamespacedDeclaration`; `expandMutualPreamble`, `expandMutualElement`, `expandMutualNamespace`).
                // A dependency's macro of the kind runs with them as Lean's dispatch runs it, each tried macro taking its
                // scope; otherwise the native elaborator takes the scopes of the builtin ones Lean tries.
                match self.lean_meta_expand_dependency_macro(syntax) {
                    Some(Ok(Some(x))) => {
                        let expansion = Stx::of_syntax(&x);
                        return self.with_macro_expansion_info(syntax, &x, |me| {
                            me.with_command_logging(|me| me.elab_command_core(&expansion, &x))
                        });
                    }
                    Some(Ok(None)) => {
                        return self.elab_command_kind(stx, syntax, false);
                    }
                    Some(Err(e)) => return Err(e),
                    None => {}
                }
                if k == self.k.declaration {
                    // `expandDefContract` and `expandNamespacedDeclaration`, the latest registered tried first.
                    self.take_macro_scopes(2);
                }
                return self.elab_command_kind(stx, syntax, true);
            }
        }
        self.elab_command_kind(stx, syntax, true)
    }

    /// Lean 4.37 `isDeprecatedDeclSyntax`: whether `cmd` is a declaration with `@[deprecated]`,
    /// possibly preceded by further `in` commands.
    fn is_deprecated_decl_stx(&mut self, mut cmd: &Stx) -> bool {
        while cmd.node_kind() == Some(self.k.in_cmd) {
            let Some(next) = cmd.args().get(2) else { return false };
            cmd = next;
        }
        if cmd.node_kind() != Some(self.k.declaration) {
            return false;
        }
        let Some(mods) = cmd.args().first() else { return false };
        let Some(opt_attrs) = mods.args().get(1) else { return false };
        let Some(attrs) = opt_attrs.args().first() else { return false };
        let Some(sep) = attrs.args().get(1) else { return false };
        let deprecated = self.m.n("Lean.deprecated");
        sep.args().iter().step_by(2).any(|a| a.args().get(1).and_then(|x| x.node_kind()) == Some(deprecated))
    }

    /// `elabCommand` past `expandMacroImpl?` for `stx`; `builtin_macros` when the native elaborator stands for the
    /// builtin macros of a `declaration` or `mutual` command (their expansions' scopes are its).
    fn elab_command_kind(&mut self, stx: &Stx, syntax: &Syntax, builtin_macros: bool) -> R<()> {
        // `Lean.Parser.Command.InternalSyntax.without_check_deprecated` (Lean 4.37):
        // disables deprecation warnings while elaborating the inner command.
        if stx.node_kind() == Some(self.m.n("Lean.Parser.Command.InternalSyntax.without_check_deprecated")) {
            let prev = std::mem::replace(&mut self.check_deprecated, false);
            let r = self.elab_nested_command(&stx.args()[1]);
            self.check_deprecated = prev;
            return r;
        }
        // `cmd₁ in cmd₂` is Lean's macro for `section cmd₁ end_local_scope 1 cmd₂ end`: the local attribute entries
        // `cmd₂` adds reach the enclosing scope too (`ScopedEnvExtension.addLocalEntry` past a non-delimiting scope).
        // Its scopes are those of `elabCommand` on the expansion: `expandInCmd`'s attempt, the sequence and `section`
        // before `cmd₁`, `end_local_scope` before `cmd₂`, and `end`.
        // In Lean 4.37, if `cmd₂` is a `@[deprecated]` declaration (possibly preceded by further `in` commands),
        // `cmd₁` is wrapped in `without_check_deprecated`.
        if stx.node_kind() == Some(self.k.in_cmd) {
            let ns = self.scope.ns;
            let dep_cmd2 = self.is_deprecated_decl_stx(&stx.args()[2]);
            self.take_macro_scopes(3);
            self.push_scope(Name::ANON, ns)?;
            let r = (if dep_cmd2 {
                self.take_macro_scopes(1);
                let prev = std::mem::replace(&mut self.check_deprecated, false);
                let res = self.elab_nested_command(&stx.args()[0]);
                self.check_deprecated = prev;
                res
            } else {
                self.elab_nested_command(&stx.args()[0])
            }).and_then(|_| {
                self.take_macro_scopes(1);
                self.end_local_scope(1);
                let before = self.scope.local_attrs_len();
                self.elab_nested_command(&stx.args()[2])?;
                Ok(self.scope.local_attrs_since(before))
            });
            self.take_macro_scopes(1);
            self.end_scopes(None)?;
            self.scope.add_local_attrs(r?);
            self.scope.sync(&mut self.m);
            return Ok(());
        }
        // `expandNamespacedDeclaration` runs before the command elaborators for a declaration.
        if builtin_macros && stx.node_kind() == Some(self.k.declaration)
            && let Some((ns, decl)) = self.expand_decl_namespace(syntax)?
        {
            // `elabCommand` on its expansion: the sequence, then `namespace`, `end_local_scope` and `end` (the
            // declaration takes its own).
            self.take_macro_scopes(4);
            return self.elab_namespaced_declaration(syntax, ns, &decl);
        }
        // Command elaborators a dependency or the module declares for a kind the native elaborator takes come first.
        if let Some(r) = self.with_command_aux_names(|me| me.lean_meta_user_command(stx)) {
            return r;
        }
        if let Some(r) = self.with_scope_options(|me| me.syntax_command(stx)) {
            return r;
        }
        let kind = stx.node_kind().unwrap_or(Name::ANON);
        // Lean's `elabModuleDoc`: a Markdown or Verso module doc in the docstring extension, which the build's records
        // do not carry.
        if kind == self.k.module_doc {
            if !super::lean_meta::in_file_build() {
                return Ok(());
            }
            if let crate::syntax::Node::Node(_, args) = &*syntax.0
                && let Some(body) = args.get(1)
                && let crate::syntax::Node::Node(body_kind, body_args) = &*body.0
                && body_args.len() == 2
                && let crate::syntax::Node::Atom(val) = &*body_args[0].0
                && self.m.st_ref().names.display(*body_kind) == "Lean.Parser.Command.commentBody"
            {
                let Some(range) = self.declaration_range(syntax) else { return Ok(()); };
                if self.lean_meta_add_module_doc(val, range)? {
                    return Ok(());
                }
            }
            return self.with_ref(syntax, |me| me.lean_builtin_command_syntax("Lean.Elab.Command.elabModuleDoc", "module doc", false, syntax));
        }
        if kind == self.k.init_quot {
            return self.elab_init_quot();
        }
        if kind == self.k.grind_pattern {
            return self.with_command_aux_names(|me| me.lean_builtin_command("Lean.Elab.Tactic.elabGrindPattern", "grind_pattern", true, stx));
        }
        let k = &self.k;
        if [k.declaration, k.mutual_cmd, k.initialize].contains(&kind) {
            return self.with_declaration_syntax(stx, |me, c| {
                let k = &me.k;
                match kind {
                    kind if kind == k.declaration => me.with_command_aux_names(|me| me.file_declaration(c)),
                    kind if kind == k.mutual_cmd => me.file_mutual(c, builtin_macros),
                    _ => me.elab_initialize(c),
                }
            });
        }
        if [k.deriving_cmd, k.export, k.gen_injective_theorems].contains(&kind) {
            let c = self.command_syntax(stx)?;
            let k = &self.k;
            return match kind {
                kind if kind == k.deriving_cmd => self.derive_command(&c, stx),
                kind if kind == k.export => self.elab_export(&c),
                _ => self.elab_gen_injective_theorems(&c),
            };
        }
        if [k.namespace, k.section, k.noncomputable_section, k.end, k.open, k.variable, k.universe,
            k.include, k.omit, k.attribute, k.set_option].contains(&kind)
        {
            let c = self.command_syntax(stx)?;
            return self.scope_command(&c).map(drop);
        }
        // Lean's command elaborators run on the command state's name generator, with terms as written
        // so quotation expansion and recovery take place during term elaboration.
        if let Some(r) = self.with_command_aux_names(|me| me.lean_meta_command(stx)) {
            return r;
        }
        err(format!("command not supported: {}", self.m.st_ref().names.display(kind)))
    }

    /// `expandNamespacedDeclaration`: the command named `b` in `namespace A` with non-delimiting scopes.
    fn elab_namespaced_declaration(&mut self, input: &Syntax, ns: Name, decl: &Syntax) -> R<()> {
        let info = input.arg(1).arg(0).synth_info();
        let open = self.namespace_syntax(ns).with_ref_info(info);
        let depth = self.m.st_ref().names.num_parts(ns);
        let internal = self.m.n("Lean.Parser.Command.InternalSyntax.end_local_scope");
        let numeral = Syntax::node(self.k.num, vec![Syntax::atom(&depth.to_string())]);
        let end_local = Syntax::node(internal, vec![Syntax::atom("end_local_scope"), numeral]);
        let close = Syntax::node(self.k.end, vec![Syntax::atom("end"), Syntax::node(self.k.null, vec![Syntax::ident(ns)])])
            .with_ref_info(info);
        let expansion = Syntax::node(self.k.null, vec![open.clone(), end_local, decl.clone(), close]);
        self.with_macro_expansion_info(input, &expansion, |me| {
            me.with_declaration_namespace(&open, ns, |me| {
                me.with_command_logging(|me| me.elab_nested_command(&decl.to_stx()))
            })
        })
    }

    fn namespace_syntax(&self, ns: Name) -> Syntax {
        Syntax::node(self.k.namespace, vec![Syntax::atom("namespace"), Syntax::ident(ns)])
    }

    /// Elaborate inside the macro's namespace. Local entries added by the declaration pass through its scopes
    /// (`end_local_scope`), while the namespace and the scoped entries it activated leave at `end`.
    fn with_declaration_namespace<T>(&mut self, open: &Syntax, ns: Name, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.scope_command(open)?;
        let depth = self.m.st_ref().names.num_parts(ns);
        self.end_local_scope(depth);
        self.scope.sync(&mut self.m);
        let before = self.scope.local_attrs_len();
        let result = f(self);
        let added = self.scope.local_attrs_since(before);
        let ended = self.end_scopes(Some(ns));
        self.scope.add_local_attrs(added);
        self.scope.sync(&mut self.m);
        result.and_then(|value| ended.map(|()| value))
    }

    /// Lean's `Frontend` state for a new file: the module `module` (a `module` file when `module_file`), with no
    /// scopes open, no options set, and none of the module's matchers or auxiliary lemmas made yet.
    pub fn new_file(&mut self, module: Name, module_file: bool) {
        self.in_file = true;
        self.top_level_commands = 0;
        self.declaration_options.clear();
        self.module = module;
        self.module_file = module_file;
        self.scope = Scope::default();
        self.scopes.clear();
        self.scope_generation += 1;
        self.parser_scopes = 0;
        self.equation_views.new_file(&self.m.info().red);
        self.async_realized.clear();
        self.dropped_realized.clear();
        self.branch_only_realized.clear();
        self.realized_by.clear();
        self.realized_consts.clear();
        self.realizations_enabled.clear();
        self.realization_env_len.clear();
        self.held_realizations.clear();
        self.file_namespaces.clear();
        self.new_namespaces.clear();
        self.new_entries.clear();
        self.marked_meta.clear();
        self.module_matchers.clear();
        self.eqn_thm_owner.clear();
        self.module_macros = Default::default();
        self.command_aux_name_idx = 1;
        self.module_aux_lemmas.clear();
        self.in_imported_realization = false;
        self.realization_local_consts.clear();
        self.realization_matcher_skip = (0, 0);
        self.realization_aux_lemma_skip = (0, 0);
        self.realization_snap.clear();
        self.extra_mod_uses_of.clear();
        self.lean_handlers.clear();
        self.macro_candidates_of.clear();
        self.native_tactic_unhandled = false;
        self.effects = CommandEffects::default();
        self.module_records = Vec::new();
    }

    /// The end of the file: Lean leaves the namespaces and sections still open as they are.
    pub fn end_file(&mut self) -> R<()> {
        Ok(())
    }

    /// Whether `stx` can elaborate while the previous command's deferred linters and kernel check are still pending.
    /// Commands that may inspect linter state (`#guard_msgs`, `#postprocess_traces`, `run_cmd`, `#eval`, `#print`,
    /// macros, `initialize`, etc.) return `false` so the caller flushes the pending command first.
    pub(crate) fn is_overlap_safe_command(&self, stx: &crate::parse::stx::Stx) -> bool {
        let k = &self.k;
        let Some(kind) = stx.node_kind() else { return false };
        if kind == k.in_cmd {
            let args = stx.args();
            return args.len() >= 3
                && self.is_overlap_safe_command(&args[0])
                && self.is_overlap_safe_command(&args[2]);
        }
        kind == k.declaration
            || kind == k.mutual_cmd
            || kind == k.section
            || kind == k.noncomputable_section
            || kind == k.end
            || kind == k.namespace
            || kind == k.open
            || kind == k.export
            || kind == k.variable
            || kind == k.universe
            || kind == k.set_option
            || kind == k.include
            || kind == k.omit
            || kind == k.attribute
            || kind == k.module_doc
    }

    /// Restore registrations shadowed by local simp attributes in the scopes being left.
    pub(crate) fn leave_local_simp_scope(&mut self, depth: usize) {
        self.m.leave_local_simp_scope(depth);
    }

    /// Lean's `elabDeclaration`: elaborate a definition, axiom or inductive declaration with its modifiers,
    /// quotation context and visibility, then add its constants in their declaration order.
    fn file_declaration(&mut self, c: &Syntax) -> R<()> {
        let source = c;
        let c = &self.instance_decl(c)?;
        let d = c.arg(1);
        let k = d.kind();
        // The declaration's quotation context (`withInitQuotContext`): `elabMutualDef` hashes the array of its
        // `declId` names, `elabDeclaration` the declared name; `example`'s is `_example`.
        // An instance's `declId` follows its attribute kind, keyword and priority (the name `mkInstanceName` gives an
        // anonymous one).
        let instance = self.k.instance;
        let id = |d: &Syntax| {
            let i = if d.kind() == instance { d.arg(3).arg(0) } else { d.arg(1) };
            if i.is_ident() { i.ident_name() } else { i.arg(0).ident_name() }
        };
        let names = &self.m.st_ref().names;
        let hint = if k == self.k.example {
            let n = self.m.n("_example");
            Some(super::hygiene::names_hash(&self.m.st_ref().names, &[n]))
        } else if k == self.k.inductive || k == self.k.class_inductive || k == self.k.coinductive || k == self.k.structure || k == self.k.axiom {
            id(&d).map(|n| super::hygiene::name_hash(names, n))
        } else {
            id(&d).map(|n| super::hygiene::names_hash(names, &[n]))
        };
        match hint {
            Some(h) => self.with_decl_quot_context(h, |me| me.file_declaration_in_context(c, source)),
            None => self.file_declaration_in_context(c, source),
        }
    }

    /// Hide preloaded declarations while replaying a command. In a source build, earlier declarations
    /// under the new name's namespace are already in scope, including their generated auxiliaries.
    pub(super) fn hide_existing_file_targets(&mut self, names: &[Name]) {
        let existing: Vec<_> = names.iter().copied().filter(|&n| self.m.env().index_of(n).is_some()).collect();
        self.m.set_hidden(&existing);
    }

    /// `c`, the declaration command `source` with an instance's attribute and name made explicit.
    fn file_declaration_in_context(&mut self, c: &Syntax, source: &Syntax) -> R<()> {
        let mods = c.arg(0);
        let d = c.arg(1);
        let k = d.kind();
        if k == self.k.inductive || k == self.k.class_inductive || k == self.k.structure || k == self.k.coinductive {
            return self.file_inductive(c);
        }
        if k == self.k.example {
            return self.file_example(c);
        }
        if k == self.k.axiom {
            return self.file_axiom(c);
        }
        if k != self.k.theorem && k != self.k.definition && k != self.k.abbrev && k != self.k.instance && k != self.k.opaque {
            return err("unexpected declaration");
        }
        let private = self.decl_private(&mods);
        let name = self.file_decl_name(c)?;
        self.reset();
        self.hide_existing_file_targets(&[name]);
        self.decl_name = name;
        self.set_exporting(!private);
        let vars = self.scope.vars.clone();
        let scope = self.scope.clone();
        scope.sync(&mut self.m);
        // `runTermElabM`'s `withSaveInfoContext` and `Command.liftCoreM`'s fresh Core message scope.
        let result = self.with_save_info_context(|me| {
            me.with_core_messages(|me| {
                let r = me.elab_declaration(c, &vars);
                me.scope = scope;
                me.file_declaration_add(std::slice::from_ref(c), &[name], &[false], r)
            })
        });
        if result.is_err() {
            let proof_started = self.proof_branch_starts.remove(&name).is_some();
            if proof_started && result.as_ref().is_err_and(Ex::is_abort) {
                // The theorem's header is registered on the main branch before its proof runs in a snapshot.
                self.add_builtin_declaration_ranges(name, source);
            }
            return result;
        }
        self.def_deriving(c, name)?;
        self.after_compile_ranges.push((name, source.clone()));
        self.log_goals_accomplished_fork(std::slice::from_ref(c), &[name], &[false]);
        Ok(())
    }

    /// `elabMutualDef`'s `processDeriving` for the declaration command `c` named `name`: a definition's `deriving`
    /// clause, Lean's delta deriving.
    fn def_deriving(&mut self, c: &Syntax, name: Name) -> R<()> {
        let d = c.arg(1);
        if d.kind() != self.k.definition || d.arg(4).nargs() == 0 {
            return Ok(());
        }
        let classes: Vec<Syntax> = d.arg(4).arg(1).args().iter().filter(|a| a.atom_val().is_none()).cloned().collect();
        self.lean_meta_def_deriving(name, &classes)
    }

    /// Lean's `elabMutual` for a block of definitions and theorems (`elabMutualDef`): named as `mkDeclName` names
    /// each, elaborated together in the quotation context of their names' hash, added, then each one's attributes.
    /// A `mutual` block; `builtin_macros` when it stands for Lean's builtin `mutual` macros, which take scopes as Lean
    /// tries them (`expandMutualPreamble`, then `expandMutualElement`, then `expandMutualNamespace`), and their
    /// expansions as `elabCommand` elaborates them.
    fn file_mutual(&mut self, c: &Syntax, builtin_macros: bool) -> R<()> {
        let scopes = |me: &mut Self, n: usize| if builtin_macros { me.take_macro_scopes(n) };
        let cmds: Vec<Syntax> = c.arg(1).args().to_vec();
        // Lean's `expandMutualPreamble`: the block's leading `variable`, `universe`, `#check`, `set_option` and `open`
        // commands, then the rest of the block, in a section of their own.
        let preamble = [self.k.variable, self.k.universe, self.k.check_cmd, self.k.set_option, self.k.open];
        let n = cmds.iter().take_while(|d| preamble.contains(&d.kind())).count();
        if n > 0 && n < cmds.len() {
            // The macro, then the sequence, `section` and `end` of its expansion.
            scopes(self, 4);
            let ns = self.scope.ns;
            self.push_scope(Name::ANON, ns)?;
            let rest = Syntax::node(c.kind(), vec![c.arg(0), Syntax::node(c.arg(1).kind(), cmds[n..].to_vec()), c.arg(2)]);
            let r = cmds[..n].iter().chain(std::iter::once(&rest)).try_for_each(|p| self.elab_nested_command(&p.to_stx()));
            let ended = self.end_scopes(None);
            return r.and(ended);
        }
        // `expandMutualPreamble` declined.
        scopes(self, 1);
        let element = self.expand_mutual_element(c)?;
        scopes(self, 1);
        if let Some(block) = element {
            return self.with_macro_expansion_info(c, &block, |el| el.elab_command_core(&block.to_stx(), &block));
        }
        let namespaced = self.expand_mutual_namespace(c)?;
        scopes(self, 1);
        if let Some((namespace, block)) = namespaced {
            // The sequence, `namespace` and `end` of its expansion (the block takes its own).
            scopes(self, 3);
            let open = Syntax::node(self.k.namespace, vec![Syntax::atom("namespace"), Syntax::ident(namespace)]);
            self.scope_command(&open)?;
            let result = self.elab_nested_command(&Stx::of_syntax(&block));
            let ended = self.end_scopes(Some(namespace));
            return result.and(ended);
        }
        // Lean's `isDefLike`.
        let defs = [self.k.definition, self.k.theorem, self.k.abbrev, self.k.opaque, self.k.instance, self.k.example];
        let inductives = [self.k.inductive, self.k.class_inductive, self.k.coinductive, self.k.structure];
        // `elabMutualInductive`, outside a declaration's quotation context.
        if !cmds.is_empty() && cmds.iter().all(|d| d.kind() == self.k.declaration && inductives.contains(&d.arg(1).kind())) {
            return self.with_exporting(self.scope.public, |me| me.with_public_def_view(|me| me.file_inductives(&cmds, true)));
        }
        if cmds.is_empty() || !cmds.iter().all(|d| d.kind() == self.k.declaration && defs.contains(&d.arg(1).kind())) {
            return err("invalid mutual block: either all elements of the block must be inductive/structure declarations, or they must all be definitions/theorems/abbrevs");
        }
        // `elabMutualDef` also uses `elabAsync` for a singleton theorem in a mutual block.
        if cmds.len() == 1 && cmds[0].arg(1).kind() == self.k.theorem {
            return self.with_command_aux_names(|me| me.file_declaration(&cmds[0]));
        }
        if cmds.iter().any(|c| c.arg(0).has_atom("nonrec")) {
            if cmds.len() == 1 {
                return self.with_command_aux_names(|me| me.file_declaration(&cmds[0]));
            }
            return err("invalid use of 'nonrec' modifier in 'mutual' block");
        }
        // `mkDefViewOfExample` for its examples; `elabMutualDef` elaborates a block with one without modifying the
        // environment (`isExample`).
        let examples: Vec<bool> = cmds.iter().map(|c| c.arg(1).kind() == self.k.example).collect();
        if examples.contains(&true) {
            let cmds: Vec<Syntax> = cmds.iter().zip(&examples).map(|(c, &e)| if e { self.example_as_def(c) } else { c.clone() }).collect();
            self.reset();
            self.m.set_hidden(&[]);
            return self.with_example_env(|me| me.file_mutual_defs(cmds, &examples));
        }
        self.file_mutual_defs(cmds, &examples)
    }

    /// `elabMutualDef` on the definitions `cmds` of a `mutual` block, `examples` telling the examples among them.
    fn file_mutual_defs(&mut self, cmds: Vec<Syntax>, examples: &[bool]) -> R<()> {
        let sources = cmds.clone();
        let cmds = cmds.iter().map(|c| self.instance_decl(c)).collect::<R<Vec<_>>>()?;
        let ids: Vec<_> = cmds.iter().map(|c| {
            let d = c.arg(1);
            let id = if d.kind() == self.k.instance { d.arg(3).arg(0) } else { d.arg(1) };
            id.arg(0).ident_name().unwrap_or(Name::ANON)
        }).collect();
        let hint = super::hygiene::names_hash(&self.m.st_ref().names, &ids);
        self.with_decl_quot_context(hint, |me| {
            let mut names = Vec::new();
            let mut privates = Vec::new();
            for (d, &is_example) in cmds.iter().zip(examples) {
                privates.push(me.decl_private_ex(&d.arg(0), is_example));
                names.push(me.file_decl_name_ex(d, is_example)?);
            }
            me.reset();
            me.hide_existing_file_targets(&names);
            let mut views = Vec::new();
            for (i, d) in cmds.iter().enumerate() {
                views.push(me.mutual_view(d, names[i], privates[i], examples[i])?);
            }
            // A block made only of examples exports its headers only if an example is explicitly public.
            let public = cmds.iter().zip(examples).any(|(d, &example)| !example || d.arg(0).arg(2).has_atom("public"));
            me.set_exporting(public && privates.iter().any(|p| !p));
            let vars = me.scope.vars.clone();
            let scope = me.scope.clone();
            scope.sync(&mut me.m);
            me.with_command_aux_names(|me| {
                me.with_core_messages(|me| {
                    let r = me.elab_mutual_defs(&mut views, &vars);
                    me.scope = scope;
                    me.file_declaration_add(&cmds, &names, examples, r)?;
                    for (i, d) in cmds.iter().enumerate() {
                        me.def_deriving(d, names[i])?;
                    }
                    for ((source, &name), &example) in sources.iter().zip(&names).zip(examples) {
                        if !example {
                            me.after_compile_ranges.push((name, source.clone()));
                        }
                    }
                    me.log_goals_accomplished_fork(&cmds, &names, examples);
                    Ok(())
                })
            })
        })
    }

    /// The declaration `name` that `elab_declaration` gave `el` added, with its auxiliary constants, then its
    /// attributes applied.
    pub(super) fn file_declaration_add(&mut self, commands: &[Syntax], names: &[Name], examples: &[bool], el: R<super::decl::Elaborated>) -> R<()> {
        // The command's reference: the declaration with its modifiers, or the `mutual` block (`elabMutualDef`'s).
        let command_ref = self.get_ref().clone();
        // The declaration enters the environment with its hints: its height is the environment's from here on, as
        // `getMaxHeight` reads it, under the exporting rules of whatever computes a height next.
        self.target_height = None;
        let mods = commands[0].arg(0);
        let name = names[0];
        for &n in names {
            self.declaration_options.insert(n, (*self.m.opts(), self.scope.options.clone()));
        }
        let abandoned = self.abandoned_theorem.take();
        let el = match el {
            Ok(el) => el,
            Err(x) => {
                // `elabAsync` applies an asynchronous theorem's attributes on the main branch, its proof committed or
                // not.
                if let Some((abandoned, attrs)) = abandoned
                    && abandoned == name
                {
                    let previous = std::mem::replace(&mut self.decl_attrs, true);
                    let r = self.decl_modifiers(&commands[0], name, examples[0], &command_ref)
                        .and_then(|()| self.apply_decl_attrs_at(name, &attrs, false))
                        .and_then(|()| self.apply_decl_attrs_at(name, &attrs, true));
                    self.decl_attrs = previous;
                    r?;
                    // The after-compilation phase runs on the main branch too, before the command ends with the
                    // proof's error.
                    self.after_compilation()?;
                }
                return Err(x);
            }
        };
        let ty = crate::env::strip_unexported_mdata(self.m.st(), el.ty);
        let value = crate::env::strip_unexported_mdata(self.m.st(), el.value);
        let theorem = el.kind == super::decl::DeclKind::Theorem || (el.kind == super::decl::DeclKind::Instance && self.m.is_prop(ty)?);
        let kind = match el.kind {
            _ if theorem => crate::env::Kind::Thm { value: value.into(), all: el.all },
            super::decl::DeclKind::Abbrev => crate::env::Kind::Def { value, hints: crate::env::Hints::Abbrev, all: el.all, partial: false },
            super::decl::DeclKind::Opaque => crate::env::Kind::Opaque { value, all: el.all },
            _ => crate::env::Kind::Def { value, hints: el.hints.unwrap_or_else(|| self.regular_hints(value)), all: el.all, partial: false },
        };
        // An asynchronous theorem's outer registration uses the command's option.
        let async_theorem = el.kind == super::decl::DeclKind::Theorem && self.branch_decls.contains(&name);
        let export = if async_theorem {
            match self.private_decl_export(name) {
                Some(crate::modules::Exported::AsIs) => crate::modules::Exported::Axiom,
                Some(export) => export,
                None => el.exported,
            }
        } else {
            el.exported
        };
        let private_proof = async_theorem && export == crate::modules::Exported::Absent;
        let main = (crate::env::Const { name, lparams: el.lparams.clone(), ty, kind, unsafe_: mods.arg(5).nargs() > 0 }, export, None, None);
        let mut consts = Vec::new();
        let aux = self.aux_decls.take();
        for (i, a) in aux.iter().enumerate() {
            if i == el.aux_before {
                consts.push(main.clone());
            }
            let (ty, value) = (crate::env::strip_unexported_mdata(self.m.st(), a.ty), crate::env::strip_unexported_mdata(self.m.st(), a.value));
            let kind = a.const_kind(value);
            // In the exported view, a proof's nested declarations are found through their theorem. A realization
            // can escape the proof through `allRealizations` and already has its own export form.
            let export = if private_proof && self.branch_decls.contains(&a.name) && !self.branch_realized.contains(&a.name) {
                crate::modules::Exported::Absent
            } else {
                a.exported
            };
            consts.push((crate::env::Const { name: a.name, lparams: a.lparams.clone(), ty, kind, unsafe_: a.unsafe_ }, export, a.kernel_replacement.as_deref().cloned(), a.check_limit));
        }
        if el.aux_before >= aux.len() {
            consts.push(main);
        }
        // A theorem elaborated on a branch of its own has there what the module published since its proof began and
        // the auxiliary declarations made on the branch, with itself.
        if let Some(start) = self.proof_branch_starts.remove(&name) && self.branch_decls.contains(&name) {
            let published = self.effects.consts.get(start..).unwrap_or_default().iter().map(|c| c.name);
            let made = consts.iter().map(|(c, _, _, _)| c.name).filter(|&n| n == name || self.branch_decls.contains(&n));
            let mut seen = rustc_hash::FxHashSet::default();
            self.proof_branches.insert(name, published.chain(made).filter(|&n| seen.insert(n)).collect());
        }
        self.commit_aux_info();
        // `addDecl` under `withRef preDef.ref`: each declaration's identifier.
        // An example's is its keyword (`mkDefViewOfExample`'s identifier).
        let decl_id = |me: &Self, cmd: &Syntax| {
            let d = cmd.arg(1);
            if d.kind() == me.k.instance { d.arg(3).arg(0) } else if d.kind() == me.k.example { d.arg(0) } else { d.arg(1) }
        };
        let main_id = decl_id(self, &commands[0]);
        for (c, e, replacement, limit) in consts {
            // A declaration of the block at its identifier, an auxiliary one where it was made.
            let reference = match names.iter().position(|&n| n == c.name) {
                Some(i) => decl_id(self, &commands[i]),
                None => self.decl_refs.get(&c.name).cloned().unwrap_or_else(|| main_id.clone()),
            };
            self.with_ref(&reference, |me| me.publish_decl(c, e, replacement, limit))?;
        }
        // Attributes run on the main branch, without the realizations known only on the proof branch.
        self.branch_realized.retain(|n| !self.async_realized.contains(n));
        // The declaration is the module's now: the commands after it see it.
        self.m.set_hidden(&[]);
        let source = |name: Name| names.iter().position(|&n| n == name).map(|i| (&commands[i], examples[i]));
        let previous = std::mem::replace(&mut self.decl_attrs, true);
        let result = (|| {
            let cliques = el.groups.len();
            let mut compiled = 0;
            for (i, group) in el.groups.into_iter().enumerate() {
                self.apply_predef_group_attrs(&group, |me, name, attrs| {
                    if let Some((cmd, example)) = source(name) {
                        me.decl_modifiers(cmd, name, example, &command_ref)?;
                    }
                    me.apply_decl_attrs_at(name, attrs, false)?;
                    if source(name).is_some_and(|(cmd, _)| cmd.arg(1).kind() == me.k.abbrev) {
                        let rec = crate::record::Record::Reducibility { name, status: "reducible".into(), scope: None };
                        me.m.add_entry(&rec);
                        me.effects.entries.push(rec);
                    }
                    Ok(())
                })?;
                self.finish_predef_realizations(&group.realizations)?;
                // `addAndCompileNonRec` compiles a clique before the next one's attributes apply, and before its
                // docstrings (`addPreDefDocs`), whose Verso code may run it; the command's last is otherwise compiled when
                // it ends.
                let verso = self.m.n("Lean.Parser.Command.versoCommentBody");
                let verso_doc = group.docs.iter().any(|(_, doc, _)| doc.arg(1).kind() == verso);
                if i + 1 < cliques || verso_doc {
                    let saved_aux = (self.aux_name_base, self.aux_name_idx, self.aux_name_parents.clone(), self.command_aux_name_idx);
                    let r = self.compile_queued(group.compile_end - compiled);
                    (self.aux_name_base, self.aux_name_idx, self.aux_name_parents, self.command_aux_name_idx) = saved_aux;
                    r?;
                    compiled = group.compile_end;
                }
                for (name, attrs) in &group.members {
                    // `addPreDefDocs`, lifted definitions' (`where`, `let rec`) included.
                    if let Some((_, doc, binders)) = group.docs.iter().find(|(n, _, _)| n == name) {
                        self.add_doc_comment(*name, doc.clone(), binders.clone())?;
                    }
                    self.apply_decl_attrs_at(*name, attrs, true)?;
                    if let Some((cmd, _)) = source(*name)
                        && !(async_theorem && *name == names[0])
                    {
                        let selection = self.declaration_selection_ref(&cmd.arg(1));
                        self.add_decl_binder_info(&selection, *name, true)?;
                    }
                }
            }
            Ok(())
        })();
        self.decl_attrs = previous;
        result
    }

    /// `addDeclarationRangesFromSyntax`: `decl`'s range is `range`'s and its selection range `selection`'s (`range`'s
    /// when `selection` has none); nothing when `range` has no position or `decl` is anonymous.
    pub(super) fn add_declaration_ranges(&mut self, decl: Name, range: &Syntax, selection: &Syntax) {
        if decl == Name::ANON {
            return;
        }
        let Some(r) = self.declaration_range(range) else { return };
        let selection = self.declaration_range(selection).unwrap_or(r);
        let rec = crate::record::Record::DeclRanges { name: decl, range: r, selection };
        self.m.add_entry(&rec);
        self.effects.entries.push(rec);
    }

    /// `addDeclarationRangesForBuiltin`: the range of the declaration command `c` (modifiers and declaration), its
    /// selection the declaration's name (`getDeclarationSelectionRef`); none for an `example`.
    pub(super) fn add_builtin_declaration_ranges(&mut self, decl: Name, c: &Syntax) {
        let d = c.arg(1);
        if d.kind() == self.k.example {
            return;
        }
        let selection = self.declaration_selection_ref(&d);
        self.add_declaration_ranges(decl, c, &selection);
    }

    /// Lean's `ensureValidNamespace`: no `_root_` and no numeric component.
    pub(super) fn ensure_valid_namespace(&mut self, name: Name) -> R<()> {
        if name.is_anon() {
            return Ok(());
        }
        let names = &self.m.st_ref().names;
        let shown = names.display(name);
        match names.last_str(name).map(|s| s == "_root_") {
            Some(true) => err(format!("invalid namespace `{shown}`, `_root_` is a reserved namespace")),
            Some(false) => {
                let p = names.prefix(name);
                self.ensure_valid_namespace(p)
            }
            None => err(format!("invalid namespace `{shown}`, it must not contain numeric parts")),
        }
    }

    /// `FileMap.toPosition`: the line (from 1) and column (in codepoints) of the file's byte `offset`.
    pub(super) fn file_position(&self, offset: u32) -> Option<(u32, u32)> {
        let line = self.file_lines.partition_point(|&start| start <= offset).checked_sub(1)?;
        let text = self.file_text.get(self.file_lines[line] as usize..offset as usize)?;
        Some((line as u32 + 1, text.chars().count() as u32))
    }

    /// `getDeclarationRange?` (`DeclarationRange.ofStringPositions`): the line, column and UTF-16 column of the start
    /// and the end of `stx` in the file.
    fn declaration_range(&self, stx: &Syntax) -> Option<[u32; 6]> {
        let (start, stop) = (stx.head_pos()?, stx.tail_end()?);
        let src = &self.file_text;
        let at = |i: u32| -> Option<[u32; 3]> {
            let line = self.file_lines.partition_point(|&start| start <= i).checked_sub(1)?;
            let text = src.get(self.file_lines[line] as usize..i as usize)?;
            Some([line as u32 + 1, text.chars().count() as u32, text.encode_utf16().count() as u32])
        };
        let (a, b) = (at(start)?, at(stop)?);
        Some([a[0], a[1], a[2], b[0], b[1], b[2]])
    }

    /// `example`: the declaration is an `example`'s, which Lean elaborates as a definition of `DefKind.example`.
    /// `command_ref`: the reference the command's checks after elaboration report at.
    fn decl_modifiers(&mut self, c: &Syntax, name: Name, example: bool, command_ref: &Syntax) -> R<()> {
        let mods = c.arg(0);
        // Lean.isAuxRecursor includes these equality eliminators independently of the tag extension.
        let names = &self.m.st_ref().names;
        if names.prefix(name) == self.m.k().eq && matches!(names.last_str(name), Some("ndrec" | "ndrec_symm" | "ndrecOn")) {
            self.tag_construction(name, &["auxRecursor"]);
        }
        // Lean's `addProtected` for a `protected` declaration: its short name does not resolve to it.
        if mods.arg(3).has_atom("protected") {
            let rec = crate::record::Record::Tag(crate::record::Tag::Protected, name);
            self.m.add_entry(&rec);
            self.effects.entries.push(rec);
        }
        // `elabMutualDef`'s check of `header.kind == .def`: an `example`, elaborated as a definition, is not one.
        if c.arg(1).kind() == self.k.definition && !example && self.m.opts().warn_class_def_reducibility {
            self.class_def_checks.push((name, command_ref.clone()));
        }
        self.publish_pending_entries();
        Ok(())
    }

    /// Lean's `addDocString'` for the doc comment of the declaration modifiers `mods`, which later commands can look up
    /// by declaration name; `binders` are the declaration's parameters, for a Verso comment.
    pub(super) fn add_doc(&mut self, name: Name, mods: &Syntax, binders: Syntax) -> R<()> {
        self.add_doc_comment(name, mods.arg(0).arg(0), binders)
    }

    /// Lean's `addDocString` for the doc comment `doc` (missing when the declaration has none): a Verso comment
    /// (`isVersoDocComment`, parsed under `doc.verso`) elaborated with the declaration's parameters `binders`, else
    /// Markdown.
    pub(super) fn add_doc_comment(&mut self, name: Name, doc: Syntax, binders: Syntax) -> R<()> {
        if !super::lean_meta::in_file_build() {
            return Ok(());
        }
        let body = doc.arg(1);
        if body.kind() == self.m.n("Lean.Parser.Command.versoCommentBody") {
            let args = Syntax::node(self.k.null, vec![Syntax::ident(name), doc, binders]);
            let lctx = self
                .decl_doc_lctx
                .filter(|&(_, g)| g == self.reset_generation)
                .map_or(crate::meta::Ctx(0), |(c, _)| c);
            return self.lean_verso_doc(lctx, &args);
        }
        let has_text = (body.kind() == self.m.n("Lean.Parser.Command.commentBody") && body.arg(0).atom_val().is_some())
            || body.atom_val().is_some();
        if !has_text {
            return Ok(());
        }
        let args = Syntax::node(self.k.null, vec![Syntax::ident(name), doc]);
        self.lean_builtin_command("Leap.markdownDocCommand", "addMarkdownDocString", false, &Stx::of_syntax(&args))
    }

    /// The parameter binders of the declaration command `cmd` (`header.binders`), for its Verso comment.
    pub(super) fn decl_binders(&mut self, cmd: &Syntax) -> Syntax {
        let d = cmd.arg(1);
        // `def`, `theorem`, `abbrev`, `opaque`, `axiom`, `example`: the signature after the name; `instance`: after
        // its optional name.
        let sig = if d.kind() == self.k.instance { d.arg(4) } else if d.kind() == self.m.n("Lean.Parser.Command.example") { d.arg(1) } else { d.arg(2) };
        sig.arg(0)
    }

    /// `elabVisibility`'s `linter.redundantVisibility` (off by default) for the declaration modifiers `mods`, as
    /// `elabModifiers` elaborates them in the scope's exporting mode (`Scope.isPublic`): a written `private` outside a
    /// `public section` of a module, a written `public` inside one or outside modules.
    fn lint_visibility(&mut self, mods: &Syntax, is_example: bool) -> R<()> {
        let vis = mods.arg(2);
        if vis.nargs() == 0 {
            return Ok(());
        }
        let v = vis.arg(0);
        if !matches!(v.head_info(), Some(crate::syntax::Info::Orig { .. })) {
            return Ok(());
        }
        let enabled = self.scope_option("linter.redundantVisibility").or_else(|| self.scope_option("linter.all")).as_deref() == Some("true");
        if !enabled {
            return Ok(());
        }
        let text = if v.has_atom("private") {
            if !(self.module_file && !self.scope.public) {
                return Ok(());
            }
            "`private` has no effect in a `module` file outside `public section`; declarations are already `private` by default".to_string()
        } else {
            if !((self.scope.public && !is_example) || !self.module_file) {
                return Ok(());
            }
            format!("`public` is the default visibility{}; the modifier has no effect", if self.module_file { " inside a `public section`" } else { "" })
        };
        let option = self.m.n("linter.redundantVisibility");
        self.log_lint(option, &v, text.into())
    }

    /// Lean's `Visibility.isInferredPublic`'s negation for a declaration's modifiers: `private`, or in a `module`
    /// file neither `public` nor in a `public section` (an `example` is private unless marked `public`).
    pub(super) fn decl_private(&self, mods: &Syntax) -> bool {
        self.decl_private_ex(mods, false)
    }

    pub(super) fn decl_private_ex(&self, mods: &Syntax, is_example: bool) -> bool {
        let vis = mods.arg(2);
        if vis.has_atom("private") {
            return true;
        }
        if vis.has_atom("public") {
            return false;
        }
        self.module_file && (is_example || !self.scope.public)
    }

    /// Lean's `mkDeclName` for the declaration command `c` of a file: its identifier in the current namespace, or
    /// at the root under `_root_`, private under `private`; an error when it shadows a structure field or is taken.
    pub(super) fn file_decl_name(&mut self, c: &Syntax) -> R<Name> {
        self.file_decl_name_ex(c, false)
    }

    pub(super) fn file_decl_name_ex(&mut self, c: &Syntax, is_example: bool) -> R<Name> {
        self.lint_visibility(&c.arg(0), is_example)?;
        let private = self.decl_private_ex(&c.arg(0), is_example);
        let d = c.arg(1);
        let decl_id = if d.kind() == self.k.instance { d.arg(3).arg(0) } else { d.arg(1) };
        // The identifier with its macro scopes, as Lean's `mkDeclName` keeps them.
        let id = decl_id.arg(0).ident_name().unwrap_or(Name::ANON);
        let root = self.m.k().root_prefix;
        let name = match self.m.st().names.strip_prefix(root, id) {
            Some(n) => n,
            None => self.m.st().names.append(self.scope.ns, id),
        };
        self.with_ref(&decl_id, |me| me.check_if_shadowing_structure_field(name))?;
        let name = if private { self.mk_private_name(name) } else { name };
        // `applyVisibility`.
        self.with_ref(&decl_id, |me| me.check_not_already_declared(name))?;
        Ok(name)
    }

    /// Lean's `checkIfShadowingStructureField`: `declName` is not `S.f` for a field `f` of structure `S`, its
    /// parents' fields and subobject fields included (`getStructureFieldsFlattened`).
    pub(super) fn check_if_shadowing_structure_field(&mut self, decl_name: Name) -> R<()> {
        let names = &self.m.st_ref().names;
        if names.last_str(decl_name).is_none() {
            return Ok(());
        }
        let (pre, field) = (names.prefix(decl_name), names.part(decl_name));
        if !self.m.info().structures.contains_key(&pre) {
            return Ok(());
        }
        let field = self.m.st().names.mk(Name::ANON, field);
        if !self.has_flattened_field(pre, field) {
            return Ok(());
        }
        let names = &self.m.st_ref().names;
        err(format!("invalid declaration name `{}`, structure `{}` has field `{}`", names.display(decl_name), names.display(pre), names.display(field)))
    }

    fn has_flattened_field(&self, s: Name, field: Name) -> bool {
        let Some(info) = self.m.info().structures.get(&s) else { return false };
        info.field_names.contains(&field) || info.fields_iter().any(|f| f.subobject.is_some_and(|p| self.has_flattened_field(p, field)))
    }

    /// Lean's `elabInductives` for one `inductive` or `structure` command of a file.
    fn file_inductive(&mut self, c: &Syntax) -> R<()> {
        // A public type's parameters, constructors and fields are signatures: elaborated in the public scope.
        self.with_exporting(!self.decl_private(&c.arg(0)), |me| me.with_public_def_view(|me| me.file_inductives(std::slice::from_ref(c), false)))
    }

    /// Lean's `elabInductives` for the `inductive` and `structure` commands `cmds` of a file (one, or a `mutual`
    /// block's): the block elaborated (`elab_inductives`) and declared through the kernel, which adds the types,
    /// their constructors and recursors; then the block's constructions, each type's attributes and the deriving
    /// handlers. A block with a `coinductive` command declares flat inductive types instead and defines its predicates
    /// from them (`elab_coinductive`).
    fn file_inductives(&mut self, cmds: &[Syntax], in_mutual: bool) -> R<()> {
        let command_view = self.exporting();
        let cmd_prefix = self.mk_private_name(Name::ANON);
        let from_cmd = self.aux_name_base == cmd_prefix && self.aux_name_parents.is_empty();
        if from_cmd {
            self.command_aux_name_idx = self.aux_name_idx;
        }
        let generator = (self.aux_name_base, self.aux_name_idx, self.aux_name_parents.clone());
        let result = self.with_core_messages(|me| me.file_inductive_block(cmds, command_view, in_mutual));
        (self.aux_name_base, self.aux_name_idx, self.aux_name_parents) = generator;
        if from_cmd {
            self.aux_name_idx = self.command_aux_name_idx;
        }
        self.set_exporting(command_view);
        result
    }

    fn file_inductive_block(&mut self, cmds: &[Syntax], command_view: bool, in_mutual: bool) -> R<()> {
        let mut names = Vec::new();
        let mut attrs: Vec<Vec<Syntax>> = Vec::new();
        let mods = cmds[0].arg(0);
        if cmds.iter().any(|c| c.arg(0).has_atom("meta") != mods.has_atom("meta")) {
            return err("A mix of `meta` and non-`meta` declarations in the same `mutual` block is not supported");
        }
        let unsafe_ = mods.arg(5).nargs() > 0;
        for c in cmds {
            let mods = c.arg(0);
            let mut attributes = mods.arg(1).arg(0).arg(1).args().to_vec();
            let d = c.arg(1);
            if d.kind() == self.k.class_inductive || (d.kind() == self.k.structure && d.arg(0).has_atom("class")) {
                // Both structureSyntaxToView and inductiveSyntaxToView prepend the implicit [class].
                let class = Syntax::node(self.m.n("Lean.Parser.Attr.class"), vec![]);
                attributes.insert(0, Syntax::node(self.k.attr_instance, vec![Syntax::missing(), class]));
            }
            attrs.push(self.elab_attr_instances(&attributes)?);
            let name = self.file_decl_name(c)?;
            names.push(name);
        }
        let private = self.decl_private(&mods);
        // A block with a `coinductive` command elaborates its types as the flat inductive predicates `p._functor`.
        let coinductive = cmds.iter().any(|c| c.arg(1).kind() == self.k.coinductive);
        let structures = cmds.iter().zip(&names).map(|(cmd, &name)| {
            (cmd.arg(1).kind() == self.k.structure).then(|| self.structure_view(cmd, name)).transpose()
        }).collect::<R<Vec<_>>>()?;
        // Stock `elabDeclaration` inherits `(← getScope).isMeta` for single `inductive`/`structure`
        // declarations, whereas `elabMutualInductive` elaborates element modifiers without inheriting
        // `scope.isMeta` (`Lean/Elab/MutualInductive.lean`).
        let inherit_meta = !in_mutual && self.scope.meta;
        if !self.prepare_inductive_views(cmds, &names, &structures, coinductive, inherit_meta)? {
            return Ok(());
        }
        for c in cmds {
            let mods = c.arg(0);
            if mods.arg(4).has_atom("noncomputable") {
                return err("Invalid modifier: Inductive declarations cannot be marked as `noncomputable`");
            }
            if mods.arg(6).has_atom("partial") {
                return err("Invalid modifier: Inductive declarations cannot be marked as `partial`");
            }
        }
        let users = names.clone();
        if coinductive {
            let mut hidden = users.clone();
            names = users.iter().map(|&n| self.m.st().names.str(n, "_functor")).collect();
            hidden.extend(&names);
            self.reset();
            self.hide_existing_file_targets(&hidden);
        } else {
            self.reset();
            self.hide_existing_file_targets(&names);
        }
        let name = names[0];
        self.decl_name = name;
        self.set_exporting(!private);
        // `elabInductiveViews` under `withDeclName` of the first type.
        let cmd_prefix = self.mk_private_name(Name::ANON);
        if self.aux_name_base == cmd_prefix && self.aux_name_parents.is_empty() {
            self.command_aux_name_idx = self.aux_name_idx;
        }
        self.aux_name_base = name;
        self.aux_name_idx = 1;
        self.aux_name_parents.clear();
        let vars = self.scope.vars.clone();
        let ds: Vec<Syntax> = cmds.iter().map(|c| c.arg(1)).collect();
        self.scope.sync(&mut self.m);
        let ctor_stxs: Vec<Syntax> = ds.iter().map(|d| d.arg(4)).collect();
        let views: Vec<super::inductive::IndView> = (0..cmds.len()).map(|i| -> R<_> {
            let d = &ds[i];
            let ctors = if d.kind() == self.k.inductive || d.kind() == self.k.class_inductive || d.kind() == self.k.coinductive {
                super::inductive::Ctors::Inductive(&ctor_stxs[i])
            } else {
                super::inductive::Ctors::Structure { view: structures[i].as_ref().expect("structure view"), class: d.arg(0).has_atom("class") }
            };
            let id = d.arg(1).arg(0).ident_name().ok_or_else(|| Ex::error("inductive name expected"))?;
            let short = self.short_decl_name(&d.arg(1), id, cmds[i].arg(0).arg(3).has_atom("protected"))?;
            Ok(super::inductive::IndView { d: d.clone(), ctors, name: names[i], user_name: users[i], short, unsafe_: cmds[i].arg(0).arg(5).nargs() != 0,
                deprecated: attrs[i].iter().any(|a| self.attr_named(a, "deprecated")) })
        }).collect::<R<_>>()?;
        let before_aux = self.aux_decls.len();
        let command_lctx = self.m.lctx();
        let r = (|| {
            self.check_no_inductive_name_conflicts(&views, coinductive)?;
            for ((&user, a), d) in users.iter().zip(&mut attrs).zip(&ds) {
                if d.kind() == self.k.coinductive && self.m.st_ref().names.has_macro_scopes(user) {
                    return err("Coinductive predicates are not allowed inside of macro scopes");
                }
                let mut later = Vec::new();
                let taken = std::mem::take(a);
                let deprecated = taken.iter().any(|stx| stx.atom_val().is_none() && self.attr_named(stx, "deprecated"));
                for stx in taken {
                    if stx.atom_val().is_some() { continue; }
                    let inst = stx;
                    let attr = self.attr_inst_name(&inst);
                    let attr = self.m.n(&attr);
                    if self.lean_attr_time(attr) == super::lean_meta::AttrTime::BeforeElaboration {
                        let before = self.aux_decls.len();
                        self.with_deprecation_context(deprecated, |me| me.with_aux_name_base(user, |me| me.apply_attr(user, &inst)))?;
                        self.commit_aux_since(before)?;
                        self.publish_pending_entries();
                    } else {
                        later.push(inst);
                    }
                }
                *a = later;
            }
            if !coinductive && ds.iter().any(|d| d.arg(7).nargs() > 0) {
                return err("`monotonicity_by` is only allowed on `coinductive` predicates, or on `inductive` predicates in a `mutual` block together with a `coinductive` predicate");
            }
            self.elab_inductives(&views, &vars, unsafe_ && !coinductive)
        })();
        r.and_then(|block| self.declare_inductive_block(cmds, &ds, users, names, attrs, block, &views[0].d, private, coinductive, command_view, inherit_meta, command_lctx, before_aux))
    }

    /// `elabInductiveViews` after the views' elaboration: the block `block` declared through the kernel, its
    /// constructions, each type's attributes and the deriving handlers.
    #[allow(clippy::too_many_arguments)]
    fn declare_inductive_block(
        &mut self, cmds: &[Syntax], ds: &[Syntax], users: Vec<Name>, names: Vec<Name>, attrs: Vec<Vec<Syntax>>,
        block: super::inductive::InductiveBlock, view_ref: &Syntax, private: bool, coinductive: bool, command_view: bool,
        inherit_meta: bool, command_lctx: crate::meta::Ctx, before_aux: usize,
    ) -> R<()> {
        let name = names[0];
        let super::inductive::InductiveBlock { constants: block, mut structures, structure_parameters, section_lctx } = block;
        self.commit_aux_since(before_aux)?;
        let block = if coinductive { self.flat_inductive(block)? } else { block };
        // `addDecl`: the kernel declares the block and adds its types, constructors and recursors.
        let exported = if !self.module_file {
            crate::modules::Exported::AsIs
        } else if private {
            crate::modules::Exported::Absent
        } else {
            crate::modules::Exported::AsIs
        };
        // `addDeclCore` registers the namespaces of the block's names (`Declaration.getNames`: each type, its `rec` and
        // its constructors) before the kernel checks it, so they stay when the kernel refuses the block.
        for k in &block {
            self.register_name_prefixes(k.name)?;
            if matches!(k.kind, crate::env::Kind::Induct { .. }) {
                let rec = self.m.st().names.str(k.name, "rec");
                self.register_name_prefixes(rec)?;
            }
        }
        // `elabInductiveViews` adds the block and its constructions at the first type's view.
        let view_ref = view_ref.clone();
        self.warn_if_uses_sorry(&view_ref, &block.iter().collect::<Vec<_>>())?;
        if let Err(e) = self.declare_inductive(&block, crate::env::NestedRecursors::Elaborator) {
            // `addDecl` throws the kernel's exception (`KernelException.toMessageData`), from its report in a file
            // build.
            let report = self.m.take_kernel_report();
            if !report.as_ref().is_some_and(crate::kernel::report::Report::exhausted) {
                self.add_block_as_axiom(&block)?;
            }
            return match report {
                Some(rep) if super::lean_meta::in_file_build() => {
                    super::lean_meta::log_kernel_refusal(self, &view_ref, &rep)?;
                    Err(Ex::abort())
                }
                _ => Err(Ex::error(e)),
            };
        }
        // `elabInductiveViews` compiles the types before their constructions; a `meta` type and its constructors are
        // `meta` (`inductiveSyntaxToView`, `structureSyntaxToView`).
        if cmds.iter().any(|c| c.arg(0).has_atom("meta")) || inherit_meta {
            for k in &block {
                if matches!(k.kind, crate::env::Kind::Induct { .. } | crate::env::Kind::Ctor { .. }) {
                    self.mark_meta(k.name);
                }
            }
        }
        let types: Vec<Name> = block.iter().filter(|c| matches!(c.kind, crate::env::Kind::Induct { .. })).map(|c| c.name).collect();
        // The types were hidden only while they were elaborated; their constructions and the commands after them
        // see them.
        self.m.set_hidden(&[]);
        for (&name, cmd) in users.iter().zip(cmds) {
            if cmd.arg(0).arg(3).has_atom("protected") {
                self.tag_construction(name, &["protected"]);
            }
        }
        // The block's recursors: each type's, then the nested occurrences' auxiliary ones (`rec_<i>`).
        let mut rec_names: Vec<Name> = block.iter().map(|c| c.name).collect();
        let nested = match self.m.env_get(types[0]).map(|c| &c.kind) {
            Some(crate::env::Kind::Induct { nnested, .. }) => *nnested,
            _ => 0,
        };
        for &t in &types {
            rec_names.push(self.m.st().names.str(t, "rec"));
        }
        for i in 1..=nested {
            rec_names.push(self.m.st().names.str(types[0], &format!("rec_{i}")));
        }
        for n in rec_names {
            let added = self.m.env_get(n).cloned().expect("a constant declare_inductive added");
            self.effects.consts.push(added);
        }
        self.compile_published(&types)?;
        let structure = ds[0].kind() == self.k.structure;
        let class_inductive = ds[0].kind() == self.k.class_inductive;
        let class = (structure && ds[0].arg(0).has_atom("class")) || class_inductive;
        let hidden_ctors = block.iter().any(|c| {
            matches!(c.kind, crate::env::Kind::Ctor { induct, .. } if induct == name)
                && self.m.st_ref().names.is_private(c.name)
        });
        let constructions_export = if self.module_file && hidden_ctors && exported == crate::modules::Exported::AsIs {
            crate::modules::Exported::Axiom
        } else {
            exported
        };
        // The constructions run after `mkInductiveDecl` exits the local context of the headers and constructors.
        let constructor_lctx = self.m.lctx();
        self.m.set_lctx(section_lctx);
        let constructions = self.with_ref(&view_ref, |me| {
            me.add_constructions(&types, constructions_export, exported)?;
            if !coinductive && !class {
                me.add_size_of_instances(name, constructions_export, exported)?;
                me.add_ind_pred_below(name, constructions_export)?;
                for &t in &types {
                    me.add_injective_theorems(t)?;
                }
            }
            Ok(())
        });
        self.m.set_lctx(constructor_lctx);
        constructions?;
        let realization_names = block.iter().filter_map(|c| match &c.kind {
            crate::env::Kind::Induct { ctors, .. } => {
                let ctors = if coinductive { &[] } else { ctors.as_slice() };
                Some(std::iter::once(c.name).chain(ctors.iter().copied()))
            }
            _ => None,
        }).flatten();
        self.enable_inductive_realizations(realization_names)?;
        self.set_exporting(command_view);
        if coinductive {
            self.elab_coinductive(cmds, &users, &types, &attrs, exported, section_lctx)?;
            return self.postprocess_inductives(cmds, users, attrs);
        }
        if ds.iter().any(|d| d.kind() != self.k.structure && d.arg(5).nargs() > 0) {
            let block = ds.iter().zip(&names).map(|(d, &name)| {
                let fields = if d.kind() == self.k.structure { Syntax::missing() } else { d.arg(5).arg(0).arg(1) };
                Syntax::node(self.k.null, vec![Syntax::ident(name), fields])
            }).collect();
            let mut fields = Syntax::node(self.k.null, block);
            fields.1 = self.get_ref().synth_info();
            let fields = fields.to_stx();
            // The constructions' entries (their `sizeOf_spec` and `injEq` simp theorems) are in force for the computed
            // fields' definitions, as `mkSizeOfInstances` adds them before `applyComputedFields`.
            self.publish_pending_entries();
            self.lean_builtin_command("Leap.computedFieldsCommand", "computed fields", false, &fields)?;
        }
        let mut projections = Vec::with_capacity(structures.len());
        for (name, state) in &mut structures {
            projections.push(self.with_ref(&view_ref, |me| me.prefinalize_structure(*name, state, &structure_parameters))?);
        }
        // `elabInductiveViewsFinalize` and `elabInductiveViewsPostprocessing`: each type's attributes applied after
        // type checking, the deriving handlers, then the attributes applied after compilation.
        for ((&n, a), d) in names.iter().zip(&attrs).zip(ds) {
            self.decl_attrs = true;
            let applied = self.with_ref(&d.arg(1), |me| me.apply_decl_attrs_at(n, a, false));
            self.decl_attrs = false;
            applied?;
        }
        for ((name, state), projs) in structures.iter().zip(projections) {
            self.enable_inductive_realizations(projs.into_iter())?;
            if state.class {
                // `addParentInstances` in the structure's `finalize`, after the types' locals are gone.
                let lctx = self.m.lctx();
                self.m.set_lctx(command_lctx);
                let added = self.add_parent_instances(*name, state);
                self.m.set_lctx(lctx);
                added?;
                self.publish_pending_entries();
            }
            let mut docs = Vec::new();
            let mut binders = Vec::new();
            for f in &state.view.fields {
                if self.m.env_get(f.decl).is_some() {
                    if f.doc.nargs() > 0 {
                        docs.push(self.inductive_doc(f.decl, f.id.clone(), f.binders.clone(), f.doc.arg(0)));
                    }
                    binders.push((f.decl, &f.id));
                }
            }
            if !docs.is_empty() {
                let docs = Syntax::node(self.k.null, vec![Syntax::ident(*name), Syntax::node(self.k.null, docs)]);
                self.lean_builtin_command("Leap.inductiveDocs", "structure field documentation", false, &docs.to_stx())?;
            }
            for p in state.parents.iter().filter(|p| p.named) {
                binders.push((self.m.st().names.append_scoped(*name, p.field), &p.reference));
            }
            if self.info.enabled {
                self.with_save_info_context(|me| {
                    for (decl, id) in binders {
                        let exporting = me.exporting() && !me.m.st_ref().names.is_private(decl);
                        me.with_exporting(exporting, |me| me.add_decl_binder_info(id, decl, false))?;
                    }
                    Ok(())
                })?;
            }
        }
        self.postprocess_inductives(cmds, users, attrs)
    }

    /// Lean runs deriving through the generated commands, then checks doc comments in
    /// the extended environment, then runs the after-compilation attributes.
    fn postprocess_inductives(&mut self, cmds: &[Syntax], names: Vec<Name>, attrs: Vec<Vec<Syntax>>) -> R<()> {
        let result = (|| {
            self.derive_block(cmds, &names)?;
            let mut docs = Vec::new();
            let mut binders = Vec::new();
            for (cmd, &name) in cmds.iter().zip(&names) {
                let d = cmd.arg(1);
                binders.push(InductiveBinder { name, id: d.arg(1), constructor: false });
                let doc = cmd.arg(0).arg(0);
                if doc.nargs() > 0 {
                    docs.push(self.inductive_doc(name, d.arg(1), d.arg(2).arg(0), doc.arg(0)));
                }
                if d.kind() == self.k.structure {
                    let ctor = d.arg(4).arg(1).arg(0);
                    let doc = ctor.arg(0).arg(0);
                    let id = ctor.arg(1);
                    if id.is_ident() {
                        let n = self.user_ctor_name(name, &id, &ctor.arg(0));
                        if doc.nargs() > 0 {
                            docs.push(self.inductive_doc(n, id.clone(), ctor.arg(2), doc.arg(0)));
                        }
                        Self::collect_ctor_binder(&mut binders, n, id);
                    }
                } else {
                    for ctor in d.arg(4).args() {
                        let leading = ctor.arg(0);
                        let mods = ctor.arg(2);
                        let doc = if leading.nargs() > 0 { leading } else { mods.arg(0) };
                        let id = ctor.arg(3);
                        let n = self.user_ctor_name(name, &id, &mods);
                        if doc.nargs() > 0 {
                            docs.push(self.inductive_doc(n, id.clone(), ctor.arg(4).arg(0), doc.arg(0)));
                        }
                        Self::collect_ctor_binder(&mut binders, n, id);
                    }
                }
            }
            let attributes: Vec<_> = names.into_iter().zip(attrs).collect();
            if self.effects.commands.is_empty() {
                self.finish_inductive(&docs, &attributes, &binders)
            } else {
                self.queue_handler_command(HandlerCommand::FinishInductive { docs, attributes, binders });
                Ok(())
            }
        })();
        result
    }

    fn collect_ctor_binder(binders: &mut Vec<InductiveBinder>, name: Name, id: Syntax) {
        if id.head_pos_canonical().is_some() {
            binders.push(InductiveBinder { name, id, constructor: true });
        }
    }

    fn inductive_doc(&self, name: Name, reference: Syntax, binders: Syntax, doc: Syntax) -> Syntax {
        Syntax::node(self.k.null, vec![Syntax::ident(name), reference, binders, doc])
    }

    fn finish_inductive(&mut self, docs: &[Syntax], attrs: &[(Name, Vec<Syntax>)], binders: &[InductiveBinder]) -> R<()> {
        if !docs.is_empty() {
            let block = Syntax::node(self.k.null, vec![Syntax::ident(attrs[0].0), Syntax::node(self.k.null, docs.to_vec())]);
            self.lean_builtin_command("Leap.inductiveDocs", "inductive documentation", false, &block.to_stx())?;
        }
        for (n, a) in attrs {
            self.decl_attrs = true;
            let applied = self.apply_decl_attrs_at(*n, a, true);
            self.decl_attrs = false;
            applied?;
        }
        self.with_save_info_context(|me| {
            let mut constructors = Vec::new();
            for binder in binders {
                if me.info.enabled {
                    me.add_decl_binder_info(&binder.id, binder.name, false)?;
                }
                if binder.constructor {
                    constructors.push(binder.name);
                }
            }
            me.enable_inductive_realizations(constructors.into_iter())
        })
    }

    fn enable_inductive_realizations(&mut self, names: impl Iterator<Item = Name>) -> R<()> {
        let ids = names.map(|name| {
            self.enable_realizations(name);
            Syntax::ident(name)
        }).collect::<Vec<_>>();
        if !ids.is_empty() && super::lean_meta::in_file_build() {
            let names = Syntax::node(self.k.null, ids);
            self.lean_builtin_command("Leap.enableInductiveRealizations", "inductive realizations", false, &names.to_stx())?;
        }
        Ok(())
    }

    /// Publish a predefinition clique's recursive tags and apply its after-type-checking attributes.
    pub(super) fn apply_predef_group_attrs(&mut self, group: &super::decl::PreDefGroup,
        mut apply: impl FnMut(&mut Self, Name, &[Syntax]) -> R<()>) -> R<()> {
        self.with_unary_reducibility(group.from_unary, |me| {
            me.begin_predef_group(group)?;
            for (name, attrs) in &group.members {
                apply(me, *name, attrs)?;
            }
            Ok(())
        })
    }

    /// Publish `recExt` before a declaration's attributes or realization environment can observe it.
    fn begin_predef_group(&mut self, group: &super::decl::PreDefGroup) -> R<()> {
        if !group.recursive { return Ok(()); }
        for name in group.packed.into_iter().chain(group.members.iter().map(|(n, _)| *n)) {
            let record = crate::record::Record::Tag(crate::record::Tag::Recursive, name);
            self.m.add_entry(&record);
            self.effects.entries.push(record);
        }
        if let Some(packed) = group.packed {
            let attrs: Vec<_> = group.members[0].1.iter().filter(|a| self.attr_inst_name(a) != "implemented_by").cloned().collect();
            self.apply_decl_attrs_at(packed, &attrs, false)?;
        }
        Ok(())
    }

    pub(super) fn finish_predef_realizations(&mut self, actions: &[super::decl::PreDefRealization]) -> R<()> {
        use super::decl::PreDefRealization::{Enable, SaveOptions};
        if actions.is_empty() { return Ok(()); }
        let mut args = Vec::with_capacity(actions.len());
        for action in actions {
            args.push(match *action {
                SaveOptions(n) => Syntax::node(self.k.null, vec![Syntax::ident(n)]),
                Enable(n) => {
                    self.enable_realizations(n);
                    Syntax::ident(n)
                }
            });
        }
        if super::lean_meta::in_file_build() {
            self.lean_builtin_command("Leap.finishPreDefRealizations", "predefinition realizations", false, &Syntax::node(self.k.null, args).to_stx())?;
        }
        Ok(())
    }

    /// `addDecl`'s `addAsAxiom` for an inductive block the kernel refused, against follow-up errors: the axiom for
    /// the block's names (`Declaration.getNames`: each type, its recursor and its constructors).
    fn add_block_as_axiom(&mut self, block: &[crate::env::Const]) -> R<()> {
        let mut names = Vec::new();
        for k in block.iter().filter(|k| matches!(k.kind, crate::env::Kind::Induct { .. })) {
            names.push(k.name);
            names.push(self.m.st().names.str(k.name, "rec"));
            names.extend(block.iter().filter(|c| matches!(&c.kind, crate::env::Kind::Ctor { induct, .. } if *induct == k.name)).map(|c| c.name));
        }
        let limits = crate::kernel::worker::Limits::from_options(self.m.opts());
        let Some(axiom) = self.add_as_axiom(&names, None, &limits) else { return Ok(()) };
        let name = axiom.name;
        self.install_const(axiom, crate::modules::Exported::AsIs)?;
        let added = self.m.env_get(name).cloned().expect("a constant add_const added");
        self.effects.consts.push(added);
        Ok(())
    }

    /// A constant a command derives (`addDecl`), its name's prefixes registered, with the records Lean's
    /// constructions give it: `reducible`, `protected`, `auxRecursor`, `elabAsElim`.
    pub(super) fn add_derived(&mut self, c: crate::env::Const, exported: crate::modules::Exported, tags: &[&str]) -> R<()> {
        let n = c.name;
        // Its `addDecl`, at the current reference.
        let reference = self.get_ref().clone();
        self.warn_if_uses_sorry(&reference, &[&c])?;
        let exported = if let Some(export) = self.private_decl_export(n) {
            export
        } else if self.module_file && exported == crate::modules::Exported::AsIs && matches!(c.kind, crate::env::Kind::Thm { .. }) {
            crate::modules::Exported::Axiom
        } else {
            exported
        };
        self.install_const(c, exported)?;
        self.register_name_prefixes(n)?;
        let added = self.m.env_get(n).cloned().expect("a constant add_const added");
        self.effects.consts.push(added);
        self.tag_construction(n, tags);
        Ok(())
    }

    /// `withOptions (warn.sorry.set · false)`: `f` with `addDecl` not warning about `sorry`.
    fn without_sorry_warning<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let warn = std::mem::replace(&mut self.m.opts_mut().warn_sorry, false);
        let r = f(self);
        self.m.opts_mut().warn_sorry = warn;
        r
    }

    /// Export a structure-generated declaration from the environment in which Lean calls addDecl.
    pub(super) fn add_structure_derived(&mut self, c: crate::env::Const, tags: &[&str]) -> R<()> {
        use crate::modules::Exported;
        let exported = if self.module_file && !self.exporting() { Exported::Axiom } else { Exported::AsIs };
        self.add_derived(c, exported, tags)
    }

    /// The records `tags` of the construction `n`, in force at once as Lean's `modifyEnv` tags it.
    fn tag_construction(&mut self, n: Name, tags: &[&str]) {
        for t in tags {
            let rec = match *t {
                "reducible" => crate::record::Record::Reducibility { name: n, status: "reducible".into(), scope: None },
                "protected" => crate::record::Record::Tag(crate::record::Tag::Protected, n),
                "auxRecursor" => crate::record::Record::Tag(crate::record::Tag::AuxRecursor, n),
                "elabAsElim" => crate::record::Record::Tag(crate::record::Tag::ElabAsElim, n),
                "matcherLike" => crate::record::Record::Tag(crate::record::Tag::MatcherLike, n),
                "ctorElim" => crate::record::Record::Tag(crate::record::Tag::CtorElim, n),
                "completionBlackList" => crate::record::Record::Tag(crate::record::Tag::CompletionBlackList, n),
                _ => unreachable!("a construction's record"),
            };
            self.m.add_entry(&rec);
            self.effects.entries.push(rec);
        }
    }

    /// Lean's `mkAuxConstructions` for the inductive types `types` of a block: for each, `casesOn`, `recOn`,
    /// `ctorIdx`, `ctorElimType`, `ctorElim` and the constructors' `elim`, `noConfusion` and `below`, with their
    /// records; then each one's `brecOn`.
    pub(super) fn add_constructions(
        &mut self, types: &[Name], exported: crate::modules::Exported, index_export: crate::modules::Exported,
    ) -> R<()> {
        let public = !self.m.st_ref().names.is_private(types[0]);
        let has_unit = self.constructions_see(self.m.k().punit, public);
        let prod = self.m.n("Prod");
        let has_prod = self.constructions_see(prod, public);
        for &ind in types {
            self.add_type_constructions(ind, exported, index_export)?;
            if has_unit && has_prod {
                self.add_belows(ind, exported)?;
            }
        }
        if has_unit && has_prod {
            for &ind in types {
                self.add_brec_ons(ind, exported)?;
            }
        }
        Ok(())
    }

    fn add_ctor_idx(&mut self, ind: Name, index_export: crate::modules::Exported) -> R<()> {
        if !self.m.opts().gen_ctor_idx {
            return Ok(());
        }
        let ctor_idx = self.m.st().names.str(ind, "ctorIdx");
        if self.m.find(ctor_idx).is_some() {
            return Ok(());
        }
        if let Some(c) = self.mk_ctor_idx(ind)? {
            let n = c.name;
            let lparams = c.lparams.clone();
            let decl_type = c.ty;
            self.add_derived(c, index_export, &["completionBlackList", "protected"])?;
            if self.marked_meta.contains(&ind) {
                self.mark_meta(n);
            }
            let num_ctors = match self.m.env_get(ind).map(|c| &c.kind) {
                Some(crate::env::Kind::Induct { ctors, .. }) => ctors.len(),
                _ => 0,
            };
            if num_ctors == 1 {
                // A single constructor's `@[macro_inline]`.
                self.set_inline(n, 2);
            } else if !self.is_runtime_builtin_type(ind) {
                let get_obj_tag = self.m.n("getObjTagNat");
                if self.m.find(get_obj_tag).is_some() {
                    let impl_c = self.mk_ctor_idx_impl(ind, &lparams, decl_type)?;
                    let impl_name = impl_c.name;
                    self.add_derived(impl_c, index_export, &["completionBlackList", "protected"])?;
                    if self.marked_meta.contains(&ind) {
                        self.mark_meta(impl_name);
                    }
                    // `InlineAttributeKind.alwaysInline` = 4.
                    self.set_inline(impl_name, 4);
                    self.compile_later(&[impl_name]);
                    self.set_implemented_by(n, impl_name);
                } else {
                    // The implementation is an unsafe constant, which no pack holds; its records are the module's.
                    let impl_name = self.m.st().names.str(n, "_impl");
                    self.tag_construction(impl_name, &["completionBlackList", "protected"]);
                }
            }
            self.compile_later(&[n]);
            // `mkCtorIdx`'s `enableRealizationsForConst`.
            self.enable_realizations(n);
        }
        Ok(())
    }

    /// Lean's `mkCasesOn`: `ind.casesOn`, reducible and an auxiliary recursor, its realizations enabled.
    pub(super) fn add_cases_on(&mut self, ind: Name, exported: crate::modules::Exported) -> R<()> {
        let c = self.mk_cases_on(ind)?;
        let n = c.name;
        self.add_derived(c, exported, &["reducible", "auxRecursor"])?;
        self.enable_realizations(n);
        Ok(())
    }

    fn add_ctor_elims(&mut self, ind: Name, exported: crate::modules::Exported) -> R<()> {
        // `addAndCompile`: each is compiled before its tags (`markAuxRecursor`, `markSparseCasesOn`) make it a
        // `casesOn`-like declaration the compiler leaves alone.
        for c in self.mk_ctor_elims(ind)? {
            let n = c.name;
            let last = self.m.st_ref().names.last_str(n).unwrap_or_default().to_string();
            let tags: &[&str] = match last.as_str() {
                "ctorElimType" => &["reducible", "completionBlackList", "protected"],
                "ctorElim" => &["reducible", "auxRecursor", "completionBlackList", "protected"],
                _ => &["reducible", "elabAsElim", "auxRecursor", "ctorElim", "completionBlackList", "protected"],
            };
            self.add_derived(c, exported, &[])?;
            self.compile_later(&[n]);
            self.lean_meta_compile()?;
            self.tag_construction(n, tags);
        }
        Ok(())
    }

    /// `mkAuxConstructions`' `env.contains n` under `elabInductiveViews`' `withExporting (isExporting := !isPrivateName
    /// declName)`: for a public type of a `module` file, the public environment, without privately imported modules.
    fn constructions_see(&self, n: Name, public: bool) -> bool {
        if self.module_file && public { self.m.contains_public(n) } else { self.m.find(n).is_some() }
    }

    /// The constructions of `add_constructions` for one type `ind`, up to its `noConfusion`.
    fn add_type_constructions(
        &mut self, ind: Name, exported: crate::modules::Exported, index_export: crate::modules::Exported,
    ) -> R<()> {
        let public = !self.m.st_ref().names.is_private(ind);
        let has_unit = self.constructions_see(self.m.k().punit, public);
        let has_eq = self.constructions_see(self.m.k().eq, public);
        let has_heq = self.constructions_see(self.m.k().heq, public);
        let has_nat = self.constructions_see(self.m.k().nat, public);
        if has_unit {
            self.add_cases_on(ind, exported)?;
        }
        let c = self.mk_rec_on(ind)?;
        self.add_derived(c, exported, &["reducible", "protected", "auxRecursor"])?;
        if has_nat {
            self.add_ctor_idx(ind, index_export)?;
            self.add_ctor_elims(ind, index_export)?;
        }
        if !(has_unit && has_eq && has_heq) {
            return Ok(());
        }
        // Lean's `mkNoConfusion`, for a type that eliminates into every universe and is not a proposition.
        let cases_on = self.m.st().names.str(ind, "casesOn");
        let large = self.m.env_get(cases_on).map(|c| c.lparams.len()) > self.m.env_get(ind).map(|c| c.lparams.len());
        // `isPropFormerType`: the type's result sort, a definition in the way unfolded.
        let ty = self.m.env_get(ind).map(|c| c.ty).expect("an inductive type");
        let prop = self.type_former_level(ty)? == Some(crate::level::LevelStore::ZERO);
        let no_conf_enum = self.m.n("noConfusionEnum");
        let ctor_idx = self.m.st().names.str(ind, "ctorIdx");
        if self.is_enum_type(ind) && self.m.find(no_conf_enum).is_some() && self.m.find(ctor_idx).is_some() {
            let (t, c) = self.mk_no_confusion_enum(ind)?;
            self.add_derived(t, exported, &["reducible"])?;
            let n = c.name;
            self.add_derived(c, exported, &["reducible"])?;
            let rec = crate::record::Record::NoConfusion { name: n, arity: 4, shape: crate::record::NoConfusionShape::Sides { lhs: 1, rhs: 2 } };
            self.pend_entry(rec);
        } else if large && !prop {
            let t = self.mk_no_confusion_type(ind)?;
            self.add_derived(t, exported, &["reducible", "completionBlackList", "protected"])?;
            let c = self.mk_no_confusion_const(ind)?;
            let n = c.name;
            self.add_derived(c, exported, &["reducible", "protected"])?;
            let Some(crate::env::Kind::Induct { nparams, nindices, .. }) = self.m.env_get(ind).map(|c| c.kind.clone()) else { unreachable!("an inductive type") };
            let k = nparams + nindices + 1;
            let shape = crate::record::NoConfusionShape::Sides { lhs: (nparams + nindices + 1) as u32, rhs: (2 * nparams + 2 * nindices + 2) as u32 };
            let rec = crate::record::Record::NoConfusion { name: n, arity: (1 + 3 * k) as u32, shape };
            self.pend_entry(rec);
            for (c, arity, fields) in self.mk_no_confusion_ctors(ind)? {
                let n = c.name;
                self.add_derived(c, exported, &["reducible"])?;
                let rec = crate::record::Record::NoConfusion { name: n, arity: arity as u32, shape: crate::record::NoConfusionShape::Fields(fields as u32) };
                self.pend_entry(rec);
            }
        }
        Ok(())
    }

    /// Lean's structure finalization: the projections (`mkProjections`) with their projection records, the
    /// structure's record (`registerStructure`, `setStructureParents`), and a class's (`addClass`).
    fn prefinalize_structure(&mut self, s: Name, state: &mut super::inductive::StructureState, parameters: &super::inductive::StructureParameters) -> R<Vec<Name>> {
        let Some(crate::env::Kind::Induct { ctors, .. }) = self.m.env_get(s).map(|c| c.kind.clone()) else {
            return err("not an inductive type");
        };
        let projs = self.without_sorry_warning(|me| me.mk_projections(s, state))?;
        let ctor = ctors[0];
        let mut ranges = Vec::new();
        for field in state.constructor_fields.iter().filter(|f| f.subobject.is_some()) {
            ranges.push(self.declaration_range_entry(field.projection, &state.view.reference, &field.reference));
        }
        self.add_inductive_ranges(ranges)?;
        // `prefinalize` runs outside `withDeclName`: each projection's `addDecl` forks the command's generator.
        self.fork_command_aux_names(projs.len());
        let mut fields = Vec::new();
        let mut field_names = Vec::new();
        for field in &state.constructor_fields {
            let bi = match field.binder_info {
                crate::expr::BI::Implicit => "implicit",
                crate::expr::BI::StrictImplicit => "strictImplicit",
                crate::expr::BI::Inst => "instImplicit",
                crate::expr::BI::Default => "default",
            };
            fields.push(crate::record::Field {
                auto_param: None, binder_info: bi.into(), default: None, inherited_default: None,
                name: field.name, proj_fn: field.projection, subobject: field.subobject,
            });
            field_names.push(field.name);
        }
        // registerStructure installs the constructor fields before flat constructors, defaults
        // and copied-parent projections are compiled. setStructureParents updates the same entry.
        let descriptor = crate::record::Record::Structure {
            name: s, field_names: field_names.clone(), fields: fields.clone(), parents: Vec::new(), resolution_order: vec![s],
        };
        let record_index = self.effects.entries.len();
        self.m.add_entry(&descriptor);
        self.effects.entries.push(descriptor);
        let parent_names: Vec<_> = state.parents.iter().map(|p| p.structure).collect();
        let super::inductive::ResolutionOrder { names: order, conflicts } =
            self.structure_resolution_order(s, &parent_names, self.m.opts().strict_resolution_order);
        self.with_exporting(!self.m.st_ref().names.is_private(ctor), |me| {
            me.without_sorry_warning(|me| {
                let c = me.mk_flat_ctor(s, state, parameters)?;
                if let crate::env::Kind::Def { value, .. } = c.kind {
                    use super::lean_meta::traces::Part;
                    me.structure_trace(&[Part::Text("created flat constructor:"), Part::Indent(value)])?;
                }
                me.add_structure_derived(c, &[])
            })?;
            me.fork_command_aux_names(1);
            // Lean's `addDefaults`: `S.x._default`, the default value as an abbreviation over the parameters and the
            // fields it uses.
            let lparams = me.m.env_get(s).map(|c| c.lparams.clone()).expect("the structure");
            for default in std::mem::take(&mut state.defaults) {
                let (field, value) = (default.field, default.value);
                let proj = fields.iter().find(|f| f.name == field).map(|f| f.proj_fn).unwrap_or_else(|| me.m.st().names.append_scoped(s, field));
                let name = me.m.st().names.str_scoped(proj, if default.inherited { "_inherited_default" } else { "_default" });
                use super::lean_meta::traces::Part;
                me.structure_trace(&[Part::Text("default value after abstraction:"), Part::Indent(value)])?;
                let ty = me.m.infer(value)?;
                let ty = me.m.instantiate_mvars(ty);
                let unsafe_ = me.mentions_unsafe(ty) || me.mentions_unsafe(value);
                let c = crate::env::Const { name, lparams: lparams.clone(), ty, kind: crate::env::Kind::Def { value, hints: crate::env::Hints::Abbrev, all: crate::env::Block::Alone, partial: false }, unsafe_ };
                me.add_structure_derived(c, &[])?;
                me.fork_command_aux_names(1);
            }
            Ok(())
        })?;
        // `getDefaultFnForField?` and the rest look for the functions by their names.
        for field in &mut fields {
            field.default = self.field_default_fn(s, field.name, "_default");
            field.inherited_default = if field.default.is_some() { None } else { self.field_default_fn(s, field.name, "_inherited_default") };
            field.auto_param = self.field_default_fn(s, field.name, "_autoParam");
        }
        let mut parents = Vec::new();
        for p in &state.parents {
            let proj = self.m.st().names.append_scoped(s, p.field);
            if let Some(terms) = p.copied {
                self.without_sorry_warning(|me| me.add_copied_parent_projection(s, proj, p.structure, terms, &projs, &order[1..], state.class))?;
                let range = self.declaration_range_entry(proj, &state.view.reference, &p.reference);
                self.add_inductive_ranges(vec![range])?;
                self.fork_command_aux_names(1);
            }
            parents.push(crate::record::Parent { proj_fn: proj, struct_name: p.structure, subobject: p.copied.is_none() });
        }
        // `registerStructure` takes effect at once: the `deriving` clause's handlers see the structure.
        if self.m.opts().trace_resolution_order {
            use super::lean_meta::traces::Part;
            self.with_ref(&state.view.reference, |me| me.capture_trace("Elab.structure.resolutionOrder",
                &[Part::Text("computed resolution order: "), Part::Names(&order)]))?;
        }
        let diagnostic = if !conflicts.is_empty() {
            let names = |xs: &[Name]| Syntax::node(self.k.null, xs.iter().copied().map(Syntax::ident).collect());
            let conflicts = conflicts.into_iter().map(|(bad, before)| {
                Syntax::node(self.k.null, vec![Syntax::ident(bad), names(&before)])
            }).collect();
            Some(Stx::of_syntax(&Syntax::node(self.k.null, vec![
                state.view.reference.clone(), names(&parent_names), Syntax::node(self.k.null, conflicts),
            ])))
        } else { None };
        let rec = crate::record::Record::Structure { name: s, field_names, fields, parents, resolution_order: order };
        self.m.add_entry(&rec);
        self.effects.entries[record_index] = rec;
        if let Some(stx) = diagnostic {
            self.lean_builtin_command("Leap.reportResolutionOrder", "structure resolution order", false, &stx)?;
        }
        Ok(projs)
    }

    /// The class `s`'s parents that are classes (Lean's `addParentInstances`, after its subobject projections to
    /// classes are made instance-reducible): those not an ancestor of another such parent, their projections global
    /// instances of default priority.
    fn add_parent_instances(&mut self, s: Name, state: &super::inductive::StructureState) -> R<()> {
        for field in &state.constructor_fields {
            if field.subobject.is_some_and(|p| self.m.info().classes.contains_key(&p)) {
                self.set_instance_reducible(field.projection);
            }
        }
        self.publish_pending_entries();
        let class_parents: Vec<_> = state.parents.iter().filter(|p| self.m.info().classes.contains_key(&p.structure)).collect();
        let ancestors: rustc_hash::FxHashSet<_> = class_parents.iter().flat_map(|p| {
            self.m.info().structures.at(&p.structure).resolution_order.iter().skip(1).copied().collect::<Vec<_>>()
        }).collect();
        for parent in class_parents {
            if !ancestors.contains(&parent.structure) {
                let projection = self.m.st().names.append_scoped(s, parent.field);
                self.register_instance(projection, super::instances::AttrKind::Global, 1000)?;
            }
        }
        Ok(())
    }

    /// Lean's `coe` attribute (`registerCoercion`): `decl` a coercion of its first explicit argument, global only.
    fn coe_attr(&mut self, decl: Name, local: bool) -> R<()> {
        if local {
            return err("attribute `coe` must be global");
        }
        let Some(c) = self.m.find(decl).cloned() else { return err("unknown declaration") };
        let saved = self.m.lctx();
        let (xs, _) = self.m.forall_telescope_reducing(c.ty)?;
        let coercee = xs.iter().position(|&x| self.m.fdecl(self.m.fvar_id(x)).bi == crate::expr::BI::Default);
        self.m.set_lctx(saved);
        let Some(coercee) = coercee else {
            return err(format!("{} has no explicit arguments", self.m.st_ref().names.display(decl)));
        };
        let rec = crate::record::Record::Coe { name: decl, ty: "coe".into(), num_args: coercee as u32 + 1, coercee: coercee as u32, scope: None };
        self.pend_entry(rec);
        Ok(())
    }

    /// The record of the matcher `n` (`Match.Extension`'s entry).
    pub(crate) fn matcher_record(&self, n: Name, mi: &crate::info::MatcherInfo) -> crate::record::Record {
        crate::record::Record::Matcher {
            name: n,
            num_params: mi.num_params,
            num_discrs: mi.num_discrs,
            alt_num_params: mi.alt_num_params.clone(),
            alt_infos: mi.alt_infos.iter().map(|a| crate::record::AltInfo { has_unit_thunk: a.has_unit_thunk, num_fields: a.num_fields, num_overlaps: a.num_overlaps }).collect(),
            u_elim_pos: mi.uelim_pos,
            discr_infos: mi.discr_hnames.clone(),
            overlaps: mi.overlaps.clone(),
        }
    }

    /// Lean's `checkOutParam` and `computeOutLevelParams` for the class `c`: the positions of its type's binders that
    /// are out-parameters (`outParam T`, or an instance argument depending on one), and those of its universe
    /// parameters that appear in no other binder's type.
    fn out_params(&mut self, k: &crate::env::Const) -> R<(Vec<u32>, Vec<u32>)> {
        let out_param = self.m.n("outParam");
        let mut t = k.ty;
        let (mut outs, mut others) = (Vec::new(), Vec::new());
        let mut i = 0u32;
        while let crate::expr::E::Pi(_, bi, d, b) = self.m.st_ref().get(t) {
            let (h, args) = self.m.st_ref().app_args(d);
            let is_out = args.len() == 1 && self.m.st_ref().is_const_of(h, out_param);
            // An earlier out-parameter `j` is the loose bound variable `i - 1 - j` of the binder's type.
            let depends = outs.iter().any(|&j: &u32| self.m.st_ref().has_loose_bvar(d, i - 1 - j));
            if is_out || (depends && bi == crate::expr::BI::Inst) {
                outs.push(i);
            } else if depends {
                return err(format!("invalid class, parameter #{} depends on `outParam`, but it is not an `outParam`", i + 1));
            } else {
                self.collect_lparams_pub(d, &mut others);
            }
            i += 1;
            t = b;
        }
        let out_levels = k.lparams.iter().enumerate().filter(|(_, l)| !others.contains(l)).map(|(j, _)| j as u32).collect();
        Ok((outs, out_levels))
    }

    /// Elaborate each attribute in private visibility and retain the well-formed instances.
    pub(super) fn elab_attr_instances(&mut self, attrs: &[Syntax]) -> R<Vec<Syntax>> {
        let mut instances = Vec::new();
        for inst in attrs.iter().filter(|a| a.atom_val().is_none()) {
            match self.with_ref(inst, |me| me.elab_attr_instance(inst)) {
                Ok(instance) => instances.push(instance),
                Err(ex) => self.log_exception(ex)?,
            }
        }
        Ok(instances)
    }

    fn elab_attr_instance(&mut self, inst: &Syntax) -> R<Syntax> {
        self.with_exporting(false, |me| {
            if inst.arg(0).has_atom("scoped") && me.scope.ns.is_anon() {
                return err("Scoped attributes must be used inside namespaces");
            }
            let original = inst.arg(1);
            let attr = me.expand_attr_macros(&original, 0)?;
            let Some(name) = me.attr_syntax_name(&attr) else {
                return me.with_ref(&attr, |_| err("Unknown attribute"));
            };
            let instance = if std::sync::Arc::ptr_eq(&attr.0, &original.0) {
                inst.clone()
            } else {
                inst.set_arg(1, attr)
            };
            if me.in_file {
                me.check_attribute_use(name)?;
            }
            me.record_attribute_use(name)?;
            Ok(instance)
        })
    }

    /// `expandMacros` leaves the macro choices inside a `by` block to the tactic elaborator.
    fn expand_attr_macros(&mut self, stx: &Syntax, depth: u32) -> R<Syntax> {
        let crate::syntax::Node::Node(kind, args) = &*stx.0 else { return Ok(stx.clone()) };
        if *kind == self.k.by_tactic {
            return Ok(stx.clone());
        }
        let limit = self.m.opts().max_rec_depth;
        if limit != 0 && depth >= limit {
            return err("maximum recursion depth has been reached");
        }
        if let Some(expanded) = self.lean_meta_expand_macro(stx) {
            return self.expand_attr_macros(&expanded?, depth + 1);
        }
        let expanded = args.iter().map(|a| self.expand_attr_macros(a, depth + 1)).collect::<R<Vec<_>>>()?;
        if args.iter().zip(&expanded).all(|(a, b)| std::sync::Arc::ptr_eq(&a.0, &b.0)) {
            Ok(stx.clone())
        } else {
            Ok(Syntax::with_info(crate::syntax::Node::Node(*kind, expanded), stx.1))
        }
    }

    fn attr_syntax_name(&mut self, attr: &Syntax) -> Option<Name> {
        let kind = attr.kind_in(&mut self.m.st().names);
        if kind == self.m.n("Lean.Parser.Attr.simple") {
            let n = attr.arg(0).ident_name().unwrap_or(Name::ANON);
            return Some(self.m.st().names.erase_macro_scopes(n));
        }
        let names = &mut self.m.st().names;
        match names.part(kind) {
            crate::name::Part::Str(s) => Some(names.mk(Name::ANON, crate::name::Part::Str(s))),
            _ => None,
        }
    }

    pub(super) fn attr_inst_name(&mut self, inst: &Syntax) -> String {
        let name = self.attr_syntax_name(&inst.arg(1)).unwrap_or(Name::ANON);
        self.m.st_ref().names.display(name)
    }

    /// Whether Lean applies the attribute `inst` after compilation (its `applicationTime`): of the builtin ones,
    /// simp, simprocs, grind's, `elab_as_elim` and documentation's; any other as Lean's registry has it.
    pub(super) fn attr_after_compilation(&mut self, inst: &Syntax) -> bool {
        let name = self.attr_inst_name(inst);
        if matches!(name.as_str(), "simp" | "simproc" | "elab_as_elim" | "inherit_doc" | "builtin_doc"
            | "grind" | "grind!" | "grind?" | "grind!?" | "lia" | "lia!" | "lia?" | "lia!?")
        {
            return true;
        }
        // Otherwise the attribute's own application time (`AttributeImpl.applicationTime`): a dependency's simp set or
        // grind attribute (`register_grind_attr`) is applied after compilation.
        let n = self.m.n(&name);
        self.lean_attr_time(n) == super::lean_meta::AttrTime::AfterCompilation
    }

    /// Install a declaration after taking back any installation from a sibling environment, recording, as Lean's
    /// `addDecl` logs its kernel error in its own context, where it was added and whether its command suppresses its
    /// errors: where its kernel refusal is reported, and whether it is.
    pub(super) fn install_const(&mut self, c: crate::env::Const, exported: crate::modules::Exported) -> R<()> {
        let limit = crate::kernel::worker::Limits::from_options(self.m.opts()).check_limit();
        self.install_const_with_limit(c, exported, limit)
    }

    pub(super) fn install_const_with_limit(
        &mut self, c: crate::env::Const, exported: crate::modules::Exported, limits: crate::kernel::worker::CheckLimit,
    ) -> R<()> {
        self.note_added(c.name);
        self.supersede_hidden_names(&[c.name])?;
        if self.m.sees_name(c.name) && !self.m.branch_hides(c.name) {
            return err(format!("(kernel) constant has already been declared '{}'", self.m.st_ref().names.display(c.name)));
        }
        // A deferred kernel check belongs to this declaration's scope, even after a
        // local option has expired or a branch has restored another installation.
        let name = c.name;
        self.m.add_const(c, exported);
        self.m.limit_pending_declarations(&[name], limits.heartbeats, limits.max_rec_depth);
        Ok(())
    }

    pub(super) fn install_const_held_with_limit(
        &mut self, c: crate::env::Const, exported: crate::modules::Exported,
        limits: crate::kernel::worker::CheckLimit, replacement: crate::env::Const,
    ) -> R<()> {
        self.note_added(c.name);
        self.supersede_hidden_names(&[c.name])?;
        if self.m.sees_name(c.name) && !self.m.branch_hides(c.name) {
            return err(format!("(kernel) constant has already been declared '{}'", self.m.st_ref().names.display(c.name)));
        }
        let name = c.name;
        self.m.add_const_held(c, exported, replacement);
        self.m.limit_pending_declarations(&[name], limits.heartbeats, limits.max_rec_depth);
        Ok(())
    }

    pub(super) fn apply_aux_limit(&mut self, name: Name, limit: Option<crate::kernel::worker::CheckLimit>) {
        if let Some(limit) = limit {
            self.m.limit_pending_declarations(&[name], limit.heartbeats, limit.max_rec_depth);
        }
    }

    /// Commit a declaration or a pending auxiliary in dependency order. A realization queued with
    /// local auxiliaries has the same import and namespace behavior as one published immediately.
    pub(super) fn publish_decl(
        &mut self, mut c: crate::env::Const, exported: crate::modules::Exported,
        replacement: Option<crate::env::Const>, limit: Option<crate::kernel::worker::CheckLimit>,
    ) -> R<()> {
        let name = c.name;
        let branch = self.branch_decls.remove(&name);
        let mut preliminary = None;
        let refusal = if let Some(axiom) = &replacement {
            let val = self.m.const_value(&c);
            let st = self.m.st_ref();
            if std::iter::once(c.ty).chain(val).any(|e| st.ex.has_any_mvar(e) || st.has_fvar(e)) {
                preliminary = Some(self.preliminary_decl_info(&c)?);
                c = axiom.clone();
            }
            None
        } else if let Some((message, info)) = self.native_decl_term_refusal(&c)? {
            let (preliminary, fallback, replacement) = self.provisional_malformed_const(&c);
            c = preliminary;
            Some((message, info, fallback, replacement))
        } else { None };
        if self.branch_realized.contains(&name) {
            self.publish_realized_const(c, exported)?;
            self.apply_aux_limit(name, limit);
        } else {
            let limit = limit.unwrap_or_else(|| crate::kernel::worker::Limits::from_options(self.m.opts()).check_limit());
            self.install_const_with_limit(c, exported, limit)?;
            let added = self.m.env_get(name).cloned().expect("a constant add_const added");
            self.effects.consts.push(added);
        }
        if !branch {
            self.register_name_prefixes(name)?;
        }
        if let Some(axiom) = replacement {
            self.keep_refused_kernel_form(axiom);
            if let Some(info) = preliminary {
                self.retain_preliminary_decl(name, info, exported)?;
            }
        }
        if let Some((message, info, fallback, replacement)) = refusal {
            self.retain_preliminary_decl(name, info, exported)?;
            if self.in_example {
                if !self.suppressed_decls.contains(&name) {
                    let reference = self.decl_refs.get(&name).cloned().unwrap_or_else(|| self.get_ref().clone());
                    let log = |me: &mut Self| {
                        me.log_at(&reference, super::log::Severity::Error, format!("(kernel) {message}").into())
                    };
                    if self.m.opts().elab_async {
                        self.in_task_log(log)?;
                    } else {
                        log(self)?;
                    }
                }
            } else {
                self.m.kernel_refuse(name, message, fallback, replacement);
            }
        }
        Ok(())
    }

    /// Commit auxiliary declarations created by a realization when they do not depend on earlier
    /// uncommitted auxiliaries of an enclosing declaration, as Lean's `realizeConst` publishes them
    /// immediately into the environment.
    pub(in crate::elab) fn commit_realization_aux(&mut self, start: &super::RealizationStart) -> R<()> {
        if !self.in_file || self.aux_decls.len() <= start.aux_decls {
            return Ok(());
        }
        if start.aux_decls > 0 {
            let outer: Vec<Name> = self.aux_decls.iter().take(start.aux_decls).map(|d| d.name).collect();
            if self.aux_decls.iter().skip(start.aux_decls).any(|d| {
                self.mentions_any(d.ty, &outer) || self.mentions_any(d.value, &outer)
            }) {
                return Ok(());
            }
        }
        let made: Vec<super::decl::AuxDecl> = self.aux_decls.drain_from(start.aux_decls).collect();
        self.commit_aux_info_since(start.aux_registrations);
        for a in made {
            let (ty, value) = (
                crate::env::strip_unexported_mdata(self.m.st(), a.ty),
                crate::env::strip_unexported_mdata(self.m.st(), a.value),
            );
            let kind = a.const_kind(value);
            let name = a.name;
            self.branch_decls.insert(name);
            self.note_realized(name);
            let c = crate::env::Const { name, lparams: a.lparams, ty, kind, unsafe_: a.unsafe_ };
            self.publish_decl(c, a.exported, a.kernel_replacement.map(|axiom| *axiom), a.check_limit)?;
        }
        Ok(())
    }

    /// The auxiliary declarations made since `before` on behalf of Lean code that runs outside a declaration's
    /// elaboration (an attribute after `addDecl`, a Lean command): the module's constants at once, as Lean's
    /// `addDecl` of an auxiliary lemma or matcher puts them in the environment when it makes them.
    pub(super) fn commit_aux_since(&mut self, before: usize) -> R<()> {
        if self.aux_decls.len() <= before {
            return Ok(());
        }
        let made: Vec<super::decl::AuxDecl> = self.aux_decls.drain_from(before).collect();
        self.commit_aux_info();
        for a in made {
            let (ty, value) = (crate::env::strip_unexported_mdata(self.m.st(), a.ty), crate::env::strip_unexported_mdata(self.m.st(), a.value));
            let kind = a.const_kind(value);
            let name = a.name;
            let c = crate::env::Const { name, lparams: a.lparams, ty, kind, unsafe_: a.unsafe_ };
            self.publish_decl(c, a.exported, a.kernel_replacement.map(|axiom| *axiom), a.check_limit)?;
        }
        Ok(())
    }

    /// Lean's `applyAttributesAt` for one application time: the attributes of `attrs` applied after compilation
    /// when `after_compilation`, else those applied after type checking, in order.
    pub(super) fn apply_decl_attrs_at(&mut self, decl: Name, attrs: &[Syntax], after_compilation: bool) -> R<()> {
        // `applyAttributesCore` under `withoutCheckDeprecated` (when deprecated) and `withDeclName`.
        self.with_deprecation_attrs(attrs, |me| me.with_aux_name_base(decl, |me| {
            for a in attrs {
                if me.attr_after_compilation(a) == after_compilation {
                    if after_compilation {
                        me.defer_attribute(decl, a);
                        continue;
                    }
                    let before = me.aux_decls.len();
                    me.apply_attr(decl, a)?;
                    me.commit_aux_since(before)?;
                    if me.decl_attrs {
                        me.publish_pending_entries();
                    }
                }
            }
            Ok(())
        }))
    }

    /// Lean's attribute application in a file: `inst`, an `attrInstance`, applied to the constant `decl`, its
    /// elaboration data records queued for the end of the command. Code generation hints leave no record;
    /// reducibility is a record when global or scoped and a local entry when `local`; an attribute without a record
    /// kind (`implemented_by`, `extern`, …) is an error naming it.
    pub(super) fn apply_attr(&mut self, decl: Name, inst: &Syntax) -> R<()> {
        // `applyAttributesCore` runs each handler in the visibility of its signature.
        let public = !inst.arg(0).has_atom("local") && !self.m.st_ref().names.is_private(decl);
        self.with_exporting(public, |me| me.with_ref(&inst.arg(1), |me| {
            match me.apply_attr_core(decl, inst) {
                Ok(()) => Ok(()),
                Err(ex) => me.log_exception(ex),
            }
        }))
    }

    fn apply_attr_core(&mut self, decl: Name, inst: &Syntax) -> R<()> {
        let local = inst.arg(0).has_atom("local") || inst.arg(0).has_atom("scoped");
        let name = self.attr_inst_name(inst);
        let (red, status) = match name.as_str() {
            // Code generation hints, which no record carries: the compiler's, in a file build.
            "inline" | "noinline" | "macro_inline" | "inline_if_reduce" | "always_inline" => {
                let kind = ["inline", "noinline", "macro_inline", "inline_if_reduce", "always_inline"].iter().position(|k| *k == name).expect("an inline kind");
                return self.inline_attr(decl, inst, &name, kind as u8);
            }
            "specialize" | "nospecialize" | "never_extract" | "csimp" | "extern" => {
                if name == "extern" {
                    self.extern_decls.insert(decl);
                }
                return if super::lean_meta::in_file_build() { self.other_attr(decl, inst, &name) } else { Ok(()) };
            }
            "inherit_doc" => return if super::lean_meta::in_file_build() {
                self.lean_attribute(decl, inst, &name)
            } else { Ok(()) },
            "deprecated" => return if super::lean_meta::in_file_build() {
                self.lean_attribute(decl, inst, &name)
            } else { Ok(()) },
            "deprecated_arg" => {
                if !super::lean_meta::in_file_build() {
                    return Ok(());
                }
                // Lean's handler, its `deprecatedArgExt` entry the module's record.
                let before = self.deprecated_args_of(decl)?;
                self.forget_deprecated_args(decl);
                self.lean_attribute(decl, inst, &name)?;
                for (old_arg, new_arg) in self.deprecated_args_of(decl)? {
                    if !before.contains(&(old_arg, new_arg)) {
                        self.pend_entry(crate::record::Record::DeprecatedArg { name: decl, old_arg, new_arg });
                    }
                }
                return Ok(());
            }
            "expose" | "no_expose" => {
                return err(format!("Cannot add attribute `[{name}]`: This attribute can only be added when declaring a `def`"));
            }
            "init" | "builtin_init" => return self.apply_init_attr(decl, inst, &name),
            "method_specs" => return self.method_specs_attr(decl),
            "reducible" => (crate::info::Red::Reducible, "reducible"),
            "irreducible" => (crate::info::Red::Irreducible, "irreducible"),
            "semireducible" => (crate::info::Red::Semireducible, "semireducible"),
            "instance_reducible" => (crate::info::Red::InstanceReducible, "instanceReducible"),
            "implicit_reducible" => (crate::info::Red::ImplicitReducible, "implicitReducible"),
            "instance" => return self.instance_attr(decl, inst),
            "default_instance" => return self.default_instance_attr(decl, inst),
            "simp" => return self.simp_attr(decl, inst),
            "defeq" => return self.defeq_attr(decl),
            "backward_defeq" => return self.backward_defeq_attr(decl),
            "coe" => return self.coe_attr(decl, local),
            "coe_decl" => {
                self.ensure_attr_no_args(&inst.arg(1))?;
                super::instances::AttrKind::of(&inst.arg(0)).require_global(&name)?;
                if self.m.module_of(decl).is_some() {
                    return self.throw_msg(crate::md![
                        "Cannot add attribute `[coe_decl]` to declaration `",
                        crate::meta::msg_data::MsgData::ConstName(decl), "` because it is in an imported module",
                    ]);
                }
                let rec = crate::record::Record::Tag(crate::record::Tag::CoeDecl, decl);
                self.m.add_entry(&rec);
                self.effects.entries.push(rec);
                return Ok(());
            }
            "class" => {
                self.ensure_attr_no_args(&inst.arg(1))?;
                super::instances::AttrKind::of(&inst.arg(0)).require_global("class")?;
                return self.add_class_record(decl);
            }
            "univ_out_params" => {
                super::instances::AttrKind::of(&inst.arg(0)).require_global("univ_out_params")?;
                return self.set_class_out_levels(decl, &inst.arg(1).arg(1));
            }
            "gen_constructor_elims" => {
                if local {
                    return err("attribute `gen_constructor_elims` must be global");
                }
                let exported = if self.module_file && self.m.st_ref().names.is_private(decl) {
                    crate::modules::Exported::Absent
                } else {
                    crate::modules::Exported::AsIs
                };
                self.add_ctor_idx(decl, exported)?;
                self.add_ctor_elims(decl, exported)?;
                return Ok(());
            }
            // Lean's `elabAsElim` tag attribute.
            "elab_as_elim" => {
                self.ensure_attr_no_args(&inst.arg(1))?;
                super::instances::AttrKind::of(&inst.arg(0)).require_global(&name)?;
                if self.m.module_of(decl).is_some() {
                    return self.throw_msg(crate::md![
                        "Cannot add attribute `[elab_as_elim]` to declaration `",
                        crate::meta::msg_data::MsgData::ConstName(decl), "` because it is in an imported module",
                    ]);
                }
                self.validate_elab_as_elim(decl)?;
                let rec = crate::record::Record::Tag(crate::record::Tag::ElabAsElim, decl);
                self.pend_entry(rec);
                return Ok(());
            }
            "ext" => return self.ext_attr(decl, inst),
            "mkIff" => return self.mk_iff_attr(decl, inst),
            "nolint" => return self.nolint_attr(decl, inst),
            "blueprint" if inst.arg(1).kind() == self.m.n("Architect.blueprint") => return self.blueprint_attr(decl, inst),
            "induction_eliminator" | "cases_eliminator" => {
                self.ensure_attr_no_args(&inst.arg(1))?;
                return self.in_empty_lctx(|me| me.custom_eliminator_attr(decl, inst, name == "induction_eliminator"));
            }
            "partial_fixpoint_monotone" => return self.monotone_attr(decl, inst),
            "norm_cast" => return self.norm_cast_attr(decl, inst),
            "grind" | "grind!" | "grind?" | "grind!?" | "lia" | "lia!" | "lia?" | "lia!?" => return self.grind_attr(decl, inst, &name),
            _ if !name.starts_with("builtin_") && name.ends_with("_parser") => {
                let cat_str = &name[..name.len() - "_parser".len()];
                let cat = self.m.n(cat_str);
                if self.parser_view.as_ref().is_some_and(|v| v.scope.cats.contains_key(&cat)) {
                    let kind = if inst.arg(0).has_atom("local") {
                        crate::parse::module::Kind::Local
                    } else if inst.arg(0).has_atom("scoped") {
                        crate::parse::module::Kind::Scoped(self.scope.ns)
                    } else {
                        crate::parse::module::Kind::Global
                    };
                    let attr = inst.arg(1);
                    let prio = if attr.arg(1).nargs() > 0 { self.priority(&attr.arg(1).arg(0))? } else { 1000 };
                    let entry = crate::parse::state::Entry::Parser { cat, decl, prio };
                    self.lean_meta_parser_entries(&[(entry.clone(), kind)])?;
                    let layer = self.m.local_entry_layer();
                    self.effects.parser.push(ParserEffect::Register(entry, kind, layer));
                    return Ok(());
                }
                return self.other_attr(decl, inst, &name);
            }
            _ => return self.other_attr(decl, inst, &name),
        };
        use super::instances::AttrKind;
        self.ensure_attr_no_args(&inst.arg(1))?;
        let kind = AttrKind::of(&inst.arg(0));
        self.validate_reducibility_attr(decl, red, kind, &name)?;
        let scope = (kind == AttrKind::Scoped).then_some(self.scope.ns);
        let rec = crate::record::Record::Reducibility { name: decl, status: status.into(), scope };
        if kind == AttrKind::Local {
            self.lean_meta_local_entry(&rec, "Leap.addLocalReducibilityEntry")?;
            self.scope_reducibility(decl, red);
        } else {
            // In force at once (`setReducibilityStatus`), for the attributes after it.
            self.m.add_entry(&rec);
            self.effects.entries.push(rec);
        }
        Ok(())
    }

    /// Batteries' `nolint`: the linters that are not to report the declaration, each one the environment has.  `#lint`
    /// alone reads it.
    fn nolint_attr(&mut self, decl: Name, inst: &Syntax) -> R<()> {
        if super::instances::AttrKind::of(&inst.arg(0)) != super::instances::AttrKind::Global || self.m.module_of(decl).is_some() {
            return Err(super::lean_meta::unsupported("a use of the attribute `nolint`"));
        }
        self.builtin_known(inst.arg(1).kind(), || "the attribute `nolint`".into())?;
        let linters = inst.arg(1).arg(1);
        for i in 0..linters.nargs() {
            let linter = linters.arg(i).ident_name().unwrap_or(Name::ANON);
            let linter = self.m.st_ref().names.display(linter);
            // Lean asks its table of linters, which the declarations tagged `env_linter` are in: Batteries' are known here.
            const LINTERS: &[&str] = &[
                "unusedArguments", "docBlame", "docBlameThm", "checkType", "synTaut", "unusedHavesSuffices", "explicitVarsOfIff",
                "simpNF", "simpComm", "impossibleInstance", "nonClassInstance",
            ];
            let declared = self.m.n(&format!("Batteries.Tactic.Lint.{linter}"));
            if !LINTERS.contains(&linter.as_str()) || !self.m.contains(declared) {
                return Err(super::lean_meta::unsupported(format!("the attribute `nolint {linter}`")));
            }
        }
        Ok(())
    }

    /// LeanArchitect's `blueprint`: what a document says of the declaration, kept in a table of the library's own that
    /// no elaboration reads.  Constants among its arguments are resolved, which can fail: they stay with the host.
    fn blueprint_attr(&mut self, decl: Name, inst: &Syntax) -> R<()> {
        fn has_kind(stx: &Syntax, kinds: &[Name]) -> bool {
            kinds.contains(&stx.kind()) || (0..stx.nargs()).any(|i| has_kind(&stx.arg(i), kinds))
        }
        let global = super::instances::AttrKind::of(&inst.arg(0)) == super::instances::AttrKind::Global;
        let uses = [self.m.n("Architect.blueprintUsesOption"), self.m.n("Architect.blueprintProofUsesOption")];
        if !global || self.m.module_of(decl).is_some() || has_kind(&inst.arg(1), &uses) {
            return Err(super::lean_meta::unsupported("a use of the attribute `blueprint`"));
        }
        Ok(())
    }

    /// Lean's `Attribute.Builtin.ensureNoArgs`.
    fn ensure_attr_no_args(&mut self, attr: &Syntax) -> R<()> {
        if attr.is_missing() || attr.kind() == self.m.n("Lean.Parser.Attr.class")
            || (attr.kind() == self.m.n("Lean.Parser.Attr.simple") && attr.arg(1).nargs() == 0 && attr.arg(2).nargs() == 0)
        {
            Ok(())
        } else {
            self.with_ref(attr, |_| err("Unexpected attribute argument: This attribute takes no arguments"))
        }
    }

    /// Validate an inline enum attribute in the same declaration view as Lean's compiler.
    fn inline_attr(&mut self, decl: Name, inst: &Syntax, name: &str, kind: u8) -> R<()> {
        use crate::env::{Block, Kind};
        use crate::meta::msg_data::MsgData;
        use super::instances::AttrKind;
        self.ensure_attr_no_args(&inst.arg(1))?;
        AttrKind::of(&inst.arg(0)).require_global(name)?;
        if self.m.module_of(decl).is_some() {
            return self.throw_msg(crate::md![
                format!("Cannot add attribute `[{name}]` to declaration `"), MsgData::ConstName(decl),
                "` because it is in an imported module",
            ]);
        }

        if name == "macro_inline" {
            let Some(c) = self.m.find(decl).filter(|c| matches!(c.kind, Kind::Def { .. } | Kind::Opaque { .. })) else {
                return self.throw_msg(crate::md![
                    "invalid `[macro_inline]` attribute, `", MsgData::ConstName(decl), "` must be an exposed definition",
                ]);
            };
            if !matches!(c.kind, Kind::Def { all: Block::Alone, partial: false, .. }) || self.is_recursive_definition(decl) {
                return self.throw_msg(crate::md![
                    "Cannot add `[macro_inline]` attribute to `", MsgData::ConstName(decl),
                    "`: This attribute does not support this kind of declaration; only non-recursive definitions are supported",
                ]);
            }
        } else {
            self.with_exporting(false, |me| {
                let prefix = format!("Cannot add attribute `[{name}]`: ");
                match me.m.find(decl).map(|c| &c.kind) {
                    Some(Kind::Def { .. } | Kind::Opaque { .. }) => Ok(()),
                    Some(_) => me.throw_msg(crate::md![prefix, "Declaration `", MsgData::Name(decl), "` is not a definition"]),
                    None => me.throw_msg(crate::md![prefix, "Unknown declaration `", MsgData::Name(decl), "`"]),
                }
            })?;
        }
        self.set_inline_attr(decl, kind);
        Ok(())
    }

    /// Lean's `registerNamePrefixes` (in `addDecl`): the proper prefixes of a declared name, as a user name, are
    /// namespaces, unless its last component starts with `_`; only prefixes made of strings count.
    pub(super) fn register_name_prefixes(&mut self, name: Name) -> R<()> {
        let user = self.private_to_user(name);
        let internal = self.m.st_ref().names.last_str(user).is_none_or(|s| s.starts_with('_'));
        if internal {
            return Ok(());
        }
        let mut p = self.m.st().names.prefix(user);
        while p != Name::ANON && self.m.st().names.parts(p).iter().all(|c| matches!(c, crate::name::Part::Str(_))) {
            self.register_namespace(p)?;
            p = self.m.st().names.prefix(p);
        }
        Ok(())
    }

    /// The namespaces this command registered for `name` alone, which its environment dropped: they go with it, unless
    /// a constant the command keeps has them.
    pub(super) fn unregister_name_prefixes(&mut self, name: Name) {
        let user = self.private_to_user(name);
        let mut p = self.m.st().names.prefix(user);
        while p != Name::ANON {
            if self.new_namespaces.contains(&p) {
                let kept: Vec<Name> = self.effects.consts.iter().map(|c| c.name).chain(self.aux_decls.iter().map(|a| a.name)).collect();
                let needed = kept.into_iter().any(|c| {
                    let u = self.private_to_user(c);
                    self.m.st_ref().names.is_prefix_of(p, u) && u != p
                });
                if !needed {
                    self.new_namespaces.retain(|&n| n != p);
                    self.file_namespaces.remove(&p);
                }
            }
            p = self.m.st().names.prefix(p);
        }
    }

    /// Register an inductive type or axiom as a class before subsequent attributes inspect it.
    fn add_class_record(&mut self, name: Name) -> R<()> {
        let display = self.m.st_ref().names.display(name);
        if self.m.info().classes.contains_key(&name) {
            return err(format!("class has already been declared '{display}'"));
        }
        let Some(decl) = self.m.find(name).cloned() else { return err(format!("unknown declaration '{display}'")); };
        if !matches!(decl.kind, crate::env::Kind::Induct { .. } | crate::env::Kind::Axiom) {
            return err(format!("invalid 'class', declaration '{display}' must be inductive datatype, structure, or constant"));
        }
        let (out_params, out_levels) = self.out_params(&decl)?;
        self.record_class(name, out_params, out_levels);
        Ok(())
    }

    fn set_class_out_levels(&mut self, name: Name, args: &Syntax) -> R<()> {
        let display = self.m.st_ref().names.display(name);
        let Some(class) = self.m.info().classes.get(&name) else {
            return err(format!("invalid `univ_out_params`, `{display}` is not a class"));
        };
        let out_params = class.out_params.to_vec();
        let Some(decl) = self.m.find(name) else { return err(format!("unknown declaration '{display}'")); };
        let levels = decl.lparams.clone();
        let mut selected = vec![false; levels.len()];
        for arg in args.args() {
            let param = arg.ident_name().unwrap_or(Name::ANON);
            let Some(i) = levels.iter().position(|&n| n == param) else {
                return self.with_ref(arg, |me| err(format!("`{}` is not a universe parameter of `{display}`", me.text(arg))));
            };
            selected[i] = true;
        }
        let out_levels = selected.iter().enumerate().filter_map(|(i, &keep)| keep.then_some(i as u32)).collect();
        self.record_class(name, out_params, out_levels);
        Ok(())
    }

    fn record_class(&mut self, name: Name, out_params: Vec<u32>, out_level_params: Vec<u32>) {
        self.pend_entry(crate::record::Record::Class { name, out_params, out_level_params });
        self.publish_pending_entries();
    }

    /// Lean's `init_quot` command (`environment::add_quot` in `src/kernel/quot.cpp`): declares `Quot`, `Quot.mk`,
    /// `Quot.lift`, and `Quot.ind`.
    fn elab_init_quot(&mut self) -> R<()> {
        for c in self.quotient_primitives()? {
            self.add_derived(c, crate::modules::Exported::AsIs, &[])?;
        }
        Ok(())
    }

    /// The quotient primitives `environment::add_quot` adds (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`): none when the
    /// module sees them already, and an error when it sees another constant of one of their names.
    pub(in crate::elab) fn quotient_primitives(&mut self) -> R<Vec<crate::env::Const>> {
        use crate::env::{Const, Kind};
        use crate::expr::BI;
        use crate::level::LevelStore;
        let quot = self.m.n("Quot");
        // The kernel's `quotInit`: the module sees the quotient primitives already.
        if self.m.sees_name(quot) && self.m.env_get(quot).is_some_and(|c| matches!(c.kind, Kind::Quot(_))) {
            return Ok(Vec::new());
        }
        let quot_mk = self.m.n("Quot.mk");
        let quot_lift = self.m.n("Quot.lift");
        let quot_ind = self.m.n("Quot.ind");
        // The kernel's `add_quot` declares the four primitives under names no constant the module sees has.
        for n in [quot, quot_mk, quot_lift, quot_ind] {
            if self.m.sees_name(n) {
                return err(format!("(kernel) constant has already been declared '{}'", self.m.st_ref().names.display(n)));
            }
        }
        let u_name = self.m.n("u");
        let v_name = self.m.n("v");
        let alpha_n = self.m.n("α");
        let r_n = self.m.n("r");
        let a_n = self.m.n("a");
        let b_n = self.m.n("b");
        let beta_n = self.m.n("β");
        let f_n = self.m.n("f");
        let mk_n = self.m.n("mk");
        let q_n = self.m.n("q");
        let eq = self.m.k().eq;
        let u = self.m.st().lv.param(u_name);
        let v = self.m.st().lv.param(v_name);
        let sort_u = self.m.st().sort(u);
        let sort_v = self.m.st().sort(v);
        let prop = self.m.st().sort(LevelStore::ZERO);
        let lctx = self.m.lctx();
        let build = (|| -> R<Vec<Const>> {
            let arrow = |st: &mut crate::env::Store, a, b| st.pi(a_n, BI::Default, a, b);
            // `Quot.{u} {α : Sort u} (r : α → α → Prop) : Sort u`
            let alpha = self.m.push_local(alpha_n, sort_u, None, BI::Implicit, false);
            let r_ty = {
                let st = self.m.st();
                let a_prop = arrow(st, alpha, prop);
                arrow(st, alpha, a_prop)
            };
            let r = self.m.push_local(r_n, r_ty, None, BI::Default, false);
            let quot_ty = self.m.mk_forall(&[alpha, r], sort_u)?;
            let quot_c = self.m.st().cnst(quot, &[u]);
            let quot_r = self.m.st().apps(quot_c, &[alpha, r]);
            let a = self.m.push_local(a_n, alpha, None, BI::Default, false);
            // `Quot.mk.{u} {α : Sort u} (r : α → α → Prop) (a : α) : Quot.{u} α r`
            let quot_mk_ty = self.m.mk_forall(&[alpha, r, a], quot_r)?;
            self.m.set_lctx(lctx);

            // `Quot.lift.{u, v} {α : Sort u} {r : α → α → Prop} {β : Sort v} (f : α → β) :
            //   (∀ a b : α, r a b → Eq.{v} β (f a) (f b)) → Quot.{u} α r → β`
            let alpha = self.m.push_local(alpha_n, sort_u, None, BI::Implicit, false);
            let r_ty = {
                let st = self.m.st();
                let a_prop = arrow(st, alpha, prop);
                arrow(st, alpha, a_prop)
            };
            let r = self.m.push_local(r_n, r_ty, None, BI::Implicit, false);
            let quot_r = self.m.st().apps(quot_c, &[alpha, r]);
            let beta = self.m.push_local(beta_n, sort_v, None, BI::Implicit, false);
            let f_ty = arrow(self.m.st(), alpha, beta);
            let f = self.m.push_local(f_n, f_ty, None, BI::Default, false);
            let inner = self.m.lctx();
            let a = self.m.push_local(a_n, alpha, None, BI::Default, false);
            let b = self.m.push_local(b_n, alpha, None, BI::Default, false);
            let r_ab = self.m.st().apps(r, &[a, b]);
            let eq_v = self.m.st().cnst(eq, &[v]);
            let fa = self.m.st().app(f, a);
            let fb = self.m.st().app(f, b);
            let eq_fa_fb = self.m.st().apps(eq_v, &[beta, fa, fb]);
            let sanity_body = arrow(self.m.st(), r_ab, eq_fa_fb);
            let sanity = self.m.mk_forall(&[a, b], sanity_body)?;
            self.m.set_lctx(inner);
            let lift_body = {
                let st = self.m.st();
                let q_beta = arrow(st, quot_r, beta);
                arrow(st, sanity, q_beta)
            };
            let quot_lift_ty = self.m.mk_forall(&[alpha, r, beta, f], lift_body)?;
            self.m.set_lctx(lctx);

            // `Quot.ind.{u} {α : Sort u} {r : α → α → Prop} {β : Quot.{u} α r → Prop}
            //   (mk : ∀ a : α, β (Quot.mk.{u} α r a)) (q : Quot.{u} α r) : β q`
            let alpha = self.m.push_local(alpha_n, sort_u, None, BI::Implicit, false);
            let r_ty = {
                let st = self.m.st();
                let a_prop = arrow(st, alpha, prop);
                arrow(st, alpha, a_prop)
            };
            let r = self.m.push_local(r_n, r_ty, None, BI::Implicit, false);
            let quot_r = self.m.st().apps(quot_c, &[alpha, r]);
            let beta_ty = arrow(self.m.st(), quot_r, prop);
            let beta = self.m.push_local(beta_n, beta_ty, None, BI::Implicit, false);
            let inner = self.m.lctx();
            let a = self.m.push_local(a_n, alpha, None, BI::Default, false);
            let qmk_c = self.m.st().cnst(quot_mk, &[u]);
            let qmk_a = self.m.st().apps(qmk_c, &[alpha, r, a]);
            let beta_qmk_a = self.m.st().app(beta, qmk_a);
            let all_quot = self.m.mk_forall(&[a], beta_qmk_a)?;
            self.m.set_lctx(inner);
            let mk = self.m.push_local(mk_n, all_quot, None, BI::Default, false);
            let q = self.m.push_local(q_n, quot_r, None, BI::Default, false);
            let beta_q = self.m.st().app(beta, q);
            let quot_ind_ty = self.m.mk_forall(&[alpha, r, beta, mk, q], beta_q)?;
            Ok(vec![
                Const { name: quot, lparams: vec![u_name], ty: quot_ty, kind: Kind::Quot(0), unsafe_: false },
                Const { name: quot_mk, lparams: vec![u_name], ty: quot_mk_ty, kind: Kind::Quot(1), unsafe_: false },
                Const { name: quot_lift, lparams: vec![u_name, v_name], ty: quot_lift_ty, kind: Kind::Quot(2), unsafe_: false },
                Const { name: quot_ind, lparams: vec![u_name], ty: quot_ind_ty, kind: Kind::Quot(3), unsafe_: false },
            ])
        })();
        self.m.set_lctx(lctx);
        build
    }

    /// Lean's `gen_injective_theorems% T` command (`Lean/Elab/GenInjective.lean`).
    fn elab_gen_injective_theorems(&mut self, c: &Syntax) -> R<()> {
        let decl = self.realize_global_const_no_overload_with_info(&c.arg(1))?;
        let exported = if self.module_file && self.m.st_ref().names.is_private(decl) {
            crate::modules::Exported::Absent
        } else {
            crate::modules::Exported::AsIs
        };
        self.add_ctor_idx(decl, exported)?;
        self.add_injective_theorems(decl)
    }

    fn elab_export(&mut self, c: &Syntax) -> R<()> {
        let nss = self.resolve_namespace_id(&c.arg(1))?;
        let curr = self.scope.ns;
        if nss == [curr] {
            return err("invalid 'export', self export");
        }
        for id in c.arg(3).args() {
            let x = id.ident_name().unwrap_or(Name::ANON);
            let decl = self.resolve_name_using_namespaces(&nss, id)?;
            let alias = self.m.st().names.append(curr, x);
            let rec = crate::record::Record::Alias { name: alias, target: decl };
            self.pend_entry(rec);
        }
        Ok(())
    }

    /// Lean's `resolveNameUsingNamespaces`: the constant the identifier `id` names in exactly one of `nss`, by
    /// `resolveId`; its errors at the identifier.
    pub(super) fn resolve_name_using_namespaces(&mut self, nss: &[Name], id: &Syntax) -> R<Name> {
        let x = id.ident_name().unwrap_or(Name::ANON);
        let mut found = Vec::new();
        let mut errs = Vec::new();
        for &ns in nss {
            let d = self.m.st().names.append(ns, x);
            if self.exists(d) {
                found.push(d);
                continue;
            }
            match self.with_ref(id, |me| me.resolve_global_const(d)) {
                Ok(n) => found.push(n),
                Err(e) => errs.push(e),
            }
        }
        match found.as_slice() {
            [] if errs.len() == 1 => Err(errs.pop().expect("a failed resolution")),
            [] => self.with_ref(id, |me| me.throw_nested_errors("failed to open", errs)),
            [n] => Ok(*n),
            _ => {
                use crate::meta::msg_data::MsgData;
                let mut list = vec![MsgData::from("[")];
                for (i, &n) in found.iter().enumerate() {
                    if i > 0 {
                        list.push(MsgData::from(", "));
                    }
                    list.push(MsgData::Expr(self.m.st().cnst(n, &[])));
                }
                list.push(MsgData::from("]"));
                let msg = crate::md![format!("ambiguous identifier `{}`, possible interpretations: ", self.m.st_ref().names.display(x)), MsgData::Compose(list)];
                self.with_ref(id, |me| me.throw_msg(msg))
            }
        }
    }

    /// A record the command makes, logged for Lean code at once (`Core::log_entry`), as Lean's `modifyEnv` on an
    /// extension puts its entry in the environment it makes, and taken up natively when the command commits it
    /// (`publish_pending_entries`).
    pub(super) fn pend_entry(&mut self, rec: crate::record::Record) {
        let layer = self.m.log_entry(&rec);
        self.new_entries.push_at(layer, rec);
    }

    /// Note an auxiliary declaration's matcher, sparse casesOn or reducibility registration, made in place (`r` holds
    /// what it replaced): undone with the declaration, and its record logged for Lean code at once.
    pub(super) fn note_aux_registration(&mut self, r: super::decl::AuxRestore) {
        let layer = if let Some(rec) = self.aux_record(&r) {
            self.m.log_entry(&rec)
        } else {
            self.m.local_entry_layer()
        };
        self.aux_restore.push(super::AuxRegistration { layer, restore: r, suspended: None });
    }

    /// The record of the auxiliary registration `r` names, as it is now.
    pub(super) fn aux_record(&self, r: &super::decl::AuxRestore) -> Option<crate::record::Record> {
        match *r {
            super::decl::AuxRestore::Matcher(n, _) => self.m.info().matchers.get(&n).map(|mi| self.matcher_record(n, &mi.to_owned())),
            super::decl::AuxRestore::Sparse(n, _) => self.m.info().sparse_cases_on.get(&n).map(|si| self.sparse_cases_on_record(n, &si.to_owned())),
            super::decl::AuxRestore::Red(n, _) => self.m.info().red.get(&n).copied().and_then(red_status)
                .map(|status| crate::record::Record::Reducibility { name: n, status: status.into(), scope: None }),
        }
    }

    /// Retain auxiliary registrations after a successful declaration elaboration: their records, logged when they
    /// were made, are the command's.
    pub(super) fn commit_aux_info(&mut self) {
        self.commit_aux_info_since(0);
    }

    pub(super) fn commit_aux_info_since(&mut self, from: usize) {
        // The auxiliary metadata stays in the module and is serialized with its declarations.
        for entry in self.take_aux_registrations_since(from) {
            if let Some(rec) = self.aux_record(&entry.restore) {
                self.new_entries.push_at(entry.layer, rec);
            }
        }
    }

    /// The effects of the commands since the last call, at the end of a command of the file: its records are the
    /// module's, whatever Lean environment layers they were taken in.
    pub fn take_effects(&mut self) -> CommandEffects {
        debug_assert_eq!(self.effects.entries.layer, crate::record::MODULE_LAYER, "a file's command ends in the module's layer");
        if std::mem::take(&mut self.read_selected) { self.restore_frame_selection(); }
        self.new_entries.discard_hidden();
        self.m.settle_record_layers();
        if super::lean_meta::settle_record_layers::<C>() {
            self.settle_scope_layers();
            self.aux_restore.retain(|r| r.suspended.is_none());
        }
        let mut effects = std::mem::take(&mut self.effects);
        // A name Lean code declared again after going back from the environment of its earlier constant: its last
        // constant is the module's.
        let superseded = std::mem::take(&mut self.superseded);
        if !superseded.is_empty() {
            let mut later = rustc_hash::FxHashSet::default();
            let last: Vec<bool> = effects.consts.iter().rev().map(|c| !superseded.contains(&c.name) || later.insert(c.name)).collect();
            let mut last = last.into_iter().rev();
            effects.consts.retain(|_| last.next().expect("a flag per constant"));
        }
        // The held realizations a request replayed into the module's environment are exported now.
        if !self.held_realizations.is_empty() {
            self.held_realizations.retain(|n, _| !effects.consts.iter().any(|c| c.name == *n));
        }
        // `mkMapDeclarationExtension`'s export: the entries of the declarations the module's environment contains.
        if !self.branch_only_realized.is_empty() {
            let branch = &self.branch_only_realized;
            effects.entries.retain(|r| !matches!(r, crate::record::Record::FunIndInfo { name, .. } | crate::record::Record::CongrKinds { name, .. } if branch.contains(name)));
        }
        effects
    }

    /// The `noIndex` records of the command's theorems whose statements have `no_index` annotations, with its
    /// effects.
    pub fn add_no_index_records(&mut self) -> R<()> {
        let annotated: Vec<Name> = self.effects.consts.iter()
            .filter(|c| matches!(c.kind, crate::env::Kind::Thm { .. }) && crate::meta::discr::contains_noindex(self.m.st_ref(), c.ty))
            .map(|c| c.name).collect();
        for n in annotated {
            let recs = self.no_index_records(n)?;
            self.effects.entries.extend(recs);
        }
        Ok(())
    }

    /// The scope as the parser sees it.
    pub fn ns_scope(&self) -> NsView<'_> {
        NsView { scope: &self.scope, namespaces: &self.m.info().namespaces, file: &self.file_namespaces }
    }

    /// The scope commands: `namespace`, `section`, `end`, `open`, `variable`, `universe`, `include`, `omit`,
    /// `attribute` and `set_option`; whether `c` is one.
    pub(super) fn scope_command(&mut self, c: &Syntax) -> R<bool> {
        let k = c.kind();
        if k == self.k.namespace {
            // Lean's `addNamespace`: a scope per component, its scoped entries activated.
            let id = c.arg(1).ident_name().unwrap_or(Name::ANON);
            self.check_scope_header(id)?;
            for p in self.m.st().names.parts(id) {
                let header = self.m.st().names.mk(Name::ANON, p);
                let ns = self.m.st().names.mk(self.scope.ns, p);
                self.push_scope(header, ns)?;
                self.activate_scoped(ns);
            }
            self.lean_meta_sync_macro_scopes();
        } else if k == self.k.section || k == self.k.noncomputable_section {
            let id = c.arg(c.nargs() - 1).arg(0).ident_name();
            if let Some(id) = id {
                self.check_scope_header(id)?;
            }
            let headers: Vec<Name> = match id {
                Some(id) => self.m.st().names.parts(id).into_iter().map(|p| self.m.st().names.mk(Name::ANON, p)).collect(),
                None => vec![Name::ANON],
            };
            for h in headers {
                let ns = self.scope.ns;
                self.push_scope(h, ns)?;
                // `@[expose] section`.
                if c.arg(0).arg(0).has_atom("expose") {
                    self.scope.expose = true;
                }
                if c.arg(0).arg(3).has_atom("meta") {
                    self.scope.meta = true;
                }
                // `sectionHeader`: `@[expose]`, `public`, `noncomputable`, `meta`.
                if k == self.k.noncomputable_section || c.arg(0).arg(2).has_atom("noncomputable") {
                    self.scope.noncomputable = true;
                }
                // `public section`: its declarations are public unless `private` (`Scope.isPublic`, inherited).
                if c.arg(0).arg(1).has_atom("public") {
                    self.scope.public = true;
                }
            }
        } else if k == self.k.end {
            let id = c.arg(1).arg(0).ident_name();
            // `elabEnd`: the scopes it closes, else the error its checks throw, which the command frame logs as the
            // command loop does; the scopes stay.
            if !self.end_closes_scopes(id) {
                self.lean_builtin_command("Leap.checkEndCommand", "end", false, &Stx::of_syntax(c))?;
                return Ok(true);
            }
            if self.info.enabled {
                // `CompletionInfo.endSection`: the scope names, innermost first.
                let names = &self.m.st_ref().names;
                let scopes: Vec<String> = self.scopes.iter().rev().map(|s| names.display(s.header).to_string()).chain(std::iter::once(String::new())).collect();
                let dangling = c.arg(1).arg(1).nargs() > 0;
                self.push_info_leaf(super::info_tree::Info::EndSectionCompletion { stx: c.clone(), id, dangling, scopes });
            }
            self.end_scopes(id)?;
        } else if k == self.k.open {
            // Lean's `activateScoped` for the namespaces it opens.
            let before = self.scope.active.len();
            self.process_open(&c.arg(1))?;
            for i in before..self.scope.active.len() {
                let layer = self.m.local_entry_layer();
                self.scope_effect(ParserEffect::Activate(self.scope.active[i], layer));
            }
            self.lean_meta_sync_macro_scopes();
        } else if k == self.k.variable {
            // Lean's `elabVariable`: `optional visibility >> "variable" >> many1 bracketedBinder`.
            // Both binder annotation updates and the new binders elaborate in the command's current scope.
            self.scope.sync(&mut self.m);
            let mut binders = Vec::new();
            for b in c.arg(2).args() {
                binders.extend(self.replace_binder_annotation(b)?);
            }
            let mut decls = self.scope.var_decls.clone();
            decls.extend(binders);
            let uids = self.scope.var_uids.clone();
            let first_new = uids.len();
            self.scope.vars = self.vars_of_decls(&decls, &uids)?;
            self.scope.var_decls = decls;
            // `elabVariable`'s `runTermElabM` elaborates every section variable as a sanity check, in a fresh state that
            // is then dropped but for the tactic defaults' syntax it declares anew and the macro scopes it took.
            let vars = self.scope.vars.clone();
            self.reset();
            // `runTermElabM`'s universe names: the scope's.
            self.level_names = self.scope.univs.clone();
            let lctx = self.m.lctx();
            let before = self.aux_decls.len();
            let r = self.with_command_aux_names(|me| me.elab_section_vars(&vars, first_new));
            self.m.set_lctx(lctx);
            r?;
            // The tactic defaults' syntax definitions and the auxiliary theorems their tactics made (`mkAuxTheorem`).
            self.publish_aux_decls_from(before)?;
            let mut vars = std::mem::take(&mut self.scope.vars);
            self.variable_uids(&mut vars[first_new..]);
            self.scope.var_uids.extend(vars[first_new..].iter().map(|v| v.uid));
            self.scope.vars = vars;
        } else if k == self.k.universe {
            for u in c.arg(1).args() {
                if let Some(n) = u.ident_name() {
                    self.scope.univs.push(n);
                }
            }
        } else if k == self.k.include {
            self.with_ref(c, |me| me.lean_builtin_command_syntax("Lean.Elab.Command.elabInclude", "include", false, c))?;
        } else if k == self.k.omit {
            self.with_ref(c, |me| me.lean_builtin_command_syntax("Lean.Elab.Command.elabOmit", "omit", false, c))?;
        } else if k == self.k.attribute {
            self.process_attribute(c)?;
        } else if k == self.k.set_option {
            // `elabSetOption`, Lean's: the option's declaration and its value's type checked, its info leaf, and the
            // scope's options (taken up as the command's scopes); the engine reads its settings from them.
            self.with_ref(c, |me| me.lean_builtin_command_syntax("Lean.Elab.Command.elabSetOption", "set_option", false, c))?;
            let options: Vec<(String, String)> = self.scope.options.iter().map(|(k, v)| (k.to_string(), v.to_string())).collect();
            for (key, value) in options {
                self.m.opts_mut().set(&key, &value);
            }
        } else {
            return Ok(false);
        }
        Ok(true)
    }

    /// `f` under the scope's options over the project's, as a command elaborates (not those an earlier command left
    /// the engine with, such as a `set_option … in`'s).
    fn with_scope_options<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let mut opts = self.m.project_opts();
        for (k, v) in self.scope.options.iter() {
            opts.set(k, v);
        }
        let saved = std::mem::replace(self.m.opts_mut(), opts);
        let r = f(self);
        *self.m.opts_mut() = saved;
        r
    }

    pub(crate) fn alloc_scope_id(&mut self) -> u64 {
        let id = self.next_scope_id;
        self.next_scope_id += 1;
        id
    }

    /// Lean's `addScope`: a new scope, a copy of the current one, opened by `header`, in the namespace `ns`, which
    /// is registered as a namespace.
    fn push_scope(&mut self, header: Name, ns: Name) -> R<()> {
        self.register_namespace(ns)?;
        let saved = self.scope.clone();
        let id = self.alloc_scope_id();
        self.scopes.push(OuterScope { id, header, saved });
        self.scope_generation += 1;
        self.scope.simp_depth = self.scopes.len();
        self.scope.ns = ns;
        let layer = self.m.local_entry_layer();
        self.scope_effect(ParserEffect::PushScope(layer));
        Ok(())
    }

    /// The parser view and the native elaborator's local simp scopes following the scopes a Lean command left,
    /// now the native ones, its environment's scoped entries already pushed and popped with them (`pushScope`,
    /// `popScopes`, `activateScoped`): the scopes it closed and opened.
    pub(crate) fn follow_lean_scopes(&mut self) {
        let (old, new) = (self.parser_scopes, self.scopes.len());
        if old == new {
            return;
        }
        let layer = self.m.local_entry_layer();
        for depth in (new + 1..=old).rev() {
            self.leave_local_simp_scope(depth);
            self.effects.parser.push(ParserEffect::PopScope(layer));
        }
        for d in old..new {
            self.effects.parser.push(ParserEffect::PushScope(layer));
            let ns = self.scopes.get(d + 1).map_or(self.scope.ns, |o| o.saved.ns);
            if ns != self.scopes[d].saved.ns {
                self.effects.parser.push(ParserEffect::Activate(ns, layer));
            }
        }
        self.parser_scopes = new;
    }

    /// `addScopes`' check of a header: one with a numeric component (a hygienic name's macro scopes) opens no scope.
    fn check_scope_header(&mut self, header: Name) -> R<()> {
        if self.m.st().names.parts(header).iter().any(|p| matches!(p, crate::name::Part::Num(_))) {
            return err("invalid scope");
        }
        Ok(())
    }

    /// Lean's `registerNamespace`: `ns` a namespace for the rest of the file, and for importers unless it is the
    /// anonymous one (which a top-level `section` registers, and which the module's records never carry) or an
    /// exported import declares it.
    pub(super) fn register_namespace(&mut self, ns: Name) -> R<()> {
        if self.file_namespaces.insert(ns).is_none() && ns != Name::ANON && !self.m.namespace_exported(ns) {
            self.new_namespaces.push(ns);
        }
        Ok(())
    }

    /// Lean's `activateScoped`: the scoped entries of `ns` active, for the elaborator and the parser.
    pub(super) fn activate_scoped(&mut self, ns: Name) {
        let layer = self.m.local_entry_layer();
        self.scope_open(ns);
        self.scope_effect(ParserEffect::Activate(ns, layer));
    }

    /// A change of scopes, for the parser and, through the meta layer, for the scoped extensions of Lean's
    /// environment, which Lean code reads.
    fn scope_effect(&mut self, e: ParserEffect) {
        use super::lean_meta::ScopeOp;
        let op = match &e {
            ParserEffect::PushScope(_) => ScopeOp::Push,
            ParserEffect::PopScope(_) => ScopeOp::Pop,
            ParserEffect::Activate(ns, _) => ScopeOp::Activate(*ns),
            ParserEffect::EndLocalScope(depth, _) => ScopeOp::DelimitsLocal(*depth),
            ParserEffect::Register(..) => unreachable!("a parser entry is not a scope change"),
        };
        self.lean_meta_scope(op);
        match e {
            ParserEffect::PushScope(_) => self.parser_scopes += 1,
            ParserEffect::PopScope(_) => self.parser_scopes -= 1,
            _ => {}
        }
        self.effects.parser.push(e);
    }

    /// Lean's `end_local_scope depth`: the innermost `depth` scopes stop delimiting local entries (`setDelimitsLocal`),
    /// for Lean's scoped extensions and the parser, and the local simp entries added in them belong to the scope
    /// outside them.
    fn end_local_scope(&mut self, depth: usize) {
        let layer = self.m.local_entry_layer();
        self.scope_effect(ParserEffect::EndLocalScope(depth, layer));
        self.scope.simp_depth = self.scopes[self.scopes.len() - depth].saved.simp_depth;
    }

    /// Lean's `isNamespace`: a namespace of the imports, or one this file registered.
    pub fn is_namespace(&self, n: Name) -> bool {
        crate::reads::namespace(n);
        self.m.info().namespaces.contains(&n) || self.file_namespaces.contains(&n)
    }

    /// Whether `end id` closes the innermost scopes, as `elabEnd`'s checks find: `end` an anonymous section, `end A.B`
    /// the scopes named `A` and `B`.
    fn end_closes_scopes(&mut self, id: Option<Name>) -> bool {
        let headers: Vec<Name> = match id {
            Some(id) => self.m.st().names.parts(id).into_iter().map(|p| self.m.st().names.mk(Name::ANON, p)).collect(),
            None => vec![Name::ANON],
        };
        headers.len() <= self.scopes.len() && self.scopes.iter().rev().zip(headers.iter().rev()).all(|(s, h)| s.header == *h)
    }

    /// Lean's `elabEnd`: `end` closes an anonymous section, `end A.B` the scopes its components opened.
    fn end_scopes(&mut self, id: Option<Name>) -> R<()> {
        let headers: Vec<Name> = match id {
            Some(id) => self.m.st().names.parts(id).into_iter().map(|p| self.m.st().names.mk(Name::ANON, p)).collect(),
            None => vec![Name::ANON],
        };
        if headers.len() > self.scopes.len() {
            return err("invalid 'end', insufficient scopes");
        }
        for h in headers.iter().rev() {
            let Some(outer) = self.scopes.pop() else { unreachable!() };
            self.scope_generation += 1;
            if outer.header != *h {
                return err(match id {
                    None => "invalid 'end', name is missing".to_string(),
                    Some(_) => "invalid 'end', name mismatch".to_string(),
                });
            }
            // The scope's local simp theorems leave their sets.
            self.leave_local_simp_scope(self.scopes.len() + 1);
            self.scope = outer.saved;
            let layer = self.m.local_entry_layer();
            self.scope_effect(ParserEffect::PopScope(layer));
        }
        self.scope.sync(&mut self.m);
        Ok(())
    }

}

/// A reducibility status's name in the records; semireducible, the default, has none.
fn red_status(r: crate::info::Red) -> Option<&'static str> {
    match r {
        crate::info::Red::Reducible => Some("reducible"),
        crate::info::Red::Semireducible => None,
        crate::info::Red::Irreducible => Some("irreducible"),
        crate::info::Red::ImplicitReducible => Some("implicitReducible"),
        crate::info::Red::InstanceReducible => Some("instanceReducible"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Const, Env, Kind, Store};
    use crate::meta::Meta;

    #[test]
    fn file_targets_preserve_earlier_constructions_and_mask_preloaded_equations() {
        let mut st = Store::empty();
        let fresh = st.names.of("work");
        let flat = st.names.of("work.Result.mk._flat_ctor");
        let preloaded = st.names.of("previous");
        let equation = st.names.of("previous.eq_1");
        let ty = st.prop();
        let constants = [flat, preloaded, equation].map(|name| Const {
            name, lparams: Vec::new(), ty, kind: Kind::Axiom, unsafe_: false,
        });
        let mut e = Elab::new(Meta::new(st, Env::from_consts(constants.into()), Default::default()));
        e.hide_existing_file_targets(&[fresh, preloaded]);
        assert!(e.m.find(flat).is_some());
        assert!(e.m.find(preloaded).is_none());
        assert!(e.m.find(equation).is_none());
    }
}
