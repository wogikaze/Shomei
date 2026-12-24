//! Command messages in emission order, shared by native and interpreted elaboration.
use super::{Elab, lean_meta::{LeanMessage, LeanMessageLog, LeanSnapshotTasks}};
use crate::{core::Core, meta::{Caught, Ex, R}, syntax::Syntax};
use std::sync::Arc;

pub(crate) use crate::meta::ErrMsg as MessageData;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Severity { Information, Warning, Error }

impl Severity {
    fn label(self) -> &'static str {
        match self { Self::Information => "info", Self::Warning => "warning", Self::Error => "error" }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub(crate) struct MessageFlags {
    pub keep_full_range: bool,
    pub deprecated: bool,
    pub unused_variable: bool,
    pub unsolved_goals: bool,
    pub goals_accomplished: bool,
    pub has_sorry: bool,
}

pub(crate) struct Message {
    pub severity: Severity,
    pub line: usize,
    pub column: usize,
    /// The end position's line and column, when the message has one.
    pub end: Option<(usize, usize)>,
    /// The error name of the message's kind (`errorNameOfKind?`).
    pub name: Option<String>,
    /// `isSilent`: the message is left out of the module's messages, as Lean's `reportMessages` leaves it out.
    pub silent: bool,
    /// Diagnostic metadata extracted from `Lean.Message` (`keepFullRange` and `MessageData` tags).
    pub flags: MessageFlags,
    /// The text: a Lean message's is formatted when the message is first read (`Elab::render_message_texts`).
    pub text: std::cell::OnceCell<String>,
    pub lean: Option<LeanMessage>,
    /// Whether Lean's log has it among its reported messages (`MessageLog.reported`): another log reported it already
    /// (a snapshot task's, which `markAllReported` gave the messages before it), so the module does not report it again.
    pub reported: bool,
}

impl Message {
    pub fn text(&self) -> &str {
        self.text.get().expect("a message's text is rendered before it is read")
    }
}

/// The module's message lines (`M.messages`), with the positions in them that the module's state refers to: where
/// the kernel's refusals of the last batch go, and whether the last line is still open. Taking the lines ends both.
#[derive(Default)]
pub(super) struct ModuleMessages {
    lines: Vec<String>,
    /// The number of lines when the last batch of declarations went to the kernel: its refusals' messages go there,
    /// after the messages of the command that added them.
    kernel_mark: usize,
    /// Whether the last line is one the module printed without ending it (`print_console`).
    open: bool,
    /// Stream writes survive backtracking, independently of the current message log.
    output: Option<CommandOutput>,
}

/// `IO.FS.withIsolatedStreams` around a file command or snapshot task.
pub(in crate::elab) struct CommandOutput {
    pos: u32,
    stderr: bool,
    text: String,
}

impl ModuleMessages {
    /// Add `line`, continuing a line the module printed without ending it.
    fn push(&mut self, line: String) {
        match self.lines.last_mut() {
            Some(last) if self.open => last.push_str(&line),
            _ => self.lines.push(line),
        }
        self.open = false;
    }

    /// Insert `lines` at `at`, shifting `kernel_mark` only when it lies strictly after `at`
    /// (so an earlier batch's `kernel_mark == at` remains before the spliced lines).
    fn insert_at(&mut self, at: usize, lines: Vec<String>) {
        if lines.is_empty() { return; }
        let at = at.min(self.lines.len());
        let n = lines.len();
        self.lines.splice(at..at, lines);
        if self.kernel_mark > at {
            self.kernel_mark += n;
        }
    }

    /// Insert `lines` at the kernel mark, which moves past them.
    fn insert_at_kernel_mark(&mut self, lines: Vec<String>) {
        let n = lines.len();
        self.lines.splice(self.kernel_mark..self.kernel_mark, lines);
        self.kernel_mark += n;
    }

    fn take(&mut self) -> Vec<String> {
        std::mem::take(self).lines
    }

    pub(super) fn mark(&self) -> ModuleMessagesMark {
        ModuleMessagesMark {
            lines_len: self.lines.len(),
            last_len: self.lines.last().map_or(0, String::len),
            kernel_mark: self.kernel_mark,
            open: self.open,
        }
    }

    pub(super) fn diff_since(&self, mark: ModuleMessagesMark) -> ModuleMessagesDiff {
        let mut appended_prefix = String::new();
        let mut extra_lines = Vec::new();
        if mark.lines_len > 0 && mark.lines_len <= self.lines.len() {
            if let Some(prev_last) = self.lines.get(mark.lines_len - 1)
                && prev_last.len() > mark.last_len
            {
                appended_prefix = prev_last[mark.last_len..].to_owned();
            }
        }
        if self.lines.len() > mark.lines_len {
            extra_lines = self.lines[mark.lines_len..].to_vec();
        }
        ModuleMessagesDiff {
            appended_prefix,
            extra_lines,
            open: self.open,
        }
    }

    pub(super) fn restore(&mut self, mark: ModuleMessagesMark) {
        self.lines.truncate(mark.lines_len);
        if mark.lines_len > 0
            && let Some(last) = self.lines.last_mut()
        {
            last.truncate(mark.last_len);
        }
        self.kernel_mark = mark.kernel_mark;
        self.open = mark.open;
    }

    pub(super) fn apply_diff(&mut self, mark: ModuleMessagesMark, diff: &ModuleMessagesDiff) {
        self.restore(mark);
        if !diff.appended_prefix.is_empty()
            && mark.lines_len > 0
            && let Some(last) = self.lines.last_mut()
        {
            last.push_str(&diff.appended_prefix);
        }
        self.lines.extend(diff.extra_lines.iter().cloned());
        self.open = diff.open;
    }
}

#[derive(Clone, Copy)]
pub(super) struct ModuleMessagesMark {
    lines_len: usize,
    last_len: usize,
    kernel_mark: usize,
    open: bool,
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct ModuleMessagesDiff {
    appended_prefix: String,
    extra_lines: Vec<String>,
    open: bool,
}

impl ModuleMessagesDiff {
    /// Feed the diff to `h`, each part length-prefixed.
    pub(super) fn digest(&self, h: &mut blake3::Hasher) {
        h.update(&(self.appended_prefix.len() as u64).to_le_bytes());
        h.update(self.appended_prefix.as_bytes());
        h.update(&(self.extra_lines.len() as u64).to_le_bytes());
        for line in &self.extra_lines {
            h.update(&(line.len() as u64).to_le_bytes());
            h.update(line.as_bytes());
        }
        h.update(&[u8::from(self.open)]);
    }
}

/// Saving a branch shares the log. A later restore can revisit either branch. The command's snapshot tasks go with
/// its messages, as both are in Lean's `Core.State` and `SavedState.restore` restores both.
#[derive(Default, Clone)]
pub(crate) struct MessageLog {
    entries: Option<Arc<Entries>>,
    pub(super) lean: Option<LeanMessageLog>,
    /// The snapshot tasks logged so far; `None` when there are none or, in a native call from Lean code, when they
    /// are the caller's still.
    pub(super) snapshot_tasks: Option<LeanSnapshotTasks>,
    /// Whether the log a task's log started from had errors: they count for `has_errors`, and the task doesn't
    /// report them again (`wrapAsyncAsSnapshot`'s `markAllReported`).
    pub(super) reported_errors: bool,
    /// Uncaught kernel refusals whose diagnostic was suppressed at reporting time (parse-error
    /// suppression, caller-set `suppressElabErrors`, or `Lean.logAt` synthetic-sorry suppression),
    /// or whose `SnapshotTask` marker was discarded before reporting.
    pub(super) suppressed_kernel_refusals: im::Vector<String>,
    /// Deferred `(matchedRef, [(markerId, reason)])` pairs from `replace_snapshot_tasks`, checked in
    /// `finish_command_log` after `report_snapshot_tasks` awaits any pending `BaseIO.asTask` wrappers.
    pub(super) pending_kernel_markers: Vec<(super::lean_meta::MatchedMarkersRef, Vec<(u64, String)>)>,
}

#[derive(Default, Clone)]
struct Entries {
    items: im::Vector<Arc<Message>>,
    errors: usize,
}

impl MessageLog {
    pub fn len(&self) -> usize { self.entries.as_ref().map_or(0, |log| log.items.len()) }
    pub(crate) fn own_errors(&self) -> usize { self.entries.as_ref().map_or(0, |log| log.errors) }
    pub(super) fn has_errors(&self) -> bool { self.reported_errors || self.entries.as_ref().is_some_and(|log| log.errors != 0) }

    pub fn push(&mut self, message: Message) { self.push_shared(Arc::new(message)); }

    pub(crate) fn push_suppressed_kernel_refusal(&mut self, reason: String) {
        self.suppressed_kernel_refusals.push_back(reason);
    }

    pub fn push_shared(&mut self, message: Arc<Message>) {
        let log = Arc::make_mut(self.entries.get_or_insert_with(Default::default));
        log.errors += usize::from(message.severity == Severity::Error);
        log.items.push_back(message);
    }

    pub fn iter(&self) -> impl Iterator<Item = &Arc<Message>> { self.entries.iter().flat_map(|log| &log.items) }

    /// Whether this log begins with `before`'s messages, the same ones.
    pub(super) fn extends(&self, before: &MessageLog) -> bool {
        self.len() >= before.len() && self.iter().zip(before.iter()).all(|(a, b)| Arc::ptr_eq(a, b))
    }

    /// Keep the first `n` messages.
    pub(super) fn truncate(&mut self, n: usize) {
        let Some(log) = &mut self.entries else { return };
        if n >= log.items.len() { return; }
        let log = Arc::make_mut(log);
        log.items.truncate(n);
        log.errors = log.items.iter().filter(|m| m.severity == Severity::Error).count();
    }

    pub fn errors_since(&self, from: usize) -> Vec<String> {
        if !self.has_errors() { return Vec::new(); }
        self.iter().skip(from)
            .filter(|m| m.severity == Severity::Error).map(|m| m.text().to_owned()).collect()
    }

    /// Unreported error texts from `from` onwards, matching Lean's `SnapshotTree.runAndReport` /
    /// `Frontend.lean` build-failure check (already-reported messages still count for `has_errors`
    /// in linters, but do not fail the CLI build).
    pub fn unreported_errors_since(&self, from: usize) -> Vec<String> {
        if !self.has_errors() { return Vec::new(); }
        self.iter().skip(from)
            .filter(|m| !m.reported && m.severity == Severity::Error).map(|m| m.text().to_owned()).collect()
    }
}

impl<C: Core> Elab<C> {
    pub(crate) fn get_ref(&self) -> &Syntax { &self.reference }

    pub(super) fn replace_ref(&mut self, reference: Syntax) -> Syntax {
        self.m.engine().reference = reference.clone();
        std::mem::replace(&mut self.reference, reference)
    }

    #[inline]
    /// Lean's `withReuseContext`: `stx` as the reference, its elaboration errors suppressed only if it has a parse
    /// error itself.
    pub(crate) fn with_reuse_context<T>(&mut self, stx: &Syntax, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let outer = self.suppress_elab_errors;
        self.suppress_elab_errors = outer && stx.has_missing();
        let r = self.with_ref(stx, f);
        self.suppress_elab_errors = outer;
        r
    }

    pub(crate) fn with_ref<T>(&mut self, reference: &Syntax, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.retain_meta_traces()?;
        self.log_refused_exponents()?;
        let outer = reference.head_pos().map(|_| self.replace_ref(reference.clone()));
        let mut result = f(self);
        if let Err(error) = self.retain_meta_traces().and_then(|()| self.log_refused_exponents()) { result = Err(error); }
        if let Err(ex) = &mut result && let Some(msg) = ex.message_mut() {
            msg.set_ref(&self.reference);
            if let Err(error) = self.bind_meta_message(msg) { result = Err(error); }
        }
        if let Some(r) = outer { self.replace_ref(r); }
        result
    }

    /// A user-visible message: Lean's `MessageData` `data` in the current local context, which Lean renders.
    pub(crate) fn msg(&mut self, data: crate::meta::msg_data::MsgData) -> MessageData {
        self.msg_about(data, Vec::new())
    }

    /// `msg` with the declarations of the metavariables `context` in the message's metavariable context, as a
    /// message made under their `withContext` has them.
    pub(crate) fn msg_about(&mut self, data: crate::meta::msg_data::MsgData, context: Vec<u32>) -> MessageData {
        data.for_each_captured(&mut |msg| { self.error_text(msg); });
        let m = &self.m;
        let mut text = String::new();
        data.render(&mut |e| crate::pp::pp(m, e, 8), m.st_ref(), &mut text);
        // `CoreM`'s `logMessage` under `suppressElabErrors` keeps these, as important and unlikely to mislead.
        let names = &m.st_ref().names;
        let kept = data.has_tag(&mut |n| {
            matches!(names.display(n).to_string().as_str(), "Elab.synthPlaceholder" | "Tactic.unsolvedGoals" | "lean.inductionWithNoAlts._namedError" | "trace")
        });
        self.structured_message(text, crate::meta::Msg::Data { data: Arc::new(data), context }).keep_on_partial_syntax(kept)
    }

    /// `throwError data`.
    pub(crate) fn throw_msg<T>(&mut self, data: crate::meta::msg_data::MsgData) -> R<T> {
        Err(Ex::error(self.msg(data)))
    }

    /// `throwNamedError name data`.
    pub(crate) fn throw_named<T>(&mut self, name: &str, data: crate::meta::msg_data::MsgData) -> R<T> {
        let data = data.tag_with_error_name(&mut self.m.st().names, name);
        self.throw_msg(data)
    }

    /// `logNamedErrorAt reference name data`.
    pub(crate) fn log_named_error_at(&mut self, reference: &Syntax, name: &str, data: crate::meta::msg_data::MsgData) -> R<()> {
        let data = data.tag_with_error_name(&mut self.m.st().names, name);
        let msg = self.msg(data);
        self.log_at(reference, Severity::Error, msg)
    }

    /// The error of Lean's `throwUnknownConstant name` at the current reference (`lean.unknownIdentifier`).
    pub(crate) fn unknown_constant(&mut self, name: crate::name::Name) -> MessageData {
        let text = format!("Unknown constant `{}`", self.m.st_ref().names.display(name));
        self.structured_message(text, crate::meta::Msg::Throw { lean: crate::meta::LeanThrow::UnknownConstant(name), args: Vec::new() })
    }

    /// Lean's `throwFailedToSynthesize`, including its diagnostics hint.
    pub(crate) fn throw_failed_to_synthesize<T>(&mut self, ty: crate::expr::Expr) -> R<T> {
        let message = crate::meta::Msg::Throw { lean: crate::meta::LeanThrow::FailedToSynthesize, args: vec![ty] };
        Err(Ex::error(self.structured_message("failed to synthesize an instance".into(), message)))
    }

    pub(crate) fn has_errors(&mut self) -> R<bool> {
        super::lean_meta::has_errors(self)
    }

    /// Lean's `throwMVarError`: after an earlier error the term aborts without another diagnostic.
    pub(crate) fn throw_mvar_error<T>(&mut self, data: crate::meta::msg_data::MsgData) -> R<T> {
        if self.has_errors()? {
            return Err(Ex::abort_term());
        }
        self.throw_msg(data)
    }

    pub(crate) fn own_error_count(&self) -> usize { self.messages.own_errors() }

    pub(crate) fn log_at(&mut self, reference: &Syntax, severity: Severity, msg: MessageData) -> R<()> {
        let reference = if reference.head_pos().is_some() { reference } else { self.get_ref() }.clone();
        self.emit_message(&reference, severity, msg, None)
    }

    pub(crate) fn log_lint(&mut self, option: crate::name::Name, reference: &Syntax, msg: MessageData) -> R<()> {
        let msg = match msg.formatted() {
            Some(text) if msg.structure().is_none() && msg.deferred().is_none() => self.structured_message(text.to_owned(), crate::meta::Msg::Text),
            _ => msg,
        };
        self.emit_message(reference, Severity::Warning, msg, Some(option))
    }

    /// Lean's `logException` of what a `try … catch` caught: a runtime exception goes on.
    pub(crate) fn log_exception(&mut self, ex: Ex) -> R<()> {
        let caught = ex.into_caught().map_err(crate::meta::Runtime::raise)?;
        self.log_caught(caught)
    }

    /// Lean's `logException` at a command's end (`elabCommand`'s `withLogging`), which a runtime limit reaches: it is
    /// logged as its error. An interrupt goes on.
    pub(crate) fn log_command_exception(&mut self, ex: Ex) -> R<()> {
        match ex.into_caught() {
            Ok(caught) => self.log_caught(caught),
            Err(runtime) if runtime.kind() == crate::meta::RuntimeLimit::Interrupt => Err(runtime.raise()),
            Err(runtime) => self.log_caught(runtime.report()),
        }
    }

    /// `Core.wrapAsyncAsSnapshot`'s `logError e.toMessageData` for the exception an asynchronous task ends with, a
    /// runtime limit's included: at the task's reference, not the exception's. An interrupt goes on.
    pub(crate) fn log_async_exception(&mut self, ex: Ex) -> R<()> {
        let caught = match ex.into_caught() {
            Ok(caught) => caught,
            Err(runtime) if runtime.kind() == crate::meta::RuntimeLimit::Interrupt => return Err(runtime.raise()),
            Err(runtime) => runtime.report(),
        };
        match caught {
            Caught::Error(msg) => {
                let reference = self.get_ref().clone();
                self.log_at(&reference, Severity::Error, msg)
            }
            caught => self.log_caught(caught),
        }
    }

    /// Lean's `logException` of a catchable exception.
    pub(crate) fn log_caught(&mut self, caught: Caught) -> R<()> {
        let msg: MessageData = match caught {
            Caught::Abort | Caught::AbortTerm | Caught::AbortTactic => return Ok(()),
            Caught::Error(msg) => match self.add_macro_stack::<()>(Err(Ex::error(msg))).map_err(Ex::into_caught) {
                Err(Ok(Caught::Error(msg))) => msg,
                _ => unreachable!("an error stays an error"),
            },
            Caught::Postpone => "internal exception: postpone".into(),
            Caught::Stuck => "internal exception: isDefEqStuck".into(),
            c @ (Caught::Internal(_) | Caught::UnsupportedSyntax) => return Err(c.raise()),
            Caught::AutoBound(_) => "internal exception: autoBoundImplicit".into(),
        };
        let reference = msg.reference().unwrap_or(self.get_ref()).clone();
        self.log_at(&reference, Severity::Error, msg)
    }

    /// The text of the exception `x` a command or declaration fails with, as a report shows it.
    pub(crate) fn failure_text(&mut self, x: Ex) -> String {
        match x.into_caught().unwrap_or_else(crate::meta::Runtime::report) {
            Caught::Error(s) => self.error_text(&s).to_owned(),
            Caught::Postpone => "postponed".to_string(),
            Caught::Stuck => "stuck".to_string(),
            Caught::Internal(ex) => ex.name,
            Caught::UnsupportedSyntax => "unsupported syntax".to_string(),
            Caught::AutoBound(n) => format!("Unknown identifier `{}`", self.m.st().names.display(n)),
            Caught::Abort | Caught::AbortTerm | Caught::AbortTactic => self.logged_errors_message(),
        }
    }

    /// A parse error of the file (`parseCommand`'s message) at `pos`, with the end of its range when it has one.
    pub(crate) fn log_parse_error(&mut self, pos: u32, end: Option<u32>, text: String) -> R<()> {
        let reference = Syntax::with_info(crate::syntax::Node::Atom("".into()), crate::syntax::Info::Synth { pos, end: end.unwrap_or(pos), canonical: false });
        self.emit_range(&reference, pos, end, Severity::Error, text.into(), None)
    }

    /// Finish the command's own messages before reporting the snapshot tasks it spawned.
    pub(in crate::elab) fn finish_command_log(&mut self) -> (MessageLog, Vec<String>) {
        let refused = self.log_refused_exponents();
        let output = self.finish_output(None);
        let reported = match self.messages.snapshot_tasks.take() {
            Some(tasks) => self.report_snapshot_tasks(tasks),
            None => Ok(()),
        };
        let unmatched_check = self.check_pending_kernel_markers();
        self.render_message_texts();
        let mut extra_errors = Vec::new();
        if let Err(e) = reported {
            extra_errors.push(format!("snapshot tasks: {e}"));
        }
        if let Err(e) = unmatched_check {
            extra_errors.push(format!("kernel check markers: {e:?}"));
        }
        if let Err(e) = refused {
            extra_errors.push(format!("exponent warnings: {e:?}"));
        }
        if let Err(e) = output {
            extra_errors.push(format!("command output: {e:?}"));
        }
        (std::mem::take(&mut self.messages), extra_errors)
    }

    /// Convert a finished command's message log into rendered structured messages for LSP diagnostic streaming.
    pub(crate) fn command_messages_from(
        &self,
        messages: MessageLog,
        extra_errors: Vec<String>,
        reference: &Syntax,
    ) -> (Vec<Arc<Message>>, Vec<String>) {
        let mut out: Vec<Arc<Message>> = messages.iter().filter(|m| !m.reported).cloned().collect();
        if !out.iter().any(|m| m.severity == Severity::Error) {
            for reason in &messages.suppressed_kernel_refusals {
                out.push(Arc::new(self.plain_error_message(reference, reason.clone())));
            }
        }
        (out, extra_errors)
    }

    /// Drain the command's rendered structured messages for LSP diagnostic streaming.
    pub(crate) fn take_command_messages(&mut self) -> (Vec<Arc<Message>>, Vec<String>) {
        let (messages, extra_errors) = self.finish_command_log();
        let reference = self.get_ref().clone();
        self.command_messages_from(messages, extra_errors, &reference)
    }

    /// Construct a plain-text error message at `reference` without going through the Lean meta layer.
    fn plain_error_message(&self, reference: &Syntax, text: String) -> Message {
        let src = self.source();
        let src: &str = &src;
        let line_col = |pos: u32| {
            let pos = pos as usize;
            let prefix = &src[..src.floor_char_boundary(pos.min(src.len()))];
            let line = 1 + prefix.bytes().filter(|&b| b == b'\n').count();
            let column = if pos > src.len() { pos - src.len() } else { prefix.rsplit('\n').next().unwrap_or("").chars().count() };
            (line, column)
        };
        let reference = if reference.head_pos().is_some() { reference } else { self.get_ref() };
        let start = reference.head_pos().unwrap_or(0);
        let (line, column) = line_col(start);
        let end = reference.tail_end().map(line_col);
        Message {
            line,
            column,
            end,
            name: None,
            severity: Severity::Error,
            silent: false,
            flags: Default::default(),
            text: text.into(),
            lean: None,
            reported: false,
        }
    }

    /// Report kernel refusals and return the rendered structured messages for LSP diagnostics.
    /// Every non-suppressed refusal produces at least one error diagnostic even if structured formatting fails.
    pub(crate) fn report_kernel_refusals_messages(
        &mut self,
        refusals: Vec<crate::kernel::worker::Refusal>,
        consts: &mut Vec<crate::env::Const>,
    ) -> Vec<Arc<Message>> {
        let mut out = Vec::new();
        for r in refusals {
            let name = r.name(self.m.st());
            let suppressed = self.suppressed_decls.contains(&name);
            if suppressed {
                if let Some(i) = consts.iter().position(|c| c.name == name) {
                    self.refusal_fallback(&r, name, consts, i);
                }
                continue;
            }
            let reference = self.decl_refs.get(&name).cloned().unwrap_or_else(|| self.get_ref().clone());
            let outer = std::mem::take(&mut self.messages);
            let logged = match &r.report {
                Some(rep) => super::lean_meta::log_kernel_refusal(self, &reference, rep),
                None => self.log_at(&reference, Severity::Error, format!("(kernel) {}", r.message).into()),
            };
            self.render_message_texts();
            let kernel_messages = std::mem::replace(&mut self.messages, outer);
            let produced: Vec<Arc<Message>> = kernel_messages.iter().filter(|m| !m.reported).cloned().collect();
            let has_error = logged.is_ok() && produced.iter().any(|m| m.severity == Severity::Error);
            out.extend(produced);
            if !has_error {
                out.push(Arc::new(self.plain_error_message(&reference, format!("(kernel) {}", r.message))));
            }
            let Some(i) = consts.iter().position(|c| c.name == name) else { continue };
            self.refusal_fallback(&r, name, consts, i);
        }
        out
    }

    /// The end of the command: the messages of its snapshot tasks after its own (stock's frontend reports a
    /// command's snapshot tree in that order), all of them the module's; its errors.
    pub(crate) fn command_logged_errors(&mut self) -> Vec<String> {
        let (messages, extra_errors) = self.finish_command_log();
        let mut errors = messages.unreported_errors_since(0);
        errors.extend(extra_errors);
        if errors.is_empty() {
            errors.extend(messages.suppressed_kernel_refusals.iter().cloned());
        }
        for line in Self::module_lines(&messages) {
            self.module_messages.push(line);
        }
        errors
    }

    /// Splice a deferred command's finished messages into the module's message list at `slot`, returning its errors.
    pub(crate) fn record_deferred_command_messages(
        &mut self,
        slot: usize,
        messages: MessageLog,
        extra_errors: Vec<String>,
    ) -> Vec<String> {
        let mut errors = messages.unreported_errors_since(0);
        errors.extend(extra_errors);
        if errors.is_empty() {
            errors.extend(messages.suppressed_kernel_refusals.iter().cloned());
        }
        self.module_messages.insert_at(slot, Self::module_lines(&messages));
        errors
    }

    /// Current length of the module's message list, to reserve a slot for a deferred command's messages.
    pub(crate) fn module_messages_len(&self) -> usize {
        self.module_messages.lines.len()
    }

    pub(in crate::elab) fn take_command_output(&mut self) -> Option<CommandOutput> {
        self.module_messages.output.take()
    }

    pub(in crate::elab) fn set_command_output(&mut self, output: Option<CommandOutput>) {
        self.module_messages.output = output;
    }

    /// Messages as the module's message list has them: `line:column[-line:column]: severity[(name)]: text`,
    /// `SerialMessage.toString`'s parts; a silent message is not reported.
    fn module_lines(messages: &MessageLog) -> Vec<String> {
        messages.iter().filter(|m| !m.silent && !m.reported).map(|m| {
            let end = m.end.map_or(String::new(), |(l, c)| format!("-{l}:{c}"));
            let name = m.name.as_ref().map_or(String::new(), |n| format!("({n})"));
            format!("{}:{}{end}: {}{name}: {}", m.line, m.column, m.severity.label(), m.text())
        }).collect()
    }

    /// Apply kernel refusal fallbacks (`addAsAxiom` / `sorry` / drop) to `consts` and the live environment.
    pub(crate) fn apply_refusal_fallbacks(
        &mut self,
        refusals: &[crate::kernel::worker::Refusal],
        consts: &mut Vec<crate::env::Const>,
    ) {
        for r in refusals {
            let name = r.name(self.m.st());
            if let Some(i) = consts.iter().position(|c| c.name == name) {
                self.refusal_fallback(r, name, consts, i);
            }
        }
    }

    /// Log kernel refusals into the current command's message log without applying fallbacks.
    /// Whenever reporting a refusal adds no error to this command's log (parse-error suppression,
    /// caller-set `suppressElabErrors`, or `Lean.logAt` synthetic-sorry suppression), record it in
    /// `suppressed_kernel_refusals` so diagnostic suppression never turns a refusal into exit 0.
    pub(crate) fn log_kernel_refusals_in_command(
        &mut self,
        refusals: &[crate::kernel::worker::Refusal],
    ) -> R<()> {
        for r in refusals {
            let name = r.name(self.m.st());
            let before_errors = self.messages.own_errors();
            if !self.suppressed_decls.contains(&name) {
                let reference = self.decl_refs.get(&name).cloned().unwrap_or_else(|| self.get_ref().clone());
                match &r.report {
                    Some(rep) => match super::lean_meta::log_kernel_refusal(self, &reference, rep) {
                        Ok(()) => {}
                        Err(ex) if ex.is_runtime() => return Err(ex),
                        Err(_) => self.log_at(&reference, Severity::Error, format!("(kernel) {}", r.message).into())?,
                    },
                    None => self.log_at(&reference, Severity::Error, format!("(kernel) {}", r.message).into())?,
                }
            }
            if self.messages.own_errors() == before_errors {
                let reason = format!("{}: (kernel) {}", self.m.st_ref().names.display(name), r.message);
                self.messages.push_suppressed_kernel_refusal(reason);
            }
        }
        self.render_message_texts();
        Ok(())
    }

    /// Log synchronous kernel refusals into the command's own message log at their recorded message
    /// positions (`(msg_pos, seq)` order), splicing before any later synchronous command messages so
    /// in-place `addDecl` errors stay in Lean's exact order without applying fallbacks.
    pub(crate) fn log_sync_kernel_refusals_at_positions(
        &mut self,
        refusals: &[(usize, u64, crate::kernel::worker::Refusal)],
    ) -> R<()> {
        if refusals.is_empty() {
            return Ok(());
        }
        let cur_len = self.current_msg_len();
        if refusals.iter().all(|&(pos, _, _)| pos >= cur_len) {
            for (_, _, r) in refusals {
                self.log_kernel_refusals_in_command(std::slice::from_ref(r))?;
            }
            return Ok(());
        }
        let mut orig = std::mem::take(&mut self.messages);
        let mut splices: Vec<(usize, MessageLog)> = Vec::with_capacity(refusals.len());
        let res = (|| -> R<()> {
            for (pos, _, r) in refusals {
                self.messages = MessageLog::default();
                self.init_isolated_lean_messages()?;
                self.log_kernel_refusals_in_command(std::slice::from_ref(r))?;
                let mut logged = std::mem::take(&mut self.messages);
                orig.suppressed_kernel_refusals.append(std::mem::take(&mut logged.suppressed_kernel_refusals));
                splices.push((*pos, logged));
            }
            Ok(())
        })();
        self.messages = orig;
        res?;
        self.splice_message_logs(splices)
    }

    /// The kernel's refusals of declarations it checked after their commands (Lean's `addDeclCore` checking task):
    /// each one's message after the messages of the command that added it, and in the module's constants the
    /// replacement `addAsAxiom` gave it (a safe axiom at its type, `axiom n : sorryAx.{1} Prop true`, or none).
    /// Elaboration keeps the declaration, as Lean's main environment keeps its preliminary constant.
    /// [`Self::report_kernel_refusals`] for refusals the command's own linters wait for (`runLintersAsync` after the
    /// command's kernel checking tasks): their messages go to the command's log, which the linters read, after its
    /// messages so far.
    pub(crate) fn report_kernel_refusals_in_command(&mut self, refusals: Vec<crate::kernel::worker::Refusal>, consts: &mut Vec<crate::env::Const>) -> R<()> {
        self.log_kernel_refusals_in_command(&refusals)?;
        self.apply_refusal_fallbacks(&refusals, consts);
        Ok(())
    }

    pub(crate) fn report_kernel_refusals(&mut self, refusals: Vec<crate::kernel::worker::Refusal>, consts: &mut Vec<crate::env::Const>) -> R<Vec<String>> {
        let mut messages = Vec::with_capacity(refusals.len());
        for r in refusals {
            let name = r.name(self.m.st());
            // Every kernel refusal that reaches this batch reporter counts toward the build's error
            // list, even when its diagnostic is suppressed at reporting time (parse-error
            // suppression, caller-set `suppressElabErrors`, or `Lean.logAt` synthetic-sorry
            // suppression), so a refusal reported here never ends in exit 0 or a published artifact.
            messages.push(format!("{}: (kernel) {}", self.m.st_ref().names.display(name), r.message));
            let suppressed = self.suppressed_decls.contains(&name);
            if suppressed {
                // Lean's kernel error went to a log that discards it; the declaration still falls back.
                if let Some(i) = consts.iter().position(|c| c.name == name) {
                    self.refusal_fallback(&r, name, consts, i);
                }
                continue;
            }
            let reference = self.decl_refs.get(&name).cloned().unwrap_or_else(|| self.get_ref().clone());
            let outer = std::mem::take(&mut self.messages);
            let logged = match &r.report {
                Some(rep) => super::lean_meta::log_kernel_refusal(self, &reference, rep),
                None => self.log_at(&reference, Severity::Error, format!("(kernel) {}", r.message).into()),
            };
            self.render_message_texts();
            let kernel_messages = std::mem::replace(&mut self.messages, outer);
            logged?;
            self.module_messages.insert_at_kernel_mark(Self::module_lines(&kernel_messages));
            let Some(i) = consts.iter().position(|c| c.name == name) else { continue };
            self.refusal_fallback(&r, name, consts, i);
        }
        Ok(messages)
    }

    /// The kernel's refusals of the declarations a command Lean code runs added (those of `effects.consts` from `from`
    /// on), now: Lean code that reads the command's snapshot tasks (`#guard_msgs`' `.get`) waits for `addDeclCore`'s
    /// checking task, whose kernel error is the command's message. Each is logged at its declaration (not after a
    /// parse error, whose log discards it) and replaced in the command's constants as at the module's kernel mark.
    pub(crate) fn report_command_kernel_refusals(&mut self, from: usize) -> R<()> {
        let names: Vec<crate::name::Name> = self.effects.consts.get(from..).unwrap_or_default().iter().map(|c| c.name).collect();
        if names.is_empty() {
            return Ok(());
        }
        let refusals = self.m.kernel_refusals_of(&names)?;
        self.report_command_kernel_refusals_inner(refusals)
    }

    fn report_command_kernel_refusals_inner(&mut self, refusals: Vec<crate::kernel::worker::Refusal>) -> R<()> {
        if refusals.is_empty() {
            return Ok(());
        }
        let mut consts = std::mem::take(&mut self.effects.consts);
        self.apply_refusal_fallbacks(&refusals, &mut consts);
        self.effects.consts = consts;
        if self.meta_loaded() {
            return self.prepare_async_linter_tasks(refusals);
        }
        let mut sync_refusals: Vec<(usize, u64, crate::kernel::worker::Refusal)> = Vec::new();
        let mut async_refusals: Vec<crate::kernel::worker::Refusal> = Vec::new();
        for r in refusals {
            let name = r.name(self.m.st());
            if !self.declared_async(name) {
                let (msg_pos, seq) = self.declared_sync_pos(name);
                sync_refusals.push((msg_pos, seq, r));
            } else {
                async_refusals.push(r);
            }
        }
        if !sync_refusals.is_empty() {
            sync_refusals.sort_by_key(|&(pos, seq, _)| (pos, seq));
            self.log_sync_kernel_refusals_at_positions(&sync_refusals)?;
        }
        if !async_refusals.is_empty() {
            self.in_task_log(|me| me.log_kernel_refusals_in_command(&async_refusals))?;
        }
        Ok(())
    }

    /// The refused declaration `consts[i]` replaced as the kernel's refusal `r` says (`addAsAxiom`, `sorry`, dropped).
    fn refusal_fallback(&mut self, r: &crate::kernel::worker::Refusal, name: crate::name::Name, consts: &mut Vec<crate::env::Const>, i: usize) {
        debug_assert_eq!(consts[i].name, name);
        let st = self.m.st();
        if let Some(mut c) = r.fallback.replacement(st, &consts[i]) {
            c.ty = st.persist(c.ty).expect("the persistent segment is full");
            if self.m.env_get(name).is_some() {
                self.m.kernel_holds(c.clone());
                self.refused_consts.push(name);
            }
            consts[i] = c;
        } else {
            consts.remove(i);
        }
    }

    /// A batch of declarations went to the kernel: its refusals' messages follow the messages logged so far.
    pub(crate) fn mark_kernel_batch(&mut self) {
        self.module_messages.kernel_mark = self.module_messages.lines.len();
    }

    /// Record `n`'s kernel-check position (`Elab.async`, `snapshotTasks` marker ID, command messages so far,
    /// sequence order, and Core-local inherited message log).
    pub(super) fn note_decl_kernel(&mut self, n: crate::name::Name) {
        let (async_check, marker_id, seq, inherited_log) = match self.live_add_decl.as_mut() {
            Some(live) => {
                let async_check = live.async_check;
                let marker_id = live.marker_id.take();
                let inherited_log = live.inherited_log.clone();
                let seq = marker_id.unwrap_or_else(|| self.alloc_decl_kernel_seq());
                (async_check, marker_id, seq, inherited_log)
            }
            None => {
                let async_check = self.m.opts().elab_async;
                if let Some(existing_id) = self.sorry_marker_decls.remove(&n) {
                    // `warn_if_declaration_uses_sorry` already emitted the marked check task with
                    // inherited Core messages and the `sorry` warning (`AddDecl.lean:181-198`).
                    (async_check, Some(existing_id), existing_id, None)
                } else {
                    let seq = self.alloc_decl_kernel_seq();
                    // Each native declaration runs inside `with_core_messages` (`Command.lean:292-315`),
                    // so `self.messages.lean` is the declaration's own Core-local message log.
                    let inherited_log = async_check.then(|| self.messages.lean.clone()).flatten();
                    let marker_id = if async_check && self.meta_loaded() && self.push_kernel_check_marker(seq) {
                        Some(seq)
                    } else {
                        None
                    };
                    (async_check, marker_id, seq, inherited_log)
                }
            }
        };
        let msg_pos = self.core_msg_base + self.current_msg_len();
        self.decl_kernel.insert(n, super::DeclKernelPos {
            async_check,
            task_logs_at: self.task_logs.len(),
            marker_id,
            msg_pos,
            seq,
            inherited_log,
        });
    }

    /// Where `addDecl` added the declaration `n`: the current reference.
    pub(super) fn note_added(&mut self, n: crate::name::Name) {
        let reference = self.get_ref().clone();
        self.decl_refs.insert(n, reference);
        if !self.decl_kernel.contains_key(&n) {
            self.note_decl_kernel(n);
        }
        if self.suppress_elab_errors {
            self.suppressed_decls.insert(n);
        }
    }

    /// `Language.Lean.doElab` and `wrapAsyncAsSnapshot` isolate stdout and, by default, stderr together.
    pub(super) fn start_output(&mut self, pos: u32) -> Option<CommandOutput> {
        let stderr = self.scope_option("stderrAsMessages").as_deref() != Some("false");
        self.module_messages.output.replace(CommandOutput { pos, stderr, text: String::new() })
    }

    /// Report a stream's contents as one message at the command or task's start, even on failure.
    pub(super) fn finish_output(&mut self, outer: Option<CommandOutput>) -> R<()> {
        let Some(output) = std::mem::replace(&mut self.module_messages.output, outer) else { return Ok(()) };
        if output.text.is_empty() { return Ok(()); }
        let suppress = std::mem::replace(&mut self.suppress_elab_errors, false);
        let r = self.emit_range(&Syntax::missing(), output.pos, None, Severity::Information, output.text.into(), None);
        self.suppress_elab_errors = suppress;
        r
    }

    /// Writes outside an isolated stream go directly to the module's message lines.
    pub(crate) fn print_console(&mut self, fd: i32, text: &str) {
        if text.is_empty() {
            return;
        }
        if let Some(output) = &mut self.module_messages.output && (fd == 1 || output.stderr) {
            output.text.push_str(text);
            return;
        }
        let (body, open) = match text.strip_suffix('\n') { Some(body) => (body, false), None => (text, true) };
        for line in body.split('\n') {
            self.module_messages.push(line.to_string());
        }
        self.module_messages.open = open;
    }

    pub(crate) fn logged_errors_message(&mut self) -> String {
        let errors = self.command_logged_errors();
        if errors.is_empty() { "elaboration aborted".into() } else { errors.join("\n") }
    }

    pub(crate) fn take_module_messages(&mut self) -> Vec<String> {
        self.command_logged_errors();
        self.module_messages.take()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{env::{Env, Store}, meta::Meta};

    fn elab() -> Elab<Meta> {
        Elab::new(Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default()))
    }

    #[test]
    fn a_positionless_head_token_uses_the_enclosing_reference() {
        use crate::syntax::{Info, Node};
        let mut el = elab();
        let positioned = Syntax::with_info(Node::Atom("x".into()), Info::Synth { pos: 7, end: 8, canonical: true });
        let expanded = Syntax::node(crate::name::Name::ANON, vec![Syntax::atom("generated"), positioned.clone()]);
        assert_eq!(expanded.head_pos(), None);
        el.with_ref(&positioned, |el| el.with_ref(&expanded, |el| {
            assert_eq!(el.get_ref().head_pos(), Some(7));
            Ok(())
        })).unwrap();
        assert_eq!(el.get_ref().head_pos(), None);
    }

    #[test]
    fn saved_branches_keep_their_own_messages_and_failure_state() {
        let mut el = elab();
        let r = Syntax::missing();
        el.log_at(&r, Severity::Information, "first".into()).unwrap();
        let base = el.save_elab();
        el.log_at(&r, Severity::Error, "discard".into()).unwrap();
        let failed = el.save_elab();
        el.restore_elab(&base);
        assert!(!el.has_errors().unwrap());
        el.log_at(&r, Severity::Warning, "keep".into()).unwrap();
        let good = el.save_elab();
        el.restore_elab(&failed);
        assert_eq!(el.command_logged_errors(), ["discard"]);
        el.take_module_messages();
        el.restore_elab(&good);
        el.log_exception(Ex::abort()).unwrap();
        el.log_exception(Ex::abort_tactic()).unwrap();
        assert_eq!(el.take_module_messages(), ["1:0: info: first", "1:0: warning: keep"]);
    }

    #[test]
    fn printed_output_precedes_the_command_messages_verbatim() {
        let mut el = elab();
        let r = Syntax::missing();
        el.log_at(&r, Severity::Information, "first".into()).unwrap();
        el.command_logged_errors();
        el.log_at(&r, Severity::Warning, "own".into()).unwrap();
        el.print_console(1, "a\n\nb");
        el.print_console(2, "c\n");
        el.print_console(1, "d");
        assert_eq!(el.take_module_messages(), ["1:0: info: first", "a", "", "bc", "d1:0: warning: own"]);
    }

    #[test]
    fn the_kernel_mark_ends_with_the_module_messages() {
        let mut el = elab();
        let r = Syntax::missing();
        el.log_at(&r, Severity::Information, "first".into()).unwrap();
        el.command_logged_errors();
        el.mark_kernel_batch();
        el.take_module_messages();
        el.module_messages.insert_at_kernel_mark(vec!["refused".into()]);
        el.log_at(&r, Severity::Warning, "own".into()).unwrap();
        assert_eq!(el.take_module_messages(), ["refused", "1:0: warning: own"]);
    }

    /// Each constant the module adds records where it was added and whether its command suppresses its errors (a
    /// partial command after a parse error), whichever code adds it: the kernel's refusal of the `_simp_1` lemma
    /// `@[simp]` makes for a nameless theorem is suppressed with that command's other errors, whenever it is reported.
    #[test]
    fn an_added_constant_records_its_command_s_suppression_and_reference() {
        use crate::syntax::{Info, Node};
        let mut el = elab();
        let prop = el.m.st.prop();
        let at = Syntax::with_info(Node::Atom("theorem".into()), Info::Synth { pos: 1, end: 8, canonical: true });
        let quiet = el.m.st.names.of("quiet");
        let loud = el.m.st.names.of("loud");
        let axiom = |name| crate::env::Const { name, lparams: Vec::new(), ty: prop, kind: crate::env::Kind::Axiom, unsafe_: false };
        el.with_ref(&at, |el| {
            el.suppress_elab_errors = true;
            el.install_const(axiom(quiet), crate::modules::Exported::AsIs)?;
            el.suppress_elab_errors = false;
            el.install_const(axiom(loud), crate::modules::Exported::AsIs)
        }).unwrap();
        assert!(el.suppressed_decls.contains(&quiet));
        assert!(!el.suppressed_decls.contains(&loud));
        assert_eq!(el.decl_refs[&quiet].head_pos(), Some(1));
        assert_eq!(el.decl_refs[&loud].head_pos(), Some(1));
    }

    // Uses a part of leap-elab that Shomei does not have (its kernel worker, its Lean runtime or its lazily decoded terms).
    #[cfg(any())]
    #[test]
    fn lsp_kernel_refusal_emits_error_and_runs_fallback_when_formatting_fails() {
        use crate::kernel::{report::{Exception, Report}, worker::{Fallback, Refusal, wire_name}};
        use crate::syntax::{Info, Node};
        let mut el = elab();
        let prop = el.m.st.prop();
        let at = Syntax::with_info(Node::Atom("theorem".into()), Info::Synth { pos: 4, end: 11, canonical: true });
        let first = el.m.st.names.of("bad1");
        let second = el.m.st.names.of("bad2");
        el.decl_refs.insert(first, at.clone());
        el.decl_refs.insert(second, at);
        let mut consts = vec![
            crate::env::Const { name: first, lparams: Vec::new(), ty: prop, kind: crate::env::Kind::Axiom, unsafe_: false },
            crate::env::Const { name: second, lparams: Vec::new(), ty: prop, kind: crate::env::Kind::Axiom, unsafe_: false },
        ];
        // `elab()` has no meta layer, so structured `log_kernel_refusal` returns `Err`.
        let report = Report {
            names: Vec::new(),
            levels: Vec::new(),
            terms: Vec::new(),
            locals: Vec::new(),
            bound: 0,
            provisional: Vec::new(),
            exception: Exception::Other("type mismatch".into()),
        };
        let refusals = vec![
            Refusal {
                name: wire_name(&el.m.st.names, first),
                message: "type mismatch".into(),
                report: Some(report),
                fallback: Fallback::None,
            },
            Refusal {
                name: wire_name(&el.m.st.names, second),
                message: "unknown constant".into(),
                report: None,
                fallback: Fallback::None,
            },
        ];
        let msgs = el.report_kernel_refusals_messages(refusals, &mut consts);
        assert_eq!(msgs.len(), 2, "both refusals must produce diagnostics");
        assert!(msgs.iter().all(|m| m.severity == Severity::Error));
        assert_eq!(msgs[0].text(), "(kernel) type mismatch");
        assert_eq!(msgs[1].text(), "(kernel) unknown constant");
        assert!(consts.is_empty(), "refusal_fallback must still drop refused constants");
    }

    // Uses a part of leap-elab that Shomei does not have (its kernel worker, its Lean runtime or its lazily decoded terms).
    #[cfg(any())]
    #[test]
    fn report_kernel_refusals_counts_suppressed_refusals() {
        use crate::kernel::worker::{Fallback, Refusal, wire_name};
        let mut el = elab();
        let prop = el.m.st.prop();
        let a = el.m.st.names.of("suppressed_at_type");
        let b = el.m.st.names.of("suppressed_sorry");
        el.suppressed_decls.insert(a);
        el.suppressed_decls.insert(b);
        let mut consts = vec![
            crate::env::Const { name: a, lparams: Vec::new(), ty: prop, kind: crate::env::Kind::Thm { value: prop.into(), all: crate::env::Block::Alone }, unsafe_: false },
            crate::env::Const { name: b, lparams: Vec::new(), ty: prop, kind: crate::env::Kind::Thm { value: prop.into(), all: crate::env::Block::Alone }, unsafe_: false },
        ];
        let refusals = vec![
            Refusal { name: wire_name(&el.m.st.names, a), message: "type mismatch".into(), report: None, fallback: Fallback::AtType },
            Refusal { name: wire_name(&el.m.st.names, b), message: "bad theorem".into(), report: None, fallback: Fallback::Sorry },
        ];
        let errs = el.report_kernel_refusals(refusals, &mut consts).unwrap();
        assert_eq!(errs.len(), 2, "every refusal must enter the driver's error list");
        assert!(errs[0].contains("suppressed_at_type") && errs[0].contains("type mismatch"));
        assert!(errs[1].contains("suppressed_sorry") && errs[1].contains("bad theorem"));
        assert!(el.take_module_messages().is_empty(), "suppressed diagnostics stay out of module_messages");
        assert!(matches!(consts[0].kind, crate::env::Kind::Axiom));
        assert!(matches!(consts[1].kind, crate::env::Kind::Axiom));
    }

    // Uses a part of leap-elab that Shomei does not have (its kernel worker, its Lean runtime or its lazily decoded terms).
    #[cfg(any())]
    #[test]
    fn report_command_kernel_refusals_logs_error_despite_inherited_reported_errors() {
        use crate::kernel::{report::{Exception, Report}, worker::{Fallback, Refusal, wire_name}};
        use crate::syntax::{Info, Node};
        let mut el = elab();
        let prop = el.m.st.prop();
        let at = Syntax::with_info(Node::Atom("theorem".into()), Info::Synth { pos: 2, end: 9, canonical: true });
        let n = el.m.st.names.of("cmd_bad");
        el.decl_refs.insert(n, at);
        el.effects.consts.push(crate::env::Const { name: n, lparams: Vec::new(), ty: prop, kind: crate::env::Kind::Thm { value: prop.into(), all: crate::env::Block::Alone }, unsafe_: false });
        // Inherited `reported_errors` from an outer task must not hide a refusal in this command's own log.
        el.messages.reported_errors = true;
        let report = Report {
            names: Vec::new(),
            levels: Vec::new(),
            terms: Vec::new(),
            locals: Vec::new(),
            bound: 0,
            provisional: Vec::new(),
            exception: Exception::Other("type mismatch".into()),
        };
        let refusals = vec![Refusal {
            name: wire_name(&el.m.st.names, n),
            message: "type mismatch".into(),
            report: Some(report),
            fallback: Fallback::AtType,
        }];
        el.report_command_kernel_refusals_inner(refusals).unwrap();
        assert_eq!(el.messages.own_errors(), 1, "forwarded command refusal must log an error in its own log");
        let logged: Vec<_> = el.messages.iter().collect();
        assert_eq!(logged[0].text(), "(kernel) type mismatch");
        assert!(matches!(el.effects.consts[0].kind, crate::env::Kind::Axiom));
    }

}
