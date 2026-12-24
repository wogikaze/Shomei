//! Structured trace events retain the local and metavariable context of their message.
use super::{Meta, R, msg_data::MsgData, projection::DiagnosticReader};
use crate::elab::lean_meta::StructuredMessage;
use std::sync::Arc;

#[derive(Clone, Copy)]
pub(crate) enum Class {
    Synth,
    Apply,
    Instances,
    TryResolve,
    Answer,
    Resume,
    UnusedArgs,
    NewAnswer,
    Cache,
    Pending,
    Assign,
    AssignCheckTypes,
    AssignBeforeMkLambda,
    AssignTypeError,
    LevelDefEq,
    LevelDefEqStuck,
    ElabStep,
    ElabStepResult,
    LetToHave,
    LetToHaveDebug,
    FixedParams,
    SplitDebug,
    SplitFailure,
    SplitIf,
    MkIffOfInductiveProp,
    IsDefEq,
    IsDefEqFoApprox,
    IsDefEqOnFailure,
    IsDefEqTransparency,
}

impl Class {
    const ALL: [Self; 29] = [
        Self::Synth, Self::Apply, Self::Instances, Self::TryResolve, Self::Answer,
        Self::Resume, Self::UnusedArgs, Self::NewAnswer, Self::Cache, Self::Pending,
        Self::Assign, Self::AssignCheckTypes, Self::AssignBeforeMkLambda, Self::AssignTypeError,
        Self::LevelDefEq, Self::LevelDefEqStuck, Self::ElabStep, Self::ElabStepResult,
        Self::LetToHave, Self::LetToHaveDebug, Self::FixedParams,
        Self::SplitDebug, Self::SplitFailure, Self::SplitIf, Self::MkIffOfInductiveProp,
        Self::IsDefEq, Self::IsDefEqFoApprox, Self::IsDefEqOnFailure, Self::IsDefEqTransparency,
    ];

    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::Synth => "Meta.synthInstance",
            Self::Apply => "Meta.synthInstance.apply",
            Self::Instances => "Meta.synthInstance.instances",
            Self::TryResolve => "Meta.synthInstance.tryResolve",
            Self::Answer => "Meta.synthInstance.answer",
            Self::Resume => "Meta.synthInstance.resume",
            Self::UnusedArgs => "Meta.synthInstance.unusedArgs",
            Self::NewAnswer => "Meta.synthInstance.newAnswer",
            Self::Cache => "Meta.synthInstance.cache",
            Self::Pending => "Meta.synthPending",
            Self::Assign => "Meta.isDefEq.assign",
            Self::AssignCheckTypes => "Meta.isDefEq.assign.checkTypes",
            Self::AssignBeforeMkLambda => "Meta.isDefEq.assign.beforeMkLambda",
            Self::AssignTypeError => "Meta.isDefEq.assign.typeError",
            Self::LevelDefEq => "Meta.isLevelDefEq",
            Self::LevelDefEqStuck => "Meta.isLevelDefEq.stuck",
            Self::ElabStep => "Elab.step",
            Self::ElabStepResult => "Elab.step.result",
            Self::LetToHave => "Meta.letToHave",
            Self::LetToHaveDebug => "Meta.letToHave.debug",
            Self::FixedParams => "Elab.definition.fixedParams",
            Self::SplitDebug => "split.debug",
            Self::SplitFailure => "split.failure",
            Self::SplitIf => "Meta.Tactic.splitIf",
            Self::MkIffOfInductiveProp => "Meta.MkIffOfInductiveProp",
            Self::IsDefEq => "Meta.isDefEq",
            Self::IsDefEqFoApprox => "Meta.isDefEq.foApprox",
            Self::IsDefEqOnFailure => "Meta.isDefEq.onFailure",
            Self::IsDefEqTransparency => "Meta.isDefEq.transparency",
        }
    }

    /// The class an `inherited` trace class follows when its own option is not set (`registerTraceClass`).
    fn parent(self) -> Option<Self> {
        match self {
            Self::Apply | Self::Instances | Self::TryResolve | Self::Answer | Self::Resume => Some(Self::Synth),
            Self::AssignCheckTypes | Self::AssignBeforeMkLambda | Self::AssignTypeError => Some(Self::Assign),
            Self::LevelDefEqStuck => Some(Self::LevelDefEq),
            Self::ElabStepResult => Some(Self::ElabStep),
            Self::IsDefEqFoApprox | Self::IsDefEqOnFailure | Self::IsDefEqTransparency => Some(Self::IsDefEq),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Options {
    specified: u64,
    enabled: u64,
}

impl Options {
    pub(crate) fn set(&mut self, key: &str, enabled: bool) {
        if let Some(class) = Class::ALL.into_iter().find(|c| c.name() == key) {
            let bit = 1u64 << class as u8;
            self.specified |= bit;
            self.enabled = (self.enabled & !bit) | if enabled { bit } else { 0 };
        }
    }

    pub(crate) fn any_enabled(self) -> bool { self.enabled != 0 }

    pub(crate) fn enabled(self, class: Class) -> bool {
        let bit = 1u64 << class as u8;
        if self.specified & bit != 0 {
            return self.enabled & bit != 0;
        }
        class.parent().is_some_and(|parent| self.enabled(parent))
    }
}

/// Lean's trace result. Zero denotes a plain, uncollapsed trace item.
#[derive(Clone, Copy)]
pub(crate) enum Outcome {
    Message,
    Success,
    Failure,
    Error,
}

pub struct Event {
    pub(crate) class: Class,
    pub message: StructuredMessage,
    pub(crate) outcome: Outcome,
    pub children: Vec<Event>,
    pub start: u64,
    pub stop: u64,
    pub heartbeats: bool,
}

#[derive(Default)]
pub(crate) struct Journal {
    entries: Vec<Event>,
    depth: usize,
}

impl Journal {
    pub(crate) fn take(&mut self) -> Vec<Event> {
        if self.depth == 0 { std::mem::take(&mut self.entries) } else { Vec::new() }
    }
}

impl Meta {
    pub(crate) fn trace_enabled(&self, class: Class) -> bool {
        self.opts.trace_meta.enabled(class)
    }

    fn trace_message(&mut self, data: MsgData) -> StructuredMessage {
        let context = DiagnosticReader::capture(self);
        StructuredMessage::native(context, super::Msg::Data { data: Arc::new(data), context: Vec::new() })
    }

    #[inline]
    pub(crate) fn trace_leaf(&mut self, class: Class, message: impl FnOnce(&mut Self) -> MsgData) {
        if self.trace_enabled(class) {
            let data = message(self);
            let message = self.trace_message(data);
            self.trace_journal.entries.push(Event {
                class, message, outcome: Outcome::Message, children: Vec::new(), start: 0, stop: 0, heartbeats: false,
            });
        }
    }

    #[inline]
    pub(super) fn trace_action<T>(
        &mut self, class: Class, action: impl FnOnce(&mut Self) -> R<T>,
        header: impl FnOnce(&mut Self, &R<T>) -> (MsgData, bool),
    ) -> R<T> {
        let enabled = self.trace_enabled(class);
        let opts = self.opts;
        if !enabled && !opts.trace_profiler {
            return action(self);
        }
        let from = self.trace_journal.entries.len();
        let time = |me: &mut Self| if !opts.trace_profiler { 0 } else if opts.trace_profiler_heartbeats {
            me.heartbeats()
        } else {
            crate::lean_rt::prims::sys::nanos()
        };
        self.trace_journal.depth += 1;
        let start = time(self);
        let result = action(self);
        let stop = time(self);
        self.trace_journal.depth -= 1;
        let unit = if opts.trace_profiler_heartbeats { 1 } else { 1_000_000 };
        if enabled || stop.saturating_sub(start) > opts.trace_profiler_threshold.saturating_mul(unit) {
            let children = self.trace_journal.entries.split_off(from);
            let (data, success) = header(self, &result);
            let message = self.trace_message(data);
            let outcome = match result {
                Err(_) => Outcome::Error,
                Ok(_) if success => Outcome::Success,
                Ok(_) => Outcome::Failure,
            };
            self.trace_journal.entries.push(Event {
                class, message, outcome, children, start, stop, heartbeats: opts.trace_profiler_heartbeats,
            });
        }
        result
    }

    /// The start of a trace node whose action runs outside `Meta` (Lean's `withTraceNode`, its header made after the
    /// action): the position its children start at, `None` when the class is not traced.
    pub(crate) fn trace_open(&mut self, class: Class) -> Option<usize> {
        if !self.trace_enabled(class) {
            return None;
        }
        self.trace_journal.depth += 1;
        Some(self.trace_journal.entries.len())
    }

    /// The end of a node `trace_open` started at `from`: its header, and whether the action succeeded.
    pub(crate) fn trace_close(&mut self, class: Class, from: usize, data: MsgData, ok: bool) {
        self.trace_journal.depth -= 1;
        let children = self.trace_journal.entries.split_off(from);
        let message = self.trace_message(data);
        let outcome = if ok { Outcome::Success } else { Outcome::Error };
        self.trace_journal.entries.push(Event { class, message, outcome, children, start: 0, stop: 0, heartbeats: false });
    }

    /// Lean's `withTraceNodeBefore` for a `Bool` action: the header is built (with its context) before the action
    /// runs, the node marked by the action's result.
    pub(super) fn trace_node_before(
        &mut self, class: Class, header: impl FnOnce(&mut Self) -> R<MsgData>, action: impl FnOnce(&mut Self) -> R<bool>,
    ) -> R<bool> {
        if !self.trace_enabled(class) {
            return action(self);
        }
        let data = header(self)?;
        let message = self.trace_message(data);
        let from = self.trace_journal.entries.len();
        self.trace_journal.depth += 1;
        let result = action(self);
        self.trace_journal.depth -= 1;
        let children = self.trace_journal.entries.split_off(from);
        let outcome = match result {
            Err(_) => Outcome::Error,
            Ok(true) => Outcome::Success,
            Ok(false) => Outcome::Failure,
        };
        self.trace_journal.entries.push(Event { class, message, outcome, children, start: 0, stop: 0, heartbeats: false });
        result
    }
}
