//! The native registrations a layer's environment contains, in application order. Selecting a saved Lean environment
//! changes the visible layers, and the engine replays their registrations from the enclosing overlay's base.
use super::Meta;
use crate::record::{MODULE_LAYER, Record, RecordLayer, RecordLayerMask};
use std::sync::Arc;

/// The engine's entries before the first record a Lean environment layer took at overlay depth `depth`, and every
/// change to them at that depth since, with its layer.
pub struct EntryJournal {
    depth: usize,
    base: Arc<super::localinst::EntriesSnapshot>,
    takes: im::Vector<(RecordLayer, Take)>,
    hidden: RecordLayerMask,
    /// Outer `xcache` stashed when a non-module Lean layer first alters instances, reducibility or unification hints,
    /// restored if `select_record_layers` or `exit_entries` hides every such layer (e.g. `withoutModifyingEnv`).
    base_xcache: Option<super::xcache::XCache>,
    base_xcache_dirty: bool,
}

impl Clone for EntryJournal {
    fn clone(&self) -> Self {
        Self {
            depth: self.depth,
            base: self.base.clone(),
            takes: self.takes.clone(),
            hidden: self.hidden.clone(),
            base_xcache: None,
            base_xcache_dirty: self.base_xcache_dirty,
        }
    }
}

fn take_affects_synth(t: &Take) -> bool {
    matches!(t, Take::Entry(
        Record::Instance { .. }
        | Record::DefaultInstance { .. }
        | Record::Reducibility { .. }
        | Record::UnificationHint { .. }
    ))
}

/// A change to the engine's entries: a record (`add_held_entry`), a local simp record down to the scope at a depth
/// (`Core::add_local_simp_entry`), a simp set's local erasure of declarations in their directions (`Core::erase_simp`), the end of the
/// local simp entries from a depth on (`Core::leave_local_simp_scope`).
#[derive(Clone)]
pub enum Take {
    Entry(Record),
    LocalSimp(Record, usize),
    EraseSimp { set: crate::name::Name, origins: std::sync::Arc<[(crate::name::Name, bool)]>, depth: usize },
    LeaveSimpScope(usize),
}

impl Meta {
    /// Take records in `layer` from now on: the layer before and whether it had taken a record, for
    /// `leave_record_layer`.
    pub fn enter_record_layer(&mut self, layer: RecordLayer) -> (RecordLayer, bool) {
        (std::mem::replace(&mut self.record_layer, layer), std::mem::replace(&mut self.layer_used, false))
    }

    /// Go back to the layer `enter_record_layer` left: whether the layer it entered took a record.
    pub fn leave_record_layer(&mut self, outer: (RecordLayer, bool)) -> bool {
        self.record_layer = outer.0;
        std::mem::replace(&mut self.layer_used, outer.1)
    }

    /// The layer the native scope's local entries are taken in (`crate::elab::local_entries`): the current one, which
    /// has taken an entry once a Lean layer.
    pub fn local_entry_layer(&mut self) -> RecordLayer {
        if self.record_layer != MODULE_LAYER {
            self.layer_used = true;
        }
        self.record_layer
    }

    /// Take record `r` of layer `layer` in force.
    pub(crate) fn take_entry(&mut self, layer: RecordLayer, r: &Record) {
        self.take(layer, Take::Entry(r.clone()));
    }

    /// A journal entry inherited by an enclosing overlay, active according to the selected environment.
    pub(crate) fn take_overlay_entry(&mut self, layer: RecordLayer, r: &Record, visible: bool) {
        self.take_in_view(layer, Take::Entry(r.clone()), visible);
    }

    /// Make change `t` of layer `layer` to the entries, journaled at the overlay depth once a Lean layer has made one
    /// there: whether it changed them.
    pub(crate) fn take(&mut self, layer: RecordLayer, t: Take) -> bool {
        self.take_in_view(layer, t, true)
    }

    fn take_in_view(&mut self, layer: RecordLayer, t: Take, visible: bool) -> bool {
        self.promote_simp_only();
        let depth = self.overlay_entries.len();
        let journaled = self.entry_journals.last().is_some_and(|j| j.depth == depth);
        if layer != MODULE_LAYER {
            if layer == self.record_layer {
                self.layer_used = true;
            }
            if !journaled {
                let base = Arc::new(self.save_entries());
                self.entry_journals.push(EntryJournal {
                    depth, base, takes: im::Vector::new(), hidden: RecordLayerMask::default(),
                    base_xcache: None, base_xcache_dirty: false,
                });
            }
        }
        if visible && take_affects_synth(&t) && (journaled || layer != MODULE_LAYER) {
            if layer == MODULE_LAYER {
                let journal = self.entry_journals.last_mut().expect("the overlay depth's journal");
                journal.base_xcache = None;
                journal.base_xcache_dirty = true;
            } else {
                let stash = {
                    let journal = self.entry_journals.last().expect("the overlay depth's journal");
                    journal.base_xcache.is_none() && !journal.base_xcache_dirty
                };
                if stash {
                    let layered = self.layer_xcache(&t);
                    let prev = std::mem::replace(&mut self.xcache, layered);
                    self.entry_journals.last_mut().expect("the overlay depth's journal").base_xcache = Some(prev);
                }
            }
        }
        let changed = visible && self.apply_take(&t);
        if journaled || layer != MODULE_LAYER {
            let journal = self.entry_journals.last_mut().expect("the overlay depth's journal");
            if !visible { journal.hidden.set(layer, false); }
            journal.takes.push_back((layer, t));
        }
        changed
    }

    fn apply_take(&mut self, t: &Take) -> bool {
        match t {
            Take::Entry(r) => {
                self.apply_entry(r);
                true
            }
            &Take::LocalSimp(ref r, depth) => {
                let modules = self.modules.as_ref().expect("local simp outside a module");
                let module = modules.current.expect("local simp outside a module");
                self.environment_generation += 1;
                self.info.apply_record(&mut self.st.names, r, module, Some(depth), true);
                true
            }
            Take::EraseSimp { set, origins, depth } => {
                let (set, depth, origins) = (*set, *depth, origins.to_vec());
                let module = self.modules.as_ref().and_then(|modules| modules.current).unwrap_or(crate::info::ALWAYS);
                self.environment_generation += 1;
                self.info.erase_simp(set, depth, module, origins);
                true
            }
            &Take::LeaveSimpScope(depth) => {
                self.environment_generation += 1;
                self.info.leave_local_simp_scope(depth);
                true
            }
        }
    }

    /// The answers in force once a Lean layer's first change `t` to instances, reducibility or unification hints
    /// applies over the outer ones: a status change of a constant leaves in force the answers found before the constant
    /// existed, as Lean's declaration change log does (`checkDeclChangeLog`); other changes start the layer afresh.
    fn layer_xcache(&self, t: &Take) -> super::xcache::XCache {
        match t {
            Take::Entry(Record::Reducibility { name, .. }) => {
                let cut = self.env.index_of(*name).unwrap_or_else(|| self.env.len());
                let mut kept = self.xcache.clone();
                kept.keep_older_than(cut);
                kept
            }
            _ => self.xcache.environment(),
        }
    }

    /// End the innermost overlay's journal and return the view for its records that go to the parent.
    pub(crate) fn close_entry_journal(&mut self, depth: usize) -> (RecordLayerMask, Option<super::xcache::XCache>) {
        if self.entry_journals.last().is_some_and(|j| j.depth > depth) {
            let j = self.entry_journals.pop().expect("an overlay journal");
            return (j.hidden, j.base_xcache);
        }
        (RecordLayerMask::default(), None)
    }

    /// Whether `select_record_layers` would replay the innermost overlay's journal from its base snapshot.
    pub fn would_select_record_layers(&self, visibility: &dyn Fn(RecordLayer) -> Option<bool>) -> bool {
        let depth = self.overlay_entries.len();
        self.entry_journals.last().is_some_and(|j| {
            j.depth == depth && j.takes.iter().any(|&(l, _)| {
                visibility(l).is_some_and(|selected| j.hidden.sees(l) != selected)
            })
        })
    }

    /// Restore the native registrations of the layers the selected environment sees.
    pub fn select_record_layers(&mut self, visibility: &dyn Fn(RecordLayer) -> Option<bool>) -> bool {
        let depth = self.overlay_entries.len();
        let changed = |j: &EntryJournal| j.takes.iter().any(|&(l, _)| {
            visibility(l).is_some_and(|selected| j.hidden.sees(l) != selected)
        });
        debug_assert!(self.entry_journals.iter().filter(|j| j.depth < depth).all(|j| !changed(j)),
            "a selected layer's records outside the innermost overlay");
        let Some(journal) = self.entry_journals.last_mut().filter(|j| j.depth == depth && changed(j)) else {
            return false;
        };
        let prev_hidden = journal.hidden.clone();
        for &(layer, _) in &journal.takes {
            if let Some(selected) = visibility(layer) { journal.hidden.set(layer, selected); }
        }
        let (base, takes, hidden) = (journal.base.clone(), journal.takes.clone(), journal.hidden.clone());
        let synth_changed = takes.iter().any(|(layer, t)| {
            prev_hidden.sees(*layer) != hidden.sees(*layer) && take_affects_synth(t)
        });
        let visible_affects_synth = takes.iter().any(|(layer, t)| hidden.sees(*layer) && take_affects_synth(t));
        // Selecting the layers back after a selection without them (a read of an earlier environment) starts from the
        // outer answers again, as their first change did.
        let from_outer = synth_changed && visible_affects_synth && journal.base_xcache.is_none() && !journal.base_xcache_dirty
            && !takes.iter().any(|(layer, t)| prev_hidden.sees(*layer) && take_affects_synth(t));
        let restored_xcache = if !synth_changed {
            let env = self.xcache.environment();
            Some(std::mem::replace(&mut self.xcache, env))
        } else if !visible_affects_synth {
            journal.base_xcache.take()
        } else if from_outer {
            let mut layered: Option<super::xcache::XCache> = None;
            for (layer, t) in &takes {
                if !hidden.sees(*layer) || !take_affects_synth(t) { continue; }
                match (t, &mut layered) {
                    (Take::Entry(Record::Reducibility { name, .. }), Some(kept)) => {
                        let cut = self.env.index_of(*name).unwrap_or_else(|| self.env.len());
                        kept.keep_older_than(cut);
                    }
                    (_, None) => layered = Some(self.layer_xcache(t)),
                    _ => {
                        layered = Some(self.xcache.environment());
                        break;
                    }
                }
            }
            let layered = layered.expect("a visible change to instances");
            let outer = std::mem::replace(&mut self.xcache, layered);
            self.entry_journals.last_mut().expect("the overlay depth's journal").base_xcache = Some(outer);
            let env = self.xcache.environment();
            Some(std::mem::replace(&mut self.xcache, env))
        } else {
            None
        };
        let scope = self.local.scope.clone();
        let hints_before = self.info.unification_hints.version();
        self.restore_entries((*base).clone());
        for (layer, t) in &takes {
            if hidden.sees(*layer) { self.apply_take(t); }
        }
        self.set_instance_scope(&scope);
        if self.info.unification_hints.version() != hints_before {
            self.unification_hints_changed();
        }
        if let Some(mut xc) = restored_xcache {
            xc.red_version = self.info.red.version();
            self.xcache = xc;
        }
        self.environment_generation += 1;
        true
    }

    /// The records taken so far are the module's: no Lean environment layer drops them any more.
    pub fn settle_record_layers(&mut self) {
        if !self.entry_journals.is_empty() {
            self.entry_journals = Default::default();
        }
    }
}
