//! Scoped entries and native macros in the layers of the environments that contain them. The projected
//! entries stay shared with the engine, and the journal keeps entries when another environment is selected.
use crate::record::{MODULE_LAYER, RecordLayer};
use std::sync::Arc;

#[derive(Clone, Debug)]
pub struct LocalEntries<T> {
    items: Arc<Vec<T>>,
    /// The layer of each item, empty while every item is the module's.
    layers: Arc<Vec<RecordLayer>>,
    /// Insertion order while earlier environments can still restore entries that were taken out of `items`.
    journal: Option<Arc<Vec<LocalEntry<T>>>>,
}

#[derive(Clone, Debug)]
struct LocalEntry<T> {
    layer: RecordLayer,
    item: T,
    visible: bool,
}

impl<T> Default for LocalEntries<T> {
    fn default() -> Self {
        LocalEntries { items: Arc::new(Vec::new()), layers: Arc::new(Vec::new()), journal: None }
    }
}

impl<T> std::ops::Deref for LocalEntries<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.items
    }
}

impl<T: Clone> LocalEntries<T> {
    /// The module's entries `items`.
    pub fn of_module(items: Vec<T>) -> Self {
        LocalEntries { items: Arc::new(items), layers: Arc::new(Vec::new()), journal: None }
    }

    /// The entries as one shared vector.
    pub fn shared(&self) -> &Arc<Vec<T>> {
        &self.items
    }

    pub fn push(&mut self, item: T, layer: RecordLayer) {
        self.push_in_view(item, layer, true);
    }

    fn push_in_view(&mut self, item: T, layer: RecordLayer, visible: bool) {
        if self.journal.is_none() && !visible {
            self.journal = Some(Arc::new(self.entries().collect()));
        }
        if let Some(journal) = &mut self.journal {
            Arc::make_mut(journal).push(LocalEntry { layer, item: item.clone(), visible });
        }
        if !visible {
            return;
        }
        if layer != MODULE_LAYER || !self.layers.is_empty() {
            if self.layers.is_empty() {
                self.layers = Arc::new(vec![MODULE_LAYER; self.items.len()]);
            }
            Arc::make_mut(&mut self.layers).push(layer);
        }
        Arc::make_mut(&mut self.items).push(item);
    }

    fn entries(&self) -> impl Iterator<Item = LocalEntry<T>> + '_ {
        let visible = self.journal.is_none().then_some(&self.items[..]).unwrap_or_default();
        visible.iter().enumerate()
            .map(|(i, item)| LocalEntry {
                layer: self.layers.get(i).copied().unwrap_or(MODULE_LAYER), item: item.clone(), visible: true,
            }).chain(self.journal.iter().flat_map(|journal| journal.iter().cloned()))
    }

    /// Position of the next entry, including entries of suspended environments.
    pub(super) fn mark(&self) -> usize {
        self.journal.as_ref().map_or(self.items.len(), |journal| journal.len())
    }

    /// The entries from the saved position on.
    pub fn since(&self, n: usize) -> Self {
        let mut out = Self::default();
        for entry in self.entries().skip(n) {
            out.push_in_view(entry.item, entry.layer, entry.visible);
        }
        out
    }

    /// Add the entries of `other` after these.
    pub fn append(&mut self, other: &Self) {
        for entry in other.entries() {
            self.push_in_view(entry.item, entry.layer, entry.visible);
        }
    }

    /// The entries `keep` accepts, each in its layer.
    pub fn filtered(&self, keep: impl Fn(&T) -> bool) -> Self {
        let mut out = Self::default();
        for entry in self.entries().filter(|entry| keep(&entry.item)) {
            out.push_in_view(entry.item, entry.layer, entry.visible);
        }
        out
    }

    /// Project the active entries in insertion order, preserving the entries of suspended layers.
    pub fn select_layers(&mut self, visibility: &dyn Fn(RecordLayer) -> Option<bool>) {
        let changed = match &self.journal {
            Some(journal) => journal.iter().any(|x| visibility(x.layer).is_some_and(|v| v != x.visible)),
            None => self.layers.iter().any(|&layer| visibility(layer) == Some(false)),
        };
        if !changed { return; }
        let mut journal = self.journal.take().unwrap_or_else(|| Arc::new(self.entries().collect()));
        for entry in Arc::make_mut(&mut journal) {
            if let Some(visible) = visibility(entry.layer) { entry.visible = visible; }
        }
        let (items, layers): (Vec<T>, Vec<RecordLayer>) = journal.iter().filter(|x| x.visible).map(|x| (x.item.clone(), x.layer)).unzip();
        let layers = if layers.iter().all(|&l| l == MODULE_LAYER) { Vec::new() } else { layers };
        self.journal = (items.len() < journal.len()).then_some(journal);
        self.items = Arc::new(items);
        self.layers = Arc::new(layers);
    }

    pub(super) fn settle_layers(&mut self) { self.journal = None; }
}

impl<C: crate::core::Core> super::Elab<C> {
    /// Activate namespace `ns` in the scope, in the current environment layer.
    pub(crate) fn scope_open(&mut self, ns: crate::name::Name) {
        let layer = self.m.local_entry_layer();
        self.scope.open_namespace(ns, self.m.info(), layer);
        self.m.set_reducibility_scope(self.scope.red_scope.shared());
    }

    pub(super) fn scope_reducibility(&mut self, name: crate::name::Name, status: crate::info::Red) {
        let entry = crate::info::RedScopeEvent {
            after: self.m.info().red.extra_len(), change: crate::info::RedScopeChange::Local(name, status),
        };
        self.scope.red_scope.push(entry, self.m.local_entry_layer());
        self.m.set_reducibility_scope(self.scope.red_scope.shared());
    }

    /// An operation on the scope's active instances, in the current environment layer.
    pub(crate) fn scope_instance_event(&mut self, action: crate::info::InstanceScopeAction) {
        let layer = self.m.local_entry_layer();
        self.scope.instance_event(self.m.info(), action, layer);
    }

    /// Restore the scoped entries of the selected environment at every open scope.
    pub(crate) fn select_scope_layers(&mut self, visibility: &dyn Fn(RecordLayer) -> Option<bool>) {
        self.scope.select_layers(visibility);
        for outer in &mut self.scopes {
            outer.saved.select_layers(visibility);
        }
        self.m.set_reducibility_scope(self.scope.red_scope.shared());
    }

    /// Keep the scoped entries and native macros the module's environment selected.
    pub(super) fn settle_scope_layers(&mut self) {
        self.scope.settle_layers();
        for outer in &mut self.scopes { outer.saved.settle_layers(); }
        self.module_macros.settle_layers();
    }

    /// Restore the syntax the selected environment contains, including the parser state.
    pub(crate) fn select_syntax_layers(&mut self, visibility: &dyn Fn(RecordLayer) -> Option<bool>) -> Result<(), String> {
        self.module_macros.select_layers(visibility);
        self.effects.parser.retain(|p| visibility(p.layer()) != Some(false));
        let Some(mut frontend) = self.parser_frontend.take() else { return Ok(()) };
        let r = frontend.select_layers(self, visibility);
        self.parser_frontend = Some(frontend);
        r
    }

}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn entries_follow_the_selected_layers() {
        let mut e = LocalEntries::default();
        e.push(1, 3);
        e.push(2, MODULE_LAYER);
        e.push(3, 4);
        assert_eq!(&*e.since(1), &[2, 3]);
        e.select_layers(&|l| (l == 3).then_some(false));
        assert_eq!(&*e, &[2, 3]);
        e.select_layers(&|l| (l == 4).then_some(false));
        assert_eq!(&*e, &[2]);
        e.push(5, MODULE_LAYER);
        e.select_layers(&|l| (l != MODULE_LAYER).then_some(true));
        assert_eq!(&*e, &[1, 2, 3, 5]);
    }
}
