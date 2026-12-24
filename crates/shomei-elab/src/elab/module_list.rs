use rustc_hash::FxHashMap;
use std::cell::RefCell;
use std::sync::Arc;

pub(super) enum ListKind { Declarations, Lemmas, Matchers }

#[derive(Default)]
struct Marks {
    next: usize,
    active: FxHashMap<usize, [usize; 3]>,
}

/// The marks held by the running tasks, including tasks suspended on other fibers.
#[derive(Clone, Default)]
pub(super) struct ModuleMarks(Arc<RefCell<Marks>>);

impl ModuleMarks {
    pub(super) fn mark(&self, lengths: [usize; 3]) -> TaskEntryMark {
        let mut marks = self.0.borrow_mut();
        let id = marks.next;
        marks.next += 1;
        marks.active.insert(id, lengths);
        TaskEntryMark { marks: self.clone(), id }
    }

    fn update(&self, list: &ListKind, update: impl Fn(usize) -> usize) {
        let index = match list { ListKind::Declarations => 0, ListKind::Lemmas => 1, ListKind::Matchers => 2 };
        for positions in self.0.borrow_mut().active.values_mut() {
            positions[index] = update(positions[index]);
        }
    }
}

pub(super) struct TaskEntryMark {
    marks: ModuleMarks,
    id: usize,
}

impl TaskEntryMark {
    pub(super) fn positions(&self) -> [usize; 3] {
        self.marks.0.borrow().active[&self.id]
    }
}

impl Drop for TaskEntryMark {
    fn drop(&mut self) {
        self.marks.0.borrow_mut().active.remove(&self.id);
    }
}

/// A list of module entries. Each running task keeps a mark separating the entries it began with from later ones.
/// Removing an entry also removes it from the prefix of every live mark that included it.
pub struct ModuleList<T> {
    entries: Vec<T>,
    marks: ModuleMarks,
    kind: ListKind,
}

impl<T> std::ops::Deref for ModuleList<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        &self.entries
    }
}

impl<T> ModuleList<T> {
    pub(super) fn new(marks: &ModuleMarks, kind: ListKind) -> Self {
        Self { entries: Vec::new(), marks: marks.clone(), kind }
    }

    pub fn push(&mut self, entry: T) {
        self.entries.push(entry);
    }

    pub fn extend(&mut self, entries: impl IntoIterator<Item = T>) {
        self.entries.extend(entries);
    }

    pub fn clear(&mut self) {
        self.truncate(0);
    }

    pub(super) fn truncate(&mut self, len: usize) {
        self.entries.truncate(len);
        self.marks.update(&self.kind, |mark| mark.min(len));
    }

    pub(crate) fn take(&mut self) -> Vec<T> {
        self.marks.update(&self.kind, |_| 0);
        std::mem::take(&mut self.entries)
    }

    pub(super) fn drain_from(&mut self, start: usize) -> std::vec::Drain<'_, T> {
        let drain = self.entries.drain(start..);
        self.marks.update(&self.kind, |mark| mark.min(start));
        drain
    }

    pub(super) fn splice_at(&mut self, index: usize, entries: impl IntoIterator<Item = T>) {
        let index = index.min(self.entries.len());
        let before = self.entries.len();
        self.entries.splice(index..index, entries);
        let added = self.entries.len() - before;
        if added > 0 {
            self.marks.update(&self.kind, |mark| if mark >= index { mark + added } else { mark });
        }
    }

    pub(super) fn replace_all(&mut self, entries: Vec<T>) {
        let len = entries.len();
        self.entries = entries;
        self.marks.update(&self.kind, |mark| mark.min(len));
    }

    pub(super) fn extract_from(&mut self, start: usize, mut remove: impl FnMut(&T) -> bool) -> impl Iterator<Item = T> {
        let mut position = start;
        let marks = &self.marks;
        let kind = &self.kind;
        self.entries.extract_if(start.., move |entry| {
            if remove(entry) {
                marks.update(kind, |mark| mark - usize::from(mark > position));
                true
            } else {
                position += 1;
                false
            }
        })
    }

}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn task_marks_follow_entries_removed_while_either_task_runs() {
        let marks = ModuleMarks::default();
        let mut entries = ModuleList::new(&marks, ListKind::Declarations);
        entries.extend([1, 2, 3]);
        let first = marks.mark([entries.len(), 0, 0]);
        entries.extend([4, 5]);
        let second = marks.mark([entries.len(), 0, 0]);

        drop(first);
        entries.extract_from(3, |entry| *entry == 4).for_each(drop);
        assert_eq!(second.positions()[0], 4);
        entries.truncate(2);
        assert_eq!(second.positions()[0], 2);
        entries.push(6);
        assert_eq!(&entries[second.positions()[0]..], &[6]);
    }
}
