//! A diagnostic bookmarks the native metavariable trail. When rollback discards the part
//! a live bookmark refers to, the bookmarks share the writes that undo removed.
use super::{Delayed, MKind, MVarDecl, Meta, Undo};
use crate::{expr::Expr, level::Level, name::Name};
use rustc_hash::FxHashMap;
use std::{cell::OnceCell, fmt, hash::{Hash, Hasher}, sync::{Arc, Weak}};

#[derive(Clone)]
pub(crate) struct Version(Arc<Bookmark>);

impl PartialEq for Version {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for Version {}

impl Hash for Version {
    fn hash<H: Hasher>(&self, state: &mut H) {
        Arc::as_ptr(&self.0).hash(state);
    }
}

impl fmt::Debug for Version {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Version").field(&self.0.trail).finish()
    }
}

struct Bookmark {
    trail: usize,
    branch: OnceCell<Branch>,
}

struct Branch {
    ancestor: Version,
    writes: Arc<[Change]>,
    start: usize,
}

#[derive(Default)]
pub(super) struct Versions(Vec<(usize, Weak<Bookmark>)>);

impl Versions {
    pub(super) fn capture(&mut self, trail: usize) -> Version {
        while let Some((position, bookmark)) = self.0.last() {
            if let Some(bookmark) = bookmark.upgrade() {
                if *position == trail { return Version(bookmark); }
                break;
            }
            self.0.pop();
        }
        let bookmark = Arc::new(Bookmark { trail, branch: OnceCell::new() });
        self.0.push((trail, Arc::downgrade(&bookmark)));
        Version(bookmark)
    }

    pub(super) fn rollback(&mut self, trail: usize) -> Option<Rollback> {
        let mut bookmarks = Vec::new();
        while self.0.last().is_some_and(|(position, _)| *position > trail) {
            if let Some(bookmark) = self.0.pop().unwrap().1.upgrade() {
                bookmarks.push(bookmark);
            }
        }
        bookmarks.reverse();
        (!bookmarks.is_empty()).then(|| Rollback { bookmarks, sealed: Vec::new(), writes: Vec::new() })
    }
}

pub(super) struct Rollback {
    bookmarks: Vec<Arc<Bookmark>>,
    sealed: Vec<(Arc<Bookmark>, usize)>,
    writes: Vec<Change>,
}

impl Rollback {
    pub(super) fn record(&mut self, m: &Meta, undo: &Undo) {
        if self.bookmarks.last().is_some_and(|b| b.trail == m.trail.len() + 1) {
            self.sealed.push((self.bookmarks.pop().unwrap(), self.writes.len()));
        }
        if !self.sealed.is_empty() && let Some(value) = Change::after(m, undo) {
            self.writes.push(value);
        }
    }

    pub(super) fn finish(self, versions: &mut Versions, trail: usize) {
        if self.sealed.is_empty() { return; }
        let ancestor = versions.capture(trail);
        let writes: Arc<[Change]> = self.writes.into();
        for (bookmark, start) in self.sealed {
            let branch = Branch { ancestor: ancestor.clone(), writes: writes.clone(), start };
            assert!(bookmark.branch.set(branch).is_ok(), "a live version is sealed once");
        }
    }
}

impl Meta {
    pub(super) fn tactic_owner(&self) -> usize {
        self.tactic_owners.last().map_or(0, |&(_, owner)| owner)
    }

    /// The initial declaration is owner zero. A nested declaration is named by the
    /// position of its first range, even if its parent has allocated nothing yet.
    pub(crate) fn enter_tactic_scope(&mut self) -> usize {
        let outer = self.tactic_owner();
        self.tactic_owners.push((self.mvars.len() as u32, self.tactic_owners.len() + 1));
        outer
    }

    pub(crate) fn leave_tactic_scope(&mut self, outer: usize) {
        self.tactic_owners.push((self.mvars.len() as u32, outer));
    }

    fn tactic_start(&self, owner: usize) -> u32 {
        if owner == 0 { 0 } else { self.tactic_owners[owner - 1].0 }
    }

    fn tactic_owns(&self, owner: usize, i: u32) -> bool {
        let end = self.tactic_owners.partition_point(|&(start, _)| start <= i);
        self.tactic_owners[..end].last().map_or(0, |&(_, id)| id) == owner
    }
}

impl Version {
    pub(super) fn trail_position(&self) -> usize {
        self.0.trail
    }

    pub(super) fn bindings(&self, m: &Meta) -> Bindings {
        let mut cursor = self;
        let mut branches = Vec::new();
        while let Some(branch) = cursor.0.branch.get() {
            branches.push(branch);
            cursor = &branch.ancestor;
        }
        let mut bindings = Bindings::default();
        for undo in m.trail[cursor.0.trail..].iter().rev() {
            if let Some(value) = Change::before(undo) {
                bindings.apply(m, &value);
            }
        }
        for branch in branches.into_iter().rev() {
            for value in branch.writes[branch.start..].iter().rev() {
                bindings.apply(m, value);
            }
        }
        bindings
    }

    pub(super) fn indexed<'a>(&'a self, m: &Meta, history: &'a mut History) -> Indexed<'a> {
        let mut cursor = self;
        let mut branches = smallvec::SmallVec::new();
        while let Some(branch) = cursor.0.branch.get() {
            history.branches.entry(branch.writes.as_ptr()).or_insert_with(|| {
                let mut index = Index::default();
                for (pos, write) in branch.writes.iter().enumerate().rev() {
                    index.add(write.variable(), pos);
                }
                (branch.writes.clone(), index)
            });
            branches.push(branch);
            cursor = &branch.ancestor;
        }
        let from = cursor.0.trail;
        history.sync(m);
        for pos in (from..history.floor).rev() {
            if let Some(var) = undo_variable(&m.trail[pos]) {
                history.live.add(var, pos);
            }
        }
        history.floor = history.floor.min(from);
        Indexed { from, branches, history }
    }

    /// Local-bearing expression metavariable assignments owned by the declaration at this version.
    /// Maintained lazily along the trail so elaboration pays nothing when no tactic info is projected,
    /// and kept incrementally synced across trail mutations and rollbacks so adjacent live conversions
    /// preserve structural sharing of the `im::OrdMap`.
    pub(super) fn fvar_assignments(&self, m: &Meta, history: &mut History, owner: usize, limit: u32) -> im::OrdMap<u32, Expr> {
        let mut cursor = self;
        let mut branches = smallvec::SmallVec::<[&Branch; 4]>::new();
        while let Some(branch) = cursor.0.branch.get() {
            branches.push(branch);
            cursor = &branch.ancestor;
        }
        let from = cursor.0.trail;
        history.sync(m);
        let ex = &m.st.ex;
        if history.fvars.as_ref().is_some_and(|h| h.owner != owner) {
            history.fvars = None;
        }
        let fvars = history.fvars.get_or_insert_with(|| FVarHistory::new(m, owner));
        while fvars.cursor > 0 && fvars.log[fvars.cursor - 1].pos >= from {
            fvars.cursor -= 1;
            let step = &fvars.log[fvars.cursor];
            match step.before {
                Some(e) => { fvars.cursor_map.insert(step.mvar, e); }
                None => { fvars.cursor_map.remove(&step.mvar); }
            }
        }
        while fvars.cursor < fvars.log.len() && fvars.log[fvars.cursor].pos < from {
            let step = &fvars.log[fvars.cursor];
            match step.after {
                Some(e) => { fvars.cursor_map.insert(step.mvar, e); }
                None => { fvars.cursor_map.remove(&step.mvar); }
            }
            fvars.cursor += 1;
        }
        let mut map = fvars.cursor_map.clone();
        for branch in branches.into_iter().rev() {
            for change in branch.writes[branch.start..].iter().rev() {
                if let Change::Assignment(i, val) = *change && m.tactic_owns(owner, i) {
                    match val.filter(|&e| ex.has_fvar(e)) {
                        Some(e) => { map.insert(i, e); }
                        None => { map.remove(&i); }
                    }
                }
            }
        }
        if map.get_max().is_some_and(|&(k, _)| k >= limit) {
            map = map.split(&limit).0;
        }
        map
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Variable {
    Expr(u32),
    Level(u32),
}

fn undo_variable(undo: &Undo) -> Option<Variable> {
    Some(match *undo {
        Undo::Assign(i) | Undo::SetAssignment(i, _) | Undo::Reassign(i, _)
        | Undo::Delayed(i, _) | Undo::Kind(i, _) | Undo::UserName(i, _) | Undo::Redeclare(i, _) => Variable::Expr(i),
        Undo::LAssign(i, _) | Undo::LReassign(i, _) | Undo::LRedeclare(i, _) => Variable::Level(i),
        Undo::Zeta(..) => return None,
    })
}

#[derive(Default)]
struct Index(FxHashMap<Variable, smallvec::SmallVec<[usize; 2]>>);

impl Index {
    fn add(&mut self, variable: Variable, pos: usize) {
        self.0.entry(variable).or_default().push(pos);
    }

    fn writes(&self, variable: Variable, from: usize) -> impl Iterator<Item = usize> {
        self.0.get(&variable).into_iter().flatten().copied().take_while(move |&pos| pos >= from)
    }
}

struct FVarStep {
    pos: usize,
    mvar: u32,
    before: Option<Expr>,
    after: Option<Expr>,
}

struct FVarHistory {
    owner: usize,
    root_state_id: u64,
    undo_epoch: u64,
    tip_len: usize,
    tip_map: im::OrdMap<u32, Expr>,
    /// Fvar-bearing assignment transitions along `m.trail[0..tip_len]`, sorted by increasing `pos`.
    log: Vec<FVarStep>,
    /// Index in `0..=log.len()`: `cursor_map` is the state immediately after `log[0..cursor]`.
    cursor: usize,
    cursor_map: im::OrdMap<u32, Expr>,
}

impl FVarHistory {
    fn new(m: &Meta, owner: usize) -> Self {
        let ex = &m.st.ex;
        let mut tip_map = im::OrdMap::new();
        for (i, &slot) in m.massign.iter().enumerate().skip(m.tactic_start(owner) as usize) {
            if let Some(e) = slot && ex.has_fvar(e) && m.tactic_owns(owner, i as u32) {
                tip_map.insert(i as u32, e);
            }
        }
        let mut log = Vec::new();
        Self::collect_steps(m, owner, 0, &mut log);
        let cursor = log.len();
        let cursor_map = tip_map.clone();
        Self {
            owner,
            root_state_id: m.root_state_id(),
            undo_epoch: m.undo_epoch,
            tip_len: m.trail.len(),
            tip_map,
            log,
            cursor,
            cursor_map,
        }
    }

    /// Append all fvar-bearing assignment transitions in `m.trail[from..m.trail.len()]` in increasing `pos` order.
    fn collect_steps(m: &Meta, owner: usize, from: usize, out: &mut Vec<FVarStep>) {
        let to = m.trail.len();
        if from >= to { return; }
        let ex = &m.st.ex;
        let start = out.len();
        let mut next_assign: FxHashMap<u32, Option<Expr>> = FxHashMap::default();
        for pos in (from..to).rev() {
            let (i, before) = match m.trail[pos] {
                Undo::Assign(i) => (i, None),
                Undo::SetAssignment(i, old) | Undo::Reassign(i, old) => (i, Some(old)),
                _ => continue,
            };
            if i < m.tactic_start(owner) || !m.tactic_owns(owner, i) { continue; }
            let after = next_assign.insert(i, before).unwrap_or_else(|| m.assignment(i));
            let before_fvar = before.filter(|&e| ex.has_fvar(e));
            let after_fvar = after.filter(|&e| ex.has_fvar(e));
            if before_fvar != after_fvar {
                out.push(FVarStep { pos, mvar: i, before: before_fvar, after: after_fvar });
            }
        }
        out[start..].reverse();
    }

    /// Incrementally rewind and advance `tip_map` and `log` to match `m`. Returns `false` if `m` was reset
    /// or its root state invalidated outside the trail.
    fn sync(&mut self, m: &Meta) -> bool {
        if self.root_state_id != m.root_state_id() {
            return false;
        }
        let common = m.unchanged_trail_prefix(self.undo_epoch, self.tip_len);
        let mut changed = false;
        while self.log.last().is_some_and(|step| step.pos >= common) {
            let step = self.log.pop().unwrap();
            match step.before {
                Some(e) => { self.tip_map.insert(step.mvar, e); }
                None => { self.tip_map.remove(&step.mvar); }
            }
            changed = true;
        }
        let added_start = self.log.len();
        Self::collect_steps(m, self.owner, common, &mut self.log);
        for step in &self.log[added_start..] {
            match step.after {
                Some(e) => { self.tip_map.insert(step.mvar, e); }
                None => { self.tip_map.remove(&step.mvar); }
            }
            changed = true;
        }
        self.tip_len = m.trail.len();
        self.undo_epoch = m.undo_epoch;
        if changed {
            self.cursor = self.log.len();
            self.cursor_map = self.tip_map.clone();
        }
        true
    }
}

/// Only the writes reached by a reader's versions are indexed, once for all its projections. A projection
/// visits the writes of its reachable variables, without scanning unrelated undo entries at each node.
pub(crate) struct History {
    live: Index,
    revision: u64,
    undo_epoch: u64,
    root_state_id: u64,
    end: usize,
    floor: usize,
    branches: FxHashMap<*const Change, (Arc<[Change]>, Index)>,
    fvars: Option<FVarHistory>,
}

impl Default for History {
    fn default() -> Self {
        Self {
            live: Index::default(),
            revision: u64::MAX,
            undo_epoch: u64::MAX,
            root_state_id: u64::MAX,
            end: 0,
            floor: 0,
            branches: FxHashMap::default(),
            fvars: None,
        }
    }
}

impl History {
    fn sync(&mut self, m: &Meta) {
        if self.revision != m.assignment_revision()
            || self.end != m.trail.len()
            || self.undo_epoch != m.undo_epoch
            || self.root_state_id != m.root_state_id()
        {
            self.revision = m.assignment_revision();
            self.undo_epoch = m.undo_epoch;
            self.root_state_id = m.root_state_id();
            self.end = m.trail.len();
            self.floor = self.end;
            self.live.0.clear();
            if let Some(fvars) = &mut self.fvars && !fvars.sync(m) {
                self.fvars = None;
            }
        }
    }
}

pub(super) struct Indexed<'a> {
    from: usize,
    branches: smallvec::SmallVec<[&'a Branch; 4]>,
    history: &'a History,
}

impl Indexed<'_> {
    fn changes<'a>(&'a self, m: &'a Meta, variable: Variable) -> impl Iterator<Item = Change> + 'a {
        let live = self.history.live.writes(variable, self.from).filter_map(|pos| Change::before(&m.trail[pos]));
        let branches = self.branches.iter().rev().flat_map(move |branch| {
            let (_, index) = &self.history.branches[&branch.writes.as_ptr()];
            index.writes(variable, branch.start).map(|pos| branch.writes[pos].clone())
        });
        live.chain(branches)
    }

    pub(super) fn expr(&self, m: &Meta, id: u32) -> (MVarDecl, Option<Expr>, Option<Delayed>) {
        let mut decl = m.mdecl(id).clone();
        let mut assignment = m.assignment(id);
        let mut delayed = m.dassign.get(&id).cloned();
        for change in self.changes(m, Variable::Expr(id)) {
            match change {
                Change::Assignment(_, value) => assignment = value,
                Change::Delayed(_, value) => delayed = value,
                Change::Kind(_, kind) => decl.kind = kind,
                Change::UserName(_, name) => decl.user_name = name,
                Change::Decl(_, value) => decl = *value,
                _ => unreachable!("expression metavariable change"),
            }
        }
        (decl, assignment, delayed)
    }

    pub(super) fn level(&self, m: &Meta, id: u32) -> (u32, Option<Level>) {
        let mut depth = m.lmvars[id as usize].depth;
        let mut assignment = m.lassignment(id);
        for change in self.changes(m, Variable::Level(id)) {
            match change {
                Change::LevelAssignment(_, value) => assignment = value,
                Change::LevelDepth(_, value) => depth = value,
                _ => unreachable!("universe metavariable change"),
            }
        }
        (depth, assignment)
    }
}

#[derive(Clone)]
enum Change {
    Assignment(u32, Option<Expr>),
    LevelAssignment(u32, Option<Level>),
    Delayed(u32, Option<Delayed>),
    Kind(u32, MKind),
    UserName(u32, Name),
    Decl(u32, Box<MVarDecl>),
    LevelDepth(u32, u32),
}

impl Change {
    fn variable(&self) -> Variable {
        match *self {
            Self::Assignment(i, _) | Self::Delayed(i, _) | Self::Kind(i, _)
            | Self::UserName(i, _) | Self::Decl(i, _) => Variable::Expr(i),
            Self::LevelAssignment(i, _) | Self::LevelDepth(i, _) => Variable::Level(i),
        }
    }

    fn after(m: &Meta, undo: &Undo) -> Option<Self> {
        Some(match *undo {
            Undo::Assign(i) | Undo::SetAssignment(i, _) | Undo::Reassign(i, _) =>
                Self::Assignment(i, m.assignment(i)),
            Undo::LAssign(i, _) | Undo::LReassign(i, _) =>
                Self::LevelAssignment(i, m.lassignment(i)),
            Undo::Delayed(i, _) => Self::Delayed(i, m.dassign.get(&i).cloned()),
            Undo::Kind(i, _) => Self::Kind(i, m.mdecl(i).kind),
            Undo::UserName(i, _) => Self::UserName(i, m.mdecl(i).user_name),
            Undo::Redeclare(i, _) => Self::Decl(i, Box::new(m.mdecl(i).clone())),
            Undo::LRedeclare(i, _) => Self::LevelDepth(i, m.lmvars[i as usize].depth),
            Undo::Zeta(..) => return None,
        })
    }

    fn before(undo: &Undo) -> Option<Self> {
        Some(match undo {
            &Undo::Assign(i) => Self::Assignment(i, None),
            &Undo::SetAssignment(i, value) | &Undo::Reassign(i, value) =>
                Self::Assignment(i, Some(value)),
            &Undo::LAssign(i, value) => Self::LevelAssignment(i, value),
            &Undo::LReassign(i, value) => Self::LevelAssignment(i, Some(value)),
            Undo::Delayed(i, value) => Self::Delayed(*i, value.as_deref().cloned()),
            &Undo::Kind(i, value) => Self::Kind(i, value),
            &Undo::UserName(i, value) => Self::UserName(i, value),
            Undo::Redeclare(i, value) => Self::Decl(*i, value.clone()),
            &Undo::LRedeclare(i, value) => Self::LevelDepth(i, value),
            Undo::Zeta(..) => return None,
        })
    }
}

#[derive(Default)]
pub(super) struct Bindings {
    pub(super) decls: FxHashMap<u32, MVarDecl>,
    pub(super) assignments: FxHashMap<u32, Option<Expr>>,
    pub(super) delayed: FxHashMap<u32, Option<Delayed>>,
    pub(super) level_assignments: FxHashMap<u32, Option<Level>>,
    pub(super) level_depths: FxHashMap<u32, u32>,
}

impl Bindings {
    fn apply(&mut self, m: &Meta, change: &Change) {
        match *change {
            Change::Assignment(i, value) => { self.assignments.insert(i, value); }
            Change::LevelAssignment(i, value) => { self.level_assignments.insert(i, value); }
            Change::Delayed(i, ref value) => { self.delayed.insert(i, value.clone()); }
            Change::Kind(i, kind) => self.decls.entry(i).or_insert_with(|| m.mdecl(i).clone()).kind = kind,
            Change::UserName(i, name) => self.decls.entry(i).or_insert_with(|| m.mdecl(i).clone()).user_name = name,
            Change::Decl(i, ref decl) => { self.decls.insert(i, (**decl).clone()); }
            Change::LevelDepth(i, depth) => { self.level_depths.insert(i, depth); }
        }
    }
}
