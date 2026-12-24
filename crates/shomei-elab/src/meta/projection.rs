//! Native declarations and assignments reachable from expressions in a local context.
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::level::{LNode, Level};
use super::{Ctx, Delayed, MVarDecl, Meta, diagnostic_state::{Bindings, History as VersionHistory, Variable, Version}};
pub(crate) use super::diagnostic_state::Variable as Reference;
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;

pub(crate) fn reachable<C: Core>(
    m: &mut C, roots: Vec<Expr>, fresh: &[u32], include: impl Fn(u32) -> bool,
) -> (FxHashSet<u32>, FxHashSet<u32>) {
    reachable_at(m, roots, fresh, |var| match var {
        Variable::Expr(i) => include(i),
        Variable::Level(_) => true,
    }, None)
}

fn reachable_at<C: Core>(
    m: &mut C, roots: Vec<Expr>, fresh: &[u32], include: impl Fn(Variable) -> bool,
    bindings: Option<&Bindings>,
) -> (FxHashSet<u32>, FxHashSet<u32>) {
    let mut stack = roots;
    let mut out = FxHashSet::default();
    let mut levels = Vec::new();
    // Declared metavariables' types and contexts are already in the Lean state. Only new assignments can
    // introduce further declarations through them.
    for &i in fresh {
        stack.extend(m.assignment(i));
        if let Some(p) = m.delayed(i).map(|d| d.pending) { stack.push(m.st().mvar(p)); }
    }
    let mut seen = FxHashSet::default();
    let mut ctxs = FxHashSet::default();
    while let Some(e) = stack.pop() {
        if !m.st_ref().ex.has_any_mvar(e) || !seen.insert(e) {
            continue;
        }
        match m.st_ref().get(e) {
            E::MVar(j) => {
                // An undeclared metavariable is Lean's own, declared in Lean's context.
                let variable = Variable::Expr(j);
                if !include(variable) { continue; }
                let decl = bindings.and_then(|b| b.decls.get(&j)).unwrap_or_else(|| m.mdecl(j));
                if decl.declared() && out.insert(j) {
                    let (ty, c) = (decl.ty, decl.lctx);
                    stack.push(ty);
                    context_roots(m, c, &mut ctxs, &mut stack);
                    if let Some(v) = bindings.and_then(|b| b.assignments.get(&j)).copied().unwrap_or_else(|| m.assignment(j)) {
                        stack.push(v);
                    }
                    if let Some(p) = bindings.and_then(|b| b.delayed.get(&j)).map_or_else(|| m.delayed(j), Option::as_ref).map(|d| d.pending) {
                        let pe = m.st().mvar(p);
                        stack.push(pe);
                    }
                }
            }
            E::Sort(l) => levels.push(l),
            E::Const(_, us) => levels.extend_from_slice(m.st_ref().lv.list_get(us)),
            E::App(f, x) => stack.extend([f, x]),
            E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => stack.extend([d, b]),
            E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
            E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
            _ => {}
        }
    }
    let mut universe = FxHashSet::default();
    let mut seen_levels = FxHashSet::default();
    while let Some(l) = levels.pop() {
        if !m.st_ref().lv.has_mvar(l) || !seen_levels.insert(l) { continue; }
        match m.st_ref().lv.get(l) {
            LNode::MVar(i) => {
                let variable = Variable::Level(i);
                if !include(variable) { continue; }
                universe.insert(i);
                levels.extend(bindings.and_then(|b| b.level_assignments.get(&i)).copied().unwrap_or_else(|| m.lassignment(i)));
            }
            LNode::Succ(l) => levels.push(l),
            LNode::Max(a, b) | LNode::IMax(a, b) => levels.extend([a, b]),
            _ => {}
        }
    }
    (out, universe)
}

fn context_roots(m: &impl Core, mut c: Ctx, seen: &mut FxHashSet<u32>, out: &mut Vec<Expr>) {
    while seen.insert(c.0) {
        let Some((prev, x)) = m.ctx_tail(c) else { break; };
        let d = m.fdecl(x);
        out.push(d.ty);
        out.extend(d.val);
        c = prev;
    }
}

/// A tactic state's engine bindings. A retained bookmark follows the state's branch when the engine rolls back.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct TacticVersion {
    /// The caller can still hold older handles, but its assignments are not this declaration's.
    owner: usize,
    depth: u32,
    level_assign_depth: u32,
    version: Version,
    exprs: u32,
    levels: u32,
}

impl TacticVersion {
    pub(crate) fn order(&self) -> (u32, u32, usize) {
        (self.exprs, self.levels, self.version.trail_position())
    }

    pub(crate) fn capture(m: &mut Meta) -> Self {
        m.materialize_lazy_mvar_tys();
        Self { owner: m.tactic_owner(), depth: m.depth, level_assign_depth: m.level_assign_depth,
            version: m.diagnostic_versions.capture(m.trail.len()),
            exprs: m.mvars.len() as u32, levels: m.lmvars.len() as u32 }
    }

    pub(crate) fn project(&self, m: &mut Meta, history: &mut History, roots: Vec<Expr>, locals: &[Ctx]) -> Metavariables {
        let History { versions, dependencies, walk } = history;
        walk.reset();
        for e in roots {
            walk.term(dependencies, m, e);
        }
        for &c in locals {
            walk.local(dependencies, m, c);
        }
        let mut exprs = Vec::new();
        let mut levels = Vec::new();
        if !walk.pending.is_empty() {
            let indexed = self.version.indexed(m, versions);
            while let Some(v) = walk.pending.pop() {
                match v {
                    Variable::Expr(i) if i < self.exprs => {
                        let (decl, value, delayed) = indexed.expr(m, i);
                        if !decl.declared() { continue; }
                        walk.term(dependencies, m, decl.ty);
                        walk.local(dependencies, m, decl.lctx);
                        if let Some(e) = value {
                            walk.term(dependencies, m, e);
                        }
                        if let Some(d) = &delayed {
                            walk.push(Variable::Expr(d.pending));
                        }
                        exprs.push((i, decl, value, delayed));
                    }
                    Variable::Level(i) if i < self.levels => {
                        let (depth, value) = indexed.level(m, i);
                        if let Some(l) = value {
                            walk.extend(dependencies.level(m, l));
                        }
                        levels.push((i, depth, value));
                    }
                    _ => {}
                }
            }
        }
        // The unused-variables linter reads `ti.mctxAfter.eAssignment` across all tactic states,
        // including assignments from implicit arguments in the declaration header that no tactic goal reaches.
        // A forwarded declaration starts a fresh Meta state in Lean. Bound only this extra
        // inventory to that declaration. Roots above can still refer to the caller's variables.
        let fvar_assignments = self.version.fvar_assignments(m, versions, self.owner, self.exprs);
        exprs.sort_unstable_by_key(|d| d.0);
        levels.sort_unstable_by_key(|d| d.0);
        Metavariables { depth: self.depth, level_assign_depth: self.level_assign_depth, exprs, levels, fvar_assignments }
    }
}

#[derive(Default)]
pub(crate) struct History {
    versions: VersionHistory,
    dependencies: Dependencies,
    walk: ReferenceWalk,
}

impl History {
    pub(crate) fn term_references(&mut self, m: &impl Core, e: Expr) -> &[Reference] {
        self.dependencies.term(m, e)
    }

    pub(crate) fn level_references(&mut self, m: &impl Core, l: Level) -> &[Reference] {
        self.dependencies.level(m, l)
    }
}

type Variables = SmallVec<[Variable; 4]>;

/// Raw terms are immutable within a conversion. Every projection can use their direct references
/// while resolving the bindings for those references in its own version.
#[derive(Default)]
struct Dependencies {
    terms: FxHashMap<Expr, Variables>,
    levels: FxHashMap<Level, Variables>,
    locals: Vec<Option<LocalDependencies>>,
}

struct LocalDependencies {
    parent: Ctx,
    variables: Variables,
}

#[derive(Default)]
struct ReferenceWalk {
    pending: Vec<Variable>,
    terms: FxHashSet<Expr>,
    locals: Visits,
    exprs: Visits,
    levels: Visits,
}

impl ReferenceWalk {
    fn reset(&mut self) {
        self.pending.clear();
        self.terms.clear();
        self.locals.reset();
        self.exprs.reset();
        self.levels.reset();
    }

    fn term(&mut self, dependencies: &mut Dependencies, m: &Meta, e: Expr) {
        if m.st_ref().ex.has_any_mvar(e) && self.terms.insert(e) {
            self.extend(dependencies.term(m, e));
        }
    }

    fn push(&mut self, variable: Variable) {
        let new = match variable {
            Variable::Expr(i) => self.exprs.insert(i),
            Variable::Level(i) => self.levels.insert(i),
        };
        if new { self.pending.push(variable); }
    }

    fn extend(&mut self, variables: &[Variable]) {
        for &variable in variables { self.push(variable); }
    }

    fn local(&mut self, dependencies: &mut Dependencies, m: &Meta, mut c: Ctx) {
        while c.0 != 0 && self.locals.insert(c.0) {
            let Some(local) = dependencies.local(m, c) else { break; };
            self.extend(&local.variables);
            c = local.parent;
        }
    }
}

/// A projection's visits to an arena. Each index is marked in the current walk's generation.
#[derive(Default)]
struct Visits {
    generation: u32,
    marks: Vec<u32>,
}

impl Visits {
    fn reset(&mut self) {
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 {
            self.marks.fill(0);
            self.generation = 1;
        }
    }

    fn insert(&mut self, id: u32) -> bool {
        let i = id as usize;
        if i >= self.marks.len() { self.marks.resize(i + 1, 0); }
        let mark = &mut self.marks[i];
        if *mark == self.generation { return false; }
        *mark = self.generation;
        true
    }
}

impl Dependencies {
    fn local(&mut self, m: &Meta, c: Ctx) -> Option<&LocalDependencies> {
        let i = c.0 as usize;
        if i >= self.locals.len() { self.locals.resize_with(i + 1, || None); }
        if self.locals[i].is_none() {
            let (parent, x) = m.ctx_tail(c)?;
            let d = m.fdecl(x);
            let mut variables = Variables::from_slice(self.term(m, d.ty));
            if let Some(value) = d.val { variables.extend_from_slice(self.term(m, value)); }
            self.locals[i] = Some(LocalDependencies { parent, variables });
        }
        self.locals[i].as_ref()
    }

    fn term(&mut self, m: &impl Core, e: Expr) -> &[Variable] {
        if !m.st_ref().ex.has_any_mvar(e) { return &[]; }
        if let E::MVar(i) = m.st_ref().get(e) {
            return self.terms.entry(e).or_insert_with(|| smallvec::smallvec![Variable::Expr(i)]);
        }
        self.terms.entry(e).or_insert_with(|| {
            let mut todo = SmallVec::<[Expr; 16]>::from_slice(&[e]);
            let mut seen = FxHashSet::default();
            let mut vars = Variables::new();
            while let Some(e) = todo.pop() {
                if !m.st_ref().ex.has_any_mvar(e) || !seen.insert(e) { continue; }
                match m.st_ref().get(e) {
                    E::MVar(i) => vars.push(Variable::Expr(i)),
                    E::Sort(l) => vars.extend_from_slice(Self::level_in(m, &mut self.levels, l)),
                    E::Const(_, us) => {
                        for &l in m.st_ref().lv.list_get(us) {
                            vars.extend_from_slice(Self::level_in(m, &mut self.levels, l));
                        }
                    }
                    E::App(f, x) => todo.extend([f, x]),
                    E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => todo.extend([d, b]),
                    E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
                    E::Proj(_, _, x) | E::MData(_, x) => todo.push(x),
                    _ => {}
                }
            }
            vars.sort_unstable();
            vars.dedup();
            vars
        })
    }

    fn level(&mut self, m: &impl Core, l: Level) -> &[Variable] {
        Self::level_in(m, &mut self.levels, l)
    }

    fn level_in<'a>(m: &impl Core, cache: &'a mut FxHashMap<Level, Variables>, l: Level) -> &'a [Variable] {
        if !m.st_ref().lv.has_mvar(l) { return &[]; }
        cache.entry(l).or_insert_with(|| {
            let mut todo = SmallVec::<[Level; 8]>::from_slice(&[l]);
            let mut seen = FxHashSet::default();
            let mut vars = Variables::new();
            while let Some(l) = todo.pop() {
                if !m.st_ref().lv.has_mvar(l) || !seen.insert(l) { continue; }
                match m.st_ref().lv.get(l) {
                    LNode::MVar(i) => vars.push(Variable::Level(i)),
                    LNode::Succ(l) => todo.push(l),
                    LNode::Max(a, b) | LNode::IMax(a, b) => todo.extend([a, b]),
                    _ => {}
                }
            }
            vars
        })
    }

}

pub(crate) struct Metavariables {
    pub depth: u32,
    pub level_assign_depth: u32,
    pub exprs: Vec<(u32, MVarDecl, Option<Expr>, Option<Delayed>)>,
    pub levels: Vec<(u32, u32, Option<Level>)>,
    pub fvar_assignments: im::OrdMap<u32, Expr>,
}

impl Metavariables {
    fn from_bindings(m: &Meta, depth: u32, level_assign_depth: u32, mut bindings: Bindings, exprs: FxHashSet<u32>, levels: FxHashSet<u32>) -> Self {
        let mut exprs: Vec<_> = exprs.into_iter().map(|i| {
            let decl = bindings.decls.remove(&i).unwrap_or_else(|| m.mdecl(i).clone());
            let value = bindings.assignments.remove(&i).unwrap_or_else(|| m.assignment(i));
            let delayed = bindings.delayed.remove(&i).unwrap_or_else(|| Core::delayed(m, i).cloned());
            (i, decl, value, delayed)
        }).collect();
        let mut levels: Vec<_> = levels.into_iter().map(|i| {
            let depth = bindings.level_depths.remove(&i).unwrap_or_else(|| m.lmvar_depth(i));
            let value = bindings.level_assignments.remove(&i).unwrap_or_else(|| m.lassignment(i));
            (i, depth, value)
        }).collect();
        exprs.sort_unstable_by_key(|d| d.0);
        levels.sort_unstable_by_key(|d| d.0);
        Self { depth, level_assign_depth, exprs, levels, fvar_assignments: im::OrdMap::new() }
    }
}

/// The parts of a native reader that a diagnostic names. The local telescope and term
/// handles are shared within a declaration. The context version holds both sides of any
/// rollback that crosses it.
pub struct DiagnosticReader {
    local: Ctx,
    depth: u32,
    level_assign_depth: u32,
    config: u64,
    version: Version,
    auxiliary: super::aux::DiagnosticView,
    matchers: crate::info::MatcherMap,
    exporting: bool,
    module: bool,
}

impl DiagnosticReader {
    pub(crate) fn capture(m: &mut Meta) -> Self {
        m.materialize_lazy_mvar_tys();
        Self {
            local: m.lctx,
            depth: m.depth, level_assign_depth: m.level_assign_depth,
            config: Core::meta_config_key(m),
            version: m.diagnostic_versions.capture(m.trail.len()),
            auxiliary: m.aux.diagnostic_view(),
            matchers: m.info.matchers.clone(),
            exporting: m.exported_lookup,
            module: m.is_export_module(),
        }
    }

    pub(crate) fn project(&self, m: &mut Meta, roots: &[Expr]) -> DiagnosticContext {
        let bindings = self.version.bindings(m);
        let mut roots = roots.to_vec();
        for x in m.ctx_fvars(self.local) {
            let decl = m.fdecl(x);
            roots.push(decl.ty);
            roots.extend(decl.val);
        }
        let (exprs, levels) = reachable_at(m, roots, &[], |_| true, Some(&bindings));
        let Metavariables { exprs, levels, .. } = Metavariables::from_bindings(m, self.depth, self.level_assign_depth, bindings, exprs, levels);
        let mut seen = FxHashSet::default();
        let auxiliary = self.auxiliary.iter().rev().filter(|entry| seen.insert(entry.constant.name)).filter_map(|entry| {
            let constant = entry.get(self.exporting)?.clone();
            let export = match (self.module, entry.exported, constant.has_value()) {
                (false, _, _) => crate::modules::Exported::AsIs,
                (true, crate::modules::Exported::Axiom, false) => crate::modules::Exported::AsIs,
                (_, export, _) => export,
            };
            Some(DiagnosticAuxiliary { matcher: self.matchers.get(&constant.name).map(|m| m.to_owned()), constant, export })
        }).collect();
        DiagnosticContext { local: self.local, depth: self.depth, level_assign_depth: self.level_assign_depth, config: self.config, exprs, levels, auxiliary }
    }
}

pub(crate) struct DiagnosticAuxiliary {
    pub constant: crate::env::Const,
    pub export: crate::modules::Exported,
    pub matcher: Option<crate::info::MatcherInfo>,
}

/// A pure Meta exception leaves the inference telescope before the elaborator can capture
/// its Lean reader. Keep the exception's local context and the bindings it could observe.
pub struct DiagnosticContext {
    pub local: Ctx,
    pub depth: u32,
    pub level_assign_depth: u32,
    pub config: u64,
    pub exprs: Vec<(u32, MVarDecl, Option<Expr>, Option<Delayed>)>,
    pub levels: Vec<(u32, u32, Option<Level>)>,
    pub(crate) auxiliary: Vec<DiagnosticAuxiliary>,
}

impl super::Meta {
    /// The message composed of `parts`, captured at the exception for the elaborator to render.
    pub(crate) fn message_from_parts(&mut self, parts: Vec<super::msg_data::MsgData>) -> super::ErrMsg {
        let data = super::msg_data::MsgData::Compose(parts);
        let mut text = String::new();
        data.render(&mut |e| crate::pp::pp(&*self, e, 8), &self.st, &mut text);
        let msg = super::Msg::Data { data: std::sync::Arc::new(data), context: Vec::new() };
        let ctx = DiagnosticReader::capture(self);
        let data = crate::elab::lean_meta::StructuredMessage::native(ctx, msg);
        super::ErrMsg::from(text).with_structure(data)
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn resumed_tactics_exclude_nested_assignments_even_after_rollback() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let prop = m.st.prop();
        let local = m.push_local_raw(crate::name::Name::ANON, prop, None, crate::expr::BI::Default);
        let fresh = |m: &mut Meta| {
            let e = m.new_mvar(prop, MKind::Natural);
            let E::MVar(id) = m.st.get(e) else { unreachable!() };
            m.assign(id, local);
            id
        };
        let first = fresh(&mut m);
        let before = TacticVersion::capture(&mut m);
        let branch = m.save();
        let outer = m.enter_tactic_scope();
        let child = fresh(&mut m);
        let inner = TacticVersion::capture(&mut m);
        m.leave_tactic_scope(outer);
        let last = fresh(&mut m);
        let resumed = TacticVersion::capture(&mut m);
        let mut history = History::default();
        let ids = |m: &mut Meta, history: &mut History, v: &TacticVersion| {
            v.project(m, history, vec![], &[]).fvar_assignments.keys().copied().collect::<Vec<_>>()
        };
        assert_eq!(ids(&mut m, &mut history, &resumed), vec![first, last]);
        m.restore(branch);
        assert_eq!(ids(&mut m, &mut history, &inner), vec![child]);
        assert_eq!(ids(&mut m, &mut history, &before), vec![first]);
        assert_eq!(ids(&mut m, &mut history, &resumed), vec![first, last]);
    }

    use super::*;
    use crate::{env::{Env, Store}, meta::MKind};

    #[test]
    fn tactic_projections_follow_their_branches() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let prop = m.st.prop();
        let u = m.new_lmvar();
        let LNode::MVar(level) = m.st.lv.get(u) else { unreachable!() };
        let sort = m.st.sort(u);
        let value = m.new_mvar(sort, MKind::Natural);
        let E::MVar(id) = m.st.get(value) else { unreachable!() };
        let delayed = m.new_mvar(sort, MKind::SyntheticOpaque);
        let E::MVar(delayed_id) = m.st.get(delayed) else { unreachable!() };
        let before = TacticVersion::capture(&mut m);
        let branch = m.save();
        let one = m.st.lv.succ(Level(0));
        m.lassign_set(level, one);
        m.assign(id, prop);
        m.assign_delayed(delayed_id, vec![], id);
        let after = TacticVersion::capture(&mut m);
        m.restore(branch);
        m.lassign_set(level, Level(0));
        m.set_kind(id, MKind::Synthetic);
        let sibling = TacticVersion::capture(&mut m);

        let mut history = History::default();
        let mut project = |version: &TacticVersion| version.project(&mut m, &mut history, vec![value, delayed], &[]);
        let sibling = project(&sibling);
        assert_eq!(sibling.levels[0].2, Some(Level(0)));
        assert_eq!(sibling.exprs[0].1.kind, MKind::Synthetic);
        assert!(sibling.exprs[0].2.is_none());
        assert!(sibling.exprs[1].3.is_none());
        let after = project(&after);
        assert_eq!(after.levels[0].2, Some(one));
        assert_eq!(after.exprs[0].1.kind, MKind::Natural);
        assert_eq!(after.exprs[0].2, Some(prop));
        assert_eq!(after.exprs[1].3.as_ref().unwrap().pending, id);
        let before = project(&before);
        assert!(before.levels[0].2.is_none());
        assert_eq!(before.exprs[0].1.kind, MKind::Natural);
        assert!(before.exprs[0].2.is_none());
        assert!(before.exprs[1].3.is_none());
    }

    #[test]
    fn forwarded_tactic_info_keeps_header_assignments_and_earlier_roots() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let prop = m.st.prop();
        let local = m.push_local_raw(crate::name::Name::ANON, prop, None, crate::expr::BI::Default);
        let old = m.new_mvar(prop, MKind::Natural);
        let E::MVar(id) = m.st.get(old) else { unreachable!() };
        m.assign(id, local);
        let earlier = TacticVersion::capture(&mut m);
        m.reset_settings();
        let child = m.push_local_raw(crate::name::Name::ANON, prop, None, crate::expr::BI::Default);
        let header = m.new_mvar(prop, MKind::Natural);
        let E::MVar(h) = m.st.get(header) else { unreachable!() };
        let branch = m.save();
        m.assign(h, child);
        let inner = TacticVersion::capture(&mut m);
        m.restore(branch);
        let later = TacticVersion::capture(&mut m);
        let mut history = History::default();
        let p = inner.project(&mut m, &mut history, vec![old], &[]);
        assert_eq!(p.exprs.iter().find(|d| d.0 == id).unwrap().2, Some(local));
        assert_eq!(p.fvar_assignments.get(&h), Some(&child));
        assert_eq!(p.fvar_assignments.get(&id), None);
        assert!(later.project(&mut m, &mut history, vec![], &[]).fvar_assignments.is_empty());
        assert_eq!(earlier.project(&mut m, &mut history, vec![], &[]).fvar_assignments.get(&id), Some(&local));
        assert_eq!(inner.project(&mut m, &mut history, vec![], &[]).fvar_assignments.get(&h), Some(&child));
    }

    #[test]
    fn tactic_projections_retain_local_assignments_across_restore() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let prop = m.st.prop();
        let local1 = m.push_local_raw(crate::name::Name::ANON, prop, None, crate::expr::BI::Default);
        let local2 = m.push_local_raw(crate::name::Name::ANON, prop, None, crate::expr::BI::Default);
        let goal = m.new_mvar(prop, MKind::Natural);
        let E::MVar(id) = m.st.get(goal) else { unreachable!() };
        let live_goal = m.new_mvar(prop, MKind::Natural);
        let E::MVar(live_id) = m.st.get(live_goal) else { unreachable!() };
        let initial = TacticVersion::capture(&mut m);
        m.assign(live_id, local1);
        let live_with_local1 = TacticVersion::capture(&mut m);
        let branch = m.save();
        m.assign(id, local1);
        let with_local = TacticVersion::capture(&mut m);
        m.set_assignment(id, prop);
        let without_local = TacticVersion::capture(&mut m);
        m.restore(branch);
        let before = TacticVersion::capture(&mut m);
        m.reassign_pub(live_id, local2);
        let live_with_local2 = TacticVersion::capture(&mut m);
        m.set_assignment(live_id, prop);
        let live_without_local = TacticVersion::capture(&mut m);

        let mut history = History::default();
        let mut project = |version: &TacticVersion| version.project(&mut m, &mut history, vec![], &[]);
        // Unreachable local assignments stay out of `exprs` and appear in `fvar_assignments`.
        assert!(project(&initial).exprs.is_empty());
        assert!(project(&initial).fvar_assignments.is_empty());
        assert_eq!(project(&live_with_local1).fvar_assignments.get(&live_id), Some(&local1));
        assert_eq!(project(&before).fvar_assignments.get(&live_id), Some(&local1));
        assert_eq!(project(&before).fvar_assignments.get(&id), None);
        assert!(project(&with_local).exprs.is_empty());
        assert_eq!(project(&with_local).fvar_assignments.get(&id), Some(&local1));
        assert_eq!(project(&with_local).fvar_assignments.get(&live_id), Some(&local1));
        assert_eq!(project(&without_local).fvar_assignments.get(&id), None);
        assert_eq!(project(&without_local).fvar_assignments.get(&live_id), Some(&local1));
        // Step forward and backward across live versions as well.
        assert_eq!(project(&live_with_local2).fvar_assignments.get(&live_id), Some(&local2));
        assert!(project(&live_without_local).fvar_assignments.is_empty());
        assert_eq!(project(&live_with_local1).fvar_assignments.get(&live_id), Some(&local1));
        assert!(project(&initial).fvar_assignments.is_empty());
    }

    #[test]
    fn incremental_fvar_history_matches_fresh_and_shares_across_syncs() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let prop = m.st.prop();
        let local1 = m.push_local_raw(crate::name::Name::ANON, prop, None, crate::expr::BI::Default);
        let local2 = m.push_local_raw(crate::name::Name::ANON, prop, None, crate::expr::BI::Default);
        let mut ids = Vec::new();
        for _ in 0..8 {
            let mv = m.new_mvar(prop, MKind::Natural);
            let E::MVar(id) = m.st.get(mv) else { unreachable!() };
            ids.push(id);
        }

        let mut inc = History::default();
        let check_all = |m: &mut Meta, inc: &mut History, versions: &[TacticVersion]| {
            let mut fresh = History::default();
            for v in versions {
                let got = v.project(m, inc, vec![], &[]).fvar_assignments;
                let expected = v.project(m, &mut fresh, vec![], &[]).fvar_assignments;
                assert_eq!(got, expected);
            }
        };

        let mut versions = vec![TacticVersion::capture(&mut m)];
        m.assign(ids[0], local1);
        let v1 = TacticVersion::capture(&mut m);
        versions.push(v1.clone());
        let map_v1 = v1.project(&mut m, &mut inc, vec![], &[]).fvar_assignments;
        assert_eq!(map_v1.get(&ids[0]), Some(&local1));

        // Non-fvar assignments must preserve `im::OrdMap` pointer identity across syncs.
        m.assign(ids[1], prop);
        let one = m.st.lv.succ(Level(0));
        let sort1 = m.st.sort(one);
        m.set_assignment(ids[1], sort1);
        let v2 = TacticVersion::capture(&mut m);
        versions.push(v2.clone());
        let map_v2 = v2.project(&mut m, &mut inc, vec![], &[]).fvar_assignments;
        assert!(map_v1.ptr_eq(&map_v2));

        // Multiple mutations to the same mvar in one sync window (fvar -> fvar2 -> non-fvar, and non-fvar -> fvar).
        let cp1 = m.save();
        m.assign(ids[2], local1);
        let v_mid = TacticVersion::capture(&mut m);
        versions.push(v_mid);
        m.set_assignment(ids[2], local2);
        m.reassign_pub(ids[2], prop);
        m.assign(ids[3], prop);
        m.set_assignment(ids[3], local2);
        let v3 = TacticVersion::capture(&mut m);
        versions.push(v3);
        check_all(&mut m, &mut inc, &versions);

        // Shallow rollback, advance, then deeper rollback across already-synced prefix.
        let cp2 = m.save();
        m.assign(ids[4], local1);
        let p_branch = m.point();
        versions.push(TacticVersion::capture(&mut m));
        check_all(&mut m, &mut inc, &versions);

        m.restore(cp2);
        m.assign(ids[5], local2);
        versions.push(TacticVersion::capture(&mut m));
        check_all(&mut m, &mut inc, &versions);

        m.restore(cp1);
        m.assign(ids[2], local2);
        versions.push(TacticVersion::capture(&mut m));
        check_all(&mut m, &mut inc, &versions);

        // World switch via `goto_point` (rollback + replay) stays in sync.
        m.goto_point(&p_branch);
        versions.push(TacticVersion::capture(&mut m));
        check_all(&mut m, &mut inc, &versions);

        // External invalidation (`bump_epoch`) and full `reset` rebuild cleanly.
        m.bump_epoch();
        check_all(&mut m, &mut inc, &versions);

        m.reset();
        let prop = m.st.prop();
        let local3 = m.push_local_raw(crate::name::Name::ANON, prop, None, crate::expr::BI::Default);
        let mv = m.new_mvar(prop, MKind::Natural);
        let E::MVar(new_id) = m.st.get(mv) else { unreachable!() };
        m.assign(new_id, local3);
        let after_reset = TacticVersion::capture(&mut m);
        check_all(&mut m, &mut inc, &[after_reset]);
    }

    #[test]
    fn diagnostic_and_tactic_capture_materialize_lazy_mvar_types() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let prop = m.st.prop();
        let arg = m.new_mvar(prop, MKind::Natural);
        // Raw binder type `BVar(0)` referencing `arg`, stored lazily in `lazy_mvar_tys`.
        let b0 = m.st.bvar(0);
        let mark = m.lazy_mvar_tys.mark();
        let next_id = m.mvars.len() as u32;
        let lazy_ty = m.lazy_mvar_tys.push_entry(next_id, b0, &[arg], 0, 0);
        let mv = m.new_mvar(lazy_ty, MKind::Natural);
        let E::MVar(id) = m.st.get(mv) else { unreachable!() };
        assert_eq!(id, next_id);

        // Capturing a diagnostic or tactic snapshot while lazy entries exist materializes them first.
        let reader = DiagnosticReader::capture(&mut m);
        let tactic_v = TacticVersion::capture(&mut m);
        m.lazy_mvar_tys.truncate(mark);
        assert!(m.lazy_mvar_tys.entries.is_empty());

        // Reading the mvar type and projecting both captured snapshots succeed without touching lazy_mvar_tys.
        assert_eq!(m.mvar_ty(id), arg);
        let ctx = reader.project(&mut m, &[mv]);
        assert!(ctx.exprs.iter().any(|(mid, decl, _, _)| *mid == id && decl.ty == arg));
        let mut history = History::default();
        let proj = tactic_v.project(&mut m, &mut history, vec![mv], &[]);
        assert!(proj.exprs.iter().any(|(mid, decl, _, _)| *mid == id && decl.ty == arg));
    }
}
