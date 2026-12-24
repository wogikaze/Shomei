//! Unification hints in the last resort of definitional equality.
use super::{Meta, MKind, R, Transparency, defeq::Cfg, discr::{Key, Trie, parse_key}};
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::info::{UnificationHintAction, UnificationHintEntry, UnificationHintScopes, UnificationHintView};
use crate::name::Name;
use crate::shared::Shared;
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;

/// The caller's active hints at the point where its environment came into force.
pub(crate) struct Overlay {
    view: UnificationHintView,
    persistent: usize,
    scope: UnificationHintScopes,
}

#[derive(Default)]
pub(super) struct Index {
    generation: Option<u64>,
    trie: Trie,
    names: Arc<Vec<Name>>,
    /// Each name's position in the order the import added its hint (`EntryRank`), the scope's own last.
    ranks: Arc<Vec<u32>>,
    rank: crate::info::EntryRank,
    entries: im::Vector<UnificationHintEntry>,
    scope: UnificationHintScopes,
    overlay: Option<Arc<Overlay>>,
    big_lits: Shared<FxHashMap<num_bigint::BigUint, u32>>,
}

impl Index {
    fn new(
        generation: u64, entries: &im::Vector<UnificationHintEntry>, rank: &crate::info::EntryRank,
        scope: &UnificationHintScopes, overlay: Option<Arc<Overlay>>, names_table: &mut crate::name::Names,
        big_lits: &mut Shared<FxHashMap<num_bigint::BigUint, u32>>,
    ) -> Self {
        let mut index = Self {
            generation: Some(generation), entries: entries.clone(), rank: rank.clone(), scope: scope.clone(), overlay: overlay.clone(),
            ..Self::default()
        };
        let mut seen = FxHashSet::default();
        let names = Arc::get_mut(&mut index.names).unwrap();
        let ranks = Arc::get_mut(&mut index.ranks).unwrap();
        let mut insert = |name: Name, keys: &[Key], r: u32| {
            if seen.insert((name, keys.to_vec())) {
                index.trie.insert(keys, names.len() as u32);
                names.push(name);
                ranks.push(r);
            }
        };
        let mut active = FxHashSet::default();
        let (mut start, mut scope, mut base) = if let Some(overlay) = &overlay {
            let common = scope.iter().zip(overlay.scope.iter()).take_while(|(a, b)| a == b).count();
            (overlay.persistent, &scope[common..], Some(&overlay.view))
        } else {
            (0, scope.as_slice(), None)
        };
        if let Some((i, event, view)) = scope.iter().enumerate().rev().find_map(|(i, event)| match &event.action {
            UnificationHintAction::View(view) => Some((i, event, view)),
            UnificationHintAction::Open(_) => None,
        }) {
            start = event.after;
            base = Some(view);
            scope = &scope[i + 1..];
        }
        if let Some(base) = base {
            active.extend(base.active.iter().copied());
            for (name, keys) in &base.entries {
                let keys: Vec<_> = keys.iter().map(|key| parse_key(names_table, big_lits, key)).collect();
                insert(*name, &keys, u32::MAX);
            }
        }
        let mut scoped: FxHashMap<Name, Vec<&UnificationHintEntry>> = FxHashMap::default();
        let mut pending = entries.iter().enumerate().peekable();
        for event in scope.iter().map(Some).chain(std::iter::once(None)) {
            let after = event.map_or(entries.len(), |event| event.after);
            while let Some((i, entry)) = pending.peek().copied() {
                if i >= after { break; }
                pending.next();
                if let Some(ns) = entry.scope {
                    scoped.entry(ns).or_default().push(entry);
                    if !active.contains(&ns) { continue; }
                }
                if i >= start { insert(entry.name, &entry.keys, rank.of(entry.module)); }
            }
            match event.map(|event| &event.action) {
                Some(UnificationHintAction::Open(ns)) if active.insert(*ns) => {
                    for entry in scoped.get(ns).into_iter().flatten() {
                        insert(entry.name, &entry.keys, rank.of(entry.module));
                    }
                }
                _ => {}
            }
        }
        index.big_lits = big_lits.clone();
        index
    }
}

struct Hint {
    lhs: Expr,
    rhs: Expr,
    constraints: Vec<(Expr, Expr)>,
}

impl Meta {
    pub(crate) fn enter_hint_overlay(&mut self, view: &UnificationHintView) {
        self.restore_hint_overlay(Some(Arc::new(Overlay {
            view: view.clone(), persistent: self.info.unification_hints.entries.len(),
            scope: self.unification_hint_scope.clone(),
        })));
    }

    pub(crate) fn restore_hint_overlay(&mut self, overlay: Option<Arc<Overlay>>) {
        let same = match (&self.hint_overlay, &overlay) {
            (None, None) => true,
            (Some(old), Some(new)) => Arc::ptr_eq(old, new),
            _ => false,
        };
        if !same {
            self.hint_overlay = overlay;
            self.environment_generation += 1;
            self.unification_hints_changed();
        }
    }

    pub(crate) fn unification_hints_changed(&mut self) {
        self.view_epoch += 1;
        self.caches.whnf.clear();
        self.caches.matcher.clear();
        self.caches.dt_key.clear();
        self.caches.clear_defeq_per_call();
        self.caches.binding.clear();
        self.whnf_memo.clear();
        self.config_stash = [const { None }; 8];
        self.dq.transient.clear();
        self.xcache.clear_answers();
        self.synth.clear_answers();
    }

    pub(super) fn try_unification_hints(&mut self, t: Expr, s: Expr) -> R<bool> {
        if matches!(self.st.get(t), E::MVar(_)) {
            return Ok(false);
        }
        if self.hint_index.generation != Some(self.environment_generation) {
            let entries = &self.info.unification_hints.entries;
            let same_overlay = match (&self.hint_index.overlay, &self.hint_overlay) {
                (None, None) => true,
                (Some(old), Some(new)) => Arc::ptr_eq(old, new),
                _ => false,
            };
            if self.hint_index.entries.ptr_eq(entries)
                && self.hint_index.rank.same(&self.info.entry_rank)
                && self.hint_index.scope == self.unification_hint_scope
                && same_overlay
                && Shared::ptr_eq(&self.hint_index.big_lits, &self.info.big_lits)
            {
                self.hint_index.generation = Some(self.environment_generation);
            } else {
                self.hint_index = Index::new(
                    self.environment_generation, entries, &self.info.entry_rank, &self.unification_hint_scope,
                    self.hint_overlay.clone(), &mut self.st.names, &mut self.info.big_lits,
                );
            }
        }
        if self.hint_index.names.is_empty() {
            return Ok(false);
        }
        let trie = self.hint_index.trie.clone();
        let (names, ranks) = (self.hint_index.names.clone(), self.hint_index.ranks.clone());
        let mut matches = self.with_hint_discr_config(|m| m.dt_get_match(&trie, t))?;
        matches.sort_by_key(|&i| ranks[i as usize]);
        for i in matches {
            let name = names[i as usize];
            if self.checkpoint_defeq(true, |m| m.try_unification_hint(name, t, s))? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn try_unification_hint(&mut self, name: Name, t: Expr, s: Expr) -> R<bool> {
        let Some(c) = self.find(name) else { return Ok(false) };
        let num_levels = c.lparams.len();
        let levels: Vec<_> = (0..num_levels).map(|_| self.new_lmvar()).collect();
        let levels = self.st.lv.list(&levels);
        let Some(body) = self.instantiate_value(name, levels) else { return Ok(false) };
        let (body, insts) = self.hint_telescope(body);
        let Some(hint) = self.decode_unification_hint(body) else { return Ok(false) };
        let old = std::mem::replace(&mut self.cfg.no_unification_hints, true);
        let matched: R<bool> = self.with_transparency(Transparency::Reducible, |m| {
            Ok(m.defeq(hint.lhs, t)? && m.defeq(hint.rhs, s)?)
        });
        self.cfg.no_unification_hints = old;
        if !matched? {
            return Ok(false);
        }
        for (lhs, rhs) in hint.constraints {
            if !self.defeq(lhs, rhs)? {
                return Ok(false);
            }
        }
        for inst in insts {
            let ty = self.infer(inst)?;
            let value = match self.synth_instance(ty) {
                Ok(Some(value)) => value,
                Ok(None) => return Ok(false),
                Err(ex) if ex.is_stuck() => return Ok(false),
                Err(e) => return Err(e),
            };
            if !self.is_def_eq(inst, value)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn with_hint_discr_config<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let cfg = Cfg { proj_none: true, no_iota: true, ..Cfg::default() };
        let old_cfg = std::mem::replace(&mut self.cfg, cfg);
        let at_matcher = std::mem::replace(&mut self.at_matcher, false);
        let result = self.with_eta_struct(true, |m| m.with_zeta_delta(true, FxHashSet::default(), f));
        self.at_matcher = at_matcher;
        self.cfg = old_cfg;
        result
    }

    fn hint_telescope(&mut self, mut body: Expr) -> (Expr, Vec<Expr>) {
        let mut vars = Vec::new();
        let mut insts = Vec::new();
        while let E::Lam(n, bi, dom, rest) = self.st.get(body) {
            let dom = self.st.instantiate_rev(dom, &vars);
            let var = self.new_mvar_named(dom, MKind::Natural, n);
            vars.push(var);
            if bi == BI::Inst {
                insts.push(var);
            }
            body = rest;
        }
        (self.st.instantiate_rev(body, &vars), insts)
    }

    fn decode_unification_hint(&self, mut body: Expr) -> Option<Hint> {
        let eq_args = |e| {
            let (head, args) = self.st.app_args(e);
            match args[..] {
                [_, lhs, rhs] if self.st.const_name(head) == Some(self.k.eq) => Some((lhs, rhs)),
                _ => None,
            }
        };
        let mut constraints = Vec::new();
        while let E::Pi(_, _, dom, rest) = self.st.get(body) {
            if self.st.ex.lbr(rest) != 0 {
                return None;
            }
            constraints.push(eq_args(dom)?);
            body = rest;
        }
        let (lhs, rhs) = eq_args(body)?;
        Some(Hint { lhs, rhs, constraints })
    }
}
