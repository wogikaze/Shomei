//! Instance candidates reused across declarations. Retrieving the global instances that may unify with a goal
//! (Lean's `getUnify` on the instance tree) depends only on the goal's shape after reducible reduction: its
//! constants and literals, which metavariables count as wildcards, and the values of let-bound free variables.
//! A goal is keyed by its tokens with variables numbered by first occurrence, each metavariable's wildcard
//! status and delayed assignment, and the configuration; goals mentioning let-bound free variables are not
//! shared. The candidates are kept before the per-declaration filters (hidden target, erased and scoped
//! instances), which are applied on every use.
//!
//! A declaration must not see its target, which is hidden. As for instance answers (see `xcache`), the
//! candidates are stored with the constants their declaration looked up, a declaration whose target is among
//! them does not read them, and a retrieval that tried to look up its own declaration's target is not stored.
//! Listing a candidate is not looking it up: a declaration whose target is an instance filters it out of every
//! list, and does not share instance answers.
//! The key assumes a fixed environment, as in the benchmark: where instances or reducibility change, entries
//! must be keyed by, or cleared on, those changes.
use super::discr::InstTrie;
use super::{MKind, Meta, R};
use crate::expr::Expr;
use crate::name::Name;
use rustc_hash::FxHashMap;
use std::sync::Arc;

/// The most tokens a goal's key has. A larger goal's candidates are retrieved again, which costs what the instance
/// tree reads of it, usually a short prefix; its key would cost its whole size to write and keep, at every subgoal of
/// a search whose goals grow (a typeclass loop that nests a type deeper at each step).
const MAX_CANDIDATE_KEY_TOKENS: usize = 256;

#[derive(Default)]
pub struct XCands {
    map: FxHashMap<Vec<u32>, (Arc<[u32]>, super::Found)>,
    pub hits: u64,
    pub stores: u64,
    /// Candidates not read because the declaration that found them looked up the hidden target.
    pub refused: u64,
    /// The number of universe parameters of each instance, `u32::MAX` for one missing from the environment.
    lparams: crate::shared::Shared<Vec<u32>>,
    /// Buffers for building keys, which are copied only when stored.
    scratch: (Vec<u32>, Vec<(bool, u32)>, Vec<u32>),
}

impl XCands {
    /// Drop the candidates kept for later declarations.
    pub fn clear(&mut self) {
        self.map.clear();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unchanged_instance_preparation_preserves_saved_environment_storage() {
        let mut m = Meta::new(crate::env::Store::empty(), crate::env::Env::from_consts(Vec::new()), crate::info::Info::default());
        let class = m.st.names.of("Class");
        let instance = m.st.names.of("instance");
        let ty = m.st.prop();
        m.env.push(crate::env::Const { name: instance, lparams: vec![class], ty, kind: crate::env::Kind::Axiom, unsafe_: false });
        m.info.instances.push(crate::info::InstEntry { name: instance, class, prio: 1000.into(),
            synth_order: Arc::new(Vec::new()), scope: None, module: crate::info::ALWAYS });
        m.prepare_instance_indexes();
        let saved = m.xcands.environment(m.info.instances.len());
        m.prepare_instance_indexes();
        assert!(std::ptr::eq(&*saved.lparams, &*m.xcands.lparams));
        assert_eq!(m.instance_lparams(0), Some(1));
    }
}

impl Meta {
    /// `dt_get_unify_inst` on the instance tree, by priority (a stable sort), from an earlier declaration when it
    /// retrieved the same.
    pub(crate) fn inst_unify(&mut self, trie: &InstTrie, body: Expr) -> R<Arc<[u32]>> {
        let mut scratch = std::mem::take(&mut self.xcands.scratch);
        let r = self.inst_unify_keyed(trie, body, &mut scratch);
        self.xcands.scratch = scratch;
        r
    }
    fn inst_unify_keyed(&mut self, trie: &InstTrie, body: Expr, scratch: &mut (Vec<u32>, Vec<(bool, u32)>, Vec<u32>)) -> R<Arc<[u32]>> {
        if self.xcands_key(body, scratch).is_none() {
            return self.inst_unify_go(trie, body);
        }
        let key = &scratch.0;
        if let Some((c, found)) = self.xcands.map.get(key.as_slice()) {
            if self.shared_readable(found) {
                self.xcands.hits += 1;
                return Ok(c.clone());
            }
            self.xcands.refused += 1;
        }
        let mark = self.shared_begin();
        let r = self.inst_unify_go(trie, body);
        let found = self.shared_end(mark);
        let c = r?;
        if let Some(found) = found {
            self.xcands.stores += 1;
            self.xcands.map.insert(scratch.0.clone(), (c.clone(), found));
        }
        Ok(c)
    }

    pub(super) fn prepare_instance_lparams(&mut self) {
        let from = self.xcands.lparams.len();
        if from < self.info.instances.len() {
            self.xcands.lparams.extend(self.info.instances.iter().skip(from).map(|e| self.env.lparam_count(e.name).map_or(u32::MAX, |k| k as u32)));
        }
    }

    pub(super) fn push_instance_lparams(&mut self, n: Name) {
        let k = self.env.lparam_count(n).map_or(u32::MAX, |k| k as u32);
        self.xcands.lparams.push(k);
    }
    /// Count only the first `n` instances' universe parameters.
    pub(super) fn truncate_instance_lparams(&mut self, n: usize) {
        self.xcands.lparams.truncate(n);
    }

    /// The number of universe parameters of instance `i`, `None` when it is not in the environment.
    pub(crate) fn instance_lparams(&self, i: u32) -> Option<usize> {
        let n = self.xcands.lparams[i as usize];
        (n != u32::MAX).then_some(n as usize)
    }

    fn inst_unify_go(&mut self, trie: &InstTrie, body: Expr) -> R<Arc<[u32]>> {
        let mut c = self.dt_get_unify_inst(trie, body)?;
        c.sort_by_key(|&i| {
            let priority = self.info.instances.at(i as usize).prio;
            (priority.len(), priority)
        });
        Ok(c.into())
    }

    /// The key of `body` in `scratch.0`, `None` when it has none.
    fn xcands_key(&mut self, body: Expr, scratch: &mut (Vec<u32>, Vec<(bool, u32)>, Vec<u32>)) -> Option<()> {
        let (toks, vars, lvars) = scratch;
        toks.clear();
        vars.clear();
        lvars.clear();
        toks.push(self.cfg.bits() | (!self.opts.reducible_class_field as u32) << 31);
        // Scoped environment entries can suppress duplicate local entries. Key the suffix actually
        // inserted in the tree, whose positions are the cached candidates' indices.
        toks.push((self.info.instances.len() - self.local.base) as u32);
        for i in self.local.base..self.info.instances.len() {
            let entry = self.info.instances.at(i);
            toks.extend([entry.name.0, entry.prio.len() as u32]);
            toks.extend_from_slice(entry.prio);
        }
        self.ser(body, toks, vars, lvars, MAX_CANDIDATE_KEY_TOKENS)?;
        toks.push(u32::MAX);
        for &(fv, i) in vars.iter() {
            if fv {
                let d = &self.fvars[i as usize];
                if d.val.is_some() && !d.nondep {
                    return None;
                }
            } else {
                let wild = self.cfg.stuck_ex || (self.is_assignable(i) && self.mvars[i as usize].kind != MKind::SyntheticOpaque);
                toks.push(wild as u32 | (self.dassign.contains_key(&i) as u32) << 1);
            }
        }
        Some(())
    }
}

impl XCands {
    pub(super) fn environment(&self, instances: usize) -> Self {
        let mut lparams = self.lparams.clone();
        if lparams.len() > instances { lparams.truncate(instances); }
        Self { lparams, ..Self::default() }
    }
}
