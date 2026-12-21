//! Declaration-local term caches, keyed by term, transparency and whnf configuration (Lean's `configKey`), with packed
//! matcher argument lists.
use super::Transparency;
use crate::env::Store;
use crate::expr::{E, Expr, BI, KV, KVal, Node};
use crate::level::{LNode, Level, Levels};
use crate::name::Name;
use rustc_hash::FxHashMap;

/// A key: the term, the transparency and the whnf configuration's bits (`Cfg::whnf_bits`, 0 for the default one).
pub type TermKey = (Expr, Transparency, u32);

/// The default configuration's entries partitioned by transparency, the others' together.
pub struct TermCache<V> {
    default: [FxHashMap<Expr, V>; 6],
    variant: FxHashMap<TermKey, V>,
}

impl<V> Default for TermCache<V> {
    fn default() -> Self { Self { default: std::array::from_fn(|_| FxHashMap::default()), variant: FxHashMap::default() } }
}

impl<V> TermCache<V> {
    #[inline]
    pub fn get(&self, key: &TermKey) -> Option<&V> {
        if key.2 == 0 { self.default[key.1 as usize].get(&key.0) } else { self.variant.get(key) }
    }

    #[inline]
    pub fn insert(&mut self, key: TermKey, value: V) {
        if key.2 == 0 { self.default[key.1 as usize].insert(key.0, value); } else { self.variant.insert(key, value); }
    }

    pub fn clear(&mut self) {
        for map in &mut self.default { crate::shared::clear_map(map); }
        crate::shared::clear_map(&mut self.variant);
    }
}

#[derive(Default)]
pub struct MatcherCache {
    choices: TermCache<Choice>,
    args: Vec<Expr>,
}

struct Choice {
    start: usize,
    /// Argument count, or the stuck expression ID when there is no alternative.
    len_or_stuck: u32,
    alternative: u32,
}

impl MatcherCache {
    pub fn get(&self, key: &TermKey) -> Option<Result<(usize, &[Expr]), Expr>> {
        let choice = self.choices.get(key)?;
        Some(if choice.alternative == u32::MAX {
            Err(Expr(choice.len_or_stuck))
        } else {
            Ok((choice.alternative as usize, &self.args[choice.start..choice.start + choice.len_or_stuck as usize]))
        })
    }

    pub fn insert(&mut self, key: TermKey, choice: Result<(usize, &[Expr]), Expr>) {
        let start = self.args.len();
        let (alternative, len_or_stuck) = match choice {
            Ok((alternative, args)) => {
                // A matcher's alternatives and their arguments are bounded by its application arity.
                let alternative = u32::try_from(alternative).expect("matcher alternative index");
                let len = u32::try_from(args.len()).expect("matcher argument count");
                self.args.extend_from_slice(args);
                (alternative, len)
            }
            Err(stuck) => (u32::MAX, stuck.0),
        };
        self.choices.insert(key, Choice { alternative, start, len_or_stuck });
    }

    pub fn clear(&mut self) {
        self.choices.clear();
        crate::shared::clear_vec(&mut self.args);
    }
}

/// Intern structural cache keys within one declaration. `ALPHA` ignores binder
/// names and annotations, as Lean's synthesis caches do.
#[derive(Clone, Default)]
pub(crate) struct ShapeKeys<const ALPHA: bool> {
    expr_keys: FxHashMap<Expr, Expr>,
    /// Canonical children identify a term even if it was copied to persistent storage.
    expr_nodes: FxHashMap<Node, Expr>,
    level_keys: FxHashMap<Level, Level>,
    level_nodes: FxHashMap<LNode, Level>,
    level_lists: FxHashMap<smallvec::SmallVec<[Level; 4]>, Levels>,
    numeric_literals: FxHashMap<num_bigint::BigUint, u32>,
    string_literals: FxHashMap<Box<str>, u32>,
    metadata_maps: FxHashMap<Box<[(Name, KVal)]>, KV>,
}

impl<const ALPHA: bool> ShapeKeys<ALPHA> {
    pub(crate) fn clear(&mut self) {
        self.expr_keys.clear();
        self.expr_nodes.clear();
        self.level_keys.clear();
        self.level_nodes.clear();
        self.level_lists.clear();
        self.numeric_literals.clear();
        self.string_literals.clear();
        self.metadata_maps.clear();
    }

    /// Choose the first current representative of each structural shape. The store may
    /// promote a closed term to persistent storage while this cache is live.
    pub(crate) fn key(&mut self, st: &Store, e: Expr) -> Expr {
        if let Some(&key) = self.expr_keys.get(&e) { return key; }
        crate::units::unit(crate::units::Path::Traverse);
        let shape = match st.get(e) {
            E::App(f, a) => E::App(self.key(st, f), self.key(st, a)),
            E::Lam(name, bi, t, b) => {
                let (name, bi) = if ALPHA { (Name::ANON, BI::Default) } else { (name, bi) };
                E::Lam(name, bi, self.key(st, t), self.key(st, b))
            }
            E::Pi(name, bi, t, b) => {
                let (name, bi) = if ALPHA { (Name::ANON, BI::Default) } else { (name, bi) };
                E::Pi(name, bi, self.key(st, t), self.key(st, b))
            }
            E::Let(name, t, v, b, nd) => {
                let name = if ALPHA { Name::ANON } else { name };
                E::Let(name, self.key(st, t), self.key(st, v), self.key(st, b), nd)
            }
            E::Proj(name, index, arg) => {
                let index = self.proj_index_key(st, index);
                E::Proj(name, index, self.key(st, arg))
            }
            E::Const(name, levels) => {
                E::Const(name, self.level_list_key(st, levels))
            }
            E::Sort(level) => E::Sort(self.level_key(st, level)),
            E::BigNat(id) => E::BigNat(self.bignat_key(st, id)),
            E::Str(id) => E::Str(self.str_key(st, id)),
            E::MData(kv, arg) => {
                let kv = self.kv_key(st, kv);
                E::MData(kv, self.key(st, arg))
            }
            // Lean's synthesis caches key a local by its FVarId, which every declaration for it shares.
            E::FVar(x) if ALPHA => E::FVar(st.fvar_root(x)),
            node => node,
        };
        let key = *self.expr_nodes.entry(Node::of(shape)).or_insert(e);
        self.expr_keys.insert(e, key);
        key
    }

    pub(crate) fn proj_index_key(&mut self, st: &Store, index: crate::expr::ProjIndex) -> crate::expr::ProjIndex {
        match index {
            crate::expr::ProjIndex::Small(i) => crate::expr::ProjIndex::Small(i),
            crate::expr::ProjIndex::Big(id) => crate::expr::ProjIndex::Big(self.bignat_key(st, id)),
        }
    }

    pub(crate) fn level_list_key(&mut self, st: &Store, levels: Levels) -> Levels {
        let ls: smallvec::SmallVec<[Level; 4]> = st.lv.list_get(levels).into();
        let keys = ls.into_iter().map(|l| self.level_key(st, l)).collect();
        *self.level_lists.entry(keys).or_insert(levels)
    }

    pub(crate) fn bignat_key(&mut self, st: &Store, id: u32) -> u32 {
        let value = &st.ex.bignats[id as usize];
        *self.numeric_literals.entry(value.clone()).or_insert(id)
    }

    pub(crate) fn str_key(&mut self, st: &Store, id: u32) -> u32 {
        let value = &st.ex.strs[id as usize];
        *self.string_literals.entry(value.clone()).or_insert(id)
    }

    pub(crate) fn kv_key(&mut self, st: &Store, kv: KV) -> KV {
        *self.metadata_maps.entry(st.kv_entries(kv).into()).or_insert(kv)
    }

    pub(crate) fn level_key(&mut self, st: &Store, level: Level) -> Level {
        if let Some(&key) = self.level_keys.get(&level) { return key; }
        let shape = match st.lv.get(level) {
            LNode::Succ(l) => LNode::Succ(self.level_key(st, l)),
            LNode::Max(l, r) => LNode::Max(self.level_key(st, l), self.level_key(st, r)),
            LNode::IMax(l, r) => LNode::IMax(self.level_key(st, l), self.level_key(st, r)),
            node => node,
        };
        let key = *self.level_nodes.entry(shape).or_insert(level);
        self.level_keys.insert(level, key);
        key
    }
}

/// WHNF under Lean's full configuration, scoped to the command for reduction diagnostics.
#[derive(Default)]
pub struct DiagnosticWhnf {
    keys: ShapeKeys<false>,
    values: FxHashMap<(Expr, u64), Expr>,
}

impl DiagnosticWhnf {
    pub(super) fn key(&mut self, st: &Store, e: Expr, config: u64) -> (Expr, u64) {
        (self.keys.key(st, e), config)
    }

    pub(super) fn get(&self, key: &(Expr, u64)) -> Option<&Expr> {
        self.values.get(key)
    }

    pub(super) fn insert(&mut self, key: (Expr, u64), value: Expr) {
        self.values.insert(key, value);
    }

    pub(crate) fn clear(&mut self) {
        *self = Self::default();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn transparency_and_configuration_partitions_keep_distinct_results_and_clear_together() {
        let mut cache = TermCache::default();
        let modes = [Transparency::None, Transparency::Reducible, Transparency::Instances,
            Transparency::Implicit, Transparency::Default, Transparency::All];
        for (i, &mode) in modes.iter().enumerate() {
            for cfg in [0, 5] {
                assert_eq!(cache.get(&(Expr(7), mode, cfg)), None);
                cache.insert((Expr(7), mode, cfg), 2 * i + cfg as usize);
            }
        }
        for (i, &mode) in modes.iter().enumerate() {
            for cfg in [0, 5] { assert_eq!(cache.get(&(Expr(7), mode, cfg)), Some(&(2 * i + cfg as usize))); }
            assert_eq!(cache.get(&(Expr(7), mode, 1)), None);
        }
        cache.clear();
        for mode in modes { for cfg in [0, 5] { assert_eq!(cache.get(&(Expr(7), mode, cfg)), None); } }
    }

    #[test]
    fn packed_choices_preserve_stuck_empty_and_nonempty_results() {
        let mut cache = MatcherCache::default();
        for round in 0..3 {
            for i in 0..2048 {
                let key = (Expr(i), Transparency::Default, 0);
                assert!(cache.get(&key).is_none());
                let args = [Expr(i + 1), Expr(i + 2)];
                let choice = match i % 3 { 0 => Err(Expr(i + 3)), 1 => Ok((2, &[][..])), _ => Ok((3, &args[..])) };
                cache.insert(key, choice);
            }
            for i in 0..2048 {
                let key = (Expr(i), Transparency::Default, 0);
                let args = [Expr(i + 1), Expr(i + 2)];
                let expected = match i % 3 { 0 => Err(Expr(i + 3)), 1 => Ok((2, &[][..])), _ => Ok((3, &args[..])) };
                assert_eq!(cache.get(&key), Some(expected), "round {round}, key {i}");
                assert!(cache.get(&(Expr(i), Transparency::Reducible, 0)).is_none());
                assert!(cache.get(&(Expr(i), Transparency::Default, 1)).is_none());
            }
            cache.clear();
        }
    }

    // Lazily decoded terms are leap-elab's: Shomei's environment holds its terms.
    #[cfg(any())]
    #[test]
    fn shape_keys_equate_local_and_lazily_persisted_terms() {
        let mut st = Store::empty();
        let f = st.names.of("Fintype");
        let a = st.names.of("Nat");
        let zero = st.lv.mk(LNode::Zero);
        let us = st.lv.list(&[zero]);
        let empty = st.lv.list(&[]);
        let f_local = st.ex.intern(&st.lv, Node::of(E::Const(f, us)));
        let a_local = st.ex.intern(&st.lv, Node::of(E::Const(a, empty)));
        let app_local = st.ex.intern(&st.lv, Node::of(E::App(f_local, a_local)));
        let mut keys = ShapeKeys::<true>::default();
        let k_before = keys.key(&st, app_local);

        // Simulate mid-declaration lazy constant decoding promoting the same leaves to persistent storage.
        let p_zero = st.lv.intern_persisted_shared(LNode::Zero).unwrap();
        let p_us = st.lv.intern_list_persisted_shared(&[p_zero]).unwrap();
        let p_empty = st.lv.intern_list_persisted_shared(&[]).unwrap();
        let f_persisted = st.ex.intern_persisted_shared(&st.lv, Node::of(E::Const(f, p_us))).unwrap();
        let a_persisted = st.ex.intern_persisted_shared(&st.lv, Node::of(E::Const(a, p_empty))).unwrap();
        assert_ne!(f_local, f_persisted);
        let app_rebuilt = st.ex.intern(&st.lv, Node::of(E::App(f_persisted, a_persisted)));
        assert_ne!(app_local, app_rebuilt);
        assert_eq!(keys.key(&st, app_rebuilt), k_before);
    }
}
