//! Constant types and values with their universe parameters instantiated, kept across declarations. Within a
//! declaration they are cached by the constant's type or value and the level list; the same instantiations come
//! back in later declarations, as with the universe parameters every declaration names alike. Instantiations at
//! level lists without metavariables are persisted when their declaration ends, and a later declaration whose
//! level list is lasting reads them: the result is the persisted term that substituting again would intern to.
//! Constants may share a type or value term and name their universe parameters in different orders, so an entry
//! holds the parameter list it substituted and answers only for that list.
use super::Meta;
use crate::expr::Expr;
use crate::level::Levels;
use crate::name::Name;
use rustc_hash::FxHashMap;

#[derive(Default)]
pub struct Lasting {
    /// Instantiations by constant type or value and level list, each with the universe parameters it substituted,
    /// all persisted.
    map: FxHashMap<(Expr, Levels), Vec<(Box<[Name]>, Expr)>>,
    /// This declaration's instantiations at level lists without metavariables, to persist when it ends.
    pending: Vec<(Expr, Box<[Name]>, Levels, Expr)>,
    pub hits: std::cell::Cell<u64>,
    pub stores: u64,
}

impl Lasting {
    /// A module begins: what earlier modules of the process instantiated is not read (ideas/heartbeats.md, rule 6).
    pub(crate) fn begin_module(&mut self) {
        crate::shared::clear_map(&mut self.map);
        self.pending.clear();
    }
}

impl Meta {
    /// The instantiation of `t` (a constant's type or value) at `us` from an earlier declaration.
    pub(crate) fn lasting_get(&self, t: Expr, ps: &[Name], us: Levels) -> Option<Expr> {
        if !self.st.lv.list_is_lasting(us) {
            return None;
        }
        let r = self.lasting.map.get(&(t, us))?.iter().find(|(qs, _)| **qs == *ps)?.1;
        self.lasting.hits.set(self.lasting.hits.get() + 1);
        Some(r)
    }

    /// Note the instantiation `r` of `t`'s universe parameters `ps` at `us`, for later declarations, when `t`
    /// outlives the declaration (it is not the type or value of a constant the declaration itself made).
    pub(crate) fn lasting_note(&mut self, t: Expr, ps: &[Name], us: Levels, r: Expr) {
        if self.st.lv.list_flags(us) & crate::level::HAS_MVAR == 0 && self.st.ex.is_lasting(t) {
            self.lasting.pending.push((t, ps.into(), us, r));
        }
    }

    /// Persist this declaration's instantiations; before the store forgets its terms.
    pub(super) fn lasting_persist(&mut self) {
        for (t, ps, us, r) in std::mem::take(&mut self.lasting.pending) {
            let (Some(us), Some(r)) = (self.st.lv.persist_list(us), self.st.persist(r)) else { return };
            let entries = self.lasting.map.entry((t, us)).or_default();
            if !entries.iter().any(|(qs, _)| *qs == ps) {
                entries.push((ps, r));
                self.lasting.stores += 1;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::env::{Const, Env, Kind, Store};
    use crate::expr::BI;
    use crate::meta::Meta;

    #[test]
    fn instantiations_follow_each_constants_parameter_order() {
        let mut st = Store::empty();
        let [u, v, a, b, x, c1, c2] = ["u", "v", "a", "b", "x", "C1", "C2"].map(|s| st.names.of(s));
        let (lu, lv) = (st.lv.param(u), st.lv.param(v));
        let (su, sv) = (st.sort(lu), st.sort(lv));
        let ty = st.pi(x, BI::Default, su, sv);
        let (la, lb) = (st.lv.param(a), st.lv.param(b));
        let us = st.lv.list(&[la, lb]);
        let constant = |name, lparams| Const { name, lparams, ty, kind: Kind::Axiom, unsafe_: false };
        let mut m = Meta::new(st, Env::from_consts(vec![constant(c1, vec![u, v]), constant(c2, vec![v, u])]), Default::default());
        let arrow = |m: &mut Meta, from, to| {
            let (from, to) = (m.st.sort(from), m.st.sort(to));
            m.st.pi(x, BI::Default, from, to)
        };
        // The second declaration reads the instantiations the first one persisted.
        for _ in 0..2 {
            let (first, second) = (m.instantiate_type(c1, us), m.instantiate_type(c2, us));
            assert_eq!(first, Some(arrow(&mut m, la, lb)));
            assert_eq!(second, Some(arrow(&mut m, lb, la)));
            m.reset();
        }
        assert!(m.lasting.hits.get() >= 2);
    }
}
