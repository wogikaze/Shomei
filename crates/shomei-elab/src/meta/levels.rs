//! Universe level unification (Lean's `LevelDefEq.lean`).
use super::{Meta, R};
use crate::expr::{E, Expr};
use crate::level::{LNode, Level};

#[derive(PartialEq, Eq, Clone, Copy)]
enum LB {
    True,
    False,
    Undef,
}

/// Why `retry_postponed` failed: the constraint `lhs =?= rhs` does not hold, or constraints are left stuck.
pub enum PostponedFailure {
    Constraint(super::Postponed),
    Stuck,
}

fn lb(b: bool) -> LB {
    if b { LB::True } else { LB::False }
}

impl Meta {
    fn level_occurs(&self, m: Level, l: Level) -> bool {
        if self.st.lv.same_level(m, l) {
            return true;
        }
        match self.st.lv.get(l) {
            LNode::Succ(a) => self.level_occurs(m, a),
            LNode::Max(a, b) | LNode::IMax(a, b) => self.level_occurs(m, a) || self.level_occurs(m, b),
            _ => false,
        }
    }
    fn strict_occurs_max(&self, m: Level, l: Level) -> bool {
        fn visit(me: &Meta, m: Level, l: Level) -> bool {
            match me.st.lv.get(l) {
                LNode::Max(a, b) => visit(me, m, a) || visit(me, m, b),
                _ => !me.st.lv.same_level(l, m) && me.level_occurs(m, l),
            }
        }
        match self.st.lv.get(l) {
            LNode::Max(a, b) => visit(self, m, a) || visit(self, m, b),
            _ => false,
        }
    }
    fn max_args_diff(&mut self, m: u32, l: Level, acc: Level) -> Level {
        match self.st.lv.get(l) {
            LNode::Max(a, b) => {
                let acc = self.max_args_diff(m, a, acc);
                self.max_args_diff(m, b, acc)
            }
            LNode::MVar(i) if i == m => acc,
            _ => self.st.lv.max(acc, l),
        }
    }
    /// `dec l`, assigning a metavariable `?m := ?n + 1` if needed.
    pub fn dec_level(&mut self, l: Level) -> Option<Level> {
        let s = self.save();
        let r = self.dec_aux(l, true);
        if r.is_none() {
            self.restore(s);
        }
        r
    }
    fn dec_aux(&mut self, l: Level, can_assign: bool) -> Option<Level> {
        match self.st.lv.get(l) {
            LNode::Zero | LNode::Param(_) => None,
            LNode::MVar(m) => match self.lassignment(m) {
                Some(v) => self.dec_aux(v, can_assign),
                None => {
                    if !self.is_lassignable(m) || !can_assign {
                        return None;
                    }
                    let u = self.new_lmvar();
                    let su = self.st.lv.succ(u);
                    self.lassign_set(m, su);
                    Some(u)
                }
            },
            LNode::Succ(a) => Some(a),
            LNode::Max(a, b) | LNode::IMax(a, b) => {
                let a = self.dec_aux(a, false)?;
                let b = self.dec_aux(b, false)?;
                Some(self.st.lv.max(a, b))
            }
        }
    }
    /// Lean's `solve`.
    fn lsolve(&mut self, u: Level, v: Level) -> R<LB> {
        Ok(match (self.st.lv.get(u), self.st.lv.get(v)) {
            (LNode::MVar(m), _) => {
                if !self.is_lassignable(m) {
                    return Ok(LB::Undef);
                }
                if let LNode::MVar(m2) = self.st.lv.get(v)
                    && self.lmvars[m2 as usize].depth > self.lmvars[m as usize].depth
                {
                    self.lassign_set(m2, u);
                    return Ok(LB::True);
                }
                if !self.level_occurs(u, v) {
                    self.lassign_set(m, v);
                    return Ok(LB::True);
                }
                if matches!(self.st.lv.get(v), LNode::Max(..)) && !self.strict_occurs_max(u, v) {
                    let n = self.new_lmvar();
                    let v2 = self.max_args_diff(m, v, n);
                    self.lassign_set(m, v2);
                    return Ok(LB::True);
                }
                LB::Undef
            }
            (_, LNode::MVar(_)) => LB::Undef,
            (LNode::Zero, LNode::Max(a, b)) => {
                let z = Level(0);
                lb(self.is_level_defeq(z, a)? && self.is_level_defeq(z, b)?)
            }
            (LNode::Zero, LNode::IMax(_, b)) => lb(self.is_level_defeq(Level(0), b)?),
            (LNode::Zero, LNode::Succ(_)) => LB::False,
            (LNode::Succ(a), _) => {
                if matches!(self.st.lv.get(v), LNode::Param(_)) {
                    return Ok(LB::False);
                }
                if matches!(self.st.lv.get(a), LNode::MVar(_)) && self.level_occurs(a, v) {
                    return Ok(LB::Undef);
                }
                match self.dec_level(v) {
                    Some(v2) => lb(self.is_level_defeq(a, v2)?),
                    None => LB::Undef,
                }
            }
            _ => {
                if self.cfg.univ_approx && (self.try_approx_self_max(u, v) || self.try_approx_max_max(u, v)) {
                    return Ok(LB::True);
                }
                LB::Undef
            }
        })
    }
    /// Lean's `tryApproxSelfMax`: `u =?= max u ?m` as `?m := u` (the first pattern that fits decides).
    fn try_approx_self_max(&mut self, u: Level, v: Level) -> bool {
        let LNode::Max(v1, v2) = self.st.lv.get(v) else { return false };
        let (other, m) = match (self.st.lv.get(v2), self.st.lv.get(v1)) {
            (LNode::MVar(m), _) => (v1, m),
            (_, LNode::MVar(m)) => (v2, m),
            _ => return false,
        };
        if !self.st.lv.same_level(u, other) {
            return false;
        }
        self.lassign_set(m, u);
        true
    }
    /// Lean's `tryApproxMaxMax`: `max u₁ u₂ =?= max u₁ ?w` as `?w := u₂` (the first pattern that fits decides).
    fn try_approx_max_max(&mut self, u: Level, v: Level) -> bool {
        let LNode::Max(u1, u2) = self.st.lv.get(u) else { return false };
        let LNode::Max(v1, v2) = self.st.lv.get(v) else { return false };
        let (other, m) = match (self.st.lv.get(v2), self.st.lv.get(v1)) {
            (LNode::MVar(m), _) => (v1, m),
            (_, LNode::MVar(m)) => (v2, m),
            _ => return false,
        };
        if self.st.lv.same_level(u1, other) {
            self.lassign_set(m, u2);
        } else if self.st.lv.same_level(u2, other) {
            self.lassign_set(m, u1);
        } else {
            return false;
        }
        true
    }
    /// Lean's `hasAssignableMVar`: `e` mentions a metavariable this depth can assign, a universe one included.
    pub fn has_assignable_mvar(&self, e: Expr) -> bool {
        let mut seen = rustc_hash::FxHashSet::default();
        let mut todo = vec![e];
        while let Some(e) = todo.pop() {
            if !self.st.ex.has_any_mvar(e) || !seen.insert(e) {
                continue;
            }
            match self.st.get(e) {
                E::Const(_, us) => {
                    if self.st.lv.list_get(us).iter().any(|&l| self.has_assignable_lmvar(l)) {
                        return true;
                    }
                }
                E::Sort(l) => {
                    if self.has_assignable_lmvar(l) {
                        return true;
                    }
                }
                E::MVar(m) => {
                    if self.is_assignable(m) {
                        return true;
                    }
                }
                E::App(f, a) => todo.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([t, b]),
                E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
                E::MData(_, x) | E::Proj(_, _, x) => todo.push(x),
                _ => {}
            }
        }
        false
    }
    fn has_assignable_lmvar(&self, l: Level) -> bool {
        if !self.st.lv.has_mvar(l) {
            return false;
        }
        match self.st.lv.get(l) {
            LNode::MVar(m) => self.is_lassignable(m),
            LNode::Succ(a) => self.has_assignable_lmvar(a),
            LNode::Max(a, b) | LNode::IMax(a, b) => self.has_assignable_lmvar(a) || self.has_assignable_lmvar(b),
            _ => false,
        }
    }
    /// Lean's `isLevelDefEqAuxImpl`. With `isDefEqStuckEx`, a constraint on a metavariable that cannot be assigned
    /// here is stuck.
    pub fn is_level_defeq(&mut self, lhs: Level, rhs: Level) -> R<bool> {
        if let (LNode::Succ(a), LNode::Succ(b)) = (self.st.lv.get(lhs), self.st.lv.get(rhs)) {
            return self.is_level_defeq(a, b);
        }
        self.trace_node_before(
            super::trace::Class::LevelDefEq,
            |_| Ok(crate::md![super::msg_data::MsgData::Level(lhs), " =?= ", super::msg_data::MsgData::Level(rhs)]),
            |me| me.is_level_defeq_core(lhs, rhs),
        )
    }
    fn is_level_defeq_core(&mut self, lhs: Level, rhs: Level) -> R<bool> {
        if self.st.lv.same_level(lhs, rhs) {
            return Ok(true);
        }
        let (lb, lk) = self.st.lv.offset(lhs);
        let (rb, rk) = self.st.lv.offset(rhs);
        if self.st.lv.same_level(lb, rb) {
            return Ok(lk == rk);
        }
        let l2 = self.normalize_level(lhs);
        let r2 = self.normalize_level(rhs);
        if !self.st.lv.same_level(l2, lhs) || !self.st.lv.same_level(r2, rhs) {
            return self.is_level_defeq(l2, r2);
        }
        match self.lsolve(lhs, rhs)? {
            LB::True => return Ok(true),
            LB::False => return Ok(false),
            LB::Undef => {}
        }
        match self.lsolve(rhs, lhs)? {
            LB::True => return Ok(true),
            LB::False => return Ok(false),
            LB::Undef => {}
        }
        if !self.has_assignable_lmvar(lhs) && !self.has_assignable_lmvar(rhs) {
            let is_mvar = |me: &Self, l: Level| matches!(me.st.lv.get(l), LNode::MVar(_));
            if self.cfg.stuck_ex && (is_mvar(self, lhs) || is_mvar(self, rhs)) {
                self.trace_leaf(super::trace::Class::LevelDefEqStuck, |_| {
                    crate::md![super::msg_data::MsgData::Level(lhs), " =?= ", super::msg_data::MsgData::Level(rhs)]
                });
                return Err(crate::meta::Ex::stuck());
            }
            return Ok(false);
        }
        self.add_postponed(lhs, rhs);
        Ok(true)
    }
    pub fn is_levels_defeq(&mut self, us: &[Level], vs: &[Level]) -> R<bool> {
        if us.len() != vs.len() {
            return Ok(false);
        }
        for (&u, &v) in us.iter().zip(vs) {
            if !self.is_level_defeq(u, v)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    /// Lean's `processPostponed`: retry the postponed level constraints while that makes progress. A constraint
    /// that fails is the error (`exceptionOnFailure` reports it); without `may_postpone`, constraints left stuck fail.
    pub fn retry_postponed(&mut self, may_postpone: bool) -> R<Result<(), PostponedFailure>> {
        loop {
            let ps = self.take_postponed();
            if ps.is_empty() {
                return Ok(Ok(()));
            }
            let n = ps.len();
            for p in ps {
                let start = self.postponed.len();
                if !self.is_level_defeq(p.lhs, p.rhs)? {
                    return Ok(Err(PostponedFailure::Constraint(p)));
                }
                if self.postponed.len() > start {
                    for entry in &mut self.postponed.as_mut_slice()[start..] {
                        entry.origin = p.origin.clone();
                    }
                }
            }
            if self.postponed.len() >= n {
                // No progress.
                if may_postpone {
                    return Ok(Ok(()));
                }
                // Lean tries to solve `?u =?= max ...` by approximations
                // only with `univApprox`; report failure.
                return Ok(Err(PostponedFailure::Stuck));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Env, Store};

    #[test]
    fn normalization_orders_lean_made_metavariables_by_their_names() {
        // Lean code made `?u` (`_uniq.3`) before `?v` (`_uniq.5`), but the engine declared `?v` first.
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let names = &mut m.st.names;
        let uniq = names.of("_uniq");
        let (u_name, v_name) = (names.num(uniq, 3), names.num(uniq, 5));
        let v = m.new_lean_lmvar(crate::meta::LMVarOrder { created_after: 0, lean_name: v_name });
        let u = m.new_lean_lmvar(crate::meta::LMVarOrder { created_after: 0, lean_name: u_name });
        let (u1, v1) = (m.st.lv.succ(u), m.st.lv.succ(v));
        let max = m.st.lv.max_raw(v1, u1);
        let normal = m.normalize_level(max);
        assert_eq!(normal, m.st.lv.max_raw(u1, v1));
        // The engine's own metavariables keep their creation order, before those of a Lean run started later.
        let w = m.new_lmvar();
        let w1 = m.st.lv.succ(w);
        let max = m.st.lv.max_raw(u1, w1);
        let normal = m.normalize_level(max);
        assert_eq!(normal, m.st.lv.max_raw(u1, w1));
    }

    #[test]
    fn level_comparisons_survive_persistence() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let u_name = m.n("u");
        let v_name = m.n("v");
        let u = m.st.lv.mk(LNode::Param(u_name));
        let v = m.st.lv.mk(LNode::Param(v_name));
        let promoted = m.st.lv.persist(u).unwrap();
        assert_eq!(u, promoted, "a level without metavariables is made persisted");
        assert!(m.is_level_defeq(u, promoted).unwrap());
        let next = m.st.lv.succ(promoted);
        assert!(!m.is_level_defeq(u, next).unwrap());
        let max = m.st.lv.max_raw(u, next);
        assert!(m.is_level_defeq(max, next).unwrap());
        assert!(m.st.lv.geq(&m.st.names, next, u));
        assert!(m.st.lv.is_equiv(&m.st.names, u, promoted));

        m.cfg.univ_approx = true;
        let hole = m.new_lmvar();
        let rhs = m.st.lv.max_raw(promoted, hole);
        assert!(m.is_level_defeq(u, rhs).unwrap());
        assert_eq!(m.instantiate_level(hole), u);

        let hole = m.new_lmvar();
        let lhs = m.st.lv.max_raw(u, v);
        let rhs = m.st.lv.max_raw(promoted, hole);
        assert!(m.is_level_defeq(lhs, rhs).unwrap());
        assert_eq!(m.instantiate_level(hole), v);
    }

    #[test]
    fn level_instantiation_simplifies_equal_levels_across_persistence() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let name = m.n("u");
        let u = m.st.lv.mk(LNode::Param(name));
        let promoted = m.st.lv.persist(u).unwrap();
        let v_name = m.n("v");
        let v = m.st.lv.mk(LNode::Param(v_name));

        let hole = m.new_lmvar();
        let LNode::MVar(id) = m.st.lv.get(hole) else { unreachable!() };
        m.lassign_set(id, promoted);
        assert_eq!(u, promoted, "a level without metavariables is made persisted");
        for term in [m.st.lv.max_raw(u, hole), m.st.lv.imax_raw(u, hole)] {
            let result = m.instantiate_level(term);
            assert_eq!(m.st.lv.get(result), LNode::Param(name));
        }
        for term in [m.st.lv.max_raw(u, v), m.st.lv.imax_raw(u, v)] {
            let result = m.st.lv.instantiate(term, &[v_name], &[promoted]);
            assert_eq!(m.st.lv.get(result), LNode::Param(name));
        }
    }
}
