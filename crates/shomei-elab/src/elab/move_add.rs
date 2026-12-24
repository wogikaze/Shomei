//! Mathlib's `move_oper`, `move_add` and `move_mul` (`Mathlib/Tactic/MoveAdd.lean`): operands of an associative and
//! commutative operation moved to an end.
use super::fun_prop::lean_qsort;
use super::simp::{SimpCfg, SimpCtx};
use super::tactic::Goals;
use super::{Elab, Postpone};
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::{MKind, R, err};
use crate::name::Name;
use crate::syntax::Syntax;

/// The lemmas `simp` closes the permutation with (`moveOperSimpCtx`).
const LEMMAS: [&str; 20] = [
    "eq_self", "iff_self", "add_comm", "add_assoc", "add_left_comm", "mul_comm", "mul_assoc", "mul_left_comm", "and_comm", "and_assoc",
    "and_left_comm", "or_comm", "or_assoc", "or_left_comm", "max_comm", "max_assoc", "max_left_comm", "min_comm", "min_assoc", "min_left_comm",
];

/// `uniquify`, the terms compared by `eq`: each with the number of equal ones before it.
fn uniquify(xs: &[Expr], eq: &dyn Fn(Expr, Expr) -> bool) -> Vec<(Expr, usize)> {
    xs.iter().enumerate().map(|(i, &x)| (x, xs[..i].iter().filter(|&&y| eq(x, y)).count())).collect()
}

/// `reorderUsing`.
fn reorder_using(xs: &[Expr], instructions: &[(Expr, bool)], eq: &dyn Fn(Expr, Expr) -> bool) -> Vec<Expr> {
    let same = |a: &(Expr, usize), b: &(Expr, usize)| a.1 == b.1 && eq(a.0, b.0);
    let named = uniquify(&instructions.iter().map(|i| i.0).collect::<Vec<_>>(), eq);
    let place = |x: &(Expr, usize)| named.iter().position(|y| same(x, y));
    let mut keyed = Vec::new();
    for (at, x) in uniquify(xs, eq).into_iter().enumerate() {
        let i = place(&x);
        // `weight`.
        let weight = match i {
            Some(i) if instructions[i].1 => i as i64 - named.len() as i64,
            Some(i) => i as i64 + 1,
            None => 0,
        };
        keyed.push((x.0, i.is_some(), weight, at));
    }
    lean_qsort(&mut keyed, &|x, y| if !x.1 && !y.1 { x.3 <= y.3 } else { x.2 <= y.2 });
    keyed.into_iter().map(|x| x.0).collect()
}

impl<C: Core> Elab<C> {
    /// `getAddends`.
    fn mv_addends(&mut self, op: Name, ty: Expr, sum: Expr, out: &mut Vec<Expr>) -> R<()> {
        let (f, args) = self.m.st_ref().app_args(sum);
        if !self.m.st_ref().is_const_of(f, op) {
            out.push(sum);
            return Ok(());
        }
        let mut inside = Vec::new();
        for a in args {
            let t = self.caught(|me| me.m.infer(a))?.unwrap_or(ty);
            if self.m.is_def_eq(ty, t)? {
                inside.push(a);
            }
        }
        for a in inside {
            self.mv_addends(op, ty, a, out)?;
        }
        Ok(())
    }

    /// `getOps`.
    fn mv_ops(&mut self, op: Name, sum: Expr, out: &mut Vec<(Vec<Expr>, Expr)>) -> R<()> {
        let ty = self.caught(|me| me.m.infer(sum))?.unwrap_or(sum);
        let mut parts = Vec::new();
        self.mv_addends(op, ty, sum, &mut parts)?;
        if parts.len() == 1 {
            parts = match self.m.st_ref().get(sum) {
                E::App(f, a) => vec![f, a],
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => vec![t, b],
                E::Let(_, t, v, b, _) => vec![t, v, b],
                E::MData(_, a) | E::Proj(_, _, a) => vec![a],
                _ => Vec::new(),
            };
        } else {
            out.push((parts.clone(), sum));
        }
        for p in parts {
            self.mv_ops(op, p, out)?;
        }
        Ok(())
    }

    /// `Expr.sizeWithoutSharing`.
    fn mv_size(&self, e: Expr) -> u64 {
        1 + match self.m.st_ref().get(e) {
            E::App(a, b) | E::Lam(_, _, a, b) | E::Pi(_, _, a, b) => self.mv_size(a) + self.mv_size(b),
            E::Let(_, t, v, b, _) => self.mv_size(t) + self.mv_size(v) + self.mv_size(b),
            E::MData(_, a) | E::Proj(_, _, a) => self.mv_size(a),
            _ => 0,
        }
    }

    /// `sumList (prepareOp sum)`.
    fn mv_resum(&mut self, sum: Expr, right: bool, xs: &[Expr]) -> Expr {
        let (f, args) = self.m.st_ref().app_args(sum);
        let op = self.m.st().apps(f, &args[..args.len().saturating_sub(2)]);
        if right {
            let (last, init) = xs.split_last().expect("a sum has operands");
            init.iter().rev().fold(*last, |acc, &x| self.m.st().apps(op, &[x, acc]))
        } else {
            xs[1..].iter().fold(xs[0], |acc, &x| self.m.st().apps(op, &[acc, x]))
        }
    }

    /// `permuteExpr`.
    fn mv_permute(&mut self, op: Name, target: Expr, instructions: &[(Expr, bool)]) -> R<Expr> {
        let e = self.m.instantiate_mvars(target);
        let mut sums = Vec::new();
        self.mv_ops(op, e, &mut sums)?;
        let mut steps = Vec::new();
        for (parts, sum) in sums {
            if parts.is_empty() {
                // No operand has the type of the sum: `sumList`'s `default`, which nothing sensible comes of.
                return Err(super::lean_meta::unsupported("move_oper on an operation between types"));
            }
            let order = {
                let st = self.m.st_ref();
                reorder_using(&parts, instructions, &|a, b| st.expr_eqv(a, b))
            };
            let head = self.m.st_ref().app_fn(sum);
            let (and, or) = (self.m.n("And"), self.m.n("Or"));
            let right = self.m.st_ref().is_const_of(head, and) || self.m.st_ref().is_const_of(head, or);
            let new = self.mv_resum(sum, right, &order);
            if !self.m.st_ref().expr_eqv(new, sum) {
                steps.push((self.mv_size(sum), sum, new));
            }
        }
        lean_qsort(&mut steps, &|x, y| y.0 <= x.0);
        if steps.is_empty() {
            return err("The goal is already in the required form");
        }
        let mut out = target;
        for (_, old, new) in steps {
            out = self.m.st().replace(out, &mut |st, x, _| st.expr_eqv(x, old).then_some(new));
        }
        Ok(out)
    }

    /// `move_oper op [rules]`; `op` is given for `move_add` and `move_mul`.
    pub(super) fn tac_move_oper(&mut self, op: Name, rules: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let mut data = Vec::new();
        for rule in rules.arg(1).args().iter().step_by(2) {
            let e = self.elab_tactic_term(&rule.arg(1), None, Postpone::Yes)?;
            data.push((e, rule.arg(0).nargs() > 0));
        }
        // `unifyMovements`.
        let target = self.goal_type(g);
        let mut sums = Vec::new();
        self.mv_ops(op, target, &mut sums)?;
        let mut atoms: Vec<Expr> = sums.into_iter().flat_map(|s| s.0).filter(|&a| !matches!(self.m.st_ref().get(a), E::BVar(_))).collect();
        let mut instructions = Vec::new();
        let mut unmatched = false;
        for (e, left) in data {
            let mut found = None;
            for &a in &atoms {
                if self.m.is_def_eq(a, e)? {
                    found = Some(a);
                    break;
                }
            }
            let Some(a) = found else {
                unmatched = true;
                continue;
            };
            let at = atoms.iter().position(|&b| self.m.st_ref().expr_eqv(a, b)).expect("an atom of the list");
            atoms.remove(at);
            instructions.push((a, left));
        }
        if unmatched {
            return err("Errors:\nThe terms were not matched to any atom");
        }
        // `reorderAndSimp`.
        let ty = self.goal_type(g);
        let ty = self.cleanup_annotations(ty);
        let permuted = self.mv_permute(op, ty, &instructions)?;
        let goal = self.raw_goal_type(g);
        let eq = self.mk_eq(goal, permuted)?;
        let h = self.m.new_mvar(eq, MKind::Natural);
        let mpr = self.mk_app_m("Eq.mpr", &[h])?;
        let two = self.apply_core(g, mpr)?;
        if two.len() != 2 {
            return err(format!("There should only be 2 goals, instead of {}", two.len()));
        }
        let mut open: Goals = two.into_iter().filter(|&v| !self.m.is_assigned(v)).collect();
        let Some(&proof) = open.get(1) else { return err("move_oper: no permutation to prove") };
        let mut ctx = SimpCtx::new(Vec::new(), SimpCfg::default());
        ctx.only_base = true;
        ctx.simprocs = false;
        let lemmas: Vec<_> = LEMMAS.iter().map(|n| (self.m.n(n), false, true, 1000)).collect();
        self.add_local_thms(&mut ctx, &lemmas)?;
        if self.simp_goal(&mut ctx, proof, true, &[], Default::default())?.0.is_some() {
            return err("'move_oper' could not solve the permutation");
        }
        open.retain(|&v| !self.m.is_assigned(v));
        goals.splice(..1, open);
        Ok(())
    }
}
