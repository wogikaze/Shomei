//! Model-based theory combination (`Lean/Meta/Tactic/Grind/MBTC.lean`): arguments of one function that a solver's model
//! makes equal are offered as case splits.
#![forbid(unsafe_code)]
use super::{Grind, Solver, SplitInfo};
use crate::core::Core;
use crate::elab::Elab;
use crate::expr::{E, Expr};
use crate::info::Red;
use crate::meta::R;
use rustc_hash::{FxHashMap, FxHashSet};

impl<C: Core> Elab<C> {
    /// `isInterpretedTerm`.
    fn gr_interpreted_term(&mut self, g: &Grind, e: Expr) -> bool {
        let f = self.m.st_ref().app_fn(e);
        let Some(c) = self.m.st_ref().const_name(f) else {
            return matches!(self.m.st_ref().get(e), E::Nat(_) | E::BigNat(_));
        };
        let n = &g.n;
        [n.hadd, n.hmul, n.hsub, n.hsmul, n.neg, n.hdiv, n.hmod, n.one, n.zero, n.inv, n.nat_cast, n.ite, n.dite, n.of_nat, n.fin_val, n.to_q, n.bitvec_to_nat, n.bitvec_to_int]
            .contains(&c)
    }

    fn gr_mbtc_interpreted(&mut self, g: &Grind, s: Solver, e: Expr) -> bool {
        if self.gr_interpreted_term(g, e) {
            return s != Solver::Cutsat || !self.cutsat_nonlinear(g, e);
        }
        let f = self.m.st_ref().app_fn(e);
        self.m.st_ref().const_name(f).is_some_and(|c| c == g.n.le || c == g.n.lt || c == g.n.dvd)
    }

    /// `mbtc` with the model of the solver `s`.
    pub(super) fn gr_mbtc(&mut self, g: &mut Grind, s: Solver) -> R<bool> {
        if !g.cfg.mbtc || g.g.split.num >= g.cfg.splits {
            return Ok(false);
        }
        // The function, the place, and the parts that must be the same term: those that are not are `None`.
        type Key = (Expr, usize, Vec<Option<Expr>>);
        let mut map: FxHashMap<Key, Vec<(Expr, Expr)>> = FxHashMap::default();
        let mut seen: FxHashSet<SplitInfo> = FxHashSet::default();
        let mut found: Vec<(Expr, SplitInfo)> = vec![];
        for e in g.g.exprs.clone() {
            let (f, args) = self.m.st_ref().app_args(e);
            if args.is_empty() || !g.g.is_congr_root(e) {
                continue;
            }
            if let Some(c) = self.m.st_ref().const_name(f) {
                let cast = [g.n.ring_to_q, g.n.to_q, g.n.nat_cast, g.n.int_cast].contains(&c);
                if args.len() == 3 && c == self.m.k().eq || args.len() == 4 && c == g.n.heq || cast || self.m.info().red(c) == Red::InstanceReducible {
                    continue;
                }
            }
            if self.gr_mbtc_interpreted(g, s, e) {
                continue;
            }
            let mut infos = None;
            for (i, &arg) in args.iter().enumerate() {
                let Some(arg) = g.g.root_opt(arg) else { continue };
                let theory = match s {
                    Solver::Cutsat => g.g.n(arg).terms[s as usize].is_some(),
                    _ => self.lin_theory_var(g, arg),
                };
                if !theory {
                    continue;
                }
                if infos.is_none() {
                    infos = Some(self.m.fun_info(f, args.len())?);
                }
                let infos = infos.as_ref().expect("just made");
                let mut mask = Vec::with_capacity(args.len());
                for (j, &a) in args.iter().enumerate() {
                    mask.push(if i != j && self.canon_is_support(infos, j, a)? { Some(a) } else { None });
                }
                let others = map.entry((f, i, mask)).or_default();
                if others.iter().any(|o| o.0 == arg) {
                    continue;
                }
                let list = others.clone();
                others.push((arg, e));
                for (b, app) in list.into_iter().rev() {
                    let eq = match s {
                        Solver::Cutsat => self.cutsat_eq_assignment(g, arg, b)?,
                        _ => self.lin_eq_assignment(g, arg, b),
                    };
                    if !eq || !self.gr_same_type(g, arg, b)? {
                        continue;
                    }
                    let (l, r) = if self.ac_expr_lt_pub(arg, b) { (arg, b) } else { (b, arg) };
                    let eq = self.gr_eq(g, l, r)?;
                    let eq = self.ga_canon(g, eq)?;
                    let c = SplitInfo::Arg { a: e, b: app, i: i as u32, eq };
                    if seen.insert(c) {
                        found.push((eq, c));
                    }
                }
            }
        }
        if found.is_empty() || g.g.split.num > g.cfg.splits {
            return Ok(false);
        }
        // `qsort` by the equations.
        let mut sorted: Vec<(Expr, SplitInfo)> = Vec::with_capacity(found.len());
        for x in found {
            let mut at = sorted.len();
            while at > 0 && self.ac_expr_lt_pub(x.0, sorted[at - 1].0) {
                at -= 1;
            }
            sorted.insert(at, x);
        }
        let mut result = vec![];
        for (eq, c) in sorted {
            if g.g.split.added.contains(&c) {
                continue;
            }
            let SplitInfo::Arg { a, b, .. } = c else { continue };
            let gen_ = g.g.generation(a).max(g.g.generation(b));
            self.gr_internalize(g, eq, gen_, None)?;
            result.push(c);
        }
        for &c in &result {
            self.gr_add_split(g, c);
        }
        Ok(!result.is_empty())
    }
}
