//! Mathlib's `compute_degree` (`Mathlib/Tactic/ComputeDegree.lean`), as Shomei's own: a goal about the degree or a
//! coefficient of a polynomial is taken apart by the lemma that its two head symbols choose.

use super::Elab;
use super::tactic::{ApplyConfig, Goals};
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::{ApplySubject, R, err};
use crate::syntax::Syntax;
use num_bigint::BigUint;

const COEFF: &str = "AddMonoidAlgebra.coeff";

/// `twoHeadsArgs`: the function on the left, the relation, the head of the polynomial, and which of the right side
/// and the index of the coefficient are metavariables.  An anonymous name is empty.
struct Heads {
    of: &'static str,
    rel: &'static str,
    head: String,
    mvars: Vec<bool>,
}

/// `getCongrLemma`.
fn congr_lemma(h: &Heads) -> &'static str {
    match (h.of, h.rel, h.mvars.as_slice()) {
        (_, "LE.le", [false]) => "le_trans",
        (_, "LT.lt", [false]) => "lt_of_le_of_lt",
        ("Polynomial.natDegree", "Eq", [false]) => "Mathlib.Tactic.ComputeDegree.natDegree_eq_of_le_of_coeff_ne_zero'",
        ("Polynomial.degree", "Eq", [false]) => "Mathlib.Tactic.ComputeDegree.degree_eq_of_le_of_coeff_ne_zero'",
        (COEFF, "Eq", [false, false]) => "Mathlib.Tactic.ComputeDegree.coeff_congr",
        (COEFF, "Eq", [false, true]) => "Eq.trans",
        (COEFF, "Eq", [true, false]) => "Mathlib.Tactic.ComputeDegree.coeff_congr_lhs",
        _ => "id",
    }
}

/// `dispatchLemma`; `id` is for what it does nothing about.
fn dispatch_lemma(h: &Heads) -> String {
    if h.of.is_empty() || h.rel.is_empty() {
        return "id".into();
    }
    if h.mvars.contains(&false) {
        return congr_lemma(h).into();
    }
    // The lemmas about `natDegree`, `degree` and `coeff`: those of the tactic, marked `*`, or `Polynomial`'s.
    let lemmas = match h.head.as_str() {
        "zero" => ["*natDegree_zero_le", "degree_zero_le", "coeff_zero"],
        "one" => ["*natDegree_one_le", "degree_one_le", "coeff_one"],
        "many" | "Nat.cast" | "NatCast.natCast" => ["*natDegree_natCast_le", "degree_natCast_le", "coeff_natCast_ite"],
        "HAdd.hAdd" => ["natDegree_add_le_of_le", "degree_add_le_of_le", "*coeff_add_of_eq"],
        "HSub.hSub" => ["natDegree_sub_le_of_le", "degree_sub_le_of_le", "*coeff_sub_of_eq"],
        "HMul.hMul" => ["natDegree_mul_le_of_le", "degree_mul_le_of_le", "*coeff_mul_add_of_le_natDegree_of_eq_ite"],
        "HPow.hPow" => ["natDegree_pow_le_of_le", "degree_pow_le_of_le", "*coeff_pow_of_natDegree_le_of_eq_ite'"],
        "Neg.neg" => ["natDegree_neg_le_of_le", "degree_neg_le_of_le", "*coeff_neg_of_eq"],
        "Polynomial.X" => ["natDegree_X_le", "degree_X_le", "coeff_X"],
        "Int.cast" | "IntCast.intCast" => ["*natDegree_intCast_le", "degree_intCast_le", "*coeff_intCast_ite"],
        "Polynomial.monomial" => ["natDegree_monomial_le", "degree_monomial_le", "coeff_monomial_apply"],
        "Polynomial.C" => ["*natDegree_C_le", "degree_C_le", "coeff_C"],
        "HSMul.hSMul" => ["*natDegree_smul_le_of_le", "*degree_smul_le_of_le", "*coeff_smul"],
        _ => ["le_rfl", "le_rfl", "rfl"],
    };
    let lemma = match (h.of, h.rel) {
        ("Polynomial.natDegree", "LE.le") => lemmas[0],
        ("Polynomial.degree", "LE.le") => lemmas[1],
        (COEFF, "Eq") => lemmas[2],
        (_, "LE.le") => "le_rfl",
        _ => "rfl",
    };
    match lemma {
        "le_rfl" | "rfl" => lemma.into(),
        _ => match lemma.strip_prefix('*') {
            Some(own) => format!("Mathlib.Tactic.ComputeDegree.{own}"),
            None => format!("Polynomial.{lemma}"),
        },
    }
}

impl<C: Core> Elab<C> {
    /// `getType''`.
    fn cd_type(&mut self, g: u32) -> Expr {
        let ty = self.m.mdecl(g).ty;
        let ty = self.m.instantiate_mvars(ty);
        self.cleanup_annotations(ty)
    }

    /// `Expr.numeral?`.
    fn cd_numeral(&self, mut e: Expr) -> Option<BigUint> {
        if let Some(n) = self.raw_nat_lit(e) {
            return Some(n);
        }
        while let E::MData(_, inner) = self.m.st_ref().get(e) {
            e = inner;
        }
        let (head, a) = self.head_name_args(e);
        match (head.as_str(), a.as_slice()) {
            ("Nat.succ", &[n]) => self.cd_numeral(n).map(|n| n + 1u32),
            ("OfNat.ofNat", &[_, n, _]) => self.cd_numeral(n),
            ("Nat.zero", []) => Some(BigUint::ZERO),
            _ => None,
        }
    }

    /// `twoHeadsArgs`.
    fn cd_heads(&self, e: Expr) -> Heads {
        let none = |rel| Heads { of: "", rel, head: String::new(), mvars: vec![] };
        let is_mvar = |e: Expr| matches!(self.m.st_ref().get(e), E::MVar(_));
        let (rel, a) = self.head_name_args(e);
        let (rel, lhs, rhs) = match (rel.as_str(), a.as_slice()) {
            ("Eq", &[_, l, r]) => ("Eq", l, r),
            ("LE.le", &[_, _, l, r]) => ("LE.le", l, r),
            ("LT.lt", &[_, _, l, r]) => ("LT.lt", l, r),
            _ => return none(""),
        };
        let (of, a) = self.head_name_args(lhs);
        let (of, pol, mvars) = match (of.as_str(), a.as_slice()) {
            ("Polynomial.natDegree", &[_, _, p]) => ("Polynomial.natDegree", p, vec![is_mvar(rhs)]),
            ("Polynomial.degree", &[_, _, p]) => ("Polynomial.degree", p, vec![is_mvar(rhs)]),
            ("DFunLike.coe", &[_, _, _, _, f, c]) => match self.head_name_args(f) {
                (f, a) if f == COEFF && a.len() == 4 => (COEFF, a[3], vec![is_mvar(rhs), is_mvar(c)]),
                _ => return none(rel),
            },
            _ => return none(rel),
        };
        let head = match self.cd_numeral(pol) {
            Some(n) if n == BigUint::ZERO => "zero".to_string(),
            Some(n) if n == BigUint::from(1u32) => "one".to_string(),
            Some(_) => "many".to_string(),
            None => match self.head_name_args(pol) {
                (f, a) if f == "DFunLike.coe" && a.len() == 6 => match self.head_name_args(a[4]).0 {
                    f if f == "Polynomial.monomial" || f == "Polynomial.C" => f,
                    _ => String::new(),
                },
                // A constant of one of the names above.
                (f, _) if ["zero", "one", "many"].contains(&f.as_str()) => String::new(),
                (f, _) => f,
            },
        };
        Heads { of, rel, head, mvars }
    }

    /// `applyConst`.
    fn cd_apply(&mut self, g: u32, lemma: &str) -> R<Goals> {
        self.enter_goal(g);
        let c = self.m.n(lemma);
        let c = self.mk_const(c, &[])?;
        self.apply_core_cfg(g, c, ApplyConfig::default(), ApplySubject::Constant)
    }

    /// Whether `e` has a metavariable for a term (`hasExprMVar`), its assignments put in.
    fn cd_open(&self, e: Expr) -> bool {
        self.m.st_ref().ex.has_mvar(e)
    }

    /// `tryRfl`.
    fn cd_try_rfl(&mut self, goals: Goals) -> R<Goals> {
        let (mut open, mut closed) = (Vec::new(), Vec::new());
        for g in goals {
            let ty = self.cd_type(g);
            if self.cd_open(ty) { open.push(g) } else { closed.push(g) }
        }
        let mut tried = Vec::new();
        for g in closed {
            match self.observing(|me| me.cd_apply(g, "rfl"))? {
                Some(new) => tried.extend(new),
                None => tried.push(g),
            }
        }
        let mut out = Vec::new();
        for g in open {
            let ty = self.m.mdecl(g).ty;
            let ty = self.m.instantiate_mvars(ty);
            let is_mvar = |me: &Self, e: Expr| matches!(me.m.st_ref().get(e), E::MVar(_));
            let assignable = match self.head_name_args(ty) {
                (h, a) if h == "Eq" && a.len() == 3 => is_mvar(self, a[2]) && !self.cd_open(a[1]) || is_mvar(self, a[1]) && !self.cd_open(a[2]),
                _ => false,
            };
            if assignable {
                out.extend(self.cd_apply(g, "rfl")?);
            } else {
                out.push(g);
            }
        }
        out.extend(tried);
        Ok(out)
    }

    /// `miscomputedDegree?`: whether the goal of the type `t`, which is false, says something about the degree.
    fn cd_miscomputed(&self, t: Expr) -> bool {
        let (h, a) = self.head_name_args(t);
        match (h.as_str(), a.as_slice()) {
            ("Ne" | "Eq", [_, _, _]) => true,
            ("LE.le", &[ty, _, _, _]) => self.head_name_args(ty).0 == "Nat",
            _ => false,
        }
    }

    /// `compute_degree` and `compute_degree !`.
    pub(super) fn tac_compute_degree(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let goal = self.main_goal(goals)?;
        self.enter_goal(goal);
        let target = self.cd_type(goal);
        let heads = self.cd_heads(target);
        if heads.rel.is_empty() {
            return err("'compute_degree' inapplicable. The goal is expected to be '≤', '<' or '='.");
        }
        if heads.of.is_empty() {
            return err("'compute_degree' inapplicable. The LHS must be an application of 'natDegree', 'degree', or 'coeff'.");
        }
        let mut work = self.cd_apply(goal, &dispatch_lemma(&heads))?;
        let mut left = Vec::new();
        while !work.is_empty() {
            // `splitApply`.
            if !self.m.tick() {
                return Err(self.m.limit_error("compute_degree"));
            }
            let mut progress = Vec::new();
            for g in work {
                let ty = self.cd_type(g);
                if dispatch_lemma(&self.cd_heads(ty)) == "id" { left.push(g) } else { progress.push(g) }
            }
            work = Vec::new();
            for g in progress {
                let ty = self.cd_type(g);
                let lemma = dispatch_lemma(&self.cd_heads(ty));
                work.extend(self.cd_apply(g, &lemma)?);
            }
        }
        let mut mine = self.cd_try_rfl(left)?;
        let clean = self.stx(
            r#"(Lean.Parser.Tactic.tacticTry_ "try" (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null
              (Lean.Parser.Tactic.anyGoals "any_goals" (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null
                (Lean.Parser.Tactic.Conv.conv "conv" (null) (null) "=>" (Lean.Parser.Tactic.Conv.convSeq (Lean.Parser.Tactic.Conv.convSeq1Indented (null
                  (Lean.Parser.Tactic.Conv.lhs "lhs") ";"
                  (Lean.Parser.Tactic.Conv.simp "simp"
                    (Lean.Parser.Tactic.optConfig (null (Lean.Parser.Tactic.configItem (Lean.Parser.Tactic.posConfigItem "+" `decide))))
                    (null) (null "only") (null "[" (null (Lean.Parser.Tactic.simpLemma (null) (null) `Nat.cast_withBot)) "]"))
                  ";" (Mathlib.Tactic.normNumConv "norm_num" (Lean.Parser.Tactic.optConfig (null)) (null) (null))))))))))))))"#,
            &[],
        );
        self.eval_tactic(&clean, &mut mine)?;
        self.prune(&mut mine);
        if stx.arg(1).nargs() > 0 {
            let (mut new, mut wrong) = (Vec::new(), Vec::new());
            for g in std::mem::take(&mut mine) {
                let try_hard = self.stx(
                    r#"(Lean.Parser.Tactic.tacticTry_ "try" (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null
                      (Lean.Parser.Tactic.anyGoals "any_goals" (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null
                        (Lean.Parser.Tactic.«tactic_<;>_»
                          (Lean.Parser.Tactic.«tactic_<;>_»
                            (Mathlib.Tactic.normNum "norm_num" (Lean.Parser.Tactic.optConfig (null)) (null) (null) (null)) "<;>"
                            (Lean.Parser.Tactic.tacticNorm_cast__ "norm_cast" (Lean.Parser.Tactic.optConfig (null)) (null)))
                          "<;>" (Lean.Parser.Tactic.tacticTry_ "try" (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null
                            (Lean.Parser.Tactic.assumption "assumption"))))))))))))))"#,
                    &[],
                );
                let mut one = vec![g];
                self.enter_goal(g);
                self.eval_tactic(&try_hard, &mut one)?;
                self.prune(&mut one);
                for &h in &one {
                    let ty = self.cd_type(h);
                    if self.is_false(ty) {
                        wrong.push(g);
                        break;
                    }
                }
                new.extend(one);
            }
            mine = new;
            if self.head_name_args(target).0 == "Eq" {
                for g in wrong {
                    let ty = self.cd_type(g);
                    if self.cd_miscomputed(ty) {
                        return err("compute_degree: the given degree is not the degree that was computed");
                    }
                }
            }
        }
        goals.splice(0..1, mine);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn heads(of: &'static str, rel: &'static str, head: &str, mvars: &[bool]) -> Heads {
        Heads { of, rel, head: head.into(), mvars: mvars.to_vec() }
    }

    #[test]
    fn a_known_side_goes_through_a_congruence() {
        assert_eq!(dispatch_lemma(&heads("Polynomial.natDegree", "LE.le", "HAdd.hAdd", &[false])), "le_trans");
        assert_eq!(dispatch_lemma(&heads(COEFF, "Eq", "HAdd.hAdd", &[false, true])), "Eq.trans");
        assert_eq!(dispatch_lemma(&heads(COEFF, "LE.le", "HAdd.hAdd", &[false, false])), "id");
        assert_eq!(dispatch_lemma(&heads("", "LE.le", "", &[])), "id");
    }

    #[test]
    fn the_head_of_the_polynomial_chooses_the_lemma() {
        assert_eq!(dispatch_lemma(&heads("Polynomial.degree", "LE.le", "Polynomial.X", &[true])), "Polynomial.degree_X_le");
        assert_eq!(dispatch_lemma(&heads(COEFF, "Eq", "Polynomial.C", &[true, true])), "Polynomial.coeff_C");
        assert_eq!(dispatch_lemma(&heads("Polynomial.natDegree", "LE.le", "f", &[true])), "le_rfl");
        assert_eq!(dispatch_lemma(&heads("Polynomial.natDegree", "Eq", "HAdd.hAdd", &[true])), "rfl");
    }
}
