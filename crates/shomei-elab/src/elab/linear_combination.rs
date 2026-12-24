//! Mathlib's `linear_combination` (`Mathlib/Tactic/LinearCombination.lean`), as Shomei's own.

use super::linarith::Ineq;
use super::stx_tmpl::Bind;
use super::tactic::Goals;
use super::{Elab, Postpone};
use crate::core::Core;
use crate::expr::Expr;
use crate::meta::{R, Transparency, err};
use crate::syntax::Syntax;

const NS: &str = "Mathlib.Tactic.LinearCombination.";

/// `Expanded`: the proof of a comparison, or a value.
enum Expanded {
    Proof(Ineq, Syntax),
    Const(Syntax),
}

/// `Ineq.addRelRelData`.
fn add_lemma(a: Ineq, b: Ineq) -> &'static str {
    use Ineq::*;
    match (a, b) {
        (Eq, Eq) => "Mathlib.Tactic.LinearCombination.add_eq_eq",
        (Eq, Le) => "Mathlib.Tactic.LinearCombination.add_eq_le",
        (Eq, Lt) => "Mathlib.Tactic.LinearCombination.add_eq_lt",
        (Le, Eq) => "Mathlib.Tactic.LinearCombination.add_le_eq",
        (Le, Le) => "add_le_add",
        (Le, Lt) => "add_lt_add_of_le_of_lt",
        (Lt, Eq) => "Mathlib.Tactic.LinearCombination.add_lt_eq",
        (Lt, Le) => "add_lt_add_of_lt_of_le",
        (Lt, Lt) => "add_lt_add",
    }
}

/// `Ineq.relImpRelData`: the lemma, and the relation of what it leaves.
fn imp_lemma(hyp: Ineq, goal: Ineq) -> Option<(&'static str, Ineq)> {
    use Ineq::*;
    Some(match (hyp, goal) {
        (Eq, Eq) => ("eq_of_eq", Eq),
        (Eq, Le) => ("le_of_eq", Le),
        (Eq, Lt) => ("lt_of_eq", Lt),
        (Le, Le) => ("le_of_le", Le),
        (Le, Lt) => ("lt_of_le", Lt),
        (Lt, Le) => ("le_of_lt", Le),
        (Lt, Lt) => ("lt_of_lt", Le),
        (Le | Lt, Eq) => return None,
    })
}

fn max(a: Ineq, b: Ineq) -> Ineq {
    use Ineq::*;
    match (a, b) {
        (Lt, _) | (_, Lt) => Lt,
        (Le, _) | (_, Le) => Le,
        (Eq, Eq) => Eq,
    }
}

const NONNEG: &str = "coefficients of inequalities in 'linear_combination' must be nonnegative";
const LINEAR: &str = "'linear_combination' supports only linear operations";

impl<C: Core> Elab<C> {
    /// A lemma applied to terms.
    fn lemma_stx(&mut self, name: &str, args: Vec<Syntax>) -> Syntax {
        let f = self.quoted_global(name);
        self.app_stx(f, args)
    }

    /// `rescale`, with the lemmas `{name}_const` or `{name}` (`form` has `#` for the relation).
    fn combo_rescale(&mut self, form: &str, ty: Option<Expr>, p: Syntax, c: Syntax, rel: Ineq) -> R<Expanded> {
        let lemma = |rel: &str, weak: &str| format!("{NS}{}{weak}", form.replace('#', rel));
        if rel == Ineq::Eq {
            return Ok(Expanded::Proof(rel, self.lemma_stx(&lemma("eq", ""), vec![p, c])));
        }
        let e = self.with_synthesize_light(|me| me.elab_term(&c, ty, true, true))?;
        let (strict, h) = self.best_sign(e)?;
        let (name, out, h) = match rel {
            Ineq::Lt if strict => (lemma("lt", ""), Ineq::Lt, h),
            Ineq::Lt => (lemma("lt", "_weak"), Ineq::Le, h),
            _ => (lemma("le", ""), Ineq::Le, if strict { self.mk_app_m("le_of_lt", &[h])? } else { h }),
        };
        let h = self.expr_to_syntax(h)?;
        Ok(Expanded::Proof(out, self.lemma_stx(&name, vec![p, h])))
    }

    /// `expandLinearCombo`.
    fn expand_combo(&mut self, ty: Option<Expr>, stx: &Syntax) -> R<Expanded> {
        self.with_ref(stx, |me| me.with_inc_rec_depth(|me| me.expand_combo_core(ty, stx)))
    }

    fn expand_combo_core(&mut self, ty: Option<Expr>, stx: &Syntax) -> R<Expanded> {
        use Expanded::{Const, Proof};
        let kind = self.kind_name(stx);
        let bin = |stx: &Syntax| (stx.arg(0), stx.arg(2));
        match kind.as_str() {
            "Lean.Parser.Term.paren" => self.expand_combo(ty, &stx.arg(1)),
            "term_+_" => {
                let (a, b) = bin(stx);
                Ok(match (self.expand_combo(ty, &a)?, self.expand_combo(ty, &b)?) {
                    (Const(a), Const(b)) => Const(self.stx(r#"(term_+_ $a "+" $b)"#, &[("a", Bind::One(a)), ("b", Bind::One(b))])),
                    (Proof(r, p), Proof(s, q)) => Proof(max(r, s), self.lemma_stx(add_lemma(r, s), vec![p, q])),
                    (Proof(r, p), Const(_)) | (Const(_), Proof(r, p)) => Proof(r, p),
                })
            }
            "term_-_" => {
                let (a, b) = bin(stx);
                Ok(match (self.expand_combo(ty, &a)?, self.expand_combo(ty, &b)?) {
                    (Const(a), Const(b)) => Const(self.stx(r#"(term_-_ $a "-" $b)"#, &[("a", Bind::One(a)), ("b", Bind::One(b))])),
                    (Proof(r, p), Const(_)) => Proof(r, p),
                    (Const(_), Proof(Ineq::Eq, p)) => Proof(Ineq::Eq, self.lemma_stx("Eq.symm", vec![p])),
                    (Proof(r, p), Proof(Ineq::Eq, q)) => {
                        let q = self.lemma_stx("Eq.symm", vec![q]);
                        let q = self.paren_stx(q);
                        Proof(r, self.lemma_stx(add_lemma(r, Ineq::Eq), vec![p, q]))
                    }
                    (_, Proof(..)) => return err(NONNEG),
                })
            }
            "term-_" => match self.expand_combo(ty, &stx.arg(1))? {
                Const(c) => Ok(Const(self.stx(r#"(term-_ "-" $c)"#, &[("c", Bind::One(c))]))),
                Proof(Ineq::Eq, p) => Ok(Proof(Ineq::Eq, self.lemma_stx("Eq.symm", vec![p]))),
                Proof(..) => err(NONNEG),
            },
            "term_*_" => {
                let (a, b) = bin(stx);
                match (self.expand_combo(ty, &a)?, self.expand_combo(ty, &b)?) {
                    (Const(a), Const(b)) => Ok(Const(self.stx(r#"(term_*_ $a "*" $b)"#, &[("a", Bind::One(a)), ("b", Bind::One(b))]))),
                    (Proof(r, p), Const(c)) => self.combo_rescale("mul_#_const", ty, p, c, r),
                    (Const(c), Proof(r, p)) => self.combo_rescale("mul_const_#", ty, p, c, r),
                    (Proof(..), Proof(..)) => err(LINEAR),
                }
            }
            "term_•_" => {
                let (a, b) = bin(stx);
                match (self.expand_combo(None, &a)?, self.expand_combo(ty, &b)?) {
                    (Const(a), Const(b)) => Ok(Const(self.stx(r#"(term_•_ $a "•" $b)"#, &[("a", Bind::One(a)), ("b", Bind::One(b))]))),
                    (Proof(r, p), Const(c)) => self.combo_rescale("smul_#_const", ty, p, c, r),
                    (Const(c), Proof(r, p)) => self.combo_rescale("smul_const_#", None, p, c, r),
                    (Proof(..), Proof(..)) => err(LINEAR),
                }
            }
            "term_/_" => {
                let (a, b) = bin(stx);
                match (self.expand_combo(ty, &a)?, self.expand_combo(ty, &b)?) {
                    (Const(a), Const(b)) => Ok(Const(self.stx(r#"(term_/_ $a "/" $b)"#, &[("a", Bind::One(a)), ("b", Bind::One(b))]))),
                    (Proof(r, p), Const(c)) => self.combo_rescale("div_#_const", ty, p, c, r),
                    (_, Proof(..)) => err(LINEAR),
                }
            }
            _ => self.with_synthesize(|me| {
                let c = me.with_synthesize_light(|me| me.elab_term(stx, ty, true, true))?;
                let found = me.caught(|me| {
                    let t = me.m.infer(c)?;
                    me.ineq(t)
                })?;
                let c = me.expr_to_syntax(c)?;
                Ok(match found.flatten() {
                    Some((rel, ..)) => Proof(rel, c),
                    None => Const(c),
                })
            }),
        }
    }

    /// `linear_combination (norm := tac)? (exp := n)? e?`.
    pub(in crate::elab) fn tac_linear_combination(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let rest = goals.split_off(1);
        let target = self.enter_goal(g);
        let Some((goal_rel, ty, ..)) = self.ineq(target)? else { return err("Not a comparison") };
        let given = |i: usize| (stx.arg(i).nargs() > 0).then(|| stx.arg(i).arg(0));
        let (norm, exp, input) = (given(1).map(|n| n.arg(3)), given(2).map(|n| n.arg(3)), given(3));
        let combo = match &input {
            Some(e) => self.run_term_elab(Postpone::Yes, |me| me.expand_combo(Some(ty), e))?,
            None => Expanded::Const(Syntax::node(self.k.null, vec![])),
        };
        let (hyp_rel, p) = match combo {
            Expanded::Proof(rel, p) => (rel, p),
            Expanded::Const(_) => {
                let zero = self.stx(r#"(num "0")"#, &[]);
                (Ineq::Eq, self.lemma_stx("Eq.refl", vec![zero]))
            }
        };
        let Some((lemma, new_rel)) = imp_lemma(hyp_rel, goal_rel) else { return err("cannot prove an equality from inequality hypotheses") };
        // `?a` of a quotation, in the macro scope of this call.
        let scope = self.fresh_macro_scope();
        let a = self.m.n("a");
        let a = Syntax::ident(self.add_scope(a, scope));
        let hole = self.stx(r#"(Lean.Parser.Term.syntheticHole "?" $a)"#, &[("a", Bind::One(a))]);
        let one = exp.as_ref().is_none_or(|n| self.text(n).trim() == "1");
        let term = match exp {
            Some(n) if !one => {
                if hyp_rel != Ineq::Eq {
                    return err("linear_combination tactic not implemented for exponentiation of inequality goals");
                }
                self.lemma_stx(&format!("{NS}eq_of_add_pow"), vec![n, p, hole])
            }
            _ => self.lemma_stx(&format!("{NS}{lemma}"), vec![p, hole]),
        };
        let recover = std::mem::replace(&mut self.err_to_sorry, false);
        let r = self.tac_refine(&term, goals);
        self.err_to_sorry = recover;
        r?;
        let rearrange = self.m.n(&format!("{NS}{}_rearrange", match new_rel {
            Ineq::Eq => "eq",
            Ineq::Le => "le",
            Ineq::Lt => "lt",
        }));
        // `tryTactic`.
        let _ = self.backtracking(goals, |me, goals| me.apply_const_pub(rearrange, goals))?;
        match norm {
            Some(norm) => self.eval_tactic(&norm, goals)?,
            None => {
                let g = self.main_goal(goals)?;
                self.enter_goal(g);
                match new_rel {
                    Ineq::Eq => {
                        let mut s = self.atoms(Transparency::Instances)?;
                        self.ring_prove_eq(&mut s, g)?;
                    }
                    Ineq::Le => self.ring_prove_order(g, false)?,
                    Ineq::Lt => self.ring_prove_order(g, true)?,
                }
                goals.remove(0);
            }
        }
        goals.extend(rest);
        Ok(())
    }
}
