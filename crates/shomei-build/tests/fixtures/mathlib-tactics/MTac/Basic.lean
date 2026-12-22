import Mathlib.Tactic.SimpRw
import Mathlib.Order.Basic

/-! `simp_rw` (Mathlib) and `by_contra` (Batteries). -/

namespace MTac

theorem simp_rw_binders {a : ℕ}
    (h1 : ∀ a b : ℕ, a - 1 ≤ b ↔ a ≤ b + 1)
    (h2 : ∀ a b : ℕ, a ≤ b ↔ ∀ c, c < a → c < b) :
    (∀ b, a - 1 ≤ b) = ∀ b c : ℕ, c < a → c < b + 1 := by
  simp_rw [h1, h2]

theorem simp_rw_at (f : ℕ → ℕ) (hf : ∀ x, f x = x) (a : ℕ) (h : f (f a) = 3) : a = 3 := by
  simp_rw [hf] at h
  exact h

theorem simp_rw_backwards (f : ℕ → ℕ) (hf : ∀ x, x = f x) (a : ℕ) (h : a = 3) : f a = 3 := by
  simp_rw [← hf]
  exact h

theorem simp_rw_under_binder (f : ℕ → ℕ) (hf : ∀ x, f x = x + 0) (g : ℕ → ℕ) (hg : ∀ x, g x = x) :
    (fun x => g (f x)) = fun x => x := by
  simp_rw [hf, hg]
  rfl

theorem by_contra_plain (p : Prop) (h : ¬¬p) : p := by
  by_contra hn
  exact h hn

theorem by_contra_negation (a b : ℕ) (h : a < b) : ¬ b ≤ a := by
  by_contra hle
  exact absurd h (Nat.not_lt.mpr hle)

theorem by_contra_this (p : Prop) [Decidable p] (h : ¬¬p) : p := by
  by_contra
  exact h this

theorem by_contra_pattern (p q : Prop) (h : ¬¬(p ∧ q)) : p := by
  by_contra hp
  exact h fun ⟨hp', _⟩ => hp hp'

end MTac

/-! Terms whose kinds libraries have macros for, which do not take them: a `match` without `~q(…)` (Qq), a
structure instance without `__ := e` (Mathlib's `Spread`). -/

namespace MTac

theorem match_term (o : Option ℕ) (h : o = none) : (match o with | some n => n | none => 0) = 0 := by
  subst h
  rfl

theorem struct_term (a b : ℕ) (h : a = b) : ({ fst := a, snd := b } : ℕ × ℕ) = (b, b) := by
  subst h
  rfl

end MTac
