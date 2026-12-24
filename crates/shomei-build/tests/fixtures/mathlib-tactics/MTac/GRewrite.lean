import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! `grw` and its kin. -/

namespace MTac.GRewrite

section Order
variable {a b c d n : ℤ}

theorem two (h₁ : a < b) (h₂ : b ≤ c) : a + d ≤ c + d := by grw [h₁, h₂]
theorem modEq (h : a ≡ b [ZMOD n]) : a ^ 2 ≡ b ^ 2 [ZMOD n] := by grw [h]
theorem dvd (h₁ : a ∣ b) (h₂ : b ∣ a ^ 2 * c) : a ∣ b ^ 2 * c := by
  grw [h₁] at *
  exact h₂
theorem back (h₁ : a < b) (h₂ : b ≤ c) : a + d ≤ c + d := by grw [← h₂, ← h₁]
theorem strict (h₁ : a < b) (h₂ : b ≤ c) : a + d < c + d := by
  grw [h₁, h₂]
theorem noRfl (h₁ : a ≤ b) : a + d ≤ b + d := by
  grewrite [h₁]
  exact le_refl _
theorem ge (h : b ≥ a) (h' : b ≤ c) : a ≤ c := by
  grw [← h, h'] 
theorem ge2 (h : b ≥ a) (h' : a + 1 ≤ c) (hd : d = 2) : a + 1 ≤ c + 0 := by
  have h2 : b + 1 ≤ c → a + 1 ≤ c := by
    intro k
    grw [← h, k]
  simpa using h'
theorem at1 (h : a ≤ b) (k : b + 1 ≤ c) : a + 1 ≤ c := by
  grw [← h] at k
  exact k
theorem eqn (h : a = b) (k : b + 1 ≤ c) : a + 1 ≤ c := by
  grw [h, k]
theorem iffn {p q : Prop} (h : p ↔ q) (k : q) : p := by
  grw [h]
  exact k
theorem side {x y : ℤ} (h : 0 ≤ c → x ≤ y) (hc : 0 ≤ c) : c * x ≤ c * y := by
  grw [h hc]
theorem sideGoal {x y : ℤ} (h : 0 < d → x ≤ y) (hc : 0 ≤ c) (hd : 0 < d) : c * x ≤ c * y := by
  grw [h]
  exact hd
theorem quant (f g : ℤ → ℤ) (h : ∀ x, f x ≤ g x) : f 1 + f 2 ≤ g 1 + g 2 := by
  grw [h 1, h 2]
theorem quant1 (f g : ℤ → ℤ) (h : ∀ x, f x ≤ g x) : f 1 + d ≤ g 1 + d := by
  grw [h]
theorem mul {x y : ℤ} (hx : 0 ≤ x) (h : x ≤ y) : x * x ≤ y * y := by
  grw [h]
  exact mul_le_mul_of_nonneg_left h (hx.trans h)
theorem sub (h : a ≤ b) : d - b ≤ d - a := by
  grw [h]
theorem nested (h : a ≤ b) (k : 2 * (b + 1) + d ≤ c) : 2 * (a + 1) + d ≤ c := by
  grw [h, k]
theorem ne (h : a < b) (k : b ≤ c) : a < c := by
  grw [h, k]
theorem implies (h : a ≤ b) : b ≤ c → a ≤ c := by
  grw [h]
  exact id
end Order

section Binders
open Finset

theorem sum (s : Finset ℕ) (f g : ℕ → ℤ) (h : ∀ i, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  grw [h]
theorem sumHyp (s : Finset ℕ) (f g : ℕ → ℤ) (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  gcongr with i hi
  grw [h i hi]
theorem forall_ (p q : ℕ → Prop) (h : ∀ x, p x → q x) : (∀ x, p x) → ∀ x, q x := by
  intro k x
  apply_rw [← h]
  exact k x
theorem exists_ (p q : ℕ → Prop) (h : ∀ x, p x → q x) (k : ∃ x, p x) : ∃ x, q x := by
  apply_rw [h] at k
  exact k
theorem setB (f : ℕ → ℤ) (a b : ℤ) (h : a ≤ b) : (∀ x, b ≤ f x) → ∀ y, a ≤ f y := by
  grw [h]
  exact id
end Binders

section Variants
variable {a b c d : ℤ}

theorem applyRw {p q r : Prop} (h : p → q) (k : p ∧ r) : q ∧ r := by
  apply_rw [h] at k
  exact k
theorem applyRwGoal {p q r : Prop} (h : p → q) (k : p ∧ r) : q ∧ r := by
  apply_rw [← h]
  exact k
theorem applyRewrite {p q r : Prop} (h : p → q) (k : p ∨ r) : q ∨ r := by
  apply_rewrite [h] at k
  exact k
theorem nth (h : a ≤ b) (k : a + b ≤ c) : a + a ≤ c := by
  nth_grw 2 [h]
  exact k
theorem nthRewrite (h : a ≤ b) (k : b + a ≤ c) : a + a ≤ c := by
  nth_grewrite 1 [h]
  exact k
theorem fallback (h : a ≤ b) (k : b ≤ c) : a ≤ c := by
  first
    | grw [k]
      done
    | grw [h, k]
theorem subsets {α : Type*} {s t u : Set α} (h : s ⊆ t) (k : t ∪ u ⊆ u) : s ∪ u ⊆ u := by
  grw [h, k]
theorem membership {α : Type*} {s t : Set α} {x : α} (h : s ⊆ t) (k : x ∈ s) : x ∈ t := by
  grw [h] at k
  exact k
end Variants

end MTac.GRewrite
