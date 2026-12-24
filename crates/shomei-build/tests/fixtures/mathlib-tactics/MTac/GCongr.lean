import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! `gcongr`, `gconvert` and `rel`. -/

namespace MTac

theorem gcongr_add (a b c d : ℝ) (h : a ≤ b) (h' : c ≤ d) : a + c ≤ b + d := by
  gcongr

theorem gcongr_mul (a b x c d : ℝ) (h1 : a + 1 ≤ b + 1) (h2 : c + 2 ≤ d + 2) :
    x ^ 2 * a + c ≤ x ^ 2 * b + d := by
  gcongr
  · linarith
  · linarith

theorem gcongr_template (a b c d x : ℝ) (h : a + c + 1 ≤ b + d + 1) :
    x ^ 2 * (a + c) + 5 ≤ x ^ 2 * (b + d) + 5 := by
  gcongr x ^ 2 * ?_ + 5
  linarith

theorem gcongr_depth (a b c d x : ℝ) (h : a + c + 1 ≤ b + d + 1) :
    x ^ 2 * (a + c) + 5 ≤ x ^ 2 * (b + d) + 5 := by
  gcongr 2
  linarith

theorem gcongr_sum (s : Finset ℕ) (f g : ℕ → ℝ) (h : ∀ i, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  gcongr with i hi
  exact h i

theorem gcongr_sum_plain (s : Finset ℕ) (f g : ℕ → ℝ) (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  gcongr
  exact h _ ‹_›

theorem gcongr_lt (a b c : ℝ) (h : a < b) : a + c < b + c := by
  gcongr

theorem gcongr_of_lt (a b c : ℝ) (h : a < b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  gcongr

theorem gcongr_side (a b c : ℝ) (h : a < b) (hc : 3 < c) : c * a < c * b := by
  gcongr

theorem gcongr_sub (a b c d : ℝ) (h : a ≤ b) (h' : c ≤ d) : a - d ≤ b - c := by
  gcongr

theorem gcongr_pow (a b : ℝ) (ha : 0 ≤ a) (h : a ≤ b) : a ^ 3 ≤ b ^ 3 := by
  gcongr

theorem gcongr_subset (s t u : Set ℕ) (h : s ⊆ t) : s ∩ u ⊆ t ∩ u := by
  gcongr

theorem gcongr_and (p q r : Prop) (h : p → q) : p ∧ r → q ∧ r := by
  gcongr

theorem gcongr_exists (p q : ℕ → Prop) (h : ∀ x, p x → q x) : (∃ x, p x) → ∃ x, q x := by
  gcongr with x
  exact h x

theorem gcongr_nat (a b n : ℕ) (h : a ≤ b) : n * a + 3 ≤ n * b + 3 := by
  gcongr

theorem rel_add (a b c d : ℝ) (h : a ≤ b) (h' : c ≤ d) : a + c ≤ b + d := by
  rel [h, h']

theorem rel_mul (a b x c d : ℝ) (h1 : a ≤ b) (h2 : c ≤ d) : x ^ 2 * a + c ≤ x ^ 2 * b + d := by
  rel [h1, h2]

theorem gconvert_forall (h : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, 1 / (n + 1 : ℝ) < ε) :
    ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, 1 / (n + 1 : ℝ) ≤ ε := by
  gconvert h with ε hε N n hn
  exact this.le

theorem calc_gcongr (a b c : ℝ) (h : a ≤ b) (hb : b ≤ c) : a + 1 ≤ c + 1 := by
  calc
    a + 1 ≤ b + 1 := by gcongr
    _ ≤ c + 1 := by gcongr

end MTac
