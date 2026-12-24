import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Tactic.Use
import Mathlib.Tactic.Set
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.ByCases
import Mathlib.Tactic.Push
import Batteries.Tactic.PermuteGoals

/-! The small tactics: `pick_goal`, `use`, `set`, `contrapose`, `symm`, `push` and those that push negations. -/

namespace MTac

theorem pick_second (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  pick_goal 2
  · exact hq
  · exact hp

theorem pick_last (p q r : Prop) (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal -1
  · exact hr
  · exact hp
  · exact hq

theorem swap_goals (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  swap
  · exact hq
  · exact hp

theorem on_goals (p q r : Prop) (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r := by
  refine ⟨?_, ?_, ?_⟩
  on_goal 2 => exact hq
  on_goal 1 -1 => first | exact hp | exact hr

theorem use_one : ∃ x : Nat, x = x := by use 42

theorem use_two : ∃ x : Nat, ∃ y : Nat, x = y := by use 42, 42

theorem use_nonempty : Nonempty Nat := by use 5

theorem use_left (f : Nat → Nat) (h : f 3 ≤ 7) : ∃ x, f x ≤ 7 ∧ 0 ≤ x := by
  use 3
  exact ⟨h, Nat.zero_le 3⟩

theorem use_and (f : Nat → Nat) (h : f 3 ≤ 7) (h' : f 3 = 2) : ∃ x, f x ≤ 7 ∧ f x = 2 := by
  use 3

theorem use_pair : ∃ p : Nat × Nat, p.1 = p.2 := by use! (42, 42)

theorem use_flat : ∃ n : {n : Nat // n % 2 = 0}, n.val > 10 := by
  use! 20
  decide

theorem use_mem (s : Set Nat) (h : 3 ∈ s) : ∃ x ∈ s, x < 4 := by
  use 3, h
  decide

theorem use_disch (s : Set Nat) (h : 3 ∈ s) : ∃ x, x ∈ s := by
  use (discharger := assumption) 3

theorem set_with (x : Nat) (h : x + x - x = 3) : x + x - x = 3 := by
  set y := x + x with hy
  exact h

theorem set_rev (x : Nat) (h : x + x - x = 3) : x + x - x = 3 := by
  set y : Nat := x + x with ← hy
  rw [← hy] at h
  exact h

theorem set_plain (x : ℝ) (h : x * x + 1 = 3) : (x * x + 1) * 1 = 3 := by
  set y := x * x + 1
  rw [mul_one]
  exact h

theorem set_only (x : Nat) (h : x = 3) : x = 3 := by
  set! y := x with hy
  rw [← hy, hy]
  exact h

theorem contrapose_arrow (p q : Prop) (h : ¬q → ¬p) : p → q := by
  contrapose
  exact h

theorem contrapose_not (p q : Prop) (h : q → ¬p) : p → ¬q := by
  contrapose
  exact h

theorem contrapose_ne (a b c : Nat) (h : a = b → c = 0) : c ≠ 0 → a ≠ b := by
  contrapose
  exact h

theorem contrapose_hyp (p q : Prop) (h : ¬q → ¬p) (hp : p) : q := by
  contrapose hp
  exact h hp

theorem contrapose_with (p q : Prop) (h : ¬q → ¬p) (hp : p) : q := by
  contrapose hp with hq
  exact h hq

theorem contrapose_iff (p q : Prop) (h : ¬p ↔ ¬q) : p ↔ q := by
  contrapose
  exact h

theorem contrapose_push (a b : ℝ) (h : b ≤ a → 1 ≤ a) : a < 1 → a < b := by
  contrapose!
  exact h

theorem contrapose_push_hyp (a b : ℝ) (h : b ≤ a → 1 ≤ a) (ha : a < 1) : a < b := by
  contrapose! ha
  exact h ha

theorem symm_goal (a b : Nat) (h : a = b) : b = a := by
  symm
  exact h

theorem symm_hyp (a b : Nat) (h : a = b) : b = a := by
  symm at h
  exact h

theorem symm_iff (p q : Prop) (h : p ↔ q) : q ↔ p := by
  symm
  exact h

theorem symm_ne (a b : Nat) (h : a ≠ b) : b ≠ a := by
  symm
  exact h

theorem push_forall (f : Nat → Nat) (h : ∃ x, f x ≤ 3) : ¬∀ x, 3 < f x := by
  push Not
  exact h

theorem push_and (p q : Prop) (h : p → ¬q) : ¬(p ∧ q) := by
  push Not
  exact h

theorem push_distrib (p q : Prop) (h : ¬p ∨ ¬q) : ¬(p ∧ q) := by
  push +distrib Not
  exact h

theorem push_at (f : ℝ → ℝ) (h : ¬∀ ε > 0, ∃ δ > 0, f δ < ε) : ∃ ε > 0, ∀ δ > 0, ε ≤ f δ := by
  push Not at h
  exact h

theorem push_neg_at (f : ℝ → ℝ) (h : ¬∀ ε > 0, ∃ δ > 0, f δ < ε) : ∃ ε > 0, ∀ δ > 0, ε ≤ f δ := by
  push_neg at h
  exact h

theorem push_mem (x : Nat) (s : Set Nat) (h : x = 2 ∨ x ∉ s) : x ∈ {2} ∪ sᶜ := by
  push _ ∈ _
  exact h

theorem by_contra_push (a b : ℝ) (h : b ≤ a → False) : a < b := by
  by_contra! h'
  exact h h'

theorem by_contra_unnamed (a b : ℝ) (h : b ≤ a → False) : a < b := by
  by_contra!
  exact h this

theorem by_contra_and (p q : Prop) (h : p → q → False) : ¬p ∨ ¬q := by
  by_contra! ⟨hp, hq⟩
  exact h hp hq

theorem by_contra_typed (a b : ℝ) (h : b ≤ a → False) : a < b := by
  by_contra! h' : b ≤ a
  exact h h'

theorem by_cases_push (a b : ℝ) (p : Prop) (h : a < b → p) (h' : b ≤ a → p) : p := by
  by_cases! hab : a < b
  · exact h hab
  · exact h' hab

end MTac
