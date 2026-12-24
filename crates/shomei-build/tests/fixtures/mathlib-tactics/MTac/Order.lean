import Mathlib.Tactic
import Mathlib.Order.BoundedOrder.Lattice

/-! `order`, and the conv tactics `ring_nf` and `norm_num`. -/

namespace MTac.Order

theorem trans_le {α : Type*} [Preorder α] (a b c : α) (h : a ≤ b) (k : b ≤ c) : a ≤ c := by order

theorem trans_lt {α : Type*} [Preorder α] (a b c : α) (h : a < b) (k : b ≤ c) : a < c := by order

theorem pre_eq {α : Type*} [Preorder α] (a b c : α) (h : a = b) (k : b ≤ c) : a ≤ c := by order

theorem antisymm {α : Type*} [PartialOrder α] (a b : α) (h : a ≤ b) (k : b ≤ a) : a = b := by order

theorem part_ne {α : Type*} [PartialOrder α] (a b : α) (h : a ≤ b) (k : a ≠ b) : a < b := by order

theorem part_nlt {α : Type*} [PartialOrder α] (a b c : α) (h : a ≤ b) (k : ¬ a < b) (l : b ≤ c) :
    a ≤ c ∧ b ≤ a := by
  constructor <;> order

theorem lin {α : Type*} [LinearOrder α] (a b : α) (h : ¬ a < b) (k : a ≤ b) : a = b := by order

theorem lin_total {α : Type*} [LinearOrder α] (a b : α) (h : ¬ a ≤ b) : b < a := by order

theorem lin_cycle {α : Type*} [LinearOrder α] (a b c d : α) (h : a ≤ b) (k : b ≤ c) (l : c ≤ d)
    (m : d ≤ a) : b = d := by order

theorem sup_two {α : Type*} [Lattice α] (a b c : α) (h : a ≤ c) (k : b ≤ c) : a ⊔ b ≤ c := by order

theorem inf_two {α : Type*} [Lattice α] (a b c : α) (h : c ≤ a) (k : c ≤ b) : c ≤ a ⊓ b := by order

theorem sup_comm {α : Type*} [Lattice α] (a b : α) : a ⊔ b = b ⊔ a := by order

theorem absorb {α : Type*} [Lattice α] (a b : α) : a ⊔ a ⊓ b = a := by order

theorem top_le {α : Type*} [PartialOrder α] [OrderTop α] (a b : α) (h : ⊤ ≤ a) : b ≤ a := by order

theorem bot_eq {α : Type*} [PartialOrder α] [BoundedOrder α] (a : α) (h : a ≤ ⊥) : a = ⊥ := by order

theorem with_terms (f : ℕ → ℕ) (hf : ∀ n, f n ≤ f (n + 1)) : f 0 ≤ f 2 := by
  order [hf 0, hf 1]

theorem only_terms {α : Type*} [LinearOrder α] (a b c : α) (h : a < b) (k : b < c) : a < c := by
  order only [h, k]

theorem of_and {α : Type*} [LinearOrder α] (a b c : α) (h : a < b ∧ b < c) : a ≠ c := by order

theorem of_exists (a : ℝ) (h : ∃ x, a < x ∧ x < 2) : a < 2 := by order

theorem reals (x y z : ℝ) (h : x ≤ y) (k : y < z) : ¬ z ≤ x := by order

theorem intros_first {α : Type*} [LinearOrder α] (a b : α) : a < b → ¬ b ≤ a := by order

theorem sets (s t u : Set ℕ) (h : s ⊆ t) (k : t ≤ u) (hs : s ≤ t) : s ≤ u := by order

theorem conv_ring (x y : ℤ) (h : x ^ 2 + 2 * x + 1 = y) : (x + 1) * (x + 1) = y := by
  conv_lhs => ring_nf
  conv_lhs at h => ring_nf
  exact h

theorem conv_num (x : ℕ) (h : x = 5) : x = 2 + 3 := by
  conv_rhs => norm_num
  exact h

end MTac.Order
