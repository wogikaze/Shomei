import Demo.Basic

/-! Theorems whose proofs the host makes with its tactics. -/

namespace Demo

theorem Point.add_comm (p q : Point) : p + q = q + p := by
  cases p; cases q
  show Point.add _ _ = Point.add _ _
  simp [Point.add, Nat.add_comm]

theorem Tree.size_mirror {α : Type} (t : Tree α) : t.mirror.size = t.size := by
  induction t with
  | leaf => rfl
  | node l a r ihl ihr => simp [Tree.mirror, Tree.size, ihl, ihr]; omega

theorem sumTo_formula (n : Nat) : 2 * sumTo n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo, Nat.mul_add, ih, ← Nat.add_mul, Nat.mul_comm]
    have h : 2 + n = n + 1 + 1 := by omega
    rw [h]

theorem classical_fact (p : Prop) : p ∨ ¬p := Classical.em p

theorem two_eq : 1 + 1 = 2 := rfl

theorem uses_two_eq : 1 + 1 = 2 := two_eq

end Demo
