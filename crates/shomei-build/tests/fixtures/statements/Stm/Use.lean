import Stm.Basic

open Stm

theorem use_size (p q : Point) : size (p + q) = size p + size q := by
  show (p + q).x + (p + q).y = (p.x + p.y) + (q.x + q.y)
  simp [Point.add_x, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem use_notation (p : Point) : (p ⊕ₚ p).y = p.y + p.y := rfl

namespace Stm.Point

theorem zero_add_x (p : Point) : (⟨0, 0⟩ + p).x = p.x := by
  show 0 + p.x = p.x
  simp

end Stm.Point

theorem list_size (ps : List Point) : size ps = (ps.map size).foldl (· + ·) 0 := rfl

theorem decide_lt : decide (1 < 2) = true := rfl

theorem char_lit : 'a'.toNat = 97 := rfl

theorem string_lit : "ab".length = 2 := rfl

theorem array_lit : #[1, 2, 3].size = 3 := rfl

theorem option_some (a : Nat) : (some a).isSome = true := rfl
