/-! The module above: a definition, an instance, and theorems whose proofs can be edited without anything
below noticing. -/

def double (n : Nat) : Nat := n + n

theorem double_eq (n : Nat) : double n = n + n := rfl

theorem double_zero : double 0 = 0 := rfl

theorem double_comm (a b : Nat) : double a + double b = double b + double a := Nat.add_comm _ _

class Named (α : Type) where
  name : String

instance : Named Nat := ⟨"Nat"⟩
