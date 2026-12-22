/-! Declarations the host fills in, between theorems whose statements Shomei makes itself.  A statement made
before the host's part was there stands unless it read what arrived: `apart…` stand, `on_…` are made again. -/

theorem before_all (n : Nat) : n + 0 = n := rfl

def base : Nat := 3

theorem apart (a b : Nat) : a + b = b + a := Nat.add_comm a b

theorem on_base : base = 3 := rfl

class Tag (α : Type) where
  tag : Nat

instance : Tag Nat := ⟨1⟩

theorem apart_again (a : Nat) : a * 1 = a := Nat.mul_one a

theorem on_tag : Tag.tag Nat = 1 := rfl

/-- An instance that is preferred to the one `Nat` comes with: a statement that asked for one before this was
there asked too early. -/
instance (priority := high) preferred : Inhabited Nat := ⟨5⟩

theorem on_default : (default : Nat) = default := rfl

theorem apart_last (p q : Prop) (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩

section
variable (n : Nat)

def shifted : Nat := n + base

theorem on_shifted : shifted n = n + base := rfl

theorem apart_in_section : n = n := rfl
end
