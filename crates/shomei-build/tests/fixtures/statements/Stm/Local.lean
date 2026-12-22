import Stm.Basic

/-! Commands whose effects last as long as their section: the host writes no record of them, so Shomei follows
them itself.  Each statement below comes out differently when one of them is missed. -/

namespace Stm

class Weight (α : Type) where
  weight : α → Nat

def natWeight : Weight Nat := ⟨fun n => n⟩

def natWeight' : Weight Nat := ⟨fun n => n + 1⟩

section
attribute [local instance] natWeight

theorem weight_local (n : Nat) : Weight.weight n = n := rfl
end

section
@[local instance] def boolWeight : Weight Bool := ⟨fun b => if b then 1 else 0⟩

theorem weight_bool : Weight.weight true = 1 := rfl
end

section
local instance : Weight Unit := ⟨fun _ => 0⟩

theorem weight_unit : Weight.weight () = 0 := rfl
end

instance instA : Weight Nat := natWeight

instance instB : Weight Nat := natWeight'

theorem weight_later (n : Nat) : Weight.weight n = n + 1 := rfl

section
attribute [-instance] instB

theorem weight_erased (n : Nat) : Weight.weight n = n := rfl
end

theorem weight_back (n : Nat) : Weight.weight n = n + 1 := rfl

/-- A name for `Nat` that instances do not see through. -/
def MyNat : Type := Nat

section
set_option allowUnsafeReducibility true in
attribute [local reducible] MyNat

theorem mynat_add (n : MyNat) : n + 0 = n := Nat.add_zero n
end

namespace Scoped

scoped instance stringWeight : Weight String := ⟨String.length⟩

theorem weight_scoped : Weight.weight "ab" = 2 := rfl

end Scoped

section
open Scoped

theorem weight_opened : Weight.weight "abc" = 3 := rfl
end

@[irreducible] def sealed : Nat := 3

section
unseal sealed

theorem sealed_eq : sealed = 3 := rfl
end

/-- A command that is a macro: what it makes is the host's, and the commands after it are followed. -/
macro "declare_weight " n:ident : command => `(theorem $n : Weight.weight (0 : Nat) = 1 := rfl)

declare_weight weight_macro

theorem after_macro : Weight.weight (1 : Nat) = 2 := rfl

/-- A `sorry` written in a statement is labelled with where it is written. -/
theorem with_sorry : (sorry : Nat) = (sorry : Nat) → True := fun _ => trivial

end Stm
