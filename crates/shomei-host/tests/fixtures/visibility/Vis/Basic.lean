module

public import Vis.Attr

/-!
Declarations whose visibility differs between the module itself and its
importers: private constants, definitions with and without an exposed body,
theorems, and instances that are global, scoped and local.
-/

public section

private def secretConst : Nat := 99

@[expose] def exposedInc (n : Nat) : Nat := n + 1

def hiddenInc (n : Nat) : Nat := n + 2

abbrev abbrevInc (n : Nat) : Nat := n + 3

theorem hiddenInc_self (n : Nat) : hiddenInc n = hiddenInc n := rfl

structure Point where
  x : Nat
  y : Nat := 0

class Tag (α : Type) where
  tag : α

instance instTagNat : Tag Nat := ⟨0⟩

instance (priority := low) instTagNatLow : Tag Nat := ⟨1⟩

namespace Scoped

scoped instance instTagBool : Tag Bool := ⟨true⟩

end Scoped

local instance instTagUnit : Tag Unit := ⟨()⟩

@[simp] theorem exposedInc_eq (n : Nat) : exposedInc n = n + 1 := rfl

@[vis_simp] theorem tag_nat : (Tag.tag : Nat) = 0 := rfl

@[simp] private theorem secret_eq : secretConst = 99 := rfl

attribute [irreducible] hiddenInc

end

def notPublic : Nat := 5

theorem notPublic_eq : notPublic = 5 := rfl
