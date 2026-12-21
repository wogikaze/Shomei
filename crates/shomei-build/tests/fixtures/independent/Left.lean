import Common

/-!
One of two modules that do not import each other.  Each declares a
definition, an instance, a simp theorem and a notation of its own.
-/

def leftValue : Nat := 1

instance instMarkedNatLeft : Marked Nat := ⟨leftValue⟩

@[simp] theorem leftValue_eq : leftValue = 1 := rfl

infixl:65 " +ₗ " => Nat.add
