import Common

/-! The other of two modules that do not import each other. -/

def rightValue : Nat := 2

instance instMarkedNatRight : Marked Nat := ⟨rightValue⟩

@[simp] theorem rightValue_eq : rightValue = 2 := rfl

namespace Right
scoped notation "ρ" => rightValue
end Right
