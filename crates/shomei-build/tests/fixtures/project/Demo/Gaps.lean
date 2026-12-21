import Demo.Proofs

/-! Declarations a check does not let through by default. -/

namespace Demo

theorem unfinished (n : Nat) : n + 0 = n := sorry

axiom assumed : ∀ n : Nat, sumTo n ≥ n

theorem uses_assumed : sumTo 5 ≥ 5 := assumed 5

theorem by_computation : sumTo 100 = 5050 := by native_decide

theorem honest : sumTo 3 = 6 := by decide

end Demo
