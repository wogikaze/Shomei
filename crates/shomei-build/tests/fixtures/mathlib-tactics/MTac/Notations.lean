import Mathlib

/-! Notations of Mathlib whose definitions are code, in proofs. -/

namespace MTac.Notations

theorem pi_in_a_proof (T : ℕ → Type) [∀ i, Inhabited (T i)] : Nonempty (∀ i, T i) := by
  let f : Π i : ℕ, T i := fun i => default
  exact ⟨f⟩

theorem pi_as_an_argument : ∃ (α : Type) (_ : α), α = (Π _ : Fin 2, ℕ) := by
  refine ⟨Π _ : Fin 2, ℕ, fun _ => 0, ?_⟩
  rfl

theorem pi_in_a_statement (β : ℕ → Type) (f g : Π i, β i) (h : ∀ i, f i = g i) : f = g := by
  funext i
  exact h i

end MTac.Notations
