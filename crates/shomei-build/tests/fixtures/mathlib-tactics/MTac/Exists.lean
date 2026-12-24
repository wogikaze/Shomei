import Mathlib.Tactic

/-! `existsAndEq`, Mathlib's simproc on `∃ a, … a = a' …`. -/

namespace MTac.Exists

variable {α β : Type} (p q : α → Prop) (r : β → Prop) (f : β → α)

theorem swap : (∃ a, p a ∧ ∃ b, a = f b ∧ r b) ↔ ∃ b, p (f b) ∧ r b := by
  simp

theorem left (c : α) (h : p c) : ∃ a, (a = c ∧ q a ∨ a = c) ∧ p a := by
  refine ⟨c, ?_, h⟩
  simp

theorem flipped (c : α) : (∃ a, p a ∧ (c = a ∧ q a)) ↔ p c ∧ q c := by
  simp

theorem deep (P : β → Prop) (Q : β → Prop) :
    (∃ x b, P b ∧ (∃ c, f c = x ∧ Q c) ∧ Q b ∧ p x) ↔ ∃ b, P b ∧ ∃ c, Q c ∧ Q b ∧ p (f c) := by
  simp only [existsAndEq]
  constructor
  · rintro ⟨b, c, hb, ⟨-, hc⟩, hQ, hp⟩
    exact ⟨b, hb, c, hc, hQ, hp⟩
  · rintro ⟨b, hb, c, hc, hQ, hp⟩
    exact ⟨b, c, hb, ⟨trivial, hc⟩, hQ, hp⟩

theorem inType (P : ℕ → Prop) (Q : ∀ n, P n → Prop) : (∃ a, ∃ h : a = 3 ∧ P a, Q a h.2) ↔ ∃ h : P 3, Q 3 h := by
  simp only [existsAndEq, true_and]

theorem two (s : Set ℕ) : (∃ a b, a ∈ s ∧ b = a + 1 ∧ b < 10) ↔ ∃ a ∈ s, a + 1 < 10 := by
  simp

theorem image (s : Set ℕ) (n : ℕ) : n ∈ (fun x => x + 1) '' ((fun x => 2 * x) '' s) ↔ ∃ x ∈ s, 2 * x + 1 = n := by
  simp

theorem none (g : α → α) : (∃ a, a = g a ∧ p a) → ∃ a, p a ∧ a = g a := by
  simp only [existsAndEq, and_comm, imp_self]

theorem hyp (n : ℕ) (h : ∃ m, m = n + 1 ∧ 3 < m) : 2 < n := by
  simp only [existsAndEq, true_and] at h
  omega

theorem nested (s : ℕ → ℕ → Prop) : (∃ x y z, s x y ∧ z = x + y ∧ s y z) ↔ ∃ x y, s x y ∧ s y (x + y) := by
  simp

end MTac.Exists
