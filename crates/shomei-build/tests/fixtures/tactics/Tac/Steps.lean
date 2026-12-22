/-! Proofs by the tactics that make the skeleton of a proof (the first tier of `language/tactics.md`): the goals
after each step are compared with Lean's. -/

namespace Tac

theorem and_swap (p q : Prop) (h : p ∧ q) : q ∧ p := by
  constructor
  · exact h.2
  · exact h.1

theorem and_swap' (p q : Prop) : p ∧ q → q ∧ p := by
  intro h
  obtain ⟨hp, hq⟩ := h
  exact ⟨hq, hp⟩

theorem or_swap (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  rcases h with hp | hq
  · exact Or.inr hp
  · exact Or.inl hq

theorem or_swap' (p q : Prop) : p ∨ q → q ∨ p := by
  rintro (hp | hq)
  · apply Or.inr
    exact hp
  · apply Or.inl
    exact hq

theorem imp_trans (p q r : Prop) (hpq : p → q) (hqr : q → r) : p → r := by
  intro hp
  apply hqr
  apply hpq
  exact hp

theorem exists_succ (n : Nat) : ∃ m, m = n + 1 := by
  refine ⟨n + 1, ?_⟩
  rfl

theorem have_step (a b : Nat) (h : a = b) : b = a := by
  have h' : b = a := h.symm
  exact h'

theorem let_step (a : Nat) : a + 0 = a := by
  let b := a + 0
  show b = a
  rfl

theorem change_step (a : Nat) : a + 0 = a := by
  change a = a
  rfl

theorem zero_add' (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, ih]

theorem cases_step (n : Nat) (h : n ≠ 0) : ∃ m, n = m + 1 := by
  cases n with
  | zero => exact absurd rfl h
  | succ m => exact ⟨m, rfl⟩

theorem by_cases_step (p : Prop) [Decidable p] (a : Nat) : (if p then a else a) = a := by
  by_cases hp : p
  · simp [hp]
  · simp [hp]

theorem rw_step (f : Nat → Nat) (h : ∀ x, f x = x) (a : Nat) : f (f a) = a := by
  rw [h, h]

theorem rw_at_step (a b c : Nat) (h₁ : a = b) (h₂ : b = c) : a = c := by
  rw [h₂] at h₁
  exact h₁

theorem rwa_step (a b c : Nat) (h₁ : a = b) (h₂ : b = c) : a = c := by
  rwa [h₂] at h₁

theorem calc_step (a b c : Nat) (h₁ : a = b) (h₂ : b = c) : a = c := by
  calc a = b := h₁
    _ = c := h₂

theorem intros_step : ∀ (a b : Nat), a = b → b = a := by
  intros a b h
  exact h.symm

theorem funext_step (f g : Nat → Nat) (h : ∀ x, f x = g x) : f = g := by
  ext x
  exact h x

def double (n : Nat) : Nat := n + n

theorem unfold_step (n : Nat) : double n = n + n := by
  unfold double
  rfl

theorem nested (p q r : Prop) (hp : p) (hq : q) (hr : r) : (p ∧ q) ∧ r := by
  constructor
  · constructor
    · exact hp
    · exact hq
  · exact hr

theorem all_goals_step (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor <;> first | exact hp | exact hq

theorem list_cases (xs : List Nat) : xs = [] ∨ ∃ y ys, xs = y :: ys := by
  cases xs with
  | nil => exact Or.inl rfl
  | cons y ys => exact Or.inr ⟨y, ys, rfl⟩

theorem list_length (xs ys : List Nat) : (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => rw [List.nil_append, List.length_nil, Nat.zero_add]
  | cons x xs ih => rw [List.cons_append, List.length_cons, List.length_cons, ih, Nat.add_right_comm]

inductive Holds : Nat → Prop where
  | of {k n : Nat} (h₁ : n = n) (h₂ : k = k + 0) : Holds n

theorem case_leaves_the_rest (n : Nat) : Holds n := by
  apply Holds.of
  case h₁ => rfl
  case h₂ => exact (Nat.add_zero 3).symm

theorem specialize_in_place (p q : Nat → Prop) (h : ∀ x, p x → q x) (hp : p 0) (hq : q 1) : q 0 := by
  specialize h 0
  exact h hp

theorem matcher_in_a_goal (xs : List (Nat × Nat)) (k : Nat) (h : (xs.find? fun (a, _) => a == k) = none) :
    (xs.find? fun (a, _) => a == k).isSome = false := by
  cases h₁ : xs.find? fun (a, _) => a == k
  · rfl
  · rw [h] at h₁
    cases h₁

theorem matcher_in_a_goal_again (xs : List (Nat × Nat)) (k : Nat) (h : (xs.find? fun (a, _) => a == k) = none) :
    (xs.find? fun (a, _) => a == k).isNone = true := by
  cases h₁ : xs.find? fun (a, _) => a == k
  · rfl
  · rw [h] at h₁
    cases h₁

theorem split_overlap (o : Option (Option Nat)) (t : Nat)
    (h : match o with
         | some (some _) => t = 1
         | some _ => t = 2
         | none => t = 3) : t ≠ 0 := by
  split at h <;> subst h <;> simp

end Tac
