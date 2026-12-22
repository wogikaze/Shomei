/-! Proofs by `simp` and its kin: the form `simp` leaves a goal in is compared with Lean's. -/

namespace Tac

theorem simp_arith (a b : Nat) (h : a = b) : b + 0 = a := by
  simp only [Nat.add_zero]
  exact h.symm

theorem simp_hyp (a b : Nat) (h : a + 0 = b) : a = b := by
  simp only [Nat.add_zero] at h
  exact h

theorem simp_close (xs : List Nat) : (xs ++ []).length = xs.length := by
  simp

theorem simp_with (a b : Nat) (h : a = b) : b = a := by
  simp [h]

theorem simp_all_goals (p q : Prop) (hp : p) (hq : q) : (p ∧ True) ∧ (True ∧ q) := by
  constructor
  · simp only [and_true]
    exact hp
  · simp only [true_and]
    exact hq

theorem simpa_step (a b : Nat) (h : a + 0 = b) : a = b := by
  simpa using h

theorem dsimp_step (f : Nat → Nat) (a : Nat) : (fun x => f x) a = f a := by
  dsimp only

theorem simp_iff (p q : Prop) (hp : p) : (p ∧ q) ↔ q := by
  simp only [hp, true_and]

theorem simp_rewrite_twice (a b c : Nat) (h₁ : a = b) (h₂ : b = c) : a + 0 = c + 0 := by
  simp only [Nat.add_zero, h₁]
  exact h₂

theorem simp_priority (xs : List Nat) (a : Nat) : (a :: xs).length = xs.length + 1 := by
  simp only [List.length_cons]

theorem simp_left (xs ys : List Nat) : (xs ++ ys).length = ys.length + xs.length := by
  simp only [List.length_append]
  rw [Nat.add_comm]

theorem simp_symm (a b : Nat) (h : b = a) : a + 0 = b := by
  simp only [Nat.add_zero, ← h]

theorem simp_congr (f : Nat → Nat) (a b : Nat) (h : a = b) : f (a + 0) = f b := by
  simp only [Nat.add_zero, h]

theorem simp_at_star (a b : Nat) (h : a + 0 = b + 0) : b + 0 = a + 0 := by
  simp only [Nat.add_zero] at *
  exact h.symm

theorem simp_cond (xs : List Nat) (h : xs ≠ []) : xs.length ≠ 0 := by
  simp only [ne_eq, List.length_eq_zero_iff]
  exact h

/-! The simp set: lemmas with the attribute, their priorities, lemmas taken out and given by name. -/

def f (n : Nat) : Nat := n

def h (n : Nat) : Nat := n + 0

@[simp] theorem f_eq (n : Nat) : f n = n := rfl

@[simp low] theorem h_low (n : Nat) : h n = n + 0 := rfl

@[simp high] theorem h_high (n : Nat) : h n = n := rfl

theorem simp_default_set (a : Nat) (p : Nat → Prop) (hp : p a) : p (f (f a)) := by
  simp
  exact hp

def k (n : Nat) : Nat := n

def m (n : Nat) : Nat := n

def m' (n : Nat) : Nat := n

@[simp low] theorem k_low (n : Nat) : k n = m n := rfl

@[simp high] theorem k_high (n : Nat) : k n = m' n := rfl

/-- Of two lemmas of the simp set for one left side, the one of the higher priority rewrites: the goal is about
`m'`. -/
theorem simp_priority_of_lemmas (a : Nat) (p : Nat → Prop) (hp : p (m' a)) : p (k a) := by
  simp
  exact hp

/-- The same of two lemmas given by name: which of them rewrites shows in the goal. -/
theorem simp_given_both (a : Nat) (p : Nat → Prop) (hp : p (m' a)) : p (k a) := by
  simp only [k_high, k_low]
  exact hp

theorem simp_given_both_reversed (a : Nat) (p : Nat → Prop) (hp : p (m' a)) : p (k a) := by
  simp only [k_low, k_high]
  exact hp

theorem simp_named (a : Nat) (p : Nat → Prop) (hp : p (a + 0)) : p (h a) := by
  simp only [h_low]
  exact hp

theorem simp_erased (a : Nat) (p : Nat → Prop) (hp : p (f a)) : p (f (h a)) := by
  simp [-f_eq]
  exact hp

/-! Directions and permutations. -/

theorem simp_backwards (a : Nat) (p : Nat → Prop) (hp : p (h a)) : p (a + 0) := by
  simp only [← h_low]
  exact hp

/-- A lemma that permutes its variables rewrites only towards the smaller term: where `simp` stops is its own
order of terms. -/
theorem simp_permutes (a b c : Nat) (p : Nat → Prop) (hp : p (a + (b + c))) : p (c + b + a) := by
  simp only [Nat.add_comm, Nat.add_left_comm]
  exact hp

theorem simp_assoc (a b c : Nat) (p : Nat → Prop) (hp : p (a + (b + c))) : p (a + b + c) := by
  simp only [Nat.add_assoc]
  exact hp

/-! Under binders, with hypotheses, at several places. -/

theorem simp_under_binder (p : Nat → Prop) (hp : ∀ x, p x) : ∀ x, p (f x + 0) := by
  simp only [f_eq, Nat.add_zero]
  exact hp

theorem simp_in_lambda (xs : List Nat) : xs.map (fun x => f x + 0) = xs.map (fun x => x) := by
  simp only [f_eq, Nat.add_zero]

theorem simp_with_hyps (a b c : Nat) (h₁ : a = b) (h₂ : b = c) (p : Nat → Prop) (hp : p c) : p a := by
  simp only [h₁, h₂]
  exact hp

theorem simp_star (a b : Nat) (h₁ : a = b) (p : Nat → Prop) (hp : p b) : p a := by
  simp only [*]

theorem simp_at_two (a b : Nat) (h₁ : a + 0 = b) (h₂ : b + 0 = a) : a = b ∧ b = a := by
  simp only [Nat.add_zero] at h₁ h₂
  exact ⟨h₁, h₂⟩

theorem simp_at_goal_too (a b : Nat) (h₁ : a + 0 = b) : b = a + 0 := by
  simp only [Nat.add_zero] at h₁ ⊢
  exact h₁.symm

theorem simp_conditional (a : Nat) (hpos : 0 < a) (p : Nat → Prop) (hp : p 1) : p (a / a) := by
  simp only [Nat.div_self hpos]
  exact hp

/-! Literals, propositions, `if`. -/

theorem simp_literals (p : Nat → Prop) (hp : p 10) : p (2 * 3 + 4) := by
  simp only [Nat.reduceMul, Nat.reduceAdd]
  exact hp

theorem simp_decides : (2 : Nat) + 2 = 4 ∧ (3 : Nat) < 5 := by
  simp

theorem simp_props (p q : Prop) (hq : q) : (p → True) ∧ (False ∨ q) ∧ ¬False := by
  simp only [implies_true, false_or, not_false_eq_true, and_true, true_and]
  exact hq

theorem simp_if (c : Prop) [Decidable c] (hc : c) (a b : Nat) (p : Nat → Prop) (hp : p a) : p (if c then a else b) := by
  simp only [hc, ite_true]
  exact hp

theorem simp_exists (xs : List Nat) (a : Nat) (h : a ∈ xs) : ∃ x, x ∈ xs ∧ x = a := by
  simp only [exists_eq_right]
  exact h

theorem simp_all_step (a b : Nat) (h₁ : a = b) (h₂ : b = 2) : a + 0 = 2 := by
  simp_all

theorem dsimp_beta (g : Nat → Nat) (a : Nat) (p : Nat → Prop) (hp : p (g a)) : p ((fun x => g x) a) := by
  dsimp only
  exact hp

/-! Simprocs: literals folded, a literal added on both sides taken off, values of `Char` and `String`. -/

theorem offsets_eq (x y : Nat) (h : x = y + 3) : x + 2 = y + 5 := by
  simp
  exact h

theorem offsets_le (x y : Nat) (h : x ≤ y + 1) : x + 4 ≤ y + 5 := by
  simp
  exact h

theorem offsets_sub (x y : Nat) (h : x + 2 = y) : x + 5 - 3 = y := by
  simp
  exact h

theorem offsets_ne (x : Nat) : x + 3 ≠ 1 := by
  simp

theorem literal_dvd : (3 : Nat) ∣ 12 := by
  simp

theorem literal_arith (x : Nat) (h : x = 14) : x = 2 * 3 + 2 ^ 3 := by
  simp
  exact h

theorem char_default (c : Char) (h : c = 'A') : c = default := by
  simp
  exact h

theorem char_lower (c : Char) (h : c = 'a') : c = 'A'.toLower := by
  simp
  exact h

theorem char_order : 'a' < 'b' := by
  simp

theorem string_append (s : String) (h : s = "ab") : s = "a" ++ "b" := by
  simp
  exact h

theorem string_singleton (s : String) (h : s = "+") : s = String.singleton '+' := by
  simp
  exact h

theorem string_to_list (l : List Char) (h : l = ['a', 'b']) : l = "ab".toList := by
  simp
  exact h

theorem fin_numeral (i : Fin 5) (h : i = 2) : i = 7 := by
  simp
  exact h

end Tac
