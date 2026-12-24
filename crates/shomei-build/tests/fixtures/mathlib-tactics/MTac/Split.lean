import Mathlib.Tactic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod

/-! `split_ifs`, `fin_cases`, `ext1`, `congr … with`, `fail_if_no_progress`, `trans`, `choose`, `solve_by_elim`,
`apply_rules`, `casesm`, `constructorm` and `tauto`. -/

namespace MTac.Split

theorem ifs (p q : Prop) [Decidable p] [Decidable q] (a b : ℕ) :
    (if p then a else b) + (if q then a else b) ≤ 2 * a + 2 * b := by
  split_ifs with hp hq hq <;> omega

theorem ifsAt (n : ℕ) (h : (if n < 3 then n else 0) = 5) : False := by
  split_ifs at h
  omega

theorem ifsNested (n : ℕ) : (if (if n = 0 then 1 else 2) = 1 then n else 0) = 0 := by
  split_ifs with h₁ h₂ h₃
  all_goals omega

theorem ifsKnown (p : Prop) [Decidable p] (hp : ¬p) (f : ℕ → ℕ) : f (if p then 1 else 2) = f 2 := by
  split_ifs
  rfl

theorem ifsAll (p : Prop) [Decidable p] (a b : ℕ) (h : (if p then a else b) = 1) (h' : a = b) :
    (if ¬p then a else b) = 1 := by
  split_ifs at *
  · rw [← h', h]
  · rw [h', h]

theorem ifsDep (n : ℕ) (f : ∀ m, 0 < m → ℕ) (hf : ∀ m h, 0 < f m h) :
    0 < (if h : 0 < n then f n h else 7) := by
  split_ifs with h
  · exact hf n h
  · norm_num

theorem ifsSet {α : Type} (s : Set α) [DecidablePred (· ∈ s)] (x : α) (hx : x ∈ s) :
    (if x ∈ s then (1 : ℝ) else 0) = 1 := by
  split_ifs
  rfl

theorem finThree (f : ℕ → Prop) (p : Fin 3) (h0 : f 0) (h1 : f 1) (h2 : f 2) : f p.val := by
  fin_cases p
  · exact h0
  · exact h1
  · exact h2

theorem finMem (x : ℕ) (h : x ∈ [2, 3, 5]) : x < 6 := by
  fin_cases h <;> norm_num

theorem finFinset (x : ℕ) (h : x ∈ ({2, 3, 5} : Finset ℕ)) : x < 6 := by
  fin_cases h <;> simp

theorem finBool (b c : Bool) (h : b = c) : (b && c) = (c && b) := by
  fin_cases b, c <;> simp at h ⊢

theorem extOne {α β γ : Type} (f g : α → β → γ) (h : ∀ x y, f x y = g x y) : f = g := by
  ext1 x
  ext1 y
  exact h x y

theorem extOneAnon {α β : Type} (f g : α → β) (h : ∀ x, f x = g x) : f = g := by
  ext1
  exact h _

theorem extOneSet {α : Type} (s t : Set α) (h : s ⊆ t) (h' : t ⊆ s) : s = t := by
  ext1 x
  exact ⟨fun hx => h hx, fun hx => h' hx⟩

theorem congrWith {α : Type} (s : Set α) (f g : α → ℕ) (hf : ∀ x, f x = g x) :
    (fun x => f x + 1, s) = (fun x => g x + 1, s) := by
  congr with x
  rw [hf]

theorem congrWithDepth (f g : ℕ → ℕ) (h : ∀ x, f x = g x) : id (fun x => f x + 1) = id (fun x => g x + 1) := by
  congr 1 with x
  rw [h]

theorem progress (a b : ℕ) (h : a = b) : a + 0 = b := by
  fail_if_success fail_if_no_progress skip
  fail_if_no_progress simp only [add_zero]
  exact h

theorem transLt (a b c : ℕ) (h₁ : a < b) (h₂ : b < c) : a < c := by
  trans b
  · exact h₁
  · exact h₂

theorem transLe (a b c : ℝ) (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  trans
  · exact h₁
  · exact h₂

theorem transEq (a b c : ℕ) (h₁ : a = b) (h₂ : b = c) : a = c := by
  trans b
  exacts [h₁, h₂]

theorem transIff (a b c : Prop) (h₁ : a ↔ b) (h₂ : b ↔ c) : a ↔ c := by
  transitivity b
  · exact h₁
  · exact h₂

theorem transArrow (a b c : Prop) (h₁ : a → b) (h₂ : b → c) : a → c := by
  trans b
  · exact h₁
  · exact h₂

theorem transSubset {α : Type} (a b c : Set α) (h₁ : a ⊆ b) (h₂ : b ⊆ c) : a ⊆ c := by
  trans b
  · assumption
  · assumption

theorem chooseTwo (h : ∀ n m : ℕ, ∃ i j, m = n + i ∨ m + j = n) : ∃ f : ℕ → ℕ → ℕ, ∀ n m, m = n + f n m ∨ m ≤ n := by
  choose i j h using h
  refine ⟨i, fun n m => ?_⟩
  rcases h n m with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem chooseBang (h : ∀ i : ℕ, i < 7 → ∃ j, i < j ∧ j < i + i + 2) : ∃ f : ℕ → ℕ, ∀ i, i < 7 → i < f i := by
  choose! f h h' using h
  exact ⟨f, h⟩

theorem chooseIntro : (∃ n : ℕ, n > 3) → ∃ m : ℕ, m > 2 := by
  choose n hn
  exact ⟨n, by omega⟩

theorem chooseTyped (h : ∃ n : ℕ, 0 < n) : ∃ n : ℕ, n ≠ 0 := by
  choose (n : ℕ) (hn : n > 0) using h
  exact ⟨n, by omega⟩

theorem elim (a b c d : Prop) (h₁ : a → b) (h₂ : b → c) (h₃ : c → d) (ha : a) : d := by
  solve_by_elim

theorem elimAnd (a b c : Prop) (h₁ : a → b) (h₂ : b → c) (ha : a) : c ∧ b := by
  fail_if_success solve_by_elim
  solve_by_elim (maxDepth := 7)

theorem elimTerms (a b : ℕ) (h : a ≤ b) : a ≤ b + 1 := by
  solve_by_elim [Nat.le_succ_of_le]

theorem elimSymm (a b : ℕ) (h : a = b) : b = a := by
  solve_by_elim

theorem rules (a b c d : ℕ) (h₁ : a ≤ b) (h₂ : c ≤ d) : a + c + 1 ≤ b + d + 1 := by
  apply_rules [Nat.succ_le_succ, Nat.add_le_add]

theorem assume (a b : Prop) (h : a → b) (ha : a) : b := by
  apply_assumption
  exact ha

theorem casesConj (a b c d : Prop) (h : a ∧ b ∨ c ∧ d) : (b ∧ a) ∨ (d ∧ c) := by
  casesm* _ ∨ _, _ ∧ _
  · exact Or.inl ⟨‹b›, ‹a›⟩
  · exact Or.inr ⟨‹d›, ‹c›⟩

theorem taut₁ (p q r : Prop) : (p ∧ (q ∨ r)) ↔ (p ∧ q) ∨ (p ∧ r) := by tauto

theorem taut₂ (p q : Prop) : ¬(p ∧ q) ↔ (p → ¬q) := by tauto

theorem taut₃ (p q r : Prop) (h : p → q) (h' : ¬q ∨ r) : p → r := by tauto

theorem taut₄ (p q : Prop) : (p → q) ∨ (q → p) := by tauto

theorem taut₅ (a b c : ℕ) (p : ℕ → Prop) (h : a = b ∧ p b) (h' : p c ∨ ¬p c) : b = a ∧ (∃ x, p x) := by tauto

theorem taut₆ (p q : Prop) (h : ¬(p ↔ q)) : (¬p ↔ q) := by tauto

theorem taut₇ {α : Type} (s t : Set α) (x : α) (h : x ∈ s ∩ t) : x ∈ t ∩ s := by
  simp only [Set.mem_inter_iff] at *
  tauto

end MTac.Split
