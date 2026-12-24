import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! `interval_cases` and `filter_upwards`. -/

namespace MTac

open Filter

theorem cases_nat (n : ℕ) (h₁ : n ≥ 3) (h₂ : n < 5) : n = 3 ∨ n = 4 := by
  interval_cases n
  · left
    rfl
  · right
    rfl

theorem cases_upper (n : ℕ) (h : n < 3) : n * n ≤ 4 := by
  interval_cases n
  all_goals simp

theorem cases_int (z : ℤ) (h₁ : -2 ≤ z) (h₂ : z ≤ 2) : z * z ≤ 4 := by
  interval_cases z <;> norm_num

theorem cases_named (n : ℕ) (h₁ : 1 < n) (h₂ : n ≤ 3) : n = 2 ∨ n = 3 := by
  interval_cases h : n
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem cases_term (n : ℕ) (h₁ : 1 ≤ n % 4) (h₂ : n % 4 < 3) : n % 4 = 1 ∨ n % 4 = 2 := by
  interval_cases h : n % 4
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem cases_using (n m : ℕ) (h₁ : m ≤ n) (h₂ : n < 4) (h₃ : 2 ≤ n) (hm : m = 1) : n = 2 ∨ n = 3 := by
  interval_cases using h₃, h₂
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem cases_none (n : ℕ) (h₁ : 5 ≤ n) (h₂ : n < 5) : False := by
  interval_cases n

theorem cases_none_int (n : ℤ) (h₁ : 7 < n) (h₂ : n < 5) : n = 0 := by
  interval_cases n

theorem cases_gap (n : ℤ) (h₁ : 4 < n) (h₂ : n < 5) : n = 0 := by
  interval_cases n

theorem cases_dependent (n : ℕ) (hn : n < 2) (v : Fin (n + 1)) (h : v.val = n) : v.val ≤ 1 := by
  interval_cases n
  · omega
  · omega

theorem cases_not (n : ℕ) (h₁ : ¬ n < 2) (h₂ : ¬ 4 ≤ n) : n = 2 ∨ n = 3 := by
  interval_cases n
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem cases_tag (n : ℕ) (h₁ : 1 ≤ n) (h₂ : n ≤ 2) : n = 1 ∨ n = 2 := by
  interval_cases n
  case «1» => exact Or.inl rfl
  case «2» => exact Or.inr rfl

theorem upwards_two {α : Type} (f : Filter α) (s t : Set α) (hs : s ∈ f) (ht : t ∈ f) : s ∩ t ∈ f := by
  filter_upwards [hs, ht] with x hx hy
  exact ⟨hx, hy⟩

theorem upwards_using {α : Type} (f : Filter α) (p q : α → Prop) (hp : ∀ᶠ x in f, p x) (hq : ∀ᶠ x in f, q x) :
    ∀ᶠ x in f, q x ∧ p x := by
  filter_upwards [hp, hq] with x hx hy using ⟨hy, hx⟩

theorem upwards_plain {α : Type} (f : Filter α) (p : α → Prop) (h : ∀ x, p x) : ∀ᶠ x in f, p x := by
  filter_upwards
  exact h

theorem upwards_with {α : Type} (f : Filter α) (p : α → Prop) (h : ∀ x, p x) : {x | p x} ∈ f := by
  filter_upwards with x
  exact h x

theorem upwards_eq {α : Type} (f : Filter α) (u v w : α → ℝ) (h₁ : u =ᶠ[f] v) (h₂ : v =ᶠ[f] w) : u =ᶠ[f] w := by
  filter_upwards [h₁, h₂] with x hx hy
  rw [hx, hy]

theorem upwards_le (u : ℕ → ℝ) (h : ∀ n, u n ≤ n) : ∀ᶠ n in atTop, u n ≤ n + 1 := by
  filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop 3] with n _ hn
  have := h n
  linarith

theorem upwards_hole {α : Type} (f : Filter α) (p q : α → Prop) (hp : ∀ᶠ x in f, p x) (h : ∀ x, p x → q x) :
    ∀ᶠ x in f, q x := by
  filter_upwards [(hp : ∀ᶠ x in f, p x)] using fun x hx ↦ h x hx

theorem upwards_iff {α : Type} (f : Filter α) (p q : α → Prop) (h : ∀ᶠ x in f, (p x ↔ q x)) (hp : ∀ᶠ x in f, p x) :
    ∀ᶠ x in f, q x := by
  filter_upwards [h, hp] with _ h₁ h₂ using h₁.1 h₂

end MTac
