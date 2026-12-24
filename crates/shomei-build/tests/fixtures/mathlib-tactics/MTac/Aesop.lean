import Mathlib.Tactic.Bound
import Mathlib.Tactic.Measurability
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Finiteness
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Data.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Algebra.Group.Subgroup.Basic

/-! `aesop` and the tactics over it. -/

namespace MTac.AesopRules

-- The built-in rules.

theorem prop_1 (p q : Prop) (hp : p) (hq : q) : p ∧ q := by aesop
theorem prop_2 (p q : Prop) (h : p ∧ q) : q ∧ p := by aesop
theorem prop_3 (p q r : Prop) (h : p ∨ q) (hp : p → r) (hq : q → r) : r := by aesop
theorem prop_4 (p q : Prop) (h : p ∨ q) : q ∨ p := by aesop
theorem prop_5 (p q : Prop) : p ∧ q ↔ q ∧ p := by aesop
theorem prop_6 (p : Nat → Prop) (h : ∃ n, p n) : ∃ m, p m := by aesop
theorem prop_7 (p q : Nat → Prop) (h : ∃ n, p n ∧ q n) : ∃ m, q m ∧ p m := by aesop
theorem prop_8 (p q r : Prop) (h : p → q) (h' : q → r) : p → r := by aesop
theorem prop_9 (p : Prop) (h : ¬¬p) : p := by aesop
theorem prop_10 (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by aesop

theorem eq_1 {α : Type} (a b c : α) (h : a = b) (h' : b = c) : a = c := by aesop
theorem eq_2 {α : Type} (f : α → α) (a b : α) (h : a = b) : f a = f b := by aesop
theorem eq_3 (x y : Nat × Nat) (h : x = y) : x.1 = y.1 := by aesop
theorem eq_4 (a b : Nat) (h : (a, b) = (1, 2)) : a = 1 := by aesop

theorem if_1 (p : Prop) [Decidable p] (a : Nat) : (if p then a else a) = a := by aesop
theorem if_2 (p : Prop) [Decidable p] (h : p) : (if p then 1 else 2) = 1 := by aesop
theorem if_3 (p : Prop) [Decidable p] (a b : Nat) (h : (if p then a else b) = a) (h' : a ≠ b) : p := by
  aesop (config := { warnOnNonterminal := false })
  by_contra hp
  exact h' (h hp).symm

theorem list_1 (l : List Nat) : l ++ [] = l := by aesop
theorem list_2 (a : Nat) (l : List Nat) (h : a ∈ l) : a ∈ a :: l := by aesop
theorem opt_1 (o : Option Nat) (h : o = some 1) : o.isSome := by aesop

theorem set_1 {α : Type} (s t : Set α) : s ∩ t ⊆ s := by aesop
theorem set_2 {α : Type} (s t : Set α) : s ∩ t = t ∩ s := by aesop
theorem set_3 {α : Type} (s t u : Set α) : s ∩ (t ∪ u) = (s ∩ t) ∪ (s ∩ u) := by aesop
theorem set_4 {α : Type} (s t : Set α) (h : s ⊆ t) : s ∩ t = s := by aesop
theorem set_5 {α : Type} (s : Set α) (a : α) (h : a ∈ s) : s.Nonempty ∧ a ∈ s ∪ s := by
  aesop (config := { warnOnNonterminal := false })
  exact ⟨a, h⟩
theorem finset_1 (s t : Finset Nat) (h : s ⊆ t) (a : Nat) (ha : a ∈ s) : a ∈ t := by aesop
theorem finset_2 (s : Finset Nat) (a : Nat) (h : a ∈ s) : (s ∩ s).Nonempty := by
  aesop (config := { warnOnNonterminal := false })
  exact ⟨a, h⟩
theorem subgroup_1 {G : Type} [Group G] (H : Subgroup G) (a b : G) (ha : a ∈ H) (hb : b ∈ H) :
    a * b⁻¹ ∈ H := by aesop

-- Goals that are left.

theorem left_1 (p q r : Prop) (h : p ∧ q) (hr : q → r) : r ∧ p := by
  aesop

theorem left_2 (a b : Nat) (h : a ≤ b) (h' : b ≤ a) : a = b ∧ True := by
  aesop (config := { warnOnNonterminal := false })
  omega

theorem left_3 (s : Set Nat) (h : s ⊆ {n | n < 3}) : ∀ x ∈ s, x < 4 ∧ x < 5 := by
  aesop (config := { warnOnNonterminal := false })
  · have := h a; simp at this; omega
  · have := h a; simp at this; omega

-- Rules given.

inductive Even : Nat → Prop
  | zero : Even 0
  | add_two (n) : Even n → Even (n + 2)

theorem add_1 : Even 4 := by aesop (add safe constructors Even)
theorem add_2 : Even 6 := by aesop (add unsafe 50% constructors Even)
theorem add_3 : Even 2 := by aesop (add safe [Even.zero, Even.add_two])
theorem add_4 : ¬ Even 1 := by
  intro h
  aesop (add safe cases Even)
theorem add_5 (n : Nat) (h : Even (n + 2)) : Even n := by aesop (add safe cases Even)
theorem add_6 (p q : Nat → Prop) (h : ∀ n, p n → q n) (h1 : p 1) : q 1 := by aesop (add safe h)
theorem add_7 (p q : Nat → Prop) (h : ∀ n, p n → q n) (h1 : p 1) : q 1 := by aesop (add safe forward h)
theorem add_8 (p q : Nat → Prop) (h : ∀ n, p n → q n) (h1 : p 1) : q 1 := by aesop (add norm destruct h)
theorem add_9 (a b c : Nat) (h : a ≤ b) (h' : b ≤ c) : a ≤ c := by aesop (add unsafe apply le_trans)
theorem add_10 (a b : Nat) (h : a < b) : a ≤ b := by aesop (add safe (by omega))
theorem add_11 (a b : Nat) (h : a < b) : a ≤ b ∧ a < b + 1 := by
  aesop (add safe forward le_of_lt, unsafe 20% (by omega))

def double (n : Nat) : Nat := n + n
theorem add_12 (n : Nat) : double n = n + n := by aesop (add norm unfold double)
theorem add_13 (n : Nat) : double n = n + n := by aesop (add norm simp double)
theorem add_14 (n : Nat) (h : double n = 0) : n + n = 0 := by aesop (add simp [double])
theorem add_15 (p q r : Prop) (h : p → q) (h' : q → r) (hp : p) : r := by
  aesop (add safe forward [h, h'])
theorem add_16 (f : Nat → Nat) (h : ∀ n, f n = n) : f 3 = 3 := by aesop (add norm simp h)

@[aesop safe constructors]
inductive Odd' : Nat → Prop
  | one : Odd' 1
  | add_two (n) : Odd' n → Odd' (n + 2)

@[aesop unsafe 90% apply]
theorem odd_succ (n : Nat) (h : Even n) : Odd' (n + 1) := by
  induction h with
  | zero => exact .one
  | add_two n _ ih => exact .add_two _ ih

theorem attr_1 : Odd' 5 := by aesop
theorem attr_2 (n : Nat) (h : Odd' n) : Odd' (n + 2) := by aesop

theorem erase_1 (p : Prop) (h : p) : p := by aesop (erase Aesop.BuiltinRules.rfl)
theorem config_1 (p q : Prop) (hp : p) (hq : q) : p ∧ q := by aesop (config := { terminal := true })
theorem config_2 (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  aesop (config := { enableSimp := false, maxRuleApplications := 50 })
theorem config_3 (p q : Prop) (h : p ∧ q) : q := by aesop (simp_config := { zeta := false })

-- `bound`.

theorem bound_1 (a b c : ℝ) (hc : 0 ≤ c) (h : b ≤ a) : b * c ≤ a * c := by bound
theorem bound_2 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by bound
theorem bound_3 (a b c d : ℝ) (h : a ≤ b) (h' : c ≤ d) : a + c ≤ b + d := by bound
theorem bound_4 (a b : ℝ) (h : a < b) : a ≤ max b 0 := by bound
theorem bound_5 (a : ℝ) (h : 1 ≤ a) : 1 ≤ a * a := by bound
theorem bound_6 (a b : ℝ) (h : 0 ≤ a ∧ a ≤ b) : a ≤ b + 1 := by bound [h.1, h.2]

-- `measurability`, `continuity`, `finiteness`.

open MeasureTheory ENNReal

theorem meas_1 (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t) : MeasurableSet (s ∩ t) := by
  measurability
theorem meas_2 (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g) : Measurable fun x => f x + g x := by
  measurability
theorem meas_3 (s : ℕ → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) : MeasurableSet (⋃ i, s i) := by
  measurability

theorem cont_1 (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) : Continuous fun x => f x + g x := by
  continuity
theorem cont_2 : Continuous fun x : ℝ => x * x + 1 := by continuity

theorem fin_1 (a b : ℝ≥0∞) (ha : a ≠ ∞) (hb : b ≠ ∞) : a + b ≠ ∞ := by finiteness
theorem fin_2 (a b : ℝ≥0∞) (ha : a < ∞) (hb : b < ∞) : a * b < ∞ := by finiteness
theorem fin_3 (a : ℝ≥0∞) (ha : a ≠ ∞) : (a + 1) * 2 ≠ ∞ := by finiteness

end MTac.AesopRules
