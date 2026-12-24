import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Basic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ring

/-! `congr!`, `convert` and `convert_to` (Mathlib). -/

namespace MTac

theorem convert_prime (n : ℕ) (e : Nat.Prime (2 * n + 1)) : Nat.Prime (n + n + 1) := by
  convert e
  ring

theorem convert_using (n : ℕ) (e : Nat.Prime (2 * n + 1)) : Nat.Prime (n + n + 1) := by
  convert e using 2
  ring

theorem convert_rev (n : ℕ) (e : Nat.Prime (2 * n + 1)) : Nat.Prime (n + n + 1) := by
  convert ← e using 2
  ring

theorem convert_done (a b : ℕ) (h : a = b) (e : Nat.Prime a) : Nat.Prime b := by
  convert e
  exact h.symm

theorem convert_assumption (a b : ℕ) (h : b = a) (e : Nat.Prime a) : Nat.Prime b := by
  convert e

theorem convert_hole (f : ℕ → ℕ) (p : ℕ → Prop) (hf : ∀ n, 0 < n → p (f n)) : p (f (1 + 1)) := by
  convert hf 2 ?_
  exact Nat.zero_lt_two

theorem convert_forall (p q : ℕ → Prop) (h : ∀ n, p n) (hq : ∀ n, q n ↔ p n) : ∀ n, q n := by
  convert h using 2
  exact hq _

theorem convert_with (p q : ℕ → Prop) (h : ∀ ε > 0, p ε) (hq : ∀ n, q n ↔ p n) : ∀ ε > 0, q ε := by
  convert h with ε hε
  exact hq ε

theorem convert_iff (p q r : Prop) (h : q ↔ r) (hp : p ∧ r) : p ∧ q := by
  convert hp

theorem convert_real (x y : ℝ) (h : x * x + y ≤ 3) : y + x * x ≤ 3 := by
  convert h using 1
  ring

theorem convert_fun (f g : ℕ → ℕ) (p : (ℕ → ℕ) → Prop) (h : ∀ n, f n = g n) (hp : p fun n => g n + 1) :
    p fun n => f n + 1 := by
  convert hp using 3
  exact h _

theorem convert_set (s : Set ℕ) (a b : ℕ) (hab : a = b) (h : b ∈ s) : a ∈ s := by
  convert h

theorem convert_bang (n : ℕ) (p : ℕ → Prop) (h : p (n + 1)) : p (Nat.succ n) := by
  convert! h

theorem convert_dec (s : Finset ℕ) (t : Finset ℕ) (h : s = t) (n : ℕ) (hn : t.card = n) : s.card = n := by
  convert hn

theorem convert_sum (f g : ℕ → ℕ) (s : Finset ℕ) (c : ℕ) (hfg : ∀ i, f i = g i) (h : s.sum g = c) :
    s.sum f = c := by
  convert h using 2 with i
  exact hfg i

theorem congr_plain (f : ℕ → ℕ → ℕ) (a b c d : ℕ) (h : a = c) (h' : b = d) : f a b = f c d := by
  congr!

theorem congr_num (f : ℕ → ℕ) (a b c : ℕ) (h : a = c) : f (a + b) = f (c + b) := by
  congr! 2

theorem congr_left (f : ℕ → ℕ) (a b : ℕ) (h : a + 1 = b + 1) : f (a + 1) = f (b + 1) := by
  congr! 1

theorem congr_lam (f g : ℕ → ℕ) (h : ∀ x, f x = g x) : (fun x => f x + 1) = fun x => g x + 1 := by
  congr! 2 with x
  exact h x

theorem congr_iff (p q r : Prop) (h : p ↔ q) : (p ∧ r) ↔ (q ∧ r) := by
  congr!

theorem congr_exists (p q : ℕ → Prop) (h : ∀ x, p x ↔ q x) : (∃ x, p x) ↔ ∃ x, q x := by
  congr! 2 with x
  exact h x

theorem congr_card (α β : Type) [Fintype α] [Fintype β] (h : α = β) : Fintype.card α = Fintype.card β := by
  congr!

theorem congr_ite (p q : Prop) [Decidable p] [Decidable q] (h : p ↔ q) (a b : ℕ) :
    (if p then a else b) = if q then a else b := by
  congr!

theorem congr_open (X : Type) [TopologicalSpace X] (s t : Set X) (h : s = t) (hs : IsOpen t) : IsOpen s := by
  convert hs

theorem convert_to_goal (a b c : ℝ) (h : a * b + a * c ≤ 1) : a * (b + c) ≤ 1 := by
  convert_to a * b + a * c ≤ 1
  · ring
  · exact h

theorem convert_to_using (a b : ℕ) (h : Nat.Prime (b + a)) : Nat.Prime (a + b) := by
  convert_to Nat.Prime (b + a) using 1
  · exact Nat.add_comm a b
  · exact h

theorem convert_to_at (a b : ℕ) (h : Nat.Prime (b + a)) : Nat.Prime (a + b) := by
  convert_to Nat.Prime (a + b) using 1 at h
  · exact Nat.add_comm b a
  · exact h

end MTac
