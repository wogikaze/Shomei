import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Basic

/-! `abel` and `linear_combination`. -/

namespace MTac.Linear

section Abel
variable {α : Type*}

theorem abelMonoid [AddCommMonoid α] (a b : α) : a + (b + a) = a + a + b := by abel
theorem abelGroup [AddCommGroup α] (a : α) : (3 : ℤ) • a = a + (2 : ℤ) • a := by abel
theorem abelSub [AddCommGroup α] (a b c : α) : a - b + (c - a) = -b + c := by abel
theorem abelCancel [AddCommGroup α] (a b : α) : a + b - b - a = 0 := by abel
theorem abelNat [AddCommGroup α] (a b : α) : (2 : ℕ) • (a + b) - b = a + (a + b) := by abel
theorem abelNatMonoid [AddCommMonoid α] (a b : α) : 2 • (a + b) + 0 = b + (2 • a) + b := by abel
theorem abelNeg [AddCommGroup α] (a b : α) : -(a - 3 • b) + 0 = (3 : ℤ) • b - a := by abel1
theorem abelVar [AddCommGroup α] (n : ℕ) (a b : α) : n • a + b + n • a = b + 2 • (n • a) := by abel
theorem abelInt (a b c : ℤ) : a + b - (c + b) = a - c := by abel
theorem abelReal (a b c : ℝ) : a + b - (c * a + b) = a - c * a := by abel1

theorem abelNf [AddCommGroup α] (a b c : α) (h : b = c) : a + b - a = c := by
  abel_nf
  exact h
theorem abelNfAt [AddCommGroup α] (f : α → Prop) (a b : α) (h : f (a + b - a + b)) : f ((2 : ℤ) • b) := by
  abel_nf at h
  exact h
theorem abelNfAtom [AddCommGroup α] (f : α → α) (a b : α) (h : f (b + a) + 0 = a) : f (a + b) = a := by
  abel_nf at h ⊢
  exact h
theorem abelFalls [AddCommGroup α] (f : α → α) (a b : α) : f (a + b) - f (b + a) = 0 := by
  abel
end Abel

section Equations

theorem lcOne {a b : ℚ} (h1 : a = 1) (h2 : b = 3) : (a + b) / 2 = 2 := by
  linear_combination (h1 + h2) / 2
theorem lcCoeffs {x y z w : ℤ} (h₁ : x * z = y ^ 2) (h₂ : y * w = z ^ 2) : z * (x * w - y * z) = 0 := by
  linear_combination w * h₁ + y * h₂
theorem lcRing {R : Type*} [CommRing R] {a b : R} (h : a = b) : a ^ 2 = b ^ 2 := by
  linear_combination (a + b) * h
theorem lcNeg {a b c : ℝ} (h : a = b) (h' : b = c) : c = a := by
  linear_combination -h - h'
theorem lcRight {a b : ℝ} (h : a = b) : a * 3 = b * 3 := by
  linear_combination h * 3
theorem lcMinus {a b : ℝ} (h : a = b) : -a = -b := by
  linear_combination (-1 : ℝ) * h
theorem lcNone {a b : ℝ} : a + b = b + a := by
  linear_combination
theorem lcConst {a b : ℝ} : a + b = b + a := by
  linear_combination 3
theorem lcProof (f : ℝ → ℝ) (hf : ∀ x, f x = 2 * x) (a : ℝ) : f a + f 1 = 2 * a + 2 := by
  linear_combination hf a + hf 1
theorem lcExp {a b : ℚ} (h : a ^ 2 + b ^ 2 = 2 * a * b) : a = b := by
  linear_combination (exp := 2) h
theorem lcSkip {a b : ℤ} (h : a = b) : a + 1 = b + 1 := by
  linear_combination (norm := skip) h
  ring
theorem lcRingNf {x y : ℤ} (h1 : x * y + 2 * x = 1) (h2 : x = y) : x * y = -2 * y + 1 := by
  linear_combination (norm := ring_nf) h1 - 2 * h2
theorem lcSmul {A : Type*} [AddCommGroup A] {x y z : A} (h1 : x + y = 10 • z) (h2 : x - y = 6 • z) :
    2 • x = 2 • (8 • z) := by
  linear_combination (norm := abel) h1 + h2
theorem lcSmulLeft {K A : Type*} [Field K] [AddCommGroup A] [Module K A] {x y z : A} (a : K) (h : x = y) :
    a • x + z = a • y + z := by
  linear_combination (norm := skip) a • h
  abel
theorem lcSub {R : Type*} [CommRing R] {a b c d : R} (h : a = b) (h' : c = d) : a - c = b - d := by
  linear_combination h - h'
theorem lcNat {a b : ℕ} (h : a = b) : 2 * a + 1 = 1 + b + b := by
  linear_combination 2 * h

end Equations

section Inequalities

theorem lcLe {a b : ℚ} (h1 : a ≤ 1) (h2 : b ≤ 3) : (a + b) / 2 ≤ 2 := by
  linear_combination (h1 + h2) / 2
theorem lcSq {a b : ℚ} : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  linear_combination sq_nonneg (a - b)
theorem lcGt {x : ℚ} (h : x ≥ 5) : x ^ 2 > 2 * x + 11 := by
  linear_combination (x + 3) * h
theorem lcLt {a b c : ℝ} (h : a < b) (h' : b ≤ c) : a < c := by
  linear_combination h + h'
theorem lcLtScaled {a b : ℝ} (h : a < b) : 3 * a < 3 * b + 1 := by
  linear_combination 3 * h
theorem lcLtLe {a b : ℝ} (h : a < b) : a * 2 ≤ b * 2 := by
  linear_combination h * 2
theorem lcEqLe {a b : ℝ} (h : a = b) : a ≤ b + 1 := by
  linear_combination h
theorem lcEqLt {a b : ℝ} (h : a = b) : 2 * a < 2 * b + 1 := by
  linear_combination 2 * h
theorem lcWeak {a b c : ℝ} (hc : 0 ≤ c) (h : a < b) : c * a ≤ c * b := by
  linear_combination c * h
theorem lcAdd {a b c d : ℤ} (h : a ≤ b) (h' : c < d) : a + c + 1 ≤ b + d + 1 := by
  linear_combination h + h'
theorem lcNothing {a : ℝ} : a ≤ a + 1 := by
  linear_combination
theorem lcNothingLt {a : ℝ} : a - 1 < a := by
  linear_combination
theorem lcSame {a b : ℝ} : a + b ≤ b + a := by
  linear_combination
theorem lcMinusEq {a b c : ℝ} (h : a ≤ b) (h' : b = c) : a - b ≤ b - c := by
  linear_combination h - h'

end Inequalities

end MTac.Linear
