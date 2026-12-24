import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Data.Real.Basic
import Mathlib.Data.NNReal.Basic

/-! `linarith`, `nlinarith` (Mathlib). -/

namespace MTac

theorem lin_lt (x y : ℝ) (h : x < y) (h2 : 0 < x) : 0 < y := by linarith

theorem lin_le (x y z : ℝ) (h : x ≤ y) (h2 : y ≤ z) : x ≤ z := by linarith

theorem lin_eq (x y : ℝ) (h : x ≤ y) (h2 : y ≤ x) : x = y := by linarith

theorem lin_eq_hyp (x y : ℝ) (h : x = 2 * y) (h2 : y = 3) : x = 6 := by linarith

theorem lin_false (x : ℝ) (h : x < 1) (h2 : 2 < x) : False := by linarith

theorem lin_exfalso (p : Prop) (x : ℝ) (h : x < 1) (h2 : 2 < x) : p := by linarith

theorem lin_not (x y : ℝ) (h : ¬ x < y) (h2 : ¬ y ≤ 3) : 3 < x := by linarith

theorem lin_not_goal (x : ℝ) (h : x < 1) : ¬ 2 ≤ x := by linarith

theorem lin_ge (x y : ℝ) (h : x ≥ y) (h2 : y > 3) : x > 3 := by linarith

theorem lin_coeffs (x y : ℚ) (h : 2 * x + 3 * y ≤ 5) (h1 : x ≥ 1) (h2 : y ≥ 2) : False := by linarith

theorem lin_div (x : ℝ) (h : 0 < x) : x / 2 < x := by linarith

theorem lin_div2 (ε : ℝ) (h : 0 < ε) : ε / 3 + ε / 3 + ε / 3 ≤ ε := by linarith

theorem lin_div3 (x y : ℝ) (h : x / 2 + y * (1 / 3) ≤ 1) (hx : 2 ≤ x) : y ≤ 0 := by linarith

theorem lin_inv (x : ℝ) (h : 0 < x) : 2⁻¹ * x < x := by linarith

theorem lin_neg_div (x : ℝ) (h : 0 < x) : -(x / 2) < x := by linarith

theorem lin_and (x y : ℝ) (h : x < y ∧ y < 1) : x < 1 := by linarith

theorem lin_term (x : ℝ) (h : ∀ y : ℝ, 0 ≤ y → x ≤ y) : x ≤ 1 := by linarith [h 0 le_rfl]

theorem lin_only (x y : ℝ) (h : x < y) (h2 : y < 1) : x < 1 := by linarith only [h, h2]

theorem lin_nat (a b : ℕ) (h : a < b) : a + 1 ≤ b := by linarith

theorem lin_nat_nonneg (a b : ℕ) (h : a + b ≤ 3) : a ≤ 3 := by linarith

theorem lin_nat_mul (a b : ℕ) (h : 2 * a + b < 3) (hb : 1 ≤ b) : a < 1 := by linarith

theorem lin_int (a b : ℤ) (h : a < b) (h2 : b < a + 2) : b = a + 1 := by linarith

theorem lin_types (a b : ℕ) (x : ℝ) (h : a < b) (hx : x < 0) : x < 1 := by linarith

theorem lin_cast (n : ℕ) (x : ℝ) (h : (n : ℝ) < x) : (n : ℝ) + 1 < x + 1 := by linarith

theorem lin_nonlinear_atoms (x y : ℝ) (h : x * y < 1) : y * x < 2 := by linarith

theorem lin_square_atom (x : ℝ) (h : x ^ 2 < 1) : x * x < 2 := by linarith

theorem lin_fun_atom (f : ℝ → ℝ) (x : ℝ) (h : f x < 1) : 2 * f x < 3 := by linarith

theorem lin_scientific (x : ℝ) (h : x < 0.5) : x < 1 := by linarith

theorem lin_nnreal (x y : NNReal) (h : x < y) (hy : y ≤ 1) : (x : ℝ) < 1 := by
  have := NNReal.coe_le_coe.mpr hy
  have := NNReal.coe_lt_coe.mpr h
  push_cast at *
  linarith

theorem lin_nnreal_pos (x : NNReal) : (0 : ℝ) ≤ x + x := by linarith

theorem lin_ordered {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a b : K) (h : a < b) :
    (a + b) / 2 < b := by linarith

theorem lin_ring {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] (a b : K) (h : a < b) :
    a + 1 < b + 1 := by linarith

theorem lin_bang (x y : ℝ) (h : id x < y) : x < y := by linarith!

theorem lin_first (x y : ℝ) (h : x < y) : x ≤ y ∨ x = y := by
  first
    | linarith
    | exact Or.inl h.le

theorem nlin_sq (x : ℝ) (h : x ≠ 0) : 0 ≤ x ^ 2 := by nlinarith

theorem nlin_two (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]

theorem nlin_mul (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by nlinarith

theorem nlin_mul_le (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ x * y := by nlinarith

theorem nlin_self (x : ℝ) : 0 ≤ x * x + 1 := by nlinarith

theorem nlin_int (a b : ℤ) (h : a * a + b * b = 0) : a * a ≤ 0 := by nlinarith

theorem nlin_nat (a b : ℕ) (h : 1 ≤ a) (h2 : 1 ≤ b) : 1 ≤ a * b := by nlinarith

end MTac
