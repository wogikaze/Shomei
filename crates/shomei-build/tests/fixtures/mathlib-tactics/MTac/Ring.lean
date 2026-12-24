import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

/-! `ring`, `ring_nf` (Mathlib). -/

namespace MTac

theorem ring_comm (a b : ℝ) : a + b = b + a := by ring

theorem ring_square (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring

theorem ring_cube (a b : ℤ) : (a - b) ^ 3 = a ^ 3 - 3 * a ^ 2 * b + 3 * a * b ^ 2 - b ^ 3 := by ring

theorem ring_nat (a b c : ℕ) : a * (b + c) + 0 = c * a + a * b := by ring

theorem ring_cancel (a b : ℤ) : a + b - a = b := by ring

theorem ring_zero (a b : ℚ) : (a - a) * b = 0 := by ring

theorem ring_neg (a b : ℝ) : -(a - b) = b - a := by ring

theorem ring_div (a b : ℝ) : a / b = b⁻¹ * a := by ring

theorem ring_div_num (a : ℝ) : a / 2 + a / 2 = a := by ring

theorem ring_frac (a b : ℚ) : a / 3 - b / 6 = (2 * a - b) / 6 := by ring

theorem ring_inv_prod (a b : ℝ) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by ring

theorem ring_inv_sum (a b : ℝ) : (a + b)⁻¹ * 2 = 2 / (b + a) := by ring

theorem ring_exp (n m : ℕ) (x : ℝ) : x ^ (n + m) * x = x ^ (m + 1) * x ^ n := by ring

theorem ring_exp_two (n : ℕ) (m : ℤ) : 2 ^ (n + 1) * m = 2 * 2 ^ n * m := by ring

theorem ring_exp_sum (a b : ℤ) (n : ℕ) : (a + b) ^ (n + 2) = (a ^ 2 + b ^ 2 + a * b + b * a) * (a + b) ^ n := by ring

theorem ring_exp_mul (x : ℝ) (n : ℕ) : (x ^ n) ^ 3 = x ^ (3 * n) := by ring

theorem ring_exp_mul_sum (x y : ℝ) (n : ℕ) : (x + y) ^ (2 * n) = ((x + y) ^ n) ^ 2 := by ring

theorem ring_smul_nat (a : ℝ) : (3 : ℕ) • a = a + a + a := by ring

theorem ring_smul_int (a : ℝ) (n : ℤ) : (n + 1) • a = a + n • a := by ring

theorem ring_smul_same (a b : ℝ) : a • b = b * a := by ring

theorem ring_zero_pow (x : ℝ) (n : ℕ) : (0 : ℝ) ^ (n + 1) * x = 0 := by ring

theorem ring_atoms (f : ℝ → ℝ) (x : ℝ) : f x * 2 - f x = f x := by ring

theorem ring_variable {R : Type*} [CommRing R] (a b c : R) : (a + b + c) * (a - b) = a * a - b * b + c * a - c * b := by
  ring

theorem ring_field {K : Type*} [Field K] (a b : K) : a / b * b⁻¹ = a * b⁻¹ ^ 2 := by ring

theorem ring_one (a b : ℝ) (h : a = b) : a + b = 2 * b := by
  have : a + b = b + a := by ring1
  rw [this, h]
  ring1

theorem ring_nf_goal (f : ℝ → ℝ) (a b : ℝ) (h : f (a + b) = 1) : f (b + a) = 1 := by
  ring_nf at h ⊢
  exact h

theorem ring_nf_atoms (f : ℝ → ℝ) (x y : ℝ) : f (x + y) + f (y + x) = 2 * f (x + y) := by ring

theorem ring_nf_hyp (x y : ℝ) (h : x - y = 2 * 3) : x + -y = 6 := by
  ring_nf at h ⊢
  exact h

theorem ring_nf_order (x y : ℝ) (h : x * 2 > 5) : x + x > 5 := by
  ring_nf
  exact h

theorem ring_nf_frac (x : ℝ) (P : ℝ → Prop) (h : P (x * (1 / 2) - 3)) : P (x / 2 - 3) := by
  ring_nf at h ⊢
  exact h

end MTac
