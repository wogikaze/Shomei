import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Real.Basic

/-! `norm_num` (Mathlib). -/

namespace MTac

theorem nn_add_real : (2 : ℝ) + 3 = 5 := by
  norm_num

theorem nn1_add_nat : (2 : ℕ) + 3 = 5 := by
  norm_num1

theorem nn_at (x : ℝ) (h : x = 2 + 3) : x = 5 := by
  norm_num at h
  exact h

theorem nn_sub_int : (2 : ℤ) - 7 = -5 := by norm_num

theorem nn_sub_nat : (2 : ℕ) - 7 = 0 := by norm_num

theorem nn_mul_neg : (-3 : ℚ) * 4 = -12 := by norm_num

theorem nn_frac_add : (1 : ℚ) / 2 + 1 / 3 = 5 / 6 := by norm_num

theorem nn_frac_neg : (1 : ℝ) / 2 - 3 / 4 = -(1 / 4) := by norm_num

theorem nn_frac_mul : (2 : ℝ) / 3 * (9 / 4) = 3 / 2 := by norm_num

theorem nn_inv : ((-4 : ℝ)⁻¹)⁻¹ = -4 := by norm_num

theorem nn_ne : (2 : ℝ) ≠ 3 := by norm_num

theorem nn_ne_frac : (1 / 2 : ℚ) ≠ 1 / 3 := by norm_num

theorem nn_lt : (3 : ℝ) < 7 := by norm_num

theorem nn_le_neg : (-3 : ℝ) ≤ 2 := by norm_num

theorem nn_lt_frac : (1 / 3 : ℝ) < 1 / 2 := by norm_num

theorem nn_le_frac : (-1 / 3 : ℚ) ≤ -1 / 4 := by norm_num

theorem nn_not_le : ¬ (5 : ℝ) ≤ 2 := by norm_num

theorem nn_not_lt : ¬ (5 : ℤ) < -2 := by norm_num

theorem nn_pow_nat : (2 : ℕ) ^ 10 = 1024 := by norm_num

theorem nn_pow_big : (3 : ℤ) ^ 41 = 36472996377170786403 := by norm_num

theorem nn_pow_neg : (-2 : ℝ) ^ 7 = -128 := by norm_num

theorem nn_pow_frac : (2 / 3 : ℚ) ^ 3 = 8 / 27 := by norm_num

theorem nn_zpow : (2 : ℝ) ^ (-3 : ℤ) = 1 / 8 := by norm_num

theorem nn_zpow_neg : (-2 : ℚ) ^ (3 : ℤ) = -8 := by norm_num

theorem nn_div_nat : (17 : ℕ) / 5 = 3 := by norm_num

theorem nn_mod_nat : (17 : ℕ) % 5 = 2 := by norm_num

theorem nn_div_int : (-17 : ℤ) / 5 = -4 := by norm_num

theorem nn_div_int_neg : (17 : ℤ) / -5 = -3 := by norm_num

theorem nn_mod_int : (-17 : ℤ) % 5 = 3 := by norm_num

theorem nn_dvd : (3 : ℕ) ∣ 12 := by norm_num

theorem nn_not_dvd : ¬ (5 : ℤ) ∣ 12 := by norm_num

theorem nn_cast : ((3 : ℕ) : ℝ) + 1 = 4 := by norm_num

theorem nn_cast_int : ((-3 : ℤ) : ℝ) = -3 := by norm_num

theorem nn_cast_rat : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num

theorem nn_scientific : (0.25 : ℝ) = 1 / 4 := by norm_num

theorem nn_scientific_lt : (1.5 : ℝ) < 1.75 := by norm_num

theorem nn_abs : |(-3 : ℝ)| = 3 := by norm_num

theorem nn_succ : Nat.succ 4 = 5 := by norm_num

theorem nn_simp_set (x : ℝ) (h : x = 0) : x + 2 * 3 = 6 := by
  norm_num [h]

theorem nn_only (x : ℝ) : x * (2 + 3) = x * 5 := by
  norm_num only

theorem nn_inside (f : ℝ → ℝ) (h : f 5 = 1) : f (2 + 3) = 1 := by
  norm_num
  exact h

theorem nn_hyps (x y : ℝ) (h : x < 4 / 2) (k : y ≤ 1 + 1) : x < 2 ∧ y ≤ 2 := by
  norm_num at h k
  exact ⟨h, k⟩

theorem nn_false_hyp (h : (2 : ℝ) < 1) : False := by
  norm_num at h

theorem nn_and (x : ℝ) (h : 0 < x) : 0 < x ∧ (1 : ℝ) < 2 := by
  norm_num
  exact h

theorem nn_ordered_field {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] : (1 / 2 : K) < 1 := by
  norm_num

theorem nn_semiring {K : Type*} [CommSemiring K] : (2 : K) * 3 = 6 := by
  norm_num

theorem nn_simp_minus (x : ℝ) (h : x = 0) : x + 2 * 3 = 6 := by
  norm_num [h, -one_div]

theorem nn_only_args (x : ℝ) (h : x = 0) : x + 2 * 3 = 6 := by
  norm_num only [h, zero_add]

theorem nn_prime : Nat.Prime 97 := by norm_num

theorem nn_not_prime : ¬ Nat.Prime 91 := by norm_num

theorem nn_min_fac : Nat.minFac 91 = 7 := by norm_num

theorem nn_semifield {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] : (1 / 3 : K) < 1 / 2 := by
  norm_num

theorem nn_wild (x y : ℝ) (h : x = 1 + 1) (k : y = 2 * 2) : x + y = 2 + 4 := by
  norm_num at *
  rw [h, k]
  norm_num

end MTac
