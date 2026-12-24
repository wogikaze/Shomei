import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Data.Rat.Floor
import Mathlib.Data.NNRat.Floor
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! More of `norm_num`'s extensions: greatest common divisors, floors, congruences, parity, squares, real powers. -/

namespace MTac.NormNum2

theorem gcd_one : Nat.gcd 35 64 = 1 := by norm_num
theorem gcd_two : Nat.gcd 48 36 = 12 := by norm_num
theorem gcd_dvd : Nat.gcd 6 36 = 6 := by norm_num
theorem gcd_dvd_right : Nat.gcd 36 6 = 6 := by norm_num
theorem gcd_swap : Nat.gcd 36 48 = 12 := by norm_num
theorem gcd_zero : Nat.gcd 0 5 = 5 := by norm_num
theorem lcm_two : Nat.lcm 12 18 = 36 := by norm_num
theorem lcm_ne : Nat.lcm 12 18 ≠ 37 := by norm_num
theorem coprime_two : Nat.Coprime 35 64 := by norm_num
theorem not_coprime : ¬ Nat.Coprime 35 63 := by norm_num
theorem int_gcd : Int.gcd (-48) 36 = 12 := by norm_num
theorem int_not_coprime : ¬ IsCoprime (-35 : ℤ) 63 := by norm_num
theorem int_lcm : Int.lcm (-12) 18 = 36 := by norm_num
theorem int_coprime : IsCoprime (35 : ℤ) 64 := by norm_num
theorem rat_num : (6 / 4 : ℚ).num = 3 := by norm_num
theorem rat_num_neg : (-6 / 4 : ℚ).num = -3 := by norm_num
theorem rat_den : (6 / 4 : ℚ).den = 2 := by norm_num

theorem floor_nat : ⌊(3 : ℝ)⌋ = 3 := by norm_num
theorem floor_neg : ⌊(-3 : ℚ)⌋ = -3 := by norm_num
theorem floor_frac : ⌊(15 / 16 : ℝ)⌋ = 0 := by norm_num
theorem floor_frac_neg : ⌊(-15 / 16 : ℝ)⌋ = -1 := by norm_num
theorem ceil_nat : ⌈(3 : ℝ)⌉ = 3 := by norm_num
theorem ceil_frac : ⌈(35 / 16 : ℝ)⌉ = 3 := by norm_num
theorem ceil_frac_neg : ⌈(-35 / 16 : ℚ)⌉ = -2 := by norm_num
theorem fract_frac : Int.fract (35 / 16 : ℝ) = 3 / 16 := by norm_num
theorem fract_frac_neg : Int.fract (-35 / 16 : ℚ) = 13 / 16 := by norm_num
theorem fract_nat : Int.fract (3 : ℝ) = 0 := by norm_num
theorem fract_neg : Int.fract (-3 : ℝ) = 0 := by norm_num
theorem floor_le (x : ℤ) (h : x ≤ ⌊(7 / 2 : ℝ)⌋) : x ≤ 3 := by norm_num at h; exact h
theorem nat_floor : ⌊(7 / 2 : ℝ)⌋₊ = 3 := by norm_num
theorem nat_floor_nat : ⌊(7 : ℝ)⌋₊ = 7 := by norm_num

theorem nat_ceil : ⌈(7 / 2 : ℝ)⌉₊ = 4 := by norm_num
theorem nat_ceil_nat : ⌈(7 : ℝ)⌉₊ = 7 := by norm_num
theorem nat_ceil_neg : ⌈(-7 / 2 : ℝ)⌉₊ = 0 := by norm_num
theorem nat_ceil_neg_int : ⌈(-7 : ℝ)⌉₊ = 0 := by norm_num
theorem nat_ceil_lt (n : ℕ) (h : ⌈(5 / 3 : ℚ)⌉₊ ≤ n) : 2 ≤ n := by norm_num at h; exact h
theorem round_frac : round (7 / 3 : ℝ) = 2 := by norm_num
theorem round_frac_neg : round (-8 / 3 : ℝ) = -3 := by norm_num
theorem round_int : round (-8 : ℚ) = -8 := by norm_num

theorem mod_eq : 13 ≡ 3 [MOD 5] := by norm_num
theorem mod_eq_not : ¬ 13 ≡ 4 [MOD 5] := by norm_num
theorem int_mod_eq : (-13 : ℤ) ≡ 2 [ZMOD 5] := by norm_num
theorem even_nat : Even 124 := by norm_num
theorem not_even_nat : ¬ Even 125 := by norm_num
theorem odd_nat : Odd 125 := by norm_num
theorem even_int : Even (-124 : ℤ) := by norm_num
theorem not_odd_int : ¬ Odd (-124 : ℤ) := by norm_num
theorem nat_sqrt : Nat.sqrt 170 = 13 := by norm_num
theorem square_nat : IsSquare 169 := by norm_num
theorem not_square_nat : ¬ IsSquare 170 := by norm_num
theorem square_int : IsSquare (169 : ℤ) := by norm_num
theorem not_square_int : ¬ IsSquare (-169 : ℤ) := by norm_num

theorem rpow_nat : (3 : ℝ) ^ (2 : ℝ) = 9 := by norm_num
theorem rpow_neg : (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 := by norm_num
theorem rpow_half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by norm_num
theorem rpow_frac : (8 / 27 : ℝ) ^ (2 / 3 : ℝ) = 4 / 9 := by norm_num
theorem rpow_neg_frac : (4 : ℝ) ^ (-1 / 2 : ℝ) = 1 / 2 := by norm_num
theorem rpow_lt : (8 : ℝ) ^ (1 / 3 : ℝ) < 3 := by norm_num


open NNReal in
theorem rpow_nnreal : (8 / 27 : ℝ≥0) ^ (2 / 3 : ℝ) = 4 / 9 := by norm_num
open NNReal in
theorem rpow_nnreal_neg : (2 : ℝ≥0) ^ (-3 : ℝ) = 1 / 8 := by norm_num
open NNReal in
theorem rpow_nnreal_nat (h : (16 : ℝ≥0) ^ (3 / 4 : ℝ) = 9) : False := by norm_num at h

theorem sqrt_nat : √(9 : ℝ) = 3 := by norm_num
theorem sqrt_frac : √(9 / 16 : ℝ) = 3 / 4 := by norm_num
theorem sqrt_neg : √(-9 : ℝ) = 0 := by norm_num
theorem sqrt_neg_frac : √(-9 / 4 : ℝ) = 0 := by norm_num
theorem sqrt_nnreal : NNReal.sqrt (9 / 16) = 3 / 4 := by norm_num

end MTac.NormNum2
