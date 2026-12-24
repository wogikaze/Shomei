import Mathlib.Tactic
import Mathlib.Basic.Complex.Basic

/-! The simprocs of signed integers of a fixed width, and of array literals. -/

namespace AlgA3

theorem i8_add : (100 : Int8) + 100 = -56 := by simp
theorem i8_sub : (-100 : Int8) - 100 = 56 := by simp
theorem i8_mul : (20 : Int8) * 20 = -112 := by simp
theorem i8_div (P : Int8 → Prop) (h : P (-3)) : P ((-7) / 2) := by
  simp
  exact h
theorem i8_div_min (P : Int8 → Prop) (h : P (-128)) : P ((-128) / (-1)) := by
  simp
  exact h
theorem i8_div_zero (P : Int8 → Prop) (h : P 0) : P (5 / 0) := by
  simp
  exact h
theorem i8_mod (P : Int8 → Prop) (h : P (-1)) : P ((-7) % 2) := by
  simp
  exact h
theorem i8_mod_zero (P : Int8 → Prop) (h : P (-7)) : P ((-7) % 0) := by
  simp
  exact h
theorem i16_and (P : Int16 → Prop) (h : P 2) : P ((-6) &&& 7) := by
  simp
  exact h
theorem i16_or (P : Int16 → Prop) (h : P (-1)) : P ((-6) ||| 7) := by
  simp
  exact h
theorem i16_xor (P : Int16 → Prop) (h : P (-3)) : P ((-6) ^^^ 7) := by
  simp
  exact h
theorem i32_shl (P : Int32 → Prop) (h : P (-2147483648)) : P ((1 : Int32) <<< 31) := by
  simp
  exact h
theorem i32_shl_neg (P : Int32 → Prop) (h : P (-2147483648)) : P ((1 : Int32) <<< (-1)) := by
  simp
  exact h
theorem i32_shr (P : Int32 → Prop) (h : P (-3)) : P ((-5 : Int32) >>> 1) := by
  simp
  exact h
theorem i32_not (P : Int32 → Prop) (h : P (-6)) : P (~~~5) := by
  simp
  exact h
theorem i64_lt : (-5 : Int64) < 3 := by simp
theorem i64_le : ¬ (5 : Int64) ≤ 3 := by simp
theorem i64_gt : (5 : Int64) > -3 := by simp
theorem i64_ge : (5 : Int64) ≥ 5 := by simp
theorem i64_eq : (5 : Int64) ≠ 6 := by simp
theorem i64_beq : ((5 : Int64) == 6) = false := by simp
theorem i64_bne : ((5 : Int64) != 6) = true := by simp
theorem i64_wrap (P : Prop) (h : P) : (9223372036854775808 : Int64) = -9223372036854775808 ∧ P := by
  simp
  exact h
theorem i64_toInt (P : Int → Prop) (h : P (-7)) : P (Int64.toInt (-7)) := by
  simp
  exact h
theorem i64_toNat (P : ℕ → Prop) (h : P 0) : P (Int64.toNatClampNeg (-7)) := by
  simp
  exact h
theorem i64_ofInt (P : Int64 → Prop) (h : P (-7)) : P (Int64.ofInt (-7)) := by
  simp
  exact h
theorem i64_ofNat (P : Int64 → Prop) (h : P 7) : P (Int64.ofNat 7) := by
  simp
  exact h
theorem i64_neg (P : Int64 → Prop) (h : P 7) : P (- -7) := by
  simp
  exact h
theorem i64_none (x : Int64) (h : x + (-1) = 3) : x + (-1) = 3 := by
  fail_if_success simp only [Int64.reduceAdd, Int64.reduceNeg]
  exact h
theorem i64_only : (2 : Int64) + 3 = 5 := by simp only [Int64.reduceAdd]
theorem isz_toInt (P : Int → Prop) (h : P (-7)) : P (ISize.toInt (-7)) := by
  simp
  exact h
theorem isz_toInt_pos (P : Int → Prop) (h : P 7) : P (ISize.toInt 7) := by
  simp
  exact h
theorem isz_toNat (P : ℕ → Prop) (h : P 0) : P (ISize.toNatClampNeg (-7)) := by
  simp
  exact h
theorem isz_toNat_pos (P : ℕ → Prop) (h : P 7) : P (ISize.toNatClampNeg 7) := by
  simp
  exact h

theorem arr_1 (a b : ℕ) : #[a, b][1] = b := by simp only [Array.reduceGetElem]
theorem arr_2 (a b : ℕ) : #[a, b][1]? = some b := by simp only [Array.reduceGetElem?]
theorem arr_3 (a b : ℕ) : #[a, b][5]? = none := by simp only [Array.reduceGetElem?]
theorem arr_4 (a b : ℕ) : #[a, b][0]! = a := by simp only [Array.reduceGetElem!]
theorem arr_5 (a b : ℕ) (h : (default : ℕ) = a) : #[a, b][7]! = a := by
  simp only [Array.reduceGetElem!]
  exact h

theorem rat_zpow_1 (P : ℚ → Prop) (h : P (8 / 27)) : P ((2 / 3) ^ (3 : ℤ)) := by
  simp only [Lean.Meta.Grind.Arith.normPowRatInt]
  exact h
theorem rat_zpow_2 (P : ℚ → Prop) (h : P (-8)) : P ((-2) ^ (3 : ℤ)) := by
  simp
  exact h
theorem rat_zpow_3 (x : ℚ) (n : ℤ) (h : x ^ n = 1) : x ^ n + 0 = 1 := by simp [h]
theorem rat_zpow_4 (x : ℚ) (h : x = 2 ^ (3 : ℤ)) : x = 8 := by grind

theorem i_pow_1 : Complex.I ^ 7 = -Complex.I := by simp
theorem i_pow_2 (n : ℕ) (h : Complex.I ^ n = 1) : Complex.I ^ n * Complex.I ^ 100 = 1 := by simp [h]
theorem i_pow_3 (P : ℂ → Prop) (h : P (Complex.I ^ (9 % 4))) : P (Complex.I ^ 9) := by
  simp only [Complex.I_pow_eq_pow_mod']
  exact h

theorem grind_levels_1 {α β : Type*} {f : α → List β} {xs : List α} {b : β} :
    b ∈ List.flatMap f xs ↔ ∃ a ∈ xs, b ∈ f a := by grind
theorem grind_levels_2 {α β : Type*} {f : α → List β} {xs : List α} :
    (xs.flatMap f).reverse = xs.reverse.flatMap (List.reverse ∘ f) := by grind

end AlgA3
