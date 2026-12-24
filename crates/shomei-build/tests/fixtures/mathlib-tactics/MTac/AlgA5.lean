import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic

/-! `reduce_mod_char`, and proofs in the manner of the corpora that rest on algebraic tactics. -/

namespace AlgA5

open Polynomial

theorem mod_char_1 : (5 : ZMod 4) = 1 := by reduce_mod_char

theorem mod_char_2 : (X ^ 2 - 3 * X + 4 : (ZMod 4)[X]) = X ^ 2 + X := by reduce_mod_char

theorem mod_char_3 : (2 : ZMod 97) ^ 48 = 1 := by reduce_mod_char

theorem mod_char_4 : (5 : ZMod 97) ^ 96 = 1 := by reduce_mod_char

theorem mod_char_5 : (5 : ZMod 97) ^ 48 ≠ 1 := by
  reduce_mod_char
  decide

theorem mod_char_6 : (-1 : ZMod 7) = 6 := by reduce_mod_char

theorem mod_char_7 (x : ZMod 7) : -x = 6 * x := by reduce_mod_char

theorem mod_char_8 (x : ZMod 7) : -(3 * x) = 4 * x := by reduce_mod_char

theorem mod_char_9 (x y : ZMod 7) (h : x = 10) (h' : y = 7 * x + 8) : x + y = 3 + 1 := by
  reduce_mod_char at h h'
  rw [h, h']

theorem mod_char_10 (x : ZMod 7) (h : x - 8 = 14) : x + 6 = 0 := by
  reduce_mod_char at *
  exact h

theorem mod_char_11 {R : Type*} [CommRing R] [CharP R 5] (x : R) : 6 * x + 10 = x := by
  reduce_mod_char!

theorem mod_char_12 {R : Type*} [CommRing R] [CharP R 5] (x : R) (h : 6 * x = 0) : x = 0 := by
  fail_if_success (reduce_mod_char at h; exact h)
  reduce_mod_char! at h
  exact h

theorem mod_char_13 (n : ℕ) (x : ZMod n) (h : x = 0) : x + 0 = 0 := by
  reduce_mod_char
  exact h

theorem mod_char_14 (x : ZMod 1) : (3 : ZMod 1) ^ 0 = 0 ∧ (3 : ZMod 0) ^ 2 = 9 := by
  constructor <;> reduce_mod_char

theorem mod_char_15 : ((3 : ZMod 5) ^ 2) ^ 3 = 4 := by reduce_mod_char

theorem mod_char_16 : (12 * 5 - 3 : ZMod 11) * 2⁻¹ = 2 * 2⁻¹ := by reduce_mod_char

theorem mod_char_17 : (C 8 * X ^ 2 : (ZMod 7)[X]) = C 1 * X ^ 2 := by reduce_mod_char

theorem mod_char_18 (a b : ℤ) (h : a = b + 0) : a = b := by
  reduce_mod_char at h
  exact h

theorem mod_char_19 (h : (3 : ZMod 5) = 4) : False := by
  reduce_mod_char at h
  revert h
  decide

/-! The corpora. -/

theorem quadratic {K L : Type*} [Field K] [Field L] [Algebra K L] (σ : L ≃ₐ[K] L) (θ : L) (t n : K)
    (ht : algebraMap K L t = θ + σ θ) (hn : algebraMap K L n = θ * σ θ) (h0 : t ^ 2 - 4 * n = 0) :
    (θ - σ θ) ^ 2 = 0 := by
  have h2 := congrArg (algebraMap K L) h0
  simp only [map_sub, map_pow, map_mul, map_zero, map_ofNat, ht, hn] at h2
  linear_combination h2

theorem kernel_congr {G H : Type*} [Group G] [Group H] (f : G →* H) (a b : G) (h : a * b⁻¹ ∈ f.ker) :
    f a = f b := by
  replace h := congr($h * f b)
  simpa using h

theorem floor_half (a b c d : ℤ) :
    Int.floor ((a - 2⁻¹ * b - 2⁻¹ * d + (2⁻¹ * b + 2⁻¹ * d)) : ℝ) = a ∧
      Int.floor ((2⁻¹ * b + 2⁻¹ * d + (2⁻¹ * b - 2⁻¹ * d)) : ℝ) = b := by
  simp only [sub_add_add_cancel, sub_add_cancel, Int.floor_intCast,
    add_add_sub_cancel, ← two_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    mul_inv_cancel_left₀, sub_sub_sub_cancel_right, add_sub_cancel_right, add_sub_sub_cancel, and_self]

theorem halves (a b c d : ℤ)
    (h : ((a : ℝ) - 2⁻¹ * b - 2⁻¹ * d) ^ 2 + (c + 2⁻¹ * b - 2⁻¹ * d) ^ 2 + (2⁻¹ * b + 2⁻¹ * d) ^ 2 +
      (2⁻¹ * b - 2⁻¹ * d) ^ 2 = 0) : b = d := by
  field_simp at h
  norm_cast at h
  have h4 := eq_zero_of_add_nonpos_right (by positivity) (by positivity) h.le
  rw [sq_eq_zero_iff, sub_eq_zero] at h4
  have h1 := eq_zero_of_add_nonpos_left (by positivity) (by positivity) h.le
  have h3 := eq_zero_of_add_nonpos_right (by positivity) (by positivity) h1.le
  rw [h4] at h3
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, add_self_eq_zero] at h3
  rw [h3] at h4
  exact h4.trans h3.symm

end AlgA5
