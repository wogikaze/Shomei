import Mathlib.Tactic.Field
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! `field_simp` and `field`. -/

theorem fs_div_add (a b c d : ℝ) (hb : b ≠ 0) (hd : d ≠ 0) : a / b + c / d = (a * d + b * c) / (b * d) := by
  field_simp

theorem fs_clear (x : ℝ) (hx : x ≠ 0) (h : x ^ 2 = 1) : x = 1 / x := by
  field_simp
  exact h

theorem fs_neg (x y z : ℝ) (hy : y ≠ 0) (hz : z ≠ 0) : x / y - z⁻¹ ^ 2 = -(y - x * z ^ 2) / (z ^ 2 * y) := by
  field_simp
  ring

theorem fs_neg_neg (x y : ℝ) (hy : y ≠ 0) : (-x) * (-y) / (-(y ^ 3)) = -(x / y ^ 2) := by
  field_simp

theorem fs_atoms (x y z : ℚ) (f : ℚ → ℚ) (hz : 0 < z) (hx : x ≠ 0) (h : f (x ^ 2 / y ^ 2) + f z⁻¹ = 0) :
    f (x / y / y * x) + f (x / z / x) = 0 := by
  field_simp
  simpa using h

theorem fs_le (a b c : ℝ) (hc : 0 < c) (h : a ≤ b * c) : a / c ≤ b := by
  field_simp
  linarith

theorem fs_lt (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) : a / b < c / d := by
  field_simp
  linarith

theorem fs_hyp (a b c : ℝ) (hc : c ≠ 0) (h : a / c = b) : a = b * c := by
  field_simp at h
  linarith

theorem fs_two (x : ℝ) : x / 2 + x / 2 = x := by
  field_simp
  ring

theorem fs_not_cancel (x y : ℝ) (h : x * (y + 1) = x) : x * y + x = x := by
  have : x / x * x = x := by field_simp
  linarith

theorem fs_with_term {K : Type*} [Field K] (hK : ∀ x : K, x ^ 2 + 1 ≠ 0) (x : K) :
    1 / (x ^ 2 + 1) + x ^ 2 / (x ^ 2 + 1) = 1 := by
  field_simp [hK]
  ring

theorem fs_disch (a b : ℝ) (h : 0 < a ∧ 0 < b) : a * b / b = a := by
  field_simp (disch := exact h.2.ne')

theorem fs_zpow (x : ℝ) (hx : x ≠ 0) : x ^ (-2 : ℤ) * x ^ 3 = x := by
  field_simp

theorem fs_semifield {K : Type*} [Semifield K] (a b : K) (hb : b ≠ 0) : a / b + a = a * (1 + b) / b := by
  field_simp

theorem fs_group {K : Type*} [CommGroupWithZero K] (a b : K) (hb : b ≠ 0) (ha : a ≠ 0) : a / b * (b / a) = 1 := by
  field_simp

theorem fs_binder (h : ∀ x : ℝ, x ≠ 0 → x * 2 = 3) (y : ℝ) (hy : y ≠ 0) : ∀ x : ℝ, x ≠ 0 → x / y = 3 / (2 * y) := by
  field_simp
  intro x hx
  linarith [h x hx]

theorem fs_cast (n : ℕ) : ((n : ℝ) + 1) / (n + 1) = 1 := by
  field_simp

theorem fs_sub (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : (a * c - a * b) / a = c - b := by
  field_simp

theorem fs_sqrt (x : ℝ) (hx : 0 < x) : √x / √x = 1 := by
  field_simp

theorem fs_all (a b c d : ℝ) (hc : c ≠ 0) (h : a / c = b) (h' : d / c = 2) : a / c + d = b + c * 2 := by
  field_simp at h h' ⊢
  rw [h, h']
  ring

theorem field_one (x y : ℚ) (hx : x + y ≠ 0) : x / (x + y) + y / (x + y) = 1 := by field

theorem field_two (a b : ℝ) (ha : a ≠ 0) : a / (a * b) - 1 / b = 0 := by field

theorem field_hyp {K : Type*} [Field K] (hK : ∀ x : K, x ^ 2 + 1 ≠ 0) (x : K) :
    1 / (x ^ 2 + 1) + x ^ 2 / (x ^ 2 + 1) = 1 := by
  field [hK]

theorem field_disch (a b : ℝ) (h : 0 < a ∧ 0 < b) : (a + 1) * b / b = 1 + a := by
  field (disch := exact h.2.ne')
