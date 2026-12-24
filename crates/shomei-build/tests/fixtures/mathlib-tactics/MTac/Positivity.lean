import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! `positivity` (Mathlib). -/

namespace MTac

theorem pos_num : (0 : ℝ) < 3 := by positivity

theorem pos_zero : (0 : ℝ) ≤ 0 := by positivity

theorem pos_neg_num : (-3 : ℝ) ≠ 0 := by positivity

theorem pos_frac : (0 : ℚ) < 2 / 3 := by positivity

theorem pos_add (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) : 0 < x + y := by positivity

theorem pos_add2 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) : 0 < x + y := by positivity

theorem pos_mul (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < 2 * x * y := by positivity

theorem pos_mul_ne (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by positivity

theorem pos_ne' (x : ℝ) (hx : 0 < x) : 0 ≠ x := by positivity

theorem pos_ne_nonneg (x : ℝ) (hx : 0 ≤ x) (h : x ≠ 0) : 0 < x := by positivity

theorem pos_hyp_le (x : ℝ) (hx : 1 ≤ x) : 0 < x := by positivity

theorem pos_hyp_lt (x : ℝ) (hx : 0 < x) : 0 ≤ x / 2 := by positivity

theorem pos_hyp_eq (x : ℝ) (hx : x = 2) : 0 < x := by positivity

theorem pos_hyp_gt (x : ℝ) (hx : x > 3) : 0 < x := by positivity

theorem pos_even (x : ℝ) : 0 ≤ x ^ 2 := by positivity

theorem pos_even_add (x : ℝ) : 0 < x ^ 2 + 1 := by positivity

theorem pos_pow (x : ℝ) (n : ℕ) (h : 0 < x) : 0 < x ^ n := by positivity

theorem pos_pow_nonneg (x : ℝ) (n : ℕ) (h : 0 ≤ x) : 0 ≤ x ^ n := by positivity

theorem pos_pow_zero (x : ℝ) : 0 < x ^ 0 := by positivity

theorem pos_zpow (x : ℝ) (n : ℤ) (h : 0 < x) : 0 < x ^ n := by positivity

theorem pos_zpow_even (x : ℝ) : 0 ≤ x ^ (-2 : ℤ) := by positivity

theorem pos_inv (x : ℝ) (h : 0 < x) : 0 < x⁻¹ := by positivity

theorem pos_div (x y : ℝ) (h : 0 < x) (hy : 0 ≤ y) : 0 ≤ y / x := by positivity

theorem pos_div_ne (x y : ℝ) (h : x ≠ 0) (hy : y ≠ 0) : y / x ≠ 0 := by positivity

theorem pos_abs (x : ℝ) : 0 ≤ |x| := by positivity

theorem pos_abs_ne (x : ℝ) (h : x ≠ 0) : 0 < |x| := by positivity

theorem pos_max (x y : ℝ) (h : 0 < x) : 0 < max x y := by positivity

theorem pos_max_right (x y : ℝ) (h : 0 < y) : 0 < max x y := by positivity

theorem pos_min (x y : ℝ) (h : 0 < x) (hy : 0 ≤ y) : 0 ≤ min x y := by positivity

theorem pos_ite (p : Prop) [Decidable p] (x : ℝ) (h : 0 < x) : 0 < if p then x else 1 := by positivity

theorem pos_sub (x y : ℝ) (h : x < y) : 0 < y - x := by positivity

theorem pos_sub_ne (x y : ℝ) (h : x ≠ y) : y - x ≠ 0 := by positivity

theorem pos_nat (n : ℕ) : 0 < n + 1 := by positivity

theorem pos_nat_var (n : ℕ) : 0 ≤ n := by positivity

theorem pos_cast (n : ℕ) : (0 : ℝ) ≤ n := by positivity

theorem pos_cast_pos (n : ℕ) (h : 0 < n) : (0 : ℝ) < n := by positivity

theorem pos_cast_ne (n : ℕ) (h : n ≠ 0) : (0 : ℝ) < n := by positivity

theorem pos_int_cast (n : ℤ) (h : 0 < n) : (0 : ℝ) < n := by positivity

theorem pos_rat_cast (q : ℚ) (h : 0 < q) : (0 : ℝ) < q := by positivity

theorem pos_int_div (a b : ℤ) (h : 0 < a) (hb : 0 < b) : 0 ≤ a / b := by positivity

theorem pos_factorial (n : ℕ) : 0 < n.factorial := by positivity

theorem pos_sqrt (x : ℝ) : 0 ≤ √x := by positivity

theorem pos_sqrt_pos (x : ℝ) (h : 0 < x) : 0 < √(x + 1) := by positivity

theorem pos_exp (x : ℝ) : 0 < Real.exp x := by positivity

theorem pos_log (n : ℕ) : 0 ≤ Real.log n := by positivity

theorem pos_log_two : 0 < Real.log 2 := by positivity

theorem pos_pi : 0 < Real.pi := by positivity

theorem pos_rpow (x y : ℝ) (h : 0 < x) : 0 < x ^ y := by positivity

theorem pos_rpow_nonneg (x y : ℝ) (h : 0 ≤ x) : 0 ≤ x ^ y := by positivity

theorem pos_nnreal (x : NNReal) : (0 : ℝ) ≤ x := by positivity

theorem pos_norm {E : Type} [NormedAddCommGroup E] (x : E) : 0 ≤ ‖x‖ := by positivity

theorem pos_norm_ne {E : Type} [NormedAddCommGroup E] (x : E) (h : x ≠ 0) : 0 < ‖x‖ := by positivity

theorem pos_dist {X : Type} [MetricSpace X] (x y : X) : 0 ≤ dist x y := by positivity

theorem pos_sum (s : Finset ℕ) (f : ℕ → ℝ) : 0 ≤ s.sum fun i => f i ^ 2 := by positivity

theorem pos_prod (s : Finset ℕ) : 0 < s.prod fun i => ((i : ℝ) + 1) := by positivity

theorem pos_card (s : Finset ℕ) (h : s.Nonempty) : 0 < s.card := by positivity

theorem pos_field {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a b : K) (h : 0 < a) :
    0 < a * (b ^ 2 + 1) := by positivity

theorem pos_fails (x : ℝ) (h : 0 < x) : 0 < x ∨ x = 1 := by
  first
    | positivity
    | exact Or.inl h

end MTac
