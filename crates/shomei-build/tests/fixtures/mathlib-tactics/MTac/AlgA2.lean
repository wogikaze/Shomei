import Mathlib.Tactic
import Mathlib.Data.EReal.Inv
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.RingTheory.Radical.NatInt

/-! Further `positivity` and `norm_num` extensions. -/

namespace AlgA2

open scoped NNReal ENNReal BigOperators

theorem pos_sinh_1 (x : ℝ) (hx : 0 < x) : 0 < Real.sinh x := by positivity
theorem pos_sinh_2 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by positivity
theorem pos_sinh_3 (x : ℝ) (hx : x ≠ 0) : Real.sinh x ≠ 0 := by positivity
theorem pos_arctan_1 (x : ℝ) (hx : 0 < x) : 0 < Real.arctan x := by positivity
theorem pos_arctan_2 (x : ℝ) (hx : x ≠ 0) : Real.arctan x ≠ 0 := by positivity
theorem pos_arctan_3 (x : ℝ) (hx : 0 < x) : 0 < Real.sin (Real.arctan x) := by positivity
theorem pos_arctan_4 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Real.sin (Real.arctan x) := by positivity
theorem pos_arctan_5 (x : ℝ) (hx : x ≠ 0) : Real.sin (Real.arctan x) ≠ 0 := by positivity

theorem pos_mersenne_1 (n : ℕ) (hn : 0 < n) : 0 < mersenne n := by positivity
theorem pos_mersenne_2 (n : ℕ) : 0 ≤ mersenne n + 1 := by positivity
theorem pos_nnabs_1 (x : ℝ) (hx : 0 < x) : 0 < Real.nnabs x := by positivity
theorem pos_nnabs_2 (x : ℝ) (hx : x ≠ 0) : 0 < Real.nnabs x := by positivity
theorem pos_sigma_1 (n : ℕ) (hn : 0 < n) : 0 < ArithmeticFunction.sigma 2 n := by positivity
theorem pos_sigma_2 (n : ℕ) : 0 ≤ ArithmeticFunction.sigma 2 n := by positivity
theorem pos_zeta_1 (n : ℕ) (hn : 0 < n) : 0 < ArithmeticFunction.zeta n := by positivity
theorem pos_chebyshev_1 (x : ℝ) : 0 ≤ Chebyshev.psi x := by positivity
theorem pos_chebyshev_2 (x : ℝ) : 0 ≤ Chebyshev.theta x + 1 := by positivity
theorem pos_dfact (n : ℕ) : 0 < Nat.doubleFactorial n := by positivity
theorem pos_multinomial (m : Multiset ℕ) : 0 < m.multinomial := by positivity
theorem pos_dyck (p : DyckWord) (h : p ≠ 0) : 0 < p.firstReturn := by positivity
theorem pos_upper_1 (z : UpperHalfPlane) : 0 < z.im := by positivity
theorem pos_upper_2 (z : UpperHalfPlane) : (z : ℂ) ≠ 0 := by
  first | positivity | exact z.ne_zero
open scoped ComplexOrder in
theorem pos_upper_3 (z : UpperHalfPlane) : (z : ℂ) ≠ 0 := by positivity
theorem pos_szemeredi_1 (ε : ℝ) (l : ℕ) : 0 < SzemerediRegularity.initialBound ε l := by positivity
theorem pos_szemeredi_2 (ε : ℝ) (l : ℕ) : 0 < SzemerediRegularity.bound ε l := by positivity
theorem pos_radical (n : ℕ) : UniqueFactorizationMonoid.radical n ≠ 0 := by positivity
theorem pos_length (s : NonemptyInterval ℚ) : 0 ≤ s.length := by positivity

theorem pos_ereal_1 (x : ℝ) (hx : 0 < x) : 0 < (x : EReal) := by positivity
theorem pos_ereal_2 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ (x : EReal) := by positivity
theorem pos_ereal_3 (x : ℝ) (hx : x ≠ 0) : (x : EReal) ≠ 0 := by positivity
theorem pos_ereal_4 (x : ℝ≥0∞) (hx : x ≠ 0) : 0 < (x : EReal) := by positivity
theorem pos_ereal_5 (x : ℝ≥0∞) : 0 ≤ (x : EReal) := by positivity
theorem pos_ereal_6 (x y : EReal) (hx : 0 < x) (hy : 0 ≤ y) : 0 < x + y := by positivity
theorem pos_ereal_7 (x y : EReal) (hx : 0 ≤ x) (hy : 0 < y) : 0 < x + y := by positivity
theorem pos_ereal_8 (x y : EReal) (hx : 0 < x) (hy : 0 ≤ y) : 0 ≤ x * y := by positivity
theorem pos_ereal_9 (x y : EReal) (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by positivity
theorem pos_ereal_10 (x y : EReal) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x / y := by positivity
theorem pos_ereal_11 (x : EReal) (hx : 0 ≤ x) : 0 ≤ x.toReal := by positivity
theorem pos_ereal_12 (x : EReal) (hx : 0 < x) : 0 < x.toENNReal := by positivity
theorem pos_ereal_13 (x : EReal) (hx : 0 < x) : 0 ≤ x⁻¹ := by positivity

theorem pos_algebraMap (x : ℝ≥0) (hx : 0 < x) : 0 < algebraMap ℝ≥0 ℝ x := by positivity

theorem pos_card_1 (s : Finset ℕ) (hs : s.Nonempty) : 0 < s.card := by positivity
theorem pos_card_2 (n : ℕ) (s : Finset ℕ) : 0 < (insert n s).card := by positivity
theorem pos_card_3 (n : ℕ) : 0 < (Finset.range (n + 1)).card := by positivity
theorem pos_card_4 (s : Finset ℕ) (hs : s.Nonempty) : 0 < (s.image (· + 1)).card := by positivity
theorem pos_card_5 (a b : ℕ) (h : a ≤ b) : 0 < (Finset.Icc a b).card := by positivity
theorem pos_sum_1 (s : Finset ℕ) (hs : s.Nonempty) (f : ℕ → ℝ) (hf : ∀ i, 0 < f i) :
    0 < ∑ i ∈ s, (f i ^ 2 + 1) := by positivity
theorem pos_sum_2 (n : ℕ) : 0 < ∑ i ∈ Finset.range (n + 1), ((i : ℚ) + 1) := by positivity
theorem pos_sum_3 (s : Finset ℕ) : 0 ≤ ∑ i ∈ s, ((i : ℚ) + 1) := by positivity
theorem pos_expect_1 (s : Finset ℕ) (hs : s.Nonempty) :
    0 < Finset.expect s (fun i => (i : ℚ) + 1) := by positivity
theorem pos_expect_2 (s : Finset ℕ) : 0 ≤ Finset.expect s (fun i => (i : ℚ)) := by positivity

theorem nn_log_1 : Nat.log 2 1000 = 9 := by norm_num
theorem nn_log_2 : Nat.log 1 1000 = 0 := by norm_num
theorem nn_log_3 : Nat.log 0 (5 + 6) = 0 := by norm_num
theorem nn_log_4 : Nat.log 10 9 = 0 := by norm_num
theorem nn_log_5 (f : ℕ → ℕ) (h : f 3 = 0) : f (Nat.log 10 1000) = 0 := by
  norm_num
  exact h
theorem nn_log_6 (n : ℕ) (h : Nat.log 2 n = 3) : Nat.log 2 n + 1 = 4 := by norm_num [h]
theorem nn_clog_1 : Nat.clog 2 1000 = 10 := by norm_num
theorem nn_clog_2 : Nat.clog 1 1000 = 0 := by norm_num
theorem nn_clog_3 : Nat.clog 10 1 = 0 := by norm_num
theorem nn_clog_4 : Nat.clog 10 1000 = 3 := by norm_num
theorem nn_fib_1 : Nat.fib 0 + Nat.fib 1 + Nat.fib 2 = 2 := by norm_num
theorem nn_fib_2 : Nat.fib 100 = 354224848179261915075 := by norm_num
theorem nn_fib_3 : Nat.fib 37 = 24157817 := by norm_num
theorem nn_sq_1 : IsSquare (4 : ℚ) := by norm_num
theorem nn_sq_2 : ¬ IsSquare (5 : ℚ) := by norm_num
theorem nn_sq_3 : IsSquare (4 / 9 : ℚ) := by norm_num
theorem nn_sq_4 : ¬ IsSquare (4 / 7 : ℚ) := by norm_num
theorem nn_sq_5 : ¬ IsSquare (5 / 9 : ℚ) := by norm_num
theorem nn_sq_6 : ¬ IsSquare (-4 : ℚ) := by norm_num
theorem nn_sq_7 : ¬ IsSquare (-4 / 9 : ℚ) := by norm_num

end AlgA2
