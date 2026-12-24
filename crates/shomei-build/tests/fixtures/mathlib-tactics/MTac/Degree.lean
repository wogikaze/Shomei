import Mathlib.Tactic.ComputeDegree

/-! `compute_degree` and `monicity`. -/

open Polynomial

namespace MTac.Degree

section Semiring
variable {R : Type*} [Semiring R]

theorem deg1 : natDegree (X + 1 : R[X]) ≤ 1 := by compute_degree
theorem deg2 (a : R) : natDegree (C a * X ^ 3 + X) ≤ 3 := by compute_degree!
theorem deg3 (a b : R) : degree (C a * X + C b) ≤ 1 := by compute_degree!
theorem deg4 (f : R[X]) (h : natDegree f ≤ 4) : natDegree (f + X ^ 2) ≤ 4 := by
  compute_degree
  exact max_le h (by norm_num)
theorem deg5 [Nontrivial R] : natDegree (X ^ 4 + X + 7 : R[X]) = 4 := by compute_degree!
theorem deg6 (a : R) (ha : a ≠ 0) : natDegree (C a * X ^ 2 + X) = 2 := by
  compute_degree
  simpa using ha
theorem deg7 (a : R) (ha : a ≠ 0) : natDegree (monomial 5 a + X) = 5 := by compute_degree!
theorem deg8 [Nontrivial R] : degree (X ^ 2 + 1 : R[X]) = 2 := by compute_degree!
theorem deg9 (n : ℕ) : natDegree (X ^ n : R[X]) ≤ n := by compute_degree!
theorem deg10 : natDegree (X ^ 2 + X : R[X]) < 3 := by compute_degree!
theorem deg11 (a : R) : (C a * X ^ 2 + X : R[X]).coeff 2 = a := by compute_degree!
theorem deg12 (h : natDegree (X ^ 3 : R[X]) ≤ 2) : natDegree (X ^ 3 : R[X]) ≤ 2 := by
  first
    | (compute_degree!; done)
    | exact h
theorem deg13 (h : natDegree (X ^ 3 + X : R[X]) = 2) : natDegree (X ^ 3 + X : R[X]) = 2 := by
  first
    | compute_degree!
    | exact h
theorem deg14 : Monic (X ^ 3 + X + 1 : R[X]) := by monicity!
theorem deg15 : Monic (X + 5 : R[X]) := by monicity <;> norm_num
theorem deg16 (n : ℕ) : natDegree ((n : R[X]) * X) ≤ 1 := by compute_degree!
theorem deg17 : natDegree (0 : R[X]) ≤ 3 := by compute_degree!
theorem deg18 (p : Prop) (hp : p) : p := by
  first
    | compute_degree
    | exact hp
theorem deg19 (m n : ℕ) (h : m = n) : m = n := by
  try compute_degree
  exact h
end Semiring

section Ring
variable {R : Type*} [Ring R]

theorem deg20 : natDegree (X ^ 2 - X : R[X]) ≤ 2 := by compute_degree!
theorem deg21 [Nontrivial R] : natDegree (-X ^ 3 + X - 1 : R[X]) = 3 := by
  compute_degree
  all_goals norm_num
theorem deg22 (n : ℤ) : degree ((n : R[X]) - X) ≤ 1 := by compute_degree!
theorem deg23 (a : R) : natDegree (a • X ^ 2 - C a) ≤ 2 := by compute_degree!
theorem deg24 : Monic (X ^ 2 - X : R[X]) := by monicity!
theorem deg25 [Nontrivial R] : natDegree ((X - 1) * (X ^ 2 + 3) : R[X]) = 3 := by compute_degree!
theorem deg26 : natDegree ((X + 1) ^ 3 - X : R[X]) ≤ 5 := by
  compute_degree
  norm_num
end Ring

theorem deg27 : natDegree (3 * X ^ 2 + 5 : ℤ[X]) = 2 := by compute_degree!
theorem deg28 : (3 * X ^ 2 + 5 : ℤ[X]).coeff 2 = 3 := by compute_degree!
theorem deg29 (a b : ℤ) (f : ℤ[X]) (h : natDegree f = 3) (hf : f.coeff 3 = a) (hb : a ≠ 0) : natDegree (f + C b) = 3 := by
  compute_degree
  · rw [hf]
    exact hb
  · exact h
theorem deg30 : (3 * 4 : ℤ) + 1 = 13 := by
  conv_lhs => norm_num

section More
variable {R : Type*} [CommRing R]

theorem deg31 [Nontrivial R] (f : R[X]) (h : degree f ≤ 1) : degree (f + X) < 2 := by
  compute_degree
  exact lt_of_le_of_lt (max_le h le_rfl) (by norm_num)
theorem deg32 (a b c : R) : natDegree (C a * X ^ 2 + C b * X + C c) ≤ 2 := by compute_degree
theorem deg33 (a b c : R) : (C a * X ^ 2 + C b * X + C c).coeff 2 = a := by
  compute_degree
  all_goals norm_num
theorem deg34 (a : R) (h : natDegree (C a * X ^ 2) ≤ 1) : natDegree (C a * X ^ 2) ≤ 1 := by
  try
    compute_degree!
    done
  exact h
theorem deg35 (p q : R[X]) (hp : natDegree p ≤ 2) (hq : natDegree q ≤ 3) : natDegree (p * q) ≤ 5 := by
  compute_degree
  omega
theorem deg36 (n : ℕ) (hn : 1 ≤ n) : natDegree (X ^ n + X : R[X]) ≤ n := by
  compute_degree
  simpa using hn
theorem deg37 : Monic ((X + 1) * (X - 2) : R[X]) := by
  monicity
  all_goals norm_num
theorem deg38 (h : Monic (2 * X : R[X])) : Monic (2 * X : R[X]) := by
  first
    | (monicity!; done)
    | exact h
theorem deg39 (a : ℕ) (h : a = 2) : a + 0 * 3 = 2 * 1 := by
  conv_lhs => norm_num [h]
theorem deg40 (a : ℕ) : a * 1 + 2 * 3 = a + 6 := by
  conv in 2 * 3 => norm_num only
  conv_lhs => norm_num
end More

end MTac.Degree
