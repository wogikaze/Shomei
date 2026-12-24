import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Prod

/-! `match_scalars` and `module`. -/

namespace MTac.Module

section Monoid
variable {M R : Type*} [AddCommMonoid M] [CommSemiring R] [Module R M]

theorem mod1 (a b : R) (x : M) : a • x + b • x = (b + a) • x := by module
theorem mod2 (a b : R) (x y : M) : a • (x + y) + b • y = (b + a) • y + a • x := by module
theorem mod3 (x y : M) : x + y + x = 2 • x + y := by module
theorem mod4 (a : R) (x : M) : a • x + 0 = 0 + a • x := by module
theorem mod5 (a b : R) (x : M) : a • b • x = (b * a) • x := by
  match_scalars
  exact mul_comm _ _
theorem mod6 (a b : R) (x y : M) (h : a = 1) (h' : b = 0) : a • x + b • y = x := by
  match_scalars
  · exact h
  · exact h'
theorem mod7 (a : R) (n : ℕ) (x : M) : n • a • x = (a * n) • x := by
  match_scalars
  exact mul_comm _ _
theorem mod8 (x y : M) (h : x + y = y) : x + y = y := by
  first
    | module
    | exact h
theorem mod9 (f : M → M) (a : R) (x : M) : f x + a • f x = (1 + a) • f x := by module
theorem mod10 (a : R) (x y : M) (h : a • x = y) : a • x = y := by
  try module
  exact h
end Monoid

section NonComm
variable {M R : Type*} [AddCommGroup M] [Ring R] [Module R M]

theorem mod11 (a b : R) (x : M) (h : a + b = b + a) : a • x + b • x = (b + a) • x := by
  match_scalars
  exact h
theorem mod12 (a b : R) (x y : M) (h₁ : a * a + b * b = 1) (h₂ : a * -b + b * a = 0) :
    a • (a • x - b • y) + (b • a • y + b • b • x) = x := by
  match_scalars
  · exact h₁
  · exact h₂
theorem mod13 (a : R) (x : M) (h : -(2 : R) * a = a * -(2 : R)) : -(2 : R) • a • x = a • (-2 : ℤ) • x := by
  match_scalars
  simpa using h
theorem mod14 (x y z : M) (n : ℤ) : n • (x - y) + n • z = n • (z + x) - n • y := by module
theorem mod15 (a : R) (x y : M) : x - a • y = -(a • y) + x := by
  match_scalars
  · rfl
  · simp
theorem mod16 (a b : R) (x : M) (h : (a * b) • x = (b * a) • x) : (a * b) • x = (b * a) • x := by
  first
    | module
    | exact h
end NonComm

section Group
variable {M R : Type*} [AddCommGroup M] [CommRing R] [Module R M]

theorem mod17 (a : R) (v w : M) : (1 + a ^ 2) • (v + w) - a • (a • v - w) = v + (1 + a + a ^ 2) • w := by module
theorem mod18 (a b μ ν : R) (x y : M) : (μ - ν) • a • x = (a • μ • x + b • ν • y) - ν • (a • x + b • y) := by module
theorem mod19 (a : R) (n : ℤ) (x y : M) (h : (n : R) = a) : n • x + y - y = a • x := by
  match_scalars
  · simpa using h
  · simp
theorem mod20 (x y : M) : 0 - (x - y) = y - x := by module
theorem mod21 (x y : M) : -(-x) + (y - x) - y = 0 := by module
end Group

section Field
variable {V K : Type*} [AddCommGroup V] [Field K] [CharZero K] [Module K V]

theorem mod22 (x : V) : (2 : K)⁻¹ • x + (3 : K)⁻¹ • x + (6 : K)⁻¹ • x = x := by module
theorem mod23 (a b : K) (h : a ≠ 0) (x y : V) : a • (a⁻¹ • x + b • y) = x + (a * b) • y := by
  match_scalars
  · field_simp
  · ring
theorem mod24 [Module ℚ V] [IsScalarTower ℚ K V] (q : ℚ) (a : K) (x : V) (h : a * (q : K) = 0) : a • q • x = 0 • x := by
  match_scalars
  simpa using h
theorem mod25 (x y : ℝ) : (2 : ℝ) • x + y = y + x + x := by module
end Field

section Algebra
variable {M R S : Type*} [AddCommGroup M] [CommRing R] [CommRing S] [Algebra R S] [Module R M] [Module S M]

theorem mod26 [IsScalarTower R S M] (r : R) (s : S) (x : M) : r • s • x = s • r • x := by module
theorem mod27 [IsScalarTower R S M] (r r' : R) (s : S) (x y : M) (h : algebraMap R S r * s = algebraMap R S r') :
    r • s • x - y = r' • x - y := by
  match_scalars
  · simpa using h
  · rfl
theorem mod28 (r : R) (s : S) (x : M) (h : r • s • x = s • r • x) : r • s • x = s • r • x := by
  first
    | match_scalars
    | exact h
theorem mod29 (p : Prop) (hp : p) : p := by
  first
    | match_scalars
    | exact hp
theorem mod30 [IsScalarTower R S M] (r r' : R) (s : S) (x : M) (h : s * algebraMap R S r = algebraMap R S r') :
    s • r • x = r' • x := by
  match_scalars
  simpa using h
theorem mod31 [IsScalarTower R S M] (r r' : R) (s : S) (x y : M) (h : algebraMap R S r = s) :
    r • x + s • y - r' • y = s • x + s • y - r' • y := by
  match_scalars
  · simpa using h
  · rfl
end Algebra

section Concrete
theorem mod32 (r : ℝ) (s x : ℝ × ℝ) : r • s • x = s • r • x := by
  match_scalars
  exact mul_comm _ _
theorem mod33 {A : Type*} [CommRing A] [Algebra ℝ A] (r : ℝ) (s x : A) (h : algebraMap ℝ A r = s) : r • x = s • x := by
  match_scalars
  simpa using h
theorem mod34 (x y : ℤ) (h : x + x = 3 • x + y) : x + x = 3 • x + y := by
  first
    | module
    | exact h
theorem mod35 {M : Type*} [AddCommMonoid M] (x y : M) (h : x + x = 3 • x) (h' : y = 0) : x + x = 3 • x + y := by
  try
    match_scalars
    fail
  rw [h', add_zero, h]
theorem mod36 {M : Type*} [Add M] (x y : M) (h : x + y = y + x) : x + y = y + x := by
  first
    | match_scalars
    | exact h
theorem mod37 {ι : Type*} (f g : ι → ℝ) (c : ℝ) : c • (f + g) - c • f = c • g := by module
theorem mod38 (x y : ℝ) (a : ℝ) : a • (x * y) + x * y = (1 + a) • (x * y) := by
  match_scalars
  ring
theorem mod39 {M : Type*} [AddCommGroup M] (x : M) : let y := x + x; y = 2 • x := by
  intro y
  first
    | module
    | (show x + x = 2 • x; module)
theorem mod40 {M : Type*} [AddCommMonoid M] (s : ℕ → M) (a : ℕ) : s (a + 1) + s (a + 1) = 2 • s (a + 1) := by
  match_scalars
  rfl
end Concrete

end MTac.Module
