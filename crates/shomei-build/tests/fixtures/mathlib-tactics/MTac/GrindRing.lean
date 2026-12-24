import Mathlib.Tactic

/-! The solver of commutative rings of `grind`, and linear arithmetic over modules. -/

namespace MTac.GrindRing

section CommRing
variable {R : Type*} [CommRing R]

theorem ring1 (a b : R) (h : a = b) : a * a - b * b = 0 := by grind
theorem ring2 (a b : R) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by grind
theorem ring3 (x y : R) (h₁ : x ^ 2 = y) (h₂ : y = 3) : x ^ 4 = 9 := by grind
theorem ring4 (a b c : R) (h₁ : a * b = 1) (h₂ : a * c = 1) : b = c := by grind
theorem ring5 (a b c : R) (h : a + b + c = 0) : a ^ 3 + b ^ 3 + c ^ 3 = 3 * a * b * c := by grind
theorem ring6 (x y z : R) (h₁ : x * y = z) (h₂ : y * z = x) (h₃ : z * x = y) : x ^ 2 = y ^ 2 := by grind
theorem ring7 (f : R → R) (a b : R) (h : a = b + 1) : f (a - 1) = f b := by grind
theorem ring8 (f : R → R) (a b : R) (h : a - b = 0) : f a = f b := by grind
theorem ring9 (a b : R) (h : a * b = 0) (h' : a = 1) : b = 0 := by grind
theorem ring10 (a b c d : R) (h₁ : a = b + c) (h₂ : d = b - c) : a * d = b ^ 2 - c ^ 2 := by grind
end CommRing

section Field
variable {K : Type*} [Field K]

theorem field1 (a b : K) (h : a ≠ 0) (h' : a * b = 0) : b = 0 := by grind
theorem field2 (a b : K) (h : a ≠ b) (h' : a ^ 2 = b ^ 2) : a = -b := by grind
theorem field3 (a : K) (h : a ≠ 0) : a * a⁻¹ = 1 := by grind
theorem field4 (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) : a / b * (b / a) = 1 := by grind
theorem field5 (x : ℚ) (h : 2 * x = 1) : x = 1 / 2 := by grind
theorem field6 (x y : ℝ) (h : x + y = 2) (h' : x - y = 0) : x = 1 := by grind
end Field

section Semiring
variable {S : Type*} [CommSemiring S]

theorem semi1 (a b : S) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by grind
theorem semi2 (a b c : S) : a * (b + c) = c * a + b * a := by grind
theorem semi3 (x y : ℕ) (h : x * y = 1) (h' : y = 1) : x = 1 := by grind
end Semiring

section NonComm
variable {R : Type*} [Ring R]

theorem nc1 (a b : R) : (a + b) * (a - b) = a * a - a * b + b * a - b * b := by grind
theorem nc2 (a b c : R) : a * (b + c) = a * b + a * c := by grind
end NonComm

section Linear
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem lin1 (x y : F) (h : x < y) (h' : y < x) : False := by grind
theorem lin2 (x y z : F) (h₁ : x ≤ y) (h₂ : y ≤ z) : x ≤ z := by grind
theorem lin3 (x y : ℝ) (h₁ : 2 * x + y ≤ 4) (h₂ : x - y ≤ 2) (h₃ : 2 < x) : False := by grind
theorem lin4 (x y : ℝ) (h₁ : x ≤ y) (h₂ : y ≤ x) : x = y := by grind
theorem lin5 (x y z : ℚ) (h₁ : x < y) (h₂ : y < z) : x + 1 < z + 1 := by grind
theorem lin6 (x y : ℝ) (h : 0 < x) (h' : 0 < y) : 0 < x + y := by grind
theorem lin7 (x : ℝ) (h : 0 ≤ x) (h' : x ≤ 1 / 2) : x < 1 := by grind
theorem lin8 (x y : ℝ) (h : x ≠ y) (h₁ : x ≤ y) : x < y := by grind
theorem lin9 (x y : ℝ) (h : x * y ≤ 1) (h' : 2 < x * y) : False := by grind
theorem lin10 (a b : ℝ) (h : a / 2 + b / 3 ≤ 1) (h₁ : 2 ≤ a) (h₂ : 0 < b) : False := by grind
theorem lin11 (f : ℝ → ℝ) (x y : ℝ) (h₁ : x ≤ y) (h₂ : y ≤ x) : f x = f y := by grind
theorem lin12 (x : ℝ) : max x 0 ≥ 0 := by grind
theorem lin13 (x : ℝ) : |x| ≥ 0 := by grind
end Linear

section Module
variable {M : Type*} [AddCommGroup M]

theorem mod1 (a b c : M) (h : a + b = c) : b = c - a := by grind
theorem mod2 (a b : M) : a + b = b + a := by grind
theorem mod3 (a b c : M) (h : a - b = c) (h' : c = 0) : a = b := by grind
theorem mod4 (a : M) : (2 : ℤ) • a = a + a := by grind
end Module

end MTac.GrindRing
