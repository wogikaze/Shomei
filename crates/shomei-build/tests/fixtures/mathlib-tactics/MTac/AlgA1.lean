import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Group.Commutator
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The settings of `ring_nf` and `abel_nf`, `group`, `positivity` with terms (Mathlib). -/

open scoped commutatorElement

namespace MTac

theorem rnf_silent (a b : ℝ) (h : a = b) : a = b := by
  ring_nf (ifUnchanged := .silent)
  exact h

theorem rnf_warning (a b : ℝ) (h : a = b) : a = b := by
  ring_nf (ifUnchanged := .warning) at h
  exact h

theorem rnf_error (a b : ℝ) (h : a = b) : a = b := by
  fail_if_success ring_nf (ifUnchanged := .error)
  exact h

theorem rnf_raw (a b : ℤ) (h : b * 2 + a = 7) : a + 2 * b = 7 := by
  ring_nf (mode := .raw) at h ⊢
  exact h

theorem rnf_sop (a b : ℤ) (f : ℤ → ℤ) (h : f (b * 2 + a) = 7) : f (b + a + b) = 7 := by
  ring_nf (mode := .SOP)
  ring_nf (config := { mode := .SOP, ifUnchanged := .silent }) at h
  exact h

theorem rnf_red (a : ℤ) (h : a + 1 * a = 6) : a + id a = 6 := by
  ring_nf (red := .default)
  ring_nf at h
  exact h

theorem rnf_red_not (a : ℤ) (h : a + id a = 6) : a + id a + 0 = 6 := by
  ring_nf (red := .reducible)
  exact h

theorem rnf_zeta (a : ℤ) (h : a * 2 = 6) : a + a = 6 := by
  let b := a
  have : a + b = 6 := by
    ring_nf +zetaDelta
    exact h
  exact this

theorem rnf_zeta_not (a : ℤ) (h : a * 2 = 6) : a + a = 6 := by
  let b := a
  have : a + b + 0 = 6 := by
    ring_nf -zetaDelta
    show a + a = 6
    ring_nf
    exact h
  exact h ▸ by ring

theorem rnf_contextual (a b : ℤ) : a = b → a + b = b + a := by
  ring_nf +contextual
  exact fun _ => trivial

theorem rnf_bang (a : ℤ) (h : a * 2 = 6) : a + id a = 6 := by
  ring_nf! (ifUnchanged := .silent)
  exact h

theorem r1nf_red (a : ℤ) (f : ℤ → ℤ) : f (a + id a) = f (2 * a) := by
  ring1_nf (red := .default)

theorem anf_red (a b : ℤ) (h : 2 • a + b = 6) : a + (b + id a) = 6 := by
  abel_nf (red := .default)
  exact h

theorem anf_raw (a b : ℤ) (h : a + b + a = 6) : a + (b + a) = 6 := by
  abel_nf (mode := .raw) at h ⊢
  exact h

theorem anf_term (a b : ℤ) (f : ℤ → ℤ) (h : f (2 • a + b) = 6) : f (a + (b + a)) = 6 := by
  abel_nf (mode := .term)
  exact h

theorem anf_zeta (a : ℤ) (h : 2 • a = 6) : a + a = 6 := by
  let b := a
  have : a + b = 6 := by
    abel_nf +zetaDelta
    exact h
  exact this

theorem anf_conv (a b c : ℤ) (h : 2 • a + b = c) : a + (b + a) = c := by
  conv_lhs => abel_nf
  exact h

theorem anf_conv_raw {G : Type*} [AddCommGroup G] (a b c : G) (h : b = c) : a + (b - a) = c := by
  conv =>
    lhs
    abel_nf (red := .instances)
  exact h

theorem abel_conv {G : Type*} [AddCommGroup G] (a b : G) (p : Prop → Prop) (h : p True) : p (a + b = b + a) := by
  conv =>
    arg 1
    abel
  exact h

theorem ring_conv (a b : ℝ) (p : Prop → Prop) (h : p True) : p (a * b = b * a) := by
  conv =>
    arg 1
    ring
  exact h

theorem group_1 {G : Type*} [Group G] (a b c : G) (h : a * b * b⁻¹ * c = 1) : a * c = 1 := by
  group at h
  exact h

theorem group_2 {G : Type*} [Group G] (a b c : G) : (a * b)⁻¹ * (a * c) = b⁻¹ * c := by group

theorem group_3 {G : Type*} [Group G] (a b : G) (n m : ℤ) : a ^ n * a ^ m * b = a ^ (m + n) * b := by group

theorem group_4 {G : Type*} [Group G] (a b : G) (n : ℕ) : (b * a * b⁻¹) * (b * a ^ n * b⁻¹) = b * a ^ (n + 1) * b⁻¹ := by
  group

theorem group_5 {G : Type*} [Group G] (a b : G) (h : ⁅a, b⁆ = 1) : a * b * a⁻¹ * b⁻¹ = 1 := by
  group at h ⊢
  exact h

theorem group_6 {G : Type*} [Group G] (a b : G) (h : a * b * a = 1) : (a * (b * a)) * b * b⁻¹ = 1 := by
  group
  fail_if_success group at h
  exact h

theorem pos_terms_1 (a b : ℝ) (h : a < b) : 0 < 1 / (b - a) := by positivity [sub_pos_of_lt h]

theorem pos_terms_2 (a b c d : ℝ) (hab : 0 < a * b) (hb : 0 ≤ b) (hcd : c < d) : 0 < a ^ c + 1 / (d - c) := by
  positivity [sub_pos_of_lt hcd, pos_of_mul_pos_left hab hb]

theorem pos_terms_3 (x : ℝ) (h : 1 < x) : 0 < Real.log x ^ 3 * x := by
  positivity [Real.log_pos h, zero_lt_one.trans h]

theorem pos_terms_4 (x : ℝ) : 0 ≤ x ^ 2 := by positivity []

end MTac
