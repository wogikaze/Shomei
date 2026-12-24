import Mathlib.Tactic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Small tactics, simprocs and notations of Mathlib: a declaration for each way they are written. -/

namespace MTac.Small

open Finset

/-! `norm_num` of factorials and of sums over a finset. -/

theorem fact5 : Nat.factorial 5 = 120 := by norm_num [Nat.factorial]
theorem fact6 : Nat.factorial 6 = 720 := by norm_num
theorem fact60 : Nat.factorial 60 ≠ 0 := by norm_num
theorem asc : Nat.ascFactorial 3 4 = 360 := by norm_num
theorem desc : Nat.descFactorial 7 3 = 210 := by norm_num
theorem desc0 : Nat.descFactorial 3 5 = 0 := by norm_num
theorem fact_real (x : ℚ) (h : x = 24) : x = (Nat.factorial 4 : ℚ) := by norm_num [h]
theorem sum_range : ∑ i ∈ range 5, i = 10 := by norm_num
theorem sum_range_q : ∑ i ∈ range 4, (i : ℚ) / 2 = 3 := by norm_num
theorem sum_set : ∑ i ∈ ({1, 2, 5} : Finset ℕ), i ^ 2 = 30 := by norm_num
theorem prod_range : ∏ i ∈ range 4, (i + 1) = 24 := by norm_num
theorem prod_neg : ∏ i ∈ range 3, ((i : ℤ) - 5) = -60 := by norm_num
theorem sum_univ : ∑ _i : Fin 3, 2 = 6 := by norm_num
theorem sum_univ_simp (f : Fin 2 → ℕ) (h : f 0 = 1) (h' : f 1 = 4) : ∑ i, f i = 5 := by
  norm_num [h, h']
theorem sum_left (n : ℕ) : ∑ i ∈ range 3, i + n = 3 + n := by
  norm_num
theorem sum_var (n : ℕ) (f : ℕ → ℕ) (h : ∑ i ∈ range n, f i = 2) : ∑ i ∈ range n, f i + 1 = 3 := by
  norm_num [h]

/-! `Matrix.cons_val`. -/

theorem cons0 (a b c : ℕ) : ![a, b, c] 0 = a := by simp
theorem cons2 (a b c : ℕ) : ![a, b, c] 2 = c := by simp
theorem cons_wrap (a b c : ℕ) : ![a, b, c] 4 = b := by simp
theorem cons_neg (a b c : ℕ) : ![a, b, c] (-1) = c := by simp
theorem cons_tail (f : Fin 2 → ℕ) (a b : ℕ) (h : f 1 = b) : Matrix.vecCons a f 2 = b := by
  simp only [Matrix.cons_val]
  exact h
theorem cons_offset {n : ℕ} (f : Fin (n + 2) → ℕ) (a b : ℕ) (h : f 1 = b) : Matrix.vecCons a f 2 = b := by
  simp only [Matrix.cons_val]
  exact h
theorem cons_two (a b c d : ℕ) (h : a + d = 3) : ![![a, b], ![c, d]] 0 0 + ![![a, b], ![c, d]] 1 1 = 3 := by
  simp
  exact h
theorem cons_dsimp (a b : ℕ) (h : b = 1) : ![a, b] 1 = 1 := by
  dsimp
  exact h
theorem cons_sum (a b c : ℕ) (h : a + b + c = 6) : ∑ i, ![a, b, c] i = 6 := by
  simp [Fin.sum_univ_succ]
  omega

/-! `apply … at`. -/

theorem at1 (p q : Prop) (f : p → q) (h : p) : q := by
  apply f at h
  exact h
theorem at2 (a b : ℕ) (h : a < b) : a + 1 ≤ b := by
  apply Nat.succ_le_of_lt at h
  exact h
theorem at3 (p q r : Prop) (f : p → q → r) (h : q) (hp : p) : r := by
  apply f at h
  · exact h
  · exact hp
theorem at4 (a b c : ℕ) (h : a ≤ b) : a + c ≤ b + c := by
  apply Nat.add_le_add_right (k := c) at h
  exact h
theorem at5 (a b : ℕ) (h : a = b) : b = a := by
  apply (Eq.symm : a = b → b = a) at h
  exact h
theorem at6 (s : Set ℕ) (h : (1 : ℕ) ∈ s) : s.Nonempty := by
  apply Set.nonempty_of_mem at h
  exact h

/-! Structure instances with `__ := e`, and fields with binders. -/

structure A where
  a : ℕ
  b : ℕ
structure B extends A where
  c : ℕ
  h : a = a

theorem spread1 (x : A) : ∃ y : B, y.toA = x := by
  exact ⟨{ __ := x, c := 3, h := rfl }, rfl⟩
theorem spread2 (x : A) : ∃ y : A, y.b = x.b := by
  refine ⟨{ __ := x, a := 5 }, ?_⟩
  rfl
theorem spread3 (x : A) (f : ℕ → A) : ∃ y : A, y.a = (f 1).a := by
  let z : A := { __ := f 1, b := 5 }
  exact ⟨z, rfl⟩
def spread4 (x : A) : B where
  __ := x
  c := 1
  h := rfl
theorem spread5 (e : ℕ ≃ ℕ) : ∃ f : ℕ → ℕ, Function.Injective f := by
  let e' : ℕ ↪ ℕ := { __ := e, inj' := e.injective }
  exact ⟨e', e'.injective⟩

theorem field1 : ∃ σ : Fin 3 ≃ Fin 3, σ 0 = 0 := by
  let σ : Fin 3 ≃ Fin 3 :=
  { toFun := ![0, 2, 1]
    invFun := ![0, 2, 1]
    left_inv i := by fin_cases i <;> rfl
    right_inv i := by fin_cases i <;> rfl }
  exact ⟨σ, rfl⟩
theorem field2 (f : ℕ → ℕ) (h : ∀ i, f (f i) = i) : ∃ σ : ℕ ≃ ℕ, σ = σ := by
  exact ⟨{ toFun := f, invFun := f, left_inv i := by exact h i, right_inv i := h i }, rfl⟩
theorem field3 (f : ℕ → ℕ) (h : ∀ i, f (f i) = i) : ∃ σ : ℕ ≃ ℕ, σ = σ := by
  let σ : ℕ ≃ ℕ :=
  { toFun := f
    invFun := f
    left_inv i := by
      have := h i
      exact this
    right_inv i := by exact h i }
  exact ⟨σ, rfl⟩

/-! Statements with a `let`, and with what is left to default instances. -/

theorem let_dep (r : ℝ) : ∀ t : ℝ, let f : ℝ → ℝ := fun z => z + t;
    (h : f 0 = 0) → ∀ z : ℝ, z ≤ 16 * r ^ 2 + z := by
  intro t f h z
  nlinarith [sq_nonneg r]
theorem let_dep2 (r : ℝ) : ∀ t : ℝ, let f : ℝ → ℝ := fun z => z + t;
    (h : f 0 = 0) → ∀ z ∈ Set.Icc 0 (f 1), ‖z‖ * 0 ≤ (16 * r ^ 2 / (r - t) ^ 3 * 0 + 1 / 2) * |r| ^ 2 := by
  intro t f h z hz
  have := sq_nonneg |r|
  linarith
theorem let_nondep : ∃ C : ℝ, C > 0 ∧ ∀ t : ℝ, let f : ℝ → ℝ := fun z => z + t;
    ∀ z : ℝ, f z ≤ f z + t ^ 2 := by
  refine ⟨1, one_pos, ?_⟩
  intro t f z
  have := sq_nonneg t
  linarith
theorem let_one (t : ℝ) : let f : ℝ → ℝ := fun z => z + t; (h : 0 ≤ f 1) → 0 ≤ t ^ 2 * f 1 ^ 2 := by
  intro f _
  positivity
theorem letI_pow (α : Type) (i : Monoid α) (a : α) : (letI := i; a ^ 2) = (letI := i; a * a) := by
  exact pow_two a
theorem haveI_pow (t : ℝ) (p : Prop) (h : p) : (haveI := h; t ^ 2 + 1) = t ^ 2 + 1 := by
  rfl
theorem letI_fun (α : Type) : ∀ i : Monoid α, ∀ a : α, letI := i; ∀ b : α, a ^ 2 * b = a * (a * b) := by
  intro i a b
  rw [pow_two, mul_assoc]

/-! `letI` and `haveI`. -/

theorem letI1 (α : Type) (i : Inhabited α) : ∃ _x : α, True := by
  letI := i
  exact ⟨default, trivial⟩
theorem haveI1 (α : Type) (s : Set α) (h : s.Finite) : Nat.card s = Nat.card s := by
  haveI := h.to_subtype
  rfl
theorem letI2 (α : Type) (h : Nonempty α) : ∃ _x : α, True :=
  letI := Classical.inhabited_of_nonempty h
  ⟨default, trivial⟩
theorem haveI2 (α : Type) (s : Set α) (h : s.Finite) : (Set.univ : Set s).Finite :=
  haveI := h.to_subtype
  Set.finite_univ
theorem letI3 (α : Type) (h : Nonempty α) : ∃ x : α, x = x := by
  refine letI := Classical.inhabited_of_nonempty h; ⟨default, ?_⟩
  rfl

end MTac.Small
