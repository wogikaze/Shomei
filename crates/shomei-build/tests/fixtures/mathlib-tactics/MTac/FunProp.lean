import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FunProp

/-! `fun_prop`. -/

namespace MTac

theorem fun_prop_id : Continuous fun x : ℝ ↦ x := by fun_prop

theorem fun_prop_const (c : ℝ) : Continuous fun _ : ℝ ↦ c := by fun_prop

theorem fun_prop_add : Continuous fun x : ℝ ↦ x + 1 := by fun_prop

theorem fun_prop_poly : Continuous fun x : ℝ ↦ x ^ 3 + 2 * x - x * x := by fun_prop

theorem fun_prop_sin : Continuous fun x : ℝ ↦ x * Real.sin x := by fun_prop

theorem fun_prop_exp : Continuous fun x : ℝ ↦ Real.exp (Real.sin x + x ^ 2) := by fun_prop

theorem fun_prop_pair : Continuous fun p : ℝ × ℝ ↦ (p.2 + p.1, p.1 * Real.cos p.2) := by fun_prop

theorem fun_prop_hyp (f : ℝ → ℝ) (hf : Continuous f) : Continuous fun x ↦ f (x + 1) * f x := by fun_prop

theorem fun_prop_hyp_two (f : ℝ → ℝ → ℝ) (hf : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2) :
    Continuous fun x ↦ f x (x + 1) := by fun_prop

theorem fun_prop_partial (f : ℝ → ℝ → ℝ) (hf : Continuous f) (y : ℝ) : Continuous fun x ↦ f x y := by
  fun_prop

theorem fun_prop_pi : Continuous fun (x : ℝ) (i : Fin 3) ↦ x * i.val := by fun_prop

theorem fun_prop_apply (i : Fin 3) : Continuous fun f : Fin 3 → ℝ ↦ f i + 1 := by fun_prop

theorem fun_prop_comp (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) : Continuous (f ∘ g) := by
  fun_prop

theorem fun_prop_forall (f : ℕ → ℝ → ℝ) (hf : ∀ n, Continuous (f n)) : ∀ n, Continuous fun x ↦ f n x + f (n + 1) x := by
  fun_prop

theorem fun_prop_let (f : ℝ → ℝ) (hf : Continuous f) : Continuous fun x ↦ let y := f x; y + x := by fun_prop

theorem fun_prop_transition (f : ℝ → ℝ) (hf : Continuous f) : Measurable fun x ↦ f x + x := by fun_prop

theorem fun_prop_differentiable : Differentiable ℝ fun x : ℝ ↦ x ^ 2 + Real.exp x := by fun_prop

theorem fun_prop_contDiff : ContDiff ℝ 2 fun x : ℝ ↦ x ^ 2 * Real.cos x := by fun_prop

theorem fun_prop_contDiff_le (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f) : ContDiff ℝ 3 fun x ↦ f x + x := by fun_prop

theorem fun_prop_at (y : ℝ) (hy : y ≠ 0) : ContinuousAt (fun x : ℝ ↦ 1 / x) y := by fun_prop

theorem fun_prop_at_disch (y : ℝ) (hy : 0 < y) : ContinuousAt (fun x : ℝ ↦ x / (x + 1)) y := by
  fun_prop (disch := positivity)

theorem fun_prop_on : ContinuousOn (fun x : ℝ ↦ x⁻¹) {x | x ≠ 0} := by
  fun_prop (disch := intro x hx; exact hx)

theorem fun_prop_measurable (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ f x * g x + f (g x) := by fun_prop

theorem fun_prop_measurable_exp : Measurable fun x : ℝ ↦ Real.exp x := by fun_prop

theorem fun_prop_aemeasurable (μ : MeasureTheory.Measure ℝ) (f : ℝ → ℝ) (hf : AEMeasurable f μ) :
    AEMeasurable (fun x ↦ f x + 1) μ := by fun_prop

theorem fun_prop_clm (f : ℝ →L[ℝ] ℝ) : Continuous fun x ↦ f (x + 1) := by fun_prop

theorem fun_prop_clm_apply (x : ℝ) : Continuous fun f : ℝ →L[ℝ] ℝ ↦ f x := by fun_prop

theorem fun_prop_clm_differentiable (f : ℝ →L[ℝ] ℝ) : Differentiable ℝ fun x ↦ f x * x := by fun_prop

theorem fun_prop_isBoundedLinear (f : ℝ × ℝ →L[ℝ] ℝ) : ContDiff ℝ 1 fun x : ℝ ↦ f (x, x ^ 2) := by fun_prop

def funPropDef (x : ℝ) : ℝ := x + 1

theorem fun_prop_unfold : Continuous fun x ↦ funPropDef x * x := by fun_prop [funPropDef]

theorem fun_prop_fst (f : ℝ × ℝ → ℝ × ℝ) (hf : Continuous f) : Continuous fun p ↦ (f p).1 + (f p).2 := by fun_prop

theorem fun_prop_sum (s : Finset ℕ) (f : ℕ → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by fun_prop

theorem fun_prop_uncurry (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) (y : ℝ) : Continuous fun x ↦ f y x := by
  fun_prop

theorem fun_prop_have (f : ℝ → ℝ) (hf : Continuous f) : ∃ g : ℝ → ℝ, Continuous g := by
  have h : Continuous fun x ↦ f x + 3 * x := by fun_prop
  exact ⟨_, h⟩

theorem fun_prop_fails (f : ℝ → ℝ) (h : Continuous f) : Continuous f := by
  first
    | (have : Continuous fun x ↦ f x / x := by fun_prop
       exact h)
    | exact h

end MTac
