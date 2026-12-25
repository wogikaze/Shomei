import Mathlib

/-! Statements whose display by Shomei is compared with Lean's own (`tests/display_gate.rs`): each `#goal` is a line,
and Lean prints the statement as it shows a goal, on a line. -/

open Lean Elab Command in
elab "#goal " t:term : command => liftTermElabM do
  let e ← Term.elabTermAndSynthesize t (some (mkSort .zero))
  logInfo ((← Meta.ppExpr (← instantiateMVars e)).pretty (width := 1000000))

open MeasureTheory Filter Topology

#goal ∀ a b : ℕ, a + b = b + a
#goal ∀ {p q : Prop}, p ∧ q → q ∧ p
#goal ∀ (ι : Type) (α : Type) (s : ι → Set α), ⋃ i, s i = ⋃ (i) (_ : s i = ∅), s i ∪ ⋃ j ∈ ({i} : Set ι), s j
#goal ∀ (ι : Type) (α : Type) (s : ι → ι → Set α), ⋃ i, ⋃ j, s i j = Set.iUnion fun i => Set.iUnion (s i)
#goal ∀ (f : ℕ → ℝ) (l : Filter ℕ), ∀ᶠ x in l, ∃ y > x, ∃ z, ∃ w, f z = w ∧ y = x
#goal ∀ (f : ℝ → ℝ) (μ : Measure ℝ) (s : Set ℝ), ∫ x, f x ∂μ = (∫ x in s, f x ∂μ) + ∫ x, f x
#goal ∀ (f : ℝ → ℝ) (μ : Measure ℝ) (s : Set ℝ), (∀ᵐ x ∂μ, f x = 1) ∧ ∫ x in (0 : ℝ)..1, f x = (∫ x in s, f x) + 1
#goal ∀ (f : ℝ → ENNReal) (μ : Measure ℝ), ∫⁻ x, f x ∂μ ≤ ∫⁻ x, 2 * f x ∂μ
#goal ∀ s : Finset ℕ, ∑ x ∈ s, (x : ℝ) = ∑ x ∈ s with x < 3, (x : ℝ) + (∑ i : Fin 3, 2) * 3 + ∑ x ∈ s.filter Even, ∏ i < x, (1.5 : ℝ)
#goal {x : ℕ | ∃ y, x = 2 * y} = {1, 2} ∪ (∅ : Set ℕ) ∧ ({x ∈ Finset.range 3 | x < 2}).card = 2
#goal ({x | x < 2} : Finset (Fin 5)).card = 2 ∧ ({x ≠ 1 | x < 2} : Finset (Fin 5)).card = 1
#goal ∀ a b : ℤ, (¬ ∃ x, x = a) → |a - b| ≤ |-a| ∧ a ≠ -1 ∧ ¬ a = b ∧ a ∉ ({b} : Set ℤ)
#goal ∀ (p : ℕ × ℕ) (α : Type) [Group α] (H : Subgroup α) (x : H), p.1 = p.swap.2 ∧ (x : α) = 1 ∧ (fun (x : ℕ) => x + 1) p.1 = (if p.1 = 2 then 1 else 0)
#goal ∀ (f : ℕ →+ ℕ) (g : Fin 2 → ℕ), ⇑f = (fun x => f x) ∧ g = ![1, 2] ∧ [1, 2, 3].length = 3 ∧ #[1].size = 1 ∧ (1, 2, 3).1 = 1 ∧ ∃! x, f x = 0
#goal ∀ (P : ℕ → Prop) (T : ℕ → Type), (∀ n, P n) → (∀ n ≥ 3, P n → ∀ m, P m) → Nonempty (∀ n, T n) → Nonempty (∀ _ : ℕ, ℕ) → ∀ _ : ℕ, True
#goal ∀ (α : Type) (s t : Set α) (f : α → α), Set.MapsTo (fun x => f (f x)) s t ∧ f '' s ⊆ t ∧ (∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y)
#goal ∀ u : ℕ → ℝ, Summable u → ∑' n, u n = ⨆ n, u n ∧ (⨆ n : ℕ, ⨆ _ : n < 3, u n) = ∑ᶠ n, u n ∧ (∑' n, u n) + 1 = tsum u
#goal ∀ (l : List ℕ) (i : ℕ) (h : i < l.length), l[i] = l[i]! ∧ l[i]? = some 1 ∧ {x : ℕ // x < 3} = ((n : ℕ) × Fin n)
#goal ∀ x : ℕ, (∀ x : ℕ, x = 1) ∧ (∀ y : ℕ, ∃ x, x = y) ∧ (∃ x : ℕ, ∃ _ : x < 3, x = 2) ∧ x ∈ Set.Icc 0 1
#goal ∀ f : ℕ → ℕ → ℕ, (fun x (_ : ℕ) => f x 0) = (fun x y => f x y) ∧ ∀ᶠ x in atTop, ∀ᶠ y in atTop, f x y = 0
#goal ∀ (f : ℝ → ℝ) (a : ℝ), Tendsto f (𝓝 a) (𝓝 (f a)) ↔ ContinuousAt f a
#goal ∀ (n : ℕ) (x : ℤ), (n : ℤ) + x = 0 → ((n + 1 : ℕ) : ℤ) ^ 2 ≥ 0 ∧ x⁻¹ ≠ 0 → -x * -1 = x
#goal ∀ (p : Prop) [Decidable p] (a b : ℕ), (if h : p then a else b) = a ∨ ¬(p ∧ a = b) ∨ (a = b ↔ b = a)
#goal ∀ (α β : Type) (f : α → β) (s : Set α), Function.Injective f → f ⁻¹' (f '' s) = s
#goal ∀ (s : Finset ℕ) (t : ℕ → Finset ℕ), ∑ i ∈ s, ∑ j ∈ t i, i * j = ∑ x ∈ s.sigma t, x.1 * x.2
#goal ∀ (n : ℕ), ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) / 2 ∧ ∏ i : Fin n, (i : ℕ) = 0
