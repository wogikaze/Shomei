import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Order.Filter.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.TermCongr
import Mathlib.Tactic.Coe

/-! The notations whose macros and elaborators are code, in statements and in proofs. -/

namespace MTac

open Finset Filter

theorem sum_eta (s : Finset ℕ) (f : ℕ → ℕ) : ∑ i ∈ s, f i = Finset.sum s f := rfl

theorem sum_univ_plain (f : Fin 3 → ℕ) : ∑ i, f i = ∑ i : Fin 3, f i := by
  have h : ∑ i, f i = Finset.sum Finset.univ f := rfl
  exact h

theorem prod_lt (n : ℕ) (f : ℕ → ℕ) : ∏ i < n, f i = ∏ i ∈ Iio n, f i := by
  show ∏ i < n, f i = Finset.prod (Finset.Iio n) f
  rfl

theorem sum_le (n : ℕ) (f : ℕ → ℕ) : ∑ i ≤ n, f i = ∑ i ∈ Iic n, f i := by
  exact (rfl : ∑ i ≤ n, f i = Finset.sum (Finset.Iic n) f)

theorem sum_filter_with (s : Finset ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ s with i < 3, f i = ∑ i ∈ s.filter (fun i => i < 3), f i := by
  have : ∑ i ∈ s with i < 3, f i = Finset.sum (s.filter fun i => i < 3) f := rfl
  exact this

theorem sum_dite_with (s : Finset ℕ) (f : ∀ i, i < 3 → ℕ) :
    ∑ i ∈ s with h : i < 3, f i h = ∑ i ∈ s, if h : i < 3 then f i h else 0 := by
  show (∑ i ∈ s with h : i < 3, f i h) = _
  rfl

theorem sum_pairs (s t : Finset ℕ) (f : ℕ → ℕ → ℕ) :
    ∑ (x ∈ s) (y ∈ t), f x y = ∑ p ∈ s ×ˢ t, f p.1 p.2 := by
  have h : ∑ (x ∈ s) (y ∈ t), f x y = ∑ ⟨x, y⟩ ∈ s ×ˢ t, f x y := rfl
  exact h

theorem sum_ne (f : Fin 4 → ℕ) : ∑ i ≠ 2, f i = ∑ i ∈ univ.erase 2, f i := by
  exact (rfl : ∑ i ≠ 2, f i = _)

theorem sum_congr_term (s : Finset ℕ) (f g : ℕ → ℕ) (h : ∀ x, f x = g x) : ∑ i ∈ s, f i = ∑ i ∈ s, g i := by
  have key : ∀ i ∈ s, f i = g i := fun i _ => h i
  exact Finset.sum_congr rfl key

theorem set_builder (p : ℕ → Prop) (h : p 3) : 3 ∈ {x | p x} := by
  have : (3 : ℕ) ∈ {x | p x} ↔ p 3 := Iff.rfl
  exact this.2 h

theorem set_builder_typed : {x : ℕ | x < 3} = {x : ℕ | x ≤ 2} := by
  have h : ∀ x : ℕ, x ∈ {y : ℕ | y < 3} ↔ x ∈ {y : ℕ | y ≤ 2} := fun x => Nat.lt_succ_iff
  exact Set.ext h

theorem set_builder_mem (s : Set ℕ) (h : 2 ∈ s) : 2 ∈ {x ∈ s | x < 3} := by
  show 2 ∈ {x ∈ s | x < 3}
  exact ⟨h, by decide⟩

theorem set_builder_lt : 2 ∈ {x < 5 | x ≠ 3} := by
  have h : (2 : ℕ) ∈ {x < 5 | x ≠ 3} := ⟨by decide, by decide⟩
  exact h

theorem finset_builder (s : Finset ℕ) (h : 2 ∈ s) : 2 ∈ {x ∈ s | x < 3} := by
  have key : 2 ∈ {x ∈ s | x < 3} ↔ 2 ∈ s ∧ 2 < 3 := Finset.mem_filter
  exact key.2 ⟨h, by decide⟩

theorem finset_builder_univ : ({x | x < 2} : Finset (Fin 4)).card = 2 := by
  have h : ({x | x < 2} : Finset (Fin 4)) = univ.filter (fun x => x < 2) := rfl
  rw [h]
  rfl

theorem finset_builder_ne : ({x ≠ 1 | x < 2} : Finset (Fin 4)).card = 1 := by
  show ({x ≠ 1 | x < 2} : Finset (Fin 4)).card = 1
  rfl

theorem subset_refl_term (s t : Set ℕ) (h : s ⊆ t) : s ∩ t ⊆ t := by
  have h' : s ∩ t ⊆ s := Set.inter_subset_left
  exact fun x hx => h (h' hx)

theorem ssubset_term (s t : Set ℕ) (h : s ⊂ t) : s ⊆ t := by
  have : s ⊆ t ∧ ¬ t ⊆ s := h
  exact this.1

theorem union_finset (s t : Finset ℕ) : s ⊆ s ∪ t := by
  have h : s ⊆ s ∪ t := Finset.subset_union_left
  exact h

theorem superset_term (s t : Set ℕ) (h : s ⊇ t) : t ⊆ s := by
  have h' : s ⊇ t := h
  exact h'

theorem forall_subset (s : Set ℕ) (p : Set ℕ → Prop) (h : ∀ t ⊆ s, p t) : p s := by
  have : ∀ t ⊆ s, p t := h
  exact this s (Set.Subset.refl s)

theorem iUnion_binders (f : ℕ → Set ℕ) (h : 3 ∈ f 2) : 3 ∈ ⋃ i, f i := by
  have : ∃ i, 3 ∈ f i := ⟨2, h⟩
  exact Set.mem_iUnion.2 this

theorem iInter_binders (f : ℕ → Set ℕ) (h : ∀ i, 3 ∈ f i) : 3 ∈ ⋂ i, f i := by
  show 3 ∈ ⋂ i, f i
  exact Set.mem_iInter.2 h

theorem iUnion_mem (f : ℕ → Set ℕ) (s : Set ℕ) (h : 3 ∈ f 2) (h' : 2 ∈ s) : 3 ∈ ⋃ i ∈ s, f i := by
  have : ∃ i, ∃ _ : i ∈ s, 3 ∈ f i := ⟨2, h', h⟩
  exact Set.mem_iUnion₂.2 this

theorem iSup_two (f : ℕ → ℕ → Prop) (h : f 1 2) : ⨆ (i : ℕ) (j : ℕ), f i j := by
  have : ⨆ (i) (j), f i j := by
    simp only [iSup_Prop_eq]
    exact ⟨1, 2, h⟩
  exact this

theorem eventually_binder (p : ℕ → Prop) (h : ∀ x, p x) : ∀ᶠ x in atTop, p x := by
  have : ∀ᶠ x in atTop, p x := Eventually.of_forall h
  exact this

theorem frequently_binder (p : ℕ → Prop) (h : ∃ᶠ x in atTop, p x) : ¬ ∀ᶠ x in atTop, ¬ p x := by
  have : ∃ᶠ x in atTop, p x := h
  exact this

theorem eventuallyEq_term (f g : ℕ → ℕ) (h : ∀ x, f x = g x) : f =ᶠ[atTop] g := by
  have : f =ᶠ[atTop] g := Eventually.of_forall h
  exact this.trans EventuallyEq.rfl

theorem eventuallyLE_term (f g : ℕ → ℕ) (h : ∀ x, f x ≤ g x) : f ≤ᶠ[atTop] g := by
  have : f ≤ᶠ[atTop] g := Eventually.of_forall h
  exact this

theorem matrix_entry : (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℕ) 1 0 = 3 := by
  have h : (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℕ) 1 0 = 3 := rfl
  exact h

theorem congr_quote (f : ℕ → ℕ) (a b : ℕ) (h : a = b) : f a + 1 = f b + 1 := by
  exact congr(f $h + 1)

theorem congr_quote_have (f g : ℕ → ℕ) (h : f = g) : f 2 * 3 = g 2 * 3 := by
  have h' := congr($h 2 * 3)
  exact h'

theorem congr_quote_iff (p q r : Prop) (h : p ↔ q) : (p ∧ r) ↔ (q ∧ r) := by
  exact congr($h ∧ r)

theorem congr_quote_fun (f g : ℕ → ℕ) (h : ∀ x, f x = g x) (s : Finset ℕ) : ∑ x ∈ s, f x = ∑ x ∈ s, g x := by
  exact congr(∑ x ∈ s, $(h x))

theorem congr_quote_pi (p q : ℕ → Prop) (h : ∀ x, p x = q x) : (∀ x, p x) = (∀ x, q x) := by
  exact congr(∀ x, $(h x))

theorem congr_quote_two (a b c d : ℕ) (h : a = b) (h' : c = d) : a + c = b + d := by
  exact congr($h + $h')

theorem coe_fun_quote (a b : ℕ) (h : a = b) : (a : ℤ) = b := by
  exact congr_arg ((↑) : ℕ → ℤ) h

theorem product_mem (s t : Finset ℕ) (h : 1 ∈ s) (h' : 2 ∈ t) : (1, 2) ∈ s ×ˢ t := by
  have : (1, 2) ∈ s ×ˢ t ↔ 1 ∈ s ∧ 2 ∈ t := Finset.mem_product
  exact this.2 ⟨h, h'⟩

end MTac
