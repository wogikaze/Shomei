import Mathlib.Tactic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-! What the proofs of the corpora did otherwise than Lean's. -/

universe u

namespace MTac.StrB2
open Cardinal

theorem grw_card (κ μ : Cardinal) (h₁ : κ ≤ μ) (h₂ : ℵ₀ < κ) : 2 < μ := by
  grw [← h₁, ← h₂, ofNat_lt_aleph0]

theorem mk_fun_le (α β : Type u) :
    #(α → β) ≤ #(Set (α × β)) :=
  mk_le_of_injective Function.graph_injective

theorem mk_power_le_two_power (α β : Type u) :
    #α ^ #β ≤ max ℵ₀ (max (2 ^ #α) (2 ^ #β)) := by
  -- Brutal case analysis - there's got to be a cleaner proof.
  by_cases hα : #α < ℵ₀
  · by_cases hβ : #β < ℵ₀
    · exact (power_lt_aleph0 hα hβ).le.trans (le_max_left _ _)
    · rw [not_lt] at hβ
      rw [lt_aleph0] at hα
      obtain ⟨n, hα'⟩ := hα
      rw [hα']
      by_cases hα'' : n < 2
      · cases n with
        | zero =>
          norm_cast
          rw [zero_power]
          exact zero_le
          exact (aleph0_pos.trans_le hβ).ne'
        | succ n => cases n with
          | zero => simp only [zero_add, Nat.cast_one, one_power, power_one, le_max_iff,
              Nat.one_le_ofNat, true_or, or_true]
          | succ n =>
            rw [Nat.succ_lt_succ_iff, Nat.succ_lt_succ_iff] at hα''
            cases hα''
      · rw [not_lt] at hα''
        rw [nat_power_eq hβ hα'']
        apply le_max_of_le_right
        exact le_max_right _ _
  · rw [not_lt] at hα
    have := mk_fun_le β α
    rw [mk_pi, prod_const, lift_id, lift_id, mk_set, mk_prod, lift_id, lift_id] at this
    apply this.trans
    clear this
    by_cases hβ : #β < ℵ₀
    · by_cases hβ' : #β = 0
      · rw [hβ', zero_mul, power_zero]
        apply le_max_of_le_right
        exact le_max_right _ _
      · rw [mul_eq_right hα (hβ.le.trans hα) hβ']
        apply le_max_of_le_right
        exact le_max_left _ _
    · rw [not_lt] at hβ
      wlog h : #α ≤ #β
      · have := this β α hβ hα (le_of_not_ge h)
        rwa [mul_comm, max_comm (2 ^ #α)]
      · rw [mul_eq_left hβ h (aleph0_pos.trans_le hα).ne']
        apply le_max_of_le_right
        exact le_max_right _ _

theorem spread_of_another (R : Type*) [TopologicalSpace R] (S : Type*) [Add S] [SMul R S] :
    @IsModuleTopology R _ S _ _ (moduleTopology R S) where
  __ := moduleTopology R S
  eq_moduleTopology' := rfl

theorem holes_of_nested (a x y u : ℚ) (hu : u ≠ 0) (h : u ^ 2 * x + a = u ^ 2 * y + a) (k : u ^ 3 * x = u ^ 3 * a) (n : ¬(x = y ∧ x = a)) : False := by
  have hx : x = y := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination h)
  subst hx
  exact n ⟨rfl, mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination k)⟩

end MTac.StrB2
