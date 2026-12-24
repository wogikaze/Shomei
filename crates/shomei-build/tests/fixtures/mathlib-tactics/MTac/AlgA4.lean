import Mathlib.Tactic
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-! Proofs in the manner of the corpora: comparisons of cardinals, bit vectors and integers. -/

namespace AlgA4

open Cardinal

theorem grw_cardinal (κ c : Cardinal) (h₁ : κ ≤ c) (h₂ : ℵ₀ < κ) : (2 : Cardinal) < c := by
  grw [← h₁, ← h₂, ofNat_lt_aleph0]

universe u

theorem mk_power_le_two_power (mk_fun_le : ∀ α β : Type u, #(α → β) ≤ #(Set (α × β))) (α β : Type u) :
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
      · have := this mk_fun_le β α hβ hα (le_of_not_ge h)
        rwa [mul_comm, max_comm (2 ^ #α)]
      · rw [mul_eq_left hβ h (aleph0_pos.trans_le hα).ne']
        apply le_max_of_le_right
        exact le_max_right _ _

end AlgA4

namespace AlgA4.BitVec

open _root_.BitVec

theorem toInt_ofInt_64 {bv : BitVec 64} :
  BitVec.ofInt 64 (BitVec.toInt bv) = bv
:= by
  simp only [BitVec.ofInt, BitVec.toInt, Nat.reducePow, Int.ofNat_eq_natCast, toNat_eq, toNat_ofNatLT]
  generalize hn : BitVec.toNat bv = n
  have heq : (n : Int) % 18446744073709551616 = n := by omega
  split
  · simp only [Int.cast_ofNat_Int, heq, Int.toNat_natCast]
  · simp only [Int.toNat, Int.cast_ofNat_Int, Int.sub_emod_right, heq]

theorem toInt_sdiv_nonneg {bv₁ bv₂ : BitVec 64} (hmsb₁ : bv₁.msb = false) (hmsb₂ : bv₂.msb = false) :
    BitVec.toInt (bv₁.sdiv bv₂) = bv₁.toInt.tdiv bv₂.toInt := by
  have hi₁ : 0 ≤ bv₁.toInt := by
    simp only [BitVec.msb_eq_toInt, decide_eq_false_iff_not, Int.not_lt] at hmsb₁
    exact hmsb₁
  have ⟨n₁, hn₁⟩ := Int.eq_ofNat_of_zero_le hi₁
  have hi₂ : 0 ≤ bv₂.toInt := by
    simp only [BitVec.msb_eq_toInt, decide_eq_false_iff_not, Int.not_lt] at hmsb₂
    exact hmsb₂
  simp only [BitVec.sdiv, hmsb₁, hmsb₂]
  have ⟨n₂, hn₂⟩ := Int.eq_ofNat_of_zero_le hi₂
  simp only [BitVec.udiv_eq, BitVec.toInt_udiv_of_msb hmsb₁, hn₁, hn₂]
  simp only [BitVec.toInt_eq_toNat_of_msb hmsb₁] at hn₁
  simp only [BitVec.toInt_eq_toNat_of_msb hmsb₂] at hn₂
  simp only [hn₁, hn₂, Int.tdiv, Int.ofNat_eq_natCast, Int.natCast_ediv]

end AlgA4.BitVec
