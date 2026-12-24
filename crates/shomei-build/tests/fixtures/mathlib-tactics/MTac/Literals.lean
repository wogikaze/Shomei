import Mathlib.Tactic
import Mathlib.Data.Fin.VecNotation

/-! Lean's own simprocs on the literals of `Fin`, `BitVec` and `String`, and `List.reduceReplicate`. -/

namespace MTac.Literals

/-! `Fin`. -/

theorem fin_succ (p : Fin 5 → Prop) (h : p 3) : p (Fin.succ (2 : Fin 4)) := by simp; exact h
theorem fin_rev (p : Fin 5 → Prop) (h : p 3) : p (Fin.rev (1 : Fin 5)) := by simp; exact h
theorem fin_last (p : Fin 5 → Prop) (h : p 4) : p (Fin.last 4) := by simp; exact h
theorem fin_arith (p : Fin 7 → Prop) (h : p 6) : p ((5 + 4) * 3 : Fin 7) := by simp; exact h
theorem fin_sub (p : Fin 7 → Prop) (h : p 5) : p (2 - 4 : Fin 7) := by simp only [Fin.reduceSub]; exact h
theorem fin_div_mod (p : Fin 9 → Fin 9 → Prop) (h : p 2 1) : p (7 / 3) (7 % 3) := by
  simp only [Fin.reduceDiv, Fin.reduceMod]; exact h
theorem fin_div_zero (p : Fin 9 → Fin 9 → Prop) (h : p 0 7) : p (7 / 0) (7 % 0) := by
  simp only [Fin.reduceDiv, Fin.reduceMod]; exact h
theorem fin_pow (p : Fin 9 → Prop) (h : p 5) : p (2 ^ 5) := by simp only [Fin.reducePow]; exact h
theorem fin_bits (p : Fin 9 → Fin 9 → Fin 9 → Prop) (h : p 4 7 3) : p (6 &&& 5) (6 ||| 5) (6 ^^^ 5) := by
  simp only [Fin.reduceAnd, Fin.reduceOr, Fin.reduceXor]; exact h
theorem fin_shift (p : Fin 9 → Fin 9 → Prop) (h : p 3 1) : p ((3 : Fin 9) <<< (2 : Fin 9)) ((7 : Fin 9) >>> (2 : Fin 9)) := by
  simp only [Fin.reduceShiftLeft, Fin.reduceShiftRight]; exact h
theorem fin_lt (q : Prop) (h : (2 : Fin 5) < 3 → q) : q := by simp at h; exact h
theorem fin_le (q : Prop) : (4 : Fin 5) ≤ 3 → q := by simp
theorem fin_eq (q : Prop) : (4 : Fin 5) = 3 → q := by simp
theorem fin_ne (q : Prop) (h : (4 : Fin 5) ≠ 3 → q) : q := by simp at h; exact h
theorem fin_beq (b : Bool) (h : b = false) : ((4 : Fin 5) == 3) = b := by simp; exact h
theorem fin_mk (p : Fin 5 → Prop) (h : p 3) : p ⟨3, by decide⟩ := by simp; exact h
theorem fin_mk_expr (p : Fin (4 + 1) → Prop) (h : p 3) : p ⟨3, by decide⟩ := by simp only [Fin.reduceFinMk]; exact h
theorem fin_ofNat (p : Fin 5 → Prop) (h : p 2) : p (Fin.ofNat 5 7) := by simp only [Fin.reduceOfNat]; exact h
theorem fin_castSucc (p : Fin 5 → Prop) (h : p 2) : p (Fin.castSucc (2 : Fin 4)) := by simp; exact h
theorem fin_castAdd (p : Fin 6 → Prop) (h : p 2) : p (Fin.castAdd 2 (2 : Fin 4)) := by simp only [Fin.reduceCastAdd]; exact h
theorem fin_addNat (p : Fin 6 → Prop) (h : p 4) : p (Fin.addNat (2 : Fin 4) 2) := by simp only [Fin.reduceAddNat]; exact h
theorem fin_natAdd (p : Fin 6 → Prop) (h : p 4) : p (Fin.natAdd 2 (2 : Fin 4)) := by simp only [Fin.reduceNatAdd]; exact h
theorem fin_castLT (p : Fin 3 → Prop) (h : p 2) : p (Fin.castLT (2 : Fin 4) (by decide)) := by
  simp only [Fin.reduceCastLT]; exact h
theorem fin_castLE (p : Fin 7 → Prop) (h : p 2) : p (Fin.castLE (by decide) (2 : Fin 4)) := by
  simp only [Fin.reduceCastLE]; exact h
theorem fin_subNat (p : Fin 3 → Prop) (h : p 1) : p (Fin.subNat 2 (3 : Fin 5) (by decide)) := by
  simp only [Fin.reduceSubNat]; exact h
theorem fin_pred (p : Fin 4 → Prop) (h : p 2) : p (Fin.pred (3 : Fin 5) (by decide)) := by
  simp only [Fin.reducePred]; exact h
theorem fin_not_literal (p : Fin 5 → Prop) (i : Fin 5) (h : p (i + 1)) : p (i + (0 + 1)) := by simp; exact h
theorem fin_value (p : Fin 5 → Prop) (h : p 2) : p 7 := by simp only [Fin.isValue]; exact h
theorem fin_sum (f : Fin 3 → ℕ) : ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by simp [Fin.sum_univ_succ]; ring
theorem vec_at (a b c : ℕ) : ![a, b, c] 2 + ![a, b, c] (1 + 1) = 2 * c := by simp; ring

/-! `BitVec`. -/

theorem bv_arith (p : BitVec 4 → Prop) (h : p 1#4) : p ((5#4 + 6#4) * 3#4) := by simp; exact h
theorem bv_sub_neg (p : BitVec 4 → BitVec 4 → Prop) (h : p 15#4 11#4) : p (5#4 - 6#4) (-5#4) := by simp; exact h
theorem bv_logic (p : BitVec 4 → BitVec 4 → BitVec 4 → BitVec 4 → Prop) (h : p 4#4 7#4 3#4 9#4) :
    p (6#4 &&& 5#4) (6#4 ||| 5#4) (6#4 ^^^ 5#4) (~~~6#4) := by simp; exact h
theorem bv_div (p : BitVec 4 → BitVec 4 → BitVec 4 → Prop) (h : p 4#4 1#4 0#4) : p (13#4 / 3#4) (13#4 % 3#4) (13#4 / 0#4) := by
  simp only [BitVec.reduceDiv, BitVec.reduceMod]; exact h
theorem bv_signed (p : BitVec 4 → BitVec 4 → BitVec 4 → BitVec 4 → BitVec 4 → Prop) (h : p 15#4 0#4 0#4 15#4 1#4) :
    p (BitVec.sdiv 13#4 3#4) (BitVec.srem 13#4 3#4) (BitVec.smod 13#4 3#4) (BitVec.smtUDiv 13#4 0#4) (BitVec.smtSDiv 13#4 0#4) := by
  simp only [BitVec.reduceSDiv, BitVec.reduceSRem, BitVec.reduceSMod, BitVec.reduceSMTUDiv, BitVec.reduceSMTSDiv]; exact h
theorem bv_smod (p : BitVec 4 → BitVec 4 → BitVec 4 → Prop) (h : p 15#4 1#4 14#4) :
    p (BitVec.smod 5#4 13#4) (BitVec.smod 11#4 3#4) (BitVec.smod 11#4 13#4) := by
  simp only [BitVec.reduceSMod]; exact h
theorem bv_udiv (p : BitVec 4 → BitVec 4 → Prop) (h : p 4#4 1#4) : p (BitVec.udiv 13#4 3#4) (BitVec.umod 13#4 3#4) := by simp; exact h
theorem bv_abs (p : BitVec 4 → BitVec 4 → BitVec 4 → Prop) (h : p 3#4 1#4 3#4) :
    p (BitVec.abs 13#4) (BitVec.clz 5#4) (BitVec.cpop 13#4) := by
  simp only [BitVec.reduceAbs, BitVec.reduceClz, BitVec.reduceCpop]; exact h
theorem bv_bits (p : Bool → Bool → Bool → Prop) (h : p true false false) :
    p (BitVec.getLsbD 5#4 2) (BitVec.getMsbD 5#4 2) (BitVec.getLsbD 5#4 9) := by simp; exact h
theorem bv_getElem (p : Bool → Prop) (h : p true) : p ((5#4)[2]) := by simp only [BitVec.reduceGetElem]; exact h
theorem bv_shift (p : BitVec 4 → BitVec 4 → BitVec 4 → Prop) (h : p 8#4 3#4 15#4) :
    p (6#4 <<< 2) (13#4 >>> 2) (BitVec.sshiftRight 13#4 2) := by simp; exact h
theorem bv_shift_bv (p : BitVec 4 → BitVec 4 → Prop) (h : p 8#4 3#4) : p (6#4 <<< 2#4) (13#4 >>> 2#4) := by simp; exact h
theorem bv_shift_var (p : BitVec 4 → Prop) (x : BitVec 4) (h : p (x <<< 2)) : p (x <<< 2#4) := by
  simp only [BitVec.reduceHShiftLeft']; exact h
theorem bv_rotate (p : BitVec 5 → BitVec 5 → Prop) (h : p 22#5 20#5) : p (BitVec.rotateLeft 26#5 8) (BitVec.rotateRight 9#5 1) := by
  simp only [BitVec.reduceRotateLeft, BitVec.reduceRotateRight]; exact h
theorem bv_append (p : BitVec 8 → Prop) (h : p 0xAB#8) : p (0xA#4 ++ 0xB#4) := by simp; exact h
theorem bv_toNat (n : Nat) (h : n = 5) : (5#4).toNat = n := by simp; exact h.symm
theorem bv_toInt (p : Int → Int → Prop) (h : p (-3) 5) : p (13#4).toInt (5#4).toInt := by simp; exact h
theorem bv_ofInt (p : BitVec 4 → Prop) (h : p 13#4) : p (BitVec.ofInt 4 (-3)) := by simp; exact h
theorem bv_ofNatClamp (p : BitVec 4 → BitVec 4 → Prop) (h : p 15#4 3#4) : p (BitVec.ofNatClamp 4 33) (BitVec.ofNatClamp 4 3) := by
  simp only [BitVec.reduceOfNatClamp]; exact h
theorem bv_eq (q : Prop) : 4#5 = 3#5 → q := by simp
theorem bv_lt (q : Prop) (h : 2#5 < 3#5 → q) : q := by simp at h; exact h
theorem bv_ult (p : Bool → Bool → Bool → Bool → Prop) (h : p true true false false) :
    p (BitVec.ult 2#4 13#4) (BitVec.ule 2#4 13#4) (BitVec.slt 2#4 13#4) (BitVec.sle 2#4 13#4) := by simp; exact h
theorem bv_widths (p : BitVec 6 → BitVec 6 → BitVec 3 → Prop) (h : p 13#6 61#6 5#3) :
    p (BitVec.setWidth 6 13#4) (BitVec.signExtend 6 13#4) (BitVec.setWidth 3 13#4) := by
  simp only [BitVec.reduceSetWidth, BitVec.reduceSignExtend]; exact h
theorem bv_extract (p : BitVec 3 → BitVec 2 → Prop) (h : p 6#3 2#2) : p (BitVec.extractLsb 3 1 13#4) (BitVec.extractLsb' 1 2 13#4) := by
  simp only [BitVec.reduceExtractLsb, BitVec.reduceExtractLsb']; exact h
theorem bv_replicate (p : BitVec 6 → Prop) (h : p 42#6) : p (BitVec.replicate 3 2#2) := by simp only [BitVec.reduceReplicate]; exact h
theorem bv_allOnes (p : BitVec 6 → Prop) (h : p 63#6) : p (BitVec.allOnes 6) := by simp only [BitVec.reduceAllOnes]; exact h
theorem bv_toFin (p : Fin 16 → Prop) (h : p 13) : p (BitVec.toFin 13#4) := by simp only [BitVec.reduceBitVecToFin]; exact h
theorem bv_ofFin (p : BitVec 4 → Prop) (h : p 13#4) : p (BitVec.ofFin (13 : Fin 16)) := by simp only [BitVec.reduceBitVecOfFin]; exact h
theorem bv_wide (p : BitVec 128 → Prop) (h : p 0#128) : p (0xffffffffffffffffffffffffffffffff#128 + 1#128) := by simp; exact h

/-! `String` and `List`. -/

theorem string_eq (q : Prop) : "abc" = "abd" → q := by simp
theorem string_eq_prefix (q : Prop) : "abc" = "ab" → q := by simp
theorem string_eq_prefix' (q : Prop) : "" = "ab" → q := by simp
theorem string_ne (q : Prop) (h : "abc" ≠ "xbc" → q) : q := by simp at h; exact h
theorem string_ne_self (q : Prop) : "abc" ≠ "abc" → q := by simp only [String.reduceNe]; exact False.elim
theorem string_lt (q : Prop) (h : "abc" < "abd" → q) : q := by simp only [String.reduceLT] at h; exact h trivial
theorem string_if (x y : ℕ) (h : x = y) : (if "left" = "right" then 1 else x) = y := by simp; exact h
theorem list_replicate (p : List ℕ → Prop) (a : ℕ) (h : p [a, a, a]) : p (List.replicate 3 a) := by simp; exact h

end MTac.Literals
