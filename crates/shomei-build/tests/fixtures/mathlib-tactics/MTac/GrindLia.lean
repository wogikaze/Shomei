import Mathlib.Tactic

namespace MTac.GrindLia

/-! The integer solver of `grind` (`lia` alone, or with the others). -/

section Linear
variable (a b c d x y z w : ℤ)

theorem eq_subst (h : x = y + 1) (h' : y = 2 * z) : x - 2 * z = 1 := by lia
theorem eq_coeff (h : 2 * x = 4 * y + 2) : x = 2 * y + 1 := by lia
theorem eq_parity (h : 2 * x = 4 * y + 1) : False := by lia
theorem eq_two (h : 3 * x + 2 * y = 1) (h' : 2 * x + 3 * y = 4) : x = -1 := by lia
theorem le_trans3 (h : x ≤ y) (h' : y < z) : x + 1 ≤ z := by lia
theorem le_antisymm' (h : x ≤ y) (h' : y ≤ x) : x = y := by lia
theorem lt_tight (h : 2 * x < 2 * y + 1) : x ≤ y := by lia
theorem no_int_between (h : 0 < 2 * x) (h' : 2 * x < 2) : False := by lia
theorem ne_split (h : x ≠ y) (h' : x ≤ y) : x < y := by lia
theorem ne_two (h : 0 ≤ x) (h1 : x ≤ 2) (h2 : x ≠ 0) (h3 : x ≠ 1) : x = 2 := by lia
theorem abs_like (h : x = y ∨ x = -y) (h' : 0 < y) : x ≠ 0 := by lia
theorem omega_dark (h : 27 ≤ 11 * x + 13 * y) (h1 : 11 * x + 13 * y ≤ 45) (h2 : -10 ≤ 7 * x - 9 * y)
    (h3 : 7 * x - 9 * y ≤ 4) : False := by lia
theorem cooper_two (h : 5 * x ≤ 7 * y) (h1 : 7 * y ≤ 5 * x + 1) (h2 : 1 ≤ y) (h3 : y ≤ 2) : False := by lia
theorem grind_lin (f : ℤ → ℤ) (h : x ≤ y) (h' : y ≤ x) : f x = f y := by grind
end Linear

section Dvd
variable (a b c x y z : ℤ)

theorem dvd_add' (h : 3 ∣ x) (h' : 3 ∣ y) : 3 ∣ x + y := by lia
theorem dvd_two_six (h : 2 ∣ x) (h' : 3 ∣ x) : 6 ∣ x := by lia
theorem dvd_not (h : ¬ 2 ∣ x) : 2 ∣ x + 1 := by lia
theorem dvd_clash (h : 2 ∣ x) (h' : 2 ∣ x + 1) : False := by lia
theorem dvd_bound (h : 5 ∣ x) (h1 : 0 < x) (h2 : x < 10) : x = 5 := by lia
theorem mod_two : x % 2 = 0 ∨ x % 2 = 1 := by lia
theorem div_mod' : x = 7 * (x / 7) + x % 7 := by lia
theorem div_le (h : 0 ≤ x) : x / 3 ≤ x := by lia
theorem mod_add (h : x % 5 = 3) (h' : y % 5 = 4) : (x + y) % 5 = 2 := by lia
theorem div_neg' (h : x / (-2) = 3) : x ≤ -5 := by lia
theorem dvd_double : 2 ∣ x + x := by lia
theorem consecutive : 2 ∣ x * 1 + x := by grind
end Dvd

section Nat
variable (a b c d i j k m n : ℕ)

theorem nat_sub (h : a ≤ b) : b - a + a = b := by lia
theorem nat_sub_zero (h : a ≤ b) : a - b = 0 := by lia
theorem nat_sub_sub : a - b - c = a - (b + c) := by lia
theorem nat_pos (h : a ≠ 0) : 0 < a := by lia
theorem nat_mod_lt : a % 10 < 10 := by lia
theorem nat_dvd (h : 4 ∣ a) : 2 ∣ a := by lia
theorem nat_not_dvd (h : ¬ 3 ∣ a) (h' : a % 3 ≠ 1) : a % 3 = 2 := by lia
theorem nat_div (h : a / 4 = 2) : 8 ≤ a ∧ a < 12 := by lia
theorem nat_cast (h : (a : ℤ) = b + 1) : a = b + 1 := by lia
theorem nat_toNat (x : ℤ) (h : 0 ≤ x) : (x.toNat : ℤ) = x := by lia
theorem nat_natAbs (x : ℤ) (h : x < 0) : (x.natAbs : ℤ) = -x := by lia
theorem nat_even_odd : a % 2 = 0 ∨ a % 2 = 1 := by lia
theorem nat_binary (h : i < n) : 2 * i + 1 < 2 * n := by lia
theorem nat_grind (f : ℕ → ℕ) (h : i ≤ j) (h' : j < i + 1) : f i = f j := by grind
theorem nat_mbtc (f : ℕ → ℕ) (h : f (i + 1) = 0) (h' : j = i + 1) : f j = 0 := by grind
theorem nat_min (h : a ≤ b) : min a b = a := by grind
end Nat

section Nonlinear
variable (a b c x y z : ℤ) (m n : ℕ)

theorem nl_comm (h : x * y ≤ 3) : y * x < 4 := by grind
theorem nl_expand (h : (x + 1) * y = 5) : x * y + y = 5 := by grind
theorem nl_const (h : x = 2) (h' : y = 3) : x * y = 6 := by lia
theorem nl_scale (h : x = 2) (h' : x * y = 6) : y = 3 := by lia
theorem nl_div (h : y = 2) (h' : x / y = 3) : x < 8 := by lia
theorem nl_mod (h : y = 4) (h' : x % y = 5) : False := by lia
theorem nl_pow (h : m = 3) : (2 : ℤ) ^ m = 8 := by lia
theorem nl_nat (h : m = 2) : m * n = n + n := by lia
theorem nl_congr (ha : 1 ≤ m) : (m - 1 + 1) * n = m * n := by grind
theorem nl_sq (h : x = -3) : x ^ 2 = 9 := by lia
end Nonlinear

section Combined
variable (f : ℤ → ℤ) (g : ℤ → ℤ → ℤ) (x y z : ℤ)

theorem mbtc_two (h : x ≤ y) (h1 : y ≤ x) (h2 : g x y = 1) : g y x = 1 := by grind
theorem mbtc_offset (h : f (x + 1) = 2) (h1 : y - 1 = x) : f y = 2 := by grind
theorem mbtc_cases (h : 0 ≤ x) (h1 : x ≤ 1) (h2 : f 0 = 5) (h3 : f 1 = 5) : f x = 5 := by grind
theorem ite_lia : (if x ≤ y then y else x) ≥ x := by lia
theorem max_lia (h : x ≤ z) (h' : y ≤ z) : max x y ≤ z := by grind
end Combined

section Fin
theorem fin_lt (n : ℕ) (i : Fin n) : i.val < n + 1 := by lia
theorem fin_ne (i : Fin 3) (h : i ≠ 0) (h1 : i ≠ 1) : i = 2 := by lia
theorem fin_le (i j : Fin 5) (h : i < j) : i.val ≤ 3 := by lia
theorem fin_mk (n k : ℕ) (h : k < n) (h' : (⟨k, h⟩ : Fin n).val = 4) : k = 4 := by grind
theorem fin_add (i : Fin 10) (h : i.val < 5) : (i + 3).val = i.val + 3 := by grind
theorem fin_sub (i j : Fin 8) (h : j ≤ i) : (i - j).val = i.val - j.val := by lia
theorem fin_sym (n : ℕ) (i j : Fin n) (h : i ≤ j) (h' : j ≤ i) : i = j := by lia
theorem fin_neq (n : ℕ) (i j : Fin n) (h : i ≠ j) (h' : i ≤ j) : i < j := by lia
theorem fin_fun (n : ℕ) (f : Fin n → ℕ) (i j : Fin n) (h : i.val = j.val) : f i = f j := by grind
theorem fin_lit (i : Fin 4) (h : 2 < i) : i = 3 := by grind
end Fin

section Machine
theorem u8_lt (a : UInt8) : a.toNat < 256 := by lia
theorem u8_le (a b : UInt8) (h : a ≤ b) (h' : b ≤ a) : a = b := by lia
theorem i8_le (a b : Int8) (h : a ≤ b) (h' : b < a) : False := by lia
theorem u8_add (a : UInt8) (h : a < 100) : a + 1 < 200 := by lia
theorem u8_sub (a b : UInt8) (h : b ≤ a) : (a - b).toNat = a.toNat - b.toNat := by lia
theorem u8_wrap (a : UInt8) : a + 255 + 1 = a := by lia
theorem u32_neg (a : UInt32) : -a + a = 0 := by lia
theorem u32_mul (a : UInt32) (h : a < 1000) : (3 * a).toNat = 3 * a.toNat := by lia
theorem u8_neg_mul (a : UInt8) : (-1) * a = -a := by lia
theorem u16_and (a : UInt16) : (a &&& 15).toNat = a.toNat % 16 := by lia
theorem u8_mask (a : UInt8) : (a &&& 12).toNat ≤ 12 := by lia
theorem u8_shift (a : UInt8) : (a >>> 3) < 32 := by lia
theorem u8_div (a : UInt8) : a / 2 < 128 := by lia
theorem i8_pos (a b : Int8) (h : a < b) (h' : b < 10) : a < 9 := by lia
theorem u8_to16 (a : UInt8) : a.toUInt16 < 256 := by lia
end Machine

section BitVec
theorem bv_le (a b : BitVec 8) (h : a ≤ b) (h' : b < a) : False := by lia
theorem bv_add (a b : BitVec 8) (h : a + b = 0) (h' : a < 100) (h1 : b < 100) : a = 0 := by lia
theorem bv_comm (a b : BitVec 16) : a + b = b + a := by grind
theorem bv_lit (a : BitVec 4) (h : a = 5) : a.toNat = 5 := by lia
theorem bv_ne (a : BitVec 2) (h : a ≠ 0) (h1 : a ≠ 1) (h2 : a ≠ 2) : a = 3 := by lia
theorem bv_ofNat (a : BitVec 8) (h : a = 5#8) : a + 1 = 6#8 := by lia
theorem bv_toInt (a : BitVec 8) (h : 0 ≤ a.toInt) : a.toInt ≤ 127 := by lia
theorem bv_append (a b : BitVec 4) : (a ++ b).toNat = a.toNat * 16 + b.toNat := by lia
theorem bv_setWidth (a : BitVec 4) : (a.setWidth 8).toNat = a.toNat := by lia
theorem bv_shl (a : BitVec 8) (h : a < 16) : (a <<< 4).toNat = 16 * a.toNat := by lia
theorem bv_width (w : ℕ) (a b : BitVec w) (h : a ≤ b) (h' : b ≤ a) : a = b := by lia
theorem bv_shift_bv (a : BitVec 8) (h : a >>> 3 = 2) : a >>> (3 : BitVec 8) = 2 := by grind
theorem bv_ground (a : BitVec 8) (h : a = 250 + 7) : a = 1 := by grind
theorem bv_and_mask (a : BitVec 8) : (a &&& 0xF0#8).toNat = a.toNat / 16 * 16 := by lia
theorem fin_ground (f : Fin 5 → ℕ) (h : f (3 + 4) = 1) : f 2 = 1 := by grind
end BitVec

section More
variable (x y z u v : ℤ)
theorem cooper_dvd (h : 3 ∣ 2 * x + y) (h1 : 5 * y ≤ 3 * x) (h2 : 3 * x ≤ 5 * y + 1) (h3 : 0 < y) (h4 : y < 5) : y = 4 := by lia
theorem cooper_wide (h : 4 * x + 6 * y ≤ 7) (h1 : 5 ≤ 4 * x + 6 * y) (h2 : 4 * x + 6 * y ≠ 6) : False := by lia
theorem cooper_right (h2 : 7 * y ≤ 5 * z) (h3 : 5 * z ≤ 7 * y + 2) (h4 : 0 < y) (h5 : y < 4) : y = 2 ∨ y = 3 := by lia
theorem pigeon (h : 6 * x + 9 * y + 15 * z = 7) : False := by lia
theorem eq_three (h : 6 * x + 10 * y + 15 * z = 1) (h1 : x = 1) (h2 : y = 1) : z = -1 := by lia
theorem mod_mod' : x % 12 % 4 = x % 4 := by lia
theorem div_div' : x / 2 / 3 = x / 6 := by lia
theorem mod_neg (h : x % (-3) = 2) : x % 3 = 2 := by lia
theorem iff_lia : x < y ↔ ¬ y ≤ x := by lia
theorem dvd_sub_iff (h : 5 ∣ x - y) : x % 5 = y % 5 := by lia
theorem exists_even (h : ∃ k, x = 2 * k) (h' : ∃ k, x = 2 * k + 1) : False := by grind
end More

section Cooper
theorem cooper_left_dvd (x y : ℤ) (h : 5 * y + 1 ≤ 4 * x) (h1 : 7 * x ≤ 6 * y + 6) (h2 : 0 ≤ y) (h3 : y ≤ 5) : False := by lia
theorem cooper_left_ineq (y x : ℤ) (h : 6 * y - 3 ≤ 4 * x) (h1 : 7 * x ≤ 9 * y - 3) (h2 : 0 ≤ y) (h3 : y ≤ 5) : False := by lia
theorem cooper_dvd_left (x y : ℤ) (h : 7 * y - 3 ≤ 2 * x) (h1 : 3 * x ≤ 5 * y + 1) (h2 : 0 ≤ y) (h3 : y ≤ 5) (h4 : 5 ∣ 4 * x + y + 3) : False := by lia
theorem cooper_dvd_left_tight (x y : ℤ) (h : 8 * y - 2 ≤ 4 * x) (h1 : 7 * x ≤ 8 * y + 3) (h2 : 0 ≤ y) (h3 : y ≤ 2) (h4 : 2 ∣ 1 * x + y + 1) : False := by lia
theorem cooper_dvd_right (x y : ℤ) (h : 3 * y - 5 ≤ 4 * x) (h1 : 7 * x ≤ 8 * y - 3) (h2 : 0 ≤ y) (h3 : y ≤ 3) (h4 : 5 ∣ 1 * x + y + 3) : False := by lia
theorem cooper_dvd_both (x y : ℤ) (h : 2 * y + 4 ≤ 3 * x) (h1 : 7 * x ≤ 9 * y - 5) (h2 : 0 ≤ y) (h3 : y ≤ 5) (h4 : 4 ∣ 3 * x + y - 3) : False := by lia
end Cooper
end MTac.GrindLia
