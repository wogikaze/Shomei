import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.CategoryTheory.CancelIso
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-! `generalize_proofs`, `rewrite!` and `rw!`, and conv's `reduce`, `zeta`, `delta`, `dsimp`, `clear`, `norm_cast`, `push`. -/

namespace MTac.StrB1

def nthLe {α : Type*} (l : List α) (n : ℕ) (_h : n < l.length) : α := l[n]

theorem gp_target : nthLe [1, 2] 1 (by simp) = 2 := by
  generalize_proofs h
  rfl

theorem gp_unnamed : nthLe [1, 2] 1 (by simp) = 2 := by
  generalize_proofs
  rfl

theorem gp_hole : nthLe [1, 2] 1 (by simp) = nthLe [2, 3] 0 (by simp) := by
  generalize_proofs _ h
  rfl

theorem gp_choose (p : ℕ → Prop) (h : ∃ n, p n) (q : ∀ n, p n → n = 0) : Classical.choose h = 0 ∨ Classical.choose (Or.resolve_left (Or.inr h : False ∨ _) id) = 1 := by
  generalize_proofs pf
  exact Or.inl (q _ h.choose_spec)

theorem gp_hyp (l : List ℕ) (hl : 3 < l.length) (h : nthLe l 1 (by omega) = nthLe l 2 (by omega)) : nthLe l 2 (by omega) = nthLe l 1 (by omega) := by
  generalize_proofs a b at h
  exact h.symm

theorem gp_star (l : List ℕ) (hl : 3 < l.length) (h : nthLe l 1 (by omega) = nthLe l 2 (by omega)) : nthLe l 2 (by omega) = nthLe l 1 (by omega) := by
  generalize_proofs a b at *
  exact h.symm

theorem gp_both (l : List ℕ) (hl : 3 < l.length) (h : nthLe l 1 (by omega) = nthLe l 2 (by omega)) : nthLe l 2 (by omega) = nthLe l 1 (by omega) := by
  generalize_proofs a b at h ⊢
  exact h.symm

theorem gp_binder (l : List ℕ) : ∀ n, (h : n + 1 < l.length) → nthLe l n (by omega) = nthLe l n (Nat.lt_of_succ_lt h) := by
  generalize_proofs h
  intro n hn
  rfl

theorem gp_no_abstract (l : List ℕ) : ∀ n, (h : n + 1 < l.length) → nthLe l n (by omega) = nthLe l n (Nat.lt_of_succ_lt h) := by
  generalize_proofs -abstract
  intro n hn
  rfl

theorem gp_fun (l : List ℕ) (hl : 0 < l.length) : (fun i : Fin 3 => nthLe l 0 (by omega) + i) = fun i : Fin 3 => nthLe l 0 (id hl) + i := by
  generalize_proofs
  rfl

theorem gp_depth (l : List ℕ) (hl : 5 < l.length) (hd : nthLe [1, 2] 1 (by simp) < l.length) : nthLe l (nthLe [1, 2] 1 (by simp)) hd = nthLe l 2 (by omega) := by
  generalize_proofs h₁ h₂ h₃
  rfl

theorem gp_depth_zero (l : List ℕ) (hl : 5 < l.length) (hd : nthLe [1, 2] 1 (by simp) < l.length) : nthLe l (nthLe [1, 2] 1 (by simp)) hd = nthLe l 2 (by omega) := by
  generalize_proofs (config := { maxDepth := 0 }) h₁ h₂
  rfl

theorem gp_let (l : List ℕ) (hl : 5 < l.length) : (let x := nthLe l 2 (by omega); x + x) = 2 * nthLe l 2 (by omega) := by
  generalize_proofs h
  dsimp only
  omega

theorem gp_let_hyp (l : List ℕ) (hl : 5 < l.length) : ∃ n, n = nthLe l 2 (by omega) := by
  let x := nthLe l 2 (by omega)
  have hx : x = x := rfl
  generalize_proofs h at x hx ⊢
  exact ⟨x, rfl⟩

theorem gp_let_prop (l : List ℕ) (hl : 5 < l.length) : nthLe l 2 (by omega) = nthLe l 2 (by omega) := by
  let h : 2 < l.length := by omega
  generalize_proofs at h
  rfl

theorem gp_structure (a b : Fin 5) (h : a = ⟨3, by norm_num⟩) (hb : b = ⟨3, by norm_num⟩) : a = b := by
  generalize_proofs pf at *
  rw [h, hb]

theorem gp_nothing (a b : ℕ) (h : a = b) : b = a := by
  generalize_proofs
  exact h.symm

theorem rw_proof (n m : ℕ) (h : n = m) (f : (k : ℕ) → 0 < k → ℕ) (hn : 0 < n) (hm : 0 < m) : f n hn = f m hm := by
  rw! [h]
  rfl

theorem rw_proof_symm (n m : ℕ) (h : m = n) (f : (k : ℕ) → 0 < k → ℕ) (hn : 0 < n) (hm : 0 < m) : f n hn = f m hm := by
  rw! [← h]
  rfl

theorem rewrite_proof (n m : ℕ) (h : n = m) (f : (k : ℕ) → 0 < k → ℕ) (hn : 0 < n) (hm : 0 < m) : f n hn = f m hm := by
  rewrite! [h]
  rfl

theorem rw_hyp (n m : ℕ) (h : n = m) (f : (k : ℕ) → 0 < k → ℕ) (hn : 0 < n) (hm : 0 < m) (e : f n hn = 5) : f m hm = 5 := by
  rw! [h] at e
  exact e

theorem rw_plain (a b c : ℕ) (h : a = b) (h' : b = c) : a + a = c + c := by
  rw! [h, h']
  rfl

theorem rw_iff (p q : Prop) (h : p ↔ q) (hq : q) : p ∧ p := by
  rw! [h]
  exact ⟨hq, hq⟩

theorem rw_goal (f : ℕ → ℕ) (h : ∀ n, 0 < n → f n = 0) (n : ℕ) (hn : 0 < n) : f n + 1 = 1 := by
  rw! [h n]
  · rfl
  · exact hn

theorem rw_occs (a b : ℕ) (h : a = b) : a + a = b + a := by
  rw! (occs := [1]) [h]
  rfl

theorem rw_occs_neg (a b : ℕ) (h : a = b) : a + a = b + a := by
  rw! (occs := .neg [2, 3]) [h]
  rfl

theorem rw_under (n m : ℕ) (h : n = m) (f : (k : ℕ) → 0 < k → ℕ → ℕ) (hn : 0 < n) (hm : 0 < m) : (fun x => f n hn x) = fun x => f m hm x := by
  rw! [h]
  rfl

theorem rw_binder (n m : ℕ) (h : n = m) (f : (k : ℕ) → Fin k → ℕ) (g : ∀ x : Fin m, f m x = 0) : ∀ x : Fin n, f n x = 0 := by
  rw! [h]
  exact g

theorem rw_all (n m : ℕ) (h : n = m) (f : (k : ℕ) → Fin k → ℕ) (x : Fin n) : f n x = f m (h ▸ x) := by
  rw! (castMode := .all) [h]
  subst h
  rfl

theorem rewrite_all (n m : ℕ) (h : n = m) (f : (k : ℕ) → Fin k → ℕ) (x : Fin n) : f n x = f m (h ▸ x) := by
  rewrite! (castMode := .all) [h]
  subst h
  rfl

theorem rw_not_allowed (n m : ℕ) (h : n = m) (f : (k : ℕ) → Fin k → ℕ) (x : Fin n) : f n x = f m (h ▸ x) := by
  fail_if_success rw! [h]
  subst h
  rfl

theorem rw_missing (a b c : ℕ) (h : a = b) (hc : c = 0) : c = 0 := by
  fail_if_success rw! [h]
  exact hc

theorem rw_let (n m : ℕ) (h : n = m) (f : (k : ℕ) → 0 < k → ℕ) (hn : 0 < n) (hm : 0 < m) : (let x := n; f x hn) = f m hm := by
  rw! [h]
  rfl

theorem rw_zmod (n m : ℕ) (h : n = m) (a : ZMod n) : ((0 : ZMod n) + 0 = 0) ∧ m = m := by
  rw! [h]
  exact ⟨add_zero _, rfl⟩

theorem rw_conv (n m : ℕ) (h : n = m) (f : (k : ℕ) → 0 < k → ℕ) (hn : 0 < n) (hm : 0 < m) : f n hn = f m hm := by
  conv_lhs => rw! [h]

theorem conv_reduce : (2 + 3 : ℕ) = 5 := by
  conv_lhs => reduce

theorem conv_reduce_fun : (fun x : ℕ => (fun y => y + 0) x) = fun x => x := by
  conv_lhs => reduce

theorem conv_reduce_pair (a b : ℕ) : ((a, b).1, (b, a).1) = (a, b) := by
  conv_lhs => reduce

theorem conv_zeta (a : ℕ) : (let x := a + 1; x + x) = a + 1 + (a + 1) := by
  conv_lhs => zeta

theorem conv_zeta_fun (a : ℕ) : (let f := fun n => n + a; f 1 + f 2) = 1 + a + (2 + a) := by
  conv_lhs => zeta

theorem conv_zeta_local (a : ℕ) : ∃ y, y = a + 1 := by
  let x := a + 1
  refine ⟨x, ?_⟩
  conv_lhs => zeta

def two : ℕ := 2

theorem conv_delta : two + 1 = 3 := by
  conv_lhs => delta two

theorem conv_dsimp (a : ℕ) : (a, two).1 + two = a + 2 := by
  conv_lhs => dsimp only [two]

theorem conv_dsimp_more (a b : ℕ) : (fun x => x + b) a = a + b := by
  conv_lhs => dsimp

theorem conv_clear (a b : ℕ) (h : a = b) (h' : b = a) : a + 0 = a := by
  conv_lhs =>
    clear h h'
    rw [Nat.add_zero]

theorem conv_norm_cast (a b : ℕ) : ((a : ℤ) + b) = ((a + b : ℕ) : ℤ) := by
  conv_lhs => norm_cast

theorem conv_push (p q : Prop) (h : p → ¬q) : ¬(p ∧ q) := by
  conv => push Not
  exact h

theorem conv_push_at (p : ℕ → Prop) (h : ∃ x, ¬p x) : ¬∀ x, p x := by
  conv => push Not
  exact h

theorem move_add_right (a b c d : ℕ) (h : b + c + d + a = 7) : a + b + c + d = 7 := by
  move_add [a]
  exact h

theorem move_add_both (a b c d e : ℕ) (h : c + a + e + d + b = 7) : a + (b + c) + (d + e) = 7 := by
  move_add [← c, d, b]
  exact h

theorem move_add_hole (f : ℕ → ℕ) (a b c : ℕ) (h : f 1 < a + f 2 + f 1) : f 1 < f 1 + a + f 2 := by
  move_add [f _]
  exact h

theorem move_add_twice (a b c : ℤ) (h : b + (c + a) * 2 + a = 0) : a + b + (a + c) * 2 = 0 := by
  move_add [a, a]
  exact h

theorem move_mul_right (C x y : ℝ) (h : x * y * C ^ (1 / 4 : ℝ) = 3) : C ^ (1 / 4 : ℝ) * x * y = 3 := by
  move_mul [C ^ (1 / 4 : ℝ)]
  exact h

theorem move_mul_inside (a b : ℕ → ℕ) (h : (fun n => b n * a n) = b) : (fun n => a n * b n) = b := by
  first
  | move_mul [a _]
    exact h
  | simpa only [mul_comm] using h

theorem move_and (p q r : Prop) (h : q ∧ r ∧ p) : p ∧ q ∧ r := by
  move_oper And [p]
  exact h

theorem move_or (p q r : Prop) (h : r ∨ p ∨ q) : p ∨ q ∨ r := by
  move_oper Or [← r]
  exact h

theorem move_max (a b c : ℕ) (h : max (max b c) a = 1) : max a (max b c) = 1 := by
  move_oper Max.max [a]
  exact h

theorem move_no_change (a b : ℕ) (h : a + b = 1) : a + b = 1 := by
  fail_if_success move_add [b]
  fail_if_success move_add [a * 5]
  exact h

theorem unique_notation (s : Set ℕ) (h : s = {3}) : (∃! x, x = 3) ∧ (∃! x : ℕ, x = 3) ∧ (∃! (x : ℕ), x = 3) ∧ ∃! x ∈ s, x = 3 := by
  have h1 : ∃! x, x = 3 := ⟨3, rfl, fun _ h => h⟩
  refine ⟨h1, h1, h1, ?_⟩
  suffices h2 : ∃! x, x ∈ s ∧ x = 3 from h2
  subst h
  exact ⟨3, ⟨rfl, rfl⟩, fun _ h => h.2⟩

section
open IntermediateField

theorem adjoin_notation {F E : Type*} [Field F] [Field E] [Algebra F E] (a b : E) : a ∈ F⟮a⟯ ∧ a ∈ F⟮a, b⟯ ∧ b ∈ F⟮a, b⟯ := by
  have h : a ∈ F⟮a⟯ := mem_adjoin_simple_self F a
  refine ⟨h, ?_, ?_⟩
  · have h2 : ({a, b} : Set E) ⊆ F⟮a, b⟯ := subset_adjoin F {a, b}
    exact h2 (Or.inl rfl)
  · have h2 : ({a, b} : Set E) ⊆ F⟮a, b⟯ := subset_adjoin F {a, b}
    exact h2 (Or.inr rfl)

end

theorem congr_of_unfolded (a b : ℕ) (h : a ∈ ({b} : Set ℕ)) : a * 2 = b * 2 := by
  have h2 := congr($h * 2)
  exact h2

section
universe v₁ v₂
open CategoryTheory

theorem cancel_iso_pair {C D : Type*} [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) {x y : C} (e : x ≅ y) (f : F.obj x ⟶ F.obj x) (h : f = 𝟙 _) :
    F.map e.hom ≫ F.map e.inv = f := by
  simp
  exact h.symm

theorem cancel_iso_assoc {C : Type*} [Category.{v₁} C] {x y z : C} (f : x ⟶ y) [IsIso f] (k : x ⟶ z) (l : x ⟶ z) (h : k = l) :
    f ≫ inv f ≫ k = l := by
  simp only [cancelIso]
  exact h

theorem cancel_iso_not {C : Type*} [Category.{v₁} C] {x y : C} (f : x ⟶ y) (g : y ⟶ x) (h : f ≫ g = 𝟙 x) : (f ≫ g) ≫ f ≫ g = 𝟙 x := by
  simp
  rw [h, Category.comp_id, h]

end

theorem nested_action (f : ℕ → Option ℕ) (x y : ℕ) (h : f x = some y) : (f x).map (· + 1) = some (y + 1) := by
  have h2 : (do some ((← f x) + 1)) = some (y + 1) := by
    rw [h]
    rfl
  cases h3 : (do some (y, ← f x)) with
  | none => simp [h] at h3
  | some p =>
    rw [h]
    rfl

theorem map_error (e : Except ℕ ℕ) (h : e.mapError (· + 1) = .ok 3) : e = .ok 3 := by
  simp only [Except.mapError] at h
  split at h
  · cases h
  · exact congrArg Except.ok (Except.ok.inj h)

end MTac.StrB1
