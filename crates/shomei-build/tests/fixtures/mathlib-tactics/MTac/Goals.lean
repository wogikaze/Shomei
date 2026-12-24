import Mathlib.Tactic
import Mathlib.Basic.Real.Basic

/-! `wlog`, `lift`, `nth_rw`, `nth_rewrite`, `false_or_by_contra`, `fail_if_success` and `exacts`. -/

namespace MTac.Goals

theorem wlogLe (f : ℕ → ℕ → ℕ) (hf : ∀ a b, f a b = f b a) (h : ∀ a b, a ≤ b → f a b = 0) (a b : ℕ) : f a b = 0 := by
  wlog hab : a ≤ b
  · rw [hf]
    exact this f hf h b a (by omega)
  · exact h a b hab

theorem wlogGen (a b : ℕ) (p : ℕ → Prop) (hp : p 0) (h : ∀ a b : ℕ, a < b → a ≠ b) (hab : a ≠ b) : b ≠ a := by
  wlog hlt : a < b generalizing a b with H
  · exact fun e => hab e.symm
  · exact (h a b hlt).symm

theorem wlogPush (x y : ℝ) (P : ℝ → ℝ → Prop) (hs : ∀ x y, P x y → P y x) (h : ∀ x y, x ≤ y → P x y) : P x y := by
  wlog! hxy : x ≤ y with H
  · exact hs _ _ (H y x P hs h hxy.le)
  · exact h x y hxy

theorem wlogAnon (x y : ℕ) (h : x = y ∨ x ≠ y) : x = y ∨ y ≠ x := by
  wlog _ : x = y generalizing x y
  · rcases h with h | h
    · exact Or.inl h
    · exact Or.inr h.symm
  · left
    assumption

theorem liftInt (n : ℤ) (hn : 0 ≤ n) (h : n < 5) : n ≤ 4 := by
  lift n to ℕ using hn
  omega

theorem liftGoal (n : ℤ) (h : 3 < n) : 0 < n := by
  lift n to ℕ
  · omega
  · omega

theorem liftWith (n m : ℤ) (h : 0 ≤ n + m) (h' : n + m ≤ 7) : n + m ≤ 9 := by
  lift n + m to ℕ using h with k hk
  omega

theorem liftWithOnly (n m : ℤ) (h : 0 ≤ n + m) (h' : n + m ≤ 7) : n + m ≤ 9 := by
  lift n + m to ℕ using h with k
  omega

theorem liftKeep (n : ℤ) (h : 0 ≤ n) (h' : n ≤ 7) : n ≤ 9 := by
  lift n to ℕ using h with k rfl h
  omega

theorem liftSubtype {α : Type} (p q : α → Prop) (h : ∀ x : { x // p x }, q x) (x : α) (hx : p x) : q x := by
  lift x to { x // p x } using hx
  exact h x

theorem liftFun (f : ℕ → ℤ) (hf : ∀ n, 0 ≤ f n) : 0 ≤ f 3 := by
  lift f to ℕ → ℕ using hf
  positivity

theorem nth (a b : ℕ) (h : a = b) : a + a + a = a + b + a := by
  nth_rw 2 [h]

theorem nthTwo (a b : ℕ) (h : a = b) : a + a + a = b + a + b := by
  nth_rewrite 1 3 [h]
  rfl

theorem nthAt (a b c : ℕ) (h : a = b) (h' : a + a = c) : a + b = c := by
  nth_rewrite 2 [h] at h'
  exact h'

theorem nthComm (a b c : ℕ) : a + b + c = b + a + c := by
  nth_rw 2 [Nat.add_comm]

theorem contra (p : Prop) (h : ¬¬p) : p := by
  false_or_by_contra
  exact h ‹¬p›

theorem contraNot (p q : Prop) (h : p → q) : ¬q → ¬p := by
  false_or_by_contra
  exact ‹¬q› (h ‹p›)

theorem succeeds (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  fail_if_success exact hp
  constructor
  exacts [hp, hq]

end MTac.Goals
