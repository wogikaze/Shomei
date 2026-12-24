import Mathlib

/-! More small tactics: `injections`, `clear_value`, `constructor!`, `map_tacs`, `apply_fun`, `nontriviality`, `congrm`,
`borelize`, `beta_reduce`, `inhabit`, the casts, `induction'`, and the conv tactics `pattern` and `intro`. -/

namespace MTac.Small2

theorem injections1 {a b c d : Nat} (h : (a, b) = (c, d)) : b = d := by
  injections

theorem injections2 {a b : Nat} (h : some [a] = some [b]) : a = b := by
  injections h₁ h₂

theorem injections3 {a : Nat} (h : some [a] = some []) : False := by
  injections

theorem clear_value1 (n : Nat) : ∃ k, k = n + 1 := by
  let m := n + 1
  have h : m = n + 1 := rfl
  clear_value m
  exact ⟨m, h⟩

theorem clear_value2 (n : Nat) : 0 < n + 1 := by
  let m := n + 1
  clear_value (h : m = n + 1)
  omega

theorem clear_value3 (n : Nat) (p : Nat → Prop) (hp : ∀ k, p k) : p (n + 1) := by
  set m := n + 1
  let k := m
  clear_value *
  exact hp m

theorem constructor_bang {p q : Prop} (hp : p) (hq : q) : p ∧ q := by
  constructor! <;> assumption

theorem constructor_bang_or {p q : Prop} (hp : p) : p ∨ q := by
  constructor!
  exact hp

theorem map_tacs1 {p q r : Prop} (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r := by
  refine ⟨?_, ?_, ?_⟩
  map_tacs [exact hp; exact hq; exact hr]

theorem beta1 (a : Nat) (h : (fun x : Nat => x + 1) a = 2) : a + 1 = 2 := by
  beta_reduce at h
  exact h

theorem beta2 (a : Nat) : (fun x : Nat => x + a) 1 = 1 + a := by
  beta_reduce
  rfl

theorem apply_fun1 {f : ℕ → ℕ} {a b : ℕ} (h : a = b) : f a = f b := by
  apply_fun f at h
  exact h

theorem apply_fun2 {f : ℕ → ℕ} (hf : Function.Injective f) {a b : ℕ} (h : f a = f b) : a = b := by
  apply_fun f
  exact h

theorem apply_fun3 {f : ℕ → ℕ} (hf : Function.Injective f) {a b : ℕ} (h : f a = f b) : a = b := by
  apply_fun f using hf
  exact h

theorem apply_fun4 {f : ℕ → ℕ} (hf : StrictMono f) {a b : ℕ} (h : a < b) : f a < f b := by
  apply_fun f at h using hf
  exact h

theorem apply_fun5 {f : ℕ → ℕ} (hf : Monotone f) {a b : ℕ} (h : a ≤ b) : f a ≤ f b := by
  apply_fun f at h
  · exact h
  · exact hf

theorem apply_fun6 {a b : ℕ} (h : a = b) : a + 1 = b + 1 := by
  apply_fun (· + 1) at h
  exact h

theorem apply_fun7 {f : ℕ → ℕ} (hf : Function.Injective f) {a b : ℕ} (h : a ≠ b) : f a ≠ f b := by
  apply_fun f at h
  · exact h
  · exact hf

theorem apply_fun8 {f : ℕ → ℕ} {a b : ℕ} (h : f a ≠ f b) : a ≠ b := by
  apply_fun f
  exact h

theorem apply_fun9 {α β : Type*} (e : α ≃ β) {a b : α} (h : e a = e b) : a = b := by
  apply_fun e
  exact h

theorem nontriviality1 {R : Type*} [CommRing R] (h : (0 : R) ≠ 1) : (1 : R) ≠ 0 := by
  nontriviality R
  exact one_ne_zero

theorem nontriviality2 {R : Type*} [CommRing R] {a : R} (h : a = 1) : a * a = 1 := by
  nontriviality R
  rw [h, one_mul]

theorem nontriviality3 {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R] {a : R} (h : 0 < a) : 0 < a := by
  nontriviality R
  exact h

theorem congrm1 {f : ℕ → ℕ → ℕ} {a b c d : ℕ} (h : a = b) (h' : c = d) : f a c = f b d := by
  congrm f ?_ ?_
  · exact h
  · exact h'

theorem congrm2 {p q r : Prop} (h : p ↔ q) : (p ∧ r) ↔ (q ∧ r) := by
  congrm ?_ ∧ r
  exact h

theorem congrm3 {a b : ℕ} (h : a = b) : (fun _ : ℕ => ∀ z, a + a = z) = (fun _ => ∀ z, b + a = z) := by
  congrm fun _ => ∀ w, ?_ + a = w
  exact h

theorem borelize1 {α : Type*} [TopologicalSpace α] {s : Set α} (hs : IsOpen s) : @MeasurableSet α (borel α) s := by
  borelize α
  exact hs.measurableSet

theorem borelize2 {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] {s : Set α} (hs : IsOpen s) :
    MeasurableSet s := by
  borelize α
  exact hs.measurableSet

theorem inhabit1 {α : Type*} [Nonempty α] : ∃ _ : α, True := by
  inhabit α
  exact ⟨default, trivial⟩

theorem clear_except1 {a b c : ℕ} (h : a = b) (h' : b = c) : a = b ∧ (b = c → True) := by
  have h'' := h'
  clear * - h
  exact ⟨h, fun _ => trivial⟩

theorem zify1 {a b : ℕ} (h : (a : ℤ) = b) : a = b := by
  zify
  exact h

theorem zify2 {a b c : ℕ} (h : a - b < c) (hab : b ≤ a) : (a : ℤ) - b < c := by
  zify [hab] at h
  exact h

theorem qify1 {a b : ℕ} (h : (a : ℚ) < b) : a < b := by
  qify
  exact h

theorem rify1 {a b : ℕ} (h : (a : ℝ) ≤ b) : a ≤ b := by
  rify
  exact h

theorem rw_mod_cast1 {a b c : ℕ} (h : (a : ℤ) = b) (h' : b = c) : (a : ℤ) = c := by
  rw_mod_cast [h]
  exact h'

theorem induction1 (n : ℕ) : 0 + n = n := by
  induction' n with n ih
  · rfl
  · rw [← Nat.add_assoc, ih]

theorem induction2 (n m : ℕ) (h : m ≤ n) : m ≤ n + 1 := by
  induction' n with n _ generalizing m
  · omega
  · omega

theorem induction3 (l : List ℕ) (h : l.length = l.length) : l ++ [] = l := by
  induction' l with a l ih
  · rfl
  · simp

theorem cases1 {p q : Prop} (h : p ∨ q) : q ∨ p := by
  cases' h with hp hq
  · exact Or.inr hp
  · exact Or.inl hq

theorem cases2 {p q : Prop} (h : p ∧ q) : q ∧ p := by
  cases' h with hp
  exact ⟨by assumption, hp⟩

theorem conv_pattern1 (a b c : ℕ) : a + (b + c) = a + (c + b) := by
  conv =>
    lhs
    pattern b + _
    rw [Nat.add_comm]

theorem conv_pattern2 (a b : ℕ) (h : a = b) : a + a + a = b + a + b := by
  conv in (occs := 1 3) a => all_goals rw [h]

theorem conv_pattern3 (f g : ℕ → ℕ → ℕ) (h : ∀ x y, f x y = g x y) (a b c : ℕ) : f a b + f c a = g a b + g c a := by
  conv in (occs := *) f _ _ => all_goals rw [h]

theorem conv_any (a b : ℕ) (h : a = b) : a + a = b + b := by
  conv =>
    lhs
    congr
    any_goals rw [h]

theorem conv_focus (a b : ℕ) (h : a = b) : a + a = b + b := by
  conv =>
    lhs
    congr
    · rw [h]
    · focus rw [h]

theorem conv_try (a b : ℕ) (h : a = b) : a + 0 = b := by
  conv =>
    lhs
    try rw [Nat.zero_add]
    first | rw [Nat.zero_add] | rw [Nat.add_zero]
    repeat rw [h]

theorem conv_intro (f g : ℕ → ℕ) (h : ∀ x, f x = g x) : (fun x => f x + 1) = fun x => g x + 1 := by
  conv =>
    lhs
    intro x
    rw [h]

end MTac.Small2
