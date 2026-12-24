import Mathlib.Tactic

/-! Lean's `grind`: congruence closure, propagation, case splits, E-matching. -/

namespace MTac.Grind

variable {α β γ : Type*}

/-! Congruence closure. -/

theorem cc1 (f : α → α) (a b c : α) (h₁ : a = b) (h₂ : b = c) : f a = f c := by grind
theorem cc2 (f : α → α → α) (a b : α) (h : f a b = a) : f (f a b) b = a := by grind
theorem cc3 (f : α → β) (a b : α) (h : f a ≠ f b) : a ≠ b := by grind
theorem cc4 (f : α → α) (a : α) (h₁ : f (f (f a)) = a) (h₂ : f (f (f (f (f a)))) = a) : f a = a := by grind
theorem cc5 (f g : α → β) (a : α) (h : f = g) : f a = g a := by grind
theorem cc6 (p : α → Prop) (a b : α) (h : a = b) (hp : p a) : p b := by grind
theorem cc7 (a b c d : α) (h₁ : a = b) (h₂ : c = d) (h₃ : b = c) : d = a := by grind
theorem cc8 (f : α → β → γ) (a a' : α) (b b' : β) (h₁ : a' = a) (h₂ : b = b') : f a b = f a' b' := by grind

/-! Propagation. -/

theorem prop1 (p q : Prop) (hp : p) (hq : q) : p ∧ q := by grind
theorem prop2 (p q : Prop) (h : p ∧ q) : q ∧ p := by grind
theorem prop3 (p q : Prop) (h : p ∨ q) (hn : ¬p) : q := by grind
theorem prop4 (p q r : Prop) (h₁ : p → q) (h₂ : q → r) : p → r := by grind
theorem prop5 (p q : Prop) (h : p ↔ q) (hp : p) : q := by grind
theorem prop6 (p q : Prop) : ¬(p ∧ q) ↔ (¬p ∨ ¬q) := by grind
theorem prop7 (p q r : Prop) (h : p ∨ q ∨ r) (hp : p → r) (hq : q → r) : r := by grind
theorem prop8 (p q : Prop) (h : (p ∧ q) = False) (hp : p) : ¬q := by grind
theorem prop9 (p q : Prop) (h : p ≠ q) (hp : p) : ¬q := by grind
theorem prop10 (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by grind
theorem prop11 (p q r s : Prop) (h₁ : p ∨ q) (h₂ : p → r) (h₃ : q → s) : r ∨ s := by grind
theorem prop12 (p q : Prop) : (p → q) ↔ (¬p ∨ q) := by grind
theorem prop13 (a b : Bool) (h : (a && b) = true) : a = true ∧ b = true := by grind
theorem prop14 (a b : Bool) (h : (a || b) = false) : a = false := by grind
theorem prop15 (a b : Bool) (h : a = !b) (hb : b = true) : a = false := by grind

/-! `ite`, `match`. -/

theorem ite1 (p : Prop) [Decidable p] (a b : α) (h : p) : (if p then a else b) = a := by grind
theorem ite2 (p : Prop) [Decidable p] (a : α) : (if p then a else a) = a := by grind
theorem ite3 (p : Prop) [Decidable p] (a b c : α) (h₁ : p → a = c) (h₂ : ¬p → b = c) : (if p then a else b) = c := by grind
theorem dite1 (p : Prop) [Decidable p] (f : p → α) (a : α) (h : p) (hf : f h = a) (b : α) : (if h : p then f h else b) = a := by grind

/-! Constructors. -/

theorem ctor1 (a b c d : α) (h : (a, b) = (c, d)) : a = c ∧ b = d := by grind
theorem ctor2 (a b : α) (l m : List α) (h : a :: l = b :: m) : l = m := by grind
theorem ctor3 (a : α) (l : List α) (h : a :: l = []) : False := by grind
theorem ctor4 (o : Option α) (a b : α) (h₁ : o = some a) (h₂ : o = some b) : a = b := by grind
theorem ctor5 (a b : α) (h : some a = some b) : a = b := by grind
theorem ctor6 (x : α × β) (a : α) (b : β) (h : x.1 = a) (h' : x.2 = b) : x = (a, b) := by grind

/-! Existentials and quantifiers. -/

theorem ex1 (p : α → Prop) (h : ∃ x, p x) : ∃ y, p y := by grind
theorem ex2 (p q : α → Prop) (h : ∃ x, p x ∧ q x) : ∃ y, q y := by grind
theorem all1 (p : α → Prop) (h : ∀ x, p x) (a : α) : p a := by grind
theorem all2 (p q : α → Prop) (h : ∀ x, p x → q x) (a : α) (ha : p a) : q a := by grind
theorem all3 (f : α → α) (h : ∀ x, f (f x) = f x) (a : α) : f (f (f a)) = f a := by grind
theorem all4 (p : α → Prop) (h : ¬∃ x, p x) (a : α) : ¬p a := by grind
theorem all5 (r : α → α → Prop) (h : ∀ x y z, r x y → r y z → r x z) (a b c d : α) (h₁ : r a b) (h₂ : r b c) (h₃ : r c d) :
    r a d := by grind

/-! The theorems of the attributes, and parameters. -/

theorem thm1 (a : α) (l : List α) : (a :: l).length = l.length + 1 := by grind
theorem thm2 (a b : α) (l : List α) (h : a ∈ l) : a ∈ b :: l := by grind
theorem thm3 (l m : List α) (a : α) (h : a ∈ l) : a ∈ l ++ m := by grind
theorem thm4 (s t : Set α) (h : s ⊆ t) (a : α) (ha : a ∈ s) : a ∈ t := by grind
theorem thm5 (s t : Set α) (a : α) (h : a ∈ s ∩ t) : a ∈ t ∩ s := by grind
theorem thm6 (s t : Finset ℕ) (h : s ⊆ t) (a : ℕ) (ha : a ∈ s) : a ∈ t := by grind
def twice (f : α → α) (a : α) : α := f (f a)
theorem par1 (f : α → α) (a : α) (h : f a = a) : twice f a = a := by grind [twice]
theorem par2 (f : α → α) (a : α) (h : f a = a) : twice f a = a := by grind only [twice]
theorem aux (f : α → α) (a : α) : twice (twice f) a = twice f (twice f a) := rfl
theorem par3 (f g : α → α) (a : α) (hg : g a = twice f (twice f a)) : g a = twice (twice f) a := by grind only [aux]
theorem par4 (f : α → α) (a b : α) (h : twice (twice f) a = b) : twice f (twice f a) = b := by grind only [= aux]
theorem par5 (f : α → α) (a b : α) (h : twice (twice f) a = b) : twice f (twice f a) = b := by grind only [aux f a]

/-! Cases. -/

inductive Even' : ℕ → Prop
  | zero : Even' 0
  | step (n : ℕ) : Even' n → Even' (n + 2)
theorem cases1 (n : ℕ) (h : Even' n) (h0 : n ≠ 0) : ∃ m, n = m + 2 ∧ Even' m := by grind [Even']
theorem cases2 (o : Option α) (h : o ≠ none) : ∃ a, o = some a := by grind [cases Option]
theorem match1 (o : Option α) (a : α) (h : o = some a) : (match o with | some x => x = a | none => False) := by grind
theorem match2 (n : ℕ) (h : (match n with | 0 => 1 | k + 1 => k) = 5) : n ≠ 0 := by grind

/-! Extensionality. -/

theorem ext1 (f g : α → β) (h : ∀ x, f x = g x) : f = g := by grind
theorem ext2 (s t : Set α) (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by grind
theorem ext3 (s t : Set α) : s ∩ t = t ∩ s := by grind
theorem ext4 (s t u : Set α) : s ∩ (t ∪ u) = (s ∩ t) ∪ (s ∩ u) := by grind

end MTac.Grind
