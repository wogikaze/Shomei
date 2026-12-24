import Mathlib.Tactic

/-! The solvers of associative operators and of orders of `grind`. -/

namespace MTac.GrindOrder

section Assoc
variable {α : Type*} (op : α → α → α) [Std.Associative op]

theorem ac1 (a b c : α) : op a (op b c) = op (op a b) c := by grind
theorem ac2 (a b c d : α) (h : op a b = c) : op (op d a) b = op d c := by grind
theorem ac3 (a b c d e : α) (h₁ : op a b = d) (h₂ : op b c = e) : op d c = op a e := by grind
theorem ac4 (f : α → α) (a b c : α) (h : op a b = op b a) : f (op a (op b c)) = f (op (op b a) c) := by grind
theorem ac5 (a b c d : α) (h : op b c = d) : op (op a b) (op c a) = op a (op d a) := by grind
theorem ac6 (a b c : α) (h : op (op a b) c ≠ op a (op b c)) : False := by grind
end Assoc

section Comm
variable {α : Type*} (op : α → α → α) [Std.Associative op] [Std.Commutative op]

theorem ac7 (a b c : α) : op a (op b c) = op c (op b a) := by grind
theorem ac8 (a b c d : α) (h : op a b = c) : op b (op d a) = op c d := by grind
theorem ac9 (a b c d e : α) (h₁ : op a b = d) (h₂ : op b c = e) : op c d = op e a := by grind
theorem ac10 (f : α → α) (a b c : α) (h : op a b = op c c) : f (op b (op a c)) = f (op c (op c c)) := by grind
theorem ac11 (a b c x y : α) (h₁ : op a b = x) (h₂ : op a c = y) (h₃ : op x c ≠ op y b) : False := by grind
end Comm

section Idempotent
variable {α : Type*} (op : α → α → α) [Std.Associative op] [Std.IdempotentOp op]

theorem ac12 (a b : α) : op a (op a b) = op a b := by grind
theorem ac13 (a b c : α) (h : op a b = c) : op a c = c := by grind
theorem ac14 (a b c : α) (h : op a b = c) : op c b = c := by grind

variable [Std.Commutative op]
theorem ac15 (a b c : α) (h : op a b = c) : op b c = c := by grind
theorem ac16 (a b c : α) : op a (op b (op a c)) = op c (op b a) := by grind
end Idempotent

section Unit
variable {α : Type*} (op : α → α → α) (u : α) [Std.Associative op] [Std.LawfulIdentity op u]

theorem ac17 (a b : α) : op a (op u b) = op a b := by grind
theorem ac18 (a b c : α) (h : op a b = u) : op (op c a) b = c := by grind
theorem ac19 (a b c : α) (h₁ : op a b = u) (h₂ : op b c = u) : a = c := by grind
end Unit

section Known
theorem ac20 (a b c : List ℕ) : a ++ (b ++ c) = (a ++ b) ++ c := by grind
theorem ac21 {β : Type*} (a b c d : List β) (h : a ++ b = c) : d ++ a ++ b ++ [] = d ++ c := by grind
theorem ac22 {β : Type*} (s t r : Set β) (h : s ∪ t = r) : t ∪ (r ∪ s) = r := by grind
theorem ac23 {β : Type*} (s t r : Set β) (h : s ∩ t = r) : t ∩ r ∩ s = r := by grind
theorem ac24 {β : Type*} [Lattice β] (a b c : β) (h : a ⊔ b = c) : b ⊔ (a ⊔ c) = c := by grind
theorem ac25 {β : Type*} [Lattice β] (a b c : β) : a ⊓ (b ⊓ a) ⊓ c = c ⊓ b ⊓ a := by grind
theorem ac26 {β : Type*} [LinearOrder β] (a b c d : β) (h : max a b = max c d) : max b (max a c) = max d c := by grind -splitIte
theorem ac27 {β : Type*} [LinearOrder β] (a b c : β) (h : min a b = c) : min b (min c a) = c := by grind
theorem ac28 {β : Type*} [SemilatticeSup β] [OrderBot β] (a b : β) (h : a ⊔ b = ⊥) : b ⊔ (⊥ ⊔ a) = ⊥ := by grind
end Known

section Preorder
variable {α : Type*} [Preorder α]

theorem ord1 (a b c : α) (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by grind
theorem ord2 (a b c : α) (h₁ : a < b) (h₂ : b ≤ c) : a < c := by grind
theorem ord3 (a b c d : α) (h₁ : a ≤ b) (h₂ : b < c) (h₃ : c ≤ d) : ¬ d ≤ a := by grind
theorem ord4 (a b c : α) (h₁ : a < b) (h₂ : b < c) (h₃ : c < a) : False := by grind
theorem ord5 (a b c d : α) (h₁ : a ≤ b) (h₂ : b = c) (h₃ : c < d) : a ≤ d := by grind
theorem ord6 (p : Prop) (a b c : α) (h₁ : a ≤ b) (h₂ : b ≤ c) (h : a ≤ c → p) : p := by grind
theorem ord7 (a : α) : ¬ a < a := by grind
end Preorder

section PartialOrder
variable {α : Type*} [PartialOrder α]

theorem ord8 (a b : α) (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b := by grind
theorem ord9 (f : α → α) (a b c : α) (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : c ≤ a) : f a = f c := by grind
theorem ord10 (a b c : α) (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : a ≠ c) (h₄ : c ≤ a) : False := by grind
end PartialOrder

section LinearOrder
variable {α : Type*} [LinearOrder α]

theorem ord11 (a b : α) (h : ¬ a ≤ b) : b < a := by grind
theorem ord12 (a b c : α) (h₁ : ¬ a < b) (h₂ : ¬ b < c) : c ≤ a := by grind
theorem ord13 (a b c d : α) (h₁ : a < b) (h₂ : ¬ c < b) (h₃ : ¬ d ≤ c) : a < d := by grind
theorem ord14 (a b : α) : a ≤ b ∨ b < a := by grind
theorem ord15 (f : α → α) (a b : α) (h₁ : ¬ a < b) (h₂ : ¬ b < a) : f a = f b := by grind
theorem ord16 (a b c : α) (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : ¬ a < c) : a = b := by grind
end LinearOrder

section Offsets
theorem ord17 (a b c : ℤ) (h₁ : a ≤ b + 1) (h₂ : b ≤ c - 3) : a ≤ c := by grind -lia -linarith
theorem ord18 (a b c : ℤ) (h₁ : a < b) (h₂ : b < c) : a + 2 ≤ c := by grind -lia -linarith
theorem ord19 (a b : ℤ) (h₁ : ¬ a ≤ b + 2) (h₂ : a ≤ b + 1) : False := by grind -lia -linarith
theorem ord20 (f : ℤ → ℤ) (a b c : ℤ) (h₁ : a + 1 ≤ b) (h₂ : b ≤ c) (h₃ : c ≤ a + 1) : f c = f (a + 1) := by grind -lia -linarith
theorem ord21 (a b c : ℕ) (h₁ : a + 1 ≤ b) (h₂ : b + 2 ≤ c) : a + 3 ≤ c := by grind -lia -linarith
theorem ord22 (f : ℕ → ℕ) (a b : ℕ) (h₁ : a ≤ b) (h₂ : b ≤ a) : f a = f b := by grind -lia -linarith
theorem ord23 (a b : ℕ) (h₁ : a < b) (h₂ : b < a + 1) : False := by grind -lia -linarith

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
theorem ord24 (a b c : R) (h₁ : a ≤ b + 1) (h₂ : b < c - 3) : a < c := by grind -linarith
theorem ord25 (a b : R) (h₁ : ¬ a ≤ b + 2) (h₂ : a < b) : False := by grind -linarith
theorem ord26 (a b c : R) (h₁ : a * b ≤ c) (h₂ : c ≤ b * a - 1) : False := by grind -linarith
theorem ord27 (a b c : R) (h₁ : a - c ≤ b) (h₂ : b + c ≤ a) (h₃ : a = b + c → False) : False := by grind -linarith
theorem ord28 (f : R → R) (a b : R) (h₁ : a ≤ b + 1) (h₂ : b + 1 ≤ a) : f a = f (b + 1) := by grind -linarith
theorem ord29 (x y : ℝ) (h₁ : x < y) : x < y + 1 := by grind -linarith
end Offsets

section
variable {α : Type*} (op : α → α → α) [Std.Associative op]
theorem ac29 (a b c d e : α) (h : op b c = d) : op (op a b) (op c e) = op a (op d e) := by grind
theorem ac30 (a b c d e : α) (h : op a b = c) : op a (op b (op d e)) = op c (op d e) := by grind
theorem ac31 (a b c d x : α) (h₁ : op a b = c) (h₂ : op a (op b d) = x) : op c d = x := by grind
theorem ac32 (a b c d x : α) (h₁ : op a b = c) (h₂ : op (op d a) b = x) : op d c = x := by grind
theorem ac33 (a b c d e x : α) (h₁ : op a b = c) (h₂ : op d (op a (op b e)) = x) : op d (op c e) = x := by grind
theorem ac34 (a b c d e : α) (h₁ : op a b = op c (op d d)) (h₂ : op c d = e) : op a b = op e d := by grind
theorem ac35 (a b d : α) (h₁ : op a b = d) (h₂ : op b a = d) : op a d = op d a := by grind
end

section
variable {α : Type*} (op : α → α → α) [Std.Associative op] [Std.Commutative op]
theorem ac36 (a b c d x : α) (h₁ : op a b = c) (h₂ : op b (op d a) = x) : op d c = x := by grind
theorem ac37 (a b c d e : α) (h₁ : op a b = op c (op d d)) (h₂ : op d c = e) : op b a = op d e := by grind
end

section
variable {α : Type*} (op : α → α → α) [Std.Associative op] [Std.IdempotentOp op]
theorem ac38 (a b c d : α) (h : op a (op b d) = c) : op a c = op c d := by grind
theorem ac39 (a b c : α) (h : c = op a (op b b)) : op a b = c := by grind
variable [Std.Commutative op]
theorem ac40 (a b c d : α) (h₁ : op a b = c) (h₂ : op a c = d) : c = d := by grind
end

section
variable {α : Type*} (op : α → α → α) (u : α) [Std.Associative op] [Std.Commutative op] [Std.LawfulIdentity op u]
theorem ac41 (a b c : α) (h : op a (op b u) = op u c) : op b a = c := by grind
theorem ac42 (a b c : α) (h₁ : op a b = u) (h₂ : op a c = u) : b = c := by grind
end

section
variable {α : Type*} [LinearOrder α]
theorem ord30 (a b c : α) (h₁ : a ≤ b) (h₂ : ¬ c ≤ b) (h₃ : c ≤ a) : False := by grind
theorem ord31 (p : Prop) (a b c : α) (h₁ : a < b) (h₂ : b < c) (h : p ↔ c ≤ a) : ¬ p := by grind
end

section
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
theorem ord32 (p : Prop) (a b c : R) (h₁ : a + 2 ≤ b) (h₂ : b < c) (h : p ↔ a + 1 < c) : p := by grind -linarith
theorem ord33 (p : Prop) (a b c : R) (h₁ : a + 2 < b) (h₂ : b ≤ c) (h : p ↔ c ≤ a + 1) : ¬ p := by grind -linarith
theorem ord34 (p : Prop) (a b c : R) (h₁ : a ≤ b) (h₂ : b ≤ c) (h : p ↔ c < a - 1) : ¬ p := by grind -linarith
theorem ord35 (a b c : R) (h₁ : a < b + 1) (h₂ : b < c - 1) (h₃ : ¬ a < c) : False := by grind -linarith
theorem ord36 (a b : R) (h₁ : a = b + 1) (h₂ : a < b) : False := by grind -linarith
theorem ord37 (a b : R) (h₁ : a < b) (h₂ : b < a + 0) : False := by grind -linarith
theorem ord38 (a b c : ℕ) (h₁ : a = b + 2) (h₂ : c ≤ b) (h₃ : ¬ c < a) : False := by grind -lia -linarith
theorem ord39 (p : Prop) (a b c : ℤ) (h₁ : a ≤ b) (h₂ : b ≤ c) (h : p ↔ a ≤ c + 5) : p := by grind -lia -linarith
theorem ord40 (R : Type*) [CommRing R] [PartialOrder R] [IsStrictOrderedRing R] (a b c : R) (h₁ : a ≤ b + 1) (h₂ : b + 2 ≤ c) : a < c := by grind -linarith
end

section
variable {α : Type*} (op : α → α → α) [Std.Associative op]
theorem ac43 (a b c d x y z : α) (h₁ : op a b = c) (h₂ : op x (op y z) = op (op d a) b) : op x (op y z) = op d c := by grind
theorem ac44 (a b c d e x y z w : α) (h₁ : op a b = c) (h₂ : op (op x y) (op z w) = op d (op a (op b e))) : op (op x y) (op z w) = op d (op c e) := by grind
theorem ac45 (a b c d e x y : α) (h₁ : op a b = c) (h₂ : op d (op a (op b e)) = op x y) : op d (op c e) = op x y := by grind
theorem ac46 (a b c d : α) (h : op a b = c) : op d c = op (op d a) b := by grind
theorem ac47 (a b c d x y : α) (h₁ : op a b = c) (h₂ : op (op d a) b = op x y) : op d c = op x y := by grind
end

section
variable {α : Type*} (op : α → α → α) [Std.Associative op] [Std.IdempotentOp op]
theorem ac48 (a b c d : α) (h : op a (op a b) = op c d) : op a b = op c d := by grind
theorem ac49 (a b c d x : α) (h₁ : op a b = c) (h₂ : op x (op x (op x d)) = op a (op c b)) : op x d = c := by grind
theorem ac50 (a b c d x : α) (h₁ : op d c = x) (h₂ : op a b = op d (op c x)) : op a b = x := by grind
end

section
variable {α : Type*} (op : α → α → α) (u : α) [Std.Associative op] [Std.LawfulIdentity op u]
theorem ac51 (a b c d x y : α) (h₁ : op a b = u) (h₂ : op x y = op c (op a (op b d))) : op x y = op c d := by grind
end

section
variable {α : Type*} [LE α] [Std.IsLinearOrder α]
theorem ord41 (a b c : α) (h₁ : ¬ a ≤ b) (h₂ : a ≤ c) : b ≤ c := by grind
end

section
variable {α : Type*} [Preorder α]
theorem ord42 (p : Prop) (a b : α) (h₁ : a ≤ b) (h : p ↔ b < a) : ¬ p := by grind
theorem ord43 (p : Prop) (a b : α) (h : p ↔ a ≤ b) (h₁ : a = b) : p := by grind
end

section
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
theorem ord44 (a b c : R) (h₁ : ¬ a < b + 1) (h₂ : c < b) : c < a := by grind -linarith
theorem ord45 (p : Prop) (a : R) (h : p ↔ a ≤ a + 1) : p := by grind -linarith
theorem ord46 (p : Prop) (a : R) (h : p ↔ a + 1 ≤ a) : ¬ p := by grind -linarith
theorem ord47 (p : Prop) (a : R) (h : p ↔ a < a + 1) : p := by grind -linarith
theorem ord48 (p : Prop) (a : R) (h : p ↔ a < a - 1) : ¬ p := by grind -linarith
theorem ord49 (p : Prop) (a b : R) (h₁ : a < b) (h : p ↔ a ≤ b + 1) : p := by grind -linarith
end

end MTac.GrindOrder
