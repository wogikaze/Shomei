/-! Declarations whose statements Shomei elaborates: the definitions are the host's. -/

universe u v

theorem refl_nat : ∀ (n : Nat), n = n := fun _ => rfl

theorem add_comm' (a b : Nat) : a + b = b + a := Nat.add_comm a b

theorem and_swap' {p q : Prop} (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩

theorem exists_succ (n : Nat) : ∃ m, m = n + 1 := ⟨n + 1, rfl⟩

theorem zero_lt_two : (0 : Nat) < 2 := by decide

theorem int_cast_add (a b : Nat) : ((a + b : Nat) : Int) = a + b := by omega

theorem ite_self' (c : Prop) [Decidable c] (a : Nat) : (if c then a else a) = a := by split <;> rfl

namespace Stm

/-- A point of the plane. -/
structure Point where
  x : Nat
  y : Nat

def Point.add (p q : Point) : Point := ⟨p.x + q.x, p.y + q.y⟩

instance : Add Point := ⟨Point.add⟩

theorem Point.add_x (p q : Point) : (p + q).x = p.x + q.x := rfl

@[simp] theorem Point.add_y (p q : Point) : (p + q).y = p.y + q.y := rfl

theorem Point.eta (p : Point) : (⟨p.x, p.y⟩ : Point) = p := rfl

class Size (α : Type u) where
  size : α → Nat

export Size (size)

instance : Size Point := ⟨fun p => p.x + p.y⟩

instance {α : Type u} [Size α] : Size (List α) := ⟨fun xs => (xs.map size).foldl (· + ·) 0⟩

theorem size_point (p : Point) : size p = p.x + p.y := rfl

theorem size_nil {α : Type u} [Size α] : size ([] : List α) = 0 := rfl

section Variables

variable {α : Type u} {β : Type v} (f : α → β) (xs ys : List α)

theorem map_append' : (xs ++ ys).map f = xs.map f ++ ys.map f := List.map_append

theorem length_map' : (xs.map f).length = xs.length := List.length_map f

variable [inst : Size α]

theorem size_cons (a : α) : size (a :: xs) = size (a :: xs) := rfl

omit inst in
theorem length_cons' (a : α) : (a :: xs).length = xs.length + 1 := rfl

end Variables

def twice (f : α → α) (a : α) : α := f (f a)

theorem twice_id (a : α) : twice id a = a := rfl

theorem auto_bound (xs : List γ) (h : xs ≠ []) : xs.length ≠ 0 := by
  cases xs with
  | nil => exact absurd rfl h
  | cons => simp

infixl:65 " ⊕ₚ " => Point.add

theorem oplus_x (p q : Point) : (p ⊕ₚ q).x = p.x + q.x := rfl

private theorem hidden (n : Nat) : n + 0 = n := rfl

protected theorem Point.comm (p q : Point) : p + q = q + p := by
  show Point.add p q = Point.add q p
  simp [Point.add, Nat.add_comm]

theorem subtype_val (s : { n : Nat // 0 < n }) : 0 < s.val := s.property

theorem fun_pair : (fun (p : Nat × Nat) => p.1 + p.2) (1, 2) = 3 := rfl

theorem let_in : (let x := 2; x + x) = 4 := rfl

theorem forall_exists : ∀ n : Nat, ∃ m : Nat, n < m ∧ m ≤ n + 1 := fun n => ⟨n + 1, Nat.lt_succ_self n, Nat.le_refl _⟩

open Nat in
theorem with_open (n : Nat) : succ n = n + 1 := rfl

end Stm
