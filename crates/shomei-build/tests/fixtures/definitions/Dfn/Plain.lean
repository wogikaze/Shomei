/-! Definitions that do not recurse, abbreviations and instances. -/
namespace Dfn

def two : Nat := 1 + 1

def compose {α β γ : Type _} (g : β → γ) (f : α → β) : α → γ := fun x => g (f x)

abbrev Endo (α : Type u) := α → α

@[reducible] def Pair (α : Type u) (β : Type v) := α × β

@[irreducible] def hidden (n : Nat) : Nat := n * n + 1

@[simp] def twice (f : Endo α) : Endo α := fun x => f (f x)

@[inline] protected def Endo.id : Endo α := fun x => x

private def helper (n : Nat) : Nat := n + 3

def uses : Nat := helper two

section
variable {α : Type u} [Add α] (a : α)

def double : α := a + a

variable (b c : α) in
def sum3 : α := a + b + c

variable [Mul α]

def poly (x : α) : α := x * x + a

theorem poly_eq (x : α) : poly a x = x * x + a := rfl
end

def sign (n : Int) : Int := if n < 0 then -1 else if n = 0 then 0 else 1

def pred? : Nat → Option Nat
  | 0 => none
  | n + 1 => some n

def both : Option Nat → Option Nat → Nat
  | some a, some b => a + b
  | some a, none => a
  | none, some b => b
  | none, none => 0

def swap (p : α × β) : β × α := let (a, b) := p; (b, a)

def lets (n : Nat) : Nat :=
  let m := n + 1
  have _h : 0 < m := Nat.succ_pos n
  m / 2 + (if 0 < m then 1 else 0)

def bounded (n : Nat) (h : 0 < n) : Fin n := ⟨n - 1, by omega⟩

def subtype (n : Nat) : { m : Nat // n < m } := ⟨n + 1, by simp⟩

/-! `do` notation. -/

def safeDiv (a b : Nat) : Option Nat := do
  guard (b ≠ 0)
  return a / b

def chain (a b c : Nat) : Except String Nat := do
  let x ← (safeDiv a b).elim (throw "zero") pure
  let mut y := x
  if c > 3 then
    y := y + c
  unless y < 100 do
    throw "large"
  return y

def total (xs : List Nat) : Nat := Id.run do
  let mut s := 0
  for x in xs do
    if x = 7 then continue
    if x > 100 then break
    s := s + x
  return s

def counter : StateM Nat Nat := do
  let n ← get
  set (n + 1)
  modify (· * 2)
  return n

/-! Instances: named, without a name, of classes with parameters, with priorities. -/

class Size (α : Type u) where
  size : α → Nat

instance : Size Nat := ⟨id⟩
instance : Size Bool where
  size b := if b then 1 else 0
instance [Size α] [Size β] : Size (α × β) := ⟨fun p => Size.size p.1 + Size.size p.2⟩
instance optSize [Size α] : Size (Option α) where
  size
    | none => 0
    | some a => Size.size a
instance (priority := low) fallback : Size (List α) := ⟨List.length⟩
instance : Size (Endo α) := ⟨fun _ => 0⟩
instance {n : Nat} : Inhabited { m : Nat // n < m } := ⟨subtype n⟩
instance (n : Nat) : Decidable (two < n) := inferInstanceAs (Decidable (2 < n))
instance : DecidablePred (fun n : Nat => n < two) := fun n => Nat.decLt n two

@[default_instance] instance : HPow Nat Bool Nat := ⟨fun n b => if b then n else 1⟩

def size2 (α : Type u) [Size α] (x y : α) : Nat := Size.size (x, y)

noncomputable def choice (h : ∃ n : Nat, n > 3) : Nat := h.choose

opaque secret : Nat
axiom assumed : secret = secret

def table : Nat → String
  | 0 => "zero"
  | 1 => "one"
  | 12 => "twelve"
  | _ => "many"

def chars (c : Char) : Bool :=
  match c with
  | 'a' | 'e' => true
  | _ => false

def withWhere (n : Nat) : Nat := go n + 1
where
  go (m : Nat) : Nat := m + n

theorem withWhere_eq (n : Nat) : withWhere n = n + n + 1 := rfl

def firstOver (limit : Nat) (xs : List Nat) : Option Nat :=
  if limit == 0 then return 0 else
  match xs with
  | [] => none
  | x :: _ => return x + limit

def printed (xs : List Nat) : IO Unit :=
  for x in xs do IO.println x

def guarded (b : Bool) : IO Unit :=
  unless b do throw (IO.userError "no")

def caught (act : IO Nat) : IO Nat :=
  try act catch _ => return 0

def half (n : Nat) : Nat :=
  assert! n % 2 = 0  -- even
  n / 2

def inOrder (a b : Nat) : Id Nat := do
  assert! (a ≤ b)
  return b - a

def never (n : Fin 0) : Nat := if n.val = 0 then unreachable! else 1

end Dfn

namespace Dfn

def choose3 (n : Nat) (h : 0 < n) : Nat := n - 1

end Dfn
