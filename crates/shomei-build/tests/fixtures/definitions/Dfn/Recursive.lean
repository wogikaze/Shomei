/-! Inductive types, recursion and what is made of them. -/

namespace Dfn

universe u v w

inductive Tree (α : Type u) where
  | leaf : Tree α
  | node (l : Tree α) (x : α) (r : Tree α) : Tree α

inductive Vec (α : Type u) : Nat → Type u
  | nil : Vec α 0
  | cons {n : Nat} (a : α) (v : Vec α n) : Vec α (n + 1)

inductive Path' {V : Type u} (E : V → V → Type v) (a : V) : V → Type (max u v)
  | nil : Path' E a a
  | cons {b c : V} : Path' E a b → E b c → Path' E a c

inductive Colour | red | green | blue

inductive Even : Nat → Prop
  | zero : Even 0
  | step {n : Nat} : Even n → Even (n + 2)

inductive Rose (α : Type u) where
  | mk (a : α) (l : List (Rose α))

inductive Fam (α : Type u) (β : α → Type v) : Type (max u v)
  | sup (a : α) (f : β a → Fam α β) : Fam α β

mutual
inductive Ev : Nat → Prop
  | zero : Ev 0
  | succ {n : Nat} : Od n → Ev (n + 1)
inductive Od : Nat → Prop
  | succ {n : Nat} : Ev n → Od (n + 1)
end

mutual
inductive Left : {n : Nat} → Bool → Type
  | mk {n : Nat} (b : @Right n true) : @Left n true
  | z : @Left 0 false
inductive Right : {n : Nat} → Bool → Type
  | mk {n : Nat} {b : Bool} (a : @Left n b) : @Right n b
end

def Tree.size {α : Type u} : Tree α → Nat
  | .leaf => 0
  | .node l _ r => l.size + 1 + r.size

def Tree.map {α : Type u} {β : Type v} (f : α → β) : Tree α → Tree β
  | .leaf => .leaf
  | .node l x r => .node (l.map f) (f x) (r.map f)

theorem Tree.size_map {α : Type u} {β : Type v} (f : α → β) (t : Tree α) : (t.map f).size = t.size := by
  induction t with
  | leaf => rfl
  | node l x r ihl ihr => simp [Tree.map, Tree.size, ihl, ihr]

def Vec.toList {α : Type u} : {n : Nat} → Vec α n → List α
  | _, .nil => []
  | _, .cons a v => a :: v.toList

def Path'.rec' {V : Type u} {E : V → V → Type v} {a : V} {motive : (b : V) → Path' E a b → Sort w}
    (nil : motive a Path'.nil)
    (cons : {b c : V} → (p : Path' E a b) → (e : E b c) → motive b p → motive c (p.cons e)) :
    {b : V} → (p : Path' E a b) → motive b p
  | _, .nil => nil
  | _, .cons p e => cons p e (Path'.rec' nil cons p)

def Path'.length {V : Type u} {E : V → V → Type v} {a : V} : {b : V} → Path' E a b → Nat
  | _, .nil => 0
  | _, .cons p _ => p.length + 1

@[induction_eliminator, elab_as_elim]
def Path'.recOther {V : Type u} {E : V → V → Type v} {a : V} {motive : (b : V) → Path' E a b → Prop}
    (nil : motive a Path'.nil)
    (cons : ∀ {b c : V} (p : Path' E a b) (e : E b c), motive b p → motive c (p.cons e))
    {b : V} (p : Path' E a b) : motive b p :=
  Path'.rec nil (fun p e h => cons p e h) p

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

theorem fib_two : fib 2 = 1 := rfl
theorem fib_add (n : Nat) : fib (n + 2) = fib n + fib (n + 1) := by rw [fib]

def halve (n : Nat) : Nat := if h : n < 2 then 0 else halve (n - 2) + 1
termination_by n
decreasing_by omega

def gcd' (m n : Nat) : Nat :=
  if h : m = 0 then n else gcd' (n % m) m
termination_by m
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

theorem gcd'_zero (n : Nat) : gcd' 0 n = n := by rw [gcd']; simp

def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)

mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end

noncomputable def wf {α : Type u} (r : α → α → Prop) (h : WellFounded r) (f : α → (α → Nat) → Nat) (a : α) : Nat :=
  f a (fun b => open Classical in if hr : r b a then wf r h f b else 0)
termination_by h.wrap a
decreasing_by exact hr

inductive Tok | a | b (n : Nat)
  deriving DecidableEq, Repr, Inhabited

structure Pt where
  x : Nat
  y : Nat
  deriving DecidableEq, Repr, BEq, Hashable, Inhabited

def Colour.next : Colour → Colour
  | .red => .green
  | .green => .blue
  | .blue => .red

theorem even_four : Even 4 := .step (.step .zero)

def pairs : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | a :: b :: rest => (a * b) :: pairs rest

/-! The principle of `pairs` is made when the theorem asks for it. -/
theorem pairs_length (l : List Nat) : (pairs l).length ≤ l.length := by
  induction l using pairs.induct with
  | case1 => simp [pairs]
  | case2 a => simp [pairs]
  | case3 a b rest ih => simp only [pairs, List.length_cons]; omega

/-! A function of several arguments is packed into one of one, which has a principle of its own first. -/
def scan : Bool → List Nat → List Nat → List (List Nat)
  | false, cur, [] => [cur]
  | false, cur, c :: rest => if c = 0 then scan true cur rest else scan false (cur ++ [c]) rest
  | true, cur, [] => [cur ++ [0]]
  | true, cur, c :: rest => if c = 0 then cur :: scan false [] rest else scan false (cur ++ [0]) (c :: rest)
termination_by pending _ rest => rest.length * 2 + if pending then 1 else 0

theorem scan_ne_nil (b : Bool) (cur rest : List Nat) : scan b cur rest ≠ [] := by
  induction b, cur, rest using scan.induct <;> (rw [scan]; simp_all)

section
variable (p : Pt)

/-! A field of a section's variable in a notation. -/
local notation "pₓ" => (p.x : Nat)

def doubled : Nat := pₓ + pₓ
end

end Dfn
