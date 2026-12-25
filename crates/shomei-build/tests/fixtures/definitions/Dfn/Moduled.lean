module

/-! A file of the module system: what is made on demand, and the private parts of definitions. -/

@[expose] public section

def positive (n : Nat) (h : 0 < n) : Nat := n - 1 + if 0 < n then 1 else 0

theorem positive_eq (n : Nat) (h : 0 < n) : positive n h = n := by
  simp [positive, h]
  omega

structure Pos where
  val : Nat
  pos : 0 < val

/-- `positive.congr_simp` is asked for in the proof of a field. -/
def Pos.same (p q : Pos) (e : p.val = q.val) : { n : Nat // n = p.val } where
  val := positive q.val q.pos
  property := by simp [positive_eq, ← e]

structure Pair where
  one : Nat
  two : Nat
  le : one ≤ two
  lt : one < two + 1

def Pair.ofPos (p q : Pos) (e : p.val = q.val) : Pair where
  one := positive p.val p.pos
  two := positive q.val q.pos
  le := by simp [e]
  lt := by simp [positive_eq, e]

inductive Tree where
  | leaf (n : Nat)
  | opt (t : Tree)
  | set (t : Tree)
  | node (ts : List Tree)

end

/-- Recursion through a local function. -/
public def Tree.size? : Tree → Option Nat
  | .leaf 64 => some 1
  | .leaf _ => none
  | .set t => do some (1 + (← t.size?))
  | .node ts => do
    let ns ← ts.attach.mapM fun ⟨t, _⟩ => inner? t
    some ns.sum
  | _ => none
where
  inner? : Tree → Option Nat
    | .opt t => do some (← t.size?)
    | t => do some (1 + (← t.size?))

public def Tree.isSome (t : Tree) : Bool :=
  match t.size? with
  | some _ => true
  | none => false

/-! A lemma of an earlier declaration used again. -/

public structure Holder (α β : Type _) where
  private mk ::
  private items : List (α × β)

namespace Holder

private theorem items_lt {α β} [SizeOf α] [SizeOf β] (m : Holder α β) : sizeOf m.items < sizeOf m := by
  cases m; simp

public def onValues {α β γ} [SizeOf α] [SizeOf β] (m : Holder α β) (f : {x : β // sizeOf x < sizeOf m} → γ) : List (α × γ) :=
  m.items.attach.map (fun ⟨(k, v), h⟩ => (k, f ⟨v, by
    have := items_lt m
    have := List.sizeOf_lt_of_mem h
    simp only [Prod.mk.sizeOf_spec] at *
    omega⟩))

public def onValuesM {α β γ} [SizeOf α] [SizeOf β] [Monad m] (map : Holder α β) (f : {x : β // sizeOf x < sizeOf map} → m γ) : m (List (α × γ)) := do
  let kvs ← map.items.attach.mapM (fun ⟨(k, v), h⟩ => do pure (k, ← f ⟨v, by
    have := items_lt map
    have := List.sizeOf_lt_of_mem h
    simp only [Prod.mk.sizeOf_spec] at *
    omega⟩))
  pure kvs

end Holder

/-! A match on a type with few constructors, whose equations are asked for. -/

public def both (a b : Bool) : Bool :=
  match a, b with
  | true, true => true
  | _, _ => false

theorem both_comm (a b : Bool) : both a b = both b a := by
  cases a <;> cases b <;> simp [both]
