/-! Structures and classes. -/
namespace Dfn

structure Point where
  x : Nat
  y : Nat := 0
  deriving Repr, DecidableEq, Inhabited

structure Point3 extends Point where
  z : Nat
  y := x + 1

structure Named (α : Type u) where
  mk' ::
  name : String
  value : α

structure Ordered (n : Nat) where
  lo : Nat
  hi : Nat
  le : lo ≤ hi := by omega
  bound : hi < n

class Magma (M : Type u) where
  op : M → M → M

infixl:70 " ⋄ " => Magma.op

class Semi (M : Type u) extends Magma M where
  assoc : ∀ a b c : M, a ⋄ b ⋄ c = a ⋄ (b ⋄ c)

class Unital (M : Type u) extends Magma M where
  unit : M
  unit_op : ∀ a : M, unit ⋄ a = a
  op_unit : ∀ a : M, a ⋄ unit = a

class Mon (M : Type u) extends Semi M, Unital M where
  npow : Nat → M → M := fun n a => Nat.rec unit (fun _ r => r ⋄ a) n

class Comm (M : Type u) extends Magma M where
  comm : ∀ a b : M, a ⋄ b = b ⋄ a

class CommMon (M : Type u) extends Mon M, Comm M

instance : CommMon Nat where
  op := Nat.add
  assoc := Nat.add_assoc
  unit := 0
  unit_op := Nat.zero_add
  op_unit := Nat.add_zero
  comm := Nat.add_comm

instance [Magma α] [Magma β] : Magma (α × β) := ⟨fun p q => (p.1 ⋄ q.1, p.2 ⋄ q.2)⟩

instance prodSemi [Semi α] [Semi β] : Semi (α × β) where
  assoc _ _ _ := Prod.ext (Semi.assoc _ _ _) (Semi.assoc _ _ _)

def origin : Point3 := { x := 0, z := 1 }
def moved (p : Point3) : Point3 := { p with x := p.x + 1 }
def Point3.norm (p : Point3) : Nat := p.x + p.y + p.z

theorem Point3.norm_origin : origin.norm = 2 := rfl

class Conv (α : semiOutParam (Type u)) (β : Type v) where
  conv : α → β

class Elem (α : outParam (Type u)) (γ : Type v) where
  elem : α → γ → Prop

structure Hom (α : Type u) (β : Type v) [Magma α] [Magma β] where
  toFun : α → β
  map_op : ∀ a b, toFun (a ⋄ b) = toFun a ⋄ toFun b

instance [Magma α] [Magma β] : CoeFun (Hom α β) (fun _ => α → β) := ⟨Hom.toFun⟩

def Hom.comp [Magma α] [Magma β] [Magma γ] (g : Hom β γ) (f : Hom α β) : Hom α γ where
  toFun a := g (f a)
  map_op a b := by simp [f.map_op, g.map_op]

@[ext] structure Iso (α : Type u) (β : Type v) where
  to : α → β
  inv : β → α
  left : ∀ a, inv (to a) = a
  right : ∀ b, to (inv b) = b

@[simp] def Iso.symm (e : Iso α β) : Iso β α := ⟨e.inv, e.to, e.right, e.left⟩

structure IsGood (n : Nat) : Prop where
  pos : 0 < n
  small : n < 10

class abbrev PointedSemi (M : Type u) := Semi M, Inhabited M

/-! Instances for definitions, from their bodies. -/

def Meters := Nat
  deriving Inhabited, DecidableEq, Repr, Add

def Table (α : Type u) := List (Nat × α)
  deriving Inhabited

def Layers := StateT Nat Id
  deriving Monad

def Again := Meters
deriving instance Inhabited, BEq, Hashable for Again
deriving instance LT for Meters

def Word (n : Nat) := Fin (2 ^ n)
  deriving DecidableEq, LE

private def Hidden := Nat × Nat
  deriving Inhabited

end Dfn
