module

/-! What a file of the module system shows of its declarations. -/
public section
namespace Dfn.Visible

def closed (n : Nat) : Nat := n + 1

@[expose] def exposed (n : Nat) : Nat := n + 2

abbrev Short := Nat

private def own (n : Nat) : Nat := n + 3

def through (n : Nat) : Nat := own n

theorem exposed_eq (n : Nat) : exposed n = n + 2 := rfl

structure Box (α : Type u) where
  get : α
  pos : 0 < 1 := by decide

private structure Inner where
  a : Nat

structure Half where
  shown : Nat
  private kept : Nat

instance : Inhabited (Box Nat) := ⟨{ get := 0 }⟩

instance : Add (Box Nat) := ⟨fun a b => { get := a.get + b.get }⟩

class Mark (α : Type u) where
  mark : α → Bool

instance : Mark Nat where
  mark n := n == 0

@[expose] section
def inSection (b : Box Nat) : Nat := b.get
@[no_expose] def notShown : Nat := 5
end

end Dfn.Visible
end
