/-!
A file that does not use the module system: everything it declares is
visible to its importers.
-/

def classicInc (n : Nat) : Nat := n + 1

private def classicSecret : Nat := 7

theorem classicInc_pos (n : Nat) : 0 < classicInc n := Nat.succ_pos n

instance : Inhabited (Fin 3) := ⟨0⟩

protected theorem Nat.classic_zero_lt_one : (0 : Nat) < 1 := Nat.zero_lt_one
