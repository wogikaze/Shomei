import Stg.Up

/-! The module below: it uses what the module above states, not how it proves it. -/

theorem double_two : double 2 = 4 := double_eq 2

theorem named_nat : Named.name Nat = "Nat" := rfl

def quadruple (n : Nat) : Nat := double (double n)

theorem quadruple_eq (n : Nat) : quadruple n = n + n + (n + n) := rfl
