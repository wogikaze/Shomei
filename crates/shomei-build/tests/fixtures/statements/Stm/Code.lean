import Lean
import Stm.Basic

/-! A command that runs code may change what the commands after it are elaborated in: the statements after it
are not Shomei's. -/

theorem before_code : (1 : Nat) = 1 := rfl

run_cmd pure ()

theorem after_code : (2 : Nat) = 2 := rfl
