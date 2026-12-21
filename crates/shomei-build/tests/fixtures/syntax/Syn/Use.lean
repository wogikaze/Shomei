import Syn.Basic

/-!
A file that reads with what the file it imports declares.
-/

open Syn

example (p q : Point) : Point := p +ₚ q
example : Point := ⟪1, 2⟫
example : Nat := shape% seg 1 2
example : Nat := sum% 1, 2, 3
example : Nat := three%

-- Scoped syntax of the import, by `open scoped` and by `open`.
section
open scoped Syn.Geo
example : Point := origin
end

namespace Syn
open Geo
example : Point := origin ⋆ origin
end Syn

-- More rules for a macro of the import.
macro_rules
  | `(shape% seg $a $b) => `($a * $b)

example : Nat := shape% seg 2 3

-- A notation whose name clashes with nothing here, in another namespace.
namespace Other
notation "⟪" a "⟫" => Point.mk a a
example : Point := ⟪5⟫
end Other
