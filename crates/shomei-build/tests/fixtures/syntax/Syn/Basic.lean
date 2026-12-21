/-!
Declarative syntax extensions, each with a use that only parses once the
extension is in force: what Shomei follows while it reads a file.
-/

namespace Syn

/-- A point of the plane. -/
structure Point where
  x : Nat
  y : Nat

def Point.add (p q : Point) : Point := ⟨p.x + q.x, p.y + q.y⟩

-- Mixfix commands, with a precedence and a priority.
infixl:65 " +ₚ " => Point.add
prefix:max "↟" => Point.x
notation:50 (priority := high) a " ≼ " b => Point.x a ≤ Point.x b

example (p q : Point) : Point := p +ₚ q +ₚ p
example (p : Point) : Nat := ↟p
example (p q : Point) : Prop := p ≼ q

-- A notation with several items and a name of its own.
notation (name := pointLit) "⟪" a ", " b "⟫" => Point.mk a b

example : Point := ⟪1, 2⟫ +ₚ ⟪3, 4⟫

-- A syntax category, parsers in it, and macros that give them meaning.
declare_syntax_cat shape
syntax "dot" : shape
syntax "seg " term:max term:max : shape
syntax (name := shapeTerm) "shape% " shape : term

macro_rules
  | `(shape% dot) => `((0 : Nat))
  | `(shape% seg $a $b) => `($a + $b)

example : Nat := shape% dot
example : Nat := shape% seg 1 2

-- A syntax abbreviation used by a later parser.
syntax pair := "pair(" term ", " term ")"
syntax "fst% " pair : term
macro_rules
  | `(fst% pair($a, $_b)) => `($a)

example : Nat := fst% pair(1, 2)

-- `macro`, with a repetition and an optional part.
macro "sum% " xs:term,* : term => `(([$xs,*] : List Nat).foldl (· + ·) 0)
macro "opt% " x:term _y:(" else " term)? : term => `($x)

example : Nat := sum% 1, 2, 3
example : Nat := opt% 1
example : Nat := opt% 1 else 2

-- Scoped syntax: in force inside the namespace, and where it is opened.
namespace Geo
scoped notation "origin" => Point.mk 0 0
scoped infix:70 " ⋆ " => Point.add
example : Point := origin ⋆ origin
end Geo

section
open Geo
example : Point := origin ⋆ origin
end

example : Point := open Geo in origin

open Geo in
example : Point := origin ⋆ origin

-- Local syntax: until the end of the section.
section
local notation "one" => (1 : Nat)
local macro "two" : term => `((2 : Nat))
example : Nat := one + two
end

-- A macro for a command, expanding to a command that extends syntax.
macro "declare_const_notation " n:str " := " v:term : command =>
  `(notation $n:str => $v)

declare_const_notation "three%" := (3 : Nat)
example : Nat := three%

-- A binder predicate: syntax in the category of binder predicates, and its meaning for `∃ x pred, p`.
binder_predicate x " ≼≼ " y:term => `(Point.x $x ≤ Point.x $y)

example (q : Point) : Prop := ∃ p ≼≼ q, p.y = 0

-- A tactic macro with several rules: the later ones are tried first.
syntax "close" : tactic
macro_rules | `(tactic| close) => `(tactic| rfl)
macro_rules | `(tactic| close) => `(tactic| trivial)

example : True := by close
example : 1 = 1 := by close

end Syn
