import Mathlib.Tactic

/-! Macros of a project's own: templates, and `do` blocks that name identifiers as they are written. -/

namespace MTac.Macros

def twice (n : Nat) : Nat := n + n
def Same (a b : Nat) : Prop := a = b
theorem same_def {a b : Nat} : Same a b ↔ a = b := Iff.rfl

local syntax "simp_twice" : tactic

local macro_rules
| `(tactic| simp_twice) =>
  `(tactic|
    simp only [twice, Nat.add_zero] ;
    simp only [Nat.zero_add] -- a comment
    )

theorem twice_two (a : Nat) : twice (a + 0) = 0 + (a + a) := by simp_twice

theorem twice_add (a : Nat) : twice (0 + a) = a + a := by simp_twice

local macro "invert_and" h1:ident : tactic => do
 -- unhygienic names
 let h2 := Lean.mkIdent `__inv__h2
 let h3 := Lean.mkIdent `__inv__h3
 `(tactic| (
    cases $h1:ident;
    rename_i $h1:ident $h2:ident;
    repeat (cases $h2:ident ; rename_i $h2:ident);
    have $h3:ident := $h1:ident;
    simp only [$h1:ident, $h2:ident, and_self]
   ))

theorem inv1 {p q : Prop} (h₁ : p ∧ q) : q ∧ p := by invert_and h₁

local macro "show_same" h1:ident ih:ident thm:term : tactic => do
 let h2 := Lean.mkIdent `__inv__h2
 `(tactic| (
    first
      | replace ⟨$h1:ident, _, _, $h2:ident⟩ := $ih:ident $h1:ident;
        subst $h1:ident
      | replace ⟨_, $h2:ident⟩ := $ih:ident $h1:ident;
        subst $h2:ident
    exact $thm
  ))

theorem same1 {a b : Nat} (h : 0 < a) (ih : 0 < a → True ∧ a = b) : Same a a := by
  show_same h ih (same_def.2 rfl)

local macro "close_with" h:ident t:term : tactic =>
  `(tactic| (
    have ⟨hl, hr⟩ := $h
    simp only [$t:term hl hr]))

theorem f_eq {p q : Prop} (hp : p) (hq : q) : (p ∧ q) = True := by simp [hp, hq]

theorem close1 {p q : Prop} (h : p ∧ q) : p ∧ q := by close_with h f_eq

end MTac.Macros
