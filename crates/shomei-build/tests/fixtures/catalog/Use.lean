import Batteries.Tactic.PermuteGoals

/-! Proofs with tactics of a library that Shomei has its own versions of, and one without. -/

namespace Use

theorem swapped (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  swap
  · exact hq
  · exact hp

theorem on_goals (p q r : Prop) (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r := by
  refine ⟨?_, ?_, ?_⟩
  on_goal 2 => exact hq
  pick_goal -1
  · exact hr
  · exact hp

theorem without (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  · exact hp
  · exact hq

end Use
