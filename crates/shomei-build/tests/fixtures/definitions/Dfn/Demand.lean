import Dfn.Plain
/-! Lemmas made on demand, on the way to a declaration: what they take of its auxiliary names. -/

namespace Dfn

def pick (n : Nat) (h : 0 < n) : Nat := n - 1

theorem pick_mod {a b : Nat} (e : a = b) (ha : 0 < a) (hb : 0 < b) : pick a ha = pick b hb := by
  subst e; rfl

structure Near (n : Nat) where
  val : Nat
  prop : val = n

def near (a b : Nat) (e : a = b) (ha : 0 < a) (hb : 0 < b) : Near (pick b hb) :=
  ⟨pick a ha, by simp only [e]⟩

def nearer (a b : Nat) (e : a = b) (ha : 0 < a) (hb : 0 < b) : Near (pick b hb + 1) :=
  ⟨pick a ha + 1, by simp only [e]⟩

def farther (a b c : Nat) (e : a = b) (f : c = b) (hc : 0 < c) (hb : 0 < b) : Near (choose3 b hb + pick b hb) :=
  ⟨choose3 c hc + pick c hc, by simp only [f]⟩

end Dfn

/-! The lemma an earlier declaration asked for is there for this one. -/

namespace Dfn

def farthest (a b c : Nat) (e : a = b) (f : c = b) (hc : 0 < c) (hb : 0 < b) : Near (choose3 b hb + pick b hb + 1) :=
  ⟨choose3 c hc + pick c hc + 1, by simp only [f]⟩

end Dfn
