import Mathlib.Tactic

/-! Fields with binders, `letI`, `__ := e`, and more small tactics. -/

namespace MTac.Small3

theorem field_binder (n : ℕ) : ∃ e : Fin 3 ≃ Fin 3, e 0 = 0 := by
  let σ : Fin 3 ≃ Fin 3 :=
  { toFun := ![0, 2, 1]
    invFun := ![0, 2, 1]
    left_inv i := by fin_cases i <;> rfl
    right_inv i := by fin_cases i <;> rfl }
  exact ⟨σ, rfl⟩

structure Both (p q : ℕ → Prop) : Prop where
  left : ∀ n, p n
  right : ∀ n, q n → p n

theorem field_binder_where (p q : ℕ → Prop) (h : ∀ n, p n) : Both p q where
  left n := h n
  right n _ := h n

theorem field_binder_exact (p q : ℕ → Prop) (h : ∀ n, p n) : Both p q := by
  exact {
    left n := by exact h n
    right n hn := by
      clear hn
      exact h n }

theorem extract_goal (a b : ℕ) (h : a + 1 = b) : (let x := a + 1; x) = b := by
  extract_lets x
  exact h

theorem extract_two (a : ℕ) : (let x := a + 1; let y := x * 2; y + x) = (a + 1) * 2 + (a + 1) := by
  extract_lets x y
  rfl

theorem extract_unnamed (a : ℕ) : (let x := a + 1; x) = a + 1 := by
  extract_lets
  rfl

theorem extract_merge (a : ℕ) : (let x := a + 1; x) = (let y := a + 1; y) := by
  extract_lets u v
  rfl

theorem extract_have (a : ℕ) : (have x := a + 1; x) = a + 1 := by
  extract_lets u
  rfl

theorem extract_at (a b : ℕ) (h : (let x := a + 1; x + x) = b) : (a + 1) + (a + 1) = b := by
  extract_lets x at h
  exact h

theorem extract_under (p : ℕ → Prop) (h : ∀ n, p n) : ∀ n, (let x := 3; p (x + n)) := by
  extract_lets x
  exact fun n => h _

theorem extract_only (a : ℕ) : (let x := a + 1; let y := a + 2; x + y) = a + 1 + (a + 2) := by
  extract_lets +onlyGivenNames x
  rfl

theorem lift_goal (a : ℕ) : 0 + (let x := a + 1; x) = a + 1 := by
  lift_lets
  intro x
  exact Nat.zero_add x

theorem lift_under (p : ℕ → ℕ → Prop) (h : ∀ m n, p m n) : ∀ n, p (let x := 3; x) (let y := n + 1; y) := by
  lift_lets
  intro x n y
  exact h _ _

theorem lift_at (a b : ℕ) (h : 0 + (let x := a + 1; x) = b) : a + 1 = b := by
  lift_lets at h
  intros
  simpa using h

theorem to_have (a : ℕ) : (let x := a + 1; x = x) := by
  let_to_have
  intro x
  rfl

theorem mod_cases_int (x : ℤ) (h : x % 3 ≠ 0) : x % 3 = 1 ∨ x % 3 = 2 := by
  mod_cases hx : x % 3
  · exact absurd hx h
  · exact Or.inl hx
  · exact Or.inr hx

theorem mod_cases_nat (x : ℕ) : x ^ 2 % 2 = 0 ∨ x ^ 2 % 2 = 1 := by
  mod_cases x % 2
  · left
    simp [Nat.pow_mod, show x % 2 = 0 from H]
  · right
    simp [Nat.pow_mod, show x % 2 = 1 from H]

theorem case_type (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  case _ : q => exact hq
  case _ : p => exact hp

theorem case_expr (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  case right : q := hq
  case left := hp

theorem case_many (p q r : Prop) (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r := by
  refine ⟨?_, ?_, ?_⟩
  case _ : r | _ : p => assumption
  exact hq

theorem case_front (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  case _ : q
  · exact hq
  · exact hp

theorem case_names (p q : ℕ → Prop) (h : ∀ n, p n ∧ q n) : (∀ n, p n) ∧ (∀ n, q n) := by
  constructor <;> intro
  case _ n : q _ => exact (h n).2
  case _ n : p _ => exact (h n).1

theorem case_prime (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  case' _ : q => skip
  · exact hq
  · exact hp

theorem conv_equals (a b : ℕ) (h : a + b = 3) : (a + b) * 2 = 6 := by
  conv_lhs =>
    lhs
    equals 3 => exact h

theorem conv_eta (f : ℕ → ℕ) (h : f = id) : (fun x => f x) = id := by
  conv_lhs => eta_reduce
  exact h

theorem eta_reduce_goal (f : ℕ → ℕ) (h : f = id) : (fun x => f x) = id := by
  eta_reduce
  exact h

theorem eta_reduce_at (f g : ℕ → ℕ → ℕ) (h : (fun x y => f x y) = g) : f = g := by
  eta_reduce at h
  exact h

theorem eta_expand_goal (f : ℕ → ℕ) (h : f = id) : f = id := by
  eta_expand
  exact h

theorem whnf_goal (p q : Prop) (h : p → False) : ¬ p := by
  whnf
  exact h

theorem refold (a : ℕ) : a + 1 + 1 = a + 2 := by
  let x := a + 1
  change x + 1 = a + 2
  unfold x
  refold_let x
  rfl

theorem cast_zero (a b : ℕ) (h : a = b) : (a : ℤ) = b := by
  norm_cast0
  exact h

def double (n : ℕ) : ℕ := match n with
  | 0 => 0
  | n + 1 => double n + 2

theorem simp_bang : double 2 = 4 := by simp!

theorem simp_all_bang (n : ℕ) (h : double 1 = n) : 2 = n := by simp_all!

theorem dsimp_bang (n : ℕ) : double (n + 1) = double n + 2 := by
  dsimp!

theorem fun_induction_one (n : ℕ) : double n = 2 * n := by
  fun_induction double n with
  | case1 => rfl
  | case2 n ih => omega

theorem fun_induction_plain (n : ℕ) : double n = 2 * n := by
  fun_induction double n
  · rfl
  · omega

theorem fun_cases_one (n : ℕ) (h : n ≠ 0) : 2 ≤ double n := by
  fun_cases double n
  · exact absurd rfl h
  · omega

def leaf (m n : ℕ) : ℕ :=
  if m < n then leaf (m + 1) n else m
termination_by n - m

theorem fun_induction_wf (m n : ℕ) (h : m ≤ n) : leaf m n = n := by
  fun_induction leaf m n with
  | case1 m hlt ih => exact ih hlt
  | case2 m hge => omega

theorem fun_induction_unapplied (m n : ℕ) (h : m ≤ n) : leaf m n = n := by
  fun_induction leaf
  · rename_i ih
    exact ih (by omega)
  · omega

theorem field_simproc (a b : ℚ) (hb : b ≠ 0) : a / b * b = a := by
  simp only [field]

theorem arith (R : Type*) [CommSemiring R] (f g : ArithmeticFunction R)
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative) :
    (f * g).IsMultiplicative := by
  arith_mult

end MTac.Small3
