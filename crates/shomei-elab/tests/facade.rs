//! The store facades under the ported code: leap-elab's term and level
//! operations give on Shomei's store what Lean gives.

use shomei_elab::{
    env::Store,
    expr::{BI, E, Expr},
    level::LNode,
    name::Name,
};

fn store() -> Store {
    Store::empty()
}

#[test]
fn terms_are_shared_and_viewed_back() {
    let mut st = store();
    let nat = st.names.of("Nat");
    let c1 = st.cnst(nat, &[]);
    let c2 = st.cnst(nat, &[]);
    assert_eq!(c1, c2);
    assert!(matches!(st.get(c1), E::Const(n, _) if n == nat));
    let zero = st.names.of("Nat.zero");
    let succ = st.names.of("Nat.succ");
    let (z, s) = (st.cnst(zero, &[]), st.cnst(succ, &[]));
    let one = st.app(s, z);
    let two = st.app(s, one);
    assert_eq!(st.app_args(two), (s, [one].into_iter().collect()));
    assert_eq!(st.app_nargs(two), 1);
    assert_eq!(st.head_const(two), Some(succ));
    assert!(st.is_app_of(two, succ, 1));
    // Literals: a word, and the same literal again.
    let k = st.nat_lit(42);
    assert_eq!(st.get(k), E::Nat(42));
    assert_eq!(st.nat_lit(42), k);
}

#[test]
fn substitution_and_abstraction_follow_lean() {
    let mut st = store();
    let nat = st.names.of("Nat");
    let add = st.names.of("Nat.add");
    let (nat, add) = (st.cnst(nat, &[]), st.cnst(add, &[]));
    let x = st.names.of("x");
    // fun (x : Nat) => Nat.add #0 #1
    let (b0, b1) = (st.bvar(0), st.bvar(1));
    let body = st.apps(add, &[b0, b1]);
    let lam = st.lam(x, BI::Default, nat, body);
    assert_eq!(st.ex.lbr(lam), 1);
    assert!(st.has_loose_bvar(lam, 0) && !st.has_loose_bvar(lam, 1));
    // Instantiating the loose variable with a closed term.
    let five = st.nat_lit(5);
    let closed = st.instantiate1(lam, five);
    assert_eq!(st.ex.lbr(closed), 0);
    let E::Lam(_, _, _, inner) = st.get(closed) else { panic!() };
    let b0 = st.bvar(0);
    assert_eq!(inner, st.apps(add, &[b0, five]));
    // Beta: (fun x => Nat.add #0 5) 7 = Nat.add 7 5.
    let seven = st.nat_lit(7);
    assert_eq!(st.beta(closed, &[seven]), st.apps(add, &[seven, five]));
    let applied = st.app(closed, seven);
    assert_eq!(st.head_beta(applied), st.apps(add, &[seven, five]));
    // Abstraction of free variables and instantiation are inverse.
    let (fx, fy) = (st.fvar(11), st.fvar(12));
    let open = st.apps(add, &[fx, fy]);
    assert!(st.has_fvar(open));
    let abstracted = st.abstract_fvars(open, &[11, 12]);
    assert!(!st.has_fvar(abstracted));
    let (b0, b1) = (st.bvar(0), st.bvar(1));
    // The last variable is the innermost binder.
    assert_eq!(abstracted, st.apps(add, &[b1, b0]));
    assert_eq!(st.instantiate_rev(abstracted, &[fx, fy]), open);
    // Lifting and lowering loose variables.
    let lifted = st.lift_loose(abstracted, 0, 2);
    let (b2, b3) = (st.bvar(2), st.bvar(3));
    assert_eq!(lifted, st.apps(add, &[b3, b2]));
    assert_eq!(st.lower_loose(lifted, 2, 2), abstracted);
}

#[test]
fn closed_terms_outlive_a_rewind() {
    let mut st = store();
    st.set_checkpoint();
    let f = st.names.of("f");
    let f = st.cnst(f, &[]);
    let x = st.fvar(3);
    let local = st.app(f, x);
    let closed = st.app(f, f);
    let kept = st.persist(closed).expect("a closed term is persisted");
    assert!(st.ex.is_lasting(kept) && !st.ex.is_lasting(local));
    assert_eq!(st.ex.find_fvar(3), Some(x));
    st.ex.rewind();
    assert_eq!(st.ex.find_fvar(3), None);
    // The persisted term is still there, and made again it is the same.
    assert!(matches!(st.get(kept), E::App(..)));
    let f2 = st.names.of("f");
    let f2 = st.cnst(f2, &[]);
    let again = st.app(f2, f2);
    assert_eq!(st.persist(again), Some(kept));
}

#[test]
fn levels_simplify_and_compare_as_lean_does() {
    use shomei_elab::level::LevelStore;
    let st = store();
    let mut lv = st.lv.clone();
    let names = &st.names;
    let (u, v) = (lv.param(names.of("u")), lv.param(names.of("v")));
    let one = lv.one();
    assert_eq!(lv.get(one), LNode::Succ(LevelStore::ZERO));
    let three = lv.of_nat(3);
    assert_eq!(lv.to_nat(three), Some(3));
    // `mkLevelMax'`: max u u = u, max 0 u = u, max (u+1) 1 = u+1.
    assert_eq!(lv.max(u, u), u);
    assert_eq!(lv.max(LevelStore::ZERO, u), u);
    let u1 = lv.succ(u);
    assert_eq!(lv.max(u1, one), u1);
    // imax u 0 = 0, imax u (v+1) = max u (v+1).
    assert_eq!(lv.imax(u, LevelStore::ZERO), LevelStore::ZERO);
    let v1 = lv.succ(v);
    let expected = lv.max(u, v1);
    assert_eq!(lv.imax(u, v1), expected);
    // Equivalence up to normalization, and `geq`.
    let a = lv.max_raw(u, v);
    let b = lv.max_raw(v, u);
    assert!(a != b && lv.is_equiv(names, a, b));
    assert!(lv.geq(names, u1, u) && !lv.geq(names, u, u1));
    let shown = lv.max_raw(u1, v);
    // leap-elab's own notation, not Lean's printer.
    assert_eq!(lv.display(names, shown), "(max u+1 v)");
    // Instantiating parameters.
    let (un, vn): (Name, Name) = (names.of("u"), names.of("v"));
    assert_eq!(lv.instantiate(a, &[un, vn], &[one, one]), one);
    let list = lv.list(&[u, v1]);
    assert_eq!(lv.list_get(list), &[u, v1]);
    let _: Expr = Expr(0);
}
