//! M0.1 gate, storage part (`roadmap/milestones.md`):
//! terms with the same structure have the same index, an index does not
//! depend on source positions, and truncating the scratch tier or branching
//! and releasing proof states never disturbs the persistent tier.

use shomei_store::{BinderInfo, ExprId, FVarId, LevelId, MVarId, Scratch, Store, Terms, debug_expr};
use std::sync::Arc;

/// `∀ {α : Sort u} (a : α), @Eq.{u} α a a`
fn eq_refl_type(t: &mut Terms<'_>) -> ExprId {
    let s = t.store;
    let u = s.levels.param(&s.names, s.names.dotted("u"));
    let sort_u = t.sort(u);
    let eq = t.const_with(s.names.dotted("Eq"), &[u]);
    let (alpha, a) = (t.bvar(1), t.bvar(0));
    let body = t.apps(eq, &[alpha, a, a]);
    let alpha0 = t.bvar(0);
    let inner = t.pi(s.names.dotted("a"), BinderInfo::Default, alpha0, body);
    t.pi(s.names.dotted("α"), BinderInfo::Implicit, sort_u, inner)
}

#[test]
fn same_structure_has_the_same_index() {
    let store = Store::new();
    let mut t = Terms::new(&store);
    let first = eq_refl_type(&mut t);
    let second = eq_refl_type(&mut t);
    assert_eq!(first, second);
    assert!(first.is_scratch());

    // Binder names and binder information are part of the structure.
    let nat = t.const_with(store.names.dotted("Nat"), &[]);
    let x0 = t.bvar(0);
    let by_x = t.lam(store.names.dotted("x"), BinderInfo::Default, nat, x0);
    let by_y = t.lam(store.names.dotted("y"), BinderInfo::Default, nat, x0);
    let implicit = t.lam(store.names.dotted("x"), BinderInfo::Implicit, nat, x0);
    assert_ne!(by_x, by_y);
    assert_ne!(by_x, implicit);
    // Lean's hash ignores both.
    assert_eq!(t.node(by_x).hash, t.node(by_y).hash);
    assert_eq!(t.node(by_x).hash, t.node(implicit).hash);
}

#[test]
fn an_index_does_not_depend_on_where_the_term_was_written() {
    // The only way to make a term is from its structure: there is no
    // position or diagnostic argument anywhere in the interface.  Two
    // workers that elaborate the same statement at different places of a
    // file therefore promote it to the same persistent index.
    let store = Store::new();
    let p1 = {
        let mut t = Terms::new(&store);
        let filler = t.nat(12345); // unrelated work before the statement
        let _ = t.app(filler, filler);
        let e = eq_refl_type(&mut t);
        t.promote(e)
    };
    let p2 = {
        let mut t = Terms::new(&store);
        let e = eq_refl_type(&mut t);
        t.promote(e)
    };
    assert_eq!(p1, p2);
    assert!(p1.is_persistent());

    // Once persistent, the term is found again instead of being rebuilt.
    let mut t = Terms::new(&store);
    assert_eq!(eq_refl_type(&mut t), p1);
    assert_eq!(t.scratch().len(), 0);
}

#[test]
fn truncating_the_scratch_tier_keeps_persistent_terms() {
    let store = Store::new();
    let mut t = Terms::new(&store);
    let stmt = eq_refl_type(&mut t);
    let kept = t.promote(stmt);
    let printed = debug_expr(&t, kept);
    let persistent_before = store.persistent_len();

    let mark = t.mark();
    let m = t.mvar(MVarId(0));
    let x = t.fvar(FVarId(7));
    let junk = t.app(m, x);
    let junk2 = t.app(kept, junk);
    assert!(junk2.is_scratch());
    assert!(t.node(junk2).has_expr_mvar() && t.node(junk2).has_fvar());
    t.truncate(mark);

    // The persistent term is intact and no scratch node leaked into it.
    assert_eq!(debug_expr(&t, kept), printed);
    assert_eq!(store.persistent_len(), persistent_before);
    assert_eq!(printed, "(∀ {α : Sort u}, (∀ (a : #0), (Eq.{u} #1 #0 #0)))");

    // The scratch tier is reusable: the same nodes get the same indices again.
    let m2 = t.mvar(MVarId(0));
    assert_eq!(m2, m);
    t.reset();
    assert_eq!(t.scratch().len(), 0);
    assert_eq!(debug_expr(&t, kept), printed);
}

#[test]
fn proof_states_branch_and_release_without_touching_persistent_terms() {
    let store = Store::new();
    let goal_type = {
        let mut t = Terms::new(&store);
        let e = eq_refl_type(&mut t);
        t.promote(e)
    };
    let persistent_before = store.persistent_len();

    // A proof state: a goal metavariable applied to a hypothesis.
    let mut t = Terms::new(&store);
    let goal = t.mvar(MVarId(1));
    let h = t.fvar(FVarId(1));
    let root_term = t.app(goal, h);
    let root = t.freeze();
    drop(t);

    // Two tactics tried on the same state.
    let mut left = Terms::with_scratch(&store, Scratch::on(&root));
    let mut right = Terms::with_scratch(&store, Scratch::on(&root));
    // Both see the state's terms under the same indices.
    assert_eq!(debug_expr(&left, root_term), "(?1 f1)");
    assert_eq!(debug_expr(&right, root_term), "(?1 f1)");
    assert_eq!(left.mvar(MVarId(1)), goal);

    let left_new = {
        let n = left.nat(1);
        left.app(root_term, n)
    };
    let right_new = {
        let n = right.nat(2);
        right.app(root_term, n)
    };
    // The branches allocate independently and do not see each other.
    assert_eq!(debug_expr(&left, left_new), "(?1 f1 1)");
    assert_eq!(debug_expr(&right, right_new), "(?1 f1 2)");
    let left_state = left.freeze();
    let right_state = right.freeze();
    assert_eq!(left_state.len(), root.len() + 2);
    assert_eq!(right_state.len(), root.len() + 2);

    // Releasing one branch leaves the other, the root and the persistent tier alone.
    drop(left);
    drop(left_state);
    let mut again = Terms::with_scratch(&store, Scratch::on(&right_state));
    assert_eq!(debug_expr(&again, right_new), "(?1 f1 2)");
    assert_eq!(debug_expr(&again, goal_type), "(∀ {α : Sort u}, (∀ (a : #0), (Eq.{u} #1 #0 #0)))");
    assert_eq!(store.persistent_len(), persistent_before);

    // A closed term built on a proof state can still be promoted.
    let closed = {
        let n = again.nat(2);
        again.app(goal_type, n)
    };
    let promoted = again.promote(closed);
    assert!(promoted.is_persistent());
    assert_eq!(store.persistent_len(), persistent_before + 2);
}

#[test]
fn region_chains_stay_short_over_many_steps() {
    let store = Store::new();
    let mut t = Terms::new(&store);
    let mut states = Vec::new();
    let mut acc = t.fvar(FVarId(0));
    let mut terms = vec![acc];
    for i in 0..1000u64 {
        let n = t.nat(i);
        acc = t.app(acc, n);
        terms.push(acc);
        states.push(t.freeze());
    }
    let last = states.last().unwrap();
    assert_eq!(last.len(), 2001);
    assert!(last.depth() <= 12, "chain depth {}", last.depth());
    // Every intermediate state still reads its own terms.
    for (i, state) in states.iter().enumerate().step_by(97) {
        let view = Terms::with_scratch(&store, Scratch::on(state));
        assert_eq!(view.app_num_args(terms[i + 1]), i + 1);
    }
    // Hash-consing sees through the whole chain.
    let mut cont = Terms::with_scratch(&store, Scratch::on(last));
    let n = cont.nat(999);
    assert_eq!(cont.app(terms[999], n), terms[1000]);
}

#[test]
fn promotion_from_many_threads_agrees() {
    let store = Arc::new(Store::new());
    let handles: Vec<_> = (0..8)
        .map(|_| {
            let store = store.clone();
            std::thread::spawn(move || {
                let mut out = Vec::new();
                let mut t = Terms::new(&store);
                for i in 0..2000u64 {
                    let n = t.nat(i % 500);
                    let c = t.const_with(store.names.dotted("f"), &[LevelId::ONE]);
                    let e = t.app(c, n);
                    out.push(t.promote(e));
                    if i % 100 == 0 {
                        t.reset();
                    }
                }
                out
            })
        })
        .collect();
    let results: Vec<Vec<ExprId>> = handles.into_iter().map(|h| h.join().unwrap()).collect();
    for r in &results[1..] {
        assert_eq!(r, &results[0]);
    }
    // 500 literals, 500 applications and the constant.
    assert_eq!(store.persistent_len(), 1001);
}

#[test]
fn hashes_and_data_match_lean() {
    // Values printed by Lean 4.36.0 for the same terms (`Expr.hash`, `Expr.data`).
    let store = Store::new();
    let names = &store.names;
    let mut t = Terms::new(&store);
    let u = store.levels.param(names, names.dotted("u"));
    let nat = t.const_with(names.dotted("Nat"), &[]);
    let list = t.const_with(names.dotted("List"), &[u]);
    let hash = |t: &Terms<'_>, e: ExprId| t.node(e).hash;
    assert_eq!(hash(&t, nat), 421340980);
    assert_eq!(hash(&t, list), 1574190384);
    let b0 = t.bvar(0);
    let b5 = t.bvar(5);
    assert_eq!(hash(&t, b0), 351589370);
    assert_eq!(hash(&t, b5), 936942905);
    assert_eq!(t.node(b5).data(), 105554053209401);
    let sort0 = t.sort(LevelId::ZERO);
    assert_eq!(hash(&t, sort0), 3944470172);
    let sort_u1 = t.sort(store.levels.succ(u));
    assert_eq!(hash(&t, sort_u1), 4105528776);
    assert_eq!(t.node(sort_u1).data(), 8800198550984);
    let list_nat = t.app(list, nat);
    assert_eq!(hash(&t, list_nat), 1716283657);
    let three = t.nat(3);
    assert_eq!(hash(&t, three), 3333531866);
    let abc = t.str_lit("abc");
    assert_eq!(hash(&t, abc), 1964374092);
    let lam = t.lam(names.dotted("x"), BinderInfo::Default, nat, b0);
    assert_eq!(hash(&t, lam), 951834654);
    let list_b0 = t.app(list, b0);
    let pi = t.pi(names.dotted("x"), BinderInfo::Implicit, nat, list_b0);
    assert_eq!(hash(&t, pi), 3080124900);
    assert_eq!(t.node(pi).data(), 8807763081700);
    let let_ = t.let_(names.dotted("x"), nat, three, b0, false);
    assert_eq!(hash(&t, let_), 1391303931);
    assert_eq!(t.node(let_).data(), 5686271227);
    let b2 = t.bvar(2);
    let proj = t.proj(names.dotted("Prod"), 1, b2);
    assert_eq!(hash(&t, proj), 2256260657);
    let empty_kv = store.intern_kv(&[]);
    let mdata = t.mdata(empty_kv, nat);
    assert_eq!(hash(&t, mdata), 987049764);
    let f = t.const_with(names.dotted("f"), &[]);
    let app2 = t.apps(f, &[lam, pi]);
    assert_eq!(hash(&t, app2), 3136775590);
    assert_eq!(t.node(app2).data(), 8812114699686);
    let big = t.nat_big(&(num_bigint::BigUint::from(1u8) << 70));
    assert_eq!(t.node(big).data(), 2218555982);
    // `mkNatLit 3` is `@OfNat.ofNat Nat 3 (instOfNatNat 3)`.
    let of_nat = t.const_with(names.dotted("OfNat.ofNat"), &[LevelId::ZERO]);
    let inst = t.const_with(names.dotted("instOfNatNat"), &[]);
    let inst3 = t.app(inst, three);
    let lit3 = t.apps(of_nat, &[nat, three, inst3]);
    assert_eq!(hash(&t, lit3), 1536587117);
}

#[test]
fn substitution_follows_lean() {
    let store = Store::new();
    let names = &store.names;
    let mut t = Terms::new(&store);
    let nat = t.const_with(names.dotted("Nat"), &[]);
    let f = t.const_with(names.dotted("f"), &[]);
    let (b0, b1, b2) = (t.bvar(0), t.bvar(1), t.bvar(2));
    let x = t.fvar(FVarId(10));
    let y = t.fvar(FVarId(11));

    // instantiate: #0 := x, #1 := y, #2 lowered to #0.
    let body = t.apps(f, &[b0, b1, b2]);
    let inst = t.instantiate(body, &[x, y]);
    assert_eq!(debug_expr(&t, inst), "(f fa fb #0)");
    let inst_rev = t.instantiate_rev(body, &[x, y]);
    assert_eq!(debug_expr(&t, inst_rev), "(f fb fa #0)");

    // Under a binder the substituted term is lifted.
    let under = t.lam(names.dotted("z"), BinderInfo::Default, nat, body);
    let open = t.app(f, b0);
    let inst_under = t.instantiate(under, &[open]);
    assert_eq!(debug_expr(&t, inst_under), "(fun (z : Nat), (f #0 (f #1) #1))");

    // abstract: the last variable becomes #0.
    let fxy = t.apps(f, &[x, y]);
    let lam_body = t.lam(names.dotted("z"), BinderInfo::Default, nat, fxy);
    let abs = t.abstract_fvars(lam_body, &[FVarId(10), FVarId(11)]);
    assert_eq!(debug_expr(&t, abs), "(fun (z : Nat), (f #2 #1))");
    let back = t.instantiate_rev(abs, &[x, y]);
    assert_eq!(back, lam_body);

    // lift and lower are inverse on the affected range.
    let lifted = t.lift_loose_bvars(body, 1, 3);
    assert_eq!(debug_expr(&t, lifted), "(f #0 #4 #5)");
    let lowered = t.lower_loose_bvars(lifted, 4, 3);
    assert_eq!(lowered, body);

    assert!(t.has_loose_bvar(under, 1));
    assert!(!t.has_loose_bvar(under, 2));
    assert!(t.has_fvar(fxy, FVarId(11)) && !t.has_fvar(fxy, FVarId(12)));

    // beta contracts as many lambdas as there are arguments.
    let k = {
        let inner = t.lam(names.dotted("b"), BinderInfo::Default, nat, b1);
        t.lam(names.dotted("a"), BinderInfo::Default, nat, inner)
    };
    let r = t.beta(k, &[x, y]);
    assert_eq!(r, x);
    let partial = t.beta(k, &[x]);
    assert_eq!(debug_expr(&t, partial), "(fun (b : Nat), fa)");
    let redex = t.apps(k, &[x, y, nat]);
    let hb = t.head_beta(redex);
    assert_eq!(debug_expr(&t, hb), "(fa Nat)");

    // Universe parameters.
    let u = store.levels.param(names, names.dotted("u"));
    let list_u = t.const_with(names.dotted("List"), &[u]);
    let sort_u = t.sort(u);
    let both = t.app(list_u, sort_u);
    let inst_u = t.instantiate_lparams(both, &[names.dotted("u")], &[LevelId::ONE]);
    assert_eq!(debug_expr(&t, inst_u), "(List.{1} Sort 1)");
}
