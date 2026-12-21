use super::*;

fn setup() -> (Meta, u32, Expr, [Expr; 3]) {
    let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
    let prop = m.st.prop();
    let values = std::array::from_fn(|_| m.push_local_raw(Name::ANON, prop, None, BI::Default));
    let mv = m.new_mvar(prop, MKind::Natural);
    let E::MVar(id) = m.st.get(mv) else { unreachable!() };
    (m, id, mv, values)
}

#[test]
fn overwrite_restores_prior_assignment_and_invalidates_cached_instantiation() {
    let (mut m, id, mv, [p, q, _]) = setup();
    let empty = m.save();
    m.set_assignment(id, p);
    assert_eq!(m.instantiate_mvars(mv), p);
    assert_eq!(m.whnf(mv).unwrap(), p);
    let assigned = m.save();
    let (epoch, undo) = (m.assign_epoch, m.undo_epoch);
    m.set_assignment(id, q);
    assert!(m.assign_epoch > epoch && m.undo_epoch > undo);
    assert_eq!(m.instantiate_mvars(mv), q);
    assert_eq!(m.whnf(mv).unwrap(), q);
    m.restore(assigned);
    assert_eq!(m.assignment(id), Some(p));
    assert_eq!(m.instantiate_mvars(mv), p);
    assert_eq!(m.whnf(mv).unwrap(), p);
    m.restore(empty);
    assert_eq!(m.assignment(id), None);
}

#[test]
fn overwrite_snapshot_replay_invalidates_parent_caches() {
    let (mut m, id, mv, [p, q, r]) = setup();
    m.set_assignment(id, p);
    let base = m.save();
    m.set_assignment(id, q);
    let parent = m.snapshot(&base);
    m.goto(&base, &parent);
    m.set_assignment(id, r);
    let child = m.snapshot(&base);
    m.goto(&base, &parent);
    assert_eq!(m.instantiate_mvars(mv), q);
    assert_eq!(m.whnf(mv).unwrap(), q);
    let (epoch, undo) = (m.assign_epoch, m.undo_epoch);
    // The parent is already active: replaying the child does not restore any trail entries first.
    m.goto(&base, &child);
    assert!(m.assign_epoch > epoch && m.undo_epoch > undo);
    assert_eq!(m.instantiate_mvars(mv), r);
    assert_eq!(m.whnf(mv).unwrap(), r);
    m.restore(base);
    assert_eq!(m.assignment(id), Some(p));
    assert_eq!(m.instantiate_mvars(mv), p);
}

#[test]
fn applied_instantiation_tracks_assignments_and_restores_shared_prefixes() {
    let (mut m, id, mv, [f, p, q]) = setup();
    let prefix = m.st.app(f, mv);
    let applied = m.st.app(prefix, prefix);
    let base = m.save();
    for value in [p, q] {
        m.set_assignment(id, value);
        let prefix = m.st.app(f, value);
        let expected = m.st.app(prefix, prefix);
        assert_eq!(m.instantiate_mvars(applied), expected);
    }
    m.restore(base);
    assert_eq!(m.instantiate_mvars(applied), applied);
    let arg = m.st.app(mv, p);
    let prop = m.st.prop();
    let body = m.st.bvar(0);
    let identity = m.st.lam(Name::ANON, BI::Default, prop, body);
    m.set_assignment(id, identity);
    assert_eq!(m.instantiate_mvars(arg), p);
}

#[test]
fn later_assignments_restart_instantiation_at_the_original_application() {
    let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
    let prop = m.st.prop();
    let a = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let zero = m.st.bvar(0);
    let identity = m.st.lam(Name::ANON, BI::Default, prop, zero);
    let arrow = m.st.pi(Name::ANON, BI::Default, prop, prop);
    let argument = m.new_mvar(arrow, MKind::Natural);
    let function_type = m.st.pi(Name::ANON, BI::Default, arrow, arrow);
    let function = m.new_mvar(function_type, MKind::Natural);
    let E::MVar(function_id) = m.st.get(function) else { unreachable!() };
    let outer_identity = m.st.lam(Name::ANON, BI::Default, arrow, zero);
    m.assign(function_id, outer_identity);
    let original = m.st.apps(function, &[argument, a]);
    let first = m.st.app(argument, a);
    assert_eq!(m.instantiate_mvars(original), first);
    let E::MVar(argument_id) = m.st.get(argument) else { unreachable!() };
    m.assign(argument_id, identity);
    let expected = m.st.app(identity, a);
    assert_eq!(m.instantiate_mvars(original), expected);
    assert_eq!(m.instantiate_mvars(first), a);
}

#[test]
fn assignments_since_a_save_survive_undoing_below_it() {
    let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
    let prop = m.st.prop();
    let ids: Vec<u32> = (0..4).map(|_| {
        let e = m.new_mvar(prop, MKind::Natural);
        let E::MVar(i) = m.st.get(e) else { unreachable!() };
        i
    }).collect();
    m.assign(ids[0], prop);
    let early = m.save();
    m.assign(ids[1], prop);
    let saved = m.save();
    assert_eq!(m.assigned_since(&saved, usize::MAX), Some(vec![]));
    m.assign(ids[2], prop);
    assert_eq!(m.assigned_since(&saved, usize::MAX), Some(vec![ids[2]]));
    // Undoing below the save point: what is assigned now is still on the trail past the lowest point.
    m.restore(early);
    m.assign(ids[3], prop);
    let since = m.assigned_since(&saved, usize::MAX).unwrap();
    assert!(since.contains(&ids[3]) && !since.contains(&ids[2]));
    assert_eq!(m.assigned_since(&saved, 0), None);
}

#[test]
fn inferred_pi_sort_tracks_assignments_in_the_domain_declaration() {
    let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
    let u = m.new_lmvar();
    let LNode::MVar(id) = m.st.lv.get(u) else { unreachable!() };
    let sort = m.st.sort(u);
    let alpha = m.push_local_raw(Name::ANON, sort, None, BI::Default);
    let prop = m.st.prop();
    let pi = m.st.pi(Name::ANON, BI::Default, alpha, prop);
    let saved = m.save();
    let one = m.st.lv.one();
    let two = m.st.lv.succ(one);
    m.lassign_set(id, two);
    // `inferForallType` normalizes the level without substituting level assignments.
    let level = m.get_level(pi).unwrap();
    assert!(m.st.lv.has_mvar(level));
    assert_eq!(m.normalize_level(level), two);
    m.restore(saved);
    m.lassign_set(id, one);
    let level = m.get_level(pi).unwrap();
    assert_eq!(m.normalize_level(level), one);
    // A function whose declared type is assigned differently on each branch.
    let ty = m.st.sort(one);
    let t = m.new_mvar(ty, MKind::Natural);
    let E::MVar(t_id) = m.st.get(t) else { unreachable!() };
    let f = m.push_local_raw(Name::ANON, t, None, BI::Default);
    let app = m.st.app(f, prop);
    let saved = m.save();
    let to_prop = m.st.pi(Name::ANON, BI::Default, ty, prop);
    m.assign(t_id, to_prop);
    assert_eq!(m.infer(app).unwrap(), prop);
    m.restore(saved);
    let to_type = m.st.pi(Name::ANON, BI::Default, ty, ty);
    m.assign(t_id, to_type);
    assert_eq!(m.infer(app).unwrap(), ty);
}

#[test]
fn named_hole_reuses_tactic_metavariable_and_restores_shadowed_names() {
    let (mut m, _, _, [p, q, _]) = setup();
    let prop = m.st.prop();
    let name = m.st.names.of("x");
    let empty = m.save();
    let x = m.new_mvar_in(prop, m.lctx, MKind::Natural, name);
    let E::MVar(id) = m.st.get(x) else { unreachable!() };
    m.assign(id, p);
    assert_eq!(m.synthetic_hole(name, None).unwrap(), x);
    let original = m.save();
    let y = m.new_mvar_in(prop, m.lctx, MKind::Natural, name);
    let E::MVar(yid) = m.st.get(y) else { unreachable!() };
    m.assign(yid, q);
    let later = m.snapshot(&original);
    m.restore(original.clone());
    assert_eq!(m.find_user_mvar(name), Some(id));
    m.goto(&original, &later);
    assert_eq!(m.find_user_mvar(name), Some(yid));
    m.restore(empty);
    assert_eq!(m.find_user_mvar(name), None);
}

#[test]
fn named_hole_in_a_smaller_context_reuses_only_well_formed_assignments() {
    let (mut m, _, _, [outer, _, _]) = setup();
    let prop = m.st.prop();
    let parent = m.lctx;
    let inner = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let child = m.lctx;
    let name = m.n("h");
    let hole = m.synthetic_hole(name, Some(prop)).unwrap();
    let E::MVar(id) = m.st.get(hole) else { unreachable!() };
    let open = m.save();
    m.assign(id, outer);
    m.lctx = parent;
    assert_eq!(m.synthetic_hole(name, None).unwrap(), outer);
    m.restore(open.clone());
    m.assign(id, inner);
    assert!(m.synthetic_hole(name, None).is_err());
    m.restore(open);
    let replacement = m.synthetic_hole(name, Some(prop)).unwrap();
    assert_ne!(hole, replacement);
    assert_eq!(m.assignment(id), Some(replacement));
    m.lctx = child;
    assert_eq!(m.synthetic_hole(name, None).unwrap(), replacement);
}

#[test]
fn named_hole_lookup_follows_case_tags_across_backtracking() {
    let (mut m, first, _, _) = setup();
    let tag = m.n("branch");
    let prop = m.st.prop();
    m.set_mvar_user_name(first, tag);
    let second = m.new_mvar_in(prop, m.lctx, MKind::SyntheticOpaque, tag);
    let E::MVar(second) = m.st.get(second) else { unreachable!() };
    let saved = m.save();
    m.set_mvar_user_name(first, tag);
    assert_eq!(m.find_user_mvar(tag), Some(first));
    m.set_mvar_user_name(first, Name::ANON);
    let closed = m.snapshot(&saved);
    assert_eq!(m.find_user_mvar(tag), None);
    m.restore(saved.clone());
    assert_eq!(m.mdecl(first).user_name, tag);
    assert_eq!(m.find_user_mvar(tag), Some(second));
    m.goto(&saved, &closed);
    assert_eq!(m.mdecl(first).user_name, Name::ANON);
    assert_eq!(m.find_user_mvar(tag), None);
}

#[test]
fn occurs_check_follows_delayed_chains_and_visits_assigned_arguments() {
    let (mut m, needle, argument, [p, _, _]) = setup();
    let prop = m.st.prop();
    let arrow = m.st.pi(Name::ANON, BI::Default, prop, prop);
    let function = m.new_mvar(arrow, MKind::Natural);
    let E::MVar(fid) = m.st.get(function) else { unreachable!() };
    let constant = m.st.lam(Name::ANON, BI::Default, prop, p);
    m.assign(fid, constant);
    let application = m.st.app(function, argument);
    assert_eq!(m.instantiate_mvars(application), p);
    assert!(m.occurs_mvar(needle, application));

    let [first, second, third] = std::array::from_fn(|_| {
        let e = m.new_mvar(prop, MKind::SyntheticOpaque);
        let E::MVar(id) = m.st.get(e) else { unreachable!() };
        id
    });
    let root = m.st.mvar(first);
    m.assign_delayed(first, vec![], second);
    m.assign_delayed(second, vec![], third);
    let saved = m.save();
    m.assign(third, application);
    assert!(m.occurs_mvar(needle, root));
    m.restore(saved);
    assert!(!m.occurs_mvar(needle, root));
    assert!(m.occurs_mvar(third, root));
}

#[test]
fn captured_universe_binding_replays_before_and_after_assignment() {
    let (mut m, ..) = setup();
    let u = m.new_lmvar();
    let LNode::MVar(id) = m.st.lv.get(u) else { unreachable!() };
    let sort = m.st.sort(u);
    let one = m.st.lv.one();
    let ty = m.st.sort(one);
    m.lassign_set(id, one);
    let assigned = m.save();
    m.set_level_assignment(id, None);
    let open = m.snapshot(&assigned);
    assert_eq!(m.instantiate_mvars(sort), sort);
    m.goto(&assigned, &open);
    m.lassign_set(id, Level(0));
    let zero = m.snapshot(&assigned);
    m.goto(&assigned, &open);
    assert_eq!(m.instantiate_mvars(sort), sort);
    m.goto(&assigned, &zero);
    let prop = m.st.prop();
    assert_eq!(m.instantiate_mvars(sort), prop);
    m.restore(assigned);
    assert_eq!(m.instantiate_mvars(sort), ty);
}

/// A held point comes back after the trail left it, however often and from whichever branch: from an earlier state, a
/// later one on another branch, and its own descendant; a dropped one is not kept.
#[test]
fn held_points_return_after_the_trail_leaves_them() {
    let (mut m, id, mv, [p, q, r]) = setup();
    let prop = m.st.prop();
    let other = m.new_mvar(prop, MKind::Natural);
    let E::MVar(other) = m.st.get(other) else { unreachable!() };
    let start = m.point();
    m.assign(id, p);
    let first = m.point();
    m.assign(other, q);
    let second = m.point();
    let dropped = m.point();
    drop(dropped);
    // Back to the start: the later points become branches.
    assert!(!m.goto_point(&start));
    assert_eq!((m.assignment(id), m.assignment(other)), (None, None));
    assert_eq!(m.points.len(), 1);
    m.set_assignment(id, r);
    let third = m.point();
    assert!(m.goto_point(&second));
    assert_eq!((m.assignment(id), m.assignment(other)), (Some(p), Some(q)));
    assert_eq!(m.instantiate_mvars(mv), p);
    // The branch the trail left for `second` comes back too.
    assert!(m.goto_point(&third));
    assert_eq!((m.assignment(id), m.assignment(other)), (Some(r), None));
    assert!(m.goto_point(&first));
    assert_eq!((m.assignment(id), m.assignment(other)), (Some(p), None));
    // A state the trail holds again restores by a save point.
    let again = m.point();
    m.assign(other, r);
    assert!(!m.goto_point(&again));
    assert_eq!((m.assignment(id), m.assignment(other)), (Some(p), None));
    assert!(m.goto_point(&second));
    assert_eq!((m.assignment(id), m.assignment(other)), (Some(p), Some(q)));
    let origin = m.origin();
    m.restore(origin);
    assert!(m.goto_point(&third));
    assert_eq!(m.assignment(id), Some(r));
}

/// A restore undoes the metavariables made since its save point; returning to a held point does not.
#[test]
fn restores_undo_the_metavariables_made_since() {
    let (mut m, _, _, _) = setup();
    let prop = m.st.prop();
    let new_id = |m: &mut Meta| { let e = m.new_mvar(prop, MKind::Natural); let E::MVar(i) = m.st.get(e) else { unreachable!() }; i };
    let kept = new_id(&mut m);
    let saved = m.save();
    let point = m.point();
    let a = new_id(&mut m);
    let b = new_id(&mut m);
    m.restore(saved);
    assert!(!m.undone.0.contains(kept) && m.undone.0.contains(a) && m.undone.0.contains(b));
    let c = new_id(&mut m);
    m.goto_point(&point);
    assert!(!m.undone.0.contains(c));
    let saved = m.save();
    let d = new_id(&mut m);
    m.restore(saved);
    assert!(m.undone.0.contains(d) && !m.undone.0.contains(c) && m.undone.0.contains(a));
}

/// A state grew since a saved one when it only made metavariables and assigned some anew; undoing, assigning one of
/// the saved state's again or renaming one is not growing, nor is a restore that undid one of its metavariables
/// without going below its trail.
#[test]
fn growth_since_a_saved_state_is_new_metavariables_and_assignments() {
    let (mut m, _, _, _) = setup();
    let prop = m.st.prop();
    let new_id = |m: &mut Meta| { let e = m.new_mvar(prop, MKind::Natural); let E::MVar(i) = m.st.get(e) else { unreachable!() }; i };
    let before = m.save();
    let made = new_id(&mut m);
    let s = m.save();
    let undone = m.undone_below(&s);
    assert!(m.grew_since(&s, &undone));
    let a = new_id(&mut m);
    m.assign(made, prop);
    m.assign(a, prop);
    assert!(m.grew_since(&s, &undone));
    let fresh = m.st.names.of("fresh");
    m.set_mvar_user_name(a, fresh);
    assert!(m.grew_since(&s, &undone));
    let t = m.save();
    let renamed = m.st.names.of("renamed");
    m.set_mvar_user_name(made, renamed);
    assert!(!m.grew_since(&s, &undone));
    m.restore(t.clone());
    let other = m.st.sort(crate::level::Level(0));
    m.reassign_pub(made, other);
    assert!(!m.grew_since(&s, &undone));
    m.restore(t);
    assert!(m.grew_since(&s, &undone));
    m.restore(s.clone());
    assert!(m.grew_since(&s, &undone));
    // Back to before `made`, with no assignment between: the trail stays, the metavariable goes.
    m.restore(before);
    assert!(!m.grew_since(&s, &undone));
}

/// Going to a branch's snapshot (an overloaded alternative chosen after the restores that tried the others) brings
/// back its metavariables, as Lean's restored context has them: those it made are no longer undone, while those a
/// restore inside it undid and those of a later branch stay undone.
#[test]
fn goto_a_snapshot_brings_back_its_metavariables() {
    let (mut m, _, _, _) = setup();
    let prop = m.st.prop();
    let new_id = |m: &mut Meta| { let e = m.new_mvar(prop, MKind::Natural); let E::MVar(i) = m.st.get(e) else { unreachable!() }; i };
    let base = m.save();
    let first = new_id(&mut m);
    m.restore(base.clone());
    let kept = new_id(&mut m);
    let inner = m.save();
    let dropped = new_id(&mut m);
    m.restore(inner);
    let assigned = new_id(&mut m);
    m.assign(assigned, prop);
    let snap = m.snapshot(&base);
    m.restore(base.clone());
    let later = new_id(&mut m);
    m.restore(base.clone());
    assert!([first, kept, dropped, assigned, later].iter().all(|&i| m.undone.0.contains(i)));
    m.goto(&base, &snap);
    assert!(!m.undone.0.contains(kept) && !m.undone.0.contains(assigned) && m.is_assigned(assigned));
    assert!(m.undone.0.contains(first) && m.undone.0.contains(dropped) && m.undone.0.contains(later));
}

/// Setting the undone IDs of a span keeps the ranges outside it and joins those that touch it.
#[test]
fn undone_span_replaces_only_its_ids() {
    let mut u = Undone::default();
    u.undo(2, 4);
    u.undo(6, 12);
    u.undo(14, 16);
    u.set_span(&UndoneSpan { lo: 3, hi: 10, undone: vec![(5, 7)] });
    assert_eq!(u.0, vec![(2, 3), (5, 7), (10, 12), (14, 16)]);
    u.set_span(&UndoneSpan { lo: 3, hi: 5, undone: vec![(3, 5)] });
    assert_eq!(u.0, vec![(2, 7), (10, 12), (14, 16)]);
    assert_eq!(u.span(4, 11).undone, vec![(4, 7), (10, 11)]);
}

#[test]
fn two_pass_normalizes_direct_assignments_without_compressing_delayed() {
    let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
    let prop = m.st.prop();
    let p_to_p = m.st.pi(Name::ANON, BI::Default, prop, prop);
    let bin_ty = m.st.pi(Name::ANON, BI::Default, prop, p_to_p);
    let f = m.push_local_raw(Name::ANON, bin_ty, None, BI::Default);
    let a = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let b = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let x = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let E::FVar(x_id) = m.st.get(x) else { unreachable!() };
    let u_name = m.st.names.of("u");
    let u_let = m.push_local_raw(u_name, prop, Some(a), BI::Default);
    let E::FVar(u_id) = m.st.get(u_let) else { unreachable!() };

    let m_direct = m.new_mvar(prop, MKind::Natural);
    let E::MVar(direct_id) = m.st.get(m_direct) else { unreachable!() };
    m.assign(direct_id, a);

    let d_inner = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(d_inner_id) = m.st.get(d_inner) else { unreachable!() };
    let p_inner = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(p_inner_id) = m.st.get(p_inner) else { unreachable!() };
    m.assign_delayed(d_inner_id, vec![x_id], p_inner_id);
    m.assign(p_inner_id, x);

    let d_app = m.st.app(d_inner, b);
    let m_outer = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(outer_id) = m.st.get(m_outer) else { unreachable!() };
    let raw_body = m.st.apps(f, &[d_app, m_direct]);
    m.assign(outer_id, raw_body);

    let saved = m.save();
    let inst = m.instantiate_mvars(m_outer);
    let exp_ba = m.st.apps(f, &[b, a]);
    let exp_da = m.st.apps(f, &[d_app, a]);
    assert_eq!(inst, exp_ba);
    // Pass 1 wrote back the direct assignment `?m_direct -> a`, while Pass 2 suppressed write-back
    // of the delayed application `?d_inner b` so `m_outer`'s stored assignment retains `?d_inner`.
    assert_eq!(m.assignment(outer_id), Some(exp_da));

    // `mk_binding_vars` (`used_let_only: true`) still sees the delayed syntheticOpaque MVar inside
    // `m_outer`'s stored assignment and therefore preserves `let u := a`, matching stock Lean.
    let kept = m
        .mk_binding_vars(
            &[crate::meta::binding::Bound::FVar(u_id)],
            m_outer,
            crate::meta::binding::BindingOpts {
                lambda: false,
                used_only: false,
                used_let_only: true,
                eta_reduce: false,
                generalize_nondep: true,
                mvar_bi: BI::Implicit,
            },
            &[],
        )
        .unwrap();
    assert!(matches!(m.st.get(kept), E::Let(..)), "expected unused let to be preserved across delayed syntheticOpaque mvar");

    // `restore` rolls back Pass 1 write-back and invalidates `imv_memo`.
    m.restore(saved);
    assert_eq!(m.assignment(outer_id), Some(raw_body));
    m.set_assignment(direct_id, b);
    let exp_bb = m.st.apps(f, &[b, b]);
    let exp_db = m.st.apps(f, &[d_app, b]);
    assert_eq!(m.instantiate_mvars(m_outer), exp_bb);
    assert_eq!(m.assignment(outer_id), Some(exp_db));
}

#[test]
fn pass2_outer_mode_writes_back_non_resolvable_delayed_pending_while_inner_suppresses() {
    let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
    let prop = m.st.prop();
    let un_ty = m.st.pi(Name::ANON, BI::Default, prop, prop);
    let bin_ty = m.st.pi(Name::ANON, BI::Default, prop, un_ty);
    let f = m.push_local_raw(Name::ANON, bin_ty, None, BI::Default);
    let g = m.push_local_raw(Name::ANON, un_ty, None, BI::Default);
    let a = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let x = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let y = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let E::FVar(x_id) = m.st.get(x) else { unreachable!() };
    let E::FVar(y_id) = m.st.get(y) else { unreachable!() };

    // Resolvable inner delayed MVar: `?d_inner [y] := ?p_inner`, `?p_inner := g y`.
    let d_inner = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(d_inner_id) = m.st.get(d_inner) else { unreachable!() };
    let p_inner = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(p_inner_id) = m.st.get(p_inner) else { unreachable!() };
    m.assign_delayed(d_inner_id, vec![y_id], p_inner_id);
    let gy = m.st.app(g, y);
    m.assign(p_inner_id, gy);

    // 1. Non-resolvable outer delayed MVar (contains unassigned `?u`): Pass 2 runs in outer mode
    // (`MutualDef.mkInitialUsedFVarsMap` pattern) and writes back resolved `?d_inner a -> g a` into `?p_outer`.
    let unassigned = m.new_mvar(prop, MKind::Natural);
    let d_outer = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(d_outer_id) = m.st.get(d_outer) else { unreachable!() };
    let p_outer = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(p_outer_id) = m.st.get(p_outer) else { unreachable!() };
    m.assign_delayed(d_outer_id, vec![x_id], p_outer_id);
    let d_inner_a = m.st.app(d_inner, a);
    let p_outer_orig = m.st.apps(f, &[d_inner_a, unassigned]);
    m.assign(p_outer_id, p_outer_orig);

    let saved = m.save();
    let outer_app = m.st.app(d_outer, a);
    assert_eq!(m.instantiate_mvars(outer_app), outer_app);
    let ga = m.st.app(g, a);
    let exp_outer_wb = m.st.apps(f, &[ga, unassigned]);
    assert_eq!(
        m.assignment(p_outer_id),
        Some(exp_outer_wb),
        "Pass 2 outer mode must write back resolved inner delayed MVar into non-resolvable pending goal"
    );
    m.restore(saved);
    assert_eq!(m.assignment(p_outer_id), Some(p_outer_orig));

    // 2. Resolvable outer delayed MVar: Pass 2 enters inner mode (`fvar_subst` non-empty) and
    // suppresses write-back on both `?p_res` and `?p_inner`.
    let d_res = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(d_res_id) = m.st.get(d_res) else { unreachable!() };
    let p_res = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(p_res_id) = m.st.get(p_res) else { unreachable!() };
    m.assign_delayed(d_res_id, vec![x_id], p_res_id);
    let d_inner_x = m.st.app(d_inner, x);
    let p_res_orig = m.st.apps(f, &[d_inner_x, x]);
    m.assign(p_res_id, p_res_orig);

    let res_app = m.st.app(d_res, a);
    let exp_res = m.st.apps(f, &[ga, a]);
    assert_eq!(m.instantiate_mvars(res_app), exp_res);
    assert_eq!(m.assignment(p_res_id), Some(p_res_orig), "inner mode must not write back into resolvable pending goal");
    assert_eq!(m.assignment(p_inner_id), Some(gy), "inner mode must not write back into nested pending goal");
}

#[test]
fn pass2_shared_and_nested_delayed_under_two_substitutions_binders_and_memo_hits() {
    let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
    let prop = m.st.prop();
    let un_ty = m.st.pi(Name::ANON, BI::Default, prop, prop);
    let bin_ty = m.st.pi(Name::ANON, BI::Default, prop, un_ty);
    let pair = m.push_local_raw(Name::ANON, bin_ty, None, BI::Default);
    let g = m.push_local_raw(Name::ANON, un_ty, None, BI::Default);
    let a = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let b = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let x = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let y = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let E::FVar(x_id) = m.st.get(x) else { unreachable!() };
    let E::FVar(y_id) = m.st.get(y) else { unreachable!() };

    // Shared inner delayed MVar `?d_mid [y] := ?p_mid`, `?p_mid := g y`.
    let d_mid = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(d_mid_id) = m.st.get(d_mid) else { unreachable!() };
    let p_mid = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(p_mid_id) = m.st.get(p_mid) else { unreachable!() };
    m.assign_delayed(d_mid_id, vec![y_id], p_mid_id);
    let gy = m.st.app(g, y);
    m.assign(p_mid_id, gy);

    // Outer delayed MVar `?d_outer [x] := ?p_outer`, `?p_outer := pair (?d_mid x) (fun (_ : Prop) => ?d_mid x)`.
    let d_outer = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(d_outer_id) = m.st.get(d_outer) else { unreachable!() };
    let p_outer = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(p_outer_id) = m.st.get(p_outer) else { unreachable!() };
    m.assign_delayed(d_outer_id, vec![x_id], p_outer_id);
    let d_mid_x = m.st.app(d_mid, x);
    let under_lam = m.st.lam(Name::ANON, BI::Default, prop, d_mid_x);
    let p_outer_val = m.st.apps(pair, &[d_mid_x, under_lam]);
    m.assign(p_outer_id, p_outer_val);

    // Evaluate `?d_outer` under TWO distinct substitutions (including a loose `BVar(0)` under a binder)
    // in one shared expression so `ScopeCache` and `LiftCache` are both exercised.
    let b0 = m.st.bvar(0);
    let b1 = m.st.bvar(1);
    let call_a = m.st.app(d_outer, a);
    let call_b = m.st.app(d_outer, b);
    let call_b0 = m.st.app(d_outer, b0);
    let call_bvar = m.st.lam(Name::ANON, BI::Default, prop, call_b0);
    let two_calls = m.st.apps(pair, &[call_a, call_b]);
    let root = m.st.apps(pair, &[two_calls, call_bvar]);

    let ga = m.st.app(g, a);
    let gb = m.st.app(g, b);
    let lam_ga = m.st.lam(Name::ANON, BI::Default, prop, ga);
    let lam_gb = m.st.lam(Name::ANON, BI::Default, prop, gb);
    let exp_a = m.st.apps(pair, &[ga, lam_ga]);
    let exp_b = m.st.apps(pair, &[gb, lam_gb]);
    let gb0 = m.st.app(g, b0);
    let gb1 = m.st.app(g, b1);
    let lam_gb1 = m.st.lam(Name::ANON, BI::Default, prop, gb1);
    let pair_gb = m.st.apps(pair, &[gb0, lam_gb1]);
    let exp_bvar = m.st.lam(Name::ANON, BI::Default, prop, pair_gb);
    let exp_ab = m.st.apps(pair, &[exp_a, exp_b]);
    let expected = m.st.apps(pair, &[exp_ab, exp_bvar]);

    // First call computes Pass 1 + Pass 2 and populates `imv_memo` with `used_delayed = true`.
    assert_eq!(m.instantiate_mvars(root), expected);
    // Second call hits `imv_memo` directly.
    assert_eq!(m.instantiate_mvars(root), expected);
    assert_eq!(m.assignment(p_outer_id), Some(p_outer_val));
    assert_eq!(m.assignment(p_mid_id), Some(gy));

    // Verify `imv_memo` entry with `used_delayed = true` is NOT reused by Pass 1 when `m1` is
    // referenced inside another direct MVar `m2`, and verify `TCache` hit on shared DAG subterm `shared`.
    let m1 = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(m1_id) = m.st.get(m1) else { unreachable!() };
    let d_mid_a = m.st.app(d_mid, a);
    m.assign(m1_id, d_mid_a);
    assert_eq!(m.instantiate_mvars(m1), ga);
    assert_eq!(m.assignment(m1_id), Some(d_mid_a));

    let m_dir = m.new_mvar(prop, MKind::Natural);
    let E::MVar(m_dir_id) = m.st.get(m_dir) else { unreachable!() };
    m.assign(m_dir_id, b);

    let shared = m.st.apps(pair, &[m1, m_dir]);
    let m2 = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(m2_id) = m.st.get(m2) else { unreachable!() };
    let m2_orig = m.st.apps(pair, &[shared, shared]);
    m.assign(m2_id, m2_orig);

    let shared_norm = m.st.apps(pair, &[d_mid_a, b]);
    let shared_res = m.st.apps(pair, &[ga, b]);
    let exp_m2_res = m.st.apps(pair, &[shared_res, shared_res]);
    let exp_m2_wb = m.st.apps(pair, &[shared_norm, shared_norm]);
    assert_eq!(m.instantiate_mvars(m2), exp_m2_res);
    // Pass 1 normalized `?m_dir -> b` and expanded direct `?m1 -> ?d_mid a`, while preserving `?d_mid a`!
    assert_eq!(m.assignment(m2_id), Some(exp_m2_wb));
}
