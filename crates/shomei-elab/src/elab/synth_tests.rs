use super::{Elab, SynthKind};
use crate::{
    core::Core,
    env::{Const, Env, Kind, Store},
    expr::{BI, E},
    info::ClassInfo,
    meta::{MKind, Meta, synth::Cached},
};

#[test]
fn pending_instance_assignment_keeps_its_local_context() {
    let mut m = Meta::new(Store::empty(), Env::from_consts(vec![]), Default::default());
    let prop = m.st.prop();
    let one = m.st.lv.of_nat(1);
    let ty = m.st.sort(one);
    let class = m.n("Class");
    m.env.push(Const { name: class, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false });
    m.info.classes.insert(class, ClassInfo::default());
    let class_expr = m.st.cnst(class, &[]);
    let instance = m.n("instance");
    m.env.push(Const { name: instance, lparams: vec![], ty: class_expr, kind: Kind::Axiom, unsafe_: false });
    let value = m.st.cnst(instance, &[]);
    m.synth.cache.insert((m.synth.view, vec![], class_expr, 0, m.synth_cache_flags()), Some(Cached { expr: value, num_mvars: 0, lparams: vec![] }));
    let (x_name, i_name, h_name) = (m.n("x"), m.n("i"), m.n("h"));
    let zero = m.st.bvar(0);
    let body = m.st.pi(h_name, BI::Default, zero, class_expr);
    let body = m.st.mk(E::Let(i_name, prop, zero, body, false));
    let function_type = m.st.pi(x_name, BI::Default, prop, body);
    let function = m.new_mvar(function_type, MKind::Synthetic);
    let E::MVar(function_id) = m.st.get(function) else { unreachable!() };
    let outer = m.lctx();
    let x = m.push_local_raw(x_name, prop, None, BI::Default);
    let i = m.push_local_raw(i_name, prop, Some(x), BI::Default);
    let h = m.push_local_raw(h_name, i, None, BI::Default);
    let pending = m.new_mvar(class_expr, MKind::Synthetic);
    let E::MVar(pending_id) = m.st.get(pending) else { unreachable!() };
    let application = m.st.apps(function, &[x, h]);
    m.assign(pending_id, application);
    m.set_lctx(outer);
    let mut e = Elab::new(m);
    e.register_instance_mvar(pending_id, None);
    assert!(e.synthesize_one(pending_id, false).unwrap());
    assert_eq!(e.m.lctx(), outer);
    let body = e.m.st.lam(h_name, BI::Default, zero, value);
    let body = e.m.st.mk(E::Let(i_name, prop, zero, body, false));
    let expected = e.m.st.lam(x_name, BI::Default, prop, body);
    assert_eq!(e.m.assignment(function_id), Some(expected));
}
