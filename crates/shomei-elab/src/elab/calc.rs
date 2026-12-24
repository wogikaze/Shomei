//! Elaboration shared by term and tactic `calc` (Lean.Elab.Calc).
use super::{Elab, SynthKind};
use super::log::Severity;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::level::Level;
use crate::meta::{err, Ex, LeanThrow, MKind, Msg, R};
use crate::meta::msg_data::MsgData;
use crate::name::Name;
use crate::syntax::{Node, Syntax};

pub(super) struct Step {
    term: Syntax,
    proof: Syntax,
}

/// Source references used by an immediate or postponed coercion failure.
#[derive(Clone, Debug)]
pub struct Endpoints {
    first: Syntax,
    last: Syntax,
}

impl<C: Core> Elab<C> {
    pub(super) fn elab_calc(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        self.with_ref(&stx.arg(0), |me| {
            let steps = me.calc_steps(&stx.arg(1))?;
            let (value, _) = me.elab_calc_steps(&steps)?;
            me.ensure_calc_type(&steps, expected, value)
        })
    }

    pub(super) fn calc_steps(&mut self, stx: &Syntax) -> R<Vec<Step>> {
        let first = stx.arg(0);
        if stx.kind() != self.n("Lean.calcSteps") || first.kind() != self.n("Lean.calcFirstStep") {
            return err("unsupported syntax");
        }
        let term = first.arg(0);
        let proof = first.arg(1);
        let first = match proof.args() {
            [] => {
                let info = first.synth_info();
                let hole = Syntax::node(self.k.hole, vec![Syntax::atom("_")]);
                let term = Syntax::with_info(Node::Node(self.n("term_=_"), vec![term, Syntax::atom("="), hole]), info);
                let mut proof = self.quoted_global("rfl");
                proof.1 = info;
                Step { term, proof }
            }
            [_, proof] => Step { term, proof: proof.clone() },
            _ => return err("unsupported syntax"),
        };
        let rest = stx.arg(1);
        let mut steps = Vec::with_capacity(1 + rest.nargs());
        steps.push(first);
        let step_kind = self.n("Lean.calcStep");
        for step in rest.args() {
            if step.kind() != step_kind || step.nargs() != 3 {
                return err("unsupported syntax");
            }
            steps.push(Step { term: step.arg(0), proof: step.arg(2) });
        }
        Ok(steps)
    }

    fn annotate_first_hole(&mut self, term: &Syntax, ty: Expr) -> R<Syntax> {
        // Empty nodes have no token. A token other than the hole stops the search.
        fn visit<C: Core>(el: &mut Elab<C>, t: &Syntax, ty: Expr) -> R<Option<Syntax>> {
            if t.kind() == el.k.hole {
                let ts = el.expr_to_syntax(ty)?;
                return Ok(Some(Syntax::with_info(Node::Node(el.k.type_ascription,
                    vec![Syntax::atom("("), t.clone(), Syntax::atom(":"), Syntax::node(el.k.null, vec![ts]), Syntax::atom(")")]), t.synth_info())));
            }
            if let Node::Node(_, args) = &*t.0 {
                for (i, child) in args.iter().enumerate() {
                    if let Some(s) = visit(el, child, ty)? {
                        return Ok(Some(if std::sync::Arc::ptr_eq(&child.0, &s.0) { t.clone() } else { t.set_arg(i, s) }));
                    }
                }
                Ok(None)
            } else {
                Ok(Some(t.clone()))
            }
        }
        Ok(visit(self, term, ty)?.unwrap_or_else(|| term.clone()))
    }

    pub(super) fn calc_relation(&self, ty: Expr) -> Option<(Expr, Expr, Expr)> {
        let st = self.m.st_ref();
        let E::App(f, rhs) = st.get(ty) else { return None };
        let E::App(rel, lhs) = st.get(f) else { return None };
        Some((rel, lhs, rhs))
    }

    pub(super) fn elab_calc_steps(&mut self, steps: &[Step]) -> R<(Expr, Expr)> {
        let mut result = None;
        let mut prev = None;
        for step in steps {
            let term = if let Some(rhs) = prev {
                let ty = self.m.infer(rhs)?;
                self.annotate_first_hole(&step.term, ty)?
            } else { step.term.clone() };
            let ty = self.elab_type(&term)?;
            let (_, lhs, rhs) = self.with_ref(&step.term, |me| {
                let Some(rel) = me.calc_relation(ty) else {
                    return me.throw_msg(crate::md!["invalid 'calc' step, relation expected", MsgData::indent_expr(ty)]);
                };
                Ok(rel)
            })?;
            if let Some(rhs) = prev && !self.is_def_eq_guarded(lhs, rhs) {
                return self.with_ref(&step.term, |me| {
                    let lty = me.m.infer(lhs)?;
                    let rty = me.m.infer(rhs)?;
                    me.throw_msg(crate::md!["invalid 'calc' step, left-hand side is",
                        MsgData::indent_d(crate::md![lhs, " : ", lty]), "\nbut previous right-hand side is",
                        MsgData::indent_d(crate::md![rhs, " : ", rty])])
                });
            }
            let scope = self.fresh_macro_scope();
            let outer = std::mem::replace(&mut self.command_scope, scope);
            let proof = self.elab_ensuring(&step.proof, Some(ty));
            self.command_scope = outer;
            let proof = proof?;
            result = Some(if let Some((value, vty)) = result {
                self.synthesize_with_defaults()?;
                self.with_ref(&step.term, |me| me.mk_calc_trans(value, vty, proof, ty))?
            } else { (proof, ty) });
            prev = Some(rhs);
        }
        self.synthesize_with_defaults()?;
        Ok(result.expect("calcSteps contains a first step"))
    }

    fn rel_univ(&mut self, r: Expr) -> R<Level> {
        let rt = self.m.infer(r)?;
        let saved = self.m.lctx();
        let (_, s) = self.m.forall_telescope_reducing(rt)?;
        let s = self.m.whnf(s)?;
        self.m.set_lctx(saved);
        match self.m.st().get(s) {
            E::Sort(u) => Ok(u),
            _ => self.throw_msg(crate::md!["unexpected relation type", MsgData::indent_expr(rt)]),
        }
    }

    pub(super) fn mk_calc_trans(&mut self, result: Expr, rty: Expr, step: Expr, sty: Expr) -> R<(Expr, Expr)> {
        let (r, a, b) = self.calc_relation(rty).expect("calc step relation");
        let sty = self.m.instantiate_mvars(sty);
        let Some((s, _, c)) = self.calc_relation(sty) else {
            return self.throw_msg(crate::md!["invalid 'calc' step, step result is not a relation", MsgData::indent_expr(sty)]);
        };
        let u = self.rel_univ(r)?;
        let v = self.rel_univ(s)?;
        let (al, be, ga) = (self.m.infer(a)?, self.m.infer(b)?, self.m.infer(c)?);
        let (u1, u2, u3) = (self.m.get_level(al)?, self.m.get_level(be)?, self.m.get_level(ga)?);
        let w = self.m.new_lmvar();
        let sw = self.m.st().sort(w);
        let g2 = self.m.st().pi(Name::ANON, crate::expr::BI::Default, ga, sw);
        let tt = self.m.st().pi(Name::ANON, crate::expr::BI::Default, al, g2);
        let t = self.m.new_mvar(tt, MKind::Natural);
        let tn = self.n("Trans");
        let tc = self.m.st().cnst(tn, &[u, v, w, u1, u2, u3]);
        let self_ty = self.m.st().apps(tc, &[al, be, ga, r, s, t]);
        let inst = match self.m.synth_instance(self_ty).or_else(|ex| if ex.is_stuck() { Ok(None) } else { Err(ex) }) {
            Ok(Some(inst)) => inst,
            Ok(None) => {
                let msg = Msg::Throw { lean: LeanThrow::CalcTransInstance, args: vec![self_ty] };
                return Err(Ex::error(self.structured_message("invalid 'calc' step, failed to synthesize `Trans` instance".into(), msg)));
            }
            Err(ex) => return Err(ex),
        };
        let trn = self.n("Trans.trans");
        let trc = self.m.st().cnst(trn, &[u, v, w, u1, u2, u3]);
        let res = self.m.st().apps(trc, &[al, be, ga, r, s, t, inst, a, b, c, result, step]);
        let rt = self.m.infer(res)?;
        let rt = self.m.instantiate_mvars(rt);
        let rt = self.m.st().head_beta(rt);
        if self.calc_relation(rt).is_none() {
            return self.throw_msg(crate::md!["invalid 'calc' step, step result is not a relation", MsgData::indent_expr(rt)]);
        }
        Ok((res, rt))
    }

    pub(super) fn calc_tactic_value(&mut self, steps: &[Step], target: Expr, tag: Name) -> R<Expr> {
        let (value, ty) = self.elab_calc_steps(steps)?;
        if self.m.is_def_eq(ty, target)? { return Ok(value); }
        if let (Some((_, lhs, rhs)), Some((er, elhs, erhs))) = (self.calc_relation(ty), self.calc_relation(target))
            && self.m.is_def_eq(lhs, elhs)? {
            let rhs_ty = self.m.infer(rhs)?;
            let elhs_ty = self.m.infer(elhs)?;
            if self.m.is_def_eq(rhs_ty, elhs_ty)? {
                let last = self.m.st().apps(er, &[rhs, erhs]);
                let step = self.n("calc.step");
                let step_tag = super::hygiene::append_tag(&mut self.m.st().names, tag, step);
                let hole = self.m.new_mvar_named(last, MKind::SyntheticOpaque, step_tag);
                let saved = self.save_elab();
                let extended = self.mk_calc_trans(value, ty, hole, last).and_then(|(val, et)| {
                    Ok(self.m.is_def_eq(et, target)?.then_some(val))
                });
                match extended {
                    Ok(Some(val)) => return Ok(val),
                    Err(ex) if ex.is_runtime() => return Err(ex),
                    Err(_) => self.restore_elab(&saved),
                    Ok(None) => {}
                }
            }
        }
        self.ensure_calc_type(steps, Some(target), value)
    }

    pub(super) fn ensure_calc_type(&mut self, steps: &[Step], expected: Option<Expr>, value: Expr) -> R<Expr> {
        let Some(expected) = expected else { return Ok(value) };
        let ty = self.m.infer(value)?;
        if self.m.is_def_eq(ty, expected)? { return Ok(value); }
        let ends = Endpoints { first: steps[0].term.clone(), last: steps.last().unwrap().term.clone() };
        match self.coerce(value, expected) {
            Ok(Some(c)) => Ok(c),
            Err(ex) if ex.is_stuck() => {
                let mv = self.m.new_mvar(expected, MKind::SyntheticOpaque);
                let id = self.mvar_id(mv);
                self.register(id, SynthKind::Coe { e: value, expected, header: String::new(), f: None, calc: Some(ends) });
                Ok(mv)
            }
            Ok(None) | Err(_) => self.calc_failure(&ends, expected, value),
        }
    }

    pub(super) fn calc_failure<T>(&mut self, ends: &Endpoints, expected: Expr, value: Expr) -> R<T> {
        let ty = self.m.infer(value)?;
        let ty = self.m.instantiate_mvars(ty);
        let ty = self.m.st().head_beta(ty);
        if let (Some((r, lhs, rhs)), Some((er, elhs, erhs))) = (self.calc_relation(ty), self.calc_relation(expected))
            && self.is_def_eq_guarded(r, er) {
            let mut failed = false;
            for (side, pos, actual, wanted) in [("left", &ends.first, lhs, elhs), ("right", &ends.last, rhs, erhs)] {
                if self.is_def_eq_guarded(actual, wanted) { continue; }
                let msg = Msg::Throw { lean: LeanThrow::CalcEndpoint { right: side == "right" }, args: vec![actual, wanted] };
                let msg = self.structured_message(format!("invalid 'calc' step, {side}-hand side mismatch"), msg);
                self.log_at(pos, Severity::Error, msg)?;
                failed = true;
            }
            if failed { return Err(Ex::abort_term()); }
        }
        self.throw_type_mismatch("'calc' expression", expected, ty, value)
    }
}
