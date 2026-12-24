//! Lean's `elabDoMatch`: a `match` whose alternatives are `do` sequences continued by the rest of the block, its
//! patterns elaborated as the term `match`'s, compiled to a matcher over the motive `fun discrs => m γ`.
use super::super::Elab;
use super::super::match_elab::{AltView, Discr};
use super::super::matcher::{AltLhs, DiscrInfo, MkMatcherInput};
use super::{DoCont, DoCtx};
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{Ex, R, err, msg_data::MsgData};
use crate::syntax::Syntax;
use std::sync::Arc;

impl<C: Core> Elab<C> {
    /// `elabDoMatch`.
    pub(super) fn elab_do_match(&mut self, ctx: &DoCtx<C>, stx: &Syntax, dec: DoCont<C>) -> R<Expr> {
        let alternatives = stx.arg(6).arg(0);
        if alternatives.args().iter().any(|alt| alt.arg(1).nargs() > 1) {
            let mut expanded = Vec::new();
            for alt in alternatives.args() {
                let groups = alt.arg(1);
                if groups.nargs() <= 1 {
                    expanded.push(alt.clone());
                } else {
                    for patterns in groups.args().iter().step_by(2) {
                        expanded.push(alt.set_arg(1, self.null(vec![patterns.clone()])));
                    }
                }
            }
            let expanded = stx.set_arg(6, stx.arg(6).set_arg(0, self.null(expanded)));
            return self.with_macro_expansion_info(stx, &expanded, |me| me.elab_do_elem(ctx, &expanded, dec, true));
        }
        let discrs: Vec<Syntax> = stx.arg(4).args().iter().step_by(2).cloned().collect();
        if discrs.iter().any(|d| d.is_missing() || d.arg(1).is_missing()) {
            return Err(Ex::abort());
        }
        let alts = self.match_alt_views(&stx.arg(6));
        // Non-atomic discriminants elaborated first, as independent problems (`expandNonAtomicDiscrs?`).
        if !discrs.iter().all(|d| self.is_atomic_do_discr(&d.arg(1))) {
            let mut sep = Vec::new();
            for (i, d) in discrs.iter().enumerate() {
                if i > 0 {
                    sep.push(Syntax::atom(","));
                }
                if self.is_atomic_do_discr(&d.arg(1)) {
                    sep.push(d.clone());
                } else {
                    if self.m.opts().trace_elab_do_match {
                        self.capture_trace("Elab.do.match", &[
                            crate::elab::lean_meta::traces::Part::Text("elabNonAtomicDiscrs: "),
                            crate::elab::lean_meta::traces::Part::Syntax(&d.arg(1)),
                        ])?;
                    }
                    let e = self.elab(&d.arg(1), None)?;
                    let es = self.expr_to_syntax(e)?;
                    sep.push(Syntax::node(d.kind(), vec![d.arg(0), es]));
                }
            }
            // The new `match` keeps `generalizing` and the motive, not `(dependent := …)`.
            let mut args = stx.args().to_vec();
            args[1] = self.null(vec![]);
            args[4] = self.null(sep);
            let s = Syntax::node(stx.kind(), args);
            let e = self.with_macro_expansion_info(stx, &s, |me| me.elab_do_elem(ctx, &s, dec, true))?;
            return Ok(self.mk_save_info_annotation(e));
        }
        // `match d with | y => seq` with `y` a pattern variable: `let y := d; do seq`.
        if alts.len() == 1 && alts[0].patterns.len() == 1 && !discrs.is_empty() && discrs[0].arg(0).nargs() == 0 {
            let y = alts[0].patterns[0].clone();
            if y.is_ident() && self.is_pattern_var(&y)? {
                let id = Syntax::node(self.k.let_id, vec![y]);
                let d = Syntax::node(self.k.let_id_decl, vec![id, self.null(vec![]), self.null(vec![]), Syntax::atom(":="), discrs[0].arg(1)]);
                let l = Syntax::node(self.k.do_let, vec![Syntax::atom("let"), self.null(vec![]), self.empty_let_config(), Syntax::node(self.k.let_decl, vec![d])]);
                let nested = Syntax::node(self.k.do_nested, vec![Syntax::atom("do"), alts[0].rhs.clone()]);
                let seq = self.do_seq(vec![l, nested]);
                return self.with_macro_expansion_info(stx, &seq, |me| me.elab_do_seq(ctx, &seq, dec, true));
            }
        }
        if alts.iter().any(|a| a.patterns.iter().any(|p| self.is_quot(p) || p.kind() == self.k.named_pattern && self.is_quot(&p.arg(3)))) {
            return self.do_match_to_term_match(ctx, stx, dec);
        }
        // A dependent match the user asked for (`(dependent := true)`) is a term match as well.
        if self.do_match_dependent(stx) {
            return self.do_match_to_term_match(ctx, stx, dec);
        }
        if stx.arg(3).nargs() > 0 {
            return self.with_ref(&stx.arg(3).arg(0), |_| err("The `do` elaborator does not support custom motives.\nIf you want a dependent match, try `(dependent := true)`.\nIf you want to provide an expected type, do so via type ascription on the bind."));
        }
        if stx.arg(2).nargs() > 0 {
            return self.with_ref(&stx.arg(2).arg(0).arg(3), |_| err("The `do` elaborator does not support dependent matches and generalization by default. Try `(dependent := true)`."));
        }
        for alt in &alts {
            let vars = self.do_pattern_vars(&alt.patterns)?;
            self.check_mut_shadowing(ctx, &vars)?;
        }
        let mut info = super::control_info::ControlInfo::empty();
        for a in &alts {
            let i = self.control_info_seq(&a.rhs)?;
            info = info.alternative(i);
        }
        let alts = Arc::new(alts);
        let caller = Arc::new(move |me: &mut Self, ctx: &DoCtx<C>, dec: DoCont<C>| me.elab_do_match_core(ctx, &discrs, &alts, dec));
        self.with_duplicable_cont(ctx, dec, &info, caller)
    }

    /// Lean's `expandToTermMatch`: a term `match` whose alternatives' right-hand sides elaborate the `do` sequences, for
    /// a syntax match.
    fn do_match_to_term_match(&mut self, ctx: &DoCtx<C>, stx: &Syntax, dec: DoCont<C>) -> R<Expr> {
        let alts: Vec<Syntax> = stx.arg(6).arg(0).args().to_vec();
        let dependent = self.do_match_dependent(stx);
        if self.m.opts().trace_elab_do_match {
            use crate::elab::lean_meta::traces::Part;
            self.capture_trace("Elab.do.match", &[
                Part::Text(if dependent { "expandToTermMatch. dependent: true, doBlockResultType: " } else { "expandToTermMatch. dependent: false, doBlockResultType: " }),
                Part::Expr(ctx.block_ty),
                Part::Text(", dec.resultType: "),
                Part::Expr(dec.ty),
            ])?;
        }
        if dependent {
            let (rt, bt) = (dec.ty, ctx.block_ty);
            let same = self.with_new_mctx_depth(|me| me.m.is_def_eq(rt, bt).unwrap_or(false));
            if !same {
                return self.throw_msg(crate::md![
                    "Dependent match is not supported when the result type of the `do` block ",
                    MsgData::Indent(bt), "\n is different to the result type of the `match` ", MsgData::Indent(rt),
                ]);
            }
        }
        let mut info = super::control_info::ControlInfo::empty();
        for a in &alts {
            let i = self.control_info_seq(&a.arg(3))?;
            info = info.alternative(i);
        }
        let stx = stx.clone();
        let caller = Arc::new(move |me: &mut Self, ctx: &DoCtx<C>, dec: DoCont<C>| {
            me.with_fixed_scope(|me| {
                let mut new_alts = Vec::new();
                for a in &alts {
                    let patterns: Vec<_> = a.arg(1).arg(0).args().iter().step_by(2).cloned().collect();
                    let vars = me.do_pattern_vars(&patterns)?;
                    me.check_mut_shadowing(ctx, &vars)?;
                    let (seq, d) = (a.arg(3), dec.clone());
                    let mut rhs = me.do_elab_to_syntax(ctx, move |me, ctx, ty| {
                        match ty {
                            Some(ty) if dependent => me.elab_do_seq_refined(ctx, ty, &seq, d.clone()),
                            _ => me.elab_do_seq(ctx, &seq, d.clone(), true),
                        }
                    });
                    rhs.1 = a.arg(3).synth_info();
                    new_alts.push(a.set_arg(3, rhs));
                }
                let alts = Syntax::node(stx.arg(6).kind(), vec![me.null(new_alts)]);
                let term = Syntax::node(me.k.match_, vec![Syntax::atom("match"), stx.arg(2), stx.arg(3), stx.arg(4), Syntax::atom("with"), alts]);
                // A syntax match compiles its quotation patterns; a dependent match is a plain term match.
                let term = if dependent { term } else { me.expand_syntax_match(&term)? };
                let mg = me.monad_app(ctx, ctx.block_ty)?;
                me.elab(&term, Some(mg))
            })
        });
        self.with_duplicable_cont(ctx, dec, &info, caller)
    }

    /// Whether the `do` match asks for a dependent match (`(dependent := true)`, its value a `trueVal` node).
    fn do_match_dependent(&self, stx: &Syntax) -> bool {
        stx.arg(1).nargs() > 0 && stx.arg(1).arg(0).arg(3).arg(0).atom_val() == Some("true")
    }

    /// `elabDoSeqWithRefinedType`: `seq` with the block's result type `γ` that the alternative's expected type
    /// `ty = m γ` refines, the continuation's and the `return` continuation's result type too.
    fn elab_do_seq_refined(&mut self, ctx: &DoCtx<C>, ty: Expr, seq: &Syntax, dec: DoCont<C>) -> R<Expr> {
        let u = ctx.mi.u;
        let gamma = self.with_new_mctx_depth(|me| {
            let su = me.m.st().lv.succ(u);
            let sort = me.m.st().sort(su);
            let g = me.m.new_mvar(sort, crate::meta::MKind::Natural);
            let mg = me.monad_app(ctx, g)?;
            if me.do_def_eq_guarded(ty, mg) {
                return Ok(me.m.instantiate_mvars(g));
            }
            me.throw_msg(crate::md![
                "Could not determine dependently-refined result type of `do` block.\n\n        Expected type ",
                ty, " was not def eq to ", mg,
            ])
        })?;
        if self.m.opts().trace_elab_do_match {
            self.capture_trace("Elab.do.match", &[
                crate::elab::lean_meta::traces::Part::Text("newDoBlockResultType: "),
                crate::elab::lean_meta::traces::Part::Expr(gamma),
            ])?;
        }
        let dec = DoCont { ty: gamma, ..dec };
        let ci = super::ContInfo { ret: super::ReturnCont { ty: gamma, k: ctx.ci.ret.k.clone() }, brk: ctx.ci.brk.clone(), cont: ctx.ci.cont.clone() };
        let ctx = DoCtx { block_ty: gamma, ci: Arc::new(ci), ..ctx.clone() };
        self.elab_do_seq(&ctx, seq, dec, true)
    }

    /// `elabDoMatchExpr`: the term `match_expr` with the alternatives' `do` sequences as right-hand sides, on the
    /// discriminant's metavariables instantiated (bound to a fresh variable) unless `(meta := false)`.
    pub(super) fn elab_do_match_expr(&mut self, ctx: &DoCtx<C>, stx: &Syntax, dec: DoCont<C>) -> R<Expr> {
        let info = self.control_info_elem(stx)?;
        let (discr, alts) = (stx.arg(2), stx.arg(4));
        if stx.arg(1).nargs() > 0 {
            return self.do_match_expr_no_meta(ctx, &info, discr, alts, dec);
        }
        let x = self.fresh_user_name("__x");
        let f = self.quoted_global("Lean.Meta.instantiateMVarsIfMVarApp");
        let rhs = Syntax::node(self.k.do_expr, vec![Syntax::node(self.k.app, vec![f, self.null(vec![discr])])]);
        let k: super::DoK<C> = Arc::new(move |me: &mut Self, ctx: &DoCtx<C>| me.do_match_expr_no_meta(ctx, &info, Syntax::ident(x), alts.clone(), dec.clone()));
        self.elab_do_id_decl(ctx, Syntax::ident(x), None, &rhs, k, false)
    }

    fn do_match_expr_no_meta(&mut self, ctx: &DoCtx<C>, info: &super::control_info::ControlInfo, discr: Syntax, alts: Syntax, dec: DoCont<C>) -> R<Expr> {
        let caller = Arc::new(move |me: &mut Self, ctx: &DoCtx<C>, dec: DoCont<C>| {
            me.with_fixed_scope(|me| {
                let mut new_alts = Vec::new();
                for a in alts.arg(0).args() {
                    let p = a.arg(1);
                    let vars = me.do_expr_pattern_vars(&p)?;
                    me.check_mut_shadowing(ctx, &vars)?;
                    let (seq, d) = (a.arg(3), dec.clone());
                    let mut rhs = me.do_elab_to_syntax(ctx, move |me, ctx, _| me.elab_do_seq(ctx, &seq, d.clone(), true));
                    rhs.1 = a.arg(3).synth_info();
                    new_alts.push(a.set_arg(3, rhs));
                }
                let e = alts.arg(1);
                let (seq, d) = (e.arg(3), dec.clone());
                let mut rhs = me.do_elab_to_syntax(ctx, move |me, ctx, _| me.elab_do_seq(ctx, &seq, d.clone(), true));
                rhs.1 = e.arg(3).synth_info();
                let els = e.set_arg(3, rhs);
                let alts = Syntax::node(alts.kind(), vec![me.null(new_alts), els]);
                let term = Syntax::node(me.k.match_expr, vec![Syntax::atom("match_expr"), discr.clone(), Syntax::atom("with"), alts]);
                let mg = me.monad_app(ctx, ctx.block_ty)?;
                me.elab(&term, Some(mg))
            })
        });
        self.with_duplicable_cont(ctx, dec, info, caller)
    }

    /// `isAtomicDiscr`, a term `exprToSyntax` made included.
    fn is_atomic_do_discr(&self, d: &Syntax) -> bool {
        d.is_ident() || d.kind() == self.k.explicit && d.arg(1).is_ident() || d.kind() == self.k.synthetic_hole || d.kind() == self.k.expr_stx
    }

    /// `elabDoMatchCore` given the duplicable continuation.
    fn elab_do_match_core(&mut self, ctx: &DoCtx<C>, discr_stxs: &[Syntax], alts: &[AltView], dec: DoCont<C>) -> R<Expr> {
        if self.m.opts().trace_elab_do_match {
            use crate::elab::lean_meta::traces::Part;
            let may_postpone = if self.may_postpone { "true" } else { "false" };
            self.capture_trace("Elab.do.match", &[
                Part::Text("discrs: "),
                Part::Syntaxes(discr_stxs),
                Part::Text(", nondupDec.resultType: "),
                Part::Expr(dec.ty),
                Part::Text(", may postpone: "),
                Part::Text(may_postpone),
            ])?;
        }
        // `tryPostponeIfDiscrTypeIsMVar`.
        for d in discr_stxs {
            let e = self.elab(&d.arg(1), None)?;
            let t = self.m.infer(e)?;
            if self.m.opts().trace_elab_do_match {
                use crate::elab::lean_meta::traces::Part;
                let ti = self.m.instantiate_mvars(t);
                self.capture_trace("Elab.do.match", &[
                    Part::Text("discr "),
                    Part::Expr(e),
                    Part::Text(" : "),
                    Part::Expr(ti),
                ])?;
            }
            self.try_postpone_if_mvar(t)?;
        }
        let saved = self.save_elab();
        let trees = self.info.trees.len();
        let holes = self.info.assignment.clone();
        let r = (|| {
            let discrs = self.with_synthesize(|me| me.do_match_discrs(discr_stxs))?;
            let mut alts = alts.to_vec();
            self.expand_match_patterns(&mut alts)?;
            let mg = self.monad_app(ctx, ctx.block_ty)?;
            let mt = self.dep_match_motive(&discrs, mg)?;
            let mut lhss = Vec::new();
            let mut rhss = Vec::new();
            for a in &alts {
                let (l, r) = self.with_ref(&a.reference, |me| me.do_match_alt(ctx, &discrs, mt, a, dec.clone()))?;
                lhss.push(l);
                rhss.push(r);
            }
            self.synthesize(super::super::Postpone::Yes)?;
            let lhss = self.instantiate_alt_lhss(lhss)?;
            Ok((discrs, mt, lhss, rhss))
        })();
        if r.as_ref().is_err_and(Ex::is_postpone) {
            self.restore_elab(&saved);
            self.info.trees.truncate(trees);
            self.info.assignment = holes;
        }
        let (discrs, mt, lhss, rhss) = r?;
        let mt = self.m.instantiate_mvars(mt);
        let name = self.mk_aux_decl_name("match");
        let mut res = self.mk_matcher(MkMatcherInput {
            name,
            match_type: mt,
            discr_infos: discrs.iter().map(|d| DiscrInfo { h_name: d.h }).collect(),
            lhss: lhss.clone(),
            is_splitter: None,
        })?;
        self.report_matcher_result_errors(&lhss, &res)?;
        self.add_matcher(&mut res)?;
        let saved = self.m.lctx();
        let mut t = mt;
        let mut xs = Vec::new();
        for _ in 0..discrs.len() {
            t = self.whnf_forall_pub(t)?;
            let E::Pi(n, bi, d, b) = self.m.st_ref().get(t) else {
                self.m.set_lctx(saved);
                return err("match: unexpected match type");
            };
            let x = self.m.push_local(n, d, None, bi, false);
            xs.push(x);
            t = self.m.st().instantiate1(b, x);
        }
        let motive = self.m.mk_lambda(&xs, t);
        self.m.set_lctx(saved);
        let mut r = self.m.st().app(res.matcher, motive?);
        let des: Vec<Expr> = discrs.iter().map(|d| d.expr).collect();
        r = self.m.st().apps(r, &des);
        let r = self.m.st().apps(r, &rhss);
        if self.m.opts().trace_elab_do_match {
            self.capture_trace("Elab.do.match", &[
                crate::elab::lean_meta::traces::Part::Text("result: "),
                crate::elab::lean_meta::traces::Part::Expr(r),
            ])?;
        }
        Ok(r)
    }

    /// `elabDiscrs`.
    fn do_match_discrs(&mut self, stxs: &[Syntax]) -> R<Vec<Discr>> {
        let mut out = Vec::new();
        for d in stxs {
            let e = self.elab(&d.arg(1), None)?;
            let e = self.m.instantiate_mvars(e);
            let h = if d.arg(0).nargs() > 0 {
                let h = d.arg(0).arg(0);
                Some(match h.ident_name() {
                    Some(n) => n,
                    None => self.fresh_user_name("h"),
                })
            } else {
                None
            };
            out.push(Discr { expr: e, h });
        }
        Ok(out)
    }

    /// `mkDepMatchMotive`: `∀ x₁ … xₙ, body`, each discriminant's type over the earlier discriminants.
    fn dep_match_motive(&mut self, discrs: &[Discr], body: Expr) -> R<Expr> {
        let earlier: Vec<u32> = discrs.iter().map(|d| match self.m.st_ref().get(d.expr) {
            E::FVar(id) => id,
            _ => u32::MAX, // A non-fvar occupies its binder position but cannot match a free variable.
        }).collect();
        let mut mt = body;
        for idx in (0..discrs.len()).rev() {
            let e = discrs[idx].expr;
            let t = self.m.infer(e)?;
            let t = self.m.instantiate_mvars(t);
            let t = self.drop_unused_lets(t);
            let t = self.m.st().abstract_fvars(t, &earlier[..idx]);
            let name = match self.m.st_ref().get(e) {
                E::FVar(x) => {
                    let n = self.m.local_name(self.m.lctx(), x);
                    self.inaccessible(n)
                }
                _ => self.fresh_user_name("x"),
            };
            mt = self.m.st().pi(name, BI::Default, t, mt);
        }
        Ok(mt)
    }

    /// Do match alternatives elaborate directly against successive discriminant types.
    fn elab_do_patterns(&mut self, stxs: &[Syntax], num_discrs: usize, mut mt: Expr) -> R<Vec<Expr>> {
        let stxs = self.check_num_patterns(stxs, num_discrs)?;
        let mut result = Vec::with_capacity(stxs.len());
        for stx in stxs {
            mt = self.m.whnf(mt)?;
            let E::Pi(_, _, dom, body) = self.m.st_ref().get(mt) else {
                return self.throw_msg(crate::md!["unexpected match type ", mt]);
            };
            let pattern = self.with_synthesize(|me| me.with_pattern_elab_config(|me| {
                let term = me.elab_term(&stx, Some(dom), true, false)?;
                me.ensure_has_type(Some(dom), term)
            }))?;
            result.push(pattern);
            mt = self.m.st().instantiate1(body, pattern);
        }
        Ok(result)
    }

    /// `elabMatchAlt`: the alternative's left-hand side and its sequence continued by `dec`, abstracted over the
    /// pattern variables and the equations (a `Unit` thunk without them).
    fn do_match_alt(&mut self, ctx: &DoCtx<C>, discrs: &[Discr], mt: Expr, alt: &AltView, dec: DoCont<C>) -> R<(AltLhs, Expr)> {
        let saved = self.m.lctx();
        let r = (|| {
            let (patterns, pvars) = self.collect_pattern_vars(&alt.patterns)?;
            if self.m.opts().trace_elab_do_match {
                self.capture_trace("Elab.do.match", &[
                    crate::elab::lean_meta::traces::Part::Text("patternVars: "),
                    crate::elab::lean_meta::traces::Part::Syntaxes(&pvars),
                ])?;
            }
            let mut explicit = Vec::new();
            for v in &pvars {
                let t = self.m.new_type_mvar();
                let n = v.ident_name().unwrap_or(crate::name::Name::ANON);
                let x = self.m.push_binder(n, t, None, BI::Default, false);
                explicit.push(self.m.fvar_id(x));
            }
            let ps = self.with_ref(&alt.lhs, |me| me.with_synthesize(|me| me.elab_do_patterns(&patterns, discrs.len(), mt)))?;
            if self.m.opts().trace_elab_do_match {
                self.capture_trace("Elab.do.match", &[
                    crate::elab::lean_meta::traces::Part::Text("patterns: "),
                    crate::elab::lean_meta::traces::Part::Exprs(&ps),
                ])?;
            }
            let (decls, pats, _) = self.to_dep_elim_patterns(&explicit, &ps, mt)?;
            let eqs = self.alt_eqs(discrs, &pats)?;
            if self.m.opts().trace_elab_do_match {
                self.capture_trace("Elab.do.match", &[
                    crate::elab::lean_meta::traces::Part::Text("elabMatchAlt: "),
                    crate::elab::lean_meta::traces::Part::Syntax(&alt.lhs),
                ])?;
            }
            let rhs = self.elab_do_seq(ctx, &alt.rhs, dec, true)?;
            let mut xs: Vec<Expr> = decls.iter().map(|&x| self.m.st().fvar(x)).collect();
            xs.extend(eqs);
            let rhs = if xs.is_empty() {
                let unit = self.mk_const_app("Unit", &[], &[]);
                let us = self.m.n("_");
                let b = self.m.st().lift_loose(rhs, 0, 1);
                self.m.st().lam(us, BI::Default, unit, b)
            } else {
                self.m.mk_lambda(&xs, rhs)?
            };
            if self.m.opts().trace_elab_do_match {
                self.capture_trace("Elab.do.match", &[
                    crate::elab::lean_meta::traces::Part::Text("rhs: "),
                    crate::elab::lean_meta::traces::Part::Expr(rhs),
                ])?;
            }
            Ok((AltLhs { reference: alt.lhs.clone(), fvar_decls: decls, patterns: pats }, rhs))
        })();
        self.m.set_lctx(saved);
        r
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{env::{Env, Store}, meta::Meta, name::Name};

    #[test]
    fn motive_abstracts_prior_discriminants_at_their_binder_positions() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(vec![]), Default::default());
        let prop = m.st.prop();
        let x = m.push_local_raw(Name::ANON, prop, None, BI::Default);
        let y = m.push_local_raw(Name::ANON, prop, None, BI::Default);
        let pred_ty = m.st.pi(Name::ANON, BI::Default, prop, prop);
        let pred_ty = m.st.pi(Name::ANON, BI::Default, prop, pred_ty);
        let pred = m.push_local_raw(Name::ANON, pred_ty, None, BI::Default);
        let unused = m.st.mk(E::Let(Name::ANON, prop, x, y, false));
        let ty = m.st.apps(pred, &[x, unused]);
        let z = m.push_local_raw(Name::ANON, ty, None, BI::Default);
        let mut el = Elab::new(m);
        let discrs = [x, prop, y, z].map(|expr| Discr { expr, h: None });
        let mut mt = el.dep_match_motive(&discrs, prop).unwrap();
        for _ in 0..3 {
            let E::Pi(_, _, _, body) = el.m.st.get(mt) else { panic!("expected discriminant binder") };
            mt = body;
        }
        let E::Pi(_, _, dom, _) = el.m.st.get(mt) else { panic!("expected final discriminant") };
        let x = el.m.st.bvar(2);
        let y = el.m.st.bvar(0);
        assert_eq!(dom, el.m.st.apps(pred, &[x, y]));
    }
}
