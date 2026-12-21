//! Lean's `MatcherApp` (`Meta/Match/MatcherApp/Basic` and `Transform`): matcher applications taken apart and put
//! back together, with arguments threaded through their alternatives.
use crate::meta::kabstract::Occurrences;
use super::super::Elab;
use crate::core::Core;
use crate::env::Kind;
use crate::expr::{E, Expr};
use crate::level::Level;
use crate::meta::{R, err, msg_data::MsgData};
use crate::name::Name;

/// The locals of a matcher alternative in `matcher_app_transform` (Lean's `TransformAltFVars`): `args` instantiate the
/// original alternative (`Unit.unit` for a thunk), `fields` are the pattern variables, `overlaps` the splitter's
/// overlap hypotheses, `discr_eqs` the matcher's discriminant equations and `extra_eqs` those `add_equalities` added.
pub struct AltFVars {
    pub args: Vec<Expr>,
    pub fields: Vec<Expr>,
    pub overlaps: Vec<Expr>,
    pub discr_eqs: Vec<Expr>,
    pub extra_eqs: Vec<Expr>,
}

/// A matcher application (Lean's `MatcherApp`).
#[derive(Clone, Debug)]
pub struct MatcherApp {
    pub num_params: usize,
    pub num_discrs: usize,
    pub alt_num_params: Vec<usize>,
    /// Each alternative's fields, overlap hypotheses and `Unit` thunk (Lean's `altInfos`).
    pub alt_infos: Vec<crate::info::AltInfo>,
    /// Whether each discriminant has an equation `h : discr = pattern` (Lean's `discrInfos`' `hName?`).
    pub discr_eqs: Vec<bool>,
    pub uelim_pos: Option<usize>,
    pub matcher_name: Name,
    pub matcher_levels: Vec<Level>,
    pub params: Vec<Expr>,
    pub motive: Expr,
    pub discrs: Vec<Expr>,
    pub alts: Vec<Expr>,
    pub remaining: Vec<Expr>,
}

impl<C: Core> Elab<C> {
    /// Lean's `matchMatcherApp?`, with `casesOn` applications as matchers when `also_cases_on`.
    pub fn match_matcher_app(&mut self, e: Expr, also_cases_on: bool) -> Option<MatcherApp> {
        let (f, arity) = self.m.st_ref().ex.app_head(e);
        let arity = arity as usize;
        if arity == 0 {
            return None;
        }
        let E::Const(name, us) = self.m.st_ref().get(f) else { return None };
        if let Some(mi) = self.m.info().matchers.get(&name) {
            let np = mi.num_params as usize;
            let nd = mi.num_discrs as usize;
            let na = mi.alt_num_params.len();
            if arity < np + 1 + nd + na {
                return None;
            }
            let (_, args) = self.m.st_ref().app_args(e);
            let owned = mi.to_owned();
            return Some(MatcherApp {
                num_params: np,
                num_discrs: nd,
                uelim_pos: owned.uelim_pos.map(|p| p as usize),
                alt_infos: owned.alt_infos,
                discr_eqs: owned.discr_hnames.iter().map(|h| h.is_some()).collect(),
                alt_num_params: owned.alt_num_params.iter().map(|&k| k as usize).collect(),
                matcher_name: name,
                matcher_levels: self.m.st_ref().lv.list_get(us).to_vec(),
                params: args[..np].to_vec(),
                motive: args[np],
                discrs: args[np + 1..np + 1 + nd].to_vec(),
                alts: args[np + 1 + nd..np + 1 + nd + na].to_vec(),
                remaining: args[np + 1 + nd + na..].to_vec(),
            });
        }
        if !also_cases_on || self.m.st_ref().names.last_str(name) != Some("casesOn") {
            return None;
        }
        let ind = self.m.st_ref().names.prefix(name);
        let Some(c) = self.m.find(ind) else { return None };
        let Kind::Induct { nparams, nindices, ctors, .. } = &c.kind else { return None };
        let ind_lparams = c.lparams.len();
        let (np, ni) = (*nparams as usize, *nindices as usize);
        if arity < np + 1 + ni + 1 + ctors.len() {
            return None;
        }
        let mut alt_num_params = Vec::new();
        for ctor in ctors {
            let Some(Kind::Ctor { nfields, .. }) = self.m.find(*ctor).map(|c| &c.kind) else { return None };
            alt_num_params.push(*nfields as usize);
        }
        let nd = ni + 1;
        let na = ctors.len();
        let (_, args) = self.m.st_ref().app_args(e);
        let levels = self.m.st_ref().lv.list_get(us).to_vec();
        Some(MatcherApp {
            num_params: np,
            num_discrs: nd,
            uelim_pos: if ind_lparams == levels.len() { None } else { Some(0) },
            alt_infos: alt_num_params.iter().map(|&k| crate::info::AltInfo { num_fields: k as u32, num_overlaps: 0, has_unit_thunk: false }).collect(),
            discr_eqs: vec![false; nd],
            alt_num_params,
            matcher_name: name,
            matcher_levels: levels,
            params: args[..np].to_vec(),
            motive: args[np],
            discrs: args[np + 1..np + 1 + nd].to_vec(),
            alts: args[np + 1 + nd..np + 1 + nd + na].to_vec(),
            remaining: args[np + 1 + nd + na..].to_vec(),
        })
    }

    /// Lean's `MatcherApp.toExpr`.
    pub fn matcher_app_to_expr(&mut self, a: &MatcherApp) -> Expr {
        let f = self.m.st().cnst(a.matcher_name, &a.matcher_levels);
        let mut args = a.params.clone();
        args.push(a.motive);
        args.extend_from_slice(&a.discrs);
        args.extend_from_slice(&a.alts);
        args.extend_from_slice(&a.remaining);
        self.m.st().apps(f, &args)
    }

    /// Lean's `MatcherApp.addArg?`: `e : B[discrs]` threaded through the alternatives as an extra argument, the
    /// discriminants that are locals abstracted in its type; `None` where Lean's `addArg` throws.
    pub fn matcher_app_add_arg(&mut self, a: &MatcherApp, e: Expr) -> Option<MatcherApp> {
        let s = self.m.save();
        let saved = self.m.lctx();
        let r = self.add_arg_core(a, e);
        self.m.set_lctx(saved);
        match r {
            Ok(r) => Some(r),
            Err(_) => {
                self.m.restore(s);
                None
            }
        }
    }

    fn add_arg_core(&mut self, a: &MatcherApp, e: Expr) -> R<MatcherApp> {
        let (motive_args, motive_body) = self.lambda_telescope(a.motive);
        if motive_args.len() != a.discrs.len() {
            return err(format!("unexpected matcher application, motive must be lambda expression with #{} arguments", a.discrs.len()));
        }
        let e_type = self.m.infer(e)?;
        let mut e_type_abst = e_type;
        for i in (0..a.discrs.len()).rev() {
            let d = a.discrs[i];
            if matches!(self.m.st_ref().get(d), E::FVar(_)) {
                let x = self.m.fvar_id(d);
                e_type_abst = self.replace_fvar(e_type_abst, x, motive_args[i]);
            }
        }
        let motive_body = self.mk_arrow(e_type_abst, motive_body)?;
        let mut levels = a.matcher_levels.clone();
        if let Some(pos) = a.uelim_pos {
            levels[pos] = self.m.get_level(motive_body)?;
        }
        let motive = self.m.mk_lambda(&motive_args, motive_body)?;
        let f = self.m.st().cnst(a.matcher_name, &levels);
        let mut aux = self.m.st().apps(f, &a.params);
        aux = self.m.st().app(aux, motive);
        aux = self.m.st().apps(aux, &a.discrs);
        if !self.m.is_type_correct(aux) {
            return err("failed to add argument to matcher application, type error when constructing the new motive");
        }
        let aux_type = self.m.infer(aux)?;
        let alts = self.update_alts(e_type, aux_type, &a.alt_num_params, &a.alts)?;
        let mut remaining = vec![e];
        remaining.extend_from_slice(&a.remaining);
        Ok(MatcherApp { matcher_levels: levels, motive, alts, remaining, ..a.clone() })
    }

    /// Lean's `updateAlts`.
    fn update_alts(&mut self, unrefined: Expr, type_new: Expr, alt_num_params: &[usize], alts: &[Expr]) -> R<Vec<Expr>> {
        let mut out = alts.to_vec();
        let mut refined = false;
        let mut type_new = type_new;
        for i in 0..alts.len() {
            let num = alt_num_params[i];
            let t = self.m.with_transparency(crate::meta::Transparency::Default, |m| m.whnf(type_new))?;
            let E::Pi(_, _, d, b) = self.m.st_ref().get(t) else { return err("unexpected type at MatcherApp.addArg") };
            let saved = self.m.lctx();
            let r = (|| {
                let (xs, alt_body) = self.lambda_bounded(alts[i], num);
                if xs.len() != num {
                    return err(format!("unexpected matcher application, alternative must have {num} parameters"));
                }
                let d = self.instantiate_forall(d, &xs)?;
                let (x, _) = self.forall_bounded(d, 1)?;
                let alt = self.m.mk_lambda(&x, alt_body)?;
                let r = if refined {
                    true
                } else {
                    let xt = self.m.infer(x[0])?;
                    !self.m.is_def_eq(unrefined, xt)?
                };
                Ok((self.m.mk_lambda(&xs, alt)?, r))
            })();
            self.m.set_lctx(saved);
            let (alt, r) = r?;
            refined = r;
            out[i] = alt;
            type_new = self.m.st().instantiate1(b, alt);
        }
        if !refined {
            return err("failed to add argument to matcher application, argument type was not refined by `casesOn`");
        }
        Ok(out)
    }

    /// Lean's `MatcherApp.transform`: a possibly type-changing transformation of a matcher application. `on_params`
    /// runs on the parameters and discriminants, `on_motive` on the motive's body (with its parameters), `on_alt` on
    /// each alternative's body (with its index, its expected type from the new motive and its locals) and
    /// `on_remaining` on the remaining arguments. With `use_splitter` the matcher becomes its splitter; with
    /// `add_equalities` each discriminant without one gets an equation `discr = x` (`HEq` across types) in the
    /// motive, passed `rfl` among the remaining arguments.
    #[allow(clippy::too_many_arguments)]
    pub fn matcher_app_transform(
        &mut self,
        a: &MatcherApp,
        use_splitter: bool,
        add_equalities: bool,
        on_params: &mut dyn FnMut(&mut Self, Expr) -> R<Expr>,
        on_motive: &mut dyn FnMut(&mut Self, &[Expr], Expr) -> R<Expr>,
        on_alt: &mut dyn FnMut(&mut Self, usize, Expr, &AltFVars, Expr) -> R<Expr>,
        on_remaining: &mut dyn FnMut(&mut Self, &[Expr]) -> R<Vec<Expr>>,
    ) -> R<MatcherApp> {
        let is_cases_on = !self.m.info().matchers.contains_key(&a.matcher_name);
        let num_discr_eqs = if is_cases_on { 0 } else { a.discr_eqs.iter().filter(|&&h| h).count() };
        let mut params = Vec::new();
        for &p in &a.params {
            params.push(on_params(self, p)?);
        }
        let mut discrs = Vec::new();
        for &d in &a.discrs {
            discrs.push(on_params(self, d)?);
        }
        let saved = self.m.lctx();
        let r = (|| {
            let (args, body) = self.lambda_telescope(a.motive);
            if args.len() != a.discrs.len() {
                return err(format!("unexpected matcher application, motive must be lambda expression with #{} arguments", a.discrs.len()));
            }
            let mut body = on_motive(self, &args, body)?;
            let mut add_heq: Vec<Option<bool>> = Vec::new();
            let mut discr_eqs = Vec::new();
            for ((&arg, &d), &di) in args.iter().zip(&discrs).zip(&a.discr_eqs) {
                if add_equalities && !di && !self.m.is_proof(arg)? {
                    let heq = self.mk_eq_heq(d, arg)?;
                    let is_heq = self.m.st_ref().const_name(self.m.st_ref().app_fn(heq)) == Some(self.m.n("HEq"));
                    body = self.mk_arrow(heq, body)?;
                    add_heq.push(Some(is_heq));
                    discr_eqs.push(true);
                } else {
                    add_heq.push(None);
                    discr_eqs.push(di);
                }
            }
            let u = self.m.get_level(body)?;
            Ok::<_, crate::meta::Ex>((self.m.mk_lambda(&args, body)?, u, add_heq, discr_eqs))
        })();
        self.m.set_lctx(saved);
        let (motive, u_elim, add_heq, discr_eqs) = r?;
        let mut levels = a.matcher_levels.clone();
        if let Some(pos) = a.uelim_pos {
            levels[pos] = u_elim;
        }
        // `Eq.refl`s for the equations added, as extra arguments.
        let mut remaining = Vec::new();
        let mut extra = 0;
        for (&d, b) in discrs.iter().zip(&add_heq).rev() {
            if let Some(is_heq) = *b {
                let t = self.m.infer(d)?;
                let lu = self.m.get_level(t)?;
                remaining.push(if is_heq { self.mk_const_app("HEq.refl", &[lu], &[t, d]) } else { self.mk_const_app("Eq.refl", &[lu], &[t, d]) });
                extra += 1;
            }
        }
        let aux_of = |me: &mut Self, name: Name| {
            let f = me.m.st().cnst(name, &levels);
            let mut x = me.m.st().apps(f, &params);
            x = me.m.st().app(x, motive);
            me.m.st().apps(x, &discrs)
        };
        let mut alts = Vec::new();
        let mut name = a.matcher_name;
        if use_splitter && !is_cases_on {
            let aux1 = aux_of(self, a.matcher_name);
            self.prepend_error(crate::md![
                "failed to transform matcher, type error when constructing new pre-splitter motive:",
                MsgData::indent_expr(aux1), "\nfailed with",
            ], |me| me.m.check(aux1))?;
            let orig_alt_types = self.infer_argument_types_n(a.alts.len(), aux1)?;
            let eqns = self.match_eqns(a.matcher_name)?;
            name = eqns.splitter;
            let aux2 = aux_of(self, name);
            self.prepend_error(crate::md![
                "failed to transform matcher, type error when constructing splitter motive:",
                MsgData::indent_expr(aux2), "\nfailed with",
            ], |me| me.m.check(aux2))?;
            let alt_types = self.infer_argument_types_n(a.alts.len(), aux2)?;
            for i in 0..a.alts.len() {
                let info = a.alt_infos[i].clone();
                let sinfo = eqns.splitter_info.alt_infos[i].clone();
                let saved = self.m.lctx();
                let r = (|| {
                    let (ys, _, args, _) = self.forall_alt_telescope(orig_alt_types[i], info.num_fields as usize, info.has_unit_thunk, 0)?;
                    let mut alt_type = self.instantiate_forall(alt_types[i], &ys)?;
                    if info.has_unit_thunk {
                        let unit = self.m.n("Unit.unit");
                        let unit = self.cnst(unit, &[]);
                        alt_type = self.instantiate_forall(alt_type, &[unit])?;
                    }
                    let (ys2, t) = self.forall_bounded(alt_type, sinfo.num_overlaps as usize)?;
                    let (ys3, t) = self.forall_bounded(t, num_discr_eqs)?;
                    let (ys4, alt_type) = self.forall_bounded(t, extra)?;
                    let mut alt_params = args.clone();
                    alt_params.extend(ys3.iter().copied());
                    let alt = self.instantiate_lambda(a.alts[i], &alt_params)?;
                    let fvars = AltFVars { args, fields: ys.clone(), overlaps: ys2.clone(), discr_eqs: ys3.clone(), extra_eqs: ys4.clone() };
                    let alt = on_alt(self, i, alt_type, &fvars, alt)?;
                    let mut bs = ys;
                    bs.extend(ys2);
                    bs.extend(ys3);
                    bs.extend(ys4);
                    let alt = self.m.mk_lambda(&bs, alt)?;
                    if sinfo.has_unit_thunk {
                        // `Function.const Unit alt'`: no `x : Unit` in the context of the alternative.
                        let t = self.m.infer(alt)?;
                        let lu = self.m.get_level(t)?;
                        let unit = self.m.n("Unit");
                        let unit = self.cnst(unit, &[]);
                        let one = self.m.st().lv.one();
                        Ok(self.mk_const_app("Function.const", &[lu, one], &[t, unit, alt]))
                    } else {
                        Ok(alt)
                    }
                })();
                self.m.set_lctx(saved);
                alts.push(r?);
            }
        } else {
            let aux = aux_of(self, a.matcher_name);
            self.prepend_error(crate::md![
                "failed to transform matcher, type error when constructing new motive:",
                MsgData::indent_expr(aux),
            ], |me| me.m.check(aux))?;
            let alt_types = self.infer_argument_types_n(a.alts.len(), aux)?;
            for i in 0..a.alts.len() {
                let saved = self.m.lctx();
                let r = (|| {
                    // The alternative's own binder names are kept (`withUserNames`).
                    let mut names = Vec::new();
                    let mut l = a.alts[i];
                    while let E::Lam(n, _, _, b) = self.m.st_ref().get(l) {
                        names.push(n);
                        l = b;
                    }
                    let (xs, t) = self.forall_bounded_named(alt_types[i], a.alt_num_params[i], &names)?;
                    let (ys4, alt_type) = self.forall_bounded(t, extra)?;
                    let alt = self.instantiate_lambda(a.alts[i], &xs)?;
                    let fvars = AltFVars { args: xs.clone(), fields: xs.clone(), overlaps: Vec::new(), discr_eqs: Vec::new(), extra_eqs: ys4.clone() };
                    let alt = on_alt(self, i, alt_type, &fvars, alt)?;
                    let mut bs = xs;
                    bs.extend(ys4);
                    self.m.mk_lambda(&bs, alt)
                })();
                self.m.set_lctx(saved);
                alts.push(r?);
            }
        }
        remaining.extend(on_remaining(self, &a.remaining)?);
        Ok(MatcherApp { matcher_name: name, matcher_levels: levels, params, motive, discrs, discr_eqs, alts, remaining, ..a.clone() })
    }

    /// Lean's `MatcherApp.inferMatchType`: the motive replaced by one inferred from the alternatives' types, as a
    /// match on the motive's parameters into `Prop` over the splitter, each alternative coerced to the type the new
    /// motive gives it. The coercions are definitional (Lean proves them by `Split.simpMatchTarget` and `rfl`).
    pub fn matcher_app_infer_match_type(&mut self, a: &MatcherApp) -> R<MatcherApp> {
        let n_extra = a.remaining.len();
        let a0 = a.clone();
        self.matcher_app_transform(
            a,
            true,
            false,
            &mut |_, e| Ok(e),
            &mut |me, motive_args, body| {
                let extra = me.arrow_domains_n(n_extra, body)?;
                let prop = me.m.st().sort(crate::level::Level(0));
                let prop_motive = me.m.mk_lambda(motive_args, prop)?;
                let mut prop_alts = Vec::new();
                for &alt in &a0.alts {
                    let saved = me.m.lctx();
                    let r = (|| {
                        let (xs, body) = me.lambda_telescope(alt);
                        let (xs1, xs2) = xs.split_at(xs.len().saturating_sub(n_extra));
                        let alt_type = me.m.infer(body)?;
                        for &x in xs2 {
                            if me.has_local(alt_type, x) {
                                return me.throw_msg(crate::md!["Type ", alt_type, " of alternative ", alt, " still depends on ", x]);
                            }
                        }
                        me.m.mk_lambda(xs1, alt_type)
                    })();
                    me.m.set_lctx(saved);
                    prop_alts.push(r?);
                }
                let mut levels = a0.matcher_levels.clone();
                if let Some(pos) = a0.uelim_pos {
                    levels[pos] = me.m.st().lv.one();
                }
                let tm = MatcherApp { motive: prop_motive, matcher_levels: levels, discrs: motive_args.to_vec(), alts: prop_alts, remaining: Vec::new(), ..a0.clone() };
                let mut t = me.matcher_app_to_expr(&tm);
                for &d in extra.iter().rev() {
                    t = me.mk_arrow(d, t)?;
                }
                Ok(t)
            },
            &mut |me, _, exp_alt_type, _, alt| {
                let alt_type = me.m.infer(alt)?;
                let eq = me.mk_eq(exp_alt_type, alt_type)?;
                let proof = me.m.new_mvar(eq, crate::meta::MKind::SyntheticOpaque);
                let goal = me.simp_match_target(me.mvar_id(proof))?;
                if let Err(ex) = me.mvar_refl(goal) {
                    if ex.is_runtime() { return Err(ex); }
                    let reference = me.get_ref().clone();
                    let message = me.msg(crate::md!["Cannot close goal after splitting: ", MsgData::Goal(goal)]);
                    me.log_at(&reference, crate::elab::log::Severity::Information, message)?;
                    me.admit_goal(goal, true)?;
                }
                me.mk_app_m("Eq.mpr", &[proof, alt])
            },
            &mut |_, r| Ok(r.to_vec()),
        )
    }

    /// Lean's `MatcherApp.refineThrough?`: for `B[discrs]`, each alternative's `fun ys => B[C_i[ys]]`; `None`
    /// where Lean's `refineThrough` throws.
    pub fn matcher_app_refine_through(&mut self, a: &MatcherApp, e: Expr) -> Option<Vec<Expr>> {
        let s = self.m.save();
        let saved = self.m.lctx();
        let r = self.refine_through_core(a, e);
        self.m.set_lctx(saved);
        match r {
            Ok(r) => Some(r),
            Err(_) => {
                self.m.restore(s);
                None
            }
        }
    }

    fn refine_through_core(&mut self, a: &MatcherApp, e: Expr) -> R<Vec<Expr>> {
        let (motive_args, _) = self.lambda_telescope(a.motive);
        if motive_args.len() != a.discrs.len() {
            return err("failed to transfer argument through matcher application, motive must be lambda expression");
        }
        let mut e_abst = e;
        for i in (0..a.discrs.len()).rev() {
            let ab = self.m.kabstract(e_abst, a.discrs[i], &Occurrences::All)?;
            e_abst = self.m.st().instantiate1(ab, motive_args[i]);
        }
        let e_eq = self.mk_eq(e_abst, e_abst)?;
        let mut levels = a.matcher_levels.clone();
        if let Some(pos) = a.uelim_pos {
            levels[pos] = Level(0);
        }
        let motive = self.m.mk_lambda(&motive_args, e_eq)?;
        let f = self.m.st().cnst(a.matcher_name, &levels);
        let mut aux = self.m.st().apps(f, &a.params);
        aux = self.m.st().app(aux, motive);
        aux = self.m.st().apps(aux, &a.discrs);
        if !self.m.is_type_correct(aux) {
            return err("failed to transfer argument through matcher application, type error when constructing the new motive");
        }
        let aux_type = self.m.infer(aux)?;
        let (alt_auxs, _) = self.m.forall_telescope(aux_type);
        let mut out = Vec::new();
        for (k, &x) in alt_auxs.iter().enumerate().take(a.alt_num_params.len()) {
            let t = self.m.fdecl(self.m.fvar_id(x)).ty;
            let n = a.alt_num_params[k];
            let (fvs, body) = self.forall_bounded(t, n)?;
            if fvs.len() != n {
                return err("failed to transfer argument through matcher application, alt type must be a telescope");
            }
            let (_, args) = self.m.st_ref().app_args(body);
            if args.len() != 3 {
                return err("failed to transfer argument through matcher application: unexpected alternative type");
            }
            out.push(self.m.mk_lambda(&fvs, args[2])?);
        }
        Ok(out)
    }

    /// Lean's `mkArrow`: the binder a fresh `x` (`mkFreshUserName`).
    pub(in crate::elab) fn mk_arrow(&mut self, a: Expr, b: Expr) -> R<Expr> {
        let x = self.macro_scoped("x");
        let b = self.m.st().lift_loose(b, 0, 1);
        Ok(self.m.st().pi(x, crate::expr::BI::Default, a, b))
    }
}
