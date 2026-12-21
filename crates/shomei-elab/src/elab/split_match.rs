//! `split` on a `match` (Lean's `Meta/Tactic/Split.lean`, `splitMatch`): the discriminants generalized to variables
//! where they are not, the matcher's splitter applied, each case's equations unified, and the `match` in each case
//! rewritten by its equation (or reduced).
use super::Elab;
use super::goal::FVarSubst;
use super::lean_meta::traces::Part as TracePart;
use crate::meta::trace::Class as TraceClass;
use super::simp::{SimpCfg, SimpCtx, UnfoldPre};
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{Ex, R, msg_data::MsgData};
use crate::name::Name;

pub(super) enum SplitMatchError {
    DiscrGeneralization,
    Elaboration(Ex),
}

impl From<Ex> for SplitMatchError {
    fn from(ex: Ex) -> Self { Self::Elaboration(ex) }
}

impl<C: Core> Elab<C> {
    /// Lean's `splitMatch`: the goal `g` split on the matcher application `e`.
    pub(super) fn split_match(&mut self, g: u32, e: Expr) -> R<Goals> {
        match self.split_match_core(g, e) {
            Ok(goals) => Ok(goals),
            Err(SplitMatchError::DiscrGeneralization) => self.throw_msg(Self::split_discr_error(e)),
            Err(SplitMatchError::Elaboration(ex)) => Err(ex),
        }
    }

    pub(super) fn split_discr_error(e: Expr) -> MsgData {
        crate::md![
            "`split` tactic failed to generalize discriminant(s) at", MsgData::indent_expr(e),
            "\nresulting expression was not type correct\npossible solution: generalize discriminant(s) manually before using `split`",
        ]
    }

    fn split_internal_error(&mut self, msg: MsgData) -> Ex {
        Ex::error(self.msg(crate::md![msg, MsgData::note(
            "This error typically occurs when the `split` tactic's internal functions have been used in a new metaprogram"
        )]))
    }

    pub(super) fn split_match_core(&mut self, g: u32, e: Expr) -> Result<Goals, SplitMatchError> {
        self.goal_type(g);
        let Some(app) = self.match_matcher_app(e, false) else {
            return Err(self.split_internal_error(crate::md![
                "Internal error in `split` tactic: Match application expected", MsgData::indent_expr(e),
            ]).into());
        };
        let eqns = self.match_eqns(app.matcher_name)?;
        let gs = self.apply_match_splitter(g, app.matcher_name, &app.matcher_levels, &app.params, &app.discrs)?;
        let arity = app.params.len() + 1 + app.discrs.len() + app.alts.len();
        let mut out = Vec::new();
        for (i, g) in gs.into_iter().enumerate() {
            out.push(self.simp_match_target_with(g, UnfoldPre::Match { matcher: app.matcher_name, eqn: eqns.eqn_names[i], arity })?);
        }
        Ok(out)
    }

    /// Lean's `applyMatchSplitter`.
    fn apply_match_splitter(&mut self, g: u32, matcher: Name, us: &[crate::level::Level], params: &[Expr], discrs: &[Expr]) -> Result<Goals, SplitMatchError> {
        let Some(info) = self.m.info().matchers.get(&matcher).map(|m| m.to_owned()) else {
            return Err(self.split_internal_error(crate::md![
                "Internal error in `split` tactic: `", MsgData::Name(matcher),
                "` is not an auxiliary declaration used to encode `match`-expressions",
            ]).into());
        };
        let eqns = self.match_eqns(matcher)?;
        self.goal_type(g);
        let splitter_pre = self.m.st().cnst(eqns.splitter, us);
        let splitter_pre = self.m.st().apps(splitter_pre, params);
        let t = self.m.infer(splitter_pre)?;
        let t = self.m.whnf_forall(t)?;
        let E::Pi(_, _, motive_type, _) = self.m.st_ref().get(t) else {
            return Err(Ex::error("split: the splitter takes no motive").into());
        };
        let debug = self.m.opts().trace_meta.enabled(TraceClass::SplitDebug);
        if debug {
            self.capture_trace("split.debug", &[TracePart::Text("applyMatchSplitter\n"), TracePart::Goal(g)])?;
        }
        let (discrs, g) = self.generalize_match_prop_discrs(g, discrs)?;
        if debug {
            self.capture_trace("split.debug", &[TracePart::Text("after generalizeMatchPropDiscrs\n"), TracePart::Goal(g)])?;
        }
        let (discr_ids, discr_eqs, g) = self.generalize_match_discrs(g, matcher, motive_type, &discrs)?;
        if debug {
            self.capture_trace("split.debug", &[TracePart::Text("after generalizeMatchDiscrs\n"), TracePart::Goal(g)])?;
        }
        self.goal_type(g);
        let targets: Vec<Expr> = discr_ids.iter().map(|&x| self.m.st().fvar(x)).collect();
        let g = self.generalize_targets_eq(g, motive_type, &targets)?;
        if debug {
            self.goal_type(g);
            let mut parts = vec![TracePart::Text("discrEqs after generalizeTargetsEq: [")];
            for (i, x) in discr_eqs.iter().enumerate() {
                if i > 0 { parts.push(TracePart::Text(", ")); }
                parts.push(TracePart::Expr(self.m.st().fvar(*x)));
            }
            parts.push(TracePart::Text("]"));
            self.capture_trace("split.debug", &parts)?;
            self.capture_trace("split.debug", &[TracePart::Text("after generalize\n"), TracePart::Goal(g)])?;
        }
        let num_eqs = discrs.len();
        let (new_ids, g) = self.intro_n(g, discrs.len(), &[], false, false)?;
        if debug {
            self.capture_trace("split.debug", &[TracePart::Text("after introN\n"), TracePart::Goal(g)])?;
        }
        let discrs_new: Vec<Expr> = new_ids.iter().map(|&x| self.m.st().fvar(x)).collect();
        let mvar_type = self.goal_type(g);
        let elim_univ = self.m.get_level(mvar_type)?;
        let mut us = us.to_vec();
        match info.uelim_pos {
            Some(p) => us[p as usize] = elim_univ,
            None => {
                if elim_univ != crate::level::LevelStore::ZERO {
                    return Err(Ex::error(self.msg(crate::md![
                        "`split` tactic failed to split a match-expression: The splitter auxiliary theorem `",
                        MsgData::ConstName(eqns.splitter), "` can only eliminate into `Prop`",
                    ])).into());
                }
            }
        }
        let splitter = self.m.st().cnst(eqns.splitter, &us);
        let splitter = self.m.st().apps(splitter, params);
        let motive = self.m.mk_lambda(&discrs_new, mvar_type)?;
        let splitter = self.m.st().app(splitter, motive);
        let splitter = self.m.st().apps(splitter, &discrs_new);
        self.m.check(splitter)?;
        if debug {
            self.capture_trace("split.debug", &[TracePart::Text("after check splitter")])?;
        }
        let gs = self.apply_n(g, splitter, eqns.eqn_names.len(), true)?;
        let num_discr_eqs = info.discr_hnames.iter().filter(|h| h.is_some()).count();
        let mut out = Vec::new();
        for (i, g) in gs.into_iter().enumerate() {
            let ai = &eqns.splitter_info.alt_infos[i];
            let g = if ai.has_unit_thunk {
                if debug {
                    let message = format!("introducing unit param for alt {i}");
                    self.capture_trace("split.debug", &[TracePart::Text(&message)])?;
                }
                let (xs, g) = self.intro_n(g, 1, &[], false, false)?;
                self.try_clear(g, xs[0])
            } else {
                self.intro_n(g, (ai.num_fields + ai.num_overlaps) as usize, &[], false, false)?.1
            };
            if debug {
                self.capture_trace("split.debug", &[TracePart::Text("before unifyEqs\n"), TracePart::Goal(g)])?;
            }
            if let Some((g, fsub)) = self.unify_eqs(num_discr_eqs + num_eqs, g, FVarSubst::default(), None)? {
                if debug {
                    self.capture_trace("split.debug", &[TracePart::Text("after unifyEqs\n"), TracePart::Goal(g)])?;
                }
                out.push(self.subst_discr_eqs(g, fsub, &discr_eqs)?);
            }
        }
        Ok(out)
    }

    /// Lean's `generalizeMatchPropDiscrs`: the discriminants that are proofs but not variables generalized.
    fn generalize_match_prop_discrs(&mut self, mut g: u32, discrs: &[Expr]) -> R<(Vec<Expr>, u32)> {
        let mut out = Vec::new();
        for &d in discrs {
            self.goal_type(g);
            if !matches!(self.m.st_ref().get(d), E::FVar(_)) && self.m.is_proof(d)? {
                let (ids, g2) = self.generalize(g, &[(d, None, None)])?;
                g = g2;
                out.push(self.m.st().fvar(ids[0]));
                continue;
            }
            out.push(d);
        }
        Ok((out, g))
    }

    /// Lean's `generalizeMatchDiscrs`: each discriminant a variable, the target's `match`es on the discriminants
    /// made `match`es on fresh variables `x` with equations `discr = x` (an alternative's own equation `discr =
    /// pattern` then `x = pattern`, its uses `h.trans h'`); the new variables, the equations, and the goal.
    fn generalize_match_discrs(&mut self, g: u32, matcher: Name, motive_type: Expr, discrs: &[Expr]) -> Result<(Vec<u32>, Vec<u32>, u32), SplitMatchError> {
        if discrs.iter().all(|&d| matches!(self.m.st_ref().get(d), E::FVar(_))) {
            if self.m.opts().trace_meta.enabled(TraceClass::SplitDebug) {
                self.capture_trace("split.debug", &[TracePart::Text("no need to generalize discriminants, all are fvars")])?;
            }
            return Ok((discrs.iter().map(|&d| self.m.fvar_id(d)).collect(), Vec::new(), g));
        }
        let info = self.m.info().matchers.get(&matcher).map(|m| m.to_owned()).expect("known matcher");
        let num_discr_eqs = info.discr_hnames.iter().filter(|h| h.is_some()).count();
        let arity = info.num_params as usize + 1 + info.num_discrs as usize + info.alt_num_params.len();
        let target = self.goal_type(g);
        let saved = self.m.lctx();
        let r = (|| -> Result<_, SplitMatchError> {
            let (discr_vars, _) = self.m.forall_telescope(motive_type);
            // `withEqs`.
            let mut eqs = Vec::new();
            let mut rfls = Vec::new();
            for (&d, &v) in discrs.iter().zip(&discr_vars) {
                let t = self.mk_eq_heq(d, v)?;
                let n = self.m.n("heq");
                let n = self.inaccessible(n);
                let is_eq = self.m.st_ref().const_name(self.m.st_ref().app_fn(t)) == Some(self.m.n("Eq"));
                eqs.push(self.m.push_local(n, t, None, BI::Default, false));
                let dt = self.m.infer(d)?;
                let u = self.m.get_level(dt)?;
                rfls.push(if is_eq { self.mk_const_app("Eq.refl", &[u], &[dt, d]) } else { self.mk_const_app("HEq.refl", &[u], &[dt, d]) });
            }
            let mut found = false;
            let new_target = self.split_new_target(target, matcher, arity, discrs, &discr_vars, &eqs, &info, num_discr_eqs, &mut found)?;
            if !found {
                return Err(self.split_internal_error("Internal error in `split` tactic: Failed to find match-expression discriminants".into()).into());
            }
            let mut bs = discr_vars.clone();
            bs.extend(eqs.iter().copied());
            let t = self.m.mk_forall(&bs, new_target)?;
            if let Err(ex) = self.m.check(t) {
                if self.m.opts().trace_meta.enabled(TraceClass::SplitDebug) {
                    self.capture_trace("split.debug", &[
                        TracePart::Text("targetNew not type correct:"), TracePart::Indent(t),
                        TracePart::Text("\n"), TracePart::Exception(&ex),
                    ])?;
                }
                return Err(SplitMatchError::DiscrGeneralization);
            }
            Ok((t, rfls))
        })();
        self.m.set_lctx(saved);
        let (t, rfls) = r?;
        let ng = self.new_goal_of(g, t);
        let v = self.m.st().apps(ng, discrs);
        let v = self.m.st().apps(v, &rfls);
        self.m.assign(g, v);
        let ng = self.mvar_id(ng);
        if self.m.opts().trace_meta.enabled(TraceClass::SplitDebug) {
            self.capture_trace("split.debug", &[TracePart::Text("targetNew:\n"), TracePart::Goal(ng)])?;
        }
        let (discrs2, ng) = self.intro_n(ng, discrs.len(), &[], false, true)?;
        let (eqs2, ng) = self.intro_n(ng, discrs.len(), &[], false, true)?;
        Ok((discrs2, eqs2, ng))
    }

    /// `mkNewTarget` of `generalizeMatchDiscrs`: `e` with its applications of `matcher` on `discrs` on `vars` instead.
    #[allow(clippy::too_many_arguments)]
    fn split_new_target(&mut self, e: Expr, matcher: Name, arity: usize, discrs: &[Expr], vars: &[Expr], eqs: &[Expr], info: &crate::info::MatcherInfo, num_discr_eqs: usize, found: &mut bool) -> R<Expr> {
        let (f, args) = self.m.st_ref().app_args(e);
        let args = args.to_vec();
        // `transform` visits each whole application. Generalizing a matcher prefix of an overapplication would
        // leave its additional arguments with their original types, which can depend on the discriminants.
        if self.m.st_ref().const_name(f) == Some(matcher) && args.len() == arity {
            let np = info.num_params as usize + 1;
            let nd = info.num_discrs as usize;
            // `matcherDiscr == discr`: `Expr.eqv`, up to binder names.
            if args[np..np + nd].iter().zip(discrs).all(|(&a, &d)| self.alpha_eq(a, d)) {
                *found = true;
                let mut new_args = args.clone();
                new_args[np..np + nd].copy_from_slice(vars);
                for (i, &alt) in args[np + nd..arity].iter().enumerate() {
                    let alt_num_params = info.alt_num_params[i] as usize;
                    let saved = self.m.lctx();
                    let r = (|| {
                        let mut xs = Vec::new();
                        let mut b = alt;
                        while let E::Lam(x, bi, d, body) = self.m.st_ref().get(b) {
                            let d = self.m.st().instantiate_rev(d, &xs);
                            xs.push(self.m.push_local(x, d, None, bi, false));
                            b = body;
                        }
                        let body = self.m.st().instantiate_rev(b, &xs);
                        if xs.len() < alt_num_params || alt_num_params < num_discr_eqs {
                            return self.throw_msg(crate::md![
                                "Internal error in `split` tactic: Encountered an unexpected `match` expression alternative",
                                MsgData::note("This error typically occurs when the `match` expression has been constructed using metaprogramming."),
                            ]);
                        }
                        let inner = self.split_new_target(body, matcher, arity, discrs, vars, eqs, info, num_discr_eqs, found)?;
                        let body = self.m.mk_lambda(&xs[alt_num_params..], inner)?;
                        let ys = &xs[..alt_num_params - num_discr_eqs];
                        if num_discr_eqs == 0 {
                            return self.m.mk_lambda(ys, body);
                        }
                        let alt_eqs = &xs[alt_num_params - num_discr_eqs..alt_num_params];
                        // `withNewAltEqs`: each alternative's `h : discr = pattern` as `h' : x = pattern`, its uses `eq.trans h'`.
                        let eqs2: Vec<Expr> = eqs.iter().zip(&info.discr_hnames).filter(|(_, h)| h.is_some()).map(|(&e, _)| e).collect();
                        let mut news = Vec::new();
                        let mut body = body;
                        for (j, &h) in alt_eqs.iter().enumerate() {
                            let hid = self.m.fvar_id(h);
                            let hd = self.m.fdecl(hid).clone();
                            let eq = eqs2[j];
                            let eq_ty = self.m.infer(eq)?;
                            let (ef, ea) = self.m.st_ref().app_args(eq_ty);
                            let (af, aa) = self.m.st_ref().app_args(hd.ty);
                            let (ea, aa) = (ea.to_vec(), aa.to_vec());
                            let heq = self.m.n("HEq");
                            let eq_name = self.m.n("Eq");
                            let (ef, af) = (self.m.st_ref().const_name(ef), self.m.st_ref().const_name(af));
                            let is_heq = ef == Some(heq) && af == Some(heq) && ea.len() == 4 && aa.len() == 4;
                            let new_ty = if is_heq {
                                self.mk_heq_of(ea[2], ea[3], aa[2], aa[3])?
                            } else if ef == Some(eq_name) && af == Some(eq_name) && ea.len() == 3 && aa.len() == 3 {
                                self.mk_eq(ea[2], aa[2])?
                            } else {
                                return Err(self.split_internal_error(
                                    "Internal error in `split` tactic: Encountered unexpected auxiliary equalities created to generalize `match`-expression discriminant".into()
                                ));
                            };
                            let hn = self.m.push_local(hd.name, new_ty, None, BI::Default, false);
                            let tr = if is_heq {
                                let u = self.m.get_level(ea[0])?;
                                self.mk_const_app("HEq.trans", &[u], &[ea[0], ea[2], aa[2], ea[1], ea[3], aa[3], eq, hn])
                            } else {
                                self.mk_eq_trans(eq, hn)?
                            };
                            body = self.replace_fvar(body, hid, tr);
                            news.push(hn);
                        }
                        let mut bs = ys.to_vec();
                        bs.extend(news);
                        self.m.mk_lambda(&bs, body)
                    })();
                    self.m.set_lctx(saved);
                    new_args[np + nd + i] = r?;
                }
                return Ok(self.m.st().apps(f, &new_args));
            } else if self.m.opts().trace_meta.enabled(TraceClass::SplitDebug)
                && let Some((&app_discr, &discr)) = args[np..np + nd].iter().zip(discrs).find(|&(&a, &d)| !self.alpha_eq(a, d))
            {
                self.capture_trace("split.debug", &[
                    TracePart::Text("discr mismatch "), TracePart::Expr(app_discr), TracePart::Text(" != "), TracePart::Expr(discr),
                ])?;
            }
        }
        if self.m.st_ref().find_const(e, &mut |c| c == matcher).is_none() {
            return Ok(e);
        }
        Ok(match self.m.st_ref().get(e) {
            E::App(..) => {
                let f2 = self.split_new_target(f, matcher, arity, discrs, vars, eqs, info, num_discr_eqs, found)?;
                let mut a2 = Vec::with_capacity(args.len());
                let mut changed = f2 != f;
                for a in args {
                    let v = self.split_new_target(a, matcher, arity, discrs, vars, eqs, info, num_discr_eqs, found)?;
                    changed |= v != a;
                    a2.push(v);
                }
                if !changed { e } else { self.m.st().apps(f2, &a2) }
            }
            E::Lam(..) | E::Pi(..) | E::Let(..) => {
                let saved = self.m.lctx();
                let r = (|| {
                    let lam = matches!(self.m.st_ref().get(e), E::Lam(..));
                    let (x, b) = match self.m.st_ref().get(e) {
                        E::Lam(n, bi, d, b) | E::Pi(n, bi, d, b) => {
                            let d = self.split_new_target(d, matcher, arity, discrs, vars, eqs, info, num_discr_eqs, found)?;
                            (self.m.push_local(n, d, None, bi, false), b)
                        }
                        E::Let(n, t, v, b, nd) => {
                            let t = self.split_new_target(t, matcher, arity, discrs, vars, eqs, info, num_discr_eqs, found)?;
                            let v = self.split_new_target(v, matcher, arity, discrs, vars, eqs, info, num_discr_eqs, found)?;
                            (self.m.push_local(n, t, Some(v), BI::Default, nd), b)
                        }
                        _ => unreachable!(),
                    };
                    let b = self.m.st().instantiate1(b, x);
                    let b = self.split_new_target(b, matcher, arity, discrs, vars, eqs, info, num_discr_eqs, found)?;
                    let id = self.m.fvar_id(x);
                    if self.m.fdecl(id).val.is_some() {
                        self.m.mk_let_fvars(&[id], b, false)
                    } else {
                        self.m.mk_binding(lam, &[id], b, false)
                    }
                })();
                self.m.set_lctx(saved);
                r?
            }
            E::MData(kv, x) => {
                let x2 = self.split_new_target(x, matcher, arity, discrs, vars, eqs, info, num_discr_eqs, found)?;
                if x2 == x { e } else { self.m.st().mdata(kv, x2) }
            }
            E::Proj(n, i, x) => {
                let x2 = self.split_new_target(x, matcher, arity, discrs, vars, eqs, info, num_discr_eqs, found)?;
                if x2 == x { e } else { self.m.st().mk(E::Proj(n, i, x2)) }
            }
            _ => e,
        })
    }

    /// `HEq a b` with the types given.
    fn mk_heq_of(&mut self, at: Expr, a: Expr, bt: Expr, b: Expr) -> R<Expr> {
        let u = self.m.get_level(at)?;
        Ok(self.mk_const_app("HEq", &[u], &[at, a, bt, b]))
    }

    /// Lean's `substDiscrEqs`: each remaining discriminant equation substituted, either direction.
    fn subst_discr_eqs(&mut self, mut g: u32, mut fsub: FVarSubst, discr_eqs: &[u32]) -> R<u32> {
        for &h in discr_eqs {
            let x = fsub.get(&h).copied().unwrap_or_else(|| self.m.st().fvar(h));
            let E::FVar(x) = self.m.st_ref().get(x) else { continue };
            self.goal_type(g);
            let (x, g2) = self.heq_to_eq(g, x)?;
            g = g2;
            for symm in [false, true] {
                let s = self.save_elab();
                match self.subst_core(g, x, symm, fsub.clone(), false) {
                    Ok((fs, g2)) => {
                        fsub = fs;
                        g = g2;
                        break;
                    }
                    Err(ex) if ex.is_runtime() => return Err(ex),
                    Err(_) => self.restore_elab(&s),
                }
            }
        }
        Ok(g)
    }

    pub(super) fn simp_match_target(&mut self, g: u32) -> R<u32> {
        self.simp_match_target_with(g, UnfoldPre::Matchers)
    }

    /// Run Lean's split simplifier with the same congruence rules and local hypotheses
    /// for an entire target or for the selected alternative of one matcher.
    fn simp_match_target_with(&mut self, g: u32, pre: UnfoldPre) -> R<u32> {
        let cfg = SimpCfg {
            dsimp: false,
            fail_if_unchanged: false,
            let_to_have: true,
            eta_struct: 2,
            ..SimpCfg::neutral()
        };
        let mut ctx = SimpCtx::new(Vec::new(), cfg);
        ctx.simprocs = false;
        ctx.unfold_pre = Some(pre);
        let d = self.m.mdecl(g);
        let (t, lctx) = (d.ty, d.lctx);
        self.m.set_lctx(lctx);
        ctx.split_disch = Some((self.m.ctx_fvars(lctx), false));
        let t = self.m.instantiate_mvars(t);
        let eta = self.m.enter_eta_struct(false);
        let result = self.simp_main(&mut ctx, t);
        self.m.exit_eta_struct(eta);
        let r = result?;
        if r.expr == t && r.proof.is_none() {
            return Ok(g);
        }
        let ng = self.new_goal_of(g, r.expr);
        // `applySimpResultToTarget`'s `replaceTargetEq`/`replaceTargetDefEq`: the goal's type as stored (`getType`).
        let target = self.m.mdecl(g).ty;
        let u = self.m.get_level(target)?;
        let v = match r.proof {
            None => self.mk_const_app("id", &[u], &[target, ng]),
            Some(h) => self.eq_mpr_hinted(target, r.expr, h, ng)?,
        };
        self.m.assign(g, v);
        Ok(self.mvar_id(ng))
    }
}
