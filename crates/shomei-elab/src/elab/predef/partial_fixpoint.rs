//! Lean's `partial_fixpoint`, `inductive_fixpoint` and `coinductive_fixpoint` (`Elab/PreDefinition/PartialFixpoint`):
//! the functions of a clique as the fixpoint of their monotone body, `Order.fix` in a chain-complete partial order or
//! `Order.lfp_monotone` in a complete lattice of predicates; their unfolding equation (`PartialFixpoint.Eqns`) and
//! their (co)induction principles (`PartialFixpoint.Induction`).
use super::fixed_params::{FixedParamPerms, build_args, pick_fixed, pick_varying};
use super::{PreDef, DeclKind};
use super::super::Elab;
use crate::core::Core;
use crate::env::{Const, Block, Kind};
use crate::expr::{BI, E, Expr};
use crate::level::{Level, LevelStore};
use crate::meta::{MKind, R, err, msg_data::MsgData};
use crate::name::Name;
use crate::syntax::Syntax;

/// Lean's `PartialFixpointType`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FixpointType {
    Partial,
    Inductive,
    Coinductive,
}

/// Lean's `PartialFixpoint.EqnInfo`: the clique's functions, the packed non-recursive definition, the fixed
/// parameters, each function's fixpoint kind and its cleaned type and value (recursive calls as constants).
#[derive(Debug)]
pub struct EqnInfo {
    pub decl_names: Vec<Name>,
    pub non_rec: Name,
    pub perms: FixedParamPerms,
    pub types: Vec<FixpointType>,
    pub fun_types: Vec<Expr>,
    pub values: Vec<Expr>,
    pub lparams: Vec<Name>,
    pub fix_eq: Option<Name>,
}

impl<C: Core> Elab<C> {
    /// The fixpoint kind and `monotonicity` term of a `partial_fixpoint` hint.
    pub(super) fn fixpoint_hint(&self, t: &Syntax) -> (FixpointType, Option<Syntax>) {
        let k = self.m.st_ref().names.display(t.kind());
        let ty = if k.ends_with("coinductiveFixpoint") {
            FixpointType::Coinductive
        } else if k.ends_with("inductiveFixpoint") {
            FixpointType::Inductive
        } else {
            FixpointType::Partial
        };
        let opt = t.arg(1);
        (ty, (opt.nargs() > 0).then(|| opt.arg(1)))
    }

    /// Lean's `mkAppOptM`: `c` applied to its arguments, the given ones unified with their parameters and the others
    /// new metavariables (instances synthesized), its universe levels inferred.
    pub(super) fn app_opt_m(&mut self, c: &str, args: &[Option<Expr>]) -> R<Expr> {
        let n = self.m.n(c);
        self.app_opt_m_of(n, args)
    }

    /// `app_opt_m` of the constant `n`.
    pub(in crate::elab) fn app_opt_m_of(&mut self, n: Name, args: &[Option<Expr>]) -> R<Expr> {
        let c = self.m.st_ref().names.display(n);
        let Some((lparams, ty)) = self.m.find(n).map(|k| (k.lparams.clone(), k.ty)) else { return err(format!("unknown constant {c}")) };
        let us: Vec<Level> = lparams.iter().map(|_| self.m.new_lmvar()).collect();
        let mut t = self.m.st().instantiate_lparams(ty, &lparams, &us);
        let mut f = self.m.st().cnst(n, &us);
        let mut insts = Vec::new();
        for a in args {
            let tw = self.m.whnf(t)?;
            let E::Pi(_, bi, d, b) = self.m.st_ref().get(tw) else { return err(format!("mkAppOptM: too many arguments for {c}")) };
            let a = match a {
                Some(a) => {
                    let at = self.m.infer(*a)?;
                    if !self.m.is_def_eq(d, at)? {
                        return err(format!("mkAppOptM: argument type mismatch for {c}"));
                    }
                    *a
                }
                None if bi == BI::Inst => {
                    let i = self.m.new_mvar(d, MKind::Synthetic);
                    insts.push(i);
                    i
                }
                None => self.m.new_mvar(d, MKind::Natural),
            };
            f = self.m.st().app(f, a);
            t = self.m.st().instantiate1(b, a);
        }
        for i in insts {
            let id = self.mvar_id(i);
            let ty = self.m.mdecl(id).ty;
            let ty = self.m.instantiate_mvars(ty);
            match self.m.synth_instance(ty)? {
                Some(v) if self.m.is_def_eq(i, v)? => {}
                None => return self.throw_failed_to_synthesize(ty),
                Some(_) => return self.throw_msg(crate::md!["mkAppOptM: failed to synthesize ", ty]),
            }
        }
        let f = self.m.instantiate_mvars(f);
        if self.m.st_ref().ex.has_any_mvar(f) {
            return err(format!("mkAppOptM: {c} has unassigned arguments"));
        }
        Ok(f)
    }

    /// Whether `t`'s type is an application of the class `c`.
    fn type_is_app_of(&mut self, e: Expr, c: &str) -> R<bool> {
        let t = self.m.infer(e)?;
        let t = self.m.instantiate_mvars(t);
        let c = self.m.n(c);
        Ok(self.m.st_ref().const_name(self.m.st_ref().app_fn(t)) == Some(c))
    }

    /// Lean's `mkInstPiOfInstsForall`: an instance on `t[xs]` as one on `∀ xs, t[xs]` (`instCCPOPi`,
    /// `instCompleteLatticePi`).
    fn mk_inst_pi_of_insts_forall(&mut self, xs: &[Expr], inst: Expr) -> R<Expr> {
        let mut inst = inst;
        for &x in xs.iter().rev() {
            let c = if self.type_is_app_of(inst, "Lean.Order.CCPO")? {
                "Lean.Order.instCCPOPi"
            } else if self.type_is_app_of(inst, "Lean.Order.CompleteLattice")? {
                "Lean.Order.instCompleteLatticePi"
            } else {
                return err("mkInstPiOfInstForall: unexpected instance type");
            };
            let xt = self.m.infer(x)?;
            let lam = self.m.mk_lambda(&[x], inst)?;
            inst = self.app_opt_m(c, &[Some(xt), None, Some(lam)])?;
        }
        Ok(inst)
    }

    /// Lean's `mkPackedPPRodInstance`.
    fn mk_packed_pprod_instance(&mut self, insts: &[Expr]) -> R<Expr> {
        let ccpo = self.type_is_app_of(insts[0], "Lean.Order.CCPO")?;
        let c = if ccpo { "Lean.Order.instCCPOPProd" } else { "Lean.Order.instCompleteLatticePProd" };
        let (last, rest) = insts.split_last().expect("an instance");
        let mut r = *last;
        for &i in rest.iter().rev() {
            r = self.app_opt_m(c, &[None, None, Some(i), Some(r)])?;
        }
        Ok(r)
    }

    /// Lean's `toPartialOrder`.
    fn to_partial_order(&mut self, inst: Expr, ty: Option<Expr>) -> R<Expr> {
        let c = if self.type_is_app_of(inst, "Lean.Order.CCPO")? {
            "Lean.Order.CCPO.toPartialOrder"
        } else if self.type_is_app_of(inst, "Lean.Order.CompleteLattice")? {
            "Lean.Order.CompleteLattice.toPartialOrder"
        } else {
            return err("getUnderlyingOrder: unexpected instance type");
        };
        self.app_opt_m(c, &[ty, Some(inst)])
    }

    /// Lean's `replaceRecApps`: each call of a clique function `names[i]` as component `i` of `f` applied to its
    /// varying arguments.
    fn pf_replace_rec_apps(&mut self, names: &[Name], perms: &FixedParamPerms, packed_type: Expr, f: Expr, e: Expr, cache: &mut rustc_hash::FxHashMap<Expr, Expr>) -> R<Expr> {
        if let Some(&r) = cache.get(&e) {
            return Ok(r);
        }
        let (h, args) = self.m.st_ref().app_args(e);
        let args = args.to_vec();
        let r = if let Some(idx) = self.m.st_ref().const_name(h).and_then(|c| names.iter().position(|&n| n == c)) {
            let mut varying = pick_varying(&perms.perms[idx], &args);
            for a in varying.iter_mut() {
                *a = self.pf_replace_rec_apps(names, perms, packed_type, f, *a, cache)?;
            }
            let p = self.pprod_proj(names.len(), idx, packed_type, f);
            self.m.st().apps(p, &varying)
        } else {
            match self.m.st_ref().get(e) {
                E::App(a, b) => {
                    let a = self.pf_replace_rec_apps(names, perms, packed_type, f, a, cache)?;
                    let b = self.pf_replace_rec_apps(names, perms, packed_type, f, b, cache)?;
                    self.m.st().app(a, b)
                }
                E::Lam(x, bi, d, b) => {
                    let d = self.pf_replace_rec_apps(names, perms, packed_type, f, d, cache)?;
                    let b = self.pf_replace_rec_apps(names, perms, packed_type, f, b, cache)?;
                    self.m.st().lam(x, bi, d, b)
                }
                E::Pi(x, bi, d, b) => {
                    let d = self.pf_replace_rec_apps(names, perms, packed_type, f, d, cache)?;
                    let b = self.pf_replace_rec_apps(names, perms, packed_type, f, b, cache)?;
                    self.m.st().pi(x, bi, d, b)
                }
                E::Let(x, t, v, b, nd) => {
                    let t = self.pf_replace_rec_apps(names, perms, packed_type, f, t, cache)?;
                    let v = self.pf_replace_rec_apps(names, perms, packed_type, f, v, cache)?;
                    let b = self.pf_replace_rec_apps(names, perms, packed_type, f, b, cache)?;
                    self.m.st().mk(E::Let(x, t, v, b, nd))
                }
                E::MData(kv, b) => {
                    let b = self.pf_replace_rec_apps(names, perms, packed_type, f, b, cache)?;
                    self.m.st().mdata(kv, b)
                }
                E::Proj(s, i, b) => {
                    let b = self.pf_replace_rec_apps(names, perms, packed_type, f, b, cache)?;
                    self.m.st().mk(E::Proj(s, i, b))
                }
                _ => e,
            }
        };
        cache.insert(e, r);
        Ok(r)
    }

    /// `partialFixpoint`'s failure hook, in terms of the user's recursive functions.
    fn report_fixpoint_monotonicity(
        &mut self, clique: &[PreDef], perms: &FixedParamPerms, fixed: &[Expr], f: Expr, thms: &[Name],
    ) -> R<Vec<u32>> {
        // `unReplaceRecApps` substitutes the functions' provisional constants for the packed parameter.
        let E::Lam(_, _, _, body) = self.m.st_ref().get(f) else {
            return self.throw_msg(crate::md!["Expected lambda:", MsgData::Indent(f)]);
        };
        let mut functions = Vec::with_capacity(clique.len());
        for (predef, perm) in clique.iter().zip(&perms.perms) {
            let value = self.fixed_instantiate_lambda(perm, predef.value, fixed)?;
            let saved = self.m.lctx();
            let (varying, _) = self.lambda_telescope(value);
            let args = build_args(perm, fixed, &varying);
            let levels: Vec<_> = predef.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let c = self.m.st().cnst(predef.name, &levels);
            let call = self.m.st().apps(c, &args);
            let fun = self.m.mk_lambda(&varying, call);
            self.m.set_lctx(saved);
            functions.push(self.sym_eta_reduce(fun?));
        }
        let packed = self.pprod_mk(LevelStore::ZERO, &functions)?;
        let body = self.m.st().instantiate1(body, packed);
        let body = self.reduce_pprod_projs(body);
        let body = self.beta_reduce(body);

        let extra = if thms.is_empty() {
            MsgData::from("")
        } else {
            let names = MsgData::and_list(thms.iter().map(|&n| crate::md!["'", MsgData::ConstName(n), "'"]).collect());
            let mono_bind = self.m.n("Lean.Order.MonoBind");
            crate::md![
                "Tried to apply ", names, ", but failed.\nPossible cause: A missing `",
                MsgData::ConstName(mono_bind), "` instance.\nUse `set_option trace.Elab.Tactic.monotonicity true` to debug.",
            ]
        };
        if let Some(reference) = self.first_recursive_call(body) {
            self.with_ref(&reference, |me| me.throw_msg(crate::md![
                "Cannot eliminate recursive call `", MsgData::Syntax(reference.clone()), "` enclosed in",
                MsgData::Indent(body), "\n", extra,
            ]))
        } else {
            self.throw_msg(crate::md!["Cannot eliminate recursive call in", MsgData::Indent(body), "\n", extra])
        }
    }

    /// The first `hasRecAppSyntax` match in `Expr.find?`'s traversal order.
    fn first_recursive_call(&mut self, body: Expr) -> Option<Syntax> {
        let mut todo = vec![body];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(e) = todo.pop() {
            if !seen.insert(e) { continue; }
            match self.m.st_ref().get(e) {
                E::MData(kv, body) => {
                    if let Some(reference) = self.rec_app_syntax(kv) { return Some(reference); }
                    todo.push(body);
                }
                E::Proj(_, _, body) => todo.push(body),
                E::App(f, a) => todo.extend([a, f]),
                E::Lam(_, _, ty, body) | E::Pi(_, _, ty, body) => todo.extend([body, ty]),
                E::Let(_, ty, value, body, _) => todo.extend([body, value, ty]),
                _ => {}
            }
        }
        None
    }

    /// The order instance of one function (Lean's `insts` in `partialFixpoint`): over the function's parameters, the
    /// complete lattice of predicates (`ReverseImplicationOrder` for a coinductive fixpoint, `ImplicationOrder` for an
    /// inductive one), or the type's `CCPO` instance, else the flat order on a classical inhabitant.
    fn fixpoint_instance(&mut self, p: &PreDef, ty: FixpointType) -> R<Expr> {
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, _) = self.lambda_telescope(p.value);
            let t = self.instantiate_forall(p.ty, &xs)?;
            let inst = match ty {
                FixpointType::Coinductive | FixpointType::Inductive => {
                    let (ys, e) = self.m.forall_telescope_reducing(t)?;
                    if !matches!(self.m.st_ref().get(e), E::Sort(l) if l == LevelStore::ZERO) {
                        let kw = if ty == FixpointType::Coinductive { "coinductive_fixpoint" } else { "inductive_fixpoint" };
                        return err(format!("`{kw}` can only be used to define predicates"));
                    }
                    let c = if ty == FixpointType::Coinductive {
                        "Lean.Order.ReverseImplicationOrder.instCompleteLattice"
                    } else {
                        "Lean.Order.ImplicationOrder.instCompleteLattice"
                    };
                    let c = self.m.n(c);
                    let c = self.m.st().cnst(c, &[]);
                    self.mk_inst_pi_of_insts_forall(&ys, c)?
                }
                FixpointType::Partial => {
                    let u = self.m.get_level(t)?;
                    let cls = self.mk_const_app("Lean.Order.CCPO", &[u], &[t]);
                    match self.m.synth_instance(cls)? {
                        Some(i) => i,
                        None => {
                            let w = self.mk_inhabitant_for(|| crate::md!["failed to compile definition '", crate::meta::msg_data::MsgData::Name(p.name), "' using `partial_fixpoint`"], &[], p.ty)?;
                            let wx = self.m.st().apps(w, &xs);
                            let ne = self.app_opt_m("Nonempty.intro", &[None, Some(wx)])?;
                            let cw = self.app_opt_m("Classical.ofNonempty", &[None, Some(ne)])?;
                            self.app_opt_m("Lean.Order.FlatOrder.instCCPO", &[None, Some(cw)])?
                        }
                    }
                }
            };
            self.m.mk_lambda(&xs, inst)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `partialFixpoint`: the clique as one non-recursive definition, the fixpoint of the packed body, and each
    /// function as its component.
    pub(in crate::elab) fn partial_fixpoint(&mut self, clique: &[PreDef], target: Name, group: &mut super::PreDefGroup) -> R<Option<super::Elaborated>> {
        let hints: Vec<(FixpointType, Option<Syntax>)> = clique.iter().map(|p| self.fixpoint_hint(p.termination.partial_fixpoint.as_ref().expect("a fixpoint hint"))).collect();
        let lattice = |t: FixpointType| t != FixpointType::Partial;
        if hints.iter().any(|h| lattice(h.0)) && !hints.iter().all(|h| lattice(h.0)) {
            return err("partial_fixpoint: lattice-theoretic and chain-complete fixpoints in one clique");
        }
        let mut insts = Vec::new();
        for (p, h) in clique.iter().zip(&hints) {
            let reference = p.termination.partial_fixpoint.as_ref().expect("a fixpoint hint");
            insts.push(self.with_ref(reference, |me| me.fixpoint_instance(p, h.0))?);
        }
        let names: Vec<Name> = clique.iter().map(|p| p.name).collect();
        self.add_rec_funs_as_axioms(clique);
        // Each `withoutModifyingEnv` block adds the clique as axioms anew (`addAsAxiom`).
        self.fork_on_add_axioms(clique.len());
        let perms = self.fixed_param_perms(clique)?;
        let n = clique.len();
        let saved = self.m.lctx();
        let non_rec = (|| {
            let fixed = self.fixed_forall_telescope(&perms.perms[0], clique[0].ty)?;
            let mut insts2 = Vec::new();
            let mut types = Vec::new();
            for (i, p) in clique.iter().enumerate() {
                insts2.push(self.fixed_instantiate_lambda(&perms.perms[i], insts[i], &fixed)?);
                types.push(self.fixed_instantiate_forall(&perms.perms[i], p.ty, &fixed)?);
            }
            let packed_type = self.pprod_pack(LevelStore::ZERO, &types)?;
            let mut insts3 = Vec::new();
            for &inst in &insts2 {
                let lctx = self.m.lctx();
                let (xs, b) = self.lambda_telescope(inst);
                let r = self.mk_inst_pi_of_insts_forall(&xs, b);
                self.m.set_lctx(lctx);
                insts3.push(r?);
            }
            let packed_inst = self.mk_packed_pprod_instance(&insts3)?;
            let packed_po = self.to_partial_order(packed_inst, None)?;
            // Each body over the packed functions.
            let mut fs = Vec::new();
            for (i, p) in clique.iter().enumerate() {
                let body = self.fixed_instantiate_lambda(&perms.perms[i], p.value, &fixed)?;
                // `mkFreshUserName `f`.
                let fname = self.macro_scoped("f");
                self.fork_on_add_axioms(n);
                let lctx = self.m.lctx();
                let f = self.m.push_local(fname, packed_type, None, BI::Default, false);
                let r = (|| {
                    let b = self.pf_replace_rec_apps(&names, &perms, packed_type, f, body, &mut Default::default())?;
                    let b = self.m.st().head_beta(b);
                    self.m.mk_lambda(&[f], b)
                })();
                self.m.set_lctx(lctx);
                fs.push(r?);
            }
            // The monotonicity proofs.
            let mut hmonos = Vec::new();
            for (i, p) in clique.iter().enumerate() {
                let po = self.to_partial_order(insts3[i], Some(types[i]))?;
                let goal = self.app_opt_m("Lean.Order.monotone", &[Some(packed_type), Some(packed_po), Some(types[i]), Some(po), Some(fs[i])])?;
                let hmono = match &hints[i].1 {
                    Some(term) => {
                        // The monotonicity proofs are elaborated `withoutExporting`.
                        let exporting = self.replace_exporting(false);
                        let h = self.with_synthesize(|me| me.elab_ensuring(term, Some(goal)));
                        self.set_exporting(exporting);
                        let h = h?;
                        let h = self.m.instantiate_mvars(h);
                        let mvars = self.m.get_mvars(h);
                        if mvars.is_empty() {
                            h
                        } else {
                            self.log_unassigned_using_error_infos(&mvars, None)?;
                            self.mk_sorry(goal, true)?
                        }
                    }
                    None => {
                        // `solveMono` on a synthetic opaque goal.
                        let h = self.m.new_mvar(goal, MKind::SyntheticOpaque);
                        let hid = self.mvar_id(h);
                        let prefix = crate::md!["Could not prove '", MsgData::Name(p.name), "' to be monotone in its recursive calls:"];
                        self.prepend_error(prefix, |me| {
                            me.solve_mono(hid, |me, f, thms| me.report_fixpoint_monotonicity(clique, &perms, &fixed, f, thms))
                        })?;
                        self.m.instantiate_mvars(h)
                    }
                };
                hmonos.push((goal, hmono));
            }
            // `PProdN.genMk mkMonoPProd` on the pairs of a goal and its proof.
            let (last, rest) = hmonos.split_last().expect("a function");
            let (mut t2, mut hmono) = *last;
            let monotone = self.m.n("Lean.Order.monotone");
            for &(t1, h1) in rest.iter().rev() {
                let mut args_of = |me: &mut Self, t: Expr, h: Expr| -> R<Vec<Expr>> {
                    let (f, args) = me.m.st().app_args(t);
                    if me.m.st_ref().const_name(f) != Some(monotone) || args.len() != 5 {
                        return me.throw_msg(crate::md!["mkMonoPProd: unexpected type of", crate::meta::msg_data::MsgData::indent_expr(h)]);
                    }
                    Ok(args.to_vec())
                };
                let a1 = args_of(self, t1, h1)?;
                let a2 = args_of(self, t2, hmono)?;
                let (inst, inst1, inst2) = (a1[1], a1[3], a2[3]);
                hmono = self.app_opt_m("Lean.Order.PProd.monotone_mk", &[None, None, None, Some(inst1), Some(inst2), Some(inst), None, None, Some(h1), Some(hmono)])?;
                t2 = self.m.infer(hmono)?;
            }
            let fix = if self.type_is_app_of(packed_inst, "Lean.Order.CCPO")? { "Lean.Order.fix" } else { "Lean.Order.lfp_monotone" };
            let packed_value = self.app_opt_m(fix, &[Some(packed_type), Some(packed_inst), None, Some(hmono)])?;
            let packed_value = self.erase_rec_app_syntax(packed_value);
            let ty = self.m.mk_forall(&fixed, packed_type)?;
            let value = self.m.mk_lambda(&fixed, packed_value)?;
            Ok((ty, value))
        })();
        self.m.set_lctx(saved);
        let (ty, value) = non_rec?;
        let fixed_are_prefix = perms.perms[0].iter().enumerate().all(|(i, p)| match p {
            Some(k) => *k == i,
            None => perms.perms[0][i..].iter().all(|q| q.is_none()),
        });
        let non_rec_name = if n == 1 && fixed_are_prefix { clique[0].name } else { self.m.st().names.str(clique[0].name, "mutual") };
        let non_rec = PreDef { name: non_rec_name, ty, value, ..clique[0].clone() };
        // Each function as its component of the packed definition.
        let us: Vec<Level> = non_rec.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let mut preds_non_rec = Vec::new();
        for (fidx, p) in clique.iter().enumerate() {
            let saved = self.m.lctx();
            let r = (|| {
                let (params, _) = self.forall_bounded(p.ty, perms.perms[fidx].len())?;
                let xs = pick_fixed(&perms.perms[fidx], &params);
                let ys = pick_varying(&perms.perms[fidx], &params);
                let c = self.cnst(non_rec_name, &us);
                let v = self.m.st().apps(c, &xs);
                let packed_type = self.instantiate_forall(non_rec.ty, &xs)?;
                let v = self.pprod_proj(n, fidx, packed_type, v);
                let mut v = self.m.st().apps(v, &ys);
                // `mkLambdaFVars (etaReduce := true)`.
                let mut ps = params.clone();
                while let (Some(&x), E::App(g, a)) = (ps.last(), self.m.st_ref().get(v)) {
                    let xid = self.m.fvar_id(x);
                    if a != x || self.fvars_of(g).contains(&xid) {
                        break;
                    }
                    ps.pop();
                    v = g;
                }
                self.m.mk_lambda(&ps, v)
            })();
            self.m.set_lctx(saved);
            preds_non_rec.push(PreDef { value: r?, ..p.clone() });
        }
        // `Mutual.addPreDefsFromUnary`.
        group.from_unary = true;
        let mut out = None;
        if non_rec_name == clique[0].name {
            out = self.add_non_rec(non_rec, target, Block::Alone, true, false, false)?;
        } else {
            group.packed = Some(non_rec_name);
            self.add_non_rec(non_rec, target, Block::Alone, true, false, false)?;
            let all = Block::of(names[0], names.clone());
            for p in preds_non_rec {
                if let Some(e) = self.add_non_rec(p, target, all.clone(), true, false, false)? {
                    out = Some(e);
                }
            }
        }
        self.add_and_compile_partial_rec(clique)?;
        // `cleanPreDef`, then `registerEqnsInfo` unless the clique is all theorems or all propositions.
        let (mut fun_types, mut values) = (Vec::new(), Vec::new());
        for p in clique {
            let mut p = p.clone();
            self.clean_pre_def(&mut p, true)?;
            // The equation information outlives the declaration.
            fun_types.push(self.m.st().persist(p.ty).expect("the persistent segment is full"));
            values.push(self.m.st().persist(p.value).expect("the persistent segment is full"));
        }
        for &nm in &names {
            self.ensure_eqn_reserved_names_available(nm)?;
        }
        let mut all_props = true;
        for p in clique {
            if !self.m.is_prop(p.ty)? {
                all_props = false;
                break;
            }
        }
        if !clique.iter().all(|p| p.kind == DeclKind::Theorem) && !all_props {
            let fix_eq = if non_rec_name != clique[0].name {
                Some(self.mk_fix_eq(non_rec_name)?)
            } else {
                None
            };
            let info = std::sync::Arc::new(EqnInfo {
                decl_names: names.clone(),
                non_rec: non_rec_name,
                perms,
                types: hints.iter().map(|h| h.0).collect(),
                fun_types,
                values,
                lparams: clique[0].lparams.clone(),
                fix_eq,
            });
            for &nm in &names {
                self.pf_eqn_infos.insert(nm, info.clone());
                self.m.info_mut().partial_fixpoint.insert(nm);
                self.pend_entry(crate::record::Record::Tag(crate::record::Tag::PartialFixpoint, nm));
            }
        }
        // `Mutual.addPreDefAttributes`: irreducible unless the modifiers ask for another reducibility.
        for p in clique {
            let overridden = p.modifiers.attrs.iter().any(|a| {
                matches!(a.arg(1).head_token(&self.m.st_ref().names).as_str(), "reducible" | "semireducible" | "instance_reducible" | "implicit_reducible")
            });
            if p.kind != DeclKind::Theorem && !overridden {
                let red_before = self.m.info().red.version();
                let prev = self.m.info_mut().red.insert(p.name, crate::info::Red::Irreducible);
                self.m.note_aux_reducibility(p.name, red_before);
                self.note_aux_registration(super::super::decl::AuxRestore::Red(p.name, prev));
            }
        }
        // `Mutual.addPreDefAttributes`' `saveEqnAffectingOptions` and `enableRealizationsForConst`, in reverse, which
        // the group's owner applies after the attributes.
        group.realizations.extend(clique.iter().map(|p| super::super::decl::PreDefRealization::SaveOptions(p.name)));
        group.realizations.extend(clique.iter().rev().map(|p| super::super::decl::PreDefRealization::Enable(p.name)));
        Ok(out)
    }

    /// The fixpoint information of `c`: the clique's, or, for a function another module defined (its
    /// `PartialFixpoint.eqnInfoExt` entry is the `partialFixpoint` record), read off its definition: one function
    /// whose fixed parameters come first, `fun xs => fix α inst F h` (`lfp_monotone` for a lattice), its value `F`
    /// applied to the function at `xs`.
    pub(in crate::elab) fn pf_eqn_info(&mut self, c: Name) -> Option<std::sync::Arc<EqnInfo>> {
        if let Some(info) = self.pf_eqn_infos.get(&c) {
            return Some(info.clone());
        }
        if !self.m.info().partial_fixpoint.contains(&c) {
            return None;
        }
        if let Some(info) = crate::elab::lean_meta::partial_fixpoint_eqn_info(self, c) {
            let info = std::sync::Arc::new(info);
            for &nm in &info.decl_names {
                self.pf_eqn_infos.insert(nm, info.clone());
            }
            return Some(info);
        }
        let k = self.m.find(c)?.clone();
        let val = self.m.const_value(&k)?;
        let v = self.m.st().strip_mdata(val);
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, body) = self.lambda_telescope(v);
            let (f, args) = self.m.st().app_args(body);
            let args = args.to_vec();
            let head = self.m.st_ref().const_name(f)?;
            let head = self.m.st_ref().names.display(head).to_string();
            let ty = match head.as_str() {
                "Lean.Order.fix" => FixpointType::Partial,
                "Lean.Order.lfp_monotone" => {
                    let reverse = self.m.n("Lean.Order.ReverseImplicationOrder.instCompleteLattice");
                    if self.mentions_any(args.get(1).copied()?, &[reverse]) { FixpointType::Coinductive } else { FixpointType::Inductive }
                }
                _ => return None,
            };
            if args.len() != 4 {
                return None;
            }
            let us: Vec<Level> = k.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let fc = self.m.st().cnst(c, &us);
            let fc = self.m.st().apps(fc, &xs);
            let fbody = self.m.st().app(args[2], fc);
            let fbody = self.m.st().head_beta(fbody);
            let value = self.m.mk_lambda(&xs, fbody).ok()?;
            let arity = {
                let mut n = 0;
                let mut t = value;
                while let E::Lam(_, _, _, b) = self.m.st_ref().get(t) {
                    n += 1;
                    t = b;
                }
                n
            };
            let perm: Vec<Option<usize>> = (0..arity).map(|i| (i < xs.len()).then_some(i)).collect();
            let value = self.m.st().persist(value).expect("the persistent segment is full");
            Some(EqnInfo {
                decl_names: vec![c],
                non_rec: c,
                perms: FixedParamPerms { num_fixed: xs.len(), perms: vec![perm], rev_deps: vec![vec![Vec::new(); arity]] },
                types: vec![ty],
                fun_types: vec![self.m.st().persist(k.ty).expect("the persistent segment is full")],
                values: vec![value],
                lparams: k.lparams.clone(),
                fix_eq: None,
            })
        })();
        self.m.set_lctx(saved);
        let info = std::sync::Arc::new(r?);
        self.pf_eqn_infos.insert(c, info.clone());
        Some(info)
    }

    /// Lean's `PartialFixpoint.mkUnfoldEq`: `c.eq_def : ∀ xs, c xs = body`, proved by unfolding `c` and the packed
    /// definition to the fixpoint, one `fix_eq` (`lfp_monotone_fix`) step under the projections and applications
    /// (`rwFixUnder`), and `rfl`.
    pub(super) fn pf_unfold_eq(&mut self, c: Name, name: Name) -> R<bool> {
        let Some(info) = self.pf_eqn_info(c) else { return Ok(false) };
        let idx = info.decl_names.iter().position(|&d| d == c).expect("a clique function");
        let value = self.m.st().strip_mdata(info.values[idx]);
        let lparams = info.lparams.clone();
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, body) = self.lambda_telescope(value);
            let us: Vec<Level> = lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let f = self.cnst(c, &us);
            let lhs = self.m.st().apps(f, &xs);
            let eq = self.mk_eq(lhs, body)?;
            let (h, alpha, new_lhs) = if let Some(fix_eq) = info.fix_eq {
                let lhs2 = self.delta_expand_const(lhs, c);
                let h = self.rw_fix_eq_with(info.non_rec, fix_eq, info.perms.num_fixed, lhs2)?;
                let ht = self.m.infer(h)?;
                let Some((alpha, _, new_lhs)) = self.match_eq(ht)? else { return err("rwFixEqWith: an equation expected") };
                (h, alpha, self.m.st().head_beta(new_lhs))
            } else {
                // `deltaLHSUntilFix`.
                let mut lhs2 = lhs;
                for d in [c, info.non_rec] {
                    lhs2 = self.delta_expand_const(lhs2, d);
                }
                let h = self.rw_fix_under(lhs2)?;
                let ht = self.m.infer(h)?;
                let Some((alpha, _, new_lhs)) = self.match_eq(ht)? else { return err("rwFixUnder: an equation expected") };
                (h, alpha, new_lhs)
            };
            let u = self.m.get_level(alpha)?;
            let refl = self.mk_const_app("Eq.refl", &[u], &[alpha, body]);
            let proof = self.mk_const_app("Eq.trans", &[u], &[alpha, lhs, new_lhs, body, h, refl]);
            let ty = self.m.mk_forall(&xs, eq)?;
            let ty = self.m.let_to_have(ty)?;
            let v = self.m.mk_lambda(&xs, proof)?;
            Ok((ty, v))
        })();
        self.m.set_lctx(saved);
        let (ty, value) = r?;
        self.add_realized_const(c, Const { name, lparams, ty, kind: Kind::Thm { value: value.into(), all: Block::Alone }, unsafe_: false })?;
        Ok(true)
    }

    /// Lean's `PartialFixpoint.mkFixEq`: adds `decl_name_non_rec._functional` (noncomputable abbrev) and
    /// `decl_name_non_rec._fix_eq`, the fixpoint equation of a mutual block's packed definition.
    fn mk_fix_eq(&mut self, decl_name_non_rec: Name) -> R<Name> {
        let has_exposed = self.has_exposed_body(decl_name_non_rec);
        let prev_exporting = self.replace_exporting(has_exposed);
        let r = (|| {
            let name = self.eq_like_name(decl_name_non_rec, "_fix_eq");
            let functional_name = self.eq_like_name(decl_name_non_rec, "_functional");
            let Some(info) = self.m.find(decl_name_non_rec).cloned() else {
                return err(format!("mkFixEq: unknown constant {}", self.m.st_ref().names.display(decl_name_non_rec)));
            };
            let Some(val) = self.m.const_value(&info) else {
                return err(format!("mkFixEq: no value for {}", self.m.st_ref().names.display(decl_name_non_rec)));
            };
            let val = self.m.st().strip_mdata(val);
            let us: Vec<Level> = info.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let saved = self.m.lctx();
            let built = (|| {
                let (xs, body) = self.lambda_telescope(val);
                let (f_head, body_args) = self.m.st_ref().app_args(body);
                let body_args = body_args.to_vec();
                let fix_name = self.m.n("Lean.Order.fix");
                let lfp_name = self.m.n("Lean.Order.lfp_monotone");
                let (is_fix, body_levels) = match self.m.st_ref().get(f_head) {
                    E::Const(c, ls) if body_args.len() == 4 && (c == fix_name || c == lfp_name) => {
                        (c == fix_name, self.m.st_ref().lv.list_get(ls).to_vec())
                    }
                    _ => return self.throw_msg(crate::md!["mkFixEq: unexpected body of `", MsgData::ConstName(decl_name_non_rec), "`:", MsgData::Indent(body)]),
                };
                let f_expr = body_args[2];
                let f_ty = self.m.infer(f_expr)?;
                let functional_type = self.m.mk_forall(&xs, f_ty)?;
                let functional_value = self.m.mk_lambda(&xs, f_expr)?;
                let func_kind = super::super::decl::AuxKind::Def(crate::env::Hints::Abbrev);
                let func_decl = super::super::decl::AuxDecl {
                    name: functional_name,
                    lparams: info.lparams.clone(),
                    ty: functional_type,
                    value: functional_value,
                    kind: func_kind,
                    exported: self.aux_export(functional_name, func_kind),
                    unsafe_: false,
                    partial: false,
                    check_limit: None, kernel_replacement: None,
                    all: Block::Alone,
                };
                self.push_aux_decl(func_decl, None, None);
                self.mark_compute_kind(functional_name, super::ComputeKind::Noncomputable);
                self.fork_on_add(func_kind, false);

                let non_rec_c = self.cnst(decl_name_non_rec, &us);
                let lhs = self.m.st().apps(non_rec_c, &xs);
                let func_c = self.cnst(functional_name, &us);
                let func_app = self.m.st().apps(func_c, &xs);
                let rhs = self.m.st().app(func_app, lhs);
                let thm = if is_fix { "Lean.Order.fix_eq" } else { "Lean.Order.lfp_monotone_fix" };
                let thm_val = self.mk_const_app(thm, &body_levels, &body_args);
                let eq = self.mk_eq(lhs, rhs)?;
                let thm_type = self.m.mk_forall(&xs, eq)?;
                let thm_value = self.m.mk_lambda(&xs, thm_val)?;
                let (thm_kind, unsafe_) = if info.unsafe_ {
                    (super::super::decl::AuxKind::Def(crate::env::Hints::Opaque), true)
                } else {
                    (super::super::decl::AuxKind::Thm, false)
                };
                let thm_decl = super::super::decl::AuxDecl {
                    name,
                    lparams: info.lparams.clone(),
                    ty: thm_type,
                    value: thm_value,
                    kind: thm_kind,
                    exported: self.aux_export(name, thm_kind),
                    unsafe_,
                    partial: false,
                    check_limit: None, kernel_replacement: None,
                    all: Block::Alone,
                };
                self.push_aux_decl(thm_decl, None, None);
                self.fork_on_add(thm_kind, false);
                Ok(name)
            })();
            self.m.set_lctx(saved);
            built
        })();
        self.set_exporting(prev_exporting);
        r
    }

    /// Lean's `PartialFixpoint.rwFixEqWith`: rewrites the occurrence of `decl_name_non_rec fixed` in `lhs` using
    /// `fix_eq` and a single `congrArg`.
    fn rw_fix_eq_with(&mut self, decl_name_non_rec: Name, fix_eq: Name, num_fixed: usize, lhs: Expr) -> R<Expr> {
        let mut todo = vec![lhs];
        let mut seen = rustc_hash::FxHashSet::default();
        let mut packed = None;
        while let Some(e) = todo.pop() {
            if !seen.insert(e) { continue; }
            let (h, args) = self.m.st_ref().app_args(e);
            if self.m.st_ref().const_name(h) == Some(decl_name_non_rec) && args.len() == num_fixed {
                packed = Some(e);
                break;
            }
            match self.m.st_ref().get(e) {
                E::App(f, a) => todo.extend([a, f]),
                E::Lam(_, _, ty, b) | E::Pi(_, _, ty, b) => todo.extend([b, ty]),
                E::Let(_, ty, v, b, _) => todo.extend([b, v, ty]),
                E::MData(_, b) | E::Proj(_, _, b) => todo.push(b),
                _ => {}
            }
        }
        let Some(packed) = packed else {
            return self.throw_msg(crate::md!["rwFixEqWith: no application of `", MsgData::ConstName(decl_name_non_rec), "` found"]);
        };
        let packed_ty = self.m.infer(packed)?;
        let abs = self.m.kabstract(lhs, packed, &crate::meta::kabstract::Occurrences::All)?;
        let p = self.m.n("p");
        let f = self.m.st().lam(p, BI::Default, packed_ty, abs);
        let (pf, pargs) = self.m.st_ref().app_args(packed);
        let levels = match self.m.st_ref().get(pf) {
            E::Const(_, ls) => self.m.st_ref().lv.list_get(ls).to_vec(),
            _ => unreachable!(),
        };
        let pargs = pargs.to_vec();
        let fix_eq_c = self.cnst(fix_eq, &levels);
        let h = self.m.st().apps(fix_eq_c, &pargs);
        self.mk_congr_arg(f, h)
    }

    /// `deltaExpand e (· == d)`: the occurrences of `d` replaced by its value, beta-reduced.
    fn delta_expand_const(&mut self, e: Expr, d: Name) -> Expr {
        let Some(k) = self.m.find(d).cloned() else { return e };
        let Some(v) = self.m.const_value(&k) else { return e };
        let v = self.m.st().strip_mdata(v);
        self.m.st().replace(e, &mut |st, x, _| {
            let (f, args) = st.app_args(x);
            match st.get(f) {
                E::Const(n, us) if n == d => {
                    let us = st.lv.list_get(us).to_vec();
                    let v = st.instantiate_lparams(v, &k.lparams, &us);
                    let args = args.to_vec();
                    Some(st.beta(v, &args))
                }
                _ => None,
            }
        })
    }

    /// Lean's `rwFixUnder`.
    fn rw_fix_under(&mut self, lhs: Expr) -> R<Expr> {
        let (f, args) = self.m.st_ref().app_args(lhs);
        let args = args.to_vec();
        if let E::Const(c, us) = self.m.st_ref().get(f) && args.len() == 4 {
            let cn = self.m.st_ref().names.display(c);
            let eqn = match cn.as_str() {
                "Lean.Order.fix" => Some("Lean.Order.fix_eq"),
                "Lean.Order.lfp_monotone" => Some("Lean.Order.lfp_monotone_fix"),
                _ => None,
            };
            if let Some(eqn) = eqn {
                let eqn = self.m.n(eqn);
                let h = self.m.st().cnst_l(eqn, us);
                return Ok(self.m.st().apps(h, &args));
            }
        }
        match self.m.st_ref().get(lhs) {
            E::App(g, a) => {
                let h = self.rw_fix_under(g)?;
                self.app_opt_m("congrFun", &[None, None, None, None, Some(h), Some(a)])
            }
            E::Proj(s, i, b) => {
                let bt = self.m.infer(b)?;
                let p = self.m.n("p");
                let bv = self.m.st().mk(E::BVar(0));
                let body = self.m.st().mk(E::Proj(s, i, bv));
                let fl = self.m.st().lam(p, BI::Default, bt, body);
                let h = self.rw_fix_under(b)?;
                self.app_opt_m("congrArg", &[None, None, None, None, Some(fl), Some(h)])
            }
            _ => self.throw_msg(crate::md!["rwFixUnder: unexpected expression ", lhs]),
        }
    }
}
