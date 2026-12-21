//! Lean's well-founded recursion (`Elab/PreDefinition/WF`): the clique's functions packed into one unary function
//! (`f._unary`, `f._mutual`) defined by `WellFounded.fix` over a relation from the termination measures, the
//! recursive calls given decreasing proofs by `decreasing_by` or `decreasing_tactic`, and each function defined
//! from the unary one.
use super::super::Elab;
use super::super::simp::{SimpCfg, SimpCtx, UnfoldPre};
use super::PreDef;
use super::args_packer::ArgsPacker;
use super::fixed_params::{FixedParamPerms, pick_fixed, pick_varying};
use super::termination::TerminationMeasure;
use crate::core::Core;
use crate::env::{Const, Kind};
use crate::expr::{BI, E, Expr};
use crate::level::Level;
use crate::meta::msg_data::MsgData;
use crate::meta::{MKind, R, Transparency, err};
use crate::name::Name;
use crate::syntax::Syntax;
use smallvec::SmallVec;

/// The result of `wfRecursion` for `addPreDefinitions`: the non-recursive unary function and the functions defined
/// from it.
pub(super) struct WfNonRec {
    /// The unary pre-definition, recursive calls as constants.
    pub unary_pre: PreDef,
    /// Its value after `WF.preprocess`, and the proof of the change (over the parameters) unless definitional.
    pub preprocessed: (Expr, Option<Expr>),
    pub unary: PreDef,
    pub preds: Vec<PreDef>,
    pub perms: FixedParamPerms,
    pub ap: ArgsPacker,
}

/// WF `replaceRecApps`' cache: each term's result with the last local of the context it was made in.
type RecCache = rustc_hash::FxHashMap<Expr, (Expr, Option<u32>)>;

impl<C: Core> Elab<C> {
    /// Lean's `varyingVarNames`: the names of the varying parameters, from the type.
    fn varying_var_names(&mut self, perms: &FixedParamPerms, idx: usize, p: &PreDef) -> R<Vec<Name>> {
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, _) = self.lambda_telescope(p.value);
            let arity = xs.len();
            self.m.set_lctx(saved);
            let (ys, _) = self.forall_bounded(p.ty, arity)?;
            if ys.len() != arity || perms.perms[idx].len() != arity {
                return err("varyingVarNames: arity mismatch");
            }
            Ok(ys.iter().zip(&perms.perms[idx]).filter(|(_, k)| k.is_none()).map(|(&y, _)| self.m.fdecl(self.m.fvar_id(y)).name).collect())
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `mutualName`.
    fn mutual_name(&mut self, perms: &FixedParamPerms, ap: &ArgsPacker, preds: &[PreDef]) -> Name {
        let prefix = perms.perms.iter().all(|perm| perm.iter().enumerate().all(|(i, k)| if i < perms.num_fixed { *k == Some(i) } else { k.is_none() }));
        if prefix && ap.only_one_unary() {
            preds[0].name
        } else if ap.num_funcs() > 1 {
            // `declName ++ `_mutual`: before a hygienic name's macro scopes.
            self.m.st().names.str_scoped(preds[0].name, "_mutual")
        } else {
            self.m.st().names.str_scoped(preds[0].name, "_unary")
        }
    }

    /// Lean's `withAppN`: `k` on the first `n` arguments of `e`, eta-expanding it if it has fewer.
    fn with_app_n(&mut self, n: usize, e: Expr, k: &mut dyn FnMut(&mut Self, &[Expr]) -> R<Expr>) -> R<Expr> {
        let (_, args) = self.m.st_ref().app_args(e);
        if n <= args.len() {
            let r = k(self, &args[..n])?;
            return Ok(self.m.st().apps(r, &args[n..]));
        }
        let missing = n - args.len();
        let t = self.m.infer(e)?;
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, _) = self.forall_bounded(t, missing)?;
            if xs.len() < missing {
                return err("Failed to eta-expand partial application");
            }
            let mut all = args.to_vec();
            all.extend(xs.iter().copied());
            let r = k(self, &all)?;
            self.m.mk_lambda(&xs, r)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `packCalls`: calls to the clique's functions replaced by calls to `new_f` on the packed argument.
    fn pack_calls(&mut self, perms: &FixedParamPerms, ap: &ArgsPacker, names: &[Name], new_f: Expr, e: Expr) -> R<Expr> {
        let ft = self.m.infer(new_f)?;
        let ft = self.m.whnf(ft)?;
        let E::Pi(_, _, domain, _) = self.m.st_ref().get(ft) else { return err("packCalls: not a function") };
        let mut memo = rustc_hash::FxHashMap::default();
        self.pack_calls_visit(perms, ap, names, new_f, domain, e, &mut memo)
    }

    #[allow(clippy::too_many_arguments)]
    fn pack_calls_visit(&mut self, perms: &FixedParamPerms, ap: &ArgsPacker, names: &[Name], new_f: Expr, domain: Expr, e: Expr, memo: &mut rustc_hash::FxHashMap<Expr, Expr>) -> R<Expr> {
        if !self.mentions_any(e, names) {
            return Ok(e);
        }
        if let Some(&r) = memo.get(&e) {
            return Ok(r);
        }
        // `Meta.transform` with `skipConstInApp`: children first, then the node.
        let r = match self.m.st_ref().get(e) {
            E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(e);
                let f2 = if self.m.st_ref().const_name(f).is_some() { f } else { self.pack_calls_visit(perms, ap, names, new_f, domain, f, memo)? };
                let mut args2 = Vec::new();
                for &a in args.iter() {
                    args2.push(self.pack_calls_visit(perms, ap, names, new_f, domain, a, memo)?);
                }
                let e2 = self.m.st().apps(f2, &args2);
                self.pack_call(perms, ap, names, new_f, domain, e2)?
            }
            E::Const(..) => self.pack_call(perms, ap, names, new_f, domain, e)?,
            E::Lam(x, bi, d, b) | E::Pi(x, bi, d, b) => {
                let lam = matches!(self.m.st_ref().get(e), E::Lam(..));
                let d = self.pack_calls_visit(perms, ap, names, new_f, domain, d, memo)?;
                let saved = self.m.lctx();
                let r = (|| {
                    let y = self.m.push_local(x, d, None, bi, false);
                    let b = self.m.st().instantiate1(b, y);
                    let b = self.pack_calls_visit(perms, ap, names, new_f, domain, b, memo)?;
                    if lam { self.m.mk_lambda(&[y], b) } else { self.m.mk_forall(&[y], b) }
                })();
                self.m.set_lctx(saved);
                r?
            }
            E::Let(x, t, v, b, nd) => {
                let t = self.pack_calls_visit(perms, ap, names, new_f, domain, t, memo)?;
                let v = self.pack_calls_visit(perms, ap, names, new_f, domain, v, memo)?;
                let saved = self.m.lctx();
                let r = (|| {
                    let y = self.m.push_local(x, t, Some(v), BI::Default, nd);
                    let b = self.m.st().instantiate1(b, y);
                    let b = self.pack_calls_visit(perms, ap, names, new_f, domain, b, memo)?;
                    self.let_close(y, b, false)
                })();
                self.m.set_lctx(saved);
                r?
            }
            E::MData(kv, x) => {
                let x = self.pack_calls_visit(perms, ap, names, new_f, domain, x, memo)?;
                self.m.st().mdata(kv, x)
            }
            E::Proj(s, i, x) => {
                let x = self.pack_calls_visit(perms, ap, names, new_f, domain, x, memo)?;
                self.m.st().mk(E::Proj(s, i, x))
            }
            _ => e,
        };
        memo.insert(e, r);
        Ok(r)
    }

    /// The `post` step of `packCalls` on one node.
    #[allow(clippy::too_many_arguments)]
    fn pack_call(&mut self, perms: &FixedParamPerms, ap: &ArgsPacker, names: &[Name], new_f: Expr, domain: Expr, e: Expr) -> R<Expr> {
        let f = self.m.st_ref().app_fn(e);
        let Some(fidx) = self.m.st_ref().const_name(f).and_then(|c| names.iter().position(|&n| n == c)) else { return Ok(e) };
        let perm = perms.perms[fidx].clone();
        let arity = perm.len();
        let ap = ap.clone();
        self.with_app_n(arity, e, &mut |me, args| {
            let varying = pick_varying(&perm, args);
            let packed = me.args_pack(&ap, domain, fidx, &varying)?;
            Ok(me.m.st().app(new_f, packed))
        })
    }

    /// Lean's `packMutual`: the unary function of the clique, as an axiom while its value is made.
    fn pack_mutual(&mut self, perms: &FixedParamPerms, ap: &ArgsPacker, preds: &[PreDef]) -> R<PreDef> {
        let new_fn = self.mutual_name(perms, ap, preds);
        if new_fn == preds[0].name {
            return Ok(preds[0].clone());
        }
        let saved = self.m.lctx();
        let r = (|| {
            let ys = self.fixed_forall_telescope(&perms.perms[0], preds[0].ty)?;
            let mut types = Vec::new();
            let mut vals = Vec::new();
            for (p, perm) in preds.iter().zip(&perms.perms) {
                types.push(self.fixed_instantiate_forall(perm, p.ty, &ys)?);
                vals.push(self.fixed_instantiate_lambda(perm, p.value, &ys)?);
            }
            let ty = self.args_uncurry_type(ap, &types)?;
            let ty = self.m.mk_forall(&ys, ty)?;
            let exported = self.aux_export(new_fn, super::super::decl::AuxKind::Axiom);
            self.m.add_aux(Const { name: new_fn, lparams: preds[0].lparams.clone(), ty, kind: Kind::Axiom, unsafe_: false }, exported);
            self.fork_on_add_axioms(1);
            let us: Vec<Level> = preds[0].lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let c = self.cnst(new_fn, &us);
            let f = self.m.st().apps(c, &ys);
            let value = self.args_uncurry(ap, &vals)?;
            let names: Vec<Name> = preds.iter().map(|p| p.name).collect();
            let value = self.pack_calls(perms, ap, &names, f, value)?;
            let value = self.m.mk_lambda(&ys, value)?;
            Ok(PreDef { name: new_fn, ty, value, ..preds[0].clone() })
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `checkCodomains`: the measures' common codomain.
    fn check_codomains(&mut self, names: &[Name], perms: &FixedParamPerms, fixed: &[Expr], arities: &[usize], measures: &[TerminationMeasure]) -> R<Expr> {
        let mut codomains = Vec::new();
        for (i, m) in measures.iter().enumerate() {
            let mt = self.m.infer(m.fn_)?;
            let mt = self.fixed_instantiate_forall(&perms.perms[i], mt, fixed)?;
            let saved = self.m.lctx();
            let r = (|| {
                let (xs, codomain) = self.forall_bounded(mt, arities[i])?;
                if xs.iter().any(|&x| self.has_local(codomain, x)) {
                    return self.with_ref(&m.ref_, |me| me.throw_msg(crate::md![
                        "The termination measure's type must not depend on the function's varying parameters, but ",
                        MsgData::Name(names[i]), "'s termination measure does:", MsgData::indent_expr(mt),
                        "\nTry using `sizeOf` explicitly",
                    ]));
                }
                Ok(codomain)
            })();
            self.m.set_lctx(saved);
            codomains.push(r?);
        }
        for i in 1..codomains.len() {
            if !self.is_def_eq_guarded(codomains[0], codomains[i]) {
                return self.with_ref(&measures[i].ref_, |me| me.throw_msg(crate::md![
                    "The termination measures of mutually recursive functions must have the same return type, but the termination measure of ",
                    MsgData::Name(names[0]), " has type", MsgData::indent_expr(codomains[0]),
                    "\nwhile the termination measure of ", MsgData::Name(names[i]), " has type", MsgData::indent_expr(codomains[i]),
                    "\nTry using `sizeOf` explicitly",
                ]));
            }
        }
        Ok(codomains[0])
    }

    /// Lean's `elabWFRel`: `invImage packedMeasure inst` for the instance `WellFoundedRelation β`.
    fn elab_wf_rel(&mut self, names: &[Name], perms: &FixedParamPerms, fixed: &[Expr], ap: &ArgsPacker, arg_type: Expr, measures: &[TerminationMeasure]) -> R<Expr> {
        let u = self.m.get_level(arg_type)?;
        let beta = self.check_codomains(names, perms, fixed, &ap.arities(), measures)?;
        let v = self.m.get_level(beta)?;
        let mut fns = Vec::new();
        for (i, m) in measures.iter().enumerate() {
            fns.push(self.fixed_instantiate_lambda(&perms.perms[i], m.fn_, fixed)?);
        }
        let packed = self.args_uncurry_nd(ap, &fns)?;
        let wfr = self.m.n("WellFoundedRelation");
        let c = self.cnst(wfr, &[v]);
        let goal = self.m.st().app(c, beta);
        let Some(inst) = self.m.synth_instance(goal)? else {
            return self.throw_failed_to_synthesize(goal);
        };
        let ii = self.m.n("invImage");
        let f = self.cnst(ii, &[u, v]);
        let rel = self.m.st().apps(f, &[arg_type, beta, packed, inst]);
        Ok(self.m.instantiate_mvars(rel))
    }

    /// Lean's `isNatLtWF`: the measure `f` when the relation is `invImage f Nat.lt_wfRel`.
    fn is_nat_lt_wf(&mut self, rel: Expr) -> R<Option<Expr>> {
        let (h, args) = self.m.st_ref().app_args(rel);
        let ii = self.m.n("invImage");
        if self.m.st_ref().const_name(h) != Some(ii) || args.len() != 4 {
            return Ok(None);
        }
        let nat = self.m.k().nat;
        let nat = self.cnst(nat, &[]);
        if !self.m.is_def_eq(args[1], nat)? {
            return Ok(None);
        }
        let lt = self.m.n("Nat.lt_wfRel");
        let lt = self.cnst(lt, &[]);
        if !self.m.is_def_eq(args[3], lt)? {
            return Ok(None);
        }
        Ok(Some(args[2]))
    }

    /// Lean's `mkFix`: the unary function's value by `WellFounded.fix` (or `WellFounded.Nat.fix`), with the
    /// decreasing proofs from the tactics.
    fn mk_fix(&mut self, p: &PreDef, prefix: &[Expr], ap: &ArgsPacker, rel: Expr, fun_names: &[Name], decr: &[Option<Syntax>]) -> R<Expr> {
        let ty = self.instantiate_forall(p.ty, prefix)?;
        let saved = self.m.lctx();
        let mut var_name = Name::ANON;
        let wf_fix = (|| {
            let (x, body) = self.forall_bounded(ty, 1)?;
            let x = x[0];
            var_name = self.m.fdecl(self.m.fvar_id(x)).name;
            let alpha = self.m.infer(x)?;
            let u = self.m.get_level(alpha)?;
            let v = self.m.get_level(body)?;
            let motive = self.m.mk_lambda(&[x], body)?;
            if let Some(measure) = self.is_nat_lt_wf(rel)? {
                let n = self.m.n("WellFounded.Nat.fix");
                let c = self.cnst(n, &[u, v]);
                return Ok(self.m.st().apps(c, &[alpha, motive, measure]));
            }
            let wfr = self.m.n("WellFoundedRelation");
            let r = self.m.st().proj(wfr, 0, rel);
            let wf = self.m.st().proj(wfr, 1, rel);
            let wft = self.m.infer(wf)?;
            let lw = self.m.get_level(wft)?;
            let oid = self.m.n("Lean.opaqueId");
            let oid = self.cnst(oid, &[lw]);
            let wf = self.m.st().apps(oid, &[wft, wf]);
            let n = self.m.n("WellFounded.fix");
            let c = self.cnst(n, &[u, v]);
            Ok(self.m.st().apps(c, &[alpha, motive, r, wf]))
        })();
        self.m.set_lctx(saved);
        let wf_fix = wf_fix?;
        let ft = self.m.infer(wf_fix)?;
        let ft = self.m.whnf(ft)?;
        let E::Pi(_, _, fdom, _) = self.m.st_ref().get(ft) else { return err("mkFix: unexpected fix type") };
        let saved = self.m.lctx();
        let r = (|| {
            // The functional's argument named as the type's (`setUserName` to `varName`).
            let E::Pi(_, xbi, xd, rest) = self.m.st_ref().get(fdom) else { return err("mkFix: unexpected functional type") };
            let x = self.m.push_local(var_name, xd, None, xbi, false);
            let rest = self.m.st().instantiate1(rest, x);
            let (fs, _) = self.forall_bounded(rest, 1)?;
            let f = fs[0];
            let mut args = prefix.to_vec();
            args.push(x);
            let val = self.m.st().beta(p.value, &args);
            let val = self.process_sum_cases_on(x, f, val, &mut |me, x, f, val| {
                me.process_psigma_cases_on(x, f, val, &mut |me, f, val| me.wf_replace_rec_apps(p.name, prefix.len(), f, val))
            })?;
            // `solveDecreasingGoals` is entering proofs (`withoutExporting`).
            let val = self.with_exporting(false, |me| me.solve_decreasing_goals(fun_names, ap, decr, val))?;
            let inner = self.m.mk_lambda(&[x, f], val)?;
            let body = self.m.st().app(wf_fix, inner);
            self.m.mk_lambda(prefix, body)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `processSumCasesOn`: `F` refined through `PSum.casesOn x`.
    fn process_sum_cases_on(&mut self, x: Expr, f: Expr, val: Expr, k: &mut dyn FnMut(&mut Self, Expr, Expr, Expr) -> R<Expr>) -> R<Expr> {
        let cases = self.m.n("PSum.casesOn");
        let (h, args) = self.m.st_ref().app_args(val);
        let ok = matches!(self.m.st_ref().get(x), E::FVar(_))
            && self.m.st_ref().const_name(h) == Some(cases)
            && args.len() == 6
            && args[3] == x
            && matches!(self.m.st_ref().get(args[4]), E::Lam(..))
            && matches!(self.m.st_ref().get(args[5]), E::Lam(..));
        if !ok {
            return k(self, x, f, val);
        }
        let (alpha, beta) = (args[0], args[1]);
        let fdecl = self.m.fdecl(self.m.fvar_id(f)).clone();
        let xi = self.m.fvar_id(x);
        let saved = self.m.lctx();
        let (motive, u) = (|| {
            let (xs, ty) = self.lambda_telescope(args[2]);
            let ft = self.replace_fvar(fdecl.ty, xi, xs[0]);
            let ty = self.mk_arrow(ft, ty)?;
            let u = self.m.get_level(ty)?;
            Ok::<_, crate::meta::Ex>((self.m.mk_lambda(&xs, ty)?, u))
        })()?;
        self.m.set_lctx(saved);
        let mut minor = |me: &mut Self, ctor: &str, m: Expr| -> R<Expr> {
            let saved = me.m.lctx();
            let r = (|| {
                let (xs, body) = me.lambda_bounded(m, 1);
                let xn = xs[0];
                let la = me.m.get_level(alpha)?;
                let lb = me.m.get_level(beta)?;
                let c = me.m.n(ctor);
                let c = me.cnst(c, &[la, lb]);
                let cx = me.m.st().apps(c, &[alpha, beta, xn]);
                let ft = me.replace_fvar(fdecl.ty, xi, cx);
                let fnew = me.m.push_local(fdecl.name, ft, None, BI::Default, false);
                let inner = me.process_sum_cases_on(xn, fnew, body, k)?;
                me.m.mk_lambda(&[xn, fnew], inner)
            })();
            me.m.set_lctx(saved);
            r
        };
        let left = minor(self, "PSum.inl", args[4])?;
        let right = minor(self, "PSum.inr", args[5])?;
        let la = self.m.get_level(alpha)?;
        let lb = self.m.get_level(beta)?;
        let c = self.cnst(cases, &[u, la, lb]);
        Ok(self.m.st().apps(c, &[alpha, beta, motive, x, left, right, f]))
    }

    /// Lean's `processPSigmaCasesOn`: `F` refined through `PSigma.casesOn x`.
    fn process_psigma_cases_on(&mut self, x: Expr, f: Expr, val: Expr, k: &mut dyn FnMut(&mut Self, Expr, Expr) -> R<Expr>) -> R<Expr> {
        let cases = self.m.n("PSigma.casesOn");
        let (h, args) = self.m.st_ref().app_args(val);
        let ok = matches!(self.m.st_ref().get(x), E::FVar(_))
            && self.m.st_ref().const_name(h) == Some(cases)
            && args.len() == 5
            && args[3] == x
            && matches!(self.m.st_ref().get(args[4]), E::Lam(_, _, _, b) if matches!(self.m.st_ref().get(b), E::Lam(..)));
        if !ok {
            return k(self, f, val);
        }
        let E::Const(_, us) = self.m.st_ref().get(h) else { unreachable!() };
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        let (u, v) = (us[1], us[2]);
        let (alpha, beta) = (args[0], args[1]);
        let fdecl = self.m.fdecl(self.m.fvar_id(f)).clone();
        let xi = self.m.fvar_id(x);
        let saved = self.m.lctx();
        let (motive, w) = (|| {
            let (xs, ty) = self.lambda_telescope(args[2]);
            let ft = self.replace_fvar(fdecl.ty, xi, xs[0]);
            let ty = self.mk_arrow(ft, ty)?;
            let w = self.m.get_level(ty)?;
            Ok::<_, crate::meta::Ex>((self.m.mk_lambda(&xs, ty)?, w))
        })()?;
        self.m.set_lctx(saved);
        let saved = self.m.lctx();
        let minor = (|| {
            let (xs, body) = self.lambda_telescope(args[4]);
            let (a, xn) = (xs[0], xs[1]);
            let val_new = self.m.mk_lambda(&xs[2..], body)?;
            let mk = self.m.n("PSigma.mk");
            let mk = self.cnst(mk, &[u, v]);
            let cx = self.m.st().apps(mk, &[alpha, beta, a, xn]);
            let ft = self.replace_fvar(fdecl.ty, xi, cx);
            let fnew = self.m.push_local(fdecl.name, ft, None, BI::Default, false);
            let inner = self.process_psigma_cases_on(xn, fnew, val_new, k)?;
            self.m.mk_lambda(&[a, xn, fnew], inner)
        })();
        self.m.set_lctx(saved);
        let minor = minor?;
        let c = self.cnst(cases, &[w, u, v]);
        Ok(self.m.st().apps(c, &[alpha, beta, motive, x, minor, f]))
    }

    /// Lean's WF `replaceRecApps`: recursive calls `f fixed x` become `F x h` with `h` a fresh decreasing goal.
    fn wf_replace_rec_apps(&mut self, fn_name: Name, fixed: usize, f: Expr, e: Expr) -> R<Expr> {
        let mut memo = rustc_hash::FxHashMap::default();
        self.wf_loop(fn_name, fixed, f, e, &mut memo)
    }

    fn wf_loop(&mut self, fn_name: Name, fixed: usize, f: Expr, e: Expr, memo: &mut RecCache) -> R<Expr> {
        if !self.mentions_any(e, &[fn_name]) {
            return Ok(e);
        }
        // Lean's `RecM` cache: an entry made in a local context holds there and in contexts extending it, the
        // context named by its last local (`LCtxId`).
        if let Some(&(r, at)) = memo.get(&e) {
            let fvars = self.m.ctx_fvars(self.m.lctx());
            if at.is_none_or(|x| fvars.contains(&x)) {
                return Ok(r);
            }
        }
        let r = match self.m.st_ref().get(e) {
            E::Lam(x, bi, d, b) | E::Pi(x, bi, d, b) => {
                let lam = matches!(self.m.st_ref().get(e), E::Lam(..));
                let d = self.wf_loop(fn_name, fixed, f, d, memo)?;
                let saved = self.m.lctx();
                let r = (|| {
                    let y = self.m.push_local(x, d, None, bi, false);
                    let b = self.m.st().instantiate1(b, y);
                    let b = self.wf_loop(fn_name, fixed, f, b, memo)?;
                    if lam { self.m.mk_lambda(&[y], b) } else { self.m.mk_forall(&[y], b) }
                })();
                self.m.set_lctx(saved);
                r?
            }
            E::Let(x, t, v, b, nd) => {
                let t = self.wf_loop(fn_name, fixed, f, t, memo)?;
                let v = self.wf_loop(fn_name, fixed, f, v, memo)?;
                let saved = self.m.lctx();
                let r = (|| {
                    let y = self.m.push_local(x, t, Some(v), BI::Default, nd);
                    let b = self.m.st().instantiate1(b, y);
                    let b = self.wf_loop(fn_name, fixed, f, b, memo)?;
                    self.let_close(y, b, false)
                })();
                self.m.set_lctx(saved);
                r?
            }
            E::MData(kv, b) => match self.rec_app_syntax(kv) {
                Some(stx) => self.with_ref(&stx, |me| me.wf_loop(fn_name, fixed, f, b, memo))?,
                None => {
                    let b = self.wf_loop(fn_name, fixed, f, b, memo)?;
                    self.m.st().mdata(kv, b)
                }
            },
            E::Proj(s, i, b) => {
                let b = self.wf_loop(fn_name, fixed, f, b, memo)?;
                self.m.st().mk(E::Proj(s, i, b))
            }
            E::Const(c, _) if c == fn_name => self.wf_process_rec(fn_name, fixed, f, e, memo)?,
            E::App(..) => {
                let mut done = None;
                if let Some(ma) = self.match_matcher_app(e, true)
                    && let Some(mut ma) = self.matcher_app_add_arg(&ma, f)
                {
                    for k in 0..ma.alts.len() {
                        let n = ma.alt_num_params[k];
                        let saved = self.m.lctx();
                        let r = (|| {
                            let (xs, body) = self.lambda_bounded(ma.alts[k], n + 1);
                            if xs.len() != n + 1 {
                                return err("unexpected matcher application alternative");
                            }
                            let body = self.wf_loop(fn_name, fixed, xs[n], body, memo)?;
                            self.m.mk_lambda(&xs, body)
                        })();
                        self.m.set_lctx(saved);
                        ma.alts[k] = r?;
                    }
                    for k in 0..ma.discrs.len() {
                        ma.discrs[k] = self.wf_loop(fn_name, fixed, f, ma.discrs[k], memo)?;
                    }
                    done = Some(self.matcher_app_to_expr(&ma));
                }
                match done {
                    Some(r) => r,
                    None => {
                        let (h, args) = self.m.st_ref().app_args(e);
                        if self.m.st_ref().const_name(h) == Some(fn_name) {
                            self.wf_process_rec(fn_name, fixed, f, e, memo)?
                        } else {
                            let h = self.wf_loop(fn_name, fixed, f, h, memo)?;
                            let mut out = Vec::new();
                            for &a in args.iter() {
                                out.push(self.wf_loop(fn_name, fixed, f, a, memo)?);
                            }
                            self.m.st().apps(h, &out)
                        }
                    }
                }
            }
            _ => return self.throw_msg(crate::md!["unexpected occurrence of recursive application", crate::meta::msg_data::MsgData::Indent(e)]),
        };
        let at = self.m.ctx_fvars(self.m.lctx()).last().copied();
        memo.insert(e, (r, at));
        Ok(r)
    }

    /// `processRec` of WF `replaceRecApps`.
    fn wf_process_rec(&mut self, fn_name: Name, fixed: usize, f: Expr, e: Expr, memo: &mut RecCache) -> R<Expr> {
        let (_, args) = self.m.st_ref().app_args(e);
        if args.len() < fixed + 1 {
            let e2 = self.eta_expand(e)?;
            return self.wf_loop(fn_name, fixed, f, e2, memo);
        }
        let a = self.wf_loop(fn_name, fixed, f, args[fixed], memo)?;
        let r = self.m.st().app(f, a);
        let rt = self.m.infer(r)?;
        let rt = self.m.whnf(rt)?;
        let E::Pi(_, _, decreasing, _) = self.m.st_ref().get(rt) else { return err("replaceRecApps: unexpected type of F") };
        // `mkDecreasingProof`: the current ref, the recursive call, annotates the goal's type.
        let reference = self.get_ref().clone();
        let decreasing = self.mk_rec_app_with_syntax(decreasing, &reference);
        let h = self.m.new_mvar(decreasing, MKind::SyntheticOpaque);
        let hid = self.mvar_id(h);
        self.mvar_cleanup(hid)?;
        let mut r = self.m.st().app(r, h);
        for &a in &args[fixed + 1..] {
            let a = self.wf_loop(fn_name, fixed, f, a, memo)?;
            r = self.m.st().app(r, a);
        }
        Ok(r)
    }

    /// Lean's `etaExpand`.
    pub(super) fn eta_expand(&mut self, e: Expr) -> R<Expr> {
        let t = self.m.infer(e)?;
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, _) = self.m.forall_telescope_reducing(t)?;
            let b = self.m.st().apps(e, &xs);
            self.m.mk_lambda(&xs, b)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `solveDecreasingGoals`: the decreasing goals of `value`, grouped by the calling function, closed by
    /// its `decreasing_by` tactic or `clean_wf; decreasing_tactic`.
    fn solve_decreasing_goals(&mut self, fun_names: &[Name], ap: &ArgsPacker, decr: &[Option<Syntax>], value: Expr) -> R<Expr> {
        // Entering proofs (`withoutExporting`): a private declaration is in scope for them.
        self.with_exporting(false, |me| me.solve_decreasing_goals_core(fun_names, ap, decr, value))
    }

    fn solve_decreasing_goals_core(&mut self, fun_names: &[Name], ap: &ArgsPacker, decr: &[Option<Syntax>], value: Expr) -> R<Expr> {
        let goals = self.mvars_no_delayed_pub(value);
        let goals = self.assign_subsumed(goals);
        let mut groups: Vec<Vec<u32>> = vec![Vec::new(); fun_names.len()];
        for g in goals {
            let t = self.m.mdecl(g).ty;
            let t = self.m.instantiate_mvars(t);
            let param = match self.m.st_ref().get(t) {
                E::MData(_, b) => match self.m.st_ref().get(b) {
                    E::App(_, p) => Some(p),
                    _ => None,
                },
                _ => None,
            };
            let Some(param) = param else {
                return self.throw_msg(crate::md!["MVar does not look like a recursive call:", MsgData::indent_expr(t)]);
            };
            let Some((fidx, _)) = self.args_unpack(ap, param) else {
                return self.throw_msg(crate::md!["Cannot unpack param, unexpected expression:", MsgData::indent_expr(param)]);
            };
            groups[fidx].push(g);
        }
        let clean = self.clean_wf_tactic();
        let dec = Syntax::node(self.m.n("tacticDecreasing_tactic"), vec![Syntax::atom("decreasing_tactic")]);
        let default_tactics: SmallVec<[&Syntax; 2]> = clean.iter().chain(std::iter::once(&dec)).collect();
        // Each function's goals under its `withDeclName`, each goal's type without its annotation (`setType
        // mdataExpr!`).
        for ((gs, decreasing_by), &fun_name) in groups.into_iter().zip(decr).zip(fun_names) {
            if gs.is_empty() {
                continue;
            }
            self.with_aux_name_base(fun_name, |me| match decreasing_by {
                None => {
                    for g in gs {
                        let t = me.m.instantiate_mvars(me.m.mdecl(g).ty);
                        let E::MData(kv, inner) = me.m.st_ref().get(t) else { unreachable!("grouped goals are annotated") };
                        let Some(reference) = me.rec_app_syntax(kv) else {
                            return me.throw_msg(crate::md!["MVar not annotated as a recursive call:", MsgData::indent_expr(t)]);
                        };
                        me.set_goal_type(g, inner);
                        me.with_ref(&reference, |me| me.run_tactics_reporting(vec![g], &default_tactics))?;
                    }
                    Ok(())
                }
                Some(d) => me.with_ref(d, |me| {
                    for &g in &gs {
                        let t = me.m.instantiate_mvars(me.m.mdecl(g).ty);
                        let E::MData(_, inner) = me.m.st_ref().get(t) else { unreachable!("grouped goals are annotated") };
                        me.set_goal_type(g, inner);
                    }
                    let tactic = d.arg(1);
                    let tactics: SmallVec<[&Syntax; 2]> = clean.iter().chain(std::iter::once(&tactic)).collect();
                    me.run_tactics_reporting(gs, &tactics)
                }),
            })?;
        }
        Ok(self.m.instantiate_mvars(value))
    }

    /// Lean's `applyCleanWfTactic`.
    pub(super) fn clean_wf_tactic(&mut self) -> Option<Syntax> {
        if self.m.opts().raw_decreasing_by_goal {
            return None;
        }
        let clean = Syntax::node(self.m.n("tacticClean_wf"), vec![Syntax::atom("clean_wf")]);
        Some(Syntax::node(self.k.tactic_all_goals, vec![Syntax::atom("all_goals"), clean]))
    }

    /// `MVarId.setType`: the goal `g` with type `ty`.
    fn set_goal_type(&mut self, g: u32, ty: Expr) {
        let d = self.m.mdecl(g);
        let (lctx, kind, depth, user_name) = (d.lctx, d.kind, d.depth, d.user_name);
        self.m.redeclare_mvar(g, ty, lctx, kind, depth, user_name);
    }

    /// Lean's `assignSubsumed`: goals of equal type in a context extending another's are assigned to it.
    fn assign_subsumed(&mut self, goals: Vec<u32>) -> Vec<u32> {
        let mut keep = vec![true; goals.len()];
        for i in 0..goals.len() {
            for j in i + 1..goals.len() {
                if !keep[i] || !keep[j] {
                    continue;
                }
                let (a, b) = (goals[i], goals[j]);
                let (ta, tb) = (self.m.mdecl(a).ty, self.m.mdecl(b).ty);
                if !self.m.st_ref().expr_eqv(ta, tb) {
                    continue;
                }
                let (ca, cb) = (self.m.mdecl(a).lctx, self.m.mdecl(b).lctx);
                let (fa, fb) = (self.m.ctx_fvars(ca), self.m.ctx_fvars(cb));
                if fb.starts_with(&fa) {
                    let ea = self.m.st().mvar(a);
                    self.m.assign(b, ea);
                    keep[j] = false;
                } else if fa.starts_with(&fb) {
                    let eb = self.m.st().mvar(b);
                    self.m.assign(a, eb);
                    keep[i] = false;
                }
            }
        }
        goals.into_iter().zip(keep).filter(|(_, k)| *k).map(|(g, _)| g).collect()
    }

    /// Run the tactics `tacs` in sequence on `goals` (Lean's `Tactic.run` with `setGoals`): the goals that remain.
    pub(in crate::elab) fn run_tactics_on(&mut self, goals: Vec<u32>, tacs: &[&Syntax]) -> R<Vec<u32>> {
        let saved_lctx = self.m.lctx();
        let saved_pending = std::mem::take(&mut self.pending);
        let saved_run = std::mem::replace(&mut self.run_tactics, false);
        let mut goals = goals;
        let lctx = goals.first().map_or(saved_lctx, |&g| self.m.mdecl(g).lctx);
        let r = self.with_tactic_context(lctx, |me| {
            for t in tacs {
                me.eval_tactic(t, &mut goals)?;
            }
            me.synthesize(super::super::Postpone::No)
        });
        self.run_tactics = saved_run;
        let new = std::mem::replace(&mut self.pending, saved_pending);
        self.pending.extend(new);
        self.m.set_lctx(saved_lctx);
        r?;
        self.prune(&mut goals);
        Ok(goals)
    }

    /// `Tactic.run` of `tacs` on `goals`, then `Term.reportUnsolvedGoals` of the goals that remain.
    pub(in crate::elab) fn run_tactics_reporting(&mut self, goals: Vec<u32>, tacs: &[&Syntax]) -> R<()> {
        let rest = self.run_tactics_on(goals, tacs)?;
        if !rest.is_empty() {
            self.report_unsolved_goals(&rest)?;
        }
        Ok(())
    }

    /// Lean's `wfRecursion` up to the definitions it adds: the unary function without recursion and the clique's
    /// functions defined from it.
    pub(super) fn wf_non_rec(&mut self, preds: &[PreDef], measures: Vec<Option<TerminationMeasure>>) -> R<WfNonRec> {
        let names: Vec<Name> = preds.iter().map(|p| p.name).collect();
        self.add_rec_funs_as_axioms(preds);
        // `addAsAxiom` for each function, then for the unary function in `packMutual`, `preprocess`, `guessLex`'s
        // `collectRecCalls`, `mkFix` (under the unary function's name generator) and `preDefsFromUnaryNonRec`.
        self.fork_on_add_axioms(preds.len());
        let perms = self.fixed_param_perms(preds)?;
        let mut var_namess = Vec::new();
        for (i, p) in preds.iter().enumerate() {
            let ns = self.varying_var_names(&perms, i, p)?;
            if ns.is_empty() {
                return err(format!(
                    "well-founded recursion cannot be used, `{}` does not take any (non-fixed) arguments",
                    self.m.st_ref().names.display(p.name)
                ));
            }
            var_namess.push(ns);
        }
        let ap = ArgsPacker { var_namess };
        let nsv = preds[0].num_section_vars;
        let preds2: Vec<PreDef> = preds.iter().map(|p| PreDef { value: self.unfold_if_arg_is_app_of(p.value, &names, nsv), ..p.clone() }).collect();
        let unary = self.pack_mutual(&perms, &ap, &preds2)?;
        self.fork_on_add_axioms(1);
        // `withoutModifyingEnv`: the unary function's axiom and what preprocessing records are discarded.
        let preprocessed = self.without_modifying_env(|me| me.wf_preprocess(&unary)).0?;
        let processed = PreDef { value: preprocessed.0, ..unary.clone() };
        let decr: Vec<Option<Syntax>> = preds.iter().map(|p| p.termination.decreasing_by.clone()).collect();
        let saved = self.m.lctx();
        let value = (|| {
            let (fixed, t) = self.forall_bounded(unary.ty, perms.num_fixed)?;
            let t = self.m.whnf_forall(t)?;
            let E::Pi(_, _, arg_type, _) = self.m.st_ref().get(t) else { return err("wfRecursion: expected unary function type") };
            let measures = match measures.into_iter().collect::<Option<Vec<_>>>() {
                Some(m) => m,
                // Generating a proof (`withoutExporting`).
                None => self.with_exporting(false, |me| me.guess_lex(preds, &processed, &perms, &ap))?,
            };
            // `elabWFRel` and its continuation under `withDeclName` of the unary function: `mkFix` in an environment
            // that is discarded (`withoutModifyingEnv'`), the constants its tactics made unfolded (`unfoldDeclsFrom`).
            let (v, made) = self.with_aux_name_base(unary.name, |me| {
                let rel = me.elab_wf_rel(&names, &perms, &fixed, &ap, arg_type, &measures)?;
                me.fork_on_add_axioms(1);
                let (v, made) = me.without_modifying_env(|me| {
                    let value = me.mk_fix(&processed, &fixed, &ap, rel, &names, &decr)?;
                    Ok((me.erase_rec_app_syntax(value), me.extra_mod_uses_in_scope()?))
                });
                // `withoutModifyingEnv'`'s `setEnv`, then `copyExtraModUses`: the dependencies the discarded
                // environment's tactics recorded are kept, both `modifyEnv`s in `MetaM`.
                me.m.meta_env_modified();
                let (v, recorded) = v?;
                me.m.meta_env_modified();
                for (module, exported, meta) in recorded {
                    me.copy_extra_mod_use(module, exported, meta)?;
                }
                Ok((v, made))
            })?;
            Ok(self.unfold_decls_from(v, &made))
        })();
        self.m.set_lctx(saved);
        let unary_non_rec = PreDef { value: value?, ..unary.clone() };
        self.fork_on_add_axioms(1);
        let preds_non_rec = self.preds_from_unary_non_rec(&perms, &ap, preds, &unary_non_rec)?;
        Ok(WfNonRec { unary_pre: unary, preprocessed, unary: unary_non_rec, preds: preds_non_rec, perms, ap })
    }

    /// Lean's `unfoldDeclsFrom`: `e` with the constants of `made` replaced by their values, until none is left.
    fn unfold_decls_from(&mut self, e: Expr, made: &[(Name, Vec<Name>, Expr)]) -> Expr {
        let mut e = e;
        loop {
            let mut changed = false;
            e = self.m.st().replace(e, &mut |st, x, _| match st.get(x) {
                E::Const(c, us) => made.iter().find(|m| m.0 == c).map(|(_, ps, val)| {
                    changed = true;
                    let us = st.lv.list_get(us).to_vec();
                    st.instantiate_lparams(*val, ps, &us)
                }),
                _ => None,
            });
            if !changed {
                return e;
            }
        }
    }

    /// Lean's `preDefsFromUnaryNonRec`.
    fn preds_from_unary_non_rec(&mut self, perms: &FixedParamPerms, ap: &ArgsPacker, preds: &[PreDef], unary: &PreDef) -> R<Vec<PreDef>> {
        let us: Vec<Level> = unary.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let mut out = Vec::new();
        for (fidx, p) in preds.iter().enumerate() {
            let arity = perms.perms[fidx].len();
            let saved = self.m.lctx();
            let r = (|| {
                let (params, _) = self.forall_bounded(p.ty, arity)?;
                let xs = pick_fixed(&perms.perms[fidx], &params);
                let ys = pick_varying(&perms.perms[fidx], &params);
                let c = self.cnst(unary.name, &us);
                let v = self.m.st().apps(c, &xs);
                let v = self.args_curry_proj(ap, v, fidx)?;
                let v = self.m.st().beta(v, &ys);
                self.m.mk_lambda(&params, v)
            })();
            self.m.set_lctx(saved);
            out.push(PreDef { value: r?, ..p.clone() });
        }
        Ok(out)
    }

    /// Lean's `WF.mkUnfoldEq`: rewrite the body to its preprocessed form, apply `fix_eq`, then prove the
    /// resulting equation. `value` is the non-recursive value of `c`.
    pub(super) fn wf_mk_unfold_eq(&mut self, pre: &PreDef, unary_name: Name, value: Expr, unary_value: Expr, preprocessed: &(Expr, Option<Expr>)) -> R<bool> {
        let name = self.eq_like_name(pre.name, "eq_def");
        let us: Vec<Level> = pre.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, body) = self.lambda_telescope(pre.value);
            let c = self.cnst(pre.name, &us);
            let lhs = self.m.st().apps(c, &xs);
            let ty = self.mk_eq(lhs, body)?;
            // `deltaLHS` for a function other than the unary one, then `rwFixEq` on the unary function's call.
            let call = if pre.name == unary_name { lhs } else { self.m.st().beta(value, &xs) };
            let (uh, uargs) = self.m.st_ref().app_args(call);
            if self.m.st_ref().const_name(uh) != Some(unary_name) {
                return Ok(None);
            }
            let fix = self.m.st().beta(unary_value, &uargs);
            let (fh, fargs) = self.m.st_ref().app_args(fix);
            let E::Const(fname, fus) = self.m.st_ref().get(fh) else { return Ok(None) };
            let fus = self.m.st_ref().lv.list_get(fus).to_vec();
            let eq_name = match self.m.st_ref().names.display(fname).as_str() {
                "WellFounded.fix" if fargs.len() == 6 => "WellFounded.fix_eq",
                "WellFounded.Nat.fix" if fargs.len() == 5 => "WellFounded.Nat.fix_eq",
                _ => return Ok(None),
            };
            let eqc = self.m.n(eq_name);
            let eqc = self.cnst(eqc, &fus);
            let h = self.m.st().apps(eqc, &fargs);
            let (ff, x) = (fargs[fargs.len() - 2], fargs[fargs.len() - 1]);
            let fx = self.m.st().app(ff, x);
            let fxt = self.m.infer(fx)?;
            let fxt = self.m.whnf(fxt)?;
            let E::Pi(_, _, ftype, _) = self.m.st_ref().get(fxt) else { return Ok(None) };
            let ucall_fn = self.m.st().apps(uh, &uargs[..uargs.len() - 1]);
            let saved2 = self.m.lctx();
            let fp = (|| {
                let (ys, _) = self.forall_bounded(ftype, 2)?;
                let b = self.m.st().app(ucall_fn, ys[0]);
                self.m.mk_lambda(&ys, b)
            })();
            self.m.set_lctx(saved2);
            let lhs_new = self.m.st().apps(ff, &[x, fp?]);
            let body2 = if pre.name == unary_name { self.m.st().beta(preprocessed.0, &xs) } else { body };
            let alpha = self.m.infer(lhs)?;
            let u = self.m.get_level(alpha)?;
            let unfolded = self.mk_eq(lhs_new, body2)?;
            let h2 = self.with_exporting(false, |me| {
                me.without_tactic_hygiene(|me| me.wf_unfold_proof(unfolded))
            })?;
            let trans = self.m.n("Eq.trans");
            let trans = self.cnst(trans, &[u]);
            let mut prf = self.m.st().apps(trans, &[alpha, lhs, lhs_new, body2, h, h2]);
            // `applySimpResultToTarget` with the preprocessing proof `body = body2`.
            if pre.name == unary_name
                && let Some(p) = preprocessed.1
            {
                let p = self.m.st().beta(p, &xs);
                let prop = self.m.st().sort(crate::level::Level(0));
                let one = self.m.st().lv.one();
                let y = self.m.n("y");
                let eqc = self.m.n("Eq");
                let eqc = self.cnst(eqc, &[u]);
                let bv = self.m.st().bvar(0);
                let motive_body = self.m.st().apps(eqc, &[alpha, lhs, bv]);
                let motive = self.m.st().lam(y, crate::expr::BI::Default, alpha, motive_body);
                let ca = self.m.n("congrArg");
                let ca = self.cnst(ca, &[u, one]);
                let hc = self.m.st().apps(ca, &[alpha, prop, body, body2, motive, p]);
                let ty2 = self.mk_eq(lhs, body2)?;
                let mpr = self.m.n("Eq.mpr");
                let zero = crate::level::Level(0);
                let mpr = self.cnst(mpr, &[zero]);
                prf = self.m.st().apps(mpr, &[ty, ty2, hc, prf]);
            }
            Ok(Some((self.m.mk_forall(&xs, ty)?, self.m.mk_lambda(&xs, prf)?)))
        })();
        self.m.set_lctx(saved);
        let Some((ty, prf)) = r? else { return Ok(false) };
        let ty = self.m.let_to_have(ty)?;
        self.add_aux_decl(super::super::decl::AuxDecl { name, lparams: pre.lparams.clone(), ty, value: prf, kind: super::super::decl::AuxKind::Thm, exported: self.aux_export(name, super::super::decl::AuxKind::Thm), unsafe_: false, partial: false, check_limit: None, kernel_replacement: None, all: crate::env::Block::Alone }, None, None)?;
        self.fork_on_add(super::super::decl::AuxKind::Thm, false);
        Ok(true)
    }

    /// Lean's `WF.mkUnfoldProof`: one `simpTarget` pass with `matcherPushArg`, then reflexivity.
    fn wf_unfold_proof(&mut self, ty: Expr) -> R<Expr> {
        let root = self.m.new_mvar(ty, MKind::SyntheticOpaque);
        let goal = self.mvar_id(root);
        let cfg = SimpCfg { dsimp: false, eta_struct: 2, let_to_have: false, single_pass: true, ..Default::default() };
        let mut ctx = SimpCtx::new(Vec::new(), cfg);
        ctx.simprocs = false;
        ctx.user_congr = false;
        ctx.unfold_pre = Some(UnfoldPre::MatcherPushArg);
        let transparency = self.m.transparency();
        self.m.set_transparency(Transparency::All);
        let result = (|| {
            if let Some(goal) = self.simp_target(&mut ctx, goal)? {
                self.mvar_refl(goal)?;
            }
            Ok(self.m.instantiate_mvars(root))
        })();
        self.m.set_transparency(transparency);
        result
    }

    /// Lean's `WF.mkBinaryUnfoldEq`: `c.eq_def` of a function packed into the unary one, from the unary
    /// function's `eq_def` at its packed arguments. `pending` are the clique's functions with their non-recursive
    /// values.
    pub(super) fn wf_mk_binary_unfold_eq(&mut self, pre: &PreDef, value: Expr, unary_name: Name, pending: &[(Name, Expr)]) -> R<bool> {
        let name = self.eq_like_name(pre.name, "eq_def");
        let unary_eq = self.eq_like_name(unary_name, "eq_def");
        let us: Vec<Level> = pre.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, body) = self.lambda_telescope(pre.value);
            let c = self.cnst(pre.name, &us);
            let lhs = self.m.st().apps(c, &xs);
            let ty = self.mk_eq(lhs, body)?;
            let call = self.m.st().beta(value, &xs);
            let (uh, uargs) = self.m.st_ref().app_args(call);
            let E::Const(un, uus) = self.m.st_ref().get(uh) else { return Ok(None) };
            if un != unary_name {
                return Ok(None);
            }
            let eqc = self.m.st().cnst_l(unary_eq, uus);
            let prf = self.m.st().apps(eqc, &uargs);
            let pt = self.m.infer(prf)?;
            // The clique's functions are not added yet (Lean's `addNonRec` comes first): their calls unfolded.
            let unfolded = self.m.st().replace(ty, &mut |st, e, _| match st.get(e) {
                E::Const(n, _) => pending.iter().find(|(m, _)| *m == n).map(|&(_, v)| v),
                _ => None,
            });
            if !self.m.is_def_eq(pt, unfolded)? {
                return Ok(None);
            }
            Ok(Some((self.m.mk_forall(&xs, ty)?, self.m.mk_lambda(&xs, prf)?)))
        })();
        self.m.set_lctx(saved);
        let Some((ty, prf)) = r? else { return Ok(false) };
        let ty = self.m.let_to_have(ty)?;
        self.add_aux_decl(super::super::decl::AuxDecl { name, lparams: pre.lparams.clone(), ty, value: prf, kind: super::super::decl::AuxKind::Thm, exported: self.aux_export(name, super::super::decl::AuxKind::Thm), unsafe_: false, partial: false, check_limit: None, kernel_replacement: None, all: crate::env::Block::Alone }, None, None)?;
        self.fork_on_add(super::super::decl::AuxKind::Thm, false);
        Ok(true)
    }
}
