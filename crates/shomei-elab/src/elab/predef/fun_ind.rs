//! Lean's `Meta/Tactic/FunInd`: functional induction principles (`f.induct`, `f.mutual_induct`, their `_unfolding`
//! variants) of structurally and well-founded recursive functions, and functional case splitting principles
//! (`f.fun_cases`, `f.fun_cases_unfolding`). The body of the function is replicated into its tail positions, each a
//! case of the principle with the induction hypotheses of the recursive calls it makes.
use crate::meta::kabstract::Occurrences;
use super::super::Elab;
use super::args_packer::ArgsPacker;
use super::fixed_params::{FixedParamPerms, build_args};
use super::match_rewrite::Rewrite;
use crate::core::Core;
use crate::env::{Const, Block, Kind};
use crate::expr::{BI, E, Expr};
use crate::level::Level;
use crate::meta::{MKind, R, Transparency, err, msg_data::MsgData};
use crate::name::Name;
use std::cell::RefCell;

/// What a recursive definition records for its equations and induction principles (Lean's `Structural.EqnInfo`
/// and `WF.EqnInfo`), under each function of its clique.
#[derive(Clone, Debug)]
pub enum RecEqnInfo {
    Structural { decl_names: Vec<Name>, rec_arg_pos: Vec<usize>, perms: FixedParamPerms },
    Wf { decl_names: Vec<Name>, non_rec: Name, ap: ArgsPacker, perms: FixedParamPerms },
}

/// The argument and universe correspondence Lean's functional induction tactics read.
#[derive(Clone, Debug)]
pub struct FunIndInfo {
    pub fun_name: Name,
    pub induct_name: Name,
    pub level_mask: Vec<bool>,
    pub params: Vec<&'static str>,
}

impl<C: Core> Elab<C> {
    /// The recursion metadata of the cliques whose functions are constants from `first` on, as JSON: what a module
    /// checkpoint carries for [`Self::restore_recursion`].
    pub fn recursion_json(&self, first: usize) -> serde_json::Value {
        use serde_json::json;
        let names = &self.m.st_ref().names;
        let env = self.m.env();
        let name = |n| crate::record::name_json(names, n);
        let mut seen = rustc_hash::FxHashSet::default();
        let cliques = env.since(self.m.st_ref(), first).filter_map(|c| self.rec_eqn_infos.get(&c.name))
            .filter(|info| seen.insert(std::sync::Arc::as_ptr(info)));
        let perms_json = |p: &FixedParamPerms| json!({"numFixed": p.num_fixed, "perms": p.perms, "revDeps": p.rev_deps});
        cliques.into_iter().map(|info| match &**info {
            RecEqnInfo::Structural { decl_names, rec_arg_pos, perms } => json!({
                "structural": decl_names.iter().map(|&n| name(n)).collect::<Vec<_>>(), "recArgPos": rec_arg_pos, "perms": perms_json(perms),
            }),
            RecEqnInfo::Wf { decl_names, non_rec, ap, perms } => json!({
                "wf": decl_names.iter().map(|&n| name(n)).collect::<Vec<_>>(), "nonRec": name(*non_rec),
                "varNamess": ap.var_namess.iter().map(|ns| ns.iter().map(|&n| name(n)).collect::<Vec<_>>()).collect::<Vec<_>>(),
                "perms": perms_json(perms),
            }),
        }).collect()
    }

    /// Install `rec_eqn_infos` for a stand-in module's well-founded and structurally recursive definitions so
    /// [`Self::recursion_json`] persists them into the stand-in artifact and downstream modules can realize
    /// `.induct` / `.mutual_induct` principles. Returns previous entries for transactional rollback.
    pub fn install_stand_in_recursion(
        &mut self,
        wf: &[(Name, crate::env::WfEqnInfo)],
        wf_packers: &[(Name, Vec<Vec<Name>>)],
        structural: &[(Name, crate::env::StructuralEqnInfo)],
    ) -> Vec<(Name, Option<std::sync::Arc<RecEqnInfo>>)> {
        let to_perms = |num_fixed: u32, perms: &[Vec<Option<u32>>], rev_deps: &[Vec<Vec<u32>>]| FixedParamPerms {
            num_fixed: num_fixed as usize,
            perms: perms.iter().map(|p| p.iter().map(|x| x.map(|k| k as usize)).collect()).collect(),
            rev_deps: rev_deps.iter().map(|ds| ds.iter().map(|d| d.iter().map(|&k| k as usize).collect()).collect()).collect(),
        };
        let mut prev = Vec::new();
        let packer_map: rustc_hash::FxHashMap<Name, &Vec<Vec<Name>>> = wf_packers.iter().map(|(n, p)| (*n, p)).collect();
        let mut seen_wf = rustc_hash::FxHashSet::default();
        for (n, w) in wf {
            if !seen_wf.insert(*n) {
                continue;
            }
            let Some(&var_namess) = packer_map.get(n) else {
                continue;
            };
            let info = std::sync::Arc::new(RecEqnInfo::Wf {
                decl_names: w.decl_names.clone(),
                non_rec: w.non_rec,
                ap: ArgsPacker { var_namess: var_namess.clone() },
                perms: to_perms(w.num_fixed, &w.perms, &w.rev_deps),
            });
            for &dn in &w.decl_names {
                seen_wf.insert(dn);
                prev.push((dn, self.rec_eqn_infos.insert(dn, info.clone())));
            }
        }
        let struct_pos: rustc_hash::FxHashMap<Name, usize> = structural.iter().map(|(n, s)| (*n, s.rec_arg_pos as usize)).collect();
        let mut seen_struct = rustc_hash::FxHashSet::default();
        for (n, s) in structural {
            if !seen_struct.insert(*n) {
                continue;
            }
            let rec_arg_pos = s.decl_names.iter().map(|dn| struct_pos.get(dn).copied().unwrap_or(s.rec_arg_pos as usize)).collect();
            let info = std::sync::Arc::new(RecEqnInfo::Structural {
                decl_names: s.decl_names.clone(),
                rec_arg_pos,
                perms: to_perms(s.num_fixed, &s.perms, &s.rev_deps),
            });
            for &dn in &s.decl_names {
                seen_struct.insert(dn);
                prev.push((dn, self.rec_eqn_infos.insert(dn, info.clone())));
            }
        }
        prev
    }

    /// Roll back [`Self::install_stand_in_recursion`] on a retryable stand-in failure.
    pub fn rollback_stand_in_recursion(&mut self, prev: Vec<(Name, Option<std::sync::Arc<RecEqnInfo>>)>) {
        for (n, old) in prev.into_iter().rev() {
            match old {
                Some(info) => { self.rec_eqn_infos.insert(n, info); }
                None => { self.rec_eqn_infos.remove(&n); }
            }
        }
    }

    /// Install the recursion metadata [`Self::recursion_json`] recorded under each function of its clique.
    pub fn restore_recursion(&mut self, cliques: &serde_json::Value) {
        fn parse<T: serde::de::DeserializeOwned>(v: &serde_json::Value) -> T { serde_json::from_value(v.clone()).expect("recursion metadata") }
        for clique in cliques.as_array().expect("recursion cliques") {
            let names = &mut self.m.st().names;
            let mut name_list = |v: &serde_json::Value| v.as_array().expect("names").iter().map(|n| crate::info::name(names, n)).collect::<Vec<_>>();
            let p = &clique["perms"];
            let perms = FixedParamPerms { num_fixed: parse(&p["numFixed"]), perms: parse(&p["perms"]), rev_deps: parse(&p["revDeps"]) };
            let info = if clique.get("structural").is_some() {
                RecEqnInfo::Structural { decl_names: name_list(&clique["structural"]), rec_arg_pos: parse(&clique["recArgPos"]), perms }
            } else {
                let decl_names = name_list(&clique["wf"]);
                let var_namess = clique["varNamess"].as_array().expect("variable names").iter().map(&mut name_list).collect();
                let non_rec = crate::info::name(names, &clique["nonRec"]);
                RecEqnInfo::Wf { decl_names, non_rec, ap: ArgsPacker { var_namess }, perms }
            };
            let info = std::sync::Arc::new(info);
            let (RecEqnInfo::Structural { decl_names, .. } | RecEqnInfo::Wf { decl_names, .. }) = &*info;
            for &n in decl_names {
                self.rec_eqn_infos.insert(n, info.clone());
            }
        }
    }
}

/// The induction hypotheses collected so far (Lean's `FunInd.M`) and the cases made (`M2`).
#[derive(Default)]
struct St {
    ihs: Vec<Expr>,
    cases: Vec<u32>,
}

type Cell = RefCell<St>;

/// Lean's `isRecCall`: recognizing a motive application as an induction hypothesis for a recursive call.
enum RecCall {
    None,
    /// A unary function by well-founded recursion: `motive x` is the call `f x` (`f` applied to the fixed
    /// parameters).
    Wf { motive: Expr, f: Expr },
    /// Structural recursion: `motive_i ys` (with the result last when unfolding) is the call of function `i` on the
    /// fixed parameters `xs` and `ys`.
    Structural { motives: Vec<Expr>, arities: Vec<usize>, unfolding: bool, fns: Vec<Expr>, perms: Vec<super::fixed_params::FixedParamPerm>, xs: Vec<Expr> },
}

impl<C: Core> Elab<C> {
    /// Lean's `isFunInductName` and `isFunCasesName`: induction requires recursion metadata;
    /// mutual induction names only the first function of a clique. Case splitting accepts any safe definition.
    pub(in crate::elab) fn reserved_fun_ind_name(&self, name: Name) -> Option<super::super::eqn_proofs::Reserved> {
        use super::super::eqn_proofs::Reserved;
        let names = &self.m.st_ref().names;
        let suffix = names.last_str(name)?;
        if !matches!(suffix, "induct" | "induct_unfolding" | "mutual_induct" | "mutual_induct_unfolding" | "fun_cases" | "fun_cases_unfolding") {
            return None;
        }
        let parent = names.prefix(name);
        let c = self.m.find(parent)?;
        if c.unsafe_ || !matches!(c.kind, Kind::Def { .. }) {
            return None;
        }
        let unfolding = suffix.ends_with("_unfolding");
        match suffix {
            "fun_cases" | "fun_cases_unfolding" => Some(Reserved::FunCases(parent, unfolding)),
            "induct" | "induct_unfolding" => (self.rec_eqn_infos.contains_key(&parent) || self.adopted_recursion(parent)).then_some(Reserved::FunInd(parent, unfolding)),
            "mutual_induct" | "mutual_induct_unfolding" => {
                let Some(info) = self.rec_eqn_infos.get(&parent) else {
                    return self.adopted_recursion(parent).then_some(Reserved::FunInd(parent, unfolding));
                };
                let (RecEqnInfo::Structural { decl_names, .. } | RecEqnInfo::Wf { decl_names, .. }) = &**info;
                (decl_names.len() > 1 && decl_names[0] == parent).then_some(Reserved::FunInd(parent, unfolding))
            }
            _ => None,
        }
    }

    /// Whether the host made `f` by structural or well-founded recursion: the record says no more than that.
    fn adopted_recursion(&self, f: Name) -> bool {
        self.m.info().structural_rec.contains_key(&f) || self.m.info().wf_rec.contains(&f)
    }

    fn is_rec_call(&mut self, rc: &RecCall, e: Expr) -> Option<Expr> {
        let (f, args) = self.m.st_ref().app_args(e);
        match rc {
            RecCall::None => None,
            RecCall::Wf { motive, f: g } => (f == *motive && !args.is_empty()).then(|| self.m.st().app(*g, args[0])),
            RecCall::Structural { motives, arities, unfolding, fns, perms, xs } => {
                let i = motives.iter().position(|&m| m == f)?;
                if args.len() != arities[i] {
                    return None;
                }
                let ys = if *unfolding { &args[..args.len() - 1] } else { &args[..] };
                let all = build_args(&perms[i], xs, ys);
                Some(self.m.st().apps(fns[i], &all))
            }
        }
    }

    /// A functional principle's value is built in its own realization branch. Nested reserved
    /// declarations retain that branch's export context; the principle itself is added in its caller's context.
    fn fun_ind_realization_value<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let saved = std::mem::replace(&mut self.async_branch, true);
        let r = self.scoped(f);
        self.async_branch = saved;
        r
    }

    /// Runs `f` with the local context restored afterwards.
    fn scoped<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let saved = self.m.lctx();
        let r = f(self);
        self.m.set_lctx(saved);
        r
    }

    /// `M.eval`: `f` with no induction hypotheses, its own discarded.
    fn m_eval<T>(&mut self, st: &Cell, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let saved = std::mem::take(&mut st.borrow_mut().ihs);
        let r = f(self);
        st.borrow_mut().ihs = saved;
        r
    }

    /// `M.exec`: the induction hypotheses `f` collects from none.
    fn m_exec(&mut self, st: &Cell, f: impl FnOnce(&mut Self) -> R<Expr>) -> R<Vec<Expr>> {
        let saved = std::mem::take(&mut st.borrow_mut().ihs);
        let r = f(self);
        let out = std::mem::replace(&mut st.borrow_mut().ihs, saved);
        r.map(|_| out)
    }

    /// `M.branch`: the induction hypotheses `f` collects are dropped afterwards.
    fn m_branch<T>(&mut self, st: &Cell, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let n = st.borrow().ihs.len();
        let r = f(self);
        st.borrow_mut().ihs.truncate(n);
        r
    }

    /// `M.localMapM`: the induction hypotheses `f` collects, mapped by `g`.
    fn m_local_map<T>(&mut self, st: &Cell, f: impl FnOnce(&mut Self) -> R<T>, g: &mut dyn FnMut(&mut Self, Expr) -> R<Expr>) -> R<T> {
        let n = st.borrow().ihs.len();
        let r = f(self)?;
        let new = st.borrow_mut().ihs.split_off(n);
        for ih in new {
            let ih = g(self, ih)?;
            st.borrow_mut().ihs.push(ih);
        }
        Ok(r)
    }

    /// Lean's `mkExpectedTypeHint`.
    pub(in crate::elab) fn mk_expected_type_hint(&mut self, e: Expr, t: Expr) -> R<Expr> {
        let u = self.m.get_level(t)?;
        Ok(self.mk_const_app("id", &[u], &[t, e]))
    }

    /// Lean's `lambdaTelescope1`.
    fn lambda_telescope1(&mut self, e: Expr) -> R<(Expr, Expr)> {
        let (xs, b) = self.lambda_bounded(e, 1);
        if xs.len() != 1 {
            return self.throw_msg(crate::md!["Internal error in `lambdaTelescope1`: Expected lambda, got `", e, "`"]);
        }
        Ok((xs[0], b))
    }

    /// Lean's `foldAndCollect`: applications of `old_ih` in `e` rewritten back to recursive calls, the induction
    /// hypotheses they give (with `new_ih` for `old_ih`) collected.
    fn fold_and_collect(&mut self, st: &Cell, old: Expr, new: Expr, rc: &RecCall, e: Expr) -> R<Expr> {
        if !self.has_local(e, old) {
            return Ok(e);
        }
        let e2 = self.fold_and_collect_core(st, old, new, rc, e)?;
        if self.has_local(e2, old) {
            return self.throw_msg(crate::md!["Failed to eliminate ", old, " from:", crate::meta::msg_data::MsgData::Indent(e2)]);
        }
        let t = self.m.infer(e2)?;
        let t = self.m.whnf(t)?;
        if let Some(call) = self.is_rec_call(rc, t) {
            let ih = self.mk_expected_type_hint(e2, t)?;
            st.borrow_mut().ihs.push(ih);
            return Ok(call);
        }
        Ok(e2)
    }

    fn fold_and_collect_core(&mut self, st: &Cell, old: Expr, new: Expr, rc: &RecCall, e: Expr) -> R<Expr> {
        if let Some(ma) = self.match_matcher_app(e, true)
            && ma.remaining.len() == 1
            && ma.remaining[0] == old
        {
            let ih_ma = self.matcher_app_transform(
                &ma,
                false,
                false,
                &mut |me, p| me.m_eval(st, |me| me.fold_and_collect(st, old, new, rc, p)),
                &mut |me, xs, _| {
                    // The old induction hypothesis `mkFix` added, abstracted over the discriminants.
                    let id = me.m.fvar_id(new);
                    let mut t = me.m.fdecl(id).ty;
                    for i in (0..ma.discrs.len()).rev() {
                        let a = me.m.kabstract(t, ma.discrs[i], &Occurrences::All)?;
                        t = me.m.st().instantiate1(a, xs[i]);
                    }
                    let tru = me.mk_const_app("True", &[], &[]);
                    me.mk_arrow(t, tru)
                },
                &mut |me, _, alt_type, _, alt| {
                    me.scoped(|me| {
                        let (old2, alt) = me.lambda_telescope1(alt)?;
                        let (new2, _) = me.forall_bounded(alt_type, 1)?;
                        let new2 = new2[0];
                        let ihs = me.m_exec(st, |me| me.fold_and_collect(st, old2, new2, rc, alt))?;
                        let ih = me.pprod_mk(Level(0), &ihs)?;
                        me.m.mk_lambda(&[new2], ih)
                    })
                },
                &mut |_, _| Ok(vec![new]),
            )?;
            let ih_ma = self.matcher_app_infer_match_type(&ih_ma)?;
            let ih = self.matcher_app_to_expr(&ih_ma);
            st.borrow_mut().ihs.push(ih);
            let ma2 = self.matcher_app_transform(
                &ma,
                false,
                false,
                &mut |me, p| me.m_eval(st, |me| me.fold_and_collect(st, old, new, rc, p)),
                &mut |me, _, body| {
                    let E::Pi(_, _, _, b) = me.m.st_ref().get(body) else { return err("motive not an arrow") };
                    if me.m.st_ref().has_loose_bvar(b, 0) {
                        return err("motive not an arrow");
                    }
                    let b = me.m.st().lower_loose(b, 0, 1);
                    me.m_eval(st, |me| me.fold_and_collect(st, old, new, rc, b))
                },
                &mut |me, _, _, _, alt| {
                    me.scoped(|me| {
                        let (old2, alt) = me.lambda_telescope1(alt)?;
                        let t = me.m.infer(old2)?;
                        let fake = me.local_named("fakeNewIH", t);
                        me.m_eval(st, |me| me.fold_and_collect(st, old2, fake, rc, alt))
                    })
                },
                &mut |_, _| Ok(Vec::new()),
            )?;
            return Ok(self.matcher_app_to_expr(&ma2));
        }
        let (f, args) = self.m.st_ref().app_args(e);
        if args.contains(&old) {
            // `mkFix` may abstract over `old_ih` in a proof definition: unfolded, theorems included.
            if let E::Const(c, us) = self.m.st_ref().get(f)
                && let Some(k) = self.m.find(c).cloned()
                && let Some(v) = self.m.const_value(&k)
            {
                let us = self.m.st_ref().lv.list_get(us).to_vec();
                let v = self.m.st().instantiate_lparams(v, &k.lparams, &us);
                let e2 = self.m.st().beta(v, &args);
                return self.fold_and_collect(st, old, new, rc, e2);
            }
            return self.throw_msg(crate::md!["Internal error in `foldAndCollect`: Cannot reduce application of `", f, "` in:", crate::meta::msg_data::MsgData::Indent(e)]);
        }
        match self.m.st_ref().get(e) {
            E::App(g, a) => {
                let g = self.fold_and_collect(st, old, new, rc, g)?;
                let a = self.fold_and_collect(st, old, new, rc, a)?;
                Ok(self.m.st().app(g, a))
            }
            E::Lam(n, bi, t, b) | E::Pi(n, bi, t, b) => {
                let lam = matches!(self.m.st_ref().get(e), E::Lam(..));
                let t = self.fold_and_collect(st, old, new, rc, t)?;
                self.scoped(|me| {
                    let x = me.m.push_local(n, t, None, bi, false);
                    let id = me.m.fvar_id(x);
                    me.m_local_map(
                        st,
                        |me| {
                            let b = me.m.st().instantiate1(b, x);
                            let b = me.fold_and_collect(st, old, new, rc, b)?;
                            if lam { me.m.mk_lambda(&[x], b) } else { me.m.mk_forall(&[x], b) }
                        },
                        &mut |me, ih| me.m.mk_binding(true, &[id], ih, true),
                    )
                })
            }
            E::Let(n, t, v, b, nondep) => {
                let t = self.fold_and_collect(st, old, new, rc, t)?;
                let v = self.fold_and_collect(st, old, new, rc, v)?;
                self.scoped(|me| {
                    let x = me.m.push_local(n, t, Some(v), BI::Default, nondep);
                    me.m_local_map(
                        st,
                        |me| {
                            let b = me.m.st().instantiate1(b, x);
                            let b = me.fold_and_collect(st, old, new, rc, b)?;
                            me.let_close(x, b, true)
                        },
                        &mut |me, ih| me.let_close(x, ih, true),
                    )
                })
            }
            E::MData(m, b) => {
                let b = self.fold_and_collect(st, old, new, rc, b)?;
                Ok(self.m.st().mdata(m, b))
            }
            E::Proj(s, i, x) => {
                let x = self.fold_and_collect(st, old, new, rc, x)?;
                // `PProd` projections can change type (to `And`): their arguments re-inferred.
                if self.m.st_ref().names.display(s) == "PProd" {
                    match i.small() {
                        Some(0) => return self.mk_pprod_fst_m(x),
                        Some(1) => return self.mk_pprod_snd_m(x),
                        _ => {}
                    }
                }
                Ok(self.m.st().mk(E::Proj(s, i, x)))
            }
            E::FVar(_) => {
                debug_assert!(e == old);
                Ok(new)
            }
            _ => unreachable!("closed terms are returned unchanged"),
        }
    }

    /// Lean's `deduplicateIHs`: the induction hypotheses with their types, the first of each type.
    fn deduplicate_ihs(&mut self, vals: &[Expr]) -> R<Vec<(Expr, Expr)>> {
        let mut out: Vec<(Expr, Expr)> = Vec::new();
        for &v in vals {
            let t = self.m.infer(v)?;
            if !out.iter().any(|&(_, u)| u == t) {
                out.push((v, t));
            }
        }
        Ok(out)
    }

    /// Lean's `buildInductionCase`: a case of the principle, a fresh goal with the induction hypotheses of `e`
    /// asserted.
    #[allow(clippy::too_many_arguments)]
    fn build_induction_case(&mut self, st: &Cell, old: Expr, new: Expr, rc: &RecCall, to_erase: &[Expr], to_clear: &[Expr], goal: Expr, e: Expr) -> R<Expr> {
        self.fold_and_collect(st, old, new, rc, e)?;
        let ihs = st.borrow().ihs.clone();
        let ihs = self.deduplicate_ihs(&ihs)?;
        self.scoped(|me| {
            let erase: Vec<u32> = to_erase.iter().map(|&x| me.m.fvar_id(x)).collect();
            let lctx = me.m.lctx();
            let lctx = me.m.ctx_erase(lctx, &erase);
            me.m.set_lctx(lctx);
            let mvar = me.m.new_mvar(goal, MKind::SyntheticOpaque);
            let mut g = me.mvar_id(mvar);
            for (i, &(v, t)) in ihs.iter().rev().enumerate() {
                let n = me.m.n(&format!("ih{}", i + 1));
                g = me.assert_hyp(g, n, t, v)?;
            }
            let clear: Vec<u32> = to_clear.iter().map(|&x| me.m.fvar_id(x)).collect();
            g = me.try_clear_many(g, &clear);
            st.borrow_mut().cases.push(g);
            Ok(me.m.instantiate_mvars(mvar))
        })
    }

    /// Lean's `MVarId.tryClearMany'`: from the last in context order.
    pub(in crate::elab) fn try_clear_many(&mut self, g: u32, xs: &[u32]) -> u32 {
        self.goal_type(g);
        let order = self.m.ctx_fvars(self.m.lctx());
        let mut xs: Vec<u32> = xs.iter().copied().filter(|x| order.contains(x)).collect();
        xs.sort_by_key(|x| order.iter().position(|y| y == x));
        xs.dedup();
        let mut g = g;
        for &x in xs.iter().rev() {
            g = self.try_clear(g, x);
        }
        g
    }

    /// Lean's `mkLambdaFVarsMasked`: the lambda over those of `xs` that are non-`let` locals occurring in `e`, and
    /// which ones.
    fn mk_lambda_masked(&mut self, xs: &[Expr], e: Expr) -> R<(Vec<bool>, Expr)> {
        let mut e = e;
        let mut mask = Vec::new();
        for &x in xs.iter().rev() {
            if matches!(self.m.st_ref().get(x), E::FVar(_)) && self.has_local(e, x) {
                let id = self.m.fvar_id(x);
                if self.m.fdecl(id).val.is_none() {
                    e = self.m.mk_lambda(&[x], e)?;
                    mask.push(true);
                    continue;
                }
            }
            mask.push(false);
        }
        mask.reverse();
        Ok((mask, e))
    }

    /// Lean's `Meta.mkEqMPR` (`Eq.mpr h e`).
    fn mk_eq_mpr(&mut self, h: Expr, e: Expr) -> R<Expr> {
        let ht = self.m.infer(h)?;
        let Some((t, a, b)) = self.match_eq(ht)? else { return err("mkEqMPR: equality expected") };
        let t = self.whnf_d(t)?;
        let E::Sort(u) = self.m.st_ref().get(t) else { return err("mkEqMPR: equality of types expected") };
        Ok(self.mk_const_app("Eq.mpr", &[u], &[a, b, h, e]))
    }

    /// Lean's `Simp.Result.mkEqMPR`: `e : r.expr` as a term of the original type.
    fn rewrite_mk_eq_mpr(&mut self, orig: Expr, r: &Rewrite, e: Expr) -> R<Expr> {
        if r.proof.is_none() && r.expr == e {
            return Ok(e);
        }
        let h = match r.proof {
            Some(h) => h,
            None => {
                let _ = orig;
                self.mk_eq_refl(r.expr)?
            }
        };
        self.mk_eq_mpr(h, e)
    }

    /// Lean's `Meta.mkCongrArg` without fusing nested `congrArg`s.
    fn mk_congr_arg_fi(&mut self, f: Expr, h: Expr) -> R<Expr> {
        let (hf, hargs) = self.m.st_ref().app_args(h);
        if hargs.len() == 2 && self.m.st_ref().const_name(hf) == Some(self.m.n("Eq.refl")) {
            let a = self.m.st().app(f, hargs[1]);
            return self.mk_eq_refl(a);
        }
        let ht = self.m.infer(h)?;
        let Some((_, a, b)) = self.match_eq(ht)? else { return err("mkCongrArg: equality expected") };
        let ft = self.m.infer(f)?;
        let ft = self.whnf_d(ft)?;
        let E::Pi(_, _, alpha, beta) = self.m.st_ref().get(ft) else { return err("mkCongrArg: function expected") };
        if self.m.st_ref().has_loose_bvar(beta, 0) {
            return err("mkCongrArg: non-dependent function expected");
        }
        let beta = self.m.st().lower_loose(beta, 0, 1);
        let u = self.m.get_level(alpha)?;
        let v = self.m.get_level(beta)?;
        Ok(self.mk_const_app("congrArg", &[u, v], &[alpha, beta, a, b, f, h]))
    }

    /// Lean's `Meta.mkCongrFun`.
    fn mk_congr_fun_fi(&mut self, h: Expr, a: Expr) -> R<Expr> {
        let (hf, hargs) = self.m.st_ref().app_args(h);
        if hargs.len() == 2 && self.m.st_ref().const_name(hf) == Some(self.m.n("Eq.refl")) {
            let fa = self.m.st().app(hargs[1], a);
            return self.mk_eq_refl(fa);
        }
        let ht = self.m.infer(h)?;
        let Some((rho, f, g)) = self.match_eq(ht)? else { return err("mkCongrFun: equality expected") };
        let rho = self.whnf_d(rho)?;
        let E::Pi(n, _, alpha, beta) = self.m.st_ref().get(rho) else { return err("mkCongrFun: function equality expected") };
        let u = self.m.get_level(alpha)?;
        let ba = self.m.st().instantiate1(beta, a);
        let v = self.m.get_level(ba)?;
        let betal = self.m.st().lam(n, BI::Default, alpha, beta);
        Ok(self.mk_const_app("congrFun", &[u, v], &[alpha, betal, f, g, h, a]))
    }

    /// Lean's `Simp.mkCongrArg`.
    fn rewrite_congr_arg(&mut self, f: Expr, r: Rewrite) -> R<Rewrite> {
        let expr = self.m.st().app(f, r.expr);
        let proof = match r.proof {
            Some(h) => Some(self.mk_congr_arg_fi(f, h)?),
            None => None,
        };
        Ok(Rewrite { expr, proof })
    }

    /// Lean's `Simp.mkCongr`.
    fn rewrite_congr(&mut self, r1: Rewrite, r2: Rewrite) -> R<Rewrite> {
        let expr = self.m.st().app(r1.expr, r2.expr);
        let proof = match (r1.proof, r2.proof) {
            (None, None) => None,
            (Some(h), None) => Some(self.mk_congr_fun_fi(h, r2.expr)?),
            (None, Some(h)) => Some(self.mk_congr_arg_fi(r1.expr, h)?),
            (Some(h1), Some(h2)) => {
                let t1 = self.m.infer(h1)?;
                let t2 = self.m.infer(h2)?;
                let (Some((rho, f, g)), Some((alpha, a, b))) = (self.match_eq(t1)?, self.match_eq(t2)?) else { return err("mkCongr: equalities expected") };
                let rho = self.whnf_d(rho)?;
                let E::Pi(_, _, _, beta) = self.m.st_ref().get(rho) else { return err("mkCongr: function equality expected") };
                let beta = self.m.st().lower_loose(beta, 0, 1);
                let u = self.m.get_level(alpha)?;
                let v = self.m.get_level(beta)?;
                Some(self.mk_const_app("congr", &[u, v], &[alpha, beta, f, g, a, b, h1, h2]))
            }
        };
        Ok(Rewrite { expr, proof })
    }

    /// Lean's `Simp.Result.addLambdas`.
    fn rewrite_add_lambdas(&mut self, r: Rewrite, xs: &[Expr]) -> R<Rewrite> {
        if xs.is_empty() {
            return Ok(r);
        }
        let expr = self.m.mk_lambda(xs, r.expr)?;
        let proof = match r.proof {
            None => None,
            Some(h) => {
                let mut p = h;
                for &x in xs.iter().rev() {
                    let l = self.m.mk_lambda(&[x], p)?;
                    p = self.mk_funext_fi(l)?;
                }
                Some(p)
            }
        };
        Ok(Rewrite { expr, proof })
    }

    /// `funext h` for `h : ∀ x, f x = g x`.
    fn mk_funext_fi(&mut self, h: Expr) -> R<Expr> {
        let t = self.m.infer(h)?;
        self.scoped(|me| {
            let t = me.m.whnf_forall(t)?;
            let E::Pi(n, bi, alpha, body) = me.m.st_ref().get(t) else { return err("funext: function expected") };
            let x = me.m.push_local(n, alpha, None, bi, false);
            let body = me.m.st().instantiate1(body, x);
            let Some((beta, lhs, rhs)) = me.match_eq(body)? else { return err("funext: equality expected") };
            let u = me.m.get_level(alpha)?;
            let v = me.m.get_level(beta)?;
            let betal = me.m.mk_lambda(&[x], beta)?;
            let f = me.m.mk_lambda(&[x], lhs)?;
            let g = me.m.mk_lambda(&[x], rhs)?;
            let f = me.eta_fi(f);
            let g = me.eta_fi(g);
            Ok(me.mk_const_app("funext", &[u, v], &[alpha, betal, f, g, h]))
        })
    }

    /// Lean's `Expr.eta`.
    fn eta_fi(&mut self, e: Expr) -> Expr {
        let E::Lam(_, _, _, b) = self.m.st_ref().get(e) else { return e };
        let b2 = self.eta_fi(b);
        if let E::App(f, a) = self.m.st_ref().get(b2)
            && matches!(self.m.st_ref().get(a), E::BVar(0))
            && !self.m.st_ref().has_loose_bvar(f, 0)
        {
            return self.m.st().lower_loose(f, 0, 1);
        }
        if b2 == b { e } else {
            let E::Lam(n, bi, t, _) = self.m.st_ref().get(e) else { unreachable!() };
            self.m.st().lam(n, bi, t, b2)
        }
    }

    /// Lean's `inLastArg`.
    fn in_last_arg(&mut self, rw: &mut dyn FnMut(&mut Self, Expr) -> R<Rewrite>, goal: Expr) -> R<Rewrite> {
        match self.m.st_ref().get(goal) {
            E::App(f, a) => {
                let r = rw(self, a)?;
                self.rewrite_congr_arg(f, r)
            }
            _ => Ok(Rewrite { expr: goal, proof: None }),
        }
    }

    /// Lean's `inProdLambdaLastArg`.
    fn in_prod_lambda_last_arg(&mut self, rw: &mut dyn FnMut(&mut Self, Expr) -> R<Rewrite>, goal: Expr) -> R<Rewrite> {
        let (f, args) = self.m.st_ref().app_args(goal);
        if args.len() == 4 && self.m.st_ref().const_name(f) == Some(self.m.n("PProd.mk")) {
            let r1 = self.in_prod_lambda_last_arg(rw, args[2])?;
            let r2 = self.in_prod_lambda_last_arg(rw, args[3])?;
            let g = self.m.st().apps(f, &args[..2]);
            let r1 = self.rewrite_congr_arg(g, r1)?;
            return self.rewrite_congr(r1, r2);
        }
        self.scoped(|me| {
            let (xs, body) = me.lambda_telescope(goal);
            let r = me.in_last_arg(rw, body)?;
            me.rewrite_add_lambdas(r, &xs)
        })
    }

    /// Lean's `withRewrittenMotiveArg`: `k` builds a term of the goal with its last argument rewritten by `rw`.
    fn with_rewritten_motive_arg(
        &mut self,
        goal: Expr,
        rw: &mut dyn FnMut(&mut Self, Expr) -> R<Rewrite>,
        k: impl FnOnce(&mut Self, Expr) -> R<Expr>,
    ) -> R<Expr> {
        let r = self.in_last_arg(rw, goal)?;
        let e = k(self, r.expr)?;
        self.rewrite_mk_eq_mpr(goal, &r, e)
    }

    /// Lean's `rwLetWith`.
    fn rw_let_with(&mut self, h: Expr, e: Expr) -> R<Rewrite> {
        // `isDefEq` unfolds the `let`-bound `h` to its value (zeta-delta).
        let hv = match self.m.st_ref().get(h) {
            E::FVar(id) => self.m.fdecl(id).val.unwrap_or(h),
            _ => h,
        };
        if let E::Let(_, _, v, b, _) = self.m.st_ref().get(e)
            && self.m.is_def_eq(v, hv)?
        {
            let expr = self.m.st().instantiate1(b, h);
            return Ok(Rewrite { expr, proof: None });
        }
        Ok(Rewrite { expr: e, proof: None })
    }

    /// Lean's `rwFun`: an application of one of `names` unfolded by its unfolding equation.
    fn rw_fun(&mut self, names: &[Name], e: Expr) -> R<Rewrite> {
        let (f, xs) = self.m.st_ref().app_args(e);
        if let E::Const(c, us) = self.m.st_ref().get(f)
            && names.contains(&c)
        {
            let Some(thm) = self.unfold_eqn_for(c, true)? else { return Ok(Rewrite { expr: e, proof: None }) };
            let h = self.m.st().cnst_l(thm, us);
            let h = self.m.st().apps(h, &xs);
            let t = self.m.infer(h)?;
            let Some((_, _, rhs)) = self.match_eq(t)? else { return self.throw_msg(crate::md!["Not an equality: `", h, "`"]) };
            return Ok(Rewrite { expr: rhs, proof: Some(h) });
        }
        Ok(Rewrite { expr: e, proof: None })
    }

    /// Lean's `buildInductionBody`: a term of `goal` replicating the branching of `e` into its tail positions, each a
    /// case made by `build_induction_case`.
    #[allow(clippy::too_many_arguments)]
    fn build_induction_body(&mut self, st: &Cell, to_erase: &[Expr], to_clear: &[Expr], goal: Expr, old: Expr, new: Expr, rc: &RecCall, e: Expr) -> R<Expr> {
        let (f, args) = self.m.st_ref().app_args(e);
        let head = self.m.st_ref().const_name(f).map(|n| self.m.st_ref().names.display(n));
        match (head.as_deref(), args.len()) {
            (Some(h @ ("ite" | "dite")), 5) => {
                let dep = h == "dite";
                let (c, hc, t, fe) = (args[1], args[2], args[3], args[4]);
                let c2 = self.fold_and_collect(st, old, new, rc, c)?;
                let h2 = self.fold_and_collect(st, old, new, rc, hc)?;
                let not_c = self.mk_const_app("Not", &[], &[c2]);
                let mut branches = Vec::new();
                for (cond, b) in [(c2, t), (not_c, fe)] {
                    let br = self.scoped(|me| {
                        let hx = me.local_named("h", cond);
                        me.m_branch(st, |me| {
                            let b = if dep { me.instantiate_lambda(b, &[hx])? } else { b };
                            let b2 = me.with_rewritten_motive_arg(goal, &mut |me, x| me.rw_if_with(hx, x), |me, g2| {
                                me.build_induction_body(st, to_erase, to_clear, g2, old, new, rc, b)
                            })?;
                            me.m.mk_lambda(&[hx], b2)
                        })
                    })?;
                    branches.push(br);
                }
                let u = self.m.get_level(goal)?;
                return Ok(self.mk_const_app("dite", &[u], &[goal, c2, h2, branches[0], branches[1]]));
            }
            (Some("cond"), 4) => {
                let (c, t, fe) = (args[1], args[2], args[3]);
                let c2 = self.fold_and_collect(st, old, new, rc, c)?;
                let mut branches = Vec::new();
                for (lit, b) in [("Bool.true", t), ("Bool.false", fe)] {
                    let litv = self.mk_const_app(lit, &[], &[]);
                    let cond = self.mk_eq(c2, litv)?;
                    let br = self.scoped(|me| {
                        let hx = me.local_named("h", cond);
                        me.m_branch(st, |me| {
                            let b2 = me.with_rewritten_motive_arg(goal, &mut |me, x| me.rw_if_with(hx, x), |me, g2| {
                                me.build_induction_body(st, to_erase, to_clear, g2, old, new, rc, b)
                            })?;
                            me.m.mk_lambda(&[hx], b2)
                        })
                    })?;
                    branches.push(br);
                }
                let u = self.m.get_level(goal)?;
                return Ok(self.mk_const_app("Bool.dcond", &[u], &[goal, c2, branches[0], branches[1]]));
            }
            _ => {}
        }
        // Unreachable cases, as `by contradiction` proves them.
        if head.as_deref() == Some("False.elim") && args.len() > 1 {
            let u = self.m.get_level(goal)?;
            return Ok(self.mk_const_app("False.elim", &[u], &[goal, args[1]]));
        }
        if head.as_deref() == Some("absurd") && args.len() > 3 {
            let p = self.m.infer(args[2])?;
            let u = self.m.get_level(goal)?;
            return Ok(self.mk_const_app("absurd", &[u], &[p, goal, args[2], args[3]]));
        }
        // The `PProd.mk` of mutual structural recursion.
        let (gf, gargs) = self.m.st_ref().app_args(goal);
        let ghead = self.m.st_ref().const_name(gf).map(|n| self.m.st_ref().names.display(n));
        if ghead.as_deref() == Some("And") && gargs.len() == 2 {
            if head.as_deref() == Some("PProd.mk") && args.len() == 4 {
                let e1 = self.build_induction_body(st, to_erase, to_clear, gargs[0], old, new, rc, args[2])?;
                let e2 = self.build_induction_body(st, to_erase, to_clear, gargs[1], old, new, rc, args[3])?;
                return Ok(self.mk_const_app("And.intro", &[], &[gargs[0], gargs[1], e1, e2]));
            }
            return self.throw_msg(crate::md!["Goal is PProd, but expression is:", crate::meta::msg_data::MsgData::Indent(e)]);
        }
        if ghead.as_deref() == Some("True") && gargs.is_empty() {
            return Ok(self.mk_const_app("True.intro", &[], &[]));
        }
        if let Some(ma) = self.match_matcher_app(e, true) {
            let discr_fvars: Vec<Expr> = ma.discrs.iter().copied().filter(|&d| matches!(self.m.st_ref().get(d), E::FVar(_))).collect();
            if ma.remaining.len() == 1 && ma.remaining[0] == old {
                // A match refining the parameter, which `mkFix` made refine the induction hypothesis too.
                let id = self.m.fvar_id(new);
                let et = self.m.fdecl(id).ty;
                let motive_body = self.mk_arrow(et, goal)?;
                let (mask, abs) = self.mk_lambda_masked(&ma.discrs, motive_body)?;
                let ma2 = self.matcher_app_transform(
                    &ma,
                    true,
                    true,
                    &mut |me, p| me.fold_and_collect(st, old, new, rc, p),
                    &mut |me, xs, _| {
                        let ys: Vec<Expr> = xs.iter().zip(&mask).filter(|(_, m)| **m).map(|(x, _)| *x).collect();
                        Ok(me.m.st().beta(abs, &ys))
                    },
                    &mut |me, alt_idx, exp_alt_type, _, alt| {
                        me.m_branch(st, |me| {
                            me.scoped(|me| {
                                let (old2, alt) = me.lambda_telescope1(alt)?;
                                let (new2, goal2) = me.forall_bounded(exp_alt_type, 1)?;
                                let Some(&new2) = new2.first() else { return err("buildInductionBody: alternative type is not a function") };
                                let mut to_erase2 = to_erase.to_vec();
                                to_erase2.extend([old2, new2]);
                                let mut to_clear2 = to_clear.to_vec();
                                to_clear2.extend(discr_fvars.iter().copied());
                                let alt2 = me.with_rewritten_motive_arg(goal2, &mut |me, x| me.rw_matcher(alt_idx, x), |me, g3| {
                                    me.build_induction_body(st, &to_erase2, &to_clear2, g3, old2, new2, rc, alt)
                                })?;
                                me.m.mk_lambda(&[new2], alt2)
                            })
                        })
                    },
                    &mut |_, _| Ok(vec![new]),
                )?;
                return Ok(self.matcher_app_to_expr(&ma2));
            }
            if ma.remaining.is_empty() {
                // A match that does not refine the parameter, still split into cases.
                let (mask, abs) = self.mk_lambda_masked(&ma.discrs, goal)?;
                let ma2 = self.matcher_app_transform(
                    &ma,
                    true,
                    true,
                    &mut |me, p| me.fold_and_collect(st, old, new, rc, p),
                    &mut |me, xs, _| {
                        let ys: Vec<Expr> = xs.iter().zip(&mask).filter(|(_, m)| **m).map(|(x, _)| *x).collect();
                        Ok(me.m.st().beta(abs, &ys))
                    },
                    &mut |me, alt_idx, exp_alt_type, _, alt| {
                        me.m_branch(st, |me| {
                            me.with_rewritten_motive_arg(exp_alt_type, &mut |me, x| me.rw_matcher(alt_idx, x), |me, t2| {
                                me.build_induction_body(st, to_erase, to_clear, t2, old, new, rc, alt)
                            })
                        })
                    },
                    &mut |_, r| Ok(r.to_vec()),
                )?;
                return Ok(self.matcher_app_to_expr(&ma2));
            }
        }
        match self.m.st_ref().get(e) {
            E::MData(m, b) => {
                let r = self.with_rewritten_motive_arg(goal, &mut |me, x| Ok(Rewrite { expr: me.m.st().strip_mdata(x), proof: None }), |me, g2| {
                    me.build_induction_body(st, to_erase, to_clear, g2, old, new, rc, b)
                })?;
                return Ok(self.m.st().mdata(m, r));
            }
            E::Let(n, t, v, b, _) => {
                let t = self.fold_and_collect(st, old, new, rc, t)?;
                let v = self.fold_and_collect(st, old, new, rc, v)?;
                return self.scoped(|me| {
                    let x = me.m.push_local(n, t, Some(v), BI::Default, false);
                    me.m_branch(st, |me| {
                        let b = me.m.st().instantiate1(b, x);
                        let b2 = me.with_rewritten_motive_arg(goal, &mut |me, y| me.rw_let_with(x, y), |me, g2| {
                            me.build_induction_body(st, to_erase, to_clear, g2, old, new, rc, b)
                        })?;
                        me.let_close(x, b2, true)
                    })
                });
            }
            // The `PProd`ed bodies of mutual structural recursion.
            E::Lam(n, bi, t, b) if matches!(self.m.st_ref().get(goal), E::Pi(..)) => {
                let t = self.fold_and_collect(st, old, new, rc, t)?;
                return self.scoped(|me| {
                    let x = me.m.push_local(n, t, None, bi, false);
                    me.m_branch(st, |me| {
                        let g2 = me.instantiate_forall(goal, &[x])?;
                        let b = me.m.st().instantiate1(b, x);
                        let b2 = me.build_induction_body(st, to_erase, to_clear, g2, old, new, rc, b)?;
                        me.m.mk_lambda(&[x], b2)
                    })
                });
            }
            _ => {}
        }
        // Constant applications taking `old_ih` (the `_f` helpers of structural recursion), unfolded.
        if matches!(self.m.st_ref().get(f), E::Const(..))
            && args.contains(&old)
            && let Some(e2) = self.m.with_transparency(Transparency::All, |m| m.unfold_definition(e))?
        {
            return self.build_induction_body(st, to_erase, to_clear, goal, old, new, rc, e2);
        }
        self.build_induction_case(st, old, new, rc, to_erase, to_clear, goal, e)
    }

    /// The position of `x` in the local context of goal `g` (Lean's `LocalDecl.index`).
    fn ctx_index(&mut self, g: u32, x: u32) -> usize {
        let lctx = self.m.mdecl(g).lctx;
        self.m.ctx_fvars(lctx).iter().position(|&y| y == x).expect("the motive in the goal's context")
    }

    /// Lean's `cleanupAfter`: equations after the motive substituted, unused `let`s after it cleared; locals with
    /// macro scopes first.
    fn cleanup_after(&mut self, g: u32, motive: u32) -> R<u32> {
        let mut g = g;
        for first in [true, false] {
            while let Some(g2) = self.cleanup_after_step(g, motive, first)? {
                g = g2;
            }
        }
        Ok(g)
    }

    fn cleanup_after_step(&mut self, g: u32, motive: u32, first: bool) -> R<Option<u32>> {
        let idx = self.ctx_index(g, motive);
        let lctx = self.m.mdecl(g).lctx;
        let decls = self.m.ctx_fvars(lctx);
        for &x in &decls[idx + 1..] {
            let d = self.m.fdecl(x).clone();
            if first && !self.m.st_ref().names.has_macro_scopes(d.name) {
                continue;
            }
            if d.val.is_some() {
                self.m.set_lctx(lctx);
                if self.m.is_prop(d.ty)? {
                    let s = self.m.save();
                    match self.clear_value(g, x) {
                        Ok(g2) => return Ok(Some(g2)),
                        Err(_) => {
                            self.m.restore(s);
                            continue;
                        }
                    }
                }
                let s = self.m.save();
                match self.clear(g, x) {
                    Ok(g2) => return Ok(Some(g2)),
                    Err(_) => self.m.restore(s),
                }
            }
            let s = self.m.save();
            match self.subst_var(g, x) {
                Ok(g2) => {
                    let g3 = self.all_heq_to_eq(g2, motive)?;
                    return Ok(Some(g3));
                }
                Err(_) => self.m.restore(s),
            }
        }
        Ok(None)
    }

    /// `heqToEq` on every local after the motive.
    fn all_heq_to_eq(&mut self, g: u32, motive: u32) -> R<u32> {
        let idx = self.ctx_index(g, motive);
        let lctx = self.m.mdecl(g).lctx;
        let decls = self.m.ctx_fvars(lctx);
        let mut g = g;
        for &x in &decls[idx + 1..] {
            g = self.heq_to_eq(g, x)?.1;
        }
        Ok(g)
    }

    /// Lean's `MVarId.clearValue`: the `let` local `x` made a plain local (the locals after it reverted and
    /// introduced again).
    pub(in crate::elab) fn clear_value(&mut self, g: u32, x: u32) -> R<u32> {
        let target = self.goal_type(g);
        let lctx = self.m.lctx();
        let all = self.m.ctx_fvars(lctx);
        let from = all.iter().position(|&y| y == x).expect("the local in the goal's context");
        let d = self.m.fdecl(x).clone();
        let Some(v) = d.val else { return err("clear_value: not a local definition") };
        // The locals after `x` reverted as Lean's `revert` does: every `let` kept as a `let`, a `have` without its value.
        let mut body = target;
        for &y in all[from + 1..].iter().rev() {
            let yd = self.m.fdecl(y).clone();
            let b = self.m.st().abstract_fvars(body, &[y]);
            body = match yd.val {
                Some(yv) if !yd.nondep => self.m.st().mk(E::Let(yd.name, yd.ty, yv, b, false)),
                _ => self.m.st().pi(yd.name, yd.bi, yd.ty, b),
            };
        }
        let body = self.m.st().abstract_fvars(body, &[x]);
        let ty = self.m.st().pi(d.name, BI::Default, d.ty, body);
        let ty = self.m.instantiate_mvars(ty);
        let base = self.m.ctx_erase(lctx, &all[from..]);
        self.m.set_lctx(base);
        let ok = self.m.is_type_correct(ty);
        if !ok {
            self.m.set_lctx(lctx);
            return err("clear_value: the resulting context is not type correct");
        }
        let ng = self.m.new_mvar(ty, MKind::SyntheticOpaque);
        self.m.set_lctx(lctx);
        let mut args = vec![v];
        for &y in &all[from + 1..] {
            let yd = self.m.fdecl(y);
            if yd.val.is_none() || yd.nondep {
                args.push(self.m.st().fvar(y));
            }
        }
        let n = all.len() - from;
        let val = self.m.st().apps(ng, &args);
        self.m.assign(g, val);
        let ng = self.mvar_id(ng);
        let (_, g) = self.intro_n(ng, n, &[], false, true)?;
        Ok(g)
    }

    /// Lean's `abstractIndependentMVars`: each case goal cleaned up, the locals after the motive reverted, and the
    /// goals abstracted as the parameters `case1 …` of `e`.
    fn abstract_independent_mvars(&mut self, mvars: &[u32], motive: Expr, e: Expr) -> R<Expr> {
        let motive = self.m.fvar_id(motive);
        let saved = self.m.lctx();
        let mut goals = Vec::new();
        for &g in mvars {
            let g = self.cleanup_after(g, motive)?;
            let idx = self.ctx_index(g, motive);
            let lctx = self.m.mdecl(g).lctx;
            let after: Vec<u32> = self.m.ctx_fvars(lctx)[idx + 1..].to_vec();
            self.m.set_lctx(lctx);
            let (_, g) = self.revert(g, &after, false)?;
            goals.push(g);
        }
        self.m.set_lctx(saved);
        self.scoped(|me| {
            let mut xs = Vec::new();
            for (i, &g) in goals.iter().enumerate() {
                let t = me.m.mdecl(g).ty;
                let t = me.m.instantiate_mvars(t);
                xs.push(me.local_named(&format!("case{}", i + 1), t));
            }
            for (&g, &x) in goals.iter().zip(&xs) {
                me.m.assign(g, x);
            }
            let e = me.m.instantiate_mvars(e);
            me.m.mk_lambda(&xs, e)
        })
    }

    /// Lean's `elimTypeAnnotations`: `optParam`, `autoParam`, `outParam` and `semiOutParam` dropped.
    fn elim_type_annotations(&mut self, t: Expr) -> Expr {
        let names: Vec<Name> = ["optParam", "autoParam", "outParam", "semiOutParam"].iter().map(|s| self.m.n(s)).collect();
        self.m.st().replace(t, &mut |st, e, _| {
            let (f, args) = st.app_args(e);
            let c = st.const_name(f)?;
            let i = names.iter().position(|&n| n == c)?;
            match (i, args.len()) {
                (0 | 1, 2) | (2 | 3, 1) => Some(args[0]),
                _ => None,
            }
        })
    }

    /// The theorem `name : type := value` of a derived principle, its universe parameters those of `fn_lparams` it
    /// uses (in their order); returns the level mask.
    fn add_fun_ind_thm(&mut self, name: Name, fn_lparams: &[Name], value: Expr) -> R<Vec<bool>> {
        let t = self.m.infer(value)?;
        let t = self.m.instantiate_mvars(t);
        let t = self.elim_type_annotations(t);
        let t = self.m.let_to_have(t)?;
        let mut used = Vec::new();
        self.collect_lparams_pub(t, &mut used);
        let mask: Vec<bool> = fn_lparams.iter().map(|p| used.contains(p)).collect();
        let lparams: Vec<Name> = fn_lparams.iter().zip(&mask).filter(|(_, m)| **m).map(|(p, _)| *p).collect();
        let owner = self.m.st_ref().names.prefix(name);
        self.add_realized_const(owner, Const { name, lparams, ty: t, kind: Kind::Thm { value: value.into(), all: Block::Alone }, unsafe_: false })?;
        Ok(mask)
    }

    /// Register the correspondence of a realized principle: the module's `funIndInfoExt` entry when `exported`; a
    /// principle realized inside another's realization has it in that realization's environment branch alone, which
    /// keeps none of it (`MapDeclarationExtension`'s `replay?` takes the outer realization's constants' entries).
    fn set_fun_ind_info(&mut self, info: FunIndInfo, exported: bool) {
        let record = crate::record::Record::FunIndInfo { name: info.induct_name, fun_name: info.fun_name, level_mask: info.level_mask.clone(), params: info.params.iter().map(|p| p.to_string()).collect() };
        self.fun_ind_infos.insert(info.induct_name, info);
        if self.in_file && exported {
            self.m.add_entry(&record);
            self.effects.entries.push(record);
        }
    }

    /// A fresh local named `n`.
    fn local_named(&mut self, n: &str, ty: Expr) -> Expr {
        let n = self.m.n(n);
        self.local(n, ty)
    }

    /// The level parameters of `c` as levels.
    fn lparams_of(&mut self, c: &Const) -> Vec<Level> {
        c.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect()
    }

    /// Lean's `getFunInductName`, `getMutualInductName` and `getFunCasesName`.
    pub(in crate::elab) fn fun_ind_name(&mut self, f: Name, base: &str, unfolding: bool) -> Name {
        let s = if unfolding { format!("{base}_unfolding") } else { base.to_string() };
        self.m.st().names.str(f, &s)
    }

    /// Lean's `deriveUnaryInduction`: `name.induct` of a unary function by well-founded recursion. `nested`: its
    /// realization runs inside another's (`_unary.induct` inside `f.induct`'s), whose environment branch keeps its
    /// `funIndInfoExt` entry; the module exports none.
    fn derive_unary_induction(&mut self, unfolding: bool, name: Name, nested: bool) -> R<Name> {
        let induct = self.fun_ind_name(name, "induct", unfolding);
        if self.m.find(induct).is_some() {
            return Ok(induct);
        }
        let Some(info) = self.m.find(name).cloned() else { return err("deriveUnaryInduction: unknown constant") };
        let Some(value) = self.m.const_value(&info) else { return err("deriveUnaryInduction: not a definition") };
        let us = self.lparams_of(&info);
        let st = Cell::default();
        let (r, param_mask) = self.fun_ind_realization_value(|me| {
            let var_names: Vec<Name> = {
                let (xs, _) = me.m.forall_telescope(info.ty);
                xs.iter().map(|&x| me.m.fdecl(me.m.fvar_id(x)).name).collect()
            };
            // Partially applied `WellFounded.fix` eta-expanded so that the target is the last parameter.
            let value = me.scoped(|me| {
                let (params, body) = me.lambda_telescope(value);
                let (bf, bargs) = me.m.st_ref().app_args(body);
                let hd = me.m.st_ref().const_name(bf).map(|n| me.m.st_ref().names.display(n));
                if (hd.as_deref() == Some("WellFounded.fix") && bargs.len() == 5) || (hd.as_deref() == Some("WellFounded.Nat.fix") && bargs.len() == 4) {
                    let t = me.m.infer(body)?;
                    let (xs, _) = me.forall_bounded(t, 1)?;
                    if xs.len() != 1 {
                        return me.throw_msg(crate::md!["functional induction: Failed to eta-expand", MsgData::Indent(value)]);
                    }
                    let b = me.m.st().apps(body, &xs);
                    let mut ps = params;
                    ps.extend(xs);
                    me.m.mk_lambda(&ps, b)
                } else {
                    Ok(value)
                }
            })?;
            // `lambdaTelescope` with the binder names of the type (`MatcherApp.withUserNames`).
            let mut params: Vec<Expr> = Vec::new();
            let mut body = value;
            while let E::Lam(n, bi, d, b) = me.m.st_ref().get(body) {
                let d = me.m.st().instantiate_rev(d, &params);
                let n = var_names.get(params.len()).copied().unwrap_or(n);
                params.push(me.m.push_local(n, d, None, bi, false));
                body = b;
            }
            let fun_body = me.m.st().instantiate_rev(body, &params);
            let (fix, mut args) = me.m.st_ref().app_args(fun_body);
            let &[.., body, target] = args.as_slice() else {
                return me.throw_msg(crate::md!["functional induction: unexpected body ", fun_body]);
            };
            if params.last() != Some(&target) {
                return me.throw_msg(crate::md!["functional induction: expected the target as last parameter", MsgData::Indent(value)]);
            }
            let fixed = params[..params.len() - 1].to_vec();
            let motive_type = me.scoped(|me| {
                let prop = me.m.st().prop();
                if unfolding {
                    let rt = me.instantiate_forall(info.ty, &params)?;
                    let r = me.local_named("r", rt);
                    me.m.mk_forall(&[target, r], prop)
                } else {
                    me.m.mk_forall(&[target], prop)
                }
            })?;
            let motive = me.local_named("motive", motive_type);
            let fc = me.cnst(name, &us);
            let fn_ = me.m.st().apps(fc, &fixed);
            let rc = RecCall::Wf { motive, f: fn_ };
            let motive_arg = if unfolding {
                let call = me.m.st().apps(fc, &params);
                let a = me.m.st().apps(motive, &[target, call]);
                me.m.mk_lambda(&[target], a)?
            } else {
                motive
            };
            let wf_fix = me.m.n("WellFounded.fix");
            let nat_fix = me.m.n("WellFounded.Nat.fix");
            let (recursor, levels) = match (me.m.st_ref().get(fix), args.len()) {
                (E::Const(n, levels), 6) if n == wf_fix => (n, levels),
                (E::Const(n, levels), 5) if n == nat_fix => (n, levels),
                _ => {
                    let head = me.m.st_ref().const_name(fix);
                    let nat_fix_error = me.m.n("WellFounded.Nat.Fix");
                    if head == Some(wf_fix) || head == Some(nat_fix_error) {
                        return me.throw_msg(crate::md![
                            "Function ", MsgData::Name(name), " defined via WellFounded.fix with unexpected arity ",
                            args.len().to_string(), ":", MsgData::Indent(fun_body),
                        ]);
                    }
                    return me.throw_msg(crate::md![
                        "Function ", MsgData::Name(name), " not defined via WellFounded.fix:", MsgData::Indent(fun_body),
                    ]);
                }
            };
            let level = me.m.st_ref().lv.list_get(levels)[0];
            let e1 = me.cnst(recursor, &[level, Level(0)]);
            args[1] = motive_arg;
            let e1 = me.m.st().apps(e1, &args[..args.len() - 2]);
            let e1t = me.m.infer(e1)?;
            let e1t = me.m.whnf_forall(e1t)?;
            let E::Pi(_, _, dom, _) = me.m.st_ref().get(e1t) else { return err("functional induction: unexpected fix type") };
            let body2 = me.scoped(|me| {
                let (xs, goal) = me.m.forall_telescope(dom);
                if xs.len() != 2 {
                    return me.throw_msg(crate::md!["expected recursor argument to take 2 parameters, got ", MsgData::ExprArray(xs)]);
                }
                let (t0, gen_ih) = (xs[0], xs[1]);
                let b = me.instantiate_lambda(body, &[t0])?;
                me.scoped(|me| {
                    let (old, b) = me.lambda_telescope1(b)?;
                    let names = [name];
                    let b2 = me.with_rewritten_motive_arg(goal, &mut |me, x| me.rw_fun(&names, x), |me, g2| {
                        me.build_induction_body(&st, &[old, gen_ih], &[], g2, old, gen_ih, &rc, b)
                    })?;
                    if me.has_local(b2, old) {
                        return me.throw_msg(crate::md![
                            "Did not fully eliminate `", old, "` from induction principle body:", MsgData::Indent(b),
                        ]);
                    }
                    me.m.mk_lambda(&[t0, gen_ih], b2)
                })
            })?;
            let e2 = me.m.st().apps(e1, &[body2, target]);
            let e2 = me.m.mk_lambda(&[target], e2)?;
            let cases = std::mem::take(&mut st.borrow_mut().cases);
            let e2 = me.abstract_independent_mvars(&cases, motive, e2)?;
            let e2 = me.m.mk_lambda(&[motive], e2)?;
            let (mask, e2) = me.mk_lambda_masked(&fixed, e2)?;
            Ok((me.m.instantiate_mvars(e2), mask))
        })?;
        let level_mask = self.add_fun_ind_thm(induct, &info.lparams, r)?;
        let mut params: Vec<_> = param_mask.into_iter().map(|used| if used { "param" } else { "dropped" }).collect();
        params.push("target");
        self.set_fun_ind_info(FunIndInfo { fun_name: name, induct_name: induct, level_mask, params }, !nested);
        Ok(induct)
    }

    /// Lean's `deriveInduction`: `name.induct` (`_unfolding`), with `mutual_induct` for a mutual clique.
    pub(in crate::elab) fn derive_induction(&mut self, unfolding: bool, name: Name) -> R<Name> {
        self.prepend_error("Cannot derive functional induction principle (please report this issue)".into(), |me| {
            let Some(info) = me.rec_eqn_infos.get(&name).cloned() else {
                return me.throw_msg(crate::md!["constant `", MsgData::Name(name), "` is not structurally or well-founded recursive"]);
            };
            let induct = me.fun_ind_name(name, "induct", unfolding);
            // Each of Lean's realizations here (`unpackMutualInduction`, `deriveInductionStructural`,
            // `projectMutualInduct`) is for the clique's first function, whose realization context, enabled last
            // (`addPreDefAttributes`), sees the other functions' and the unary function's.
            let (RecEqnInfo::Structural { decl_names, .. } | RecEqnInfo::Wf { decl_names, .. }) = &*info;
            me.realize_const(decl_names[0], induct, |me| {
                me.in_definition_context(decl_names[0], induct, |me| me.derive_induction_realize(unfolding, &info))
            })?;
            Ok(induct)
        })
    }

    /// `f` in the environment of definition `owner`'s realizations of `key` (`enableRealizationsForConst`): Lean adds a
    /// definition whose body is not exposed, its recursive functions and their unary and non-recursive forms
    /// `withoutExporting`, so their principles derive from the bodies the module sees, not from the exported view in
    /// which those are axioms.
    fn in_definition_context<T>(&mut self, owner: Name, key: Name, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        if !self.realization_exporting(owner, key) || self.has_exposed_body(owner) {
            return f(self);
        }
        let saved = self.replace_exporting(false);
        let view = self.m.enter_view(false);
        let r = f(self);
        self.m.leave_view(view);
        self.set_exporting(saved);
        r
    }

    /// `deriveInduction`'s realization of the induction principle of the function with equation info `info`.
    fn derive_induction_realize(&mut self, unfolding: bool, info: &RecEqnInfo) -> R<()> {
        match info {
            RecEqnInfo::Wf { decl_names, non_rec, ap, .. } => {
                if decl_names.len() > 1 {
                    let mutual = self.unpack_mutual_induction(unfolding, info)?;
                    self.project_mutual_induct(unfolding, decl_names, mutual)?;
                } else if *non_rec == decl_names[0] {
                    self.derive_unary_induction(unfolding, *non_rec, false)?;
                } else {
                    let _ = ap;
                    self.unpack_mutual_induction(unfolding, info)?;
                }
            }
            RecEqnInfo::Structural { decl_names, .. } => {
                let mutual = self.derive_induction_structural(unfolding, info)?;
                if decl_names.len() > 1 {
                    self.project_mutual_induct(unfolding, decl_names, mutual)?;
                }
            }
        }
        Ok(())
    }

    /// Lean's `projectMutualInduct`: each function's `induct` as a projection of `mutual`.
    fn project_mutual_induct(&mut self, unfolding: bool, names: &[Name], mutual: Name) -> R<()> {
        let Some(ci) = self.m.find(mutual).cloned() else { return err("projectMutualInduct: no mutual induction principle") };
        let us = self.lparams_of(&ci);
        for (idx, &name) in names.iter().enumerate() {
            let induct = self.fun_ind_name(name, "induct", unfolding);
            if self.m.find(induct).is_some() {
                continue;
            }
            let value = self.scoped(|me| {
                let (xs, _) = me.m.forall_telescope(ci.ty);
                let c = me.cnst(mutual, &us);
                let v = me.m.st().apps(c, &xs);
                let v = me.pprod_proj_m(names.len(), idx, v)?;
                me.m.mk_lambda(&xs, v)
            })?;
            let t = self.m.infer(value)?;
            let t = self.m.let_to_have(t)?;
            // `realizeConst names[0]! inductName`: every projection is the first function's realization.
            self.add_realized_const(names[0], Const { name: induct, lparams: ci.lparams.clone(), ty: t, kind: Kind::Thm { value: value.into(), all: Block::Alone }, unsafe_: false })?;
        }
        Ok(())
    }

    /// Lean's `unpackMutualInduction`: the unary function's principle over packed arguments made n-ary and joint;
    /// `f.induct` for a single function, `f.mutual_induct` for a clique.
    fn unpack_mutual_induction(&mut self, unfolding: bool, info: &RecEqnInfo) -> R<Name> {
        let RecEqnInfo::Wf { decl_names, non_rec, .. } = info else { unreachable!() };
        let induct = if decl_names.len() > 1 { self.fun_ind_name(decl_names[0], "mutual_induct", unfolding) } else { self.fun_ind_name(decl_names[0], "induct", unfolding) };
        if self.m.find(induct).is_some() {
            return Ok(induct);
        }
        let unary = self.derive_unary_induction(unfolding, *non_rec, true)?;
        let failure = crate::md![
            "Cannot unpack functional cases principle ", MsgData::ConstName(unary), " (please report this issue)",
        ];
        self.prepend_error(failure, |me| me.unpack_unary_induction(induct, unary, unfolding, info))
    }

    fn unpack_unary_induction(&mut self, induct: Name, unary: Name, unfolding: bool, info: &RecEqnInfo) -> R<Name> {
        let RecEqnInfo::Wf { decl_names, ap, perms, .. } = info else { unreachable!() };
        let Some(ci) = self.m.find(unary).cloned() else { return err("unpackMutualInduction: no unary induction principle") };
        let us = self.lparams_of(&ci);
        let motive_pos = self.scoped(|me| {
            let (xs, concl) = me.m.forall_telescope(ci.ty);
            let (motive, targets) = me.m.st_ref().app_args(concl);
            let fv = |me: &Self, e: Expr| matches!(me.m.st_ref().get(e), E::FVar(_));
            if !(fv(me, motive) && targets.len() == if unfolding { 2 } else { 1 } && fv(me, targets[0])) {
                return me.throw_msg(crate::md!["conclusion `", concl, "` does not look like a packed motive application"]);
            }
            if xs.last() != Some(&targets[0]) {
                return me.throw_msg(crate::md!["packed target not last argument to `", MsgData::Name(unary), "`"]);
            }
            match xs.iter().position(|&x| x == motive) {
                Some(pos) => Ok(pos),
                None => me.throw_msg(crate::md!["could not find motive `", motive, "` in ", MsgData::ExprArray(xs)]),
            }
        })?;
        let value = self.scoped(|me| {
            let (params, ty) = me.forall_bounded(ci.ty, motive_pos)?;
            let c = me.cnst(unary, &us);
            let value = me.m.st().apps(c, &params);
            // `curryParam`: the unpacked motives as locals, combined into the packed one.
            let E::Pi(mn, _, packed_motive_type, _) = me.m.st_ref().get(ty) else { return err("curryParam: expected forall") };
            if !matches!(me.m.st_ref().get(packed_motive_type), E::Pi(..)) {
                return err("curryParam: unexpected packed motive, not a forall");
            }
            let tys = me.args_curry_type(ap, packed_motive_type)?;
            let mut motives = Vec::new();
            let base = me.m.st_ref().names.display(mn);
            for &t in &tys {
                let n = if ap.num_funcs() == 1 { base.clone() } else { format!("{base}{}", motives.len() + 1) };
                motives.push(me.local_named(&n, t));
            }
            let motive = me.args_uncurry_with_type(ap, packed_motive_type, &motives)?;
            let ty = me.instantiate_forall(ty, &[motive])?;
            let value = me.m.st().app(value, motive);
            let (xs, _) = me.m.forall_telescope(ty);
            let alts = &xs[..xs.len() - 1];
            let value = me.m.st().apps(value, alts);
            let value = me.args_curry(ap, value)?;
            let value = me.m.mk_lambda(alts, value)?;
            let value = me.m.mk_lambda(&motives, value)?;
            let value = me.m.mk_lambda(&params, value)?;
            me.clean_packed_args(info, value)
        })?;
        let t = self.m.infer(value)?;
        let t = self.elim_opt_param(t);
        let t = self.m.let_to_have(t)?;
        self.add_realized_const(decl_names[0], Const { name: induct, lparams: ci.lparams.clone(), ty: t, kind: Kind::Thm { value: value.into(), all: Block::Alone }, unsafe_: false })?;
        if decl_names.len() == 1 {
            let unary_info = self.fun_ind_infos.get(&unary).cloned().ok_or_else(|| crate::meta::Ex::error("unary induction principle has no argument metadata"))?;
            let mut j = 0;
            let params = perms.perms[0].iter().map(|p| {
                if p.is_some() {
                    let kind = unary_info.params[j];
                    j += 1;
                    kind
                } else {
                    "target"
                }
            }).collect();
            if j + 1 != unary_info.params.len() {
                return err("unary induction principle argument metadata has the wrong arity");
            }
            self.set_fun_ind_info(FunIndInfo { fun_name: decl_names[0], induct_name: induct, level_mask: unary_info.level_mask, params }, true);
        }
        Ok(induct)
    }

    /// Lean's `elimOptParam`.
    pub(in crate::elab) fn elim_opt_param(&mut self, t: Expr) -> Expr {
        let op = self.m.n("optParam");
        self.m.st().replace(t, &mut |st, e, _| {
            let (f, args) = st.app_args(e);
            (args.len() == 2 && st.const_name(f) == Some(op)).then(|| args[0])
        })
    }

    /// Lean's `cleanPackedArgs`: in the type of `value`, `PSigma`/`PSum` eliminations of constructors and
    /// applications of the unary function to packed arguments reduced; `value` with that type as a hint.
    fn clean_packed_args(&mut self, info: &RecEqnInfo, value: Expr) -> R<Expr> {
        let t = self.m.infer(value)?;
        let mut memo = rustc_hash::FxHashMap::default();
        let clean = self.clean_packed_visit(info, t, &mut memo)?;
        self.mk_expected_type_hint(value, clean)
    }

    fn clean_packed_visit(&mut self, info: &RecEqnInfo, e: Expr, memo: &mut rustc_hash::FxHashMap<Expr, Expr>) -> R<Expr> {
        if let Some(&r) = memo.get(&e) {
            return Ok(r);
        }
        let e2 = match self.m.st_ref().get(e) {
            E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(e);
                let f2 = if matches!(self.m.st_ref().get(f), E::Const(..)) { f } else { self.clean_packed_visit(info, f, memo)? };
                let mut args2 = Vec::new();
                for &a in &args {
                    args2.push(self.clean_packed_visit(info, a, memo)?);
                }
                self.m.st().apps(f2, &args2)
            }
            E::Lam(n, bi, t, b) | E::Pi(n, bi, t, b) => {
                let lam = matches!(self.m.st_ref().get(e), E::Lam(..));
                let t = self.clean_packed_visit(info, t, memo)?;
                self.scoped(|me| {
                    let x = me.m.push_local(n, t, None, bi, false);
                    let b = me.m.st().instantiate1(b, x);
                    let b = me.clean_packed_visit(info, b, memo)?;
                    if lam { me.m.mk_lambda(&[x], b) } else { me.m.mk_forall(&[x], b) }
                })?
            }
            E::Let(n, t, v, b, nd) => {
                let t = self.clean_packed_visit(info, t, memo)?;
                let v = self.clean_packed_visit(info, v, memo)?;
                self.scoped(|me| {
                    let x = me.m.push_local(n, t, Some(v), BI::Default, nd);
                    let b = me.m.st().instantiate1(b, x);
                    let b = me.clean_packed_visit(info, b, memo)?;
                    me.let_close(x, b, false)
                })?
            }
            E::MData(m, b) => {
                let b = self.clean_packed_visit(info, b, memo)?;
                self.m.st().mdata(m, b)
            }
            E::Proj(s, i, b) => {
                let b = self.clean_packed_visit(info, b, memo)?;
                self.m.st().mk(E::Proj(s, i, b))
            }
            _ => e,
        };
        let r = self.clean_packed_post(info, e2, memo)?;
        memo.insert(e, r);
        Ok(r)
    }

    fn clean_packed_post(&mut self, info: &RecEqnInfo, e: Expr, memo: &mut rustc_hash::FxHashMap<Expr, Expr>) -> R<Expr> {
        let hb = self.m.st().head_beta(e);
        if hb != e {
            return self.clean_packed_visit(info, hb, memo);
        }
        let RecEqnInfo::Wf { decl_names, non_rec, ap, perms } = info else { unreachable!() };
        let (f, args) = self.m.st_ref().app_args(e);
        let is = |me: &Self, x: Expr, n: &str, k: usize| me.m.st_ref().const_name(me.m.st_ref().app_fn(x)).is_some_and(|c| me.m.st_ref().names.display(c) == n) && me.m.st_ref().app_nargs(x) == k;
        let fname = self.m.st_ref().const_name(f).map(|c| self.m.st_ref().names.display(c));
        match fname.as_deref() {
            Some("PSigma.casesOn") if args.len() >= 5 && is(self, args[3], "PSigma.mk", 4) => {
                let (_, xy) = self.m.st_ref().app_args(args[3]);
                let k = self.m.st().beta(args[4], &[xy[2], xy[3]]);
                let r = self.m.st().beta(k, &args[5..]);
                return self.clean_packed_visit(info, r, memo);
            }
            Some(p @ ("PSigma.fst" | "PSigma.snd")) if args.len() >= 3 && is(self, args[2], "PSigma.mk", 4) => {
                let (_, xy) = self.m.st_ref().app_args(args[2]);
                let v = if p == "PSigma.fst" { xy[2] } else { xy[3] };
                let r = self.m.st().beta(v, &args[3..]);
                return self.clean_packed_visit(info, r, memo);
            }
            Some("PSum.casesOn") if args.len() >= 6 => {
                for (ctor, k) in [("PSum.inl", args[4]), ("PSum.inr", args[5])] {
                    if is(self, args[3], ctor, 3) {
                        let x = self.m.st_ref().app_arg(args[3], 2);
                        let r = self.m.st().beta(k, &[x]);
                        let r = self.m.st().beta(r, &args[6..]);
                        return self.clean_packed_visit(info, r, memo);
                    }
                }
            }
            _ => {}
        }
        if let E::Proj(_, crate::expr::ProjIndex::Small(i @ 0..=1), x) = self.m.st_ref().get(f)
            && is(self, x, "PSigma.mk", 4)
        {
            let (_, xy) = self.m.st_ref().app_args(x);
            let v = if i == 0 { xy[2] } else { xy[3] };
            let r = self.m.st().beta(v, &args);
            return self.clean_packed_visit(info, r, memo);
        }
        if let E::Const(c, us) = self.m.st_ref().get(f)
            && c == *non_rec
            && args.len() > perms.num_fixed
        {
            let xs = &args[..perms.num_fixed];
            let packed = args[perms.num_fixed];
            let extra = &args[perms.num_fixed + 1..];
            let Some((fidx, ys)) = self.args_unpack(ap, packed) else { return self.throw_msg(crate::md!["Unexpected packedArg:", crate::meta::msg_data::MsgData::Indent(packed)]) };
            let all = build_args(&perms.perms[fidx], xs, &ys);
            let g = self.m.st().cnst_l(decl_names[fidx], us);
            let r = self.m.st().apps(g, &all);
            return Ok(self.m.st().apps(r, extra));
        }
        Ok(e)
    }

    /// Lean's `deriveInductionStructural`: `f.induct` (`f.mutual_induct` for a clique) of structural recursion,
    /// following the `.brecOn` application of the definitions.
    fn derive_induction_structural(&mut self, unfolding: bool, info: &RecEqnInfo) -> R<Name> {
        let RecEqnInfo::Structural { decl_names: names, rec_arg_pos, perms } = info else { unreachable!() };
        let induct = if names.len() == 1 { self.fun_ind_name(names[0], "induct", unfolding) } else { self.fun_ind_name(names[0], "mutual_induct", unfolding) };
        if self.m.find(induct).is_some() {
            return Ok(induct);
        }
        let mut infos = Vec::new();
        for &n in names {
            let Some(c) = self.m.find(n).cloned() else { return err("deriveInductionStructural: unknown function") };
            if !c.has_value() {
                return err("deriveInductionStructural: not a definition");
            }
            infos.push(c);
        }
        let st = Cell::default();
        let (e, param_mask) = self.fun_ind_realization_value(|me| {
            let xs = me.fixed_forall_telescope(&perms.perms[0], infos[0].ty)?;
            let v0 = me.m.const_value(&infos[0]).unwrap();
            let body = me.fixed_instantiate_lambda(&perms.perms[0], v0, &xs)?;
            let body = me.eta_fi(body);
            let (ys, body) = me.lambda_telescope(body);
            let strip = |me: &Self, mut e: Expr| {
                while let E::Proj(s, _, x) = me.m.st_ref().get(e) {
                    let sn = me.m.st_ref().names.display(s);
                    if sn != "PProd" && sn != "And" {
                        break;
                    }
                    e = x;
                }
                e
            };
            let (f1, extra_args) = me.m.st_ref().app_args(body);
            let body1 = strip(me, f1);
            let (f, mut args) = me.m.st_ref().app_args(body1);
            args.extend(extra_args);
            let E::Const(brecon, bus) = me.m.st_ref().get(f) else {
                return err(format!("{}: unexpected body", me.m.st_ref().names.display(names[0])));
            };
            let last = me.m.st_ref().names.last_str(brecon).unwrap_or("").to_string();
            if !(last == "brecOn" || last.starts_with("brecOn_") || last == "binductionOn") {
                return err(format!("{}: expected .brecOn application", me.m.st_ref().names.display(names[0])));
            }
            let ind_name = me.m.st_ref().names.prefix(brecon);
            let Some(Const { kind: Kind::Induct { all, nnested, .. }, .. }) = me.m.find(ind_name).cloned() else { return err("deriveInductionStructural: not an inductive") };
            let rec_name = me.m.st().names.str(ind_name, "rec");
            let Some(Const { kind: Kind::Rec { nparams, nindices, nmotives, .. }, .. }) = me.m.find(rec_name).cloned() else { return err("deriveInductionStructural: no recursor") };
            let (np, nm, ni) = (nparams as usize, nmotives as usize, nindices as usize);
            if args.len() < np + nm + ni + 1 + nm {
                return err("insufficient arguments to .brecOn");
            }
            let brecon_args = args[..np].to_vec();
            let targets = args[np + nm..np + nm + ni + 1].to_vec();
            let minors = args[np + nm + ni + 1..np + nm + ni + 1 + nm].to_vec();
            let extras = args[np + nm + ni + 1 + nm..].to_vec();
            let fv = |me: &Self, e: &Expr| matches!(me.m.st_ref().get(*e), E::FVar(_));
            if !targets.iter().all(|t| fv(me, t)) {
                return err("the indices and major argument of the brecOn application are not variables");
            }
            if !extras.iter().all(|t| fv(me, t)) {
                return err("the extra arguments to the brecOn application are not variables");
            }
            let bus: Vec<Level> = me.m.st_ref().lv.list_get(bus).to_vec();
            if bus.is_empty() {
                return err("Too few universe parameters in .brecOn application");
            }
            let group = super::structural::IndGroupInst { all: all.clone(), num_nested: nnested as usize, levels: bus[1..].to_vec(), params: brecon_args.clone() };
            // The number of indices (and major) of each type former, from the recursor's motives.
            let mut rl = vec![Level(0)];
            rl.extend(group.levels.iter().copied());
            let rec_c = me.cnst(rec_name, &rl);
            let aux = me.m.st().apps(rec_c, &group.params);
            let motive_tys = me.infer_argument_types_n(nm, aux)?;
            let mut num_targetss = Vec::new();
            for &t in &motive_tys {
                let n = me.scoped(|me| Ok(me.m.forall_telescope_reducing(t)?.0.len()))?;
                num_targetss.push(n);
            }
            let mut rec_arg_infos = Vec::new();
            for (i, c) in infos.iter().enumerate() {
                let cv = me.m.const_value(c).unwrap();
                let value = me.fixed_instantiate_lambda(&perms.perms[i], cv, &xs)?;
                let ri = me.scoped(|me| {
                    let (ys2, _) = me.lambda_telescope(value);
                    let all_args = build_args(&perms.perms[i], &xs, &ys2);
                    me.rec_arg_info(c.name, &perms.perms[i], &all_args, rec_arg_pos[i])
                })?;
                let mut found = me.args_in_group(&group, &xs, value, &[ri])?;
                if found.len() != 1 {
                    return err("Structural.argsInGroup did not return a recArgInfo");
                }
                rec_arg_infos.push(found.pop().unwrap());
            }
            let num_type_formers = all.len() + nnested as usize;
            let positions: Vec<Vec<usize>> = (0..num_type_formers).map(|y| (0..rec_arg_infos.len()).filter(|&i| rec_arg_infos[i].ind_idx == y).collect()).collect();
            let brecon0 = |me: &mut Self| {
                let n = me.brecon_name(&group, 0);
                let mut l = vec![Level(0)];
                l.extend(group.levels.iter().copied());
                let c = me.cnst(n, &l);
                me.m.st().apps(c, &group.params)
            };
            let b0 = brecon0(me);
            let brec_motive_types = me.infer_argument_types_n(nm, b0)?;
            if brec_motive_types.len() != positions.len() {
                return err("deriveInductionStructural: positions do not match the motives");
            }
            // The varying parameters removed from the context.
            let ids: Vec<u32> = ys.iter().map(|&y| me.m.fvar_id(y)).collect();
            let lctx = me.m.lctx();
            let lctx = me.m.ctx_erase(lctx, &ids);
            me.m.set_lctx(lctx);
            let mut motive_types = Vec::new();
            for (i, c) in infos.iter().enumerate() {
                let ft = me.fixed_instantiate_forall(&perms.perms[i], c.ty, &xs)?;
                let t = me.scoped(|me| {
                    let (zs, rt) = me.forall_bounded(ft, perms.perms[i].len() - xs.len())?;
                    let prop = me.m.st().prop();
                    if unfolding {
                        let r = me.local_named("r", rt);
                        let mut zs = zs;
                        zs.push(r);
                        me.m.mk_forall(&zs, prop)
                    } else {
                        me.m.mk_forall(&zs, prop)
                    }
                })?;
                motive_types.push(t);
            }
            let mut arities = Vec::new();
            for &t in &motive_types {
                arities.push(me.scoped(|me| Ok(me.m.forall_telescope(t).0.len()))?);
            }
            let mut motives = Vec::new();
            for (i, &t) in motive_types.iter().enumerate() {
                let n = if infos.len() == 1 { "motive".to_string() } else { format!("motive_{}", i + 1) };
                motives.push(me.local_named(&n, t));
            }
            let fns: Vec<Expr> = infos
                .iter()
                .map(|c| {
                    let us = me.lparams_of(c);
                    me.cnst(c.name, &us)
                })
                .collect();
            let rc = RecCall::Structural { motives: motives.clone(), arities: arities.clone(), unfolding, fns: fns.clone(), perms: perms.perms.clone(), xs: xs.clone() };
            let dummy = me.m.st().sort(Level(0));
            let mut brec_motives = Vec::new();
            for (i, &motive) in motives.iter().enumerate() {
                let mt = me.m.infer(motive)?;
                let bm = me.scoped(|me| {
                    let (mut zs, _) = me.m.forall_telescope(mt);
                    if unfolding {
                        zs.pop();
                    }
                    let (im, rest) = super::structural::pick_indices_major(&rec_arg_infos[i], &zs, dummy);
                    let mut ma = me.m.st().apps(motive, &zs);
                    if unfolding {
                        let all_args = build_args(&perms.perms[i], &xs, &zs);
                        let call = me.m.st().apps(fns[i], &all_args);
                        ma = me.m.st().app(ma, call);
                    }
                    let b = me.m.mk_forall(&rest, ma)?;
                    me.m.mk_lambda(&im, b)
                })?;
                brec_motives.push(bm);
            }
            let mut packed = Vec::new();
            for (k, poss) in positions.iter().enumerate() {
                let es: Vec<Expr> = poss.iter().map(|&i| brec_motives[i]).collect();
                packed.push(me.pprod_pack_lambdas(brec_motive_types[k], &es)?);
            }
            let b0 = brecon0(me);
            let b0 = me.m.st().apps(b0, &packed);
            let b0 = me.m.st().apps(b0, &targets);
            let minor_types = me.infer_argument_types_n(nm, b0)?;
            let mut minors2 = Vec::new();
            for ((&minor, &goal), &nt) in minors.iter().zip(&minor_types).zip(&num_targetss) {
                let m2 = me.scoped(|me| {
                    let (zs, goal) = me.m.forall_telescope(goal);
                    if zs.len() < nt + 1 {
                        return err(".brecOn argument has too few parameters");
                    }
                    let tgts = zs[..nt].to_vec();
                    let gen_ih = zs[nt];
                    let extra = zs[nt + 1..].to_vec();
                    let b = me.instantiate_lambda(minor, &tgts)?;
                    me.scoped(|me| {
                        let (old, b) = me.lambda_telescope1(b)?;
                        let b = me.instantiate_lambda(b, &extra)?;
                        let r = me.in_prod_lambda_last_arg(&mut |me, x| me.rw_fun(names, x), goal)?;
                        let b2 = me.build_induction_body(&st, &[old, gen_ih], &[], r.expr, old, gen_ih, &rc, b)?;
                        let b2 = me.rewrite_mk_eq_mpr(goal, &r, b2)?;
                        if me.has_local(b2, old) {
                            return me.throw_msg(crate::md![
                                "Did not fully eliminate `", old, "` from induction principle body:", MsgData::Indent(b),
                            ]);
                        }
                        let b2 = me.m.mk_lambda(&extra, b2)?;
                        let mut tg = tgts.clone();
                        tg.push(gen_ih);
                        me.m.mk_lambda(&tg, b2)
                    })
                })?;
                minors2.push(m2);
            }
            // The transformed minors let-bound, then each function's `.brecOn` application.
            let e = me.scoped(|me| {
                let mut lets = Vec::new();
                for (i, (&t, &v)) in minor_types.iter().zip(&minors2).enumerate() {
                    let n = if minors2.len() == 1 { "minor".to_string() } else { format!("minor_{}", i + 1) };
                    let n = me.m.n(&n);
                    lets.push(me.m.push_local(n, t, Some(v), BI::Default, false));
                }
                let mut apps = Vec::new();
                for (idx, c) in infos.iter().enumerate() {
                    let cv = me.m.const_value(c).unwrap();
                    let v = me.fixed_instantiate_lambda(&perms.perms[idx], cv, &xs)?;
                    let arity = me.scoped(|me| Ok(me.lambda_telescope(v).0.len()))?;
                    let ft = me.fixed_instantiate_forall(&perms.perms[idx], c.ty, &xs)?;
                    let a = me.scoped(|me| {
                        let (zs, _) = me.forall_bounded(ft, arity)?;
                        let (im, rest) = super::structural::pick_indices_major(&rec_arg_infos[idx], &zs, dummy);
                        let ind_idx = positions.iter().position(|p| p.contains(&idx)).expect("invalid positions");
                        let pos = positions[ind_idx].clone();
                        let pack_idx = pos.iter().position(|&k| k == idx).unwrap();
                        let n = me.brecon_name(&group, ind_idx);
                        let mut l = vec![Level(0)];
                        l.extend(group.levels.iter().copied());
                        let c = me.cnst(n, &l);
                        let mut e = me.m.st().apps(c, &group.params);
                        e = me.m.st().apps(e, &packed);
                        e = me.m.st().apps(e, &im);
                        e = me.m.st().apps(e, &lets);
                        let e = me.pprod_proj_m(pos.len(), pack_idx, e)?;
                        let e = me.m.st().apps(e, &rest);
                        me.m.mk_lambda(&zs, e)
                    })?;
                    apps.push(a);
                }
                let mut e = me.pprod_mk(Level(0), &apps)?;
                for &x in lets.iter().rev() {
                    e = me.let_close(x, e, true)?;
                }
                Ok(e)
            })?;
            let cases = std::mem::take(&mut st.borrow_mut().cases);
            let e = me.abstract_independent_mvars(&cases, *motives.last().unwrap(), e)?;
            let e = me.m.mk_lambda(&motives, e)?;
            let (mask, e) = me.mk_lambda_masked(&xs, e)?;
            Ok((me.m.instantiate_mvars(e), mask))
        })?;
        let level_mask = self.add_fun_ind_thm(induct, &infos[0].lparams, e)?;
        if names.len() == 1 {
            let params = perms.perms[0].iter().map(|p| match p {
                Some(i) if param_mask[*i] => "param",
                Some(_) => "dropped",
                None => "target",
            }).collect();
            self.set_fun_ind_info(FunIndInfo { fun_name: names[0], induct_name: induct, level_mask, params }, true);
        }
        Ok(induct)
    }

    /// Lean's `refinedArguments`: the parameters of `fun xs => body` that are discriminants of a `match` in tail
    /// position, with the later parameters depending on them.
    fn refined_arguments(&mut self, e: Expr) -> R<Vec<bool>> {
        let mask = self.scoped(|me| {
            let (xs, body) = me.lambda_telescope(e);
            let mut mask = vec![false; xs.len()];
            me.refined_go(&xs, body, &mut mask);
            Ok(mask)
        })?;
        let rev = self.param_rev_deps(e);
        let mut out = mask.clone();
        for i in 0..mask.len() {
            if mask[i] {
                for &j in &rev[i] {
                    out[j] = true;
                }
            }
        }
        Ok(out)
    }

    fn refined_go(&mut self, xs: &[Expr], e: Expr, mask: &mut Vec<bool>) {
        let e = self.m.st().strip_mdata(e);
        match self.m.st_ref().get(e) {
            E::Lam(_, _, _, b) => return self.refined_go(xs, b, mask),
            E::Let(_, _, _, b, _) => return self.refined_go(xs, b, mask),
            _ => {}
        }
        let (f, args) = self.m.st_ref().app_args(e);
        let Some(c) = self.m.st_ref().const_name(f) else { return };
        if let Some(mi) = self.m.info().matchers.get(&c) {
            let first_discr = mi.num_params as usize + 1;
            let first_alt = first_discr + mi.num_discrs as usize;
            let arity = first_alt + mi.alt_num_params.len();
            for a in args.iter().take(first_alt.min(args.len())).skip(first_discr) {
                if let Some(i) = xs.iter().position(|x| x == a) {
                    mask[i] = true;
                }
            }
            let alts: Vec<Expr> = args.iter().take(arity.min(args.len())).skip(first_alt).copied().collect();
            for alt in alts {
                self.refined_go(xs, alt, mask);
            }
        }
        let name = self.m.st_ref().names.display(c);
        let range = match name.as_str() {
            "ite" | "dite" => 3..5,
            "cond" => 2..4,
            _ => return,
        };
        let sub: Vec<Expr> = args.iter().take(range.end.min(args.len())).skip(range.start).copied().collect();
        for a in sub {
            self.refined_go(xs, a, mask);
        }
    }

    /// Lean's `deriveCases`: `name.fun_cases` (`_unfolding`), splitting a goal along the branches of `name`'s
    /// unfolded body.
    pub(in crate::elab) fn derive_cases(&mut self, unfolding: bool, name: Name) -> R<Name> {
        let cases = self.fun_ind_name(name, "fun_cases", unfolding);
        if self.contains_on_branch(cases) {
            return Ok(cases);
        }
        self.prepend_error("Cannot derive functional cases principle (please report this issue)".into(), |me| {
            me.realize_const(name, cases, |me| {
                me.in_definition_context(name, cases, |me| {
                    if me.m.find(cases).is_none() {
                        me.derive_cases_core(unfolding, name, cases)?;
                    }
                    Ok(())
                })
            })?;
            Ok(cases)
        })
    }

    fn derive_cases_core(&mut self, unfolding: bool, name: Name, cases: Name) -> R<Name> {
        let Some(info) = self.m.find(name).cloned() else { return err("deriveCases: unknown constant") };
        let Some(eqn) = self.unfold_eqn_for(name, true)? else {
            return self.throw_msg(crate::md!["`", MsgData::Name(name), "` has neither an unfold theorem nor a value"]);
        };
        let eqt = self.m.find(eqn).unwrap().ty;
        let value = self.scoped(|me| {
            let (xs, body) = me.m.forall_telescope(eqt);
            let Some((_, _, rhs)) = me.match_eq(body)? else {
                return me.throw_msg(crate::md!["Type of `", MsgData::Name(eqn), "` not an equality:", MsgData::InlineExprTrailing(body)]);
            };
            me.m.mk_lambda(&xs, rhs)
        })?;
        let target_mask = self.refined_arguments(value)?;
        let us = self.lparams_of(&info);
        let st = Cell::default();
        let (e, param_mask) = self.fun_ind_realization_value(|me| {
            let (xs, _) = me.lambda_telescope(value);
            let params: Vec<Expr> = xs.iter().zip(&target_mask).filter(|(_, m)| !**m).map(|(x, _)| *x).collect();
            let targets: Vec<Expr> = xs.iter().zip(&target_mask).filter(|(_, m)| **m).map(|(x, _)| *x).collect();
            let motive_type = me.scoped(|me| {
                let prop = me.m.st().prop();
                if unfolding {
                    let rt = me.instantiate_forall(info.ty, &xs)?;
                    let r = me.local_named("r", rt);
                    let mut ts = targets.clone();
                    ts.push(r);
                    me.m.mk_forall(&ts, prop)
                } else {
                    me.m.mk_forall(&targets, prop)
                }
            })?;
            let ids: Vec<u32> = targets.iter().map(|&t| me.m.fvar_id(t)).collect();
            let lctx = me.m.lctx();
            let lctx = me.m.ctx_erase(lctx, &ids);
            me.m.set_lctx(lctx);
            let motive = me.local_named("motive", motive_type);
            let e = me.scoped(|me| {
                let (targets2, _) = me.forall_bounded(motive_type, targets.len())?;
                let (mut pi, mut ti) = (0, 0);
                let mut args = Vec::new();
                for &m in &target_mask {
                    if m {
                        args.push(targets2[ti]);
                        ti += 1;
                    } else {
                        args.push(params[pi]);
                        pi += 1;
                    }
                }
                let body = me.m.st().beta(value, &args);
                let mut goal = me.m.st().apps(motive, &targets2);
                if unfolding {
                    let c = me.cnst(name, &us);
                    let call = me.m.st().apps(c, &args);
                    goal = me.m.st().app(goal, call);
                }
                let names = [name];
                let e = me.with_rewritten_motive_arg(goal, &mut |me, x| me.rw_fun(&names, x), |me, g2| {
                    me.scoped(|me| {
                        let unit = me.mk_const_app("Unit", &[], &[]);
                        let fake = me.local_named("fakeIH", unit);
                        me.build_induction_body(&st, &[fake], &[], g2, fake, fake, &RecCall::None, body)
                    })
                })?;
                me.m.mk_lambda(&targets2, e)
            })?;
            let cs = std::mem::take(&mut st.borrow_mut().cases);
            let e = me.abstract_independent_mvars(&cs, motive, e)?;
            let e = me.m.mk_lambda(&[motive], e)?;
            let (mask, e) = me.mk_lambda_masked(&params, e)?;
            Ok((me.m.instantiate_mvars(e), mask))
        })?;
        let level_mask = self.add_fun_ind_thm(cases, &info.lparams, e)?;
        let mut j = 0;
        let params = target_mask.into_iter().map(|target| {
            if target { "target" } else {
                let used = param_mask[j];
                j += 1;
                if used { "param" } else { "dropped" }
            }
        }).collect();
        self.set_fun_ind_info(FunIndInfo { fun_name: name, induct_name: cases, level_mask, params }, true);
        Ok(cases)
    }
}

#[cfg(test)]
mod reserved_tests {
    use super::*;
    use crate::elab::eqn_proofs::Reserved;
    use crate::env::{Env, Hints, Store};
    use crate::meta::Meta;

    fn elab() -> Elab<Meta> {
        let mut st = Store::empty();
        let ty = st.prop();
        let consts = ["first", "second", "plain", "unsafe", "theorem"].into_iter().map(|s| {
            let name = st.names.of(s);
            let kind = if s == "theorem" { Kind::Thm { value: ty.into(), all: Block::Alone } } else { Kind::Def { value: ty, hints: Hints::Abbrev, all: Block::Alone, partial: false } };
            Const { name, lparams: vec![], ty, kind, unsafe_: s == "unsafe" }
        }).collect();
        let mut e = Elab::new(Meta::new(st, Env::from_consts(consts), Default::default()));
        let first = e.m.n("first");
        let second = e.m.n("second");
        let info = std::sync::Arc::new(RecEqnInfo::Structural {
            decl_names: vec![first, second], rec_arg_pos: vec![0, 0],
            perms: FixedParamPerms { num_fixed: 0, perms: vec![], rev_deps: vec![] },
        });
        e.rec_eqn_infos.insert(first, info.clone());
        e.rec_eqn_infos.insert(second, info);
        e
    }

    #[test]
    fn reserved_induction_requires_recursion_and_first_mutual_member() {
        let mut e = elab();
        for s in ["first.induct", "second.induct_unfolding", "first.mutual_induct", "first.mutual_induct_unfolding"] {
            let n = e.m.n(s);
            assert!(matches!(e.reserved_fun_ind_name(n), Some(Reserved::FunInd(..))), "{s}");
        }
        for s in ["second.mutual_induct", "second.mutual_induct_unfolding", "plain.induct", "first.induct_extra", "missing.induct"] {
            let n = e.m.n(s);
            assert!(e.reserved_fun_ind_name(n).is_none(), "{s}");
        }
    }

    #[test]
    fn reserved_cases_requires_a_safe_definition() {
        let mut e = elab();
        for s in ["plain.fun_cases", "first.fun_cases_unfolding"] {
            let n = e.m.n(s);
            assert!(matches!(e.reserved_fun_ind_name(n), Some(Reserved::FunCases(..))), "{s}");
        }
        for s in ["unsafe.fun_cases", "theorem.fun_cases", "missing.fun_cases", "plain.fun_cases_extra"] {
            let n = e.m.n(s);
            assert!(e.reserved_fun_ind_name(n).is_none(), "{s}");
        }
    }

    #[test]
    fn reserved_match_congruence_uses_the_original_matcher_parent() {
        let mut e = elab();
        let matcher = e.m.n("first.match_1");
        let private = e.mk_private_name(matcher);
        let info = crate::info::MatcherInfo {
            num_params: 0, num_discrs: 1, alt_infos: vec![], alt_num_params: vec![],
            uelim_pos: None, discr_hnames: vec![None], overlaps: vec![],
        };
        e.m.info.matchers.insert(matcher, info.clone());
        for s in ["congr_eq_1", "congr_eq_0", "congr_eq_01"] {
            let n = e.m.st.names.str(matcher, s);
            assert!(matches!(e.reserved_name(n), Some(Reserved::MatchCongrEq(m)) if m == matcher));
        }
        let n = e.m.st.names.str(private, "congr_eq_1");
        assert!(e.reserved_name(n).is_none());
        e.m.info.matchers.insert(private, info);
        assert!(matches!(e.reserved_name(n), Some(Reserved::MatchCongrEq(m)) if m == private));
        for s in ["congr_eq_", "congr_eq_-1", "congr_eq_1x"] {
            let n = e.m.st.names.str(matcher, s);
            assert!(e.reserved_name(n).is_none());
        }
    }
}
