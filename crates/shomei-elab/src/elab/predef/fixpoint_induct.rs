//! Lean's `PartialFixpoint.Induction`: the (co)induction principle of predicates defined by `inductive_fixpoint`
//! (`f.induct`) or `coinductive_fixpoint` (`f.coinduct`), and of a clique of them (`f.mutual_induct`), from Park
//! induction (`lfp_le_of_le_monotone`); the fixpoint induction principle of functions defined by `partial_fixpoint`
//! (`f.fixpoint_induct`, `f.mutual_fixpoint_induct`), from `fix_induct` with admissible motives.
use super::partial_fixpoint::{EqnInfo, FixpointType};
use super::super::Elab;
use crate::core::Core;
use crate::env::{Const, Block, Kind};
use crate::expr::{BI, E, Expr};
use crate::level::LevelStore;
use crate::meta::{R, err};
use crate::name::Name;

impl<C: Core> Elab<C> {
    /// Lean's `isInductName`: `f.coinduct` and `f.strong_coinduct` of a `coinductive_fixpoint`, `f.induct` and
    /// `f.strong_induct` of an `inductive_fixpoint`, `f.mutual_induct` and `f.strong_mutual_induct` of the first
    /// function of a clique of them; `f.fixpoint_induct` of a clique of `partial_fixpoint`s, `f.mutual_fixpoint_induct`
    /// of its first function. The name's function, whether the principle is the clique's, and whether it is strong.
    pub(in crate::elab) fn reserved_fixpoint_induct_name(&mut self, name: Name) -> Option<(Name, bool, bool)> {
        let names = &self.m.st_ref().names;
        let s = names.last_str(name)?.to_string();
        if !matches!(s.as_str(), "coinduct" | "strong_coinduct" | "induct" | "strong_induct" | "mutual_induct" | "strong_mutual_induct"
            | "fixpoint_induct" | "mutual_fixpoint_induct") {
            return None;
        }
        let p = names.prefix(name);
        let info = self.pf_eqn_info(p)?;
        let s = s.as_str();
        let idx = info.decl_names.iter().position(|&d| d == p)?;
        let strong = s.starts_with("strong_");
        let mutual = s.ends_with("mutual_induct") || s.ends_with("mutual_fixpoint_induct");
        let ok = match s {
            "coinduct" | "strong_coinduct" => info.types[idx] == FixpointType::Coinductive,
            "induct" | "strong_induct" => info.types[idx] == FixpointType::Inductive,
            "mutual_induct" | "strong_mutual_induct" => info.decl_names[0] == p && info.decl_names.len() > 1 && info.types.iter().all(|&t| t != FixpointType::Partial),
            "fixpoint_induct" => info.types.iter().all(|&t| t == FixpointType::Partial),
            _ => info.decl_names[0] == p && info.decl_names.len() > 1 && info.types.iter().all(|&t| t == FixpointType::Partial),
        };
        ok.then_some((p, mutual, strong))
    }

    /// Lean's `isPartialCorrectnessName`: the first member of an Option-valued fixpoint clique.
    pub(in crate::elab) fn reserved_partial_correctness_name(&mut self, name: Name) -> Option<(Name, bool)> {
        let names = &self.m.st_ref().names;
        let mutual = match names.last_str(name)? {
            "partial_correctness" => false,
            "mutual_partial_correctness" => true,
            _ => return None,
        };
        let parent = names.prefix(name);
        let info = self.pf_eqn_info(parent)?;
        if info.decl_names.first() != Some(&parent) || mutual && info.decl_names.len() < 2 {
            return None;
        }
        let mut value = self.m.find(info.non_rec).and_then(|c| self.m.const_value(c))?;
        while let E::Lam(_, _, _, body) = self.m.st_ref().get(value) {
            value = body;
        }
        let fix = self.m.n("Lean.Order.fix");
        let (head, args) = self.m.st_ref().app_args(value);
        let [_, inst, _, _] = args[..] else { return None };
        if self.m.st_ref().const_name(head) != Some(fix) {
            return None;
        }
        let pi = self.m.n("Lean.Order.instCCPOPi");
        let option = self.m.n("Lean.Order.instCCPOOption");
        for mut inst in self.ccpo_prod_projs(info.decl_names.len(), inst).ok()? {
            loop {
                let (head, args) = self.m.st_ref().app_args(inst);
                let head = self.m.st_ref().const_name(head);
                if head == Some(pi) && args.len() == 3 {
                    let E::Lam(_, _, _, body) = self.m.st_ref().get(args[2]) else { return None };
                    inst = body;
                } else if head == Some(option) && args.len() == 1 {
                    break;
                } else {
                    return None;
                }
            }
        }
        Some((parent, mutual))
    }

    /// Specialize fixpoint induction to motives that hold whenever a computation returns `some r`.
    pub(in crate::elab) fn derive_partial_correctness(&mut self, name: Name, theorem: Name, mutual: bool) -> R<()> {
        self.realize_const(name, theorem, |me| {
            let suffix = if mutual { "mutual_fixpoint_induct" } else { "fixpoint_induct" };
            let induct = me.m.st().names.str(name, suffix);
            if me.m.find(induct).is_none() {
                me.derive_fixpoint_induction(name, mutual, false)?;
            }
            let prefix = "Cannot derive partial correctness theorem (please report this issue)";
            me.prepend_error(prefix.into(), |me| {
                let ctx = me.m.lctx();
                let result = me.partial_correctness_decl(name, theorem, induct);
                me.m.set_lctx(ctx);
                me.add_realized_const(name, result?)
            })
        })
    }

    fn partial_correctness_decl(&mut self, name: Name, theorem: Name, induct: Name) -> R<Const> {
        let Some(info) = self.pf_eqn_info(name) else {
            return err(format!("{} is not defined by partial_fixpoint", self.m.st_ref().names.display(name)));
        };
        let mut infos = Vec::with_capacity(info.decl_names.len());
        for &d in &info.decl_names {
            match self.m.find(d) {
                Some(c @ Const { kind: Kind::Def { .. }, .. }) => infos.push(c.clone()),
                _ => return err(format!("{} is not a definition", self.m.st_ref().names.display(d))),
            }
        }
        let xs = self.fixed_forall_telescope(&info.perms.perms[0], infos[0].ty)?;
        let option = self.m.n("Option");
        let mut types = Vec::with_capacity(infos.len());
        let mut motives = Vec::with_capacity(infos.len());
        for (i, defn) in infos.iter().enumerate() {
            let ty = self.fixed_instantiate_forall(&info.perms.perms[i], defn.ty, &xs)?;
            types.push(ty);
            let ctx = self.m.lctx();
            let (mut ys, result_ty) = self.m.forall_telescope_reducing(ty)?;
            let result_ty = self.m.whnf(result_ty)?;
            let (head, args) = self.m.st_ref().app_args(result_ty);
            let [result] = args[..] else { return self.throw_msg(crate::md!["Expected `Option`, got:", crate::meta::msg_data::MsgData::Indent(result_ty)]) };
            if self.m.st_ref().const_name(head) != Some(option) {
                return self.throw_msg(crate::md!["Expected `Option`, got:", crate::meta::msg_data::MsgData::Indent(result_ty)]);
            }
            let r = self.macro_scoped("r");
            ys.push(self.m.push_local(r, result, None, BI::Default, false));
            let prop = self.m.st().prop();
            let motive_ty = self.m.mk_forall(&ys, prop);
            self.m.set_lctx(ctx);
            let n = self.number_name(infos.len(), i, "motive");
            motives.push(self.m.push_local(n, motive_ty?, None, BI::Default, false));
        }
        let mut args: Vec<_> = xs.iter().copied().map(Some).collect();
        for (&motive, ty) in motives.iter().zip(types) {
            let ctx = self.m.lctx();
            let n = self.macro_scoped("f");
            let f = self.m.push_local(n, ty, None, BI::Default, false);
            let motive_ty = self.m.infer(motive)?;
            let (ysr, _) = self.m.forall_telescope(motive_ty);
            let (&r, ys) = ysr.split_last().expect("a motive's result");
            let applied = self.m.st().apps(f, ys);
            let some = self.mk_app_m("Option.some", &[r])?;
            let eq = self.mk_eq(applied, some)?;
            let prop = self.m.st().apps(motive, &ysr);
            let body = self.mk_arrow(eq, prop)?;
            let body = self.m.mk_forall(&ysr, body)?;
            args.push(Some(self.m.mk_lambda(&[f], body)?));
            self.m.set_lctx(ctx);
        }
        let mut value = self.app_opt_m_of(induct, &args)?;
        for &motive in &motives {
            let adm = self.option_admissible(motive)?;
            value = self.m.st().app(value, adm);
        }
        let value = self.m.mk_lambda(&motives, value)?;
        let ids: Vec<_> = xs.iter().map(|&x| self.m.fvar_id(x)).collect();
        let value = self.m.mk_binding(true, &ids, value, true)?;
        let value = self.m.instantiate_mvars(value);
        let ty = self.m.infer(value)?;
        let ty = self.elim_opt_param(ty);
        let ty = self.beta_reduce(ty);
        let mut used = Vec::new();
        self.collect_lparams_pub(ty, &mut used);
        let lparams = infos[0].lparams.iter().copied().filter(|p| used.contains(p)).collect();
        Ok(Const { name: theorem, lparams, ty, kind: Kind::Thm { value: value.into(), all: Block::Alone }, unsafe_: false })
    }

    /// Pointwise admissibility of the implication from an Option computation's successful result.
    fn option_admissible(&mut self, motive: Expr) -> R<Expr> {
        let ctx = self.m.lctx();
        let result = (|| {
            let ty = self.m.infer(motive)?;
            let (ysr, _) = self.m.forall_telescope(ty);
            let (&r, ys) = ysr.split_last().expect("a motive's result");
            let prop = self.m.st().apps(motive, &ysr);
            let adm = self.mk_app_m("Lean.Order.Option.admissible_eq_some", &[prop, r])?;
            let adm = self.m.mk_lambda(&[r], adm)?;
            let mut adm = self.app_opt_m("Lean.Order.admissible_pi", &[None, None, None, None, Some(adm)])?;
            for &y in ys.iter().rev() {
                adm = self.m.mk_lambda(&[y], adm)?;
                adm = self.app_opt_m("Lean.Order.admissible_pi_apply", &[None, None, None, None, Some(adm)])?;
            }
            Ok(adm)
        })();
        self.m.set_lctx(ctx);
        result
    }

    /// Lean's `deriveInduction`.
    pub(in crate::elab) fn derive_fixpoint_induction(&mut self, name: Name, mutual: bool, strong: bool) -> R<()> {
        let Some(info) = self.pf_eqn_info(name) else {
            return err(format!("{} is not defined by partial_fixpoint, inductive_fixpoint, nor coinductive_fixpoint", self.m.st_ref().names.display(name)));
        };
        let idx = info.decl_names.iter().position(|&d| d == name).expect("a clique function");
        // `getInductionPrinciplePostfix`.
        let suffix = match (info.types[idx], mutual, strong) {
            (FixpointType::Partial, _, true) => return err("There is no strong induction principle for functions defined by partial_fixpoint"),
            (FixpointType::Partial, true, false) => "mutual_fixpoint_induct",
            (_, true, false) => "mutual_induct",
            (_, true, true) => "strong_mutual_induct",
            (FixpointType::Coinductive, false, false) => "coinduct",
            (FixpointType::Inductive, false, false) => "induct",
            (FixpointType::Coinductive, false, true) => "strong_coinduct",
            (FixpointType::Inductive, false, true) => "strong_induct",
            (FixpointType::Partial, false, false) => "fixpoint_induct",
        };
        let induct = self.m.st().names.str(name, suffix);
        self.realize_const(name, induct, |me| {
            let prefix = "Cannot derive fixpoint induction principle (please report this issue)";
            me.prepend_error(prefix.into(), |me| me.fixpoint_induction(&info, idx, induct, mutual, strong))
        })
    }

    fn fixpoint_induction(&mut self, info: &EqnInfo, idx: usize, induct: Name, mutual: bool, strong: bool) -> R<()> {
        let n = info.decl_names.len();
        let mut infos = Vec::with_capacity(n);
        for &d in &info.decl_names {
            match self.m.find(d) {
                Some(c @ Const { kind: Kind::Def { .. }, .. }) => infos.push(c.clone()),
                _ => return err(format!("{} is not a definition", self.m.st_ref().names.display(d))),
            }
        }
        let saved = self.m.lctx();
        let lattice = info.types.iter().all(|&t| t != FixpointType::Partial);
        let r = if strong && !lattice {
            err("strong induction principles are only supported for inductive_fixpoint and coinductive_fixpoint")
        } else if lattice {
            self.fixpoint_induction_value(info, idx, &infos, mutual, strong)
        } else {
            self.fix_induction_value(info, idx, &infos, mutual)
        };
        self.m.set_lctx(saved);
        let value = r?;
        let ty = self.m.infer(value)?;
        let ty = self.elim_opt_param(ty);
        let mut used = Vec::new();
        self.collect_lparams_pub(ty, &mut used);
        let lparams: Vec<Name> = infos[0].lparams.iter().copied().filter(|p| used.contains(p)).collect();
        self.add_realized_const(info.decl_names[idx], Const { name: induct, lparams, ty, kind: Kind::Thm { value: value.into(), all: Block::Alone }, unsafe_: false })
    }

    /// The principle's value: Park induction on the packed fixpoint, its premise and conclusion unfolded into
    /// quantified implications per predicate.
    fn fixpoint_induction_value(&mut self, info: &EqnInfo, idx: usize, infos: &[Const], mutual: bool, strong: bool) -> R<Expr> {
        let n = infos.len();
        let xs = self.fixed_forall_telescope(&info.perms.perms[0], infos[0].ty)?;
        let v0 = self.m.const_value(&infos[0]).expect("a definition");
        let body = self.fixed_instantiate_lambda(&info.perms.perms[0], v0, &xs)?;
        let body = self.eta_expr(body);
        let body = self.strip_pprod_projs(body);
        let lfp = self.m.n("Lean.Order.lfp_monotone");
        let Some(fix) = self.whnf_until_head(body, lfp)? else {
            return self.throw_msg(crate::md!["Unexpected function body ", body, ", could not whnfUntil lfp_monotone"]);
        };
        let (_, fargs) = self.m.st_ref().app_args(fix);
        let [alpha, inst, f, hmono] = fargs[..] else {
            return self.throw_msg(crate::md!["Unexpected function body ", body, ", not an application of lfp_monotone"]);
        };
        let finsts = self.folded_definitions(info, infos, &xs)?;
        let one = self.m.st().lv.succ(LevelStore::ZERO);
        let packed_conclusion = self.pprod_mk(one, &finsts)?;
        let pred_types = self.pprod_unpack(alpha, n);
        let mut preds = Vec::with_capacity(n);
        for (i, &t) in pred_types.iter().enumerate() {
            let nm = self.number_name(n, i, "pred");
            preds.push(self.m.push_local(nm, t, None, BI::Default, false));
        }
        let pred = self.pprod_mk(LevelStore::ZERO, &preds)?;
        if strong {
            return self.strong_induction_value(info, idx, &xs, &finsts, packed_conclusion, &pred_types, &preds, pred, [alpha, inst, f, hmono], mutual);
        }
        let e = self.app_opt_m("Lean.Order.lfp_le_of_le_monotone", &[Some(alpha), Some(inst), Some(f), Some(hmono)])?;
        // The type, its conclusion about the clique's functions.
        let et = self.m.infer(e)?;
        let saved = self.m.lctx();
        let et = (|| {
            let (args, b) = self.m.forall_telescope(et);
            let (h, rargs) = self.m.st_ref().app_args(b);
            let rel = self.m.n("Lean.Order.PartialOrder.rel");
            let [a, pord, _, p] = rargs[..] else { return self.throw_msg(crate::md!["Unexpected function type ", b, ", not an application of PartialOrder.rel"]) };
            if self.m.st_ref().const_name(h) != Some(rel) {
                return self.throw_msg(crate::md!["Unexpected function type ", b, ", not an application of PartialOrder.rel"]);
            }
            let new_body = self.app_opt_m("Lean.Order.PartialOrder.rel", &[Some(a), Some(pord), Some(packed_conclusion), Some(p)])?;
            let unfolded = self.unfold_pred_rel_mutual(info, new_body, false)?;
            let unfolded: Vec<Expr> = unfolded.into_iter().map(|u| self.beta_reduce(u)).collect();
            let new_body = self.pprod_pack(LevelStore::ZERO, &unfolded)?;
            self.m.mk_forall(&args, new_body)
        })();
        self.m.set_lctx(saved);
        let et = et?;
        let e = self.fixpoint_type_hint(e, et)?;
        // The premises of the principle.
        let saved = self.m.lctx();
        let motives = (|| {
            let (args, _) = self.m.forall_telescope(et);
            let premise = self.m.infer(args[1])?;
            let ms = self.unfold_pred_rel_mutual(info, premise, true)?;
            ms.into_iter().map(|m| self.m.mk_forall(&args[..1], m)).collect::<R<Vec<_>>>()
        })();
        self.m.set_lctx(saved);
        let mut hyps = Vec::with_capacity(n);
        for (i, m) in motives?.into_iter().enumerate() {
            let m = self.instantiate_forall(m, &[pred])?;
            let m = self.reduce_pprod_projs(m);
            let nm = self.number_name(n, i, "hyp");
            hyps.push(self.m.push_local(nm, m, None, BI::Default, false));
        }
        let e = self.m.st().app(e, pred);
        let et = self.m.infer(e)?;
        let et = self.reduce_pprod_projs(et);
        let e = self.fixpoint_type_hint(e, et)?;
        let packed = self.pprod_mk(LevelStore::ZERO, &hyps)?;
        let mut e = self.m.st().app(e, packed);
        if !mutual {
            e = self.pprod_proj_m(n, idx, e)?;
        }
        let e = self.m.mk_lambda(&hyps, e)?;
        let e = self.m.mk_lambda(&preds, e)?;
        let ids: Vec<u32> = xs.iter().map(|&x| self.m.fvar_id(x)).collect();
        let e = self.m.mk_binding(true, &ids, e, true)?;
        Ok(self.m.instantiate_mvars(e))
    }

    /// The strong principle's value: Park induction against the pointwise meet `w` of the candidate predicates and the
    /// defined ones (`predᵢ xs ∨ fᵢ xs` for a coinductive component, `∧` for an inductive one,
    /// `lfp_le_of_le_meet_monotone`), its premise unfolded into the hypotheses and its conclusion about the clique's
    /// functions.
    #[allow(clippy::too_many_arguments)]
    fn strong_induction_value(
        &mut self, info: &EqnInfo, idx: usize, xs: &[Expr], finsts: &[Expr], packed_conclusion: Expr, pred_types: &[Expr],
        preds: &[Expr], pred: Expr, [alpha, inst, f, hmono]: [Expr; 4], mutual: bool,
    ) -> R<Expr> {
        let n = preds.len();
        let mut w_comps = Vec::with_capacity(n);
        for i in 0..n {
            let saved = self.m.lctx();
            let (ts, _) = self.m.forall_telescope_reducing(pred_types[i])?;
            let conn = if info.types[i] == FixpointType::Coinductive { "Or" } else { "And" };
            let a = self.m.st().apps(preds[i], &ts);
            let b = self.m.st().beta(finsts[i], &ts);
            let body = self.mk_const_app(conn, &[], &[a, b]);
            let w = self.m.mk_lambda(&ts, body);
            self.m.set_lctx(saved);
            w_comps.push(w?);
        }
        let w_packed = self.pprod_mk(LevelStore::ZERO, &w_comps)?;
        let hw = self.is_meet_proof(info, pred_types, preds, &w_comps, finsts)?;
        // `hw`'s type has the folded predicates where the lemma's has the `lfp_monotone` application: equal only to
        // the kernel, so `hw` is applied unchecked.
        let e = self.app_opt_m("Lean.Order.lfp_le_of_le_meet_monotone", &[Some(alpha), Some(inst), Some(f), Some(hmono), Some(pred), Some(w_packed)])?;
        let e = self.m.st().app(e, hw);
        // `F w ⊑ pred → lfp F hmono ⊑ pred`: the premise unfolded into per-predicate implications.
        let et = self.m.infer(e)?;
        let E::Pi(_, _, premise, _) = self.m.st_ref().get(et) else {
            return err("Unexpected type of strong induction principle");
        };
        let premises = self.unfold_pred_rel_mutual(info, premise, true)?;
        let mut hyps = Vec::with_capacity(n);
        for (i, p) in premises.into_iter().enumerate() {
            let p = self.reduce_pprod_projs(p);
            let p = self.beta_reduce(p);
            let nm = self.number_name(n, i, "hyp");
            hyps.push(self.m.push_local(nm, p, None, BI::Default, false));
        }
        let packed_hyp = self.pprod_mk(LevelStore::ZERO, &hyps)?;
        let e = self.m.st().app(e, packed_hyp);
        // The conclusion about the folded predicates, unfolded.
        let concl = self.m.infer(e)?;
        let (h, cargs) = self.m.st_ref().app_args(concl);
        let rel = self.m.n("Lean.Order.PartialOrder.rel");
        let (&[c_type, pord, _, c_pred], true) = (&cargs[..], self.m.st_ref().const_name(h) == Some(rel)) else {
            return self.throw_msg(crate::md!["Unexpected conclusion ", concl, ", not an application of PartialOrder.rel"]);
        };
        let new_concl = self.app_opt_m("Lean.Order.PartialOrder.rel", &[Some(c_type), Some(pord), Some(packed_conclusion), Some(c_pred)])?;
        let unfolded = self.unfold_pred_rel_mutual(info, new_concl, false)?;
        let unfolded: Vec<Expr> = unfolded.into_iter().map(|u| self.beta_reduce(u)).collect();
        let packed = self.pprod_pack(LevelStore::ZERO, &unfolded)?;
        let concl_ty = self.reduce_pprod_projs(packed);
        let mut e = self.fixpoint_type_hint(e, concl_ty)?;
        if !mutual {
            e = self.pprod_proj_m(n, idx, e)?;
        }
        let e = self.m.mk_lambda(&hyps, e)?;
        let e = self.m.mk_lambda(preds, e)?;
        let ids: Vec<u32> = xs.iter().map(|&x| self.m.fvar_id(x)).collect();
        let e = self.m.mk_binding(true, &ids, e, true)?;
        Ok(self.m.instantiate_mvars(e))
    }

    /// Lean's `mkIsMeetProof`: `is_meet pred f w` for the tuples of candidate predicates, defined predicates and their
    /// pointwise meets, from `ReverseImplicationOrder.is_meet_or` (coinductive) or `ImplicationOrder.is_meet_and`
    /// (inductive) under `is_meet_pi` per parameter, and `is_meet_pprod` along the tuple.
    fn is_meet_proof(&mut self, info: &EqnInfo, pred_types: &[Expr], preds: &[Expr], w_comps: &[Expr], finsts: &[Expr]) -> R<Expr> {
        let n = preds.len();
        let is_meet = self.m.n("Lean.Order.is_meet");
        let meet_args = |me: &mut Self, proof: Expr| -> R<[Expr; 5]> {
            let ty = me.m.infer(proof)?;
            let (h, args) = me.m.st_ref().app_args(ty);
            match (&args[..], me.m.st_ref().const_name(h) == Some(is_meet)) {
                (&[a, b, c, d, e], true) => Ok([a, b, c, d, e]),
                _ => me.throw_msg(crate::md!["mkIsMeetProof: unexpected proof type", crate::meta::msg_data::MsgData::Indent(ty)]),
            }
        };
        let mut components = Vec::with_capacity(n);
        for i in 0..n {
            let saved = self.m.lctx();
            let r = (|| {
                let (ts, _) = self.m.forall_telescope_reducing(pred_types[i])?;
                let leaf = if info.types[i] == FixpointType::Coinductive {
                    "Lean.Order.ReverseImplicationOrder.is_meet_or"
                } else {
                    "Lean.Order.ImplicationOrder.is_meet_and"
                };
                let a = self.m.st().apps(preds[i], &ts);
                let b = self.m.st().beta(finsts[i], &ts);
                let mut proof = self.mk_const_app(leaf, &[], &[a, b]);
                for &t in ts.iter().rev() {
                    let [sigma, inst, a, b, w] = meet_args(self, proof)?;
                    let tt = self.m.infer(t)?;
                    let mut lam = |x: Expr| self.m.mk_lambda(&[t], x);
                    let parts = [lam(sigma)?, lam(inst)?, lam(a)?, lam(b)?, lam(w)?, lam(proof)?];
                    let [s, i, a, b, w, h] = parts;
                    proof = self.app_opt_m("Lean.Order.is_meet_pi", &[Some(tt), Some(s), Some(i), Some(a), Some(b), Some(w), Some(h)])?;
                }
                Ok(proof)
            })();
            self.m.set_lctx(saved);
            components.push(r?);
        }
        let mut proof = *components.last().expect("a clique function");
        for j in (0..n - 1).rev() {
            let [s2, i2, _, _, _] = meet_args(self, proof)?;
            let [s1, i1, _, _, _] = meet_args(self, components[j])?;
            let sub_x = self.pprod_mk(LevelStore::ZERO, &preds[j..])?;
            let sub_y = self.pprod_mk(LevelStore::ZERO, &finsts[j..])?;
            let sub_w = self.pprod_mk(LevelStore::ZERO, &w_comps[j..])?;
            proof = self.app_opt_m("Lean.Order.is_meet_pprod",
                &[Some(s1), Some(s2), Some(i1), Some(i2), Some(sub_x), Some(sub_y), Some(sub_w), Some(components[j]), Some(proof)])?;
        }
        Ok(proof)
    }

    /// The definitions of the clique, eta-expanded, folded and instantiated at the fixed parameters `xs`.
    fn folded_definitions(&mut self, info: &EqnInfo, infos: &[Const], xs: &[Expr]) -> R<Vec<Expr>> {
        let mut finsts = Vec::with_capacity(infos.len());
        for (i, d) in infos.iter().enumerate() {
            let us: Vec<_> = d.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let c = self.cnst(d.name, &us);
            let saved = self.m.lctx();
            let dv = self.m.const_value(d).expect("a definition");
            let (ys, _) = self.lambda_telescope(dv);
            let app = self.m.st().apps(c, &ys);
            let expanded = self.m.mk_lambda(&ys, app);
            self.m.set_lctx(saved);
            let fi = self.fixed_instantiate_lambda(&info.perms.perms[i], expanded?, xs)?;
            finsts.push(self.eta_expr(fi));
        }
        Ok(finsts)
    }

    /// The fixpoint induction principle of a `partial_fixpoint` clique: `fix_induct` on the packed fixpoint with a
    /// motive and an admissibility proof per function, and a step per function over the approximations and
    /// induction hypotheses its step uses.
    fn fix_induction_value(&mut self, info: &EqnInfo, idx: usize, infos: &[Const], mutual: bool) -> R<Expr> {
        let n = infos.len();
        let xs = self.fixed_forall_telescope(&info.perms.perms[0], infos[0].ty)?;
        let v0 = self.m.const_value(&infos[0]).expect("a definition");
        let body = self.fixed_instantiate_lambda(&info.perms.perms[0], v0, &xs)?;
        let body = self.eta_expr(body);
        let body = self.strip_pprod_projs(body);
        let fix_name = self.m.n("Lean.Order.fix");
        let Some(fix) = self.whnf_until_head(body, fix_name)? else {
            return self.throw_msg(crate::md!["Unexpected function body ", body, ", could not whnfUntil fix"]);
        };
        let (_, fargs) = self.m.st_ref().app_args(fix);
        let [alpha, inst, f, hmono] = fargs[..] else {
            return self.throw_msg(crate::md!["Unexpected function body ", body, ", not an application of fix"]);
        };
        let insts = self.ccpo_prod_projs(n, inst)?;
        let mut types = Vec::with_capacity(n);
        for (i, d) in infos.iter().enumerate() {
            types.push(self.fixed_instantiate_forall(&info.perms.perms[i], d.ty, &xs)?);
        }
        let packed_type = self.pprod_pack(LevelStore::ZERO, &types)?;
        let prop = self.m.st().sort(LevelStore::ZERO);
        let mut motives = Vec::with_capacity(n);
        for (i, &t) in types.iter().enumerate() {
            let mt = self.mk_arrow(t, prop)?;
            let nm = self.number_name(n, i, "motive");
            motives.push(self.m.push_local(nm, mt, None, BI::Default, false));
        }
        let packed_motive = {
            let saved = self.m.lctx();
            let xn = self.macro_scoped("x");
            let x = self.m.push_local(xn, packed_type, None, BI::Default, false);
            let comps: Vec<Expr> = (0..n).map(|i| {
                let p = self.pprod_proj(n, i, packed_type, x);
                self.m.st().app(motives[i], p)
            }).collect();
            let r = self.pprod_pack(LevelStore::ZERO, &comps).and_then(|b| self.m.mk_lambda(&[x], b));
            self.m.set_lctx(saved);
            r?
        };
        let mut adms = Vec::with_capacity(n);
        for i in 0..n {
            let t = self.app_opt_m("Lean.Order.admissible", &[Some(types[i]), Some(insts[i]), Some(motives[i])])?;
            let nm = self.number_name(n, i, "adm");
            adms.push(self.m.push_local(nm, t, None, BI::Default, false));
        }
        let mut adms2 = Vec::with_capacity(n);
        for (i, &a) in adms.iter().enumerate() {
            adms2.push(self.mk_adm_proj(inst, i, a)?);
        }
        // `PProdN.genMk (mkAdmAnd α instCCPOα)`.
        let mut packed_adm = *adms2.last().expect("a function");
        for &a in adms2[..n - 1].iter().rev() {
            packed_adm = self.app_opt_m("Lean.Order.admissible_and", &[Some(alpha), Some(inst), None, None, Some(a), Some(packed_adm)])?;
        }
        let approx_names: Vec<Name> = infos.iter().map(|d| {
            let names = &self.m.st_ref().names;
            names.last_str(d.name).map(str::to_string)
        }).collect::<Vec<_>>().into_iter().map(|s| self.m.n(s.as_deref().unwrap_or("f"))).collect();
        let ih_name = self.m.n("ih");
        let mut h_types = Vec::with_capacity(n);
        let mut masks = Vec::with_capacity(n);
        for i in 0..n {
            let saved = self.m.lctx();
            let r = (|| {
                let approxs: Vec<Expr> = (0..n).map(|j| self.m.push_local(approx_names[j], types[j], None, BI::Default, false)).collect();
                let ihs: Vec<Expr> = (0..n).map(|j| {
                    let t = self.m.st().app(motives[j], approxs[j]);
                    self.m.push_local(ih_name, t, None, BI::Default, false)
                }).collect();
                let fa = self.pprod_mk(LevelStore::ZERO, &approxs)?;
                let ff = self.m.st().beta(f, &[fa]);
                let ffi = self.pprod_proj(n, i, packed_type, ff);
                let t = self.m.st().app(motives[i], ffi);
                let t = self.reduce_pprod_projs(t);
                let mask: Vec<bool> = approxs.iter().map(|&a| {
                    let id = self.m.fvar_id(a);
                    self.depends_on(t, id)
                }).collect();
                let bound: Vec<Expr> = mask_array(&mask, &approxs).into_iter().chain(mask_array(&mask, &ihs)).collect();
                Ok((self.m.mk_forall(&bound, t)?, mask))
            })();
            self.m.set_lctx(saved);
            let (t, mask) = r?;
            h_types.push(t);
            masks.push(mask);
        }
        let mut hs = Vec::with_capacity(n);
        for (i, &t) in h_types.iter().enumerate() {
            let nm = self.number_name(n, i, "h");
            hs.push(self.m.push_local(nm, t, None, BI::Default, false));
        }
        let packed_h = {
            let saved = self.m.lctx();
            let r = (|| {
                let an = self.m.n("approx");
                let approx = self.m.push_local(an, packed_type, None, BI::Default, false);
                let ih_type = self.m.st().beta(packed_motive, &[approx]);
                let ih = self.m.push_local(ih_name, ih_type, None, BI::Default, false);
                let approxs: Vec<Expr> = (0..n).map(|i| self.pprod_proj(n, i, packed_type, approx)).collect();
                let ihs: Vec<Expr> = (0..n).map(|i| self.pprod_proj(n, i, ih_type, ih)).collect();
                let comps: Vec<Expr> = hs.iter().enumerate().map(|(i, &h)| {
                    let args: Vec<Expr> = mask_array(&masks[i], &approxs).into_iter().chain(mask_array(&masks[i], &ihs)).collect();
                    self.m.st().apps(h, &args)
                }).collect();
                let e = self.pprod_mk(LevelStore::ZERO, &comps)?;
                self.m.mk_lambda(&[approx, ih], e)
            })();
            self.m.set_lctx(saved);
            r?
        };
        let e = self.app_opt_m("Lean.Order.fix_induct", &[Some(alpha), Some(inst), Some(f), Some(hmono), Some(packed_motive), Some(packed_adm), Some(packed_h)])?;
        // The type of `e`, with the function definitions folded.
        let finsts = self.folded_definitions(info, infos, &xs)?;
        let concl: Vec<Expr> = finsts.iter().zip(&motives).map(|(&fi, &m)| self.m.st().app(m, fi)).collect();
        let packed_conclusion = self.pprod_pack(LevelStore::ZERO, &concl)?;
        let mut e = self.fixpoint_type_hint(e, packed_conclusion)?;
        if !mutual {
            e = self.pprod_proj_m(n, idx, e)?;
        }
        let e = self.m.mk_lambda(&hs, e)?;
        let e = self.m.mk_lambda(&adms, e)?;
        let e = self.m.mk_lambda(&motives, e)?;
        let ids: Vec<u32> = xs.iter().map(|&x| self.m.fvar_id(x)).collect();
        let e = self.m.mk_binding(true, &ids, e, true)?;
        Ok(self.m.instantiate_mvars(e))
    }

    /// Lean's `CCPOProdProjs`: the `n` component instances of a packed `instCCPOPProd` instance.
    fn ccpo_prod_projs(&mut self, n: usize, inst: Expr) -> R<Vec<Expr>> {
        let pp = self.m.n("Lean.Order.instCCPOPProd");
        let mut insts = vec![inst];
        while insts.len() < n {
            let last = insts.pop().expect("an instance");
            let (h, args) = self.m.st_ref().app_args(last);
            if self.m.st_ref().const_name(h) != Some(pp) || args.len() != 4 {
                return self.throw_msg(crate::md!["isOptionFixpoint: unexpected CCPO instance ", last]);
            }
            insts.push(args[2]);
            insts.push(args[3]);
        }
        Ok(insts)
    }

    /// Lean's `mkAdmProj`: admissibility of component `i`'s motive as one of the packed fixpoint.
    fn mk_adm_proj(&mut self, packed_inst: Expr, i: usize, e: Expr) -> R<Expr> {
        let pp = self.m.n("Lean.Order.instCCPOPProd");
        let Some(inst) = self.whnf_until_head(packed_inst, pp)? else {
            return Ok(e);
        };
        let (_, args) = self.m.st_ref().app_args(inst);
        let [a, b, ia, ib] = args[..] else { return self.throw_msg(crate::md!["mkAdmProj: unexpected instance ", inst]) };
        if i == 0 {
            self.app_opt_m("Lean.Order.admissible_pprod_fst", &[Some(a), Some(b), Some(ia), Some(ib), None, Some(e)])
        } else {
            let e = self.mk_adm_proj(ib, i - 1, e)?;
            self.app_opt_m("Lean.Order.admissible_pprod_snd", &[Some(a), Some(b), Some(ia), Some(ib), None, Some(e)])
        }
    }

    /// Lean's `unfoldPredRelMutual`: `PartialOrder.rel α _ lhs rhs` between tuples of predicates as one quantified
    /// implication per predicate, `lhs`'s component reduced to weak head normal form when `reduce`.
    fn unfold_pred_rel_mutual(&mut self, info: &EqnInfo, body: Expr, reduce: bool) -> R<Vec<Expr>> {
        let (h, args) = self.m.st_ref().app_args(body);
        let rel = self.m.n("Lean.Order.PartialOrder.rel");
        let [alpha, _, lhs, rhs] = args[..] else { return self.throw_msg(crate::md![body, " is not an application of partial order"]) };
        if self.m.st_ref().const_name(h) != Some(rel) {
            return self.throw_msg(crate::md![body, " is not an application of partial order"]);
        }
        let n = info.decl_names.len();
        let pred_types = self.pprod_unpack(alpha, n);
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            let l = self.pprod_proj_m(n, i, lhs)?;
            let l = self.reduce_pprod_projs(l);
            let r = self.pprod_proj_m(n, i, rhs)?;
            out.push(self.unfold_pred_rel(pred_types[i], l, r, info.types[i], reduce)?);
        }
        Ok(out)
    }

    /// Lean's `unfoldPredRel`: `∀ ts, lhs ts → rhs ts` for an inductive fixpoint, `∀ ts, rhs ts → lhs ts` for a
    /// coinductive one.
    fn unfold_pred_rel(&mut self, pred_type: Expr, lhs: Expr, rhs: Expr, ty: FixpointType, reduce: bool) -> R<Expr> {
        let saved = self.m.lctx();
        let r = (|| {
            let (ts, _) = self.m.forall_telescope_reducing(pred_type)?;
            let mut l = self.m.st().apps(lhs, &ts);
            let r = self.m.st().apps(rhs, &ts);
            if reduce {
                l = self.m.whnf(l)?;
            }
            let imp = match ty {
                FixpointType::Inductive => self.mk_arrow(l, r)?,
                FixpointType::Coinductive => self.mk_arrow(r, l)?,
                FixpointType::Partial => return err("Cannot apply lattice induction to a non-lattice fixpoint"),
            };
            self.m.mk_forall(&ts, imp)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `mkExpectedTypeHint`.
    fn fixpoint_type_hint(&mut self, e: Expr, t: Expr) -> R<Expr> {
        let u = self.m.get_level(t)?;
        Ok(self.mk_const_app("id", &[u], &[t, e]))
    }

    /// `base`, or `base_i` (from 1) in a clique of more than one.
    fn number_name(&mut self, n: usize, i: usize, base: &str) -> Name {
        if n == 1 { self.m.n(base) } else { self.m.n(&format!("{base}_{}", i + 1)) }
    }

    /// Lean's `Expr.eta`.
    fn eta_expr(&mut self, e: Expr) -> Expr {
        let E::Lam(_, _, _, b) = self.m.st_ref().get(e) else { return e };
        let b2 = self.eta_expr(b);
        if let E::App(f, a) = self.m.st_ref().get(b2)
            && matches!(self.m.st_ref().get(a), E::BVar(0))
            && !self.m.st_ref().has_loose_bvar(f, 0)
        {
            return self.m.st().lower_loose(f, 0, 1);
        }
        if b2 == b {
            e
        } else {
            let E::Lam(x, bi, t, _) = self.m.st_ref().get(e) else { unreachable!() };
            self.m.st().lam(x, bi, t, b2)
        }
    }

    /// Lean's `PProdN.stripProjs`: `e` without its outer `PProd` and `And` projections.
    fn strip_pprod_projs(&mut self, e: Expr) -> Expr {
        let (pprod, and) = (self.m.n("PProd"), self.m.n("And"));
        let mut e = e;
        while let E::Proj(s, _, x) = self.m.st_ref().get(e)
            && (s == pprod || s == and)
        {
            e = x;
        }
        e
    }

    /// Lean's `PProdN.unpack`: up to `n` components of the `PProd` type `t`.
    fn pprod_unpack(&mut self, t: Expr, n: usize) -> Vec<Expr> {
        let (tr, pu, pprod) = (self.m.n("True"), self.m.n("PUnit"), self.m.n("PProd"));
        if matches!(self.m.st_ref().get(t), E::Const(c, _) if c == tr || c == pu) {
            return Vec::new();
        }
        let mut out = Vec::new();
        let mut t = t;
        while out.len() < n {
            let (h, args) = self.m.st_ref().app_args(t);
            if args.len() != 2 || !matches!(self.m.st_ref().get(h), E::Const(c, _) if c == pprod) {
                out.push(t);
                return out;
            }
            out.push(args[0]);
            t = args[1];
        }
        out
    }

    /// Lean's `PProdN.reduceProjs`: `⟨x, y⟩.1` and `⟨x, y⟩.fst` redexes of `PProd` and `And` reduced, bottom-up.
    pub(super) fn reduce_pprod_projs(&mut self, e: Expr) -> Expr {
        let ns = ["PProd.fst", "And.left", "PProd.snd", "And.right", "PProd.mk", "And.intro"].map(|s| self.m.n(s));
        let mut cache = rustc_hash::FxHashMap::default();
        self.reduce_pprod_projs_go(e, &ns, &mut cache)
    }

    fn reduce_pprod_projs_go(&mut self, e: Expr, ns: &[Name; 6], cache: &mut rustc_hash::FxHashMap<Expr, Expr>) -> Expr {
        if let Some(&r) = cache.get(&e) {
            return r;
        }
        let e2 = match self.m.st_ref().get(e) {
            E::App(f, a) => {
                let (f, a) = (self.reduce_pprod_projs_go(f, ns, cache), self.reduce_pprod_projs_go(a, ns, cache));
                self.m.st().app(f, a)
            }
            E::Lam(x, bi, t, b) => {
                let (t, b) = (self.reduce_pprod_projs_go(t, ns, cache), self.reduce_pprod_projs_go(b, ns, cache));
                self.m.st().lam(x, bi, t, b)
            }
            E::Pi(x, bi, t, b) => {
                let (t, b) = (self.reduce_pprod_projs_go(t, ns, cache), self.reduce_pprod_projs_go(b, ns, cache));
                self.m.st().pi(x, bi, t, b)
            }
            E::Let(x, t, v, b, nd) => {
                let (t, v, b) = (self.reduce_pprod_projs_go(t, ns, cache), self.reduce_pprod_projs_go(v, ns, cache), self.reduce_pprod_projs_go(b, ns, cache));
                self.m.st().mk(E::Let(x, t, v, b, nd))
            }
            E::MData(kv, b) => {
                let b = self.reduce_pprod_projs_go(b, ns, cache);
                self.m.st().mdata(kv, b)
            }
            E::Proj(s, i, b) => {
                let b = self.reduce_pprod_projs_go(b, ns, cache);
                self.m.st().mk(E::Proj(s, i, b))
            }
            _ => e,
        };
        // The redex: a projection (function or primitive) of a pair.
        let (h, args) = self.m.st_ref().app_args(e2);
        let target = match (self.m.st_ref().const_name(h), args.len(), self.m.st_ref().get(e2)) {
            (Some(c), 3, _) if c == ns[0] || c == ns[1] => Some((args[2], 0)),
            (Some(c), 3, _) if c == ns[2] || c == ns[3] => Some((args[2], 1)),
            (_, _, E::Proj(_, crate::expr::ProjIndex::Small(i), b)) => Some((b, i as usize)),
            _ => None,
        };
        let r = match target {
            Some((p, i)) => {
                let (ph, pargs) = self.m.st_ref().app_args(p);
                let pair = match self.m.st_ref().const_name(ph) {
                    Some(c) if c == ns[4] && pargs.len() == 4 => Some((pargs[2], pargs[3])),
                    Some(c) if c == ns[5] && pargs.len() == 2 => Some((pargs[0], pargs[1])),
                    _ => None,
                };
                match pair {
                    Some((x, y)) => if i == 0 { x } else { y },
                    None => e2,
                }
            }
            None => e2,
        };
        cache.insert(e, r);
        r
    }
}

/// Lean's `maskArray`: the elements of `xs` where `mask` holds.
fn mask_array(mask: &[bool], xs: &[Expr]) -> Vec<Expr> {
    xs.iter().zip(mask).filter(|&(_, &b)| b).map(|(&x, _)| x).collect()
}
