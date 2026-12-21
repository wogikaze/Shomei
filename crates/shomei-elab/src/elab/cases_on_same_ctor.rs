//! Lean's `mkCasesOnSameCtor` (`Meta/Constructions/CasesOnSameCtor`): the matcher of
//! `match x₁, x₂, h with | ctorᵢ .., ctorᵢ .., _ => …` for `h : x₁.ctorIdx = x₂.ctorIdx`, made of the constructors'
//! eliminators (linear in the constructors, where a matcher's nested `casesOn` is quadratic), for the deriving
//! handlers' linear constructions (`mkMatchNew`).
use super::Elab;
use super::deriving::Induct;
use crate::core::Core;
use crate::env::{Const, Hints, Block, Kind};
use crate::expr::{BI, E, Expr};
use crate::level::Level;
use crate::meta::{MKind, R, err};
use crate::name::Name;

impl<C: Core> Elab<C> {
    /// `ind`'s `casesOn` levels split as `v :: us`, and `casesOn`.
    fn same_ctor_levels(&mut self, ind: &Induct) -> R<(Vec<Name>, Level, Vec<Level>, Const)> {
        let cases_on = self.m.st().names.str(ind.name, "casesOn");
        let co = self.m.find(cases_on).cloned().ok_or_else(|| crate::meta::Ex::error("no casesOn"))?;
        let lv: Vec<Level> = co.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let Some((&v, us)) = lv.split_first() else { return err("unexpected universe levels on `casesOn`") };
        Ok((co.lparams.clone(), v, us.to_vec(), co))
    }

    /// `ctor`'s name as an alternative's (`Name.mkSimple` of its last component, else `alt{i+1}`).
    fn same_ctor_alt_name(&mut self, ctor: Name, i: usize) -> Name {
        let s = match self.m.st_ref().names.last_str(ctor) {
            Some(s) => s.to_string(),
            None => format!("alt{}", i + 1),
        };
        self.m.st().names.str(Name::ANON, &s)
    }

    /// The applications `ctorᵢ zs` of `ctor` (applied to the parameters), its indices and the major premises
    /// `is ++ [ctor zs]`, with `zs` fresh fields.
    fn ctor_ism(&mut self, ctor: Expr, nparams: usize) -> R<(Vec<Expr>, Vec<Expr>)> {
        let ty = self.m.infer(ctor)?;
        let (zs, ret) = self.m.forall_telescope(ty);
        let app = self.m.st().apps(ctor, &zs);
        let ret = self.m.whnf(ret)?;
        let mut ism = self.m.st_ref().app_args(ret).1[nparams..].to_vec();
        ism.push(app);
        Ok((zs, ism))
    }

    /// `mkCasesOnSameCtorHet decl ind`: the heterogeneous matcher (indices may differ), the equation of the
    /// constructor indices not in the motive.
    fn mk_cases_on_same_ctor_het(&mut self, decl: Name, ind: &Induct) -> R<()> {
        let (lparams, v, us, co) = self.same_ctor_levels(ind)?;
        let saved = self.m.lctx();
        let r = (|| -> R<Expr> {
            let (params, t) = self.forall_bounded(co.ty, ind.nparams)?;
            let (_, t) = self.forall_bounded(t, 1)?;
            let (ism1, _) = self.forall_bounded(t, ind.nindices + 1)?;
            let (ism2, _) = self.forall_bounded(t, ind.nindices + 1)?;
            let both: Vec<Expr> = ism1.iter().chain(&ism2).copied().collect();
            let sort = self.m.st().sort(v);
            let motive_ty = self.m.mk_forall(&both, sort)?;
            let mn = self.m.n("motive");
            let motive = self.m.push_local(mn, motive_ty, None, BI::Implicit, false);
            let ctors: Vec<Expr> = ind.ctors.iter().map(|&c| {
                let k = self.m.st().cnst(c, &us);
                self.m.st().apps(k, &params)
            }).collect();
            let mut alts = Vec::new();
            for (i, &ctor) in ctors.iter().enumerate() {
                let s = self.m.lctx();
                let (zs1, ism1c) = self.ctor_ism(ctor, ind.nparams)?;
                let (zs2, ism2c) = self.ctor_ism(ctor, ind.nparams)?;
                let args: Vec<Expr> = ism1c.iter().chain(&ism2c).copied().collect();
                let e = self.m.st().apps(motive, &args);
                let zs: Vec<Expr> = zs1.iter().chain(&zs2).copied().collect();
                let e = self.m.mk_forall(&zs, e)?;
                self.m.set_lctx(s);
                let name = self.same_ctor_alt_name(ind.ctors[i], i);
                alts.push(self.m.push_local(name, e, None, BI::Default, false));
            }
            let ctor_idx = self.m.st().names.str(ind.name, "ctorIdx");
            let ci = self.m.st().cnst(ctor_idx, &us);
            let p1: Vec<Expr> = params.iter().chain(&ism1).copied().collect();
            let p2: Vec<Expr> = params.iter().chain(&ism2).copied().collect();
            let (app1, app2) = (self.m.st().apps(ci, &p1), self.m.st().apps(ci, &p2));
            let heq_ty = self.mk_eq(app1, app2)?;
            let heq_ty2 = self.mk_eq(app2, app1)?;
            let hn = self.m.n("h");
            let heq = self.m.push_local(hn, heq_ty, None, BI::Default, false);
            let m12 = self.m.st().apps(motive, &both);
            let arrow = self.mk_arrow(heq_ty2, m12)?;
            let motive1 = self.m.mk_lambda(&ism1, arrow)?;
            let mut vus = vec![v];
            vus.extend(us.iter().copied());
            let cases_on = self.m.st().cnst(co.name, &vus);
            let mut e = self.m.st().apps(cases_on, &params);
            e = self.m.st().app(e, motive1);
            e = self.m.st().apps(e, &ism1);
            let nat = self.mk_const_app("Nat", &[], &[]);
            let one = self.m.st().lv.succ(crate::level::LevelStore::ZERO);
            for (i, &ctor) in ctors.iter().enumerate() {
                let s = self.m.lctx();
                let (zs1, ism1c) = self.ctor_ism(ctor, ind.nparams)?;
                let lit = self.m.st().nat_lit(i as u64);
                let heq_i = self.mk_const_app("Eq", &[one], &[nat, app2, lit]);
                let h = self.m.push_local(hn, heq_i, None, BI::Default, false);
                let args: Vec<Expr> = ism1c.iter().chain(&ism2).copied().collect();
                let body = self.m.st().apps(motive, &args);
                let motive2 = self.m.mk_lambda(&ism2, body)?;
                let alt = {
                    let s2 = self.m.lctx();
                    let ty = self.m.infer(ctor)?;
                    let (zs2, _) = self.m.forall_telescope(ty);
                    let zs: Vec<Expr> = zs1.iter().chain(&zs2).copied().collect();
                    let b = self.m.st().apps(alts[i], &zs);
                    let r = self.m.mk_lambda(&zs2, b)?;
                    self.m.set_lctx(s2);
                    r
                };
                let mut args = params.clone();
                args.push(motive2);
                args.extend(&ism2);
                let ei = if ind.ctors.len() == 1 {
                    args.push(alt);
                    self.m.st().apps(cases_on, &args)
                } else {
                    let elim = self.m.st().names.str(ind.ctors[i], "elim");
                    let elim = self.as_private_as(elim, ind.name);
                    let elim = self.m.st().cnst(elim, &vus);
                    args.extend([h, alt]);
                    self.m.st().apps(elim, &args)
                };
                let mut bs = zs1.clone();
                bs.push(h);
                let ei = self.m.mk_lambda(&bs, ei)?;
                self.m.set_lctx(s);
                e = self.m.st().app(e, ei);
            }
            let symm = self.mk_eq_symm(heq)?;
            e = self.m.st().app(e, symm);
            let mut bs = params.clone();
            bs.push(motive);
            bs.extend(&ism1);
            bs.extend(&ism2);
            bs.push(heq);
            bs.extend(&alts);
            self.m.mk_lambda(&bs, e)
        })();
        self.m.set_lctx(saved);
        let value = r?;
        let ty = self.m.infer(value)?;
        let ty = self.m.instantiate_mvars(ty);
        let c = Const { name: decl, lparams, ty, kind: Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: false }, unsafe_: co.unsafe_ };
        let exported = self.same_ctor_export(decl);
        // `markMatcherLike`, `markAuxRecursor`, `addToCompletionBlackList`, `addProtected`, `elabAsElim`,
        // `setReducibleAttribute`.
        self.add_derived(c, exported, &["matcherLike", "auxRecursor", "completionBlackList", "protected", "elabAsElim", "reducible"])
    }

    /// How a construction named `decl` is exported (`withExporting (isExporting := !isPrivateName decl)`).
    fn same_ctor_export(&self, decl: Name) -> crate::modules::Exported {
        if self.module_file && self.m.st_ref().names.is_private(decl) { crate::modules::Exported::Absent } else { crate::modules::Exported::AsIs }
    }

    /// `withSharedCtorIndices ctor`: the fields `zs` of `ctor` (applied to the parameters) twice, those that occur in
    /// its result type shared: the new locals (the first fields, then the second's own), the indices, and the two
    /// field lists.
    fn shared_ctor_fields(&mut self, ctor: Expr, nindices: usize) -> R<(Vec<Expr>, Vec<Expr>, Vec<Expr>, Vec<Expr>)> {
        let ty = self.m.infer(ctor)?;
        let (zs, ret) = self.m.forall_telescope_reducing(ty)?;
        let ret = self.m.whnf(ret)?;
        let ret = self.m.st().head_beta(ret);
        let args = self.m.st_ref().app_args(ret).1.to_vec();
        let indices = args[args.len() - nindices..].to_vec();
        let mut all = zs.clone();
        let mut zs2 = Vec::new();
        for &z in &zs {
            if self.occurs_or_in_type(z, ret) {
                zs2.push(z);
                continue;
            }
            let applied = self.m.st().apps(ctor, &zs2);
            let t = self.m.infer(applied)?;
            let t = self.m.whnf(t)?;
            let E::Pi(x, _, d, _) = self.m.st_ref().get(t) else { return err("withSharedCtorIndices: a function type expected") };
            let x = self.m.st().names.append_after(x, "'");
            let z2 = self.m.push_local(x, d, None, BI::Default, false);
            zs2.push(z2);
            all.push(z2);
        }
        Ok((all, indices, zs, zs2))
    }

    /// Lean's `mkCasesOnSameCtor decl ind`: `decl.het` first, then `decl`, a matcher of the indices, `x₁`, `x₂` and
    /// `h : x₁.ctorIdx = x₂.ctorIdx`.
    pub(super) fn mk_cases_on_same_ctor(&mut self, decl: Name, ind: &Induct) -> R<()> {
        let het_s = self.m.n("het");
        let het = super::hygiene::name_append(&mut self.m.st().names, decl, het_s);
        self.mk_cases_on_same_ctor_het(het, ind)?;
        let (lparams, v, us, co) = self.same_ctor_levels(ind)?;
        let mut vus = vec![v];
        vus.extend(us.iter().copied());
        let saved = self.m.lctx();
        let r = (|| -> R<(Expr, Vec<crate::info::AltInfo>)> {
            let (params, t) = self.forall_bounded(co.ty, ind.nparams)?;
            let E::Pi(_, _, _, t0) = self.m.st_ref().get(t) else { return err("casesOn: a motive expected") };
            let (is, t) = self.forall_bounded(t0, ind.nindices)?;
            let (x1, _) = self.forall_bounded(t, 1)?;
            let (x2, _) = self.forall_bounded(t, 1)?;
            let (x1, x2) = (x1[0], x2[0]);
            let ctor_idx = self.m.st().names.str(ind.name, "ctorIdx");
            let ci = self.m.st().cnst(ctor_idx, &us);
            let mut a1 = params.clone();
            a1.extend(&is);
            let mut a2 = a1.clone();
            a1.push(x1);
            a2.push(x2);
            let (app1, app2) = (self.m.st().apps(ci, &a1), self.m.st().apps(ci, &a2));
            let heq_ty = self.mk_eq(app1, app2)?;
            let hn = self.m.n("h");
            let heq = self.m.push_local(hn, heq_ty, None, BI::Default, false);
            let mut mbs = is.clone();
            mbs.extend([x1, x2, heq]);
            let sort = self.m.st().sort(v);
            let motive_ty = self.m.mk_forall(&mbs, sort)?;
            let mn = self.m.n("motive");
            let motive = self.m.push_local(mn, motive_ty, None, BI::Implicit, false);
            let ctors: Vec<Expr> = ind.ctors.iter().map(|&c| {
                let k = self.m.st().cnst(c, &us);
                self.m.st().apps(k, &params)
            }).collect();
            let unit = self.mk_const_app("Unit", &[], &[]);
            let mut alts = Vec::new();
            let mut infos = Vec::new();
            for (i, &ctor) in ctors.iter().enumerate() {
                let s = self.m.lctx();
                let (zs12, idx, fields1, fields2) = self.shared_ctor_fields(ctor, ind.nindices)?;
                let c1 = self.m.st().apps(ctor, &fields1);
                let c2 = self.m.st().apps(ctor, &fields2);
                let lit = self.mk_nat_lit(i as u64);
                let refl = self.mk_eq_refl(lit)?;
                let mut args = idx;
                args.extend([c1, c2, refl]);
                let e = self.m.st().apps(motive, &args);
                let mut e = self.m.mk_forall(&zs12, e)?;
                if zs12.is_empty() {
                    e = self.mk_arrow(unit, e)?;
                }
                self.m.set_lctx(s);
                let name = self.same_ctor_alt_name(ind.ctors[i], i);
                infos.push(crate::info::AltInfo { num_fields: zs12.len() as u32, num_overlaps: 0, has_unit_thunk: zs12.is_empty() });
                alts.push(self.m.push_local(name, e, None, BI::Default, false));
            }
            let (ism1, _) = self.forall_bounded(t0, ind.nindices + 1)?;
            let (ism2, _) = self.forall_bounded(t0, ind.nindices + 1)?;
            let mut targets1 = is.clone();
            targets1.push(x1);
            let mut targets2 = is.clone();
            targets2.push(x2);
            // `withNewEqs`: the equations in scope for the motive only.
            let eqs_scope = self.m.lctx();
            let mut new_eqs = Vec::new();
            let mut new_refls = Vec::new();
            for (a, b) in targets1.iter().zip(&ism1).chain(targets2.iter().zip(&ism2)) {
                let (t, refl) = self.eq_and_proof(*a, *b)?;
                let h = self.m.push_local(hn, t, None, BI::Default, false);
                new_eqs.push(h);
                new_refls.push(refl);
            }
            let mut margs = is.clone();
            margs.extend([x1, x2, heq]);
            let m = self.m.st().apps(motive, &margs);
            let m = self.m.mk_forall(&new_eqs, m)?;
            let ism: Vec<Expr> = ism1.iter().chain(&ism2).copied().collect();
            let motive2 = self.m.mk_lambda(&ism, m)?;
            self.m.set_lctx(eqs_scope);
            let het_c = self.m.st().cnst(het, &vus);
            let mut e = self.m.st().apps(het_c, &params);
            e = self.m.st().app(e, motive2);
            let mut xs = is.clone();
            xs.push(x1);
            xs.extend(&is);
            xs.push(x2);
            e = self.m.st().apps(e, &xs);
            e = self.m.st().app(e, heq);
            let et = self.m.infer(e)?;
            let alt_types = self.arrow_domains(et, ind.ctors.len())?;
            for (i, &ctor) in ctors.iter().enumerate() {
                let s = self.m.lctx();
                let ty = self.m.infer(ctor)?;
                let (zs1, _) = self.m.forall_telescope(ty);
                let (zs2, _) = self.m.forall_telescope(ty);
                let zs: Vec<Expr> = zs1.iter().chain(&zs2).copied().collect();
                let alt_ty = self.instantiate_forall(alt_types[i], &zs)?;
                let alt = self.m.new_mvar(alt_ty, MKind::SyntheticOpaque);
                let goal = self.mvar_id(alt);
                let Some((goal, _)) = self.unify_eqs(new_refls.len(), goal, Default::default(), None)? else {
                    return err("unifyEqns? unexpectedly closed goal");
                };
                let mut hyp = alts[i];
                if zs1.is_empty() && zs2.is_empty() {
                    let u = self.mk_const_app("Unit.unit", &[], &[]);
                    hyp = self.m.st().app(hyp, u);
                }
                let rest = self.apply_core(goal, hyp)?;
                if !rest.iter().all(|&g| self.m.is_assigned(g)) {
                    return err("mkCasesOnSameCtor: could not apply the alternative");
                }
                let a = self.m.instantiate_mvars(alt);
                let a = self.m.mk_lambda(&zs, a)?;
                self.m.set_lctx(s);
                e = self.m.st().app(e, a);
            }
            e = self.m.st().apps(e, &new_refls);
            let mut bs = params.clone();
            bs.push(motive);
            bs.extend(&is);
            bs.extend([x1, x2, heq]);
            bs.extend(&alts);
            Ok((self.m.mk_lambda(&bs, e)?, infos))
        })();
        self.m.set_lctx(saved);
        let (value, alt_infos) = r?;
        let ty = self.m.infer(value)?;
        let ty = self.m.instantiate_mvars(ty);
        let c = Const { name: decl, lparams, ty, kind: Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: false }, unsafe_: co.unsafe_ };
        let exported = self.same_ctor_export(decl);
        self.add_derived(c, exported, &["elabAsElim"])?;
        self.set_inline(decl, 0);
        let mi = crate::info::MatcherInfo {
            num_params: ind.nparams as u32,
            num_discrs: (ind.nindices + 3) as u32,
            alt_num_params: alt_infos.iter().map(|a| a.num_fields + a.has_unit_thunk as u32).collect(),
            alt_infos,
            uelim_pos: Some(0),
            discr_hnames: vec![None; 3],
            overlaps: Default::default(),
        };
        let rec = self.matcher_record(decl, &mi);
        self.m.info_mut().matchers.insert(decl, mi);
        self.pend_entry(rec);
        // `mkCasesOnSameCtor`'s `enableRealizationsForConst` (not the heterogeneous one's).
        self.enable_realizations(decl);
        Ok(())
    }
}
