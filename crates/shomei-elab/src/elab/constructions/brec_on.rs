//! Lean's `Meta/Constructions/BRecOn`: recursive hypotheses packed by `below`, and the course-of-values
//! recursor `brecOn.go`, its first projection `brecOn`, and its constructor equation.
use super::Elab;
use crate::core::Core;
use crate::env::{Const, Hints, Block, Kind};
use crate::expr::{BI, E, Expr};
use crate::level::{Level, LevelStore};
use crate::meta::{MKind, R, err};
use crate::modules::Exported;
use crate::name::Name;

impl<C: Core> Elab<C> {
    /// The recursors of `ind` (its own, then its nested occurrences' `rec_<i>`) with their `below` and `brecOn`
    /// names, `None` when `ind` has none (not recursive, or a proposition).
    fn recursive_construction_names(&mut self, ind: Name) -> R<Option<(usize, Vec<Name>, Vec<(Name, Name, Name)>)>> {
        let Some(c) = self.m.env_get(ind).cloned() else { return err("unknown inductive type") };
        let Kind::Induct { nparams, is_rec, all, nnested, .. } = &c.kind else { return err("not an inductive type") };
        if !is_rec {
            return Ok(None);
        }
        if self.type_former_level(c.ty)? == Some(LevelStore::ZERO) {
            return Ok(None);
        }
        let all = all.clone();
        let nested = if all.first() == Some(&ind) { *nnested } else { 0 };
        let mut names = vec![(self.m.st().names.str(ind, "rec"), self.m.st().names.str(ind, "below"), self.m.st().names.str(ind, "brecOn"))];
        for i in 1..=nested {
            names.push((self.m.st().names.str(ind, &format!("rec_{i}")), self.m.st().names.str(ind, &format!("below_{i}")), self.m.st().names.str(ind, &format!("brecOn_{i}"))));
        }
        Ok(Some((*nparams as usize, all, names)))
    }

    /// Lean's `mkBelow` for `ind`: the `below` of each of its recursors.
    pub(in crate::elab) fn add_belows(&mut self, ind: Name, exported: Exported) -> R<()> {
        let Some((np, _, names)) = self.recursive_construction_names(ind)? else { return Ok(()) };
        for &(rec, below, _) in &names {
            let c = self.below_from_rec(rec, np, below)?;
            self.add_derived(c, exported, &["reducible", "auxRecursor", "protected"])?;
        }
        Ok(())
    }

    /// Lean's `mkBRecOn` for `ind`, once every type of its block has its `below`: the `brecOn` of each of its
    /// recursors.
    pub(in crate::elab) fn add_brec_ons(&mut self, ind: Name, exported: Exported) -> R<()> {
        let Some((np, all, names)) = self.recursive_construction_names(ind)? else { return Ok(()) };
        for (rec, _, brec) in names {
            let saved = self.m.lctx();
            let r = self.brec_on_from_rec(rec, np, &all, brec, exported);
            self.m.set_lctx(saved);
            r?;
        }
        Ok(())
    }

    /// `buildBelowMinorPremise`: replace each induction hypothesis by a sort-valued hypothesis and pack its
    /// product with the original motive, abstracting any arguments of a higher-order recursive field.
    fn below_minor(&mut self, rlvl: Level, motives: &[Expr], ty: Expr) -> R<Expr> {
        let saved = self.m.lctx();
        let r = (|| {
            let (args, _) = self.telescope_locals(ty);
            let mut binders = Vec::new();
            let mut prods = Vec::new();
            for arg in args {
                let ty = self.m.infer(arg)?;
                let (xs, result) = self.telescope_locals(ty);
                if motives.contains(&self.m.st_ref().app_args(result).0) {
                    let sort = self.m.st().sort(rlvl);
                    let ty = self.m.mk_forall(&xs, sort)?;
                    let name = self.m.fdecl(self.m.fvar_id(arg)).name;
                    let new = self.m.push_local(name, ty, None, BI::Default, false);
                    let app = self.m.st().apps(new, &xs);
                    let prod = self.mk_pprod(result, app)?;
                    prods.push(self.m.mk_forall(&xs, prod)?);
                    binders.push(new);
                } else {
                    binders.push(arg);
                }
            }
            let packed = self.pprod_pack(rlvl, &prods)?;
            self.m.mk_lambda(&binders, packed)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `mkBelowFromRec`: eliminate the inductive into the sort of packed recursive hypotheses.
    fn below_from_rec(&mut self, rec: Name, np: usize, name: Name) -> R<Const> {
        let saved = self.m.lctx();
        let r = (|| {
            let c = self.m.env_get(rec).cloned().ok_or_else(|| crate::meta::Ex::error("unknown recursor"))?;
            let Kind::Rec { nmotives, nminors, .. } = c.kind else { return err("not a recursor") };
            let nm = nmotives as usize;
            let nn = nminors as usize;
            let us: Vec<Level> = c.lparams.iter().map(|&n| self.m.st().lv.param(n)).collect();
            let Some(&u) = us.first() else { return err("recursive recursor has no elimination universe") };
            let (xs, _) = self.telescope_locals(c.ty);
            let major = *xs.last().expect("recursor's major premise");
            let motives = &xs[np..np + nm];
            let major_ty = self.m.infer(major)?;
            let ilvl = self.m.get_level(major_ty)?;
            let rlvl = self.m.st().lv.max(ilvl, u);
            let mut levels = us.clone();
            levels[0] = self.m.st().lv.succ(rlvl);
            let f = self.m.st().cnst(rec, &levels);
            let mut value = self.m.st().apps(f, &xs[..np]);
            for &motive in motives {
                let inner = self.m.lctx();
                let ty = self.m.infer(motive)?;
                let (args, _) = self.telescope_locals(ty);
                let sort = self.m.st().sort(rlvl);
                let arg = self.m.mk_lambda(&args, sort)?;
                self.m.set_lctx(inner);
                value = self.m.st().app(value, arg);
            }
            for &minor in &xs[np + nm..np + nm + nn] {
                let ty = self.m.infer(minor)?;
                let arg = self.below_minor(rlvl, motives, ty)?;
                value = self.m.st().app(value, arg);
            }
            value = self.m.st().apps(value, &xs[np + nm + nn..]);
            let mut bs = xs[..np + nm].to_vec();
            bs.extend_from_slice(&xs[np + nm + nn..]);
            let sort = self.m.st().sort(rlvl);
            let ty = self.m.mk_forall(&bs, sort)?;
            let value = self.m.mk_lambda(&bs, value)?;
            Ok(Const { name, lparams: c.lparams, ty, kind: Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: false }, unsafe_: c.unsafe_ })
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `buildBRecOnMinorPremise`: the functional applied to a constructor and its packed hypotheses, paired
    /// with those hypotheses for the next recursive step.
    fn brec_minor(&mut self, rlvl: Level, motives: &[Expr], belows: &[Expr], fs: &[Expr], ty: Expr) -> R<Expr> {
        let saved = self.m.lctx();
        let r = (|| {
            let (args, result) = self.telescope_locals(ty);
            let mut binders = Vec::new();
            let mut prods = Vec::new();
            for arg in args {
                let ty = self.m.infer(arg)?;
                let (xs, result) = self.telescope_locals(ty);
                let (head, args) = self.m.st_ref().app_args(result);
                if let Some(i) = motives.iter().position(|m| *m == head) {
                    let args = args.to_vec();
                    let below = self.m.st().apps(belows[i], &args);
                    let prod = self.mk_pprod(result, below)?;
                    let ty = self.m.mk_forall(&xs, prod)?;
                    let name = self.m.fdecl(self.m.fvar_id(arg)).name;
                    let new = self.m.push_local(name, ty, None, BI::Default, false);
                    prods.push(new);
                    binders.push(new);
                } else {
                    binders.push(arg);
                }
            }
            let packed = self.pprod_mk(rlvl, &prods)?;
            let (head, args) = self.m.st_ref().app_args(result);
            let args = args.to_vec();
            let Some(i) = motives.iter().position(|m| *m == head) else { return err("minor premise result is not a motive") };
            let app = self.m.st().apps(fs[i], &args);
            let app = self.m.st().app(app, packed);
            let body = self.mk_pprod_mk(app, packed)?;
            self.m.mk_lambda(&binders, body)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `mkBRecOnFromRec`: a recursor into motive/below pairs, its first projection, and its equation by cases.
    fn brec_on_from_rec(&mut self, rec: Name, np: usize, all: &[Name], name: Name, exported: Exported) -> R<()> {
        let c = self.m.env_get(rec).cloned().ok_or_else(|| crate::meta::Ex::error("unknown recursor"))?;
        let Kind::Rec { nmotives, nminors, .. } = c.kind else { return err("not a recursor") };
        let nm = nmotives as usize;
        let nn = nminors as usize;
        let us: Vec<Level> = c.lparams.iter().map(|&n| self.m.st().lv.param(n)).collect();
        let Some(&u) = us.first() else { return err("recursive recursor has no elimination universe") };
        let (xs, result) = self.telescope_locals(c.ty);
        let major = *xs.last().expect("recursor's major premise");
        let motives = &xs[np..np + nm];
        let Some(idx) = motives.iter().position(|m| *m == self.m.st_ref().app_args(result).0) else { return err("recursor result is not a motive") };
        let major_ty = self.m.infer(major)?;
        let ilvl = self.m.get_level(major_ty)?;
        let rlvl = self.m.st().lv.max(ilvl, u);
        let mut belows = Vec::new();
        for i in 0..nm {
            let n = if let Some(&ind) = all.get(i) {
                self.m.st().names.str(ind, "below")
            } else {
                self.m.st().names.str(all[0], &format!("below_{}", i - all.len() + 1))
            };
            let f = self.m.st().cnst(n, &us);
            belows.push(self.m.st().apps(f, &xs[..np + nm]));
        }
        let mut fs = Vec::new();
        for (i, &motive) in motives.iter().enumerate() {
            let saved = self.m.lctx();
            let ty = self.m.infer(motive)?;
            let (mut args, _) = self.telescope_locals(ty);
            let ty = self.m.st().apps(belows[i], &args);
            let n = self.m.n("f");
            let f = self.m.push_local(n, ty, None, BI::Default, false);
            let body = self.m.st().apps(motive, &args);
            args.push(f);
            let ty = self.m.mk_forall(&args, body)?;
            self.m.set_lctx(saved);
            let n = self.m.n(&format!("F_{}", i + 1));
            fs.push(self.m.push_local(n, ty, None, BI::Default, false));
        }
        let mut levels = us.clone();
        levels[0] = rlvl;
        let f = self.m.st().cnst(rec, &levels);
        let mut value = self.m.st().apps(f, &xs[..np]);
        for (i, &motive) in motives.iter().enumerate() {
            let saved = self.m.lctx();
            let ty = self.m.infer(motive)?;
            let (args, _) = self.telescope_locals(ty);
            let a = self.m.st().apps(motive, &args);
            let b = self.m.st().apps(belows[i], &args);
            let prod = self.mk_pprod(a, b)?;
            let arg = self.m.mk_lambda(&args, prod)?;
            self.m.set_lctx(saved);
            value = self.m.st().app(value, arg);
        }
        for &minor in &xs[np + nm..np + nm + nn] {
            let ty = self.m.infer(minor)?;
            let arg = self.brec_minor(rlvl, motives, &belows, &fs, ty)?;
            value = self.m.st().app(value, arg);
        }
        value = self.m.st().apps(value, &xs[np + nm + nn..]);
        let mut args = xs[..np + nm].to_vec();
        args.extend_from_slice(&xs[np + nm + nn..]);
        args.extend_from_slice(&fs);
        let major_args = &xs[np + nm + nn..];
        let motive_app = self.m.st().apps(motives[idx], major_args);
        let below_app = self.m.st().apps(belows[idx], major_args);
        let prod = self.mk_pprod(motive_app, below_app)?;
        let ty = self.m.mk_forall(&args, prod)?;
        let value = self.m.mk_lambda(&args, value)?;
        let go = self.m.st().names.str(name, "go");
        self.add_derived(Const { name: go, lparams: c.lparams.clone(), ty, kind: Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: false }, unsafe_: c.unsafe_ }, exported, &["reducible", "protected"])?;
        let f = self.m.st().cnst(go, &us);
        let go_app = self.m.st().apps(f, &args);
        let body = self.mk_pprod_fst_m(go_app)?;
        let value = self.m.mk_lambda(&args, body)?;
        let ty = self.m.mk_forall(&args, motive_app)?;
        self.add_derived(Const { name, lparams: c.lparams.clone(), ty, kind: Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: false }, unsafe_: c.unsafe_ }, exported, &["reducible", "auxRecursor", "protected"])?;
        let f = self.m.st().cnst(name, &us);
        let lhs = self.m.st().apps(f, &args);
        let rhs = self.m.st().apps(fs[idx], major_args);
        let below = self.mk_pprod_snd_m(go_app)?;
        let rhs = self.m.st().app(rhs, below);
        let ty = self.mk_eq(lhs, rhs)?;
        let goal = self.m.new_mvar(ty, MKind::SyntheticOpaque);
        let g = self.mvar_id(goal);
        let cases = self.meta_cases(g, self.m.fvar_id(major), &[], false, None)?;
        for case in cases {
            let ty = self.goal_type(case.g);
            let (_, sides) = self.m.st_ref().app_args(ty);
            let lhs = sides[sides.len() - 2];
            let proof = self.eq_refl_of(lhs)?;
            self.m.assign(case.g, proof);
        }
        let value = self.m.instantiate_mvars(goal);
        let value = self.m.mk_lambda(&args, value)?;
        let ty = self.m.mk_forall(&args, ty)?;
        let eq = self.m.st().names.str(name, "eq");
        let kind = if c.unsafe_ { Kind::Def { value, hints: Hints::Opaque, all: Block::Alone, partial: false } } else { Kind::Thm { value: value.into(), all: Block::Alone } };
        self.add_derived(Const { name: eq, lparams: c.lparams, ty, kind, unsafe_: c.unsafe_ }, exported, &["protected"])
    }
}
