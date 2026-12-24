//! Lean's Meta-level case analysis on goals (`Meta/RecursorInfo`, `Meta/Tactic/Induction`, `Meta/Tactic/Cases`),
//! which the match compiler builds matchers with. The `cases` tactic follows the tactic framework's eliminator
//! path instead (`induction.rs`).
use super::Elab;
use super::goal::FVarSubst;
use crate::core::Core;
use crate::env::{Block, Kind};
use crate::expr::{BI, E, Expr};
use crate::level::Level;
use crate::meta::{MKind, R, err};
use crate::name::Name;

/// Where a recursor takes a universe level from (Lean's `RecursorUnivLevelPos`).
#[derive(Clone, Copy, PartialEq)]
enum UnivPos {
    Motive,
    MajorType(usize),
}

/// Lean's `RecursorInfo`.
struct RecursorInfo {
    name: Name,
    type_name: Name,
    univ_pos: Vec<UnivPos>,
    dep_elim: bool,
    num_args: usize,
    major_pos: usize,
    /// The positions of the recursor's parameters in the major premise's type, `None` for an instance.
    params_pos: Vec<Option<usize>>,
    indices_pos: Vec<usize>,
    produce_motive: Vec<bool>,
}

impl RecursorInfo {
    fn first_index_pos(&self) -> usize {
        self.major_pos - self.indices_pos.len()
    }
}

/// Lean's `InductionSubgoal`, with the constructor of a `CasesSubgoal` (`None` for the catch-all of a sparse
/// case analysis).
pub(super) struct CasesSubgoal {
    pub g: u32,
    pub fields: Vec<Expr>,
    pub subst: FVarSubst,
    pub ctor: Option<Name>,
}

/// Lean's `GeneralizeIndicesSubgoal`.
pub(super) struct GeneralizeIndices {
    pub(super) g: u32,
    pub(super) indices: Vec<u32>,
    pub(super) fvar: u32,
    num_eqs: usize,
}

impl<C: Core> Elab<C> {
    /// `FVarSubst.apply`: each substituted variable replaced by its value.
    pub(super) fn fsub_apply(&mut self, s: &FVarSubst, e: Expr) -> Expr {
        if s.is_empty() || !self.m.st_ref().has_fvar(e) {
            return e;
        }
        let mut cache = rustc_hash::FxHashMap::default();
        self.fsub_go(s, e, &mut cache)
    }
    fn fsub_go(&mut self, s: &FVarSubst, e: Expr, cache: &mut rustc_hash::FxHashMap<Expr, Expr>) -> Expr {
        if !self.m.st_ref().has_fvar(e) {
            return e;
        }
        if let Some(&r) = cache.get(&e) {
            return r;
        }
        let r = match self.m.st_ref().get(e) {
            E::FVar(x) => s.get(&x).copied().unwrap_or(e),
            E::App(f, a) => {
                let (f2, a2) = (self.fsub_go(s, f, cache), self.fsub_go(s, a, cache));
                if (f2, a2) == (f, a) { e } else { self.m.st().app(f2, a2) }
            }
            E::Lam(n, bi, t, b) => {
                let (t2, b2) = (self.fsub_go(s, t, cache), self.fsub_go(s, b, cache));
                if (t2, b2) == (t, b) { e } else { self.m.st().lam(n, bi, t2, b2) }
            }
            E::Pi(n, bi, t, b) => {
                let (t2, b2) = (self.fsub_go(s, t, cache), self.fsub_go(s, b, cache));
                if (t2, b2) == (t, b) { e } else { self.m.st().pi(n, bi, t2, b2) }
            }
            E::Let(n, t, v, b, nd) => {
                let (t2, v2, b2) = (self.fsub_go(s, t, cache), self.fsub_go(s, v, cache), self.fsub_go(s, b, cache));
                if (t2, v2, b2) == (t, v, b) { e } else { self.m.st().mk(E::Let(n, t2, v2, b2, nd)) }
            }
            E::Proj(sn, i, x) => {
                let x2 = self.fsub_go(s, x, cache);
                if x2 == x { e } else { self.m.st().mk(E::Proj(sn, i, x2)) }
            }
            E::MData(kv, x) => {
                let x2 = self.fsub_go(s, x, cache);
                if x2 == x { e } else { self.m.st().mk(E::MData(kv, x2)) }
            }
            _ => e,
        };
        cache.insert(e, r);
        r
    }

    /// `FVarSubst.get`: the value of `x`, or `x` itself.
    /// `FVarSubst.insert`: `x ↦ v`, unless `x` is mapped already; the values mentioning `x` get `v` in its place, so
    /// that the substitution stays idempotent.
    pub(super) fn fsub_insert(&mut self, s: &mut FVarSubst, x: u32, v: Expr) {
        if s.contains_key(&x) {
            return;
        }
        let mut one = FVarSubst::default();
        one.insert(x, v);
        let keys: Vec<u32> = s.keys().copied().collect();
        for k in keys {
            let e = s[&k];
            let e2 = self.fsub_apply(&one, e);
            if e2 != e {
                s.insert(k, e2);
            }
        }
        s.insert(x, v);
    }

    pub(super) fn fsub_get(&mut self, s: &FVarSubst, x: u32) -> Expr {
        match s.get(&x) {
            Some(&v) => v,
            None => self.m.st().fvar(x),
        }
    }

    /// `forallTelescopeReducing` over a constant's type: its binders as new locals and the body.
    pub(super) fn telescope_reducing(&mut self, mut t: Expr) -> R<(Vec<Expr>, Expr)> {
        let mut xs = Vec::new();
        loop {
            if !matches!(self.m.st_ref().get(t), E::Pi(..)) {
                let w = self.m.whnf(t)?;
                if !matches!(self.m.st_ref().get(w), E::Pi(..)) {
                    return Ok((xs, t));
                }
                t = w;
            }
            let E::Pi(n, bi, d, b) = self.m.st_ref().get(t) else { unreachable!() };
            let x = self.m.push_local(n, d, None, bi, false);
            xs.push(x);
            t = self.m.st().instantiate1(b, x);
        }
    }

    /// Lean's `mkRecursorInfo` for a recursor without a `[recursor]` attribute: the major premise is the
    /// one its auxiliary recursor kind places (`casesOn`), else the last argument of the motive.
    fn recursor_info(&mut self, rec: Name) -> R<RecursorInfo> {
        let Some(c) = self.m.find(rec) else { return err("induction: unknown recursor") };
        let (rec_ty, rec_lparams) = (c.ty, c.lparams.clone());
        let saved = self.m.lctx();
        let r = (|| {
            let major_pos_aux = self.aux_recursor_major_pos(rec);
            let (xs, ty) = self.telescope_reducing(rec_ty)?;
            let (motive, motive_args) = self.m.st_ref().app_args(ty);
            let motive_args = motive_args.to_vec();
            if !matches!(self.m.st_ref().get(motive), E::FVar(_)) || !motive_args.iter().all(|&a| matches!(self.m.st_ref().get(a), E::FVar(_))) {
                return err("invalid user defined recursor: result type must be of the form `C t`");
            }
            let num_params = xs.iter().position(|&x| x == motive).unwrap_or(xs.len());
            let (major, major_pos, dep_elim) = match major_pos_aux {
                Some(p) => (xs[p], p, motive_args.contains(&xs[p])),
                None => {
                    let Some(&major) = motive_args.last() else { return err("invalid user defined recursor: no major premise") };
                    let Some(p) = xs.iter().position(|&x| x == major) else { return err("ill-formed recursor") };
                    (major, p, true)
                }
            };
            let num_indices = if dep_elim { motive_args.len() - 1 } else { motive_args.len() };
            if major_pos < num_indices {
                return err("invalid user defined recursor: indices must occur before major premise");
            }
            let major_ty = self.m.infer(major)?;
            let (i, iargs) = self.m.st_ref().app_args(major_ty);
            let iargs = iargs.to_vec();
            let E::Const(iname, ilevels) = self.m.st_ref().get(i) else { return err("invalid user defined recursor: major premise type") };
            let ilevels: Vec<Level> = self.m.st_ref().lv.list_get(ilevels).to_vec();
            let mut params_pos = Vec::new();
            for &x in &xs[..num_params] {
                match iargs.iter().position(|&a| a == x) {
                    Some(j) => params_pos.push(Some(j)),
                    None => {
                        let E::FVar(id) = self.m.st_ref().get(x) else { unreachable!() };
                        if self.m.fdecl(id).bi == BI::Inst {
                            params_pos.push(None);
                        } else {
                            return err("invalid user defined recursor: major premise type does not contain the parameter");
                        }
                    }
                }
            }
            let mut indices_pos = Vec::new();
            for k in 0..num_indices {
                let x = xs[major_pos - num_indices + k];
                match iargs.iter().position(|&a| a == x) {
                    Some(j) => indices_pos.push(j),
                    None => return err("invalid user defined recursor: major premise type does not contain the index"),
                }
            }
            let motive_ty = self.m.infer(motive)?;
            let (_, motive_res) = self.telescope_reducing(motive_ty)?;
            let E::Sort(motive_lvl) = self.m.st_ref().get(motive_res) else { return err("invalid user defined recursor: motive") };
            let mut univ_pos = Vec::new();
            for &p in &rec_lparams {
                let pl = self.m.st().lv.param(p);
                if motive_lvl == pl {
                    univ_pos.push(UnivPos::Motive);
                } else {
                    match ilevels.iter().position(|&u| u == pl) {
                        Some(k) => univ_pos.push(UnivPos::MajorType(k)),
                        None => return err("invalid user defined recursor: universe level parameter"),
                    }
                }
            }
            let mut produce_motive = Vec::new();
            for (k, &x) in xs.iter().enumerate() {
                if k < num_params + 1 || (major_pos - num_indices <= k && k <= major_pos) {
                    continue;
                }
                let xt = self.m.infer(x)?;
                let (_, res) = self.telescope_reducing(xt)?;
                let (h, _) = self.m.st_ref().app_args(res);
                produce_motive.push(h == motive);
            }
            Ok(RecursorInfo { name: rec, type_name: iname, univ_pos, dep_elim, num_args: xs.len(), major_pos, params_pos, indices_pos, produce_motive })
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `getMajorPosIfAuxRecursor?`: the major premise of `I.casesOn`, `I.recOn` and `I.brecOn`.
    fn aux_recursor_major_pos(&mut self, rec: Name) -> Option<usize> {
        let names = &self.m.st_ref().names;
        let crate::name::Part::Str(s) = names.part(rec) else { return None };
        let s = names.sym_str(s).to_string();
        if s != "casesOn" && s != "recOn" && s != "brecOn" {
            return None;
        }
        let p = self.m.st_ref().names.prefix(rec);
        let rn = self.m.st().names.str(p, "rec");
        let Some(Kind::Rec { nparams, nindices, nmotives, .. }) = self.m.const_kind(rn).cloned() else { return None };
        Some((nparams + nindices + if s == "casesOn" { 1 } else { nmotives }) as usize)
    }

    /// `whnfForall`.
    fn whnf_forall(&mut self, t: Expr) -> R<Expr> {
        let w = self.m.whnf(t)?;
        Ok(if matches!(self.m.st_ref().get(w), E::Pi(..)) { w } else { t })
    }

    /// Lean's `getTargetArity`.
    fn target_arity(&mut self, t: Expr) -> usize {
        match self.m.st_ref().get(t) {
            E::MData(_, b) => self.target_arity(b),
            E::Pi(_, _, _, b) => self.target_arity(b) + 1,
            E::App(..) => {
                if self.m.st_ref().is_head_beta_target(t) {
                    let t2 = self.m.st().head_beta(t);
                    self.target_arity(t2)
                } else {
                    0
                }
            }
            _ => 0,
        }
    }

    /// The type of `x`, reduced until its head is the inductive type `ty` (Lean's `whnfUntil`).
    fn whnf_until(&mut self, t: Expr, ty: Name) -> R<Option<Expr>> {
        let t = self.m.instantiate_mvars(t);
        if self.m.st_ref().head_const(t) == Some(ty) {
            return Ok(Some(t));
        }
        let w = self.m.whnf(t)?;
        Ok((self.m.st_ref().head_const(w) == Some(ty)).then_some(w))
    }

    /// Lean's `MVarId.induction` with the recursor `rec`, the fields of each minor premise named by `names`
    /// (`(explicit, names)`, names for the explicit fields only unless `explicit`).
    pub(super) fn meta_induction(&mut self, g: u32, major: u32, rec: Name, names: &[(bool, Vec<Name>)]) -> R<Vec<CasesSubgoal>> {
        self.goal_type(g);
        let ri = self.recursor_info(rec)?;
        let major_ty = self.m.fdecl(major).ty;
        let Some(major_ty) = self.whnf_until(major_ty, ri.type_name)? else { return err("induction: unexpected major premise type") };
        let (_, args) = self.m.st_ref().app_args(major_ty);
        let args = args.to_vec();
        if ri.params_pos.iter().flatten().any(|&p| p >= args.len()) {
            return err("induction: major premise type is ill-formed");
        }
        let mut indices = Vec::new();
        for &p in &ri.indices_pos {
            let Some(&a) = args.get(p) else { return err("induction: major premise type is ill-formed") };
            let E::FVar(x) = self.m.st_ref().get(a) else { return err("induction: major premise type index is not a variable") };
            indices.push(x);
        }
        let target = self.goal_type(g);
        if !ri.dep_elim && self.depends_on(target, major) {
            return err("induction: recursor does not support dependent elimination");
        }
        let mut to_revert = indices.clone();
        to_revert.push(major);
        let (reverted, g) = self.revert(g, &to_revert, true)?;
        let (indices2, g) = self.intro_n(g, indices.len(), &[], false, true)?;
        let (major2, g) = self.intro_n(g, 1, &[], false, true)?;
        let major2 = major2[0];
        let mut base = FVarSubst::default();
        let m2 = self.m.st().fvar(major2);
        self.fsub_insert(&mut base, major, m2);
        for (k, &x) in indices.iter().enumerate() {
            let i2 = self.m.st().fvar(indices2[k]);
            self.fsub_insert(&mut base, x, i2);
        }
        let indices: Vec<Expr> = indices2.iter().map(|&x| self.m.st().fvar(x)).collect();
        let major = self.m.st().fvar(major2);
        let recursor = self.recursor_app_prefix(g, major2, &ri, &indices)?;
        self.induction_finalize(g, &ri, &reverted, major, &indices, base, recursor, names)
    }

    /// Lean's `mkRecursorAppPrefix`: the recursor applied to the parameters and the motive, which abstracts the
    /// major premise and the indices in the target.
    fn recursor_app_prefix(&mut self, g: u32, major: u32, ri: &RecursorInfo, indices: &[Expr]) -> R<Expr> {
        let target = self.goal_type(g);
        let tl = self.m.get_level(target)?;
        let tl = self.m.normalize_level(tl);
        let major_ty = self.m.fdecl(major).ty;
        let Some(major_ty) = self.whnf_until(major_ty, ri.type_name)? else { return err("induction: unexpected major premise type") };
        let (f, args) = self.m.st_ref().app_args(major_ty);
        let args = args.to_vec();
        let E::Const(_, fl) = self.m.st_ref().get(f) else { return err("induction: major premise is not of the form (C ...)") };
        let fl: Vec<Level> = self.m.st_ref().lv.list_get(fl).to_vec();
        let mut levels = Vec::new();
        let mut found_target = false;
        for &p in &ri.univ_pos {
            match p {
                UnivPos::Motive => {
                    levels.push(tl);
                    found_target = true;
                }
                UnivPos::MajorType(k) => match fl.get(k) {
                    Some(&l) => levels.push(l),
                    None => return err("induction: ill-formed recursor"),
                },
            }
        }
        if !found_target && !self.m.st_ref().lv.is_zero(tl) {
            use crate::meta::msg_data::MsgData;
            let msg = crate::md!["recursor `", MsgData::Name(ri.name), "` can only eliminate into `Prop`"];
            return self.throw_named("lean.propRecLargeElim", MsgData::tactic_ex("induction", g, msg));
        }
        let mut recursor = self.m.st().cnst(ri.name, &levels);
        for &p in &ri.params_pos {
            match p {
                Some(k) => recursor = self.m.st().app(recursor, args[k]),
                None => {
                    let rt = self.m.infer(recursor)?;
                    let rt = self.whnf_forall(rt)?;
                    let E::Pi(_, _, d, _) = self.m.st_ref().get(rt) else { return err("induction: ill-formed recursor") };
                    let Some(inst) = self.m.synth_instance(d)? else { return err("induction: failed to generate type class instance parameter") };
                    recursor = self.m.st().app(recursor, inst);
                }
            }
        }
        let mut motive = target;
        if ri.dep_elim {
            let mt = self.m.fdecl(major).ty;
            let body = self.m.st().abstract_fvars(target, &[major]);
            let x = self.m.n("x");
            motive = self.m.st().lam(x, BI::Default, mt, body);
        }
        let motive = self.m.mk_lambda(indices, motive)?;
        Ok(self.m.st().app(recursor, motive))
    }

    /// Lean's `Induction.finalize`: the recursor applied to the indices, the major premise and a new goal for each
    /// minor premise, with its fields and the reverted variables introduced.
    #[allow(clippy::too_many_arguments)]
    fn induction_finalize(&mut self, g: u32, ri: &RecursorInfo, reverted: &[u32], major: Expr, indices: &[Expr], base: FVarSubst, mut recursor: Expr, names: &[(bool, Vec<Name>)]) -> R<Vec<CasesSubgoal>> {
        let target = self.goal_type(g);
        let initial_arity = self.target_arity(target);
        let mut rt = self.m.infer(recursor)?;
        let num_minors = ri.produce_motive.len();
        let E::FVar(major_id) = self.m.st_ref().get(major) else { unreachable!() };
        let mut pos = ri.params_pos.len() + 1;
        let mut minor_idx = 0;
        let mut consumed_major = false;
        let mut subgoals = Vec::new();
        loop {
            self.goal_type(g);
            rt = self.whnf_forall(rt)?;
            let E::Pi(name, bi, d, b) = self.m.st_ref().get(rt) else { break };
            if pos >= ri.num_args {
                break;
            }
            if pos == ri.first_index_pos() {
                for &ix in indices {
                    recursor = self.m.st().app(recursor, ix);
                    rt = self.whnf_forall(rt)?;
                    let E::Pi(_, _, _, b) = self.m.st_ref().get(rt) else { return err("induction: ill-formed recursor") };
                    rt = self.m.st().instantiate1(b, ix);
                }
                rt = self.whnf_forall(rt)?;
                let E::Pi(_, _, _, b) = self.m.st_ref().get(rt) else { return err("induction: ill-formed recursor") };
                recursor = self.m.st().app(recursor, major);
                rt = self.m.st().instantiate1(b, major);
                consumed_major = true;
                pos += 1 + indices.len();
                continue;
            }
            if minor_idx >= num_minors {
                return err("induction: ill-formed recursor");
            }
            let d = self.m.st().head_beta(d);
            let parent_tag = self.m.mdecl(g).user_name;
            let tag = if num_minors == 1 {
                parent_tag
            } else {
                super::hygiene::append_tag(&mut self.m.st().names, parent_tag, name)
            };
            if bi == BI::Inst && names.is_empty() {
                let inst = match self.m.synth_instance(d)? {
                    Some(i) => i,
                    None => {
                        let mv = self.m.new_mvar_named(d, MKind::SyntheticOpaque, tag);
                        subgoals.push(CasesSubgoal { g: self.mvar_id(mv), fields: Vec::new(), subst: FVarSubst::default(), ctor: None });
                        mv
                    }
                };
                recursor = self.m.st().app(recursor, inst);
                rt = self.m.st().instantiate1(b, inst);
                pos += 1;
                minor_idx += 1;
                continue;
            }
            let arity = self.target_arity(d);
            if arity < initial_arity {
                return err("induction: ill-formed recursor");
            }
            let nparams = arity - initial_arity;
            let nextra = reverted.len() - indices.len() - 1;
            let mv = self.m.new_mvar_named(d, MKind::SyntheticOpaque, tag);
            recursor = self.m.st().app(recursor, mv);
            rt = self.m.st().instantiate1(b, mv);
            let g2 = self.try_clear(self.mvar_id(mv), major_id);
            let (explicit, given) = names.get(minor_idx).cloned().unwrap_or_default();
            let (fields, g2) = self.intro_n(g2, nparams, &given, !explicit, false)?;
            let (extra, g2) = self.intro_n(g2, nextra, &[], false, true)?;
            let mut subst = base.clone();
            for (k, &r) in reverted.iter().enumerate() {
                if k >= indices.len() + 1 {
                    let e = self.m.st().fvar(extra[k - indices.len() - 1]);
                    self.fsub_insert(&mut subst, r, e);
                }
            }
            let fields = fields.iter().map(|&x| self.m.st().fvar(x)).collect();
            subgoals.push(CasesSubgoal { g: g2, fields, subst, ctor: None });
            pos += 1;
            minor_idx += 1;
        }
        if !consumed_major {
            return err("induction: ill-formed recursor");
        }
        self.goal_type(g);
        self.m.assign(g, recursor);
        Ok(subgoals)
    }

    /// Lean's `mkEqAndProof`: `lhs = rhs` and `Eq.refl lhs` when the types agree, else `HEq`.
    pub(super) fn eq_and_proof(&mut self, lhs: Expr, rhs: Expr) -> R<(Expr, Expr)> {
        let lt = self.m.infer(lhs)?;
        let rt = self.m.infer(rhs)?;
        let u = self.m.get_level(lt)?;
        if self.m.is_def_eq(lt, rt)? {
            Ok((self.mk_const_app("Eq", &[u], &[lt, lhs, rhs]), self.mk_const_app("Eq.refl", &[u], &[lt, lhs])))
        } else {
            Ok((self.mk_const_app("HEq", &[u], &[lt, lhs, rt, rhs]), self.mk_const_app("HEq.refl", &[u], &[lt, lhs])))
        }
    }

    /// Lean's `generalizeIndices`: `Ctx, j' : J, h' : I A j' ⊢ j = j' → x = h' → T`, the indices and `x`
    /// generalized with their equations.
    fn generalize_indices(&mut self, g: u32, x: u32) -> R<GeneralizeIndices> {
        self.goal_type(g);
        let lctx = self.m.lctx();
        let var_name = self.m.local_name(lctx, x);
        let e = self.m.st().fvar(x);
        let ty = self.m.fdecl(x).ty;
        let ty = self.m.whnf(ty)?;
        self.generalize_indices_of(g, e, ty, var_name)
    }

    /// Lean's `generalizeIndices'`: the same of the term `e`, of the type `ty` in weak head normal form.
    pub(super) fn generalize_indices_of(&mut self, g: u32, e: Expr, ty: Expr, var_name: Name) -> R<GeneralizeIndices> {
        let target = self.goal_type(g);
        let lctx = self.m.lctx();
        let (f, args) = self.m.st_ref().app_args(ty);
        let args = args.to_vec();
        let Some(Kind::Induct { nparams, nindices, .. }) = self.m.st_ref().head_const(ty).and_then(|c| self.m.const_kind(c)).cloned() else {
            return err("generalizeIndices: inductive type expected");
        };
        let (nparams, nindices) = (nparams as usize, nindices as usize);
        if nindices == 0 {
            return err("generalizeIndices: indexed inductive type expected");
        }
        if args.len() != nparams + nindices {
            return err("generalizeIndices: ill-formed inductive datatype");
        }
        let indices = &args[nparams..];
        let ia = self.m.st().apps(f, &args[..nparams]);
        let ia_ty = self.m.infer(ia)?;
        let r = (|| {
            let (new_indices, _) = self.telescope_reducing(ia_ty)?;
            let new_ty = self.m.st().apps(ia, &new_indices);
            let hp = self.m.push_local(var_name, new_ty, None, BI::Default, false);
            let mut eqs = Vec::new();
            let mut refls = Vec::new();
            let hn = self.m.n("h");
            for (k, &ix) in indices.iter().enumerate() {
                let (t, rf) = self.eq_and_proof(ix, new_indices[k])?;
                eqs.push(self.m.push_local(hn, t, None, BI::Default, false));
                refls.push(rf);
            }
            let (t, rf) = self.eq_and_proof(e, hp)?;
            eqs.push(self.m.push_local(hn, t, None, BI::Default, false));
            refls.push(rf);
            let aux = self.m.mk_forall(&eqs, target)?;
            let aux = self.m.mk_forall(&[hp], aux)?;
            let aux = self.m.mk_forall(&new_indices, aux)?;
            Ok((aux, refls, new_indices.len(), eqs.len()))
        })();
        self.m.set_lctx(lctx);
        let (aux, refls, ni, num_eqs) = r?;
        let nm = self.new_goal_of(g, aux);
        let v = self.m.st().apps(nm, indices);
        let v = self.m.st().app(v, e);
        let v = self.m.st().apps(v, &refls);
        self.m.assign(g, v);
        let (indices, g) = self.intro_n(self.mvar_id(nm), ni, &[], false, true)?;
        let (h, g) = self.intro_n(g, 1, &[], false, true)?;
        Ok(GeneralizeIndices { g, indices, fvar: h[0], num_eqs })
    }

    /// Lean's `Cases.cases`: `x` split by its type's `casesOn` (`Nat.casesAuxOn` for `Nat` when `nat_aux`), or by
    /// a sparse `casesOn` with arms for `interesting` and a catch-all when given and fewer than all constructors;
    /// the fields named by `names` as in `meta_induction`.
    pub(super) fn meta_cases(&mut self, g: u32, x: u32, names: &[(bool, Vec<Name>)], nat_aux: bool, interesting: Option<&[Name]>) -> R<Vec<CasesSubgoal>> {
        // `throwNestedTacticEx`.
        match self.meta_cases_core(g, x, names, nat_aux, interesting) {
            Err(ex) if ex.is_error() => {
                let Ok(e) = ex.into_error() else { unreachable!("an error") };
                self.throw_msg(crate::md!["Tactic `cases` failed with a nested error:\n", crate::meta::msg_data::MsgData::Captured(e)])
            }
            r => r,
        }
    }

    fn meta_cases_core(&mut self, g: u32, x: u32, names: &[(bool, Vec<Name>)], nat_aux: bool, interesting: Option<&[Name]>) -> R<Vec<CasesSubgoal>> {
        self.goal_type(g);
        let ty = self.m.fdecl(x).ty;
        let ty = self.m.whnf(ty)?;
        let args = self.m.st_ref().app_args(ty).1.to_vec();
        let nargs = args.len();
        let not_applicable = |me: &mut Self| me.throw_tactic_ex("cases", g, "not applicable to the given hypothesis".into());
        let Some(ind) = self.m.st_ref().head_const(ty) else { return not_applicable(self) };
        let Some(Kind::Induct { nparams, nindices, ctors, .. }) = self.m.const_kind(ind).cloned() else {
            return not_applicable(self);
        };
        let cases_on = self.m.st().names.str(ind, "casesOn");
        if nargs != (nparams + nindices) as usize || self.m.find(cases_on).is_none() {
            return not_applicable(self);
        }
        if self.indep_indices(x, &args[nparams as usize..]) {
            return self.induction_cases_on(g, x, ind, &ctors, names, nat_aux, interesting);
        }
        let s1 = self.generalize_indices(g, x)?;
        let s2 = self.induction_cases_on(s1.g, s1.fvar, ind, &ctors, names, false, interesting)?;
        let s2 = self.elim_aux_indices(&s1, s2);
        let mut out = Vec::new();
        for s in s2 {
            if let Some((g, subst)) = self.unify_eqs(s1.num_eqs, s.g, s.subst, s.ctor)? {
                let fields = s.fields.iter().map(|&f| self.fsub_apply(&subst, f)).collect();
                out.push(CasesSubgoal { g, fields, subst, ctor: s.ctor });
            }
        }
        Ok(out)
    }

    /// Lean's `hasIndepIndices`: no indices, or distinct variables such that every other declaration depends on
    /// some variable that is not an index (Lean's `findLocalDeclDependsOn` with the predicate "not an index"; a
    /// declaration with a closed type fails it, so with indices `cases` nearly always generalizes them).
    fn indep_indices(&mut self, x: u32, indices: &[Expr]) -> bool {
        if indices.is_empty() {
            return true;
        }
        let mut ids = Vec::new();
        for &ix in indices {
            let E::FVar(i) = self.m.st_ref().get(ix) else { return false };
            if ids.contains(&i) {
                return false;
            }
            ids.push(i);
        }
        let lctx = self.m.lctx();
        for y in self.m.ctx_fvars(lctx) {
            if y == x || ids.contains(&y) {
                continue;
            }
            let d = self.m.fdecl(y);
            let (t, v) = (d.ty, d.visible_value());
            if !(self.depends_on_non(t, &ids) || v.is_some_and(|v| self.depends_on_non(v, &ids))) {
                return false;
            }
        }
        true
    }

    /// Lean's `DependsOn.main` with the predicate "not in `ids`": a variable outside `ids` occurs in `e`, or an
    /// unassigned metavariable of `e` has one in its context.
    fn depends_on_non(&mut self, e: Expr, ids: &[u32]) -> bool {
        let e = self.m.instantiate_mvars(e);
        let mut seen = rustc_hash::FxHashSet::default();
        let mut todo = vec![e];
        while let Some(e) = todo.pop() {
            if !(self.m.st_ref().has_fvar(e) || self.m.st_ref().has_mvar(e)) || !seen.insert(e) {
                continue;
            }
            match self.m.st_ref().get(e) {
                E::FVar(y) => {
                    if !ids.contains(&y) {
                        return true;
                    }
                }
                E::MVar(m) => {
                    let lctx = self.m.mdecl(m).lctx.clone();
                    if self.m.ctx_fvars(lctx).iter().any(|y| !ids.contains(y)) {
                        return true;
                    }
                }
                E::App(f, a) => todo.extend([a, f]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([b, t]),
                E::Let(_, t, v, b, _) => todo.extend([b, v, t]),
                E::Proj(_, _, a) | E::MData(_, a) => todo.push(a),
                _ => {}
            }
        }
        false
    }

    /// Lean's `elimAuxIndices`: the generalized indices cleared where they became variables.
    fn elim_aux_indices(&mut self, s1: &GeneralizeIndices, s2: Vec<CasesSubgoal>) -> Vec<CasesSubgoal> {
        s2.into_iter()
            .map(|mut s| {
                for &ix in &s1.indices {
                    let v = self.fsub_get(&s.subst, ix);
                    if let E::FVar(ix2) = self.m.st_ref().get(v) {
                        let st = self.m.save();
                        match self.clear(s.g, ix2) {
                            Ok(g) => {
                                s.g = g;
                                s.subst.remove(&ix);
                            }
                            Err(_) => self.m.restore(st),
                        }
                    }
                }
                s
            })
            .collect()
    }

    /// Lean's `inductionCasesOn`: `induction` with `I.casesOn` (or a sparse one), each subgoal given its
    /// constructor and the substitution of `x` by the constructor applied to the fields.
    #[allow(clippy::too_many_arguments)]
    fn induction_cases_on(&mut self, g: u32, x: u32, ind: Name, ctors: &[Name], names: &[(bool, Vec<Name>)], nat_aux: bool, interesting: Option<&[Name]>) -> R<Vec<CasesSubgoal>> {
        self.goal_type(g);
        let xt = self.m.fdecl(x).ty;
        let w = self.m.whnf(xt)?;
        let (f, args) = self.m.st_ref().app_args(w);
        let args = args.to_vec();
        let E::Const(_, us) = self.m.st_ref().get(f) else { return err("cases: inductive type expected") };
        let us: Vec<Level> = self.m.st_ref().lv.list_get(us).to_vec();
        let Some(Kind::Induct { nparams, .. }) = self.m.const_kind(ind).cloned() else { unreachable!() };
        let params = args[..nparams as usize].to_vec();
        if let Some(interesting) = interesting {
            let hnb = self.m.n("Nat.hasNotBit");
            let has_ne = self.m.find(hnb).is_some();
            let ctor_idx = self.m.st().names.str(ind, "ctorIdx");
            let has_ctor_idx = self.m.find(ctor_idx).is_some();
            if has_ne && has_ctor_idx && !interesting.is_empty() && interesting.len() < ctors.len() {
                let cases_on = self.mk_sparse_cases_on(ind, interesting)?;
                let s = self.meta_induction(g, x, cases_on, names)?;
                return Ok(self.to_cases_subgoals(s, interesting, x, &us, &params));
            }
        }
        let nat = self.m.n("Nat");
        let aux = self.m.n("Nat.casesAuxOn");
        let cases_on = if nat_aux && ind == nat && self.m.find(aux).is_some() { aux } else { self.m.st().names.str(ind, "casesOn") };
        let s = self.meta_induction(g, x, cases_on, names)?;
        Ok(self.to_cases_subgoals(s, ctors, x, &us, &params))
    }

    /// Lean's `toCasesSubgoals`.
    fn to_cases_subgoals(&mut self, s: Vec<CasesSubgoal>, ctors: &[Name], x: u32, us: &[Level], params: &[Expr]) -> Vec<CasesSubgoal> {
        s.into_iter()
            .enumerate()
            .map(|(k, mut s)| {
                if let Some(&c) = ctors.get(k) {
                    let ca = self.m.st().cnst(c, us);
                    let ca = self.m.st().apps(ca, params);
                    let ca = self.m.st().apps(ca, &s.fields);
                    s.subst.remove(&x);
                    self.fsub_insert(&mut s.subst, x, ca);
                    s.ctor = Some(c);
                }
                s
            })
            .collect()
    }

    /// Lean's `mkSparseCasesOn`: a `casesOn` with arms for the constructors `ctors` and a catch-all taking
    /// `Nat.hasNotBit mask (I.ctorIdx …)`, reused when the module made one for the same constructors.
    pub(super) fn mk_sparse_cases_on(&mut self, ind: Name, ctors: &[Name]) -> R<Name> {
        let is_private = self.module_file && !self.exporting();
        if let Some(n) = self.find_sparse_cases_on(ind, ctors, is_private)? {
            return Ok(n);
        }
        let name = self.mk_aux_decl_name("_sparseCasesOn");
        let c = self.sparse_cases_on_decl(name, ind, ctors)?;
        let Kind::Def { value, .. } = c.kind else { unreachable!("a sparse casesOn is a definition") };
        let Some(Kind::Induct { nparams, nindices, .. }) = self.m.const_kind(ind).cloned() else { unreachable!("an inductive type, as the sparse casesOn's") };
        let (nparams, nindices) = (nparams as usize, nindices as usize);
        let d = super::decl::AuxDecl { name, lparams: c.lparams, ty: c.ty, value, kind: super::decl::AuxKind::Def(crate::env::Hints::Abbrev), exported: self.aux_export(name, super::decl::AuxKind::Def(crate::env::Hints::Abbrev)), unsafe_: c.unsafe_, partial: false, check_limit: None, kernel_replacement: None, all: crate::env::Block::Alone };
        self.add_aux_decl(d, None, Some(crate::info::Red::Reducible))?;
        // `mkSparseCasesOn` calls `addDecl` without `compileDecls`.
        self.fork_on_add(super::decl::AuxKind::Def(crate::env::Hints::Abbrev), false);
        let si = crate::info::SparseCasesOnInfo {
            ind, major_pos: (nparams + 1 + nindices) as u32,
            arity: (nparams + 1 + nindices + 1 + ctors.len() + 1) as u32, ctors: ctors.to_vec(),
        };
        let prev = self.m.info_mut().sparse_cases_on.insert(name, si);
        self.note_aux_registration(super::decl::AuxRestore::Sparse(name, prev));
        self.module_matchers.push(super::matcher::ModuleMatcher {
            name,
            kind: super::matcher::ModuleMatcherKind::SparseCasesOn { private: is_private },
        });
        // `mkSparseCasesOn`'s `enableRealizationsForConst`.
        self.enable_realizations(name);
        Ok(name)
    }

    /// The sparse `casesOn` of `ind` for the constructors `ctors`, as `mkSparseCasesOn` makes it, named `name`.
    pub(crate) fn sparse_cases_on_decl(&mut self, name: Name, ind: Name, ctors: &[Name]) -> R<crate::env::Const> {
        let Some(Kind::Induct { nparams, nindices, ctors: all, .. }) = self.m.const_kind(ind).cloned() else {
            return err("mkSparseCasesOn: inductive type expected");
        };
        let (nparams, nindices) = (nparams as usize, nindices as usize);
        if ctors.len() == all.len() {
            return err("mkSparseCasesOn: requested casesOn combinator is not sparse");
        }
        let cases_on = self.m.st().names.str(ind, "casesOn");
        let ctor_idx = self.m.st().names.str(ind, "ctorIdx");
        let c = self.m.find(cases_on).expect("casesOn").clone();
        let Some(ind_lps) = self.m.find(ind).map(|c| c.lparams.len()) else { unreachable!() };
        if c.lparams.len() != ind_lps + 1 {
            return err("mkSparseCasesOn: unexpected number of universe parameters");
        }
        let us: Vec<Level> = c.lparams[1..].iter().map(|&p| self.m.st().lv.param(p)).collect();
        let mut idxs = Vec::new();
        for &k in ctors {
            let Some(Kind::Ctor { cidx, .. }) = self.m.const_kind(k).cloned() else { return err("mkSparseCasesOn: constructor expected") };
            idxs.push(cidx as usize);
        }
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, _) = self.telescope(c.ty);
            if xs.len() != nparams + 1 + nindices + 1 + all.len() {
                return err("mkSparseCasesOn: unexpected number of parameters of casesOn");
            }
            let params = xs[..nparams].to_vec();
            let motive = xs[nparams];
            let indices = xs[nparams + 1..nparams + 1 + nindices].to_vec();
            let major = xs[nparams + 1 + nindices];
            let mut ism = indices.clone();
            ism.push(major);
            let minors = &xs[nparams + 2 + nindices..];
            let minors2: Vec<Expr> = idxs.iter().map(|&k| minors[k]).collect();
            let ci = self.m.st().cnst(ctor_idx, &us);
            let ci = self.m.st().apps(ci, &[&params[..], &indices[..], &[major]].concat());
            let hyp = self.mk_has_not_bit(ci, &idxs)?;
            let mi = self.m.st().apps(motive, &ism);
            let hn = self.m.n("h");
            let catch_all = self.m.st().pi(hn, BI::Default, hyp, mi);
            let val = self.m.const_value(&c).expect("casesOn value");
            let mut e = self.m.st().apps(val, &params);
            let else_n = self.m.n("else");
            let else_n = self.inaccessible(else_n);
            let body = self.m.st().pi(else_n, BI::Default, catch_all, mi);
            let motive2 = self.m.mk_lambda(&ism, body)?;
            e = self.m.st().app(e, motive2);
            e = self.m.st().apps(e, &indices);
            e = self.m.st().app(e, major);
            let et = self.m.infer(e)?;
            let mut alt_tys = Vec::new();
            let mut t = et;
            for _ in 0..all.len() {
                t = self.whnf_forall(t)?;
                let E::Pi(_, _, d, b) = self.m.st_ref().get(t) else { return err("mkSparseCasesOn: casesOn type") };
                alt_tys.push(d);
                t = b;
            }
            for (k, &ctor) in all.iter().enumerate() {
                let saved2 = self.m.lctx();
                let (ys, _) = self.telescope(alt_tys[k]);
                let fields = &ys[..ys.len() - 1];
                let else_minor = ys[ys.len() - 1];
                let body = match ctors.iter().position(|&x| x == ctor) {
                    Some(j) => self.m.st().apps(minors2[j], fields),
                    None => {
                        let lit = self.m.st().nat_lit(k as u64);
                        let prf = self.mk_has_not_bit_proof(lit, &idxs)?;
                        self.m.st().app(else_minor, prf)
                    }
                };
                let alt = self.m.mk_lambda(&ys, body)?;
                self.m.set_lctx(saved2);
                e = self.m.st().app(e, alt);
            }
            let e = self.beta_reduce_all(e);
            let all_xs = [&params[..], &[motive], &indices[..], &[major], &minors2[..]].concat();
            let value = self.m.mk_lambda(&all_xs, e)?;
            Ok(value)
        })();
        self.m.set_lctx(saved);
        let value = r?;
        let ty = self.m.infer(value)?;
        Ok(crate::env::Const { name, lparams: c.lparams.clone(), ty, unsafe_: c.unsafe_,
            kind: Kind::Def { value, hints: crate::env::Hints::Abbrev, all: crate::env::Block::Alone, partial: false } })
    }

    /// Lean's `getSparseCasesOnEq`: the theorem `S.else_eq : ∀ xs (h : Nat.hasNotBit mask (I.ctorIdx … major)),
    /// S xs = else h` of the sparse `casesOn` `S` (`else` its catch-all), proved by cases on the major premise: an arm's
    /// constructor refutes `h`, every other constructor reduces `S` to the catch-all.
    pub(crate) fn sparse_cases_on_eq_decl(&mut self, s: Name) -> R<crate::env::Const> {
        let Some(si) = self.m.info().sparse_cases_on.get(&s).map(|s| s.to_owned()) else { return err("not a sparse casesOn combinator") };
        let Some(c) = self.m.find(s).cloned() else { return err("unknown sparse casesOn combinator") };
        let Some(Kind::Induct { nparams, nindices, ctors: all, .. }) = self.m.const_kind(si.ind).cloned() else {
            return err("sparse casesOn of a non-inductive type");
        };
        let (np, ni) = (nparams as usize, nindices as usize);
        let thm = self.m.st().names.str(s, "else_eq");
        let us: Vec<Level> = c.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let mut idxs = Vec::new();
        for &k in &si.ctors {
            let Some(Kind::Ctor { cidx, .. }) = self.m.const_kind(k).cloned() else { return err("sparse casesOn: constructor expected") };
            idxs.push(cidx as usize);
        }
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, _) = self.telescope(c.ty);
            if xs.len() != si.arity as usize {
                return err("sparse casesOn: unexpected arity");
            }
            let params = xs[..np].to_vec();
            let motive = xs[np];
            let ism = xs[np + 1..np + 2 + ni].to_vec();
            let minors = xs[np + 2 + ni..xs.len() - 1].to_vec();
            let else_ = xs[xs.len() - 1];
            let else_ty = self.m.fdecl(self.m.fvar_id(else_)).ty;
            let else_whnf = self.whnf_forall(else_ty)?;
            let E::Pi(_, _, hyp, _) = self.m.st_ref().get(else_whnf) else { return err("sparse casesOn: catch-all type") };
            let hn = self.m.n("h");
            let h = self.m.push_local(hn, hyp, None, BI::Default, false);
            let lhs = self.m.st().cnst(s, &us);
            let lhs = self.m.st().apps(lhs, &xs);
            let rhs = self.m.st().app(else_, h);
            let eq = self.mk_eq(lhs, rhs)?;
            let ty = self.m.mk_forall(&[&xs[..], &[h]].concat(), eq)?;
            // The motive generalizes the indices, the major premise and the catch-all, whose type mentions them.
            let en = self.m.n("else");
            let e2 = self.m.push_local(en, else_ty, None, BI::Default, false);
            let h2 = self.m.push_local(hn, hyp, None, BI::Default, false);
            let lhs2 = self.m.st().cnst(s, &us);
            let lhs2 = self.m.st().apps(lhs2, &[&params[..], &[motive], &ism[..], &minors[..], &[e2]].concat());
            let rhs2 = self.m.st().app(e2, h2);
            let eq2 = self.mk_eq(lhs2, rhs2)?;
            let body = self.m.mk_forall(&[e2, h2], eq2)?;
            let motive2 = self.m.mk_lambda(&ism, body)?;
            let cases_on = self.m.st().names.str(si.ind, "casesOn");
            let mut cus = vec![crate::level::LevelStore::ZERO];
            cus.extend_from_slice(&us[1..]);
            let mut e = self.m.st().cnst(cases_on, &cus);
            e = self.m.st().apps(e, &params);
            e = self.m.st().app(e, motive2);
            e = self.m.st().apps(e, &ism);
            let mut t = self.m.infer(e)?;
            for (k, _) in all.iter().enumerate() {
                t = self.whnf_forall(t)?;
                let E::Pi(_, _, alt_ty, rest) = self.m.st_ref().get(t) else { return err("sparse casesOn: casesOn type") };
                let saved2 = self.m.lctx();
                // The constructor's fields, then the motive's catch-all and hypothesis.
                let (ys, goal) = self.telescope(alt_ty);
                let [.., e3, h3] = ys[..] else { return err("sparse casesOn: arm type") };
                let prf = if idxs.contains(&k) {
                    // `refutableHasNotBit?`: `h` at a constructor of an arm is `lhs ≠ rhs` with `lhs = rhs` by
                    // `Nat.beq`.
                    let lit = self.m.st().nat_lit(k as u64);
                    let hb = self.mk_has_not_bit(lit, &idxs)?;
                    let Some(u) = self.m.unfold_definition(hb)? else { return err("hasNotBit: cannot unfold") };
                    let u = self.m.st().head_beta(u);
                    let (_, args) = self.m.st_ref().app_args(u);
                    let (l, r) = (args[1], args[2]);
                    let b = self.m.n("Bool");
                    let b = self.m.st().cnst(b, &[]);
                    let tt = self.m.n("Bool.true");
                    let tt = self.m.st().cnst(tt, &[]);
                    let one = self.m.st().lv.one();
                    let rfl = self.mk_const_app("Eq.refl", &[one], &[b, tt]);
                    let p = self.mk_const_app("Nat.eq_of_beq_eq_true", &[], &[l, r, rfl]);
                    let f = self.m.st().app(h3, p);
                    self.mk_const_app("False.elim", &[crate::level::LevelStore::ZERO], &[goal, f])
                } else {
                    let r = self.m.st().app(e3, h3);
                    let rt = self.m.infer(r)?;
                    let u = self.m.get_level(rt)?;
                    self.mk_const_app("Eq.refl", &[u], &[rt, r])
                };
                let alt = self.m.mk_lambda(&ys, prf)?;
                self.m.set_lctx(saved2);
                e = self.m.st().app(e, alt);
                t = self.m.st().instantiate1(rest, alt);
            }
            let e = self.m.st().apps(e, &[else_, h]);
            let value = self.m.mk_lambda(&[&xs[..], &[h]].concat(), e)?;
            Ok((ty, value))
        })();
        self.m.set_lctx(saved);
        let (ty, value) = r?;
        Ok(crate::env::Const { name: thm, lparams: c.lparams.clone(), ty, kind: Kind::Thm { value: value.into(), all: Block::Alone }, unsafe_: false })
    }

    pub(super) fn sparse_cases_on_record(&self, name: Name, si: &crate::info::SparseCasesOnInfo) -> crate::record::Record {
        crate::record::Record::SparseCasesOn { name, ind_name: si.ind, major_pos: si.major_pos, arity: si.arity, ctors: si.ctors.clone() }
    }

    /// Lean's `sparseCasesOnCacheExt` lookup: the module's sparse `casesOn` of `ind` with arms for `ctors` and
    /// matching `SparseCasesOnKey.isPrivate` (`isModule && !isExporting`).
    fn find_sparse_cases_on(&mut self, ind: Name, ctors: &[Name], is_private: bool) -> R<Option<Name>> {
        let (skip_lo, skip_hi) = self.realization_matcher_skip;
        let entries: Vec<_> = self.module_matchers.iter().enumerate()
            .filter(|&(idx, _)| idx < skip_lo || idx >= skip_hi)
            .map(|(_, e)| *e).collect();
        for entry in entries.into_iter().rev() {
            let n = entry.name;
            if self.m.branch_hides(n) {
                continue;
            }
            let replay = match entry.kind {
                super::matcher::ModuleMatcherKind::Matcher(..) => continue,
                super::matcher::ModuleMatcherKind::SparseCasesOn { private } => {
                    if private != is_private {
                        continue;
                    }
                    false
                }
                super::matcher::ModuleMatcherKind::Replay => {
                    let names = &self.m.st_ref().names;
                    if (self.module_file && names.is_private(n)) != is_private {
                        continue;
                    }
                    let crate::name::Part::Str(s) = names.part(n) else { continue };
                    if !names.sym_str(s).starts_with("_sparseCasesOn_") {
                        continue;
                    }
                    true
                }
            };
            let matched = if let Some(si) = self.m.info().sparse_cases_on.get(&n) {
                si.ind == ind && si.ctors == ctors
            } else if replay {
                let found = self.sparse_cases_on_ctors(n)?;
                if self.trace {
                    let shown = found.as_ref().map(|(i, cs)| format!("{} {:?}", self.m.st_ref().names.display(*i), cs.iter().map(|c| self.m.st_ref().names.display(*c)).collect::<Vec<_>>()));
                    eprintln!("sparse casesOn reuse: {} {:?}", self.m.st_ref().names.display(n), shown);
                }
                found.is_some_and(|(i, cs)| i == ind && cs == ctors)
            } else {
                false
            };
            if matched {
                return Ok(Some(n));
            }
        }
        Ok(None)
    }

    /// The inductive type and the constructors of a sparse `casesOn`, read off its type.
    fn sparse_cases_on_ctors(&mut self, n: Name) -> R<Option<(Name, Vec<Name>)>> {
        let Some(c) = self.m.find(n) else { return Ok(None) };
        let ty = c.ty;
        let saved = self.m.lctx();
        let (xs, res) = self.telescope(ty);
        let (motive, _) = self.m.st_ref().app_args(res);
        let Some(mp) = xs.iter().position(|&x| x == motive) else {
            self.m.set_lctx(saved);
            return Ok(None);
        };
        let mut ctors = Vec::new();
        let mut ind = None;
        let mut minors_started = false;
        for &x in &xs[mp + 1..xs.len().saturating_sub(1)] {
            let xt = self.m.infer(x)?;
            let saved2 = self.m.lctx();
            let (_, r) = self.telescope(xt);
            self.m.set_lctx(saved2);
            let (h, args) = self.m.st_ref().app_args(r);
            if h != motive {
                if minors_started {
                    break;
                }
                continue;
            }
            minors_started = true;
            let Some(&last) = args.last() else { continue };
            let (ch, _) = self.m.st_ref().app_args(last);
            if let Some(k) = self.m.st_ref().const_name(ch)
                && let Some(Kind::Ctor { induct, .. }) = self.m.const_kind(k)
            {
                ind = Some(*induct);
                ctors.push(k);
            }
        }
        self.m.set_lctx(saved);
        Ok(ind.map(|i| (i, ctors)))
    }

    /// `forallTelescope` (no reduction): the binders of `t` as new locals and the body.
    pub(super) fn telescope(&mut self, mut t: Expr) -> (Vec<Expr>, Expr) {
        let mut xs = Vec::new();
        while let E::Pi(n, bi, d, b) = self.m.st_ref().get(t) {
            let x = self.m.push_local(n, d, None, bi, false);
            xs.push(x);
            t = self.m.st().instantiate1(b, x);
        }
        (xs, t)
    }

    /// Lean's `mkHasNotBit`: `Nat.hasNotBit mask e` with the bits `ns` of `mask` set.
    fn mk_has_not_bit(&mut self, e: Expr, ns: &[usize]) -> R<Expr> {
        let mut mask = num_bigint::BigUint::default();
        for &k in ns {
            mask.set_bit(k as u64, true);
        }
        let m = self.m.mk_nat_big(mask);
        Ok(self.mk_const_app("Nat.hasNotBit", &[], &[m, e]))
    }

    /// Lean's `mkHasNotBitProof`: `Nat.ne_of_beq_eq_false lhs rhs rfl` for `Nat.hasNotBit mask e`, unfolded to
    /// `lhs ≠ rhs`.
    pub(super) fn mk_has_not_bit_proof(&mut self, e: Expr, ns: &[usize]) -> R<Expr> {
        let h = self.mk_has_not_bit(e, ns)?;
        let Some(u) = self.m.unfold_definition(h)? else { return err("hasNotBit: cannot unfold") };
        let u = self.m.st().head_beta(u);
        let (_, args) = self.m.st_ref().app_args(u);
        if args.len() != 3 {
            return err("hasNotBit: unexpected unfolding");
        }
        let (lhs, rhs) = (args[1], args[2]);
        let b = self.m.n("Bool");
        let b = self.m.st().cnst(b, &[]);
        let f = self.m.n("Bool.false");
        let f = self.m.st().cnst(f, &[]);
        let one = self.m.st().lv.one();
        let rfl = self.mk_const_app("Eq.refl", &[one], &[b, f]);
        Ok(self.mk_const_app("Nat.ne_of_beq_eq_false", &[], &[lhs, rhs, rfl]))
    }

    /// `Core.betaReduce`: every beta redex reduced.
    pub(super) fn beta_reduce_all(&mut self, e: Expr) -> Expr {
        let mut cache = rustc_hash::FxHashMap::default();
        self.beta_go(e, &mut cache)
    }
    fn beta_go(&mut self, e: Expr, cache: &mut rustc_hash::FxHashMap<Expr, Expr>) -> Expr {
        if let Some(&r) = cache.get(&e) {
            return r;
        }
        let r = match self.m.st_ref().get(e) {
            E::App(..) => {
                if self.m.st_ref().is_head_beta_target(e) {
                    let e2 = self.m.st().head_beta(e);
                    self.beta_go(e2, cache)
                } else {
                    let E::App(f, a) = self.m.st_ref().get(e) else { unreachable!() };
                    let (f2, a2) = (self.beta_go(f, cache), self.beta_go(a, cache));
                    if (f2, a2) == (f, a) { e } else { self.m.st().app(f2, a2) }
                }
            }
            E::Lam(n, bi, t, b) => {
                let (t2, b2) = (self.beta_go(t, cache), self.beta_go(b, cache));
                if (t2, b2) == (t, b) { e } else { self.m.st().lam(n, bi, t2, b2) }
            }
            E::Pi(n, bi, t, b) => {
                let (t2, b2) = (self.beta_go(t, cache), self.beta_go(b, cache));
                if (t2, b2) == (t, b) { e } else { self.m.st().pi(n, bi, t2, b2) }
            }
            E::Let(n, t, v, b, nd) => {
                let (t2, v2, b2) = (self.beta_go(t, cache), self.beta_go(v, cache), self.beta_go(b, cache));
                if (t2, v2, b2) == (t, v, b) { e } else { self.m.st().mk(E::Let(n, t2, v2, b2, nd)) }
            }
            E::Proj(sn, i, x) => {
                let x2 = self.beta_go(x, cache);
                if x2 == x { e } else { self.m.st().mk(E::Proj(sn, i, x2)) }
            }
            E::MData(kv, x) => {
                let x2 = self.beta_go(x, cache);
                if x2 == x { e } else { self.m.st().mk(E::MData(kv, x2)) }
            }
            _ => e,
        };
        cache.insert(e, r);
        r
    }
}
