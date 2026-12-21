//! Lean's `mkCongrSimpForConst?` (`Meta/CongrTheorems`): simp's automatic congruence (`mkCongrSimp?`) realizes
//! `f.congr_simp`, the congruence theorem of the constant `f` at its arity (`mkCongrSimpCore?` with
//! `getCongrSimpKinds`), when an application headed by `f` it visits has an argument kind other than fixed or
//! rewritten.
use super::Elab;
use super::simp::{Kind, ParamDeps};
use crate::core::Core;
use crate::env::{Const, Kind as CKind};
use crate::expr::{BI, E, Expr};
use crate::level::{Level, LevelStore};
use crate::meta::R;
use crate::name::{Name, Part};
use crate::info::CongrArgKind;

impl Kind {
    pub(super) fn arg_kind(self) -> CongrArgKind {
        match self {
            Kind::Fixed => CongrArgKind::Fixed,
            Kind::Eq => CongrArgKind::Eq,
            Kind::Cast => CongrArgKind::Cast,
            Kind::Subsingleton => CongrArgKind::SubsingletonInst,
        }
    }
}

/// What a `mkCast` substitutes: the equation `h : a = b` of a rewritten argument, or a resynthesized instance.
#[derive(Clone, Copy)]
enum EqInfo {
    Hyp(Expr),
    Subsingleton { lhs: Expr, rhs: Expr },
}

#[derive(Clone)]
pub(super) struct SimpCongrTheorem {
    pub proof: Expr,
    pub ty: Expr,
    pub kinds: Vec<Kind>,
}

/// The matcher applications a simp pass that rewrites nothing takes as done (its `pre`): those of one matcher
/// (`simpMatchCore`, whose equation theorem applies), those that reduce (`Split.simpMatch`), or none
/// (`simpIfTarget`).
#[derive(Clone, Copy)]
pub(in crate::elab) enum MatcherStop {
    Only(Name),
    Reducing,
    None,
}

impl<C: Core> Elab<C> {
    /// Lean's `mkCongrSimpForConst?`: request the global theorem at the function's levels.
    pub(super) fn global_simp_congr(&mut self, f: Expr, kinds: &[Kind]) -> R<Option<(Expr, Expr)>> {
        let E::Const(c, levels) = self.m.st_ref().get(f) else { return Ok(None) };
        self.realize_congr_simp(f)?;
        let name = self.m.st().names.str(c, "congr_simp");
        if self.m.find(name).is_none() {
            return Ok(None);
        }
        // `congrKindsExt`'s entry. Stock's module data carries the entries of its exported view only, so an imported
        // theorem can come without one: its kinds are then those its realization starts from, the function's at its
        // own universes.
        let recorded: Box<[CongrArgKind]> = match self.m.info().congr_kinds.get(&name) {
            Some(recorded) => recorded.clone(),
            None => {
                let Some((head, _)) = self.congr_simp_generic_head(c) else { return Ok(None) };
                // `mkCongrSimpForConst?` answers `none` on any error.
                let Ok(infos) = self.param_deps(head, usize::MAX) else { return Ok(None) };
                Self::congr_kinds(&infos).iter().map(|k| k.arg_kind()).collect()
            }
        };
        if !recorded.iter().copied().eq(kinds.iter().map(|k| k.arg_kind())) {
            return Ok(None);
        }
        let proof = self.m.st().cnst_l(name, levels);
        Ok(Some((proof, self.m.infer(proof)?)))
    }

    /// Lean's `mkCongrSimp?`: omit the generic form used by simple applications and matchers,
    /// otherwise prefer the global theorem when its argument kinds agree.
    pub(super) fn simp_congr_theorem(&mut self, f: Expr, global: bool) -> R<Option<SimpCongrTheorem>> {
        if self.m.st_ref().const_name(f).is_some_and(|c| self.m.info().matchers.contains_key(&c)) {
            return Ok(None);
        }
        let infos = self.param_deps(f, usize::MAX)?;
        let mut kinds = Self::congr_kinds(&infos);
        if kinds.iter().all(|k| matches!(k, Kind::Fixed | Kind::Eq)) {
            return Ok(None);
        }
        if global && let Some((proof, ty)) = self.global_simp_congr(f, &kinds)? {
            return Ok(Some(SimpCongrTheorem { proof, ty, kinds }));
        }
        let theorem = self.local_simp_congr(f, &infos, &kinds);
        let theorem = match theorem {
            Some(thm) => Some(thm),
            None => {
                // `mkCongrSimpCore?` retries with the cast-like arguments held fixed.
                for kind in &mut kinds {
                    if matches!(kind, Kind::Cast | Kind::Subsingleton) {
                        *kind = Kind::Fixed;
                    }
                }
                self.local_simp_congr(f, &infos, &kinds)
            }
        };
        Ok(theorem.map(|(ty, proof)| SimpCongrTheorem { proof, ty, kinds }))
    }

    fn local_simp_congr(&mut self, f: Expr, infos: &[ParamDeps], kinds: &[Kind]) -> Option<(Expr, Expr)> {
        let backs: Vec<_> = infos.iter().map(|p| p.back.clone()).collect();
        let saved = self.m.lctx();
        let r = self.mk_congr_simp(f, &backs, kinds, BI::Inst);
        self.m.set_lctx(saved);
        r.ok().flatten()
    }

    /// `mkCongrSimp?` at the head `f` of an application simp visits: `f.congr_simp` realized for a constant `f` of
    /// the environment (not a matcher, nor one of the declaration's own pending constants) whose kinds cast or
    /// resynthesize an argument. Lean's realization swallows a theorem it cannot make; so does this.
    pub(super) fn realize_congr_simp(&mut self, f: Expr) -> R<()> {
        let transparency = self.m.transparency();
        self.m.set_transparency(crate::meta::Transparency::Default);
        let r = self.realize_congr_simp_core(f);
        self.m.set_transparency(transparency);
        r
    }

    pub(super) fn congr_simp_generic_head(&mut self, c: Name) -> Option<(Expr, Vec<Name>)> {
        let params = self.m.find(c)?.lparams.clone();
        let us: Vec<Level> = params.iter().map(|&p| self.m.st().lv.param(p)).collect();
        Some((self.m.st().cnst(c, &us), params))
    }

    fn realize_congr_simp_core(&mut self, f: Expr) -> R<()> {
        let E::Const(c, _) = self.m.st_ref().get(f) else { return Ok(()) };
        if self.m.info().matchers.contains_key(&c) {
            return Ok(());
        }
        // Simp requests a theorem at the application's universes. The reserved-name
        // action constructs it at the declaration's universes, where a proof argument
        // at the call site can be an ordinary argument.
        let actual = self.param_deps(f, usize::MAX)?;
        if Self::congr_kinds(&actual).iter().all(|k| matches!(k, Kind::Fixed | Kind::Eq)) {
            return Ok(());
        }
        self.realize_congr_simp_const(c)
    }

    /// The reserved name action of `c.congr_simp`: `mkCongrSimpCore?` at the constant's own universes and
    /// `getCongrSimpKinds`, retried with the cast-like arguments held fixed, realized with its argument kinds. Lean's
    /// action swallows a theorem it cannot make; so does this.
    pub(super) fn realize_congr_simp_const(&mut self, c: Name) -> R<()> {
        let name = self.m.st().names.str(c, "congr_simp");
        if !self.can_realize_for(c) || !self.realizes(name) {
            return Ok(());
        }
        if self.m.find(name).is_some() {
            self.replay_found_realization(name);
            return Ok(());
        }
        let Some((fc, lparams)) = self.congr_simp_generic_head(c) else { return Ok(()) };
        let transparency = self.m.transparency();
        self.m.set_transparency(crate::meta::Transparency::Default);
        let Ok(infos) = self.param_deps(fc, usize::MAX) else {
            self.m.set_transparency(transparency);
            return Ok(());
        };
        let mut kinds = Self::congr_kinds(&infos);
        let backs: Vec<Vec<usize>> = infos.iter().map(|p| p.back.clone()).collect();
        let saved = self.m.lctx();
        let mut r = self.mk_congr_simp(fc, &backs, &kinds, BI::Inst).ok().flatten();
        self.m.set_lctx(saved.clone());
        if r.is_none() && kinds.iter().any(|k| matches!(k, Kind::Cast | Kind::Subsingleton)) {
            for kind in &mut kinds {
                if matches!(kind, Kind::Cast | Kind::Subsingleton) {
                    *kind = Kind::Fixed;
                }
            }
            r = self.mk_congr_simp(fc, &backs, &kinds, BI::Inst).ok().flatten();
            self.m.set_lctx(saved);
        }
        self.m.set_transparency(transparency);
        let Some((ty, value)) = r else { return Ok(()) };
        let kinds: Box<[CongrArgKind]> = kinds.iter().map(|k| k.arg_kind()).collect();
        self.realize_congr_thm(c, name, lparams, ty, value, kinds)
    }

    /// The reserved name action of `name`, `c.hcongr_N`: `mkHCongrWithArity` at the constant's own universes, realized
    /// with its argument kinds, nothing when it fails.
    pub(super) fn realize_hcongr_const(&mut self, c: Name, name: Name, arity: usize) -> R<()> {
        if !self.can_realize_for(c) || !self.realizes(name) {
            return Ok(());
        }
        if self.m.find(name).is_some() {
            self.replay_found_realization(name);
            return Ok(());
        }
        let Some((fc, lparams)) = self.congr_simp_generic_head(c) else { return Ok(()) };
        let Ok(thm) = self.mk_hcongr(fc, arity) else { return Ok(()) };
        self.realize_congr_thm(c, name, lparams, thm.ty, thm.proof, thm.kinds.into())
    }

    /// `realizeConst c name`: the congruence theorem added with `mkThmOrUnsafeDef`, its kinds in `congrKindsExt`.
    fn realize_congr_thm(&mut self, c: Name, name: Name, lparams: Vec<Name>, ty: Expr, value: Expr, kinds: Box<[CongrArgKind]>) -> R<()> {
        self.realize_const(c, name, |me| {
            let k = me.thm_or_unsafe_def(name, lparams, ty, value);
            me.add_realized_const(c, k)?;
            // The entry belongs to the realization; an `example` discards it with its environment.
            if me.in_file {
                let rec = crate::record::Record::CongrKinds { name, kinds: kinds.iter().map(|k| k.as_str().into()).collect() };
                me.m.add_entry(&rec);
                me.effects.entries.push(rec);
            }
            me.m.info_mut().congr_kinds.insert(name, kinds);
            Ok(())
        })
    }

    /// The `f.congr_simp` realizations of a `Simp.main` pass over `e` that rewrites nothing (the ones `splitMatch`,
    /// `simpMatch` and `simpIfTarget` make over an equation's goal): simp's congruence step at each application it
    /// visits, the arguments then visited as `congrArgs` and `tryAutoCongrTheorem?` visit them (a rewritten argument
    /// by simp; an instance, a fixed or a cast one by dsimp or not at all, which realizes nothing). The pass's `pre`
    /// takes as done, unvisited, the matcher applications `stop` names.
    pub(in crate::elab) fn realize_simp_congrs(&mut self, e: Expr, stop: MatcherStop) -> R<()> {
        let saved = self.m.lctx();
        let mut seen = rustc_hash::FxHashSet::default();
        let r = self.realize_simp_congrs_go(e, stop, &mut seen);
        self.m.set_lctx(saved);
        r
    }

    fn realize_simp_congrs_go(&mut self, e: Expr, stop: MatcherStop, seen: &mut rustc_hash::FxHashSet<Expr>) -> R<()> {
        if !seen.insert(e) || self.m.is_proof(e)? {
            return Ok(());
        }
        match self.m.st_ref().get(e) {
            E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(e);
                if let Some(c) = self.m.st_ref().const_name(f)
                    && self.m.info().matchers.contains_key(&c)
                    && match stop {
                        MatcherStop::Only(m) => m == c,
                        MatcherStop::Reducing => matches!(self.m.reduce_matcher(e)?, crate::meta::whnf::Matcher::Reduced(_)),
                        MatcherStop::None => false,
                    }
                {
                    return Ok(());
                }
                if self.m.st_ref().const_name(f).is_some() {
                    self.realize_congr_simp(f)?;
                }
                let infos = self.param_deps(f, args.len())?;
                let full = self.param_deps(f, usize::MAX)?;
                let kinds = Self::congr_kinds(&full);
                let auto = !kinds.iter().all(|k| matches!(k, Kind::Fixed | Kind::Eq)) && kinds.len() == args.len();
                for (i, &a) in args.iter().enumerate() {
                    // `tryAutoCongrTheorem?` simplifies its `eq` arguments; `congrArgs` an argument without forward
                    // dependencies, or one whose function's type is an arrow at it, and no instance (`instances`
                    // is off).
                    let visit = match infos.get(i) {
                        Some(_) if auto => kinds[i] == Kind::Eq,
                        Some(p) if p.inst => false,
                        Some(p) if !p.fwd => true,
                        _ => self.arrow_at(f, &args[..i])?,
                    };
                    if visit {
                        self.realize_simp_congrs_go(a, stop, seen)?;
                    }
                }
                Ok(())
            }
            E::Lam(..) | E::Let(..) => {
                let mut subst: smallvec::SmallVec<[Expr; 8]> = smallvec::SmallVec::new();
                let mut cur = e;
                loop {
                    match self.m.st_ref().get(cur) {
                        E::Lam(x, bi, d, b) => {
                            let d = self.m.st().instantiate_rev(d, &subst);
                            let xv = self.m.push_local(x, d, None, bi, false);
                            subst.push(xv);
                            cur = b;
                        }
                        E::Let(_, _, v, b, _) => {
                            let v = self.m.st().instantiate_rev(v, &subst);
                            subst.push(v);
                            cur = b;
                        }
                        _ => break,
                    }
                }
                let b = self.m.st().instantiate_rev(cur, &subst);
                self.realize_simp_congrs_go(b, stop, seen)
            }
            E::MData(_, x) | E::Proj(_, _, x) => self.realize_simp_congrs_go(x, stop, seen),
            _ => Ok(()),
        }
    }

    /// `congrArgs`' `(← whnfD (← inferType r.expr)).isArrow` for `r.expr` the application of `f` to `args`.
    fn arrow_at(&mut self, f: Expr, args: &[Expr]) -> R<bool> {
        let app = self.m.st().apps(f, args);
        let t = self.m.infer(app)?;
        let t = self.m.with_transparency(crate::meta::Transparency::Default, |m| m.whnf(t))?;
        Ok(matches!(self.m.st_ref().get(t), E::Pi(_, _, _, b) if self.m.st_ref().ex.lbr(b) == 0))
    }

    /// `mkCongrSimpCore?`'s `mk?`: the theorem's statement and proof.
    pub(super) fn mk_congr_simp(&mut self, f: Expr, backs: &[Vec<usize>], kinds: &[Kind], subsingleton_rhs: BI) -> R<Option<(Expr, Expr)>> {
        let ft = self.m.infer(f)?;
        let (lhss, _) = self.forall_bounded_clean(ft, kinds.len())?;
        if lhss.len() != kinds.len() {
            return Ok(None);
        }
        let mut rhss: Vec<Expr> = Vec::new();
        let mut eqs: Vec<Option<EqInfo>> = Vec::new();
        let mut hyps = Vec::new();
        let mut implicit = Vec::new();
        for (i, &lhs) in lhss.iter().enumerate() {
            hyps.push(lhs);
            let d = self.m.fdecl(self.m.fvar_id(lhs)).clone();
            match kinds[i] {
                Kind::Eq => {
                    let rhs = self.m.push_local(d.name, d.ty, None, d.bi, false);
                    let en = self.append_before(d.name, "e_");
                    let et = self.mk_eq(lhs, rhs)?;
                    let h = self.m.push_local(en, et, None, BI::Default, false);
                    rhss.push(rhs);
                    eqs.push(Some(EqInfo::Hyp(h)));
                    hyps.extend([rhs, h]);
                }
                Kind::Fixed => {
                    rhss.push(lhs);
                    eqs.push(None);
                }
                Kind::Cast => {
                    let t = self.replace_lhss(d.ty, &lhss, &rhss);
                    let rhs = self.congr_cast(lhs, t, &backs[i], &eqs)?;
                    rhss.push(rhs);
                    eqs.push(None);
                }
                Kind::Subsingleton => {
                    implicit.push(hyps.len() - 1);
                    let t = self.replace_lhss(d.ty, &lhss, &rhss);
                    let rhs = self.m.push_local(d.name, t, None, subsingleton_rhs, false);
                    rhss.push(rhs);
                    eqs.push(Some(EqInfo::Subsingleton { lhs, rhs }));
                    hyps.push(rhs);
                }
            }
        }
        let lhs = self.m.st().apps(f, &lhss);
        let rhs = self.m.st().apps(f, &rhss);
        let goal = self.mk_eq(lhs, rhs)?;
        let ty = self.m.mk_forall(&hyps, goal)?;
        let ty = self.implicit_at(ty, &implicit, 0);
        let proof = self.congr_simp_proof(ty, kinds)?;
        Ok(Some((ty, proof)))
    }

    /// `e` with the first `rhss.len()` left-hand arguments replaced by their right-hand ones.
    fn replace_lhss(&mut self, e: Expr, lhss: &[Expr], rhss: &[Expr]) -> Expr {
        let ids: Vec<u32> = lhss[..rhss.len()].iter().map(|&x| self.m.fvar_id(x)).collect();
        let a = self.m.st().abstract_fvars(e, &ids);
        self.m.st().instantiate_rev(a, rhss)
    }

    /// `mkCast`: the argument `lhs` at the type `t` of the right-hand side, a goal of type `t` closed by `lhs` after
    /// `substCore (symm := true)` along the equations of the arguments its type depends on, the first outermost.
    fn congr_cast(&mut self, lhs: Expr, t: Expr, deps: &[usize], eqs: &[Option<EqInfo>]) -> R<Expr> {
        let hs: Vec<EqInfo> = deps.iter().filter_map(|&j| eqs[j]).collect();
        if hs.is_empty() {
            return Ok(lhs);
        }
        let saved = self.m.lctx();
        let mvar = self.m.new_mvar(t, crate::meta::MKind::Natural);
        let mut g = self.mvar_id(mvar);
        let mut s = super::goal::FVarSubst::default();
        for e in hs {
            let h = match e {
                EqInfo::Hyp(h) => {
                    let h = self.fsub_apply(&s, h);
                    self.m.fvar_id(h)
                }
                EqInfo::Subsingleton { lhs, rhs } => {
                    self.enter_goal(g);
                    let lhs = self.fsub_apply(&s, lhs);
                    let rhs = self.fsub_apply(&s, rhs);
                    let ty = self.mk_eq(lhs, rhs)?;
                    let value = self.mk_app_m("Subsingleton.elim", &[lhs, rhs])?;
                    let name = self.m.n("h");
                    let asserted = self.assert_hyp(g, name, ty, value)?;
                    let (hs, next) = self.intro_n(asserted, 1, &[], false, false)?;
                    g = next;
                    hs[0]
                }
            };
            (s, g) = self.subst_core(g, h, true, s, false)?;
        }
        let x = self.fsub_apply(&s, lhs);
        self.m.assign(g, x);
        self.m.set_lctx(saved);
        Ok(self.m.instantiate_mvars(mvar))
    }

    /// `t` with the binders at `positions` (counted from `at`) implicit (`withImplicitBinderInfos`).
    fn implicit_at(&mut self, t: Expr, positions: &[usize], at: usize) -> Expr {
        let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) else { return t };
        let b = self.implicit_at(b, positions, at + 1);
        let bi = if positions.contains(&at) { BI::Implicit } else { bi };
        self.m.st().pi(x, bi, d, b)
    }

    /// `mkCongrSimpCore?`'s `mkProof`: `Eq.rec` along each rewritten argument's equation, `Subsingleton.elim` for a
    /// resynthesized instance, `Eq.refl` at the end.
    fn congr_simp_proof(&mut self, ty: Expr, kinds: &[Kind]) -> R<Expr> {
        let saved = self.m.lctx();
        let r = self.congr_simp_proof_go(ty, kinds, 0);
        self.m.set_lctx(saved);
        r
    }

    fn congr_simp_proof_go(&mut self, ty: Expr, kinds: &[Kind], i: usize) -> R<Expr> {
        if i == kinds.len() {
            let Some((alpha, lhs, _)) = self.match_eq(ty)? else { return crate::meta::err("congr_simp: an equation expected") };
            let u = self.m.get_level(alpha)?;
            return Ok(self.mk_const_app("Eq.refl", &[u], &[alpha, lhs]));
        }
        let E::Pi(xn, _, xd, rest) = self.m.st_ref().get(ty) else { return crate::meta::err("congr_simp: a binder expected") };
        let x = self.m.push_local(xn, xd, None, BI::Default, false);
        let rest = self.m.st().instantiate1(rest, x);
        match kinds[i] {
            Kind::Fixed | Kind::Cast => {
                let p = self.congr_simp_proof_go(rest, kinds, i + 1)?;
                self.m.mk_lambda(&[x], p)
            }
            Kind::Eq => {
                let E::Pi(rn, _, rd, r2) = self.m.st_ref().get(rest) else { return crate::meta::err("congr_simp: a binder expected") };
                let alpha = self.m.infer(x)?;
                let u = self.m.get_level(alpha)?;
                let refl = self.mk_const_app("Eq.refl", &[u], &[alpha, x]);
                let E::Pi(_, _, _, r3) = self.m.st_ref().get(r2) else { return crate::meta::err("congr_simp: a binder expected") };
                let sub = self.m.st().instantiate_rev(r3, &[x, refl]);
                let proof_sub = self.congr_simp_proof_go(sub, kinds, i + 1)?;
                let rhs = self.m.push_local(rn, rd, None, BI::Default, false);
                let r2 = self.m.st().instantiate1(r2, rhs);
                let E::Pi(hn, _, hd, r3) = self.m.st_ref().get(r2) else { return crate::meta::err("congr_simp: a binder expected") };
                let heq = self.m.push_local(hn, hd, None, BI::Default, false);
                let body = self.m.st().instantiate1(r3, heq);
                let motive = self.m.mk_lambda(&[rhs, heq], body)?;
                let rec = self.mk_const_app("Eq.rec", &[LevelStore::ZERO, u], &[alpha, x, motive, proof_sub, rhs, heq]);
                self.m.mk_lambda(&[x, rhs, heq], rec)
            }
            Kind::Subsingleton => {
                let E::Pi(rn, _, rd, r2) = self.m.st_ref().get(rest) else { return crate::meta::err("congr_simp: a binder expected") };
                let sub = self.m.st().instantiate1(r2, x);
                let proof_sub = self.congr_simp_proof_go(sub, kinds, i + 1)?;
                let rhs = self.m.push_local(rn, rd, None, BI::Default, false);
                let body = self.m.st().instantiate1(r2, rhs);
                let motive = self.m.mk_lambda(&[rhs], body)?;
                let heq = self.mk_app_m("Subsingleton.elim", &[x, rhs])?;
                let alpha = self.m.infer(x)?;
                let u = self.m.get_level(alpha)?;
                let rec = self.mk_const_app("Eq.ndrec", &[LevelStore::ZERO, u], &[alpha, x, motive, proof_sub, rhs, heq]);
                self.m.mk_lambda(&[x, rhs], rec)
            }
        }
    }

    /// Lean's `Name.appendBefore`, on the name without its macro scopes (`modifyBase`).
    fn append_before(&mut self, n: Name, pre: &str) -> Name {
        let base = self.m.st_ref().names.erase_macro_scopes(n);
        let names = &mut self.m.st().names;
        let base2 = match names.part(base) {
            _ if base.is_anon() => names.str(Name::ANON, pre),
            Part::Str(s) => {
                let s = format!("{pre}{}", names.sym_str(s));
                let p = names.prefix(base);
                names.str(p, &s)
            }
            Part::Num(k) => {
                let p = names.prefix(base);
                let p = names.str(p, pre);
                names.num(p, k)
            }
        };
        if base == n {
            return base2;
        }
        let tail = names.strip_prefix(base, n).expect("the macro scopes after the base");
        names.append(base2, tail)
    }
}
