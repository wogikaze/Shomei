//! Lean's `Meta/Match/MatchEqs`: the conditional equations `M.eq_i` of a matcher `M` and its splitter, realized
//! on demand with Lean's statements.
use super::super::{CompileErrors, Elab};
use crate::core::Core;
use crate::env::{Const, Block, Kind};
use crate::expr::{BI, E, Expr};
use crate::info::MatcherInfo;
use crate::meta::{R, Transparency, err};
use crate::name::Name;


/// A matcher's equations and splitter (Lean's `MatchEqns`).
#[derive(Clone, Debug)]
pub struct MatchEqns {
    pub eqn_names: Vec<Name>,
    /// The splitter: the matcher itself, or with overlapping alternatives or named patterns a matcher of its own.
    pub splitter: Name,
    pub splitter_info: MatcherInfo,
    /// The splitter's type.
    pub splitter_type: Expr,
}

impl<C: Core> Elab<C> {
    /// Lean's `mkPrivateName`: `_private.<module>.0.n` for the user name of `n`.
    pub fn mk_private_name(&mut self, n: Name) -> Name {
        let n = self.private_to_user(n);
        let p = self.m.k().private_prefix;
        let p = self.m.st().names.append(p, self.module);
        let p = self.m.st().names.num(p, 0);
        self.m.st().names.append(p, n)
    }

    /// Lean's `Match.unfoldNamedPattern`: `namedPattern x p h` replaced by `p` throughout.
    pub(in crate::elab) fn unfold_named_pattern(&mut self, e: Expr) -> Expr {
        let np = self.m.n("namedPattern");
        if !self.mentions_any(e, &[np]) {
            return e;
        }
        fn visit(st: &mut crate::env::Store, e: Expr, np: Name) -> Expr {
            st.replace(e, &mut |st, x, _| {
                let (h, args) = st.app_args(x);
                (st.const_name(h) == Some(np) && args.len() == 4).then(|| visit(st, args[2], np))
            })
        }
        visit(self.m.st(), e, np)
    }

    /// Lean's `forallAltVarsTelescope` and `forallAltTelescope`: the locals `ys` of an alternative's pattern
    /// variables (the equations of named patterns eliminated, a `Unit` thunk instantiated), its discriminant
    /// equations `eqs`, the arguments that apply the alternative, and the alternative's result type.
    pub(super) fn forall_alt_telescope(&mut self, alt_type: Expr, num_fields: usize, has_unit_thunk: bool, num_discr_eqs: usize) -> R<(Vec<Expr>, Vec<Expr>, Vec<Expr>, Expr)> {
        let mut ys: Vec<Expr> = Vec::new();
        let mut args: Vec<Expr> = Vec::new();
        let mut ty;
        if has_unit_thunk {
            let t = self.m.whnf_forall(alt_type)?;
            let t = self.unfold_named_pattern(t);
            let unit = self.m.n("Unit.unit");
            let unit = self.cnst(unit, &[]);
            ty = self.instantiate_forall(t, &[unit])?;
            args.push(unit);
        } else {
            ty = alt_type;
            let mut subst: Vec<(Expr, Expr)> = Vec::new();
            let mut batch: Vec<Expr> = Vec::new();
            for _ in 0..num_fields {
                let (n, d, b) = if let E::Pi(n, _, d, b) = self.m.st_ref().get(ty) {
                    (n, self.m.st().instantiate_rev(d, &batch), b)
                } else {
                    if !batch.is_empty() {
                        ty = self.m.st().instantiate_rev(ty, &batch);
                        batch.clear();
                    }
                    let t = self.m.whnf_forall(ty)?;
                    let E::Pi(n, _, d, b) = self.m.st_ref().get(t) else { return err("expecting more alternative parameters") };
                    (n, d, b)
                };
                let mut d = self.unfold_named_pattern(d);
                for &(x, v) in &subst {
                    let i = self.m.fvar_id(x);
                    d = self.replace_fvar(d, i, v);
                }
                let y = self.m.push_local(n, d, None, BI::Default, false);
                // A named pattern's equation `h : x = p` eliminates `x` (`x := p`, `h := rfl`).
                if let Some((_, lhs, rhs)) = self.match_eq(d)?
                    && matches!(self.m.st_ref().get(lhs), E::FVar(_))
                    && ys.contains(&lhs)
                    && args.contains(&lhs)
                {
                    batch.push(y);
                    let mut ty_new = self.m.st().instantiate_rev(b, &batch);
                    batch.clear();
                    if self.is_named_pattern_proof(ty_new, y) {
                        ys.retain(|&z| z != lhs);
                        for a in args.iter_mut() {
                            if *a == lhs {
                                *a = rhs;
                            }
                        }
                        let refl = self.mk_eq_refl(rhs)?;
                        let li = self.m.fvar_id(lhs);
                        ty_new = self.replace_fvar(ty_new, li, rhs);
                        let yi = self.m.fvar_id(y);
                        ty_new = self.replace_fvar(ty_new, yi, refl);
                        subst.push((lhs, rhs));
                        subst.push((y, refl));
                        args.push(refl);
                        ty = ty_new;
                        continue;
                    }
                    ys.push(y);
                    args.push(y);
                    ty = ty_new;
                    continue;
                }
                batch.push(y);
                ys.push(y);
                args.push(y);
                ty = b;
            }
            if !batch.is_empty() {
                ty = self.m.st().instantiate_rev(ty, &batch);
            }
            ty = self.unfold_named_pattern(ty);
        }
        let mut eqs = Vec::new();
        let mut eq_start = 0usize;
        for _ in 0..num_discr_eqs {
            let (n, d, b) = if let E::Pi(n, _, d, b) = self.m.st_ref().get(ty) {
                (n, self.m.st().instantiate_rev(d, &eqs[eq_start..]), b)
            } else {
                if eq_start < eqs.len() {
                    ty = self.m.st().instantiate_rev(ty, &eqs[eq_start..]);
                    eq_start = eqs.len();
                }
                let t = self.m.whnf_forall(ty)?;
                let E::Pi(n, _, d, b) = self.m.st_ref().get(t) else { return err("expecting discriminant equations") };
                (n, d, b)
            };
            let arg = if let Some((_, _, rhs)) = self.match_eq(d)? {
                self.mk_eq_refl(rhs)?
            } else {
                let (h, hargs) = self.m.st_ref().app_args(d);
                let heq = self.m.n("HEq");
                if self.m.st_ref().const_name(h) != Some(heq) || hargs.len() != 4 {
                    return err("unexpected match alternative type");
                }
                let u = self.m.get_level(hargs[2])?;
                let c = self.m.n("HEq.refl");
                let c = self.cnst(c, &[u]);
                self.m.st().apps(c, &[hargs[2], hargs[3]])
            };
            let eq = self.m.push_local(n, d, None, BI::Default, false);
            ty = b;
            eqs.push(eq);
            args.push(arg);
        }
        if eq_start < eqs.len() {
            ty = self.m.st().instantiate_rev(ty, &eqs[eq_start..]);
        }
        let ty = self.unfold_named_pattern(ty);
        Ok((ys, eqs, args, ty))
    }

    /// Whether `ty` mentions `namedPattern _ _ _ h`.
    fn is_named_pattern_proof(&mut self, ty: Expr, h: Expr) -> bool {
        let np = self.m.n("namedPattern");
        let st = self.m.st_ref();
        let mut stack = vec![ty];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            let (f, args) = st.app_args(e);
            if st.const_name(f) == Some(np) && args.len() == 4 && args[3] == h {
                return true;
            }
            match st.get(e) {
                E::App(a, b) => stack.extend([a, b]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
        false
    }

    /// Lean's `getEquationsFor`: the equations and splitter of the matcher `m`, realized when missing, at default
    /// transparency whatever the caller's (`realizeConst`'s own context).
    pub fn match_eqns(&mut self, m: Name) -> R<MatchEqns> {
        let old = self.m.transparency();
        self.m.set_transparency(Transparency::Default);
        // `realizeConst` keyed on the splitter makes the equations and the splitter.
        let base = self.mk_private_name(m);
        let splitter = self.m.st().names.str(base, "splitter");
        let r = self.realize_const(m, splitter, |me| {
            let eta = me.m.enter_eta_struct(false);
            let r = me.match_eqns_core(m);
            me.m.exit_eta_struct(eta);
            r
        });
        self.m.set_transparency(old);
        r
    }

    fn match_eqns_core(&mut self, m: Name) -> R<MatchEqns> {
        let Some(mi) = self.m.info().matchers.get(&m).map(|m| m.to_owned()) else { return err("not a matcher") };
        let base = self.mk_private_name(m);
        let splitter = self.m.st().names.str(base, "splitter");
        let n_alts = mi.alt_num_params.len();
        let eqn_names: Vec<Name> = (1..=n_alts).map(|i| self.m.st().names.str(base, &format!("eq_{i}"))).collect();
        let Some(c) = self.m.find(m).cloned() else { return err("unknown matcher") };
        let num_discr_eqs = mi.discr_hnames.iter().filter(|h| h.is_some()).count();
        let us: Vec<crate::level::Level> = c.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, _) = self.m.forall_telescope_reducing(c.ty)?;
            let np = mi.num_params as usize;
            let nd = mi.num_discrs as usize;
            let params = xs[..np].to_vec();
            let motive = xs[np];
            let discrs = xs[np + 1..np + 1 + nd].to_vec();
            let alts = xs[xs.len() - n_alts..].to_vec();
            let mut types = Vec::new();
            let mut not_alts: Vec<Expr> = Vec::new();
            let mut alt_infos = Vec::new();
            for i in 0..n_alts {
                let ai = &mi.alt_infos[i];
                let alt_ty = self.m.fdecl(self.m.fvar_id(alts[i])).ty;
                let overlapping: Vec<usize> = mi.overlaps.iter().filter(|(k, _)| *k as usize == i).flat_map(|(_, v)| v.iter().map(|&j| j as usize)).collect();
                let saved2 = self.m.lctx();
                let r = (|| {
                    let (ys, _eqs, rhs_args, alt_result) = self.forall_alt_telescope(alt_ty, ai.num_fields as usize, ai.has_unit_thunk, num_discr_eqs)?;
                    let (_, patterns) = self.m.st_ref().app_args(alt_result);
                    let patterns = patterns.to_vec();
                    // The hypotheses that the overlapping earlier alternatives do not match.
                    let mut hs = Vec::new();
                    for j in overlapping {
                        let h = self.instantiate_forall(not_alts[j], &patterns)?;
                        if let Some(h) = self.simp_h(h, patterns.len())? {
                            hs.push(h);
                        }
                    }
                    // `notAlt`: the discriminants do not match this alternative's patterns.
                    let fls = self.m.n("False");
                    let mut not_alt = self.cnst(fls, &[]);
                    for (&d, &p) in discrs.iter().zip(&patterns).rev() {
                        let e = self.mk_eq_heq(d, p)?;
                        not_alt = self.mk_arrow(e, not_alt)?;
                    }
                    let mut bs = discrs.clone();
                    bs.extend(ys.iter().copied());
                    let not_alt = self.m.mk_forall(&bs, not_alt)?;
                    // `withNewAlts`: with discriminant equations, the alternatives' types at the patterns.
                    let alts2: Vec<Expr> = if num_discr_eqs == 0 {
                        alts.clone()
                    } else {
                        let mut v = Vec::new();
                        for &a in &alts {
                            let d = self.m.fdecl(self.m.fvar_id(a)).clone();
                            let mut t = d.ty;
                            for (&x, &p) in discrs.iter().zip(&patterns) {
                                let xi = self.m.fvar_id(x);
                                t = self.replace_fvar(t, xi, p);
                            }
                            v.push(self.m.push_local(d.name, t, None, d.bi, false));
                        }
                        v
                    };
                    let f = self.cnst(m, &us);
                    let mut lhs_args = params.clone();
                    lhs_args.push(motive);
                    lhs_args.extend(patterns.iter().copied());
                    lhs_args.extend(alts2.iter().copied());
                    let lhs = self.m.st().apps(f, &lhs_args);
                    let rhs = self.m.st().apps(alts2[i], &rhs_args);
                    let mut t = self.mk_eq(lhs, rhs)?;
                    for &h in hs.iter().rev() {
                        t = self.mk_arrow(h, t)?;
                    }
                    let mut bs = params.clone();
                    bs.push(motive);
                    bs.extend(ys.iter().copied());
                    bs.extend(alts2.iter().copied());
                    let t = self.m.mk_forall(&bs, t)?;
                    let has_unit_thunk = ys.is_empty() && hs.is_empty() && num_discr_eqs == 0;
                    let info = crate::info::AltInfo { num_fields: ys.len() as u32, num_overlaps: hs.len() as u32, has_unit_thunk };
                    Ok::<_, crate::meta::Ex>((self.unfold_named_pattern(t), not_alt, info))
                })();
                self.m.set_lctx(saved2);
                let (t, na, info) = r?;
                types.push(t);
                not_alts.push(na);
                alt_infos.push(info);
            }
            Ok::<_, crate::meta::Ex>((types, alt_infos))
        })();
        self.m.set_lctx(saved);
        let (types, alt_infos) = r?;
        for (n, t) in eqn_names.iter().zip(types) {
            if self.m.find(*n).is_some() {
                continue;
            }
            self.add_match_eqn(m, *n, c.lparams.clone(), t)?;
        }
        // Without overlaps or named patterns the matcher is its own splitter.
        let np = self.m.n("namedPattern");
        let splitter_info = MatcherInfo { alt_infos, ..mi.clone() };
        if !mi.overlaps.is_empty() || self.mentions_any(c.ty, &[np]) {
            if self.m.find(splitter).is_none() {
                self.mk_splitter(m, splitter)?;
            }
            let Some(splitter_type) = self.m.find(splitter).map(|k| k.ty) else { return err("the splitter was not made") };
            return Ok(MatchEqns { eqn_names, splitter, splitter_info, splitter_type });
        }
        if self.m.find(splitter).is_some() {
            return Ok(MatchEqns { eqn_names, splitter, splitter_info, splitter_type: c.ty });
        }
        let value = self.cnst(m, &us);
        self.add_realized_const(m, Const { name: splitter, lparams: c.lparams.clone(), ty: c.ty, kind: Kind::Def { value, hints: crate::env::Hints::Abbrev, all: Block::Alone, partial: false }, unsafe_: false })?;
        // `setInlineAttribute`, and `compileDecl (logErrors := false)`.
        self.set_inline(splitter, 0);
        self.queue_realization_compile(vec![splitter], CompileErrors::Ignore, m);
        Ok(MatchEqns { eqn_names, splitter, splitter_info, splitter_type: c.ty })
    }

    /// Lean's `genMatchCongrEqns`: the generalized equations `m.congr_eq_i : ∀ params motive discrs alts ys heqs,
    /// hs → m params motive discrs alts ≍ alt_i args`, the discriminants related to the patterns by `heqs`
    /// (`HEq` across types), with proofs retained for file builds.
    pub fn match_congr_eqns(&mut self, m: Name) -> R<Vec<Name>> {
        let Some(mi) = self.m.info().matchers.get(&m).map(|m| m.to_owned()) else { return err("not a matcher") };
        let n_alts = mi.alt_num_params.len();
        let names: Vec<Name> = (1..=n_alts).map(|i| self.m.st().names.str(m, &format!("congr_eq_{i}"))).collect();
        if self.m.find(names[0]).is_some() {
            if !self.contains_on_branch(names[0]) {
                self.replay_realization_of(names[0]);
                self.note_realized(names[0]);
                self.aux_name_idx += 1;
            }
            return Ok(names);
        }
        // `genMatchCongrEqns` works with `etaStruct := .none`, as `getEquationsFor` does: a structure discriminant
        // stays a variable that `casesOnStuckLHS` splits, not projections of it.
        self.realize_const(m, names[0], |me| {
            let eta = me.m.enter_eta_struct(false);
            let r = me.match_congr_eqns_realize(m, mi, names);
            me.m.exit_eta_struct(eta);
            r
        })
    }

    /// `genMatchCongrEqns`'s realization: the equations `names` of the matcher `m`.
    fn match_congr_eqns_realize(&mut self, m: Name, mi: MatcherInfo, names: Vec<Name>) -> R<Vec<Name>> {
        let n_alts = mi.alt_num_params.len();
        let Some(c) = self.m.find(m).cloned() else { return err("unknown matcher") };
        let num_discr_eqs = mi.discr_hnames.iter().filter(|h| h.is_some()).count();
        let us: Vec<crate::level::Level> = c.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, _) = self.m.forall_telescope_reducing(c.ty)?;
            let np = mi.num_params as usize;
            let nd = mi.num_discrs as usize;
            let params = xs[..np].to_vec();
            let motive = xs[np];
            let discrs = xs[np + 1..np + 1 + nd].to_vec();
            let alts = xs[xs.len() - n_alts..].to_vec();
            let mut types = Vec::new();
            let mut not_alts: Vec<Expr> = Vec::new();
            for i in 0..n_alts {
                let ai = &mi.alt_infos[i];
                let alt_ty = self.m.fdecl(self.m.fvar_id(alts[i])).ty;
                let overlapping: Vec<usize> = mi.overlaps.iter().filter(|(k, _)| *k as usize == i).flat_map(|(_, v)| v.iter().map(|&j| j as usize)).collect();
                let saved2 = self.m.lctx();
                let r = (|| {
                    // `forallAltVarsTelescope`: the pattern variables, the discriminant equations left in the type.
                    let (ys, _, args, alt_result) = self.forall_alt_telescope(alt_ty, ai.num_fields as usize, ai.has_unit_thunk, 0)?;
                    let saved3 = self.m.lctx();
                    let (_, res_body) = self.m.forall_telescope(alt_result);
                    let patterns = self.m.st_ref().app_args(res_body).1.to_vec();
                    self.m.set_lctx(saved3);
                    if patterns.len() != nd {
                        return err("unexpected alternative type");
                    }
                    let mut heqs = Vec::new();
                    for (k, (&d, &p)) in discrs.iter().zip(&patterns).enumerate() {
                        let t = self.mk_eq_heq(d, p)?;
                        let n = self.m.st().names.of(&format!("heq_{}", k + 1));
                        heqs.push(self.m.push_local(n, t, None, BI::Default, false));
                    }
                    let rhs = self.m.st().apps(alts[i], &args);
                    let rhs = self.mk_app_discr_eqs(rhs, &heqs, num_discr_eqs)?;
                    let mut hs = Vec::new();
                    for j in overlapping {
                        let h = self.instantiate_forall(not_alts[j], &patterns)?;
                        if let Some(h) = self.simp_h(h, patterns.len())? {
                            hs.push(h);
                        }
                    }
                    let fls = self.m.n("False");
                    let mut not_alt = self.cnst(fls, &[]);
                    for (&d, &p) in discrs.iter().zip(&patterns).rev() {
                        let e = self.mk_eq_heq(d, p)?;
                        not_alt = self.mk_arrow(e, not_alt)?;
                    }
                    let mut bs = discrs.clone();
                    bs.extend(ys.iter().copied());
                    let not_alt = self.m.mk_forall(&bs, not_alt)?;
                    let f = self.cnst(m, &us);
                    let mut lhs_args = params.clone();
                    lhs_args.push(motive);
                    lhs_args.extend(discrs.iter().copied());
                    lhs_args.extend(alts.iter().copied());
                    let lhs = self.m.st().apps(f, &lhs_args);
                    let (lt, rt) = (self.m.infer(lhs)?, self.m.infer(rhs)?);
                    let u = self.m.get_level(lt)?;
                    let mut t = self.mk_const_app("HEq", &[u], &[lt, lhs, rt, rhs]);
                    for &h in hs.iter().rev() {
                        t = self.mk_arrow(h, t)?;
                    }
                    let mut bs = params.clone();
                    bs.push(motive);
                    bs.extend(discrs.iter().copied());
                    bs.extend(alts.iter().copied());
                    bs.extend(ys.iter().copied());
                    let heq_pos = bs.len();
                    bs.extend(heqs.iter().copied());
                    let t = self.m.mk_forall(&bs, t)?;
                    Ok::<_, crate::meta::Ex>(((self.unfold_named_pattern(t), heq_pos), not_alt))
                })();
                self.m.set_lctx(saved2);
                let (t, na) = r?;
                types.push(t);
                not_alts.push(na);
            }
            Ok::<_, crate::meta::Ex>(types)
        })();
        self.m.set_lctx(saved);
        for (n, (ty, heq_pos)) in names.iter().zip(r?) {
            if self.in_file {
                let value = self.prove_cond_eq_thm(m, ty, heq_pos, mi.num_discrs as usize)?;
                self.add_realized_const(m, Const { name: *n, lparams: c.lparams.clone(), ty, kind: Kind::Thm { value: value.into(), all: Block::Alone }, unsafe_: false })?;
                self.fork_on_add(super::super::decl::AuxKind::Thm, false);
            } else {
                self.add_realized(Const { name: *n, lparams: c.lparams.clone(), ty, kind: Kind::Axiom, unsafe_: false });
            }
        }
        Ok(names)
    }

    /// Lean's `Match.mkAppDiscrEqs`: `alt` applied to its `h : discr = pattern` parameters, each the equation of
    /// `heqs` of its type.
    fn mk_app_discr_eqs(&mut self, alt: Expr, heqs: &[Expr], num_discr_eqs: usize) -> R<Expr> {
        let mut e = alt;
        let mut ty = self.m.infer(alt)?;
        for _ in 0..num_discr_eqs {
            let E::Pi(_, _, d, b) = self.m.st_ref().get(ty) else { return err("expecting more discriminant equations") };
            let mut found = None;
            for &h in heqs {
                let ht = self.m.fdecl(self.m.fvar_id(h)).ty;
                if self.m.is_def_eq(ht, d)? {
                    found = Some(h);
                    break;
                }
            }
            let Some(h) = found else { return err("could not find a discriminant equation") };
            e = self.m.st().app(e, h);
            ty = self.m.st().instantiate1(b, h);
        }
        Ok(e)
    }

    /// Lean's `simpH?` on the statement `∀ xs, eqs → False` with `num_eqs` equations: the hypothesis that an
    /// earlier alternative does not match, simplified as Lean's tactics do (equations whose sides agree dropped,
    /// pattern variables substituted, `HEq` made `Eq`, constructor equations split into their fields), `None` when
    /// it holds trivially (an equation between different constructors).
    pub(in crate::elab) fn simp_h(&mut self, h: Expr, num_eqs: usize) -> R<Option<Expr>> {
        let saved = self.m.lctx();
        let r = self.simp_h_core(h, num_eqs);
        self.m.set_lctx(saved);
        r
    }

    fn simp_h_core(&mut self, h: Expr, num_eqs: usize) -> R<Option<Expr>> {
        let (all, _) = self.m.forall_telescope(h);
        let (xs0, eqs0) = all.split_at(all.len() - num_eqs);
        // Each variable and equation with its place in `simpH`'s local context: `simpH` reverts what is left in that
        // order (`MVarId.revert`), the hypotheses `injection` and `heqToEq` add and those `substCore` reintroduces
        // after the others, so the statement's binders follow it, not the order the equations are processed in.
        let mut next = 0u64;
        let mut stamp = || { next += 1; next };
        let mut xs: Vec<(Expr, u64)> = xs0.iter().map(|&x| (x, stamp())).collect();
        // An equation `injection` makes has the name the constructor's `noConfusion` gives it, `field_eq` (Lean
        // 4.36's `mkNoConfusionType`); the others are the arrows of the hypothesis.
        let mut eqs: std::collections::VecDeque<(Expr, u64, Option<Name>)> =
            eqs0.iter().map(|&e| (self.m.fdecl(self.m.fvar_id(e)).ty, stamp(), None)).collect();
        let mut eqs_new: Vec<(Expr, u64, Option<Name>)> = Vec::new();
        let heq = self.m.n("HEq");
        while let Some((t, at, name)) = eqs.pop_front() {
            if let Some((_, lhs, rhs)) = self.match_eq(t)? {
                if self.m.with_transparency(crate::meta::Transparency::Default, |m| m.is_def_eq(lhs, rhs))? {
                    continue;
                }
                if matches!(self.m.st_ref().get(rhs), E::FVar(_)) && xs.iter().any(|&(x, _)| x == rhs) {
                    // `substCore`: the hypotheses that depend on `rhs` are reverted and reintroduced with `lhs` for
                    // it, in their order, after the others.
                    let ri = self.m.fvar_id(rhs);
                    xs.retain(|&(x, _)| x != rhs);
                    let mut moved: Vec<(u64, usize, usize)> = Vec::new();
                    for (i, (e, s, _)) in eqs.iter_mut().enumerate() {
                        if self.has_local(*e, rhs) {
                            *e = self.replace_fvar(*e, ri, lhs);
                            moved.push((*s, 0, i));
                        }
                    }
                    for (i, (e, s, _)) in eqs_new.iter_mut().enumerate() {
                        if self.has_local(*e, rhs) {
                            *e = self.replace_fvar(*e, ri, lhs);
                            moved.push((*s, 1, i));
                        }
                    }
                    for i in 0..xs.len() {
                        let (x, s) = xs[i];
                        let d = self.m.fdecl(self.m.fvar_id(x)).clone();
                        if self.has_local(d.ty, rhs) {
                            let t = self.replace_fvar(d.ty, ri, lhs);
                            let y = self.m.push_local(d.name, t, None, d.bi, false);
                            let xi = self.m.fvar_id(x);
                            for (e, _, _) in eqs.iter_mut().chain(eqs_new.iter_mut()) {
                                *e = self.replace_fvar(*e, xi, y);
                            }
                            xs[i] = (y, s);
                            moved.push((s, 2, i));
                        }
                    }
                    moved.sort();
                    for (_, list, i) in moved {
                        let s = match list { 0 => &mut eqs[i].1, 1 => &mut eqs_new[i].1, _ => &mut xs[i].1 };
                        *s = stamp();
                    }
                    continue;
                }
            }
            let (f, args) = self.m.st_ref().app_args(t);
            if self.m.st_ref().const_name(f) == Some(heq) && args.len() == 4 {
                if self.m.is_def_eq(args[0], args[2])? {
                    let e = self.mk_eq(args[1], args[3])?;
                    eqs.push_front((e, stamp(), name));
                    continue;
                }
                eqs_new.push((t, at, name));
                continue;
            }
            // `injection`: an equation between constructor applications.
            if let Some((_, a, b)) = self.match_eq(t)?
                && let (Some((ca, aa)), Some((cb, ba))) = (self.ctor_args(a)?, self.ctor_args(b)?)
            {
                if ca != cb {
                    return Ok(None);
                }
                let Some(crate::env::Const { kind: Kind::Ctor { nparams, .. }, ty: ctor_ty, .. }) = self.m.find(ca).cloned() else { return err("injection: not a constructor") };
                let np = nparams as usize;
                // The names of the constructor's fields, as its type binds them.
                let mut fields = Vec::new();
                let mut rest = ctor_ty;
                while let E::Pi(n, _, _, b) = self.m.st_ref().get(rest) {
                    fields.push(n);
                    rest = b;
                }
                let mut new = Vec::new();
                for (i, (&x, &y)) in aa[np..].iter().zip(&ba[np..]).enumerate() {
                    let xt = self.m.infer(x)?;
                    if self.m.is_prop(xt)? {
                        continue;
                    }
                    let named = fields.get(np + i).map(|&field| self.m.st().names.append_after(field, "_eq"));
                    new.push((self.mk_eq_heq(x, y)?, stamp(), named));
                }
                for e in new.into_iter().rev() {
                    eqs.push_front(e);
                }
                continue;
            }
            eqs_new.push((t, at, name));
        }
        eqs_new.sort_by_key(|&(_, s, _)| s);
        xs.sort_by_key(|&(_, s)| s);
        let fls = self.m.n("False");
        let mut r = self.cnst(fls, &[]);
        for &(e, _, name) in eqs_new.iter().rev() {
            r = match name {
                Some(name) => self.m.st().pi(name, crate::expr::BI::Default, e, r),
                None => self.mk_arrow(e, r)?,
            };
        }
        let used: Vec<Expr> = xs.iter().map(|&(x, _)| x).filter(|&x| self.has_local(r, x)).collect();
        let r = self.m.mk_forall(&used, r)?;
        // `simpH` introduces the variables and equations with `introN` (hygienic) and reverts them: each binder takes
        // a fresh macro scope.
        Ok(Some(self.scope_binders(r, used.len() + eqs_new.len())))
    }

    /// The first `n` binders of the `∀` `e`, each named with a fresh macro scope added.
    fn scope_binders(&mut self, e: Expr, n: usize) -> Expr {
        if n == 0 {
            return e;
        }
        let E::Pi(x, bi, d, b) = self.m.st_ref().get(e) else { return e };
        let k = self.fresh_macro_scope();
        let x = self.add_scope(x, k);
        let b = self.scope_binders(b, n - 1);
        self.m.st().pi(x, bi, d, b)
    }

    /// Lean's `constructorApp'?`: the constructor and arguments of `e`, a `Nat` offset `x + k` as
    /// `Nat.succ (x + (k-1))`, a numeral `n` as `Nat.succ (n-1)` (`litToCtor`), otherwise after `whnf`, where an error
    /// means none.
    pub(in crate::elab) fn ctor_args(&mut self, e: Expr) -> R<Option<(Name, Vec<Expr>)>> {
        if let Some((base, k)) = self.is_offset(e)? {
            if k == 0 {
                return Ok(None);
            }
            let arg = if k == 1 { base } else { let kk = self.mk_nat_lit_of(k - 1); self.m.mk_nat_add(base, kk) };
            return Ok(Some((self.m.k().nat_succ, vec![arg])));
        }
        if let Some(r) = self.constructor_app(e)? {
            return Ok(Some(r));
        }
        crate::meta::none_on_error(self.m.whnf(e).and_then(|w| self.constructor_app(w)))
    }

    /// Lean's `constructorApp?`: `e`, after `litToCtor`, an application of a constructor to all its parameters and
    /// fields.
    pub(in crate::elab) fn constructor_app(&mut self, e: Expr) -> R<Option<(Name, Vec<Expr>)>> {
        let e = self.lit_to_ctor(e)?;
        let (f, args) = self.m.st_ref().app_args(e);
        let c = crate::or_none!(self.m.st_ref().const_name(f));
        let Some(Const { kind: Kind::Ctor { nparams, nfields, .. }, .. }) = self.m.find(c) else { return Ok(None) };
        Ok(((*nparams + *nfields) as usize == args.len()).then(|| (c, args.to_vec())))
    }

    /// Lean's `litToCtor`: a natural number, integer or `Fin` literal (its type reduced, `getOfNatValue?`) as the
    /// constructor application it stands for; anything else as it is.
    fn lit_to_ctor(&mut self, e: Expr) -> R<Expr> {
        let e = self.m.instantiate_mvars(e);
        if let Some(n) = self.nat_value(e)? {
            return Ok(if n == 0 {
                self.mk_const_app("Nat.zero", &[], &[])
            } else {
                let p = self.mk_nat_lit_of(n - 1);
                self.mk_const_app("Nat.succ", &[], &[p])
            });
        }
        if let Some(i) = self.int_value(e)? {
            return Ok(if i < 0 {
                let p = self.mk_nat_lit_of((-(i + 1)) as u64);
                self.mk_const_app("Int.negSucc", &[], &[p])
            } else {
                let p = self.mk_nat_lit_of(i as u64);
                self.mk_const_app("Int.ofNat", &[], &[p])
            });
        }
        if let Some((n, v)) = self.fin_value(e)? {
            let (i, n) = (self.mk_nat_lit_of(v), self.mk_nat_lit_of(n));
            let nat = self.mk_const_app("Nat", &[], &[]);
            let lt_inst = self.mk_const_app("instLTNat", &[], &[]);
            let p = self.mk_const_app("LT.lt", &[crate::level::Level(0)], &[nat, lt_inst, i, n]);
            let dec = self.mk_const_app("Nat.decLt", &[], &[i, n]);
            let bool_ = self.mk_const_app("Bool", &[], &[]);
            let tt = self.mk_const_app("Bool.true", &[], &[]);
            let one = self.m.st().lv.succ(crate::level::LevelStore::ZERO);
            let refl = self.mk_const_app("Eq.refl", &[one], &[bool_, tt]);
            let h = self.mk_const_app("of_decide_eq_true", &[], &[p, dec, refl]);
            return Ok(self.mk_const_app("Fin.mk", &[], &[n, i, h]));
        }
        Ok(e)
    }

    /// Lean's `isOffset?`: `(s, k)` for `e` an offset `s + k` with `k > 0` syntactically (`Nat.succ`, `Nat.add`,
    /// `+` at `Nat`).
    pub(in crate::elab) fn is_offset(&mut self, e: Expr) -> R<Option<(Expr, u64)>> {
        let (f, args) = self.m.st_ref().app_args(e);
        let n = crate::or_none!(self.m.st_ref().const_name(f).map(|c| self.m.st_ref().names.display(c)));
        let get_offset = |me: &mut Self, a: Expr| -> R<(Expr, u64)> { Ok(me.is_offset(a)?.unwrap_or((a, 0))) };
        Ok(match (n.as_str(), args.len()) {
            ("Nat.succ", 1) => {
                let (s, k) = get_offset(self, args[0])?;
                Some((s, k + 1))
            }
            ("Nat.add", 2) | ("Add.add", 4) | ("HAdd.hAdd", 6) => {
                let (a, b) = (args[args.len() - 2], args[args.len() - 1]);
                if n != "Nat.add" {
                    let nat = self.m.k().nat;
                    let t = args[0];
                    if self.m.st_ref().const_name(t) != Some(nat) {
                        return Ok(None);
                    }
                }
                let v = crate::or_none!(self.nat_value(b)?);
                let (s, k) = get_offset(self, a)?;
                Some((s, k + v))
            }
            _ => None,
        })
    }
}
