//! Lean's `IndPredBelow` (`Meta/IndPredBelow`): for a recursive inductive predicate `I`, the inductive predicate
//! `I.below` and the theorem `I.brecOn`. A proof of an inductive predicate cannot eliminate into a proposition
//! holding nested proofs, so `I.below` is an inductive with one constructor per constructor of `I`, which carries,
//! for each recursive argument, its `below` proof and its motive proof.
use super::Elab;
use crate::core::Core;
use crate::env::{Const, Block, Kind};
use crate::expr::{BI, E, Expr};
use crate::level::Level;
use crate::meta::{err, R};
use crate::modules::Exported;
use crate::name::Name;
use super::matcher::{AltLhs, DiscrInfo, Pattern};
use rustc_hash::FxHashMap;

/// Lean's `IndPredBelow.RecursionContext`: for proofs `h : ∀ x y z, I …`, the `below` inductive and a proof of
/// `∀ x y z, I.below … (h x y z)` (to rewrite further matches on `h`), and the motive index and a proof of the
/// motive at `h` (to replace recursive calls on `h`).
#[derive(Clone, Default)]
pub(in crate::elab) struct RecursionContext {
    pub belows: FxHashMap<u32, (Name, Expr)>,
    pub motives: FxHashMap<u32, (usize, Expr)>,
}

/// Lean's `IndPredBelow.NewDecl`: a pattern variable a rewritten match adds, the proof of `below` or of a motive for
/// the pattern variables `vars`.
#[derive(Clone)]
enum NewDecl {
    Below { x: u32, ind: Name, vars: Vec<u32> },
    Motive { x: u32, idx: usize, vars: Vec<u32> },
}

impl NewDecl {
    fn decl(&self) -> u32 {
        match self {
            NewDecl::Below { x, .. } | NewDecl::Motive { x, .. } => *x,
        }
    }
}

/// The variables that bind pattern `p` completely (Lean's `collectDirectVarsInPattern`).
fn direct_vars(p: &Pattern) -> Vec<u32> {
    match p {
        Pattern::Var(v) => vec![*v],
        Pattern::As(v, q, _) => {
            let mut out = vec![*v];
            out.extend(direct_vars(q));
            out
        }
        _ => Vec::new(),
    }
}

/// Lean's `IndPredBelow.Context`.
struct Ctx {
    lparams: Vec<Name>,
    large_elim: bool,
    params: Vec<Expr>,
    motives: Vec<Expr>,
    minors: Vec<Expr>,
    rec_names: Vec<Name>,
    below_names: Vec<Name>,
    brec_on_names: Vec<Name>,
}

impl<C: Core> Elab<C> {
    /// Lean's `IndPredBelow.mkBelow` for the type `ind` of a block just declared: `I.below` (with its `casesOn`) and
    /// `I.brecOn` for each type of the block, when `ind` is a safe, recursive inductive predicate.
    pub(super) fn add_ind_pred_below(&mut self, ind: Name, exported: Exported) -> R<()> {
        if !self.is_inductive_predicate_name(ind)? {
            return Ok(());
        }
        let Some(k) = self.m.find(ind).cloned() else { return Ok(()) };
        let Kind::Induct { all, is_rec, nnested, .. } = k.kind.clone() else { return Ok(()) };
        if k.unsafe_ || !is_rec {
            return Ok(());
        }
        let rec_name = self.m.st().names.str(ind, "rec");
        let Some(rec) = self.m.find(rec_name).cloned() else { return err("IndPredBelow: no recursor") };
        let Kind::Rec { nparams, nmotives, nminors, .. } = rec.kind.clone() else { return err("IndPredBelow: not a recursor") };
        let large_elim = rec.lparams.len() > k.lparams.len();
        // A large-eliminating predicate's recursor at `Prop`.
        let t = if large_elim {
            let us: Vec<Level> = std::iter::once(crate::level::LevelStore::ZERO)
                .chain(rec.lparams[1..].iter().map(|&p| self.m.st().lv.param(p))).collect();
            self.m.st().instantiate_lparams(rec.ty, &rec.lparams, &us)
        } else {
            rec.ty
        };
        let saved = self.m.lctx();
        let r = (|| {
            let n = (nparams + nmotives + nminors) as usize;
            let mut xs = Vec::new();
            let mut t = t;
            for _ in 0..n {
                let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) else { return err("IndPredBelow: recursor binders") };
                let h = self.m.push_local(x, d, None, bi, false);
                xs.push(h);
                t = self.m.st().instantiate1(b, h);
            }
            let (np, nm) = (nparams as usize, nmotives as usize);
            let indexed = |me: &mut Self, base: &str| -> Vec<Name> {
                let mut v: Vec<Name> = all.iter().map(|&a| me.m.st().names.str(a, base)).collect();
                let first = me.m.st().names.str(all[0], base);
                for i in 1..=nnested as usize {
                    v.push(me.append_index_after(first, i));
                }
                v
            };
            let ctx = Ctx {
                lparams: k.lparams.clone(),
                large_elim,
                params: xs[..np].to_vec(),
                motives: xs[np..np + nm].to_vec(),
                minors: xs[np + nm..].to_vec(),
                rec_names: indexed(self, "rec"),
                below_names: indexed(self, "below"),
                brec_on_names: indexed(self, "brecOn"),
            };
            self.mk_below_inductives(&ctx, exported)?;
            self.mk_ind_pred_brec_on(&ctx, exported)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// The index of the motive heading `ty`'s conclusion, under its binders (Lean's `isIH`).
    fn ih_motive(&self, ctx: &Ctx, ty: Expr) -> Option<usize> {
        let st = self.m.st_ref();
        let mut t = ty;
        while let E::Pi(_, _, _, b) = st.get(t) {
            t = b;
        }
        while let E::App(f, _) = st.get(t) {
            t = f;
        }
        ctx.motives.iter().position(|&m| m == t)
    }

    /// `@B params… motives…` for the `below` of motive `i` (Lean's `mkBelowAppOfIdx`).
    fn below_app(&mut self, ctx: &Ctx, i: usize) -> Expr {
        let us: Vec<Level> = ctx.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let c = self.m.st().cnst(ctx.below_names[i], &us);
        let c = self.m.st().apps(c, &ctx.params);
        self.m.st().apps(c, &ctx.motives)
    }

    /// The motive application in `ty`, under its binders and arguments, replaced by its `below` (Lean's
    /// `ihTypeToBelowType`).
    fn ih_type_to_below_type(&mut self, ctx: &Ctx, ty: Expr) -> R<Expr> {
        match self.m.st_ref().get(ty) {
            E::FVar(_) => {
                let Some(i) = ctx.motives.iter().position(|&m| m == ty) else { return err("IndPredBelow: not a motive") };
                Ok(self.below_app(ctx, i))
            }
            E::App(f, a) => {
                let f = self.ih_type_to_below_type(ctx, f)?;
                Ok(self.m.st().app(f, a))
            }
            E::Pi(x, bi, d, b) => {
                let b = self.ih_type_to_below_type(ctx, b)?;
                Ok(self.m.st().pi(x, bi, d, b))
            }
            _ => err("IndPredBelow: unexpected induction hypothesis type"),
        }
    }

    /// Every binder of `t` but the last implicit (Lean's `toImplicit`).
    fn to_implicit(&mut self, t: Expr) -> Expr {
        match self.m.st_ref().get(t) {
            E::Pi(x, _, d, b) if matches!(self.m.st_ref().get(b), E::Pi(..)) => {
                let b = self.to_implicit(b);
                self.m.st().pi(x, BI::Implicit, d, b)
            }
            _ => t,
        }
    }

    /// The locals of `t`'s binders (not reducing), as `forallTelescope` makes them.
    fn telescope_locals_all(&mut self, t: Expr) -> (Vec<Expr>, Expr) {
        let mut xs = Vec::new();
        let mut t = t;
        while let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) {
            let h = self.m.push_local(x, d, None, bi, false);
            xs.push(h);
            t = self.m.st().instantiate1(b, h);
        }
        (xs, t)
    }

    /// Lean's `mkBelowInductives`: the `below` inductives, one per motive, declared as one block, and their
    /// `casesOn`.
    fn mk_below_inductives(&mut self, ctx: &Ctx, exported: Exported) -> R<()> {
        let mut params_and_motives = ctx.params.clone();
        params_and_motives.extend(&ctx.motives);
        let nparams = params_and_motives.len() as u32;
        let mut block = Vec::new();
        let mut ctor_consts = Vec::new();
        let mut minor_idx = 0;
        for (mi, &motive) in ctx.motives.iter().enumerate() {
            let name = ctx.below_names[mi];
            let motive_ty = self.m.infer(motive)?;
            let implicit = self.to_implicit(motive_ty);
            let ty = self.m.mk_forall(&params_and_motives, implicit)?;
            let nindices = {
                let mut n = 0;
                let mut t = motive_ty;
                while let E::Pi(_, _, _, b) = self.m.st_ref().get(t) {
                    n += 1;
                    t = b;
                }
                n
            };
            let mut ctors = Vec::new();
            while minor_idx < ctx.minors.len() {
                let minor = ctx.minors[minor_idx];
                let minor_ty = self.m.infer(minor)?;
                if self.ih_motive(ctx, minor_ty) != Some(mi) {
                    break;
                }
                let minor_name = self.m.fdecl(self.m.fvar_id(minor)).name;
                let ctor_name = self.m.st().names.append(name, minor_name);
                let saved = self.m.lctx();
                let r = (|| {
                    let (args, body) = self.telescope_locals_all(minor_ty);
                    let mut vars = params_and_motives.clone();
                    for &a in &args {
                        let aty = self.m.infer(a)?;
                        if self.ih_motive(ctx, aty).is_some() {
                            let bty = self.ih_type_to_below_type(ctx, aty)?;
                            let ih = self.fresh_user_name_of("ih");
                            let below = self.m.push_local(ih, bty, None, BI::Default, false);
                            vars.push(below);
                        }
                        vars.push(a);
                    }
                    let body = self.ih_type_to_below_type(ctx, body)?;
                    let t = self.m.mk_forall(&vars, body)?;
                    Ok::<_, crate::meta::Ex>((t, (vars.len() - params_and_motives.len()) as u32))
                })();
                self.m.set_lctx(saved);
                let (cty, nfields) = r?;
                ctor_consts.push(Const {
                    name: ctor_name,
                    lparams: ctx.lparams.clone(),
                    ty: cty,
                    kind: Kind::Ctor { induct: name, cidx: ctors.len() as u32, nparams, nfields },
                    unsafe_: false,
                });
                ctors.push(ctor_name);
                minor_idx += 1;
            }
            block.push(Const {
                name,
                lparams: ctx.lparams.clone(),
                ty,
                kind: Kind::Induct { nparams, nindices, all: ctx.below_names.clone(), ctors, is_rec: false, reflexive: false, nnested: 0 },
                unsafe_: false,
            });
        }
        block.extend(ctor_consts);
        // `addDecl` registers the namespaces of the block's names.
        for k in &block {
            self.register_name_prefixes(k.name)?;
            if matches!(k.kind, Kind::Induct { .. }) {
                let rec = self.m.st().names.str(k.name, "rec");
                self.register_name_prefixes(rec)?;
            }
        }
        self.declare_inductive(&block, crate::env::NestedRecursors::Elaborator).map_err(crate::meta::Ex::error)?;
        let mut names: Vec<Name> = block.iter().map(|c| c.name).collect();
        for &b in &ctx.below_names {
            names.push(self.m.st().names.str(b, "rec"));
        }
        for n in names {
            let added = self.m.env_get(n).cloned().expect("a constant declare_inductive added");
            self.effects.consts.push(added);
        }
        for &b in &ctx.below_names {
            self.add_cases_on(b, exported)?;
        }
        Ok(())
    }

    /// Lean's `IndPredBelow.mkBRecOn`: for each motive, the theorem `brecOn` proving it from functionals `F_i` that
    /// prove it given the `below` proof (`withBRecOnArgs`).
    fn mk_ind_pred_brec_on(&mut self, ctx: &Ctx, exported: Exported) -> R<()> {
        // The functionals `F_i : (majors) → below majors → motive majors`.
        let mut new_minors = Vec::new();
        for (i, &motive) in ctx.motives.iter().enumerate() {
            let motive_ty = self.m.infer(motive)?;
            let saved = self.m.lctx();
            let r = (|| {
                let (majors, _) = self.telescope_locals_all(motive_ty);
                let below = self.below_app(ctx, i);
                let below = self.m.st().apps(below, &majors);
                let goal = self.m.st().apps(motive, &majors);
                // `mkArrow`: a binder named `x` with a fresh macro scope.
                let x = self.fresh_user_name_of("x");
                let arrow = self.m.st().pi(x, BI::Default, below, goal);
                self.m.mk_forall(&majors, arrow)
            })();
            self.m.set_lctx(saved);
            let fty = r?;
            let f = self.m.st().names.of(&format!("F_{}", i + 1));
            new_minors.push(self.m.push_local(f, fty, None, BI::Default, false));
        }
        // The recursor's arguments: the parameters, the `below`s as motives, and the minors building `below` proofs.
        let mut proof_args = ctx.params.clone();
        for i in 0..ctx.motives.len() {
            let b = self.below_app(ctx, i);
            proof_args.push(b);
        }
        for &minor in &ctx.minors {
            let minor_ty = self.m.infer(minor)?;
            let Some(i) = self.ih_motive(ctx, minor_ty) else { return err("IndPredBelow: minor without motive") };
            let minor_name = self.m.fdecl(self.m.fvar_id(minor)).name;
            let below_ctor = self.m.st().names.append(ctx.below_names[i], minor_name);
            let saved = self.m.lctx();
            let r = (|| {
                let (args, _) = self.telescope_locals_all(minor_ty);
                let mut vars = Vec::new();
                let mut cargs = Vec::new();
                for &a in &args {
                    let aty = self.m.infer(a)?;
                    if let Some(i2) = self.ih_motive(ctx, aty) {
                        let bty = self.ih_type_to_below_type(ctx, aty)?;
                        let ih = self.fresh_user_name_of("ih");
                        let new_ih = self.m.push_local(ih, bty, None, BI::Default, false);
                        // `fun a => F_i2 (f a) (newIH a)`.
                        let saved = self.m.lctx();
                        let pr = (|| {
                            let (ys, body) = self.telescope_locals_all(aty);
                            let (_, body_args) = self.m.st().app_args(body);
                            let f = self.m.st().apps(new_minors[i2], &body_args);
                            let ih_app = self.m.st().apps(new_ih, &ys);
                            let p = self.m.st().app(f, ih_app);
                            self.m.mk_lambda(&ys, p)
                        })();
                        self.m.set_lctx(saved);
                        let proof = pr?;
                        vars.push(new_ih);
                        cargs.push(new_ih);
                        cargs.push(proof);
                    } else {
                        vars.push(a);
                        cargs.push(a);
                    }
                }
                let us: Vec<Level> = ctx.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
                let c = self.m.st().cnst(below_ctor, &us);
                let c = self.m.st().apps(c, &ctx.params);
                let c = self.m.st().apps(c, &ctx.motives);
                let c = self.m.st().apps(c, &cargs);
                self.m.mk_lambda(&vars, c)
            })();
            self.m.set_lctx(saved);
            proof_args.push(r?);
        }
        let mut us: Vec<Level> = ctx.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        if ctx.large_elim {
            us.insert(0, crate::level::LevelStore::ZERO);
        }
        for (i, &motive) in ctx.motives.iter().enumerate() {
            let motive_ty = self.m.infer(motive)?;
            let saved = self.m.lctx();
            let r = (|| {
                // The majors implicit but the last.
                let mut majors = Vec::new();
                let mut t = motive_ty;
                while let E::Pi(x, _, d, b) = self.m.st_ref().get(t) {
                    let last = !matches!(self.m.st_ref().get(b), E::Pi(..));
                    let h = self.m.push_local(x, d, None, if last { BI::Default } else { BI::Implicit }, false);
                    majors.push(h);
                    t = self.m.st().instantiate1(b, h);
                }
                let rec = self.m.st().cnst(ctx.rec_names[i], &us);
                let rec = self.m.st().apps(rec, &proof_args);
                let rec = self.m.st().apps(rec, &majors);
                let f = self.m.st().apps(new_minors[i], &majors);
                let proof = self.m.st().app(f, rec);
                let goal = self.m.st().apps(motive, &majors);
                let mut vars = ctx.params.clone();
                vars.extend(&ctx.motives);
                vars.extend(&majors);
                vars.extend(&new_minors);
                let value = self.m.mk_lambda(&vars, proof)?;
                let ty = self.m.mk_forall(&vars, goal)?;
                Ok::<_, crate::meta::Ex>((ty, value))
            })();
            self.m.set_lctx(saved);
            let (ty, value) = r?;
            let c = Const { name: ctx.brec_on_names[i], lparams: ctx.lparams.clone(), ty, kind: Kind::Thm { value: value.into(), all: Block::Alone }, unsafe_: false };
            self.add_derived(c, exported, &[])?;
        }
        Ok(())
    }

    /// Lean's `mkFreshUserName`: `base` with a fresh macro scope.
    fn fresh_user_name_of(&mut self, base: &str) -> Name {
        let n = self.m.n(base);
        self.inaccessible(n)
    }

    /// Lean's `IndPredBelow.mkBelowMatcher`: the match `app` with a `below` discriminant after each discriminant that
    /// is a proof `ctx` has a `below` for, its patterns turned into patterns of the `below` inductive exposing the
    /// motive proofs of recursive arguments, and each alternative transformed by `transform` in the context
    /// extended by the new pattern variables. `None` when no discriminant has a `below`.
    pub(in crate::elab) fn mk_below_matcher(&mut self, app: &super::predef::MatcherApp, below_params: &[Expr], nreal_params: usize, ctx: &RecursionContext,
        transform: &mut dyn FnMut(&mut Self, &RecursionContext, Expr) -> R<Expr>) -> R<Option<Expr>> {
        let mut input = self.mk_matcher_input_in_context(app, false)?;
        let mut discrs = app.discrs.clone();
        let mut match_type_add: Vec<(usize, Name)> = Vec::new();
        let old_counts: Vec<usize> = input.lhss.iter().map(|l| l.fvar_decls.len()).collect();
        let mut new_decls: Vec<Vec<NewDecl>> = vec![Vec::new(); input.lhss.len()];
        let mut i = discrs.len();
        while i > 0 {
            i -= 1;
            let discr = self.m.whnf_core(discrs[i])?;
            let (h, dargs) = self.m.st_ref().app_args(discr);
            let dargs = dargs.to_vec();
            let E::FVar(var) = self.m.st_ref().get(h) else { continue };
            let Some((below_name, below)) = ctx.belows.get(&var).cloned() else { continue };
            let b = self.m.st().apps(below, &dargs);
            discrs.insert(i + 1, b);
            let mut new_lhss = Vec::new();
            for (j, lhs) in input.lhss.iter().enumerate() {
                let (l, adds) = self.with_pattern_decls(&lhs.fvar_decls, |me|
                    me.add_below_pattern(below_name, i, lhs, below_params, nreal_params))?;
                new_lhss.push(l);
                new_decls[j].extend(adds);
            }
            input.discr_infos.insert(i + 1, DiscrInfo::default());
            input.lhss = new_lhss;
            match_type_add.push((i, below_name));
        }
        if match_type_add.is_empty() {
            return Ok(None);
        }
        // The `below` variables inserted after their proofs, in the match type and in the motive.
        let saved = self.m.lctx();
        let r = (|| {
            let (vars, body) = self.telescope_locals_all(input.match_type);
            let vars = self.add_below_vars(&match_type_add, vars, below_params)?;
            self.m.mk_forall(&vars, body)
        })();
        self.m.set_lctx(saved);
        input.match_type = r?;
        let saved = self.m.lctx();
        let r = (|| {
            let (vars, body) = self.lambda_telescope(app.motive);
            let vars = self.add_below_vars(&match_type_add, vars, below_params)?;
            self.m.mk_lambda(&vars, body)
        })();
        self.m.set_lctx(saved);
        let motive = r?;
        input.name = self.mk_aux_decl_name("match");
        let has_eqns = input.discr_infos.iter().any(|d| d.h_name.is_some());
        let lhss = input.lhss.clone();
        let mut res = self.mk_matcher(input)?;
        self.add_matcher(&mut res)?;
        self.m.check(res.matcher)?;
        let mut alts = Vec::new();
        for (idx, &alt) in app.alts.iter().enumerate() {
            let lhs = &lhss[idx];
            let fvars: Vec<Expr> = lhs.fvar_decls.iter().map(|&x| self.m.st().fvar(x)).collect();
            let old = old_counts[idx];
            let mut t = self.m.st().beta(alt, &fvars[..old]);
            // Previously `Unit → motive …`, now with variables.
            if old == 0 && !has_eqns && !fvars.is_empty() {
                let unit_name = self.m.n("Unit.unit");
                let unit = self.m.st().cnst(unit_name, &[]);
                t = self.m.st().beta(t, &[unit]);
            }
            let mut c = ctx.clone();
            for d in &new_decls[idx] {
                match d {
                    NewDecl::Below { x, ind, vars } => {
                        let e = self.m.st().fvar(*x);
                        for &v in vars {
                            c.belows.insert(v, (*ind, e));
                        }
                    }
                    NewDecl::Motive { x, idx, vars } => {
                        let e = self.m.st().fvar(*x);
                        for &v in vars {
                            c.motives.insert(v, (*idx, e));
                        }
                    }
                }
            }
            alts.push(self.with_pattern_decls(&lhs.fvar_decls, |me| {
                let body = transform(me, &c, t)?;
                me.m.mk_lambda(&fvars, body)
            })?);
        }
        let new_app = self.m.st().app(res.matcher, motive);
        let new_app = self.m.st().apps(new_app, &discrs);
        Ok(Some(self.m.st().apps(new_app, &alts)))
    }

    /// Run an alternative under the pattern variables recorded for that alternative.
    fn with_pattern_decls<T>(&mut self, vars: &[u32], k: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let saved = self.m.lctx();
        let mut ctx = saved;
        for &x in vars {
            let name = self.m.fdecl(x).name;
            ctx = self.m.ctx_push(ctx, x, name);
        }
        self.m.set_lctx(ctx);
        let result = k(self);
        self.m.set_lctx(saved);
        result
    }

    /// `addVars` of `mkBelowMatcher`: a `below` variable after each discriminant `match_type_add` names.
    fn add_below_vars(&mut self, match_type_add: &[(usize, Name)], mut vars: Vec<Expr>, below_params: &[Expr]) -> R<Vec<Expr>> {
        for &(i, ind) in match_type_add {
            let ty = self.to_below_type(ind, vars[i], below_params)?;
            let n = self.m.n("below");
            let x = self.m.push_local(n, ty, None, BI::Default, false);
            vars.insert(i + 1, x);
        }
        Ok(vars)
    }

    /// `toBelowType`: for `h : ∀ x y z, I a b c`, the type `∀ x y z, @B params… motives… b c (h x y z)`.
    fn to_below_type(&mut self, below_ind: Name, h: Expr, below_params: &[Expr]) -> R<Expr> {
        let ty = self.m.infer(h)?;
        let saved = self.m.lctx();
        let r = (|| {
            let (more, body) = self.m.forall_telescope_reducing(ty)?;
            let body = self.m.whnf(body)?;
            let (f, args) = self.m.st_ref().app_args(body);
            let args = args.to_vec();
            let E::Const(nm, us) = self.m.st_ref().get(f) else { return err("expected constant application") };
            let us = self.m.st_ref().lv.list_get(us).to_vec();
            let Some(Kind::Induct { nparams, .. }) = self.m.const_kind(nm).cloned() else { return err("expected an inductive") };
            let c = self.m.st().cnst(below_ind, &us);
            let c = self.m.st().apps(c, below_params);
            let c = self.m.st().apps(c, &args[nparams as usize..]);
            let ha = self.m.st().apps(h, &more);
            let c = self.m.st().app(c, ha);
            self.m.mk_forall(&more, c)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `addBelowPattern`: the `idx`th pattern of `lhs` split into a pattern on the proof and one on its `below`.
    fn add_below_pattern(&mut self, ind: Name, idx: usize, lhs: &AltLhs, below_params: &[Expr], nreal_params: usize) -> R<(AltLhs, Vec<NewDecl>)> {
        let Some(orig) = lhs.patterns.get(idx).cloned() else { return err("invalid amount of patterns") };
        let mut decls = Vec::new();
        let (pred, below) = self.convert_to_below(ind, &orig, None, below_params, nreal_params, &mut decls)?;
        let mut patterns = lhs.patterns[..idx].to_vec();
        patterns.push(pred);
        patterns.push(below);
        patterns.extend_from_slice(&lhs.patterns[idx + 1..]);
        let mut fvar_decls = lhs.fvar_decls.clone();
        fvar_decls.extend(decls.iter().map(|d| d.decl()));
        Ok((AltLhs { reference: lhs.reference.clone(), fvar_decls, patterns }, decls))
    }

    /// The fields of `below` constructor `ctor` that hold motive proofs: per recursive argument, its motive's index
    /// and the index of the field it is about (Lean's `belowRecIndices`).
    fn below_rec_indices(&mut self, ctor: Name, nreal_params: usize) -> R<Vec<(usize, usize)>> {
        let Some(c) = self.m.find(ctor).cloned() else { return err("unknown below constructor") };
        let Kind::Ctor { nparams, .. } = c.kind else { return err("not a constructor") };
        let saved = self.m.lctx();
        let r = (|| {
            let (vars, _) = self.telescope_locals_all(c.ty);
            let np = nparams as usize;
            let motives = vars[nreal_params..np].to_vec();
            let mut out = Vec::new();
            for &e in &vars[np..] {
                let ty = self.m.infer(e)?;
                let st = self.m.st_ref();
                let mut t = ty;
                while let E::Pi(_, _, _, b) = st.get(t) {
                    t = b;
                }
                let E::App(f, a) = st.get(t) else { continue };
                let (ah, _) = st.app_args(a);
                if !matches!(st.get(ah), E::FVar(_)) {
                    continue;
                }
                let (fh, _) = st.app_args(f);
                if !matches!(st.get(fh), E::FVar(_)) {
                    continue;
                }
                let Some(mi) = motives.iter().position(|&m| m == fh) else { continue };
                let ai = vars.iter().position(|&v| v == ah).unwrap_or(vars.len());
                out.push((mi, ai.saturating_sub(np)));
            }
            Ok(out)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `convertToBelow`: pattern `p` on a proof of an inductive predicate as a pair of patterns, one on the proof and
    /// one on its `below` (of the inductive `below_ind`), exposing as many motive and `below` proofs as it can.
    #[allow(clippy::too_many_arguments)]
    fn convert_to_below(&mut self, below_ind: Name, p: &Pattern, var: Option<Expr>, below_params: &[Expr], nreal_params: usize,
        decls: &mut Vec<NewDecl>) -> R<(Pattern, Pattern)> {
        match p {
            Pattern::Ctor(ctor, us, _, fields) => {
                let Some(Kind::Ctor { induct, .. }) = self.m.const_kind(*ctor).cloned() else { return err("not a constructor") };
                let short = {
                    let names = &self.m.st_ref().names;
                    let (ps, cs) = (names.parts(induct), names.parts(*ctor));
                    cs[ps.len()..].to_vec()
                };
                let mut below_ctor = below_ind;
                for part in short {
                    below_ctor = self.m.st().names.mk(below_ctor, part);
                }
                let Some(bc) = self.m.find(below_ctor).cloned() else { return err("unknown below constructor") };
                let ty = self.m.st().instantiate_lparams(bc.ty, &bc.lparams, us);
                let ty = self.instantiate_forall(ty, below_params)?;
                let field_exprs: Vec<Expr> = fields.iter().map(|f| self.pattern_expr(f)).collect();
                let ty = self.instantiate_forall(ty, &field_exprs)?;
                let rec_idxs = self.below_rec_indices(below_ctor, nreal_params)?;
                let (vars, _) = self.telescope_locals_all(ty);
                let mut below_fields = fields.clone();
                let mut i = 0;
                while i + 1 < vars.len() {
                    let vty = self.m.infer(vars[i])?;
                    let ind2 = {
                        let st = self.m.st_ref();
                        let mut t = vty;
                        while let E::Pi(_, _, _, b) = st.get(t) {
                            t = b;
                        }
                        let (f, _) = st.app_args(t);
                        st.const_name(f)
                    };
                    let Some(ind2) = ind2 else { return err("unexpected below field") };
                    let Some(&(motive_idx, real_idx)) = rec_idxs.get(i / 2) else { return err("unexpected below field") };
                    let (pp, bp) = self.convert_to_below(ind2, &below_fields[real_idx].clone(), Some(vars[i]), below_params, nreal_params, decls)?;
                    below_fields[real_idx] = pp.clone();
                    let mx = self.m.fvar_id(vars[i + 1]);
                    decls.push(NewDecl::Motive { x: mx, idx: motive_idx, vars: direct_vars(&pp) });
                    below_fields.push(bp);
                    below_fields.push(Pattern::Var(mx));
                    i += 2;
                }
                let ctor_pattern = Pattern::Ctor(below_ctor, us.clone(), below_params.to_vec(), below_fields);
                let orig = self.pattern_expr(p);
                Ok((Pattern::Inaccessible(orig), ctor_pattern))
            }
            Pattern::As(v, q, h) => {
                let (pp, bp) = self.convert_to_below(below_ind, q, var, below_params, nreal_params, decls)?;
                Ok((Pattern::As(*v, Box::new(pp), *h), bp))
            }
            _ => {
                if let Some(var) = var {
                    let x = self.m.fvar_id(var);
                    decls.push(NewDecl::Below { x, ind: below_ind, vars: direct_vars(p) });
                    return Ok((p.clone(), Pattern::Var(x)));
                }
                let old = self.pattern_expr(p);
                let tgt = self.to_below_type(below_ind, old, below_params)?;
                let n = self.fresh_user_name_of("h");
                let h = self.m.push_local(n, tgt, None, BI::Default, false);
                let x = self.m.fvar_id(h);
                decls.push(NewDecl::Below { x, ind: below_ind, vars: direct_vars(p) });
                Ok((p.clone(), Pattern::Var(x)))
            }
        }
    }
}
