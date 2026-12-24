//! Lean's auxiliary constructions of an inductive type from its recursor (`Lean.Meta.Constructions`): `casesOn`
//! (Lean's `mkCasesOn`, through the projections for a structure-like proposition), `recOn` (`mkRecOn`) and
//! `ctorIdx` (`mkCtorIdx`), `ctorElimType`, `ctorElim` and each constructor's `elim` (`mkCtorElim`), and
//! `noConfusionType` (`mkNoConfusionType`), `noConfusion` (`mkNoConfusionCoreImp`) and each constructor's
//! `noConfusion` (`mkNoConfusionCtors`), and `below`/`brecOn` (`mkBelow`, `mkBRecOn`).
use super::Elab;
use crate::core::Core;
use crate::env::{Const, Hints, Block, Kind};
use crate::expr::{E, Expr};
use crate::level::Level;
use crate::meta::{R, err};
use crate::name::Name;

mod brec_on;

impl<C: Core> Elab<C> {
    /// The binders of `t` as locals, with the body under them.
    pub(super) fn telescope_locals(&mut self, t: Expr) -> (Vec<Expr>, Expr) {
        let mut xs = Vec::new();
        let mut t = t;
        while let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) {
            let h = self.m.push_local(x, d, None, bi, false);
            xs.push(h);
            t = self.m.st().instantiate1(b, h);
        }
        (xs, t)
    }

    /// Lean's `typeFormerTypeLevel` first inspects explicit binders, opening a reducing
    /// telescope only when a definition hides the result sort or more indices.
    pub(super) fn type_former_level(&mut self, ty: Expr) -> R<Option<Level>> {
        let mut t = ty;
        while let E::Pi(_, _, _, b) = self.m.st_ref().get(t) { t = b; }
        if let E::Sort(u) = self.m.st_ref().get(t) { return Ok(Some(u)); }
        let ctx = self.m.lctx();
        let body = self.m.with_transparency(crate::meta::Transparency::Default, |m| {
            let (_, body) = m.forall_telescope_reducing(ty)?;
            m.whnf(body)
        });
        self.m.set_lctx(ctx);
        Ok(match self.m.st_ref().get(body?) {
            E::Sort(u) => Some(u),
            _ => None,
        })
    }

    /// The recursor of `ind` with its counts: parameters, motives, minor premises and indices.
    fn recursor(&mut self, ind: Name) -> R<(Const, usize, usize, usize, usize)> {
        let rec_name = self.m.st().names.str(ind, "rec");
        let Some(rec) = self.m.env_get(rec_name).cloned() else {
            return err(format!("unknown recursor of '{}'", self.m.st_ref().names.display(ind)));
        };
        let Kind::Rec { nparams, nmotives, nminors, nindices, .. } = rec.kind else { unreachable!("a recursor") };
        Ok((rec, nparams as usize, nmotives as usize, nminors as usize, nindices as usize))
    }

    /// Lean's `isCasesOnViaProjs`: `ind` is a structure-like proposition (one constructor, no indices, not
    /// recursive) that eliminates into every universe, so its fields are proofs its projections give.
    fn is_cases_on_via_projs(&mut self, ind: Name) -> R<bool> {
        let Some(c) = self.m.env_get(ind).cloned() else { return Ok(false) };
        let Kind::Induct { nindices, ctors, is_rec, .. } = c.kind else { return Ok(false) };
        if ctors.len() != 1 || nindices != 0 || is_rec {
            return Ok(false);
        }
        if self.type_former_level(c.ty)? != Some(crate::level::LevelStore::ZERO) {
            return Ok(false);
        }
        // Large elimination: the recursor has a universe of its own for the motive.
        let rec_name = self.m.st().names.str(ind, "rec");
        Ok(self.m.env_get(rec_name).is_some_and(|r| r.lparams.len() > c.lparams.len()))
    }

    /// Lean's `mkCasesOnViaProjs?`: `I.casesOn` of a structure-like proposition, its minor premise applied to the
    /// projections of the major premise; parameters, motive, major premise, minor premise.
    fn mk_cases_on_via_projs(&mut self, ind: Name) -> R<Const> {
        let (rec, np, _, _, _) = self.recursor(ind)?;
        let Some(Kind::Induct { ctors, .. }) = self.m.env_get(ind).map(|c| c.kind.clone()) else { unreachable!("an inductive type") };
        let Some(Kind::Ctor { nfields, .. }) = self.m.env_get(ctors[0]).map(|c| c.kind.clone()) else { unreachable!("a constructor") };
        let lctx = self.m.lctx();
        let mut xs = Vec::new();
        let mut t = rec.ty;
        for _ in 0..np + 2 {
            let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) else { unreachable!("the recursor's binders") };
            let h = self.m.push_local(x, d, None, bi, false);
            xs.push(h);
            t = self.m.st().instantiate1(b, h);
        }
        let E::Pi(mn, mbi, self_ty, _) = self.m.st_ref().get(t) else { unreachable!("the major premise") };
        let major = self.m.push_local(mn, self_ty, None, mbi, false);
        let motive = xs[np];
        let minor = xs[np + 1];
        let fields: Vec<Expr> = (0..nfields).map(|i| self.m.st().proj(ind, i, major)).collect();
        let mut ys = xs[..np].to_vec();
        ys.extend([motive, major, minor]);
        let body = self.m.st().app(motive, major);
        let ty = self.m.mk_forall(&ys, body)?;
        let app = self.m.st().apps(minor, &fields);
        let value = self.m.mk_lambda(&ys, app)?;
        self.m.set_lctx(lctx);
        let name = self.m.st().names.str(ind, "casesOn");
        Ok(Const { name, lparams: rec.lparams.clone(), ty, kind: Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: false }, unsafe_: rec.unsafe_ })
    }

    /// The C++ constructions' `local_ctx::mk_pi`/`mk_lambda` over local declarations `xs`: binder types abstracted as
    /// they are, where `mkBinding` (`mk_lambda`, `mk_forall`) head-beta-reduces them.
    fn lctx_binding(&mut self, lambda: bool, xs: &[Expr], e: Expr) -> Expr {
        let ids: Vec<u32> = xs.iter().map(|&x| self.m.fvar_id(x)).collect();
        let lctx = self.m.lctx();
        let mut r = self.m.st().abstract_fvars(e, &ids);
        for i in (0..ids.len()).rev() {
            let ty = self.m.fdecl(ids[i]).ty;
            let (name, bi) = (self.m.local_name(lctx, ids[i]), self.m.local_bi(lctx, ids[i]));
            let t = self.m.st().abstract_fvars(ty, &ids[..i]);
            r = if lambda { self.m.st().lam(name, bi, t, r) } else { self.m.st().pi(name, bi, t, r) };
        }
        r
    }

    /// Lean's `mkCasesOn`: `I.casesOn`, the recursor of `ind` on one motive with its minor premises' inductive
    /// hypotheses dropped, its indices and major premise before the minor premises.
    pub fn mk_cases_on(&mut self, ind: Name) -> R<Const> {
        if self.is_cases_on_via_projs(ind)? {
            return self.mk_cases_on_via_projs(ind);
        }
        let (rec, np, nmotives, nminors, nindices) = self.recursor(ind)?;
        let Some(Kind::Induct { ctors, .. }) = self.m.env_get(ind).map(|c| c.kind.clone()) else {
            return err("not an inductive type");
        };
        let lctx = self.m.lctx();
        let (xs, body) = self.telescope_locals(rec.ty);
        let params = xs[..np].to_vec();
        let motives = xs[np..np + nmotives].to_vec();
        let minors = xs[np + nmotives..np + nmotives + nminors].to_vec();
        let indices = xs[np + nmotives + nminors..np + nmotives + nminors + nindices].to_vec();
        let major = xs[np + nmotives + nminors + nindices];
        // This type's motive, the head of the recursor's result; the others of a mutual or nested block are
        // constantly `PUnit` at the elimination universe, their minor premises `PUnit.unit`.
        let motive = self.m.st().app_args(body).0;
        let u = {
            let mut t = self.m.fdecl(self.m.fvar_id(motive)).ty;
            while let E::Pi(_, _, _, b) = self.m.st_ref().get(t) {
                t = b;
            }
            let E::Sort(u) = self.m.st_ref().get(t) else { unreachable!("a motive's sort") };
            u
        };
        let punit = self.m.n("PUnit");
        let punit = self.m.st().cnst(punit, &[u]);
        let unit = self.m.n("PUnit.unit");
        let unit = self.m.st().cnst(unit, &[u]);
        let mut others: Vec<(u32, Expr)> = Vec::new();
        for &m in &motives {
            if m != motive {
                let mt = self.m.fdecl(self.m.fvar_id(m)).ty;
                let inner = self.m.lctx();
                // `mk_fun_unit`: explicit binders whatever the motive's.
                let (ys, _) = self.telescope_locals(mt);
                let mut lam = punit;
                for &y in ys.iter().rev() {
                    let (n, t) = { let d = self.m.fdecl(self.m.fvar_id(y)); (d.name, d.ty) };
                    let id = self.m.fvar_id(y);
                    let b = self.m.st().abstract_fvars(lam, &[id]);
                    lam = self.m.st().lam(n, crate::expr::BI::Default, t, b);
                }
                self.m.set_lctx(inner);
                others.push((self.m.fvar_id(m), lam));
            }
        }
        let mut new_minors = Vec::new();
        let mut rec_minors = Vec::new();
        let mut cidx = 0;
        for &mi in &minors {
            let (mname, mbi, mt) = {
                let d = self.m.fdecl(self.m.fvar_id(mi));
                (d.name, d.bi, d.ty)
            };
            let inner = self.m.lctx();
            let (ys, mbody) = self.telescope_locals(mt);
            if self.m.st().app_args(mbody).0 != motive {
                let lam = self.lctx_binding(true, &ys, unit);
                self.m.set_lctx(inner);
                rec_minors.push(lam);
                continue;
            }
            let nfields = match self.m.env_get(ctors[cidx]).map(|c| c.kind.clone()) {
                Some(Kind::Ctor { nfields, .. }) => nfields as usize,
                _ => return err("not a constructor"),
            };
            cidx += 1;
            // The minor premise without its inductive hypotheses.
            let ty = self.lctx_binding(false, &ys[..nfields], mbody);
            self.m.set_lctx(inner);
            let nm = self.m.push_local(mname, ty, None, mbi, false);
            new_minors.push(nm);
            // The recursor's minor premise: `fun fields ihs => minor fields`.
            let inner = self.m.lctx();
            let (ys, _) = self.telescope_locals(mt);
            let app = self.m.st().apps(nm, &ys[..nfields]);
            let lam = self.lctx_binding(true, &ys, app);
            self.m.set_lctx(inner);
            rec_minors.push(lam);
        }
        let us: Vec<Level> = rec.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let r = self.m.st().cnst(rec.name, &us);
        let mut args = params.clone();
        args.extend(&motives);
        args.extend(&rec_minors);
        args.extend(&indices);
        args.push(major);
        let mut value = self.m.st().apps(r, &args);
        // The other motives substituted, their applications beta-reduced (`instantiateBetaRev`).
        value = self.m.st().replace(value, &mut |st, x, _| {
            let (h, args) = st.app_args(x);
            let E::FVar(f) = st.get(h) else { return None };
            let &(_, lam) = others.iter().find(|o| o.0 == f)?;
            Some(st.beta(lam, &args))
        });
        let mut bs = params;
        bs.push(motive);
        bs.extend(&indices);
        bs.push(major);
        bs.extend(&new_minors);
        let ty = self.lctx_binding(false, &bs, body);
        let value = self.lctx_binding(true, &bs, value);
        self.m.set_lctx(lctx);
        let name = self.m.st().names.str(ind, "casesOn");
        Ok(Const { name, lparams: rec.lparams.clone(), ty, kind: Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: false }, unsafe_: rec.unsafe_ })
    }

    /// Lean's `mkRecOn`: `I.recOn`, the recursor of `ind` with its minor premises after its major premise; for a
    /// structure-like proposition, its `casesOn` (`mkRecOnViaCasesOn?`).
    pub fn mk_rec_on(&mut self, ind: Name) -> R<Const> {
        if self.is_cases_on_via_projs(ind)? {
            let c = self.mk_cases_on_via_projs(ind)?;
            let us: Vec<Level> = c.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let value = self.m.st().cnst(c.name, &us);
            let name = self.m.st().names.str(ind, "recOn");
            return Ok(Const { name, lparams: c.lparams, ty: c.ty, kind: Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: false }, unsafe_: c.unsafe_ });
        }
        let (rec, np, nmotives, nminors, nindices) = self.recursor(ind)?;
        let lctx = self.m.lctx();
        let (xs, body) = self.telescope_locals(rec.ty);
        let pm = np + nmotives;
        let minors = xs[pm..pm + nminors].to_vec();
        let rest = xs[pm + nminors..pm + nminors + nindices + 1].to_vec();
        let us: Vec<Level> = rec.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let r = self.m.st().cnst(rec.name, &us);
        let value = self.m.st().apps(r, &xs);
        let mut bs = xs[..pm].to_vec();
        bs.extend(&rest);
        bs.extend(&minors);
        let ty = self.m.mk_forall(&bs, body)?;
        let value = self.m.mk_lambda(&bs, value)?;
        self.m.set_lctx(lctx);
        let name = self.m.st().names.str(ind, "recOn");
        Ok(Const { name, lparams: rec.lparams.clone(), ty, kind: Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: false }, unsafe_: rec.unsafe_ })
    }
}

impl<C: Core> Elab<C> {
    /// Lean's `mkCtorIdx`: `I.ctorIdx : ∀ {params indices}, I params indices → Nat`, the constructor index of a
    /// value through `casesOn`, the literal `0` with one constructor; none for a proposition or a type that
    /// eliminates only into propositions.
    pub fn mk_ctor_idx(&mut self, ind: Name) -> R<Option<Const>> {
        let Some(c) = self.m.env_get(ind).cloned() else { return err("not an inductive type") };
        let Kind::Induct { nparams, nindices, ctors, .. } = c.kind.clone() else { return err("not an inductive type") };
        if self.type_former_level(c.ty)? == Some(crate::level::LevelStore::ZERO) {
            return Ok(None);
        }
        let cases_on = self.m.st().names.str(ind, "casesOn");
        let Some(cases) = self.m.env_get(cases_on).cloned() else { return err("casesOn first") };
        if cases.lparams.len() <= c.lparams.len() {
            return Ok(None);
        }
        let (np, ni) = (nparams as usize, nindices as usize);
        let us: Vec<Level> = c.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let lctx = self.m.lctx();
        // `withImplicitBinderInfos`: the parameters and indices implicit.
        let mut xs = Vec::new();
        let mut t = c.ty;
        for _ in 0..np + ni {
            if !matches!(self.m.st_ref().get(t), E::Pi(..)) { t = self.m.whnf(t)?; }
            let E::Pi(x, _, d, b) = self.m.st_ref().get(t) else { return err("invalid inductive parameter or index count") };
            let h = self.m.push_local(x, d, None, crate::expr::BI::Implicit, false);
            xs.push(h);
            t = self.m.st().instantiate1(b, h);
        }
        let k = self.m.st().cnst(ind, &us);
        let ind_ty = self.m.st().apps(k, &xs);
        let nat = self.m.n("Nat");
        let nat = self.m.st().cnst(nat, &[]);
        let xn = self.m.n("x");
        let x = self.m.push_local(xn, ind_ty, None, crate::expr::BI::Default, false);
        let value = if ctors.len() == 1 {
            self.m.st().nat_lit(0)
        } else {
            let mut ixs = xs[np..].to_vec();
            ixs.push(x);
            let motive = self.m.mk_lambda(&ixs, nat)?;
            let mut cus = vec![self.m.st().lv.succ(crate::level::LevelStore::ZERO)];
            cus.extend(&us);
            let f = self.m.st().cnst(cases_on, &cus);
            let mut args = xs[..np].to_vec();
            args.push(motive);
            args.extend(&xs[np..]);
            args.push(x);
            for &ctor in &ctors {
                let Some(Kind::Ctor { cidx, nfields, .. }) = self.m.env_get(ctor).map(|k| k.kind.clone()) else { unreachable!("a constructor") };
                let cty = self.m.env_get(ctor).map(|k| k.ty).expect("a constructor");
                let cty = self.m.st().instantiate_lparams(cty, &c.lparams, &us);
                let inner = self.m.lctx();
                let cty = self.instantiate_forall(cty, &xs[..np])?;
                let (ys, _) = self.telescope_n(cty, nfields as usize, false)?;
                let lit = self.m.st().nat_lit(cidx as u64);
                let alt = self.m.mk_lambda(&ys, lit)?;
                self.m.set_lctx(inner);
                args.push(alt);
            }
            self.m.st().apps(f, &args)
        };
        // `mkArrow`: a fresh binder name.
        let an = self.macro_scoped("x");
        let arrow = self.m.st().pi(an, crate::expr::BI::Default, ind_ty, nat);
        let ty = self.m.mk_forall(&xs, arrow)?;
        let mut all = xs.clone();
        all.push(x);
        let value = self.m.mk_lambda(&all, value)?;
        self.m.set_lctx(lctx);
        let hints = self.regular_hints(value);
        let name = self.m.st().names.str(ind, "ctorIdx");
        Ok(Some(Const { name, lparams: c.lparams.clone(), ty, kind: Kind::Def { value, hints, all: Block::Alone, partial: false }, unsafe_: c.unsafe_ }))
    }

    /// Lean's `Compiler.LCNF.isRuntimeBuiltinType`: inductive types whose runtime representation does
    /// not carry a normal constructor tag.
    pub(super) fn is_runtime_builtin_type(&self, ind: Name) -> bool {
        matches!(
            self.m.st_ref().names.display(ind).as_str(),
            "String" | "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize"
                | "Float" | "Float32" | "Thunk" | "Task"
                | "Array" | "ByteArray" | "FloatArray" | "Nat" | "Int"
        )
    }

    /// Lean's `mkCtorIdxImpl`: `unsafe def I.ctorIdx._impl : declType := fun params indices x => @getObjTagNat.{u} (I params indices) x`.
    pub(super) fn mk_ctor_idx_impl(&mut self, ind: Name, lparams: &[Name], decl_type: Expr) -> R<Const> {
        let ctor_idx = self.m.st().names.str(ind, "ctorIdx");
        let impl_name = self.m.st().names.str(ctor_idx, "_impl");
        let get_obj_tag = self.m.n("getObjTagNat");
        let lctx = self.m.lctx();
        let (args, _) = self.m.forall_telescope(decl_type);
        let discr = *args.last().expect("ctorIdx takes a discriminant");
        let ind_type = self.m.infer(discr)?;
        let u = self.m.get_level(ind_type)?;
        let tag_fn = self.m.st().cnst(get_obj_tag, &[u]);
        let body = self.m.st().apps(tag_fn, &[ind_type, discr]);
        let value = self.m.mk_lambda(&args, body)?;
        self.m.set_lctx(lctx);
        Ok(Const {
            name: impl_name,
            lparams: lparams.to_vec(),
            ty: decl_type,
            kind: Kind::Def { value, hints: crate::env::Hints::Opaque, all: Block::Alone, partial: false },
            unsafe_: true,
        })
    }
}


impl<C: Core> Elab<C> {
    pub(super) fn cnst_named(&mut self, n: &str, us: &[Level]) -> Expr {
        let n = self.m.n(n);
        self.m.st().cnst(n, us)
    }

    /// The universe parameters of `c` as levels.
    fn lparam_levels(&mut self, c: &Const) -> Vec<Level> {
        c.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect()
    }

    /// Lean's `reassocMax`: the arguments of a nest of `max`, nested to the right.
    fn reassoc_max(&mut self, l: Level) -> Level {
        fn args(lv: &crate::level::LevelStore, l: Level, out: &mut Vec<Level>) {
            match lv.get(l) {
                crate::level::LNode::Max(a, b) => {
                    args(lv, a, out);
                    args(lv, b, out);
                }
                _ => out.push(l),
            }
        }
        let mut xs = Vec::new();
        args(&self.m.st_ref().lv, l, &mut xs);
        let mut r = xs.pop().expect("a level");
        for &x in xs.iter().rev() {
            r = self.m.st().lv.max_raw(x, r);
        }
        r
    }

    /// Lean's `mkNatLookupTableLifting`: `es[i]` for `i < es.size`, each lifted to the greatest of their universes
    /// (`PULift`), by a binary search on `n` (`mkNatLookupTable`).
    fn nat_lookup_table_lifting(&mut self, n: Expr, es: &[Expr]) -> R<Expr> {
        let mut u = self.m.get_level(es[0])?;
        for &e in &es[1..] {
            let l = self.m.get_level(e)?;
            u = self.m.st().lv.max(u, l);
        }
        let u = self.m.normalize_level(u);
        let u = self.reassoc_max(u);
        let one = self.m.st().lv.one();
        let u1 = self.m.st().lv.max(u, one);
        let u1 = self.m.normalize_level(u1);
        let u1 = self.reassoc_max(u1);
        let mut lifted = Vec::new();
        for &e in es {
            let s = self.m.get_level(e)?;
            let f = self.cnst_named("PULift", &[u, s]);
            lifted.push(self.m.st().app(f, e));
        }
        let ty = self.m.st().sort(u1);
        let tu = self.m.get_level(ty)?;
        Ok(self.nat_lookup(n, ty, tu, &lifted, 0, lifted.len()))
    }

    fn nat_lookup(&mut self, n: Expr, ty: Expr, u: Level, es: &[Expr], start: usize, stop: usize) -> Expr {
        if start + 1 == stop {
            return es[start];
        }
        let mid = (start + stop) / 2;
        let low = self.nat_lookup(n, ty, u, es, start, mid);
        let high = self.nat_lookup(n, ty, u, es, mid, stop);
        let ble = self.cnst_named("Nat.ble", &[]);
        let lit = self.m.st().nat_lit((mid - 1) as u64);
        let c = self.m.st().apps(ble, &[n, lit]);
        let cond = self.cnst_named("cond", &[u]);
        self.m.st().apps(cond, &[ty, c, low, high])
    }

    /// Lean's `mkEq`: `a = b`.
    fn eq_of(&mut self, a: Expr, b: Expr) -> R<Expr> {
        let t = self.m.infer(a)?;
        let u = self.m.get_level(t)?;
        let eq = self.cnst_named("Eq", &[u]);
        Ok(self.m.st().apps(eq, &[t, a, b]))
    }

    /// The type `α` and sides of the equation `h` proves.
    fn eq_sides(&mut self, h: Expr) -> R<(Expr, Expr, Expr)> {
        let t = self.m.infer(h)?;
        let t = self.m.whnf(t)?;
        let (f, args) = self.m.st().app_args(t);
        match self.m.st_ref().get(f) {
            E::Const(n, _) if self.m.st_ref().names.display(n) == "Eq" && args.len() == 3 => Ok((args[0], args[1], args[2])),
            _ => err("equality proof expected"),
        }
    }

    /// Lean's `mkEqSymm`.
    fn eq_symm_of(&mut self, h: Expr) -> R<Expr> {
        let (a, x, y) = self.eq_sides(h)?;
        let u = self.m.get_level(a)?;
        let f = self.cnst_named("Eq.symm", &[u]);
        Ok(self.m.st().apps(f, &[a, x, y, h]))
    }

    /// Lean's `mkEqNDRec motive h1 h2`.
    fn eq_ndrec_of(&mut self, motive: Expr, h1: Expr, h2: Expr) -> R<Expr> {
        let (a, x, y) = self.eq_sides(h2)?;
        let u2 = self.m.get_level(a)?;
        let mt = self.m.infer(motive)?;
        let E::Pi(_, _, _, b) = self.m.st_ref().get(mt) else { return err("invalid motive") };
        let E::Sort(u1) = self.m.st_ref().get(b) else { return err("invalid motive") };
        let f = self.cnst_named("Eq.ndrec", &[u1, u2]);
        Ok(self.m.st().apps(f, &[a, x, motive, h1, y, h2]))
    }

    /// The argument and levels of `t` reduced to `PULift t'`.
    fn pulift_of(&mut self, t: Expr) -> R<(Expr, crate::level::Levels)> {
        let t = self.m.whnf(t)?;
        let (f, args) = self.m.st().app_args(t);
        match self.m.st_ref().get(f) {
            E::Const(n, us) if self.m.st_ref().names.display(n) == "PULift" && args.len() == 1 => Ok((args[0], us)),
            _ => err("expected a PULift type"),
        }
    }

    /// Lean's `mkCtorElim`: for a type that is not a proposition, eliminates into every universe and has more than
    /// one constructor, `I.ctorElimType` (the minor premise of constructor `i` by a lookup on `i`), `I.ctorElim`
    /// (`casesOn` for the constructor `I.ctorIdx` says) and each constructor's `C.elim`; nothing otherwise.
    pub fn mk_ctor_elims(&mut self, ind: Name) -> R<Vec<Const>> {
        let ctor_idx = self.m.st().names.str(ind, "ctorIdx");
        let Some(info) = self.m.env_get(ind).cloned() else { return err("not an inductive type") };
        let Kind::Induct { nparams, nindices, ctors, .. } = info.kind.clone() else { return err("not an inductive type") };
        if self.m.env_get(ctor_idx).is_none() || ctors.len() <= 1 {
            return Ok(Vec::new());
        }
        let cases_on = self.m.st().names.str(ind, "casesOn");
        let Some(cases) = self.m.env_get(cases_on).cloned() else { return err("casesOn first") };
        if cases.lparams.len() <= info.lparams.len() {
            return Ok(Vec::new());
        }
        let (np, ni) = (nparams as usize, nindices as usize);
        let lv = self.lparam_levels(&cases);
        let us = lv[1..].to_vec();
        let nat = self.cnst_named("Nat", &[]);
        let one = self.m.st().lv.one();
        let ty_name = self.m.st().names.str(ind, "ctorElimType");
        let elim_name = self.m.st().names.str(ind, "ctorElim");
        let mut out = Vec::new();
        // `ctorElimType`.
        {
            let lctx = self.m.lctx();
            let (xs, _) = self.telescope_locals(cases.ty);
            let alts = xs[np + 1 + ni + 1..].to_vec();
            let ci = self.m.n("ctorIdx");
            let k = self.m.push_local(ci, nat, None, crate::expr::BI::Default, false);
            let mut es = Vec::new();
            for &a in &alts {
                es.push(self.m.fdecl(self.m.fvar_id(a)).ty);
            }
            let table = self.nat_lookup_table_lifting(k, &es)?;
            let mut bs = xs[..np + 1].to_vec();
            bs.push(k);
            let value = self.m.mk_lambda(&bs, table)?;
            let ty = self.m.infer(value)?;
            self.m.set_lctx(lctx);
            let c = Const { name: ty_name, lparams: cases.lparams.clone(), ty, kind: Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: false }, unsafe_: cases.unsafe_ };
            self.m.add_aux(c.clone(), crate::modules::Exported::Absent);
            out.push(c);
        }
        // `ctorElim`.
        {
            let lctx = self.m.lctx();
            let (xs, _) = self.telescope_locals(cases.ty);
            let params = xs[..np].to_vec();
            let motive = xs[np];
            let mut ism = xs[np + 1..np + 1 + ni + 1].to_vec();
            let ci = self.m.n("ctorIdx");
            let k = self.m.push_local(ci, nat, None, crate::expr::BI::Default, false);
            let ktf = self.m.st().cnst(ty_name, &lv);
            let mut pm = params.clone();
            pm.push(motive);
            let ktf = self.m.st().apps(ktf, &pm);
            let ktype = self.m.st().app(ktf, k);
            let cidx = self.m.st().cnst(ctor_idx, &us);
            let mut pi = params.clone();
            pi.extend(&ism);
            let ctor_app = self.m.st().apps(cidx, &pi);
            let htype = self.eq_of(k, ctor_app)?;
            let hn = self.m.n("h");
            let h = self.m.push_local(hn, htype, None, crate::expr::BI::Default, false);
            let kn = self.m.n("k");
            let kk = self.m.push_local(kn, ktype, None, crate::expr::BI::Default, false);
            let mi = self.m.st().apps(motive, &ism);
            let xn = self.macro_scoped("x");
            let arrow = self.m.st().pi(xn, crate::expr::BI::Default, htype, mi);
            let motive2 = self.m.mk_lambda(&ism, arrow)?;
            let f = self.m.st().cnst(cases_on, &lv);
            let mut args = params.clone();
            args.push(motive2);
            args.extend(&ism);
            for (i, &ctor) in ctors.iter().enumerate() {
                let cf = self.m.st().cnst(ctor, &us);
                let capp = self.m.st().apps(cf, &params);
                let ct = self.m.infer(capp)?;
                let inner = self.m.lctx();
                let (zs, _) = self.telescope_locals(ct);
                let eqn = self.cnst_named("Eq", &[one]);
                let lit = self.m.st().nat_lit(i as u64);
                let heq = self.m.st().apps(eqn, &[nat, k, lit]);
                let h2 = self.m.push_local(hn, heq, None, crate::expr::BI::Default, false);
                let e1 = self.eq_ndrec_of(ktf, kk, h2)?;
                let e1t = self.m.infer(e1)?;
                let (t1, pus) = self.pulift_of(e1t)?;
                let pus: Vec<Level> = self.m.st_ref().lv.list_get(pus).to_vec();
                let down = self.cnst_named("PULift.down", &pus);
                let e2 = self.m.st().apps(down, &[t1, e1]);
                let e3 = self.m.st().apps(e2, &zs);
                let mut zh = zs.clone();
                zh.push(h2);
                let alt = self.m.mk_lambda(&zh, e3)?;
                self.m.set_lctx(inner);
                args.push(alt);
            }
            args.push(h);
            let body = self.m.st().apps(f, &args);
            let mut bs = params.clone();
            bs.extend([motive, k]);
            bs.append(&mut ism);
            bs.extend([h, kk]);
            let value = self.m.mk_lambda(&bs, body)?;
            let ty = self.m.infer(value)?;
            self.m.set_lctx(lctx);
            let c = Const { name: elim_name, lparams: cases.lparams.clone(), ty, kind: Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: false }, unsafe_: cases.unsafe_ };
            self.m.add_aux(c.clone(), crate::modules::Exported::Absent);
            out.push(c);
        }
        // Each constructor's `elim`, named as privately as the type (`asPrivateAs`).
        for (i, &ctor) in ctors.iter().enumerate() {
            let lctx = self.m.lctx();
            let (xs, _) = self.telescope_locals(cases.ty);
            let params = xs[..np].to_vec();
            let motive = xs[np];
            let ism = xs[np + 1..np + 1 + ni + 1].to_vec();
            let alt = xs[np + 1 + ni + 1 + i];
            let cidx = self.m.st().cnst(ctor_idx, &us);
            let mut pi = params.clone();
            pi.extend(&ism);
            let ctor_app = self.m.st().apps(cidx, &pi);
            let lit = self.m.st().nat_lit(i as u64);
            let htype = self.eq_of(ctor_app, lit)?;
            let hn = self.m.n("h");
            let h = self.m.push_local(hn, htype, None, crate::expr::BI::Default, false);
            let f = self.m.st().cnst(elim_name, &lv);
            let mut args = params.clone();
            args.extend([motive, lit]);
            args.extend(&ism);
            args.push(self.eq_symm_of(h)?);
            let tf = self.m.st().cnst(ty_name, &lv);
            let mut targs = params.clone();
            targs.extend([motive, lit]);
            let tapp = self.m.st().apps(tf, &targs);
            let (t1, pus) = self.pulift_of(tapp)?;
            let pus: Vec<Level> = self.m.st_ref().lv.list_get(pus).to_vec();
            let up = self.cnst_named("PULift.up", &pus);
            let lifted = self.m.st().apps(up, &[t1, alt]);
            args.push(lifted);
            let body = self.m.st().apps(f, &args);
            let mut bs = params.clone();
            bs.push(motive);
            bs.extend(&ism);
            bs.extend([h, alt]);
            let value = self.m.mk_lambda(&bs, body)?;
            let ty = self.m.infer(value)?;
            self.m.set_lctx(lctx);
            let elim = self.m.st().names.str(ctor, "elim");
            let name = self.as_private_as(elim, ind);
            out.push(Const { name, lparams: cases.lparams.clone(), ty, kind: Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: false }, unsafe_: cases.unsafe_ });
        }
        Ok(out)
    }

    /// Lean's `asPrivateAs n1 n2`: `n1` under `n2`'s private prefix, or public when `n2` is.
    pub(super) fn as_private_as(&mut self, n1: Name, n2: Name) -> Name {
        let parts1 = self.m.st().names.parts(n1);
        let user: Vec<crate::name::Part> = match parts1.iter().position(|p| matches!(p, crate::name::Part::Num(0))) {
            Some(k) if self.m.st_ref().names.display(self.m.st_ref().names.root(n1)) == "_private" => parts1[k + 1..].to_vec(),
            _ => parts1,
        };
        let parts2 = self.m.st().names.parts(n2);
        let mut out = Name::ANON;
        if self.m.st_ref().names.display(self.m.st_ref().names.root(n2)) == "_private"
            && let Some(k) = parts2.iter().position(|p| matches!(p, crate::name::Part::Num(0)))
        {
            for &p in &parts2[..=k] {
                out = self.m.st().names.mk(out, p);
            }
        }
        for p in user {
            out = self.m.st().names.mk(out, p);
        }
        out
    }
}


impl<C: Core> Elab<C> {
    /// The first `n` binders of `t` as locals, primed (`withPrimedNames`) when `primed`, with the rest of `t`.
    fn telescope_n(&mut self, t: Expr, n: usize, primed: bool) -> R<(Vec<Expr>, Expr)> {
        let mut xs = Vec::new();
        let mut t = t;
        for _ in 0..n {
            if !matches!(self.m.st_ref().get(t), E::Pi(..)) {
                t = self.m.whnf(t)?;
            }
            let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) else { return err("not enough binders") };
            let x = if primed { self.m.st().names.append_after(x, "'") } else { x };
            let h = self.m.push_local(x, d, None, bi, false);
            xs.push(h);
            t = self.m.st().instantiate1(b, h);
        }
        Ok((xs, t))
    }

    /// Every binder of `t`, reducing to expose them (`forallTelescopeReducing`), primed when `primed`.
    fn telescope_reducing_primed(&mut self, t: Expr, primed: bool) -> R<(Vec<Expr>, Expr)> {
        let mut xs = Vec::new();
        let mut t = t;
        loop {
            if !matches!(self.m.st_ref().get(t), E::Pi(..)) {
                let w = self.m.whnf(t)?;
                if !matches!(self.m.st_ref().get(w), E::Pi(..)) {
                    return Ok((xs, t));
                }
                t = w;
            }
            let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) else { unreachable!("a binder") };
            let x = if primed { self.m.st().names.append_after(x, "'") } else { x };
            let h = self.m.push_local(x, d, None, bi, false);
            xs.push(h);
            t = self.m.st().instantiate1(b, h);
        }
    }

    /// Lean's `arrowDomainsN n t`: the domains of the first `n` arrows of `t`.
    pub(super) fn arrow_domains(&mut self, t: Expr, n: usize) -> R<Vec<Expr>> {
        let mut out = Vec::new();
        let mut t = t;
        for _ in 0..n {
            let E::Pi(_, _, d, b) = self.m.st_ref().get(t) else { return err("not an arrow") };
            if self.m.st_ref().has_loose_bvar(b, 0) {
                return err("not a non-dependent arrow");
            }
            out.push(d);
            t = self.m.st().instantiate1(b, d);
        }
        Ok(out)
    }

    /// Lean's `mkEqHEq`: `a = b`, or `HEq a b` when their types differ.
    fn eq_heq_of(&mut self, a: Expr, b: Expr) -> R<Expr> {
        let at = self.m.infer(a)?;
        let bt = self.m.infer(b)?;
        let u = self.m.get_level(at)?;
        if self.m.is_def_eq(at, bt)? {
            let eq = self.cnst_named("Eq", &[u]);
            Ok(self.m.st().apps(eq, &[at, a, b]))
        } else {
            let heq = self.cnst_named("HEq", &[u]);
            Ok(self.m.st().apps(heq, &[at, a, bt, b]))
        }
    }

    /// Lean's `mkNoConfusionCtorArg`: `fun params fields params' fields' => (f₁ = f₁' → … → P)` over the
    /// constructor's non-proof fields, with `HEq` where their types differ.
    fn no_confusion_ctor_arg(&mut self, ctor: Name, p: Expr) -> R<Expr> {
        let Some(c) = self.m.env_get(ctor).cloned() else { return err("not a constructor") };
        let Kind::Ctor { nparams, .. } = c.kind else { return err("not a constructor") };
        let lctx = self.m.lctx();
        let (xs1, t1) = self.telescope_n(c.ty, nparams as usize, false)?;
        let (fields1, _) = self.telescope_reducing_primed(t1, false)?;
        let (xs2, t2) = self.telescope_n(c.ty, nparams as usize, true)?;
        let (fields2, _) = self.telescope_reducing_primed(t2, true)?;
        let mut t = p;
        for (&f1, &f2) in fields1.iter().zip(&fields2).rev() {
            let ft = self.m.fdecl(self.m.fvar_id(f1)).ty;
            if self.m.is_prop(ft)? {
                continue;
            }
            let n = self.m.fdecl(self.m.fvar_id(f1)).name;
            let n = self.m.st().names.append_after(n, "_eq");
            let eq = self.eq_heq_of(f1, f2)?;
            t = self.m.st().pi(n, crate::expr::BI::Default, eq, t);
        }
        let mut all = xs1;
        all.extend(fields1);
        all.extend(xs2);
        all.extend(fields2);
        let r = self.m.mk_lambda(&all, t)?;
        self.m.set_lctx(lctx);
        Ok(r)
    }

    /// Lean's `mkIfNatEq`: `if h : e1 = e2 then … else …` at the type `p`.
    fn if_nat_eq(&mut self, p: Expr, e1: Expr, e2: Expr, then: impl FnOnce(&mut Self, Expr) -> R<Expr>, els: impl FnOnce(&mut Self, Expr) -> R<Expr>) -> R<Expr> {
        let one = self.m.st().lv.one();
        let eq = self.cnst_named("Eq", &[one]);
        let nat = self.cnst_named("Nat", &[]);
        let heq = self.m.st().apps(eq, &[nat, e1, e2]);
        let u = self.m.get_level(p)?;
        let dec = self.cnst_named("Nat.decEq", &[]);
        let dec = self.m.st().apps(dec, &[e1, e2]);
        let dite = self.cnst_named("dite", &[u]);
        let hn = self.m.n("h");
        let lctx = self.m.lctx();
        let h = self.m.push_local(hn, heq, None, crate::expr::BI::Default, false);
        let a = then(self, h)?;
        let a = self.m.mk_lambda(&[h], a)?;
        self.m.set_lctx(lctx);
        let not = self.cnst_named("Not", &[]);
        let nheq = self.m.st().app(not, heq);
        let h = self.m.push_local(hn, nheq, None, crate::expr::BI::Default, false);
        let b = els(self, h)?;
        let b = self.m.mk_lambda(&[h], b)?;
        self.m.set_lctx(lctx);
        Ok(self.m.st().apps(dite, &[p, heq, dec, a, b]))
    }

    /// Lean's `mkNoConfusionType` for a type that is not an enumeration: `I.noConfusionType P x y`, by
    /// `casesOn` on `x`, then on `y` (or, with more than two constructors and their `elim`s, a test of
    /// `ctorIdx y`), `(field equalities → P) → P` for equal constructors, `P` otherwise.
    pub fn mk_no_confusion_type(&mut self, ind: Name) -> R<Const> {
        let Some(info) = self.m.env_get(ind).cloned() else { return err("not an inductive type") };
        let Kind::Induct { nparams, nindices, ctors, .. } = info.kind.clone() else { return err("not an inductive type") };
        let (np, ni) = (nparams as usize, nindices as usize);
        let elim_name = self.m.st().names.str(ind, "ctorElim");
        let linear = self.m.opts().backward_linear_no_confusion_type
            && ctors.len() > 2
            && self.m.env_get(elim_name).is_some();
        let cases_on = self.m.st().names.str(ind, "casesOn");
        let Some(cases) = self.m.env_get(cases_on).cloned() else { return err("casesOn first") };
        let lv = self.lparam_levels(&cases);
        let (v, us) = (lv[0], lv[1..].to_vec());
        let sv = self.m.st().lv.succ(v);
        let mut cus = vec![sv];
        cus.extend(&us);
        let e0 = self.m.st().cnst(cases_on, &cus);
        let t = self.m.infer(e0)?;
        let ptype = self.m.st().sort(v);
        let lctx = self.m.lctx();
        let pn = self.m.n("P");
        let p = self.m.push_local(pn, ptype, None, crate::expr::BI::Default, false);
        let (xs1, t1) = self.telescope_n(t, np, false)?;
        let (xs2, t2) = self.telescope_n(t, np, true)?;
        let mut e = self.m.st().apps(e0, &xs1);
        let motive_of = |me: &mut Self, t: Expr| -> R<Expr> {
            let w = me.m.whnf(t)?;
            let E::Pi(_, _, d, _) = me.m.st_ref().get(w) else { return err("a motive") };
            let inner = me.m.lctx();
            let (ys, _) = me.telescope_locals(d);
            let r = me.m.mk_lambda(&ys, ptype)?;
            me.m.set_lctx(inner);
            Ok(r)
        };
        let motive1 = motive_of(self, t1)?;
        let t1 = {
            let w = self.m.whnf(t1)?;
            let E::Pi(_, _, _, b) = self.m.st_ref().get(w) else { unreachable!("a motive binder") };
            self.m.st().instantiate1(b, motive1)
        };
        e = self.m.st().app(e, motive1);
        let motive2 = motive_of(self, t2)?;
        let t2 = {
            let w = self.m.whnf(t2)?;
            let E::Pi(_, _, _, b) = self.m.st_ref().get(w) else { unreachable!("a motive binder") };
            self.m.st().instantiate1(b, motive2)
        };
        let (ysx1, t1) = self.telescope_n(t1, ni + 1, false)?;
        let (ysx2, _) = self.telescope_n(t2, ni + 1, true)?;
        e = self.m.st().apps(e, &ysx1);
        let alt_types = self.arrow_domains(t1, ctors.len())?;
        let ctor_idx = self.m.st().names.str(ind, "ctorIdx");
        let mut alts = Vec::new();
        for (i, &alt_ty) in alt_types.iter().enumerate() {
            let inner = self.m.lctx();
            let (zs1, _) = self.telescope_locals(alt_ty);
            let con = ctors[i];
            let alt = if linear {
                let ci = self.m.st().cnst(ctor_idx, &us);
                let mut a = xs2.clone();
                a.extend(&ysx2);
                let ci = self.m.st().apps(ci, &a);
                let lit = self.m.st().nat_lit(i as u64);
                let (xs1c, zs1c, xs2c, ysx2c) = (xs1.clone(), zs1.clone(), xs2.clone(), ysx2.clone());
                self.if_nat_eq(
                    ptype,
                    ci,
                    lit,
                    |me, h| {
                        let elim = me.m.st().names.str(con, "elim");
                        let elim = me.as_private_as(elim, ind);
                        let f = me.m.st().cnst(elim, &cus);
                        let mut args = xs2c.clone();
                        args.push(motive2);
                        args.extend(&ysx2c);
                        args.push(h);
                        let f = me.m.st().apps(f, &args);
                        let ft = me.m.infer(f)?;
                        let ft = me.m.whnf(ft)?;
                        let E::Pi(_, _, d, _) = me.m.st_ref().get(ft) else { return err("an elim's alternative") };
                        let inner2 = me.m.lctx();
                        let (zs2, _) = me.telescope_reducing_primed(d, false)?;
                        let k = me.no_confusion_ctor_arg(con, p)?;
                        let mut ka = xs1c.clone();
                        ka.extend(&zs1c);
                        ka.extend(&xs2c);
                        ka.extend(&zs2);
                        let k = me.m.st().beta(k, &ka);
                        let xn = me.macro_scoped("x");
                        let arrow = me.m.st().pi(xn, crate::expr::BI::Default, k, p);
                        let lam = me.m.mk_lambda(&zs2, arrow)?;
                        me.m.set_lctx(inner2);
                        Ok(me.m.st().app(f, lam))
                    },
                    |_, _| Ok(p),
                )?
            } else {
                let f = self.m.st().cnst(cases_on, &cus);
                let mut args = xs2.clone();
                args.push(motive2);
                args.extend(&ysx2);
                let f = self.m.st().apps(f, &args);
                let ft = self.m.infer(f)?;
                let alt_types2 = self.arrow_domains(ft, ctors.len())?;
                let mut alts2 = Vec::new();
                for (j, &at2) in alt_types2.iter().enumerate() {
                    let inner2 = self.m.lctx();
                    let (zs2, _) = self.telescope_locals(at2);
                    let body = if i == j {
                        let k = self.no_confusion_ctor_arg(con, p)?;
                        let mut ka = xs1.clone();
                        ka.extend(&zs1);
                        ka.extend(&xs2);
                        ka.extend(&zs2);
                        let k = self.m.st().beta(k, &ka);
                        let xn = self.macro_scoped("x");
                        self.m.st().pi(xn, crate::expr::BI::Default, k, p)
                    } else {
                        p
                    };
                    let lam = self.m.mk_lambda(&zs2, body)?;
                    self.m.set_lctx(inner2);
                    alts2.push(lam);
                }
                self.m.st().apps(f, &alts2)
            };
            let lam = self.m.mk_lambda(&zs1, alt)?;
            self.m.set_lctx(inner);
            alts.push(lam);
        }
        e = self.m.st().apps(e, &alts);
        let mut bs = vec![p];
        bs.extend(&xs1);
        bs.extend(&ysx1);
        bs.extend(&xs2);
        bs.extend(&ysx2);
        let value = self.m.mk_lambda(&bs, e)?;
        let ty = self.m.infer(value)?;
        self.m.set_lctx(lctx);
        let name = self.m.st().names.str(ind, "noConfusionType");
        Ok(Const { name, lparams: cases.lparams.clone(), ty, kind: Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: false }, unsafe_: info.unsafe_ })
    }
}


impl<C: Core> Elab<C> {
    /// Lean's `isEnumType`: a safe non-recursive type, not a proposition, without parameters, indices or fields,
    /// with constructors.
    pub fn is_enum_type(&mut self, ind: Name) -> bool {
        let Some(c) = self.m.env_get(ind).cloned() else { return false };
        let Kind::Induct { nparams, nindices, ctors, is_rec, all, .. } = c.kind else { return false };
        if is_rec || c.unsafe_ || nparams != 0 || nindices != 0 || ctors.is_empty() || all.len() != 1 {
            return false;
        }
        if matches!(self.m.st_ref().get(c.ty), E::Sort(l) if l == crate::level::LevelStore::ZERO) {
            return false;
        }
        ctors.iter().all(|&k| matches!(self.m.env_get(k).map(|c| &c.kind), Some(Kind::Ctor { nfields: 0, .. })))
    }
}


impl<C: Core> Elab<C> {
    /// Lean's `mkNoConfusionEnum` for an enumeration `ind`: `noConfusionType P x y` by `noConfusionTypeEnum` on
    /// `ctorIdx` (`P → P` with one constructor) and `noConfusion` by `noConfusionEnum` (`fun p => p`), each at a fresh
    /// universe `v` of its own before the type's.
    pub fn mk_no_confusion_enum(&mut self, ind: Name) -> R<(Const, Const)> {
        let Some(info) = self.m.env_get(ind).cloned() else { return err("not an inductive type") };
        let Kind::Induct { ctors, .. } = info.kind.clone() else { return err("not an inductive type") };
        let us = self.lparam_levels(&info);
        let vn = self.macro_scoped("v");
        let v = self.m.st().lv.param(vn);
        let mut lparams = vec![vn];
        lparams.extend(&info.lparams);
        let enum_ty = self.m.st().cnst(ind, &us);
        let u = self.m.get_level(enum_ty)?;
        let sort_v = self.m.st().sort(v);
        let ctor_idx = self.m.st().names.str(ind, "ctorIdx");
        let ci = self.m.st().cnst(ctor_idx, &us);
        let one = ctors.len() == 1;
        let lctx = self.m.lctx();
        let (pn, xn, yn) = (self.m.n("P"), self.m.n("x"), self.m.n("y"));
        // `noConfusionType`.
        let p = self.m.push_local(pn, sort_v, None, crate::expr::BI::Default, false);
        let x = self.m.push_local(xn, enum_ty, None, crate::expr::BI::Default, false);
        let y = self.m.push_local(yn, enum_ty, None, crate::expr::BI::Default, false);
        let ty = self.m.mk_forall(&[p, x, y], sort_v)?;
        let body = if one {
            let an = self.macro_scoped("x");
            self.m.st().pi(an, crate::expr::BI::Default, p, p)
        } else {
            let f = self.cnst_named("noConfusionTypeEnum", &[u, v]);
            self.m.st().apps(f, &[enum_ty, ci, p, x, y])
        };
        let value = self.m.mk_lambda(&[p, x, y], body)?;
        self.m.set_lctx(lctx);
        let nct = self.m.st().names.str(ind, "noConfusionType");
        let nct_c = Const { name: nct, lparams, ty, kind: Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: false }, unsafe_: false };
        // `noConfusion`.
        let vn = self.macro_scoped("v");
        let v = self.m.st().lv.param(vn);
        let mut lparams = vec![vn];
        lparams.extend(&info.lparams);
        let sort_v = self.m.st().sort(v);
        let p = self.m.push_local(pn, sort_v, None, crate::expr::BI::Implicit, false);
        let x = self.m.push_local(xn, enum_ty, None, crate::expr::BI::Implicit, false);
        let y = self.m.push_local(yn, enum_ty, None, crate::expr::BI::Implicit, false);
        let eq = self.eq_of(x, y)?;
        let hn = self.m.n("h");
        let h = self.m.push_local(hn, eq, None, crate::expr::BI::Default, false);
        let mut lv = vec![v];
        lv.extend(&us);
        let nf = self.m.st().cnst(nct, &lv);
        let target = self.m.st().apps(nf, &[p, x, y]);
        let ty = self.m.mk_forall(&[p, x, y, h], target)?;
        let body = if one {
            let qn = self.m.n("p");
            let q = self.m.push_local(qn, p, None, crate::expr::BI::Default, false);
            self.m.mk_lambda(&[q], q)?
        } else {
            let f = self.cnst_named("noConfusionEnum", &[u, v]);
            self.m.st().apps(f, &[enum_ty, ci, p, x, y, h])
        };
        let value = self.m.mk_lambda(&[p, x, y, h], body)?;
        self.m.set_lctx(lctx);
        let nc = self.m.st().names.str(ind, "noConfusion");
        let nc_c = Const { name: nc, lparams, ty, kind: Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: false }, unsafe_: false };
        Ok((nct_c, nc_c))
    }
}


impl<C: Core> Elab<C> {
    /// Lean's `mkEqRefl a`.
    fn eq_refl_of(&mut self, a: Expr) -> R<Expr> {
        let t = self.m.infer(a)?;
        let u = self.m.get_level(t)?;
        let f = self.cnst_named("Eq.refl", &[u]);
        Ok(self.m.st().apps(f, &[t, a]))
    }

    /// Lean's `mkHEqRefl a`.
    fn heq_refl_of(&mut self, a: Expr) -> R<Expr> {
        let t = self.m.infer(a)?;
        let u = self.m.get_level(t)?;
        let f = self.cnst_named("HEq.refl", &[u]);
        Ok(self.m.st().apps(f, &[t, a]))
    }

    /// Lean's `mkEqNDRecTelescope motive e xs ys`: from `e : motive xs`, a term of `x₁ = y₁ → … → motive ys`
    /// (`HEq` where needed), substituting each equation in turn (`substEq`).
    fn eq_ndrec_telescope(&mut self, motive: Expr, e: Expr, xs: &[Expr], ys: &[Expr]) -> R<Expr> {
        let lctx = self.m.lctx();
        let mut eqs = Vec::new();
        for (i, (&x, &y)) in xs.iter().zip(ys).enumerate() {
            let eq = self.eq_heq_of(x, y)?;
            let name = if xs.len() > 1 { self.m.n(&format!("eq_{}", i + 1)) } else { self.m.n("eq") };
            eqs.push(self.m.push_local(name, eq, None, crate::expr::BI::Default, false));
        }
        let goal = self.m.st().beta(motive, ys);
        let result = self.m.new_mvar(goal, crate::meta::MKind::SyntheticOpaque);
        let mut g = self.mvar_id(result);
        let mut subst: super::goal::FVarSubst = Default::default();
        for &eq in &eqs {
            // Our `FVarSubst` keeps each step's entry as made; Lean's `insert` rewrites the earlier entries, which
            // following the chain does too.
            let mut cur = eq;
            while let E::FVar(x) = self.m.st_ref().get(cur) {
                match subst.get(&x) {
                    Some(&v) if v != cur => cur = v,
                    _ => break,
                }
            }
            let E::FVar(cid) = self.m.st_ref().get(cur) else { return err("an equation's local") };
            let (s2, g2) = self.subst_eq(g, cid, subst)?;
            subst = s2;
            g = g2;
        }
        // `Expr.applyFVarSubst`, to a fixpoint as Lean's composed substitution gives.
        let mut e2 = e;
        loop {
            let next = self.m.st().replace(e2, &mut |st, x, _| match st.get(x) {
                E::FVar(f) => subst.get(&f).copied().filter(|&v| v != x),
                _ => None,
            });
            if next == e2 {
                break;
            }
            e2 = next;
        }
        self.m.assign(g, e2);
        let r = self.m.instantiate_mvars(result);
        let lam = self.m.mk_lambda(&eqs, r)?;
        self.m.set_lctx(lctx);
        Ok(lam)
    }

    /// Lean's `mkNoConfusionCoreImp`: `I.noConfusion : noConfusionType P x y` for `x = y` (indices and values
    /// equal), by `casesOn` on `x` at the diagonal, each constructor's case applying its continuation to `rfl`s,
    /// and the equations substituted.
    pub fn mk_no_confusion_const(&mut self, ind: Name) -> R<Const> {
        let Some(info) = self.m.env_get(ind).cloned() else { return err("not an inductive type") };
        let Kind::Induct { nparams, nindices, ctors, .. } = info.kind.clone() else { return err("not an inductive type") };
        let (np, ni) = (nparams as usize, nindices as usize);
        let cases_on = self.m.st().names.str(ind, "casesOn");
        let Some(cases) = self.m.env_get(cases_on).cloned() else { return err("casesOn first") };
        let lv = self.lparam_levels(&cases);
        let us = lv[1..].to_vec();
        let nct = self.m.st().names.str(ind, "noConfusionType");
        let nctc = self.m.st().cnst(nct, &lv);
        let t0 = self.m.infer(nctc)?;
        let lctx = self.m.lctx();
        // `withImplicitBinderInfos ((xs1 ++ xs2).push P)`.
        let implicit = |me: &mut Self, t: Expr, n: usize| -> R<(Vec<Expr>, Expr)> {
            let mut xs = Vec::new();
            let mut t = t;
            for _ in 0..n {
                let E::Pi(x, _, d, b) = me.m.st_ref().get(t) else { return err("not enough binders") };
                let h = me.m.push_local(x, d, None, crate::expr::BI::Implicit, false);
                xs.push(h);
                t = me.m.st().instantiate1(b, h);
            }
            Ok((xs, t))
        };
        let (ps, t) = implicit(self, t0, 1)?;
        let p = ps[0];
        let (xs1, t) = implicit(self, t, np + ni + 1)?;
        let (xs2, _) = implicit(self, t, np + ni + 1)?;
        let params1 = xs1[..np].to_vec();
        let ysx1 = xs1[np..].to_vec();
        let mut a1 = vec![p];
        a1.extend(&xs1);
        a1.extend(&xs1);
        let target1 = self.m.st().apps(nctc, &a1);
        let motive1 = self.m.mk_lambda(&ysx1, target1)?;
        let mut alts = Vec::new();
        for &ctor in &ctors {
            let cf = self.m.st().cnst(ctor, &us);
            let capp = self.m.st().apps(cf, &params1);
            let ct = self.m.infer(capp)?;
            let inner = self.m.lctx();
            let (fs1, _) = self.telescope_reducing_primed(ct, false)?;
            let k = self.no_confusion_ctor_arg(ctor, p)?;
            let mut ka = params1.clone();
            ka.extend(&fs1);
            ka.extend(&params1);
            ka.extend(&fs1);
            let ktype = self.m.st().beta(k, &ka);
            let kn = self.m.n("k");
            let kk = self.m.push_local(kn, ktype, None, crate::expr::BI::Default, false);
            let mut e = kk;
            let mut t = ktype;
            while let E::Pi(_, _, d, b) = self.m.st_ref().get(t) {
                let (f, args) = self.m.st().app_args(d);
                let hn = self.m.st_ref().const_name(f).map(|n| self.m.st_ref().names.display(n));
                let r = match (hn.as_deref(), args.len()) {
                    (Some("Eq"), 3) => self.eq_refl_of(args[1])?,
                    (Some("HEq"), 4) => self.heq_refl_of(args[1])?,
                    _ => return err("unexpected equation in mkNoConfusionCtorArg"),
                };
                e = self.m.st().app(e, r);
                t = self.m.st().instantiate1(b, r);
            }
            let mut bs = fs1.clone();
            bs.push(kk);
            let alt = self.m.mk_lambda(&bs, e)?;
            self.m.set_lctx(inner);
            alts.push(alt);
        }
        let cf = self.m.st().cnst(cases_on, &lv);
        let mut args = params1.clone();
        args.push(motive1);
        args.extend(&ysx1);
        args.extend(&alts);
        let e = self.m.st().apps(cf, &args);
        let mut a2 = vec![p];
        a2.extend(&xs1);
        a2.extend(&xs2);
        let target2 = self.m.st().apps(nctc, &a2);
        let motive2 = self.m.mk_lambda(&xs2, target2)?;
        let e = self.eq_ndrec_telescope(motive2, e, &xs1, &xs2)?;
        let mut bs = vec![p];
        bs.extend(&xs1);
        bs.extend(&xs2);
        let value = self.m.mk_lambda(&bs, e)?;
        let ty = self.m.infer(value)?;
        self.m.set_lctx(lctx);
        let name = self.m.st().names.str(ind, "noConfusion");
        Ok(Const { name, lparams: cases.lparams.clone(), ty, kind: Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: false }, unsafe_: info.unsafe_ })
    }
}


impl<C: Core> Elab<C> {
    /// Lean's `mkNoConfusionCtors`: for each constructor `C` with fields, `C.noConfusion : C xs fs = C xs fs' →
    /// (field equalities → P) → P`, by `I.noConfusion` at `rfl` parameters; with the arity and the number of
    /// field equations of its record.
    pub fn mk_no_confusion_ctors(&mut self, ind: Name) -> R<Vec<(Const, u32, u32)>> {
        let Some(info) = self.m.env_get(ind).cloned() else { return err("not an inductive type") };
        let Kind::Induct { nindices, ctors, .. } = info.kind.clone() else { return err("not an inductive type") };
        let ni = nindices as usize;
        let rec_name = self.m.st().names.str(ind, "rec");
        let Some(rec) = self.m.env_get(rec_name).cloned() else { return err("unknown recursor") };
        let lv = self.lparam_levels(&rec);
        let (v, us) = (lv[0], lv[1..].to_vec());
        let nc = self.m.st().names.str(ind, "noConfusion");
        let ncc = self.m.st().cnst(nc, &lv);
        let mut out = Vec::new();
        for &ctor in &ctors {
            let Some(cinfo) = self.m.env_get(ctor).cloned() else { return err("not a constructor") };
            let Kind::Ctor { nparams, nfields, .. } = cinfo.kind else { return err("not a constructor") };
            if nfields == 0 {
                continue;
            }
            let lctx = self.m.lctx();
            let implicit = |me: &mut Self, t: Expr, n: usize, primed: bool| -> R<(Vec<Expr>, Expr)> {
                let mut xs = Vec::new();
                let mut t = t;
                for _ in 0..n {
                    let E::Pi(x, _, d, b) = me.m.st_ref().get(t) else { return err("not enough binders") };
                    let x = if primed { me.m.st().names.append_after(x, "'") } else { x };
                    let h = me.m.push_local(x, d, None, crate::expr::BI::Implicit, false);
                    xs.push(h);
                    t = me.m.st().instantiate1(b, h);
                }
                Ok((xs, t))
            };
            let (xs, t) = implicit(self, cinfo.ty, nparams as usize, false)?;
            let pn = self.m.n("P");
            let sort_v = self.m.st().sort(v);
            let p = self.m.push_local(pn, sort_v, None, crate::expr::BI::Implicit, false);
            let (fields1, _) = implicit(self, t, nfields as usize, false)?;
            let (fields2, _) = implicit(self, t, nfields as usize, true)?;
            let cf = self.m.st().cnst(ctor, &us);
            let mut a1 = xs.clone();
            a1.extend(&fields1);
            let ctor1 = self.m.st().apps(cf, &a1);
            let mut a2 = xs.clone();
            a2.extend(&fields2);
            let ctor2 = self.m.st().apps(cf, &a2);
            let indices_of = |me: &mut Self, e: Expr| -> R<Vec<Expr>> {
                let t = me.m.infer(e)?;
                let t = me.m.whnf(t)?;
                let (_, args) = me.m.st().app_args(t);
                Ok(args[args.len() - ni..].to_vec())
            };
            let mut is1 = indices_of(self, ctor1)?;
            let mut is2 = indices_of(self, ctor2)?;
            // `withNeededEqTelescope (is1.push ctor1) (is2.push ctor2)`.
            is1.push(ctor1);
            is2.push(ctor2);
            let (mut eqvs, mut eqs) = (Vec::new(), Vec::new());
            for (i, (&x, &y)) in is1.iter().zip(&is2).enumerate() {
                if i + 1 < is1.len() && self.m.is_def_eq(x, y)? {
                    eqs.push(self.eq_refl_of(x)?);
                } else {
                    let eq = self.eq_heq_of(x, y)?;
                    let name = if is1.len() > 1 { self.m.n(&format!("eq_{}", eqs.len() + 1)) } else { self.m.n("eq") };
                    let h = self.m.push_local(name, eq, None, crate::expr::BI::Default, false);
                    eqvs.push(h);
                    eqs.push(h);
                }
            }
            is1.pop();
            is2.pop();
            let k = self.no_confusion_ctor_arg(ctor, p)?;
            let mut ka = xs.clone();
            ka.extend(&fields1);
            ka.extend(&xs);
            ka.extend(&fields2);
            let ktype = self.m.st().beta(k, &ka);
            let kn = self.m.n("k");
            let kk = self.m.push_local(kn, ktype, None, crate::expr::BI::Default, false);
            let mut args = vec![p];
            args.extend(&xs);
            args.extend(&is1);
            args.push(ctor1);
            args.extend(&xs);
            args.extend(&is2);
            args.push(ctor2);
            let mut e = self.m.st().apps(ncc, &args);
            // `rfl` for each parameter's equation.
            for _ in 0..xs.len() {
                let t = self.m.infer(e)?;
                let t = self.m.whnf(t)?;
                let E::Pi(_, _, d, _) = self.m.st_ref().get(t) else { return err("noConfusion's next argument") };
                let d = self.m.whnf(d)?;
                let (f, a) = self.m.st().app_args(d);
                let hn = self.m.st_ref().const_name(f).map(|n| self.m.st_ref().names.display(n));
                let r = match (hn.as_deref(), a.len()) {
                    (Some("HEq"), 4) => self.heq_refl_of(a[1])?,
                    (Some("Eq"), 3) => self.eq_refl_of(a[1])?,
                    _ => return err("mkNoConfusion: unexpected equality"),
                };
                e = self.m.st().app(e, r);
            }
            // The equations of the indices and values, made heterogeneous where `noConfusion` wants it.
            for &eq in &eqs {
                let t = self.m.infer(e)?;
                let t = self.m.whnf(t)?;
                let E::Pi(_, _, d, _) = self.m.st_ref().get(t) else { return err("noConfusion's next argument") };
                let dh = self.m.st().app_args(d).0;
                let needs_heq = matches!(self.m.st_ref().const_name(dh).map(|n| self.m.st_ref().names.display(n)).as_deref(), Some("HEq"));
                let et = self.m.infer(eq)?;
                let eh = self.m.st().app_args(et).0;
                let is_eq = matches!(self.m.st_ref().const_name(eh).map(|n| self.m.st_ref().names.display(n)).as_deref(), Some("Eq"));
                let arg = if needs_heq && is_eq {
                    let (a, x, y) = self.eq_sides(eq)?;
                    let u = self.m.get_level(a)?;
                    let f = self.cnst_named("heq_of_eq", &[u]);
                    self.m.st().apps(f, &[a, x, y, eq])
                } else {
                    eq
                };
                e = self.m.st().app(e, arg);
            }
            e = self.m.st().app(e, kk);
            // `mkExpectedTypeHint e P`.
            let u = self.m.get_level(p)?;
            let id = self.cnst_named("id", &[u]);
            e = self.m.st().apps(id, &[p, e]);
            let mut bs = xs.clone();
            bs.push(p);
            bs.extend(&fields1);
            bs.extend(&fields2);
            bs.extend(&eqvs);
            bs.push(kk);
            let value = self.m.mk_lambda(&bs, e)?;
            let ty = self.m.infer(value)?;
            let mut heads = 0u32;
            let mut kt = ktype;
            while let E::Pi(_, _, _, b) = self.m.st_ref().get(kt) {
                heads += 1;
                kt = b;
            }
            self.m.set_lctx(lctx);
            let name = self.m.st().names.str(ctor, "noConfusion");
            let arity = nparams + 1 + 2 * nfields + eqvs.len() as u32;
            out.push((Const { name, lparams: rec.lparams.clone(), ty, kind: Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: false }, unsafe_: info.unsafe_ }, arity, heads));
        }
        Ok(out)
    }
}

/// `constructions-check ENV`: `casesOn` and `recOn` made for every inductive type of the environment against the
/// stock ones: type and value up to binder names, binder kinds, universe parameters.
pub fn constructions_check<C: Core>(e: &mut Elab<C>) {
    let show = std::env::var_os("LEAP_CONSTR_SHOW").is_some();
    let only = std::env::var("LEAP_CONSTR_ONLY").ok();
    let n = e.m.st_ref().names.len() as u32;
    let mut inds = Vec::new();
    for i in 0..n {
        let c = Name(i);
        if matches!(e.m.env_get(c).map(|k| &k.kind), Some(Kind::Induct { .. })) {
            inds.push(c);
        }
    }
    inds.sort_by_key(|&d| e.m.st_ref().names.display(d));
    // `ctorElimType`, `ctorElim` and the constructors' `elim`s, each against the stock constant of its name.
    {
        let (mut same, mut differ, mut failed, mut missing) = (0, 0, 0, 0);
        for &ind in &inds {
            if only.as_ref().is_some_and(|o| *o != e.m.st_ref().names.display(ind)) {
                continue;
            }
            e.reset();
            let ours = match e.mk_ctor_elims(ind) {
                Ok(v) => v,
                Err(x) => {
                    failed += 1;
                    if show {
                        eprintln!("ctorElim {}: {x:?}", e.m.st_ref().names.display(ind));
                    }
                    continue;
                }
            };
            let sn = e.m.st().names.str(ind, "ctorElim");
            if ours.is_empty() && e.m.env_get(sn).is_some() {
                missing += 1;
            }
            for c in ours {
                let Some(stock) = e.m.env_get(c.name).cloned() else {
                    missing += 1;
                    continue;
                };
                let cv = e.m.const_value(&c);
                let sv = e.m.const_value(&stock);
                let ok = c.lparams == stock.lparams
                    && super::predef::dev::alpha_eq_levels(e, c.ty, stock.ty, &mut Default::default())
                    && same_binders(e, c.ty, stock.ty)
                    && matches!((cv, sv), (Some(a), Some(b)) if super::predef::dev::alpha_eq_levels(e, a, b, &mut Default::default()));
                if ok {
                    same += 1;
                } else {
                    differ += 1;
                    if show {
                        eprintln!("ctorElim {}: differs", e.m.st_ref().names.display(c.name));
                        eprintln!("  ours:  {}", crate::pp::pp(&e.m, c.ty, 30));
                        eprintln!("  stock: {}", crate::pp::pp(&e.m, stock.ty, 30));
                        if let (Some(a), Some(b)) = (cv, sv) {
                            eprintln!("  ours  := {}", crate::pp::pp(&e.m, a, 30));
                            eprintln!("  stock := {}", crate::pp::pp(&e.m, b, 30));
                        }
                    }
                }
            }
        }
        println!("ctorElim and elim: {same} same, {differ} differ, {failed} failed, {missing} missing or extra");
    }
    // Each constructor's `noConfusion`, against the stock constant of its name.
    {
        let (mut same, mut differ, mut failed, mut missing) = (0, 0, 0, 0);
        for &ind in &inds {
            if only.as_ref().is_some_and(|o| *o != e.m.st_ref().names.display(ind)) {
                continue;
            }
            let nc = e.m.st().names.str(ind, "noConfusion");
            if e.is_enum_type(ind) || e.m.env_get(nc).is_none() {
                continue;
            }
            e.reset();
            let ours = match e.mk_no_confusion_ctors(ind) {
                Ok(v) => v,
                Err(x) => {
                    failed += 1;
                    if show {
                        eprintln!("ctor noConfusion {}: {x:?}", e.m.st_ref().names.display(ind));
                    }
                    continue;
                }
            };
            for (c, _, _) in ours {
                let Some(stock) = e.m.env_get(c.name).cloned() else {
                    missing += 1;
                    continue;
                };
                let cv = e.m.const_value(&c);
                let sv = e.m.const_value(&stock);
                let ok = c.lparams == stock.lparams
                    && super::predef::dev::alpha_eq_levels(e, c.ty, stock.ty, &mut Default::default())
                    && same_binders(e, c.ty, stock.ty)
                    && matches!((cv, sv), (Some(a), Some(b)) if super::predef::dev::alpha_eq_levels(e, a, b, &mut Default::default()));
                if ok {
                    same += 1;
                } else {
                    differ += 1;
                    if show {
                        eprintln!("ctor noConfusion {}: differs", e.m.st_ref().names.display(c.name));
                        eprintln!("  ours:  {}", crate::pp::pp(&e.m, c.ty, 30));
                        eprintln!("  stock: {}", crate::pp::pp(&e.m, stock.ty, 30));
                        if let (Some(a), Some(b)) = (cv, sv) {
                            eprintln!("  ours  := {}", crate::pp::pp(&e.m, a, 30));
                            eprintln!("  stock := {}", crate::pp::pp(&e.m, b, 30));
                        }
                    }
                }
            }
        }
        println!("constructor noConfusion: {same} same, {differ} differ, {failed} failed, {missing} missing");
    }
    for which in ["casesOn", "recOn", "ctorIdx", "noConfusionType", "noConfusion"] {
        let (mut same, mut differ, mut failed, mut absent) = (0, 0, 0, 0);
        let mut reasons: rustc_hash::FxHashMap<String, usize> = Default::default();
        for &ind in &inds {
            if only.as_ref().is_some_and(|o| *o != e.m.st_ref().names.display(ind)) {
                continue;
            }
            let sn = e.m.st().names.str(ind, which);
            let Some(stock) = e.m.env_get(sn).cloned() else {
                absent += 1;
                continue;
            };
            e.reset();
            let ours = match which {
                "casesOn" => e.mk_cases_on(ind),
                "recOn" => e.mk_rec_on(ind),
                "noConfusion" => match e.is_enum_type(ind) {
                    true => e.mk_no_confusion_enum(ind).map(|(_, c)| rename_first_lparam(e, c, stock.lparams[0])),
                    false => {
                        let elims = e.mk_ctor_elims(ind).unwrap_or_default();
                        for c in elims {
                            e.m.add_aux(c, crate::modules::Exported::Absent);
                        }
                        match e.mk_no_confusion_type(ind) {
                            Ok(t) => {
                                e.m.add_aux(t, crate::modules::Exported::Absent);
                                e.mk_no_confusion_const(ind)
                            }
                            Err(x) => Err(x),
                        }
                    }
                },
                "noConfusionType" => match e.is_enum_type(ind) {
                    // The fresh universe `v` under the stock one's name (hygienic names compare up to renaming).
                    true => e.mk_no_confusion_enum(ind).map(|(c, _)| rename_first_lparam(e, c, stock.lparams[0])),
                    false => {
                        // The constructions it builds on, as the type's command adds them first.
                        let elims = e.mk_ctor_elims(ind).unwrap_or_default();
                        for c in elims {
                            e.m.add_aux(c, crate::modules::Exported::Absent);
                        }
                        e.mk_no_confusion_type(ind)
                    }
                },
                _ => match e.mk_ctor_idx(ind) {
                    Ok(Some(c)) => Ok(c),
                    Ok(None) => crate::meta::err("no ctorIdx for this type"),
                    Err(x) => Err(x),
                },
            };
            let ours = match ours {
                Ok(c) => c,
                Err(x) => {
                    failed += 1;
                    let s = format!("{x:?}");
                    if show {
                        eprintln!("{which} {}: failed: {}", e.m.st_ref().names.display(ind), &s[..s.len().min(160)]);
                    }
                    *reasons.entry(s[..s.len().min(100)].to_string()).or_default() += 1;
                    continue;
                }
            };
            let ov = e.m.const_value(&ours);
            let sv = e.m.const_value(&stock);
            let ok = ours.lparams == stock.lparams
                && super::predef::dev::alpha_eq_levels(e, ours.ty, stock.ty, &mut Default::default())
                && same_binders(e, ours.ty, stock.ty)
                && match (ov, sv) {
                    (Some(a), Some(b)) => super::predef::dev::alpha_eq_levels(e, a, b, &mut Default::default()),
                    _ => false,
                };
            if ok {
                same += 1;
            } else {
                differ += 1;
                if show {
                    eprintln!("{which} {}: differs", e.m.st_ref().names.display(ind));
                    eprintln!("  ours:  {}", crate::pp::pp(&e.m, ours.ty, 30));
                    eprintln!("  stock: {}", crate::pp::pp(&e.m, stock.ty, 30));
                    if let (Some(a), Some(b)) = (ov, sv) {
                        eprintln!("  ours  := {}", crate::pp::pp(&e.m, a, 30));
                        eprintln!("  stock := {}", crate::pp::pp(&e.m, b, 30));
                    }
                }
            }
        }
        println!("{which}: {same} same, {differ} differ, {failed} failed, {absent} without a stock one");
        let mut rs: Vec<_> = reasons.into_iter().collect();
        rs.sort_by(|a, b| b.1.cmp(&a.1));
        for (r, k) in rs.iter().take(10) {
            println!("  {k} {r}");
        }
    }
}

/// `c` with its first universe parameter renamed `to`.
fn rename_first_lparam<C: Core>(e: &mut Elab<C>, mut c: Const, to: Name) -> Const {
    let from = c.lparams[0];
    let p = e.m.st().lv.param(to);
    c.ty = e.m.st().instantiate_lparams(c.ty, &[from], &[p]);
    if let Kind::Def { value, .. } = &mut c.kind {
        *value = e.m.st().instantiate_lparams(*value, &[from], &[p]);
    }
    c.lparams[0] = to;
    c
}

/// Whether the binders of `a` and `b` have the same kinds, in order.
fn same_binders<C: Core>(e: &Elab<C>, a: Expr, b: Expr) -> bool {
    let st = e.m.st_ref();
    let (mut a, mut b) = (a, b);
    loop {
        match (st.get(a), st.get(b)) {
            (E::Pi(_, x, _, p), E::Pi(_, y, _, q)) => {
                if x != y {
                    return false;
                }
                a = p;
                b = q;
            }
            (E::Pi(..), _) | (_, E::Pi(..)) => return false,
            _ => return true,
        }
    }
}
