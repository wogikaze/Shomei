//! Lean's `ArgsPacker`: the arguments of mutually recursive n-ary functions packed into one argument, `PSigma`
//! for the arguments of one function and `PSum` across functions, as well-founded recursion needs.
use super::super::Elab;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::level::Level;
use crate::meta::{R, err};
use crate::name::Name;

/// The varying parameter names of each function of a recursive group (Lean's `ArgsPacker`).
#[derive(Clone, Debug)]
pub struct ArgsPacker {
    pub var_namess: Vec<Vec<Name>>,
}

impl ArgsPacker {
    pub fn num_funcs(&self) -> usize {
        self.var_namess.len()
    }
    pub fn arities(&self) -> Vec<usize> {
        self.var_namess.iter().map(|v| v.len()).collect()
    }
    pub fn only_one_unary(&self) -> bool {
        self.var_namess.len() == 1 && self.var_namess[0].len() == 1
    }
}

impl<C: Core> Elab<C> {
    fn const_app(&mut self, n: &str, us: &[Level], args: &[Expr]) -> Expr {
        let n = self.m.n(n);
        let f = self.cnst(n, us);
        self.m.st().apps(f, args)
    }

    /// `(f, args)` of `e` when it is an application of the constant `n` to `k` arguments.
    fn app_of(&mut self, e: Expr, n: &str, k: usize) -> Option<(Vec<Level>, Vec<Expr>)> {
        let c = self.m.n(n);
        let (f, args) = self.m.st_ref().app_args(e);
        match self.m.st_ref().get(f) {
            E::Const(x, us) if x == c && args.len() == k => Some((self.m.st_ref().lv.list_get(us).to_vec(), args.to_vec())),
            _ => None,
        }
    }

    /// Lean's `Unary.packType`.
    fn unary_pack_type(&mut self, xs: &[Expr]) -> R<Expr> {
        let Some((&last, init)) = xs.split_last() else {
            return Ok(self.const_app("Unit", &[], &[]));
        };
        let psigma = self.m.n("PSigma");
        let mut d = self.m.infer(last)?;
        for &x in init.iter().rev() {
            let a = self.m.infer(x)?;
            let b = self.m.mk_lambda(&[x], d)?;
            d = self.mk_app_opt_m(psigma, &[Some(a), Some(b)])?;
        }
        Ok(d)
    }

    /// Lean's `Unary.pack`: `args` as a `PSigma.mk` tuple of type `ty`.
    fn unary_pack(&mut self, ty: Expr, args: &[Expr]) -> R<Expr> {
        if args.is_empty() {
            return Ok(self.const_app("Unit.unit", &[], &[]));
        }
        let mut ty = ty;
        let mut heads = Vec::new();
        for &arg in &args[..args.len() - 1] {
            let Some((us, ab)) = self.app_of(ty, "PSigma", 2) else { return err("ArgsPacker.Unary.pack: expected PSigma") };
            let E::Lam(_, _, _, body) = self.m.st_ref().get(ab[1]) else { return err("ArgsPacker.Unary.pack: expected a lambda") };
            ty = self.m.st().instantiate1(body, arg);
            heads.push((us, ab[0], ab[1], arg));
        }
        let mut r = *args.last().unwrap();
        for (us, a, b, arg) in heads.into_iter().rev() {
            r = self.const_app("PSigma.mk", &us, &[a, b, arg, r]);
        }
        Ok(r)
    }

    /// Lean's `Unary.unpack`.
    pub(super) fn unary_unpack(&mut self, arity: usize, e: Expr) -> Option<Vec<Expr>> {
        if arity == 0 {
            return Some(Vec::new());
        }
        let mut e = e;
        let mut args = Vec::new();
        while args.len() + 1 < arity {
            let (_, a) = self.app_of(e, "PSigma.mk", 4)?;
            args.push(a[2]);
            e = a[3];
        }
        args.push(e);
        Some(args)
    }

    /// Lean's `mkTupleElems`.
    fn tuple_elems(&mut self, t: Expr, arity: usize) -> Vec<Expr> {
        if arity == 0 {
            return Vec::new();
        }
        let ps = self.m.n("PSigma");
        let mut out = Vec::new();
        let mut t = t;
        for _ in 0..arity - 1 {
            out.push(self.m.st().proj(ps, 0, t));
            t = self.m.st().proj(ps, 1, t);
        }
        out.push(t);
        out
    }

    /// Lean's `Unary.uncurryType`.
    fn unary_uncurry_type(&mut self, var_names: &[Name], ty: Expr) -> R<Expr> {
        if var_names.is_empty() {
            let unit = self.const_app("Unit", &[], &[]);
            return self.mk_arrow(unit, ty);
        }
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, _) = self.forall_bounded(ty, var_names.len())?;
            if xs.len() != var_names.len() {
                return err("ArgsPacker.uncurryType: too few binders");
            }
            let d = self.unary_pack_type(&xs)?;
            let name = if xs.len() == 1 { var_names[0] } else { self.m.n("_x") };
            let tuple = self.m.push_local(name, d, None, BI::Default, false);
            let elems = self.tuple_elems(tuple, xs.len());
            let codomain = self.instantiate_forall(ty, &elems)?;
            self.m.mk_forall(&[tuple], codomain)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `Unary.casesOn`: iterated `PSigma.casesOn` on the local `e`.
    fn unary_cases_on(&mut self, var_names: &[Name], e: Expr, u: Level, codomain: Expr, alt: Expr) -> R<Expr> {
        match var_names {
            [] => Ok(alt),
            [_] => Ok(self.m.st().beta(alt, &[e])),
            [n, m, rest @ ..] => {
                let t = self.m.infer(e)?;
                let Some((us, ab)) = self.app_of(t, "PSigma", 2) else { return err("ArgsPacker.Unary.casesOn: expected PSigma type") };
                let (a, b) = (ab[0], ab[1]);
                let motive = self.m.mk_lambda(&[e], codomain)?;
                let saved = self.m.lctx();
                let r = (|| {
                    let x = self.m.push_local(*n, a, None, BI::Default, false);
                    let bx = self.m.st().beta(b, &[x]);
                    let y = self.m.push_local(*m, bx, None, BI::Default, false);
                    let mk = self.const_app("PSigma.mk", &us, &[a, b, x, y]);
                    let codomain2 = self.m.st().beta(motive, &[mk]);
                    let alt2 = self.m.st().beta(alt, &[x]);
                    let mut names = vec![*m];
                    names.extend_from_slice(rest);
                    let inner = self.unary_cases_on(&names, y, u, codomain2, alt2)?;
                    self.m.mk_lambda(&[x, y], inner)
                })();
                self.m.set_lctx(saved);
                let alt = r?;
                let mut lv = vec![u];
                lv.extend_from_slice(&us);
                Ok(self.const_app("PSigma.casesOn", &lv, &[a, b, motive, e, alt]))
            }
        }
    }

    /// Lean's `Unary.uncurry`.
    fn unary_uncurry(&mut self, var_names: &[Name], e: Expr) -> R<Expr> {
        if var_names.is_empty() {
            let x = self.m.n("x");
            let unit = self.const_app("Unit", &[], &[]);
            let e = self.m.st().lift_loose(e, 0, 1);
            return Ok(self.m.st().lam(x, BI::Default, unit, e));
        }
        let ty = self.m.infer(e)?;
        let rt = self.unary_uncurry_type(var_names, ty)?;
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, codomain) = self.forall_bounded(rt, 1)?;
            let u = self.m.get_level(codomain)?;
            let v = self.unary_cases_on(var_names, xs[0], u, codomain, e)?;
            self.m.mk_lambda(&xs, v)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `Mutual.packType`.
    fn mutual_pack_type(&mut self, ds: &[Expr]) -> R<Expr> {
        let mut r = *ds.last().expect("Mutual.packType of nothing");
        for &d in ds[..ds.len() - 1].iter().rev() {
            r = self.mk_app_m("PSum", &[d, r])?;
        }
        Ok(r)
    }

    /// Lean's `Mutual.unpackType`.
    fn mutual_unpack_type(&mut self, n: usize, ty: Expr) -> R<Vec<Expr>> {
        match n {
            0 => Ok(Vec::new()),
            1 => Ok(vec![ty]),
            _ => {
                let Some((_, ab)) = self.app_of(ty, "PSum", 2) else { return err("Mutual.unpackType: expected PSum type") };
                let mut out = vec![ab[0]];
                out.extend(self.mutual_unpack_type(n - 1, ab[1])?);
                Ok(out)
            }
        }
    }

    /// Lean's `Mutual.pack`.
    fn mutual_pack(&mut self, num_funcs: usize, domain: Expr, fidx: usize, arg: Expr) -> R<Expr> {
        self.mutual_pack_go(num_funcs, 0, domain, fidx, arg)
    }

    fn mutual_pack_go(&mut self, num_funcs: usize, i: usize, ty: Expr, fidx: usize, arg: Expr) -> R<Expr> {
        if i + 1 >= num_funcs {
            return Ok(arg);
        }
        let t = self.whnf_d(ty)?;
        let (f, args) = self.m.st_ref().app_args(t);
        let E::Const(_, us) = self.m.st_ref().get(f) else { return err("Mutual.pack: expected PSum") };
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        if i == fidx {
            Ok(self.const_app("PSum.inl", &us, &[args[0], args[1], arg]))
        } else {
            let r = self.mutual_pack_go(num_funcs, i + 1, args[1], fidx, arg)?;
            Ok(self.const_app("PSum.inr", &us, &[args[0], args[1], r]))
        }
    }

    /// Lean's `Mutual.unpack`.
    fn mutual_unpack(&mut self, num_funcs: usize, e: Expr) -> Option<(usize, Expr)> {
        let mut funidx = 0;
        let mut e = e;
        while funidx + 1 < num_funcs {
            if let Some((_, a)) = self.app_of(e, "PSum.inr", 3) {
                e = a[2];
                funidx += 1;
            } else if let Some((_, a)) = self.app_of(e, "PSum.inl", 3) {
                e = a[2];
                break;
            } else {
                return None;
            }
        }
        Some((funidx, e))
    }

    /// Lean's `Mutual.mkCodomain`.
    fn mutual_mk_codomain(&mut self, types: &[Expr], x: Expr) -> R<Expr> {
        let saved = self.m.lctx();
        let u = (|| {
            let (_, body) = self.forall_bounded(types[0], 1)?;
            self.m.get_level(body)
        })();
        self.m.set_lctx(saved);
        let u = u?;
        self.mutual_codomain_go(types, x, 0, u)
    }

    fn mutual_codomain_go(&mut self, types: &[Expr], x: Expr, i: usize, u: Level) -> R<Expr> {
        let body_of = |me: &mut Self, t: Expr, y: Expr| -> R<Expr> {
            match me.m.st_ref().get(t) {
                E::Pi(_, _, _, b) => Ok(me.m.st().instantiate1(b, y)),
                _ => err("Mutual.mkCodomain: expected a function type"),
            }
        };
        if i + 1 >= types.len() {
            return body_of(self, types[i], x);
        }
        let xt = self.m.infer(x)?;
        let xt = self.whnf_d(xt)?;
        let Some((us, ab)) = self.app_of(xt, "PSum", 2) else { return err("Mutual.mkCodomain: expected PSum") };
        let su = self.m.st().lv.succ(u);
        let mut lv = vec![su];
        lv.extend_from_slice(&us);
        let sort = self.m.st().sort(u);
        let motive = self.m.mk_lambda(&[x], sort)?;
        let saved = self.m.lctx();
        let r = (|| {
            let n1 = self.macro_scoped("_x");
            let y1 = self.m.push_local(n1, ab[0], None, BI::Default, false);
            let b1 = body_of(self, types[i], y1)?;
            let minor1 = self.m.mk_lambda(&[y1], b1)?;
            let n2 = self.macro_scoped("_x");
            let y2 = self.m.push_local(n2, ab[1], None, BI::Default, false);
            let b2 = self.mutual_codomain_go(types, y2, i + 1, u)?;
            let minor2 = self.m.mk_lambda(&[y2], b2)?;
            Ok((minor1, minor2))
        })();
        self.m.set_lctx(saved);
        let (minor1, minor2) = r?;
        Ok(self.const_app("PSum.casesOn", &lv, &[ab[0], ab[1], motive, x, minor1, minor2]))
    }

    /// Lean's `Mutual.uncurryType`.
    fn mutual_uncurry_type(&mut self, types: &[Expr]) -> R<Expr> {
        if types.len() == 1 {
            return Ok(types[0]);
        }
        let mut ts = Vec::new();
        for &t in types {
            let w = self.m.whnf_forall(t)?;
            if !matches!(self.m.st_ref().get(w), E::Pi(..)) {
                return err("Mutual.uncurryType: expected a function type");
            }
            ts.push(w);
        }
        let ds: Vec<Expr> = ts.iter().map(|&t| if let E::Pi(_, _, d, _) = self.m.st_ref().get(t) { d } else { unreachable!() }).collect();
        let domain = self.mutual_pack_type(&ds)?;
        let saved = self.m.lctx();
        let r = (|| {
            let n = self.macro_scoped("x");
            let x = self.m.push_local(n, domain, None, BI::Default, false);
            let codomain = self.mutual_mk_codomain(&ts, x)?;
            self.m.mk_forall(&[x], codomain)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `Mutual.casesOn`.
    fn mutual_cases_on(&mut self, x: Expr, codomain: Expr, alts: &[Expr]) -> R<Expr> {
        match alts {
            [] => err("Mutual.casesOn: no alternatives"),
            [alt] => Ok(self.m.st().beta(*alt, &[x])),
            [alt1, rest @ ..] => {
                let t = self.m.infer(x)?;
                let Some((us, ab)) = self.app_of(t, "PSum", 2) else { return err("Mutual.casesOn: expected PSum type") };
                let u = self.m.get_level(codomain)?;
                let motive = self.m.mk_lambda(&[x], codomain)?;
                let alt2 = if rest.len() == 1 {
                    rest[0]
                } else {
                    let saved = self.m.lctx();
                    let r = (|| {
                        let n = self.macro_scoped("_x");
                        let y = self.m.push_local(n, ab[1], None, BI::Default, false);
                        let inr = self.const_app("PSum.inr", &us, &[ab[0], ab[1], y]);
                        let codomain2 = self.m.st().beta(motive, &[inr]);
                        let inner = self.mutual_cases_on(y, codomain2, rest)?;
                        self.m.mk_lambda(&[y], inner)
                    })();
                    self.m.set_lctx(saved);
                    r?
                };
                let mut lv = vec![u];
                lv.extend_from_slice(&us);
                Ok(self.const_app("PSum.casesOn", &lv, &[ab[0], ab[1], motive, x, *alt1, alt2]))
            }
        }
    }

    /// Lean's `Mutual.uncurryWithType`.
    pub(super) fn mutual_uncurry_with_type(&mut self, result_type: Expr, es: &[Expr]) -> R<Expr> {
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, codomain) = self.forall_bounded(result_type, 1)?;
            let v = self.mutual_cases_on(xs[0], codomain, es)?;
            self.m.mk_lambda(&xs, v)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `Mutual.uncurryTypeND`.
    fn mutual_uncurry_type_nd(&mut self, types: &[Expr]) -> R<Expr> {
        let mut ds = Vec::new();
        let mut cods = Vec::new();
        for &t in types {
            let w = self.m.whnf_forall(t)?;
            match self.m.st_ref().get(w) {
                E::Pi(_, _, d, b) if self.m.st_ref().ex.lbr(b) == 0 => {
                    ds.push(d);
                    cods.push(b);
                }
                _ => return err("Mutual.uncurryTypeND: expected non-dependent types"),
            }
        }
        let last = *cods.last().unwrap();
        for &c in &cods[..cods.len() - 1] {
            if !self.m.is_def_eq(c, last)? {
                return err("Mutual.uncurryTypeND: expected equal codomains");
            }
        }
        let domain = self.mutual_pack_type(&ds)?;
        self.mk_arrow(domain, cods[0])
    }

    /// Lean's `ArgsPacker.pack`.
    pub(super) fn args_pack(&mut self, ap: &ArgsPacker, domain: Expr, fidx: usize, args: &[Expr]) -> R<Expr> {
        let types = self.mutual_unpack_type(ap.num_funcs(), domain)?;
        let u = self.unary_pack(types[fidx], args)?;
        self.mutual_pack(ap.num_funcs(), domain, fidx, u)
    }

    /// Lean's `ArgsPacker.unpack`.
    pub(super) fn args_unpack(&mut self, ap: &ArgsPacker, e: Expr) -> Option<(usize, Vec<Expr>)> {
        let (fidx, e) = self.mutual_unpack(ap.num_funcs(), e)?;
        let args = self.unary_unpack(ap.var_namess[fidx].len(), e)?;
        Some((fidx, args))
    }

    /// Lean's `ArgsPacker.uncurryType`.
    pub(super) fn args_uncurry_type(&mut self, ap: &ArgsPacker, types: &[Expr]) -> R<Expr> {
        let mut unary = Vec::new();
        for (ns, &t) in ap.var_namess.iter().zip(types) {
            unary.push(self.unary_uncurry_type(ns, t)?);
        }
        self.mutual_uncurry_type(&unary)
    }

    /// Lean's `ArgsPacker.uncurry`.
    pub(super) fn args_uncurry(&mut self, ap: &ArgsPacker, es: &[Expr]) -> R<Expr> {
        let mut unary = Vec::new();
        for (ns, &e) in ap.var_namess.iter().zip(es) {
            unary.push(self.unary_uncurry(ns, e)?);
        }
        let mut types = Vec::new();
        for &u in &unary {
            types.push(self.m.infer(u)?);
        }
        let rt = self.mutual_uncurry_type(&types)?;
        self.mutual_uncurry_with_type(rt, &unary)
    }

    /// Lean's `ArgsPacker.uncurryND`.
    pub(super) fn args_uncurry_nd(&mut self, ap: &ArgsPacker, es: &[Expr]) -> R<Expr> {
        let mut unary = Vec::new();
        for (ns, &e) in ap.var_namess.iter().zip(es) {
            unary.push(self.unary_uncurry(ns, e)?);
        }
        let mut types = Vec::new();
        for &u in &unary {
            types.push(self.m.infer(u)?);
        }
        let rt = self.mutual_uncurry_type_nd(&types)?;
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, codomain) = self.forall_bounded(rt, 1)?;
            let v = self.mutual_cases_on(xs[0], codomain, &unary)?;
            self.m.mk_lambda(&xs, v)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `Unary.curry`: `e : (x : A ⊗' B ⊗' …) → R[x]` as `fun (a : A) (b : B) … => e ⟨a, b, …⟩`.
    fn unary_curry(&mut self, var_names: &[Name], e: Expr) -> R<Expr> {
        if var_names.is_empty() {
            let unit = self.const_app("Unit.unit", &[], &[]);
            return Ok(self.m.st().beta(e, &[unit]));
        }
        let t = self.m.infer(e)?;
        let t = self.m.whnf_forall(t)?;
        let E::Pi(_, _, packed_domain, _) = self.m.st_ref().get(t) else { return err("curryPSigma: expected forall type") };
        let saved = self.m.lctx();
        let r = self.unary_curry_go(e, packed_domain, packed_domain, Vec::new(), var_names);
        self.m.set_lctx(saved);
        r
    }

    fn unary_curry_go(&mut self, e: Expr, packed_domain: Expr, domain: Expr, args: Vec<Expr>, names: &[Name]) -> R<Expr> {
        match names {
            [] => {
                let packed = self.unary_pack(packed_domain, &args)?;
                Ok(self.m.st().beta(e, &[packed]))
            }
            [n] => {
                let x = self.m.push_local(*n, domain, None, BI::Default, false);
                let dummy = self.const_app("Unit", &[], &[]);
                let mut args = args;
                args.push(x);
                let b = self.unary_curry_go(e, packed_domain, dummy, args, &[])?;
                self.m.mk_lambda(&[x], b)
            }
            [n, rest @ ..] => {
                let Some((_, ab)) = self.app_of(domain, "PSigma", 2) else { return err("curryPSigma: expected PSigma type") };
                let x = self.m.push_local(*n, ab[0], None, BI::Default, false);
                let d2 = self.m.st().beta(ab[1], &[x]);
                let mut args = args;
                args.push(x);
                let b = self.unary_curry_go(e, packed_domain, d2, args, rest)?;
                self.m.mk_lambda(&[x], b)
            }
        }
    }

    /// Lean's `ArgsPacker.curryProj`: the `i`th function of the packed `e`, curried.
    pub(super) fn args_curry_proj(&mut self, ap: &ArgsPacker, e: Expr, i: usize) -> R<Expr> {
        let n = ap.num_funcs();
        let t = self.m.infer(e)?;
        let t = self.m.whnf(t)?;
        let E::Pi(bn, _, packed_domain, _) = self.m.st_ref().get(t) else { return err("curryProj: expected forall type") };
        let unary_types = self.mutual_unpack_type(n, packed_domain)?;
        if i >= unary_types.len() {
            return err("curryProj: index out of range");
        }
        let saved = self.m.lctx();
        let unary = (|| {
            let x = self.m.push_local(bn, unary_types[i], None, BI::Default, false);
            let packed = self.mutual_pack(unary_types.len(), packed_domain, i, x)?;
            let b = self.m.st().beta(e, &[packed]);
            self.m.mk_lambda(&[x], b)
        })();
        self.m.set_lctx(saved);
        self.unary_curry(&ap.var_namess[i], unary?)
    }

    /// Lean's `Unary.curryType`: `(x : A ⊗' B …) → R[x]` as `(a : A) → (b : B) → … → R[⟨a, b, …⟩]`.
    fn unary_curry_type(&mut self, var_names: &[Name], t: Expr) -> R<Expr> {
        let E::Pi(_, _, packed_domain, _) = self.m.st_ref().get(t) else { return err("curryType: Expected forall type") };
        let saved = self.m.lctx();
        let r = self.unary_curry_type_go(t, packed_domain, packed_domain, Vec::new(), var_names);
        self.m.set_lctx(saved);
        r
    }

    fn unary_curry_type_go(&mut self, t: Expr, packed_domain: Expr, domain: Expr, args: Vec<Expr>, names: &[Name]) -> R<Expr> {
        match names {
            [] => {
                let packed = self.unary_pack(packed_domain, &args)?;
                self.instantiate_forall(t, &[packed])
            }
            [n] => {
                let x = self.m.push_local(*n, domain, None, BI::Default, false);
                let dummy = self.const_app("Unit", &[], &[]);
                let mut args = args;
                args.push(x);
                let b = self.unary_curry_type_go(t, packed_domain, dummy, args, &[])?;
                self.m.mk_forall(&[x], b)
            }
            [n, rest @ ..] => {
                let Some((_, ab)) = self.app_of(domain, "PSigma", 2) else { return err("curryType: Expected PSigma type") };
                let x = self.m.push_local(*n, ab[0], None, BI::Default, false);
                let d2 = self.m.st().beta(ab[1], &[x]);
                let mut args = args;
                args.push(x);
                let b = self.unary_curry_type_go(t, packed_domain, d2, args, rest)?;
                self.m.mk_forall(&[x], b)
            }
        }
    }

    /// Lean's `Mutual.curryType`: `(x : A ⊕' C) → R[x]` as `(x : A) → R[inl x]` and `(x : C) → R[inr x]`.
    fn mutual_curry_type(&mut self, n: usize, t: Expr) -> R<Vec<Expr>> {
        let E::Pi(_, _, domain, _) = self.m.st_ref().get(t) else { return err("curryType: Expected forall type") };
        let ds = self.mutual_unpack_type(n, domain)?;
        let mut out = Vec::new();
        for (i, &d) in ds.iter().enumerate() {
            let saved = self.m.lctx();
            let r = (|| {
                let xn = self.m.n("x");
                let x = self.m.push_local(xn, d, None, BI::Default, false);
                let packed = self.mutual_pack(ds.len(), domain, i, x)?;
                let b = self.instantiate_forall(t, &[packed])?;
                self.m.mk_forall(&[x], b)
            })();
            self.m.set_lctx(saved);
            out.push(r?);
        }
        Ok(out)
    }

    /// Lean's `ArgsPacker.curryType`.
    pub(super) fn args_curry_type(&mut self, ap: &ArgsPacker, t: Expr) -> R<Vec<Expr>> {
        let unary = self.mutual_curry_type(ap.num_funcs(), t)?;
        let mut out = Vec::new();
        for (ns, &u) in ap.var_namess.iter().zip(&unary) {
            out.push(self.unary_curry_type(ns, u)?);
        }
        Ok(out)
    }

    /// Lean's `ArgsPacker.uncurryWithType`.
    pub(super) fn args_uncurry_with_type(&mut self, ap: &ArgsPacker, result_type: Expr, es: &[Expr]) -> R<Expr> {
        let mut unary = Vec::new();
        for (ns, &e) in ap.var_namess.iter().zip(es) {
            unary.push(self.unary_uncurry(ns, e)?);
        }
        self.mutual_uncurry_with_type(result_type, &unary)
    }

    /// Lean's `ArgsPacker.curry`: the packed `e` as the `PProd` (`And`) of its curried functions.
    pub(super) fn args_curry(&mut self, ap: &ArgsPacker, e: Expr) -> R<Expr> {
        let mut es = Vec::new();
        for i in 0..ap.num_funcs() {
            es.push(self.args_curry_proj(ap, e, i)?);
        }
        self.pprod_mk(Level(0), &es)
    }
}

