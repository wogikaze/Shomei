//! Canonicalization of instances and types (Lean's `Lean/Meta/Sym/Canon.lean`), and the evaluation of ground `Nat` and
//! `Int` terms it uses (`Lean/Meta/Sym/Arith/EvalNum.lean`).
#![forbid(unsafe_code)]
use super::Grind;
use crate::core::Core;
use crate::elab::Elab;
use crate::expr::{BI, E, Expr};
use crate::meta::defeq::FunInfo;
use crate::meta::whnf::Matcher;
use crate::meta::{R, Transparency};
use num_bigint::{BigInt, BigUint, Sign};
use num_traits::{Signed, ToPrimitive, Zero};

/// `ShouldCanonResult`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Should {
    Type,
    Inst,
    Implicit,
    Visit,
}

impl<C: Core> Elab<C> {
    /// `canon`.
    pub(super) fn gr_canon(&mut self, g: &mut Grind, e: Expr) -> R<Expr> {
        self.at_transparency(Transparency::Reducible, |me| me.canon(g, e, false))
    }

    /// `withCaching`.
    fn canon_caching(&mut self, g: &mut Grind, e: Expr, ty: bool, f: impl FnOnce(&mut Self, &mut Grind) -> R<Expr>) -> R<Expr> {
        let cache = if ty { &g.memo.canon_type } else { &g.memo.canon };
        if let Some(&r) = cache.get(&e) {
            return Ok(r);
        }
        let r = self.with_inc_rec_depth(|me| f(me, g))?;
        let cache = if ty { &mut g.memo.canon_type } else { &mut g.memo.canon };
        cache.insert(e, r);
        Ok(r)
    }

    fn canon(&mut self, g: &mut Grind, e: Expr, ty: bool) -> R<Expr> {
        match self.m.st_ref().get(e) {
            E::Pi(..) => self.canon_caching(g, e, ty, |me, g| me.canon_binders(g, e, ty)),
            E::Lam(..) => self.canon_caching(g, e, ty, |me, g| {
                let e = if ty { me.sym_eta_reduce(e) } else { e };
                me.canon_binders(g, e, ty)
            }),
            E::Let(..) => self.canon_caching(g, e, ty, |me, g| me.canon_let(g, e, ty)),
            E::App(..) => self.canon_caching(g, e, ty, |me, g| me.canon_app(g, e, ty)),
            E::Proj(n, i, b) => self.canon_caching(g, e, ty, |me, g| {
                let b = me.canon(g, b, ty)?;
                let e = me.m.st().mk(E::Proj(n, i, b));
                Ok(me.gr_reduce_proj(e)?.unwrap_or(e))
            }),
            E::MData(k, b) => {
                let b = self.canon(g, b, ty)?;
                Ok(self.m.st().mdata(k, b))
            }
            _ => Ok(e),
        }
    }

    /// `reduceProj?`.
    pub(super) fn gr_reduce_proj(&mut self, e: Expr) -> R<Option<Expr>> {
        let E::Proj(_, i, b) = self.m.st_ref().get(e) else { return Ok(None) };
        let Some(i) = i.small() else { return Ok(None) };
        let c = self.m.whnf_core(b)?;
        let (f, a) = self.m.st_ref().app_args(c);
        let Some(n) = self.m.st_ref().const_name(f) else { return Ok(None) };
        let Some(&crate::env::Kind::Ctor { nparams, .. }) = self.m.const_kind(n) else { return Ok(None) };
        Ok(a.get((nparams + i) as usize).copied())
    }

    /// `canonInsideType`.
    fn canon_inside(&mut self, g: &mut Grind, e: Expr, ty: bool) -> R<Expr> {
        let ty = ty || !self.m.is_prop(e)?;
        self.canon(g, e, ty)
    }

    /// `canonLambda`'s loop and `canonForall`.
    fn canon_binders(&mut self, g: &mut Grind, e: Expr, ty: bool) -> R<Expr> {
        let saved = self.m.lctx();
        let r = (|| {
            let forall = matches!(self.m.st_ref().get(e), E::Pi(..));
            let mut xs = Vec::new();
            let mut b = e;
            loop {
                let (n, bi, d, body) = match self.m.st_ref().get(b) {
                    E::Pi(n, bi, d, body) if forall => (n, bi, d, body),
                    E::Lam(n, bi, d, body) if !forall => (n, bi, d, body),
                    _ => break,
                };
                let d = self.m.st().instantiate_rev(d, &xs);
                let d = self.canon_inside(g, d, ty)?;
                xs.push(self.m.push_local(n, d, None, bi, false));
                b = body;
            }
            let b = self.m.st().instantiate_rev(b, &xs);
            if forall {
                let b = self.canon_inside(g, b, ty)?;
                self.m.mk_forall(&xs, b)
            } else {
                let b = self.canon(g, b, ty)?;
                self.m.mk_lambda(&xs, b)
            }
        })();
        self.m.set_lctx(saved);
        r
    }

    fn canon_let(&mut self, g: &mut Grind, e: Expr, ty: bool) -> R<Expr> {
        let saved = self.m.lctx();
        let r = (|| {
            let mut xs = Vec::new();
            let mut b = e;
            while let E::Let(n, t, v, body, nondep) = self.m.st_ref().get(b) {
                let t = self.m.st().instantiate_rev(t, &xs);
                let t = self.canon_inside(g, t, ty)?;
                let v = self.m.st().instantiate_rev(v, &xs);
                let v = self.canon(g, v, ty)?;
                xs.push(self.m.push_local(n, t, Some(v), BI::Default, nondep));
                b = body;
            }
            let b = self.m.st().instantiate_rev(b, &xs);
            let b = self.canon(g, b, ty)?;
            let ids: Vec<u32> = xs.iter().map(|&x| self.m.fvar_id(x)).collect();
            self.m.mk_let_fvars(&ids, b, true)
        })();
        self.m.set_lctx(saved);
        r
    }

    // Instances.

    /// `checkDefEqInst`.
    fn canon_check_inst(&mut self, g: &mut Grind, e: Expr, inst: Expr) -> R<Expr> {
        Ok(if self.sym_is_def_eq_i(&mut g.sym, e, inst)? { inst } else { e })
    }

    /// `canonInstCore`.
    fn canon_inst_core(&mut self, g: &mut Grind, e: Expr, t: Expr, ty: bool) -> R<Expr> {
        if let Some(inst) = self.gr_synth(g, t)? {
            return self.canon_check_inst(g, e, inst);
        }
        if let Some(c) = self.m.st_ref().head_const(e)
            && matches!(self.m.st_ref().get(e), E::App(..))
            && self.m.info().projections.get(&c).is_some_and(|p| p.from_class)
        {
            return self.canon_app_default(g, e, ty);
        }
        Ok(e)
    }

    /// `canonInst`.
    fn canon_inst(&mut self, g: &mut Grind, e: Expr, ty: bool) -> R<Expr> {
        self.canon_caching(g, e, ty, |me, g| {
            let t = me.m.infer(e)?;
            if !ty && me.m.is_prop(t)? {
                return Ok(e);
            }
            let t = me.canon(g, t, true)?;
            me.canon_inst_core(g, e, t, ty)
        })
    }

    /// `canonInstProp`: `e` is `nestedProof prop h`.
    fn canon_inst_prop(&mut self, g: &mut Grind, f: Expr, prop: Expr, h: Expr, e: Expr, ty: bool) -> R<Expr> {
        self.canon_caching(g, e, ty, |me, g| {
            let prop2 = me.canon(g, prop, ty)?;
            if ty {
                return me.canon_inst_core(g, h, prop2, ty);
            }
            let h2 = me.gr_synth(g, prop2)?.unwrap_or(h);
            Ok(if prop == prop2 && h == h2 { e } else { me.m.st().apps(f, &[prop2, h2]) })
        })
    }

    /// `canonInstDec'`: `e` is `nestedDecidable prop inst`.
    fn canon_inst_dec(&mut self, g: &mut Grind, f: Expr, prop: Expr, inst: Expr, e: Expr, ty: bool) -> R<Expr> {
        let prop2 = self.canon(g, prop, ty)?;
        let t = self.mk_const_app("Decidable", &[], &[prop2]);
        if ty {
            return self.canon_inst_core(g, inst, t, ty);
        }
        let inst2 = self.gr_synth(g, t)?.unwrap_or(inst);
        let inst2 = self.canon_check_inst(g, inst, inst2)?;
        Ok(if prop == prop2 && inst == inst2 { e } else { self.m.st().apps(f, &[prop2, inst2]) })
    }

    /// `canonInstDecCore`, and `canonAppDefault`'s case of an instance.
    fn canon_inst_arg(&mut self, g: &mut Grind, e: Expr, ty: bool, proofs: bool) -> R<Expr> {
        let (f, a) = self.m.st_ref().app_args(e);
        if a.len() == 2 {
            if self.m.st_ref().is_const_of(f, g.n.nested_decidable) {
                return self.canon_caching(g, e, ty, |me, g| me.canon_inst_dec(g, f, a[0], a[1], e, ty));
            }
            if proofs && self.m.st_ref().is_const_of(f, g.n.nested_proof) {
                return self.canon_inst_prop(g, f, a[0], a[1], e, ty);
            }
        }
        self.canon_inst(g, e, ty)
    }

    // Applications.

    /// `shouldCanon`.
    pub(super) fn canon_should(&mut self, infos: &FunInfo, i: usize, arg: Expr) -> R<Should> {
        if let Some(p) = infos.get(i) {
            if p.is_inst {
                return Ok(Should::Inst);
            }
            if p.is_prop {
                return Ok(Should::Visit);
            }
            if p.bi == BI::Implicit {
                return Ok(if self.is_type_former(arg)? { Should::Type } else { Should::Implicit });
            }
        }
        if self.m.is_prop(arg)? {
            return Ok(Should::Visit);
        }
        Ok(if self.is_type_former(arg)? { Should::Type } else { Should::Visit })
    }

    /// `isSupport`.
    pub(super) fn canon_is_support(&mut self, infos: &FunInfo, i: usize, arg: Expr) -> R<bool> {
        Ok(self.canon_should(infos, i, arg)? != Should::Visit)
    }

    /// `normOfNatArgs?`.
    fn canon_of_nat_args(&mut self, g: &Grind, args: &[Expr]) -> R<Option<Vec<Expr>>> {
        if args.len() != 3 {
            return Ok(None);
        }
        let mut a = args.to_vec();
        let mut modified = false;
        if self.m.st_ref().head_const(a[1]) == Some(g.n.of_nat)
            && let Some(v) = self.nat_value(a[1])?
        {
            a[1] = self.m.st().nat_lit(v);
            modified = true;
        }
        for (inst, ty) in [(g.n.inst_of_nat_nat, g.n.nat), (g.n.inst_of_nat_int, g.n.int)] {
            if self.gr_args(a[2], inst, 1).is_some() && !self.m.st_ref().is_const_of(a[0], ty) {
                a[0] = self.m.st().cnst(ty, &[]);
                return Ok(Some(a));
            }
        }
        Ok(modified.then_some(a))
    }

    fn canon_app_default(&mut self, g: &mut Grind, e: Expr, ty: bool) -> R<Expr> {
        let (f, args) = self.m.st_ref().app_args(e);
        if args.len() == 2 {
            if self.m.st_ref().is_const_of(f, g.n.nested_proof) {
                let prop = self.canon(g, args[0], ty)?;
                return Ok(if prop == args[0] { e } else { self.m.st().apps(f, &[prop, args[1]]) });
            }
            if self.m.st_ref().is_const_of(f, g.n.nested_decidable) {
                return self.canon_inst_dec(g, f, args[0], args[1], e, ty);
            }
        }
        let mut args = args.to_vec();
        let mut modified = false;
        if self.m.st_ref().is_const_of(f, g.n.of_nat)
            && let Some(a) = self.canon_of_nat_args(g, &args)?
        {
            args = a;
            modified = true;
        }
        let f2 = self.canon(g, f, ty)?;
        modified |= f2 != f;
        let infos = self.m.fun_info(f2, args.len())?;
        for i in 0..args.len() {
            let a = args[i];
            let a2 = match self.canon_should(&infos, i, a)? {
                Should::Type => self.canon(g, a, true)?,
                Should::Implicit | Should::Visit => self.canon(g, a, ty)?,
                Should::Inst => self.canon_inst_arg(g, a, ty, true)?,
            };
            if a2 != a {
                args[i] = a2;
                modified = true;
            }
        }
        Ok(if modified { self.m.st().apps(f2, &args) } else { e })
    }

    fn canon_app(&mut self, g: &mut Grind, e: Expr, ty: bool) -> R<Expr> {
        let (f, a) = self.m.st_ref().app_args(e);
        let c = self.m.st_ref().const_name(f);
        if c == Some(g.n.ite) && a.len() == 5 {
            let p = self.canon(g, a[1], ty)?;
            if self.canon_known(g, p, true) {
                return self.canon(g, a[3], ty);
            }
            if self.canon_known(g, p, false) {
                return self.canon(g, a[4], ty);
            }
            let alpha = self.canon_inside(g, a[0], ty)?;
            let inst = self.canon_inst_arg(g, a[2], ty, false)?;
            let x = self.canon(g, a[3], ty)?;
            let y = self.canon(g, a[4], ty)?;
            return Ok(self.m.st().apps(f, &[alpha, p, inst, x, y]));
        }
        if c == Some(g.n.cond) && a.len() == 4 {
            let b = self.canon(g, a[1], ty)?;
            if self.m.st_ref().is_const_of(b, g.sym.ns.bool_true) {
                return self.canon(g, a[2], ty);
            }
            if self.m.st_ref().is_const_of(b, g.sym.ns.bool_false) {
                return self.canon(g, a[3], ty);
            }
            let alpha = self.canon_inside(g, a[0], ty)?;
            let x = self.canon(g, a[2], ty)?;
            let y = self.canon(g, a[3], ty)?;
            return Ok(self.m.st().apps(f, &[alpha, b, x, y]));
        }
        if ty && matches!(self.m.st_ref().get(f), E::Lam(..)) {
            let e = self.m.st().head_beta(e);
            return self.canon(g, e, ty);
        }
        if c.is_some_and(|c| self.m.info().matchers.contains_key(&c)) {
            if let Matcher::Reduced(r) = self.m.reduce_matcher(e)? {
                return self.canon(g, r, ty);
            }
            let e = self.canon_app_default(g, e, ty)?;
            return match self.m.reduce_matcher(e)? {
                Matcher::Reduced(r) => self.canon(g, r, ty),
                _ => Ok(e),
            };
        }
        let e = self.canon_app_default(g, e, ty)?;
        self.canon_post(g, e, ty)
    }

    /// `isTrueCond` and `isFalseCond`.
    fn canon_known(&self, g: &Grind, e: Expr, value: bool) -> bool {
        let st = self.m.st_ref();
        let ns = &g.sym.ns;
        if st.is_const_of(e, if value { ns.true_ } else { ns.false_ }) {
            return true;
        }
        let Some(a) = self.gr_args(e, self.m.k().eq, 3) else { return false };
        st.is_const_of(a[1], if value { ns.bool_true } else { ns.bool_false }) && st.is_const_of(a[2], ns.bool_true)
    }

    /// `postReduce`.
    fn canon_post(&mut self, g: &mut Grind, e: Expr, ty: bool) -> R<Expr> {
        let (f, a) = self.m.st_ref().app_args(e);
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(e) };
        let n = g.n;
        let arith = c == n.nat_succ && a.len() == 1
            || [n.hadd, n.hmul, n.hsub, n.hdiv, n.hmod].contains(&c) && a.len() == 6 && self.m.st_ref().is_const_of(a[0], n.nat);
        if arith {
            if let Some(v) = self.gr_eval_nat(g, e) {
                return Ok(self.sym_mk_nat_lit(v));
            }
            return Ok(match self.gr_is_offset(g, e) {
                Some((x, k)) if !k.is_zero() => {
                    let k = self.sym_mk_nat_lit(k);
                    self.sym_mk_nat_add(x, k)
                }
                Some((x, _)) => x,
                None => e,
            });
        }
        if [n.bitvec_of_nat, n.bitvec_of_nat_lt, n.fin_of_nat, n.of_nat, n.char_of_nat].contains(&c) {
            return match self.canon_num_lit(g, e)? {
                Some(r) => self.canon(g, r, ty),
                None => Ok(e),
            };
        }
        // `reduceProjFn?`.
        if self.m.info().projections.get(&c).is_some_and(|p| !p.from_class)
            && let Some(u) = self.m.unfold_definition(e)?
        {
            let (f, a) = self.m.st_ref().app_args(u);
            if let Some(r) = self.gr_reduce_proj(f)? {
                return Ok(self.m.st().apps(r, &a));
            }
        }
        Ok(e)
    }

    /// `normNumLit?`.
    fn canon_num_lit(&mut self, g: &Grind, e: Expr) -> R<Option<Expr>> {
        let n = g.n;
        let (f, a) = self.m.st_ref().app_args(e);
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(None) };
        let bv = |me: &mut Self| -> R<Option<Expr>> {
            let Some((w, v)) = me.bitvec_value(e)? else { return Ok(None) };
            let w = me.mk_nat_lit_expr(w);
            let t = me.mk_const_app("BitVec", &[], &[w]);
            me.gr_numeral(t, v).map(Some)
        };
        if c == n.bitvec_of_nat && a.len() == 2 {
            if let Some(r) = bv(self)? {
                return Ok(Some(r));
            }
            let Some(v) = self.nat_value(a[1])? else { return Ok(None) };
            let t = self.mk_const_app("BitVec", &[], &[a[0]]);
            return self.gr_numeral(t, v).map(Some);
        }
        if c == n.bitvec_of_nat_lt && a.len() == 3 {
            return bv(self);
        }
        if c == n.fin_of_nat && a.len() == 3 {
            let (Some(m), Some(v)) = (self.nat_value(a[0])?, self.nat_value(a[2])?) else { return Ok(None) };
            if m == 0 {
                return Ok(None);
            }
            let me = self.mk_nat_lit_expr(m);
            let t = self.mk_const_app("Fin", &[], &[me]);
            return self.gr_numeral(t, v % m).map(Some);
        }
        if c == n.of_nat && a.len() == 3 {
            let Some(m) = self.gr_lit_modulus(g, a[0])? else { return Ok(None) };
            let Some(v) = self.nat_value(a[1])? else { return Ok(None) };
            if m == 0 || (v as u128) < m {
                return Ok(None);
            }
            return self.gr_numeral(a[0], (v as u128 % m) as u64).map(Some);
        }
        if c == n.char_of_nat && a.len() == 1 {
            if matches!(self.m.st_ref().get(a[0]), E::Nat(_)) {
                return Ok(None);
            }
            let Some(v) = self.nat_value(a[0])? else { return Ok(None) };
            let v = if v < 0x11_0000 && char::from_u32(v as u32).is_some() { v } else { 0 };
            let raw = self.m.st().nat_lit(v);
            return Ok(Some(self.mk_const_app("Char.ofNat", &[], &[raw])));
        }
        Ok(None)
    }

    /// `getLitValueModulus?`, a modulus past `2^127` as the largest number: no literal of this port reaches it.
    pub(super) fn gr_lit_modulus(&mut self, g: &Grind, t: Expr) -> R<Option<u128>> {
        let pow = |w: u64| if w >= 127 { u128::MAX } else { 1u128 << w };
        if let Some(a) = self.gr_args(t, g.n.fin, 1) {
            return Ok(self.nat_value(a[0])?.map(|n| n as u128));
        }
        if let Some(a) = self.gr_args(t, g.n.bitvec, 1) {
            return Ok(self.nat_value(a[0])?.map(pow));
        }
        let Some(c) = self.m.st_ref().const_name(t) else { return Ok(None) };
        let names = &self.m.st_ref().names;
        Ok(match names.display(c).to_string().as_str() {
            "UInt8" | "Int8" => Some(pow(8)),
            "UInt16" | "Int16" => Some(pow(16)),
            "UInt32" | "Int32" => Some(pow(32)),
            "UInt64" | "Int64" => Some(pow(64)),
            _ => None,
        })
    }

    // Ground arithmetic.

    /// `e` as `op _ _ _ inst a b` with `inst` `wrap _ base` for one of `insts` (`Structural.isInstHAddNat` and the
    /// like).
    fn gr_bin(&self, e: Expr, op: crate::name::Name, wrap: &str, base: &str) -> Option<(Expr, Expr)> {
        let a = self.gr_args(e, op, 6)?;
        let st = self.m.st_ref();
        let (w, wa) = st.app_args(a[3]);
        let named = |x: Expr, s: &str| st.const_name(x).is_some_and(|c| st.names.display(c).to_string() == s);
        (named(w, wrap) && wa.last().is_some_and(|&b| named(st.app_fn(b), base))).then(|| (a[4], a[5]))
    }

    /// Whether `inst` is `instHPow _ _ (instPowNat (base …))`.
    fn gr_pow_inst(&self, inst: Expr, base: &str) -> bool {
        let st = self.m.st_ref();
        let named = |x: Expr, s: &str| st.const_name(st.app_fn(x)).is_some_and(|c| st.names.display(c).to_string() == s);
        let last = |x: Expr| st.app_args(x).1.last().copied();
        named(inst, "instHPow")
            && last(inst).is_some_and(|p| named(p, "instPowNat") && last(p).is_some_and(|b| named(b, base)))
    }

    /// `evalNat?`.
    pub(super) fn gr_eval_nat(&mut self, g: &Grind, e: Expr) -> Option<BigUint> {
        let n = g.n;
        let (f, a) = self.m.st_ref().app_args(e);
        let c = self.m.st_ref().const_name(f)?;
        match a.len() {
            0 if c == n.nat_zero => Some(BigUint::zero()),
            1 if c == n.nat_succ => Some(self.gr_eval_nat(g, a[0])? + 1u32),
            1 if c == n.int_to_nat => {
                let v = self.gr_eval_int(g, a[0])?;
                Some(v.to_biguint().unwrap_or_default())
            }
            1 if c == n.int_nat_abs => Some(self.gr_eval_int(g, a[0])?.magnitude().clone()),
            3 if c == n.of_nat => self.sym_nat_value(&g.sym, e),
            6 => {
                if c == n.hpow {
                    if !self.gr_pow_inst(a[3], "instNatPowNat") {
                        return None;
                    }
                    let k = self.gr_eval_nat(g, a[5])?;
                    let k = k.to_u32().filter(|&k| k <= g.cfg.exp)?;
                    return Some(self.gr_eval_nat(g, a[4])?.pow(k));
                }
                for (op, wrap, base, i) in [
                    (n.hadd, "instHAdd", "instAddNat", 0),
                    (n.hmul, "instHMul", "instMulNat", 1),
                    (n.hsub, "instHSub", "instSubNat", 2),
                    (n.hdiv, "instHDiv", "Nat.instDiv", 3),
                    (n.hmod, "instHMod", "Nat.instMod", 4),
                ] {
                    if c == op {
                        let (x, y) = self.gr_bin(e, op, wrap, base)?;
                        let (x, y) = (self.gr_eval_nat(g, x)?, self.gr_eval_nat(g, y)?);
                        return Some(match i {
                            0 => x + y,
                            1 => x * y,
                            2 => if x >= y { x - y } else { BigUint::zero() },
                            3 => if y.is_zero() { y } else { x / y },
                            _ => if y.is_zero() { x } else { x % y },
                        });
                    }
                }
                None
            }
            _ => None,
        }
    }

    /// `evalInt?`.
    pub(super) fn gr_eval_int(&mut self, g: &Grind, e: Expr) -> Option<BigInt> {
        let n = g.n;
        let (f, a) = self.m.st_ref().app_args(e);
        let c = self.m.st_ref().const_name(f)?;
        match a.len() {
            3 if c == n.neg => {
                if !self.m.st_ref().is_const_of(a[1], n.int_neg_nat) {
                    return None;
                }
                Some(-self.gr_eval_int(g, a[2])?)
            }
            3 if c == n.of_nat => self.sym_int_value(&g.sym, e),
            3 if c == n.nat_cast || c == n.nat_cast2 => {
                if !self.m.st_ref().is_const_of(a[1], n.inst_nat_cast_int) {
                    return None;
                }
                self.gr_eval_nat(g, a[2]).map(BigInt::from)
            }
            6 => {
                if c == n.hpow {
                    if !self.gr_pow_inst(a[3], "Int.instNatPow") {
                        return None;
                    }
                    let k = self.gr_eval_nat(g, a[5])?;
                    let k = k.to_u32().filter(|&k| k <= g.cfg.exp)?;
                    return Some(self.gr_eval_int(g, a[4])?.pow(k));
                }
                for (op, wrap, base, i) in [
                    (n.hadd, "instHAdd", "Int.instAdd", 0),
                    (n.hmul, "instHMul", "Int.instMul", 1),
                    (n.hsub, "instHSub", "Int.instSub", 2),
                    (n.hdiv, "instHDiv", "Int.instDiv", 3),
                    (n.hmod, "instHMod", "Int.instMod", 4),
                ] {
                    if c == op {
                        let (x, y) = self.gr_bin(e, op, wrap, base)?;
                        let (x, y) = (self.gr_eval_int(g, x)?, self.gr_eval_int(g, y)?);
                        return Some(match i {
                            0 => x + y,
                            1 => x * y,
                            2 => x - y,
                            3 => int_div(&x, &y),
                            _ => int_mod(&x, &y),
                        });
                    }
                }
                None
            }
            _ => None,
        }
    }

    /// `isOffset?`.
    pub(super) fn gr_is_offset(&mut self, g: &Grind, e: Expr) -> Option<(Expr, BigUint)> {
        if let Some(a) = self.gr_args(e, g.n.nat_succ, 1) {
            let (s, k) = self.gr_is_offset(g, a[0]).unwrap_or((a[0], BigUint::zero()));
            return Some((s, k + 1u32));
        }
        let (a, b) = self.gr_bin(e, g.n.hadd, "instHAdd", "instAddNat")?;
        let v = self.gr_eval_nat(g, b)?;
        let (s, k) = self.gr_is_offset(g, a).unwrap_or((a, BigUint::zero()));
        Some((s, k + v))
    }
}

/// Lean's `Int` division (`Int.ediv`) and remainder (`Int.emod`): the remainder is never negative.
pub(super) fn int_div(a: &BigInt, b: &BigInt) -> BigInt {
    if b.is_zero() {
        return BigInt::zero();
    }
    let r = int_mod(a, b);
    (a - r) / b
}

pub(super) fn int_mod(a: &BigInt, b: &BigInt) -> BigInt {
    if b.is_zero() {
        return a.clone();
    }
    let m = b.abs();
    let r = a % &m;
    if r.sign() == Sign::Minus { r + m } else { r }
}
