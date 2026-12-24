//! The simprocs of `grind`'s normalizer (Lean's `Grind/SimpUtil.lean`, `ForallProp.lean`, `ForallAnd.lean`,
//! `MatchDiscrOnly.lean`, `Arith/Simproc.lean`, `Arith/FieldNormNum.lean`).
#![forbid(unsafe_code)]
use super::names::GNames;
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::norm_num::result::Rat;
use crate::elab::simp::{SRes, SimpCtx, Step};
use crate::expr::{BI, E, Expr};
use crate::level::{Level, LevelStore};
use crate::meta::{R, Transparency};
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, ToPrimitive};

fn visit(e: Expr, proof: Expr) -> R<Option<Step>> {
    Ok(Some(Step::Visit(SRes::new(e, Some(proof)))))
}

fn done(e: Expr, proof: Expr) -> R<Option<Step>> {
    Ok(Some(Step::Done(SRes::new(e, Some(proof)))))
}

impl<C: Core> Elab<C> {
    fn sg(&mut self, thm: &str, us: &[Level], args: &[Expr]) -> Expr {
        self.mk_const_app(&format!("Lean.Grind.{thm}"), us, args)
    }

    fn mk_not(&mut self, p: Expr) -> Expr {
        self.mk_const_app("Not", &[], &[p])
    }

    fn sg_const(&mut self, n: &str) -> Expr {
        self.mk_const_app(n, &[], &[])
    }

    pub(super) fn const_levels(&self, f: Expr) -> Vec<Level> {
        match self.m.st_ref().get(f) {
            E::Const(_, us) => self.m.st_ref().lv.list_get(us).to_vec(),
            _ => Vec::new(),
        }
    }

    /// `eagerReflBoolTrue`.
    pub(super) fn gr_eager_true(&mut self) -> Expr {
        let one = self.m.st().lv.one();
        let (b, t) = (self.sg_const("Bool"), self.sg_const("Bool.true"));
        let eq = self.mk_const_app("Eq", &[one], &[b, t, t]);
        let rfl = self.mk_const_app("Eq.refl", &[one], &[b, t]);
        self.mk_const_app("eagerReduce", &[LevelStore::ZERO], &[eq, rfl])
    }

    /// The simprocs before the parts, the general ones first; those `dsimp` runs too.
    pub(in crate::elab) fn grind_dsimproc_pre(&mut self, ctx: &SimpCtx, e: Expr) -> R<Option<Step>> {
        let Some(gn) = ctx.grind.clone() else { return Ok(None) };
        let (n, sym) = &*gn;
        let (f, a) = self.m.st_ref().app_args(e);
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(None) };
        // `unfoldReducibleSimproc`.
        if self.sym_is_unfold_reducible_candidate(sym, c)
            && let Some(v) = self.m.unfold_definition(e)?
        {
            return Ok(Some(Step::Visit(SRes::same(v))));
        }
        // `reducePreMatchCond`.
        if c == n.pre_match_cond && a.len() == 1 {
            return Ok(Some(Step::Done(SRes::same(e))));
        }
        self.sg_inst(n, e, f, &a)
    }

    /// `normNatAddInst` and its kin: the instances of arithmetic on `Nat` and `Int` as the solvers know them.
    fn sg_inst(&mut self, n: &GNames, e: Expr, f: Expr, a: &[Expr]) -> R<Option<Step>> {
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(None) };
        let is = |me: &Self, t: Expr, c| me.m.st_ref().is_const_of(t, c);
        let norm = |me: &mut Self, pos: usize, inst: Expr| -> R<Option<Step>> {
            if a[pos] == inst || !me.at_transparency(Transparency::Instances, |me| me.m.is_def_eq(inst, a[pos]))? {
                return Ok(None);
            }
            let mut a = a.to_vec();
            a[pos] = inst;
            let e = me.m.st().apps(f, &a);
            Ok(Some(Step::Visit(SRes::same(e))))
        };
        let zero = LevelStore::ZERO;
        if a.len() >= 6 {
            let (nat, int) = (is(self, a[2], n.nat), is(self, a[2], n.int));
            if !nat && !int {
                return Ok(None);
            }
            let ty = a[2];
            if c == n.hpow {
                if !is(self, a[1], n.nat) || a[0] != ty {
                    return Ok(None);
                }
                let i = self.sg_const(if nat { "instNatPowNat" } else { "Int.instNatPow" });
                let i = self.mk_const_app("instPowNat", &[zero], &[ty, i]);
                let i = self.mk_const_app("instHPow", &[zero, zero], &[ty, a[1], i]);
                return norm(self, 3, i);
            }
            if a[0] != ty || a[1] != ty {
                return Ok(None);
            }
            // The ones for `%` compare with an instance of another class, which never applies.
            for (op, wrap, on_nat, on_int) in [
                (n.hadd, "instHAdd", "instAddNat", "Int.instAdd"),
                (n.hmul, "instHMul", "instMulNat", "Int.instMul"),
                (n.hsub, "instHSub", "instSubNat", "Int.instSub"),
                (n.hdiv, "instHDiv", "Nat.instDiv", "Int.instDiv"),
            ] {
                if c == op {
                    let i = self.sg_const(if nat { on_nat } else { on_int });
                    let i = self.mk_const_app(wrap, &[zero], &[ty, i]);
                    return norm(self, 3, i);
                }
            }
            return Ok(None);
        }
        if a.len() != 3 {
            return Ok(None);
        }
        if c == n.neg && is(self, a[0], n.int) {
            let i = self.sg_const("Int.instNegInt");
            return norm(self, 1, i);
        }
        if c == n.of_nat {
            let (nat, int) = (is(self, a[0], n.nat), is(self, a[0], n.int));
            if !nat && !int || !matches!(self.m.st_ref().get(a[1]), E::Nat(_) | E::BigNat(_)) {
                return Ok(None);
            }
            let normal = self.gr_args(a[2], if nat { n.inst_of_nat_nat } else { n.inst_of_nat_int }, 1).is_some_and(|i| i[0] == a[1]);
            if normal {
                return Ok(Some(Step::Done(SRes::same(e))));
            }
            let i = self.mk_const_app(if nat { "instOfNatNat" } else { "instOfNat" }, &[], &[a[1]]);
            let e = self.m.st().apps(f, &[a[0], a[1], i]);
            return Ok(Some(Step::Done(SRes::same(e))));
        }
        Ok(None)
    }

    /// The simprocs before the parts.
    pub(in crate::elab) fn grind_simproc_pre(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Option<Step>> {
        let Some(gn) = ctx.grind.clone() else { return Ok(None) };
        let n = &gn.0;
        if let Some(s) = self.grind_dsimproc_pre(ctx, e)? {
            return Ok(Some(s));
        }
        let (f, a) = self.m.st_ref().app_args(e);
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(None) };
        match a.len() {
            1 if c == n.not => self.sg_push_not(n, a[0]),
            2 if c == n.simp_match_discrs_only => {
                // `reduceSimpMatchDiscrsOnly`.
                let head = self.m.st_ref().head_const(a[1]);
                if let Some(mi) = head.and_then(|c| self.m.info().matchers.get(&c).map(|m| m.to_owned()))
                    && let Some(r) = self.simp_match_discrs(ctx, &mi, a[1])?
                {
                    let expr = self.mk_app_m("Lean.Grind.simpMatchDiscrsOnly", &[r.expr])?;
                    return Ok(Some(Step::Done(SRes { expr, ..r })));
                }
                Ok(Some(Step::Done(SRes::same(e))))
            }
            3 if c == n.nat_cast => {
                // `normNatCastNum`, then `normNatCastInst`.
                if let Some(k) = self.nat_value(a[2])? {
                    let us = self.const_levels(f);
                    let t = self.sg("Semiring", &us, &[a[0]]);
                    if let Some(i) = self.gr_synth_meta(t)? {
                        let r = self.gr_numeral(a[0], k)?;
                        let h = self.sg("Semiring.natCast_eq_ofNat", &us, &[a[0], i, a[2]]);
                        return done(r, h);
                    }
                }
                let inst = self.sg_const("instNatCastInt");
                if self.m.st_ref().is_const_of(a[0], n.int)
                    && a[1] != inst
                    && self.at_transparency(Transparency::Instances, |me| me.m.is_def_eq(inst, a[1]))?
                {
                    let e = self.m.st().apps(f, &[a[0], inst, a[2]]);
                    return Ok(Some(Step::Visit(SRes::same(e))));
                }
                Ok(None)
            }
            3 if c == n.int_cast => {
                // `normIntCastNum`.
                let Some(k) = self.int_value(a[2])? else { return Ok(None) };
                let us = self.const_levels(f);
                let t = self.sg("Ring", &us, &[a[0]]);
                let Some(i) = self.gr_synth_meta(t)? else { return Ok(None) };
                let Ok(abs) = u64::try_from(k.unsigned_abs()) else { return Ok(None) };
                let r = self.gr_numeral(a[0], abs)?;
                let eager = self.gr_eager_true();
                if k >= 0 {
                    let h = self.sg("Ring.intCast_eq_ofNat_of_nonneg", &us, &[a[0], i, a[2], eager]);
                    return done(r, h);
                }
                let t = self.mk_const_app("Neg", &us, &[a[0]]);
                let Some(neg) = self.gr_synth_meta(t)? else { return Ok(None) };
                let r = self.mk_const_app("Neg.neg", &us, &[a[0], neg, r]);
                let h = self.sg("Ring.intCast_eq_ofNat_of_nonpos", &us, &[a[0], i, a[2], eager]);
                done(r, h)
            }
            3 if c == n.inv => {
                // `normFieldInv`.
                if self.sg_not_field(a[0]) || self.gr_args(a[2], n.nat_cast, 3).is_some() || self.gr_args(a[2], n.of_nat, 3).is_some() {
                    return Ok(None);
                }
                match self.gr_norm_field(n, e, a[0])? {
                    Some((r, h)) => done(r, h),
                    None => Ok(None),
                }
            }
            6 if c == n.hpow => {
                // `normPowRatInt`.
                if self.m.st_ref().is_const_of(a[0], n.rat)
                    && self.m.st_ref().is_const_of(a[1], n.int)
                    && self.int_value(a[5])?.is_some_and(|v| v >= 0)
                    && self.m.st_ref().head_const(a[4]).is_some_and(|c| c == n.of_nat || c == n.neg || c == n.hdiv)
                {
                    return Err(crate::elab::lean_meta::unsupported("grind: a power of a rational literal"));
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    /// The simprocs after the parts.
    pub(in crate::elab) fn grind_simproc_post(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Option<Step>> {
        let Some(gn) = ctx.grind.clone() else { return Ok(None) };
        let n = &gn.0;
        if matches!(self.m.st_ref().get(e), E::Pi(..)) {
            return self.sg_forall(n, e);
        }
        let (f, a) = self.m.st_ref().app_args(e);
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(None) };
        match a.len() {
            2 if c == n.or => self.sg_or(n, a[0], a[1]),
            2 if c == n.exists => self.sg_exists(n, f, a[0], a[1]),
            3 if c == self.m.k().eq => {
                if let Some(s) = self.sg_ctor_eq(e, a[1], a[2])? {
                    return Ok(Some(s));
                }
                self.sg_eq(ctx, n, f, a[0], a[1], a[2])
            }
            5 if c == n.dite => {
                // `simpDIte`.
                let (E::Lam(_, _, _, x), E::Lam(_, _, _, y)) = (self.m.st_ref().get(a[3]), self.m.st_ref().get(a[4])) else { return Ok(None) };
                if self.has_loose(x) || self.has_loose(y) {
                    return Ok(None);
                }
                let us = self.const_levels(f);
                let r = self.mk_const_app("ite", &us, &[a[0], a[1], a[2], x, y]);
                let h = self.mk_const_app("dite_eq_ite", &us, &[a[1], a[0], x, y, a[2]]);
                visit(r, h)
            }
            6 if c == n.hpow => {
                // `expandPow01`.
                if !self.m.st_ref().is_const_of(a[1], n.nat) {
                    return Ok(None);
                }
                let Some(k @ (0 | 1)) = self.nat_value(a[5])? else { return Ok(None) };
                if !self.m.is_def_eq(a[0], a[2])? {
                    return Ok(None);
                }
                let u = self.m.get_level(a[0])?;
                let Some(u) = self.m.dec_level(u) else { return Ok(None) };
                let t = self.sg("Semiring", &[u], &[a[0]]);
                let Some(i) = self.gr_synth_meta(t)? else { return Ok(None) };
                if k == 0 {
                    let h = self.sg("Semiring.pow_zero", &[u], &[a[0], i, a[4]]);
                    let r = self.gr_numeral(a[0], 1)?;
                    return done(r, h);
                }
                let h = self.sg("Semiring.pow_one", &[u], &[a[0], i, a[4]]);
                done(a[4], h)
            }
            6 if c == n.hdiv => {
                // `expandDiv`.
                if self.sg_not_field(a[0]) || !self.m.is_def_eq(a[0], a[1])? || !self.m.is_def_eq(a[0], a[2])? {
                    return Ok(None);
                }
                let us = self.const_levels(f);
                let (u, t) = (us[0], a[0]);
                let c = self.sg("Field", &[u], &[t]);
                let Some(field) = self.gr_synth_meta(c)? else { return Ok(None) };
                let c = self.mk_const_app("HMul", &us, &[t, t, t]);
                let Some(mul) = self.gr_synth_meta(c)? else { return Ok(None) };
                let c = self.mk_const_app("Inv", &[u], &[t]);
                let Some(inv) = self.gr_synth_meta(c)? else { return Ok(None) };
                let b = self.mk_const_app("Inv.inv", &[u], &[t, inv, a[5]]);
                let r = self.mk_const_app("HMul.hMul", &us, &[t, t, t, mul, a[4], b]);
                let h = self.sg("Field.div_eq_mul_inv", &[u], &[t, field, a[4], a[5]]);
                visit(r, h)
            }
            _ => Ok(None),
        }
    }

    // `synthInstanceMeta?`.

    /// The instance `Sym` knows for a class of `Nat` or `Int` without a search (`getBuiltinInstance?`).
    fn gr_builtin_inst(&mut self, ty: Expr) -> Option<Expr> {
        let (f, a) = self.m.st_ref().app_args(ty);
        let c = self.m.st_ref().const_name(f)?;
        if !matches!(a.len(), 1..=3) {
            return None;
        }
        let (nat, int) = (self.m.k().nat, self.m.n("Int"));
        let st = self.m.st_ref();
        let last = a[a.len() - 1];
        let on_int = st.is_const_of(last, int) || a.len() == 2 && st.is_const_of(a[0], int);
        if !on_int && !st.is_const_of(last, nat) {
            return None;
        }
        let ok = |i: usize, int_here: bool| st.is_const_of(a[i], if int_here { int } else { nat });
        let class = st.names.display(c).to_string();
        let pow = matches!(class.as_str(), "HPow" | "Pow");
        if !ok(0, on_int) || a.len() == 3 && !ok(1, on_int && !pow) || a.len() == 2 && !ok(1, false) {
            return None;
        }
        // Its levels are all zero.
        let E::Const(_, us) = st.get(f) else { return None };
        if st.lv.list_get(us).iter().any(|&u| u != LevelStore::ZERO) {
            return None;
        }
        let base = |op: &str| -> Option<&'static str> {
            Some(match (op, on_int) {
                ("Add", false) => "instAddNat",
                ("Sub", false) => "instSubNat",
                ("Mul", false) => "instMulNat",
                ("Div", false) => "Nat.instDiv",
                ("Mod", false) => "Nat.instMod",
                ("NatPow", false) => "instNatPowNat",
                ("LT", false) => "instLTNat",
                ("LE", false) => "instLENat",
                ("Add", true) => "Int.instAdd",
                ("Sub", true) => "Int.instSub",
                ("Mul", true) => "Int.instMul",
                ("Div", true) => "Int.instDiv",
                ("Mod", true) => "Int.instMod",
                ("NatPow", true) => "Int.instNatPow",
                ("Neg", true) => "Int.instNegInt",
                ("LT", true) => "Int.instLTInt",
                ("LE", true) => "Int.instLEInt",
                _ => return None,
            })
        };
        let zero = LevelStore::ZERO;
        match (class.as_str(), a.len()) {
            ("HPow", 3) | ("Pow", 2) => {
                let i = self.sg_const(if on_int { "Int.instNatPow" } else { "instNatPowNat" });
                let i = self.mk_const_app("instPowNat", &[zero], &[a[0], i]);
                Some(if a.len() == 2 { i } else { self.mk_const_app("instHPow", &[zero, zero], &[a[0], a[1], i]) })
            }
            ("HAdd" | "HSub" | "HMul" | "HDiv" | "HMod", 3) => {
                let op = &class[1..];
                let i = base(op)?;
                let i = self.sg_const(i);
                Some(self.mk_const_app(&format!("instH{op}"), &[zero], &[a[0], i]))
            }
            (op, 1) => {
                let i = base(op)?;
                Some(self.sg_const(i))
            }
            _ => None,
        }
    }

    /// `synthInstanceMeta?`: a problem that waits for a metavariable has no answer.
    pub(super) fn gr_synth_meta(&mut self, ty: Expr) -> R<Option<Expr>> {
        if let Some(i) = self.gr_builtin_inst(ty) {
            return Ok(Some(i));
        }
        match self.m.synth_instance(ty) {
            Err(ex) if ex.is_stuck() => Ok(None),
            r => r,
        }
    }

    // The rules of propositions.

    /// `reduceCtorEqCheap`.
    fn sg_ctor_eq(&mut self, e: Expr, l: Expr, r: Expr) -> R<Option<Step>> {
        let Some((c, _)) = self.constructor_app(l)? else { return Ok(None) };
        let Some((d, _)) = self.constructor_app(r)? else { return Ok(None) };
        if c == d {
            return Ok(None);
        }
        let saved = self.m.lctx();
        let h = self.m.n("h");
        let h = self.m.push_local(h, e, None, BI::Default, false);
        let f = self.sg_const("False");
        let p = self.at_transparency(Transparency::Default, |me| {
            let p = me.mk_no_confusion(f, h)?;
            me.m.mk_lambda(&[h], p)
        });
        self.m.set_lctx(saved);
        let p = self.mk_const_app("eq_false'", &[], &[e, p?]);
        done(f, p)
    }

    /// `simpEq`.
    fn sg_eq(&mut self, ctx: &mut SimpCtx, n: &GNames, f: Expr, t: Expr, l: Expr, r: Expr) -> R<Option<Step>> {
        if self.m.st_ref().is_const_of(t, n.bool_) {
            let (tt, ff) = (self.m.n("Bool.true"), self.m.n("Bool.false"));
            let Some(rc) = self.m.st_ref().head_const(r) else { return Ok(None) };
            if rc == tt || rc == ff {
                return Ok(None);
            }
            let Some(lc) = self.m.st_ref().head_const(l) else { return Ok(None) };
            if lc == tt || lc == ff {
                let e = self.m.st().apps(f, &[t, r, l]);
                let h = self.sg("flip_bool_eq", &[], &[l, r]);
                return visit(e, h);
            }
            let target = |c| c == n.band || c == n.bor || c == n.bnot || c == n.beq || c == n.decide;
            if target(lc) || target(rc) {
                let tt = self.sg_const("Bool.true");
                let a = self.m.st().apps(f, &[t, l, tt]);
                let b = self.m.st().apps(f, &[t, r, tt]);
                let e = self.mk_prop_eq(a, b);
                let h = self.sg("bool_eq_to_prop", &[], &[l, r]);
                return visit(e, h);
            }
            return Ok(None);
        }
        if self.eqv(ctx, l, r) {
            let us = self.const_levels(f);
            let e = self.sg_const("True");
            let h = self.mk_const_app("eq_self", &us, &[t, l]);
            return done(e, h);
        }
        if self.m.st_ref().is_const_of(r, n.true_) {
            let h = self.sg("eq_true_eq", &[], &[l]);
            return done(l, h);
        }
        if self.m.st_ref().is_const_of(r, n.false_) {
            let e = self.mk_not(l);
            let h = self.sg("eq_false_eq", &[], &[l]);
            return visit(e, h);
        }
        Ok(None)
    }

    /// `a = b` between propositions.
    fn mk_prop_eq(&mut self, a: Expr, b: Expr) -> Expr {
        let one = self.m.st().lv.one();
        let prop = self.m.st().sort(LevelStore::ZERO);
        self.mk_const_app("Eq", &[one], &[prop, a, b])
    }

    /// `pushNot`.
    fn sg_push_not(&mut self, n: &GNames, p: Expr) -> R<Option<Step>> {
        if let E::Pi(x, bi, a, b) = self.m.st_ref().get(p) {
            if !self.has_loose(b) && self.m.is_prop(a)? {
                let nb = self.mk_not(b);
                let e = self.mk_const_app("And", &[], &[a, nb]);
                let h = self.sg("not_implies", &[], &[a, b]);
                return visit(e, h);
            }
            let l = self.m.st().lam(x, bi, a, b);
            let nb = self.mk_not(b);
            let nl = self.m.st().lam(x, bi, a, nb);
            let u = self.m.get_level(a)?;
            let e = self.mk_const_app("Exists", &[u], &[a, nl]);
            let h = self.sg("not_forall", &[u], &[a, l]);
            return visit(e, h);
        }
        let (f, a) = self.m.st_ref().app_args(p);
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(None) };
        match a.len() {
            0 if c == n.true_ => {
                let (e, h) = (self.sg_const("False"), self.sg("not_true", &[], &[]));
                visit(e, h)
            }
            0 if c == n.false_ => {
                let (e, h) = (self.sg_const("True"), self.sg("not_false", &[], &[]));
                visit(e, h)
            }
            1 if c == n.not => {
                let h = self.sg("not_not", &[], &[a[0]]);
                visit(a[0], h)
            }
            2 if c == n.and || c == n.or => {
                let (x, y) = (self.mk_not(a[0]), self.mk_not(a[1]));
                let e = self.mk_const_app(if c == n.and { "Or" } else { "And" }, &[], &[x, y]);
                let h = self.sg(if c == n.and { "not_and" } else { "not_or" }, &[], &[a[0], a[1]]);
                visit(e, h)
            }
            2 if c == n.exists => {
                let x = self.m.st().bvar(0);
                let b = self.m.st().app(a[1], x);
                let b = self.mk_not(b);
                let x = self.m.n("a");
                let e = self.m.st().pi(x, BI::Default, a[0], b);
                let u = self.m.get_level(a[0])?;
                let h = self.sg("not_exists", &[u], &[a[0], a[1]]);
                visit(e, h)
            }
            3 if c == self.m.k().eq => {
                if matches!(self.m.st_ref().get(a[0]), E::Sort(u) if u == LevelStore::ZERO) {
                    let y = self.mk_not(a[2]);
                    let e = self.m.st().apps(f, &[a[0], a[1], y]);
                    let h = self.sg("not_eq_prop", &[], &[a[1], a[2]]);
                    return visit(e, h);
                }
                let (tt, ff) = (self.sg_const("Bool.true"), self.sg_const("Bool.false"));
                let (other, thm) = if self.m.st_ref().const_name(a[2]) == self.m.st_ref().const_name(tt) {
                    (ff, "Bool.not_eq_true")
                } else if self.m.st_ref().const_name(a[2]) == self.m.st_ref().const_name(ff) {
                    (tt, "Bool.not_eq_false")
                } else {
                    return Ok(None);
                };
                if self.m.st_ref().const_name(a[2]).is_none() {
                    return Ok(None);
                }
                let e = self.m.st().apps(f, &[a[0], a[1], other]);
                let h = self.mk_const_app(thm, &[], &[a[1]]);
                visit(e, h)
            }
            4 if c == n.le => {
                let int = self.m.st_ref().is_const_of(a[0], n.int);
                if !int && !self.m.st_ref().is_const_of(a[0], n.nat) {
                    return Ok(None);
                }
                let z = LevelStore::ZERO;
                let t = a[0];
                let raw = self.m.st().nat_lit(1);
                let i = self.mk_const_app(if int { "instOfNat" } else { "instOfNatNat" }, &[], &[raw]);
                let one = self.mk_const_app("OfNat.ofNat", &[z], &[t, raw, i]);
                let i = self.sg_const(if int { "Int.instAdd" } else { "instAddNat" });
                let i = self.mk_const_app("instHAdd", &[z], &[t, i]);
                let sum = self.mk_const_app("HAdd.hAdd", &[z, z, z], &[t, t, t, i, a[3], one]);
                let i = self.sg_const(if int { "Int.instLEInt" } else { "instLENat" });
                let e = self.mk_const_app("LE.le", &[z], &[t, i, sum, a[2]]);
                let h = self.mk_const_app(if int { "Int.not_le_eq" } else { "Nat.not_le_eq" }, &[], &[a[2], a[3]]);
                visit(e, h)
            }
            5 if c == n.ite => {
                let (x, y) = (self.mk_not(a[3]), self.mk_not(a[4]));
                let e = self.m.st().apps(f, &[a[0], a[1], a[2], x, y]);
                let h = self.sg("not_ite", &[], &[a[1], a[2], a[3], a[4]]);
                visit(e, h)
            }
            _ => Ok(None),
        }
    }

    /// `simpOr`.
    fn sg_or(&mut self, n: &GNames, p: Expr, q: Expr) -> R<Option<Step>> {
        let is = |me: &Self, e: Expr, c| me.m.st_ref().is_const_of(e, c);
        if is(self, p, n.true_) {
            let h = self.mk_const_app("true_or", &[], &[q]);
            return visit(p, h);
        }
        if is(self, p, n.false_) {
            let h = self.mk_const_app("false_or", &[], &[q]);
            return visit(q, h);
        }
        if let Some(a) = self.gr_args(p, n.or, 2) {
            let r = self.mk_const_app("Or", &[], &[a[1], q]);
            let e = self.mk_const_app("Or", &[], &[a[0], r]);
            let h = self.sg("or_assoc", &[], &[a[0], a[1], q]);
            return visit(e, h);
        }
        if let Some(a) = self.gr_args(q, n.or, 2) {
            let forall = |me: &Self, e: Expr| matches!(me.m.st_ref().get(e), E::Pi(..));
            let (q, r) = (a[0], a[1]);
            if forall(self, p) {
                return Ok(None);
            }
            if forall(self, q) {
                let x = self.mk_const_app("Or", &[], &[p, r]);
                let e = self.mk_const_app("Or", &[], &[q, x]);
                let h = self.sg("or_swap12", &[], &[p, q, r]);
                return visit(e, h);
            }
            if forall(self, r) {
                let x = self.mk_const_app("Or", &[], &[q, p]);
                let e = self.mk_const_app("Or", &[], &[r, x]);
                let h = self.sg("or_swap13", &[], &[p, q, r]);
                return visit(e, h);
            }
            return Ok(None);
        }
        if is(self, q, n.true_) {
            let h = self.mk_const_app("or_true", &[], &[p]);
            return visit(q, h);
        }
        if is(self, q, n.false_) {
            let h = self.mk_const_app("or_false", &[], &[p]);
            return visit(p, h);
        }
        Ok(None)
    }

    /// `isForallOrNot?`.
    fn sg_forall_or_not(&mut self, n: &GNames, e: Expr) -> Option<(crate::name::Name, Expr, Expr)> {
        if let E::Pi(x, _, d, b) = self.m.st_ref().get(e) {
            return Some((x, d, b));
        }
        let a = self.gr_args(e, n.not, 1)?;
        let f = self.sg_const("False");
        Some((self.m.n("a"), a[0], f))
    }

    /// `simpForall`.
    fn sg_forall(&mut self, n: &GNames, e: Expr) -> R<Option<Step>> {
        let E::Pi(x, bi, d, b) = self.m.st_ref().get(e) else { return Ok(None) };
        let (is_true, is_false) = (self.m.st_ref().is_const_of(d, n.true_), self.m.st_ref().is_const_of(d, n.false_));
        let tru = self.sg_const("True");
        if !self.has_loose(b) {
            if is_true {
                if self.m.is_prop(b)? {
                    let h = self.sg("true_imp_eq", &[], &[b]);
                    return done(b, h);
                }
            } else if is_false {
                if self.m.is_prop(b)? {
                    let h = self.sg("false_imp_eq", &[], &[b]);
                    return done(tru, h);
                }
            } else if self.m.st_ref().is_const_of(b, n.true_) {
                let u = self.m.get_level(d)?;
                let h = self.mk_const_app("implies_true", &[u], &[d]);
                return done(tru, h);
            } else if self.m.st_ref().is_const_of(b, n.false_) {
                if self.m.is_prop(d)? {
                    let e = self.mk_not(d);
                    let h = self.sg("imp_false_eq", &[], &[d]);
                    return visit(e, h);
                }
            } else if self.m.is_prop(d)? && self.m.is_def_eq(d, b)? {
                let h = self.sg("imp_self_eq", &[], &[d]);
                return done(tru, h);
            }
        } else if is_true {
            let i = self.sg_const("True.intro");
            let p = self.m.st().instantiate1(b, i);
            if self.m.is_prop(p)? {
                let l = self.m.st().lam(x, bi, d, b);
                let h = self.sg("forall_true", &[], &[l]);
                return done(p, h);
            }
        } else if is_false {
            let l = self.m.st().lam(x, bi, d, b);
            let t = self.m.infer(l)?;
            let prop = self.m.st().sort(LevelStore::ZERO);
            let want = self.m.st().pi(x, bi, d, prop);
            if self.m.is_def_eq(t, want)? {
                let h = self.mk_const_app("forall_false", &[], &[l]);
                return done(tru, h);
            }
        }
        // Lean stops at a binary application whose head is no constant.
        if let (f, a) = self.m.st_ref().app_args(b)
            && a.len() == 2
        {
            let Some(c) = self.m.st_ref().const_name(f) else { return Ok(None) };
            if c == n.or {
                let (l, r) = (a[0], a[1]);
                let found = match self.sg_forall_or_not(n, l) {
                    Some(q) => Some((q, r, true)),
                    None => self.sg_forall_or_not(n, r).map(|q| (q, l, false)),
                };
                if let Some(((y, beta, q), p, first)) = found {
                    let u = self.m.get_level(d)?;
                    let saved = self.m.lctx();
                    let z = self.m.push_local(x, d, None, BI::Default, false);
                    let t = self.m.st().instantiate1(beta, z);
                    let v = self.m.get_level(t);
                    self.m.set_lctx(saved);
                    let v = v?;
                    let pl = self.m.st().lam(x, bi, d, p);
                    let ql = self.m.st().lam(y, BI::Default, beta, q);
                    let ql = self.m.st().lam(x, bi, d, ql);
                    let bl = self.m.st().lam(x, bi, d, beta);
                    let p1 = self.m.st().lift_loose(p, 0, 1);
                    let or = self.mk_const_app("Or", &[], &if first { [q, p1] } else { [p1, q] });
                    let e = self.m.st().pi(y, BI::Default, beta, or);
                    let e = self.m.st().pi(x, bi, d, e);
                    let h = self.sg(if first { "forall_forall_or" } else { "forall_or_forall" }, &[u, v], &[d, bl, pl, ql]);
                    return visit(e, h);
                }
            }
        }
        // `forallImpAnd?`.
        let mut t = e;
        let mut dep = false;
        while let E::Pi(_, _, _, b) = self.m.st_ref().get(t) {
            dep |= self.m.st_ref().has_loose_bvar(b, 0);
            t = b;
        }
        if dep
            && self.gr_args(t, n.and, 2).is_some()
            && let Some((l, r, Some(h), true)) = self.sg_forall_and(n, e)?
        {
            let e = self.mk_const_app("And", &[], &[l, r]);
            return visit(e, h);
        }
        Ok(None)
    }

    /// `forallImpAnd?.go`: `t`, `∀ …, a ∧ b`, as two statements, the proof, and whether a binder is used.
    fn sg_forall_and(&mut self, n: &GNames, t: Expr) -> R<Option<(Expr, Expr, Option<Expr>, bool)>> {
        if let Some(a) = self.gr_args(t, n.and, 2) {
            return Ok(Some((a[0], a[1], None, false)));
        }
        let E::Pi(x, bi, p, rest) = self.m.st_ref().get(t) else { return Ok(None) };
        let u = self.m.get_level(p)?;
        let and = |me: &mut Self, a: Expr, b: Expr| me.mk_const_app("And", &[], &[a, b]);
        let trans = |me: &mut Self, a: Expr, b: Expr, c: Expr, h: Expr, k: Expr| {
            let one = me.m.st().lv.one();
            let prop = me.m.st().sort(LevelStore::ZERO);
            me.mk_const_app("Eq.trans", &[one], &[prop, a, b, c, h, k])
        };
        if self.has_loose(rest) {
            let saved = self.m.lctx();
            let y = self.m.push_local(x, p, None, bi, false);
            let r = (|| {
                let rest = self.m.st().instantiate1(rest, y);
                let Some((a, b, h, _)) = self.sg_forall_and(n, rest)? else { return Ok(None) };
                let ys = [y];
                let (l, r) = (self.m.mk_forall(&ys, a)?, self.m.mk_forall(&ys, b)?);
                let (la, lb) = (self.m.mk_lambda(&ys, a)?, self.m.mk_lambda(&ys, b)?);
                let hand = self.sg("forall_and", &[u], &[p, la, lb]);
                let Some(h) = h else { return Ok(Some((l, r, Some(hand), true))) };
                let ab = and(self, a, b);
                let l1 = self.m.mk_lambda(&ys, rest)?;
                let l2 = self.m.mk_lambda(&ys, ab)?;
                let hl = self.m.mk_lambda(&ys, h)?;
                let hc = self.mk_const_app("forall_congr", &[u], &[p, l1, l2, hl]);
                let mid = self.m.mk_forall(&ys, ab)?;
                let end = and(self, l, r);
                let h = trans(self, t, mid, end, hc, hand);
                Ok(Some((l, r, Some(h), true)))
            })();
            self.m.set_lctx(saved);
            return r;
        }
        let Some((a, b, h, dep)) = self.sg_forall_and(n, rest)? else { return Ok(None) };
        let (l, r) = (self.m.st().pi(x, bi, p, a), self.m.st().pi(x, bi, p, b));
        let (la, lb) = (self.m.st().lam(x, bi, p, a), self.m.st().lam(x, bi, p, b));
        let hand = self.sg("forall_and", &[u], &[p, la, lb]);
        let Some(h) = h else { return Ok(Some((l, r, Some(hand), dep))) };
        let ab = and(self, a, b);
        let hc = self.mk_const_app("implies_congr_right", &[u, LevelStore::ZERO], &[p, rest, ab, h]);
        let mid = self.m.st().pi(x, bi, p, ab);
        let end = and(self, l, r);
        let h = trans(self, t, mid, end, hc, hand);
        Ok(Some((l, r, Some(h), dep)))
    }

    /// `simpExists`.
    fn sg_exists(&mut self, n: &GNames, ex: Expr, t: Expr, p: Expr) -> R<Option<Step>> {
        let E::Lam(x, _, _, b) = self.m.st_ref().get(p) else { return Ok(None) };
        let us = self.const_levels(ex);
        let (f, a) = self.m.st_ref().app_args(b);
        if a.len() == 2 {
            let Some(c) = self.m.st_ref().const_name(f) else { return Ok(None) };
            let (l, r) = (a[0], a[1]);
            if c == n.or {
                let pl = self.m.st().lam(x, BI::Default, t, l);
                let ql = self.m.st().lam(x, BI::Default, t, r);
                let (y, z) = (self.m.st().apps(ex, &[t, pl]), self.m.st().apps(ex, &[t, ql]));
                let e = self.mk_const_app("Or", &[], &[y, z]);
                let h = self.sg("exists_or", &us, &[t, pl, ql]);
                return visit(e, h);
            }
            if c == n.and {
                if !self.has_loose(l) {
                    let pl = self.m.st().lam(x, BI::Default, t, r);
                    let y = self.m.st().apps(ex, &[t, pl]);
                    let e = self.mk_const_app("And", &[], &[l, y]);
                    let h = self.sg("exists_and_left", &us, &[t, pl, l]);
                    return visit(e, h);
                }
                if !self.has_loose(r) {
                    let pl = self.m.st().lam(x, BI::Default, t, l);
                    let y = self.m.st().apps(ex, &[t, pl]);
                    let e = self.mk_const_app("And", &[], &[y, r]);
                    let h = self.sg("exists_and_right", &us, &[t, pl, r]);
                    return visit(e, h);
                }
            }
        }
        if !self.has_loose(b) {
            if self.m.is_prop(t)? {
                let e = self.mk_const_app("And", &[], &[t, b]);
                let h = self.sg("exists_prop", &[], &[t, b]);
                return visit(e, h);
            }
            let c = self.mk_const_app("Nonempty", &us, &[t]);
            if let Some(i) = self.gr_synth_meta(c)? {
                let h = self.sg("exists_const", &us, &[t, i, b]);
                return visit(b, h);
            }
        }
        Ok(None)
    }

    // Numerals of fields.

    /// `isNotFieldQuick`.
    fn sg_not_field(&self, t: Expr) -> bool {
        let Some(c) = self.m.st_ref().head_const(t) else { return false };
        matches!(
            self.m.st_ref().names.display(c).to_string().as_str(),
            "Nat" | "Int" | "BitVec" | "UInt8" | "UInt16" | "UInt32" | "Int64" | "Int8" | "Int16" | "Int32"
        )
    }

    /// `FieldNormNum.isApplicable`.
    fn sg_field_applicable(&self, n: &GNames, e: Expr) -> bool {
        let (f, a) = self.m.st_ref().app_args(e);
        let Some(c) = self.m.st_ref().const_name(f) else { return false };
        match a.len() {
            6 if [n.hadd, n.hmul, n.hsub, n.hdiv, n.hpow].contains(&c) => {
                self.sg_field_applicable(n, a[4]) && self.sg_field_applicable(n, a[5])
            }
            3 if c == n.neg || c == n.inv => self.sg_field_applicable(n, a[2]),
            3 => c == n.of_nat || c == n.nat_cast || c == n.int_cast,
            _ => false,
        }
    }

    /// `evalFieldExpr?`: the value of a ground term of a field of characteristic zero, with the proof.
    pub(super) fn gr_eval_field(&mut self, n: &GNames, e: Expr, t: Expr) -> R<Option<(Rat, Expr)>> {
        Ok(match self.sg_field_ctx(n, e, t)? {
            Some(cx) => self.sg_field_eval(n, &cx, e)?,
            None => None,
        })
    }

    fn sg_field_ctx(&mut self, n: &GNames, e: Expr, t: Expr) -> R<Option<FieldCx>> {
        if !self.sg_field_applicable(n, e) {
            return Ok(None);
        }
        let u = self.m.get_level(t)?;
        let Some(u) = self.m.dec_level(u) else { return Ok(None) };
        let us = [u];
        let c = self.sg("Field", &us, &[t]);
        let Some(field) = self.gr_synth_meta(c)? else { return Ok(None) };
        let cr = self.sg("Field.toCommRing", &us, &[t, field]);
        let ring = self.sg("CommRing.toRing", &us, &[t, cr]);
        let semiring = self.sg("Ring.toSemiring", &us, &[t, ring]);
        let zero = self.mk_nat_lit_expr(0);
        let c = self.sg("IsCharP", &us, &[t, semiring, zero]);
        let Some(char0) = self.gr_synth_meta(c)? else { return Ok(None) };
        Ok(Some(FieldCx { u, t, field, ring, semiring, char0 }))
    }

    /// `toExpr` of an integer and of a rational number.
    pub(super) fn gr_int_expr(&mut self, v: &BigInt) -> Expr {
        let t = self.sg_const("Int");
        self.sg_num_expr(t, v, "instOfNat", "Int.instNegInt")
    }

    fn sg_num_expr(&mut self, t: Expr, v: &BigInt, of_nat: &str, neg: &str) -> Expr {
        let z = LevelStore::ZERO;
        let raw = self.mk_raw_nat(v.magnitude().clone());
        let i = self.mk_const_app(of_nat, &[], &[raw]);
        let r = self.mk_const_app("OfNat.ofNat", &[z], &[t, raw, i]);
        if !v.is_negative() {
            return r;
        }
        let i = self.sg_const(neg);
        self.mk_const_app("Neg.neg", &[z], &[t, i, r])
    }

    pub(super) fn gr_rat_expr(&mut self, v: &Rat) -> Expr {
        let t = self.sg_const("Rat");
        let num = self.sg_num_expr(t, &v.num, "Rat.instOfNat", "Rat.instNeg");
        if v.is_int() {
            return num;
        }
        let den = self.sg_num_expr(t, &BigInt::from(v.den.clone()), "Rat.instOfNat", "Rat.instNeg");
        let z = LevelStore::ZERO;
        let i = self.sg_const("Rat.instDiv");
        let i = self.mk_const_app("instHDiv", &[z], &[t, i]);
        self.mk_const_app("HDiv.hDiv", &[z, z, z], &[t, t, t, i, num, den])
    }

    fn sg_is_inst(&mut self, inst: Expr, want: Expr) -> R<bool> {
        self.at_transparency(Transparency::Instances, |me| me.m.is_def_eq(inst, want))
    }

    fn sg_field_eval(&mut self, n: &GNames, cx: &FieldCx, e: Expr) -> R<Option<(Rat, Expr)>> {
        let (f, a) = self.m.st_ref().app_args(e);
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(None) };
        let us = [cx.u];
        let t = cx.t;
        let eager = self.gr_eager_true();
        if a.len() == 6 {
            for (op, wrap, proj, from, thm) in [
                (n.hadd, "instHAdd", "Semiring.toAdd", cx.semiring, "add_eq"),
                (n.hmul, "instHMul", "Semiring.toMul", cx.semiring, "mul_eq"),
                (n.hsub, "instHSub", "Ring.toSub", cx.ring, "sub_eq"),
                (n.hdiv, "instHDiv", "Field.toDiv", cx.field, "div_eq"),
            ] {
                if c != op {
                    continue;
                }
                let i = self.sg(proj, &us, &[t, from]);
                let i = self.mk_const_app(wrap, &us, &[t, i]);
                if !self.sg_is_inst(a[3], i)? {
                    return Ok(None);
                }
                let Some((x, h)) = self.sg_field_eval(n, cx, a[4])? else { return Ok(None) };
                let Some((y, k)) = self.sg_field_eval(n, cx, a[5])? else { return Ok(None) };
                let v = match thm {
                    "add_eq" => x.add(&y),
                    "mul_eq" => x.mul(&y),
                    "sub_eq" => x.sub(&y),
                    _ => x.mul(&y.inv()),
                };
                let (xe, ye, ve) = (self.gr_rat_expr(&x), self.gr_rat_expr(&y), self.gr_rat_expr(&v));
                let p = self.sg(&format!("Field.NormNum.{thm}"), &us, &[t, cx.field, cx.char0, a[4], a[5], xe, ye, ve, eager, h, k]);
                return Ok(Some((v, p)));
            }
            if c != n.hpow {
                return Ok(None);
            }
            let npow = self.sg("Semiring.npow", &us, &[t, cx.semiring]);
            let int = !self.sg_is_inst(a[3], npow)?;
            if int {
                let zpow = self.sg("Field.zpow", &us, &[t, cx.field]);
                if !self.sg_is_inst(a[3], zpow)? {
                    return Ok(None);
                }
            }
            let Some((x, h)) = self.sg_field_eval(n, cx, a[4])? else { return Ok(None) };
            let k = if int { self.int_value(a[5])? } else { self.nat_value(a[5])?.map(|k| k as i128) };
            let Some(k) = k else { return Ok(None) };
            let Some(abs) = k.unsigned_abs().to_u32() else { return Ok(None) };
            if !self.m.check_exponent(&BigUint::from(abs), false) {
                return Ok(None);
            }
            let mut v = Rat::new(x.num.pow(abs), x.den.pow(abs));
            if k < 0 {
                v = v.inv();
            }
            let ke = if int { self.gr_int_expr(&BigInt::from(k)) } else { self.mk_nat_lit_expr(abs as u64) };
            let (xe, ve) = (self.gr_rat_expr(&x), self.gr_rat_expr(&v));
            let thm = if int { "Field.NormNum.zpow_eq" } else { "Field.NormNum.npow_eq" };
            let p = self.sg(thm, &us, &[t, cx.field, cx.char0, a[4], ke, xe, ve, eager, h]);
            return Ok(Some((v, p)));
        }
        if a.len() != 3 {
            return Ok(None);
        }
        for (op, proj, from, thm) in [(n.neg, "Ring.toNeg", cx.ring, "neg_eq"), (n.inv, "Field.toInv", cx.field, "inv_eq")] {
            if c != op {
                continue;
            }
            let i = self.sg(proj, &us, &[t, from]);
            if !self.sg_is_inst(a[1], i)? {
                return Ok(None);
            }
            let Some((x, h)) = self.sg_field_eval(n, cx, a[2])? else { return Ok(None) };
            let v = if thm == "neg_eq" { x.neg() } else { x.inv() };
            let (xe, ve) = (self.gr_rat_expr(&x), self.gr_rat_expr(&v));
            let p = self.sg(&format!("Field.NormNum.{thm}"), &us, &[t, cx.field, a[2], xe, ve, eager, h]);
            return Ok(Some((v, p)));
        }
        let (want, inst, thm, v) = if c == n.of_nat {
            let Some(v) = self.nat_value(a[1])? else { return Ok(None) };
            (self.sg("Semiring.ofNat", &us, &[t, cx.semiring, a[1]]), a[2], "ofNat_eq", v as i128)
        } else if c == n.nat_cast {
            let Some(v) = self.nat_value(a[2])? else { return Ok(None) };
            (self.sg("Semiring.natCast", &us, &[t, cx.semiring]), a[1], "natCast_eq", v as i128)
        } else if c == n.int_cast {
            let Some(v) = self.int_value(a[2])? else { return Ok(None) };
            (self.sg("Ring.intCast", &us, &[t, cx.ring]), a[1], "intCast_eq", v)
        } else {
            return Ok(None);
        };
        if !self.sg_is_inst(inst, want)? {
            return Ok(None);
        }
        let ve = if c == n.int_cast { self.gr_int_expr(&BigInt::from(v)) } else { self.mk_nat_lit_expr(v as u64) };
        let p = self.sg(&format!("Field.NormNum.{thm}"), &us, &[t, cx.field, ve]);
        Ok(Some((Rat::int(BigInt::from(v)), p)))
    }

    /// `normFieldExpr?`.
    fn gr_norm_field(&mut self, n: &GNames, e: Expr, t: Expr) -> R<Option<(Expr, Expr)>> {
        let Some(cx) = self.sg_field_ctx(n, e, t)? else { return Ok(None) };
        let Some((v, h)) = self.sg_field_eval(n, &cx, e)? else { return Ok(None) };
        let us = [cx.u];
        let eager = self.gr_eager_true();
        let ve = self.gr_rat_expr(&v);
        let ze = self.gr_int_expr(&v.num);
        let de = {
            let raw = self.mk_raw_nat(v.den.clone());
            self.mk_nat_of_raw_lit(raw)
        };
        // `mkIntCast` and `mkNatCast`.
        let cast = |me: &mut Self, f: &str, x: Expr| {
            let c = me.m.n(f);
            me.mk_app_opt_m(c, &[Some(t), None, Some(x)])
        };
        if v.is_int() {
            let r = cast(self, "IntCast.intCast", ze)?;
            let h = self.sg("Field.NormNum.eq_int", &us, &[t, cx.field, e, ve, ze, eager, h]);
            return Ok(Some((r, h)));
        }
        let d = cast(self, "NatCast.natCast", de)?;
        let d = self.mk_app_m("Inv.inv", &[d])?;
        if v.num.is_one() {
            let h = self.sg("Field.NormNum.eq_inv", &us, &[t, cx.field, e, ve, de, eager, h]);
            return Ok(Some((d, h)));
        }
        let z = cast(self, "IntCast.intCast", ze)?;
        let r = self.mk_app_m("HMul.hMul", &[z, d])?;
        let h = self.sg("Field.NormNum.eq_mul_inv", &us, &[t, cx.field, e, ve, ze, de, eager, h]);
        Ok(Some((r, h)))
    }
}

/// `FieldNormNum.Context`.
struct FieldCx {
    u: Level,
    t: Expr,
    field: Expr,
    ring: Expr,
    semiring: Expr,
    char0: Expr,
}
