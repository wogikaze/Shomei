//! Mathlib's `reduce_mod_char` (`Mathlib/Tactic/ReduceModChar.lean`): the numerals of a ring of known characteristic
//! reduced modulo it, with the modular powers of `Mathlib/Tactic/NormNum/PowMod.lean`.
use super::{How, NRes, Ty};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::lean_meta::unsupported;
use crate::elab::simp::{SRes, SimpCfg, SimpCtx, Step, ToolStep};
use crate::elab::tactic::Goals;
use crate::expr::{E, Expr};
use crate::level::LevelStore;
use crate::meta::R;
use crate::syntax::Syntax;
use num_bigint::BigUint;
use num_traits::{One, Zero};

const RMC: &str = "Tactic.ReduceModChar.CharP.";

/// `TypeToCharPResult.intLike`: the characteristic, `Ring α` and `CharP α n`.
#[derive(Clone, Copy)]
struct IntLike {
    n: Expr,
    ring: Expr,
    char_p: Expr,
}

/// The characteristic with its literal and the proof that it is that number.
#[derive(Clone, Copy)]
struct Modulus {
    of: IntLike,
    lit: Expr,
    p: Expr,
}

impl<C: Core> Elab<C> {
    /// `reduce_mod_char` and `reduce_mod_char!` (`expensive`).
    pub(in crate::elab) fn tac_reduce_mod_char(&mut self, stx: &Syntax, expensive: bool, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let set = self.m.n("reduce_mod_char");
        let cfg = SimpCfg { zeta: false, beta: false, eta: false, proj: false, iota: false, ..SimpCfg::default() };
        let how = How { what: "reduce_mod_char", error_if_unchanged: false, close_from_hyp: true, nondep_props: true };
        self.transform_at_location(&how, &stx.arg(1), goals, &mut |me, _, e| {
            let mut ctx = SimpCtx::new(vec![set], cfg.clone());
            ctx.base = Some(set);
            ctx.simprocs = false;
            me.add_set_state(&mut ctx, set);
            ctx.set_tool(ToolStep::ModChar(expensive));
            me.simp_main(&mut ctx, e)
        })
    }

    /// `matchAndNorm` as a simproc: a failure leaves the term.
    pub(in crate::elab) fn mod_char_step(&mut self, ctx: &SimpCtx, expensive: bool, e: Expr) -> R<Step> {
        // As the simprocs, outside the configuration that `simp` gives its own steps.
        let (on, set) = self.caller_zeta(ctx);
        let zeta = self.m.enter_zeta_delta(on, set);
        let r = self.observing(|me| me.match_and_norm(e, expensive));
        self.m.exit_zeta_delta(zeta);
        Ok(r?.map_or(Step::Continue(None), Step::Done))
    }

    fn match_and_norm(&mut self, e: Expr, expensive: bool) -> R<SRes> {
        let t = self.infer_ty(e)?;
        let Some(of) = self.type_to_char_p(t, expensive)? else { return self.nn_fail() };
        let numeral = self.observing(|me| {
            let (lit, p) = me.derive_nat(of.n)?;
            let r = me.mod_numeral(t, Modulus { of, lit, p }, e)?;
            me.to_simp_result(t, e, &r)
        })?;
        if let Some(r) = numeral {
            return Ok(r);
        }
        match self.observing(|me| me.mod_neg_coeff_mul(t, of, e))? {
            Some(r) => Ok(r),
            None => self.mod_neg(t, of, e),
        }
    }

    /// `typeToCharP`.
    fn type_to_char_p(&mut self, t: Ty, expensive: bool) -> R<Option<IntLike>> {
        let (head, args) = {
            let (f, a) = self.m.st_ref().app_args(t.ty);
            (self.m.st_ref().const_name(f).map(|n| self.m.st_ref().names.display(n).to_string()), a.to_vec())
        };
        match (head.as_deref(), &args[..]) {
            (Some("ZMod"), &[n]) => {
                let comm = self.mk_const_app("ZMod.commRing", &[], &[n]);
                let ring = self.mk_const_app("CommRing.toRing", &[t.u], &[t.ty, comm]);
                let char_p = self.mk_const_app("ZMod.charP", &[], &[n]);
                Ok(Some(IntLike { n, ring, char_p }))
            }
            (Some("Polynomial"), &[r, _]) => {
                let Some(of) = self.type_to_char_p(Ty { u: t.u, ty: r }, expensive)? else { return Ok(None) };
                // The instance that `inferInstance` is where Mathlib was compiled.
                let found = self.m.n("AddMonoidAlgebra.ring");
                if !self.m.contains(found) {
                    return Err(unsupported("`reduce_mod_char` at a polynomial ring whose instance is another"));
                }
                let nat = self.ty_named("Nat");
                let monoid = self.mk_const_app("Nat.instAddMonoid", &[], &[]);
                let ring = self.mk_const_app("AddMonoidAlgebra.ring", &[t.u, nat.u], &[r, nat.ty, of.ring, monoid]);
                let semiring = self.mk_const_app("Ring.toSemiring", &[t.u], &[r, of.ring]);
                let char_p = self.mk_const_app("Polynomial.instCharP", &[t.u], &[r, semiring, of.n, of.char_p]);
                Ok(Some(IntLike { n: of.n, ring, char_p }))
            }
            _ if !expensive => Ok(None),
            _ => self.with_new_mctx_depth(|me| {
                let goal = me.mk_const_app("Ring", &[t.u], &[t.ty]);
                let Some(ring) = me.nn_synth_ty(goal)? else { return Ok(None) };
                let nat = me.ty_named("Nat");
                let n = me.m.new_mvar(nat.ty, crate::meta::MKind::Natural);
                let amo = me.nn("instAddMonoidWithOne", &[t.u], &[t.ty, ring]);
                let class = me.mk_const_app("CharP", &[t.u], &[t.ty, amo, n]);
                let Some(char_p) = me.local_of_type(class)? else { return Ok(None) };
                Ok(Some(IntLike { n: me.m.instantiate_mvars(n), ring, char_p }))
            }),
        }
    }

    /// `normIntNumeral'`.
    fn mod_numeral(&mut self, t: Ty, m: Modulus, e: Expr) -> R<NRes> {
        match self.observing(|me| me.mod_pow(t, m, e))? {
            Some(r) => Ok(r),
            None => self.mod_bare_numeral(t, m, e),
        }
    }

    /// `normBareNumeral`.
    fn mod_bare_numeral(&mut self, t: Ty, m: Modulus, e: Expr) -> R<NRes> {
        let r = self.nn_derive(t, e)?;
        let (ze, ne, pe) = self.to_int(t, e, m.of.ring, &r)?;
        let int = self.ty_named("Int");
        let cast = self.mk_const_app("instNatCastInt", &[], &[]);
        let b = self.mk_const_app("Nat.cast", &[int.u], &[int.ty, cast, m.lit]);
        let amo = self.int_amo();
        let refl = self.nn("IsNat.raw_refl", &[], &[m.lit]);
        let pb = self.nn("isNat_natCast", &[int.u], &[int.ty, amo, m.lit, m.lit, refl]);
        let refl = self.nn("IsInt.raw_refl", &[], &[ne]);
        let op = self.nn_plain_op("HMod.hMod", Some("instHMod"), "Int", "Int.instMod");
        let rest = self.m.st().apps(op, &[ne, b]);
        let rr = self.int_div_mod_by(false, rest, ne, (ze, ne, refl), b, NRes::Nat { inst: amo, lit: m.lit, p: pb })?;
        let int_ring = self.mk_const_app("Int.instRing", &[], &[]);
        let (zr, nr, pr) = self.to_int(int, rest, int_ring, &rr)?;
        let p = self.mk_const_app(&format!("{RMC}isInt_of_mod"), &[t.u], &[ne, nr, t.ty, m.of.ring, m.of.n, m.lit, m.of.char_p, e, pe, m.p, pr]);
        Ok(self.res_int(t, e, m.of.ring, nr, &zr, p))
    }

    /// `normPow`.
    fn mod_pow(&mut self, t: Ty, m: Modulus, e: Expr) -> R<NRes> {
        let (f, [a, b]) = self.nn_op_args(e)?;
        let NRes::Nat { inst, lit: na, p: pa } = self.mod_numeral(t, m, a)? else { return self.nn_fail() };
        let (nb, pb) = self.derive_nat(b)?;
        let semiring = self.inst_path(t, "Ring", m.of.ring, "Semiring")?;
        let want = self.pow_op(t, semiring)?;
        self.nn_guard(f, want)?;
        let (c, r) = self.nat_pow_mod(na, nb, m.lit)?;
        let same = {
            let nat = self.ty_named("Nat");
            let x = self.m.n("a");
            let inner = self.m.st().pi(x, crate::expr::BI::Default, nat.ty, t.ty);
            let ty = self.m.st().pi(x, crate::expr::BI::Default, t.ty, inner);
            self.refl_at(Ty { u: t.u, ty }, f)
        };
        let args = [t.ty, semiring, f, a, na, b, nb, c, m.of.n, m.lit, m.of.char_p, same, pa, pb, m.p, r];
        Ok(NRes::Nat { inst, lit: c, p: self.mk_const_app(&format!("{RMC}isNat_pow"), &[t.u], &args) })
    }

    /// `evalNatPowMod`: `c` and `Nat.mod (Nat.pow a b) m = c`.
    pub(in crate::elab) fn nat_pow_mod(&mut self, a: Expr, b: Expr, m: Expr) -> R<(Expr, Expr)> {
        let (va, vb, vm) = (self.lit_of(a), self.lit_of(b), self.lit_of(m));
        if vb.is_zero() {
            return Ok(if vm.is_zero() {
                (self.m.st().nat_lit(1), self.nn("natPow_zero_natMod_zero", &[], &[a]))
            } else if vm.is_one() {
                (self.m.st().nat_lit(0), self.nn("natPow_zero_natMod_one", &[], &[a]))
            } else {
                let less = self.m.mk_nat_big(vm - 2u32);
                (self.m.st().nat_lit(1), self.nn("natPow_zero_natMod_succ_succ", &[], &[a, less]))
            });
        }
        // `Nat.mod`, by which a number modulo zero is itself.
        let rem = |x: BigUint| if vm.is_zero() { x } else { x % &vm };
        let c0 = self.m.mk_nat_big(rem(va.clone()));
        if vb.is_one() {
            return Ok((c0, self.nn("natPow_one_natMod", &[], &[a, m])));
        }
        let one = self.m.st().nat_lit(1);
        let prop = self.pow_mod_eq(a, one, m, c0);
        let (c, p) = self.nat_pow_mod_go(vb.bits() - 1, a, m, one, c0, b, prop)?;
        Ok((c, self.nn("IsNatPowModT.run", &[], &[a, m, b, c, p])))
    }

    /// `Nat.mod (Nat.pow a b) m = c`.
    fn pow_mod_eq(&mut self, a: Expr, b: Expr, m: Expr, c: Expr) -> Expr {
        let nat = self.ty_named("Nat");
        let pow = self.mk_const_app("Nat.pow", &[], &[a, b]);
        let l = self.mk_const_app("Nat.mod", &[], &[pow, m]);
        let one = self.m.st().lv.one();
        self.mk_const_app("Eq", &[one], &[nat.ty, l, c])
    }

    /// `evalNatPowMod.go`: `b >>> depth` is `b0`, and `a ^ b0` is `c0` modulo `m` by `prop`.
    #[allow(clippy::too_many_arguments)]
    fn nat_pow_mod_go(&mut self, depth: u64, a: Expr, m: Expr, b0: Expr, c0: Expr, b: Expr, prop: Expr) -> R<(Expr, Expr)> {
        if !self.m.tick() {
            return Err(self.m.limit_error("reduce_mod_char"));
        }
        if depth <= 1 {
            let (va, vm, v0) = (self.lit_of(a), self.lit_of(m), self.lit_of(c0));
            let rem = |x: BigUint| if vm.is_zero() { x } else { x % &vm };
            let (v, lemma) = if self.lit_of(b).bit(0) {
                let inner = rem(&v0 * &va);
                (rem(&v0 * inner), "IsNatPowModT.bit1")
            } else {
                (rem(&v0 * &v0), "IsNatPowModT.bit0")
            };
            let c = self.m.mk_nat_big(v);
            return Ok((c, self.nn(lemma, &[], &[a, b0, m, c0])));
        }
        let d = depth >> 1;
        let hi = self.lit_of(b) >> d;
        let hi = self.m.mk_nat_big(hi);
        let (c1, p1) = self.nat_pow_mod_go(depth - d, a, m, b0, c0, hi, prop)?;
        let next = self.pow_mod_eq(a, hi, m, c1);
        let (c2, p2) = self.nat_pow_mod_go(d, a, m, hi, c1, b, next)?;
        Ok((c2, self.nn("IsNatPowModT.trans", &[], &[prop, a, hi, m, c1, b, c2, p1, p2])))
    }

    /// `n - 1` in the ring.
    fn mod_less_one(&mut self, t: Ty, of: IntLike) -> R<Expr> {
        let amo = self.inst_path(t, "Ring", of.ring, "AddMonoidWithOne")?;
        let cast = self.inst_path(t, "AddMonoidWithOne", amo, "NatCast")?;
        let n = self.mk_const_app("Nat.cast", &[t.u], &[t.ty, cast, of.n]);
        let lit = self.m.st().nat_lit(1);
        let (one, _) = self.mk_of_nat(t, amo, lit)?;
        let sub = self.hop(t, "HSub.hSub", "instHSub", "Sub", "Ring", of.ring)?;
        Ok(self.m.st().apps(sub, &[n, one]))
    }

    fn mod_neg_op(&mut self, t: Ty, of: IntLike) -> R<Expr> {
        let neg = self.inst_path(t, "Ring", of.ring, "Neg")?;
        Ok(self.mk_const_app("Neg.neg", &[t.u], &[t.ty, neg]))
    }

    /// `normNeg`.
    fn mod_neg(&mut self, t: Ty, of: IntLike, e: Expr) -> R<SRes> {
        let (f, [b]) = self.nn_op_args(e)?;
        let want = self.mod_neg_op(t, of)?;
        self.nn_guard(f, want)?;
        let less = self.mod_less_one(t, of)?;
        let NRes::Nat { inst, lit, p } = self.nn_derive(t, less)? else { return self.nn_fail() };
        let (a, pa) = self.mk_of_nat(t, inst, lit)?;
        let mul = self.hop(t, "HMul.hMul", "instHMul", "Mul", "Ring", of.ring)?;
        let proof = self.mk_const_app(&format!("{RMC}neg_eq_sub_one_mul"), &[t.u], &[t.ty, of.ring, of.n, of.char_p, b, lit, a, p, pa]);
        Ok(SRes::new(self.m.st().apps(mul, &[a, b]), Some(proof)))
    }

    /// `normNegCoeffMul`.
    fn mod_neg_coeff_mul(&mut self, t: Ty, of: IntLike, e: Expr) -> R<SRes> {
        let (neg, [product]) = self.nn_op_args(e)?;
        // The argument is matched as it stands.
        let E::App(mul_a, b) = self.m.st_ref().get(product) else { return self.nn_fail() };
        let E::App(mul, a) = self.m.st_ref().get(mul_a) else { return self.nn_fail() };
        let want = self.mod_neg_op(t, of)?;
        self.nn_guard(neg, want)?;
        let op = self.hop(t, "HMul.hMul", "instHMul", "Mul", "Ring", of.ring)?;
        self.nn_guard(mul, op)?;
        let less = self.mod_less_one(t, of)?;
        let coeff = self.m.st().apps(op, &[less, a]);
        let NRes::Nat { inst, lit, p } = self.nn_derive(t, coeff)? else { return self.nn_fail() };
        let (na, pa) = self.mk_of_nat(t, inst, lit)?;
        let proof = self.mk_const_app(&format!("{RMC}neg_mul_eq_sub_one_mul"), &[t.u], &[t.ty, of.ring, of.n, of.char_p, a, b, lit, na, p, pa]);
        Ok(SRes::new(self.m.st().apps(op, &[na, b]), Some(proof)))
    }
}
