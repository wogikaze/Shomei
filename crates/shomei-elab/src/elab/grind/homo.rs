//! Homomorphisms (`Lean/Meta/Tactic/Grind/{Homo,Homomorphism}.lean`): terms of `Fin`, `BitVec` and the machine
//! integers carried to `Nat` and `Int` by the rules of `[grind hom]`, applied outside the E-graph by `Sym.simp`, with
//! the bounds of `[grind hom_pred]`. Only `Init` gives such rules: they are listed here by their files.
#![forbid(unsafe_code)]
use super::{Goal, Grind, Solver};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::sym::rewrite::{Theorems, discharge_none};
use crate::elab::sym::simp::{SimpConfig, SimpCx, SymMethods, SymRes};
use crate::expr::{E, Expr};
use crate::level::LevelStore;
use crate::meta::{R, err};
use crate::name::Name;
use num_bigint::BigUint;
use num_traits::One;
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;

/// `Init/Grind/Homo/BitVec.lean`.
const BITVEC: [&str; 50] = [
    "BitVec.toNat_add", "BitVec.toNat_sub", "BitVec.toNat_mul", "BitVec.toNat_udiv", "BitVec.toNat_umod",
    "BitVec.toNat_neg", "BitVec.toNat_and", "BitVec.toNat_or", "BitVec.toNat_xor", "BitVec.toNat_shiftLeft",
    "BitVec.toNat_ushiftRight", "BitVec.toNat_append_eq_mul_add", "BitVec.ofNat_toNat", "BitVec.toNat_setWidth",
    "BitVec.toNat_ofInt", "BitVec.toNat_eq", "BitVec.le_def", "BitVec.lt_def", "BitVec.sle_eq_decide",
    "BitVec.slt_eq_decide", "BitVec.toInt_add", "BitVec.toInt_sub", "BitVec.toInt_mul", "BitVec.toInt_neg",
    "BitVec.toInt_not", "BitVec.toInt_shiftLeft_eq_toInt_shiftLeft_bmod", "BitVec.toInt_sshiftRight",
    "BitVec.toInt_sdiv", "BitVec.toInt_srem", "BitVec.toInt_smod", "BitVec.setWidth_eq", "BitVec.xor_allOnes",
    "BitVec.allOnes_and", "BitVec.and_allOnes", "BitVec.not_zero", "BitVec.zero_and", "BitVec.and_zero",
    "BitVec.zero_or", "BitVec.or_zero", "BitVec.zero_xor", "BitVec.xor_zero", "BitVec.xor_self",
    "BitVec.toInt_signExtend", "BitVec.toInt_setWidth", "BitVec.toNat_pow", "BitVec.toInt_pow",
    "BitVec.toNat_rotateLeft_eq_add", "BitVec.toNat_rotateRight_eq_add", "BitVec.toNat_sshiftRight_eq_toNat_emod",
    "Lean.Grind.BitVec.toNat_OfNat_ofNat",
];
/// `Init/Grind/Homo/Fin.lean`.
const FIN: [&str; 20] = [
    "Fin.val_add", "Fin.val_mul", "Fin.val_sub", "Fin.val_mod", "Fin.val_succ", "Fin.val_neg'", "Fin.div_val",
    "Fin.and_val", "Fin.or_val", "Fin.xor_val", "Fin.shiftLeft_val", "Fin.shiftRight_val", "Fin.le_def", "Fin.lt_def",
    "Lean.Grind.Fin.eq_iff_val_eq", "Lean.Grind.Fin.val_ite", "Lean.Grind.Fin.val_OfNat_ofNat",
    "Lean.Grind.Fin.val_log2", "Lean.Grind.Fin.val_natCast", "Lean.Grind.Fin.val_intCast",
];
/// `Init/Grind/Homo/Extra.lean`.
const EXTRA: [&str; 39] = [
    "Nat.shiftLeft_eq", "Nat.shiftRight_eq_div_pow", "Nat.mod_add_mod", "Nat.add_mod_mod", "Nat.mod_mul_mod",
    "Nat.mul_mod_mod", "Nat.zero_mod", "Nat.testBit_and", "Nat.testBit_or", "Nat.testBit_xor",
    "Nat.testBit_shiftLeft", "Nat.testBit_shiftRight", "Nat.zero_testBit", "Nat.testBit_one_eq_true_iff_self_eq_zero",
    "Nat.testBit_two_pow_sub_one", "Nat.testBit_mod_two_pow", "Nat.testBit_two_pow_mul", "Int.shiftLeft_eq",
    "Int.shiftRight_eq_div_pow", "Int.not_eq_neg_sub_one", "Int.ofNat_toNat", "Int.toNat_sub'", "Int.emod_add_emod",
    "Int.add_emod_emod", "Int.emod_sub_emod", "Int.sub_emod_emod", "Int.emod_emod", "Int.bmod_add_bmod",
    "Int.add_bmod_bmod", "Int.bmod_sub_bmod", "Int.sub_bmod_bmod", "Int.bmod_mul_bmod", "Int.mul_bmod_bmod",
    "Int.bmod_neg_bmod", "Int.bmod_bmod", "Int.emod_bmod", "Int.bmod_emod", "Lean.Grind.Int.emod_mul_emod",
    "Lean.Grind.Int.mul_emod_emod",
];

const UNSIGNED: [&str; 5] = ["UInt8", "UInt16", "UInt32", "UInt64", "USize"];
const SIGNED: [&str; 5] = ["Int8", "Int16", "Int32", "Int64", "ISize"];
const BIT_OPS: [&str; 14] =
    ["add", "sub", "mul", "div", "mod", "and", "or", "xor", "shiftLeft", "shiftRight", "zero", "one", "not", "neg"];

/// The rules of the file of the machine integer `i`.
fn machine_rules(i: usize, signed: bool) -> Vec<String> {
    let (same, other) = if signed { (SIGNED, UNSIGNED) } else { (UNSIGNED, SIGNED) };
    let t = same[i];
    let mut r: Vec<String> = BIT_OPS.iter().map(|o| format!("{t}.toBitVec_{o}")).collect();
    r.push(format!("{t}.eq_iff_toBitVec_eq"));
    if signed {
        r.push(format!("{t}.toBitVec_ofNat"));
    }
    r.extend(same.iter().filter(|&&x| x != t).map(|x| format!("{t}.toBitVec_to{x}")));
    r.push(format!("{t}.toBitVec_to{}", other[i]));
    let own: &[&str] = if signed { &["toInt_eq_toBitVec_toInt"] } else { &["toBitVec_OfNat_ofNat", "toBitVec_ofNat", "toNat_eq_toBitVec_toNat"] };
    r.extend(own.iter().map(|x| format!("Lean.Grind.{t}.{x}")));
    let by = if signed { "toInt" } else { "toBitVec" };
    r.extend(["le", "lt"].map(|o| format!("{t}.{o}_iff_{by}_{o}")));
    r
}

/// `[grind hom_pred]`: what each symbol gives, the last registered first.
const PREDS: [(&str, &[&str]); 3] = [
    ("BitVec.toNat", &["BitVec.isLt"]),
    ("BitVec.toInt", &["Lean.Grind.BitVec.two_mul_toInt_lt_two_pow", "Lean.Grind.BitVec.neg_two_pow_le_two_mul_toInt"]),
    ("Fin.val", &["Fin.isLt"]),
];

/// `Homo.State` of a goal.
#[derive(Clone, Debug, Default)]
pub(in crate::elab) struct HomoState {
    cache: FxHashMap<Expr, SymRes>,
    internalized: FxHashSet<Expr>,
}

/// The rules, the same for all the goals of a run: by the symbol their left side starts with, read when a term with
/// that symbol is met.
#[derive(Default)]
pub(in crate::elab) struct HomoRules {
    by_head: FxHashMap<Name, Vec<Name>>,
    preds: FxHashMap<Name, Vec<&'static str>>,
    source_types: FxHashSet<Name>,
    read: std::cell::RefCell<FxHashMap<Name, Arc<Theorems>>>,
}

/// `mkRewriter` on one goal.
struct Rewriter<'a> {
    rules: &'a HomoRules,
    goal: &'a Goal,
}

/// `maskOnesZeros?`: `(n, k)` with `c = (2^n - 1) * 2^k`, `n` positive.
fn mask_ones_zeros(c: &BigUint) -> Option<(u64, u64)> {
    let k = c.trailing_zeros()?;
    let c = c >> k;
    let n = c.bits();
    (&c + 1u32 == BigUint::one() << n).then_some((n, k))
}

impl<C: Core> SymMethods<C> for Rewriter<'_> {
    fn pre(&self, el: &mut Elab<C>, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let r = el.cbv_eval_ground(cx, e)?;
        if !r.is_rfl() {
            return Ok(r);
        }
        let mut r = r;
        if let Some(thms) = el.hom_rules_at(cx, self.rules, e)? {
            r = el.sym_or_else(cx, e, r, |el, cx, e| el.sym_theorems_rewrite(cx, &thms, e, discharge_none))?;
        }
        r = el.sym_or_else(cx, e, r, |el, cx, e| el.hom_and_mask(cx, e))?;
        r = el.sym_or_else(cx, e, r, |el, cx, e| el.hom_mul_large_coeff(cx, e))?;
        if r.is_rfl() { Ok(SymRes::rfl(self.goal.has(e), false)) } else { Ok(r) }
    }
    fn post(&self, el: &mut Elab<C>, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        self.pre(el, cx, e)
    }
}

impl<C: Core> Elab<C> {
    /// `getHomoTheorems`, `getHomoPredTheorems` and `getHomoSourceTypes`.
    fn hom_rules(&mut self, g: &mut Grind) -> R<Arc<HomoRules>> {
        if let Some(r) = &g.memo.hom {
            return Ok(r.clone());
        }
        let mut r = HomoRules::default();
        // A file's rules are there when the last theorem it states is.
        let mut files: Vec<(String, Vec<String>)> = [
            ("Lean.Grind.BitVec.two_mul_toInt_lt_two_pow", &BITVEC[..]),
            ("Lean.Grind.Fin.val_intCast", &FIN[..]),
            ("Lean.Grind.Nat.mul_mod_eq_sub_mul_mod'", &EXTRA[..]),
        ]
        .map(|(mark, names)| (mark.to_string(), names.iter().map(|s| s.to_string()).collect()))
        .into();
        for i in 0..5 {
            files.push((format!("Lean.Grind.{}.toNat_eq_toBitVec_toNat", UNSIGNED[i]), machine_rules(i, false)));
        }
        for i in 0..5 {
            files.push((format!("Lean.Grind.{}.toInt_eq_toBitVec_toInt", SIGNED[i]), machine_rules(i, true)));
        }
        for (k, (mark, names)) in files.iter().enumerate() {
            let mark = self.m.n(mark);
            if self.m.find(mark).is_none() {
                continue;
            }
            for n in names {
                let n = self.m.n(n);
                let Some(ty) = self.m.find(n).map(|c| c.ty) else { return err(format!("unknown constant `{}`", self.m.st_ref().names.display(n))) };
                let lhs = self.hom_lhs(g, ty);
                if let Some((alpha, ..)) = self.eq_args(lhs) {
                    let f = self.m.st_ref().app_fn(alpha);
                    if let Some(f) = self.m.st_ref().const_name(f) {
                        r.source_types.insert(f);
                    }
                }
                let f = self.m.st_ref().app_fn(lhs);
                let Some(f) = self.m.st_ref().const_name(f) else { return err("a homomorphism rule without a first symbol") };
                r.by_head.entry(f).or_default().push(n);
            }
            for (f, thms) in PREDS.iter().filter(|(f, _)| k == usize::from(*f == "Fin.val")) {
                r.preds.insert(self.m.n(f), thms.to_vec());
            }
        }
        let r = Arc::new(r);
        g.memo.hom = Some(r.clone());
        Ok(r)
    }

    /// The left side of the rewriting rule a theorem of type `ty` is (`selectEqKey`).
    fn hom_lhs(&mut self, g: &Grind, mut ty: Expr) -> Expr {
        while let E::Pi(_, _, _, b) = self.m.st_ref().get(ty) {
            ty = b;
        }
        if let Some((_, a, _)) = self.eq_args(ty) {
            return a;
        }
        if let Some(a) = self.gr_args(ty, g.n.iff, 2) {
            return a[0];
        }
        self.gr_args(ty, g.n.not, 1).map_or(ty, |a| a[0])
    }

    /// The rules whose left sides start as `e` does.
    fn hom_rules_at(&mut self, cx: &mut SimpCx<'_, C>, rules: &HomoRules, e: Expr) -> R<Option<Arc<Theorems>>> {
        let f = self.m.st_ref().app_fn(e);
        let Some(f) = self.m.st_ref().const_name(f) else { return Ok(None) };
        let Some(names) = rules.by_head.get(&f) else { return Ok(None) };
        if let Some(t) = rules.read.borrow().get(&f) {
            return Ok(Some(t.clone()));
        }
        let t = Arc::new(self.sym_theorems_of(cx.sym, names)?);
        rules.read.borrow_mut().insert(f, t.clone());
        Ok(Some(t))
    }

    /// `op a b` over `Nat`.
    fn hom_nat_op(&mut self, op: &str, inst_h: &str, inst: &str, a: Expr, b: Expr) -> Expr {
        let nat = self.mk_const_app("Nat", &[], &[]);
        let i = self.mk_const_app(inst, &[], &[]);
        let i = self.mk_const_app(inst_h, &[LevelStore::ZERO], &[nat, i]);
        self.mk_const_app(op, &[LevelStore::ZERO; 3], &[nat, nat, nat, i, a, b])
    }

    fn hom_nat_mod(&mut self, a: Expr, b: Expr) -> Expr {
        self.hom_nat_op("HMod.hMod", "instHMod", "Nat.instMod", a, b)
    }

    fn hom_nat_mul(&mut self, a: Expr, b: Expr) -> Expr {
        self.hom_nat_op("HMul.hMul", "instHMul", "instMulNat", a, b)
    }

    fn hom_nat_refl(&mut self, a: Expr) -> Expr {
        let nat = self.mk_const_app("Nat", &[], &[]);
        let one = self.m.st().lv.one();
        self.mk_const_app("Eq.refl", &[one], &[nat, a])
    }

    /// The operands of `op` over `Nat` with the instance `chain`.
    fn hom_nat_bin(&mut self, e: Expr, op: &str, chain: &[&str]) -> Option<(Expr, Expr)> {
        let op = self.m.n(op);
        let a = self.gr_args(e, op, 6)?;
        let nat = self.m.n("Nat");
        (self.m.st_ref().is_const_of(a[0], nat) && self.cut_inst(a[3], chain)).then(|| (a[4], a[5]))
    }

    /// `andMaskSimproc`.
    fn hom_and_mask(&mut self, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let Some((a, b)) = self.hom_nat_bin(e, "HAnd.hAnd", &["instHAndOfAndOp", "Nat.instAndOp"]) else { return Ok(SymRes::RFL) };
        let (x, c, v, flipped) = if let Some(v) = self.sym_nat_value(cx.sym, b) {
            (a, b, v, false)
        } else if let Some(v) = self.sym_nat_value(cx.sym, a) {
            (b, a, v, true)
        } else {
            return Ok(SymRes::RFL);
        };
        let Some((n, k)) = mask_ones_zeros(&v) else { return Ok(SymRes::RFL) };
        let ne = self.sym_mk_nat_lit(n.into());
        let q = self.sym_mk_nat_lit(BigUint::one() << n);
        let (hc, hq) = (self.hom_nat_refl(c), self.hom_nat_refl(q));
        if k == 0 {
            let e2 = self.hom_nat_mod(x, q);
            let e2 = self.sym_share(cx.sym, e2)?;
            let thm = if flipped { "Lean.Grind.Nat.ones_and_eq_mod" } else { "Lean.Grind.Nat.and_eq_mod" };
            let h = self.mk_const_app(thm, &[], &[x, c, q, ne, hc, hq]);
            return Ok(SymRes::step(e2, h));
        }
        let ke = self.sym_mk_nat_lit(k.into());
        let p = self.sym_mk_nat_lit(BigUint::one() << k);
        let e2 = self.hom_nat_op("HDiv.hDiv", "instHDiv", "Nat.instDiv", x, p);
        let e2 = self.hom_nat_mod(e2, q);
        let e2 = self.hom_nat_mul(e2, p);
        let e2 = self.sym_share(cx.sym, e2)?;
        let thm = if flipped { "Lean.Grind.Nat.ones_zeros_and_eq_div_mod_mul" } else { "Lean.Grind.Nat.and_eq_div_mod_mul" };
        let hp = self.hom_nat_refl(p);
        let h = self.mk_const_app(thm, &[], &[x, c, p, q, ke, ne, hc, hp, hq]);
        Ok(SymRes::step(e2, h))
    }

    /// `mulLargeCoeffSimproc`.
    fn hom_mul_large_coeff(&mut self, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let Some((p, me)) = self.hom_nat_bin(e, "HMod.hMod", &["instHMod", "Nat.instMod"]) else { return Ok(SymRes::RFL) };
        let Some(m) = self.sym_nat_value(cx.sym, me) else { return Ok(SymRes::RFL) };
        let Some((a, b)) = self.hom_nat_bin(p, "HMul.hMul", &["instHMul", "instMulNat"]) else { return Ok(SymRes::RFL) };
        let (x, ce, c, flipped) = if let Some(c) = self.sym_nat_value(cx.sym, a) {
            (b, a, c, false)
        } else if let Some(c) = self.sym_nat_value(cx.sym, b) {
            (a, b, c, true)
        } else {
            return Ok(SymRes::RFL);
        };
        if !(c < m && m < &c * 2u32) {
            return Ok(SymRes::RFL);
        }
        let c2 = self.sym_mk_nat_lit(&m - &c);
        let e2 = self.hom_nat_mul(c2, x);
        let e2 = self.hom_nat_mod(e2, me);
        let e2 = self.hom_nat_op("HSub.hSub", "instHSub", "instSubNat", me, e2);
        let e2 = self.hom_nat_mod(e2, me);
        let e2 = self.sym_share(cx.sym, e2)?;
        let thm = if flipped { "Lean.Grind.Nat.mul_mod_eq_sub_mul_mod'" } else { "Lean.Grind.Nat.mul_mod_eq_sub_mul_mod" };
        let h = self.hom_nat_refl(me);
        let h = self.mk_const_app(thm, &[], &[x, ce, c2, me, h]);
        Ok(SymRes::step(e2, h))
    }

    /// `applyHomo?`: `(e', h : e = e')` when a rule applies.
    fn hom_apply(&mut self, g: &mut Grind, e: Expr) -> R<Option<(Expr, Expr)>> {
        let rules = self.hom_rules(g)?;
        let cache = std::mem::take(&mut g.g.hom.cache);
        let cfg = SimpConfig { bit_vec_of_nat: false, ..SimpConfig::default() };
        let methods = Rewriter { rules: &rules, goal: &g.g };
        let (r, cache) = self.sym_simp_run(&mut g.sym, &methods, cfg, |me, cx| {
            cx.st.persistent = cache;
            let r = me.sym_simp(cx, e)?;
            Ok((r, std::mem::take(&mut cx.st.persistent)))
        })?;
        g.g.hom.cache = cache;
        Ok(match r {
            SymRes::Step { e, proof, .. } => Some((e, proof)),
            SymRes::Rfl { .. } => None,
        })
    }

    /// `markSourceTerm`.
    fn hom_mark_source(&mut self, g: &mut Grind, e: Expr) -> R<()> {
        let rules = self.hom_rules(g)?;
        if rules.source_types.is_empty() {
            return Ok(());
        }
        let t = self.gr_infer(g, e)?;
        let f = self.m.st_ref().app_fn(t);
        match self.m.st_ref().const_name(f) {
            Some(f) if rules.source_types.contains(&f) => self.gr_mark_term(g, Solver::Hom, e),
            _ => Ok(()),
        }
    }

    /// `firePreds`.
    fn hom_fire_preds(&mut self, g: &mut Grind, e: Expr, generation: u32) -> R<()> {
        let rules = self.hom_rules(g)?;
        let f = self.m.st_ref().app_fn(e);
        let Some(thms) = self.m.st_ref().const_name(f).and_then(|f| rules.preds.get(&f)) else { return Ok(()) };
        // Each theorem has one explicit argument.
        let Some(&x) = self.m.st_ref().app_args(e).1.last() else { return Ok(()) };
        for thm in thms {
            let h = match self.mk_app_m(thm, &[x]) {
                Ok(h) => h,
                Err(x) if x.is_error() => continue,
                Err(x) => return Err(x),
            };
            let t = self.m.infer(h)?;
            self.gr_new_fact(g, h, t, generation);
        }
        Ok(())
    }

    /// `Homo.internalize`.
    pub(super) fn hom_internalize(&mut self, g: &mut Grind, e: Expr) -> R<()> {
        if !g.cfg.hom {
            return Ok(());
        }
        let f = self.m.st_ref().app_fn(e);
        let eq = g.sym.ns.eq;
        if self.m.st_ref().is_const_of(f, eq) || !g.g.hom.internalized.insert(e) {
            return Ok(());
        }
        self.hom_mark_source(g, e)?;
        let generation = g.g.generation(e);
        let Some((e1, h1)) = self.hom_apply(g, e)? else { return self.hom_fire_preds(g, e, generation) };
        let r = self.gr_preprocess(g, e1)?;
        let h = match r.proof {
            Some(h2) => self.mk_eq_trans(h1, h2)?,
            None => h1,
        };
        self.gr_internalize(g, r.expr, generation, None)?;
        self.gr_push_eq(g, e, r.expr, h);
        Ok(())
    }

    /// `Homo.processNewEq`.
    pub(super) fn hom_new_eq(&mut self, g: &mut Grind, a: Expr, b: Expr) -> R<()> {
        if !g.cfg.hom || !self.gr_same_type(g, a, b)? {
            return Ok(());
        }
        let eq = self.gr_eq(g, a, b)?;
        let Some((t, h)) = self.hom_apply(g, eq)? else { return Ok(()) };
        let p = self.gr_eq_proof(g, a, b)?;
        let fact = self.mk_const_app("Eq.mp", &[LevelStore::ZERO], &[eq, t, h, p]);
        let generation = g.g.generation(a).max(g.g.generation(b));
        self.gr_new_fact(g, fact, t, generation);
        Ok(())
    }

    /// `Homo.processNewDiseq`.
    pub(super) fn hom_new_diseq(&mut self, g: &mut Grind, a: Expr, b: Expr) -> R<()> {
        if !g.cfg.hom || !self.gr_same_type(g, a, b)? {
            return Ok(());
        }
        let eq = self.gr_eq(g, a, b)?;
        let Some((t, h)) = self.hom_apply(g, eq)? else { return Ok(()) };
        let Some(p) = self.gr_diseq_proof(g, a, b)? else { return err("internal `grind` error, `mkDiseqProof` failed") };
        let not = self.mk_const_app("Not", &[], &[]);
        let h = self.mk_congr_arg(not, h)?;
        let (from, to) = (self.m.st().app(not, eq), self.m.st().app(not, t));
        let fact = self.mk_const_app("Eq.mp", &[LevelStore::ZERO], &[from, to, h, p]);
        let generation = g.g.generation(a).max(g.g.generation(b));
        self.gr_new_fact(g, fact, to, generation);
        Ok(())
    }
}
