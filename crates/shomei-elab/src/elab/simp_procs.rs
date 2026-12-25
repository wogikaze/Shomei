//! The simprocs of a `simp` call: Lean's tables (`Simprocs`), made from what the environment records of them, and
//! what happens when one that Shomei does not run itself could apply.
//!
//! Lean has 389 simprocs of its own in the default set, and libraries add theirs.  Shomei runs the ones it has a
//! native version of ([`runs_natively`]; `simp_lit`, `simp`).  The others are in the tables all the same, so that a
//! term one of them could rewrite is found: there the proof is not Shomei's to make ("unsupported"), because a
//! `simp` that does less than Lean's leaves other goals than Lean's, and what a later tactic does with them may be
//! accepted where Lean's proof would have failed (`language/subset-guarantee.md`, S1).
//!
//! A simproc of Lean's own on literals of a type (`Fin`, `BitVec`, the fixed-width integers) applies only to
//! literals: a term without one among its arguments is passed over ([`Elab::may_apply`]).

use super::Elab;
use super::lean_meta::{LeanSimproc, unsupported};
use super::simp::{SRes, SimpCtx, Step};
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::R;
use crate::name::Name;
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::hash::{Hash, Hasher};

/// Whether Shomei runs the simproc `name` (as displayed, without what a macro added to it) itself.
pub(super) fn runs_natively(name: &str) -> bool {
    const ALONE: &[&str] = &[
        "reduceIte", "reduceDIte", "dreduceIte", "dreduceDIte", "reduceCtorEq", "reduceBEq", "reduceOrd", "reduceCtorIdx", "USize.reduceToNat", "Fin.isValue",
        "BitVec.isValue", "BitVec.reduceOfNat",
    ];
    const FAMILIES: &[&str] = &["Nat.", "Int.", "UInt8.", "UInt16.", "UInt32.", "UInt64.", "Char.", "String."];
    ALONE.contains(&name) || (FAMILIES.iter().any(|f| name.starts_with(f)) && !name.starts_with("Char.Nat."))
}

/// Whether the simproc `name` of Lean's own proves its result (a `simproc`) rather than giving a term that is the
/// same by definition (a `dsimproc`, which `dsimp` runs too).
fn proves(name: &str) -> bool {
    let last = name.rsplit('.').next().unwrap_or(name);
    matches!(
        last,
        "reduceLT" | "reduceLE" | "reduceGT" | "reduceGE" | "reduceEq" | "reduceNe" | "reduceDvd" | "reduceEqDiff" | "reduceBeqDiff" | "reduceBneDiff" | "reduceLeDiff"
            | "reduceSubDiff" | "reduceIte" | "reduceDIte" | "reduceCtorEq" | "reduceDigitCharEq" | "reduceEqDigitChar" | "reduceShiftLeftShiftLeft"
            | "reduceShiftRightShiftRight"
    ) || name.starts_with("ISize.")
        || name == "USize.reduceToNat"
}

/// The families of Lean's own simprocs on the literals of a type.
const LITERAL_FAMILIES: &[&str] = &["Fin.", "BitVec.", "Int8.", "Int16.", "Int32.", "Int64.", "ISize.", "USize.", "Array.", "List.", "Char.Nat."];

/// The simprocs of those families that take two values: both have to be literals.
const ON_TWO_VALUES: &[&str] = &[
    "reduceAdd", "reduceMul", "reduceSub", "reduceDiv", "reduceMod", "reduceAnd", "reduceOr", "reduceXor", "reduceXOr", "reduceLT", "reduceLE", "reduceGT", "reduceGE",
    "reduceEq", "reduceNe", "reduceBEq", "reduceBNe", "reduceSDiv", "reduceUDiv", "reduceSMod", "reduceUMod", "reduceSRem", "reduceSMTSDiv", "reduceSMTUDiv",
    "reduceULT", "reduceULE", "reduceSLT", "reduceSLE", "reduceAppend",
];

impl<C: Core> Elab<C> {
    /// A simproc's name as Lean's sources write it.
    fn simproc_name(&self, name: Name) -> String {
        let names = &self.m.st_ref().names;
        names.display(names.erase_macro_scopes(name)).to_string()
    }

    /// Lean's `mkSimpContext` and `elabSimpArgs` for simprocs: the default ones unless `only`, those of the simproc
    /// sets named in `sets`, and the ones `listed` among the arguments (each with the phase it was given).
    pub(crate) fn lean_meta_simprocs(&mut self, ctx: &mut SimpCtx, only: bool, sets: &[Name], listed: &[(Name, bool)]) -> R<()> {
        // The default set: Lean's own simprocs (recorded under `simp`) and the declared ones (`simprocAttr`).
        let mut wanted: Vec<Name> = Vec::new();
        if !only {
            wanted.push(self.m.n("simp"));
            wanted.push(self.m.n("simprocAttr"));
        }
        wanted.extend_from_slice(sets);
        let chosen: Vec<usize> = {
            let info = self.m.info();
            let active = &self.scope.active;
            info.simprocs
                .iter()
                .enumerate()
                .filter(|(_, s)| wanted.contains(&s.set) && self.m.visible_module(s.module) && s.scope.is_none_or(|ns| active.contains(&ns)))
                .map(|(i, _)| i)
                .collect()
        };
        if !chosen.is_empty() {
            let mut hasher = rustc_hash::FxHasher::default();
            chosen.hash(&mut hasher);
            let key = hasher.finish();
            if !self.simproc_tables.contains_key(&key) {
                let mut table = SimpCtx::new(Vec::new(), ctx.cfg);
                for &i in &chosen {
                    let (name, post, keys, own) = {
                        let s = &self.m.info().simprocs[i];
                        (s.name, s.post, s.keys.clone(), s.module == crate::info::ALWAYS)
                    };
                    let shown = self.simproc_name(name);
                    let native = runs_natively(&shown) && self.m.st_ref().names.simproc_in_force(name);
                    // One that a library declares may be either kind: `dsimp` is taken to run it.
                    let dsimp = !own || !proves(&shown);
                    table.add_lean_simproc(LeanSimproc { name, post, dsimp, native, keys });
                }
                self.simproc_tables.insert(key, (table.lean_simprocs, table.lean_simproc_pre, table.lean_simproc_post));
            }
            let (all, pre, post) = &self.simproc_tables[&key];
            if ctx.lean_simprocs.is_empty() {
                (ctx.lean_simprocs, ctx.lean_simproc_pre, ctx.lean_simproc_post) = (all.clone(), pre.clone(), post.clone());
            } else {
                for simproc in all.iter().cloned().collect::<Vec<_>>() {
                    ctx.add_lean_simproc(simproc);
                }
            }
        }
        for &(name, post) in listed {
            let shown = self.simproc_name(name);
            let native = runs_natively(&shown) && self.m.st_ref().names.simproc_in_force(name);
            let keys = {
                let info = self.m.info();
                info.simprocs.iter().find(|s| s.name == name && self.m.visible_module(s.module)).map(|s| s.keys.clone())
            };
            match keys {
                Some(keys) => ctx.add_lean_simproc(LeanSimproc { name, post, dsimp: !proves(&shown), native, keys }),
                // One declared without a set (`simproc_decl`): what it matches is not recorded.
                None if native => {}
                None => return Err(unsupported(format!("the simproc `{shown}`"))),
            }
        }
        Ok(())
    }

    /// A simproc Shomei does not run, on a term its keys match: passed over when it cannot apply to the term.
    pub(crate) fn lean_meta_simproc(&mut self, h: &LeanSimproc, ctx: &mut SimpCtx, e: Expr) -> R<Step> {
        if !self.m.st_ref().names.simproc_in_force(h.name) {
            if self.may_apply(h, e) {
                self.builtin_known(h.name, || format!("the simproc `{}`", self.simproc_name(h.name)))?;
            }
            return Ok(Step::Continue(None));
        }
        // Mathlib's `existsAndEq` is Shomei's own; `dsimp` does not run it.
        if self.simproc_name(h.name) == "ExistsAndEq.existsAndEq" {
            return self.exists_and_eq(e);
        }
        if self.simproc_name(h.name) == "cancelIso" {
            return self.cancel_iso(e);
        }
        if self.simproc_name(h.name) == "Matrix.cons_val" {
            return self.matrix_cons_val(e);
        }
        let shown = self.simproc_name(h.name);
        if matches!(shown.as_str(), "fieldEq" | "fieldLe" | "fieldLt") {
            return self.field_proc(ctx, e);
        }
        if super::width_procs::is_width_proc(&shown) {
            return self.width_proc(&shown, ctx, e);
        }
        if super::sint_procs::is_sint_proc(&shown) {
            return self.sint_proc(&shown, e);
        }
        if shown.starts_with("Array.") {
            return self.array_proc(&shown, e);
        }
        if let Some(step) = self.library_proc(&shown, ctx, e)? {
            return Ok(step);
        }
        if self.may_apply(h, e) {
            return Err(unsupported(format!("the simproc `{}`", self.simproc_name(h.name))));
        }
        Ok(Step::Continue(None))
    }

    pub(crate) fn lean_meta_dsimproc(&mut self, h: &LeanSimproc, ctx: &mut SimpCtx, e: Expr) -> R<Step> {
        let shown = self.simproc_name(h.name);
        if shown == "ExistsAndEq.existsAndEq" || self.library_proc_proves(&shown) {
            return Ok(Step::Continue(None));
        }
        self.lean_meta_simproc(h, ctx, e)
    }

    /// Mathlib's `Matrix.cons_val` (`Mathlib/Data/Fin/VecNotation.lean`): the entry of `![a, b, …] i` at a literal.
    fn matrix_cons_val(&mut self, e: Expr) -> R<Step> {
        fn cons<C: Core>(me: &mut Elab<C>, e: Expr) -> R<Option<Vec<Expr>>> {
            let e = me.m.whnf_r(e)?;
            let (head, args) = me.head_name_args(e);
            Ok((head == "Matrix.vecCons").then_some(args))
        }
        let pass = Ok(Step::Continue(None));
        let Some(args) = cons(self, e)? else { return pass };
        let &[_, n, x, xs, i] = &args[..] else { return pass };
        let Some(i) = self.int_numeral(i) else { return pass };
        // `matchVecConsPrefix`.
        let (mut elems, mut tail_len, mut tail) = (vec![x], n, xs);
        while let Some(args) = cons(self, tail)? {
            let &[_, n, x, xs] = &args[..] else { break };
            elems.push(x);
            (tail_len, tail) = (n, xs);
        }
        let len = self.whnf_d(tail_len)?;
        let (known, variadic, tail_len) = if let Some(v) = self.raw_nat_lit(len) {
            (v, false, self.of_nat_nat(len))
        } else if let Some((base, offset)) = self.is_offset(len)? {
            let k = self.m.st().nat_lit(offset);
            let k = self.of_nat_nat(k);
            let nat = self.mk_const_app("Nat", &[], &[]);
            let inst = self.mk_const_app("instAddNat", &[], &[]);
            let zero = crate::level::LevelStore::ZERO;
            let inst = self.mk_const_app("instHAdd", &[zero], &[nat, inst]);
            (BigUint::from(offset), true, self.mk_const_app("HAdd.hAdd", &[zero, zero, zero], &[nat, nat, nat, inst, base, k]))
        } else {
            (BigUint::default(), true, tail_len)
        };
        let total = BigInt::from(known + BigUint::from(elems.len()));
        let at = if variadic {
            if i.is_negative() || i >= total {
                return pass;
            }
            i
        } else {
            i.mod_floor(&total)
        };
        let at = at.magnitude().clone();
        if at < BigUint::from(elems.len()) {
            let found = elems[at.to_usize().expect("an index below a length")];
            return Ok(Step::Continue(Some(SRes::same(found))));
        }
        let zero = crate::level::LevelStore::ZERO;
        let nat = self.mk_const_app("Nat", &[], &[]);
        let inst = self.mk_const_app("Nat.instMulZeroClass", &[], &[]);
        let inst = self.mk_const_app("MulZeroClass.toZero", &[zero], &[nat, inst]);
        let ne_zero = self.mk_const_app("NeZero", &[zero], &[nat, inst, tail_len]);
        let Some(ne_zero) = self.m.synth_instance(ne_zero)? else { return crate::meta::err("failed to synthesize") };
        let lit = self.m.mk_nat_big(at - BigUint::from(elems.len()));
        let fin = self.mk_const_app("Fin", &[], &[tail_len]);
        let inst = self.mk_const_app("Fin.instOfNat", &[], &[tail_len, ne_zero, lit]);
        let index = self.mk_const_app("OfNat.ofNat", &[zero], &[fin, lit, inst]);
        Ok(Step::Continue(Some(SRes::same(self.m.st().app(tail, index)))))
    }

    /// The numeral of a raw literal of `Nat`.
    fn of_nat_nat(&mut self, lit: Expr) -> Expr {
        let nat = self.mk_const_app("Nat", &[], &[]);
        let inst = self.mk_const_app("instOfNatNat", &[], &[lit]);
        self.mk_const_app("OfNat.ofNat", &[crate::level::LevelStore::ZERO], &[nat, lit, inst])
    }

    /// `Expr.int?`: a numeral, or the negation of a positive one, of any type.
    fn int_numeral(&self, e: Expr) -> Option<BigInt> {
        let nat = |e: Expr| {
            let (head, a) = self.head_name_args(e);
            if head == "OfNat.ofNat" && a.len() == 3 { self.raw_nat_lit(a[1]) } else { None }
        };
        let (head, a) = self.head_name_args(e);
        if head == "Neg.neg" && a.len() == 3 {
            return nat(a[2]).filter(|n| !n.is_zero()).map(|n| -BigInt::from(n));
        }
        nat(e).map(BigInt::from)
    }

    /// Whether the simproc `h`, which Shomei does not run, could apply to `e`.  One of Lean's own on the literals
    /// of a type applies when its values are literals: both, for an operation on two; one of the arguments, for the
    /// others.  Any other is taken to apply to whatever its keys match.
    fn may_apply(&mut self, h: &LeanSimproc, e: Expr) -> bool {
        let shown = self.simproc_name(h.name);
        if !LITERAL_FAMILIES.iter().any(|f| shown.starts_with(f)) {
            return true;
        }
        let args = self.m.st_ref().app_args(e).1.to_vec();
        let last = shown.rsplit('.').next().unwrap_or_default();
        if ON_TWO_VALUES.contains(&last) && args.len() >= 2 {
            return args[args.len() - 2..].iter().all(|&x| self.is_value_literal(x));
        }
        args.iter().any(|&x| self.is_value_literal(x))
    }

    /// Whether `e` is written as a value: a literal, a numeral or its negation, a `BitVec`, `Char` or `Fin` of a
    /// literal, a list or an array written out.
    fn is_value_literal(&self, mut e: Expr) -> bool {
        let st = self.m.st_ref();
        while let E::MData(_, inner) = st.get(e) {
            e = inner;
        }
        if matches!(st.get(e), E::Nat(_) | E::BigNat(_) | E::Str(_)) {
            return true;
        }
        let (f, a) = st.app_args(e);
        let Some(c) = st.const_name(f) else { return false };
        let raw = |x: Expr| matches!(st.get(x), E::Nat(_) | E::BigNat(_));
        match (st.names.display(c).as_ref(), a.len()) {
            ("OfNat.ofNat", 3) => raw(a[1]),
            ("Neg.neg", 3) => self.is_value_literal(a[2]),
            ("BitVec.ofNat", 2) | ("Fin.ofNat", 3) => self.is_value_literal(*a.last().unwrap()),
            ("BitVec.ofNatLT", 3) | ("Fin.mk", 3) => self.is_value_literal(a[1]),
            ("Char.ofNat", 1) | ("Int.ofNat", 1) | ("Int.negSucc", 1) => self.is_value_literal(a[0]),
            ("List.nil", _) | ("List.cons", _) | ("Array.mk", _) | ("List.toArray", _) => true,
            _ => false,
        }
    }

    /// `Fin.isValue`, `BitVec.isValue` and `BitVec.reduceOfNat`: a numeral of `Fin n` or `BitVec n` with `n` a
    /// literal is done, in its normal form (`Fin`: the value below `n`; `BitVec`: `BitVec.ofNat n v`, as
    /// `bitVecOfNat` is on by default).
    pub(super) fn width_literal_dsimproc(&mut self, ctx: &SimpCtx, e: Expr) -> R<Option<Step>> {
        let (f, a) = {
            let (f, a) = self.m.st_ref().app_args(e);
            (f, a.to_vec())
        };
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(None) };
        let head = self.m.st_ref().names.display(c).to_string();
        let done = |e: Expr| Ok(Some(Step::Done(SRes::same(e))));
        if head == "BitVec.ofNat" && a.len() == 2 {
            if !self.simproc_on(ctx, "BitVec.reduceOfNat") {
                return Ok(None);
            }
            let (Some(v), Some(n)) = (self.lit_nat_value(a[1]), self.lit_nat_value(a[0])) else { return Ok(None) };
            let Some(width) = n.to_usize() else { return Ok(None) };
            let wrapped = &v % (BigUint::one() << width);
            if wrapped == v {
                return Ok(None);
            }
            let value = self.nat_expr(wrapped);
            let width = self.nat_expr(n);
            return done(self.mk_const_app("BitVec.ofNat", &[], &[width, value]));
        }
        if head != "OfNat.ofNat" || a.len() != 3 {
            return Ok(None);
        }
        let Some(m) = self.raw_nat_lit(a[1]) else { return Ok(None) };
        // `getOfNatValue?`: the type at default transparency, `Fin n` or `BitVec n` with `n` a literal.
        let ty = self.m.with_transparency(crate::meta::Transparency::Default, |m| m.whnf(a[0]))?;
        let (tf, ta) = {
            let (tf, ta) = self.m.st_ref().app_args(ty);
            (tf, ta.to_vec())
        };
        let family = self.m.st_ref().const_name(tf).map(|c| self.m.st_ref().names.display(c).to_string());
        let family = match (family.as_deref(), ta.len()) {
            (Some("Fin"), 1) => "Fin",
            (Some("BitVec"), 1) => "BitVec",
            _ => return Ok(None),
        };
        if !self.simproc_on(ctx, &format!("{family}.isValue")) {
            return Ok(None);
        }
        let size = self.m.with_transparency(crate::meta::Transparency::Default, |m| m.whnf(ta[0]))?;
        let Some(n) = self.lit_nat_value(size) else { return Ok(None) };
        if family == "Fin" {
            if n == BigUint::from(0u32) {
                return Ok(None);
            }
            if m < n {
                return done(e);
            }
            return done(self.fin_expr(n.clone(), m % n));
        }
        let Some(width) = n.to_usize() else { return Ok(None) };
        let value = self.nat_expr(m % (BigUint::one() << width));
        let width = self.nat_expr(n);
        done(self.mk_const_app("BitVec.ofNat", &[], &[width, value]))
    }

    pub(in crate::elab) fn raw_nat_lit(&self, e: Expr) -> Option<BigUint> {
        let st = self.m.st_ref();
        match st.get(e) {
            E::Nat(k) => Some(BigUint::from(k)),
            E::BigNat(i) => Some(st.ex.bignats[i as usize].clone()),
            _ => None,
        }
    }
}
