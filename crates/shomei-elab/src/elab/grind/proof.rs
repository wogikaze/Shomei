//! Proofs of the equalities of a class, read off its transitivity edges (Lean's `Grind/Proof.lean`).
#![forbid(unsafe_code)]
use super::{Grind, Prf};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::congr::HCongr;
use crate::expr::{BI, E, Expr};
use crate::info::CongrArgKind;
use crate::meta::{R, Transparency as T, err};
use std::sync::Arc;

impl<C: Core> Elab<C> {
    /// `mkEqProof`: a proof of `a = b`, terms of one class and one type.
    pub(super) fn gr_eq_proof(&mut self, g: &mut Grind, a: Expr, b: Expr) -> R<Expr> {
        if !self.gr_same_type(g, a, b)? {
            return err("internal `grind` error, `mkEqProof` invoked with terms of different types");
        }
        self.gr_proof_core(g, a, b, false)
    }

    /// `mkHEqProof`.
    pub(super) fn gr_heq_proof(&mut self, g: &mut Grind, a: Expr, b: Expr) -> R<Expr> {
        self.gr_proof_core(g, a, b, true)
    }

    /// `mkEqTrueProof`.
    pub(super) fn gr_true_proof(&mut self, g: &mut Grind, a: Expr) -> R<Expr> {
        let t = g.sym.shared.true_;
        self.gr_eq_proof(g, a, t)
    }

    pub(super) fn gr_false_proof(&mut self, g: &mut Grind, a: Expr) -> R<Expr> {
        let f = g.sym.shared.false_;
        self.gr_eq_proof(g, a, f)
    }

    pub(super) fn gr_btrue_proof(&mut self, g: &mut Grind, a: Expr) -> R<Expr> {
        let t = g.sym.shared.btrue;
        self.gr_eq_proof(g, a, t)
    }

    pub(super) fn gr_bfalse_proof(&mut self, g: &mut Grind, a: Expr) -> R<Expr> {
        let f = g.sym.shared.bfalse;
        self.gr_eq_proof(g, a, f)
    }

    /// A proof of `a` itself, equal to `True`.
    pub(super) fn gr_of_true(&mut self, g: &mut Grind, a: Expr) -> R<Expr> {
        let h = self.gr_true_proof(g, a)?;
        Ok(self.mk_const_app("of_eq_true", &[], &[a, h]))
    }

    /// A proof of `¬a`, `a` equal to `False`.
    pub(super) fn gr_of_false(&mut self, g: &mut Grind, a: Expr) -> R<Expr> {
        let h = self.gr_false_proof(g, a)?;
        Ok(self.mk_const_app("of_eq_false", &[], &[a, h]))
    }

    pub(super) fn gr_refl(&mut self, g: &mut Grind, a: Expr, heq: bool) -> R<Expr> {
        let t = self.gr_infer(g, a)?;
        let u = self.gr_level(g, t)?;
        Ok(self.mk_const_app(if heq { "HEq.refl" } else { "Eq.refl" }, &[u], &[t, a]))
    }

    /// `h : a = b` and `k : b = c` make `a = c` (or heterogeneous ones).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn gr_trans(&mut self, g: &mut Grind, a: Expr, b: Expr, c: Expr, h: Expr, k: Expr, heq: bool) -> R<Expr> {
        let t = self.gr_infer(g, a)?;
        let u = self.gr_level(g, t)?;
        if heq {
            let (s, r) = (self.gr_infer(g, b)?, self.gr_infer(g, c)?);
            return Ok(self.mk_const_app("HEq.trans", &[u], &[t, s, r, a, b, c, h, k]));
        }
        Ok(self.mk_const_app("Eq.trans", &[u], &[t, a, b, c, h, k]))
    }

    pub(super) fn gr_symm(&mut self, g: &mut Grind, a: Expr, b: Expr, h: Expr, heq: bool) -> R<Expr> {
        let t = self.gr_infer(g, a)?;
        let u = self.gr_level(g, t)?;
        if heq {
            let s = self.gr_infer(g, b)?;
            return Ok(self.mk_const_app("HEq.symm", &[u], &[t, s, a, b, h]));
        }
        Ok(self.mk_const_app("Eq.symm", &[u], &[t, a, b, h]))
    }

    pub(super) fn gr_heq_of_eq(&mut self, g: &mut Grind, a: Expr, b: Expr, h: Expr) -> R<Expr> {
        let t = self.gr_infer(g, a)?;
        let u = self.gr_level(g, t)?;
        Ok(self.mk_const_app("heq_of_eq", &[u], &[t, a, b, h]))
    }

    pub(super) fn gr_eq_of_heq(&mut self, g: &mut Grind, a: Expr, b: Expr, h: Expr) -> R<Expr> {
        let t = self.gr_infer(g, a)?;
        let u = self.gr_level(g, t)?;
        Ok(self.mk_const_app("eq_of_heq", &[u], &[t, a, b, h]))
    }

    fn gr_common(&self, g: &Grind, lhs: Expr, rhs: Expr) -> Expr {
        let mut seen = rustc_hash::FxHashSet::default();
        let mut cur = lhs;
        loop {
            seen.insert(cur);
            match g.g.n(cur).target {
                Some((t, _)) => cur = t,
                None => break,
            }
        }
        let mut cur = rhs;
        loop {
            if seen.contains(&cur) {
                return cur;
            }
            match g.g.n(cur).target {
                Some((t, _)) => cur = t,
                None => return cur,
            }
        }
    }

    /// `mkEqProofCore`.
    fn gr_proof_core(&mut self, g: &mut Grind, lhs: Expr, rhs: Expr, heq: bool) -> R<Expr> {
        if lhs == rhs {
            return self.gr_refl(g, lhs, heq);
        }
        self.with_inc_rec_depth(|me| {
            let (l, r) = (g.g.n(lhs), g.g.n(rhs));
            if l.root != r.root {
                return err("internal `grind` error, `mkEqProof` invoked with terms of different classes");
            }
            let class_heq = g.g.n(l.root).heq_proofs;
            let common = me.gr_common(g, lhs, rhs);
            // From `lhs` to the common term.
            let mut acc: Option<Expr> = None;
            let mut cur = lhs;
            while cur != common {
                let n = g.g.n(cur);
                let Some((target, prf)) = n.target else { return err("internal `grind` error, broken class") };
                let h = me.gr_realize(g, cur, target, prf, n.flipped, class_heq)?;
                acc = Some(match acc {
                    Some(a) => me.gr_trans(g, lhs, cur, target, a, h, class_heq)?,
                    None => h,
                });
                cur = target;
            }
            // And on to `rhs`.
            let mut path = Vec::new();
            let mut cur = rhs;
            while cur != common {
                let n = g.g.n(cur);
                let Some((target, prf)) = n.target else { return err("internal `grind` error, broken class") };
                path.push((target, cur, prf, n.flipped));
                cur = target;
            }
            for &(from, to, prf, flipped) in path.iter().rev() {
                let h = me.gr_realize(g, from, to, prf, !flipped, class_heq)?;
                acc = Some(match acc {
                    Some(a) => me.gr_trans(g, lhs, from, to, a, h, class_heq)?,
                    None => h,
                });
            }
            let Some(h) = acc else { return err("internal `grind` error, broken class") };
            if heq == class_heq {
                Ok(h)
            } else if heq {
                me.gr_heq_of_eq(g, lhs, rhs, h)
            } else {
                me.gr_eq_of_heq(g, lhs, rhs, h)
            }
        })
    }

    /// `realizeEqProof`: the proof `prf` of an edge, made one of `lhs = rhs` (`flipped`: it is of `rhs = lhs`).
    fn gr_realize(&mut self, g: &mut Grind, lhs: Expr, rhs: Expr, prf: Prf, flipped: bool, heq: bool) -> R<Expr> {
        match prf {
            Prf::Congr => self.gr_congr_proof(g, lhs, rhs, heq),
            Prf::EqCongrSymm => {
                let r = self.gr_eq_congr_symm_proof(g, lhs, rhs)?;
                if heq { self.gr_heq_of_eq(g, lhs, rhs, r) } else { Ok(r) }
            }
            Prf::Term(h, h_heq) => {
                let (a, b) = if flipped { (rhs, lhs) } else { (lhs, rhs) };
                let h = if heq && !h_heq { self.gr_heq_of_eq(g, a, b, h)? } else { h };
                if flipped { self.gr_symm(g, a, b, h, heq) } else { Ok(h) }
            }
        }
    }

    fn gr_of_heq_if(&mut self, g: &mut Grind, a: Expr, b: Expr, h: Expr, heq: bool) -> R<Expr> {
        if heq { Ok(h) } else { self.gr_eq_of_heq(g, a, b, h) }
    }

    /// `mkCongrProof`.
    fn gr_congr_proof(&mut self, g: &mut Grind, lhs: Expr, rhs: Expr, heq: bool) -> R<Expr> {
        if let (E::Pi(_, _, p1, q1), E::Pi(_, _, p2, q2)) = (self.m.st_ref().get(lhs), self.m.st_ref().get(rhs)) {
            let (u, v) = (self.gr_level(g, p1)?, self.gr_level(g, q1)?);
            let hp = self.gr_proof_core(g, p1, p2, false)?;
            let hq = self.gr_proof_core(g, q1, q2, false)?;
            let r = self.mk_const_app("implies_congr", &[u, v], &[p1, p2, q1, q2, hp, hq]);
            return if heq { self.gr_heq_of_eq(g, lhs, rhs, r) } else { Ok(r) };
        }
        if g.g.n(lhs).fun_cc {
            return self.gr_congr_proof_fun_cc(g, lhs, rhs, heq);
        }
        let (f, a) = self.m.st_ref().app_args(lhs);
        let (f2, b) = self.m.st_ref().app_args(rhs);
        let n = a.len();
        if b.len() != n {
            return err("internal `grind` error, congruent terms of different arities");
        }
        let (c, c2) = (self.m.st_ref().const_name(f), self.m.st_ref().const_name(f2));
        if n == 2 && c == c2 && (c == Some(g.n.nested_proof) || c == Some(g.n.nested_decidable)) {
            let h = self.gr_proof_core(g, a[0], b[0], false)?;
            let thm = if c == Some(g.n.nested_proof) { "Lean.Grind.nestedProof_congr" } else { "Lean.Grind.nestedDecidable_congr" };
            let h = self.mk_const_app(thm, &[], &[a[0], b[0], h, a[1], b[1]]);
            return self.gr_of_heq_if(g, lhs, rhs, h, heq);
        }
        if n == 3 && c == Some(self.m.k().eq) && c2 == c {
            let r = self.gr_eq_congr_proof(g, lhs, rhs)?;
            return if heq { self.gr_heq_of_eq(g, lhs, rhs, r) } else { Ok(r) };
        }
        if f == f2 && self.gr_congr_default(f, &a, &b)? {
            let mut acc: Option<Expr> = None;
            let mut l = f;
            for i in 0..n {
                let next = if a[i] == b[i] {
                    match acc {
                        Some(h) => Some(self.mk_congr_fun(h, a[i])?),
                        None => None,
                    }
                } else {
                    let h = self.gr_proof_core(g, a[i], b[i], false)?;
                    Some(match acc {
                        Some(k) => self.mk_congr(k, h)?,
                        None => self.mk_congr_arg(l, h)?,
                    })
                };
                acc = next;
                l = self.m.st().app(l, a[i]);
            }
            let Some(r) = acc else { return self.gr_refl(g, lhs, heq) };
            return if heq { self.gr_heq_of_eq(g, lhs, rhs, r) } else { Ok(r) };
        }
        self.gr_hcongr_proof(g, lhs, rhs, heq)
    }

    /// `isCongrDefaultProofTarget`: no later parameter depends on an argument that differs.
    fn gr_congr_default(&mut self, f: Expr, a: &[Expr], b: &[Expr]) -> R<bool> {
        let info = self.param_deps(f, a.len())?;
        Ok((0..a.len()).all(|i| a[i] == b[i] || info.get(i).is_some_and(|p| !p.fwd)))
    }

    fn gr_eq_congr_proof(&mut self, g: &mut Grind, lhs: Expr, rhs: Expr) -> R<Expr> {
        self.gr_eq_congr(g, lhs, rhs, false)
    }

    fn gr_eq_congr_symm_proof(&mut self, g: &mut Grind, lhs: Expr, rhs: Expr) -> R<Expr> {
        self.gr_eq_congr(g, lhs, rhs, true)
    }

    fn gr_eq_congr(&mut self, g: &mut Grind, lhs: Expr, rhs: Expr, symm: bool) -> R<Expr> {
        let (Some((t1, a1, b1)), Some((t2, a2, b2))) = (self.eq_args(lhs), self.eq_args(rhs)) else {
            return err("internal `grind` error, equalities expected");
        };
        let u = self.gr_level(g, t1)?;
        let (x, y) = if symm { (b2, a2) } else { (a2, b2) };
        let same = t1 == t2;
        let h1 = self.gr_proof_core(g, a1, x, !same)?;
        let h2 = self.gr_proof_core(g, b1, y, !same)?;
        Ok(if same {
            self.mk_const_app(if symm { "Lean.Grind.eq_congr'" } else { "Lean.Grind.eq_congr" }, &[u], &[t1, a1, b1, a2, b2, h1, h2])
        } else {
            self.mk_const_app(if symm { "Lean.Grind.heq_congr'" } else { "Lean.Grind.heq_congr" }, &[u], &[t1, t2, a1, b1, a2, b2, h1, h2])
        })
    }

    fn gr_hcongr_thm(&mut self, g: &mut Grind, f: Expr, n: usize) -> R<Arc<HCongr>> {
        if let Some(t) = g.memo.hcongr.get(&(f, n as u32)) {
            return Ok(t.clone());
        }
        let t = Arc::new(self.at_transparency(T::Default, |me| me.mk_hcongr(f, n))?);
        g.memo.hcongr.insert((f, n as u32), t.clone());
        Ok(t)
    }

    fn gr_hcongr_apply(&mut self, g: &mut Grind, thm: &HCongr, a: &[Expr], b: &[Expr]) -> R<Expr> {
        let mut args = Vec::with_capacity(a.len() * 3);
        for i in 0..a.len() {
            let h = self.gr_proof_core(g, a[i], b[i], thm.kinds[i] == CongrArgKind::HEq)?;
            args.extend([a[i], b[i], h]);
        }
        Ok(self.m.st().apps(thm.proof, &args))
    }

    /// `mkHCongrProof`.
    fn gr_hcongr_proof(&mut self, g: &mut Grind, lhs: Expr, rhs: Expr, heq: bool) -> R<Expr> {
        let (f, a) = self.m.st_ref().app_args(lhs);
        let (f2, b) = self.m.st_ref().app_args(rhs);
        if self.param_deps(f, a.len())?.len() < a.len() {
            // `findCommonPrefix`: the longest common prefix, applied to the arguments after it.
            let k = (0..=a.len()).rev().find(|&k| f == f2 && a[..k] == b[..k]);
            let Some(k) = k else {
                return err("`grind` currently cannot build congruence proofs for over-applied terms");
            };
            let p = self.m.st().apps(f, &a[..k]);
            let Ok(thm) = self.gr_hcongr_thm(g, p, a.len() - k) else {
                return err("`grind` currently cannot build congruence proofs for over-applied terms");
            };
            let h = self.gr_hcongr_apply(g, &thm, &a[k..], &b[k..])?;
            return self.gr_of_heq_if(g, lhs, rhs, h, heq);
        }
        self.gr_hcongr_proof2(g, f, f2, a.len(), lhs, rhs, heq)
    }

    /// `mkHCongrProof'`: `lhs = f a₁ … aₙ` and `rhs = f2 b₁ … bₙ` with `f = f2`.
    #[allow(clippy::too_many_arguments)]
    fn gr_hcongr_proof2(&mut self, g: &mut Grind, f: Expr, f2: Expr, n: usize, lhs: Expr, rhs: Expr, heq: bool) -> R<Expr> {
        let thm = self.gr_hcongr_thm(g, f, n)?;
        let (a, b) = (self.gr_last_args(lhs, n), self.gr_last_args(rhs, n));
        let h = self.gr_hcongr_apply(g, &thm, &a, &b)?;
        let h = if f == f2 {
            h
        } else {
            let saved = self.m.lctx();
            let ft = self.m.infer(f)?;
            let xn = self.m.n("x");
            let x = self.m.push_local(xn, ft, None, BI::Default, false);
            let r = self.m.st().apps(x, &b);
            let motive = (|| {
                let (t, s) = (self.m.infer(lhs)?, self.m.infer(r)?);
                let u = self.m.get_level(t)?;
                let body = self.mk_const_app("HEq", &[u], &[t, lhs, s, r]);
                self.m.mk_lambda(&[x], body)
            })();
            self.m.set_lctx(saved);
            let motive = motive?;
            let fe = self.gr_proof_core(g, f, f2, false)?;
            let v = self.m.get_level(ft)?;
            self.mk_const_app("Eq.ndrec", &[crate::level::LevelStore::ZERO, v], &[ft, f, motive, h, f2, fe])
        };
        self.gr_of_heq_if(g, lhs, rhs, h, heq)
    }

    fn gr_last_args(&self, e: Expr, n: usize) -> Vec<Expr> {
        let a = self.m.st_ref().app_args(e).1;
        a[a.len() - n..].to_vec()
    }

    /// `mkCongrProofFunCC`: the shortest suffix of arguments whose functions have the same type.
    fn gr_congr_proof_fun_cc(&mut self, g: &mut Grind, lhs: Expr, rhs: Expr, heq: bool) -> R<Expr> {
        let (mut a, mut b, mut n) = (lhs, rhs, 0);
        loop {
            let (E::App(f, _), E::App(f2, _)) = (self.m.st_ref().get(a), self.m.st_ref().get(b)) else {
                return err("internal `grind` error, applications expected");
            };
            n += 1;
            if f == f2 || self.gr_same_type(g, f, f2)? {
                return self.gr_hcongr_proof2(g, f, f2, n, lhs, rhs, heq);
            }
            (a, b) = (f, f2);
        }
    }
}
