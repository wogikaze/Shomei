//! The proofs of associative operators (`Lean/Meta/Tactic/Grind/AC/Proof.lean`): each step is a theorem whose side
//! condition the kernel computes on words. The variables a proof does not use are left out of its context.
#![forbid(unsafe_code)]
use super::Grind;
use super::ac::{AE, Cn, H, OpInfo, Seq, Var};
use super::arith::ring_proof::Ren;
use crate::core::Core;
use crate::elab::Elab;
use crate::expr::Expr;
use crate::meta::{R, err};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeSet;
use std::sync::Arc;

/// The variables a proof speaks of.
#[derive(Default)]
struct Used {
    vars: BTreeSet<Var>,
    seen: FxHashSet<*const Cn>,
}

impl Used {
    fn seq(&mut self, s: &Seq) {
        self.vars.extend(s.0.iter().copied());
    }
    fn expr(&mut self, e: &AE) {
        match e {
            AE::Var(x) => {
                self.vars.insert(*x);
            }
            AE::Op(a, b) => {
                self.expr(a);
                self.expr(b);
            }
        }
    }
    fn walk(&mut self, c: &Arc<Cn>) {
        let mut todo = vec![c.clone()];
        while let Some(c) = todo.pop() {
            if !self.seen.insert(Arc::as_ptr(&c)) {
                continue;
            }
            self.seq(&c.lhs);
            self.seq(&c.rhs);
            match &c.h {
                H::Core(_, _, a, b) => {
                    self.expr(a);
                    self.expr(b);
                }
                H::Refl(s) => self.seq(s),
                H::EraseDup(d) | H::Erase0(d) | H::Swap(d) | H::EraseDupRhs(d) | H::Erase0Rhs(d) => todo.push(d.clone()),
                H::AcIdempotent(x, d) | H::HeadIdempotent(x, d) | H::TailIdempotent(x, d) => {
                    self.vars.insert(*x);
                    todo.push(d.clone());
                }
                // The words of these are parts of the words of what they are from.
                H::SimpExact(_, a, b) | H::SimpAc(_, _, a, b) | H::SimpSuffix(_, _, a, b) | H::SimpPrefix(_, _, a, b) => {
                    todo.extend([a.clone(), b.clone()]);
                }
                H::SimpMiddle(_, _, _, a, b) | H::SuperposeAc(_, _, _, a, b) | H::Superpose(_, _, _, a, b) => {
                    todo.extend([a.clone(), b.clone()]);
                }
            }
        }
    }
}

/// `ProofM`.
struct Cx {
    i: Arc<OpInfo>,
    ren: Ren,
    ctx: Expr,
    memo: FxHashMap<*const Cn, Expr>,
}

/// The instances a theorem asks for after the context.
#[derive(Clone, Copy)]
enum Pre {
    None,
    A,
    AC,
    /// With the unit.
    AI,
    /// With idempotence.
    AD,
    ACD,
}

impl<C: Core> Elab<C> {
    /// `withProofContext`.
    fn ap_cx(&mut self, g: &Grind, o: usize, mut used: Used) -> Cx {
        let i = g.g.ac.ops[o].i.clone();
        if i.neutral.is_some() {
            used.vars.insert(0);
        }
        let ren = Ren::new(used.vars);
        let xs: Vec<Expr> = ren.vars().map(|x| g.g.ac.ops[o].vars[x as usize]).collect();
        let xs: Vec<Expr> = xs.into_iter().map(|x| self.mk_const_app("PLift.up", &[i.u], &[i.ty, x])).collect();
        let ty = self.mk_const_app("PLift", &[i.u], &[i.ty]);
        let vars = self.ga_rarray(i.u, ty, &xs, xs[0]);
        let ctx = self.mk_const_app("Lean.Grind.AC.Context.mk", &[i.u], &[i.ty, vars, i.op]);
        Cx { i, ren, ctx, memo: FxHashMap::default() }
    }

    /// A theorem of `Lean.Grind.AC`, with the arguments after the instances.
    fn ap(&mut self, cx: &Cx, thm: &str, pre: Pre, args: &[Expr]) -> R<Expr> {
        let i = &cx.i;
        let insts: &[Option<Expr>] = match pre {
            Pre::None => &[],
            Pre::A => &[Some(i.assoc)],
            Pre::AC => &[Some(i.assoc), i.comm],
            Pre::AI => &[Some(i.assoc), i.neutral],
            Pre::AD => &[Some(i.assoc), i.idempotent],
            Pre::ACD => &[Some(i.assoc), i.comm, i.idempotent],
        };
        let Some(insts) = insts.iter().copied().collect::<Option<Vec<_>>>() else {
            return err("`grind` internal error, an instance of the operator is missing");
        };
        let a = [&[i.ty, cx.ctx], &insts[..], args].concat();
        Ok(self.mk_const_app(&format!("Lean.Grind.AC.{thm}"), &[i.u], &a))
    }

    /// The theorem of a normalization, which depends on what the operator is.
    fn ap_norm(&mut self, cx: &Cx, thm: &str, args: &[Expr]) -> R<Expr> {
        let i = &cx.i;
        let suffix = match (i.comm.is_some(), i.neutral.is_some()) {
            (false, false) => "a",
            (false, true) => "ai",
            (true, false) => "ac",
            (true, true) => "aci",
        };
        let mut a = vec![i.ty, cx.ctx, i.assoc];
        a.extend(i.comm);
        a.extend(i.neutral);
        a.extend_from_slice(args);
        Ok(self.mk_const_app(&format!("Lean.Grind.AC.{thm}_{suffix}"), &[i.u], &a))
    }

    /// `ofSeq`.
    fn ap_seq(&mut self, cx: &Cx, s: &Seq) -> Expr {
        let mut r = None;
        for &x in s.0.iter().rev() {
            let x = self.m.st().nat_lit(cx.ren.var(x).into());
            r = Some(match r {
                None => self.mk_const_app("Lean.Grind.AC.Seq.var", &[], &[x]),
                Some(r) => self.mk_const_app("Lean.Grind.AC.Seq.cons", &[], &[x, r]),
            });
        }
        r.expect("a word has a letter")
    }

    /// `ofExpr`.
    fn ap_expr(&mut self, cx: &Cx, e: &AE) -> Expr {
        match e {
            AE::Var(x) => {
                let x = self.m.st().nat_lit(cx.ren.var(*x).into());
                self.mk_const_app("Lean.Grind.AC.Expr.var", &[], &[x])
            }
            AE::Op(a, b) => {
                let (a, b) = (self.ap_expr(cx, a), self.ap_expr(cx, b));
                self.mk_const_app("Lean.Grind.AC.Expr.op", &[], &[a, b])
            }
        }
    }

    /// `EqCnstr.toExprProof` and `DiseqCnstr.toExprProof`.
    fn ap_proof(&mut self, g: &mut Grind, cx: &mut Cx, c: &Arc<Cn>) -> R<Expr> {
        let key = Arc::as_ptr(c);
        if let Some(&h) = cx.memo.get(&key) {
            return Ok(h);
        }
        let h = self.with_inc_rec_depth(|me| me.ap_proof_go(g, cx, c))?;
        cx.memo.insert(key, h);
        Ok(h)
    }

    fn ap_proof_go(&mut self, g: &mut Grind, cx: &mut Cx, c: &Arc<Cn>) -> R<Expr> {
        let rfl = self.gr_eager_true();
        let kind = if c.ne { "diseq" } else { "eq" };
        let (l, r) = (self.ap_seq(cx, &c.lhs), self.ap_seq(cx, &c.rhs));
        // The steps from one constraint.
        let one = match &c.h {
            H::EraseDup(d) | H::Erase0(d) | H::Swap(d) | H::EraseDupRhs(d) | H::Erase0Rhs(d) => Some(d),
            H::AcIdempotent(_, d) | H::HeadIdempotent(_, d) | H::TailIdempotent(_, d) => Some(d),
            _ => None,
        };
        if let Some(d) = one {
            let h = self.ap_proof(g, cx, d)?;
            let (l1, r1) = (self.ap_seq(cx, &d.lhs), self.ap_seq(cx, &d.rhs));
            let x = |me: &mut Self, x: Var| me.m.st().nat_lit(cx.ren.var(x).into());
            return match &c.h {
                H::EraseDup(_) => self.ap(cx, &format!("{kind}_erase_dup"), Pre::AD, &[l1, r1, l, r, rfl, h]),
                H::Erase0(_) => self.ap(cx, &format!("{kind}_erase0"), Pre::AI, &[l1, r1, l, r, rfl, h]),
                H::EraseDupRhs(_) => self.ap(cx, "eq_erase_dup_rhs", Pre::AD, &[l1, r1, r, rfl, h]),
                H::Erase0Rhs(_) => self.ap(cx, "eq_erase0_rhs", Pre::AI, &[l1, r1, r, rfl, h]),
                H::AcIdempotent(y, _) => {
                    let y = x(self, *y);
                    self.ap(cx, "superpose_ac_idempotent", Pre::ACD, &[y, l1, r1, r, rfl, h])
                }
                H::HeadIdempotent(y, _) => {
                    let y = x(self, *y);
                    self.ap(cx, "superpose_head_idempotent", Pre::AD, &[y, l1, r1, r, rfl, h])
                }
                H::TailIdempotent(y, _) => {
                    let y = x(self, *y);
                    self.ap(cx, "superpose_tail_idempotent", Pre::AD, &[y, l1, r1, r, rfl, h])
                }
                _ => self.ap(cx, "eq_orient", Pre::None, &[l1, r1, h]),
            };
        }
        let (c1, c2) = match &c.h {
            H::Core(a, b, ea, eb) => {
                let h = if c.ne {
                    match self.gr_diseq_proof(g, *a, *b)? {
                        Some(h) => h,
                        None => return err("internal `grind` error, failed to build disequality proof"),
                    }
                } else {
                    self.gr_eq_proof(g, *a, *b)?
                };
                let (ea, eb) = (self.ap_expr(cx, ea), self.ap_expr(cx, eb));
                return self.ap_norm(cx, &format!("{kind}_norm"), &[ea, eb, l, r, rfl, h]);
            }
            H::SimpExact(_, a, b) | H::SimpAc(_, _, a, b) | H::SimpSuffix(_, _, a, b) | H::SimpPrefix(_, _, a, b) => (a, b),
            H::SimpMiddle(_, _, _, a, b) | H::SuperposeAc(_, _, _, a, b) | H::Superpose(_, _, _, a, b) => (a, b),
            H::Refl(s) => {
                let s = self.ap_seq(cx, s);
                return self.ap(cx, "refl", Pre::None, &[s]);
            }
            _ => return err("internal error: a step from one constraint"),
        };
        let (h1, h2) = (self.ap_proof(g, cx, c1)?, self.ap_proof(g, cx, c2)?);
        let (l1, r1) = (self.ap_seq(cx, &c1.lhs), self.ap_seq(cx, &c1.rhs));
        let (l2, r2) = (self.ap_seq(cx, &c2.lhs), self.ap_seq(cx, &c2.rhs));
        let side = |left: bool| if left { ("lhs", l) } else { ("rhs", r) };
        match &c.h {
            H::SimpExact(left, ..) => {
                let other = if *left { r2 } else { l2 };
                self.ap(cx, &format!("{kind}_simp_{}_exact", side(*left).0), Pre::None, &[l1, r1, other, h1, h2])
            }
            H::SimpAc(left, s, ..) => {
                let ((name, new), s) = (side(*left), self.ap_seq(cx, s));
                self.ap(cx, &format!("{kind}_simp_{name}_ac"), Pre::AC, &[s, l1, r1, l2, r2, new, rfl, h1, h2])
            }
            H::SimpSuffix(left, s, ..) => {
                let ((name, new), s) = (side(*left), self.ap_seq(cx, s));
                self.ap(cx, &format!("{kind}_simp_{name}_suffix"), Pre::A, &[l1, r1, s, l2, r2, new, rfl, h1, h2])
            }
            H::SimpPrefix(left, s, ..) => {
                let ((name, new), s) = (side(*left), self.ap_seq(cx, s));
                self.ap(cx, &format!("{kind}_simp_{name}_prefix"), Pre::A, &[l1, r1, s, l2, r2, new, rfl, h1, h2])
            }
            H::SimpMiddle(left, p, s, ..) => {
                let ((name, new), p, s) = (side(*left), self.ap_seq(cx, p), self.ap_seq(cx, s));
                self.ap(cx, &format!("{kind}_simp_{name}_middle"), Pre::A, &[l1, r1, p, s, l2, r2, new, rfl, h1, h2])
            }
            H::SuperposeAc(p, k, s, ..) | H::Superpose(p, k, s, ..) => {
                let (p, k, s) = (self.ap_seq(cx, p), self.ap_seq(cx, k), self.ap_seq(cx, s));
                let (thm, pre) = if matches!(c.h, H::SuperposeAc(..)) { ("superpose_ac", Pre::AC) } else { ("superpose", Pre::A) };
                self.ap(cx, thm, pre, &[p, k, s, l1, r1, l2, r2, l, r, rfl, h1, h2])
            }
            _ => err("internal error: a step from two constraints"),
        }
    }

    /// `DiseqCnstr.setUnsat`.
    pub(super) fn ac_unsat(&mut self, g: &mut Grind, o: usize, c: &Arc<Cn>) -> R<()> {
        let mut used = Used::default();
        used.walk(c);
        let cx = &mut self.ap_cx(g, o, used);
        let h = self.ap_proof(g, cx, c)?;
        let (l, r, rfl) = (self.ap_seq(cx, &c.lhs), self.ap_seq(cx, &c.rhs), self.gr_eager_true());
        let h = self.ap(cx, "diseq_unsat", Pre::None, &[l, r, rfl, h])?;
        self.gr_close(g, h)
    }

    /// `mkExprEqSeqProof`.
    fn ap_expr_eq(&mut self, g: &mut Grind, cx: &mut Cx, e: &AE, c: &Arc<Cn>) -> R<Expr> {
        let (e, l, r, rfl) = (self.ap_expr(cx, e), self.ap_seq(cx, &c.lhs), self.ap_seq(cx, &c.rhs), self.gr_eager_true());
        let h1 = self.ap_norm(cx, "norm", &[e, l, rfl])?;
        let h2 = self.ap_proof(g, cx, c)?;
        self.ap(cx, "eq_expr_seq_seq", Pre::None, &[e, l, r, h1, h2])
    }

    /// `propagateEq`: two terms, how they are read, and what each is by the rules.
    pub(super) fn ac_propagate_eq(&mut self, g: &mut Grind, o: usize, a: (Expr, &AE, &Arc<Cn>), b: (Expr, &AE, &Arc<Cn>)) -> R<()> {
        let mut used = Used::default();
        for (_, e, c) in [a, b] {
            used.expr(e);
            used.walk(c);
        }
        let cx = &mut self.ap_cx(g, o, used);
        let (h1, h2) = (self.ap_expr_eq(g, cx, a.1, a.2)?, self.ap_expr_eq(g, cx, b.1, b.2)?);
        let (ea, eb, s) = (self.ap_expr(cx, a.1), self.ap_expr(cx, b.1), self.ap_seq(cx, &a.2.rhs));
        let h = self.ap(cx, "imp_eq", Pre::None, &[ea, eb, s, h1, h2])?;
        let eq = self.mk_const_app("Eq", &[cx.i.u], &[cx.i.ty, a.0, b.0]);
        let h = self.ga_hint(h, eq);
        self.gr_push_eq(g, a.0, b.0, h);
        Ok(())
    }
}
