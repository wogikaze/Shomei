//! Lean's `PProdN`: packing values and types as nested `PProd` (or `And` where both sides are propositions),
//! `t₁ ×' (t₂ ×' t₃)`, as `.below` and mutual `.brecOn` do.
use super::super::Elab;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::level::{LNode, Level};
use crate::meta::{R, err};

impl<C: Core> Elab<C> {
    /// Lean's `Level.isAlwaysZero`.
    pub(super) fn is_always_zero(&self, l: Level) -> bool {
        match self.m.st_ref().lv.get(l) {
            LNode::Zero => true,
            LNode::Max(a, b) => self.is_always_zero(a) && self.is_always_zero(b),
            LNode::IMax(_, b) => self.is_always_zero(b),
            _ => false,
        }
    }

    /// Lean's `mkPProd`.
    pub(in crate::elab) fn mk_pprod(&mut self, a: Expr, b: Expr) -> R<Expr> {
        let la = self.m.get_level(a)?;
        let lb = self.m.get_level(b)?;
        let f = if self.is_always_zero(la) && self.is_always_zero(lb) {
            let n = self.m.n("And");
            self.cnst(n, &[])
        } else {
            let n = self.m.n("PProd");
            self.cnst(n, &[la, lb])
        };
        Ok(self.m.st().apps(f, &[a, b]))
    }

    /// Lean's `mkPProdMk`.
    pub(in crate::elab) fn mk_pprod_mk(&mut self, a: Expr, b: Expr) -> R<Expr> {
        let ta = self.m.infer(a)?;
        let tb = self.m.infer(b)?;
        let la = self.m.get_level(ta)?;
        let lb = self.m.get_level(tb)?;
        let f = if self.is_always_zero(la) && self.is_always_zero(lb) {
            let n = self.m.n("And.intro");
            self.cnst(n, &[])
        } else {
            let n = self.m.n("PProd.mk");
            self.cnst(n, &[la, lb])
        };
        Ok(self.m.st().apps(f, &[ta, tb, a, b]))
    }

    /// The structure name of a `PProd` or `And` type, for its projections.
    fn pprod_struct(&mut self, t: Expr) -> R<crate::name::Name> {
        let pprod = self.m.n("PProd");
        let and = self.m.n("And");
        let (f, args) = self.m.st_ref().app_args(t);
        match self.m.st_ref().const_name(f) {
            Some(c) if (c == pprod || c == and) && args.len() == 2 => Ok(c),
            _ => self.throw_msg(crate::md!["PProdN: cannot project out of ", t]),
        }
    }

    /// Lean's `mkPProdFstM`.
    pub(in crate::elab) fn mk_pprod_fst_m(&mut self, e: Expr) -> R<Expr> {
        let t = self.m.infer(e)?;
        let t = self.m.whnf(t)?;
        let s = self.pprod_struct(t)?;
        Ok(self.m.st().proj(s, 0, e))
    }

    /// Lean's `mkPProdSndM`.
    pub(in crate::elab) fn mk_pprod_snd_m(&mut self, e: Expr) -> R<Expr> {
        let t = self.m.infer(e)?;
        let t = self.m.whnf(t)?;
        let s = self.pprod_struct(t)?;
        Ok(self.m.st().proj(s, 1, e))
    }

    /// Lean's `PProdN.genMk`: a right fold of `mk` over `xs`, starting from the last.
    fn pprod_gen_mk(&mut self, xs: &[Expr], value: bool) -> R<Expr> {
        let mut acc = *xs.last().expect("PProdN of nothing");
        for &x in xs[..xs.len() - 1].iter().rev() {
            acc = if value { self.mk_pprod_mk(x, acc)? } else { self.mk_pprod(x, acc)? };
        }
        Ok(acc)
    }

    /// Lean's `PProdN.pack`.
    pub(in crate::elab) fn pprod_pack(&mut self, lvl: Level, xs: &[Expr]) -> R<Expr> {
        if xs.is_empty() {
            return Ok(if self.is_always_zero(lvl) {
                let n = self.m.n("True");
                self.cnst(n, &[])
            } else {
                let n = self.m.n("PUnit");
                self.cnst(n, &[lvl])
            });
        }
        self.pprod_gen_mk(xs, false)
    }

    /// Lean's `PProdN.mk`.
    pub(in crate::elab) fn pprod_mk(&mut self, lvl: Level, xs: &[Expr]) -> R<Expr> {
        if xs.is_empty() {
            return Ok(if self.is_always_zero(lvl) {
                let n = self.m.n("True.intro");
                self.cnst(n, &[])
            } else {
                let n = self.m.n("PUnit.unit");
                self.cnst(n, &[lvl])
            });
        }
        self.pprod_gen_mk(xs, true)
    }

    /// Lean's `PProdN.proj`: component `i` of `e : t` packing `n` components, by primitive projections.
    pub(super) fn pprod_proj(&mut self, n: usize, i: usize, t: Expr, e: Expr) -> Expr {
        let (pprod, and) = (self.m.n("PProd"), self.m.n("And"));
        let (mut t, mut v) = (t, e);
        let s_of = |me: &Self, t: Expr| {
            let (h, args) = me.m.st_ref().app_args(t);
            match me.m.st_ref().const_name(h) {
                Some(c) if (c == pprod || c == and) && args.len() == 2 => (c, args[1]),
                _ => panic!("PProdN.proj: not a PProd or And type"),
            }
        };
        for _ in 0..i {
            let (s, snd) = s_of(self, t);
            v = self.m.st().proj(s, 1, v);
            t = snd;
        }
        if i + 1 < n {
            let (s, _) = s_of(self, t);
            self.m.st().proj(s, 0, v)
        } else {
            v
        }
    }

    /// Lean's `PProdN.projM`: component `i` of a value packing `n` components.
    pub(super) fn pprod_proj_m(&mut self, n: usize, i: usize, e: Expr) -> R<Expr> {
        let mut v = e;
        for _ in 0..i {
            v = self.mk_pprod_snd_m(v)?;
        }
        if i + 1 < n { self.mk_pprod_fst_m(v) } else { Ok(v) }
    }

    /// Lean's `PProdN.packLambdas`: type formers of type `ty` packed into one; the identity on one.
    pub(super) fn pprod_pack_lambdas(&mut self, ty: Expr, es: &[Expr]) -> R<Expr> {
        if es.len() == 1 {
            return Ok(es[0]);
        }
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, sort) = self.m.forall_telescope(ty);
            let E::Sort(lvl) = self.m.st_ref().get(sort) else { return err("PProdN.packLambdas: not a sort") };
            let es2: Vec<Expr> = es.iter().map(|&e| self.m.st().beta(e, &xs)).collect();
            let packed = self.pprod_pack(lvl, &es2)?;
            self.m.mk_lambda(&xs, packed)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `PProdN.mkLambdas`: the value analogue of `pprod_pack_lambdas`.
    pub(super) fn pprod_mk_lambdas(&mut self, ty: Expr, es: &[Expr]) -> R<Expr> {
        if es.len() == 1 {
            return Ok(es[0]);
        }
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, body) = self.m.forall_telescope(ty);
            let lvl = self.m.get_level(body)?;
            let es2: Vec<Expr> = es.iter().map(|&e| self.m.st().beta(e, &xs)).collect();
            let packed = self.pprod_mk(lvl, &es2)?;
            self.m.mk_lambda(&xs, packed)
        })();
        self.m.set_lctx(saved);
        r
    }
}
