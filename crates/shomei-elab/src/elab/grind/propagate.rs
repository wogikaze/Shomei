//! What the value of a term says of its parts, and theirs of it (Lean's `Grind/Propagate.lean`, `PropagateInj.lean`,
//! `PropagateChar.lean`, `ReflCmp.lean`, `LawfulEqCmp.lean`, and the propagation of `ForallProp.lean`).
#![forbid(unsafe_code)]
use super::{Grind, InjInfo, Prf, SplitInfo};
use crate::core::Core;
use crate::elab::Elab;
use crate::expr::{BI, E, Expr};
use crate::level::LevelStore;
use crate::meta::R;

impl<C: Core> Elab<C> {
    fn lg(&mut self, thm: &str, args: &[Expr]) -> Expr {
        self.mk_const_app(&format!("Lean.Grind.{thm}"), &[], args)
    }

    fn gr_push_same(&mut self, g: &mut Grind, a: Expr, b: Expr, proof: Expr) {
        self.gr_push_eq_core(g, a, b, Prf::Term(proof, false), false);
    }

    /// `propagateUp`: what the parts of `e` say of it.
    pub(super) fn gr_propagate_up(&mut self, g: &mut Grind, e: Expr) -> R<()> {
        if !g.g.has(e) {
            return Ok(());
        }
        if matches!(self.m.st_ref().get(e), E::Pi(..)) {
            return self.gr_forall_up(g, e);
        }
        self.gr_ctor_like_up(g, e)?;
        let (f, a) = self.m.st_ref().app_args(e);
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(()) };
        let n = g.n;
        match a.len() {
            1 => {
                if c == n.not {
                    let p = a[0];
                    if self.gr_is_false(g, p) {
                        let h = self.gr_false_proof(g, p)?;
                        let h = self.lg("not_eq_of_eq_false", &[p, h]);
                        self.gr_push_true(g, e, h);
                    } else if self.gr_is_true(g, p) {
                        let h = self.gr_true_proof(g, p)?;
                        let h = self.lg("not_eq_of_eq_true", &[p, h]);
                        self.gr_push_false(g, e, h);
                    } else if g.g.eqv(e, p) {
                        let h = self.gr_eq_proof(g, e, p)?;
                        let h = self.lg("false_of_not_eq_self", &[p, h]);
                        self.gr_close(g, h)?;
                    }
                } else if c == n.bnot {
                    let p = a[0];
                    if self.gr_is_bfalse(g, p) {
                        let h = self.gr_bfalse_proof(g, p)?;
                        let h = self.lg("Bool.not_eq_of_eq_false", &[p, h]);
                        self.gr_push_btrue(g, e, h);
                    } else if self.gr_is_btrue(g, p) {
                        let h = self.gr_btrue_proof(g, p)?;
                        let h = self.lg("Bool.not_eq_of_eq_true", &[p, h]);
                        self.gr_push_bfalse(g, e, h);
                    } else if g.g.eqv(e, p) {
                        let h = self.gr_eq_proof(g, e, p)?;
                        let h = self.lg("Bool.false_of_not_eq_self", &[p, h]);
                        self.gr_close(g, h)?;
                    }
                } else if c == n.match_cond {
                    self.gr_match_cond_up(g, e)?;
                } else if c == n.char_to_nat || c == n.char_val || c == n.char_of_nat {
                    self.gr_char_up(g, e, f, a[0])?;
                }
            }
            2 if c == n.and => self.gr_and_up(g, e, a[0], a[1])?,
            2 if c == n.or => self.gr_or_up(g, e, a[0], a[1])?,
            2 if c == n.band => self.gr_bool_up(g, e, a[0], a[1], true)?,
            2 if c == n.bor => self.gr_bool_up(g, e, a[0], a[1], false)?,
            2 if c == n.decide => {
                let (p, h) = (a[0], a[1]);
                if self.gr_is_true(g, p) {
                    let k = self.gr_true_proof(g, p)?;
                    let k = self.lg("decide_eq_true", &[p, h, k]);
                    self.gr_push_btrue(g, e, k);
                } else if self.gr_is_false(g, p) {
                    let k = self.gr_false_proof(g, p)?;
                    let k = self.lg("decide_eq_false", &[p, h, k]);
                    self.gr_push_bfalse(g, e, k);
                }
            }
            3 if c == self.m.k().eq => self.gr_eq_up(g, e, a[0], a[1], a[2])?,
            4 if c == n.heq => {
                if g.g.eqv(a[1], a[3]) {
                    let h = self.gr_heq_proof(g, a[1], a[3])?;
                    let h = self.mk_const_app("eq_true", &[], &[e, h]);
                    self.gr_push_true(g, e, h);
                }
            }
            4 if c == n.beq => self.gr_beq_up(g, e, f, &a)?,
            6 if c == n.hmul => self.ga_mul_up(g, e, &a)?,
            6 if c == n.hpow => self.ring_power_up(g, e)?,
            6 if [n.hand, n.hor, n.hxor, n.hshl, n.hshr].contains(&c) => self.ga_nat_bits_up(g, e, c, &a)?,
            k if k >= 5 && (c == n.ite || c == n.dite) => self.gr_ite_up(g, e, f, &a, c == n.ite)?,
            _ => {}
        }
        Ok(())
    }

    /// The propagators that run on every application: projections, constructor indices, lawful comparisons.
    fn gr_ctor_like_up(&mut self, g: &mut Grind, e: Expr) -> R<()> {
        self.gr_propagate_proj(g, e)?;
        self.gr_propagate_ctor_idx(g, e)?;
        self.gr_cmp(g, e, false)?;
        self.gr_cmp(g, e, true)
    }

    /// `propagateDown`: what the value of `e` says of its parts.
    pub(super) fn gr_propagate_down(&mut self, g: &mut Grind, e: Expr) -> R<()> {
        if matches!(self.m.st_ref().get(e), E::Pi(..)) {
            return self.gr_forall_down(g, e);
        }
        self.gr_cmp(g, e, true)?;
        let (f, a) = self.m.st_ref().app_args(e);
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(()) };
        let n = g.n;
        match a.len() {
            1 => {
                if c == n.not {
                    let p = a[0];
                    if self.gr_is_false(g, e) {
                        let h = self.gr_false_proof(g, e)?;
                        let h = self.lg("eq_true_of_not_eq_false", &[p, h]);
                        self.gr_push_true(g, p, h);
                    } else if self.gr_is_true(g, e) {
                        let h = self.gr_true_proof(g, e)?;
                        let h = self.lg("eq_false_of_not_eq_true", &[p, h]);
                        self.gr_push_false(g, p, h);
                    } else if g.g.eqv(e, p) {
                        let h = self.gr_eq_proof(g, e, p)?;
                        let h = self.lg("false_of_not_eq_self", &[p, h]);
                        self.gr_close(g, h)?;
                    }
                } else if c == n.bnot {
                    let p = a[0];
                    if self.gr_is_bfalse(g, e) {
                        let h = self.gr_bfalse_proof(g, e)?;
                        let h = self.lg("Bool.eq_true_of_not_eq_false", &[p, h]);
                        self.gr_push_btrue(g, p, h);
                    } else if self.gr_is_btrue(g, e) {
                        let h = self.gr_btrue_proof(g, e)?;
                        let h = self.lg("Bool.eq_false_of_not_eq_true", &[p, h]);
                        self.gr_push_bfalse(g, p, h);
                    } else if g.g.eqv(e, p) {
                        let h = self.gr_eq_proof(g, e, p)?;
                        let h = self.lg("Bool.false_of_not_eq_self", &[p, h]);
                        self.gr_close(g, h)?;
                    }
                } else if c == n.match_cond {
                    self.gr_match_cond_down(g, e)?;
                }
            }
            4 if c == n.le || c == n.lt || c == n.dvd => {
                if c != n.dvd {
                    // Registered after the arithmetic propagators, so it runs before them.
                    self.order_propagate(g, e)?;
                }
                let eq_true = self.gr_is_true(g, e);
                if eq_true || self.gr_is_false(g, e) {
                    if c == n.dvd {
                        return self.cutsat_dvd(g, e, eq_true);
                    }
                    if c == n.le {
                        self.cutsat_le(g, e, eq_true)?;
                    }
                    self.lin_ineq(g, e, eq_true)?;
                }
            }
            2 if c == n.and => {
                if self.gr_is_true(g, e) {
                    let h = self.gr_true_proof(g, e)?;
                    let l = self.lg("eq_true_of_and_eq_true_left", &[a[0], a[1], h]);
                    self.gr_push_true(g, a[0], l);
                    let r = self.lg("eq_true_of_and_eq_true_right", &[a[0], a[1], h]);
                    self.gr_push_true(g, a[1], r);
                }
            }
            2 if c == n.or => {
                if self.gr_is_false(g, e) {
                    let h = self.gr_false_proof(g, e)?;
                    let l = self.lg("eq_false_of_or_eq_false_left", &[a[0], a[1], h]);
                    self.gr_push_false(g, a[0], l);
                    let r = self.lg("eq_false_of_or_eq_false_right", &[a[0], a[1], h]);
                    self.gr_push_false(g, a[1], r);
                }
            }
            2 if c == n.band => {
                if self.gr_is_btrue(g, e) {
                    let h = self.gr_btrue_proof(g, e)?;
                    let l = self.lg("Bool.eq_true_of_and_eq_true_left", &[a[0], a[1], h]);
                    self.gr_push_btrue(g, a[0], l);
                    let r = self.lg("Bool.eq_true_of_and_eq_true_right", &[a[0], a[1], h]);
                    self.gr_push_btrue(g, a[1], r);
                }
            }
            2 if c == n.bor => {
                if self.gr_is_bfalse(g, e) {
                    let h = self.gr_bfalse_proof(g, e)?;
                    let l = self.lg("Bool.eq_false_of_or_eq_false_left", &[a[0], a[1], h]);
                    self.gr_push_bfalse(g, a[0], l);
                    let r = self.lg("Bool.eq_false_of_or_eq_false_right", &[a[0], a[1], h]);
                    self.gr_push_bfalse(g, a[1], r);
                }
            }
            2 if c == n.decide => {
                let root = g.g.root_node(e).this;
                if root == g.sym.shared.btrue {
                    let h = self.gr_eq_proof(g, e, root)?;
                    let h = self.lg("of_decide_eq_true", &[a[0], a[1], h]);
                    self.gr_push_true(g, a[0], h);
                } else if root == g.sym.shared.bfalse {
                    let h = self.gr_eq_proof(g, e, root)?;
                    let h = self.lg("of_decide_eq_false", &[a[0], a[1], h]);
                    self.gr_push_false(g, a[0], h);
                }
            }
            2 if c == n.exists => {
                if self.gr_is_false(g, e) {
                    let E::Const(_, us) = self.m.st_ref().get(f) else { return Ok(()) };
                    let us = self.m.st_ref().lv.list_get(us).to_vec();
                    let x = self.m.st().bvar(0);
                    let p = self.m.st().app(a[1], x);
                    let p = self.m.st().head_beta(p);
                    let not = self.mk_const_app("Not", &[], &[p]);
                    let xn = self.m.n("x");
                    let prop = self.m.st().pi(xn, BI::Default, a[0], not);
                    let h = self.gr_of_false(g, e)?;
                    let h = self.mk_const_app("forall_not_of_not_exists", &us, &[a[0], a[1], h]);
                    let gen_ = g.g.generation(e);
                    self.gr_new_fact(g, h, prop, gen_);
                }
            }
            3 if c == self.m.k().eq => self.gr_eq_down(g, e, a[0], a[1], a[2])?,
            3 if c == n.injective => {
                if self.gr_is_true(g, e) {
                    let E::Const(_, us) = self.m.st_ref().get(f) else { return Ok(()) };
                    let us = self.m.st_ref().lv.list_get(us).to_vec();
                    let f2 = self.sym_eta_reduce(a[2]);
                    let f2 = if f2 == a[2] {
                        f2
                    } else {
                        let f2 = self.gr_preprocess_light(g, f2)?;
                        let gen_ = g.g.generation(e);
                        self.gr_internalize(g, f2, gen_, None)?;
                        f2
                    };
                    let h = self.gr_of_true(g, e)?;
                    self.gr_init_inj(g, f2, InjInfo { us, alpha: a[0], beta: a[1], h, inv: None })?;
                }
            }
            4 if c == n.heq => {
                if self.gr_is_true(g, e) {
                    let h = self.gr_of_true(g, e)?;
                    self.gr_push_heq(g, a[1], a[3], h);
                }
            }
            4 if c == n.eq_match => {
                if self.gr_is_true(g, e) {
                    g.g.split.resolved.insert(a[3]);
                    let h = self.gr_of_true(g, e)?;
                    self.gr_push_eq(g, a[1], a[2], h);
                }
            }
            4 if c == n.beq => self.gr_beq_down(g, e, f, &a)?,
            _ => {}
        }
        Ok(())
    }

    fn gr_and_up(&mut self, g: &mut Grind, e: Expr, a: Expr, b: Expr) -> R<()> {
        if self.gr_is_true(g, a) {
            let h = self.gr_true_proof(g, a)?;
            let h = self.lg("and_eq_of_eq_true_left", &[a, b, h]);
            self.gr_push_same(g, e, b, h);
        } else if self.gr_is_true(g, b) {
            let h = self.gr_true_proof(g, b)?;
            let h = self.lg("and_eq_of_eq_true_right", &[a, b, h]);
            self.gr_push_same(g, e, a, h);
        } else if self.gr_is_false(g, a) {
            let h = self.gr_false_proof(g, a)?;
            let h = self.lg("and_eq_of_eq_false_left", &[a, b, h]);
            self.gr_push_false(g, e, h);
        } else if self.gr_is_false(g, b) {
            let h = self.gr_false_proof(g, b)?;
            let h = self.lg("and_eq_of_eq_false_right", &[a, b, h]);
            self.gr_push_false(g, e, h);
        }
        Ok(())
    }

    fn gr_or_up(&mut self, g: &mut Grind, e: Expr, a: Expr, b: Expr) -> R<()> {
        if self.gr_is_false(g, a) {
            let h = self.gr_false_proof(g, a)?;
            let h = self.lg("or_eq_of_eq_false_left", &[a, b, h]);
            self.gr_push_same(g, e, b, h);
        } else if self.gr_is_false(g, b) {
            let h = self.gr_false_proof(g, b)?;
            let h = self.lg("or_eq_of_eq_false_right", &[a, b, h]);
            self.gr_push_same(g, e, a, h);
        } else if self.gr_is_true(g, a) {
            let h = self.gr_true_proof(g, a)?;
            let h = self.lg("or_eq_of_eq_true_left", &[a, b, h]);
            self.gr_push_true(g, e, h);
        } else if self.gr_is_true(g, b) {
            let h = self.gr_true_proof(g, b)?;
            let h = self.lg("or_eq_of_eq_true_right", &[a, b, h]);
            self.gr_push_true(g, e, h);
        }
        Ok(())
    }

    /// `propagateBoolAndUp` and `propagateBoolOrUp`.
    fn gr_bool_up(&mut self, g: &mut Grind, e: Expr, a: Expr, b: Expr, and: bool) -> R<()> {
        let op = if and { "and" } else { "or" };
        // The unit of the operation makes it the other side; the other value makes it that value.
        for unit in [true, false] {
            for (x, other, side) in [(a, b, "left"), (b, a, "right")] {
                let value = unit == and;
                if !(if value { self.gr_is_btrue(g, x) } else { self.gr_is_bfalse(g, x) }) {
                    continue;
                }
                let h = if value { self.gr_btrue_proof(g, x)? } else { self.gr_bfalse_proof(g, x)? };
                let h = self.lg(&format!("Bool.{op}_eq_of_eq_{value}_{side}"), &[a, b, h]);
                if unit {
                    self.gr_push_same(g, e, other, h);
                } else if value {
                    self.gr_push_btrue(g, e, h);
                } else {
                    self.gr_push_bfalse(g, e, h);
                }
                return Ok(());
            }
        }
        Ok(())
    }

    /// `propagateBoolDiseq`.
    fn gr_bool_diseq(&mut self, g: &mut Grind, eq: Expr, a: Expr, b: Expr) -> R<()> {
        let (tt, ff) = (g.sym.shared.btrue, g.sym.shared.bfalse);
        for (x, y) in [(a, b), (b, a)] {
            if self.gr_is_bfalse(g, y) {
                let h = self.gr_diseq_proof_using(g, x, ff, eq)?;
                let h = self.lg("Bool.eq_true_of_not_eq_false'", &[x, h]);
                self.gr_push_btrue(g, x, h);
                return Ok(());
            }
            if self.gr_is_btrue(g, y) {
                let h = self.gr_diseq_proof_using(g, x, tt, eq)?;
                let h = self.lg("Bool.eq_false_of_not_eq_true'", &[x, h]);
                self.gr_push_bfalse(g, x, h);
                return Ok(());
            }
        }
        Ok(())
    }

    fn gr_eq_up(&mut self, g: &mut Grind, e: Expr, alpha: Expr, a: Expr, b: Expr) -> R<()> {
        if !g.g.has(a) || !g.g.has(b) {
            return Ok(());
        }
        let (ra, rb) = (g.g.root_node(a), g.g.root_node(b));
        let t = g.sym.shared.true_;
        if ra.this == t {
            if g.g.root(e) != rb.this {
                let h = self.gr_eq_proof(g, a, t)?;
                let h = self.lg("eq_eq_of_eq_true_left", &[a, b, h]);
                self.gr_push_same(g, e, b, h);
            }
        } else if rb.this == t {
            if g.g.root(e) != ra.this {
                let h = self.gr_eq_proof(g, b, t)?;
                let h = self.lg("eq_eq_of_eq_true_right", &[a, b, h]);
                self.gr_push_same(g, e, a, h);
            }
        } else if ra.this == rb.this && g.g.root(e) != t {
            let h = self.gr_eq_proof(g, a, b)?;
            let h = self.mk_const_app("eq_true", &[], &[e, h]);
            self.gr_push_same(g, e, t, h);
        }
        if self.m.st_ref().is_const_of(alpha, g.n.bool_) {
            if self.gr_is_false(g, e) {
                return self.gr_bool_diseq(g, e, a, b);
            }
            let (tt, ff) = (g.sym.shared.btrue, g.sym.shared.bfalse);
            if ra.this == tt && rb.this == ff {
                let (h, k) = (self.gr_btrue_proof(g, a)?, self.gr_bfalse_proof(g, b)?);
                let h = self.lg("Bool.ne_of_eq_true_of_eq_false", &[a, b, h, k]);
                self.gr_push_false(g, e, h);
            } else if ra.this == ff && rb.this == tt {
                let (h, k) = (self.gr_bfalse_proof(g, a)?, self.gr_btrue_proof(g, b)?);
                let h = self.lg("Bool.ne_of_eq_false_of_eq_true", &[a, b, h, k]);
                self.gr_push_false(g, e, h);
            }
            return Ok(());
        }
        if self.gr_is_false(g, e) || !ra.ctor || !rb.ctor || self.m.st_ref().app_fn(ra.this) == self.m.st_ref().app_fn(rb.this) {
            return Ok(());
        }
        if self.gr_same_type(g, ra.this, rb.this)? {
            return self.gr_ctors_ne(g, e, a, b, ra.this, rb.this);
        }
        for x in g.g.eqc(a) {
            if !g.g.n(x).ctor {
                continue;
            }
            for y in g.g.eqc(b) {
                if g.g.n(y).ctor && self.m.st_ref().app_fn(x) != self.m.st_ref().app_fn(y) && self.gr_same_type(g, x, y)? {
                    return self.gr_ctors_ne(g, e, a, b, x, y);
                }
            }
        }
        Ok(())
    }

    /// `e`, `a = b`, is false: they are applications `x` and `y` of different constructors.
    fn gr_ctors_ne(&mut self, g: &mut Grind, e: Expr, a: Expr, b: Expr, x: Expr, y: Expr) -> R<()> {
        let saved = self.m.lctx();
        let hn = self.m.n("h");
        let hyp = self.gr_eq(g, a, b)?;
        let hab = self.m.push_local(hn, hyp, None, BI::Default, false);
        let r = (|| {
            let hf = if self.gr_same_type(g, a, x)? && self.gr_same_type(g, b, y)? {
                let h = self.gr_eq_proof(g, x, a)?;
                let h = self.gr_trans(g, x, a, b, h, hab, false)?;
                let k = self.gr_eq_proof(g, b, y)?;
                self.gr_trans(g, x, b, y, h, k, false)?
            } else {
                let h = self.gr_heq_proof(g, x, a)?;
                let k = self.gr_heq_of_eq(g, a, b, hab)?;
                let h = self.gr_trans(g, x, a, b, h, k, true)?;
                let k = self.gr_heq_proof(g, b, y)?;
                let h = self.gr_trans(g, x, b, y, h, k, true)?;
                self.gr_eq_of_heq(g, x, y, h)?
            };
            let f = g.sym.shared.false_;
            let hf = self.gr_hint_eq(g, x, y, hf)?;
            let hf = self.mk_no_confusion(f, hf)?;
            self.m.mk_lambda(&[hab], hf)
        })();
        self.m.set_lctx(saved);
        let h = self.mk_const_app("eq_false", &[], &[e, r?]);
        self.gr_push_false(g, e, h);
        Ok(())
    }

    fn gr_eq_down(&mut self, g: &mut Grind, e: Expr, alpha: Expr, a: Expr, b: Expr) -> R<()> {
        if self.gr_is_true(g, e) {
            if !g.g.eqv(a, b) {
                let h = self.gr_of_true(g, e)?;
                self.gr_push_eq(g, a, b, h);
            }
            return Ok(());
        }
        if !self.gr_is_false(g, e) {
            return Ok(());
        }
        if self.m.st_ref().is_const_of(alpha, g.n.bool_) {
            self.gr_bool_diseq(g, e, a, b)?;
        }
        self.gr_propagate_diseqs(g, a, b)?;
        let thms = self.gr_ext_thms(g, alpha)?;
        if thms.is_empty() || (self.m.st_ref().head_const(alpha) == Some(g.n.list) && (g.g.root_node(a).ctor || g.g.root_node(b).ctor)) {
            return Ok(());
        }
        for &t in thms.iter() {
            self.gr_instantiate_ext(g, t, e)?;
        }
        Ok(())
    }

    /// `getLawfulBEqInst?`.
    fn gr_lawful_beq(&mut self, g: &mut Grind, f: Expr, a: &[Expr]) -> R<Option<(Vec<crate::level::Level>, Expr)>> {
        let E::Const(_, us) = self.m.st_ref().get(f) else { return Ok(None) };
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        let t = self.mk_const_app("LawfulBEq", &us, &[a[0], a[1]]);
        Ok(self.gr_synth(g, t)?.map(|i| (us, i)))
    }

    fn gr_beq_up(&mut self, g: &mut Grind, e: Expr, f: Expr, a: &[Expr]) -> R<()> {
        if g.g.eqv(a[2], a[3]) {
            let Some((us, i)) = self.gr_lawful_beq(g, f, a)? else { return Ok(()) };
            let h = self.gr_eq_proof(g, a[2], a[3])?;
            let h = self.mk_const_app("Lean.Grind.beq_eq_true_of_eq", &us, &[a[0], a[1], i, a[2], a[3], h]);
            self.gr_push_btrue(g, e, h);
        } else if let Some(h) = self.gr_diseq_proof(g, a[2], a[3])? {
            let Some((us, i)) = self.gr_lawful_beq(g, f, a)? else { return Ok(()) };
            let h = self.mk_const_app("Lean.Grind.beq_eq_false_of_diseq", &us, &[a[0], a[1], i, a[2], a[3], h]);
            self.gr_push_bfalse(g, e, h);
        }
        Ok(())
    }

    fn gr_beq_down(&mut self, g: &mut Grind, e: Expr, f: Expr, a: &[Expr]) -> R<()> {
        if self.gr_is_btrue(g, e) {
            let Some((us, i)) = self.gr_lawful_beq(g, f, a)? else { return Ok(()) };
            let h = self.gr_btrue_proof(g, e)?;
            let h = self.mk_const_app("Lean.Grind.eq_of_beq_eq_true", &us, &[a[0], a[1], i, a[2], a[3], h]);
            self.gr_push_eq(g, a[2], a[3], h);
        } else if self.gr_is_bfalse(g, e) {
            let Some((us, i)) = self.gr_lawful_beq(g, f, a)? else { return Ok(()) };
            let u = self.m.st().lv.succ(us[0]);
            let eq = self.mk_const_app("Eq", &[u], &[a[0], a[2], a[3]]);
            let eq = self.gr_share(g, eq)?;
            let gen_ = g.g.generation(a[2]);
            self.gr_internalize(g, eq, gen_, None)?;
            let h = self.gr_bfalse_proof(g, e)?;
            let h = self.mk_const_app("Lean.Grind.ne_of_beq_eq_false", &us, &[a[0], a[1], i, a[2], a[3], h]);
            self.gr_push_false(g, eq, h);
        }
        Ok(())
    }

    /// `propagateIte` and `propagateDIte`.
    fn gr_ite_up(&mut self, g: &mut Grind, e: Expr, f: Expr, a: &[Expr], ite: bool) -> R<()> {
        let c = a[1];
        let is_true = self.gr_is_true(g, c);
        if !is_true && !self.gr_is_false(g, c) {
            return Ok(());
        }
        let E::Const(_, us) = self.m.st_ref().get(f) else { return Ok(()) };
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        let h1 = if is_true { self.gr_true_proof(g, c)? } else { self.gr_false_proof(g, c)? };
        let branch = if is_true { a[3] } else { a[4] };
        let (mut rhs, mut h) = if ite {
            let thm = if is_true { "ite_eq_left_of_eq_true" } else { "ite_eq_right_of_eq_false" };
            (branch, self.mk_const_app(thm, &us, &[a[0], a[1], a[2], a[3], a[4], h1]))
        } else {
            let hc = self.mk_const_app(if is_true { "of_eq_true" } else { "of_eq_false" }, &[], &[c, h1]);
            let app = self.m.st().app(branch, hc);
            let r = self.gr_preprocess(g, app)?;
            let h2 = match r.proof {
                Some(p) => p,
                None => self.gr_refl(g, r.expr, false)?,
            };
            let thm = if is_true { "Lean.Grind.dite_cond_eq_true'" } else { "Lean.Grind.dite_cond_eq_false'" };
            (r.expr, self.mk_const_app(thm, &us, &[a[0], a[1], a[2], a[3], a[4], r.expr, h1, h2]))
        };
        if a.len() > 5 {
            for &x in &a[5..] {
                rhs = self.m.st().app(rhs, x);
                h = self.mk_congr_fun(h, x)?;
            }
            rhs = self.gr_preprocess_light(g, rhs)?;
        }
        let gen_ = g.g.generation(e);
        self.gr_internalize(g, rhs, gen_, Some(e))?;
        if ite {
            self.gr_register_parent(g, e, rhs);
        }
        self.gr_push_eq(g, e, rhs, h);
        Ok(())
    }

    /// `propagateCharToNatUp`, `propagateCharValUp` and `propagateCharOfNatUp`.
    fn gr_char_up(&mut self, g: &mut Grind, e: Expr, f: Expr, x: Expr) -> R<()> {
        if !g.g.has(x) {
            return Ok(());
        }
        let c = self.m.st_ref().const_name(f);
        let k = g.g.root_node(x).this;
        let one = self.m.st().lv.of_nat(1);
        let (v, ty) = if c == Some(g.n.char_of_nat) {
            if self.char_value(e)?.is_some() {
                return Ok(());
            }
            let Some(v) = self.nat_value(k)? else { return Ok(()) };
            // `Char.ofNat` of a number that is no character is the zero character.
            let v = if char::from_u32(v.min(u32::MAX as u64) as u32).is_some() && v <= 0x10ffff { v } else { 0 };
            let raw = self.m.st().nat_lit(v);
            (self.mk_const_app("Char.ofNat", &[], &[raw]), self.mk_const_app("Char", &[], &[]))
        } else {
            let Some(v) = self.char_value(k)? else { return Ok(()) };
            if c == Some(g.n.char_to_nat) {
                (self.mk_nat_lit_expr(v), self.mk_const_app("Nat", &[], &[]))
            } else {
                let t = self.mk_const_app("UInt32", &[], &[]);
                (self.gr_numeral(t, v)?, t)
            }
        };
        let v = self.gr_share(g, v)?;
        let h = self.gr_eq_proof(g, x, k)?;
        let h = self.mk_congr_arg(f, h)?;
        let fk = self.m.st().app(f, k);
        let refl = self.mk_const_app("Eq.refl", &[one], &[ty, v]);
        let h = self.mk_const_app("Eq.trans", &[one], &[ty, e, fk, v, h, refl]);
        let gen_ = g.g.generation(e);
        self.gr_internalize(g, v, gen_, Some(e))?;
        self.gr_push_eq(g, e, v, h);
        Ok(())
    }

    /// `mkNumeral`: the numeral `n` of the type `ty`, its instance synthesized.
    pub(super) fn gr_numeral(&mut self, ty: Expr, n: u64) -> R<Expr> {
        let u = self.dec_level_of(ty)?;
        let raw = self.m.st().nat_lit(n);
        let c = self.mk_const_app("OfNat", &[u], &[ty, raw]);
        let Some(i) = self.m.synth_instance(c)? else {
            return crate::meta::err("failed to synthesize the instance of a numeral");
        };
        Ok(self.mk_const_app("OfNat.ofNat", &[u], &[ty, raw, i]))
    }

    /// `propagateReflCmp` (`lawful` off) and `propagateLawfulEqCmp`.
    fn gr_cmp(&mut self, g: &mut Grind, e: Expr, lawful: bool) -> R<()> {
        let E::App(f, b) = self.m.st_ref().get(e) else { return Ok(()) };
        let E::App(op, a) = self.m.st_ref().get(f) else { return Ok(()) };
        // The comparison's value is an `Ordering`: a check before the theorem is looked for.
        let memo = if lawful { &g.memo.lawful_eq_cmp } else { &g.memo.refl_cmp };
        let thm = match memo.get(&op) {
            Some(&t) => t,
            None => {
                let t = self.gr_cmp_thm(g, op, lawful)?;
                if lawful { g.memo.lawful_eq_cmp.insert(op, t) } else { g.memo.refl_cmp.insert(op, t) };
                t
            }
        };
        let Some(thm) = thm else { return Ok(()) };
        let oeq = g.sym.shared.ord_eq;
        if lawful {
            if g.g.eqv(e, oeq) {
                let h = self.gr_eq_proof(g, e, oeq)?;
                let h = self.m.st().apps(thm, &[a, b, h]);
                self.gr_push_eq(g, a, b, h);
            }
        } else if g.g.eqv(a, b) {
            let h = self.gr_eq_proof(g, a, b)?;
            let h = self.m.st().apps(thm, &[a, b, h]);
            if !g.g.has(oeq) {
                self.gr_internalize(g, oeq, 0, None)?;
            }
            self.gr_push_eq(g, e, oeq, h);
        }
        Ok(())
    }

    /// `getReflCmpThm?` and `getLawfulEqCmpThm?`.
    fn gr_cmp_thm(&mut self, g: &mut Grind, op: Expr, lawful: bool) -> R<Option<Expr>> {
        let class = if lawful { "Std.LawfulEqCmp" } else { "Std.ReflCmp" };
        let c = self.m.n(class);
        if self.m.find(c).is_none() {
            return Ok(None);
        }
        let t = self.m.infer(op)?;
        let t = self.m.whnf(t)?;
        let E::Pi(_, _, alpha, b) = self.m.st_ref().get(t) else { return Ok(None) };
        if self.has_loose(b) {
            return Ok(None);
        }
        let b = self.m.whnf(b)?;
        let E::Pi(_, _, alpha2, b) = self.m.st_ref().get(b) else { return Ok(None) };
        if !self.m.st_ref().is_const_of(b, g.n.ordering) || !self.m.is_def_eq(alpha, alpha2)? {
            return Ok(None);
        }
        let u = self.m.get_level(alpha)?;
        let Some(u) = self.m.dec_level(u) else { return Ok(None) };
        let t = self.mk_const_app(class, &[u], &[alpha, op]);
        let Some(i) = self.gr_synth(g, t)? else { return Ok(None) };
        let thm = if lawful { "Std.LawfulEqCmp.eq_of_compare" } else { "Std.ReflCmp.cmp_eq_of_eq" };
        Ok(Some(self.mk_const_app(thm, &[u], &[alpha, op, i])))
    }

    // Implications and universal quantifiers.

    /// `propagateForallPropUp`.
    fn gr_forall_up(&mut self, g: &mut Grind, e: Expr) -> R<()> {
        let E::Pi(n, bi, p, q) = self.m.st_ref().get(e) else { return Ok(()) };
        if self.has_loose(q) {
            if !g.g.has(p) || !self.gr_is_true(g, p) {
                return Ok(());
            }
            let h1 = self.gr_true_proof(g, p)?;
            let hp = self.mk_const_app("of_eq_true", &[], &[p, h1]);
            let qh = self.m.st().instantiate1(q, hp);
            let r = self.gr_preprocess(g, qh)?;
            let ql = self.m.st().lam(n, bi, p, q);
            let gen_ = g.g.generation(e);
            self.gr_internalize(g, r.expr, gen_, None)?;
            let h2 = match r.proof {
                Some(h) => h,
                None => self.gr_refl(g, r.expr, false)?,
            };
            let h = self.lg("forall_propagator", &[p, ql, r.expr, h1, h2]);
            self.gr_push_same(g, e, r.expr, h);
            return Ok(());
        }
        let (a, b) = (p, q);
        if !g.g.has(b) || !g.g.has(a) {
            return Ok(());
        }
        if self.gr_is_false(g, a) && self.m.is_prop(b)? {
            let h = self.gr_false_proof(g, a)?;
            let h = self.lg("imp_eq_of_eq_false_left", &[a, b, h]);
            self.gr_push_true(g, e, h);
        } else if self.gr_is_true(g, a) && self.m.is_prop(b)? {
            let h = self.gr_true_proof(g, a)?;
            let h = self.lg("imp_eq_of_eq_true_left", &[a, b, h]);
            self.gr_push_same(g, e, b, h);
        } else if self.gr_is_true(g, b) && self.m.is_prop(a)? {
            let h = self.gr_true_proof(g, b)?;
            let h = self.lg("imp_eq_of_eq_true_right", &[a, b, h]);
            self.gr_push_true(g, e, h);
        } else if self.gr_is_false(g, b) && self.gr_is_true(g, e) && self.m.is_prop(a)? {
            let (h, k) = (self.gr_true_proof(g, e)?, self.gr_false_proof(g, b)?);
            let h = self.lg("eq_false_of_imp_eq_true", &[a, b, h, k]);
            self.gr_push_false(g, a, h);
        }
        Ok(())
    }

    /// `propagateForallPropDown`.
    fn gr_forall_down(&mut self, g: &mut Grind, e: Expr) -> R<()> {
        let E::Pi(n, bi, a, b) = self.m.st_ref().get(e) else { return Ok(()) };
        let loose = self.has_loose(b);
        if self.gr_is_false(g, e) {
            if loose || !self.m.is_prop(a)? {
                let u = self.gr_level(g, a)?;
                let not = self.mk_const_app("Not", &[], &[b]);
                let np = self.m.st().lam(n, bi, a, not);
                let prop = self.mk_const_app("Exists", &[u], &[a, np]);
                let p = self.m.st().lam(n, bi, a, b);
                let h = self.gr_false_proof(g, e)?;
                let h = self.mk_const_app("Lean.Grind.of_forall_eq_false", &[u], &[a, p, h]);
                let gen_ = g.g.generation(e);
                self.gr_new_fact(g, h, prop, gen_);
            } else {
                let h = self.gr_false_proof(g, e)?;
                let l = self.lg("eq_true_of_imp_eq_false", &[a, b, h]);
                self.gr_push_true(g, a, l);
                let r = self.lg("eq_false_of_imp_eq_false", &[a, b, h]);
                self.gr_push_false(g, b, r);
            }
            return Ok(());
        }
        if !self.gr_is_true(g, e) {
            return Ok(());
        }
        if let Some((e2, h2)) = self.gr_eq_resolution(e)? {
            let h = self.gr_of_true(g, e)?;
            let h = self.m.st().app(h2, h);
            let gen_ = g.g.generation(e);
            self.gr_new_fact(g, h, e2, gen_);
        }
        if loose {
            if !self.m.is_prop(a)? {
                self.gr_local_theorems(g, e)?;
            }
        } else if g.g.has(b) && self.gr_is_false(g, b) && self.m.is_prop(a)? {
            let (h, k) = (self.gr_true_proof(g, e)?, self.gr_false_proof(g, b)?);
            let h = self.lg("eq_false_of_imp_eq_true", &[a, b, h, k]);
            self.gr_push_false(g, a, h);
        }
        Ok(())
    }

    /// `eqResolution`: a hypothesis `∀ x, x = t → p x` instantiated at `t`, with the function that proves it.
    fn gr_eq_resolution(&mut self, prop: Expr) -> R<Option<(Expr, Expr)>> {
        let saved = self.m.lctx();
        let hn = self.m.n("h");
        let h = self.m.push_local(hn, prop, None, BI::Default, false);
        let depth = self.m.enter_depth();
        let r = self.gr_eq_res_core(prop, h);
        self.m.exit_depth(depth);
        let r = match r {
            Ok(Some((p, proof))) => self.m.mk_lambda(&[h], proof).map(|l| Some((p, l))),
            Ok(None) => Ok(None),
            Err(e) => Err(e),
        };
        self.m.set_lctx(saved);
        r
    }

    fn gr_eq_res_core(&mut self, prop: Expr, proof: Expr) -> R<Option<(Expr, Expr)>> {
        let (mut ms, _, mut ty) = self.m.meta_telescope_reducing(prop)?;
        // `forallMetaTelescopeReducingAndUnfoldingNot`.
        let not = self.m.n("Not");
        if let Some(a) = self.gr_args(ty, not, 1) {
            let m = self.m.new_mvar(a[0], crate::meta::MKind::Natural);
            ms.push(m);
            ty = self.mk_const_app("False", &[], &[]);
        }
        let mut progress = false;
        for &m in &ms {
            let t = self.m.infer(m)?;
            let t = self.m.instantiate_mvars(t);
            let Some((_, l, r)) = self.eq_args(t) else { continue };
            if self.m.is_def_eq(l, r)? {
                let refl = self.mk_eq_refl(l)?;
                let id = self.mvar_id(m);
                if !self.m.checked_assign(id, refl)? {
                    return Ok(None);
                }
                progress = true;
            }
        }
        if !progress {
            return Ok(None);
        }
        let p = self.m.instantiate_mvars(ty);
        let h = self.m.st().apps(proof, &ms);
        let h = self.m.instantiate_mvars(h);
        let left: Vec<Expr> = ms.into_iter().filter(|&m| !self.m.is_assigned(self.mvar_id(m))).collect();
        let Some(left) = self.gr_topsort(&left)? else { return Ok(None) };
        // The binders are explicit (`binderInfoForMVars := .default`).
        let p = self.gr_abstract_mvars(&left, p, true)?;
        let h = self.gr_abstract_mvars(&left, h, false)?;
        Ok(Some((p, h)))
    }

    /// `∀ ms, e` or `fun ms => e` for metavariables, with explicit binders.
    pub(super) fn gr_abstract_mvars(&mut self, ms: &[Expr], e: Expr, forall: bool) -> R<Expr> {
        let saved = self.m.lctx();
        let mut map = rustc_hash::FxHashMap::default();
        let mut xs = Vec::new();
        for &m in ms {
            let id = self.mvar_id(m);
            let d = self.m.mdecl(id);
            let (name, ty) = (d.user_name, d.ty);
            let ty = self.m.instantiate_mvars(ty);
            let ty = self.gr_replace_mvars(ty, &map);
            let name = if name.is_anon() { self.m.n("a") } else { name };
            let x = self.m.push_local(name, ty, None, BI::Default, false);
            map.insert(id, x);
            xs.push(x);
        }
        let e = self.gr_replace_mvars(e, &map);
        let r = if forall { self.m.mk_forall(&xs, e) } else { self.m.mk_lambda(&xs, e) };
        self.m.set_lctx(saved);
        r
    }

    pub(super) fn gr_replace_mvars(&mut self, e: Expr, map: &rustc_hash::FxHashMap<u32, Expr>) -> Expr {
        if map.is_empty() || !self.m.st_ref().has_mvar(e) {
            return e;
        }
        self.m.st().replace(e, &mut |st, x, _| match st.get(x) {
            E::MVar(m) => map.get(&m).copied(),
            _ if !st.has_mvar(x) => Some(x),
            _ => None,
        })
    }

    /// `topsortMVars?`: the metavariables with those their types mention first.
    fn gr_topsort(&mut self, ms: &[Expr]) -> R<Option<Vec<Expr>>> {
        let mut out: Vec<Expr> = Vec::new();
        let mut open: Vec<Expr> = Vec::new();
        for &m in ms {
            if !self.gr_topsort_visit(ms, m, &mut open, &mut out)? {
                return Ok(None);
            }
        }
        Ok(Some(out))
    }

    fn gr_topsort_visit(&mut self, ms: &[Expr], m: Expr, open: &mut Vec<Expr>, out: &mut Vec<Expr>) -> R<bool> {
        if out.contains(&m) {
            return Ok(true);
        }
        if open.contains(&m) {
            return Ok(false);
        }
        open.push(m);
        let t = self.m.infer(m)?;
        let t = self.m.instantiate_mvars(t);
        for x in self.m.collect_mvars(t) {
            let x = self.m.st().mvar(x);
            if ms.contains(&x) && !self.gr_topsort_visit(ms, x, open, out)? {
                return Ok(false);
            }
        }
        out.push(m);
        Ok(true)
    }

    /// `SplitInfo` of a disjunction or the like, resolved.
    pub(super) fn gr_split_expr(&self, s: SplitInfo) -> Expr {
        match s {
            SplitInfo::Default(e) => e,
            SplitInfo::Imp(e) => match self.m.st_ref().get(e) {
                E::Pi(_, _, d, _) => d,
                _ => e,
            },
            SplitInfo::Arg { eq, .. } => eq,
        }
    }

    pub(super) fn gr_zero(&self) -> crate::level::Level {
        LevelStore::ZERO
    }
}
