//! Equalities between constructor applications (Lean's `Grind/Ctor.lean`, `CtorIdx.lean`, `Proj.lean`), and
//! extensionality of what is known to differ (`Ext.lean`).
#![forbid(unsafe_code)]
use super::Grind;
use crate::core::Core;
use crate::elab::Elab;
use crate::env::Kind;
use crate::expr::{BI, E, Expr};
use crate::level::LevelStore;
use crate::meta::{R, Transparency as T};
use crate::name::Name;

impl<C: Core> Elab<C> {
    /// `propagateInjEqs`: the conjuncts of an injectivity theorem's conclusion.
    fn gr_inj_eqs(&mut self, g: &mut Grind, eqs: Expr, proof: Expr, gen_: u32) -> R<()> {
        if let Some(a) = self.gr_args(eqs, g.n.and, 2) {
            let (l, r) = (self.m.st().proj(g.n.and, 0, proof), self.m.st().proj(g.n.and, 1, proof));
            self.gr_inj_eqs(g, a[0], l, gen_)?;
            return self.gr_inj_eqs(g, a[1], r, gen_);
        }
        let (a, b, heq) = match self.eq_args(eqs) {
            Some((_, a, b)) => (a, b, false),
            None => match self.gr_args(eqs, g.n.heq, 4) {
                Some(a) => (a[1], a[3], true),
                None => return Ok(()),
            },
        };
        let a = self.gr_preprocess_light(g, a)?;
        let b = self.gr_preprocess_light(g, b)?;
        self.gr_internalize(g, a, gen_, None)?;
        self.gr_internalize(g, b, gen_, None)?;
        let p = if heq { self.gr_heq(g, a, b)? } else { self.gr_eq(g, a, b)? };
        let h = self.mk_const_app("id", &[LevelStore::ZERO], &[p, proof]);
        if heq {
            self.gr_push_heq(g, a, b, h);
        } else {
            self.gr_push_eq(g, a, b, h);
        }
        Ok(())
    }

    /// `propagateCtor`.
    pub(super) fn gr_propagate_ctor(&mut self, g: &mut Grind, a: Expr, b: Expr) -> R<()> {
        let (t, s) = (self.gr_infer(g, a)?, self.gr_infer(g, b)?);
        let (t, s) = (self.gr_whnf_d(t)?, self.gr_whnf_d(s)?);
        let (f, x) = self.m.st_ref().app_args(a);
        let (f2, y) = self.m.st_ref().app_args(b);
        let gen_ = g.g.generation(a).max(g.g.generation(b));
        let (E::Const(c, us), E::Const(c2, us2)) = (self.m.st_ref().get(f), self.m.st_ref().get(f2)) else { return Ok(()) };
        if self.is_def_eq_d(t, s)? {
            if f != f2 {
                let Some(ind) = self.m.st_ref().head_const(t) else { return Ok(()) };
                let nc = self.m.st().names.str(ind, "noConfusion");
                if self.m.find(nc).is_none() {
                    return Ok(());
                }
                let h = self.gr_eq_proof(g, a, b)?;
                let h = self.gr_hint_eq(g, a, b, h)?;
                let f = g.sym.shared.false_;
                let p = self.mk_no_confusion(f, h)?;
                return self.gr_close(g, p);
            }
            let inj = self.m.st().names.str_scoped(c, "inj");
            let Some(ty) = self.m.find(inj).map(|k| k.ty) else { return Ok(()) };
            let mut n = 0;
            let mut u = ty;
            while let E::Pi(_, _, _, r) = self.m.st_ref().get(u) {
                n += 1;
                u = r;
            }
            let h = self.gr_eq_proof(g, a, b)?;
            let h = self.gr_hint_eq(g, a, b, h)?;
            let mut mask = vec![None; n];
            mask[n - 1] = Some(h);
            let lemma = self.at_transparency(T::Default, |me| me.mk_app_opt_m(inj, &mask))?;
            let ty = self.m.infer(lemma)?;
            return self.gr_inj_eqs(g, ty, lemma, gen_);
        }
        // `propagateCtorHetero`.
        let (Some(&Kind::Ctor { induct, nparams, .. }), Some(&Kind::Ctor { induct: induct2, .. })) = (self.m.const_kind(c), self.m.const_kind(c2)) else {
            return Ok(());
        };
        let (us, us2) = (self.m.st_ref().lv.list_get(us).to_vec(), self.m.st_ref().lv.list_get(us2).to_vec());
        if induct != induct2 || us.len() != us2.len() {
            return Ok(());
        }
        for (&u, &v) in us.iter().zip(&us2) {
            if !self.m.is_level_def_eq(u, v)? {
                return Ok(());
            }
        }
        if c == c2 {
            let hinj = self.m.st().names.str_scoped(c, "hinj");
            let hinj = self.gr_reserved(hinj)?;
            let hinj = self.m.st().cnst(hinj, &us);
            let p = self.m.st().apps(hinj, &x);
            let p = self.m.st().apps(p, &y);
            let ty = self.m.infer(p)?;
            self.gr_new_fact(g, p, ty, gen_);
            return Ok(());
        }
        let nc = self.m.st().names.str(induct, "noConfusion");
        let mut lv = vec![LevelStore::ZERO];
        lv.extend(us);
        let (Some(ti), Some(si)) = (self.gr_type_args(t, induct), self.gr_type_args(s, induct)) else { return Ok(()) };
        let np = nparams as usize;
        let mut args = vec![g.sym.shared.false_];
        args.extend_from_slice(&x[..np]);
        args.extend_from_slice(&ti[np..]);
        args.push(a);
        args.extend_from_slice(&y[..np]);
        args.extend_from_slice(&si[np..]);
        args.push(b);
        let nc = self.m.st().cnst(nc, &lv);
        let p = self.m.st().apps(nc, &args);
        let ty = self.m.infer(p)?;
        self.gr_new_fact(g, p, ty, gen_);
        Ok(())
    }

    /// `h` as a proof of `a = b` whose type shows it (`mkExpectedTypeHint`).
    pub(super) fn gr_hint_eq(&mut self, g: &mut Grind, a: Expr, b: Expr, h: Expr) -> R<Expr> {
        let p = self.gr_eq(g, a, b)?;
        Ok(self.mk_const_app("id", &[LevelStore::ZERO], &[p, h]))
    }

    /// The arguments of the type `t`, an application of the inductive type `ind`.
    fn gr_type_args(&self, t: Expr, ind: Name) -> Option<crate::term::Args> {
        (self.m.st_ref().head_const(t) == Some(ind)).then(|| self.m.st_ref().app_args(t).1)
    }

    /// A reserved name's theorem, made when it is missing.
    fn gr_reserved(&mut self, n: Name) -> R<Name> {
        self.realize_reserved(n)?;
        if self.m.find(n).is_none() {
            let d = self.m.st_ref().names.display(n).to_string();
            return Err(crate::elab::lean_meta::unsupported(format!("grind with the theorem `{d}`")));
        }
        Ok(n)
    }

    /// `propagateProjEq`: a projection of a constructor application is the field.
    pub(super) fn gr_propagate_proj(&mut self, g: &mut Grind, parent: Expr) -> R<()> {
        let (f, args) = self.m.st_ref().app_args(parent);
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(()) };
        let Some(p) = self.m.info().projections.get(&c).map(|p| p.to_owned()) else { return Ok(()) };
        let np = p.nparams as usize;
        if args.len() != np + 1 || !g.g.is_congr_root(parent) {
            return Ok(());
        }
        let arg = args[np];
        if !g.g.has(arg) {
            return Ok(());
        }
        let node = g.g.root_node(arg);
        let ctor = node.this;
        let (h, cargs) = self.m.st_ref().app_args(ctor);
        if self.m.st_ref().const_name(h) != Some(p.ctor) {
            return Ok(());
        }
        let new = if arg == ctor {
            parent
        } else {
            let mut fa = args[..np].to_vec();
            if node.heq_proofs {
                fa = cargs[..np].to_vec();
            }
            fa.push(ctor);
            let e = self.m.st().apps(f, &fa);
            let e = self.gr_share(g, e)?;
            let gen_ = g.g.generation(parent);
            self.gr_internalize(g, e, gen_, None)?;
            e
        };
        let Some(&v) = cargs.get(np + p.i as usize) else { return Ok(()) };
        let h = self.gr_refl(g, v, false)?;
        let h = self.gr_hint_eq(g, new, v, h)?;
        self.gr_push_eq(g, new, v, h);
        Ok(())
    }

    /// `propagateCtorIdxUp`.
    pub(super) fn gr_propagate_ctor_idx(&mut self, g: &mut Grind, e: Expr) -> R<()> {
        let (f, xs) = self.m.st_ref().app_args(e);
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(()) };
        if self.m.st_ref().names.last_str(c) != Some("ctorIdx") {
            return Ok(());
        }
        let ind = self.m.st_ref().names.prefix(c);
        let Some(&Kind::Induct { nparams, nindices, .. }) = self.m.const_kind(ind) else { return Ok(()) };
        if xs.len() != (nparams + nindices + 1) as usize {
            return Ok(());
        }
        let a = xs[xs.len() - 1];
        let node = g.g.root_node(a);
        if !node.ctor {
            return Ok(());
        }
        let Some((ctor, _)) = self.constructor_app(node.this)? else { return Ok(()) };
        let Some(&Kind::Ctor { cidx, .. }) = self.m.const_kind(ctor) else { return Ok(()) };
        if node.heq_proofs && !self.gr_same_type(g, a, node.this)? {
            let b = node.this;
            let gen_ = g.g.generation(a).max(g.g.generation(b));
            let (t, s) = (self.gr_infer(g, a)?, self.gr_infer(g, b)?);
            let (t, s) = (self.gr_whnf_d(t)?, self.gr_whnf_d(s)?);
            let (Some(ta), Some(sa)) = (self.gr_type_args(t, ind), self.gr_type_args(s, ind)) else { return Ok(()) };
            let hinj = self.m.st().names.str_scoped(c, "hinj");
            let hinj = self.gr_reserved(hinj)?;
            let E::Const(_, us) = self.m.st_ref().get(self.m.st_ref().app_fn(t)) else { return Ok(()) };
            let h = self.m.st().cnst_l(hinj, us);
            let mut args = ta.to_vec();
            args.push(a);
            args.extend_from_slice(&sa);
            args.push(b);
            let p = self.m.st().apps(h, &args);
            let ty = self.m.infer(p)?;
            self.gr_new_fact(g, p, ty, gen_);
            return Ok(());
        }
        let k = self.mk_nat_lit_expr(cidx as u64);
        let k = self.gr_share(g, k)?;
        self.gr_internalize(g, k, 0, None)?;
        let E::App(fun, _) = self.m.st_ref().get(e) else { return Ok(()) };
        let h = self.gr_eq_proof(g, a, node.this)?;
        let h = self.mk_congr_arg(fun, h)?;
        let h = self.gr_hint_eq(g, e, k, h)?;
        self.gr_push_eq(g, e, k, h);
        Ok(())
    }

    /// `getExtTheorems`: the extensionality theorems of a type that `grind` uses.
    pub(super) fn gr_ext_thms(&mut self, g: &mut Grind, ty: Expr) -> R<std::sync::Arc<Vec<Name>>> {
        if !g.cfg.ext && !g.cfg.ext_all {
            return Ok(Default::default());
        }
        if let Some(r) = g.g.ext_thms.get(&ty) {
            return Ok(r.clone());
        }
        let mut r = self.ext_theorems_of(ty)?;
        if !g.cfg.ext_all {
            r.retain(|c| g.exts.ext.contains(c));
        }
        let r = std::sync::Arc::new(r);
        g.g.ext_thms.insert(ty, r.clone());
        Ok(r)
    }

    /// `instantiateExtTheorem`: `e` is an equality known to be false, so the theorem's hypotheses fail.
    pub(super) fn gr_instantiate_ext(&mut self, g: &mut Grind, thm: Name, e: Expr) -> R<()> {
        let gen_ = g.g.generation(e);
        if gen_ >= g.cfg.gen_ {
            return Ok(());
        }
        let Some((alpha, lhs, rhs)) = self.eq_args(e) else { return Ok(()) };
        let depth = self.m.enter_depth();
        let r = (|| -> R<Option<(Expr, Expr)>> {
            let c = self.const_fresh(thm);
            let ty = self.m.infer(c)?;
            let (ms, bis, concl) = self.at_transparency(T::Default, |me| me.m.meta_telescope_reducing(ty))?;
            let Some((alpha2, l2, r2)) = self.eq_args(concl) else { return Ok(None) };
            if !self.m.is_def_eq(alpha, alpha2)? {
                return Ok(None);
            }
            for (p, x) in [(l2, lhs), (r2, rhs)] {
                if let E::MVar(m) = self.m.st_ref().get(p) {
                    self.m.assign(m, x);
                } else if !self.m.is_def_eq(p, x)? {
                    return Ok(None);
                }
            }
            for (&m, &bi) in ms.iter().zip(&bis) {
                let id = self.mvar_id(m);
                if bi == BI::Inst && !self.m.is_assigned(id) {
                    let t = self.m.infer(m)?;
                    let t = self.m.instantiate_mvars(t);
                    let Some(v) = self.gr_synth(g, t)? else { return Ok(None) };
                    if !self.m.is_def_eq(m, v)? {
                        return Ok(None);
                    }
                }
            }
            let p = self.m.st().apps(c, &ms);
            let p = self.m.instantiate_mvars(p);
            let h = self.gr_false_proof(g, e)?;
            let f = g.sym.shared.false_;
            let p = self.mk_const_app("Eq.mp", &[LevelStore::ZERO], &[e, f, h, p]);
            let left: Vec<Expr> = ms.into_iter().filter(|&m| !self.m.is_assigned(self.mvar_id(m))).collect();
            let p = self.gr_abstract_mvars(&left, p, false)?;
            let p = self.m.instantiate_mvars(p);
            let t = self.m.infer(p)?;
            if self.m.st_ref().ex.has_any_mvar(p) || self.m.st_ref().ex.has_any_mvar(t) {
                return Ok(None);
            }
            Ok(Some((p, t)))
        })();
        self.m.exit_depth(depth);
        if let Some((p, t)) = r? {
            self.gr_new_fact(g, p, t, gen_ + 1);
        }
        Ok(())
    }
}
