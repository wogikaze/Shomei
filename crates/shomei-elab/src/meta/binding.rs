//! Binding free variables and metavariables (Lean's `MetavarContext.mkBinding`).
use super::{Meta, R};
use crate::expr::{BI, E, Expr};
use crate::name::Name;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

/// A variable `mk_binding_vars` binds: a free variable or a metavariable.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Bound {
    FVar(u32),
    MVar(u32),
}

/// `mkBinding`'s flags.
#[derive(Clone, Copy, Debug)]
pub struct BindingOpts {
    pub lambda: bool,
    /// `usedOnly`: binders only for the variables the body uses.
    pub used_only: bool,
    /// `usedLetOnly`: `let`s only for the let variables the body uses.
    pub used_let_only: bool,
    /// `etaReduce`: `fun x => f x` becomes `f`.
    pub eta_reduce: bool,
    /// `generalizeNondepLet`: nondependent let variables become binders.
    pub generalize_nondep: bool,
    /// `binderInfoForMVars`.
    pub mvar_bi: BI,
}

impl Meta {
    /// Lean's `mkBinding`: `fun xs => e` (or `∀ xs, e`), the metavariables of `e` and of the binders' types whose
    /// contexts contain bound free variables eliminated (`elimMVarDeps`). A bound metavariable without a user name
    /// takes the next of `fresh`, the names Lean's `mkFreshBinderName` gives, from the last bound variable to the first.
    pub fn mk_binding_vars(&mut self, xs: &[Bound], e: Expr, o: BindingOpts, fresh: &[Name]) -> R<Expr> {
        if xs.is_empty() {
            return Ok(e);
        }
        let fvars: SmallVec<[u32; 8]> = xs.iter().filter_map(|x| match *x { Bound::FVar(i) => Some(i), Bound::MVar(_) => None }).collect();
        let abstracted: Vec<u32> = xs.iter().filter_map(|x| match *x { Bound::MVar(m) => Some(m), Bound::FVar(_) => None }).collect();
        let outer = std::mem::replace(&mut self.mvars_to_abstract, abstracted);
        let r = self.mk_binding_go(xs, &fvars, e, o, fresh);
        self.mvars_to_abstract = outer;
        r
    }

    fn mk_binding_go(&mut self, xs: &[Bound], fvars: &[u32], e: Expr, o: BindingOpts, fresh: &[Name]) -> R<Expr> {
        let mut fresh = fresh.iter().copied();
        let first_mvar = xs.iter().position(|x| matches!(x, Bound::MVar(_))).unwrap_or(xs.len());
        // The binders' names in the current context (Lean's `LocalDecl.userName`), by `fvars`' positions.
        let names = self.local_names(self.lctx, fvars);
        let mut k = fvars.len();
        let mut cache = self.take_map();
        let res = (|| {
            let mut r = self.abstract_range(xs, fvars, first_mvar, xs.len(), e, &mut cache)?;
            let mut dropped: u32 = 0;
            for i in (0..xs.len()).rev() {
                if !cache.is_empty() {
                    cache.clear();
                }
                match xs[i] {
                    Bound::FVar(x) => {
                        let d = self.fvars[x as usize].clone();
                        k -= 1;
                        let name = names[k];
                        match d.val {
                            Some(_) if !(o.generalize_nondep && d.nondep) => {
                                if o.used_let_only && !self.st.has_loose_bvar(r, dropped) {
                                    dropped += 1;
                                    continue;
                                }
                                if dropped != 0 {
                                    r = self.st.lower_loose(r, dropped, dropped);
                                    dropped = 0;
                                }
                                let v = self.fvar_val(x).expect("let value");
                                let t = self.abstract_range(xs, fvars, first_mvar, i, d.ty, &mut cache)?;
                                let v = self.abstract_range(xs, fvars, first_mvar, i, v, &mut cache)?;
                                r = self.st.mk(E::Let(name, t, v, r, d.nondep));
                            }
                            _ => {
                                if o.used_only && !self.st.has_loose_bvar(r, dropped) {
                                    dropped += 1;
                                    continue;
                                }
                                if dropped != 0 {
                                    r = self.st.lower_loose(r, dropped, dropped);
                                    dropped = 0;
                                }
                                let t = self.st.head_beta(d.ty);
                                let t = self.abstract_range(xs, fvars, first_mvar, i, t, &mut cache)?;
                                let bi = if d.val.is_some() { BI::Default } else { self.local_bi(self.lctx, x) };
                                r = self.mk_binder(o, name, bi, t, r);
                            }
                        }
                    }
                    Bound::MVar(m) => {
                        if dropped != 0 {
                            r = self.st.lower_loose(r, dropped, dropped);
                            dropped = 0;
                        }
                        let mty = self.mvar_ty(m);
                        let d = self.mvars[m as usize].clone();
                        let t = self.st.head_beta(mty);
                        let t = self.abstract_range(xs, fvars, first_mvar, i, t, &mut cache)?;
                        let name = if d.user_name == Name::ANON {
                            fresh.next().expect("a fresh binder name for each anonymous metavariable bound")
                        } else {
                            d.user_name
                        };
                        r = self.mk_binder(o, name, o.mvar_bi, t, r);
                    }
                }
            }
            if dropped != 0 {
                r = self.st.lower_loose(r, dropped, dropped);
            }
            Ok(r)
        })();
        self.give_map(cache);
        res
    }

    /// Lean's `mkLambda'` (with `etaReduce`) or `mkForall`.
    fn mk_binder(&mut self, o: BindingOpts, name: Name, bi: BI, t: Expr, b: Expr) -> Expr {
        if !o.lambda {
            return self.st.pi(name, bi, t, b);
        }
        if o.eta_reduce
            && let E::App(f, a) = self.st.get(b)
            && matches!(self.st.get(a), E::BVar(0))
            && !self.st.has_loose_bvar(f, 0)
        {
            return self.st.lower_loose(f, 1, 1);
        }
        self.st.lam(name, bi, t, b)
    }

    /// Lean's `MkBinding.abstractRange xs i e`: `e` without dependencies of its metavariables on the bound free
    /// variables, the first `i` bound variables abstracted. `xs` has no metavariable before `first_mvar`, so that up to
    /// there its first `i` are `fvars`' first `i`.
    fn abstract_range(
        &mut self,
        xs: &[Bound],
        fvars: &[u32],
        first_mvar: usize,
        i: usize,
        e: Expr,
        cache: &mut FxHashMap<Expr, Expr>,
    ) -> R<Expr> {
        let e = self.elim(fvars, e, cache)?;
        if i <= first_mvar {
            return Ok(self.abstract_fvars_newer(e, &fvars[..i]));
        }
        let xs = &xs[..i];
        let n = xs.len() as u32;
        Ok(self.st.replace(e, &mut |st, s, off| {
            if !st.has_fvar(s) && !st.has_mvar(s) {
                return Some(s);
            }
            let x = match st.get(s) {
                E::FVar(x) => Bound::FVar(x),
                E::MVar(m) => Bound::MVar(m),
                _ => return None,
            };
            let j = xs.iter().rposition(|&y| match (x, y) {
                (Bound::FVar(a), Bound::FVar(b)) => st.fvar_root(a) == st.fvar_root(b),
                _ => x == y,
            })?;
            Some(st.bvar(off + n - 1 - j as u32))
        }))
    }
}
