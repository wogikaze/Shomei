//! Lean's symbolic computation framework `Meta.Sym` (`SymM`): terms maximally shared up to alpha-equivalence, so
//! that the caches of type inference, congruence information and simplification results are keyed by the term
//! itself, and Sym's structural simplifier ([`simp`]), pattern matcher ([`pattern`]) and rewriting with Sym's
//! discrimination trees ([`rewrite`]) on top.
//!
//! The expression store already hash-conses terms structurally; [`SymState`]'s sharing table adds Lean's
//! alpha-equivalence classes: of the terms that differ only in binder names, binder infos and `let` types, the first
//! one shared is the representative every later one becomes (Lean's `AlphaShareCommon`), so results print with the
//! binder names stock gives them.
pub mod lit;
pub mod names;
pub mod pattern;
pub mod rewrite;
pub mod simp;

use super::Elab;
use crate::core::Core;
use crate::expr::{E, Expr, KV};
use crate::level::Level;
use crate::meta::{R, Transparency as T, err};
use crate::name::Name;
use names::Ns;
use rustc_hash::FxHashMap;
use std::sync::Arc;

/// Lean's `Sym.Config`.
#[derive(Clone, Copy, Debug)]
pub struct SymConfig {
    /// Whether sharing unfolds the reducible constants of a new term (the `SymM` invariant).
    pub enforce_unfold_reducible: bool,
    /// Whether sharing folds the kernel projections of a new term into projection function applications.
    pub enforce_fold_projs: bool,
}

impl Default for SymConfig {
    fn default() -> Self {
        SymConfig { enforce_unfold_reducible: true, enforce_fold_projs: true }
    }
}

/// Lean's `SharedExprs`: commonly used terms, shared first.
#[derive(Clone, Copy, Debug)]
pub struct Shared {
    pub true_: Expr,
    pub false_: Expr,
    pub nat_zero: Expr,
    pub btrue: Expr,
    pub bfalse: Expr,
    pub ord_eq: Expr,
    pub int: Expr,
}

/// The key of a term's alpha-equivalence class among shared terms (Lean's `AlphaKey`): a canonical leaf node
/// (equating local and lazily-persisted copies of the same constant/sort/literal), or an inner node by its kind
/// and its children's representatives, without binder names, binder infos and `let` types.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum AKey {
    Leaf(crate::expr::Node),
    App(Expr, Expr),
    Lam(Expr, Expr),
    Pi(Expr, Expr),
    Let(bool, Expr, Expr),
    MData(KV, Expr),
    Proj(Name, crate::expr::ProjIndex, Expr),
}

/// Lean's `ProofInstArgInfo`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ArgInfo {
    pub is_proof: bool,
    pub is_instance: bool,
}

/// Lean's `ProofInstInfo`: which arguments of a function are proofs or instances.
pub type ProofInstInfo = Arc<Vec<ArgInfo>>;

/// Lean's `CongrInfo`: how `Sym.Simp` builds congruence proofs for applications of a function.
#[derive(Clone, Debug)]
pub(in crate::elab) enum CongrInfo {
    None,
    FixedPrefix(usize, usize),
    Interlaced(Arc<Vec<bool>>),
    /// A congruence theorem: its proof, its type and its argument kinds.
    Theorem(Expr, Expr, Arc<Vec<crate::elab::simp::Kind>>),
}

/// A sharing that met a term violating the checked `SymM` invariants.
struct Violation;

/// Lean's `Sym.State` and `Sym.Context`, for one `SymM.run`.
pub struct SymState {
    pub cfg: SymConfig,
    pub shared: Shared,
    pub ns: Ns,
    set: FxHashMap<AKey, Expr>,
    /// Canonical leaf sub-keys (`Level`, `Levels`, `BigNat`, `Str`, `KV`) so local and lazily-persisted copies
    /// of identical leaves collapse to one representative.
    keys: crate::meta::termcache::ShapeKeys<false>,
    /// What each term already shared became.
    memo: FxHashMap<Expr, Expr>,
    infer: FxHashMap<Expr, Expr>,
    level: FxHashMap<Expr, Level>,
    congr: FxHashMap<Expr, CongrInfo>,
    defeq_i: FxHashMap<(Expr, Expr), bool>,
    proof_inst: FxHashMap<Name, Option<ProofInstInfo>>,
    max_fvar: FxHashMap<Expr, Option<u32>>,
}

impl<C: Core> Elab<C> {
    /// Lean's `SymM.run`: a fresh state whose shared terms are the commonly used ones.
    pub(in crate::elab) fn sym_new(&mut self, cfg: SymConfig) -> SymState {
        let ns = Ns::new(&mut self.m.st().names);
        let placeholder = self.m.st().nat_lit(0);
        let shared = Shared { true_: placeholder, false_: placeholder, nat_zero: placeholder, btrue: placeholder, bfalse: placeholder, ord_eq: placeholder, int: placeholder };
        let mut s = SymState {
            cfg,
            shared,
            ns,
            set: FxHashMap::default(),
            keys: Default::default(),
            memo: FxHashMap::default(),
            infer: FxHashMap::default(),
            level: FxHashMap::default(),
            congr: FxHashMap::default(),
            defeq_i: FxHashMap::default(),
            proof_inst: FxHashMap::default(),
            max_fvar: FxHashMap::default(),
        };
        let ns = s.ns.clone();
        let mk = |me: &mut Self, s: &mut SymState, n: Name| {
            let e = me.m.st().cnst(n, &[]);
            me.sym_share_unchecked(s, e)
        };
        s.shared.false_ = mk(self, &mut s, ns.false_);
        s.shared.true_ = mk(self, &mut s, ns.true_);
        s.shared.bfalse = mk(self, &mut s, ns.bool_false);
        s.shared.btrue = mk(self, &mut s, ns.bool_true);
        let zero = self.m.st().nat_lit(0);
        s.shared.nat_zero = self.sym_share_unchecked(&mut s, zero);
        s.shared.ord_eq = mk(self, &mut s, ns.ordering_eq);
        s.shared.int = mk(self, &mut s, ns.int);
        s
    }

    // Sharing.

    /// Lean's `shareCommon`: `e` maximally shared up to alpha-equivalence. With the configuration's checks, a term
    /// with a new reducible constant or kernel projection is first repaired (`unfoldReducible`, `foldProjs`).
    pub(in crate::elab) fn sym_share(&mut self, s: &mut SymState, e: Expr) -> R<Expr> {
        let (red, proj) = (s.cfg.enforce_unfold_reducible, s.cfg.enforce_fold_projs);
        if !red && !proj {
            return Ok(self.sym_share_unchecked(s, e));
        }
        match self.share_go(s, e, red, proj) {
            Ok(r) => Ok(r),
            Err(Violation) => {
                if self.m.st_ref().ex.lbr(e) > 0 {
                    return err("internal error, expression has loose bound variables at `shareCommon`");
                }
                let mut e = e;
                if red {
                    e = self.sym_unfold_reducible(e)?;
                }
                if proj {
                    e = self.sym_fold_projs(e)?;
                }
                if red {
                    e = self.sym_unfold_reducible(e)?;
                }
                Ok(self.sym_share_unchecked(s, e))
            }
        }
    }

    /// Lean's `shareCommonInc` (`share`), for a term built from shared parts: the same table as [`Self::sym_share`].
    pub(in crate::elab) fn sym_share_inc(&mut self, s: &mut SymState, e: Expr) -> R<Expr> {
        self.sym_share(s, e)
    }

    /// Lean's `shareCommonWithoutChecks`.
    pub(in crate::elab) fn sym_share_unchecked(&mut self, s: &mut SymState, e: Expr) -> Expr {
        match self.share_go(s, e, false, false) {
            Ok(r) => r,
            Err(Violation) => unreachable!("sharing without checks"),
        }
    }

    fn share_go(&mut self, s: &mut SymState, e: Expr, red: bool, proj: bool) -> Result<Expr, Violation> {
        if let Some(&r) = s.memo.get(&e) {
            return Ok(r);
        }
        let st = self.m.st_ref();
        let view = st.get(e);
        let (key, rebuilt) = match view {
            E::BVar(_) | E::FVar(_) | E::MVar(_) | E::Nat(_) => (AKey::Leaf(crate::expr::Node::of(view)), e),
            E::Sort(l) => (AKey::Leaf(crate::expr::Node::of(E::Sort(s.keys.level_key(st, l)))), e),
            E::BigNat(id) => (AKey::Leaf(crate::expr::Node::of(E::BigNat(s.keys.bignat_key(st, id)))), e),
            E::Str(id) => (AKey::Leaf(crate::expr::Node::of(E::Str(s.keys.str_key(st, id)))), e),
            E::Const(c, us) => {
                let key = AKey::Leaf(crate::expr::Node::of(E::Const(c, s.keys.level_list_key(st, us))));
                if red && !s.set.contains_key(&key) && self.sym_is_unfold_reducible_candidate(s, c) {
                    return Err(Violation);
                }
                (key, e)
            }
            E::App(f, a) => {
                let f2 = self.share_go(s, f, red, proj)?;
                let a2 = self.share_go(s, a, red, proj)?;
                let r = if f2 == f && a2 == a { e } else { self.m.st().app(f2, a2) };
                (AKey::App(f2, a2), r)
            }
            E::Lam(x, bi, d, b) => {
                let d2 = self.share_go(s, d, red, proj)?;
                let b2 = self.share_go(s, b, red, proj)?;
                let r = if d2 == d && b2 == b { e } else { self.m.st().lam(x, bi, d2, b2) };
                (AKey::Lam(d2, b2), r)
            }
            E::Pi(x, bi, d, b) => {
                let d2 = self.share_go(s, d, red, proj)?;
                let b2 = self.share_go(s, b, red, proj)?;
                let r = if d2 == d && b2 == b { e } else { self.m.st().pi(x, bi, d2, b2) };
                (AKey::Pi(d2, b2), r)
            }
            E::Let(x, t, v, b, nd) => {
                let t2 = self.share_go(s, t, red, proj)?;
                let v2 = self.share_go(s, v, red, proj)?;
                let b2 = self.share_go(s, b, red, proj)?;
                let r = if t2 == t && v2 == v && b2 == b { e } else { self.m.st().mk(E::Let(x, t2, v2, b2, nd)) };
                (AKey::Let(nd, v2, b2), r)
            }
            E::MData(kv, b) => {
                let kv_key = s.keys.kv_key(st, kv);
                let b2 = self.share_go(s, b, red, proj)?;
                let r = if b2 == b { e } else { self.m.st().mdata(kv, b2) };
                (AKey::MData(kv_key, b2), r)
            }
            E::Proj(n, i, b) => {
                if proj {
                    return Err(Violation);
                }
                let i_key = s.keys.proj_index_key(st, i);
                let b2 = self.share_go(s, b, red, proj)?;
                let r = if b2 == b { e } else { self.m.st().mk(E::Proj(n, i, b2)) };
                (AKey::Proj(n, i_key, b2), r)
            }
        };
        let r = *s.set.entry(key).or_insert(rebuilt);
        s.memo.insert(e, r);
        s.memo.insert(rebuilt, r);
        Ok(r)
    }

    /// Lean's `isUnfoldReducibleCandidate`: a reducible constant other than `grind`'s gadgets and projection functions.
    pub(in crate::elab) fn sym_is_unfold_reducible_candidate(&self, s: &SymState, c: Name) -> bool {
        self.m.info().red(c) == crate::info::Red::Reducible
            && c != s.ns.grind_eq_match
            && c != s.ns.grind_match_cond
            && c != s.ns.grind_nested_decidable
            && self.m.info().projections.get(&c).is_none()
    }

    /// Lean's `Sym.unfoldReducible`: every reducible constant (`isUnfoldReducibleCandidate`) that unfolds unfolded,
    /// as `Meta.transform` with `unfoldReducibleStep` as `pre`.
    pub(in crate::elab) fn sym_unfold_reducible(&mut self, e: Expr) -> R<Expr> {
        let ns = Ns::new(&mut self.m.st().names);
        let dummy = SymState::names_only(ns, self);
        if !self.sym_has_unfold_target(&dummy, e) {
            return Ok(e);
        }
        let mut cache = FxHashMap::default();
        self.unfold_reducible_go(&dummy, e, &mut cache)
    }

    fn sym_has_unfold_target(&mut self, s: &SymState, e: Expr) -> bool {
        let mut seen = rustc_hash::FxHashSet::default();
        let mut todo = vec![e];
        while let Some(x) = todo.pop() {
            if !seen.insert(x) {
                continue;
            }
            match self.m.st_ref().get(x) {
                E::Const(c, _) => {
                    if self.sym_is_unfold_reducible_candidate(s, c) {
                        return true;
                    }
                }
                E::App(f, a) => todo.extend([f, a]),
                E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => todo.extend([d, b]),
                E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
                E::MData(_, b) | E::Proj(_, _, b) => todo.push(b),
                _ => {}
            }
        }
        false
    }

    fn unfold_reducible_go(&mut self, s: &SymState, e: Expr, cache: &mut FxHashMap<Expr, Expr>) -> R<Expr> {
        if let Some(&r) = cache.get(&e) {
            return Ok(r);
        }
        // `pre`: an application of (or a bare) unfoldable reducible constant is unfolded and visited again.
        let head = self.m.st_ref().app_fn(e);
        if let E::Const(c, _) = self.m.st_ref().get(head)
            && self.sym_is_unfold_reducible_candidate(s, c)
            && let Some(v) = self.m.unfold_definition(e)?
        {
            let r = self.unfold_reducible_go(s, v, cache)?;
            cache.insert(e, r);
            return Ok(r);
        }
        let r = match self.m.st_ref().get(e) {
            E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(e);
                let f2 = self.unfold_reducible_go(s, f, cache)?;
                let args2: Vec<Expr> = args.iter().map(|&a| self.unfold_reducible_go(s, a, cache)).collect::<R<_>>()?;
                self.m.st().apps(f2, &args2)
            }
            E::Lam(x, bi, d, b) => {
                let d2 = self.unfold_reducible_go(s, d, cache)?;
                let b2 = self.unfold_reducible_go(s, b, cache)?;
                self.m.st().lam(x, bi, d2, b2)
            }
            E::Pi(x, bi, d, b) => {
                let d2 = self.unfold_reducible_go(s, d, cache)?;
                let b2 = self.unfold_reducible_go(s, b, cache)?;
                self.m.st().pi(x, bi, d2, b2)
            }
            E::Let(x, t, v, b, nd) => {
                let t2 = self.unfold_reducible_go(s, t, cache)?;
                let v2 = self.unfold_reducible_go(s, v, cache)?;
                let b2 = self.unfold_reducible_go(s, b, cache)?;
                self.m.st().mk(E::Let(x, t2, v2, b2, nd))
            }
            E::MData(kv, b) => {
                let b2 = self.unfold_reducible_go(s, b, cache)?;
                self.m.st().mdata(kv, b2)
            }
            E::Proj(n, i, b) => {
                let b2 = self.unfold_reducible_go(s, b, cache)?;
                self.m.st().mk(E::Proj(n, i, b2))
            }
            _ => e,
        };
        cache.insert(e, r);
        Ok(r)
    }

    /// Lean's `Sym.foldProjs`: kernel projections of structures folded into projection function applications
    /// (`mkProjection` at default transparency), bottom-up, each result visited again.
    pub(in crate::elab) fn sym_fold_projs(&mut self, e: Expr) -> R<Expr> {
        if !self.has_proj(e) {
            return Ok(e);
        }
        let mut cache = FxHashMap::default();
        self.fold_projs_go(e, &mut cache)
    }

    fn has_proj(&mut self, e: Expr) -> bool {
        let mut seen = rustc_hash::FxHashSet::default();
        let mut todo = vec![e];
        while let Some(x) = todo.pop() {
            if !seen.insert(x) {
                continue;
            }
            match self.m.st_ref().get(x) {
                E::Proj(..) => return true,
                E::App(f, a) => todo.extend([f, a]),
                E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => todo.extend([d, b]),
                E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
                E::MData(_, b) => todo.push(b),
                _ => {}
            }
        }
        false
    }

    fn fold_projs_go(&mut self, e: Expr, cache: &mut FxHashMap<Expr, Expr>) -> R<Expr> {
        if let Some(&r) = cache.get(&e) {
            return Ok(r);
        }
        let r = match self.m.st_ref().get(e) {
            E::App(f, a) => {
                let f2 = self.fold_projs_go(f, cache)?;
                let a2 = self.fold_projs_go(a, cache)?;
                self.m.st().app(f2, a2)
            }
            E::Lam(x, bi, d, b) => {
                let d2 = self.fold_projs_go(d, cache)?;
                let b2 = self.fold_projs_go(b, cache)?;
                self.m.st().lam(x, bi, d2, b2)
            }
            E::Pi(x, bi, d, b) => {
                let d2 = self.fold_projs_go(d, cache)?;
                let b2 = self.fold_projs_go(b, cache)?;
                self.m.st().pi(x, bi, d2, b2)
            }
            E::Let(x, t, v, b, nd) => {
                let t2 = self.fold_projs_go(t, cache)?;
                let v2 = self.fold_projs_go(v, cache)?;
                let b2 = self.fold_projs_go(b, cache)?;
                self.m.st().mk(E::Let(x, t2, v2, b2, nd))
            }
            E::MData(kv, b) => {
                let b2 = self.fold_projs_go(b, cache)?;
                self.m.st().mdata(kv, b2)
            }
            E::Proj(sn, i, b) => {
                let b2 = self.fold_projs_go(b, cache)?;
                let p = self.m.st().mk(E::Proj(sn, i, b2));
                // `post`: a projection of a known structure becomes its projection function's application.
                let field = self.m.info().structures.get(&sn).and_then(|si| i.small().and_then(|i| si.field_names.get(i as usize).copied()));
                match field {
                    Some(field) if self.m.st_ref().ex.lbr(b2) == 0 => {
                        let saved = self.m.save();
                        let t = self.m.transparency();
                        self.m.set_transparency(T::Default);
                        let r = self.mk_projection(b2, field);
                        self.m.set_transparency(t);
                        match r {
                            Ok(v) => self.fold_projs_go(v, cache)?,
                            Err(_) => {
                                self.m.restore(saved);
                                p
                            }
                        }
                    }
                    _ => p,
                }
            }
            _ => e,
        };
        cache.insert(e, r);
        Ok(r)
    }

    // Cached queries.

    /// Lean's `Sym.inferType`: the shared type, cached by term.
    pub(in crate::elab) fn sym_infer(&mut self, s: &mut SymState, e: Expr) -> R<Expr> {
        if let Some(&t) = s.infer.get(&e) {
            return Ok(t);
        }
        let t = self.m.infer(e)?;
        let t = self.sym_share_inc(s, t)?;
        s.infer.insert(e, t);
        Ok(t)
    }

    /// Lean's `Sym.getLevel`, cached by type.
    pub(in crate::elab) fn sym_level(&mut self, s: &mut SymState, ty: Expr) -> R<Level> {
        if let Some(&u) = s.level.get(&ty) {
            return Ok(u);
        }
        let u = self.m.get_level(ty)?;
        s.level.insert(ty, u);
        Ok(u)
    }

    /// Lean's `Sym.mkEqRefl`.
    pub(in crate::elab) fn sym_eq_refl(&mut self, s: &mut SymState, e: Expr) -> R<Expr> {
        let t = self.sym_infer(s, e)?;
        let u = self.sym_level(s, t)?;
        let c = self.m.st().cnst(s.ns.eq_refl, &[u]);
        Ok(self.m.st().apps(c, &[t, e]))
    }

    /// Lean's `Sym.isDefEqI`: `isDefEq` at instances transparency, cached by the pair.
    pub(in crate::elab) fn sym_is_def_eq_i(&mut self, s: &mut SymState, a: Expr, b: Expr) -> R<bool> {
        if let Some(&r) = s.defeq_i.get(&(a, b)) {
            return Ok(r);
        }
        let r = self.m.with_transparency(T::Instances, |m| m.is_def_eq(a, b))?;
        s.defeq_i.insert((a, b), r);
        Ok(r)
    }

    /// Lean's `getProofInstInfo?`: which arguments of constant `c` are proofs or instances, `None` if none is.
    pub(in crate::elab) fn sym_proof_inst_info(&mut self, s: &mut SymState, c: Name) -> R<Option<ProofInstInfo>> {
        if let Some(r) = s.proof_inst.get(&c) {
            return Ok(r.clone());
        }
        let r = self.mk_proof_inst_info(s, c)?;
        s.proof_inst.insert(c, r.clone());
        Ok(r)
    }

    /// Lean's `mkProofInstInfo?`: over the binders of the preprocessed type of `c`, after `whnf` (`forallTelescopeReducing`).
    pub(in crate::elab) fn mk_proof_inst_info(&mut self, s: &SymState, c: Name) -> R<Option<ProofInstInfo>> {
        let Some(k) = self.m.find(c).cloned() else { return err(format!("unknown constant `{}`", self.m.st_ref().names.display(c))) };
        let ty = self.sym_preprocess_type(s, k.ty, false)?;
        let saved = self.m.lctx();
        let (xs, _) = self.m.forall_telescope_reducing(ty)?;
        let r = self.proof_inst_arg_info(&xs)?;
        self.m.set_lctx(saved);
        Ok(r)
    }

    /// Lean's `mkProofInstArgInfo?` of the free variables `xs`.
    pub(in crate::elab) fn proof_inst_arg_info(&mut self, xs: &[Expr]) -> R<Option<ProofInstInfo>> {
        let mut found = false;
        let mut v = Vec::with_capacity(xs.len());
        for &x in xs {
            let ty = self.m.fdecl(self.m.fvar_id(x)).ty;
            let is_instance = self.is_class_quick(ty);
            let is_proof = self.m.is_prop(ty)?;
            found |= is_instance || is_proof;
            v.push(ArgInfo { is_proof, is_instance });
        }
        Ok(found.then(|| Arc::new(v)))
    }

    /// Lean's `isClass?` on a type's syntax, without unfolding (`Sym.isClass?`'s environment check): the head of
    /// the type's conclusion is a class.
    fn is_class_quick(&mut self, ty: Expr) -> bool {
        let mut t = ty;
        loop {
            match self.m.st_ref().get(t) {
                E::Pi(_, _, _, b) => t = b,
                E::MData(_, b) => t = b,
                _ => break,
            }
        }
        let head = self.m.st_ref().app_fn(t);
        match self.m.st_ref().get(head) {
            E::Const(c, _) => self.m.info().is_class(c),
            _ => false,
        }
    }

    /// Lean's `Sym.preprocessType`: reducible constants unfolded, beta- and zeta-reduced (only the left-hand side
    /// of an equation or `Iff` with `zeta_lhs_only`), and eta-reduced everywhere.
    pub(in crate::elab) fn sym_preprocess_type(&mut self, s: &SymState, ty: Expr, zeta_lhs_only: bool) -> R<Expr> {
        let ty = self.sym_unfold_reducible(ty)?;
        let ty = self.sym_beta_reduce_all(ty);
        let ty = if zeta_lhs_only {
            let saved = self.m.lctx();
            let (xs, body) = self.m.forall_telescope(ty);
            let (f, args) = self.m.st_ref().app_args(body);
            let r = match self.m.st_ref().get(f) {
                E::Const(c, _) if c == s.ns.eq && args.len() == 3 => {
                    let l = self.sym_zeta_reduce(args[1]);
                    let b = self.m.st().apps(f, &[args[0], l, args[2]]);
                    self.m.mk_forall(&xs, b)?
                }
                E::Const(c, _) if self.m.st_ref().names.display(c) == "Iff" && args.len() == 2 => {
                    let l = self.sym_zeta_reduce(args[0]);
                    let b = self.m.st().apps(f, &[l, args[1]]);
                    self.m.mk_forall(&xs, b)?
                }
                _ => {
                    self.m.set_lctx(saved);
                    self.sym_zeta_reduce(ty)
                }
            };
            self.m.set_lctx(saved);
            r
        } else {
            self.sym_zeta_reduce(ty)
        };
        Ok(self.eta_reduce_all(ty))
    }

    /// Lean's `Core.betaReduce`: every beta-redex reduced.
    pub(in crate::elab) fn sym_beta_reduce_all(&mut self, e: Expr) -> Expr {
        let mut cache = FxHashMap::default();
        self.beta_all_go(e, &mut cache)
    }

    fn beta_all_go(&mut self, e: Expr, cache: &mut FxHashMap<Expr, Expr>) -> Expr {
        if let Some(&r) = cache.get(&e) {
            return r;
        }
        let r = match self.m.st_ref().get(e) {
            E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(e);
                if self.m.st_ref().is_beta_fn(f) {
                    let b = self.m.st().beta(f, &args);
                    self.beta_all_go(b, cache)
                } else {
                    let f2 = self.beta_all_go(f, cache);
                    let args2: Vec<Expr> = args.iter().map(|&a| self.beta_all_go(a, cache)).collect();
                    self.m.st().apps(f2, &args2)
                }
            }
            E::Lam(x, bi, d, b) => {
                let d2 = self.beta_all_go(d, cache);
                let b2 = self.beta_all_go(b, cache);
                self.m.st().lam(x, bi, d2, b2)
            }
            E::Pi(x, bi, d, b) => {
                let d2 = self.beta_all_go(d, cache);
                let b2 = self.beta_all_go(b, cache);
                self.m.st().pi(x, bi, d2, b2)
            }
            E::Let(x, t, v, b, nd) => {
                let t2 = self.beta_all_go(t, cache);
                let v2 = self.beta_all_go(v, cache);
                let b2 = self.beta_all_go(b, cache);
                self.m.st().mk(E::Let(x, t2, v2, b2, nd))
            }
            E::MData(kv, b) => {
                let b2 = self.beta_all_go(b, cache);
                self.m.st().mdata(kv, b2)
            }
            E::Proj(n, i, b) => {
                let b2 = self.beta_all_go(b, cache);
                self.m.st().mk(E::Proj(n, i, b2))
            }
            _ => e,
        };
        cache.insert(e, r);
        r
    }

    /// Lean's `zetaReduce` (without `zetaDelta`): every `let` replaced by its body instantiated with its value.
    pub(in crate::elab) fn sym_zeta_reduce(&mut self, e: Expr) -> Expr {
        let mut cache = FxHashMap::default();
        self.zeta_go(e, &mut cache)
    }

    fn zeta_go(&mut self, e: Expr, cache: &mut FxHashMap<Expr, Expr>) -> Expr {
        if let Some(&r) = cache.get(&e) {
            return r;
        }
        let r = match self.m.st_ref().get(e) {
            E::Let(_, _, v, b, _) => {
                let v2 = self.zeta_go(v, cache);
                let b = self.m.st().instantiate1(b, v2);
                self.zeta_go(b, cache)
            }
            E::App(f, a) => {
                let f2 = self.zeta_go(f, cache);
                let a2 = self.zeta_go(a, cache);
                self.m.st().app(f2, a2)
            }
            E::Lam(x, bi, d, b) => {
                let d2 = self.zeta_go(d, cache);
                let b2 = self.zeta_go(b, cache);
                self.m.st().lam(x, bi, d2, b2)
            }
            E::Pi(x, bi, d, b) => {
                let d2 = self.zeta_go(d, cache);
                let b2 = self.zeta_go(b, cache);
                self.m.st().pi(x, bi, d2, b2)
            }
            E::MData(kv, b) => {
                let b2 = self.zeta_go(b, cache);
                self.m.st().mdata(kv, b2)
            }
            E::Proj(n, i, b) => {
                let b2 = self.zeta_go(b, cache);
                self.m.st().mk(E::Proj(n, i, b2))
            }
            _ => e,
        };
        cache.insert(e, r);
        r
    }

    /// Lean's `Sym.etaReduce`: `fun x₁ … xₙ => f x₁ … xₙ` to `f` when `f` mentions none of the `xᵢ`, else `e`.
    pub(in crate::elab) fn sym_eta_reduce(&mut self, e: Expr) -> Expr {
        if !matches!(self.m.st_ref().get(e), E::Lam(..)) {
            return e;
        }
        let mut n = 0u32;
        let mut body = e;
        while let E::Lam(_, _, _, b) = self.m.st_ref().get(body) {
            body = b;
            n += 1;
        }
        let mut f = body;
        for i in 0..n {
            match self.m.st_ref().get(f) {
                E::App(g, a) if matches!(self.m.st_ref().get(a), E::BVar(j) if j == i) => f = g,
                _ => return e,
            }
        }
        if (0..n).any(|i| self.m.st_ref().has_loose_bvar(f, i)) {
            return e;
        }
        self.m.st().lower_loose(f, n, n)
    }

    /// Lean's `etaReduceAll`: [`Self::sym_eta_reduce`] at every subterm.
    pub(in crate::elab) fn eta_reduce_all(&mut self, e: Expr) -> Expr {
        let mut cache = FxHashMap::default();
        self.eta_all_go(e, &mut cache)
    }

    fn eta_all_go(&mut self, e: Expr, cache: &mut FxHashMap<Expr, Expr>) -> Expr {
        if let Some(&r) = cache.get(&e) {
            return r;
        }
        let r = match self.m.st_ref().get(e) {
            E::Lam(x, bi, d, b) => {
                let e2 = self.sym_eta_reduce(e);
                if e2 != e {
                    self.eta_all_go(e2, cache)
                } else {
                    let d2 = self.eta_all_go(d, cache);
                    let b2 = self.eta_all_go(b, cache);
                    self.m.st().lam(x, bi, d2, b2)
                }
            }
            E::Pi(x, bi, d, b) => {
                let d2 = self.eta_all_go(d, cache);
                let b2 = self.eta_all_go(b, cache);
                self.m.st().pi(x, bi, d2, b2)
            }
            E::Let(x, t, v, b, nd) => {
                let t2 = self.eta_all_go(t, cache);
                let v2 = self.eta_all_go(v, cache);
                let b2 = self.eta_all_go(b, cache);
                self.m.st().mk(E::Let(x, t2, v2, b2, nd))
            }
            E::App(f, a) => {
                let f2 = self.eta_all_go(f, cache);
                let a2 = self.eta_all_go(a, cache);
                self.m.st().app(f2, a2)
            }
            E::MData(kv, b) => {
                let b2 = self.eta_all_go(b, cache);
                self.m.st().mdata(kv, b2)
            }
            E::Proj(n, i, b) => {
                let b2 = self.eta_all_go(b, cache);
                self.m.st().mk(E::Proj(n, i, b2))
            }
            _ => e,
        };
        cache.insert(e, r);
        r
    }

    /// Lean's `normalizeLevels`: the universe levels of constants and sorts normalized.
    pub(in crate::elab) fn sym_normalize_levels(&mut self, e: Expr) -> Expr {
        let mut cache = FxHashMap::default();
        self.normalize_levels_go(e, &mut cache)
    }

    fn normalize_levels_go(&mut self, e: Expr, cache: &mut FxHashMap<Expr, Expr>) -> Expr {
        if let Some(&r) = cache.get(&e) {
            return r;
        }
        let r = match self.m.st_ref().get(e) {
            E::Sort(u) => {
                let u2 = self.m.normalize_level(u);
                self.m.st().sort(u2)
            }
            E::Const(c, us) => {
                let ls: Vec<Level> = self.m.st_ref().lv.list_get(us).to_vec();
                let ls2: Vec<Level> = ls.iter().map(|&l| self.m.normalize_level(l)).collect();
                self.m.st().cnst(c, &ls2)
            }
            E::App(f, a) => {
                let f2 = self.normalize_levels_go(f, cache);
                let a2 = self.normalize_levels_go(a, cache);
                self.m.st().app(f2, a2)
            }
            E::Lam(x, bi, d, b) => {
                let d2 = self.normalize_levels_go(d, cache);
                let b2 = self.normalize_levels_go(b, cache);
                self.m.st().lam(x, bi, d2, b2)
            }
            E::Pi(x, bi, d, b) => {
                let d2 = self.normalize_levels_go(d, cache);
                let b2 = self.normalize_levels_go(b, cache);
                self.m.st().pi(x, bi, d2, b2)
            }
            E::Let(x, t, v, b, nd) => {
                let t2 = self.normalize_levels_go(t, cache);
                let v2 = self.normalize_levels_go(v, cache);
                let b2 = self.normalize_levels_go(b, cache);
                self.m.st().mk(E::Let(x, t2, v2, b2, nd))
            }
            E::MData(kv, b) => {
                let b2 = self.normalize_levels_go(b, cache);
                self.m.st().mdata(kv, b2)
            }
            E::Proj(n, i, b) => {
                let b2 = self.normalize_levels_go(b, cache);
                self.m.st().mk(E::Proj(n, i, b2))
            }
            _ => e,
        };
        cache.insert(e, r);
        r
    }

    // Goals.

    /// Lean's `Sym.preprocessMVar`: goal `g` replaced by a new goal whose target and local declarations are
    /// instantiated and shared (unfolding reducible constants and folding projections as the configuration says). A
    /// declaration that changes becomes a new declaration of the same variable (an alias of it), later ones and the
    /// target mentioning the new one.
    pub(in crate::elab) fn sym_preprocess_mvar(&mut self, s: &mut SymState, g: u32) -> R<u32> {
        let d = self.m.mdecl(g).clone();
        self.m.set_lctx(d.lctx);
        let xs = self.m.ctx_fvars(d.lctx);
        // The context node after each prefix of `xs`.
        let mut prefixes = vec![d.lctx];
        let mut c = d.lctx;
        while let Some((prev, _)) = self.m.ctx_tail(c) {
            prefixes.push(prev);
            c = prev;
        }
        prefixes.reverse();
        let mut subst: Vec<(u32, Expr)> = Vec::new();
        let mut ctx = crate::meta::Ctx(0);
        let mut started = false;
        for (i, &x) in xs.iter().enumerate() {
            let fd = self.m.fdecl(x).clone();
            let name = self.m.local_name(d.lctx, x);
            let bi = self.m.local_bi(d.lctx, x);
            let ty = self.subst_fvars(fd.ty, &subst);
            let ty = self.m.instantiate_mvars(ty);
            let ty = self.sym_share(s, ty)?;
            let val = match fd.val {
                Some(v) => {
                    let v = self.subst_fvars(v, &subst);
                    let v = self.m.instantiate_mvars(v);
                    Some(self.sym_share(s, v)?)
                }
                None => None,
            };
            if ty == fd.ty && val == fd.val && !started {
                ctx = prefixes[i + 1];
                continue;
            }
            started = true;
            if ty == fd.ty && val == fd.val {
                ctx = self.m.ctx_push_bi(ctx, x, name, bi);
                continue;
            }
            self.m.set_lctx(ctx);
            let nv = self.m.push_local_alias(prefixes[i + 1], x, ty, val, fd.nondep);
            ctx = self.m.lctx();
            subst.push((x, nv));
        }
        if !started {
            ctx = d.lctx;
        }
        self.m.set_lctx(ctx);
        let ty = self.subst_fvars(d.ty, &subst);
        let ty = self.m.instantiate_mvars(ty);
        let ty = self.sym_share(s, ty)?;
        let ng = self.m.new_mvar_named(ty, crate::meta::MKind::SyntheticOpaque, d.user_name);
        self.m.assign(g, ng);
        Ok(self.mvar_id(ng))
    }

    /// `e` with the free variables of `subst` replaced.
    fn subst_fvars(&mut self, e: Expr, subst: &[(u32, Expr)]) -> Expr {
        if subst.is_empty() || !self.m.st_ref().has_fvar(e) {
            return e;
        }
        self.m.st().replace(e, &mut |st, x, _| {
            if !st.has_fvar(x) {
                return Some(x);
            }
            match st.get(x) {
                E::FVar(y) => Some(subst.iter().find(|(z, _)| *z == y).map_or(x, |&(_, v)| v)),
                _ => None,
            }
        })
    }

    /// Lean's `getMaxFVar?`: the free variable of `e` declared last (by its declaration's position), `None` when `e`
    /// has none; for a metavariable, the last variable of its context.
    pub(in crate::elab) fn sym_max_fvar(&mut self, s: &mut SymState, e: Expr) -> Option<u32> {
        if let Some(&r) = s.max_fvar.get(&e) {
            return r;
        }
        let st = self.m.st_ref();
        if !st.has_fvar(e) && !st.ex.has_mvar(e) {
            return None;
        }
        let r = match st.get(e) {
            E::FVar(x) => Some(x),
            E::MVar(m) => {
                let c = self.m.mdecl(m).lctx;
                self.m.ctx_tail(c).map(|(_, x)| x)
            }
            E::App(f, a) => {
                let (x, y) = (self.sym_max_fvar(s, f), self.sym_max_fvar(s, a));
                self.later_fvar(x, y)
            }
            E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => {
                let (x, y) = (self.sym_max_fvar(s, d), self.sym_max_fvar(s, b));
                self.later_fvar(x, y)
            }
            E::Let(_, t, v, b, _) => {
                let x = self.sym_max_fvar(s, t);
                let y = self.sym_max_fvar(s, v);
                let z = self.sym_max_fvar(s, b);
                let xy = self.later_fvar(x, y);
                self.later_fvar(xy, z)
            }
            E::MData(_, b) | E::Proj(_, _, b) => self.sym_max_fvar(s, b),
            _ => None,
        };
        s.max_fvar.insert(e, r);
        r
    }

    fn later_fvar(&self, x: Option<u32>, y: Option<u32>) -> Option<u32> {
        match (x, y) {
            (Some(a), Some(b)) => Some(if self.fvar_index(a) >= self.fvar_index(b) { a } else { b }),
            (a, None) => a,
            (None, b) => b,
        }
    }

    /// A free variable's position in the current context (Lean's `LocalDecl.index`), by its root.
    pub(in crate::elab) fn fvar_index(&self, x: u32) -> usize {
        let xs = self.m.ctx_fvars(self.m.lctx());
        self.m.st_ref().fvar_pos(&xs, x).unwrap_or(usize::MAX)
    }

    // Small term helpers.

    /// Lean's `Expr.cleanupAnnotations`: metadata and type annotations (`optParam`, `autoParam`, `outParam`)
    /// around `e` removed.
    pub(in crate::elab) fn sym_cleanup_annotations(&mut self, mut e: Expr) -> Expr {
        loop {
            let mut x = e;
            while let E::MData(_, b) = self.m.st_ref().get(x) {
                x = b;
            }
            let x = self.m.consume_type_annotations(x);
            if x == e {
                return e;
            }
            e = x;
        }
    }

    /// The arguments of `e` (after `cleanupAnnotations`) when it applies constant `c` to exactly `n` arguments, as
    /// `match_expr` matches.
    pub(in crate::elab) fn match_app(&mut self, e: Expr, c: Name, n: usize) -> Option<crate::term::Args> {
        let e = self.sym_cleanup_annotations(e);
        let (f, args) = self.m.st_ref().app_args(e);
        (args.len() == n && self.m.st_ref().is_const_of(f, c)).then_some(args)
    }

    /// Lean's `Expr.consumeMData`.
    pub(in crate::elab) fn sym_consume_mdata(&self, mut e: Expr) -> Expr {
        while let E::MData(_, b) = self.m.st_ref().get(e) {
            e = b;
        }
        e
    }
}

impl SymState {
    /// A state for the name table alone, for queries that never share.
    fn names_only<C: Core>(ns: Ns, el: &mut Elab<C>) -> SymState {
        let p = el.m.st().nat_lit(0);
        SymState {
            cfg: SymConfig::default(),
            shared: Shared { true_: p, false_: p, nat_zero: p, btrue: p, bfalse: p, ord_eq: p, int: p },
            ns,
            set: FxHashMap::default(),
            keys: Default::default(),
            memo: FxHashMap::default(),
            infer: FxHashMap::default(),
            level: FxHashMap::default(),
            congr: FxHashMap::default(),
            defeq_i: FxHashMap::default(),
            proof_inst: FxHashMap::default(),
            max_fvar: FxHashMap::default(),
        }
    }

    pub fn is_true(&self, e: Expr) -> bool {
        e == self.shared.true_
    }
    pub fn is_false(&self, e: Expr) -> bool {
        e == self.shared.false_
    }
    pub fn is_btrue(&self, e: Expr) -> bool {
        e == self.shared.btrue
    }
    pub fn is_bfalse(&self, e: Expr) -> bool {
        e == self.shared.bfalse
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Env, Store};
    use crate::expr::Node;
    use crate::meta::Meta;

    // Uses a part of leap-elab that Shomei does not have (its kernel worker, its Lean runtime or its lazily decoded terms).
    #[cfg(any())]
    #[test]
    fn sym_share_equates_local_and_lazily_persisted_leaves() {
        let mut el = Elab::new(Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default()));
        let false_name = el.m.st().names.of("False");
        let decide_name = el.m.st().names.of("decide");
        // Intern `False` locally first (as elaborating `decide False = false` does).
        let false_local = el.m.st().cnst(false_name, &[]);
        let decide_local = el.m.st().cnst(decide_name, &[]);
        let app_local = el.m.st().app(decide_local, false_local);

        // Simulate mid-command lazy constant decoding persisting `False` with a distinct Expr ID.
        let p_empty = el.m.st_ref().lv.intern_list_persisted_shared(&[]).unwrap();
        let false_persisted = el
            .m
            .st_ref()
            .ex
            .intern_persisted_shared(&el.m.st_ref().lv, Node::of(E::Const(false_name, p_empty)))
            .unwrap();
        assert_eq!(false_local, false_persisted, "a closed term is made persisted");

        // `sym_new` sees the persisted `False` for `shared.false_`.
        let mut s = el.sym_new(SymConfig::default());
        assert_eq!(s.shared.false_, false_persisted);

        // Sharing `decide false_local` must unify `false_local` with `s.shared.false_`.
        let shared_false = el.sym_share_unchecked(&mut s, false_local);
        assert_eq!(shared_false, s.shared.false_);
        assert!(s.is_false(shared_false));

        let shared_app = el.sym_share_unchecked(&mut s, app_local);
        let (_, args) = el.m.st_ref().app_args(shared_app);
        assert_eq!(args.len(), 1);
        assert!(s.is_false(args[0]));
    }
}
