//! Lean's `Sym.Simp` rewriting (`Sym/Simp/DiscrTree`, `Theorems`, `Rewrite`): theorems as patterns indexed by Sym's
//! own discrimination tree keys (proof and instance arguments and pattern variables are wildcards), retrieved for a
//! term or a prefix of its arguments, and applied by pattern matching.
use super::pattern::Pattern;
use super::simp::{SimpCx, SymRes};
use super::{ArgInfo, SymState};
use crate::core::Core;
use crate::elab::Elab;
use crate::expr::{E, Expr};
use crate::meta::discr::{Key, Trie, TrieRead};
use crate::meta::{R, err};
use crate::name::Name;
use std::sync::Arc;

/// Lean's `Sym.Simp.Theorem`.
#[derive(Clone, Debug)]
pub struct Theorem {
    /// The proof: the theorem's constant without universe levels for a named equation, else a term over the pattern
    /// variables.
    pub expr: Expr,
    pub pattern: Pattern,
    pub rhs: Expr,
    pub perm: bool,
    /// The pattern variables occurring in `rhs`.
    pub rhs_vars: Vec<bool>,
}

/// Lean's `Sym.Simp.Theorems`: theorems indexed by their patterns' keys.
#[derive(Clone, Default)]
pub struct Theorems {
    pub thms: Vec<Arc<Theorem>>,
    trie: Trie,
}

impl Theorems {
    /// Lean's `Theorems.insert` with the pattern's keys.
    pub fn insert(&mut self, keys: &[Key], thm: Arc<Theorem>) {
        let i = self.thms.len() as u32;
        self.thms.push(thm);
        self.trie.insert(keys, i);
    }
}

/// A discharger of side conditions (Lean's `Discharger`): `None` when it fails, with whether that depends on the
/// context.
pub type Discharge<C> = fn(&mut Elab<C>, &mut SimpCx<'_, C>, Expr) -> R<Result<(Expr, bool), bool>>;

impl<C: Core> Elab<C> {
    // Keys.

    fn lit_key(&mut self, e: Expr) -> Option<Key> {
        match self.m.st_ref().get(e) {
            E::Nat(k) => Some(Key::Lit(k)),
            E::BigNat(i) => {
                let v = self.m.st_ref().ex.bignats[i as usize].clone();
                if let Some(&k) = self.m.info().big_lits.get(&v) {
                    return Some(Key::BigLit(k));
                }
                let n = self.m.info().big_lits.len() as u32;
                self.m.info_mut().big_lits.insert(v, n);
                Some(Key::BigLit(n))
            }
            E::Str(i) => Some(Key::string_expr(self.m.st(), i)),
            _ => None,
        }
    }

    fn has_noindex(&self, s: &SymState, e: Expr) -> bool {
        match self.m.st_ref().get(e) {
            E::MData(kv, _) => matches!(self.m.st_ref().kv_entries(kv), [(k, crate::expr::KVal::Bool(true))] if *k == s.ns.no_index),
            _ => false,
        }
    }

    /// Lean's `Pattern.mkDiscrTreeKeys`.
    pub(in crate::elab) fn sym_pattern_keys(&mut self, s: &SymState, p: &Pattern) -> Vec<Key> {
        let mut todo = vec![p.pattern];
        let mut keys = Vec::new();
        let mut root = true;
        while let Some(e) = todo.pop() {
            let k = self.sym_push_args(s, p, root, &mut todo, e);
            keys.push(k);
            root = false;
        }
        keys
    }

    /// Lean's `isQuasiOffset`: `a + k` over `Nat` with pattern variables in `k`, which may match a numeral.
    fn sym_is_quasi_offset(&mut self, s: &SymState, e: Expr) -> bool {
        self.match_app(e, s.ns.hadd, 6).is_some_and(|a| self.m.st_ref().is_const_of(a[0], s.ns.nat) && self.m.st_ref().ex.lbr(a[5]) > 0)
    }

    fn sym_push_args(&mut self, s: &SymState, p: &Pattern, root: bool, todo: &mut Vec<Expr>, e: Expr) -> Key {
        if self.has_noindex(s, e) {
            return Key::Star;
        }
        let (f, args) = self.m.st_ref().app_args(e);
        match self.m.st_ref().get(f) {
            E::Nat(_) | E::BigNat(_) | E::Str(_) => self.lit_key(f).expect("a literal"),
            E::BVar(_) => Key::Star,
            E::Pi(_, _, d, b) => {
                todo.push(b);
                todo.push(d);
                Key::Arrow
            }
            E::Const(c, _) => {
                if !root && (c == s.ns.nat_succ || c == s.ns.hadd) && (self.sym_is_offset_bool(s, e) || self.sym_is_quasi_offset(s, e)) {
                    return Key::Star;
                }
                let info: Option<Arc<Vec<ArgInfo>>> = p.fn_info(c).cloned();
                for (i, &a) in args.iter().enumerate().rev() {
                    let ignore = info.as_ref().is_some_and(|inf| inf.get(i).is_some_and(|x| x.is_instance || x.is_proof));
                    if ignore {
                        let dummy = self.m.st().bvar(1_000_000);
                        todo.push(dummy);
                    } else {
                        todo.push(a);
                    }
                }
                Key::Const(c, args.len() as u32)
            }
            E::FVar(x) => {
                todo.extend(args.iter().rev());
                Key::FVar(self.m.st_ref().fvar_root(x), args.len() as u32)
            }
            _ => Key::Other,
        }
    }

    /// Lean's `getKey`: the key of a term being looked up.
    fn sym_get_key(&mut self, e: Expr) -> Key {
        let (f, n) = self.app_fn_args_mdata(e);
        match self.m.st_ref().get(f) {
            E::Nat(_) | E::BigNat(_) | E::Str(_) => self.lit_key(f).expect("a literal"),
            E::Const(c, _) => Key::Const(c, n),
            E::FVar(x) => Key::FVar(self.m.st_ref().fvar_root(x), n),
            E::Pi(..) => Key::Arrow,
            _ => Key::Other,
        }
    }

    /// Lean's `getAppFn'` and `getAppNumArgs'`: through metadata.
    fn app_fn_args_mdata(&self, mut e: Expr) -> (Expr, u32) {
        let mut n = 0;
        loop {
            match self.m.st_ref().get(e) {
                E::App(f, _) => {
                    e = f;
                    n += 1;
                }
                E::MData(_, b) => e = b,
                _ => return (e, n),
            }
        }
    }

    /// Lean's `resolveAssignedMVars` after `etaReduce`.
    fn sym_key_term(&mut self, e: Expr) -> Expr {
        let mut e = self.sym_eta_reduce(e);
        while self.m.st_ref().ex.has_mvar(e) {
            let (f, args) = self.m.st_ref().app_args(e);
            let E::MVar(m) = self.m.st_ref().get(f) else { break };
            let Some(v) = self.m.assignment(m) else { break };
            e = self.m.st().beta(v, &args);
        }
        e
    }

    /// Lean's `pushArgsTodo`.
    fn push_args_todo(&self, todo: &mut Vec<Expr>, mut e: Expr) {
        loop {
            match self.m.st_ref().get(e) {
                E::App(f, a) => {
                    todo.push(a);
                    e = f;
                }
                E::Pi(_, _, d, b) => {
                    todo.push(b);
                    todo.push(d);
                    return;
                }
                E::MData(_, b) => e = b,
                _ => return,
            }
        }
    }

    fn sym_match_loop(&mut self, t: &Trie, mut todo: Vec<Expr>, n: u32, out: &mut Vec<u32>) {
        if todo.is_empty() {
            out.extend_from_slice(t.vals(n));
            return;
        }
        let star = t.star(n);
        let has_children = star.is_some() || t.children(n).next().is_some();
        if !has_children {
            return;
        }
        let top = todo.pop().expect("a term to look up");
        let e = self.sym_key_term(top);
        if let Some(c) = star {
            self.sym_match_loop(t, todo.clone(), c, out);
        }
        let k = self.sym_get_key(e);
        if let Some(c) = t.child(n, k) {
            self.push_args_todo(&mut todo, e);
            self.sym_match_loop(t, todo, c, out);
        }
    }

    /// Lean's `Sym.getMatch`.
    fn sym_get_match(&mut self, t: &Trie, e: Expr) -> Vec<u32> {
        let mut out = Vec::new();
        if let Some(c) = t.star(0) {
            out.extend_from_slice(t.vals(c));
        }
        let e = self.sym_key_term(e);
        let k = self.sym_get_key(e);
        if let Some(c) = t.child(0, k) {
            let mut todo = Vec::new();
            self.push_args_todo(&mut todo, e);
            self.sym_match_loop(t, todo, c, &mut out);
        }
        out
    }

    /// Lean's `Sym.getMatchWithExtra`: the values whose patterns match `e` or a prefix of its arguments, with the
    /// number of arguments left over.
    pub(in crate::elab) fn sym_get_match_with_extra(&mut self, t: &Trie, e: Expr) -> Vec<(u32, usize)> {
        let e = self.sym_key_term(e);
        let e = self.sym_consume_mdata(e);
        let mut out: Vec<(u32, usize)> = self.sym_get_match(t, e).into_iter().map(|v| (v, 0)).collect();
        let E::App(mut f, _) = self.m.st_ref().get(e) else { return out };
        let k = self.sym_get_key(e);
        if !t.may_match_prefix(k) {
            return out;
        }
        let mut extra = 1;
        loop {
            out.extend(self.sym_get_match(t, f).into_iter().map(|v| (v, extra)));
            let g = self.sym_consume_mdata(f);
            match self.m.st_ref().get(g) {
                E::App(g2, _) => {
                    f = g2;
                    extra += 1;
                }
                _ => return out,
            }
        }
    }

    // Theorems.

    /// Lean's `mkTheoremFromDecl`: the theorem of an equation, a negation (`p = False`), an `Iff` (`p = q`) or a
    /// proposition (`p = True`).
    pub(in crate::elab) fn sym_theorem_from_decl(&mut self, s: &SymState, c: Name) -> R<Theorem> {
        let Some(k) = self.m.find(c).cloned() else { return err(format!("unknown constant `{}`", self.m.st_ref().names.display(c))) };
        if !self.m.is_prop(k.ty)? {
            return err(format!("cannot use `{}` as a simp theorem, its type is not a proposition", self.m.st_ref().names.display(c)));
        }
        let (pattern, rhs, adapt) = self.mk_eq_key_pattern_from_decl(s, c)?;
        let expr = self.m.st().cnst(c, &[]);
        let expr = if adapt == 0 {
            expr
        } else {
            // `wrapProof`: the proof applied to the pattern variables, wrapped, and abstracted again.
            let us: Vec<crate::level::Level> = pattern.level_params.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let pr = self.m.st().cnst(c, &us);
            let ty = self.m.infer(pr)?;
            let saved = self.m.lctx();
            let (xs, _) = self.sym_forall_bounded(ty, pattern.var_types.len())?;
            let h = self.m.st().apps(pr, &xs);
            let wrapper = match adapt {
                1 => "eq_false",
                2 => "propext",
                _ => "eq_true",
            };
            let w = self.mk_app_m(wrapper, &[h]);
            let r = match w {
                Ok(w) => self.m.mk_lambda(&xs, w),
                Err(e) => Err(e),
            };
            self.m.set_lctx(saved);
            r?
        };
        let n = pattern.var_types.len();
        let perm = self.sym_is_perm(n, pattern.pattern, rhs);
        let rhs_vars = (0..n).map(|i| self.m.st_ref().has_loose_bvar(rhs, (n - 1 - i) as u32)).collect();
        Ok(Theorem { expr, pattern, rhs, perm, rhs_vars })
    }

    /// The theorems of the declarations `cs`, indexed.
    pub(in crate::elab) fn sym_theorems_of(&mut self, s: &SymState, cs: &[Name]) -> R<Theorems> {
        let mut thms = Theorems::default();
        for &c in cs {
            let t = self.sym_theorem_from_decl(s, c)?;
            let keys = self.sym_pattern_keys(s, &t.pattern);
            thms.insert(&keys, Arc::new(t));
        }
        Ok(thms)
    }

    /// Lean's `isPerm`: `lhs` and `rhs` agree up to a bijective renaming of the pattern variables.
    fn sym_is_perm(&self, n: usize, a: Expr, b: Expr) -> bool {
        let mut fwd: Vec<Option<u32>> = vec![None; n];
        self.is_perm_go(a, b, 0, &mut fwd)
    }

    fn is_perm_go(&self, a: Expr, b: Expr, off: u32, fwd: &mut Vec<Option<u32>>) -> bool {
        let st = self.m.st_ref();
        match (st.get(a), st.get(b)) {
            (E::BVar(i), E::BVar(j)) => {
                if i < off && j < off {
                    i == j
                } else if i >= off && j >= off {
                    let (pi, pj) = ((i - off) as usize, j - off);
                    if pi >= fwd.len() {
                        return false;
                    }
                    match fwd[pi] {
                        None => {
                            if fwd.contains(&Some(pj)) {
                                return false;
                            }
                            fwd[pi] = Some(pj);
                            true
                        }
                        Some(q) => q == pj,
                    }
                } else {
                    false
                }
            }
            (E::App(f1, a1), E::App(f2, a2)) => self.is_perm_go(f1, f2, off, fwd) && self.is_perm_go(a1, a2, off, fwd),
            (E::MData(_, x), _) => self.is_perm_go(x, b, off, fwd),
            (_, E::MData(_, y)) => self.is_perm_go(a, y, off, fwd),
            (E::Pi(_, _, d1, b1), E::Pi(_, _, d2, b2)) | (E::Lam(_, _, d1, b1), E::Lam(_, _, d2, b2)) => {
                self.is_perm_go(d1, d2, off, fwd) && self.is_perm_go(b1, b2, off + 1, fwd)
            }
            _ => a == b,
        }
    }

    // Rewriting.

    /// Lean's `Theorem.rewrite`: `e` rewritten by `thm` when its pattern matches, side conditions by `d`.
    pub(in crate::elab) fn sym_theorem_rewrite(&mut self, cx: &mut SimpCx<'_, C>, thm: &Theorem, e: Expr, d: Discharge<C>) -> R<SymRes> {
        let saved_level_depth = self.m.enter_depth();
        let r = self.sym_theorem_rewrite_core(cx, thm, e, d);
        self.m.exit_depth(saved_level_depth);
        r
    }

    fn sym_theorem_rewrite_core(&mut self, cx: &mut SimpCx<'_, C>, thm: &Theorem, e: Expr, d: Discharge<C>) -> R<SymRes> {
        let saved_counter = self.m.num_mvars();
        let Some(m) = self.sym_pattern_match(cx.sym, &thm.pattern, e)? else { return Ok(SymRes::RFL) };
        let mut args = m.args;
        let us: Vec<crate::level::Level> = m.us.iter().map(|&u| self.m.instantiate_level(u)).collect();
        let mut is_cd = false;
        for i in 0..args.len() {
            let arg = args[i];
            if let E::MVar(mv) = self.m.st_ref().get(arg) {
                if self.m.is_assigned(mv) {
                    let a = self.m.instantiate_mvars(arg);
                    args[i] = self.sym_share_inc(cx.sym, a)?;
                } else if mv as usize >= saved_counter {
                    let ty = self.m.mdecl(mv).ty;
                    match d(self, cx, ty)? {
                        Err(cd) => {
                            is_cd |= cd;
                            return Ok(SymRes::rfl_cd(is_cd));
                        }
                        Ok((val, cd)) => {
                            is_cd |= cd;
                            let val = self.m.instantiate_mvars(val);
                            let val = if thm.rhs_vars[i] { self.sym_share(cx.sym, val)? } else { val };
                            self.m.assign(mv, val);
                            args[i] = val;
                        }
                    }
                }
            } else if self.m.st_ref().ex.has_mvar(arg) {
                let a = self.m.instantiate_mvars(arg);
                args[i] = self.sym_share_inc(cx.sym, a)?;
            }
        }
        // `mkValue`.
        let proof = match self.m.st_ref().get(thm.expr) {
            E::Const(c, ls) if self.m.st_ref().lv.list_get(ls).is_empty() => {
                let f = self.m.st().cnst(c, &us);
                self.m.st().apps(f, &args)
            }
            _ => {
                let x = self.m.st().instantiate_lparams(thm.expr, &thm.pattern.level_params, &us);
                self.m.st().apps(x, &args)
            }
        };
        let rhs = self.m.st().instantiate_lparams(thm.rhs, &thm.pattern.level_params, &us);
        let rhs = self.sym_share_inc(cx.sym, rhs)?;
        let expr = self.m.instantiate_beta_rev(rhs, &args);
        let expr = self.sym_share_inc(cx.sym, expr)?;
        if expr == e {
            return Ok(SymRes::rfl_cd(is_cd));
        }
        if thm.perm && !self.ac_lt_unreduced(expr, e)? {
            return Ok(SymRes::rfl_cd(is_cd));
        }
        Ok(SymRes::step_cd(expr, proof, is_cd))
    }

    /// Lean's `Theorems.rewrite`: the first theorem matching `e` (or a prefix of its arguments) that rewrites it.
    pub(in crate::elab) fn sym_theorems_rewrite(&mut self, cx: &mut SimpCx<'_, C>, thms: &Theorems, e: Expr, d: Discharge<C>) -> R<SymRes> {
        let mut any_cd = false;
        for (i, extra) in self.sym_get_match_with_extra(&thms.trie, e) {
            let thm = thms.thms[i as usize].clone();
            let r = if extra == 0 {
                self.sym_theorem_rewrite(cx, &thm, e, d)?
            } else {
                self.sym_simp_over_applied(cx, e, extra, &mut |me, cx, x| me.sym_theorem_rewrite(cx, &thm, x, d))?
            };
            any_cd |= r.cd();
            if !r.is_rfl() {
                return Ok(r.or_cd(any_cd));
            }
        }
        Ok(SymRes::rfl_cd(any_cd))
    }
}

/// Lean's `dischargeNone`.
pub fn discharge_none<C: Core>(_: &mut Elab<C>, _: &mut SimpCx<'_, C>, _: Expr) -> R<Result<(Expr, bool), bool>> {
    Ok(Err(false))
}
