//! Weak head normalization (Lean's `WHNF.lean`).
use super::{ErrMsg, Ex, LeanThrow, Meta, Msg, Transparency as T, R};
use crate::env::{Hints, Kind};
use crate::expr::{E, Expr, ProjIndex};
use crate::info::Red;
use crate::level::Level;
use crate::name::Name;
use num_bigint::BigUint;
use num_traits::ToPrimitive;
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;

pub enum Matcher {
    Reduced(Expr),
    Stuck(Option<Expr>),
    NotMatcher,
    Partial,
}

#[derive(Clone, Copy)]
enum DirectVal {
    Expr(Expr),
    Alt(usize),
}

impl Meta {
    pub(super) fn whnf_cache_bits(&self) -> u32 {
        self.cfg.whnf_bits() | ((!self.opts.reducible_class_field as u32) << 31) | ((self.at_matcher as u32) << 30)
    }

    /// Lean's `canUnfold`: whether a constant may be unfolded at the current transparency. Match reduction
    /// (`withCanUnfoldAtMatcherPred`) uses `canUnfoldAtMatcher` in place of any custom predicate.
    pub fn can_unfold_name(&mut self, n: Name) -> bool {
        match self.can_unfold_settled(n) {
            Some(b) => b,
            None => {
                let p = self.can_unfold_custom.clone().expect("a custom unfolding predicate");
                p(self, n)
            }
        }
    }
    /// `can_unfold_name` when the settings decide it, `None` when the custom predicate does.
    fn can_unfold_settled(&self, n: Name) -> Option<bool> {
        if self.at_matcher {
            return Some(self.can_unfold_default(n) || self.can_unfold_at_matcher(n));
        }
        if self.can_unfold_custom.is_some() {
            return None;
        }
        Some(self.can_unfold_default(n))
    }
    /// Lean's `canUnfoldDefault`.
    pub(crate) fn can_unfold_default(&self, n: Name) -> bool {
        let r = self.info.red(n);
        match self.transparency {
            T::None => false,
            T::All => true,
            T::Default => r != Red::Irreducible,
            T::Instances => matches!(r, Red::Reducible | Red::InstanceReducible),
            T::Implicit => matches!(r, Red::Reducible | Red::InstanceReducible | Red::ImplicitReducible),
            T::Reducible => r == Red::Reducible,
        }
    }
    /// Lean's `canUnfoldAtMatcher` beyond the transparency: `@[match_pattern]` definitions and the
    /// definitions that expose constructors of literals and decidable equality in discriminants.
    fn can_unfold_at_matcher(&self, n: Name) -> bool {
        const NAMES: [&str; 21] = [
            "OfNat.ofNat", "NatCast.natCast", "Zero.zero", "One.one", "decEq", "Nat.decEq", "Char.ofNat", "Char.ofNatAux",
            "String.decEq", "List.hasDecEq", "Fin.ofNat", "UInt8.ofNat", "UInt8.decEq", "UInt16.ofNat", "UInt16.decEq", "UInt32.ofNat",
            "UInt32.decEq", "UInt64.ofNat", "UInt64.decEq", "HMod.hMod", "Mod.mod",
        ];
        self.info.match_patterns.contains(&n) || {
            let s = self.st.names.display(n);
            NAMES.contains(&s.as_str())
        }
    }
    /// Lean's `getUnfoldableConst?`: the value of a definition that unfolds at the current settings. Theorems never
    /// do, whatever the transparency.
    pub fn unfoldable_value(&mut self, n: Name) -> Option<(Expr, &[Name])> {
        match self.can_unfold_settled(n) {
            Some(false) => return None,
            Some(true) => {}
            None => {
                if self.const_kind_tag(n) != Some(Kind::DEFINITION) || !self.can_unfold_name(n) {
                    return None;
                }
            }
        }
        let c = self.find(n)?;
        match c.kind {
            Kind::Def { value, .. } => Some((value, &c.lparams)),
            _ => None,
        }
    }
    pub fn const_height(&self, n: Name) -> Option<u32> {
        match self.find(n)?.kind {
            Kind::Def { hints: Hints::Regular(h), .. } => Some(h),
            Kind::Def { hints: Hints::Abbrev, .. } => Some(u32::MAX),
            Kind::Def { hints: Hints::Opaque, .. } => Some(0),
            _ => None,
        }
    }
    pub fn instantiate_value(&mut self, n: Name, us: crate::level::Levels) -> Option<Expr> {
        let c = self.find(n)?;
        let v = self.env.value(&self.st, c)?;
        if c.lparams.is_empty() {
            return Some(v);
        }
        if let Some(&r) = self.syntactic.const_value.get(&(n, us)) {
            return Some(r);
        }
        if let Some(r) = self.lasting_get(v, &c.lparams, us) {
            self.syntactic.const_value.insert((n, us), r);
            return Some(r);
        }
        let ps: SmallVec<[Name; 8]> = SmallVec::from_slice(&c.lparams);
        let usv: SmallVec<[Level; 8]> = SmallVec::from_slice(self.st.lv.list_get(us));
        if ps.len() != usv.len() {
            return None;
        }
        let r = self.st.instantiate_lparams(v, &ps, &usv);
        self.syntactic.const_value.insert((n, us), r);
        self.lasting_note(v, &ps, us, r);
        Some(r)
    }
    pub fn instantiate_type(&mut self, n: Name, us: crate::level::Levels) -> Option<Expr> {
        let c = self.find(n)?;
        let t = c.ty;
        if c.lparams.is_empty() {
            return Some(t);
        }
        let key = (n, us);
        if let Some(&r) = self.syntactic.const_type.get(&key) {
            return Some(r);
        }
        if let Some(r) = self.lasting_get(t, &c.lparams, us) {
            self.syntactic.const_type.insert(key, r);
            return Some(r);
        }
        let ps: SmallVec<[Name; 8]> = SmallVec::from_slice(&c.lparams);
        let usv: SmallVec<[Level; 8]> = SmallVec::from_slice(self.st.lv.list_get(us));
        if ps.len() != usv.len() {
            return None;
        }
        let r = self.st.instantiate_lparams(t, &ps, &usv);
        self.syntactic.const_type.insert(key, r);
        self.lasting_note(t, &ps, us, r);
        Some(r)
    }

    /// The value of `n` applied to `args`, beta-reduced; `app` is the application being unfolded (`n` is its head,
    /// or the head's `_sunfold`), which keys the cache since the result is syntactic.
    pub(crate) fn delta_beta(&mut self, n: Name, us: crate::level::Levels, args: &[Expr], app: Expr) -> Option<Expr> {
        if let Some(&r) = self.syntactic.delta.get(&(n, app)) {
            return Some(r);
        }
        if let Some(pi) = self.info.projections.get(&n) {
            let nparams = pi.nparams as usize;
            let us_len = self.st.lv.list_get(us).len();
            if args.len() > nparams
                && let Some((sn, proj_i)) = self.eval_direct_proj_struct(n, nparams, us_len)
            {
                let proj = self.st.mk(E::Proj(sn, ProjIndex::Small(proj_i), args[nparams]));
                let r = self.st.apps(proj, &args[nparams + 1..]);
                self.syntactic.delta.insert((n, app), r);
                return Some(r);
            }
        }
        let ci = self.find(n)?;
        let r = if self.st.lv.list_flags(us) & crate::level::HAS_MVAR != 0 {
            // Levels with metavariables are seldom unfolded twice: substitute them along with the arguments.
            let v = self.env.value(&self.st, ci)?;
            let ps: SmallVec<[Name; 8]> = SmallVec::from_slice(&ci.lparams);
            let usv: SmallVec<[Level; 8]> = SmallVec::from_slice(self.st.lv.list_get(us));
            if ps.len() != usv.len() {
                return None;
            }
            self.st.beta_lparams(v, args, &ps, &usv)
        } else {
            let v = self.instantiate_value(n, us)?;
            self.st.beta(v, args)
        };
        self.syntactic.delta.insert((n, app), r);
        Some(r)
    }

    // Easy cases and whnfCore.

    /// Whether the let variable `x` unfolds (`zetaDelta`, or `x` in `zetaDeltaSet`), noted when tracked
    /// (`trackZetaDelta`). A declaration of the same Lean free variable as a member is that member: a context that
    /// retyped or re-created a local (an alias) still names the let variable a `simp` argument put in the set.
    pub(super) fn unfolds_let(&mut self, x: u32) -> bool {
        let member = if self.zeta_delta_set.contains(&x) {
            Some(x)
        } else if self.st.fvar_alias.is_empty() {
            None
        } else {
            let root = self.st.fvar_root(x);
            self.zeta_delta_set.iter().copied().find(|&y| self.st.fvar_root(y) == root)
        };
        let r = self.zeta_delta || member.is_some() || self.fvars[x as usize].is_implementation_detail();
        if r {
            self.note_zeta(member.unwrap_or(x));
        }
        r
    }

    pub fn whnf_core(&mut self, e: Expr) -> R<Expr> {
        match self.st.get(e) {
            E::Pi(..) | E::Lam(..) | E::Sort(_) | E::Nat(_) | E::BigNat(_) | E::Str(_) | E::BVar(_) | E::Const(..) => Ok(e),
            E::FVar(x) => match self.fvar_let_val(x) {
                Some(v) if self.unfolds_let(x) => {
                    let has_m = self.st.has_mvar(v);
                    self.whnf_let_mvar |= has_m;
                    self.infer_dep_mvar |= has_m;
                    if !self.st.aliased_roots.is_empty() && self.st.aliased_roots.contains_key(&self.st.fvar_root(x)) {
                        self.infer_dep_alias = true;
                    }
                    self.whnf_core(v)
                }
                _ => Ok(e),
            },
            E::MVar(m) => match self.assignment(m) {
                Some(v) => self.whnf_core(v),
                None => Ok(e),
            },
            E::Let(_, _, v, b, nondep) => {
                if !self.cfg.no_zeta && (!nondep || !self.cfg.no_zeta_have) {
                    let mut vals = smallvec::SmallVec::<[Expr; 8]>::new();
                    vals.push(v);
                    let mut cur = b;
                    while let E::Let(_, _, v2, b2, nd2) = self.st.get(cur)
                        && (!nd2 || !self.cfg.no_zeta_have)
                    {
                        let v2 = self.st.instantiate_rev(v2, &vals);
                        vals.push(v2);
                        cur = b2;
                    }
                    let r = self.st.instantiate_rev(cur, &vals);
                    self.whnf_core(r)
                } else if !self.cfg.no_zeta_unused && !(self.st.ex.lbr(b) > 0) {
                    let r = self.consume_unused_let(b, false);
                    self.whnf_core(r)
                } else {
                    Ok(e)
                }
            }
            // An annotated term goes through the application path, which looks through it.
            E::App(..) | E::MData(..) => self.whnf_core_app(e),
            E::Proj(..) if self.cfg.proj_none => Ok(e),
            E::Proj(_, ProjIndex::Small(i), c) => {
                let c2 = if self.cfg.proj_yes {
                    self.whnf_core(c)?
                } else if self.cfg.proj_i {
                    self.whnf_at_most_i(c)?
                } else {
                    self.whnf(c)?
                };
                match self.project_core(c2, i)? {
                    Some(r) => self.whnf_core(r),
                    None => Ok(e),
                }
            }
            E::Proj(..) => Ok(e),
        }
    }

    /// Lean's `consumeUnusedLet`: `e` without its leading `let`s whose bodies do not use them (nondependent ones
    /// only with `consume_nondep`).
    pub fn consume_unused_let(&mut self, mut e: Expr, consume_nondep: bool) -> Expr {
        while let E::Let(_, _, _, b, nondep) = self.st.get(e) {
            if (self.st.ex.lbr(b) > 0) || nondep && !consume_nondep {
                break;
            }
            e = b;
        }
        e
    }

    /// Lean's `whnfAtMostI`: `whnf` at instances transparency when the current one is above it.
    pub fn whnf_at_most_i(&mut self, e: Expr) -> R<Expr> {
        match self.transparency {
            T::All | T::Default | T::Implicit => self.with_transparency(T::Instances, |m| m.whnf(e)),
            _ => self.whnf(e),
        }
    }

    fn whnf_core_app(&mut self, e: Expr) -> R<Expr> {
        let f = self.st.app_fn(e);
        if let E::Const(c, _) = self.st.get(f)
            && !self.opts.diagnostics
            && !self.info.matchers.contains_key(&c)
            && !self.const_kind_tag(c).is_some_and(|tag| match tag {
                Kind::RECURSOR | Kind::QUOT => true,
                Kind::DEFINITION => self.info.aux_recursors.contains(&c),
                _ => false,
            })
        {
            return Ok(e);
        }
        let (f, args) = self.st.app_args(e);
        if args.is_empty() {
            let E::MData(_, x) = self.st.get(e) else { unreachable!("an application has arguments") };
            return self.whnf_core(x);
        }
        let f2 = self.whnf_core(f)?;
        // With `beta := false`, only a head that reduced to a lambda is applied.
        if let E::Lam(..) = self.st.get(f2)
            && (!self.cfg.no_beta || !matches!(self.st.get(f), E::Lam(..)))
        {
            let r = self.st.beta(f2, &args);
            return self.whnf_core(r);
        }
        if let Some(r) = self.whnf_delayed(f2, &args) {
            return self.whnf_core(r);
        }
        let e = if f2 == f { e } else { self.st.apps(f2, &args) };
        if self.cfg.no_iota {
            return Ok(e);
        }
        match self.reduce_matcher(e)? {
            Matcher::Reduced(r) => return self.whnf_core(r),
            Matcher::Partial | Matcher::Stuck(_) => return Ok(e),
            Matcher::NotMatcher => {}
        }
        // The head reduced to may be an application itself: its function's constant, the new term's arguments.
        let (h, args) = self.st.app_args(e);
        let E::Const(c, us) = self.st.get(h) else { return Ok(e) };
        let Some(ci) = self.find(c) else { return Ok(e) };
        match &ci.kind {
            Kind::Rec { .. } => match self.reduce_rec::<true>(c, us, &args)? {
                Some(r) => {
                    self.record_unfold(c);
                    self.whnf_core(r)
                }
                None => Ok(e),
            },
            Kind::Quot(k) => {
                let k = *k;
                match self.reduce_quot(k, &args)? {
                    Some(r) => {
                        self.record_unfold(c);
                        self.whnf_core(r)
                    }
                    None => Ok(e),
                }
            }
            Kind::Def { .. } if self.info.aux_recursors.contains(&c) => {
                self.record_unfold(c);
                match self.delta_beta(c, us, &args, e) {
                    Some(r) => self.whnf_core(r),
                    None => Ok(e),
                }
            }
            Kind::Axiom => {
                self.record_unfold_axiom(c);
                Ok(e)
            }
            _ => Ok(e),
        }
    }

    pub(super) fn whnf_delayed(&mut self, f: Expr, args: &[Expr]) -> Option<Expr> {
        let E::MVar(m) = self.st.get(f) else { return None };
        let d = self.dassign.get(&m)?.clone();
        if d.fvars.len() > args.len() {
            return None;
        }
        let pend = self.st.mvar(d.pending);
        let v = self.instantiate_mvars(pend);
        if self.st.has_mvar(v) {
            return None;
        }
        let v = self.st.abstract_fvars(v, &d.fvars);
        let r = self.st.instantiate_rev(v, &args[..d.fvars.len()]);
        Some(self.st.apps(r, &args[d.fvars.len()..]))
    }

    /// The `i`-th field of a constructor application (after turning a
    /// literal into one).
    pub fn project_core(&mut self, e: Expr, i: u32) -> R<Option<Expr>> {
        let e = self.to_ctor_if_lit(e)?;
        let (f, arity) = self.st.app_head(e);
        let E::Const(c, _) = self.st.get(f) else { return Ok(None) };
        let Kind::Ctor { nparams, .. } = crate::or_none!(self.find(c)).kind else { return Ok(None) };
        let field = nparams + i;
        if field >= arity { return Ok(None); }
        Ok(Some(self.st.app_arg_rev(e, (arity - 1 - field) as usize)))
    }
    pub fn project(&mut self, e: Expr, i: u32) -> R<Option<Expr>> {
        let e = self.whnf(e)?;
        self.project_core(e, i)
    }

    pub fn to_ctor_if_lit(&mut self, e: Expr) -> R<Expr> {
        match self.st.get(e) {
            E::Nat(k) => {
                Ok(if k == 0 {
                    let z = self.k.nat_zero;
                    self.st.cnst(z, &[])
                } else {
                    let s = self.k.nat_succ;
                    let s = self.st.cnst(s, &[]);
                    let p = self.st.nat_lit(k - 1);
                    self.st.app(s, p)
                })
            }
            E::BigNat(i) => {
                let n = self.st.ex.bignats[i as usize].clone() - 1u32;
                let p = self.mk_nat_big(n);
                let s = self.k.nat_succ;
                let s = self.st.cnst(s, &[]);
                Ok(self.st.app(s, p))
            }
            // `String.ofList [Char.ofNat c, …]` in weak head normal form.
            E::Str(i) => {
                let cs: Vec<u32> = self.st.ex.strs[i as usize].chars().map(|c| c as u32).collect();
                let z = crate::level::LevelStore::ZERO;
                let [nc, nof, ncons, nnil, nlist] = ["Char", "Char.ofNat", "List.cons", "List.nil", "String.ofList"].map(|n| self.st.names.of(n));
                let char_ty = self.st.cnst(nc, &[]);
                let of_nat = self.st.cnst(nof, &[]);
                let cons = self.st.cnst(ncons, &[z]);
                let nil = self.st.cnst(nnil, &[z]);
                let mut l = self.st.app(nil, char_ty);
                for &c in cs.iter().rev() {
                    let lit = self.st.nat_lit(c as u64);
                    let ch = self.st.app(of_nat, lit);
                    l = self.st.apps(cons, &[char_ty, ch, l]);
                }
                let of_list = self.st.cnst(nlist, &[]);
                let s = self.st.app(of_list, l);
                self.whnf(s)
            }
            _ => Ok(e),
        }
    }
    pub fn mk_nat_big(&mut self, n: BigUint) -> Expr {
        match n.to_u64() {
            Some(k) => self.st.nat_lit(k),
            None => {
                let i = self.st.ex.bignats.intern(n);
                self.st.mk(E::BigNat(i))
            }
        }
    }
    pub fn nat_value(&self, e: Expr) -> Option<BigUint> {
        match self.st.get(e) {
            E::Nat(k) => Some(BigUint::from(k)),
            E::BigNat(i) => Some(self.st.ex.bignats[i as usize].clone()),
            _ => None,
        }
    }

    pub(super) fn reduce_rec<const BETA: bool>(&mut self, rec: Name, us: crate::level::Levels, args: &[Expr]) -> R<Option<Expr>> {
        let ci = crate::or_none!(self.find(rec));
        let Kind::Rec { nparams, nindices, nmotives, nminors, k, .. } = ci.kind else { return Ok(None) };
        let nlp = ci.lparams.len();
        let major_idx = (nparams + nmotives + nminors + nindices) as usize;
        if major_idx >= args.len() || self.st.lv.list_get(us).len() != nlp {
            return Ok(None);
        }
        let induct = self.rec_major_induct(ci.ty, major_idx);
        let mut major = args[major_idx];
        let wf = rec == self.k.acc_rec || rec == self.k.wf_rec;
        major = if wf && self.transparency == T::Default {
            self.with_transparency(T::All, |m| m.whnf(major))?
        } else {
            self.whnf(major)?
        };
        if k {
            let own_ctor = self.st.head_const(major).is_some_and(|c| {
                matches!(self.find(c).map(|ci| &ci.kind), Some(Kind::Ctor { induct: i, .. }) if Some(*i) == induct)
            });
            if !own_ctor {
                major = self.to_ctor_when_k(rec, nparams, induct, major)?;
            }
        }
        major = self.to_ctor_if_lit(major)?;
        major = self.cleanup_nat_offset(major)?;
        if let Some(ind) = induct
            && self.use_eta_struct(ind)
        {
            major = self.to_ctor_when_structure(ind, major)?;
        }
        let (mf, margs) = self.st.app_args(major);
        let E::Const(ctor, _) = self.st.get(mf) else { return Ok(None) };
        let ci = crate::or_none!(self.find(rec));
        let Kind::Rec { ref rules, .. } = ci.kind else { return Ok(None) };
        let rule = crate::or_none!(rules.iter().find(|r| r.ctor == ctor));
        let (rule_rhs, nfields) = (rule.rhs, rule.nfields);
        let rhs = match self.syntactic.rec_rhs.get(&(rule_rhs, us)) {
            Some(&r) => r,
            None => {
                let ps: SmallVec<[Name; 8]> = SmallVec::from_slice(&ci.lparams);
                let usv: SmallVec<[Level; 8]> = SmallVec::from_slice(self.st.lv.list_get(us));
                let r = self.st.instantiate_lparams(rule_rhs, &ps, &usv);
                self.syntactic.rec_rhs.insert((rule_rhs, us), r);
                r
            }
        };
        let pre = (nparams + nmotives + nminors) as usize;
        let np = margs.len() - nfields as usize;
        let mut rule_args = crate::term::Args::from_slice(&args[..pre]);
        rule_args.extend_from_slice(&margs[np..]);
        rule_args.extend_from_slice(&args[major_idx + 1..]);
        // whnfCore's next step consumes a literal lambda's original binder prefix.
        // Pass it the arguments directly so the temporary application spine never enters the store.
        Ok(Some(if BETA && !self.cfg.no_beta && matches!(self.st.get(rhs), E::Lam(..)) {
            self.st.beta(rhs, &rule_args)
        } else {
            self.st.apps(rhs, &rule_args)
        }))
    }

    /// Lean's `RecursorVal.getMajorInduct`. Nested recursors can eliminate a type
    /// outside the mutual block named by the recursor.
    fn rec_major_induct(&mut self, ty: Expr, major_idx: usize) -> Option<Name> {
        if let Some(&name) = self.syntactic.rec_major.get(&(ty, major_idx)) {
            return Some(name);
        }
        let mut t = ty;
        for _ in 0..major_idx {
            let E::Pi(_, _, _, body) = self.st.get(t) else { return None };
            t = body;
        }
        let E::Pi(_, _, domain, _) = self.st.get(t) else { return None };
        let name = self.st.head_const(domain)?;
        self.syntactic.rec_major.insert((ty, major_idx), name);
        Some(name)
    }

    /// Lean's `cleanupNatOffsetMajor`: `n + k` becomes `Nat.succ (n + (k-1))`, and `n + 0` its base `n`.
    fn cleanup_nat_offset(&mut self, e: Expr) -> R<Expr> {
        if let Some((a, k)) = self.is_nat_offset(e)? {
            if k == 0 {
                return Ok(a);
            }
            let s = self.k.nat_succ;
            let s = self.st.cnst(s, &[]);
            let inner = if k == 1 {
                a
            } else {
                let lit = self.mk_nat_lit(BigUint::from(k - 1));
                crate::core::Core::mk_nat_add(self, a, lit)
            };
            return Ok(self.st.app(s, inner));
        }
        Ok(e)
    }

    /// Lean's `isOffset?`: `e` as `a + k` for a ground `k` (`Nat.succ`, `Nat.add`, and `Add.add` and `HAdd.hAdd` with
    /// `Nat`'s instances).
    pub fn is_nat_offset(&mut self, e: Expr) -> R<Option<(Expr, u64)>> {
        // `match_expr`'s `cleanupAnnotations`: a pattern's annotations, say, do not hide the offset.
        let e = self.cleanup_annotations(e);
        let c = crate::or_none!(self.st.head_const(e));
        if c != self.k.nat_succ && c != self.k.nat_add && c != self.k.hadd && c != self.k.add_add {
            return Ok(None);
        }
        let (_, args) = self.st.app_args(e);
        if c == self.k.nat_succ && args.len() == 1 {
            let (a, k) = self.is_nat_offset(args[0])?.unwrap_or((args[0], 0));
            return Ok(k.checked_add(1).map(|k| (a, k)));
        }
        let (a, b) = if c == self.k.nat_add && args.len() == 2 {
            (args[0], args[1])
        } else if c == self.k.add_add && args.len() == 4 {
            let inst = self.st.cnst(self.k.inst_add_nat, &[]);
            if !self.matches_instance(args[1], inst)? {
                return Ok(None);
            }
            (args[2], args[3])
        } else if c == self.k.hadd && args.len() == 6 {
            let nat = self.st.cnst(self.k.nat, &[]);
            let add = self.st.cnst(self.k.inst_add_nat, &[]);
            let f = self.st.cnst(self.k.inst_hadd, &[crate::level::LevelStore::ZERO]);
            let inst = self.st.apps(f, &[nat, add]);
            if !self.matches_instance(args[3], inst)? {
                return Ok(None);
            }
            (args[4], args[5])
        } else {
            return Ok(None);
        };
        // `isOffset?`'s `evalNat`: a ground `Nat` expression (`2 * 1 + 1`), not only a literal.
        let k = crate::or_none!(u64::try_from(crate::or_none!(self.eval_nat(b))).ok());
        let (a2, k2) = self.is_nat_offset(a)?.unwrap_or((a, 0));
        Ok(k2.checked_add(k).map(|k| (a2, k)))
    }
    /// Lean's `matchesInstance`: `e` defeq to `inst` at instances transparency, assigning no metavariable.
    fn matches_instance(&mut self, e: Expr, inst: Expr) -> R<bool> {
        Ok(e == inst || self.new_depth(|m| m.with_transparency(T::Instances, |m| m.is_def_eq(e, inst)))?)
    }
    /// A raw literal or `OfNat.ofNat Nat k _`.
    pub fn nat_lit_value(&self, e: Expr) -> Option<u64> {
        match self.st.get(e) {
            E::Nat(k) => Some(k),
            _ => {
                if self.st.head_const(e)? != self.k.of_nat {
                    return None;
                }
                let (_, args) = self.st.app_args(e);
                if args.len() == 3 {
                    if let E::Nat(k) = self.st.get(args[1]) {
                        return Some(k);
                    }
                }
                None
            }
        }
    }

    fn to_ctor_when_k(&mut self, _rec: Name, nparams: u32, induct: Option<Name>, major: Expr) -> R<Expr> {
        let t = self.infer(major)?;
        let t = self.whnf(t)?;
        let t = self.instantiate_mvars(t);
        let (tf, targs) = self.st.app_args(t);
        let E::Const(d, us) = self.st.get(tf) else { return Ok(major) };
        if Some(d) != induct {
            return Ok(major);
        }
        if self.st.has_mvar(t) && targs[nparams as usize..].iter().any(|&a| self.st.has_mvar(a)) {
            return Ok(major);
        }
        let Some(Kind::Induct { ctors, .. }) = self.find(d).map(|c| c.kind.clone()) else { return Ok(major) };
        let Some(&ctor) = ctors.first() else { return Ok(major) };
        let c = self.st.cnst_l(ctor, us);
        let new = self.st.apps(c, &targs[..nparams as usize]);
        let nt = self.infer(new)?;
        let ok = self.with_transparency(self.transparency.max(T::Default), |m| m.new_depth(|m| m.is_def_eq(t, nt)))?;
        Ok(if ok { new } else { major })
    }

    /// Whether `n` is a structure: an inductive type with one constructor,
    /// no indices, not recursive (Lean's `isStructureLike`).
    pub fn is_structure_like(&self, n: Name) -> Option<(Name, u32, u32)> {
        let c = self.find(n)?;
        if !matches!(c.kind, Kind::Induct { is_rec: false, nindices: 0, .. }) {
            return None;
        }
        self.one_ctor_induct(n)
    }

    /// Lean's `matchConstStructure`: primitive projections apply to any one-constructor inductive family.
    pub fn one_ctor_induct(&self, n: Name) -> Option<(Name, u32, u32)> {
        let c = self.find(n)?;
        let Kind::Induct { ref ctors, nparams, .. } = c.kind else { return None };
        if ctors.len() != 1 {
            return None;
        }
        let Kind::Ctor { nfields, .. } = self.find(ctors[0])?.kind else { return None };
        Some((ctors[0], nparams, nfields))
    }

    pub fn is_constructor_app(&mut self, e: Expr) -> Option<Name> {
        match self.st.get(e) {
            E::Nat(k) => Some(if k == 0 { self.k.nat_zero } else { self.k.nat_succ }),
            E::BigNat(_) => Some(self.k.nat_succ),
            _ => {
                let (f, args) = self.st.app_args(e);
                let c = self.st.const_name(f)?;
                let Kind::Ctor { nparams, nfields, .. } = self.find(c)?.kind else { return None };
                if args.len() as u32 == nparams + nfields { Some(c) } else { None }
            }
        }
    }

    fn to_ctor_when_structure(&mut self, ind: Name, major: Expr) -> R<Expr> {
        let Some((ctor, nparams, nfields)) = self.is_structure_like(ind) else { return Ok(major) };
        if self.is_constructor_app(major).is_some() {
            return Ok(major);
        }
        let t = self.infer(major)?;
        let t = self.whnf(t)?;
        let t = self.instantiate_mvars(t);
        let (tf, targs) = self.st.app_args(t);
        let E::Const(d, us) = self.st.get(tf) else { return Ok(major) };
        if d != ind {
            return Ok(major);
        }
        let tt = self.infer(t)?;
        let tt = self.with_transparency(T::Default, |m| m.whnf(tt))?;
        if let E::Sort(l) = self.st.get(tt)
            && l == Level(0)
        {
            return Ok(major);
        }
        let c = self.st.cnst_l(ctor, us);
        let params = &targs[..nparams as usize];
        let mut r = self.st.apps(c, params);
        for i in 0..nfields {
            let p = self.mk_proj_fn(ind, us, params, i, major);
            r = self.st.app(r, p);
        }
        Ok(r)
    }

    /// Lean's `mkProjFn`: field `i` of `major` (of structure `ind` at levels `us` and parameters `params`) by the
    /// structure's projection function, else a primitive projection.
    pub(crate) fn mk_proj_fn(&mut self, ind: Name, us: crate::level::Levels, params: &[Expr], i: u32, major: Expr) -> Expr {
        let proj_fn = self.info.structures.get(&ind).and_then(|si| {
            let f = *si.field_names.get(i as usize)?;
            si.field(f).map(|fi| fi.proj_fn)
        });
        match proj_fn {
            Some(pf) => {
                let pc = self.st.cnst_l(pf, us);
                let pc = self.st.apps(pc, params);
                self.st.app(pc, major)
            }
            None => self.st.proj(ind, i, major),
        }
    }

    pub(super) fn reduce_quot(&mut self, kind: u8, args: &[Expr]) -> R<Option<Expr>> {
        let (major_pos, arg_pos) = match kind {
            2 => (5, 3),
            3 => (4, 3),
            _ => return Ok(None),
        };
        if major_pos >= args.len() {
            return Ok(None);
        }
        let major = self.whnf(args[major_pos])?;
        let (mf, margs) = self.st.app_args(major);
        let c = crate::or_none!(self.st.const_name(mf));
        if !matches!(crate::or_none!(self.find(c)).kind, Kind::Quot(1)) || margs.len() != 3 {
            return Ok(None);
        }
        let r = self.st.app(args[arg_pos], margs[2]);
        Ok(Some(self.st.apps(r, &args[major_pos + 1..])))
    }

    /// Lean's `reduceRecMatcher?` takes one step, leaving the result for the caller to visit.
    pub fn reduce_rec_matcher(&mut self, mut e: Expr) -> R<Option<Expr>> {
        while let E::MData(_, inner) = self.st.get(e) { e = inner; }
        if !matches!(self.st.get(e), E::App(..)) {
            return Ok(None);
        }
        if let Matcher::Reduced(r) = self.reduce_matcher(e)? {
            return Ok(Some(r));
        }
        let E::Const(c, us) = self.st.get(self.st.app_fn(e)) else { return Ok(None) };
        let Some(info) = self.find(c) else { return Ok(None) };
        let r = match info.kind {
            Kind::Rec { .. } => {
                let (_, args) = self.st.app_args(e);
                self.reduce_rec::<false>(c, us, &args)?
            }
            Kind::Quot(k) => {
                let (_, args) = self.st.app_args(e);
                self.reduce_quot(k, &args)?
            }
            Kind::Def { .. } if self.info.aux_recursors.contains(&c) => {
                let (_, args) = self.st.app_args(e);
                self.delta_beta(c, us, &args, e)
            }
            _ => None,
        };
        if r.is_some() {
            self.record_unfold(c);
        }
        Ok(r)
    }

    pub fn reduce_matcher(&mut self, mut e: Expr) -> R<Matcher> {
        while let E::MData(_, inner) = self.st.get(e) { e = inner; }
        let f = self.st.app_fn(e);
        let E::Const(c, us) = self.st.get(f) else { return Ok(Matcher::NotMatcher) };
        let Some(mi) = self.info.matchers.get(&c) else { return Ok(Matcher::NotMatcher) };
        let (_, args) = self.st.app_args(e);
        // A hidden stock matcher is not the declaration's own: the elaboration's auxiliary matcher of that name is.
        if self.is_hidden(c) && self.aux_const(c).is_none() {
            return Ok(Matcher::NotMatcher);
        }
        let prefix = (mi.num_params + 1 + mi.num_discrs) as usize;
        let nalts = mi.alt_num_params.len();
        if args.len() < prefix + nalts {
            return Ok(Matcher::Partial);
        }
        // Lean's `reduceMatcher?` names a local for each alternative (`forallBoundedTelescope`).
        self.lean_fresh += nalts as u64;
        // The alternative taken and its arguments depend on the matcher's application to its parameters, motive
        // and discriminants alone; without metavariables, by transparency, they are reused.
        let mut head = e;
        for _ in prefix..args.len() {
            let E::App(f, _) = self.st.get(head) else { unreachable!() };
            head = f;
        }
        let key = (head, self.transparency, self.whnf_cache_bits());
        // Lean reduces an auxiliary application with fresh locals for the alternatives.
        // Its whnf cache cannot reuse that reduction across calls.
        let plain = !self.opts.diagnostics && !self.st.ex.has_any_mvar(head);
        self.sync_reducibility();
        if plain && let Some(r) = self.caches.matcher.get(&key) {
            return Ok(match r {
                Ok((j, rargs)) => {
                    let rargs = smallvec::SmallVec::<[Expr; 4]>::from_slice(rargs);
                    self.matcher_alt(&args, prefix, nalts, j, &rargs)
                }
                Err(stuck) => Matcher::Stuck(Some(stuck)),
            });
        }
        let direct = self.try_reduce_matcher_direct(c, us, &args, prefix, nalts)?;
        let res = match direct {
            Some(r) => r,
            None => self.matcher_alt_of(head, c, us, &args, prefix, nalts)?,
        };
        Ok(match res {
            Ok((j, rargs, local)) => {
                if plain && !local { self.caches.matcher.insert(key, Ok((j, &rargs))); }
                self.matcher_alt(&args, prefix, nalts, j, &rargs)
            }
            Err(stuck) => {
                if plain && let Some(r) = stuck && !self.st.ex.has_any_mvar(r) {
                    self.caches.matcher.insert(key, Err(r));
                }
                Matcher::Stuck(stuck)
            }
        })
    }
    fn rec_dispatch_info(&mut self, rn: Name) -> Option<super::inst::RecDispatch> {
        if let Some(r) = self.syntactic.rec_dispatch.get(&rn) {
            return r.clone();
        }
        let r = self.compute_rec_dispatch_info(rn);
        self.syntactic.rec_dispatch.insert(rn, r.clone());
        r
    }

    fn compute_rec_dispatch_info(&mut self, rn: Name) -> Option<super::inst::RecDispatch> {
        let (rty, rkind, rval) = {
            let rci = self.find(rn)?;
            let rk = match &rci.kind {
                Kind::Rec { k, nparams, nmotives: 1, nminors, nindices, rules, .. } => {
                    // Direct matcher dispatch passes only the constructor fields to the minor premise; reject
                    // recursive recursors whose rules also pass induction hypotheses.
                    let plain_rules = rules.iter().enumerate().all(|(m, rule)| {
                        let nf = rule.nfields as usize;
                        let total_lams = *nparams as usize + 1 + *nminors as usize + nf;
                        let mut e = rule.rhs;
                        let mut lams = 0usize;
                        while lams < total_lams {
                            match self.st.get(e) {
                                E::Lam(_, _, _, b) => { e = b; lams += 1; }
                                E::MData(_, b) => e = b,
                                _ => return false,
                            }
                        }
                        let (rf, rargs) = self.st.app_args(e);
                        let minor_bv = (*nminors as usize - 1 - m + nf) as u32;
                        self.st.get(rf) == E::BVar(minor_bv)
                            && rargs.len() == nf
                            && rargs.iter().enumerate().all(|(fi, &a)| self.st.get(a) == E::BVar((nf - 1 - fi) as u32))
                    });
                    if plain_rules {
                        let ctors: smallvec::SmallVec<[(Name, usize); 8]> = rules.iter().map(|r| (r.ctor, r.nfields as usize)).collect();
                        Some((*k, *nparams as usize, *nminors as usize, *nindices as usize, ctors))
                    } else {
                        None
                    }
                }
                _ => None,
            };
            let rv = if matches!(rci.kind, Kind::Def { .. }) && self.info.aux_recursors.contains(&rn) {
                self.env.value(&self.st, rci)
            } else {
                None
            };
            (rci.ty, rk, rv)
        };
        if let Some((k, nparams, nminors, nindices, rules)) = rkind {
            let major_pos = nparams + 1 + nminors + nindices;
            let induct = self.rec_major_induct(rty, major_pos)?;
            let structure_like = self.is_structure_like(induct).is_some();
            let ctors = rules.into_iter().enumerate().map(|(m, (cn, nf))| (cn, nf, nparams + 1 + m)).collect();
            return Some(super::inst::RecDispatch { major_pos, arity: major_pos + 1, nparams, structure_like, k, rec_name: rn, induct, ctors });
        }
        let mut rbody = rval?;
        let mut r_lams = 0usize;
        loop {
            match self.st.get(rbody) {
                E::Lam(_, _, _, b) => {
                    rbody = b;
                    r_lams += 1;
                }
                E::MData(_, b) => rbody = b,
                _ => break,
            }
        }
        let (rf, rargs) = self.st.app_args(rbody);
        let E::Const(r2, _) = self.st.get(rf) else { return None };
        let (r2ty, k, nparams, nminors, nindices, rules) = {
            let r2ci = self.find(r2)?;
            let Kind::Rec { k, nparams, nmotives: 1, nminors, nindices, rules, .. } = &r2ci.kind else {
                return None;
            };
            let ctors: smallvec::SmallVec<[(Name, usize); 8]> = rules.iter().map(|r| (r.ctor, r.nfields as usize)).collect();
            (r2ci.ty, *k, *nparams as usize, *nminors as usize, *nindices as usize, ctors)
        };
        let rec_major = nparams + 1 + nminors + nindices;
        if rargs.len() != rec_major + 1 {
            return None;
        }
        let induct = self.rec_major_induct(r2ty, rec_major)?;
        let structure_like = self.is_structure_like(induct).is_some();
        let E::BVar(rbv) = self.st.get(rargs[rec_major]) else { return None };
        let rbv = rbv as usize;
        if rbv >= r_lams { return None; }
        let major_pos = r_lams - 1 - rbv;
        let mut ctors = smallvec::SmallVec::with_capacity(rules.len());
        for (m, (cn, nf)) in rules.into_iter().enumerate() {
            let mut minor_e = rargs[nparams + 1 + m];
            let mut mlams = 0usize;
            loop {
                match self.st.get(minor_e) {
                    E::Lam(_, _, _, b) => {
                        minor_e = b;
                        mlams += 1;
                    }
                    E::MData(_, b) => minor_e = b,
                    _ => break,
                }
            }
            if mlams == 0 {
                let E::BVar(mbv) = self.st.get(minor_e) else { return None };
                let mbv = mbv as usize;
                if mbv >= r_lams { return None; }
                ctors.push((cn, nf, r_lams - 1 - mbv));
            } else {
                let (mf, margs) = self.st.app_args(minor_e);
                if margs.len() != nf || mlams < nf { return None; }
                let E::BVar(mbv) = self.st.get(mf) else { return None };
                let mbv = mbv as usize;
                if mbv < mlams || mbv - mlams >= r_lams { return None; }
                // Minor forwards the `nf` constructor fields in order (ignoring any IH binders).
                for (fi, &fa) in margs.iter().enumerate() {
                    if self.st.get(fa) != E::BVar((mlams - 1 - fi) as u32) {
                        return None;
                    }
                }
                ctors.push((cn, nf, r_lams - 1 - (mbv - mlams)));
            }
        }
        Some(super::inst::RecDispatch { major_pos, arity: r_lams, nparams, structure_like, k, rec_name: r2, induct, ctors })
    }

    fn eval_direct_val(&mut self, raw: Expr, env: &[DirectVal], ps: &[Name], usv: &[Level]) -> Option<DirectVal> {
        if let E::BVar(bv) = self.st.get(raw) {
            let idx = env.len().checked_sub(1 + bv as usize)?;
            return Some(env[idx]);
        }
        self.eval_direct(raw, env, ps, usv).map(DirectVal::Expr)
    }

    fn eval_direct(&mut self, raw: Expr, env: &[DirectVal], ps: &[Name], usv: &[Level]) -> Option<Expr> {
        if let E::BVar(bv) = self.st.get(raw) {
            let idx = env.len().checked_sub(1 + bv as usize)?;
            return match env[idx] {
                DirectVal::Expr(e) => Some(e),
                DirectVal::Alt(_) => None,
            };
        }
        let lbr = self.st.ex.lbr(raw) as usize;
        if lbr == 0 {
            return Some(if ps.is_empty() { raw } else { self.st.instantiate_lparams(raw, ps, usv) });
        }
        if lbr > env.len() {
            return None;
        }
        let base = env.len() - lbr;
        let mut subst: smallvec::SmallVec<[Expr; 32]> = smallvec::SmallVec::with_capacity(lbr);
        for (offset, slot) in env[base..].iter().enumerate() {
            match *slot {
                DirectVal::Expr(e) => subst.push(e),
                DirectVal::Alt(_) => {
                    let bv = (lbr - 1 - offset) as u32;
                    if self.st.has_loose_bvar(raw, bv) {
                        return None;
                    }
                    subst.push(self.st.prop());
                }
            }
        }
        Some(self.st.instantiate_rev_lparams(raw, &subst, ps, usv))
    }

    /// Directly walk a matcher's nested `casesOn`/`rec` tree without substituting into unselected branches,
    /// motives, or creating fresh alternative locals. Returns `Ok(None)` to fall back to `matcher_alt_of`.
    fn try_reduce_matcher_direct(
        &mut self,
        c: Name,
        us: crate::level::Levels,
        args: &[Expr],
        prefix: usize,
        nalts: usize,
    ) -> R<Option<Result<(usize, crate::term::Args, bool), Option<Expr>>>> {
        if self.opts.diagnostics || self.cfg.no_beta || self.cfg.no_iota {
            return Ok(None);
        }
        let (raw_val, ps) = {
            let Some(ci) = self.find(c) else { return Ok(None) };
            if ci.lparams.len() != self.st.lv.list_get(us).len() {
                return Ok(None);
            }
            let Some(v) = self.env.value(&self.st, ci) else { return Ok(None) };
            (v, ci.lparams.clone())
        };
        let mut body = raw_val;
        let mut n_lams = 0usize;
        let max_lams = prefix + nalts;
        while n_lams < max_lams {
            match self.st.get(body) {
                E::Lam(_, _, _, b) => {
                    body = b;
                    n_lams += 1;
                }
                E::MData(_, b) => body = b,
                _ => break,
            }
        }
        let usv: smallvec::SmallVec<[Level; 4]> = smallvec::SmallVec::from_slice(self.st.lv.list_get(us));
        let mut env: smallvec::SmallVec<[DirectVal; 32]> = smallvec::SmallVec::with_capacity(max_lams + 16);
        let mut extra_tail: smallvec::SmallVec<[DirectVal; 16]> = smallvec::SmallVec::new();
        for i in 0..max_lams {
            let v = if i < prefix { DirectVal::Expr(args[i]) } else { DirectVal::Alt(i - prefix) };
            if i < n_lams {
                env.push(v);
            } else {
                extra_tail.push(v);
            }
        }
        for _ in 0..32 {
            loop {
                match self.st.get(body) {
                    E::MData(_, b) => body = b,
                    E::Let(_, _, v, b, nd) if !self.cfg.no_zeta && (!nd || !self.cfg.no_zeta_have) => {
                        let Some(val) = self.eval_direct_val(v, &env, &ps, &usv) else { return Ok(None) };
                        env.push(val);
                        body = b;
                    }
                    _ => break,
                }
            }
            let (hf, hargs) = self.st.app_args(body);
            // Leaf hit: `BVar` referencing one of the `nalts` alternatives.
            if let E::BVar(bv) = self.st.get(hf)
                && let Some(idx) = env.len().checked_sub(1 + bv as usize)
                && let DirectVal::Alt(j) = env[idx]
            {
                let mut rargs = crate::term::Args::with_capacity(hargs.len() + extra_tail.len());
                for &a in &hargs {
                    let Some(v) = self.eval_direct(a, &env, &ps, &usv) else { return Ok(None) };
                    rargs.push(v);
                }
                for &tv in &extra_tail {
                    let DirectVal::Expr(e) = tv else { return Ok(None) };
                    rargs.push(e);
                }
                return Ok(Some(Ok((j, rargs, false))));
            }
            // Dispatch through a recursor / `casesOn`.
            let E::Const(rn, _) = self.st.get(hf) else {
                return Ok(None);
            };
            let Some(info) = self.rec_dispatch_info(rn) else {
                return Ok(None);
            };
            let total_args = hargs.len() + extra_tail.len();
            if total_args < info.arity || info.major_pos >= hargs.len() {
                return Ok(None);
            }
            let Some(major_val) = self.eval_direct(hargs[info.major_pos], &env, &ps, &usv) else {
                return Ok(None);
            };
            if !info.structure_like && !info.k && let E::FVar(x) = self.st.get(major_val) {
                let d = &self.fvars[x as usize];
                if d.val.is_none() || d.nondep || !self.unfolds_let(x) {
                    return Ok(Some(Err(None)));
                }
            }
            let old = self.at_matcher;
            self.at_matcher = matches!(self.transparency, T::Reducible | T::Instances | T::Implicit);
            let d2 = self.whnf(major_val);
            self.at_matcher = old;
            let d2 = self.to_ctor_if_lit(d2?)?;
            let mut d2 = self.cleanup_nat_offset(d2)?;
            let mut ctor_name = self.is_constructor_app(d2);
            if ctor_name.is_none() && info.k {
                let old = self.at_matcher;
                self.at_matcher = matches!(self.transparency, T::Reducible | T::Instances | T::Implicit);
                let k2 = self.to_ctor_when_k(info.rec_name, info.nparams as u32, Some(info.induct), d2);
                self.at_matcher = old;
                d2 = k2?;
                ctor_name = self.is_constructor_app(d2);
            }
            let Some(ctor_name) = ctor_name else {
                if info.structure_like || info.k || self.st.ex.has_any_mvar(d2) {
                    return Ok(None);
                }
                return Ok(Some(Err(None)));
            };
            let Some(&(_, nfields, minor_pos)) = info.ctors.iter().find(|&&(cn, _, _)| cn == ctor_name) else {
                return Ok(None);
            };
            if minor_pos >= hargs.len() {
                return Ok(None);
            }
            let mut applied: smallvec::SmallVec<[DirectVal; 16]> =
                smallvec::SmallVec::with_capacity(nfields + total_args.saturating_sub(info.arity));
            match self.st.get(d2) {
                E::Nat(0) => {}
                E::Nat(n) => applied.push(DirectVal::Expr(self.st.nat_lit(n - 1))),
                E::BigNat(_) => return Ok(None),
                _ => {
                    let (_, cargs) = self.st.app_args(d2);
                    if cargs.len() != info.nparams + nfields {
                        return Ok(None);
                    }
                    for &ca in &cargs[info.nparams..] {
                        applied.push(DirectVal::Expr(ca));
                    }
                }
            }
            if hargs.len() > info.arity {
                for &ea in &hargs[info.arity..] {
                    let Some(v) = self.eval_direct_val(ea, &env, &ps, &usv) else { return Ok(None) };
                    applied.push(v);
                }
            }
            if !extra_tail.is_empty() {
                let skip = info.arity.saturating_sub(hargs.len());
                applied.extend_from_slice(&extra_tail[skip..]);
                extra_tail.clear();
            }
            let mut minor = hargs[minor_pos];
            let mut consumed = 0usize;
            while consumed < applied.len() {
                match self.st.get(minor) {
                    E::Lam(_, _, _, b) => {
                        env.push(applied[consumed]);
                        consumed += 1;
                        minor = b;
                    }
                    E::MData(_, b) => minor = b,
                    _ => break,
                }
            }
            if consumed == applied.len() {
                body = minor;
                continue;
            }
            // Eta-contracted leaf or next step with remaining `applied[consumed..]`.
            let (mf, margs) = self.st.app_args(minor);
            if let E::BVar(bv) = self.st.get(mf)
                && let Some(idx) = env.len().checked_sub(1 + bv as usize)
                && let DirectVal::Alt(j) = env[idx]
            {
                let mut rargs = crate::term::Args::with_capacity(margs.len() + applied.len() - consumed);
                for &a in &margs {
                    let Some(v) = self.eval_direct(a, &env, &ps, &usv) else { return Ok(None) };
                    rargs.push(v);
                }
                for &av in &applied[consumed..] {
                    let DirectVal::Expr(e) = av else { return Ok(None) };
                    rargs.push(e);
                }
                return Ok(Some(Ok((j, rargs, false))));
            }
            extra_tail.extend_from_slice(&applied[consumed..]);
            body = minor;
        }
        Ok(None)
    }

    fn matcher_alt(&mut self, args: &[Expr], prefix: usize, nalts: usize, j: usize, rargs: &[Expr]) -> Matcher {
        let alt = self.st.apps(args[prefix + j], rargs);
        let res = self.st.apps(alt, &args[prefix + nalts..]);
        Matcher::Reduced(self.st.head_beta(res))
    }
    /// The selected alternative, its arguments and whether they mention the telescope locals.
    /// On a stuck reduction keep its auxiliary application's WHNF for `getStuckMVar?`.
    fn matcher_alt_of(&mut self, head: Expr, c: Name, us: crate::level::Levels, args: &[Expr], prefix: usize, nalts: usize) -> R<Result<(usize, crate::term::Args, bool), Option<Expr>>> {
        let Some(mut fv) = self.instantiate_value(c, us) else { return Ok(Err(None)) };
        if matches!(self.transparency, T::Reducible | T::Instances | T::Implicit) {
            fv = self.unfold_nested_dite(fv);
        }
        let aux_ty = self.infer(head)?;
        let saved = self.lctx;
        let mut hs = Vec::with_capacity(nalts);
        let mut ty = aux_ty;
        let mut start = 0;
        // `forallBoundedTelescope`: instantiate domains as binders are introduced; substitute into
        // the remaining telescope only when reduction is needed to expose another binder.
        while hs.len() < nalts {
            if let E::Pi(x, bi, d, b) = self.st.get(ty) {
                let d = self.st.instantiate_rev(d, &hs[start..]);
                let h = self.push_local(x, d, None, bi, false);
                hs.push(h);
                ty = b;
            } else {
                ty = self.st.instantiate_rev(ty, &hs[start..]);
                start = hs.len();
                ty = match self.whnf(ty) {
                    Ok(ty) => ty,
                    Err(e) => {
                        self.lctx = saved;
                        return Err(e);
                    }
                };
                if !matches!(self.st.get(ty), E::Pi(..)) {
                    self.lctx = saved;
                    return Ok(Err(None));
                }
            }
        }
        let mut all_args: smallvec::SmallVec<[Expr; 16]> = smallvec::SmallVec::with_capacity(prefix + nalts);
        all_args.extend_from_slice(&args[..prefix]);
        all_args.extend_from_slice(&hs);
        let app = if !self.cfg.no_beta && matches!(self.st.get(fv), E::Lam(..)) {
            self.st.beta(fv, &all_args)
        } else {
            self.st.apps(fv, &all_args)
        };
        // `whnfMatcher`: below default transparency, with `canUnfoldAtMatcher`.
        let old = self.at_matcher;
        self.at_matcher = matches!(self.transparency, T::Reducible | T::Instances | T::Implicit);
        let r = self.whnf(app);
        self.at_matcher = old;
        self.lctx = saved;
        let r = r?;
        let (rf, rargs) = self.st.app_args(r);
        let Some(j) = hs.iter().position(|&h| rf == h) else { return Ok(Err(Some(r))) };
        let first = self.fvar_id(hs[0]);
        let local = self.mentions_fvar_from(&rargs, first, hs[0].0);
        Ok(Ok((j, rargs, local)))
    }

    /// Whether the arguments mention a free variable numbered `first` or later, sharing one traversal memo.
    fn mentions_fvar_from(&mut self, args: &[Expr], first: u32, lower_bound: u32) -> bool {
        if !args.iter().any(|&e| e.0 >= lower_bound && self.st.has_fvar(e)) {
            return false;
        }
        let mut seen = self.st.pool.take();
        let r = args.iter().any(|&e| self.mff_go(e, first, lower_bound, &mut seen));
        self.st.pool.give(seen);
        r
    }
    fn mff_go(&self, e: Expr, first: u32, lower_bound: u32, seen: &mut crate::env::TCache) -> bool {
        if e.0 < lower_bound || !self.st.has_fvar(e) {
            return false;
        }
        if let E::FVar(x) = self.st.get(e) {
            return x >= first;
        }
        if seen.get(e, 0).is_some() {
            return false;
        }
        let r = match self.st.get(e) {
            E::App(f, a) => self.mff_go(f, first, lower_bound, seen) || self.mff_go(a, first, lower_bound, seen),
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => self.mff_go(t, first, lower_bound, seen) || self.mff_go(b, first, lower_bound, seen),
            E::Let(_, t, v, b, _) => self.mff_go(t, first, lower_bound, seen) || self.mff_go(v, first, lower_bound, seen) || self.mff_go(b, first, lower_bound, seen),
            E::Proj(_, _, x) | E::MData(_, x) => self.mff_go(x, first, lower_bound, seen),
            _ => false,
        };
        if !r {
            seen.put(e, 0, e);
        }
        r
    }

    pub(crate) fn unfold_nested_dite(&mut self, e: Expr) -> Expr {
        let dite = self.k.dite;
        if self.st.find_const(e, &mut |n| n == dite).is_none() {
            return e;
        }
        let Some(c) = self.env.get(&self.st, dite) else { return e };
        let v = self.env.value(&self.st, c).unwrap();
        let ps: SmallVec<[Name; 8]> = SmallVec::from_slice(&c.lparams);
        self.st.replace(e, &mut |st, x, _| match st.get(x) {
            E::Const(n, us) if n == dite => {
                let usv: SmallVec<[Level; 8]> = SmallVec::from_slice(st.lv.list_get(us));
                Some(st.instantiate_lparams(v, &ps, &usv))
            }
            _ => None,
        })
    }

    // Delta.

    pub(crate) fn is_proj_inst(&self, n: Name) -> bool {
        self.info.projections.get(&n).is_some_and(|p| p.from_class)
    }

    /// Direct projection target when `c` is a primitive projection function (`fun p.. self => self.i`) applied to enough arguments.
    fn direct_proj_target(&self, c: Name, us: crate::level::Levels, args: &[Expr], nparams: usize) -> Option<(u32, Expr, usize)> {
        if args.len() <= nparams {
            return None;
        }
        let ci = self.find(c)?;
        if ci.lparams.len() != self.st.lv.list_get(us).len() {
            return None;
        }
        let mut body = self.env.value(&self.st, ci)?;
        for _ in 0..=nparams {
            while let E::MData(_, x) = self.st.get(body) { body = x; }
            let E::Lam(_, _, _, b) = self.st.get(body) else { return None };
            body = b;
        }
        let E::Proj(_, ProjIndex::Small(i), x) = self.st.get(body) else { return None };
        matches!(self.st.get(x), E::BVar(0)).then_some((i, args[nparams], nparams + 1))
    }

    /// Unfold a class projection applied to an instance that reduces to a
    /// constructor (at instances transparency).
    pub fn unfold_proj_inst(&mut self, e: Expr) -> R<Option<Expr>> {
        let f = self.st.app_fn(e);
        let E::Const(c, us) = self.st.get(f) else { return Ok(None) };
        let Some(pi) = self.info.projections.get(&c) else { return Ok(None) };
        if !pi.from_class {
            return Ok(None);
        }
        // Lean's `withDefault <| unfoldDefinition? e`: the default transparency, under any custom unfolding
        // predicate (`withCanUnfoldPred`) in force.
        if !self.with_transparency(T::Default, |m| m.can_unfold_name(c)) {
            return Ok(None);
        }
        let (_, args) = self.st.app_args(e);
        if let Some((i, s, tail)) = self.direct_proj_target(c, us, &args, pi.nparams as usize) {
            let s2 = self.with_transparency(T::Instances, |m| m.whnf(s))?;
            let p = crate::or_none!(self.project_core(s2, i)?);
            let r = self.st.apps(p, &args[tail..]);
            self.record_unfold(c);
            return Ok(Some(self.st.head_beta(r)));
        }
        let r = crate::or_none!(self.delta_beta(c, us, &args, e));
        let (rf, rargs) = self.st.app_args(r);
        let E::Proj(_, ProjIndex::Small(i), s) = self.st.get(rf) else { return Ok(None) };
        let s2 = self.with_transparency(T::Instances, |m| m.whnf(s))?;
        let p = crate::or_none!(self.project_core(s2, i)?);
        let r = self.st.apps(p, &rargs);
        self.record_unfold(c);
        Ok(Some(self.st.head_beta(r)))
    }

    pub fn unfold_definition(&mut self, e: Expr) -> R<Option<Expr>> {
        if self.opts.diagnostics || self.st.ex.has_any_mvar(e) {
            return self.unfold_definition_core(e, false);
        }
        let key = (e, self.transparency, self.whnf_cache_bits());
        self.sync_reducibility();
        if let Some(&r) = self.caches.unfold.get(&key) {
            return Ok(r);
        }
        let r = self.unfold_definition_core(e, false)?;
        self.caches.unfold.insert(key, r);
        Ok(r)
    }

    /// Lean's `unfoldDefinition? (ignoreTransparency := true)`: the head definition unfolded whatever the
    /// transparency, which the rest of the step (smart unfolding's matchers and recursion argument) keeps.
    pub fn unfold_definition_any(&mut self, e: Expr) -> R<Option<Expr>> {
        self.unfold_definition_core(e, true)
    }

    fn unfold_definition_core(&mut self, e: Expr, ignore_transparency: bool) -> R<Option<Expr>> {
        match self.st.get(e) {
            E::App(..) => {
                let f = self.st.app_fn(e);
                let E::Const(c, us) = self.st.get(f) else { return Ok(None) };
                // `matchConstAux` uses `getUnfoldableConst?` for applications, which throws on a missing head.
                // With `ignoreTransparency` it instead uses the optional environment lookup.
                let unfoldable = match self.const_kind_tag(c) {
                    None if !ignore_transparency => {
                        let text = format!("Unknown constant `{}`", self.st.names.display(c));
                        let msg = Msg::Throw { lean: LeanThrow::UnknownConstant(c), args: Vec::new() };
                        return Err(Ex::error(ErrMsg::deferred_throw(text, msg)));
                    }
                    Some(Kind::DEFINITION) => ignore_transparency || self.can_unfold_name(c),
                    Some(Kind::THEOREM) => ignore_transparency,
                    Some(Kind::AXIOM) if ignore_transparency => {
                        self.record_unfold_axiom(c);
                        false
                    }
                    _ => false,
                };
                if !unfoldable {
                    if matches!(self.transparency, T::Instances | T::Implicit) {
                        return self.unfold_proj_inst(e);
                    }
                    return Ok(None);
                }
                let (_, args) = self.st.app_args(e);
                if let Some(sc) = self.smart_unfolding(c)
                    && self.const_kind_tag(sc) == Some(Kind::DEFINITION)
                {
                    let mut checked_rec = false;
                    if let Some(pos) = self.info.structural_rec.get(&c) {
                        let pos = pos as usize;
                        if pos >= args.len() {
                            return Ok(None);
                        }
                        let arg = args[pos];
                        if !self.st.ex.has_any_mvar(arg) {
                            if let E::FVar(x) = self.st.get(arg) {
                                let d = &self.fvars[x as usize];
                                if d.val.is_none() || d.nondep || !self.unfolds_let(x) {
                                    return Ok(None);
                                }
                            }
                            // `whnfMatcher`: below default transparency, with `canUnfoldAtMatcher`.
                            let old = self.at_matcher;
                            self.at_matcher = matches!(self.transparency, T::Reducible | T::Instances | T::Implicit);
                            let a = self.whnf(arg);
                            self.at_matcher = old;
                            crate::or_none!(self.is_constructor_app(a?));
                            checked_rec = true;
                        }
                    }
                    let r = crate::or_none!(self.smart_unfolding_beta(sc, us, &args, e));
                    let r = crate::or_none!(self.smart_unfolding_reduce(r)?);
                    if !checked_rec && let Some(pos) = self.info.structural_rec.get(&c) {
                        let pos = pos as usize;
                        let old = self.at_matcher;
                        self.at_matcher = matches!(self.transparency, T::Reducible | T::Instances | T::Implicit);
                        let a = self.whnf(args[pos]);
                        self.at_matcher = old;
                        crate::or_none!(self.is_constructor_app(a?));
                    }
                    self.record_unfold(c);
                    return Ok(Some(r));
                }
                if self.smart_unfolding && self.info.matchers.contains_key(&c) {
                    return Ok(None);
                }
                let r = crate::or_none!(self.delta_beta(c, us, &args, e));
                self.record_unfold(c);
                if self.opts.reducible_class_field && self.transparency == T::Reducible && self.is_proj_inst(c) {
                    let (rf, rargs) = self.st.app_args(r);
                    if let E::Proj(_, ProjIndex::Small(i), s) = self.st.get(rf) {
                        let s2 = self.with_transparency(T::Instances, |m| m.whnf(s))?;
                        if let Some(p) = self.project_core(s2, i)? {
                            let r2 = self.st.apps(p, &rargs);
                            return Ok(Some(self.st.head_beta(r2)));
                        }
                    }
                }
                Ok(Some(r))
            }
            E::Const(c, us) => {
                let unfoldable = if ignore_transparency {
                    matches!(self.const_kind_tag(c), Some(Kind::DEFINITION | Kind::THEOREM))
                } else {
                    self.unfoldable_value(c).is_some()
                };
                if !unfoldable {
                    if self.opts.diagnostics && self.const_kind_tag(c) == Some(Kind::AXIOM) {
                        self.record_unfold_axiom(c);
                    }
                    return Ok(None);
                }
                if self.smart_unfolding(c).is_some() {
                    return Ok(None);
                }
                let value = crate::or_none!(self.instantiate_value(c, us));
                self.record_unfold(c);
                Ok(Some(value))
            }
            _ => Ok(None),
        }
    }

    /// The `_sunfold` auxiliary definition of `c`, if any.
    pub(crate) fn smart_unfolding(&mut self, c: Name) -> Option<Name> {
        if !self.smart_unfolding {
            return None;
        }
        if let Some(&r) = self.syntactic.sunfold.get(&c) {
            return r;
        }
        let n = self.st.names.str(c, "_sunfold");
        // The declaration's own `_sunfold` shadows the hidden stock one.
        let r = (self.aux_const(n).is_some() || (!self.is_hidden(n) && self.seen_form::<false>(n).is_some())).then_some(n);
        self.syntactic.sunfold.insert(c, r);
        r
    }

    /// `deltaBetaDefinition (preserveMData := true)`: consume the value's lambda prefix,
    /// then apply any remaining arguments outside the annotated body.
    fn smart_unfolding_beta(&mut self, aux: Name, us: crate::level::Levels, args: &[Expr], app: Expr) -> Option<Expr> {
        if let Some(&r) = self.syntactic.delta.get(&(aux, app)) { return Some(r); }
        if self.find(aux)?.lparams.len() != self.st.lv.list_get(us).len() { return None; }
        let body = self.sunfold_value(aux, us)?;
        let r = self.st.beta_with(body, args, crate::term::BetaMode::PreserveMData);
        self.syntactic.delta.insert((aux, app), r);
        Some(r)
    }

    /// The value of the `_sunfold` definition `aux` at the levels `us`, with Lean's marks on it: on the matches the
    /// recursion goes through (`sunfoldMatch`) and on their alternatives that hold no such match
    /// (`sunfoldMatchAlt`).  The marks are metadata, and a definition that came through an export of the host has
    /// none (an export leaves metadata out): there they are put back, as Lean's `addSmartUnfoldingDefAux` puts
    /// them.  Without them every unfolding would go through, a match that is stuck included.
    fn sunfold_value(&mut self, aux: Name, us: crate::level::Levels) -> Option<Expr> {
        let body = self.instantiate_value(aux, us)?;
        if let Some(&marked) = self.syntactic.sunfold_marked.get(&(aux, us)) {
            return Some(marked);
        }
        let marked = if self.has_sunfold_mark(body) {
            body
        } else {
            // The functions of the definition's block, each with the place of the argument its recursion is on.
            let f = self.st.names.prefix(aux);
            let block: Vec<Name> = self.find(f).map(|c| c.all().to_vec()).unwrap_or_else(|| vec![f]);
            let rec: Vec<(Name, usize)> = block.iter().filter_map(|&g| self.info.structural_rec.get(&g).map(|pos| (g, pos as usize))).collect();
            if rec.is_empty() { body } else { self.mark_sunfold(&rec, body) }
        };
        self.syntactic.sunfold_marked.insert((aux, us), marked);
        Some(marked)
    }

    fn has_sunfold_mark(&self, e: Expr) -> bool {
        let mut seen = FxHashSet::default();
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            match self.st.get(e) {
                E::MData(kv, x) => {
                    if self.st.annotation_key(kv) == Some("sunfoldMatch") {
                        return true;
                    }
                    stack.push(x)
                }
                E::App(f, a) => stack.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::Proj(_, _, x) => stack.push(x),
                _ => {}
            }
        }
        false
    }

    /// Lean's `recArgHasLooseBVarsAt` for the functions `rec` on `root`, a term whose own binders are the only
    /// ones that count: whether `root` holds an application of one of the functions whose argument at the
    /// function's place is over a variable that `root` binds.
    fn sunfold_rec_arg_bound(&self, rec: &[(Name, usize)], root: Expr) -> bool {
        let mut seen: FxHashSet<(Expr, u32)> = FxHashSet::default();
        let mut stack = vec![(root, 0u32)];
        while let Some((e, depth)) = stack.pop() {
            if !seen.insert((e, depth)) {
                continue;
            }
            match self.st.get(e) {
                E::App(..) => {
                    let (f, args) = self.st.app_args(e);
                    if let E::Const(c, _) = self.st.get(f)
                        && let Some(&(_, pos)) = rec.iter().find(|(g, _)| *g == c)
                        && args.len() > pos
                        && self.st.has_loose_bvar_below(args[pos], depth)
                    {
                        return true;
                    }
                    stack.push((f, depth));
                    stack.extend(args.iter().map(|&a| (a, depth)));
                }
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([(t, depth), (b, depth + 1)]),
                E::Let(_, t, v, b, _) => stack.extend([(t, depth), (v, depth), (b, depth + 1)]),
                E::MData(_, x) | E::Proj(_, _, x) => stack.push((x, depth)),
                _ => {}
            }
        }
        false
    }

    /// Lean's `addSmartUnfoldingDefAux.visit` on a term with its binders as they are.
    fn mark_sunfold(&mut self, rec: &[(Name, usize)], e: Expr) -> Expr {
        self.mark_sunfold_go(rec, e, &mut FxHashMap::default())
    }

    fn mark_sunfold_go(&mut self, rec: &[(Name, usize)], e: Expr, done: &mut FxHashMap<Expr, Expr>) -> Expr {
        if let Some(&r) = done.get(&e) {
            return r;
        }
        let r = self.mark_sunfold_node(rec, e, done);
        done.insert(e, r);
        r
    }

    fn mark_sunfold_node(&mut self, rec: &[(Name, usize)], e: Expr, done: &mut FxHashMap<Expr, Expr>) -> Expr {
        let annotate = |m: &mut Self, kind: &str, e: Expr| -> Expr {
            let k = m.n(kind);
            let kv = m.st.kv(&[(k, crate::expr::KVal::Bool(true))]);
            m.st.mdata(kv, e)
        };
        match self.st.get(e) {
            E::Lam(n, bi, t, b) => {
                let b = self.mark_sunfold_go(rec, b, done);
                self.st.mk(E::Lam(n, bi, t, b))
            }
            E::Pi(n, bi, t, b) => {
                let b = self.mark_sunfold_go(rec, b, done);
                self.st.mk(E::Pi(n, bi, t, b))
            }
            E::Let(n, t, v, b, nd) => {
                let v = self.mark_sunfold_go(rec, v, done);
                let b = self.mark_sunfold_go(rec, b, done);
                self.st.mk(E::Let(n, t, v, b, nd))
            }
            E::MData(kv, b) => {
                let b = self.mark_sunfold_go(rec, b, done);
                self.st.mdata(kv, b)
            }
            E::Proj(s, i, b) => {
                let b = self.mark_sunfold_go(rec, b, done);
                self.st.mk(E::Proj(s, i, b))
            }
            E::App(..) => {
                let (f, args) = self.st.app_args(e);
                // A match (the matcher's parameters, the motive, the discriminants, the alternatives, then
                // whatever it is applied to) that the recursion goes through.
                let matcher = match self.st.get(f) {
                    E::Const(c, _) => self.info.matchers.get(&c).map(|mi| (mi.num_params as usize + 1 + mi.num_discrs as usize, mi.alt_num_params.iter().map(|&n| n as usize).collect::<Vec<_>>())),
                    _ => None,
                };
                if let Some((first_alt, alt_params)) = matcher
                    && args.len() >= first_alt + alt_params.len()
                    && self.sunfold_rec_arg_bound(rec, e)
                {
                    let mut args = args.to_vec();
                    for (k, &n) in alt_params.iter().enumerate() {
                        // The alternative under its parameters.
                        let mut binders = Vec::new();
                        let mut body = args[first_alt + k];
                        while binders.len() < n
                            && let E::Lam(x, bi, t, b) = self.st.get(body)
                        {
                            binders.push((x, bi, t));
                            body = b;
                        }
                        if binders.len() != n {
                            continue;
                        }
                        let mut body = self.mark_sunfold_go(rec, body, done);
                        if !self.has_sunfold_mark(body) {
                            body = annotate(self, "sunfoldMatchAlt", body);
                        }
                        for (x, bi, t) in binders.into_iter().rev() {
                            body = self.st.mk(E::Lam(x, bi, t, body));
                        }
                        args[first_alt + k] = body;
                    }
                    let app = self.st.apps(f, &args);
                    return annotate(self, "sunfoldMatch", app);
                }
                let f = self.mark_sunfold_go(rec, f, done);
                let args: Vec<Expr> = args.iter().map(|&a| self.mark_sunfold_go(rec, a, done)).collect();
                self.st.apps(f, &args)
            }
            _ => e,
        }
    }

    /// Lean's `smartUnfoldingReduce?` visits the term under binders and reduces just the matches
    /// marked by the structural recursion compiler.
    fn smart_unfolding_reduce(&mut self, e: Expr) -> R<Option<Expr>> {
        Ok(self.smart_unfolding_visit(e, &mut FxHashSet::default())?.map(|(r, _)| r))
    }

    /// The boolean records whether this visit left both the expression and the meta state untouched.
    /// Such subterms can be reused throughout this input DAG. Binders allocate fresh
    /// names on each occurrence, and a marked matcher can synthesize a pending instance.
    fn smart_unfolding_visit(&mut self, e: Expr, inert: &mut FxHashSet<Expr>) -> R<Option<(Expr, bool)>> {
        match self.st.get(e) {
            E::Let(n, t, v, b, nd) => {
                let v = crate::or_none!(self.smart_unfolding_reduce(v)?);
                let saved = self.lctx;
                self.lean_fresh += 1;
                let x = self.push_local(n, t, Some(v), crate::expr::BI::Default, nd);
                let id = self.fvar_id(x);
                let b = self.st.instantiate1(b, x);
                let r = match self.smart_unfolding_reduce(b) {
                    Ok(Some(b)) => self.mk_binding_ext(true, &[id], b, false, true, false).map(Some),
                    r => r,
                };
                self.lctx = saved;
                Ok(r?.map(|r| (r, false)))
            }
            E::Lam(..) => {
                let saved = self.lctx;
                let mut xs = Vec::new();
                let mut b = e;
                while let E::Lam(n, bi, t, body) = self.st.get(b) {
                    let t = self.st.instantiate_rev(t, &xs);
                    self.lean_fresh += 1;
                    xs.push(self.push_local(n, t, None, bi, false));
                    b = body;
                }
                let b = self.st.instantiate_rev(b, &xs);
                let r = match self.smart_unfolding_reduce(b) {
                    Ok(Some(b)) => self.mk_lambda(&xs, b).map(Some),
                    r => r,
                };
                self.lctx = saved;
                Ok(r?.map(|r| (r, false)))
            }
            E::App(..) => {
                let mut spine = smallvec::SmallVec::<[(Expr, Expr); 8]>::new();
                let mut head = e;
                let (mut result, mut pure) = loop {
                    let E::App(f, a) = self.st.get(head) else { break crate::or_none!(self.smart_unfolding_visit(head, inert)?) };
                    if inert.contains(&head) { break (head, true); }
                    spine.push((head, a));
                    head = f;
                };
                for (app, arg) in spine.into_iter().rev() {
                    let (value, arg_pure) = crate::or_none!(self.smart_unfolding_visit(arg, inert)?);
                    pure &= arg_pure;
                    result = if pure {
                        inert.insert(app);
                        app
                    } else {
                        self.st.app(result, value)
                    };
                }
                Ok(Some((result, pure)))
            }
            E::Proj(..) | E::MData(..) if inert.contains(&e) => Ok(Some((e, true))),
            E::Proj(s, i, x) => {
                let (value, pure) = crate::or_none!(self.smart_unfolding_visit(x, inert)?);
                if pure { inert.insert(e); }
                Ok(Some((if x == value { e } else { self.st.mk(E::Proj(s, i, value)) }, pure)))
            }
            E::MData(kv, x) if self.st.annotation_key(kv) == Some("sunfoldMatch") => {
                Ok(self.sunfold_match(x)?.map(|r| (r, false)))
            }
            E::MData(kv, x) => {
                let (value, pure) = crate::or_none!(self.smart_unfolding_visit(x, inert)?);
                if pure { inert.insert(e); }
                Ok(Some((if x == value { e } else { self.st.mdata(kv, value) }, pure)))
            }
            _ => Ok(Some((e, true))),
        }
    }

    fn sunfold_match(&mut self, e: Expr) -> R<Option<Expr>> {
        loop {
            match self.reduce_matcher(e)? {
                Matcher::Reduced(r) => {
                    if let E::MData(kv, alt) = self.st.get(r)
                        && self.st.annotation_key(kv) == Some("sunfoldMatchAlt")
                    {
                        return Ok(Some(alt));
                    }
                    return self.smart_unfolding_reduce(r);
                }
                Matcher::Stuck(stuck) => {
                    let m = crate::or_none!(self.get_stuck_mvar(crate::or_none!(stuck))?);
                    if !self.synth_pending(m)? { return Ok(None); }
                }
                Matcher::NotMatcher | Matcher::Partial => return Ok(None),
            }
        }
    }

    pub fn reduce_nat(&mut self, e: Expr) -> R<Option<Expr>> {
        let c = crate::or_none!(self.st.head_const(e));
        if self.st.names.prefix(c) != self.k.nat {
            return Ok(None);
        }
        let (_, args) = self.st.app_args(e);
        let k = &self.k;
        let op = if c == k.nat_succ {
            "succ"
        } else if c == k.nat_add {
            "add"
        } else if c == k.nat_sub {
            "sub"
        } else if c == k.nat_mul {
            "mul"
        } else if c == k.nat_div {
            "div"
        } else if c == k.nat_mod {
            "mod"
        } else if c == k.nat_pow {
            "pow"
        } else if c == k.nat_gcd {
            "gcd"
        } else if c == k.nat_beq {
            "beq"
        } else if c == k.nat_ble {
            "ble"
        } else if c == k.nat_land {
            "land"
        } else if c == k.nat_lor {
            "lor"
        } else if c == k.nat_xor {
            "xor"
        } else if c == k.nat_shl {
            "shiftLeft"
        } else if c == k.nat_shr {
            "shiftRight"
        } else {
            return Ok(None);
        };
        if !(op == "succ" && args.len() == 1 || op != "succ" && args.len() == 2) {
            return Ok(None);
        }
        let op = op.to_string();
        let mut vals = Vec::with_capacity(2);
        for &a in &args {
            if self.st.has_fvar(a) && !self.st.has_mvar(a) {
                return Ok(None);
            }
            let a = self.instantiate_mvars(a);
            if self.st.has_mvar(a) || self.st.has_fvar(a) {
                return Ok(None);
            }
            let a = self.whnf(a)?;
            let v = match self.st.get(a) {
                E::Const(z, _) if z == self.k.nat_zero => BigUint::from(0u32),
                _ => crate::or_none!(self.nat_value(a)),
            };
            vals.push(v);
        }
        let b = |me: &mut Self, v: bool| {
            let n = if v { me.k.bool_true } else { me.k.bool_false };
            me.st.cnst(n, &[])
        };
        let r = match (op.as_str(), vals.as_slice()) {
            ("succ", [a]) => a + 1u32,
            ("add", [a, x]) => a + x,
            ("sub", [a, x]) => {
                if a >= x {
                    a - x
                } else {
                    BigUint::from(0u32)
                }
            }
            ("mul", [a, x]) => a * x,
            ("div", [a, x]) => {
                if *x == BigUint::from(0u32) {
                    BigUint::from(0u32)
                } else {
                    a / x
                }
            }
            ("mod", [a, x]) => {
                if *x == BigUint::from(0u32) {
                    a.clone()
                } else {
                    a % x
                }
            }
            ("pow", [a, x]) => {
                if !self.check_exponent(x, true) {
                    return Ok(None);
                }
                a.pow(crate::or_none!(x.to_u32()))
            }
            ("gcd", [a, x]) => num_integer::Integer::gcd(a, x),
            ("beq", [a, x]) => return Ok(Some(b(self, a == x))),
            ("ble", [a, x]) => return Ok(Some(b(self, a <= x))),
            ("land", [a, x]) => a & x,
            ("lor", [a, x]) => a | x,
            ("xor", [a, x]) => a ^ x,
            ("shiftLeft", [a, x]) => a << crate::or_none!(x.to_usize()),
            ("shiftRight", [a, x]) => a >> crate::or_none!(x.to_usize()),
            _ => return Ok(None),
        };
        Ok(Some(self.mk_nat_big(r)))
    }

    pub fn whnf(&mut self, e: Expr) -> R<Expr> {
        #[cfg(feature = "meta-profile")]
        let _scope = super::profile::enter("whnf");
        match self.st.get(e) {
            E::Pi(..) | E::Lam(..) | E::Sort(_) | E::Nat(_) | E::BigNat(_) | E::Str(_) | E::BVar(_) => return Ok(e),
            E::FVar(x) => match self.fvar_let_val(x) {
                Some(v) if self.unfolds_let(x) => {
                    self.whnf_let_mvar |= self.st.has_mvar(v);
                    return self.whnf(v);
                }
                _ => return Ok(e),
            },
            E::MVar(m) => match self.assignment(m) {
                Some(v) => return self.whnf(v),
                None => return Ok(e),
            },
            _ => {}
        }
        if self.hb.timeout == Some(super::Timeout::RecDepth) {
            return Ok(e);
        }
        // `whnfImp`'s `withIncRecDepth`, counted once per call that gets past the easy cases.
        if !self.recursion_depth.try_enter(self.opts.max_rec_depth) {
            self.hb.timeout = Some(super::Timeout::RecDepth);
            return Ok(e);
        }
        let r = self.whnf_main(e);
        self.recursion_depth.current -= 1;
        r
    }
    /// Check the heartbeat budget and stack at `whnf` entry: throws a spent budget, returns `Ok(false)` at stack/cancel.
    pub(super) fn check_whnf_budget(&mut self) -> R<bool> {
        if !self.tick() {
            // `whnfImp`'s `checkSystem "whnf"` throws a spent budget; at the recursion limit the term stays unreduced
            // for the caller's next step to raise it.
            if matches!(self.hb.timeout, Some(super::Timeout::Core | super::Timeout::Synth)) {
                return Err(self.limit_error("whnf"));
            }
            return Ok(false);
        }
        Ok(true)
    }
    fn whnf_main(&mut self, e: Expr) -> R<Expr> {
        // Free variables are never reused within a declaration and their declarations never change; results for
        // terms with metavariables, or reached through a let value with metavariables, hold while no assignment
        // changes.
        // Diagnostic whnf bypasses caching under `at_matcher` since diagnostic keys omit it.
        if self.at_matcher && self.opts.diagnostics {
            if !self.check_whnf_budget()? {
                return Ok(e);
            }
            crate::units::unit(crate::units::Path::Whnf);
            let e1 = self.whnf_core(e)?;
            let reduced = e1 != e;
            return if let Some(v) = self.reduce_nat(e1)? {
                crate::units::unit(crate::units::Path::Whnf);
                Ok(v)
            } else if let Some(e2) = self.unfold_definition_core(e1, false)? {
                crate::units::unit(crate::units::Path::Whnf);
                self.whnf(e2)
            } else {
                if reduced {
                    crate::units::unit(crate::units::Path::Whnf);
                }
                Ok(e1)
            };
        }
        // Keyed by the configuration (including `at_matcher`), as Lean's `whnf` cache is; under a custom
        // unfolding predicate (when not overridden by `at_matcher`), not cached.
        // Reduction diagnostics observe when Lean would compute a whnf. Its cache
        // distinguishes the entire Meta configuration, even flags immaterial to the result.
        let diagnostics = self.opts.diagnostics;
        let bits = self.whnf_cache_bits();
        let variant = bits != 0 || self.can_unfold_custom.is_some() || diagnostics;
        let use_cache = (self.can_unfold_custom.is_none() || self.at_matcher) && if diagnostics {
            !self.st.ex.has_mvar(e) && !self.st.ex.has_fvar(e)
        } else {
            !self.st.has_mvar(e)
        };
        self.sync_reducibility();
        let diagnostic = (use_cache && diagnostics).then(|| {
            let config = crate::core::Core::meta_config_key(self) | ((!self.opts.reducible_class_field as u64) << 63);
            self.caches.diagnostic_whnf.key(&self.st, e, config)
        });
        let memo_key = e.0 as u64 | (self.transparency as u64) << 32;
        if use_cache {
            crate::units::unit(crate::units::Path::Whnf);
            #[cfg(feature = "meta-profile")]
            super::profile::count("whnf.probe");
            let cached = match diagnostic {
                Some(key) => self.caches.diagnostic_whnf.get(&key),
                None => self.caches.whnf.get(&(e, self.transparency, bits)),
            };
            if let Some(&r) = cached {
                #[cfg(feature = "meta-profile")]
                super::profile::count("whnf.hit");
                return Ok(r);
            }
        }
        if !variant && let Some((r, state)) = self.whnf_memo.get(memo_key) && state == self.state_id() {
            // A syntactically metavariable-free term reaches this memo through a let value. Its callers must
            // retain that dependency rather than putting their result in the permanent cache.
            self.whnf_let_mvar |= use_cache;
            self.infer_dep_mvar |= use_cache;
            return Ok(Expr(r));
        }
        if !self.check_whnf_budget()? {
            return Ok(e);
        }
        let outer = std::mem::replace(&mut self.whnf_let_mvar, false);
        crate::units::unit(crate::units::Path::Whnf);
        let r = self.whnf_steps(e);
        let let_mvar = self.whnf_let_mvar;
        self.whnf_let_mvar |= outer;
        self.infer_dep_mvar |= let_mvar;
        let r = r?;
        if use_cache && !let_mvar {
            if let Some(key) = diagnostic {
                self.caches.diagnostic_whnf.insert(key, r);
            } else {
                self.caches.whnf.insert((e, self.transparency, bits), r);
            }
        } else if !variant {
            self.whnf_memo.put(memo_key, (r.0, self.state_id()));
        }
        Ok(r)
    }
    /// `whnfImp`'s step: explicit-substitution WHNF closure evaluation (or step-by-step under diagnostics
    /// so intermediate unfolded terms populate and hit `diagnostic_whnf`).
    fn whnf_steps(&mut self, e: Expr) -> R<Expr> {
        let (e1, kind, tail) = if self.opts.diagnostics {
            let e1 = self.whnf_core(e)?;
            if let Some(v) = self.reduce_nat(e1)? {
                (v, super::eval::WhnfKind::Nat, false)
            } else if let Some(e2) = self.unfold_definition(e1)? {
                (e2, super::eval::WhnfKind::Unfolded(1), true)
            } else {
                (e1, super::eval::WhnfKind::Core, false)
            }
        } else {
            let (e1, kind) = self.eval_whnf_to_expr(e)?;
            (e1, kind, false)
        };
        match kind {
            super::eval::WhnfKind::Nat => {
                crate::units::unit(crate::units::Path::Whnf);
                Ok(e1)
            }
            super::eval::WhnfKind::Unfolded(n) => {
                for _ in 0..n {
                    crate::units::unit(crate::units::Path::Whnf);
                }
                if tail { self.whnf(e1) } else { Ok(e1) }
            }
            super::eval::WhnfKind::Core => {
                if e1 != e {
                    crate::units::unit(crate::units::Path::Whnf);
                }
                Ok(e1)
            }
        }
    }
    /// `whnfForall`: `e` in weak head normal form if that is a binder, `e` otherwise.
    pub fn whnf_forall(&mut self, e: Expr) -> R<Expr> {
        let w = self.whnf(e)?;
        Ok(if matches!(self.st.get(w), E::Pi(..)) { w } else { e })
    }
    pub fn whnf_r(&mut self, e: Expr) -> R<Expr> {
        self.with_transparency(T::Reducible, |m| m.whnf(e))
    }
    pub fn whnf_d(&mut self, e: Expr) -> R<Expr> {
        self.with_transparency(T::Default, |m| m.whnf(e))
    }
    pub fn whnf_i(&mut self, e: Expr) -> R<Expr> {
        self.with_transparency(T::Instances, |m| m.whnf(e))
    }

    /// The metavariable blocking reduction of `e`, if any.
    pub fn get_stuck_mvar(&mut self, e: Expr) -> R<Option<u32>> {
        match self.st.get(e) {
            E::Proj(_, _, s) => {
                let s = self.whnf(s)?;
                self.get_stuck_mvar(s)
            }
            E::MVar(m) => match self.assignment(m) {
                Some(v) => self.get_stuck_mvar(v),
                None => Ok(Some(m)),
            },
            E::App(..) => {
                let (f, args) = self.st.app_args(e);
                match self.st.get(f) {
                    E::MVar(m) => match self.assignment(m) {
                        Some(_) => {
                            let e2 = self.instantiate_mvars(e);
                            if e2 == e { Ok(None) } else { self.get_stuck_mvar(e2) }
                        }
                        None => Ok(Some(m)),
                    },
                    E::Const(c, _) => {
                        let ci = crate::or_none!(self.find(c));
                        match ci.kind {
                            Kind::Rec { k, nparams, nmotives, nminors, nindices, .. } => {
                                if k {
                                    return Ok(None);
                                }
                                let idx = (nparams + nmotives + nminors + nindices) as usize;
                                let a = *crate::or_none!(args.get(idx));
                                let a = self.whnf(a)?;
                                self.get_stuck_mvar(a)
                            }
                            Kind::Quot(k) => {
                                let idx = match k {
                                    2 => 5,
                                    3 => 4,
                                    _ => return Ok(None),
                                };
                                let a = *crate::or_none!(args.get(idx));
                                let a = self.whnf(a)?;
                                self.get_stuck_mvar(a)
                            }
                            _ => {
                                if !self.st.has_mvar(e) {
                                    return Ok(None);
                                }
                                let Some(pi) = self.info.projections.get(&c) else {
                                    // An auxiliary parent projection, made for a parent that is not a subobject.
                                    let (nparams, from_class) = crate::or_none!(self.aux_parent_projection(c));
                                    if !from_class {
                                        return Ok(None);
                                    }
                                    let major = *crate::or_none!(args.get(nparams as usize));
                                    let major = self.whnf(major)?;
                                    return self.get_stuck_mvar(major);
                                };
                                if !pi.from_class {
                                    return Ok(None);
                                }
                                if let Some(&major) = args.get(pi.nparams as usize) {
                                    let major = self.whnf(major)?;
                                    if let Some(m) = self.get_stuck_mvar(major)? {
                                        return Ok(Some(m));
                                    }
                                }
                                // Explicit arguments, as in `OfNat.ofNat Nat 2 ?m`.
                                let ft = self.infer(f)?;
                                let bis = self.binder_infos(ft, args.len())?;
                                for (i, &a) in args.iter().enumerate() {
                                    if bis.get(i).is_some_and(|b| b.is_explicit())
                                        && let Some(m) = self.get_stuck_mvar(a)?
                                    {
                                        return Ok(Some(m));
                                    }
                                }
                                Ok(None)
                            }
                        }
                    }
                    E::Proj(_, _, s) => {
                        let s = self.whnf(s)?;
                        self.get_stuck_mvar(s)
                    }
                    _ => Ok(None),
                }
            }
            _ => Ok(None),
        }
    }

    /// Lean's `getAuxParentProjectionInfo?`: for the projection `S.toP` to a parent `P` that is not a subobject of
    /// the structure `S`, the number of parameters of `S` and whether `S` and `P` are classes (`fromClass`).
    pub fn aux_parent_projection(&self, c: Name) -> Option<(u32, bool)> {
        self.info.aux_parent_projections.get(&c)
    }

    /// Binder infos of the first `n` binders of a function type.
    pub fn binder_infos(&mut self, t: Expr, n: usize) -> R<Vec<crate::expr::BI>> {
        let mut v = Vec::with_capacity(n);
        let saved = self.lctx;
        let mut xs = Vec::new();
        let mut cur = t;
        while v.len() < n {
            let start = xs.len();
            let mut body = cur;
            while v.len() < n
                && let E::Pi(_, bi, _, b) = self.st.get(body)
            {
                v.push(bi);
                let h = self.push_local_raw(Name::ANON, body, None, bi);
                xs.push(h);
                body = b;
            }
            if v.len() >= n {
                break;
            }
            let rest = self.st.instantiate_rev(body, &xs[start..]);
            let w = match self.whnf(rest) {
                Ok(w) => w,
                Err(e) => {
                    self.lctx = saved;
                    return Err(e);
                }
            };
            if !matches!(self.st.get(w), E::Pi(..)) {
                break;
            }
            cur = w;
        }
        self.lctx = saved;
        Ok(v)
    }

    /// Lean's `checkSystem` where Lean calls it on every step (`evalTactic`'s "tactic execution"): whether the core
    /// heartbeat budget and the native recursion stack allow going on, checked now rather than every so many ticks.
    pub fn check_system(&mut self) -> bool {
        self.hb.timeout != Some(super::Timeout::RecDepth) && !super::has_pending() && crate::stack::ok() && !self.over_heartbeats()
    }

    /// Check Lean's heartbeat budget and the native recursion stack periodically.
    pub fn tick(&mut self) -> bool {
        if self.hb.timeout == Some(super::Timeout::RecDepth) || super::has_pending() {
            return false;
        }
        self.caches.ticks = self.caches.ticks.wrapping_add(1);
        if self.caches.ticks & 0x3f == 0 {
            if !crate::stack::ok() {
                return false;
            }
            if self.caches.ticks & 0xff == 0 && self.over_heartbeats() {
                return false;
            }
        }
        true
    }

    /// `IO.getNumHeartbeats`: the meta layer's Lean allocations and the engine's native work units, each at its
    /// path's measured cost in allocations (`units::PATH_COST`; ideas/heartbeats.md, rules 2 and 3).
    pub fn heartbeats(&mut self) -> u64 {
        let u = crate::units::cost();
        if u > self.hb.units {
            let n = u - self.hb.units + self.hb.remainder;
            crate::lean_rt::obj::add_heartbeats(n / 1000);
            self.hb.remainder = n % 1000;
        }
        self.hb.units = u;
        crate::lean_rt::obj::heartbeats()
    }

    /// `IO.setNumHeartbeats`: replace the counter and advance the native work-unit bookmark past any work prior to
    /// the reset so unflushed units cannot leak past it.
    pub fn set_heartbeats(&mut self, n: u64) {
        crate::lean_rt::obj::set_heartbeats(n);
        self.hb.units = crate::units::cost();
        self.hb.remainder = 0;
    }

    /// Import work begins: work Lean's import does before any command runs, which leap does when a command first
    /// needs it. What it spends (the meta layer's allocations and native units) belongs
    /// to the import, not to the command (ideas/heartbeats.md, rule 5); [`Meta::import_work_end`] takes it back out.
    pub fn import_work_begin(&mut self) -> super::ImportMark {
        let beats = self.heartbeats();
        super::ImportMark { beats, remainder: self.hb.remainder, units: crate::units::by_path() }
    }

    /// Import work ends: the count returns to where it stood when it began.
    pub fn import_work_end(&mut self, mark: super::ImportMark) {
        crate::lean_rt::obj::set_heartbeats(mark.beats);
        crate::units::restore(mark.units);
        self.hb.units = crate::units::cost();
        self.hb.remainder = mark.remainder;
    }

    /// A command's budget starts (`Core.Context.initHeartbeats`, also `withCurrHeartbeats`).
    pub fn begin_heartbeats(&mut self) {
        self.hb.core_init = self.heartbeats();
        self.hb.timeout = None;
    }

    pub fn enter_task_heartbeats(&mut self) -> super::Heartbeats {
        self.heartbeats();
        std::mem::replace(&mut self.hb, super::Heartbeats { units: crate::units::cost(), ..Default::default() })
    }

    pub fn leave_task_heartbeats(&mut self, mut saved: super::Heartbeats) {
        // The task's allocations and native units belong to its counter.
        self.heartbeats();
        saved.units = crate::units::cost();
        self.hb = saved;
    }

    /// A realization begins (`Lean.Environment.realizeValue` and `Lean.Meta.realizeConst`,
    /// ideas/heartbeats.md, rule 5): save the caller's counter and budgets and give the
    /// realization its own `maxHeartbeats` origin from the current count.
    pub fn enter_realization_heartbeats(&mut self) -> super::RealizationHeartbeats {
        let beats = self.heartbeats();
        let saved = std::mem::replace(
            &mut self.hb,
            super::Heartbeats { core_init: beats, units: crate::units::cost(), remainder: 0, ..Default::default() },
        );
        super::RealizationHeartbeats { beats, saved }
    }

    /// A realization ends: restore the caller's heartbeat counter (`IO.setNumHeartbeats`) and
    /// budgets so the realization's work does not spend the caller's count.
    pub fn leave_realization_heartbeats(&mut self, mut mark: super::RealizationHeartbeats) {
        self.set_heartbeats(mark.beats);
        mark.saved.units = self.hb.units;
        self.hb = mark.saved;
    }

    /// Whether a heartbeat budget is spent, recording which.
    /// `checkMaxHeartbeats`: the core budget, which nested checks (`checkSystem` in whnf, isDefEq, …) read.
    fn over_heartbeats(&mut self) -> bool {
        if crate::lsp::is_cancelled() {
            return true;
        }
        let now = self.heartbeats();
        if self.opts.max_heartbeats != 0 && now.saturating_sub(self.hb.core_init) > self.opts.max_heartbeats.saturating_mul(1000) {
            self.hb.timeout = Some(super::Timeout::Core);
            return true;
        }
        false
    }
    /// The typeclass budget (`synthInstance.maxHeartbeats`) of a running search, which Lean checks between its steps.
    pub(crate) fn over_synth_budget(&mut self) -> bool {
        let Some(s) = self.hb.synth_init else { return false };
        if self.opts.synth_max_heartbeats != 0 && self.heartbeats().saturating_sub(s) > self.opts.synth_max_heartbeats.saturating_mul(1000) {
            self.hb.timeout = Some(super::Timeout::Synth);
            return true;
        }
        false
    }

    /// Lean's timeout when a heartbeat budget is spent, or the native recursion limit; first, a runtime exception
    /// swallowed since, raised again.
    pub fn limit_error(&self, site: &str) -> super::Ex {
        use super::{Runtime, RuntimeLimit};
        if let Some(pending) = super::take_pending() {
            return pending.raise();
        }
        Runtime::limit(match self.hb.timeout {
            Some(super::Timeout::Synth) | Some(super::Timeout::Core) => RuntimeLimit::Heartbeats,
            Some(super::Timeout::RecDepth) | None => RuntimeLimit::RecDepth,
        }, match self.hb.timeout {
            Some(super::Timeout::Synth) => super::timeout_message(
                self.opts.module_name_at_timeout.then_some("typeclass"), "synthInstance.maxHeartbeats", self.opts.synth_max_heartbeats),
            Some(super::Timeout::Core) => super::timeout_message(
                self.opts.module_name_at_timeout.then_some(site), "maxHeartbeats", self.opts.max_heartbeats),
            Some(super::Timeout::RecDepth) => super::MAX_REC_DEPTH_MESSAGE.into(),
            None => format!("{site}: maximum recursion depth reached"),
        }).raise()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Env, Store};
    use crate::expr::BI;

    fn nat_variable() -> (Meta, Expr) {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let nat = m.st.cnst(m.k.nat, &[]);
        let n = m.n("n");
        let n = m.push_local(n, nat, None, BI::Default, false);
        (m, n)
    }

    fn add(m: &mut Meta, base: Expr, offset: u64) -> Expr {
        let f = m.st.cnst(m.k.nat_add, &[]);
        let k = m.st.nat_lit(offset);
        m.st.apps(f, &[base, k])
    }

    fn mark(m: &mut Meta, key: &str, e: Expr) -> Expr {
        let name = m.n(key);
        let kv = m.st.kv(&[(name, crate::expr::KVal::Bool(true))]);
        m.st.mdata(kv, e)
    }

    // leap-elab makes closed terms in its lasting segment as it goes; Shomei promotes a declaration's terms when the declaration is kept.
    #[cfg(any())]
    #[test]
    fn diagnostic_whnf_counts_survive_persistence() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        m.opts.diagnostics = true;
        let name = m.n("testId");
        let nat = m.st.cnst(m.k.nat, &[]);
        let ty = m.st.pi(Name::ANON, BI::Default, nat, nat);
        let bound = m.st.bvar(0);
        let value = m.st.lam(Name::ANON, BI::Default, nat, bound);
        m.env.push(crate::env::Const {
            name, ty, lparams: vec![], unsafe_: false,
            kind: Kind::Def { value, hints: Hints::Abbrev, all: crate::env::Block::Alone, partial: false },
        });
        let f = m.st.cnst(name, &[]);
        let literal = m.st.nat_lit(499);
        let original = m.st.app(f, literal);
        assert_eq!(m.whnf(original).unwrap(), literal);
        let persisted = m.st.persist(original).unwrap();
        assert_eq!(original, persisted, "a closed term is made persisted");
        let reduced = m.whnf(persisted).unwrap();
        assert!(m.st.expr_equal(reduced, literal, true));
        assert_eq!(m.reduction_diagnostics.unfolded.get(&name), Some(&1));
    }

    #[test]
    fn recursor_rule_applies_fields_and_excess_arguments_with_the_current_beta_setting() {
        let (mut m, x) = nat_variable();
        let induct = m.n("Wrap");
        let ctor = m.n("Wrap.mk");
        let rec = m.n("Wrap.rec");
        let ty = m.st.prop();
        let minor = m.st.bvar(1);
        let field = m.st.bvar(0);
        let mut rhs = m.st.app(minor, field);
        for _ in 0..3 { rhs = m.st.lam(Name::ANON, BI::Default, ty, rhs); }
        m.env.push(crate::env::Const {
            name: rec, lparams: vec![], ty, unsafe_: false,
            kind: Kind::Rec { all: vec![induct], nparams: 0, nindices: 0, nmotives: 1, nminors: 1,
                rules: vec![crate::env::RecRule { ctor, nfields: 1, rhs }], k: false },
        });
        // The major premise applies a declared constructor: whnf refuses an application of a missing constant.
        m.env.push(crate::env::Const {
            name: ctor, lparams: vec![], ty, unsafe_: false,
            kind: Kind::Ctor { induct, cidx: 0, nparams: 0, nfields: 1 },
        });
        let mk = m.st.cnst(ctor, &[]);
        let major = m.st.app(mk, x);
        let branch_name = m.n("branch");
        let branch = m.st.cnst(branch_name, &[]);
        let extra = m.st.nat_lit(7);
        let rec = m.st.cnst(rec, &[]);
        let call = m.st.apps(rec, &[ty, branch, major, extra]);
        let expected = m.st.apps(branch, &[x, extra]);
        assert_eq!(m.whnf_core(call).unwrap(), expected);

        m.cfg.no_beta = true;
        let unreduced = m.st.apps(rhs, &[ty, branch, x, extra]);
        assert_eq!(m.whnf_core(call).unwrap(), unreduced);
    }

    #[test]
    fn k_like_recursor_reduction_raises_the_error_inferring_its_major_raises() {
        // Lean's `toCtorWhenK` infers the major premise's type: a major of no type fails the reduction, as it does.
        let (mut m, _) = nat_variable();
        let induct = m.n("Unit'");
        let ctor = m.n("Unit'.mk");
        let rec = m.n("Unit'.rec");
        let ty = m.st.prop();
        let minor = m.st.bvar(0);
        let inner = m.st.lam(Name::ANON, BI::Default, ty, minor);
        let rhs = m.st.lam(Name::ANON, BI::Default, ty, inner);
        m.env.push(crate::env::Const {
            name: rec, lparams: vec![], ty, unsafe_: false,
            kind: Kind::Rec { all: vec![induct], nparams: 0, nindices: 0, nmotives: 1, nminors: 1,
                rules: vec![crate::env::RecRule { ctor, nfields: 0, rhs }], k: true },
        });
        let undeclared = m.n("undeclared");
        let major = m.st.cnst(undeclared, &[]);
        let branch_name = m.n("branch");
        let branch = m.st.cnst(branch_name, &[]);
        let rec = m.st.cnst(rec, &[]);
        let call = m.st.apps(rec, &[ty, branch, major]);
        assert!(m.whnf_core(call).is_err());
    }

    #[test]
    fn smart_unfolding_reduces_only_marked_matches_and_stops_at_the_selected_alt() {
        let (mut m, x) = nat_variable();
        let bad = mark(&mut m, "sunfoldMatch", x);
        let alt = mark(&mut m, "sunfoldMatchAlt", bad);
        let matcher = m.n("test.match_1");
        m.info.matchers.insert(matcher, crate::info::MatcherInfo {
            num_params: 0, num_discrs: 1, alt_num_params: vec![0], alt_infos: vec![],
            uelim_pos: None, discr_hnames: vec![None], overlaps: vec![],
        });
        let f = m.st.cnst(matcher, &[]);
        let prefix = m.st.apps(f, &[x, x]);
        m.sync_reducibility();
        m.caches.matcher.insert((prefix, m.transparency, m.cfg.whnf_bits()), Ok((0, &[])));
        let app = m.st.app(prefix, alt);
        let wrapped = mark(&mut m, "noindex", app);
        let marked = mark(&mut m, "sunfoldMatch", wrapped);
        assert_eq!(m.smart_unfolding_reduce(marked).unwrap(), Some(bad));
        assert_eq!(m.smart_unfolding_reduce(app).unwrap(), None);
        let app = m.st.app(prefix, x);
        assert_eq!(m.smart_unfolding_reduce(app).unwrap(), Some(app));
        let marked = mark(&mut m, "sunfoldMatch", app);
        let extra = m.st.app(marked, x);
        let want = m.st.app(x, x);
        assert_eq!(m.smart_unfolding_reduce(extra).unwrap(), Some(want));
    }

    #[test]
    fn smart_unfolding_shares_inert_applications_and_visits_each_binder_occurrence() {
        let (mut m, x) = nat_variable();
        let projected = m.st.proj(m.k.nat, 0, x);
        let mut dag = mark(&mut m, "noindex", projected);
        for _ in 0..64 {
            dag = m.st.app(dag, dag);
        }
        let mut inert = FxHashSet::default();
        assert_eq!(m.smart_unfolding_visit(dag, &mut inert).unwrap(), Some((dag, true)));
        assert_eq!(inert.len(), 66);

        let ty = m.st.cnst(m.k.nat, &[]);
        let b = m.st.bvar(0);
        let name = m.n("arg");
        let lam = m.st.lam(name, BI::Default, ty, b);
        let applied = m.st.app(x, lam);
        let repeated = m.st.app(applied, applied);
        let fresh = m.lean_fresh;
        assert_eq!(m.smart_unfolding_reduce(repeated).unwrap(), Some(repeated));
        assert_eq!(m.lean_fresh - fresh, 2);
    }

    #[test]
    fn smart_unfolding_restores_context_on_failure_and_drops_unused_lets() {
        let (mut m, x) = nat_variable();
        let saved = m.lctx;
        let name = m.n("y");
        let ty = m.st.cnst(m.k.nat, &[]);
        let unused = m.st.mk(E::Let(name, ty, x, x, true));
        assert_eq!(m.smart_unfolding_reduce(unused).unwrap(), Some(x));
        let b = m.st.bvar(0);
        let used = m.st.mk(E::Let(name, ty, x, b, true));
        assert_eq!(m.smart_unfolding_reduce(used).unwrap(), Some(used));
        let bad = mark(&mut m, "sunfoldMatch", b);
        let lam = m.st.lam(name, BI::Default, ty, bad);
        let term = m.st.mk(E::Let(name, ty, x, lam, false));
        assert_eq!(m.smart_unfolding_reduce(term).unwrap(), None);
        assert_eq!(m.lctx, saved);
    }

    #[test]
    fn reduction_caches_follow_reducibility_changes_and_restores() {
        let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
        let name = m.n("redTarget");
        // `Nat`, which typing the literal needs.
        let one = m.st.lv.one();
        let sort = m.st.sort(one);
        m.add_const(crate::env::Const { name: m.k.nat, lparams: Vec::new(), ty: sort, kind: Kind::Axiom, unsafe_: false },
            crate::modules::Exported::AsIs);
        let ty = m.st.cnst(m.k.nat, &[]);
        let seven = m.st.nat_lit(7);
        m.add_const(crate::env::Const { name, lparams: Vec::new(), ty, kind: Kind::Def { value: seven, hints: Hints::Regular(1), all: crate::env::Block::Alone, partial: false }, unsafe_: false },
            crate::modules::Exported::AsIs);
        let target = m.st.cnst(name, &[]);
        // The environment's copy of the value: `add_const` persists it.
        let seven = m.find(name).and_then(|c| m.env.value(&m.st, c)).expect("the definition's value");
        let saved = m.info.red.clone();
        let at_reducible = |m: &mut Meta| {
            let t = std::mem::replace(&mut m.transparency, T::Reducible);
            let r = (m.whnf(target).unwrap(), m.is_def_eq(target, seven).unwrap());
            m.transparency = t;
            r
        };
        let (w, d) = at_reducible(&mut m);
        assert!(w == target && !d, "semireducible: whnf unfolded {}, defeq {d}", w != target);
        m.info.red.insert(name, crate::info::Red::Reducible);
        let (w, d) = at_reducible(&mut m);
        let found = m.find(name).is_some();
        let red = m.info.red(name);
        let t = std::mem::replace(&mut m.transparency, T::Reducible);
        let can = m.can_unfold_name(name);
        let unfoldable = m.unfoldable_value(name).is_some();
        m.transparency = T::Default;
        let at_default = m.whnf(target).unwrap() == seven;
        m.transparency = t;
        assert!(w == seven && d, "reducible: whnf unfolded {}, defeq {d}; found {found}, status {red:?}, can unfold {can}, unfoldable {unfoldable}, unfolds at default {at_default}", w == seven);
        m.info.red = saved;
        let (w, d) = at_reducible(&mut m);
        assert!(w == target && !d, "restored: whnf unfolded {}, defeq {d}", w != target);
    }

    #[test]
    fn nat_succ_offset_respects_u64_boundary() {
        let (mut m, n) = nat_variable();
        let succ = m.st.cnst(m.k.nat_succ, &[]);
        let near = add(&mut m, n, u64::MAX - 1);
        let last = m.st.app(succ, near);
        assert_eq!(m.is_nat_offset(last).unwrap(), Some((n, u64::MAX)));
        let overflow = m.st.app(succ, last);
        assert_eq!(m.is_nat_offset(overflow).unwrap(), None);
        assert_eq!(m.cleanup_nat_offset(overflow).unwrap(), overflow);
    }

    #[test]
    fn nested_nat_add_offset_respects_u64_boundary() {
        let (mut m, n) = nat_variable();
        let near = add(&mut m, n, u64::MAX - 1);
        let last = add(&mut m, near, 1);
        assert_eq!(m.is_nat_offset(last).unwrap(), Some((n, u64::MAX)));
        let overflow = add(&mut m, last, 1);
        assert_eq!(m.is_nat_offset(overflow).unwrap(), None);
        assert_eq!(m.cleanup_nat_offset(overflow).unwrap(), overflow);
    }

    #[test]
    fn engine_steps_are_unbounded_without_a_heartbeat_budget() {
        let (mut m, _) = nat_variable();
        m.opts.max_heartbeats = 0;
        m.opts.synth_max_heartbeats = 0;
        m.caches.ticks = u64::MAX;
        assert!(m.tick());
        assert_eq!(m.caches.ticks, 0);
        assert!(m.tick());
    }

    #[test]
    fn heartbeat_budgets_use_the_256_tick_boundary() {
        let before = crate::lean_rt::obj::heartbeats();
        for synth in [false, true] {
            let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
            m.opts.max_heartbeats = if synth { 0 } else { 1 };
            m.opts.synth_max_heartbeats = if synth { 1 } else { 0 };
            m.begin_heartbeats();
            let start = m.heartbeats();
            m.hb.synth_init = synth.then_some(start);
            crate::lean_rt::obj::add_heartbeats(1000);
            m.caches.ticks = 255;
            assert!(m.tick());
            crate::lean_rt::obj::add_heartbeats(1);
            m.caches.ticks = 447;
            for _ in 0..64 {
                assert!(m.tick());
            }
            // The core budget is read by every 256th tick; the typeclass one between search steps only.
            assert_eq!(m.tick(), synth);
            assert_eq!(m.caches.ticks, 512);
            if synth {
                assert!(m.over_synth_budget());
            }
            assert!(matches!(
                (synth, m.hb.timeout),
                (false, Some(super::super::Timeout::Core)) | (true, Some(super::super::Timeout::Synth))
            ));
        }
        crate::lean_rt::obj::set_heartbeats(before);
    }

    #[test]
    fn restored_heartbeat_counters_use_natural_subtraction() {
        let before = crate::lean_rt::obj::heartbeats();
        for synth in [false, true] {
            let mut m = Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default());
            m.opts.max_heartbeats = if synth { 0 } else { 1 };
            m.opts.synth_max_heartbeats = if synth { 1 } else { 0 };
            m.begin_heartbeats();
            let start = m.heartbeats() + 1000;
            m.hb.core_init = start;
            m.hb.synth_init = synth.then_some(start);
            // Realizations restore IO's counter; a saved context can start above the restored value.
            crate::lean_rt::obj::set_heartbeats(start - 1);
            m.caches.ticks = 255;
            assert!(m.tick());
            assert!(m.hb.timeout.is_none());
            crate::lean_rt::obj::set_heartbeats(start + 1001);
            m.caches.ticks = 511;
            assert_eq!(m.tick(), synth);
            if synth {
                assert!(m.over_synth_budget());
            }
            assert!(matches!(
                (synth, m.hb.timeout),
                (false, Some(super::super::Timeout::Core)) | (true, Some(super::super::Timeout::Synth))
            ));
        }
        crate::lean_rt::obj::set_heartbeats(before);
    }

    // leap-elab counts the store's work to follow Lean's heartbeats; Shomei's budget is its own (language/elaboration.md).
    #[cfg(any())]
    #[test]
    fn task_term_allocations_do_not_spend_the_parent_heartbeat_budget() {
        let original = crate::lean_rt::obj::heartbeats();
        let (mut m, _) = nat_variable();
        m.begin_heartbeats();
        let start = m.heartbeats();
        m.hb.synth_init = Some(start);
        let saved = m.enter_task_heartbeats();
        crate::lean_rt::obj::set_heartbeats(0);
        assert_eq!(m.hb.core_init, 0);
        assert!(m.hb.synth_init.is_none());
        for n in 0..10 {
            m.st.nat_lit(n);
        }
        assert!(m.heartbeats() > 0);
        m.leave_task_heartbeats(saved);
        crate::lean_rt::obj::set_heartbeats(start);
        assert_eq!(m.heartbeats(), start);
        assert_eq!(m.hb.core_init, start);
        assert_eq!(m.hb.synth_init, Some(start));
        crate::lean_rt::obj::set_heartbeats(original);
    }

    #[test]
    fn realization_work_does_not_spend_the_caller_heartbeat_budget() {
        let original = crate::lean_rt::obj::heartbeats();
        let (mut m, _) = nat_variable();
        m.begin_heartbeats();
        let start = m.heartbeats();
        m.hb.synth_init = Some(start);
        let mark = m.enter_realization_heartbeats();
        assert_eq!(m.hb.core_init, start);
        assert!(m.hb.synth_init.is_none());
        for n in 0..10 {
            m.st.nat_lit(n);
        }
        crate::lean_rt::obj::add_heartbeats(500);
        assert!(m.heartbeats() > start);
        m.leave_realization_heartbeats(mark);
        assert_eq!(m.heartbeats(), start);
        assert_eq!(m.hb.core_init, start);
        assert_eq!(m.hb.synth_init, Some(start));
        crate::lean_rt::obj::set_heartbeats(original);
    }

    #[test]
    fn whnf_of_a_let_tracks_its_metavariable_value_across_assignments() {
        let (mut m, _) = nat_variable();
        let nat = m.st.cnst(m.k.nat, &[]);
        let name = m.n("f");
        let ty = m.st.pi(name, BI::Default, nat, nat);
        let value = m.new_mvar(ty, super::super::MKind::Natural);
        let local = m.push_local(name, ty, Some(value), BI::Default, false);
        let arg = m.st.nat_lit(7);
        let app = m.st.app(local, arg);
        let pending = m.st.app(value, arg);
        assert!(!m.st.has_mvar(app));
        assert_eq!(m.whnf(app).unwrap(), pending);
        m.whnf_let_mvar = false;
        assert_eq!(m.whnf(app).unwrap(), pending);
        assert!(m.whnf_let_mvar);
        let body = m.st.bvar(0);
        let identity = m.st.lam(name, BI::Default, nat, body);
        let E::MVar(id) = m.st.get(value) else { unreachable!() };
        m.assign(id, identity);
        assert_eq!(m.whnf(app).unwrap(), arg);
    }

    #[test]
    fn whnf_throws_for_an_applied_unknown_constant() {
        let (mut m, x) = nat_variable();
        let name = m.n("unknown");
        let function = m.st.cnst(name, &[]);
        let application = m.st.app(function, x);

        assert_eq!(m.whnf(function).unwrap(), function);
        assert_eq!(m.unfold_definition_any(application).unwrap(), None);
        let Some(Ok(error)) = m.whnf(application).err().map(Ex::into_error) else {
            panic!("whnf should reject an application of an unknown constant");
        };
        assert!(matches!(error.deferred(), Some(Msg::Throw { lean: LeanThrow::UnknownConstant(n), .. }) if *n == name));
    }
}
