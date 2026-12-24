//! The `omega` tactic (Lean's `Elab/Tactic/Omega/Frontend.lean` and `OmegaM.lean`): the goal turned
//! into `False`, hypotheses into linear facts over atoms with proofs that the linear combinations
//! evaluate to the original terms, the core procedure of `omega.rs`, and case splits on
//! disjunctions. Each case of a split starts from the atoms before it, and a contradiction's proof is over the
//! atoms its case found.
//! As in Lean, where these proofs are `OmegaM Expr` computations, the proofs that linear combinations
//! evaluate to their terms are built only for the assumptions a contradiction uses.
use super::omega::{self, Coeffs, Constraint, Fact, Int, Just, Problem};
use super::tactic::Goals;
use super::Elab;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::level::{Level, LevelStore};
use crate::meta::{MKind, R, Transparency as T, err};
use crate::name::Name;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::sync::Arc;

/// Lean's `LinearCombo`.
#[derive(Clone, Debug)]
struct Lc {
    constant: Int,
    coeffs: Coeffs,
}

impl Lc {
    fn add(&self, o: &Lc) -> Lc {
        Lc { constant: &self.constant + &o.constant, coeffs: omega::combo(&Int::one(), &self.coeffs, &Int::one(), &o.coeffs) }
    }
    fn sub(&self, o: &Lc) -> Lc {
        Lc { constant: &self.constant - &o.constant, coeffs: omega::combo(&Int::one(), &self.coeffs, &Int::from(-1), &o.coeffs) }
    }
    fn neg(&self) -> Lc {
        Lc { constant: -&self.constant, coeffs: self.coeffs.iter().map(|a| -a).collect() }
    }
    fn smul(&self, k: &Int) -> Lc {
        Lc { constant: k * &self.constant, coeffs: self.coeffs.iter().map(|a| k * a).collect() }
    }
    /// Lean's `LinearCombo.mul`: `l₁.const * l₂ + l₂.const * l₁ - l₁.const * l₂.const`-style
    /// product, exact when one side is constant.
    fn mul(&self, o: &Lc) -> Lc {
        let a = o.smul(&self.constant);
        let b = self.smul(&o.constant);
        let c = Lc { constant: &self.constant * &o.constant, coeffs: Vec::new() };
        a.add(&b).sub(&c)
    }
}

/// A proof that a term equals a linear combination evaluated at the atoms, built when a
/// justification needs it (Lean's `OmegaM Expr` proofs of `asLinearCombo`).
#[derive(Clone)]
enum Prf {
    /// `e = lc.eval atoms` by `rfl` (`mkEvalRflProof`).
    EvalRfl(Expr, Lc),
    /// `e = (coordinate i).eval atoms` for the atom `e` at `i` (`mkCoordinateEvalAtomsEq`).
    Atom(Expr, usize),
    /// A sum (`true`) or difference of two combinations, from the proofs for the parts.
    AddSub(bool, Lc, Lc, Arc<Prf>, Arc<Prf>),
    Neg(Lc, Arc<Prf>),
    /// A product of two combinations one of which is constant.
    Mul(Lc, Lc, Arc<Prf>, Arc<Prf>),
    /// `rw.trans p` for a rewrite `rw : e = e'` and the proof for `e'`.
    Rewrite(Expr, Arc<Prf>),
}

/// An assumption `h : x = 0` (`exact`) or `h : 0 ≤ x` of the problem, with the proof for `x`'s linear
/// combination: its proof of `lc.sat atoms` is built when a justification uses it.
#[derive(Clone)]
struct Assumption {
    h: Expr,
    exact: bool,
    lc: Lc,
    prf: Arc<Prf>,
}

/// Lean's `Lean.Meta.Omega.OmegaConfig`.
#[derive(Clone, Copy)]
pub(super) struct OmegaConfig {
    pub split_disjunctions: bool,
    pub split_nat_sub: bool,
    pub split_nat_abs: bool,
    pub split_min_max: bool,
}

impl Default for OmegaConfig {
    fn default() -> Self {
        Self { split_disjunctions: true, split_nat_sub: true, split_nat_abs: true, split_min_max: true }
    }
}

/// The state of one `omega` run (Lean's `OmegaM` and `MetaProblem`).
#[derive(Clone)]
struct State {
    config: OmegaConfig,
    atoms: Vec<Expr>,
    problem: Problem,
    /// The assumptions, in the order `Just::Assumption` refers to them.
    assumptions: Vec<Assumption>,
    /// The proofs of the assumptions built so far (the cases of a split number their own assumptions from the
    /// split on, so each case has its own copy).
    built: std::cell::RefCell<rustc_hash::FxHashMap<usize, Expr>>,
    facts: Vec<Expr>,
    disjunctions: Vec<Expr>,
    processed: Vec<Expr>,
    /// Lean's `Canonicalizer` state (`CanonM`, below `OmegaM`'s state, so the cases of a split share it): the
    /// terms canonicalized so far by key, the latest first.
    canon: std::sync::Arc<std::cell::RefCell<rustc_hash::FxHashMap<u64, Vec<Expr>>>>,
}

/// `dealWithHardEquality`'s new atom `bmod_div_term m c atoms`, over the atoms so far (`atomsCoeffs`), looked up as
/// `lookup` does.
struct BmodAtoms<'a, C: Core> {
    el: &'a mut Elab<C>,
    atoms: &'a mut Vec<Expr>,
    canon: &'a std::cell::RefCell<rustc_hash::FxHashMap<u64, Vec<Expr>>>,
}

impl<C: Core> omega::Atoms for BmodAtoms<'_, C> {
    fn bmod_atom(&mut self, m: &Int, c: &Coeffs) -> usize {
        let list = self.el.list_expr(self.atoms);
        let list = self.el.oapp("Coeffs.ofList", &[list]);
        let me = self.el.omega_nat(m);
        let ce = self.el.list_int(c);
        let a = self.el.oapp("bmod_div_term", &[me, ce, list]);
        let a = self.el.omega_canon(self.canon, a).unwrap_or(a);
        match self.atoms.iter().position(|&x| x == a) {
            Some(i) => i,
            None => {
                self.atoms.push(a);
                self.atoms.len() - 1
            }
        }
    }
}

/// The displayed name of a head constant, rendered once per name and declaration.
pub(super) struct Head(std::sync::Arc<str>);

impl Head {
    fn as_str(&self) -> &str {
        &self.0
    }
}

impl std::ops::Deref for Head {
    type Target = str;
    fn deref(&self) -> &str {
        &self.0
    }
}

impl PartialEq<&str> for Head {
    fn eq(&self, other: &&str) -> bool {
        &*self.0 == *other
    }
}

impl<C: Core> Elab<C> {
    /// The library constant `s` as Lean's omega frontend resolves it under `open Lean Omega`
    /// (and `open Constraint` in the core).
    fn oname(&mut self, s: &str) -> Name {
        for pre in ["Lean.Omega.", "Lean.Omega.Constraint."] {
            let n = self.m.n(&format!("{pre}{s}"));
            if self.m.find(n).is_some() {
                return n;
            }
        }
        self.m.n(s)
    }
    fn oc(&mut self, s: &str, us: &[Level]) -> Expr {
        let n = self.oname(s);
        self.m.st().cnst(n, us)
    }
    fn oapp(&mut self, s: &str, args: &[Expr]) -> Expr {
        self.oapp_l(s, &[], args)
    }
    fn oapp_l(&mut self, s: &str, us: &[Level], args: &[Expr]) -> Expr {
        let f = self.oc(s, us);
        self.m.st().apps(f, args)
    }
    fn int_ty(&mut self) -> Expr {
        let n = self.m.n("Int");
        self.m.st().cnst(n, &[])
    }
    fn nat_ty(&mut self) -> Expr {
        let n = self.m.n("Nat");
        self.m.st().cnst(n, &[])
    }
    fn nat_raw(&mut self, n: &Int) -> Expr {
        match n.to_u64() {
            Some(k) => self.m.st().nat_lit(k),
            None => self.m.mk_nat_big(n.to_biguint().unwrap_or_default()),
        }
    }
    /// Lean's `toExpr (n : Nat)` of a natural number.
    fn omega_nat(&mut self, n: &Int) -> Expr {
        self.nat_expr(n.to_biguint().expect("a natural number"))
    }
    /// Lean's `toExpr (i : Int)`.
    fn int_expr(&mut self, i: &Int) -> Expr {
        self.int_lit_expr(i.clone())
    }
    fn list_int(&mut self, xs: &[Int]) -> Expr {
        let t = self.int_ty();
        let mut e = self.mk_const_app("List.nil", &[LevelStore::ZERO], &[t]);
        for x in xs.iter().rev() {
            let xe = self.int_expr(x);
            e = self.mk_const_app("List.cons", &[LevelStore::ZERO], &[t, xe, e]);
        }
        e
    }
    fn list_expr(&mut self, xs: &[Expr]) -> Expr {
        let t = self.int_ty();
        let mut e = self.mk_const_app("List.nil", &[LevelStore::ZERO], &[t]);
        for &x in xs.iter().rev() {
            e = self.mk_const_app("List.cons", &[LevelStore::ZERO], &[t, x, e]);
        }
        e
    }
    fn opt_int(&mut self, x: &Option<Int>) -> Expr {
        let t = self.int_ty();
        match x {
            Some(v) => {
                let ve = self.int_expr(v);
                self.mk_const_app("Option.some", &[LevelStore::ZERO], &[t, ve])
            }
            None => self.mk_const_app("Option.none", &[LevelStore::ZERO], &[t]),
        }
    }
    fn constraint_expr(&mut self, s: &Constraint) -> Expr {
        let lo = self.opt_int(&s.lo);
        let hi = self.opt_int(&s.hi);
        self.oapp("Constraint.mk", &[lo, hi])
    }
    fn lc_expr(&mut self, l: &Lc) -> Expr {
        let c = self.int_expr(&l.constant);
        let xs = self.list_int(&l.coeffs);
        self.oapp("LinearCombo.mk", &[c, xs])
    }
    /// `(Eq.refl a : a = b)` (Lean's `mkEqReflWithExpectedType`).
    fn eq_refl_hint(&mut self, a: Expr, b: Expr) -> R<Expr> {
        let t = self.m.infer(a)?;
        let u = self.m.get_level(t)?;
        let refl = self.mk_const_app("Eq.refl", &[u], &[t, a]);
        let eq = self.mk_const_app("Eq", &[u], &[t, a, b]);
        Ok(self.mk_const_app("id", &[LevelStore::ZERO], &[eq, refl]))
    }
    /// Lean's `mkDecideProof`: `of_decide_eq_true (Eq.refl true : decide p = true)`.
    pub(super) fn decide_proof(&mut self, p: Expr) -> R<Expr> {
        let dec = self.mk_const_app("Decidable", &[], &[p]);
        let Some(inst) = self.m.synth_instance(dec)? else { return err("failed to synthesize a Decidable instance") };
        let b = self.m.n("Bool");
        let bt = self.m.st().cnst(b, &[]);
        let tr = self.mk_const_app("Bool.true", &[], &[]);
        let d = self.mk_const_app("Decidable.decide", &[], &[p, inst]);
        let one = self.m.st().lv.succ(LevelStore::ZERO);
        let eq = self.mk_const_app("Eq", &[one], &[bt, d, tr]);
        let refl = self.mk_const_app("Eq.refl", &[one], &[bt, tr]);
        let h = self.mk_const_app("id", &[LevelStore::ZERO], &[eq, refl]);
        Ok(self.mk_const_app("of_decide_eq_true", &[], &[p, inst, h]))
    }
    fn eq_trans(&mut self, a: Expr, b: Expr) -> R<Expr> {
        let ta = self.m.infer(a)?;
        let tb = self.m.infer(b)?;
        let (Some((t, x, y)), Some((_, _, z))) = (self.match_eq(ta)?, self.match_eq(tb)?) else { return err("omega: equation expected") };
        let u = self.m.get_level(t)?;
        Ok(self.mk_const_app("Eq.trans", &[u], &[t, x, y, z, a, b]))
    }
    /// Lean's `mkAppM`: `c` applied to explicit `args`, implicit and instance arguments inferred.
    fn app_m(&mut self, c: Name, args: &[Expr]) -> R<Expr> {
        let Some(ci) = self.m.find(c) else { return err(format!("omega: unknown constant {}", self.m.st_ref().names.display(c))) };
        let n = ci.lparams.len();
        let us: Vec<Level> = (0..n).map(|_| self.m.new_lmvar()).collect();
        let mut f = self.m.st().cnst(c, &us);
        let mut t = self.m.infer(f)?;
        let mut insts = Vec::new();
        let mut i = 0;
        while i < args.len() {
            t = self.m.whnf(t)?;
            let E::Pi(_, bi, d, b) = self.m.st_ref().get(t) else { return err("omega: too many arguments") };
            let a = if bi == BI::Default {
                let a = args[i];
                i += 1;
                let at = self.m.infer(a)?;
                if !self.m.is_def_eq(d, at)? {
                    return err(format!("omega: argument type mismatch for {}", self.m.st_ref().names.display(c)));
                }
                a
            } else {
                let mv = self.m.new_mvar(d, MKind::Natural);
                if bi == BI::Inst {
                    insts.push(mv);
                }
                mv
            };
            f = self.m.st().app(f, a);
            t = self.m.st().instantiate1(b, a);
        }
        for mv in insts {
            let mt = self.m.infer(mv)?;
            let mt = self.m.instantiate_mvars(mt);
            let Some(v) = self.m.synth_instance(mt)? else { return err("omega: failed to synthesize an instance") };
            if !self.m.is_def_eq(mv, v)? {
                return err("omega: instance mismatch");
            }
        }
        Ok(self.m.instantiate_mvars(f))
    }
    fn app_m_s(&mut self, s: &str, args: &[Expr]) -> R<Expr> {
        let n = self.oname(s);
        self.app_m(n, args)
    }

    /// The head constant's name and the arguments.
    fn head_args(&mut self, e: Expr) -> (Head, Vec<Expr>) {
        let (f, args) = self.m.st_ref().app_args(e);
        let args = args.to_vec();
        let Some(c) = self.m.st_ref().const_name(f) else { return (Head(std::sync::Arc::from("")), args) };
        if let Some(h) = self.omega_heads.get(&c) {
            return (Head(h.clone()), args);
        }
        let h: std::sync::Arc<str> = std::sync::Arc::from(self.m.st_ref().names.display(c));
        self.omega_heads.insert(c, h.clone());
        (Head(h), args)
    }
    /// `head_args` of `e` with its annotations cleaned up (`Expr.cleanupAnnotations`), as `match_expr` takes its
    /// discriminant.
    fn match_head_args(&mut self, e: Expr) -> (Head, Vec<Expr>) {
        let mut e = e;
        loop {
            let e2 = match self.m.st_ref().get(e) {
                E::MData(_, x) => x,
                _ => self.m.consume_type_annotations(e),
            };
            if e2 == e {
                break;
            }
            e = e2;
        }
        self.head_args(e)
    }
    /// Lean's `Expr.nat?`: a raw literal or `OfNat.ofNat Nat n _`.
    fn nat_lit_val(&mut self, e: Expr) -> Option<Int> {
        match self.m.st_ref().get(e) {
            E::Nat(k) => return Some(Int::from(k)),
            E::BigNat(i) => return Some(Int::from(self.m.st_ref().ex.bignats[i as usize].clone())),
            _ => {}
        }
        let (h, a) = self.head_args(e);
        if h == "OfNat.ofNat" && a.len() == 3 { self.nat_lit_val(a[1]) } else { None }
    }
    /// Lean's `Expr.int?`.
    fn int_lit_val(&mut self, e: Expr) -> Option<Int> {
        let (h, a) = self.head_args(e);
        match (h.as_str(), a.len()) {
            ("OfNat.ofNat", 3) => self.nat_lit_val(a[1]),
            ("Neg.neg", 3) => {
                let (h2, a2) = self.head_args(a[2]);
                if h2 == "OfNat.ofNat" && a2.len() == 3 { self.nat_lit_val(a2[1]).map(|v| -v) } else { None }
            }
            ("Int.ofNat", 1) => self.nat_lit_val(a[0]),
            ("Int.negSucc", 1) => self.nat_lit_val(a[0]).map(|v| -v - Int::one()),
            _ => None,
        }
    }
    fn ground_op(&mut self, h: &str, a: &[Expr], int: bool) -> Option<Option<Int>> {
        let g = |me: &mut Self, e: Expr| if int { me.ground_int(e) } else { me.ground_nat(e) };
        Some(match (h, a.len()) {
            ("Nat.cast", 3) => self.ground_nat(a[2]),
            ("HAdd.hAdd", 6) => g(self, a[4]).zip(g(self, a[5])).map(|(x, y)| x + y),
            ("HMul.hMul", 6) => g(self, a[4]).zip(g(self, a[5])).map(|(x, y)| x * y),
            ("HSub.hSub", 6) => g(self, a[4]).zip(g(self, a[5])).map(|(x, y)| if int { x - y } else if x >= y { x - y } else { Int::zero() }),
            ("HDiv.hDiv", 6) => g(self, a[4]).zip(g(self, a[5])).map(|(x, y)| omega::ediv(&x, &y)),
            ("HPow.hPow", 6) => g(self, a[4]).zip(self.ground_nat(a[5])).and_then(|(x, y)| y.to_u32().map(|k| num_traits::pow::pow(x, k as usize))),
            _ => return None,
        })
    }
    fn ground_nat(&mut self, e: Expr) -> Option<Int> {
        let (h, a) = self.head_args(e);
        match self.ground_op(&h, &a, false) {
            Some(r) => r,
            None => self.nat_lit_val(e),
        }
    }
    fn ground_int(&mut self, e: Expr) -> Option<Int> {
        let (h, a) = self.head_args(e);
        match self.ground_op(&h, &a, true) {
            Some(r) => r,
            None => self.int_lit_val(e),
        }
    }

    /// Lean's `lookup` and `analyzeAtom`: the atom's index, and facts about a new atom.
    fn omega_atom(&mut self, st: &mut State, e: Expr) -> R<(usize, Vec<Expr>)> {
        let e = self.omega_canon(&st.canon, e)?;
        if let Some(i) = st.atoms.iter().position(|&a| a == e) {
            return Ok((i, Vec::new()));
        }
        st.atoms.push(e);
        let facts = self.atom_facts(st.config, e)?;
        Ok((st.atoms.len() - 1, facts))
    }

    /// Lean's `canon` (`Meta.Canonicalizer`, at instances transparency): an earlier term with `e`'s key that is
    /// definitionally equal to it, the latest first, or `e`, recorded under its key.
    fn omega_canon(&mut self, canon: &std::cell::RefCell<rustc_hash::FxHashMap<u64, Vec<Expr>>>, e: Expr) -> R<Expr> {
        let k = self.canon_key(e)?;
        let es = canon.borrow().get(&k).cloned().unwrap_or_default();
        for e2 in es {
            let s = self.m.save();
            if self.m.with_transparency(T::Instances, |m| m.is_def_eq(e, e2))? {
                return Ok(e2);
            }
            self.m.restore(s);
        }
        canon.borrow_mut().entry(k).or_default().insert(0, e);
        Ok(e)
    }

    /// `Canonicalizer.mkKey`: a key equal for terms equal but for universe levels, binder names and types, `let`
    /// types, projections' structures, and the arguments of an application that are implicit or proofs (by the
    /// function's `FunInfo`).
    fn canon_key(&mut self, e: Expr) -> R<u64> {
        self.canon_key_go(&mut rustc_hash::FxHashMap::default(), e)
    }

    fn canon_key_go(&mut self, cache: &mut rustc_hash::FxHashMap<Expr, u64>, e: Expr) -> R<u64> {
        let cacheable = !self.m.st_ref().ex.has_any_mvar(e);
        if cacheable && let Some(&key) = cache.get(&e) { return Ok(key) }

        use std::hash::{Hash, Hasher};
        let mix = |a: u64, b: u64| crate::lean_rt::name::mix_hash(a, b);
        fn leaf(x: impl Hash) -> u64 {
            let mut h = rustc_hash::FxHasher::default();
            x.hash(&mut h);
            h.finish()
        }
        let key = match self.m.st_ref().get(e) {
            E::Sort(..) | E::FVar(_) | E::BVar(_) | E::Nat(_) | E::BigNat(_) | E::Str(_) => leaf((0u8, e)),
            E::Const(n, _) => leaf((1u8, n)),
            E::MVar(_) => {
                let e2 = self.m.instantiate_mvars(e);
                if e2 == e { leaf((0u8, e)) } else { self.canon_key_go(cache, e2)? }
            }
            E::MData(_, a) => self.canon_key_go(cache, a)?,
            E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(e);
                if matches!(self.m.st_ref().get(f), E::MVar(_)) {
                    let e2 = self.m.instantiate_mvars(e);
                    if e2 != e {
                        return self.canon_key_go(cache, e2);
                    }
                }
                let info: Vec<(bool, bool)> = if self.m.st_ref().ex.lbr(f) > 0 {
                    Vec::new()
                } else {
                    self.m.fun_info(f, args.len())?.iter().map(|p| (p.bi == BI::Default, p.is_prop)).collect()
                };
                let mut k = self.canon_key_go(cache, f)?;
                for (i, &a) in args.iter().enumerate() {
                    match info.get(i) {
                        Some(&(explicit, prop)) if !explicit || prop => {}
                        _ => k = mix(k, self.canon_key_go(cache, a)?),
                    }
                }
                k
            }
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                let (a, b) = (self.canon_key_go(cache, t)?, self.canon_key_go(cache, b)?);
                mix(a, b)
            }
            E::Let(_, _, v, b, _) => {
                let (a, b) = (self.canon_key_go(cache, v)?, self.canon_key_go(cache, b)?);
                mix(a, b)
            }
            E::Proj(_, i, s) => {
                let k = self.canon_key_go(cache, s)?;
                mix(self.m.st_ref().ex.proj_index_hash(i), k)
            }
        };
        if cacheable { cache.insert(e, key); }
        Ok(key)
    }

    /// Lean's `analyzeAtom`: the facts a new atom brings.
    fn atom_facts(&mut self, config: OmegaConfig, e: Expr) -> R<Vec<Expr>> {
        let mut facts = Vec::new();
        let (h, a) = self.head_args(e);
        let zero = self.int_expr(&Int::zero());
        match (h.as_str(), a.len()) {
            ("Nat.cast", 3) if self.m.st_ref().const_name(a[0]).is_some_and(|c| self.m.st_ref().names.display(c) == "Int") => {
                let inner = a[2];
                facts.push(self.oapp("Int.natCast_nonneg", &[inner]));
                let (h2, a2) = self.head_args(inner);
                match (h2.as_str(), a2.len()) {
                    ("HSub.hSub", 6) if config.split_nat_sub => facts.push(self.oapp("Int.ofNat_sub_dichotomy", &[a2[4], a2[5]])),
                    ("Int.natAbs", 1) => {
                        facts.push(self.oapp("Int.le_natAbs", &[a2[0]]));
                        facts.push(self.oapp("Int.neg_le_natAbs", &[a2[0]]));
                    }
                    ("Fin.val", 2) => facts.push(self.mk_const_app("Fin.isLt", &[], &[a2[0], a2[1]])),
                    ("BitVec.toNat", 2) => facts.push(self.mk_const_app("BitVec.isLt", &[], &[a2[0], a2[1]])),
                    _ => {}
                }
                // `r := r.insert …`: each later fact goes before the ones before it.
                facts.reverse();
            }
            ("HDiv.hDiv", 6) => {
                if let Some(k) = self.nat_cast_val(a[5])
                    && !k.is_zero()
                {
                    let (x, kk) = (a[4], a[5]);
                    let it = self.int_ty();
                    let one = self.m.st().lv.succ(LevelStore::ZERO);
                    let ne = self.mk_const_app("Ne", &[one], &[it, kk, zero]);
                    let inst = self.mk_const_app("Int.instLTInt", &[], &[]);
                    let pos = self.mk_const_app("LT.lt", &[LevelStore::ZERO], &[it, inst, zero, kk]);
                    let p1 = self.decide_proof(ne)?;
                    let p2 = self.decide_proof(pos)?;
                    facts.push(self.oapp("Int.mul_ediv_self_le", &[x, kk, p1]));
                    facts.push(self.oapp("Int.lt_mul_ediv_self_add", &[x, kk, p2]));
                }
            }
            ("HMod.hMod", 6) => {
                let (x, k) = (a[4], a[5]);
                let (hk, ak) = self.head_args(k);
                if hk == "HPow.hPow" && ak.len() == 6 {
                    // `x % b ^ e` with a positive literal `b`: `0 ≤ x % b ^ e < b ^ e`.
                    let (b, exp) = (ak[4], ak[5]);
                    if self.nat_cast_val(b).is_some_and(|v| !v.is_zero()) {
                        let it = self.int_ty();
                        let inst = self.mk_const_app("Int.instLTInt", &[], &[]);
                        let b_pos = self.mk_const_app("LT.lt", &[LevelStore::ZERO], &[it, inst, zero, b]);
                        let d = self.decide_proof(b_pos)?;
                        let pow_pos = self.oapp("Lean.Omega.Int.pos_pow_of_pos", &[b, exp, d]);
                        let ne = self.oapp("Int.ne_of_gt", &[k, zero, pow_pos]);
                        facts.push(self.oapp("Int.emod_nonneg", &[x, k, ne]));
                        facts.push(self.oapp("Int.emod_lt_of_pos", &[x, k, pow_pos]));
                    }
                } else if hk == "Nat.cast" && ak.len() == 3 {
                    let k2 = ak[2];
                    let (hp, ap) = self.head_args(k2);
                    if hp == "HPow.hPow" && ap.len() == 6 {
                        // `x % ↑(b ^ e)` with a positive literal `b`.
                        let (b, exp) = (ap[4], ap[5]);
                        if self.nat_lit_val(b).is_some_and(|v| !v.is_zero()) {
                            let nt = self.mk_const_app("Nat", &[], &[]);
                            let inst = self.mk_const_app("instLTNat", &[], &[]);
                            let raw0 = self.m.st().nat_lit(0);
                            let inst0 = self.mk_const_app("instOfNatNat", &[], &[raw0]);
                            let nz = self.mk_const_app("OfNat.ofNat", &[LevelStore::ZERO], &[nt, raw0, inst0]);
                            let b_pos = self.mk_const_app("LT.lt", &[LevelStore::ZERO], &[nt, inst, nz, b]);
                            let d = self.decide_proof(b_pos)?;
                            let pow_pos = self.oapp("Nat.pow_pos", &[b, exp, d]);
                            let cast_pos = self.oapp("Int.ofNat_pos_of_pos", &[k2, pow_pos]);
                            let ne = self.oapp("Int.ne_of_gt", &[k, zero, cast_pos]);
                            facts.push(self.oapp("Int.emod_nonneg", &[x, k, ne]));
                            facts.push(self.oapp("Int.emod_lt_of_pos", &[x, k, cast_pos]));
                        }
                    } else {
                        let (hx, ax) = self.head_args(x);
                        if hx == "Nat.cast" && ax.len() == 3 {
                            // Coercions are pushed inside `%`: `(x : Int) % (y : Int)` is non-negative.
                            facts.push(self.oapp("Int.emod_ofNat_nonneg", &[ax[2], k]));
                        }
                    }
                }
            }
            ("Min.min", 4) => {
                facts.push(self.oapp("Int.min_le_left", &[a[2], a[3]]));
                facts.push(self.oapp("Int.min_le_right", &[a[2], a[3]]));
            }
            ("Max.max", 4) => {
                facts.push(self.oapp("Int.le_max_left", &[a[2], a[3]]));
                facts.push(self.oapp("Int.le_max_right", &[a[2], a[3]]));
            }
            ("ite", 5) => {
                let it = self.int_ty();
                if a[0] == it {
                    facts.push(self.oapp_l("ite_disjunction", &[LevelStore::ZERO], &a));
                }
            }
            _ => {}
        }
        Ok(facts)
    }
    /// Lean's `natCast?`: the value of `((n : Nat) : Int)` for a numeral `n`, or of an integer numeral.
    fn nat_cast_val(&mut self, k: Expr) -> Option<Int> {
        let (h, a) = self.head_args(k);
        if h == "Nat.cast" && a.len() == 3 { self.nat_lit_val(a[2]) } else { self.int_lit_val(k).filter(|v| !v.is_negative()) }
    }

    /// `e = coordinate i` evaluated at the atoms.
    fn atom_lc(&mut self, st: &mut State, e: Expr) -> R<(Lc, Prf, Vec<Expr>)> {
        let (i, facts) = self.omega_atom(st, e)?;
        let mut coeffs = vec![Int::zero(); i + 1];
        coeffs[i] = Int::one();
        Ok((Lc { constant: Int::zero(), coeffs }, Prf::Atom(e, i), facts))
    }

    /// The proof a `Prf` describes.
    fn prf_term(&mut self, p: &Prf, atoms: Expr, atom_list: &[Expr]) -> R<Expr> {
        match p {
            Prf::EvalRfl(e, lc) => {
                let le = self.lc_expr(lc);
                let ev = self.oapp("LinearCombo.eval", &[le, atoms]);
                self.eq_refl_hint(*e, ev)
            }
            // `mkCoordinateEvalAtomsEq`.
            Prf::Atom(_, i) if *i < 10 => {
                let tail = self.list_expr(&atom_list[i + 1..]);
                let mut args = atom_list[..=*i].to_vec();
                args.push(tail);
                let ev = self.oapp(&format!("LinearCombo.coordinate_eval_{i}"), &args);
                self.mk_eq_symm(ev)
            }
            Prf::Atom(e, i) => {
                let ie = self.omega_nat(&Int::from(*i));
                let get = self.oapp("Coeffs.get", &[atoms, ie]);
                let h1 = self.eq_refl_hint(*e, get)?;
                let ce = self.oapp("LinearCombo.coordinate_eval", &[ie, atoms]);
                let h2 = self.mk_eq_symm(ce)?;
                self.eq_trans(h1, h2)
            }
            Prf::AddSub(add, l1, l2, p1, p2) => {
                let (p1, p2) = (self.prf_term(p1, atoms, atom_list)?, self.prf_term(p2, atoms, atom_list)?);
                let (le1, le2) = (self.lc_expr(l1), self.lc_expr(l2));
                let ev = self.oapp(if *add { "LinearCombo.add_eval" } else { "LinearCombo.sub_eval" }, &[le1, le2, atoms]);
                let c = self.app_m_s(if *add { "Int.add_congr" } else { "Int.sub_congr" }, &[p1, p2])?;
                let s = self.mk_eq_symm(ev)?;
                self.eq_trans(c, s)
            }
            Prf::Neg(l, p) => {
                let p = self.prf_term(p, atoms, atom_list)?;
                let le = self.lc_expr(l);
                let ev = self.oapp("LinearCombo.neg_eval", &[le, atoms]);
                let c = self.app_m_s("Int.neg_congr", &[p])?;
                let s = self.mk_eq_symm(ev)?;
                self.eq_trans(c, s)
            }
            Prf::Mul(l1, l2, p1, p2) => {
                let (p1, p2) = (self.prf_term(p1, atoms, atom_list)?, self.prf_term(p2, atoms, atom_list)?);
                let (c1, c2) = (self.list_int(&l1.coeffs), self.list_int(&l2.coeffs));
                let z1 = self.oapp("Coeffs.isZero", &[c1]);
                let z2 = self.oapp("Coeffs.isZero", &[c2]);
                let or = self.mk_const_app("Or", &[], &[z1, z2]);
                let hdec = self.decide_proof(or)?;
                let (le1, le2) = (self.lc_expr(l1), self.lc_expr(l2));
                let ev = self.oapp("LinearCombo.mul_eval", &[le1, le2, atoms, hdec]);
                let c = self.app_m_s("Int.mul_congr", &[p1, p2])?;
                let s = self.mk_eq_symm(ev)?;
                self.eq_trans(c, s)
            }
            Prf::Rewrite(rw, p) => {
                let p = self.prf_term(p, atoms, atom_list)?;
                self.eq_trans(*rw, p)
            }
        }
    }

    /// The proof of `lc.sat atoms` for an assumption (Lean's `addEquality_sat`/`addInequality_sat` step).
    fn assumption_term(&mut self, a: &Assumption, atoms: Expr, atom_list: &[Expr]) -> R<Expr> {
        let prf = self.prf_term(&a.prf, atoms, atom_list)?;
        let p = if a.exact {
            let s = self.mk_eq_symm(prf)?;
            self.eq_trans(s, a.h)?
        } else {
            self.app_m_s("le_of_le_of_eq", &[a.h, prf])?
        };
        let (ce, xe) = (self.int_expr(&a.lc.constant), self.list_int(&a.lc.coeffs));
        Ok(self.oapp(if a.exact { "addEquality_sat" } else { "addInequality_sat" }, &[ce, xe, atoms, p]))
    }

    /// Lean's `asLinearCombo`: a linear combination of the atoms equal to `e : Int`, the proof of
    /// `e = lc.eval atoms`, and new facts.
    fn as_lc(&mut self, st: &mut State, e: Expr, depth: u32) -> R<(Lc, Prf, Vec<Expr>)> {
        if depth > 200 {
            return err("omega: term too deep");
        }
        if let Some(i) = self.ground_int(e) {
            let lc = Lc { constant: i, coeffs: Vec::new() };
            return Ok((lc.clone(), Prf::EvalRfl(e, lc), Vec::new()));
        }
        if let E::FVar(x) = self.m.st_ref().get(e) {
            if let Some(v) = self.fvar_value(x) {
                let rw = self.eq_refl_hint(e, v)?;
                return self.lc_rewrite(st, rw, depth);
            }
            return self.atom_lc(st, e);
        }
        let (h, a) = self.head_args(e);
        match (h.as_str(), a.len()) {
            ("HAdd.hAdd", 6) | ("HSub.hSub", 6) => {
                let (l1, p1, f1) = self.as_lc(st, a[4], depth + 1)?;
                let (l2, p2, f2) = self.as_lc(st, a[5], depth + 1)?;
                let add = h == "HAdd.hAdd";
                let l = if add { l1.add(&l2) } else { l1.sub(&l2) };
                let mut f = f1;
                f.extend(f2);
                Ok((l, Prf::AddSub(add, l1, l2, Arc::new(p1), Arc::new(p2)), f))
            }
            ("Neg.neg", 3) => {
                let (l, p, f) = self.as_lc(st, a[2], depth + 1)?;
                Ok((l.neg(), Prf::Neg(l, Arc::new(p)), f))
            }
            ("HMul.hMul", 6) => {
                let saved = st.clone();
                let s0 = self.m.save();
                let (l1, p1, f1) = self.as_lc(st, a[4], depth + 1)?;
                let (l2, p2, f2) = self.as_lc(st, a[5], depth + 1)?;
                if omega::is_zero(&l1.coeffs) || omega::is_zero(&l2.coeffs) {
                    let mut f = f1;
                    f.extend(f2);
                    Ok((l1.mul(&l2), Prf::Mul(l1, l2, Arc::new(p1), Arc::new(p2)), f))
                } else {
                    *st = saved;
                    self.m.restore(s0);
                    self.atom_lc(st, e)
                }
            }
            ("HMod.hMod", 6) => match self.ground_nat(a[5]) {
                Some(k) => {
                    let ke = self.int_expr(&k);
                    let rw = self.oapp("Int.emod_def", &[a[4], ke]);
                    self.lc_rewrite(st, rw, depth)
                }
                None => self.atom_lc(st, e),
            },
            ("HDiv.hDiv", 6) => match self.ground_int(a[5]) {
                Some(i) if i.is_zero() => {
                    let rw = self.oapp("Int.ediv_zero", &[a[4]]);
                    self.lc_rewrite(st, rw, depth)
                }
                Some(i) if i.is_negative() => {
                    let ni = self.int_expr(&-i);
                    let rw = self.oapp("Int.ediv_neg", &[a[4], ni]);
                    self.lc_rewrite(st, rw, depth)
                }
                // A positive divisor as a literal (`toExpr i`), so that the atom's facts bound it.
                Some(i) => {
                    let k = self.int_expr(&i);
                    let (f, args) = self.m.st_ref().app_args(e);
                    let mut args = args.to_vec();
                    args[5] = k;
                    let e2 = self.m.st().apps(f, &args);
                    self.atom_lc(st, e2)
                }
                None => self.atom_lc(st, e),
            },
            ("Min.min", 4) if st.config.split_min_max => {
                let rw = self.oapp("Int.min_def", &[a[2], a[3]]);
                self.lc_rewrite(st, rw, depth)
            }
            ("Max.max", 4) if st.config.split_min_max => {
                let rw = self.oapp("Int.max_def", &[a[2], a[3]]);
                self.lc_rewrite(st, rw, depth)
            }
            ("Nat.cast", 3) if self.m.st_ref().const_name(a[0]).is_some_and(|c| self.m.st_ref().names.display(c) == "Int") => {
                self.nat_cast_lc(st, e, a[1], a[2], depth)
            }
            ("Int.negSucc", 1) => {
                let rw = self.oapp("Int.negSucc_eq", &[a[0]]);
                self.lc_rewrite(st, rw, depth)
            }
            ("HPow.hPow", 6) => match self.succ_of(a[5]) {
                Some(k) if self.ground_int(a[4]).is_some() => {
                    let rw = self.oapp("Int.pow_succ", &[a[4], k]);
                    self.lc_rewrite(st, rw, depth)
                }
                _ => self.atom_lc(st, e),
            },
            ("Prod.fst", 3) | ("Prod.snd", 3) => {
                let (hp, ap) = self.head_args(a[2]);
                let E::Const(_, us) = self.m.st_ref().get(self.m.st_ref().app_fn(a[2])) else { return self.atom_lc(st, e) };
                if hp != "Prod.mk" || ap.len() != 4 {
                    return self.atom_lc(st, e);
                }
                let us = self.m.st_ref().lv.list_get(us).to_vec();
                let lemma = if h == "Prod.fst" { "Prod.fst_mk" } else { "Prod.snd_mk" };
                let rw = self.oapp_l(lemma, &us, &[ap[0], ap[2], ap[1], ap[3]]);
                self.lc_rewrite(st, rw, depth)
            }
            _ => self.atom_lc(st, e),
        }
    }

    /// Lean's `FVarId.getValue?`: the value of a `let` variable, not of a nondependent one (`have`).
    fn fvar_value(&self, x: u32) -> Option<Expr> {
        self.m.fdecl(x).visible_value()
    }

    /// Lean's `succ?`: `n` of `n.succ` or `n + 1`.
    fn succ_of(&mut self, e: Expr) -> Option<Expr> {
        let (h, a) = self.head_args(e);
        match (h.as_str(), a.len()) {
            ("Nat.succ", 1) => Some(a[0]),
            ("HAdd.hAdd", 6) if self.nat_lit_val(a[5]).is_some_and(|v| v == Int::from(1)) => Some(a[4]),
            _ => None,
        }
    }

    /// Rewrite by `rw : e = e'` and continue with `e'`.
    fn lc_rewrite(&mut self, st: &mut State, rw: Expr, depth: u32) -> R<(Lc, Prf, Vec<Expr>)> {
        let t = self.m.infer(rw)?;
        let Some((_, _, rhs)) = self.match_eq(t)? else { return err("omega: invalid rewrite rule") };
        let (lc, p, f) = self.as_lc(st, rhs, depth + 1)?;
        Ok((lc, Prf::Rewrite(rw, Arc::new(p)), f))
    }

    /// `handleNatCast`: push the cast through `+`, `*`, `/`, `%`, numerals, and others.
    fn nat_cast_lc(&mut self, st: &mut State, e: Expr, i: Expr, n: Expr, depth: u32) -> R<(Lc, Prf, Vec<Expr>)> {
        if let E::FVar(x) = self.m.st_ref().get(n) {
            if let Some(v) = self.fvar_value(x) {
                let it = self.int_ty();
                let c = self.mk_const_app("Nat.cast", &[LevelStore::ZERO], &[it, i, v]);
                let rw = self.eq_refl_hint(e, c)?;
                return self.lc_rewrite(st, rw, depth);
            }
            return self.atom_lc(st, e);
        }
        let (h, a) = self.head_args(n);
        let rw = match (h.as_str(), a.len()) {
            ("Nat.succ", 1) => self.oapp("Int.natCast_succ", &[a[0]]),
            ("HAdd.hAdd", 6) => self.oapp("Int.natCast_add", &[a[4], a[5]]),
            ("HMul.hMul", 6) => {
                let rw = self.oapp("Int.natCast_mul", &[a[4], a[5]]);
                let (lc, p, mut f) = self.lc_rewrite(st, rw, depth)?;
                // `r.insert …`: the product's fact goes first.
                let nonneg = self.oapp("Int.ofNat_mul_nonneg", &[a[4], a[5]]);
                if !f.contains(&nonneg) {
                    f.insert(0, nonneg);
                }
                return Ok((lc, p, f));
            }
            ("HDiv.hDiv", 6) => self.oapp("Int.natCast_ediv", &[a[4], a[5]]),
            ("OfNat.ofNat", 3) => self.oapp("Int.natCast_ofNat", &[a[1]]),
            ("HMod.hMod", 6) => self.oapp("Int.natCast_emod", &[a[4], a[5]]),
            ("HSub.hSub", 6) => {
                let (h2, a2) = self.head_args(a[4]);
                if h2 == "HSub.hSub" && a2.len() == 6 {
                    self.oapp("Int.ofNat_sub_sub", &[a2[4], a2[5], a[5]])
                } else {
                    return self.atom_lc(st, e);
                }
            }
            ("HPow.hPow", 6) if self.ground_nat(a[4]).is_some() => self.oapp("Int.ofNat_pow", &[a[4], a[5]]),
            ("Min.min", 4) => self.oapp("Int.ofNat_min", &[a[2], a[3]]),
            ("Max.max", 4) => self.oapp("Int.ofNat_max", &[a[2], a[3]]),
            ("Int.toNat", 1) => self.oapp("Int.toNat_eq_max", &[a[0]]),
            ("Int.natAbs", 1) if st.config.split_nat_abs => self.oapp("Int.ofNat_natAbs", &[a[0]]),
            ("Fin.val", 2) => {
                // Lean's `handleFinVal`.
                let (fin, x) = (a[0], a[1]);
                if let E::FVar(fx) = self.m.st_ref().get(x) {
                    let Some(v) = self.fvar_value(fx) else { return self.atom_lc(st, e) };
                    let it = self.int_ty();
                    let fv = self.mk_const_app("Fin.val", &[], &[fin, v]);
                    let c = self.mk_const_app("Nat.cast", &[LevelStore::ZERO], &[it, i, fv]);
                    let rw = self.eq_refl_hint(e, c)?;
                    return self.lc_rewrite(st, rw, depth);
                }
                let m = self.nat_lit_val(fin);
                let (xh, xa) = self.head_args(x);
                match (xh.as_str(), xa.len()) {
                    ("HAdd.hAdd", 6) => self.oapp("Fin.ofNat_val_add", &[fin, xa[4], xa[5]]),
                    ("HMul.hMul", 6) => self.oapp("Fin.ofNat_val_mul", &[fin, xa[4], xa[5]]),
                    ("HSub.hSub", 6) if m.is_some() => self.oapp("Fin.ofNat_val_sub", &[fin, xa[4], xa[5]]),
                    ("OfNat.ofNat", 3) => match (m, matches!(self.m.st_ref().get(xa[1]), E::Nat(_) | E::BigNat(_)).then(|| self.nat_lit_val(xa[1])).flatten()) {
                        (Some(m), Some(y)) if !m.is_zero() => {
                            let r = &y % &m;
                            let m1 = self.omega_nat(&(&m - Int::one()));
                            let (yl, rl) = (self.omega_nat(&y), self.nat_raw(&r));
                            let re = self.omega_nat(&r);
                            let rfl = self.mk_eq_refl(re)?;
                            self.oapp("Fin.ofNat_val_natCast", &[m1, yl, rl, rfl])
                        }
                        _ => return self.atom_lc(st, e),
                    },
                    _ => return self.atom_lc(st, e),
                }
            }
            ("HShiftLeft.hShiftLeft", 6) => self.oapp("Int.ofNat_shiftLeft_eq", &[a[4], a[5]]),
            ("HShiftRight.hShiftRight", 6) => self.oapp("Int.ofNat_shiftRight_eq_div_pow", &[a[4], a[5]]),
            // `Prod.fst`/`Prod.snd` of a pair `Prod.mk.{0, v}`/`Prod.mk.{u, 0}` (the projected component's universe zero).
            ("Prod.fst", 3) | ("Prod.snd", 3) => {
                let fst = h == "Prod.fst";
                let (ph, pa) = self.head_args(a[2]);
                let lv = match self.m.st_ref().get(self.m.st_ref().app_fn(a[2])) {
                    E::Const(_, us) => self.m.st_ref().lv.list_get(us).to_vec(),
                    _ => Vec::new(),
                };
                let zero = crate::level::LevelStore::ZERO;
                if ph != "Prod.mk" || pa.len() != 4 || lv.len() != 2 || lv[if fst { 0 } else { 1 }] != zero {
                    return self.atom_lc(st, e);
                }
                if fst {
                    self.oapp_l("Int.ofNat_fst_mk", &[lv[1]], &[a[1], pa[2], pa[3]])
                } else {
                    self.oapp_l("Int.ofNat_snd_mk", &[lv[0]], &[a[0], pa[2], pa[3]])
                }
            }
            _ => return self.atom_lc(st, e),
        };
        self.lc_rewrite(st, rw, depth)
    }

    /// `addIntEquality`/`addIntInequality`: `h : x = 0` (or `0 ≤ y`).
    fn omega_add_int(&mut self, st: &mut State, h: Expr, x: Expr, exact: bool) -> R<()> {
        let (lc, prf, facts) = self.as_lc(st, x, 0)?;
        if self.trace_omega {
            eprintln!("omega add {}: {:?} atoms {}", if exact { "=" } else { "≥" }, lc, st.atoms.len());
        }
        // `newFacts ++ p.facts`: the new facts first, in their order.
        let new: Vec<Expr> = facts.into_iter().filter(|f| !st.processed.contains(f)).collect();
        st.facts.splice(0..0, new);
        let i = st.assumptions.len();
        st.assumptions.push(Assumption { h, exact, lc: lc.clone(), prf: Arc::new(prf) });
        st.problem.add_assumption(&lc.constant, lc.coeffs, exact, i);
        self.omega_solve(st);
        Ok(())
    }

    fn omega_solve(&mut self, st: &mut State) {
        let mut ba = BmodAtoms { el: self, atoms: &mut st.atoms, canon: &st.canon };
        st.problem.solve_equalities(&mut ba);
    }

    fn classical(&mut self, p: Expr) -> Expr {
        self.mk_const_app("Classical.propDecidable", &[], &[p])
    }

    /// Lean's `pushNot`.
    fn push_not(&mut self, h: Expr, p: Expr) -> R<Option<Expr>> {
        let p = self.m.whnf_r(p)?;
        if let E::Pi(_, _, t, b) = self.m.st_ref().get(p) {
            if self.m.is_prop(t)? && self.m.st_ref().ex.lbr(b) == 0 && self.m.is_prop(b)? {
                let d = self.classical(t);
                return Ok(Some(self.oapp_l("Decidable.and_not_of_not_imp", &[], &[t, b, d, h])));
            }
            return Ok(None);
        }
        let (hd, a) = self.match_head_args(p);
        let ty_name = |me: &mut Self, t: Expr| me.match_head_args(t).0;
        Ok(match (hd.as_str(), a.len()) {
            ("LT.lt", 4) => match ty_name(self, a[0]).as_str() {
                "Nat" => Some(self.oapp_l("Nat.le_of_not_lt", &[], &[a[2], a[3], h])),
                "Int" => Some(self.oapp("Int.le_of_not_lt", &[a[2], a[3], h])),
                "Fin" => self.fin_n(a[0]).map(|n| self.oapp("Fin.le_of_not_lt", &[n, a[2], a[3], h])),
                _ => None,
            },
            ("LE.le", 4) => match ty_name(self, a[0]).as_str() {
                "Nat" => Some(self.oapp_l("Nat.lt_of_not_le", &[], &[a[2], a[3], h])),
                "Int" => Some(self.oapp("Int.lt_of_not_le", &[a[2], a[3], h])),
                "Fin" => self.fin_n(a[0]).map(|n| self.oapp("Fin.lt_of_not_le", &[n, a[2], a[3], h])),
                _ => None,
            },
            ("Eq", 3) => match ty_name(self, a[0]).as_str() {
                "Nat" => Some(self.oapp_l("Nat.lt_or_gt_of_ne", &[], &[a[1], a[2], h])),
                "Int" => Some(self.oapp("Int.lt_or_gt_of_ne", &[a[1], a[2], h])),
                "Fin" => self.fin_n(a[0]).map(|n| self.oapp("Fin.lt_or_gt_of_ne", &[n, a[1], a[2], h])),
                _ => None,
            },
            ("Dvd.dvd", 4) => match ty_name(self, a[0]).as_str() {
                "Nat" => Some(self.oapp_l("Nat.emod_pos_of_not_dvd", &[], &[a[2], a[3], h])),
                "Int" => Some(self.oapp("Int.emod_pos_of_not_dvd", &[a[2], a[3], h])),
                _ => None,
            },
            ("Prod.Lex", 6) => {
                let theorem = self.oname("Prod.of_not_lex");
                Some(self.app_m(theorem, &[h])?)
            }
            ("Not", 1) => {
                let d = self.classical(a[0]);
                Some(self.oapp_l("Decidable.of_not_not", &[], &[a[0], d, h]))
            }
            ("And", 2) => {
                let (d1, d2) = (self.classical(a[0]), self.classical(a[1]));
                Some(self.oapp_l("Decidable.or_not_not_of_not_and", &[], &[a[0], a[1], d1, d2, h]))
            }
            ("Or", 2) => Some(self.oapp_l("and_not_not_of_not_or", &[], &[a[0], a[1], h])),
            ("Iff", 2) => {
                let (d1, d2) = (self.classical(a[0]), self.classical(a[1]));
                Some(self.oapp_l("Decidable.and_not_or_not_and_of_not_iff", &[], &[a[0], a[1], d1, d2, h]))
            }
            _ => None,
        })
    }

    /// `n` of the type `Fin n`.
    fn fin_n(&mut self, t: Expr) -> Option<Expr> {
        let (h, a) = self.match_head_args(t);
        (h == "Fin" && a.len() == 1).then(|| a[0])
    }

    /// Lean's `addFact`: the number of facts added.
    fn omega_add_fact(&mut self, st: &mut State, h: Expr, depth: u32) -> R<usize> {
        if !st.problem.possible() || depth > 64 {
            return Ok(0);
        }
        let t = self.m.infer(h)?;
        let t = self.m.whnf_r(t)?;
        let t = self.m.instantiate_mvars(t);
        // Lean's `match_expr` sees through annotations (`no_index` in instantiated statements) at every subterm, and
        // atoms are compared up to defeq: the fact is read without them.
        let t = self.m.st().strip_mdata(t);
        if self.trace_omega {
            eprintln!("omega fact: {}", self.show(t));
        }
        if let E::Pi(_, _, x, y) = self.m.st_ref().get(t) {
            if self.m.st_ref().ex.lbr(y) == 0 && self.m.is_prop(x)? && self.m.is_prop(y)? {
                let d = self.classical(x);
                let h2 = self.oapp_l("Decidable.not_or_of_imp", &[], &[x, y, d, h]);
                return self.omega_add_fact(st, h2, depth + 1);
            }
            return Ok(0);
        }
        let (hd, a) = self.match_head_args(t);
        let ty = |me: &mut Self, e: Expr| me.match_head_args(e).0;
        let next = match (hd.as_str(), a.len()) {
            ("Eq", 3) => match ty(self, a[0]).as_str() {
                "Int" => {
                    if self.int_lit_val(a[2]).is_some_and(|v| v.is_zero()) {
                        self.omega_add_int(st, h, a[1], true)?;
                        return Ok(1);
                    }
                    self.oapp("Int.sub_eq_zero_of_eq", &[a[1], a[2], h])
                }
                "Nat" => self.oapp("Int.ofNat_congr", &[a[1], a[2], h]),
                "Fin" => match self.fin_n(a[0]) {
                    Some(n) => self.oapp("Fin.val_congr", &[n, a[1], a[2], h]),
                    None => return Ok(0),
                },
                _ => return Ok(0),
            },
            ("LE.le", 4) => match ty(self, a[0]).as_str() {
                "Int" => {
                    if self.int_lit_val(a[2]).is_some_and(|v| v.is_zero()) {
                        self.omega_add_int(st, h, a[3], false)?;
                        return Ok(1);
                    }
                    self.oapp("Int.sub_nonneg_of_le", &[a[3], a[2], h])
                }
                "Nat" => self.oapp("Int.ofNat_le_of_le", &[a[2], a[3], h]),
                "Fin" => match self.fin_n(a[0]) {
                    Some(n) => self.oapp("Fin.val_le_of_le", &[n, a[2], a[3], h]),
                    None => return Ok(0),
                },
                _ => return Ok(0),
            },
            ("LT.lt", 4) => match ty(self, a[0]).as_str() {
                "Int" => self.oapp("Int.add_one_le_of_lt", &[a[2], a[3], h]),
                "Nat" => self.oapp("Int.ofNat_lt_of_lt", &[a[2], a[3], h]),
                "Fin" => match self.fin_n(a[0]) {
                    Some(n) => self.oapp("Fin.val_add_one_le_of_lt", &[n, a[2], a[3], h]),
                    None => return Ok(0),
                },
                _ => return Ok(0),
            },
            ("GT.gt", 4) => match ty(self, a[0]).as_str() {
                "Int" => self.oapp("Int.lt_of_gt", &[a[2], a[3], h]),
                "Nat" => self.oapp_l("Nat.lt_of_gt", &[], &[a[2], a[3], h]),
                "Fin" => match self.fin_n(a[0]) {
                    Some(n) => self.oapp("Fin.val_add_one_le_of_gt", &[n, a[2], a[3], h]),
                    None => return Ok(0),
                },
                _ => return Ok(0),
            },
            ("GE.ge", 4) => match ty(self, a[0]).as_str() {
                "Int" => self.oapp("Int.le_of_ge", &[a[2], a[3], h]),
                "Nat" => self.oapp_l("Nat.le_of_ge", &[], &[a[2], a[3], h]),
                "Fin" => match self.fin_n(a[0]) {
                    Some(n) => self.oapp("Fin.val_le_of_ge", &[n, a[2], a[3], h]),
                    None => return Ok(0),
                },
                _ => return Ok(0),
            },
            ("Ne", 3) => match ty(self, a[0]).as_str() {
                "Int" => self.oapp("Int.lt_or_gt_of_ne", &[a[1], a[2], h]),
                "Nat" => self.oapp_l("Nat.lt_or_gt_of_ne", &[], &[a[1], a[2], h]),
                _ => return Ok(0),
            },
            ("Dvd.dvd", 4) => match ty(self, a[0]).as_str() {
                "Int" => self.oapp("Int.emod_eq_zero_of_dvd", &[a[2], a[3], h]),
                "Nat" => self.oapp_l("Nat.mod_eq_zero_of_dvd", &[], &[a[2], a[3], h]),
                _ => return Ok(0),
            },
            ("Not", 1) => match self.push_not(h, a[0])? {
                Some(h2) => h2,
                None => return Ok(0),
            },
            ("Prod.Lex", 6) => {
                let theorem = self.oname("Prod.of_lex");
                self.app_m(theorem, &[h])?
            }
            ("And", 2) => {
                let l = self.mk_const_app("And.left", &[], &[a[0], a[1], h]);
                let r = self.mk_const_app("And.right", &[], &[a[0], a[1], h]);
                let n1 = self.omega_add_fact(st, l, depth + 1)?;
                let n2 = self.omega_add_fact(st, r, depth + 1)?;
                return Ok(n1 + n2);
            }
            ("Exists", 2) => {
                let u = self.m.get_level(a[0])?;
                self.mk_const_app("Exists.choose_spec", &[u], &[a[0], a[1], h])
            }
            ("Subtype", 2) => {
                let u = self.m.get_level(a[0])?;
                self.mk_const_app("Subtype.property", &[u], &[a[0], a[1], h])
            }
            ("Iff", 2) => {
                let d = self.classical(a[1]);
                self.oapp_l("Decidable.and_or_not_and_not_of_iff", &[], &[a[0], a[1], d, h])
            }
            ("Or", 2) if st.config.split_disjunctions => {
                // `List.insert`: a new disjunction goes first.
                if !st.disjunctions.contains(&h) {
                    st.disjunctions.insert(0, h);
                }
                return Ok(1);
            }
            _ => return Ok(0),
        };
        self.omega_add_fact(st, next, depth + 1)
    }

    /// Lean's `processFacts`.
    fn omega_process(&mut self, st: &mut State) -> R<usize> {
        let mut n = 0;
        while let Some(h) = (!st.facts.is_empty()).then(|| st.facts.remove(0)) {
            if st.processed.contains(&h) {
                continue;
            }
            st.processed.push(h);
            n += self.omega_add_fact(st, h, 0)?;
        }
        Ok(n)
    }

    /// The proof of `s.sat' x atoms` a fact's justification makes.
    fn just_proof(&mut self, st: &State, f: &Arc<Fact>, atoms: Expr) -> R<Expr> {
        Ok(match &f.just {
            Just::Assumption(i) => {
                if let Some(&p) = st.built.borrow().get(i) {
                    return Ok(p);
                }
                let p = self.assumption_term(&st.assumptions[*i], atoms, &st.atoms)?;
                st.built.borrow_mut().insert(*i, p);
                p
            }
            Just::Tidy(g) => {
                let p = self.just_proof(st, g, atoms)?;
                let (s, x) = (self.constraint_expr(&g.constraint), self.list_int(&g.coeffs));
                self.oapp("tidy_sat", &[s, x, atoms, p])
            }
            Just::Combine(g, k) => {
                let (pg, pk) = (self.just_proof(st, g, atoms)?, self.just_proof(st, k, atoms)?);
                let (s, t, x) = (self.constraint_expr(&g.constraint), self.constraint_expr(&k.constraint), self.list_int(&g.coeffs));
                self.oapp("Constraint.combine_sat'", &[s, t, x, atoms, pg, pk])
            }
            Just::Combo(a, g, b, k) => {
                let (pg, pk) = (self.just_proof(st, g, atoms)?, self.just_proof(st, k, atoms)?);
                let (s, t) = (self.constraint_expr(&g.constraint), self.constraint_expr(&k.constraint));
                let (ae, be) = (self.int_expr(a), self.int_expr(b));
                let (x, y) = (self.list_int(&g.coeffs), self.list_int(&k.coeffs));
                self.oapp("combo_sat'", &[s, t, ae, x, be, y, atoms, pg, pk])
            }
            Just::Bmod(m, r, i, g) => {
                let w = self.just_proof(st, g, atoms)?;
                let (me, re) = (self.omega_nat(m), self.int_expr(r));
                let ie = self.omega_nat(&Int::from(*i));
                let x = self.list_int(&g.coeffs);
                let nat = self.nat_ty();
                let len = self.oapp("Coeffs.length", &[x]);
                let inst = self.mk_const_app("instLENat", &[], &[]);
                let le = self.mk_const_app("LE.le", &[LevelStore::ZERO], &[nat, inst, len, ie]);
                let hdec = self.decide_proof(le)?;
                let lhs = self.oapp("Coeffs.get", &[atoms, ie]);
                let rhs = self.oapp("bmod_div_term", &[me, x, atoms]);
                let p = self.eq_refl_hint(lhs, rhs)?;
                self.oapp("bmod_sat", &[me, re, ie, x, atoms, hdec, p, w])
            }
        })
    }

    /// Lean's `formatErrorMessage` describes the uneliminated constraints.
    fn omega_failure(&mut self, st: &State) -> R<()> {
        const PREFIX: &str = "omega could not prove the goal:";
        if self.discarding_errors != 0 {
            return err(PREFIX);
        }
        if st.problem.constraints.is_empty() {
            return err(concat!(
                "omega could not prove the goal:\n",
                "No usable constraints found. You may need to unfold definitions so `omega` can see ",
                "linear arithmetic facts about `Nat` and `Int`, which may also involve multiplication, ",
                "division, and modular remainder by constants.",
            ));
        }
        let mut constraints: Vec<_> = st.problem.constraints.iter().collect();
        constraints.sort_unstable_by(|(left, _), (right, _)| left.cmp(right));
        let mut mentioned = vec![false; st.atoms.len()];
        for (coeffs, _) in &constraints {
            for (i, coeff) in coeffs.iter().enumerate() {
                if !coeff.is_zero() {
                    mentioned[i] = true;
                }
            }
        }
        let ctx = self.m.lctx();
        let mut next = 0;
        let names: Vec<_> = mentioned.iter().map(|&used| used.then(|| loop {
            let letter = (b'a' + (next % 26) as u8) as char;
            let text = if next < 26 { letter.to_string() } else { format!("{letter}_{}", next / 26) };
            next += 1;
            let name = self.m.n(&text);
            if self.resolve_global(name).is_empty() && self.m.ctx_find_name(ctx, name).is_none() {
                break text;
            }
        })).collect();
        let mut text = format!("{PREFIX}\na possible counterexample may satisfy the constraints\n");
        for (coeffs, fact) in constraints {
            let mut sum = String::new();
            for (i, coeff) in coeffs.iter().enumerate() {
                if coeff.is_zero() {
                    continue;
                }
                if coeff.is_negative() {
                    sum.push_str(if sum.is_empty() { "- " } else { " - " });
                } else if !sum.is_empty() {
                    sum.push_str(" + ");
                }
                let magnitude = coeff.abs();
                if !magnitude.is_one() {
                    sum.push_str(&format!("{magnitude}*"));
                }
                sum.push_str(names[i].as_deref().expect("a nonzero coefficient mentions its atom"));
            }
            use std::fmt::Write;
            match (&fact.constraint.lo, &fact.constraint.hi) {
                (None, None) => writeln!(text, "  {sum} is unconstrained"),
                (None, Some(hi)) => writeln!(text, "  {sum} ≤ {hi}"),
                (Some(lo), None) => writeln!(text, "  {sum} ≥ {lo}"),
                (Some(lo), Some(hi)) if hi < lo => writeln!(text, "  ∅"),
                (Some(lo), Some(hi)) => writeln!(text, "  {lo} ≤ {sum} ≤ {hi}"),
            }.expect("writing to a string");
        }
        text.push_str("where");
        let mut parts = vec![text.into()];
        for (name, &expr) in names.iter().zip(&st.atoms) {
            if let Some(name) = name {
                parts.push(format!("\n {name} := ").into());
                parts.push(expr.into());
            }
        }
        self.throw_msg(crate::meta::msg_data::MsgData::Compose(parts))
    }

    /// Lean's `omegaImpl`: close `g : False` from the facts, splitting disjunctions. The proof of a contradiction
    /// is over the atoms found when it is found (`atomsCoeffs`, `Coeffs.ofList` of the atom list).
    fn omega_impl(&mut self, mut st: State, g: u32) -> R<()> {
        self.goal_type(g);
        self.omega_process(&mut st)?;
        // Elimination works on a copy: disjunctions are split from the problem before it.
        let mut eliminated = st.problem.clone();
        if eliminated.possible() {
            let mut ba = BmodAtoms { el: self, atoms: &mut st.atoms, canon: &st.canon };
            eliminated.run(&mut ba);
        }
        if self.trace_omega {
            let atoms: Vec<String> = st.atoms.iter().map(|&a| self.show(a)).collect();
            eprintln!("omega atoms: {}", atoms.join(" | "));
            for (_, f) in st.problem.constraints.iter() {
                eprintln!("omega constraint: {:?} in {:?}", f.coeffs, f.constraint);
            }
            eprintln!("omega: {} disjunctions, contradiction {}", st.disjunctions.len(), eliminated.contradiction.is_some());
        }
        if let Some(f) = eliminated.contradiction.clone() {
            let list = self.list_expr(&st.atoms);
            let atoms = self.oapp("Coeffs.ofList", &[list]);
            let p = self.just_proof(&st, &f, atoms)?;
            let (s, x) = (self.constraint_expr(&f.constraint), self.list_int(&f.coeffs));
            let b = self.m.n("Bool");
            let bt = self.m.st().cnst(b, &[]);
            let imp = self.oapp("Constraint.isImpossible", &[s]);
            let tr = self.mk_const_app("Bool.true", &[], &[]);
            let one = self.m.st().lv.succ(LevelStore::ZERO);
            let eq = self.mk_const_app("Eq", &[one], &[bt, imp, tr]);
            let hi = self.decide_proof(eq)?;
            let v = self.oapp("Constraint.not_sat'_of_isImpossible", &[s, hi, x, atoms, p]);
            self.m.assign(g, v);
            return Ok(());
        }
        // `splitDisjunction`.
        loop {
            if st.disjunctions.is_empty() {
                return self.omega_failure(&st);
            }
            let h = st.disjunctions.remove(0);
            let s = self.m.save();
            let (g1, h1, g2, h2) = self.split_or(g, h)?;
            let mut st1 = st.clone();
            st1.facts = vec![h1];
            self.goal_type(g1);
            let n = self.omega_process(&mut st1)?;
            if n > 0 {
                self.omega_impl(st1, g1)?;
                // Each case starts from the state before the split (`OmegaM.withoutModifyingState` restores its
                // atoms and cache): the second case finds its own atoms, with their facts.
                let mut st2 = st.clone();
                st2.facts = vec![h2];
                return self.omega_impl(st2, g2);
            }
            self.m.restore(s);
        }
    }

    /// `cases₂` on `h : p ∨ q`: two goals with `h₁ : p` and `h₂ : q`.
    fn split_or(&mut self, g: u32, h: Expr) -> R<(u32, Expr, u32, Expr)> {
        let target = self.goal_type(g);
        let t = self.m.infer(h)?;
        let t = self.m.whnf(t)?;
        let (hd, a) = self.head_args(t);
        if hd != "Or" || a.len() != 2 {
            return err("omega: disjunction expected");
        }
        let lctx = self.m.lctx();
        let branch = |me: &mut Self, ty: Expr| -> R<(Expr, u32, Expr)> {
            let n = me.m.n("h");
            let n = me.inaccessible(n);
            let x = me.m.push_local(n, ty, None, BI::Default, false);
            let m = me.m.new_mvar(target, MKind::SyntheticOpaque);
            let l = me.m.mk_lambda(&[x], m)?;
            me.m.set_lctx(lctx);
            Ok((l, me.mvar_id(m), x))
        };
        let (l1, g1, x1) = branch(self, a[0])?;
        let (l2, g2, x2) = branch(self, a[1])?;
        let v = self.mk_const_app("Or.elim", &[], &[a[0], a[1], target, h, l1, l2]);
        self.m.assign(g, v);
        Ok((g1, x1, g2, x2))
    }

    /// `MVarId.falseOrByContra` with its default preference for a decidable proof.
    fn false_or_by_contra(&mut self, g: u32) -> R<Option<u32>> {
        use super::tactic::ApplyConfig;
        use crate::meta::ApplySubject;

        let ty = self.goal_type(g);
        if self.trace_omega {
            eprintln!("omega goal: {} (prop {})", self.show(ty), self.m.is_prop(ty)?);
        }
        let ty = self.m.whnf_r(ty)?;
        if self.m.st_ref().is_const_of(ty, self.m.k().false_) {
            return Ok(Some(g));
        }
        let not = self.m.n("Not");
        if matches!(self.m.st_ref().get(ty), E::Pi(..))
            || matches!(self.m.st_ref().get(ty), E::App(f, _) if self.m.st_ref().is_const_of(f, not))
        {
            let old = self.m.transparency();
            self.m.set_transparency(T::Default);
            let r = self.intro_n(g, 1, &[], false, true);
            self.m.set_transparency(old);
            let (_, g) = r?;
            return self.false_or_by_contra(g);
        }

        let apply = |me: &mut Self, name: &str| {
            let n = me.m.n(name);
            let e = me.const_fresh(n);
            me.apply_core_cfg(g, e, ApplyConfig::default(), ApplySubject::Constant)
        };
        let proposition = self.m.is_prop(ty)?;
        let goals = if proposition {
            let saved = self.save_elab();
            match apply(self, "Decidable.byContradiction") {
                Err(e) if !e.is_runtime() => {
                    self.restore_elab(&saved);
                    apply(self, "Classical.byContradiction")
                }
                result => result,
            }
        } else {
            apply(self, "False.elim")
        }?;
        match goals.as_slice() {
            [] => Ok(None),
            &[g] if proposition => Ok(Some(self.intro1(g, None)?)),
            &[g] => Ok(Some(g)),
            _ => err("falseOrByContra: expected at most one subgoal"),
        }
    }

    /// `omega`.
    pub(super) fn tac_omega(&mut self, goals: &mut Goals, config: OmegaConfig) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        if self.m.opts().terminal_tactics_as_sorry {
            self.admit_goal(g, true)?;
            goals.remove(0);
            return Ok(());
        }
        self.enter_goal(g);
        let Some(main) = self.false_or_by_contra(g)? else {
            goals.remove(0);
            return Ok(());
        };
        // Lean's `omegaTactic`: in the goal's context (`withContext`), its hypotheses (`getLocalHyps`), the problem
        // proved for a fresh goal of the same type, whose proof becomes an auxiliary theorem (`mkAuxTheorem` with
        // `zetaDelta`).
        let ty = self.enter_goal(main);
        let fresh = self.m.new_mvar(ty, MKind::SyntheticOpaque);
        let g = self.mvar_id(fresh);
        let hyps: Vec<Expr> = self.local_hyps().into_iter().map(|x| self.m.st().fvar(x)).collect();
        let st = State {
            config,
            atoms: Vec::new(),
            problem: Problem::default(),
            assumptions: Vec::new(),
            built: Default::default(),
            facts: hyps,
            disjunctions: Vec::new(),
            processed: Vec::new(),
            canon: Default::default(),
        };
        self.omega_impl(st, g)?;
        let proof = self.m.instantiate_mvars(fresh);
        let base = self.aux_name_base;
        let e = self.mk_aux_theorem(ty, proof, base, true)?;
        self.m.assign(main, e);
        goals.remove(0);
        Ok(())
    }
}
