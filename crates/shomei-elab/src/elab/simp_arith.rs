//! Lean's `simp +arith` (`Meta/Tactic/Simp/Arith`). On natural numbers (`Arith/Nat`, over `Init/Data/Nat/Internal/Linear`):
//! linear constraints and terms reflected as `Nat.Internal.Linear` expressions over sorted atoms, normalized by the
//! same functions Lean's kernel evaluates in the proof, and rewritten with `eq_of_toNormPoly_eq` and friends.
//! Coefficients use machine words until they exceed that range, then arbitrary-precision naturals.
//! On integers (`Arith/Int`, over `Init/Data/Int/Linear`): equalities, inequalities, divisibility constraints and
//! terms reflected as `Int.Internal.Linear` expressions over atoms in decreasing order, normalized to `Poly`s with
//! unbounded coefficients exactly as `Expr.norm` computes them, and rewritten with `norm_eq`, `norm_le` and friends.
#![forbid(unsafe_code)]
use super::Elab;
use super::simp::{SRes, SimpCtx, Step};
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::R;
use num_bigint::{BigInt, BigUint, Sign};
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};

/// `Nat.Internal.Linear.fixedVar`: the variable of numerals.
const FIXED_VAR: u64 = 100_000_000;

/// `Nat.Internal.Linear.Expr`.
#[derive(Clone, PartialEq)]
enum LExpr {
    Num(Coeff),
    Var(u64),
    Add(Box<LExpr>, Box<LExpr>),
    MulL(Coeff, Box<LExpr>),
    MulR(Box<LExpr>, Coeff),
}

/// `Nat.Internal.Linear.Poly`.
type Poly = Vec<(Coeff, u64)>;

/// A natural coefficient, canonicalized to a machine word when it fits.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Coeff {
    Small(u64),
    Big(BigUint),
}

impl Coeff {
    fn from_big(n: BigUint) -> Self {
        match n.to_u64() {
            Some(n) => Self::Small(n),
            None => Self::Big(n),
        }
    }

    fn to_big(&self) -> BigUint {
        match self {
            Self::Small(n) => BigUint::from(*n),
            Self::Big(n) => n.clone(),
        }
    }

    fn is_zero(&self) -> bool {
        matches!(self, Self::Small(0))
    }

    fn add(&self, rhs: &Self) -> Self {
        if let (Self::Small(a), Self::Small(b)) = (self, rhs)
            && let Some(n) = a.checked_add(*b) {
                return Self::Small(n);
        }
        Self::from_big(self.to_big() + rhs.to_big())
    }

    fn mul(&self, rhs: &Self) -> Self {
        if let (Self::Small(a), Self::Small(b)) = (self, rhs)
            && let Some(n) = a.checked_mul(*b) {
                return Self::Small(n);
        }
        Self::from_big(self.to_big() * rhs.to_big())
    }

    fn sub(&self, rhs: &Self) -> Self {
        if let (Self::Small(a), Self::Small(b)) = (self, rhs) {
            return Self::Small(a - b);
        }
        Self::from_big(self.to_big() - rhs.to_big())
    }
}

/// `Nat.Internal.Linear.ExprCnstr`.
#[derive(Clone, PartialEq)]
struct LCnstr {
    eq: bool,
    lhs: LExpr,
    rhs: LExpr,
}

impl LExpr {
    fn add_one(self) -> LExpr {
        LExpr::Add(Box::new(self), Box::new(LExpr::Num(Coeff::Small(1))))
    }

    /// `Expr.toPoly`.
    fn to_poly(&self) -> Poly {
        fn go(coeff: Coeff, e: &LExpr, out: &mut Poly) {
            match e {
                LExpr::Num(k) => {
                    if !k.is_zero() {
                        out.push((coeff.mul(k), FIXED_VAR));
                    }
                }
                LExpr::Var(i) => out.push((coeff, *i)),
                LExpr::Add(a, b) => {
                    go(coeff.clone(), a, out);
                    go(coeff, b, out);
                }
                LExpr::MulL(k, a) | LExpr::MulR(a, k) => {
                    if !k.is_zero() {
                        go(coeff.mul(k), a, out);
                    }
                }
            }
        }
        let mut out = Vec::new();
        go(Coeff::Small(1), self, &mut out);
        out
    }

    fn apply_perm(&self, perm: &[u64]) -> LExpr {
        match self {
            LExpr::Num(v) => LExpr::Num(v.clone()),
            LExpr::Var(i) => LExpr::Var(perm.get(*i as usize).copied().unwrap_or(*i)),
            LExpr::Add(a, b) => LExpr::Add(Box::new(a.apply_perm(perm)), Box::new(b.apply_perm(perm))),
            LExpr::MulL(k, a) => LExpr::MulL(k.clone(), Box::new(a.apply_perm(perm))),
            LExpr::MulR(a, k) => LExpr::MulR(Box::new(a.apply_perm(perm)), k.clone()),
        }
    }
}

/// `Poly.insert`.
fn poly_insert(k: Coeff, v: u64, p: &[(Coeff, u64)]) -> Poly {
    let mut out = Vec::with_capacity(p.len() + 1);
    for (i, (k2, v2)) in p.iter().enumerate() {
        if v < *v2 {
            out.push((k, v));
            out.extend_from_slice(&p[i..]);
            return out;
        }
        if v == *v2 {
            out.push((k.add(k2), *v2));
            out.extend_from_slice(&p[i + 1..]);
            return out;
        }
        out.push((k2.clone(), *v2));
    }
    out.push((k, v));
    out
}

/// `Poly.norm`.
fn poly_norm(p: &[(Coeff, u64)]) -> Poly {
    let mut r = Vec::new();
    for (k, v) in p {
        r = poly_insert(k.clone(), *v, &r);
    }
    r
}

/// `Poly.cancel`.
fn poly_cancel(p1: &[(Coeff, u64)], p2: &[(Coeff, u64)]) -> (Poly, Poly) {
    let (mut r1, mut r2) = (Vec::new(), Vec::new());
    let (mut i, mut j) = (0, 0);
    while i < p1.len() && j < p2.len() {
        let (k1, v1, k2, v2) = (&p1[i].0, p1[i].1, &p2[j].0, p2[j].1);
        if v1 < v2 {
            r1.push((k1.clone(), v1));
            i += 1;
        } else if v2 < v1 {
            r2.push((k2.clone(), v2));
            j += 1;
        } else {
            if k1 < k2 {
                r2.push((k2.sub(k1), v1));
            } else if k2 < k1 {
                r1.push((k1.sub(k2), v1));
            }
            i += 1;
            j += 1;
        }
    }
    r1.extend_from_slice(&p1[i..]);
    r2.extend_from_slice(&p2[j..]);
    (r1, r2)
}

fn poly_is_zero(p: &[(Coeff, u64)]) -> bool {
    p.is_empty()
}

/// `Poly.isNonZero`.
fn poly_is_non_zero(p: &[(Coeff, u64)]) -> bool {
    for (k, v) in p {
        if *v == FIXED_VAR {
            return !k.is_zero();
        }
    }
    false
}

/// `monomialToExpr`.
fn monomial(k: Coeff, v: u64) -> LExpr {
    if v == FIXED_VAR {
        LExpr::Num(k)
    } else if k == Coeff::Small(1) {
        LExpr::Var(v)
    } else {
        LExpr::MulL(k, Box::new(LExpr::Var(v)))
    }
}

/// `Poly.toExpr`.
fn poly_to_expr(p: &[(Coeff, u64)]) -> LExpr {
    let Some(((k, v), rest)) = p.split_first() else { return LExpr::Num(Coeff::Small(0)) };
    let mut e = monomial(k.clone(), *v);
    for (k, v) in rest {
        e = LExpr::Add(Box::new(e), Box::new(monomial(k.clone(), *v)));
    }
    e
}

impl<C: Core> Elab<C> {
    /// Lean's `simpArith` (with `arith := true`): a linear constraint or a linear term (whose parent is not a linear
    /// term or constraint, so that the largest is normalized) or a divisibility constraint rewritten to its normal form.
    pub(super) fn simp_arith(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Option<Step>> {
        if !ctx.cfg.arith {
            return Ok(None);
        }
        // The arithmetic simprocs run in the caller's `zetaDelta`: `simp` sets its own only where it unifies and
        // reduces (`withSimpMetaConfig`). The linear normal forms compare their atoms by `isDefEq` (`KExprMap`).
        let zeta = ctx.caller_zeta.clone().unwrap_or_else(|| self.m.zeta_delta_config());
        let outer = self.arith_atom_zeta.replace(zeta);
        let r = self.simp_arith_core(ctx, e);
        self.arith_atom_zeta = outer;
        r
    }

    fn simp_arith_core(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Option<Step>> {
        let visit = |r: Option<(Expr, Expr)>| r.map(|(r, h)| Step::Visit(SRes::new(r, Some(h))));
        if self.is_linear_cnstr(e) {
            if let Some(r) = self.simp_nat_cnstr(e)? {
                return Ok(visit(Some(r)));
            }
            if let Some(r) = self.simp_int_rel(e)? {
                return Ok(visit(Some(r)));
            }
            return Ok(visit(self.simp_int_eq(e)?));
        }
        if let Some(ty) = self.linear_term_type(e) {
            if ctx.parent.is_some_and(|p| self.linear_term_type(p).is_some() || self.is_linear_cnstr(p) || self.is_dvd_cnstr(p)) {
                return Ok(Some(Step::Continue(Some(SRes { cache: false, ..SRes::same(e) }))));
            }
            if self.is_const_named(ty, "Nat") {
                return Ok(visit(self.simp_nat_expr(e)?));
            }
            if self.is_const_named(ty, "Int") {
                return Ok(visit(self.simp_int_expr(e)?));
            }
            return Ok(None);
        }
        if self.is_dvd_cnstr(e) {
            return Ok(visit(self.simp_int_dvd(e)?));
        }
        Ok(None)
    }

    fn is_const_named(&self, e: Expr, n: &str) -> bool {
        self.m.st_ref().const_name(e).is_some_and(|c| self.m.st_ref().names.display(c) == n)
    }

    fn arith_head(&self, e: Expr) -> (String, Vec<Expr>) {
        let (f, args) = self.m.st_ref().app_args(e);
        let name = self.m.st_ref().const_name(f).map(|c| self.m.st_ref().names.display(c)).unwrap_or_default();
        (name, args.to_vec())
    }

    fn is_supported_type(&self, t: Expr) -> bool {
        self.is_const_named(t, "Nat") || self.is_const_named(t, "Int")
    }

    /// Lean's `isLinearCnstr`.
    fn is_linear_cnstr(&self, e: Expr) -> bool {
        let (h, args) = self.arith_head(e);
        if h == "Not" && args.len() == 1 {
            return self.is_linear_pos_cnstr(args[0]);
        }
        self.is_linear_pos_cnstr(e)
    }
    fn is_linear_pos_cnstr(&self, e: Expr) -> bool {
        let (h, args) = self.arith_head(e);
        match (h.as_str(), args.len()) {
            ("Eq" | "Ne", 3) | ("LE.le" | "LT.lt" | "GT.gt" | "GE.ge", 4) => self.is_supported_type(args[0]),
            _ => false,
        }
    }

    /// Lean's `isDvdCnstr`.
    fn is_dvd_cnstr(&self, e: Expr) -> bool {
        let (h, args) = self.arith_head(e);
        h == "Dvd.dvd" && args.len() == 4 && self.is_supported_type(args[0])
    }

    /// Lean's `isLinearTerm?`: the type of a linear term.
    fn linear_term_type(&mut self, e: Expr) -> Option<Expr> {
        let (h, args) = self.arith_head(e);
        match (h.as_str(), args.len()) {
            ("HAdd.hAdd", 6) => self.is_supported_type(args[0]).then_some(args[0]),
            ("HMul.hMul", 6) => ((self.is_numeral(args[4]) || self.is_numeral(args[5])) && self.is_supported_type(args[0])).then_some(args[0]),
            ("HSub.hSub", 6) => self.is_const_named(args[0], "Int").then_some(args[0]),
            ("Neg.neg", 3) => self.is_const_named(args[0], "Int").then_some(args[0]),
            ("Nat.succ", 1) => Some(self.mk_const_app("Nat", &[], &[])),
            _ => None,
        }
    }

    fn is_numeral(&self, e: Expr) -> bool {
        if matches!(self.m.st_ref().get(e), E::Nat(_) | E::BigNat(_)) {
            return true;
        }
        let (h, args) = self.arith_head(e);
        match (h.as_str(), args.len()) {
            ("OfNat.ofNat", 3) => matches!(self.m.st_ref().get(args[1]), E::Nat(_) | E::BigNat(_)),
            ("Neg.neg", 3) => {
                let (h2, a2) = self.arith_head(args[2]);
                h2 == "OfNat.ofNat" && a2.len() == 3 && matches!(self.m.st_ref().get(a2[1]), E::Nat(_) | E::BigNat(_))
            }
            _ => false,
        }
    }

    /// Whether `i` is the `Nat` instance named `inst` (Lean's `DefEq.isInst…Nat`): structurally, else by
    /// definitional equality at instance transparency.
    fn is_nat_inst(&mut self, i: Expr, inst: Expr) -> bool {
        if i == inst {
            return true;
        }
        let s = self.m.save();
        let r = self.m.with_transparency(crate::meta::Transparency::Instances, |m| m.is_def_eq(i, inst)).unwrap_or(false);
        if !r {
            self.m.restore(s);
        }
        r
    }

    fn nat_inst(&mut self, which: &str) -> Expr {
        let nat = self.mk_const_app("Nat", &[], &[]);
        let zero = crate::level::LevelStore::ZERO;
        match which {
            "add" => self.mk_const_app("instAddNat", &[], &[]),
            "hadd" => {
                let a = self.mk_const_app("instAddNat", &[], &[]);
                self.mk_const_app("instHAdd", &[zero], &[nat, a])
            }
            "mul" => self.mk_const_app("instMulNat", &[], &[]),
            "hmul" => {
                let a = self.mk_const_app("instMulNat", &[], &[]);
                self.mk_const_app("instHMul", &[zero], &[nat, a])
            }
            "le" => self.mk_const_app("instLENat", &[], &[]),
            "lt" => self.mk_const_app("instLTNat", &[], &[]),
            _ => unreachable!(),
        }
    }

    /// `ToLinear.addAsVar`: the atom's index, an equal (up to definitional equality) atom's when there is one.
    fn add_as_var(&mut self, e: Expr, atoms: &mut Vec<Expr>) -> LExpr {
        for (i, &a) in atoms.iter().enumerate() {
            if a == e {
                return LExpr::Var(i as u64);
            }
        }
        for (i, &a) in atoms.clone().iter().enumerate() {
            let (ha, _) = self.m.st_ref().app_args(a);
            let (he, _) = self.m.st_ref().app_args(e);
            if ha == he || (self.m.st_ref().const_name(ha).is_some() && self.m.st_ref().const_name(ha) == self.m.st_ref().const_name(he)) {
                let s = self.m.save();
                let eq = match self.arith_atom_zeta.clone() {
                    Some((on, set)) => self.m.with_zeta_delta(on, set, |m| m.is_def_eq(a, e)),
                    None => self.m.is_def_eq(a, e),
                };
                if eq.unwrap_or(false) {
                    return LExpr::Var(i as u64);
                }
                self.m.restore(s);
            }
        }
        atoms.push(e);
        LExpr::Var((atoms.len() - 1) as u64)
    }

    /// `ToLinear.toLinearExpr`.
    fn to_linear_expr(&mut self, e: Expr, atoms: &mut Vec<Expr>) -> LExpr {
        match self.m.st_ref().get(e) {
            E::Nat(n) => return LExpr::Num(Coeff::Small(n)),
            E::BigNat(i) => return LExpr::Num(Coeff::from_big(self.m.st_ref().ex.bignats[i as usize].clone())),
            E::MData(_, x) => return self.to_linear_expr(x, atoms),
            E::Const(..) if self.is_const_named(e, "Nat.zero") => return LExpr::Num(Coeff::Small(0)),
            E::App(..) | E::MVar(_) => {}
            _ => return self.add_as_var(e, atoms),
        }
        let (h, args) = self.arith_head(e);
        match (h.as_str(), args.len()) {
            ("OfNat.ofNat", 3) => {
                let n = args[1];
                let inst = self.mk_const_app("instOfNatNat", &[], &[n]);
                if self.is_nat_inst(args[2], inst) {
                    return self.to_linear_expr(n, atoms);
                }
                self.add_as_var(e, atoms)
            }
            ("Nat.succ", 1) => self.to_linear_expr(args[0], atoms).add_one(),
            ("Nat.add", 2) => LExpr::Add(Box::new(self.to_linear_expr(args[0], atoms)), Box::new(self.to_linear_expr(args[1], atoms))),
            ("Add.add", 4) => {
                let i = self.nat_inst("add");
                if self.is_nat_inst(args[1], i) {
                    return LExpr::Add(Box::new(self.to_linear_expr(args[2], atoms)), Box::new(self.to_linear_expr(args[3], atoms)));
                }
                self.add_as_var(e, atoms)
            }
            ("HAdd.hAdd", 6) => {
                let i = self.nat_inst("hadd");
                if self.is_nat_inst(args[3], i) {
                    return LExpr::Add(Box::new(self.to_linear_expr(args[4], atoms)), Box::new(self.to_linear_expr(args[5], atoms)));
                }
                self.add_as_var(e, atoms)
            }
            ("Nat.mul", 2) => self.linear_mul(e, args[0], args[1], atoms),
            ("Mul.mul", 4) => {
                let i = self.nat_inst("mul");
                if self.is_nat_inst(args[1], i) {
                    return self.linear_mul(e, args[2], args[3], atoms);
                }
                self.add_as_var(e, atoms)
            }
            ("HMul.hMul", 6) => {
                let i = self.nat_inst("hmul");
                if self.is_nat_inst(args[3], i) {
                    return self.linear_mul(e, args[4], args[5], atoms);
                }
                self.add_as_var(e, atoms)
            }
            _ => self.add_as_var(e, atoms),
        }
    }

    fn linear_mul(&mut self, e: Expr, a: Expr, b: Expr, atoms: &mut Vec<Expr>) -> LExpr {
        if let Some(k) = self.m.eval_nat(a) {
            let k = Coeff::from_big(k);
            return LExpr::MulL(k, Box::new(self.to_linear_expr(b, atoms)));
        }
        if let Some(k) = self.m.eval_nat(b) {
            let k = Coeff::from_big(k);
            return LExpr::MulR(Box::new(self.to_linear_expr(a, atoms)), k);
        }
        self.add_as_var(e, atoms)
    }

    /// `ToLinear.toLinearCnstr?`.
    fn to_linear_cnstr(&mut self, e: Expr, atoms: &mut Vec<Expr>) -> Option<LCnstr> {
        let (h, args) = self.arith_head(e);
        let mk = |me: &mut Self, eq: bool, a: Expr, b: Expr, inc: bool, atoms: &mut Vec<Expr>| {
            let l = me.to_linear_expr(a, atoms);
            let r = me.to_linear_expr(b, atoms);
            LCnstr { eq, lhs: if inc { l.add_one() } else { l }, rhs: r }
        };
        match (h.as_str(), args.len()) {
            ("Eq", 3) if self.is_const_named(args[0], "Nat") => Some(mk(self, true, args[1], args[2], false, atoms)),
            ("Nat.le", 2) => Some(mk(self, false, args[0], args[1], false, atoms)),
            ("Nat.lt", 2) => Some(mk(self, false, args[0], args[1], true, atoms)),
            ("LE.le", 4) => {
                let i = self.nat_inst("le");
                self.is_nat_inst(args[1], i).then(|| mk(self, false, args[2], args[3], false, atoms))
            }
            ("LT.lt", 4) => {
                let i = self.nat_inst("lt");
                self.is_nat_inst(args[1], i).then(|| mk(self, false, args[2], args[3], true, atoms))
            }
            ("GE.ge", 4) => {
                let i = self.nat_inst("le");
                self.is_nat_inst(args[1], i).then(|| mk(self, false, args[3], args[2], false, atoms))
            }
            ("GT.gt", 4) => {
                let i = self.nat_inst("lt");
                self.is_nat_inst(args[1], i).then(|| mk(self, false, args[3], args[2], true, atoms))
            }
            _ => None,
        }
    }

    /// Lean's `sortExprs`: the atoms in `Expr.lt` order and the permutation from old to new indices.
    fn sort_atoms(&mut self, atoms: Vec<Expr>) -> (Vec<Expr>, Vec<u64>) {
        self.sort_atoms_by(atoms, false)
    }

    /// Lean's `sortExprs (lt := !desc)`.
    fn sort_atoms_by(&mut self, atoms: Vec<Expr>, desc: bool) -> (Vec<Expr>, Vec<u64>) {
        let mut idx: Vec<usize> = (0..atoms.len()).collect();
        idx.sort_by(|&a, &b| {
            let (i, j) = if desc { (b, a) } else { (a, b) };
            if self.ac_expr_lt_pub(atoms[i], atoms[j]) {
                std::cmp::Ordering::Less
            } else if self.ac_expr_lt_pub(atoms[j], atoms[i]) {
                std::cmp::Ordering::Greater
            } else {
                std::cmp::Ordering::Equal
            }
        });
        let mut perm = vec![0u64; atoms.len()];
        for (new, &old) in idx.iter().enumerate() {
            perm[old] = new as u64;
        }
        (idx.iter().map(|&i| atoms[i]).collect(), perm)
    }

    fn raw_nat(&mut self, k: u64) -> Expr {
        self.m.st().nat_lit(k)
    }

    fn coeff_nat_lit(&mut self, k: &Coeff) -> Expr {
        match k {
            Coeff::Small(n) => self.mk_nat_lit_pub(*n),
            Coeff::Big(n) => {
                let lit = self.m.mk_nat_big(n.clone());
                let nat = self.mk_const_app("Nat", &[], &[]);
                let inst = self.mk_const_app("instOfNatNat", &[], &[lit]);
                self.mk_const_app("OfNat.ofNat", &[crate::level::LevelStore::ZERO], &[nat, lit, inst])
            }
        }
    }

    /// `LinearExpr.toExpr`: the reflected `Nat.Internal.Linear.Expr`.
    fn lexpr_to_expr(&mut self, e: &LExpr) -> Expr {
        match e {
            LExpr::Num(v) => {
                let v = self.coeff_nat_lit(v);
                self.mk_const_app("Nat.Internal.Linear.Expr.num", &[], &[v])
            }
            LExpr::Var(i) => {
                let i = self.mk_nat_lit(*i);
                self.mk_const_app("Nat.Internal.Linear.Expr.var", &[], &[i])
            }
            LExpr::Add(a, b) => {
                let (a, b) = (self.lexpr_to_expr(a), self.lexpr_to_expr(b));
                self.mk_const_app("Nat.Internal.Linear.Expr.add", &[], &[a, b])
            }
            LExpr::MulL(k, a) => {
                let (k, a) = (self.coeff_nat_lit(k), self.lexpr_to_expr(a));
                self.mk_const_app("Nat.Internal.Linear.Expr.mulL", &[], &[k, a])
            }
            LExpr::MulR(a, k) => {
                let (a, k) = (self.lexpr_to_expr(a), self.coeff_nat_lit(k));
                self.mk_const_app("Nat.Internal.Linear.Expr.mulR", &[], &[a, k])
            }
        }
    }

    fn lcnstr_to_expr(&mut self, c: &LCnstr) -> Expr {
        let b = self.mk_const_app(if c.eq { "Bool.true" } else { "Bool.false" }, &[], &[]);
        let (l, r) = (self.lexpr_to_expr(&c.lhs), self.lexpr_to_expr(&c.rhs));
        self.mk_const_app("Nat.Internal.Linear.ExprCnstr.mk", &[], &[b, l, r])
    }

    /// `LinearExpr.toArith`: the term over the atoms (`mkNatAdd`, `mkNatMul`, raw literals).
    fn lexpr_to_arith(&mut self, atoms: &[Expr], e: &LExpr) -> Expr {
        match e {
            LExpr::Num(v) => self.coeff_nat_lit(v),
            LExpr::Var(i) => atoms[*i as usize],
            LExpr::Add(a, b) => {
                let (a, b) = (self.lexpr_to_arith(atoms, a), self.lexpr_to_arith(atoms, b));
                self.mk_nat_op("HAdd.hAdd", "hadd", a, b)
            }
            LExpr::MulL(k, a) => {
                let (k, a) = (self.coeff_nat_lit(k), self.lexpr_to_arith(atoms, a));
                self.mk_nat_op("HMul.hMul", "hmul", k, a)
            }
            LExpr::MulR(a, k) => {
                let (a, k) = (self.lexpr_to_arith(atoms, a), self.coeff_nat_lit(k));
                self.mk_nat_op("HMul.hMul", "hmul", a, k)
            }
        }
    }

    /// Lean's `mkNatLit`: `OfNat.ofNat Nat n (instOfNatNat n)`.
    fn mk_nat_lit_pub(&mut self, n: u64) -> Expr {
        self.mk_nat_lit(n)
    }

    fn mk_nat_op(&mut self, op: &str, inst: &str, a: Expr, b: Expr) -> Expr {
        let nat = self.mk_const_app("Nat", &[], &[]);
        let i = self.nat_inst(inst);
        self.mk_const_app(op, &[crate::level::LevelStore::ZERO, crate::level::LevelStore::ZERO, crate::level::LevelStore::ZERO], &[nat, nat, nat, i, a, b])
    }

    fn lcnstr_to_arith(&mut self, atoms: &[Expr], c: &LCnstr) -> Expr {
        let (l, r) = (self.lexpr_to_arith(atoms, &c.lhs), self.lexpr_to_arith(atoms, &c.rhs));
        let nat = self.mk_const_app("Nat", &[], &[]);
        if c.eq {
            let one = self.m.st().lv.one();
            self.mk_const_app("Eq", &[one], &[nat, l, r])
        } else {
            let i = self.nat_inst("le");
            self.mk_const_app("LE.le", &[crate::level::LevelStore::ZERO], &[nat, i, l, r])
        }
    }

    /// Lean's `toContextExpr`: the atoms as a balanced `Lean.RArray Nat`.
    fn context_expr(&mut self, atoms: &[Expr]) -> Expr {
        let nat = self.mk_const_app("Nat", &[], &[]);
        if atoms.is_empty() {
            let z = self.raw_nat(0);
            return self.mk_const_app("Lean.RArray.leaf", &[crate::level::LevelStore::ZERO], &[nat, z]);
        }
        self.rarray(atoms, 0, atoms.len(), nat)
    }

    /// `Int`'s `toContextExpr`: the atoms as a balanced `Lean.RArray Int`, a leaf `0` when there are none.
    fn int_context_expr(&mut self, atoms: &[Expr]) -> Expr {
        let int = self.lin_int_ty();
        if atoms.is_empty() {
            let z = self.mk_int_lit(&BigInt::zero());
            return self.mk_const_app("Lean.RArray.leaf", &[crate::level::LevelStore::ZERO], &[int, z]);
        }
        self.rarray(atoms, 0, atoms.len(), int)
    }
    fn rarray(&mut self, xs: &[Expr], lb: usize, ub: usize, ty: Expr) -> Expr {
        if lb + 1 == ub {
            return self.mk_const_app("Lean.RArray.leaf", &[crate::level::LevelStore::ZERO], &[ty, xs[lb]]);
        }
        let mid = (lb + ub) / 2;
        let (l, r) = (self.rarray(xs, lb, mid, ty), self.rarray(xs, mid, ub, ty));
        let p = self.raw_nat(mid as u64);
        self.mk_const_app("Lean.RArray.branch", &[crate::level::LevelStore::ZERO], &[ty, p, l, r])
    }

    /// `eagerReflBoolTrue`.
    fn eager_refl_true(&mut self) -> Expr {
        let one = self.m.st().lv.one();
        let b = self.mk_const_app("Bool", &[], &[]);
        let t = self.mk_const_app("Bool.true", &[], &[]);
        let eq = self.mk_const_app("Eq", &[one], &[b, t, t]);
        let rfl = self.mk_const_app("Eq.refl", &[one], &[b, t]);
        self.mk_const_app("eagerReduce", &[crate::level::LevelStore::ZERO], &[eq, rfl])
    }

    /// `mkExpectedPropHint p (lhs = rhs)` with `lhs = rhs` an equation of propositions.
    fn prop_hint(&mut self, p: Expr, lhs: Expr, rhs: Expr) -> Expr {
        let one = self.m.st().lv.one();
        let prop = self.m.st().sort(crate::level::LevelStore::ZERO);
        let eq = self.mk_const_app("Eq", &[one], &[prop, lhs, rhs]);
        self.mk_const_app("id", &[crate::level::LevelStore::ZERO], &[eq, p])
    }

    /// Lean's `Nat.simpCnstrPos?`.
    fn simp_nat_cnstr_pos(&mut self, e: Expr) -> R<Option<(Expr, Expr)>> {
        let mut atoms = Vec::new();
        let Some(c) = self.to_linear_cnstr(e, &mut atoms) else { return Ok(None) };
        let (atoms, c) = if atoms.len() <= 1 {
            (atoms, c)
        } else {
            let (atoms, perm) = self.sort_atoms(atoms);
            (atoms, LCnstr { eq: c.eq, lhs: c.lhs.apply_perm(&perm), rhs: c.rhs.apply_perm(&perm) })
        };
        let lhs = self.lcnstr_to_arith(&atoms, &c);
        let (pl, pr) = (c.lhs.to_poly(), c.rhs.to_poly());
        let (nl, nr) = (poly_norm(&pl), poly_norm(&pr));
        let (l2, r2) = poly_cancel(&nl, &nr);
        let unsat = if c.eq { (poly_is_zero(&l2) && poly_is_non_zero(&r2)) || (poly_is_non_zero(&l2) && poly_is_zero(&r2)) } else { poly_is_non_zero(&l2) && poly_is_zero(&r2) };
        let valid = if c.eq { poly_is_zero(&l2) && poly_is_zero(&r2) } else { poly_is_zero(&l2) };
        let cx = self.context_expr(&atoms);
        let ce = self.lcnstr_to_expr(&c);
        let refl = self.eager_refl_true();
        if unsat || valid {
            let (r, thm) = if unsat { ("False", "Nat.Internal.Linear.ExprCnstr.eq_false_of_isUnsat") } else { ("True", "Nat.Internal.Linear.ExprCnstr.eq_true_of_isValid") };
            let r = self.mk_const_app(r, &[], &[]);
            let p = self.mk_const_app(thm, &[], &[cx, ce, refl]);
            let h = self.prop_hint(p, lhs, r);
            return Ok(Some((r, h)));
        }
        let c2 = LCnstr { eq: c.eq, lhs: poly_to_expr(&l2), rhs: poly_to_expr(&r2) };
        let r = self.lcnstr_to_arith(&atoms, &c2);
        if r == lhs {
            return Ok(None);
        }
        let ce2 = self.lcnstr_to_expr(&c2);
        let p = self.mk_const_app("Nat.Internal.Linear.ExprCnstr.eq_of_toNormPoly_eq", &[], &[cx, ce, ce2, refl]);
        let h = self.prop_hint(p, lhs, r);
        Ok(Some((r, h)))
    }

    /// Lean's `Nat.simpCnstr?`: a negated constraint first turned into a positive one.
    fn simp_nat_cnstr(&mut self, e: Expr) -> R<Option<(Expr, Expr)>> {
        let (h, args) = self.arith_head(e);
        if h != "Not" || args.len() != 1 {
            return self.simp_nat_cnstr_pos(e);
        }
        let (h2, a) = self.arith_head(args[0]);
        if a.len() != 4 || !self.is_const_named(a[0], "Nat") {
            return Ok(None);
        }
        let one = self.mk_nat_lit_pub(1);
        let (x, y) = (a[2], a[3]);
        let (e_new, thm) = match h2.as_str() {
            "LE.le" => {
                let s = self.nat_add_pub(y, one);
                (self.nat_le(s, x), "Nat.not_le_eq")
            }
            "GE.ge" => {
                let s = self.nat_add_pub(x, one);
                (self.nat_le(s, y), "Nat.not_ge_eq")
            }
            "LT.lt" => (self.nat_le(y, x), "Nat.not_lt_eq"),
            "GT.gt" => (self.nat_le(x, y), "Nat.not_gt_eq"),
            _ => return Ok(None),
        };
        let h1 = self.mk_const_app(thm, &[], &[x, y]);
        match self.simp_nat_cnstr_pos(e_new)? {
            None => Ok(Some((e_new, h1))),
            Some((e2, h2)) => {
                let one = self.m.st().lv.one();
                let prop = self.m.st().sort(crate::level::LevelStore::ZERO);
                let h = self.mk_const_app("Eq.trans", &[one], &[prop, e, e_new, e2, h1, h2]);
                Ok(Some((e2, h)))
            }
        }
    }

    fn nat_le(&mut self, a: Expr, b: Expr) -> Expr {
        let nat = self.mk_const_app("Nat", &[], &[]);
        let i = self.nat_inst("le");
        self.mk_const_app("LE.le", &[crate::level::LevelStore::ZERO], &[nat, i, a, b])
    }
    fn nat_add_pub(&mut self, a: Expr, b: Expr) -> Expr {
        self.mk_nat_op("HAdd.hAdd", "hadd", a, b)
    }

    /// Lean's `Nat.simpExpr?`.
    fn simp_nat_expr(&mut self, input: Expr) -> R<Option<(Expr, Expr)>> {
        let mut atoms = Vec::new();
        let e = self.to_linear_expr(input, &mut atoms);
        let (atoms, e) = if atoms.len() == 1 {
            (atoms, e)
        } else {
            let (atoms, perm) = self.sort_atoms(atoms);
            (atoms, e.apply_perm(&perm))
        };
        let p = e.to_poly();
        let p2 = poly_norm(&p);
        let e2 = poly_to_expr(&p2);
        if e2 == e {
            return Ok(None);
        }
        let cx = self.context_expr(&atoms);
        let (le, le2) = (self.lexpr_to_expr(&e), self.lexpr_to_expr(&e2));
        let refl = self.eager_refl_true();
        let p = self.mk_const_app("Nat.Internal.Linear.Expr.eq_of_toNormPoly_eq", &[], &[cx, le, le2, refl]);
        let l = self.lexpr_to_arith(&atoms, &e);
        let r = self.lexpr_to_arith(&atoms, &e2);
        let nat = self.mk_const_app("Nat", &[], &[]);
        let one = self.m.st().lv.one();
        let eq = self.mk_const_app("Eq", &[one], &[nat, l, r]);
        let h = self.mk_const_app("id", &[crate::level::LevelStore::ZERO], &[eq, p]);
        Ok(Some((r, h)))
    }
}

/// `Int.Internal.Linear.Expr`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(in crate::elab) enum IExpr {
    Num(BigInt),
    Var(u64),
    Add(Box<IExpr>, Box<IExpr>),
    Sub(Box<IExpr>, Box<IExpr>),
    Neg(Box<IExpr>),
    MulL(BigInt, Box<IExpr>),
    MulR(Box<IExpr>, BigInt),
}

/// `Int.Internal.Linear.Poly`: the monomials `(coefficient, variable)` in order, then the constant.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(in crate::elab) struct IPoly {
    pub mons: Vec<(BigInt, u64)>,
    pub k: BigInt,
}

/// `Int`'s `/` (`Int.div`, rounding so that the remainder is non-negative); `0` for divisor `0`.
pub(in crate::elab) fn ediv(a: &BigInt, b: &BigInt) -> BigInt {
    if b.is_zero() {
        BigInt::zero()
    } else if b.is_positive() {
        a.div_floor(b)
    } else {
        -a.div_floor(&-b)
    }
}

/// `Int`'s `%` (`Int.emod`); `a` for divisor `0`.
pub(in crate::elab) fn emod(a: &BigInt, b: &BigInt) -> BigInt {
    a - b * ediv(a, b)
}

/// `Int.Internal.Linear.cdiv`: the ceiling of `a / b`.
pub(in crate::elab) fn cdiv(a: &BigInt, b: &BigInt) -> BigInt {
    -ediv(&-a, b)
}

/// `Int.gcd` as an `Int`.
pub(in crate::elab) fn int_gcd(a: &BigInt, b: &BigInt) -> BigInt {
    BigInt::from(a.magnitude().gcd(b.magnitude()))
}

impl IExpr {
    pub(in crate::elab) fn sub(self, b: IExpr) -> IExpr {
        IExpr::Sub(Box::new(self), Box::new(b))
    }

    /// `Expr.applyPerm`.
    fn apply_perm(&self, perm: &[u64]) -> IExpr {
        let b = |e: &IExpr| Box::new(e.apply_perm(perm));
        match self {
            IExpr::Num(v) => IExpr::Num(v.clone()),
            IExpr::Var(i) => IExpr::Var(perm.get(*i as usize).copied().unwrap_or(*i)),
            IExpr::Add(x, y) => IExpr::Add(b(x), b(y)),
            IExpr::Sub(x, y) => IExpr::Sub(b(x), b(y)),
            IExpr::Neg(x) => IExpr::Neg(b(x)),
            IExpr::MulL(k, x) => IExpr::MulL(k.clone(), b(x)),
            IExpr::MulR(x, k) => IExpr::MulR(b(x), k.clone()),
        }
    }

    /// `Expr.norm`: `Expr.toPoly'` (monomials in the order of the term, constants summed), then `Poly.norm`.
    pub(in crate::elab) fn norm(&self) -> IPoly {
        fn go(coeff: &BigInt, e: &IExpr, p: &mut IPoly) {
            match e {
                IExpr::Num(k) => {
                    if !k.is_zero() {
                        p.k += coeff * k;
                    }
                }
                IExpr::Var(v) => p.mons.push((coeff.clone(), *v)),
                IExpr::Add(a, b) => {
                    go(coeff, a, p);
                    go(coeff, b, p);
                }
                IExpr::Sub(a, b) => {
                    go(coeff, a, p);
                    go(&-coeff, b, p);
                }
                IExpr::MulL(k, a) | IExpr::MulR(a, k) => {
                    if !k.is_zero() {
                        go(&(coeff * k), a, p);
                    }
                }
                IExpr::Neg(a) => go(&-coeff, a, p),
            }
        }
        let mut p = IPoly { mons: Vec::new(), k: BigInt::zero() };
        go(&BigInt::one(), self, &mut p);
        let mut r = IPoly { mons: Vec::new(), k: p.k };
        for (k, v) in p.mons.into_iter().rev() {
            r.insert(k, v);
        }
        r
    }
}

impl IPoly {
    /// `Poly.insert`: variables in decreasing order, a monomial whose coefficient cancels dropped.
    pub(in crate::elab) fn insert(&mut self, k: BigInt, v: u64) {
        for i in 0..self.mons.len() {
            let v2 = self.mons[i].1;
            if v2 < v {
                self.mons.insert(i, (k, v));
                return;
            }
            if v == v2 {
                let s = k + &self.mons[i].0;
                if s.is_zero() {
                    self.mons.remove(i);
                } else {
                    self.mons[i].0 = s;
                }
                return;
            }
        }
        self.mons.push((k, v));
    }

    /// `Poly.toExpr`.
    fn to_expr(&self) -> IExpr {
        let mut e: Option<IExpr> = None;
        for (k, x) in &self.mons {
            let m = if k.is_one() { IExpr::Var(*x) } else { IExpr::MulL(k.clone(), Box::new(IExpr::Var(*x))) };
            e = Some(match e {
                None => m,
                Some(e) => IExpr::Add(Box::new(e), Box::new(m)),
            });
        }
        match e {
            None => IExpr::Num(self.k.clone()),
            Some(e) if self.k.is_zero() => e,
            Some(e) => IExpr::Add(Box::new(e), Box::new(IExpr::Num(self.k.clone()))),
        }
    }

    /// `Poly.div`: coefficients divided by `k`, the constant rounded up.
    pub(in crate::elab) fn div(&self, k: &BigInt) -> IPoly {
        IPoly { mons: self.mons.iter().map(|(c, x)| (ediv(c, k), *x)).collect(), k: cdiv(&self.k, k) }
    }

    /// `Poly.gcdCoeffs`.
    pub(in crate::elab) fn gcd_coeffs(&self, k: &BigInt) -> BigInt {
        self.mons.iter().fold(k.clone(), |g, (c, _)| int_gcd(c, &g))
    }

    /// `Poly.gcdCoeffs'`: the gcd of the coefficients, `1` without any.
    pub(in crate::elab) fn gcd_coeffs_nat(&self) -> BigInt {
        let Some(((k, _), rest)) = self.mons.split_first() else { return BigInt::one() };
        let mut g: BigUint = k.magnitude().clone();
        for (c, _) in rest {
            if g.is_one() {
                break;
            }
            g = g.gcd(c.magnitude());
        }
        BigInt::from(g)
    }

    pub(in crate::elab) fn is_unsat_eq(&self) -> bool {
        self.mons.is_empty() && !self.k.is_zero()
    }
    fn is_valid_eq(&self) -> bool {
        self.mons.is_empty() && self.k.is_zero()
    }
    pub(in crate::elab) fn is_unsat_le(&self) -> bool {
        self.mons.is_empty() && self.k.is_positive()
    }
    fn is_valid_le(&self) -> bool {
        self.mons.is_empty() && !self.k.is_positive()
    }
}

/// The instances `DefEq.isInst…Int` recognizes.
#[derive(Clone, Copy)]
enum IntInst {
    Neg,
    Add,
    HAdd,
    Sub,
    HSub,
    Mul,
    HMul,
    Le,
    Lt,
    Dvd,
}

impl<C: Core> Elab<C> {
    pub(in crate::elab) fn lin_int_ty(&mut self) -> Expr {
        self.mk_const_app("Int", &[], &[])
    }

    /// `toExpr (k : Int)` (`mkIntLit`): `OfNat.ofNat Int n (instOfNat n)`, under `Neg.neg` when negative.
    pub(in crate::elab) fn mk_int_lit(&mut self, k: &BigInt) -> Expr {
        let r = self.m.mk_nat_big(k.magnitude().clone());
        let int = self.lin_int_ty();
        let inst = self.mk_const_app("instOfNat", &[], &[r]);
        let n = self.mk_const_app("OfNat.ofNat", &[crate::level::LevelStore::ZERO], &[int, r, inst]);
        if k.sign() == Sign::Minus { self.mk_int_neg(n) } else { n }
    }

    pub(in crate::elab) fn mk_int_neg(&mut self, a: Expr) -> Expr {
        let int = self.lin_int_ty();
        let i = self.mk_const_app("Int.instNegInt", &[], &[]);
        self.mk_const_app("Neg.neg", &[crate::level::LevelStore::ZERO], &[int, i, a])
    }

    /// `mkIntAdd`, `mkIntSub`, `mkIntMul`: `op Int Int Int (cls Int inst) a b`.
    pub(in crate::elab) fn mk_int_op(&mut self, op: &str, cls: &str, inst: &str, a: Expr, b: Expr) -> Expr {
        let z = crate::level::LevelStore::ZERO;
        let int = self.lin_int_ty();
        let i = self.mk_const_app(inst, &[], &[]);
        let i = self.mk_const_app(cls, &[z], &[int, i]);
        self.mk_const_app(op, &[z, z, z], &[int, int, int, i, a, b])
    }
    pub(in crate::elab) fn mk_int_add(&mut self, a: Expr, b: Expr) -> Expr {
        self.mk_int_op("HAdd.hAdd", "instHAdd", "Int.instAdd", a, b)
    }
    fn mk_int_sub(&mut self, a: Expr, b: Expr) -> Expr {
        self.mk_int_op("HSub.hSub", "instHSub", "Int.instSub", a, b)
    }
    pub(in crate::elab) fn mk_int_mul(&mut self, a: Expr, b: Expr) -> Expr {
        self.mk_int_op("HMul.hMul", "instHMul", "Int.instMul", a, b)
    }
    pub(in crate::elab) fn mk_int_le(&mut self, a: Expr, b: Expr) -> Expr {
        let int = self.lin_int_ty();
        let i = self.mk_const_app("Int.instLEInt", &[], &[]);
        self.mk_const_app("LE.le", &[crate::level::LevelStore::ZERO], &[int, i, a, b])
    }
    fn mk_int_eq(&mut self, a: Expr, b: Expr) -> Expr {
        let int = self.lin_int_ty();
        let one = self.m.st().lv.one();
        self.mk_const_app("Eq", &[one], &[int, a, b])
    }
    fn mk_int_dvd(&mut self, a: Expr, b: Expr) -> Expr {
        let int = self.lin_int_ty();
        let i = self.mk_const_app("Int.instDvd", &[], &[]);
        self.mk_const_app("Dvd.dvd", &[crate::level::LevelStore::ZERO], &[int, i, a, b])
    }

    /// `match_expr`'s view of `e`: the head constant's name and the arguments of `e` without annotations.
    fn int_head(&mut self, e: Expr) -> (String, Vec<Expr>) {
        let e = self.cleanup_annotations(e);
        self.arith_head(e)
    }

    /// Lean's `DefEq.isInst…Int`: the canonical instance syntactically (`Structural.isInst…Int`), else up to
    /// definitional equality at instance transparency.
    fn is_int_inst(&mut self, i: Expr, which: IntInst) -> bool {
        let (base, cls) = match which {
            IntInst::Neg => ("Int.instNegInt", None),
            IntInst::Add => ("Int.instAdd", None),
            IntInst::HAdd => ("Int.instAdd", Some("instHAdd")),
            IntInst::Sub => ("Int.instSub", None),
            IntInst::HSub => ("Int.instSub", Some("instHSub")),
            IntInst::Mul => ("Int.instMul", None),
            IntInst::HMul => ("Int.instMul", Some("instHMul")),
            IntInst::Le => ("Int.instLEInt", None),
            IntInst::Lt => ("Int.instLTInt", None),
            IntInst::Dvd => ("Int.instDvd", None),
        };
        let structural = {
            let (h, args) = self.int_head(i);
            match cls {
                None => h == base && args.is_empty(),
                Some(c) => {
                    h == c && args.len() == 2 && {
                        let (h2, a2) = self.int_head(args[1]);
                        h2 == base && a2.is_empty()
                    }
                }
            }
        };
        if structural {
            return true;
        }
        let inst = self.mk_const_app(base, &[], &[]);
        let inst = match cls {
            None => inst,
            Some(c) => {
                let int = self.lin_int_ty();
                self.mk_const_app(c, &[crate::level::LevelStore::ZERO], &[int, inst])
            }
        };
        self.is_nat_inst(i, inst)
    }

    /// Lean's `getOfNatValue? e ``Int`.
    fn int_of_nat_value(&mut self, e: Expr) -> R<Option<BigInt>> {
        let (h, args) = self.int_head(e);
        if h != "OfNat.ofNat" || args.len() != 3 {
            return Ok(None);
        }
        let ty = self.m.with_transparency(crate::meta::Transparency::Default, |m| m.whnf(args[0]))?;
        let head = self.m.st_ref().app_fn(ty);
        if !self.is_const_named(head, "Int") {
            return Ok(None);
        }
        let n = self.m.st().strip_mdata(args[1]);
        Ok(match self.m.st_ref().get(n) {
            E::Nat(k) => Some(BigInt::from(k)),
            E::BigNat(i) => Some(BigInt::from(self.m.st_ref().ex.bignats[i as usize].clone())),
            _ => None,
        })
    }

    /// Lean's `getIntValue?`: `OfNat.ofNat Int n _`, or its `Neg.neg`.
    fn lin_int_value(&mut self, e: Expr) -> R<Option<BigInt>> {
        if let Some(n) = self.int_of_nat_value(e)? {
            return Ok(Some(n));
        }
        let (h, args) = self.int_head(e);
        if h != "Neg.neg" || args.len() != 3 {
            return Ok(None);
        }
        Ok(self.int_of_nat_value(args[2])?.map(|n| -n))
    }

    /// `Int`'s `ToLinear.toLinearExpr`.
    fn int_to_linear(&mut self, e: Expr, atoms: &mut Vec<Expr>) -> R<IExpr> {
        match self.m.st_ref().get(e) {
            E::MData(_, x) => return self.int_to_linear(x, atoms),
            E::App(..) | E::MVar(_) => {}
            _ => return Ok(self.int_var(e, atoms)),
        }
        let (h, args) = self.int_head(e);
        let bin = |me: &mut Self, a: Expr, b: Expr, atoms: &mut Vec<Expr>| -> R<(Box<IExpr>, Box<IExpr>)> {
            let a = me.int_to_linear(a, atoms)?;
            Ok((Box::new(a), Box::new(me.int_to_linear(b, atoms)?)))
        };
        Ok(match (h.as_str(), args.len()) {
            ("OfNat.ofNat", 3) => match self.lin_int_value(e)? {
                Some(n) => IExpr::Num(n),
                None => self.int_var(e, atoms),
            },
            ("Int.neg", 1) => IExpr::Neg(Box::new(self.int_to_linear(args[0], atoms)?)),
            ("Neg.neg", 3) if self.is_int_inst(args[1], IntInst::Neg) => IExpr::Neg(Box::new(self.int_to_linear(args[2], atoms)?)),
            ("Int.add", 2) => {
                let (a, b) = bin(self, args[0], args[1], atoms)?;
                IExpr::Add(a, b)
            }
            ("Add.add", 4) if self.is_int_inst(args[1], IntInst::Add) => {
                let (a, b) = bin(self, args[2], args[3], atoms)?;
                IExpr::Add(a, b)
            }
            ("HAdd.hAdd", 6) if self.is_int_inst(args[3], IntInst::HAdd) => {
                let (a, b) = bin(self, args[4], args[5], atoms)?;
                IExpr::Add(a, b)
            }
            ("Int.sub", 2) => {
                let (a, b) = bin(self, args[0], args[1], atoms)?;
                IExpr::Sub(a, b)
            }
            ("Sub.sub", 4) if self.is_int_inst(args[1], IntInst::Sub) => {
                let (a, b) = bin(self, args[2], args[3], atoms)?;
                IExpr::Sub(a, b)
            }
            ("HSub.hSub", 6) if self.is_int_inst(args[3], IntInst::HSub) => {
                let (a, b) = bin(self, args[4], args[5], atoms)?;
                IExpr::Sub(a, b)
            }
            ("Int.mul", 2) => self.int_linear_mul(e, args[0], args[1], atoms)?,
            ("Mul.mul", 4) if self.is_int_inst(args[1], IntInst::Mul) => self.int_linear_mul(e, args[2], args[3], atoms)?,
            ("HMul.hMul", 6) if self.is_int_inst(args[3], IntInst::HMul) => self.int_linear_mul(e, args[4], args[5], atoms)?,
            _ => self.int_var(e, atoms),
        })
    }

    fn int_var(&mut self, e: Expr, atoms: &mut Vec<Expr>) -> IExpr {
        match self.add_as_var(e, atoms) {
            LExpr::Var(i) => IExpr::Var(i),
            _ => unreachable!(),
        }
    }

    fn int_linear_mul(&mut self, e: Expr, a: Expr, b: Expr, atoms: &mut Vec<Expr>) -> R<IExpr> {
        if let Some(k) = self.lin_int_value(a)? {
            return Ok(IExpr::MulL(k, Box::new(self.int_to_linear(b, atoms)?)));
        }
        if let Some(k) = self.lin_int_value(b)? {
            return Ok(IExpr::MulR(Box::new(self.int_to_linear(a, atoms)?), k));
        }
        Ok(self.int_var(e, atoms))
    }

    /// `Int`'s `ToLinear.eqCnstr?`: `a = b` over `Int`, unless it relates two atoms or an atom and a numeral.
    fn int_eq_cnstr(&mut self, e: Expr, atoms: &mut Vec<Expr>) -> R<Option<(IExpr, IExpr)>> {
        let (h, args) = self.int_head(e);
        if h != "Eq" || args.len() != 3 {
            return Ok(None);
        }
        let ty = self.cleanup_annotations(args[0]);
        if !self.is_const_named(ty, "Int") {
            return Ok(None);
        }
        let a = self.int_to_linear(args[1], atoms)?;
        let b = self.int_to_linear(args[2], atoms)?;
        Ok(match (&a, &b) {
            (IExpr::Var(_), IExpr::Var(_)) | (IExpr::Var(_), IExpr::Num(_)) | (IExpr::Num(_), IExpr::Var(_)) => None,
            _ => Some((a, b)),
        })
    }

    /// `Int`'s `ToLinear.leCnstr?`: `a ≤ b` (`a < b` as `a + 1 ≤ b`) over `Int`.
    fn int_le_cnstr(&mut self, e: Expr, atoms: &mut Vec<Expr>) -> R<Option<(IExpr, IExpr)>> {
        let (h, args) = self.int_head(e);
        let add_one = |a: IExpr| IExpr::Add(Box::new(a), Box::new(IExpr::Num(BigInt::one())));
        let (a, b, lt) = match (h.as_str(), args.len()) {
            ("Int.le", 2) => (args[0], args[1], false),
            ("Int.lt", 2) => (args[0], args[1], true),
            ("LE.le", 4) if self.is_int_inst(args[1], IntInst::Le) => (args[2], args[3], false),
            ("LT.lt", 4) if self.is_int_inst(args[1], IntInst::Lt) => (args[2], args[3], true),
            ("GE.ge", 4) if self.is_int_inst(args[1], IntInst::Le) => (args[3], args[2], false),
            ("GT.gt", 4) if self.is_int_inst(args[1], IntInst::Lt) => (args[3], args[2], true),
            _ => return Ok(None),
        };
        let a = self.int_to_linear(a, atoms)?;
        let b = self.int_to_linear(b, atoms)?;
        Ok(Some((if lt { add_one(a) } else { a }, b)))
    }

    /// `Int`'s `ToLinear.dvdCnstr?`: `k ∣ b` over `Int` with a numeral `k`.
    fn int_dvd_cnstr(&mut self, e: Expr, atoms: &mut Vec<Expr>) -> R<Option<(BigInt, IExpr)>> {
        let (h, args) = self.int_head(e);
        if h != "Dvd.dvd" || args.len() != 4 || !self.is_int_inst(args[1], IntInst::Dvd) {
            return Ok(None);
        }
        let k = crate::or_none!(self.lin_int_value(args[2])?);
        Ok(Some((k, self.int_to_linear(args[3], atoms)?)))
    }

    /// The atoms in decreasing `Expr.lt` order (`sortExprs (lt := false)`), `es` renumbered accordingly; unsorted
    /// when there is at most one.
    fn int_sort(&mut self, atoms: Vec<Expr>, es: &mut [&mut IExpr]) -> Vec<Expr> {
        if atoms.len() <= 1 {
            return atoms;
        }
        let (atoms, perm) = self.sort_atoms_by(atoms, true);
        for e in es.iter_mut() {
            **e = e.apply_perm(&perm);
        }
        atoms
    }

    /// `ToExpr Int.Internal.Linear.Expr` (`ofLinearExpr`).
    fn iexpr_reflect(&mut self, e: &IExpr) -> Expr {
        let c = |s: &str| format!("Int.Internal.Linear.Expr.{s}");
        match e {
            IExpr::Num(v) => {
                let v = self.mk_int_lit(v);
                self.mk_const_app(&c("num"), &[], &[v])
            }
            IExpr::Var(i) => {
                let i = self.mk_nat_lit(*i);
                self.mk_const_app(&c("var"), &[], &[i])
            }
            IExpr::Neg(a) => {
                let a = self.iexpr_reflect(a);
                self.mk_const_app(&c("neg"), &[], &[a])
            }
            IExpr::Add(a, b) | IExpr::Sub(a, b) => {
                let (a2, b2) = (self.iexpr_reflect(a), self.iexpr_reflect(b));
                self.mk_const_app(&c(if matches!(e, IExpr::Add(..)) { "add" } else { "sub" }), &[], &[a2, b2])
            }
            IExpr::MulL(k, a) => {
                let (k, a) = (self.mk_int_lit(k), self.iexpr_reflect(a));
                self.mk_const_app(&c("mulL"), &[], &[k, a])
            }
            IExpr::MulR(a, k) => {
                let (a, k) = (self.iexpr_reflect(a), self.mk_int_lit(k));
                self.mk_const_app(&c("mulR"), &[], &[a, k])
            }
        }
    }

    /// `ToExpr Int.Internal.Linear.Poly` (`ofPoly`).
    fn ipoly_reflect(&mut self, p: &IPoly) -> Expr {
        let k = self.mk_int_lit(&p.k);
        let mut r = self.mk_const_app("Int.Internal.Linear.Poly.num", &[], &[k]);
        for (k, x) in p.mons.iter().rev() {
            let (k, x) = (self.mk_int_lit(k), self.mk_nat_lit(*x));
            r = self.mk_const_app("Int.Internal.Linear.Poly.add", &[], &[k, x, r]);
        }
        r
    }

    /// `Int.Internal.Linear.Expr.denoteExpr`: the term over the atoms.
    fn iexpr_denote(&mut self, atoms: &[Expr], e: &IExpr) -> Expr {
        match e {
            IExpr::Num(v) => self.mk_int_lit(v),
            IExpr::Var(x) => atoms[*x as usize],
            IExpr::Neg(a) => {
                let a = self.iexpr_denote(atoms, a);
                self.mk_int_neg(a)
            }
            IExpr::Add(a, b) => {
                let (a, b) = (self.iexpr_denote(atoms, a), self.iexpr_denote(atoms, b));
                self.mk_int_add(a, b)
            }
            IExpr::Sub(a, b) => {
                let (a, b) = (self.iexpr_denote(atoms, a), self.iexpr_denote(atoms, b));
                self.mk_int_sub(a, b)
            }
            IExpr::MulL(k, a) => {
                let (k, a) = (self.mk_int_lit(k), self.iexpr_denote(atoms, a));
                self.mk_int_mul(k, a)
            }
            IExpr::MulR(a, k) => {
                let (a, k) = (self.iexpr_denote(atoms, a), self.mk_int_lit(k));
                self.mk_int_mul(a, k)
            }
        }
    }

    /// `Int.Internal.Linear.Poly.denoteExpr`.
    pub(in crate::elab) fn ipoly_denote(&mut self, atoms: &[Expr], p: &IPoly) -> Expr {
        let mut r: Option<Expr> = None;
        for (k, x) in &p.mons {
            let m = if k.is_one() {
                atoms[*x as usize]
            } else {
                let k = self.mk_int_lit(k);
                self.mk_int_mul(k, atoms[*x as usize])
            };
            r = Some(match r {
                None => m,
                Some(r) => self.mk_int_add(r, m),
            });
        }
        match r {
            None => self.mk_int_lit(&p.k),
            Some(r) if p.k.is_zero() => r,
            Some(r) => {
                let k = self.mk_int_lit(&p.k);
                self.mk_int_add(r, k)
            }
        }
    }

    /// `thm ctx args… eagerReflBoolTrue` stated as `lhs = rhs` (`mkExpectedPropHint`).
    fn int_cert(&mut self, thm: &str, atoms: &[Expr], args: &[Expr], lhs: Expr, rhs: Expr) -> Expr {
        let mut all = vec![self.int_context_expr(atoms)];
        all.extend_from_slice(args);
        all.push(self.eager_refl_true());
        let p = self.mk_const_app(&format!("Int.Internal.Linear.{thm}"), &[], &all);
        self.prop_hint(p, lhs, rhs)
    }

    /// Lean's `Int.simpEq?`.
    fn simp_int_eq(&mut self, e: Expr) -> R<Option<(Expr, Expr)>> {
        let mut atoms = Vec::new();
        let Some((mut a, mut b)) = self.int_eq_cnstr(e, &mut atoms)? else { return Ok(None) };
        let atoms = self.int_sort(atoms, &mut [&mut a, &mut b]);
        let (da, db) = (self.iexpr_denote(&atoms, &a), self.iexpr_denote(&atoms, &b));
        let e = self.mk_int_eq(da, db);
        let p = a.clone().sub(b.clone()).norm();
        let (ra, rb) = (self.iexpr_reflect(&a), self.iexpr_reflect(&b));
        if p.is_unsat_eq() || p.is_valid_eq() {
            let (r, thm) = if p.is_unsat_eq() { ("False", "eq_eq_false") } else { ("True", "eq_eq_true") };
            let r = self.mk_const_app(r, &[], &[]);
            return Ok(Some((r, self.int_cert(thm, &atoms, &[ra, rb], e, r))));
        }
        if p.to_expr() == a && b == IExpr::Num(BigInt::zero()) {
            return Ok(None);
        }
        let one = BigInt::one();
        if let [(k1, x), (k2, y)] = &p.mons[..]
            && k1.is_one()
            && *k2 == -&one
            && p.k.is_zero()
        {
            let r = self.mk_int_eq(atoms[*x as usize], atoms[*y as usize]);
            if r == e {
                return Ok(None);
            }
            let (x, y) = (self.mk_nat_lit(*x), self.mk_nat_lit(*y));
            return Ok(Some((r, self.int_cert("norm_eq_var", &atoms, &[ra, rb, x, y], e, r))));
        }
        if let [(k1, x)] = &p.mons[..]
            && k1.is_one()
        {
            let k = self.mk_int_lit(&-&p.k);
            let r = self.mk_int_eq(atoms[*x as usize], k);
            if r == e {
                return Ok(None);
            }
            let x = self.mk_nat_lit(*x);
            return Ok(Some((r, self.int_cert("norm_eq_var_const", &atoms, &[ra, rb, x, k], e, r))));
        }
        let k = p.gcd_coeffs_nat();
        if k.is_one() {
            let (d, z) = (self.ipoly_denote(&atoms, &p), self.mk_int_lit(&BigInt::zero()));
            let r = self.mk_int_eq(d, z);
            let rp = self.ipoly_reflect(&p);
            return Ok(Some((r, self.int_cert("norm_eq", &atoms, &[ra, rb, rp], e, r))));
        }
        let kl = self.mk_int_lit(&k);
        if emod(&p.k, &k).is_zero() {
            let p = p.div(&k);
            let (d, z) = (self.ipoly_denote(&atoms, &p), self.mk_int_lit(&BigInt::zero()));
            let r = self.mk_int_eq(d, z);
            let rp = self.ipoly_reflect(&p);
            return Ok(Some((r, self.int_cert("norm_eq_coeff", &atoms, &[ra, rb, rp, kl], e, r))));
        }
        let r = self.mk_const_app("False", &[], &[]);
        Ok(Some((r, self.int_cert("eq_eq_false_of_divCoeff", &atoms, &[ra, rb, kl], e, r))))
    }

    /// Lean's `Int.simpLe?`; `check_if_modified` leaves a `≤` already in normal form alone.
    fn simp_int_le(&mut self, e: Expr, check_if_modified: bool) -> R<Option<(Expr, Expr)>> {
        let head = self.m.st_ref().app_fn(e);
        let check_if_modified = check_if_modified && self.is_const_named(head, "LE.le");
        let mut atoms = Vec::new();
        let Some((mut a, mut b)) = self.int_le_cnstr(e, &mut atoms)? else { return Ok(None) };
        let atoms = self.int_sort(atoms, &mut [&mut a, &mut b]);
        let (da, db) = (self.iexpr_denote(&atoms, &a), self.iexpr_denote(&atoms, &b));
        let e = self.mk_int_le(da, db);
        let p = a.clone().sub(b.clone()).norm();
        let (ra, rb) = (self.iexpr_reflect(&a), self.iexpr_reflect(&b));
        if p.is_unsat_le() || p.is_valid_le() {
            let (r, thm) = if p.is_unsat_le() { ("False", "le_eq_false") } else { ("True", "le_eq_true") };
            let r = self.mk_const_app(r, &[], &[]);
            return Ok(Some((r, self.int_cert(thm, &atoms, &[ra, rb], e, r))));
        }
        if check_if_modified && p.to_expr() == a && b == IExpr::Num(BigInt::zero()) {
            return Ok(None);
        }
        let k = p.gcd_coeffs_nat();
        if k.is_one() {
            let (d, z) = (self.ipoly_denote(&atoms, &p), self.mk_int_lit(&BigInt::zero()));
            let r = self.mk_int_le(d, z);
            let rp = self.ipoly_reflect(&p);
            return Ok(Some((r, self.int_cert("norm_le", &atoms, &[ra, rb, rp], e, r))));
        }
        let tight = !emod(&p.k, &k).is_zero();
        let p = p.div(&k);
        let (d, z) = (self.ipoly_denote(&atoms, &p), self.mk_int_lit(&BigInt::zero()));
        let r = self.mk_int_le(d, z);
        let (rp, kl) = (self.ipoly_reflect(&p), self.mk_int_lit(&k));
        let thm = if tight { "norm_le_coeff_tight" } else { "norm_le_coeff" };
        Ok(Some((r, self.int_cert(thm, &atoms, &[ra, rb, rp, kl], e, r))))
    }

    /// Lean's `Int.simpRel?`: a negated order first turned into a `≤`.
    fn simp_int_rel(&mut self, e: Expr) -> R<Option<(Expr, Expr)>> {
        let (h, args) = self.arith_head(e);
        if h != "Not" || args.len() != 1 {
            return self.simp_int_le(e, true);
        }
        let (h2, a) = self.int_head(args[0]);
        if a.len() != 4 || !matches!(h2.as_str(), "LE.le" | "GE.ge" | "LT.lt" | "GT.gt") {
            return Ok(None);
        }
        let ty = self.cleanup_annotations(a[0]);
        if !self.is_const_named(ty, "Int") {
            return Ok(None);
        }
        let (x, y) = (a[2], a[3]);
        let (e_new, thm) = match h2.as_str() {
            "LE.le" => {
                let one = self.mk_int_lit(&BigInt::one());
                let s = self.mk_int_add(y, one);
                (self.mk_int_le(s, x), "Int.not_le_eq")
            }
            "GE.ge" => {
                let one = self.mk_int_lit(&BigInt::one());
                let s = self.mk_int_add(x, one);
                (self.mk_int_le(s, y), "Int.not_ge_eq")
            }
            "LT.lt" => (self.mk_int_le(y, x), "Int.not_lt_eq"),
            _ => (self.mk_int_le(x, y), "Int.not_gt_eq"),
        };
        let h1 = self.mk_const_app(thm, &[], &[x, y]);
        match self.simp_int_le(e_new, false)? {
            None => Ok(Some((e_new, h1))),
            Some((e2, h2)) => {
                let one = self.m.st().lv.one();
                let prop = self.m.st().sort(crate::level::LevelStore::ZERO);
                let h = self.mk_const_app("Eq.trans", &[one], &[prop, e, e_new, e2, h1, h2]);
                Ok(Some((e2, h)))
            }
        }
    }

    /// Lean's `Int.simpDvd?`.
    fn simp_int_dvd(&mut self, e: Expr) -> R<Option<(Expr, Expr)>> {
        let mut atoms = Vec::new();
        let Some((d, mut le)) = self.int_dvd_cnstr(e, &mut atoms)? else { return Ok(None) };
        let atoms = self.int_sort(atoms, &mut [&mut le]);
        if d.is_zero() {
            return Ok(None);
        }
        let (dl, de) = (self.mk_int_lit(&d), self.iexpr_denote(&atoms, &le));
        let lhs = self.mk_int_dvd(dl, de);
        let p = le.norm();
        let g = p.gcd_coeffs(&d);
        let rl = self.iexpr_reflect(&le);
        if !emod(&p.k, &g).is_zero() {
            let r = self.mk_const_app("False", &[], &[]);
            return Ok(Some((r, self.int_cert("dvd_eq_false", &atoms, &[dl, rl], lhs, r))));
        }
        let p = p.div(&g);
        let d2 = ediv(&d, &g);
        if le == p.to_expr() {
            return Ok(None);
        }
        let (d2l, pd) = (self.mk_int_lit(&d2), self.ipoly_denote(&atoms, &p));
        let rhs = self.mk_int_dvd(d2l, pd);
        let rp = self.ipoly_reflect(&p);
        let h = if g.is_one() {
            self.int_cert("norm_dvd", &atoms, &[dl, rl, rp], lhs, rhs)
        } else {
            let gl = self.mk_int_lit(&g);
            self.int_cert("norm_dvd_gcd", &atoms, &[dl, rl, d2l, rp, gl], lhs, rhs)
        };
        Ok(Some((rhs, h)))
    }

    /// Lean's `Int.simpExpr?`.
    fn simp_int_expr(&mut self, input: Expr) -> R<Option<(Expr, Expr)>> {
        let mut atoms = Vec::new();
        let mut e = self.int_to_linear(input, &mut atoms)?;
        let atoms = self.int_sort(atoms, &mut [&mut e]);
        let p = e.norm();
        if p.to_expr() == e {
            return Ok(None);
        }
        let (re, rp) = (self.iexpr_reflect(&e), self.ipoly_reflect(&p));
        let cx = self.int_context_expr(&atoms);
        let refl = self.eager_refl_true();
        let h = self.mk_const_app("Int.Internal.Linear.Expr.eq_of_norm_eq", &[], &[cx, re, rp, refl]);
        let lhs = self.iexpr_denote(&atoms, &e);
        let rhs = self.ipoly_denote(&atoms, &p);
        let eq = self.mk_int_eq(lhs, rhs);
        let h = self.mk_const_app("id", &[crate::level::LevelStore::ZERO], &[eq, h]);
        Ok(Some((rhs, h)))
    }
}


#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Env, Store};
    use crate::meta::Meta;

    #[test]
    fn nat_linear_expr_uses_of_nat_literals() {
        let mut e = Elab::new(Meta::new(Store::empty(), Env::from_consts(vec![]), Default::default()));
        let zero = e.mk_nat_lit(0);
        let two = e.mk_nat_lit(2);
        let three = e.mk_nat_lit(3);

        let v = e.lexpr_to_expr(&LExpr::Var(0));
        let expected_v = e.mk_const_app("Nat.Internal.Linear.Expr.var", &[], &[zero]);
        assert_eq!(v, expected_v);

        let n = e.lexpr_to_expr(&LExpr::Num(Coeff::Small(2)));
        let expected_n = e.mk_const_app("Nat.Internal.Linear.Expr.num", &[], &[two]);
        assert_eq!(n, expected_n);

        let ml = e.lexpr_to_expr(&LExpr::MulL(Coeff::Small(3), Box::new(LExpr::Var(0))));
        let expected_ml = e.mk_const_app("Nat.Internal.Linear.Expr.mulL", &[], &[three, expected_v]);
        assert_eq!(ml, expected_ml);

        let mr = e.lexpr_to_expr(&LExpr::MulR(Box::new(LExpr::Var(0)), Coeff::Small(3)));
        let expected_mr = e.mk_const_app("Nat.Internal.Linear.Expr.mulR", &[], &[expected_v, three]);
        assert_eq!(mr, expected_mr);
    }
}
