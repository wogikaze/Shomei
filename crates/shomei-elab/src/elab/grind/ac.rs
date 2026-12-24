//! Associative operators (`Lean/Meta/Tactic/Grind/AC`): the equations between words over an associative operator, which
//! may commute, be idempotent and have a unit, are completed to a set of rewriting rules, and the disequalities and the
//! terms are simplified with it.
#![forbid(unsafe_code)]
use super::arith::alg::Alg;
use super::solvers::Checked;
use super::{Grind, Solver};
use crate::core::Core;
use crate::elab::Elab;
use crate::expr::{E, Expr};
use crate::level::Level;
use crate::meta::{MKind, R, err};
use rustc_hash::FxHashMap;
use std::collections::BTreeMap;
use std::sync::Arc;

pub(in crate::elab) type Var = u32;

/// `AC.Expr`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::elab) enum AE {
    Var(Var),
    Op(Arc<AE>, Arc<AE>),
}

/// `AC.Seq`: a word, never empty.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(in crate::elab) struct Seq(pub Vec<Var>);

/// `SubseqResult` and `SubsetResult`: what is left around the part found.
enum Found {
    Exact,
    /// Before and after it.
    Around(Vec<Var>, Vec<Var>),
    /// The rest, the operator being commutative.
    Rest(Vec<Var>),
}

impl AE {
    /// `Expr.toSeq`.
    fn to_seq(&self) -> Seq {
        fn go(e: &AE, out: &mut Vec<Var>) {
            match e {
                AE::Var(x) => out.push(*x),
                AE::Op(a, b) => {
                    go(a, out);
                    go(b, out);
                }
            }
        }
        let mut out = vec![];
        go(self, &mut out);
        Seq(out)
    }
}

impl Seq {
    /// `Seq.compare`: the length, then the letters.
    fn cmp(&self, o: &Seq) -> std::cmp::Ordering {
        self.0.len().cmp(&o.0.len()).then_with(|| self.0.cmp(&o.0))
    }
    /// `Seq.erase0`.
    fn erase0(&self) -> Seq {
        let v: Vec<Var> = self.0.iter().copied().filter(|&x| x != 0).collect();
        Seq(if v.is_empty() { vec![0] } else { v })
    }
    /// `Seq.eraseDup`.
    fn erase_dup(&self) -> Seq {
        let mut v = self.0.clone();
        v.dedup();
        Seq(v)
    }
    fn sort(mut self) -> Seq {
        self.0.sort_unstable();
        self
    }
    fn concat(a: &[Var], b: &[Var]) -> Seq {
        Seq([a, b].concat())
    }
    /// `Seq.union` of sorted words.
    fn union(a: &[Var], b: &[Var]) -> Seq {
        Seq::concat(a, b).sort()
    }
    /// `Seq.subseq`.
    fn subseq(&self, s: &Seq) -> Option<Found> {
        let (n, m) = (self.0.len(), s.0.len());
        let i = (0..(m + 1).saturating_sub(n)).find(|&i| s.0[i..i + n] == self.0[..])?;
        Some(if n == m { Found::Exact } else { Found::Around(s.0[..i].to_vec(), s.0[i + n..].to_vec()) })
    }
    /// `Seq.subset`.
    fn subset(&self, s: &Seq) -> Option<Found> {
        let mut rest = vec![];
        let mut i = 0;
        for &y in &s.0 {
            match self.0.get(i) {
                Some(&x) if x == y => i += 1,
                Some(&x) if x < y => return None,
                _ => rest.push(y),
            }
        }
        if i < self.0.len() {
            return None;
        }
        Some(if rest.is_empty() { Found::Exact } else { Found::Rest(rest) })
    }
    /// `Seq.sharesVar`, which reads both words as sorted ones.
    fn shares_var(&self, o: &Seq) -> bool {
        let (a, b) = (&self.0, &o.0);
        let (mut i, mut j) = (0, 0);
        loop {
            if a[i] == b[j] {
                return true;
            }
            match (i + 1 == a.len(), j + 1 == b.len()) {
                (true, true) => return false,
                (true, false) => j += 1,
                (false, true) => i += 1,
                (false, false) if a[i] < b[j] => i += 1,
                (false, false) => j += 1,
            }
        }
    }
    /// `Seq.superposeAC?`: what only the first has, what both have, what only the second has.
    fn superpose_ac(&self, o: &Seq) -> Option<(Seq, Seq, Seq)> {
        let (a, b) = (&self.0, &o.0);
        let (mut r1, mut c, mut r2) = (vec![], vec![], vec![]);
        let (mut i, mut j) = (0, 0);
        while i < a.len() && j < b.len() {
            match a[i].cmp(&b[j]) {
                std::cmp::Ordering::Equal => {
                    c.push(a[i]);
                    i += 1;
                    j += 1;
                }
                std::cmp::Ordering::Less => {
                    r1.push(a[i]);
                    i += 1;
                }
                std::cmp::Ordering::Greater => {
                    r2.push(b[j]);
                    j += 1;
                }
            }
        }
        r1.extend_from_slice(&a[i..]);
        r2.extend_from_slice(&b[j..]);
        (!r1.is_empty() && !c.is_empty() && !r2.is_empty()).then(|| (Seq(r1), Seq(c), Seq(r2)))
    }
    /// `Seq.superpose?`: `(p, c, s)` with `self = p ++ c` and `o = c ++ s`.
    fn superpose(&self, o: &Seq) -> Option<(Seq, Seq, Seq)> {
        let i = (1..self.0.len()).find(|&i| o.0.starts_with(&self.0[i..]))?;
        let n = self.0.len() - i;
        (n < o.0.len()).then(|| (Seq(self.0[..i].to_vec()), Seq(self.0[i..].to_vec()), Seq(o.0[n..].to_vec())))
    }
}

/// `EqCnstr`, or `DiseqCnstr` when `ne`.
#[derive(Clone, Debug)]
pub(in crate::elab) struct Cn {
    pub lhs: Seq,
    pub rhs: Seq,
    pub h: H,
    pub id: u32,
    pub ne: bool,
}

/// `EqCnstrProof` and `DiseqCnstrProof`; the flag of the simplifications is whether they are of the left side.
#[derive(Clone, Debug)]
pub(in crate::elab) enum H {
    Core(Expr, Expr, AE, AE),
    EraseDup(Arc<Cn>),
    Erase0(Arc<Cn>),
    Swap(Arc<Cn>),
    SimpExact(bool, Arc<Cn>, Arc<Cn>),
    SimpAc(bool, Seq, Arc<Cn>, Arc<Cn>),
    SimpSuffix(bool, Seq, Arc<Cn>, Arc<Cn>),
    SimpPrefix(bool, Seq, Arc<Cn>, Arc<Cn>),
    SimpMiddle(bool, Seq, Seq, Arc<Cn>, Arc<Cn>),
    SuperposeAc(Seq, Seq, Seq, Arc<Cn>, Arc<Cn>),
    Superpose(Seq, Seq, Seq, Arc<Cn>, Arc<Cn>),
    AcIdempotent(Var, Arc<Cn>),
    HeadIdempotent(Var, Arc<Cn>),
    TailIdempotent(Var, Arc<Cn>),
    Refl(Seq),
    EraseDupRhs(Arc<Cn>),
    Erase0Rhs(Arc<Cn>),
}

/// The part of `Struct` that never changes.
#[derive(Clone, Debug)]
pub(in crate::elab) struct OpInfo {
    pub ty: Expr,
    pub u: Level,
    pub op: Expr,
    pub assoc: Expr,
    pub comm: Option<Expr>,
    pub idempotent: Option<Expr>,
    pub neutral: Option<Expr>,
}

/// `Struct`.
#[derive(Clone, Debug)]
pub(in crate::elab) struct OpState {
    pub i: Arc<OpInfo>,
    next_id: u32,
    pub vars: Vec<Expr>,
    var_of: FxHashMap<Expr, Var>,
    denote: FxHashMap<Expr, AE>,
    entries: Vec<(Expr, AE)>,
    /// By the length of the left side, then the age.
    queue: BTreeMap<(usize, u32), Arc<Cn>>,
    basis: Vec<Arc<Cn>>,
    diseqs: Vec<Arc<Cn>>,
    recheck: bool,
}

/// `AC.State`.
#[derive(Clone, Debug, Default)]
pub(in crate::elab) struct AcState {
    pub ops: Vec<OpState>,
    op_of: FxHashMap<Expr, Option<usize>>,
    /// The operators a term is of, in their order.
    term_ops: FxHashMap<Expr, Vec<usize>>,
    steps: u64,
}

/// What an equality is propagated from (`EqData`).
struct EqData {
    e: Expr,
    r: AE,
    c: Arc<Cn>,
}

impl Cn {
    fn with(self: &Arc<Cn>, lhs: Seq, rhs: Seq, h: H) -> Arc<Cn> {
        Arc::new(Cn { lhs, rhs, h, id: self.id, ne: self.ne })
    }
    /// `cleanup`: `eraseDup` and `erase0`.
    fn cleanup(self: Arc<Cn>, i: &OpInfo) -> Arc<Cn> {
        let mut c = self.dedup(i);
        if i.neutral.is_some() {
            let (l, r) = (c.lhs.erase0(), c.rhs.erase0());
            if l != c.lhs || r != c.rhs {
                c = c.with(l, r, H::Erase0(c.clone()));
            }
        }
        c
    }
    /// `eraseDup`.
    fn dedup(self: Arc<Cn>, i: &OpInfo) -> Arc<Cn> {
        if i.idempotent.is_none() {
            return self;
        }
        let (l, r) = (self.lhs.erase_dup(), self.rhs.erase_dup());
        if l == self.lhs && r == self.rhs { self } else { self.with(l, r, H::EraseDup(self.clone())) }
    }
    /// `simplifyLhsWithA`, `simplifyLhsWithAC` and those of the right side: `self` with the side on which the left side of
    /// `d` was found rewritten.
    fn rewrite(self: &Arc<Cn>, d: &Arc<Cn>, f: Found, left: bool) -> Arc<Cn> {
        let (d1, c1) = (d.clone(), self.clone());
        let (s, h) = match f {
            Found::Exact => (d.rhs.clone(), H::SimpExact(left, d1, c1)),
            Found::Rest(r) => (Seq::union(&d.rhs.0, &r), H::SimpAc(left, Seq(r), d1, c1)),
            Found::Around(p, s) if p.is_empty() => (Seq::concat(&d.rhs.0, &s), H::SimpPrefix(left, Seq(s), d1, c1)),
            Found::Around(p, s) if s.is_empty() => (Seq::concat(&p, &d.rhs.0), H::SimpSuffix(left, Seq(p), d1, c1)),
            Found::Around(p, s) => (Seq([&p[..], &d.rhs.0, &s].concat()), H::SimpMiddle(left, Seq(p), Seq(s), d1, c1)),
        };
        if left { self.with(s, self.rhs.clone(), h) } else { self.with(self.lhs.clone(), s, h) }
    }
    /// `EqCnstr.orient`.
    fn orient(self: Arc<Cn>) -> Arc<Cn> {
        if self.rhs.cmp(&self.lhs).is_gt() { self.with(self.rhs.clone(), self.lhs.clone(), H::Swap(self.clone())) } else { self }
    }
}

impl OpState {
    /// `findSimpA?` and `findSimpAC?`.
    fn find(&self, s: &Seq) -> Option<(Arc<Cn>, Found)> {
        self.basis.iter().find_map(|c| Some((c.clone(), self.part(&c.lhs, s)?)))
    }
    fn part(&self, a: &Seq, s: &Seq) -> Option<Found> {
        if self.i.comm.is_some() { a.subset(s) } else { a.subseq(s) }
    }
    /// `norm`.
    fn norm(&self, e: &AE) -> Seq {
        let mut s = e.to_seq();
        if self.i.neutral.is_some() {
            s = s.erase0();
        }
        if self.i.comm.is_some() { s.sort() } else { s }
    }
    /// `mkEqCnstr`.
    fn eq(&mut self, lhs: Seq, rhs: Seq, h: H) -> Arc<Cn> {
        let id = self.next_id;
        self.next_id += 1;
        Arc::new(Cn { lhs, rhs, h, id, ne: false })
    }
    /// `addToQueue`.
    fn enqueue(&mut self, c: Arc<Cn>) {
        self.queue.entry((c.lhs.0.len(), c.id)).or_insert(c);
    }
    /// `addToQueue'`.
    fn enqueue0(&mut self, c: Arc<Cn>) {
        let c = if self.i.neutral.is_some() && c.rhs.0.contains(&0) {
            c.with(c.lhs.erase0(), c.rhs.erase0(), H::Erase0(c.clone()))
        } else {
            c
        };
        self.enqueue(c);
    }
    /// `superposeA`.
    fn superpose_a(&mut self, a: &Arc<Cn>, b: &Arc<Cn>) {
        if let Some((p, c, s)) = a.lhs.superpose(&b.lhs) {
            let (l, r) = (Seq::concat(&a.rhs.0, &s.0), Seq::concat(&p.0, &b.rhs.0));
            let c = self.eq(l, r, H::Superpose(p, c, s, a.clone(), b.clone()));
            self.enqueue(c);
        }
    }
    /// `asACExpr`.
    fn read(&self, e: Expr) -> Option<AE> {
        self.denote.get(&e).cloned().or_else(|| self.var_of.get(&e).map(|&x| AE::Var(x)))
    }
}

impl AcState {
    /// `addTermOpId`.
    fn add_term(&mut self, e: Expr, o: usize) {
        let ids = self.term_ops.entry(e).or_default();
        if let Err(i) = ids.binary_search(&o) {
            ids.insert(i, o);
        }
    }
}

impl<C: Core> Elab<C> {
    fn ac_max_steps(&self, g: &Grind) -> bool {
        g.g.ac.steps >= u64::from(g.cfg.ac_steps)
    }

    // `Util`.

    /// `isArithOpInOtherModules`.
    fn ac_arith_op(&mut self, g: &mut Grind, op: Expr) -> R<bool> {
        let (f, a) = self.m.st_ref().app_args(op);
        let n = &g.n;
        let arith = self.m.st_ref().const_name(f).is_some_and(|c| [n.hadd, n.hmul, n.hsub, n.hdiv, n.hpow].contains(&c));
        if !g.cfg.ring || !arith || a.len() != 4 {
            return Ok(false);
        }
        Ok(matches!(self.ga_classify(g, a[1])?, Some(Alg::CommRing(_) | Alg::CommSemiring(_))))
    }

    /// `getOpId?`.
    fn ac_op(&mut self, g: &mut Grind, op: Expr) -> R<Option<usize>> {
        if let Some(&r) = g.g.ac.op_of.get(&op) {
            return Ok(r);
        }
        let r = self.ac_op_new(g, op)?;
        g.g.ac.op_of.insert(op, r);
        Ok(r)
    }

    fn ac_op_new(&mut self, g: &mut Grind, op: Expr) -> R<Option<usize>> {
        let f = self.m.st_ref().app_fn(op);
        if let Some(c) = self.m.st_ref().const_name(f) {
            let n = &g.n;
            let get_elem = self.m.n("GetElem.getElem");
            if [self.m.k().eq, n.and, n.or, n.iff, get_elem, n.of_nat, n.ite, n.dite, n.cond, n.lt, n.le].contains(&c) {
                return Ok(None);
            }
        }
        let t = self.gr_infer(g, op)?;
        let t = self.m.whnf(t)?;
        let E::Pi(_, _, ty, b) = self.m.st_ref().get(t) else { return Ok(None) };
        if self.has_loose(b) {
            return Ok(None);
        }
        let b = self.m.whnf(b)?;
        let E::Pi(_, _, ty2, ty3) = self.m.st_ref().get(b) else { return Ok(None) };
        if self.has_loose(ty3) || !self.m.is_def_eq(ty, ty2)? || !self.m.is_def_eq(ty, ty3)? || self.ac_arith_op(g, op)? {
            return Ok(None);
        }
        let u = self.m.get_level(ty)?;
        let mut class = |me: &mut Self, c: &str| {
            let c = me.mk_const_app(c, &[u], &[ty, op]);
            me.gr_synth(g, c)
        };
        let Some(assoc) = class(self, "Std.Associative")? else { return Ok(None) };
        let comm = class(self, "Std.Commutative")?;
        let idempotent = class(self, "Std.IdempotentOp")?;
        let neutral = self.ac_neutral(g, u, ty, op)?;
        let inst = match neutral {
            Some((i, e)) => {
                let e = self.gr_preprocess_light(g, e)?;
                let gen_ = g.g.generation(op);
                self.gr_internalize(g, e, gen_, None)?;
                Some((i, e))
            }
            None => None,
        };
        let o = g.g.ac.ops.len();
        let i = Arc::new(OpInfo { ty, u, op, assoc, comm, idempotent, neutral: inst.map(|n| n.0) });
        g.g.ac.ops.push(OpState {
            i,
            next_id: 0,
            vars: vec![],
            var_of: FxHashMap::default(),
            denote: FxHashMap::default(),
            entries: vec![],
            queue: BTreeMap::new(),
            basis: vec![],
            diseqs: vec![],
            recheck: false,
        });
        if let Some((_, e)) = inst {
            // The unit is the variable 0.
            self.ac_var(g, o, e)?;
        }
        Ok(Some(o))
    }

    /// The instance of `Std.LawfulIdentity`, and the unit it finds.
    fn ac_neutral(&mut self, g: &mut Grind, u: Level, ty: Expr, op: Expr) -> R<Option<(Expr, Expr)>> {
        let depth = self.m.enter_depth();
        let r = (|| {
            let e = self.m.new_mvar(ty, MKind::Natural);
            let c = self.mk_const_app("Std.LawfulIdentity", &[u], &[ty, op, e]);
            let Some(i) = self.gr_synth(g, c)? else { return Ok(None) };
            Ok(Some((self.m.instantiate_mvars(i), self.m.instantiate_mvars(e))))
        })();
        self.m.exit_depth(depth);
        r
    }

    /// `mkVar`.
    fn ac_var(&mut self, g: &mut Grind, o: usize, e: Expr) -> R<Var> {
        let s = &mut g.g.ac.ops[o];
        if let Some(&x) = s.var_of.get(&e) {
            return Ok(x);
        }
        let x = s.vars.len() as Var;
        s.vars.push(e);
        s.var_of.insert(e, x);
        g.g.ac.add_term(e, o);
        self.gr_mark_term(g, Solver::Ac, e)?;
        Ok(x)
    }

    // `Internalize`.

    /// The operator of a binary application, and the operands.
    fn ac_sides(&self, e: Expr) -> Option<(Expr, Expr, Expr)> {
        let st = self.m.st_ref();
        let E::App(f, b) = st.get(e) else { return None };
        let E::App(op, a) = st.get(f) else { return None };
        Some((op, a, b))
    }

    /// `reify`.
    fn ac_reify(&mut self, g: &mut Grind, o: usize, e: Expr) -> R<AE> {
        match self.ac_sides(e) {
            Some((op, a, b)) if op == g.g.ac.ops[o].i.op => self.with_inc_rec_depth(|me| {
                let a = me.ac_reify(g, o, a)?;
                let b = me.ac_reify(g, o, b)?;
                Ok(AE::Op(Arc::new(a), Arc::new(b)))
            }),
            _ => Ok(AE::Var(self.ac_var(g, o, e)?)),
        }
    }

    /// `AC.internalize`.
    pub(super) fn ac_internalize(&mut self, g: &mut Grind, e: Expr, parent: Option<Expr>) -> R<()> {
        if !g.cfg.ac {
            return Ok(());
        }
        let Some((op, ..)) = self.ac_sides(e) else { return Ok(()) };
        let Some(o) = self.ac_op(g, op)? else { return Ok(()) };
        if parent.and_then(|p| self.ac_sides(p)).is_some_and(|p| p.0 == op) || g.g.ac.ops[o].denote.contains_key(&e) {
            return Ok(());
        }
        let r = self.ac_reify(g, o, e)?;
        let s = &mut g.g.ac.ops[o];
        s.denote.insert(e, r.clone());
        s.entries.push((e, r));
        s.recheck = true;
        g.g.ac.add_term(e, o);
        self.gr_mark_term(g, Solver::Ac, e)
    }

    // `Eq`.

    /// `simplifyA` and `simplifyAC`: `c` with the rules of the basis.
    fn ac_simplify(&mut self, g: &mut Grind, o: usize, c: Arc<Cn>) -> Arc<Cn> {
        let i = g.g.ac.ops[o].i.clone();
        let mut c = c.cleanup(&i);
        loop {
            g.g.ac.steps += 1;
            if self.ac_max_steps(g) {
                return c;
            }
            let s = &g.g.ac.ops[o];
            let (d, f, left) = if let Some((d, f)) = s.find(&c.lhs) {
                (d, f, true)
            } else if let Some((d, f)) = s.find(&c.rhs) {
                (d, f, false)
            } else {
                return c;
            };
            c = c.rewrite(&d, f, left).cleanup(&i);
        }
    }

    /// `DiseqCnstr.assert`.
    fn ac_assert_diseq(&mut self, g: &mut Grind, o: usize, c: Arc<Cn>) -> R<()> {
        let i = g.g.ac.ops[o].i.clone();
        let c = self.ac_simplify(g, o, c.dedup(&i));
        if c.lhs == c.rhs {
            return self.ac_unsat(g, o, &c);
        }
        g.g.ac.ops[o].diseqs.push(c);
        Ok(())
    }

    /// `superposeWith`.
    fn ac_superpose(&mut self, g: &mut Grind, o: usize, c: &Arc<Cn>) -> R<()> {
        if c.lhs.0.len() == 1 {
            return Ok(());
        }
        let done = self.ac_max_steps(g);
        let s = &mut g.g.ac.ops[o];
        let (comm, idempotent) = (s.i.comm.is_some(), s.i.idempotent.is_some());
        if !done {
            for d in s.basis.clone() {
                if !c.lhs.shares_var(&d.lhs) {
                    continue;
                }
                if comm {
                    let Some((r1, k, r2)) = c.lhs.superpose_ac(&d.lhs) else {
                        return err("`grind` internal error, a rule of `ac` is not simplified");
                    };
                    let (l, r) = (Seq::union(&c.rhs.0, &r2.0), Seq::union(&d.rhs.0, &r1.0));
                    let e = s.eq(l, r, H::SuperposeAc(r1, k, r2, c.clone(), d));
                    s.enqueue(e);
                } else {
                    s.superpose_a(c, &d);
                    s.superpose_a(&d, c);
                }
            }
        }
        if !idempotent {
            return Ok(());
        }
        if comm {
            // `superposeACIdempotent`.
            for &x in &c.lhs.0 {
                if !c.rhs.0.contains(&x) {
                    let e = s.eq(c.lhs.clone(), Seq::union(&c.rhs.0, &[x]), H::AcIdempotent(x, c.clone()));
                    s.enqueue0(e);
                }
            }
            return Ok(());
        }
        // `superposeAIdempotent`.
        let (first, last) = (c.lhs.0[0], c.lhs.0[c.lhs.0.len() - 1]);
        if c.rhs.0.first() != Some(&first) {
            let e = s.eq(c.lhs.clone(), Seq::concat(&[first], &c.rhs.0), H::HeadIdempotent(first, c.clone()));
            s.enqueue0(e);
        }
        if c.rhs.0.last() != Some(&last) {
            let e = s.eq(c.lhs.clone(), Seq::concat(&c.rhs.0, &[last]), H::TailIdempotent(last, c.clone()));
            s.enqueue0(e);
        }
        Ok(())
    }

    /// `addToBasisAfterSimp`.
    fn ac_add_basis(&mut self, g: &mut Grind, o: usize, c: Arc<Cn>) -> R<()> {
        // `simplifyBasis`.
        let s = &mut g.g.ac.ops[o];
        let mut kept = vec![];
        for d in std::mem::take(&mut s.basis) {
            g.g.ac.steps += 1;
            let s = &mut g.g.ac.ops[o];
            let mut e = d.clone();
            for left in [true, false] {
                if let Some(f) = s.part(&c.lhs, if left { &d.lhs } else { &d.rhs }) {
                    e = e.rewrite(&c, f, left);
                }
            }
            if Arc::ptr_eq(&d, &e) { kept.push(d) } else { s.enqueue(e) }
        }
        g.g.ac.ops[o].basis = kept;
        self.ac_superpose(g, o, &c)?;
        let s = &mut g.g.ac.ops[o];
        let i = s.basis.iter().position(|d| c.lhs.0.len() <= d.lhs.0.len()).unwrap_or(s.basis.len());
        s.basis.insert(i, c);
        s.recheck = true;
        Ok(())
    }

    /// `EqCnstr.addToBasis`, or `EqCnstr.assert` for a new equation, which waits in the queue unless it is of a variable.
    fn ac_add_eq(&mut self, g: &mut Grind, o: usize, c: Arc<Cn>, new: bool) -> R<()> {
        let c = self.ac_simplify(g, o, c);
        if c.lhs == c.rhs {
            return Ok(());
        }
        let c = c.orient();
        if new && c.lhs.0.len() > 1 {
            g.g.ac.ops[o].enqueue(c);
            return Ok(());
        }
        self.ac_add_basis(g, o, c)
    }

    /// `withExprs`: the operators both are terms of.
    fn ac_common(&self, g: &Grind, a: Expr, b: Expr) -> Vec<usize> {
        let (Some(x), Some(y)) = (g.g.ac.term_ops.get(&a), g.g.ac.term_ops.get(&b)) else { return vec![] };
        x.iter().copied().filter(|o| y.contains(o)).collect()
    }

    fn ac_core(&mut self, g: &Grind, o: usize, a: Expr, b: Expr) -> R<(Seq, Seq, H)> {
        let s = &g.g.ac.ops[o];
        let (Some(ea), Some(eb)) = (s.read(a), s.read(b)) else { return err("`grind` internal error, `ac` term has not been internalized") };
        Ok((s.norm(&ea), s.norm(&eb), H::Core(a, b, ea, eb)))
    }

    /// `AC.processNewEq`.
    pub(super) fn ac_new_eq(&mut self, g: &mut Grind, a: Expr, b: Expr) -> R<()> {
        for o in self.ac_common(g, a, b) {
            let (lhs, rhs, h) = self.ac_core(g, o, a, b)?;
            let c = g.g.ac.ops[o].eq(lhs, rhs, h);
            self.ac_add_eq(g, o, c, true)?;
        }
        Ok(())
    }

    /// `AC.processNewDiseq`.
    pub(super) fn ac_new_diseq(&mut self, g: &mut Grind, a: Expr, b: Expr) -> R<()> {
        for o in self.ac_common(g, a, b) {
            let (lhs, rhs, h) = self.ac_core(g, o, a, b)?;
            self.ac_assert_diseq(g, o, Arc::new(Cn { lhs, rhs, h, id: 0, ne: true }))?;
        }
        Ok(())
    }

    /// `EqCnstr.simplifyRHS`.
    fn ac_simplify_rhs(&mut self, g: &mut Grind, o: usize, mut c: Arc<Cn>) -> Arc<Cn> {
        let i = g.g.ac.ops[o].i.clone();
        loop {
            let start = c.clone();
            g.g.ac.steps += 1;
            if self.ac_max_steps(g) {
                return c;
            }
            if i.neutral.is_some() {
                let r = c.rhs.erase0();
                if r != c.rhs {
                    c = c.with(c.lhs.clone(), r, H::Erase0Rhs(c.clone()));
                }
            }
            if i.idempotent.is_some() {
                let r = c.rhs.erase_dup();
                if r != c.rhs {
                    c = c.with(c.lhs.clone(), r, H::EraseDupRhs(c.clone()));
                }
            }
            if let Some((d, f)) = g.g.ac.ops[o].find(&c.rhs) {
                c = c.rewrite(&d, f, false);
            }
            if Arc::ptr_eq(&c, &start) {
                return c;
            }
        }
    }

    /// `propagateEqs`: the terms with one normal form are equal.
    fn ac_propagate(&mut self, g: &mut Grind, o: usize) -> R<bool> {
        if g.g.inconsistent {
            return Ok(false);
        }
        let s = &g.g.ac.ops[o];
        let vars: Vec<(Expr, AE)> = s.vars.iter().filter_map(|&x| Some((x, s.read(x)?))).collect();
        let entries = s.entries.clone();
        let mut seen: FxHashMap<Seq, EqData> = FxHashMap::default();
        let mut propagated = false;
        for (e, r) in vars.into_iter().chain(entries) {
            if self.ac_max_steps(g) {
                break;
            }
            // `mkEqData`.
            let s = &mut g.g.ac.ops[o];
            let w = s.norm(&r);
            let c = s.eq(w.clone(), w.clone(), H::Refl(w));
            let c = self.ac_simplify_rhs(g, o, c);
            match seen.get(&c.rhs) {
                Some(d) => {
                    if !g.g.eqv(e, d.e) {
                        self.ac_propagate_eq(g, o, (e, &r, &c), (d.e, &d.r, &d.c))?;
                        propagated = true;
                    }
                }
                None => {
                    seen.insert(c.rhs.clone(), EqData { e, r, c });
                }
            }
        }
        Ok(propagated)
    }

    /// `checkStruct`.
    fn ac_check_op(&mut self, g: &mut Grind, o: usize) -> R<Checked> {
        let s = &g.g.ac.ops[o];
        if s.queue.is_empty() && !s.recheck {
            return Ok(Checked::None);
        }
        loop {
            if !self.m.check_system() {
                return Err(self.m.limit_error("ac"));
            }
            let Some((_, c)) = g.g.ac.ops[o].queue.pop_first() else { break };
            g.g.ac.steps += 1;
            self.ac_add_eq(g, o, c, false)?;
            if g.g.inconsistent {
                return Ok(Checked::Closed);
            }
            if self.ac_max_steps(g) {
                return Ok(Checked::Progress);
            }
        }
        // `checkDiseqs`.
        for c in std::mem::take(&mut g.g.ac.ops[o].diseqs) {
            self.ac_assert_diseq(g, o, c)?;
            if g.g.inconsistent {
                break;
            }
        }
        g.g.ac.ops[o].recheck = false;
        Ok(if self.ac_propagate(g, o)? { Checked::Propagated } else { Checked::Progress })
    }

    /// `AC.check`.
    pub(super) fn ac_check(&mut self, g: &mut Grind) -> R<Checked> {
        if self.ac_max_steps(g) {
            return Ok(Checked::None);
        }
        let mut result = Checked::None;
        for o in 0..g.g.ac.ops.len() {
            result = result.join(self.ac_check_op(g, o)?);
            if g.g.inconsistent {
                return Ok(Checked::Closed);
            }
        }
        Ok(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn s(v: &[Var]) -> Seq {
        Seq(v.to_vec())
    }

    #[test]
    fn units_and_repeats_are_erased() {
        assert_eq!(s(&[1, 0]).erase0(), s(&[1]));
        assert_eq!(s(&[0, 0]).erase0(), s(&[0]));
        assert_eq!(s(&[0, 1, 2]).erase0(), s(&[1, 2]));
        assert_eq!(s(&[1, 1, 2, 1]).erase_dup(), s(&[1, 2, 1]));
    }

    #[test]
    fn subwords_are_the_leftmost() {
        assert!(matches!(s(&[1, 2]).subseq(&s(&[0, 1, 2, 3])), Some(Found::Around(p, q)) if p == [0] && q == [3]));
        assert!(matches!(s(&[1, 2]).subseq(&s(&[1, 2])), Some(Found::Exact)));
        assert!(s(&[1, 2]).subseq(&s(&[2])).is_none());
    }

    #[test]
    fn subsets_leave_the_rest() {
        let r = s(&[1, 1, 2]).subset(&s(&[0, 1, 1, 1, 2, 2, 3, 4]));
        assert!(matches!(r, Some(Found::Rest(r)) if r == [0, 1, 2, 3, 4]));
        assert!(s(&[1, 2]).subset(&s(&[2])).is_none());
    }

    #[test]
    fn words_overlap() {
        assert_eq!(s(&[1, 2, 3]).superpose(&s(&[2, 3, 4])), Some((s(&[1]), s(&[2, 3]), s(&[4]))));
        assert_eq!(s(&[1, 2]).superpose(&s(&[2])), None);
        assert_eq!(s(&[0, 1]).superpose_ac(&s(&[1, 2])), Some((s(&[0]), s(&[1]), s(&[2]))));
    }
}
