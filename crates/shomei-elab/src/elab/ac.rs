//! `ac_rfl` (Lean's `Meta/Tactic/AC/Main.lean`): the goal's maximal applications of an associative
//! operator rewritten by simp into `Lean.Data.AC` normal form, each by `Context.eq_of_norm` over its atoms,
//! then closed by reflexivity.
use super::Elab;
use super::simp::{SRes, SimpCfg, SimpCtx, Step};
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::level::{Level, LevelStore};
use crate::meta::{R, err};
use crate::name::Name;

/// Lean's `PreContext`: an associative operator's instances.
struct PreContext {
    op: Expr,
    alpha: Expr,
    u: Level,
    assoc: Expr,
    comm: Option<Expr>,
    idem: Option<Expr>,
}

/// `Lean.Data.AC.Expr`.
#[derive(Clone)]
enum AcExpr {
    Op(Box<AcExpr>, Box<AcExpr>),
    Var(usize),
}

impl AcExpr {
    fn to_list(&self, out: &mut Vec<usize>) {
        match self {
            AcExpr::Op(l, r) => {
                l.to_list(out);
                r.to_list(out);
            }
            AcExpr::Var(x) => out.push(*x),
        }
    }
}

/// `Lean.Data.AC.norm`: the variables in order, without neutral ones (keeping one if all are), sorted when
/// commutative, adjacent duplicates merged when idempotent.
fn norm(e: &AcExpr, comm: bool, idem: bool, neutral: &[bool]) -> Vec<usize> {
    let mut xs = Vec::new();
    e.to_list(&mut xs);
    if let Some(&x) = xs.first() {
        let kept: Vec<usize> = xs.iter().copied().filter(|&y| !neutral[y]).collect();
        xs = if kept.is_empty() { vec![x] } else { kept };
    }
    if comm {
        // `sort`: insertion of each element into the sorted accumulator, before the first larger one.
        let mut acc: Vec<usize> = Vec::new();
        for x in xs {
            let i = acc.iter().position(|&a| x < a).unwrap_or(acc.len());
            acc.insert(i, x);
        }
        xs = acc;
    }
    if idem {
        xs.dedup();
    }
    xs
}

/// `Lean.Data.AC.evalList` into `Expr`: `[]` is the first variable, the rest nested to the right.
fn eval_list(xs: &[usize]) -> AcExpr {
    match xs {
        [] => AcExpr::Var(0),
        [x] => AcExpr::Var(*x),
        [x, rest @ ..] => AcExpr::Op(Box::new(AcExpr::Var(*x)), Box::new(eval_list(rest))),
    }
}

impl<C: Core> Elab<C> {
    /// `ac_rfl`: `rewriteUnnormalizedRefl`.
    pub(super) fn tac_ac_rfl(&mut self, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        let cfg = SimpCfg { fail_if_unchanged: false, ..SimpCfg::neutral() };
        let mut ctx = SimpCtx::new(Vec::new(), cfg);
        ctx.simprocs = false;
        ctx.ac = true;
        let Some(ng) = self.simp_target(&mut ctx, g)? else {
            goals.remove(0);
            return Ok(());
        };
        goals[0] = ng;
        // `MVarId.refl`.
        let t = self.goal_type(ng);
        let t = self.m.whnf_r(t)?;
        let (f, args) = self.m.st_ref().app_args(t);
        if !self.m.st_ref().is_const_of(f, self.m.k().eq) || args.len() != 3 {
            return err("ac_rfl: equality expected");
        }
        if !self.m.is_def_eq(args[1], args[2])? {
            return err("ac_rfl: the sides are not equal up to associativity and commutativity");
        }
        let r = self.mk_eq_refl(args[1])?;
        self.m.assign(ng, r);
        goals.remove(0);
        Ok(())
    }

    /// The `post` method of `rewriteUnnormalized`: an operator application normalized unless its parent
    /// applies the same operator.
    pub(super) fn ac_post(&mut self, ctx: &SimpCtx, e: Expr) -> R<Step> {
        let done = Step::Done(SRes::same(e));
        let Some((op, l, r)) = self.ac_bin(e) else { return Ok(done) };
        if let Some(p) = ctx.parent
            && let Some((op2, _, _)) = self.ac_bin(p)
            && self.m.is_def_eq(op, op2)?
        {
            return Ok(done);
        }
        let Some(pc) = self.ac_pre_context(op)? else { return Ok(done) };
        let (proof, tgt) = self.ac_norm_proof(&pc, l, r)?;
        Ok(Step::Done(SRes::new(tgt, Some(proof))))
    }

    /// `bin op l r`: an application of a function to two arguments.
    fn ac_bin(&self, e: Expr) -> Option<(Expr, Expr, Expr)> {
        let st = self.m.st_ref();
        let E::App(f, r) = st.get(e) else { return None };
        let E::App(op, l) = st.get(f) else { return None };
        Some((op, l, r))
    }

    /// `getInstance`.
    fn ac_instance(&mut self, cls: &str, u: Level, args: &[Expr]) -> R<Option<Expr>> {
        let ty = self.mk_const_app(cls, &[u], args);
        match self.m.synth_instance(ty) {
            Ok(r) => Ok(r),
            Err(e) if e.is_error() || e.is_stuck() => Ok(None),
            Err(e) => Err(e),
        }
    }

    /// `preContext`: the operator's `Associative`, `Commutative` and `IdempotentOp` instances.
    fn ac_pre_context(&mut self, op: Expr) -> R<Option<PreContext>> {
        let t = self.m.infer(op)?;
        let t = self.m.whnf(t)?;
        let E::Pi(_, _, alpha, _) = self.m.st_ref().get(t) else { return Ok(None) };
        if self.m.st_ref().ex.lbr(alpha) > 0 {
            return Ok(None);
        }
        let u = self.m.get_level(alpha)?;
        let Some(assoc) = self.ac_instance("Std.Associative", u, &[alpha, op])? else { return Ok(None) };
        let comm = self.ac_instance("Std.Commutative", u, &[alpha, op])?;
        let idem = self.ac_instance("Std.IdempotentOp", u, &[alpha, op])?;
        Ok(Some(PreContext { op, alpha, u, assoc, comm, idem }))
    }

    /// `toACExpr`: the atoms of `op l r` in `Expr.lt` order and its `AC.Expr` over them.
    fn ac_to_expr(&mut self, op: Expr, l: Expr, r: Expr) -> R<(Vec<Expr>, AcExpr)> {
        enum Pre {
            Op(Box<Pre>, Box<Pre>),
            Var(Expr),
        }
        fn go<C: Core>(me: &mut Elab<C>, op: Expr, e: Expr, atoms: &mut Vec<Expr>) -> R<Pre> {
            if let Some((op2, l, r)) = me.ac_bin(e)
                && me.m.is_def_eq(op, op2)?
            {
                let a = go(me, op, l, atoms)?;
                let b = go(me, op, r, atoms)?;
                return Ok(Pre::Op(Box::new(a), Box::new(b)));
            }
            if !atoms.contains(&e) {
                atoms.push(e);
            }
            Ok(Pre::Var(e))
        }
        let mut atoms = Vec::new();
        let a = go(self, op, l, &mut atoms)?;
        let b = go(self, op, r, &mut atoms)?;
        let pre = Pre::Op(Box::new(a), Box::new(b));
        // `insertionSort Expr.lt`.
        let mut sorted: Vec<Expr> = Vec::new();
        for x in atoms {
            let mut i = sorted.len();
            while i > 0 && self.ac_expr_lt(x, sorted[i - 1]) {
                i -= 1;
            }
            sorted.insert(i, x);
        }
        fn conv(p: &Pre, atoms: &[Expr]) -> AcExpr {
            match p {
                Pre::Op(l, r) => AcExpr::Op(Box::new(conv(l, atoms)), Box::new(conv(r, atoms))),
                Pre::Var(e) => AcExpr::Var(atoms.iter().position(|a| a == e).unwrap()),
            }
        }
        let ac = conv(&pre, &sorted);
        Ok((sorted, ac))
    }

    /// `buildNormProof`: the normal form of `op l r` and the proof of the equation, abstracted over the
    /// atoms and the `LawfulIdentity` instances of the neutral ones (`abstractAtoms`).
    fn ac_norm_proof(&mut self, pc: &PreContext, l: Expr, r: Expr) -> R<(Expr, Expr)> {
        let (atoms, ac) = self.ac_to_expr(pc.op, l, r)?;
        let saved = self.m.lctx();
        let res = (|| {
            let mut vars = Vec::new();
            let mut binders = Vec::new();
            let mut args = Vec::new();
            for &a in &atoms {
                let xn = self.m.n("x");
                let x = self.m.push_local(xn, pc.alpha, None, BI::Default, false);
                binders.push(x);
                args.push(a);
                let inst = match self.ac_instance("Std.LawfulIdentity", pc.u, &[pc.alpha, pc.op, a])? {
                    Some(inst) => {
                        let it = self.mk_const_app("Std.LawfulIdentity", &[pc.u], &[pc.alpha, pc.op, x]);
                        let n = self.m.n("inst");
                        let iv = self.m.push_local(n, it, None, BI::Default, false);
                        binders.push(iv);
                        args.push(inst);
                        Some(iv)
                    }
                    None => None,
                };
                vars.push((x, inst));
            }
            let neutral: Vec<bool> = vars.iter().map(|v| v.1.is_some()).collect();
            let normed = eval_list(&norm(&ac, pc.comm.is_some(), pc.idem.is_some(), &neutral));
            let context = self.ac_context(pc, &vars)?;
            let lhs = self.ac_convert(&ac);
            let rhs = self.ac_convert(&normed);
            let tt = self.mk_const_app("Bool.true", &[], &[]);
            let rfl = self.mk_eq_refl(tt)?;
            let proof = self.mk_const_app("Lean.Data.AC.Context.eq_of_norm", &[pc.u], &[pc.alpha, context, lhs, rhs, rfl]);
            let xs: Vec<Expr> = vars.iter().map(|v| v.0).collect();
            let tl = self.ac_target(pc.op, &xs, &ac);
            let tr = self.ac_target(pc.op, &xs, &normed);
            let pt = self.mk_eq(tl, tr)?;
            // `mkExpectedPropHint`.
            let proof = self.mk_const_app("id", &[LevelStore::ZERO], &[pt, proof]);
            let proof = self.m.mk_lambda(&binders, proof)?;
            let proof = self.m.st().apps(proof, &args);
            let tgt = self.ac_target(pc.op, &atoms, &normed);
            Ok((proof, tgt))
        })();
        self.m.set_lctx(saved);
        res
    }

    /// `mkContext`: `Context.mk α op assoc comm idem vars arbitrary`.
    fn ac_context(&mut self, pc: &PreContext, vars: &[(Expr, Option<Expr>)]) -> R<Expr> {
        let z = LevelStore::ZERO;
        let u = pc.u;
        let opt = |me: &mut Self, cls: Expr, v: Option<Expr>| -> Expr {
            let plift = me.mk_const_app("PLift", &[z], &[cls]);
            match v {
                None => me.mk_const_app("Option.none", &[z], &[plift]),
                Some(v) => {
                    let up = me.mk_const_app("PLift.up", &[z], &[cls, v]);
                    me.mk_const_app("Option.some", &[z], &[plift, up])
                }
            }
        };
        let mut items = Vec::new();
        for &(x, inst) in vars {
            let cls = self.mk_const_app("Std.LawfulIdentity", &[u], &[pc.alpha, pc.op, x]);
            let neutral = opt(self, cls, inst);
            items.push(self.mk_const_app("Lean.Data.AC.Variable.mk", &[u], &[pc.alpha, pc.op, x, neutral]));
        }
        let vty = self.mk_const_app("Lean.Data.AC.Variable", &[u], &[pc.alpha, pc.op]);
        let mut list = self.mk_const_app("List.nil", &[u], &[vty]);
        for &it in items.iter().rev() {
            list = self.mk_const_app("List.cons", &[u], &[vty, it, list]);
        }
        let comm_cls = self.mk_const_app("Std.Commutative", &[u], &[pc.alpha, pc.op]);
        let comm = opt(self, comm_cls, pc.comm);
        let idem_cls = self.mk_const_app("Std.IdempotentOp", &[u], &[pc.alpha, pc.op]);
        let idem = opt(self, idem_cls, pc.idem);
        let arbitrary = vars[0].0;
        Ok(self.mk_const_app("Lean.Data.AC.Context.mk", &[u], &[pc.alpha, pc.op, pc.assoc, comm, idem, list, arbitrary]))
    }

    /// `convert`: the `AC.Expr` term.
    fn ac_convert(&mut self, e: &AcExpr) -> Expr {
        match e {
            AcExpr::Op(l, r) => {
                let (l, r) = (self.ac_convert(l), self.ac_convert(r));
                self.mk_const_app("Lean.Data.AC.Expr.op", &[], &[l, r])
            }
            AcExpr::Var(x) => {
                let k = self.m.st().nat_lit(*x as u64);
                self.mk_const_app("Lean.Data.AC.Expr.var", &[], &[k])
            }
        }
    }

    /// `convertTarget`: the operator applied over `xs`.
    fn ac_target(&mut self, op: Expr, xs: &[Expr], e: &AcExpr) -> Expr {
        match e {
            AcExpr::Op(l, r) => {
                let (l, r) = (self.ac_target(op, xs, l), self.ac_target(op, xs, r));
                self.m.st().apps(op, &[l, r])
            }
            AcExpr::Var(x) => xs[*x],
        }
    }

    /// Lean's `Expr.lt` (`is_lt` without hashes): by constructor, then structurally, free variables and
    /// metavariables in creation order.
    pub(super) fn ac_expr_lt_pub(&mut self, a: Expr, b: Expr) -> bool {
        self.ac_expr_lt(a, b)
    }
    /// The structural equality `is_lt` decides with (`expr ==`): two terms of the store can be equal with distinct
    /// ids, as a level the persisted store holds and one made since are.
    fn ac_struct_eq(&self, a: Expr, b: Expr) -> bool {
        if a == b {
            return true;
        }
        let st = self.m.st_ref();
        match (st.get(a), st.get(b)) {
            (E::App(f, x), E::App(g, y)) => self.ac_struct_eq(f, g) && self.ac_struct_eq(x, y),
            (E::Const(c, us), E::Const(d, vs)) => c == d && st.lv.same_levels(us, vs),
            (E::Sort(u), E::Sort(v)) => st.lv.same_level(u, v),
            (E::Lam(_, i, t, x), E::Lam(_, j, s, y)) | (E::Pi(_, i, t, x), E::Pi(_, j, s, y)) => {
                i == j && self.ac_struct_eq(t, s) && self.ac_struct_eq(x, y)
            }
            (E::Let(_, t, v, x, n), E::Let(_, s, w, y, m)) => {
                n == m && self.ac_struct_eq(t, s) && self.ac_struct_eq(v, w) && self.ac_struct_eq(x, y)
            }
            (E::MData(k, x), E::MData(l, y)) => k == l && self.ac_struct_eq(x, y),
            (E::Proj(s1, i, x), E::Proj(s2, j, y)) => s1 == s2 && i == j && self.ac_struct_eq(x, y),
            (x, y) => st.same_leaf(x, y),
        }
    }
    /// `is_lt` on level lists (`kernel/level.cpp`): the first differing level's order, a prefix first.
    fn ac_levels_lt(&self, a: crate::level::Levels, b: crate::level::Levels) -> bool {
        let lv = &self.m.st_ref().lv;
        let (xs, ys) = (lv.list_get(a), lv.list_get(b));
        for (&x, &y) in xs.iter().zip(ys) {
            if !lv.same_level(x, y) {
                return self.ac_level_lt(x, y);
            }
        }
        xs.len() < ys.len()
    }

    /// `is_lt` on levels (`kernel/level.cpp`): by depth, then kind (zero, succ, max, imax, param, mvar), then
    /// structure, parameters by name.
    fn ac_level_lt(&self, a: crate::level::Level, b: crate::level::Level) -> bool {
        use crate::level::LNode;
        let st = self.m.st_ref();
        let lv = &st.lv;
        if lv.same_level(a, b) {
            return false;
        }
        fn depth(lv: &crate::level::LevelStore, l: crate::level::Level) -> u32 {
            match lv.get(l) {
                LNode::Zero | LNode::Param(_) | LNode::MVar(_) => 0,
                LNode::Succ(x) => depth(lv, x) + 1,
                LNode::Max(x, y) | LNode::IMax(x, y) => depth(lv, x).max(depth(lv, y)) + 1,
            }
        }
        let (da, db) = (depth(lv, a), depth(lv, b));
        if da != db {
            return da < db;
        }
        let kind = |n: LNode| match n {
            LNode::Zero => 0,
            LNode::Succ(_) => 1,
            LNode::Max(..) => 2,
            LNode::IMax(..) => 3,
            LNode::Param(_) => 4,
            LNode::MVar(_) => 5,
        };
        let (na, nb) = (lv.get(a), lv.get(b));
        if kind(na) != kind(nb) {
            return kind(na) < kind(nb);
        }
        match (na, nb) {
            (LNode::Param(x), LNode::Param(y)) => crate::level::name_lt_root(&st.names, x, y),
            (LNode::MVar(x), LNode::MVar(y)) => x < y,
            (LNode::Succ(x), LNode::Succ(y)) => self.ac_level_lt(x, y),
            (LNode::Max(x1, y1), LNode::Max(x2, y2)) | (LNode::IMax(x1, y1), LNode::IMax(x2, y2)) => {
                if !lv.same_level(x1, x2) { self.ac_level_lt(x1, x2) } else { self.ac_level_lt(y1, y2) }
            }
            _ => false,
        }
    }

    fn ac_expr_lt(&mut self, a: Expr, b: Expr) -> bool {
        if a == b {
            return false;
        }
        let kind = |e: E| match e {
            E::BVar(_) => 0,
            E::FVar(_) => 1,
            E::MVar(_) => 2,
            E::Sort(_) => 3,
            E::Const(..) => 4,
            E::App(..) => 5,
            E::Lam(..) => 6,
            E::Pi(..) => 7,
            E::Let(..) => 8,
            E::Nat(_) | E::BigNat(_) | E::Str(_) => 9,
            E::MData(..) => 10,
            E::Proj(..) => 11,
        };
        let (ea, eb) = (self.m.st_ref().get(a), self.m.st_ref().get(b));
        let (ka, kb) = (kind(ea), kind(eb));
        if ka != kb {
            return ka < kb;
        }
        let names = |me: &Self, x: Name, y: Name| crate::level::name_lt_root(&me.m.st_ref().names, x, y);
        match (ea, eb) {
            (E::BVar(i), E::BVar(j)) => i < j,
            (E::FVar(i), E::FVar(j)) | (E::MVar(i), E::MVar(j)) => i < j,
            (E::Sort(u), E::Sort(v)) => self.ac_level_lt(u, v),
            (E::Nat(i), E::Nat(j)) => i < j,
            (E::Nat(_), _) => true,
            (_, E::Nat(_)) => false,
            (E::Const(c, us), E::Const(d, vs)) => if c != d { names(self, c, d) } else { self.ac_levels_lt(us, vs) },
            (E::App(f, x), E::App(g, y)) => if !self.ac_struct_eq(f, g) { self.ac_expr_lt(f, g) } else { self.ac_expr_lt(x, y) },
            (E::Lam(_, _, d1, b1), E::Lam(_, _, d2, b2)) | (E::Pi(_, _, d1, b1), E::Pi(_, _, d2, b2)) => {
                if !self.ac_struct_eq(d1, d2) { self.ac_expr_lt(d1, d2) } else { self.ac_expr_lt(b1, b2) }
            }
            (E::Let(_, t1, v1, b1, _), E::Let(_, t2, v2, b2, _)) => {
                if !self.ac_struct_eq(t1, t2) {
                    self.ac_expr_lt(t1, t2)
                } else if !self.ac_struct_eq(v1, v2) {
                    self.ac_expr_lt(v1, v2)
                } else {
                    self.ac_expr_lt(b1, b2)
                }
            }
            (E::MData(_, x), E::MData(_, y)) => self.ac_expr_lt(x, y),
            (E::Proj(s, i, x), E::Proj(t, j, y)) => {
                if !self.ac_struct_eq(x, y) {
                    self.ac_expr_lt(x, y)
                } else if s != t {
                    names(self, s, t)
                } else {
                    self.m.st_ref().ex.proj_index_cmp(i, j).is_lt()
                }
            }
            _ => false,
        }
    }
}
