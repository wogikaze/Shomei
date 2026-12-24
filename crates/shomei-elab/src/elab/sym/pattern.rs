//! Lean's `Sym.Pattern`: patterns made from theorem statements (pattern variables as loose bound variables,
//! universe parameters renamed `_uvar.i`), matched against terms in two phases: syntactic matching that assigns
//! pattern variables and defers what it cannot decide, then the deferred constraints by structural definitional
//! equality (`isDefEqS`), instances by `isDefEq`.
use super::lit::Offset;
use super::{ProofInstInfo, SymState};
use crate::core::Core;
use crate::elab::Elab;
use crate::expr::{E, Expr};
use crate::level::{LNode, Level};
use crate::meta::{MKind, R, Transparency as T, err};
use crate::name::Name;
use num_traits::Zero;
use rustc_hash::FxHashSet;
use std::sync::Arc;

/// Lean's `Pattern`.
#[derive(Clone, Debug)]
pub struct Pattern {
    pub level_params: Vec<Name>,
    pub var_types: Vec<Expr>,
    /// Which pattern variables are instances or proofs, `None` when none is.
    pub var_infos: Option<ProofInstInfo>,
    pub pattern: Expr,
    /// The proof and instance arguments of the functions the pattern mentions.
    pub fn_infos: Arc<Vec<(Name, ProofInstInfo)>>,
    /// The pattern variables whose type must be checked against their value's (`mkCheckTypeMask`).
    pub check_type_mask: Option<Vec<bool>>,
}

impl Pattern {
    fn is_instance(&self, i: usize) -> bool {
        self.var_infos.as_ref().is_some_and(|v| v[i].is_instance)
    }
    pub fn fn_info(&self, c: Name) -> Option<&ProofInstInfo> {
        self.fn_infos.iter().find(|(n, _)| *n == c).map(|(_, i)| i)
    }
}

/// Lean's `MatchUnifyResult` (without the unresolved instances, which a structural matcher ignores).
pub struct MatchResult {
    pub us: Vec<Level>,
    pub args: Vec<Expr>,
}

/// Lean's `UnifyM` context and state.
struct Unify<'p> {
    p: &'p Pattern,
    unify: bool,
    zeta_delta: bool,
    mvar_counter_saved: usize,
    e_assignment: Vec<Option<Expr>>,
    u_assignment: Vec<Option<Level>>,
    e_pending: Vec<(Expr, Expr)>,
    u_pending: Vec<(Level, Level)>,
    i_pending: Vec<(Expr, Expr)>,
    t_pending: Vec<usize>,
    us: Vec<Level>,
    args: Vec<Expr>,
}

/// Lean's `DefEqM` context.
struct DefEq {
    unify: bool,
    zeta_delta: bool,
    /// The context's length when `isDefEqS` started: variables from there on were opened by it.
    lctx_initial: usize,
    mvars_new: Vec<u32>,
    mvars_to_check_type: Vec<u32>,
}

/// Lean's `LBool`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum LB {
    True,
    False,
    Undef,
}

impl<C: Core> Elab<C> {
    // Making patterns.

    /// Lean's `preprocessDeclPattern`: the type of `c` with its universe parameters renamed `_uvar.i`, preprocessed and
    /// level-normalized.
    fn preprocess_decl_pattern(&mut self, s: &SymState, c: Name, zeta_lhs_only: bool) -> R<(Vec<Name>, Expr)> {
        let Some(k) = self.m.find(c).cloned() else { return err(format!("unknown constant `{}`", self.m.st_ref().names.display(c))) };
        let ps: Vec<Name> = (0..k.lparams.len()).map(|i| self.m.st().names.num(s.ns.uvar, i as u64)).collect();
        let us: Vec<Level> = ps.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let ty = self.m.st().instantiate_lparams(k.ty, &k.lparams, &us);
        let ty = self.sym_preprocess_type(s, ty, zeta_lhs_only)?;
        let ty = self.sym_normalize_levels(ty);
        Ok((ps, ty))
    }

    /// Lean's `mkCheckTypeMask`.
    fn mk_check_type_mask(&self, pattern: Expr, n: usize) -> Vec<bool> {
        let mut mask = vec![false; n];
        self.check_type_go(pattern, 0, false, &mut mask);
        mask
    }

    fn check_type_go(&self, e: Expr, off: u32, is_arg: bool, mask: &mut Vec<bool>) {
        match self.m.st_ref().get(e) {
            E::App(f, a) => {
                self.check_type_go(a, off, true, mask);
                self.check_type_go(f, off, is_arg, mask);
            }
            E::MData(_, b) => self.check_type_go(b, off, is_arg, mask),
            E::Pi(_, _, d, b) | E::Lam(_, _, d, b) => {
                self.check_type_go(b, off + 1, false, mask);
                self.check_type_go(d, off, false, mask);
            }
            E::BVar(i) => {
                if i >= off && !is_arg {
                    let idx = (i - off) as usize;
                    if idx < mask.len() {
                        let k = mask.len() - idx - 1;
                        mask[k] = true;
                    }
                }
            }
            _ => {}
        }
    }

    /// Lean's `mkProofInstInfoMapFor`: the proof and instance information of the constants `pattern` uses.
    fn proof_inst_info_map(&mut self, s: &SymState, pattern: Expr) -> R<Vec<(Name, ProofInstInfo)>> {
        let mut cs: Vec<Name> = Vec::new();
        let mut seen = FxHashSet::default();
        let mut todo = vec![pattern];
        let mut visited = FxHashSet::default();
        while let Some(x) = todo.pop() {
            if !visited.insert(x) {
                continue;
            }
            match self.m.st_ref().get(x) {
                E::Const(c, _) => {
                    if seen.insert(c) {
                        cs.push(c);
                    }
                }
                E::App(f, a) => todo.extend([a, f]),
                E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => todo.extend([b, d]),
                E::Let(_, t, v, b, _) => todo.extend([b, v, t]),
                E::MData(_, b) | E::Proj(_, _, b) => todo.push(b),
                _ => {}
            }
        }
        let mut out = Vec::new();
        for c in cs {
            if let Some(info) = self.mk_proof_inst_info(s, c)? {
                out.push((c, info));
            }
        }
        Ok(out)
    }

    /// Lean's `mkPatternCore`.
    fn mk_pattern_core(&mut self, s: &SymState, ty: Expr, level_params: Vec<Name>, var_types: Vec<Expr>, pattern: Expr) -> R<Pattern> {
        let fn_infos = self.proof_inst_info_map(s, pattern)?;
        let mask = self.mk_check_type_mask(pattern, var_types.len());
        let check_type_mask = mask.iter().any(|&b| b).then_some(mask);
        let saved = self.m.lctx();
        let (xs, _) = self.sym_forall_bounded(ty, var_types.len())?;
        let var_infos = self.proof_inst_arg_info(&xs)?;
        self.m.set_lctx(saved);
        Ok(Pattern { level_params, var_types, var_infos, pattern, fn_infos: Arc::new(fn_infos), check_type_mask })
    }

    /// Lean's `forallBoundedTelescope` (with `whnf` when the type is not a binder): up to `n` binders opened.
    pub(in crate::elab) fn sym_forall_bounded(&mut self, ty: Expr, n: usize) -> R<(Vec<Expr>, Expr)> {
        let mut xs = Vec::new();
        let mut t = ty;
        while xs.len() < n {
            if !matches!(self.m.st_ref().get(t), E::Pi(..)) {
                let w = self.m.whnf(t)?;
                if !matches!(self.m.st_ref().get(w), E::Pi(..)) {
                    break;
                }
                t = w;
            }
            let E::Pi(x, bi, d, body) = self.m.st_ref().get(t) else { break };
            let v = self.m.push_local(x, d, None, bi, false);
            xs.push(v);
            t = self.m.st().instantiate1(body, v);
        }
        Ok((xs, t))
    }

    /// Lean's `mkPatternFromDeclWithKey` with the key of `mkTheoremFromDecl` (`selectEqKey`): the pattern of the
    /// statement's left-hand side over all its leading binders, the right-hand side, and how the statement was adapted
    /// to an equation (0 `=`, 1 `¬ p` as `p = False`, 2 `↔`, 3 `p` as `p = True`).
    pub(in crate::elab) fn mk_eq_key_pattern_from_decl(&mut self, s: &SymState, c: Name) -> R<(Pattern, Expr, u8)> {
        let (ps, ty) = self.preprocess_decl_pattern(s, c, true)?;
        let mut var_types = Vec::new();
        let mut t = ty;
        while let E::Pi(_, _, d, b) = self.m.st_ref().get(t) {
            var_types.push(d);
            t = b;
        }
        let ns = &s.ns;
        let iff = self.m.n("Iff");
        let (key, rhs, adapt) = if let Some(a) = self.match_app(t, ns.eq, 3) {
            (a[1], a[2], 0)
        } else if let Some(a) = self.match_app(t, ns.not, 1) {
            (a[0], self.m.st().cnst(ns.false_, &[]), 1)
        } else if let Some(a) = self.match_app(t, iff, 2) {
            (a[0], a[1], 2)
        } else {
            (t, self.m.st().cnst(ns.true_, &[]), 3)
        };
        let p = self.mk_pattern_core(s, ty, ps, var_types, key)?;
        Ok((p, rhs, adapt))
    }

    // Matching.

    /// Lean's `Pattern.match?`: `e` matched against `p` without assigning `e`'s metavariables.
    pub(in crate::elab) fn sym_pattern_match(&mut self, s: &mut SymState, p: &Pattern, e: Expr) -> R<Option<MatchResult>> {
        self.sym_pattern_main(s, p, e, false, true)
    }

    fn sym_pattern_main(&mut self, s: &mut SymState, p: &Pattern, e: Expr, unify: bool, zeta_delta: bool) -> R<Option<MatchResult>> {
        let mut u = Unify {
            p,
            unify,
            zeta_delta,
            mvar_counter_saved: self.m.num_mvars(),
            e_assignment: vec![None; p.var_types.len()],
            u_assignment: vec![None; p.level_params.len()],
            e_pending: Vec::new(),
            u_pending: Vec::new(),
            i_pending: Vec::new(),
            t_pending: Vec::new(),
            us: Vec::new(),
            args: Vec::new(),
        };
        if !self.u_process(s, &mut u, p.pattern, e)? {
            return Ok(None);
        }
        let Some(to_check) = self.u_mk_pre_result(s, &mut u)? else { return Ok(None) };
        if !self.u_process_pending(s, &mut u, &to_check)? {
            return Ok(None);
        }
        Ok(Some(MatchResult { us: u.us, args: u.args }))
    }

    fn u_assign_expr(&mut self, u: &mut Unify<'_>, bidx: u32, e: Expr) -> bool {
        let n = u.e_assignment.len();
        let i = n - bidx as usize - 1;
        match u.e_assignment[i] {
            Some(e2) => {
                if e2 != e {
                    u.e_pending.push((e2, e));
                }
                true
            }
            None => {
                u.e_assignment[i] = Some(e);
                if u.p.check_type_mask.is_some() {
                    u.t_pending.push(i);
                }
                true
            }
        }
    }

    fn u_assign_if_unassigned(&mut self, u: &mut Unify<'_>, bidx: u32, e: Expr) {
        let n = u.e_assignment.len();
        let i = n - bidx as usize - 1;
        if u.e_assignment[i].is_none() {
            u.e_assignment[i] = Some(e);
        }
    }

    fn uvar_index(&self, s: &SymState, n: Name) -> Option<usize> {
        let names = &self.m.st_ref().names;
        if names.prefix(n) != s.ns.uvar {
            return None;
        }
        match names.part(n) {
            crate::name::Part::Num(k) => Some(k as usize),
            _ => None,
        }
    }

    fn u_assign_level(&mut self, u: &mut Unify<'_>, idx: usize, l: Level) -> bool {
        match u.u_assignment[idx] {
            Some(l2) => self.level_def_eq(l, l2),
            None => {
                u.u_assignment[idx] = Some(l);
                true
            }
        }
    }

    /// Lean's `isLevelDefEq` (of `MetaM`), on levels without pattern variables.
    fn level_def_eq(&mut self, a: Level, b: Level) -> bool {
        if a == b {
            return true;
        }
        let a = self.m.normalize_level(a);
        let b = self.m.normalize_level(b);
        if a == b {
            return true;
        }
        let sa = self.m.st().sort(a);
        let sb = self.m.st().sort(b);
        self.m.is_def_eq(sa, sb).unwrap_or(false)
    }

    fn has_uvar(&self, s: &SymState, l: Level) -> bool {
        match self.m.st_ref().lv.get(l) {
            LNode::Succ(a) => self.has_uvar(s, a),
            LNode::Max(a, b) | LNode::IMax(a, b) => self.has_uvar(s, a) || self.has_uvar(s, b),
            LNode::Param(n) => self.uvar_index(s, n).is_some(),
            _ => false,
        }
    }

    fn has_assigned_uvars(&self, s: &SymState, a: &[Option<Level>], l: Level) -> bool {
        if !self.m.st_ref().lv.has_param(l) {
            return false;
        }
        match self.m.st_ref().lv.get(l) {
            LNode::Succ(x) => self.has_assigned_uvars(s, a, x),
            LNode::Max(x, y) | LNode::IMax(x, y) => self.has_assigned_uvars(s, a, x) || self.has_assigned_uvars(s, a, y),
            LNode::Param(n) => self.uvar_index(s, n).is_some_and(|i| i < a.len() && a[i].is_some()),
            _ => false,
        }
    }

    fn subst_assigned_uvars(&mut self, s: &SymState, a: &[Option<Level>], l: Level) -> Level {
        match self.m.st_ref().lv.get(l) {
            LNode::Succ(x) => {
                let x = self.subst_assigned_uvars(s, a, x);
                self.m.st().lv.succ(x)
            }
            LNode::Max(x, y) => {
                let x = self.subst_assigned_uvars(s, a, x);
                let y = self.subst_assigned_uvars(s, a, y);
                self.m.st().lv.max_raw(x, y)
            }
            LNode::IMax(x, y) => {
                let x = self.subst_assigned_uvars(s, a, x);
                let y = self.subst_assigned_uvars(s, a, y);
                self.m.st().lv.imax_raw(x, y)
            }
            LNode::Param(n) => match self.uvar_index(s, n) {
                Some(i) if i < a.len() => a[i].unwrap_or(l),
                _ => l,
            },
            _ => l,
        }
    }

    /// Lean's `decLevel?` without assigning metavariables.
    fn dec_level_s(&mut self, l: Level) -> Option<Level> {
        match self.m.st_ref().lv.get(l) {
            LNode::Zero | LNode::MVar(_) | LNode::Param(_) => None,
            LNode::Succ(a) => Some(a),
            LNode::Max(a, b) | LNode::IMax(a, b) => {
                let a = self.dec_level_s(a)?;
                let b = self.dec_level_s(b)?;
                Some(self.m.st().lv.max(a, b))
            }
        }
    }

    /// Lean's `processLevel`.
    fn u_process_level(&mut self, s: &SymState, u: &mut Unify<'_>, a: Level, b: Level) -> bool {
        let a = if self.has_assigned_uvars(s, &u.u_assignment, a) {
            let x = self.subst_assigned_uvars(s, &u.u_assignment.clone(), a);
            self.m.normalize_level(x)
        } else {
            a
        };
        let b = self.m.normalize_level(b);
        self.u_level_go(s, u, a, b)
    }

    fn u_level_go(&mut self, s: &SymState, u: &mut Unify<'_>, a: Level, b: Level) -> bool {
        let lv = |me: &Self, l: Level| me.m.st_ref().lv.get(l);
        match (lv(self, a), lv(self, b)) {
            (LNode::Zero, LNode::Zero) => true,
            (LNode::Succ(x), LNode::Succ(y)) => self.u_level_go(s, u, x, y),
            (LNode::Zero, LNode::Succ(_)) | (LNode::Succ(_), LNode::Zero) => false,
            (LNode::Zero, LNode::Max(x, y)) => {
                let z = Level(0);
                self.u_level_go(s, u, z, x) && self.u_level_go(s, u, z, y)
            }
            (LNode::Max(x, y), LNode::Zero) => {
                let z = Level(0);
                self.u_level_go(s, u, x, z) && self.u_level_go(s, u, y, z)
            }
            (LNode::Zero, LNode::IMax(_, y)) => self.u_level_go(s, u, Level(0), y),
            (LNode::IMax(_, x), LNode::Zero) => self.u_level_go(s, u, x, Level(0)),
            (LNode::Max(a1, a2), LNode::Max(b1, b2)) => {
                if a2 == b1 {
                    self.u_level_go(s, u, a1, b2)
                } else if a1 == b2 {
                    self.u_level_go(s, u, a2, b1)
                } else {
                    self.u_level_go(s, u, a1, b1) && self.u_level_go(s, u, a2, b2)
                }
            }
            (LNode::IMax(a1, a2), LNode::IMax(b1, b2)) => self.u_level_go(s, u, a1, b1) && self.u_level_go(s, u, a2, b2),
            (LNode::Param(n), vb) => {
                if let Some(i) = self.uvar_index(s, n) {
                    self.u_assign_level(u, i, b)
                } else if a == b {
                    true
                } else if matches!(vb, LNode::MVar(_)) && u.unify {
                    u.u_pending.push((a, b));
                    true
                } else {
                    false
                }
            }
            (LNode::MVar(_), _) | (_, LNode::MVar(_)) => {
                if u.unify {
                    u.u_pending.push((a, b));
                    true
                } else {
                    false
                }
            }
            (va, _) => {
                // `tryApproxSelfMax`: `max ?u v =?= v` (or `max v ?u`) as `?u := v`.
                if let LNode::Max(x, y) = va {
                    let side = if matches!(lv(self, x), LNode::Param(_)) {
                        Some((x, y))
                    } else if matches!(lv(self, y), LNode::Param(_)) {
                        Some((y, x))
                    } else {
                        None
                    };
                    if let Some((p, other)) = side
                        && let LNode::Param(n) = lv(self, p)
                        && let Some(i) = self.uvar_index(s, n)
                        && b == other
                        && self.u_assign_level(u, i, b)
                    {
                        return true;
                    }
                }
                if let LNode::Succ(x) = va
                    && let Some(y) = self.dec_level_s(b)
                {
                    return self.u_level_go(s, u, x, y);
                }
                if let LNode::Succ(y) = lv(self, b)
                    && let Some(x) = self.dec_level_s(a)
                {
                    return self.u_level_go(s, u, x, y);
                }
                // `tryPostponeMaxCnstr`.
                if let LNode::Max(x, y) | LNode::IMax(x, y) = va
                    && (self.has_uvar(s, x) || self.has_uvar(s, y))
                {
                    u.u_pending.push((a, b));
                    return true;
                }
                false
            }
        }
    }

    fn u_process_levels(&mut self, s: &SymState, u: &mut Unify<'_>, a: &[Level], b: &[Level]) -> bool {
        if a.len() != b.len() {
            return false;
        }
        for (&x, &y) in a.iter().zip(b) {
            if !self.u_process_level(s, u, x, y) {
                return false;
            }
        }
        true
    }

    fn is_assigned_mvar(&self, e: Expr) -> bool {
        matches!(self.m.st_ref().get(e), E::MVar(m) if self.m.is_assigned(m))
    }

    /// Lean's `isQuasiOffsetCnstr`.
    fn is_quasi_offset_cnstr(&mut self, s: &SymState, p: Expr, e: Expr) -> bool {
        let Some(a) = self.match_app(p, s.ns.hadd, 6) else { return false };
        self.m.st_ref().ex.lbr(a[5]) > 0 && (self.sym_is_nat_value(s, e).is_some() || self.sym_is_offset(s, e).is_some())
    }

    /// Lean's `process`.
    fn u_process(&mut self, s: &mut SymState, u: &mut Unify<'_>, p: Expr, e: Expr) -> R<bool> {
        if p == e {
            return Ok(true);
        }
        let e2 = self.sym_eta_reduce(e);
        let e2 = self.sym_consume_mdata(e2);
        if e2 != e {
            return self.u_process(s, u, p, e2);
        }
        match self.m.st_ref().get(p) {
            E::BVar(i) => Ok(self.u_assign_expr(u, i, e)),
            E::MData(_, q) => self.u_process(s, u, q, e),
            E::Const(c, us) => {
                if let E::Const(c2, us2) = self.m.st_ref().get(e)
                    && c == c2
                {
                    let a = self.m.st_ref().lv.list_get(us).to_vec();
                    let b = self.m.st_ref().lv.list_get(us2).to_vec();
                    if self.u_process_levels(s, u, &a, &b) {
                        return Ok(true);
                    }
                }
                if self.u_check_let_var(s, u, p, e)? {
                    return Ok(true);
                }
                self.u_check_mvar(s, u, p, e)
            }
            E::Sort(l) => {
                if let E::Sort(l2) = self.m.st_ref().get(e)
                    && self.u_process_level(s, u, l, l2)
                {
                    return Ok(true);
                }
                if self.u_check_let_var(s, u, p, e)? {
                    return Ok(true);
                }
                self.u_check_mvar(s, u, p, e)
            }
            E::App(..) => {
                if self.u_process_app(s, u, p, e)? {
                    return Ok(true);
                }
                self.u_check_mvar(s, u, p, e)
            }
            E::Pi(..) | E::Lam(..) | E::FVar(_) => {
                u.e_pending.push((p, e));
                Ok(true)
            }
            E::Proj(..) => err("unexpected kernel projection term during unification/matching\npre-process and fold them as projection applications"),
            E::MVar(_) | E::Nat(_) | E::BigNat(_) | E::Str(_) => {
                if p == e || self.u_check_let_var(s, u, p, e)? {
                    return Ok(true);
                }
                self.u_check_mvar(s, u, p, e)
            }
            E::Let(..) => err("unexpected let-declaration in a pattern"),
        }
    }

    fn u_check_mvar(&mut self, s: &mut SymState, u: &mut Unify<'_>, p: Expr, e: Expr) -> R<bool> {
        if self.is_assigned_mvar(e) {
            let e2 = self.m.instantiate_mvars(e);
            let e2 = self.sym_share_inc(s, e2)?;
            return self.u_process(s, u, p, e2);
        }
        let f = self.m.st_ref().app_fn(e);
        if u.unify && matches!(self.m.st_ref().get(f), E::MVar(_)) {
            u.e_pending.push((p, e));
            return Ok(true);
        }
        Ok(false)
    }

    fn u_check_let_var(&mut self, s: &mut SymState, u: &mut Unify<'_>, p: Expr, e: Expr) -> R<bool> {
        if !u.zeta_delta {
            return Ok(false);
        }
        let E::FVar(x) = self.m.st_ref().get(e) else { return Ok(false) };
        let Some(v) = self.m.fdecl(x).val else { return Ok(false) };
        self.u_process(s, u, p, v)
    }

    fn u_process_offset(&mut self, s: &mut SymState, u: &mut Unify<'_>, p: Offset, e: Offset) -> R<bool> {
        match (p, e) {
            (Offset::Num(_), Offset::Num(_)) => Ok(false),
            (Offset::Num(k1), Offset::Add(e, k2)) => {
                if k1 < k2 {
                    return Ok(false);
                }
                let n = self.sym_mk_nat_lit(k1 - k2);
                self.u_process(s, u, n, e)
            }
            (Offset::Add(p, k1), Offset::Num(k2)) => {
                if k2 < k1 {
                    return Ok(false);
                }
                let n = self.sym_mk_nat_lit(k2 - k1);
                let n = self.sym_share_inc(s, n)?;
                self.u_process(s, u, p, n)
            }
            (Offset::Add(p, k1), Offset::Add(e, k2)) => {
                if k1 == k2 {
                    self.u_process(s, u, p, e)
                } else if k1 < k2 {
                    if k1.is_zero() {
                        return Ok(false);
                    }
                    let n = self.sym_mk_nat_lit(k2 - k1);
                    let a = self.sym_mk_nat_add(e, n);
                    let a = self.sym_share_inc(s, a)?;
                    self.u_process(s, u, p, a)
                } else {
                    if k2.is_zero() {
                        return Ok(false);
                    }
                    let n = self.sym_mk_nat_lit(k1 - k2);
                    let a = self.sym_mk_nat_add(p, n);
                    self.u_process(s, u, a, e)
                }
            }
        }
    }

    fn u_process_app(&mut self, s: &mut SymState, u: &mut Unify<'_>, p: Expr, e: Expr) -> R<bool> {
        let f = self.m.st_ref().app_fn(p);
        let E::Const(c, _) = self.m.st_ref().get(f) else { return self.u_process_app_default(s, u, p, e) };
        let ok = match u.p.fn_info(c).cloned() {
            Some(info) => {
                let n = self.m.st_ref().app_nargs(p);
                self.u_process_app_with_info(s, u, p, e, n.saturating_sub(1), &info)?
            }
            None => self.u_process_app_default(s, u, p, e)?,
        };
        if ok {
            return Ok(true);
        }
        if let Some(po) = self.sym_is_offset_head(s, c, p) {
            let eo = self.sym_to_offset(s, e);
            return self.u_process_offset(s, u, po, eo);
        }
        if self.is_quasi_offset_cnstr(s, p, e) {
            u.e_pending.push((p, e));
            return Ok(true);
        }
        if let Some(eo) = self.sym_is_offset(s, e) {
            let po = self.sym_to_offset(s, p);
            return self.u_process_offset(s, u, po, eo);
        }
        Ok(false)
    }

    fn u_process_app_with_info(&mut self, s: &mut SymState, u: &mut Unify<'_>, p: Expr, e: Expr, i: usize, info: &ProofInstInfo) -> R<bool> {
        let E::App(fp, ap) = self.m.st_ref().get(p) else {
            if matches!(self.m.st_ref().get(e), E::App(..)) {
                return Ok(false);
            }
            return self.u_process(s, u, p, e);
        };
        let ec = self.sym_consume_mdata(e);
        let E::App(fe, ae) = self.m.st_ref().get(ec) else { return self.u_check_let_var(s, u, p, e) };
        if !self.u_process_app_with_info(s, u, fp, fe, i.saturating_sub(1), info)? {
            return Ok(false);
        }
        if i < info.len() {
            let ai = info[i];
            if ai.is_instance {
                if let E::BVar(b) = self.m.st_ref().get(ap) {
                    self.u_assign_if_unassigned(u, b, ae);
                } else {
                    u.i_pending.push((ap, ae));
                }
                return Ok(true);
            }
            if ai.is_proof {
                if let E::BVar(b) = self.m.st_ref().get(ap) {
                    self.u_assign_if_unassigned(u, b, ae);
                }
                return Ok(true);
            }
        }
        self.u_process(s, u, ap, ae)
    }

    fn u_process_app_default(&mut self, s: &mut SymState, u: &mut Unify<'_>, p: Expr, e: Expr) -> R<bool> {
        let E::App(fp, ap) = self.m.st_ref().get(p) else {
            if matches!(self.m.st_ref().get(e), E::App(..)) {
                return Ok(false);
            }
            return self.u_process(s, u, p, e);
        };
        let ec = self.sym_consume_mdata(e);
        let E::App(fe, ae) = self.m.st_ref().get(ec) else { return self.u_check_let_var(s, u, p, e) };
        if !self.u_process_app_default(s, u, fp, fe)? {
            return Ok(false);
        }
        self.u_process(s, u, ap, ae)
    }

    /// Lean's `instantiateLevelParamsS` then `instantiateRevBetaS` of a pattern-side term.
    fn u_instantiate(&mut self, s: &mut SymState, u: &Unify<'_>, t: Expr, args: &[Expr]) -> R<Expr> {
        let t = self.m.st().instantiate_lparams(t, &u.p.level_params, &u.us);
        let t = self.sym_share_unchecked(s, t);
        let t = self.m.instantiate_beta_rev(t, args);
        self.sym_share_inc(s, t)
    }

    /// Lean's `mkPreResult`: the arguments, fresh metavariables (or synthesized instances) for the unassigned
    /// variables; `None` when an assigned value's type does not match.
    fn u_mk_pre_result(&mut self, s: &mut SymState, u: &mut Unify<'_>) -> R<Option<Vec<u32>>> {
        u.us = u.u_assignment.iter().map(|a| a.unwrap_or_else(|| self.m.new_lmvar())).collect();
        let mut args: Vec<Expr> = Vec::with_capacity(u.e_assignment.len());
        let mut to_check = Vec::new();
        for i in 0..u.e_assignment.len() {
            if let Some(val) = u.e_assignment[i] {
                if u.t_pending.contains(&i) {
                    let ty = self.u_instantiate(s, u, u.p.var_types[i], &args)?;
                    let vt = self.sym_infer(s, val)?;
                    if !self.m.with_transparency(T::Reducible, |m| m.is_def_eq(ty, vt))? {
                        return Ok(None);
                    }
                }
                args.push(val);
            } else {
                let ty = self.u_instantiate(s, u, u.p.var_types[i], &args)?;
                if u.p.is_instance(i) {
                    match self.m.synth_instance(ty) {
                        Ok(Some(v)) => {
                            let v = self.sym_share(s, v)?;
                            args.push(v);
                            continue;
                        }
                        Ok(None) => {}
                        Err(ex) if ex.is_stuck() => {}
                        Err(x) => return Err(x),
                    }
                }
                let mv = self.m.new_mvar(ty, MKind::Natural);
                let mv = self.sym_share(s, mv)?;
                let id = self.mvar_id(mv);
                if let Some(mask) = &u.p.check_type_mask
                    && mask[i]
                {
                    to_check.push(id);
                }
                args.push(mv);
            }
        }
        u.args = args;
        Ok(Some(to_check))
    }

    fn u_process_pending(&mut self, s: &mut SymState, u: &mut Unify<'_>, to_check: &[u32]) -> R<bool> {
        if u.e_pending.is_empty() && u.u_pending.is_empty() && u.i_pending.is_empty() {
            return Ok(true);
        }
        for (a, b) in u.u_pending.clone() {
            let a = self.m.st().lv.instantiate(a, &u.p.level_params, &u.us);
            if !self.level_def_eq_s(a, b) {
                return Ok(false);
            }
        }
        let args = u.args.clone();
        for (t, e) in u.i_pending.clone() {
            let t = self.u_instantiate(s, u, t, &args)?;
            if !self.sym_is_def_eq_i(s, t, e)? {
                return Ok(false);
            }
        }
        if u.e_pending.is_empty() {
            return Ok(true);
        }
        let mvars_new = if u.unify {
            Vec::new()
        } else {
            args.iter()
                .filter_map(|&a| match self.m.st_ref().get(a) {
                    E::MVar(m) if m as usize >= u.mvar_counter_saved => Some(m),
                    _ => None,
                })
                .collect()
        };
        let d = DefEq { unify: u.unify, zeta_delta: u.zeta_delta, lctx_initial: self.m.ctx_fvars(self.m.lctx()).len(), mvars_new, mvars_to_check_type: to_check.to_vec() };
        for (t, e) in u.e_pending.clone() {
            let t = self.u_instantiate(s, u, t, &args)?;
            if !self.d_main(s, &d, t, e)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    // Structural definitional equality (`isDefEqS`).

    /// Lean's `isLevelDefEqS`.
    fn level_def_eq_s(&mut self, a: Level, b: Level) -> bool {
        let lv = |me: &Self, l: Level| me.m.st_ref().lv.get(l);
        let normalize_first = |me: &mut Self, k: &mut dyn FnMut(&mut Self) -> bool| -> bool {
            let a2 = me.m.instantiate_level(a);
            let a2 = me.m.normalize_level(a2);
            let b2 = me.m.instantiate_level(b);
            let b2 = me.m.normalize_level(b2);
            if a2 != a || b2 != b { me.level_def_eq_s(a2, b2) } else { k(me) }
        };
        match (lv(self, a), lv(self, b)) {
            (LNode::Param(x), LNode::Param(y)) => x == y,
            (LNode::Zero, LNode::Zero) => true,
            (LNode::Succ(x), LNode::Succ(y)) => self.level_def_eq_s(x, y),
            (LNode::Zero, LNode::Succ(_)) | (LNode::Succ(_), LNode::Zero) => false,
            (LNode::Zero, LNode::Max(x, y)) => self.level_def_eq_s(Level(0), x) && self.level_def_eq_s(Level(0), y),
            (LNode::Max(x, y), LNode::Zero) => self.level_def_eq_s(x, Level(0)) && self.level_def_eq_s(y, Level(0)),
            (LNode::Zero, LNode::IMax(_, y)) => self.level_def_eq_s(Level(0), y),
            (LNode::IMax(_, x), LNode::Zero) => self.level_def_eq_s(x, Level(0)),
            (LNode::Max(a1, a2), LNode::Max(b1, b2)) => {
                if a2 == b1 {
                    self.level_def_eq_s(a1, b2)
                } else if a1 == b2 {
                    self.level_def_eq_s(a2, b1)
                } else {
                    normalize_first(self, &mut |me| me.level_def_eq_s(a1, b1) && me.level_def_eq_s(a2, b2))
                }
            }
            (LNode::IMax(a1, a2), LNode::IMax(b1, b2)) => self.level_def_eq_s(a1, b1) && self.level_def_eq_s(a2, b2),
            _ => {
                if self.try_assign_lmvar(a, b) || self.try_assign_lmvar(b, a) {
                    return true;
                }
                normalize_first(self, &mut |_| false)
            }
        }
    }

    fn try_assign_lmvar(&mut self, a: Level, b: Level) -> bool {
        let LNode::MVar(m) = self.m.st_ref().lv.get(a) else { return false };
        if !self.m.is_lassignable(m) || self.m.lassignment(m).is_some() {
            return false;
        }
        self.m.lassign_set(m, b);
        true
    }

    fn is_assignable_mvar(&self, d: &DefEq, m: u32) -> bool {
        if d.unify {
            self.m.is_assignable(m) && self.m.mdecl(m).kind != MKind::SyntheticOpaque
        } else {
            d.mvars_new.contains(&m)
        }
    }

    /// Lean's `isMillerPatternArgs`: the arguments are distinct variables opened by this `isDefEqS`.
    fn is_miller_pattern_args(&self, d: &DefEq, e: Expr) -> bool {
        let (_, args) = self.m.st_ref().app_args(e);
        let mut seen = FxHashSet::default();
        for &a in args.iter() {
            let E::FVar(x) = self.m.st_ref().get(a) else { return false };
            if self.fvar_index(x) == usize::MAX || self.fvar_index(x) < d.lctx_initial || !seen.insert(x) {
                return false;
            }
        }
        true
    }

    /// Lean's `mayAssign`.
    fn may_assign(&mut self, s: &mut SymState, t: Expr, v: Expr) -> bool {
        let Some(sx) = self.sym_max_fvar(s, v) else { return true };
        let Some(tx) = self.sym_max_fvar(s, t) else { return false };
        self.fvar_index(tx) >= self.fvar_index(sx)
    }

    fn try_assign_miller(&mut self, s: &mut SymState, d: &DefEq, t: Expr, v: Expr) -> R<LB> {
        let f = self.m.st_ref().app_fn(t);
        let E::MVar(m) = self.m.st_ref().get(f) else { return Ok(LB::Undef) };
        if !self.is_assignable_mvar(d, m) || !self.is_miller_pattern_args(d, t) {
            return Ok(LB::Undef);
        }
        let v = if matches!(self.m.st_ref().get(t), E::App(..)) {
            let (_, args) = self.m.st_ref().app_args(t);
            let l = self.m.mk_lambda(&args, v)?;
            self.sym_share_inc(s, l)?
        } else {
            v
        };
        if !self.may_assign(s, f, v) {
            return Ok(LB::Undef);
        }
        if d.mvars_to_check_type.contains(&m) {
            let mt = self.m.mdecl(m).ty;
            let vt = self.sym_infer(s, v)?;
            if !self.m.with_transparency(T::Reducible, |me| me.is_def_eq(mt, vt))? {
                return Ok(LB::False);
            }
        }
        self.m.assign(m, v);
        Ok(LB::True)
    }

    fn try_assign_unassigned(&mut self, s: &mut SymState, d: &DefEq, a: Expr, b: Expr) -> bool {
        for (t, v) in [(a, b), (b, a)] {
            let E::MVar(m) = self.m.st_ref().get(t) else { continue };
            if self.m.is_assigned(m) || !self.is_assignable_mvar(d, m) || !self.may_assign(s, t, v) {
                continue;
            }
            self.m.assign(m, v);
            return true;
        }
        false
    }

    fn d_binding(&mut self, s: &mut SymState, d: &DefEq, a: Expr, b: Expr) -> R<bool> {
        let saved = self.m.lctx();
        let mut fvars: Vec<Expr> = Vec::new();
        let mut ds2 = Vec::new();
        let (mut x1, mut x2) = (a, b);
        loop {
            match (self.m.st_ref().get(x1), self.m.st_ref().get(x2)) {
                (E::Pi(n, bi, d1, b1), E::Pi(_, _, d2, b2)) | (E::Lam(n, bi, d1, b1), E::Lam(_, _, d2, b2)) => {
                    let d1 = self.m.st().instantiate_rev(d1, &fvars);
                    let d1 = self.sym_share_inc(s, d1)?;
                    let d2 = self.m.st().instantiate_rev(d2, &fvars);
                    let d2 = self.sym_share_inc(s, d2)?;
                    let v = self.m.push_local(n, d1, None, bi, false);
                    fvars.push(v);
                    ds2.push(d2);
                    x1 = b1;
                    x2 = b2;
                }
                _ => break,
            }
        }
        let r = (|| {
            for (i, &x) in fvars.iter().enumerate() {
                let ft = self.m.fdecl(self.m.fvar_id(x)).ty;
                if !self.d_main(s, d, ft, ds2[i])? {
                    return Ok(false);
                }
            }
            let b1 = self.m.st().instantiate_rev(x1, &fvars);
            let b1 = self.sym_share_inc(s, b1)?;
            let b2 = self.m.st().instantiate_rev(x2, &fvars);
            let b2 = self.sym_share_inc(s, b2)?;
            self.d_main(s, d, b1, b2)
        })();
        self.m.set_lctx(saved);
        r
    }

    fn d_app_default(&mut self, s: &mut SymState, d: &DefEq, t: Expr, v: Expr) -> R<bool> {
        let E::App(f1, a1) = self.m.st_ref().get(t) else {
            if matches!(self.m.st_ref().get(v), E::App(..)) {
                return Ok(false);
            }
            return self.d_main(s, d, t, v);
        };
        let E::App(f2, a2) = self.m.st_ref().get(v) else { return Ok(false) };
        if !self.d_app_default(s, d, f1, f2)? {
            return Ok(false);
        }
        self.d_main(s, d, a1, a2)
    }

    fn d_app_with_info(&mut self, s: &mut SymState, d: &DefEq, t: Expr, v: Expr, i: usize, info: &ProofInstInfo) -> R<bool> {
        let E::App(f1, a1) = self.m.st_ref().get(t) else {
            if matches!(self.m.st_ref().get(v), E::App(..)) {
                return Ok(false);
            }
            return self.d_main(s, d, t, v);
        };
        let E::App(f2, a2) = self.m.st_ref().get(v) else { return Ok(false) };
        if !self.d_app_with_info(s, d, f1, f2, i.saturating_sub(1), info)? {
            return Ok(false);
        }
        if i < info.len() {
            let ai = info[i];
            if ai.is_instance {
                if self.try_assign_unassigned(s, d, a1, a2) {
                    return Ok(true);
                }
                return self.sym_is_def_eq_i(s, a1, a2);
            }
            if ai.is_proof {
                self.try_assign_unassigned(s, d, a1, a2);
                return Ok(true);
            }
        }
        self.d_main(s, d, a1, a2)
    }

    fn d_app(&mut self, s: &mut SymState, d: &DefEq, t: Expr, v: Expr) -> R<bool> {
        if !matches!(self.m.st_ref().get(t), E::App(..)) || !matches!(self.m.st_ref().get(v), E::App(..)) {
            return Ok(false);
        }
        let f = self.m.st_ref().app_fn(t);
        let E::Const(c, _) = self.m.st_ref().get(f) else { return self.d_app_default(s, d, t, v) };
        let Some(info) = self.sym_proof_inst_info(s, c)? else { return self.d_app_default(s, d, t, v) };
        let n = self.m.st_ref().app_nargs(t);
        self.d_app_with_info(s, d, t, v, n.saturating_sub(1), &info)
    }

    fn d_offset(&mut self, s: &mut SymState, d: &DefEq, t: Expr, v: Expr) -> R<LB> {
        let lb = |b: bool| if b { LB::True } else { LB::False };
        match (self.sym_is_nat_value(s, t), self.sym_is_nat_value(s, v)) {
            (Some(x), Some(y)) => Ok(lb(x == y)),
            (Some(x), None) => {
                let Some(Offset::Add(v2, k)) = self.sym_is_offset(s, v) else { return Ok(LB::Undef) };
                if k <= x {
                    let n = self.sym_mk_nat_lit(x - k);
                    let n = self.sym_share_inc(s, n)?;
                    Ok(lb(self.d_main(s, d, n, v2)?))
                } else {
                    Ok(LB::False)
                }
            }
            (None, Some(y)) => {
                let Some(Offset::Add(t2, k)) = self.sym_is_offset(s, t) else { return Ok(LB::Undef) };
                if k <= y {
                    let n = self.sym_mk_nat_lit(y - k);
                    let n = self.sym_share_inc(s, n)?;
                    Ok(lb(self.d_main(s, d, t2, n)?))
                } else {
                    Ok(LB::False)
                }
            }
            (None, None) => {
                let Some(Offset::Add(t2, k1)) = self.sym_is_offset(s, t) else { return Ok(LB::Undef) };
                let Some(Offset::Add(v2, k2)) = self.sym_is_offset(s, v) else { return Ok(LB::Undef) };
                if k1 == k2 {
                    Ok(lb(self.d_main(s, d, t2, v2)?))
                } else if k1 < k2 {
                    if k1.is_zero() {
                        return Ok(LB::Undef);
                    }
                    let n = self.sym_mk_nat_lit(k2 - k1);
                    let a = self.sym_mk_nat_add(v2, n);
                    let a = self.sym_share_inc(s, a)?;
                    Ok(lb(self.d_main(s, d, t2, a)?))
                } else {
                    if k2.is_zero() {
                        return Ok(LB::Undef);
                    }
                    let n = self.sym_mk_nat_lit(k1 - k2);
                    let a = self.sym_mk_nat_add(t2, n);
                    let a = self.sym_share_inc(s, a)?;
                    Ok(lb(self.d_main(s, d, a, v2)?))
                }
            }
        }
    }

    /// Lean's `isDefEqMain`.
    fn d_main(&mut self, s: &mut SymState, d: &DefEq, t: Expr, v: Expr) -> R<bool> {
        if t == v {
            return Ok(true);
        }
        let t2 = self.sym_eta_reduce(t);
        let v2 = self.sym_eta_reduce(v);
        if t2 != t || v2 != v {
            return self.d_main(s, d, t2, v2);
        }
        let (gt, gv) = (self.m.st_ref().get(t), self.m.st_ref().get(v));
        match (gt, gv) {
            (E::Nat(_) | E::BigNat(_) | E::Str(_), E::Nat(_) | E::BigNat(_) | E::Str(_)) => return Ok(t == v),
            (E::Sort(a), E::Sort(b)) => return Ok(self.level_def_eq_s(a, b)),
            (E::Lam(..), E::Lam(..)) | (E::Pi(..), E::Pi(..)) => return self.d_binding(s, d, t, v),
            (E::MData(_, x), _) => return self.d_main(s, d, x, v),
            (_, E::MData(_, y)) => return self.d_main(s, d, t, y),
            (E::FVar(x), E::FVar(y)) => {
                if !d.zeta_delta {
                    return Ok(x == y);
                }
                if x == y {
                    return Ok(true);
                }
                let (vx, vy) = (self.m.fdecl(x).val, self.m.fdecl(y).val);
                if vx.is_none() && vy.is_none() {
                    return Ok(false);
                }
                if self.fvar_index(x) < self.fvar_index(y) {
                    let Some(v2) = vy else { return Ok(false) };
                    return self.d_main(s, d, t, v2);
                }
                let Some(v1) = vx else { return Ok(false) };
                return self.d_main(s, d, v1, v);
            }
            (E::Const(c1, u1), E::Const(c2, u2)) => {
                if c1 != c2 {
                    return Ok(false);
                }
                let a = self.m.st_ref().lv.list_get(u1).to_vec();
                let b = self.m.st_ref().lv.list_get(u2).to_vec();
                return Ok(a.len() == b.len() && a.iter().zip(&b).all(|(&x, &y)| self.level_def_eq_s(x, y)));
            }
            (E::BVar(_), _) | (_, E::BVar(_)) => return err("isDefEqS: loose bound variable"),
            (E::Proj(..), _) | (_, E::Proj(..)) => return err("unexpected kernel projection term during structural definitional equality\npre-process and fold them as projection applications"),
            (E::Let(..), _) | (_, E::Let(..)) => return err("unexpected let-declaration term during structural definitional equality\npre-process and zeta-reduce them"),
            _ => {}
        }
        let tf = self.m.st_ref().app_fn(t);
        let vf = self.m.st_ref().app_fn(v);
        if self.is_assigned_mvar(tf) {
            let t2 = self.m.instantiate_mvars(t);
            let t2 = self.sym_share_inc(s, t2)?;
            return self.d_main(s, d, t2, v);
        }
        if self.is_assigned_mvar(vf) {
            let v2 = self.m.instantiate_mvars(v);
            let v2 = self.sym_share_inc(s, v2)?;
            return self.d_main(s, d, t, v2);
        }
        match self.try_assign_miller(s, d, t, v)? {
            LB::True => return Ok(true),
            LB::False => return Ok(false),
            LB::Undef => {}
        }
        match self.try_assign_miller(s, d, v, t)? {
            LB::True => return Ok(true),
            LB::False => return Ok(false),
            LB::Undef => {}
        }
        match self.d_offset(s, d, t, v)? {
            LB::True => return Ok(true),
            LB::False => return Ok(false),
            LB::Undef => {}
        }
        if let E::FVar(x) = self.m.st_ref().get(t) {
            if !d.zeta_delta {
                return Ok(false);
            }
            let Some(v1) = self.m.fdecl(x).val else { return Ok(false) };
            return self.d_main(s, d, v1, v);
        }
        if let E::FVar(y) = self.m.st_ref().get(v) {
            if !d.zeta_delta {
                return Ok(false);
            }
            let Some(v2) = self.m.fdecl(y).val else { return Ok(false) };
            return self.d_main(s, d, t, v2);
        }
        self.d_app(s, d, t, v)
    }
}
