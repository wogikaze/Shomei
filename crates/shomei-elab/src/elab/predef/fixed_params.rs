//! Lean's `FixedParams`: which parameters of a recursive group are passed unchanged to every recursive call, and
//! how they correspond across the functions of the group.
use super::super::Elab;
use super::PreDef;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::{msg_data::MsgData, trace::Class};
use crate::meta::{R, err};

/// The analysis state (Lean's `FixedParams.Info`): `graph[callee][arg]` is `None` once the parameter is known to
/// vary, else for each caller the caller's parameter it is passed, if any.
struct Info {
    graph: Vec<Vec<Option<Vec<Option<usize>>>>>,
    /// `rev_deps[f][i]`: the parameters of `f` whose types depend on parameter `i`.
    rev_deps: Vec<Vec<Vec<usize>>>,
}

impl Info {
    fn init(rev_deps: Vec<Vec<Vec<usize>>>) -> Info {
        let n = rev_deps.len();
        let graph = rev_deps.iter().map(|deps| vec![Some(vec![None; n]); deps.len()]).collect();
        let mut info = Info { graph, rev_deps };
        for f in 0..n {
            for p in 0..info.graph[f].len() {
                if let Some(c) = &mut info.graph[f][p] {
                    c[f] = Some(p);
                }
            }
        }
        info
    }
    /// `Info.format`: a line per function, each parameter `❌` when varying, else its callers' parameters.
    fn format(&self) -> String {
        let lines: Vec<String> = self.graph.iter().map(|params| {
            let params: Vec<String> = params.iter().map(|p| match p {
                None => "❌".to_string(),
                Some(callers) => {
                    let callers: Vec<String> = callers.iter().map(|c| c.map_or("?".to_string(), |i| format!("#{}", i + 1))).collect();
                    format!("[{}]", callers.join(" "))
                }
            }).collect();
            format!("• {}", params.join(" "))
        }).collect();
        lines.join("\n")
    }

    fn may_be_fixed(&self, f: usize, p: usize) -> bool {
        self.graph[f][p].is_some()
    }
    fn set_varying(&mut self, f: usize, p: usize) {
        if !self.may_be_fixed(f, p) {
            return;
        }
        self.graph[f][p] = None;
        for g in 0..self.graph.len() {
            for q in 0..self.graph[g].len() {
                if let Some(c) = &self.graph[g][q]
                    && c[f] == Some(p)
                {
                    self.set_varying(g, q);
                }
            }
        }
        for d in self.rev_deps[f][p].clone() {
            self.set_varying(f, d);
        }
    }
    fn caller_param(&self, callee: usize, arg: usize, caller: usize) -> Option<usize> {
        self.graph[callee][arg].as_ref().and_then(|c| c[caller])
    }
    fn set_caller_param(&mut self, callee: usize, arg: usize, caller: usize, param: usize) {
        if !self.may_be_fixed(callee, arg) {
            return;
        }
        if !self.may_be_fixed(caller, param) {
            self.set_varying(callee, arg);
            return;
        }
        if let Some(p2) = self.caller_param(callee, arg, caller) {
            if p2 != param {
                self.set_varying(callee, arg);
            }
            return;
        }
        if let Some(c) = &mut self.graph[callee][arg] {
            c[caller] = Some(param);
        }
        if let Some(cp) = self.graph[caller][param].clone() {
            for (g, q) in cp.iter().enumerate() {
                if let Some(q) = *q {
                    self.set_caller_param(callee, arg, g, q);
                }
            }
        }
        for g in 0..self.graph.len() {
            for q in 0..self.graph[g].len() {
                if let Some(c) = &self.graph[g][q]
                    && c[callee] == Some(arg)
                {
                    self.set_caller_param(g, q, caller, param);
                }
            }
        }
    }
}

/// For one function, its parameters mapped to the indices of the group's fixed parameters (Lean's
/// `FixedParamPerm`); its length is the function's arity.
pub type FixedParamPerm = Vec<Option<usize>>;

/// Lean's `FixedParamPerms`.
#[derive(Clone, Debug)]
pub struct FixedParamPerms {
    pub num_fixed: usize,
    pub perms: Vec<FixedParamPerm>,
    pub rev_deps: Vec<Vec<Vec<usize>>>,
}

pub fn is_fixed(perm: &FixedParamPerm, i: usize) -> bool {
    perm.get(i).is_some_and(|x| x.is_some())
}

/// Lean's `FixedParamPerm.pickVarying`.
pub fn pick_varying<T: Copy>(perm: &FixedParamPerm, xs: &[T]) -> Vec<T> {
    xs.iter().enumerate().filter(|(i, _)| !is_fixed(perm, *i)).map(|(_, &x)| x).collect()
}

/// Lean's `FixedParamPerm.pickFixed`.
pub fn pick_fixed<T: Copy>(perm: &FixedParamPerm, xs: &[T]) -> Vec<T> {
    let n = perm.iter().filter(|x| x.is_some()).count();
    let mut out: Vec<Option<T>> = vec![None; n];
    for (i, &x) in xs.iter().enumerate() {
        if let Some(Some(k)) = perm.get(i) {
            out[*k] = Some(x);
        }
    }
    out.into_iter().map(|x| x.expect("pickFixed")).collect()
}

/// Lean's `FixedParamPerm.buildArgs`: fixed and varying arguments interleaved in parameter order, extra varying
/// arguments appended.
pub fn build_args<T: Copy>(perm: &FixedParamPerm, fixed: &[T], varying: &[T]) -> Vec<T> {
    let mut xs = Vec::new();
    let mut j = 0;
    for (i, p) in perm.iter().enumerate() {
        match p {
            Some(k) => xs.push(fixed[*k]),
            None => {
                if j < varying.len() {
                    xs.push(varying[j]);
                    j += 1;
                } else {
                    assert!(perm[i..].iter().all(|x| x.is_none()), "FixedParams.buildArgs: too few varying args");
                    return xs;
                }
            }
        }
    }
    xs.extend_from_slice(&varying[j..]);
    xs
}

impl FixedParamPerms {
    /// Lean's `FixedParamPerms.erase`: the fixed parameters `toErase[f]` of each function become varying, with
    /// every fixed parameter whose type depends on them. Returns the new perms, the fixed locals kept and those
    /// erased.
    pub fn erase(&self, xs: &[Expr], to_erase: &[Vec<usize>]) -> (FixedParamPerms, Vec<Expr>, Vec<Expr>) {
        let mut mask = vec![false; self.num_fixed];
        for (paths, perm) in to_erase.iter().zip(&self.perms) {
            for &p in paths {
                if let Some(k) = perm[p] {
                    mask[k] = true;
                }
            }
        }
        let mut changed = true;
        while changed {
            changed = false;
            for (f, perm) in self.perms.iter().enumerate() {
                for (p1, k1) in perm.iter().enumerate() {
                    if let Some(k1) = k1
                        && mask[*k1]
                    {
                        for &p2 in &self.rev_deps[f][p1] {
                            if let Some(k2) = perm[p2]
                                && !mask[k2]
                            {
                                mask[k2] = true;
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
        let mut reindex = Vec::new();
        let mut erased = Vec::new();
        let mut keep = Vec::new();
        for (k, &x) in xs.iter().enumerate() {
            if mask[k] {
                reindex.push(None);
                erased.push(x);
            } else {
                reindex.push(Some(keep.len()));
                keep.push(x);
            }
        }
        let perms = self.perms.iter().map(|perm| perm.iter().map(|p| p.and_then(|k| reindex[k])).collect()).collect();
        (FixedParamPerms { num_fixed: keep.len(), perms, rev_deps: self.rev_deps.clone() }, keep, erased)
    }
}

impl<C: Core> Elab<C> {
    /// Lean's `getParamRevDeps`.
    pub(super) fn param_rev_deps(&mut self, value: Expr) -> Vec<Vec<usize>> {
        let saved = self.m.lctx();
        let (xs, _) = self.lambda_telescope(value);
        let mut out = Vec::new();
        for i in 0..xs.len() {
            let mut deps = Vec::new();
            for j in i + 1..xs.len() {
                let t = self.m.fdecl(self.m.fvar_id(xs[j])).ty;
                if self.depends_on_local(t, xs[i]) {
                    deps.push(j);
                }
            }
            out.push(deps);
        }
        self.m.set_lctx(saved);
        out
    }

    /// Lean's `getFixedParamsInfo`; the group's functions must be in the environment (as axioms).
    fn fixed_params_info(&mut self, preds: &[PreDef]) -> R<Info> {
        let rev_deps: Vec<Vec<Vec<usize>>> = preds.iter().map(|p| self.param_rev_deps(p.value)).collect();
        let arities: Vec<usize> = rev_deps.iter().map(|d| d.len()).collect();
        let mut info = Info::init(rev_deps);
        let names: Vec<crate::name::Name> = preds.iter().map(|p| p.name).collect();
        for (caller, p) in preds.iter().enumerate() {
            let saved = self.m.lctx();
            let (params, body) = self.lambda_telescope(p.value);
            let mut seen = rustc_hash::FxHashSet::default();
            let r = self.fixed_params_visit(body, caller, &params, &names, &arities, &mut info, &mut seen);
            self.m.set_lctx(saved);
            r?;
        }
        if self.m.opts().trace_meta.enabled(Class::FixedParams) {
            // `getFixedParams:{info.format.indentD}`.
            let text = format!("getFixedParams:\n  {}", info.format().replace('\n', "\n  "));
            self.m.trace_data(Class::FixedParams, text.into());
            self.retain_meta_traces()?;
        }
        Ok(info)
    }

    /// `getFixedParams`' trace of a varying argument with the recursive call's local context.
    fn trace_not_fixed(&mut self, callee: usize, arg: usize, e: Expr, reason: impl FnOnce() -> MsgData) -> R<()> {
        if self.m.opts().trace_meta.enabled(Class::FixedParams) {
            let head = format!("getFixedParams: notFixed {callee} {arg}:\nIn ");
            self.m.trace_data(Class::FixedParams, crate::md![head, e, "\n", reason()]);
            self.retain_meta_traces()?;
        }
        Ok(())
    }

    /// The pre-order visit of `getFixedParamsInfo`'s `Meta.transform` (constant heads skipped).
    #[allow(clippy::too_many_arguments)]
    fn fixed_params_visit(
        &mut self,
        e: Expr,
        caller: usize,
        params: &[Expr],
        names: &[crate::name::Name],
        arities: &[usize],
        info: &mut Info,
        seen: &mut rustc_hash::FxHashSet<Expr>,
    ) -> R<()> {
        if !seen.insert(e) {
            return Ok(());
        }
        let (f, args) = self.m.st_ref().app_args(e);
        if let Some(n) = self.m.st_ref().const_name(f)
            && let Some(callee) = names.iter().position(|&x| x == n)
        {
            for arg_idx in 0..arities[callee] {
                if !info.may_be_fixed(callee, arg_idx) {
                    continue;
                }
                if arg_idx >= args.len() {
                    self.trace_not_fixed(callee, arg_idx, e, || format!("too few arguments for {arg_idx}").into())?;
                    info.set_varying(callee, arg_idx);
                    continue;
                }
                let arg = args[arg_idx];
                if let Some(param_idx) = info.caller_param(callee, arg_idx, caller) {
                    let param = params[param_idx];
                    if !self.is_def_eq_fixed(param, arg)? {
                        self.trace_not_fixed(callee, arg_idx, e, || crate::md![param, " =/= ", arg])?;
                        info.set_varying(callee, arg_idx);
                    }
                } else {
                    let mut any = false;
                    for (param_idx, &param) in params.iter().enumerate() {
                        if info.may_be_fixed(caller, param_idx) && self.is_def_eq_fixed(param, arg)? {
                            info.set_caller_param(callee, arg_idx, caller, param_idx);
                            any = true;
                        }
                    }
                    if !any {
                        self.trace_not_fixed(callee, arg_idx, e, || crate::md![arg, " not matched"])?;
                        info.set_varying(callee, arg_idx);
                    }
                }
            }
        }
        match self.m.st_ref().get(e) {
            E::App(..) => {
                if self.m.st_ref().const_name(f).is_none() {
                    self.fixed_params_visit(f, caller, params, names, arities, info, seen)?;
                }
                for &a in args.iter() {
                    self.fixed_params_visit(a, caller, params, names, arities, info, seen)?;
                }
            }
            E::Lam(..) | E::Pi(..) => {
                let saved = self.m.lctx();
                let mut xs = Vec::new();
                let mut b = e;
                loop {
                    match self.m.st_ref().get(b) {
                        E::Lam(x, bi, d, body) | E::Pi(x, bi, d, body) if self.same_binder(e, b) => {
                            let d = self.m.st().instantiate_rev(d, &xs);
                            self.fixed_params_visit(d, caller, params, names, arities, info, seen)?;
                            xs.push(self.m.push_local(x, d, None, bi, false));
                            b = body;
                        }
                        _ => break,
                    }
                }
                let b = self.m.st().instantiate_rev(b, &xs);
                let r = self.fixed_params_visit(b, caller, params, names, arities, info, seen);
                self.m.set_lctx(saved);
                r?;
            }
            E::Let(x, t, v, b, nd) => {
                self.fixed_params_visit(t, caller, params, names, arities, info, seen)?;
                self.fixed_params_visit(v, caller, params, names, arities, info, seen)?;
                let saved = self.m.lctx();
                let l = self.m.push_local(x, t, Some(v), crate::expr::BI::Default, nd);
                let b = self.m.st().instantiate1(b, l);
                let r = self.fixed_params_visit(b, caller, params, names, arities, info, seen);
                self.m.set_lctx(saved);
                r?;
            }
            E::MData(_, x) | E::Proj(_, _, x) => self.fixed_params_visit(x, caller, params, names, arities, info, seen)?,
            _ => {}
        }
        Ok(())
    }

    /// Whether `b` is a binder of the same sort (lambda or forall) as `e`.
    fn same_binder(&self, e: Expr, b: Expr) -> bool {
        matches!((self.m.st_ref().get(e), self.m.st_ref().get(b)), (E::Lam(..), E::Lam(..)) | (E::Pi(..), E::Pi(..)))
    }

    /// `withoutProofIrrelevance <| withReducible <| isDefEq param arg`.
    fn is_def_eq_fixed(&mut self, param: Expr, arg: Expr) -> R<bool> {
        if param == arg {
            return Ok(true);
        }
        // `withoutProofIrrelevance <| withReducible <| isDefEq param arg`.
        let s = self.m.save();
        let irrel = std::mem::replace(&mut self.m.cfg_mut().no_proof_irrel, true);
        let r = self.is_def_eq_reducible(param, arg);
        self.m.cfg_mut().no_proof_irrel = irrel;
        let r = r?;
        if !r {
            self.m.restore(s);
        }
        Ok(r)
    }

    /// Lean's `getFixedParamPerms`; the group's functions must be in the environment (as axioms).
    pub(super) fn fixed_param_perms(&mut self, preds: &[PreDef]) -> R<FixedParamPerms> {
        let info = self.fixed_params_info(preds)?;
        let mut first: FixedParamPerm = Vec::new();
        let mut num_fixed = 0;
        for (p, pi) in info.graph[0].iter().enumerate() {
            match pi {
                Some(c) => {
                    if c[0] != Some(p) {
                        return err("getFixedParamPerms: inconsistent analysis");
                    }
                    first.push(Some(num_fixed));
                    num_fixed += 1;
                }
                None => first.push(None),
            }
        }
        let mut perms = vec![first.clone()];
        for f in 1..info.graph.len() {
            let mut perm = Vec::new();
            for pi in &info.graph[f] {
                match pi {
                    Some(c) => match c[0] {
                        Some(q) => perm.push(first[q]),
                        None => return err("getFixedParamPerms: incomplete paramInfo"),
                    },
                    None => perm.push(None),
                }
            }
            perms.push(perm);
        }
        Ok(FixedParamPerms { num_fixed, perms, rev_deps: info.rev_deps })
    }

    /// Lean's `FixedParamPerm.forallTelescope`: the fixed parameters of `ty` as locals, in fixed-index order.
    pub(super) fn fixed_forall_telescope(&mut self, perm: &FixedParamPerm, ty: Expr) -> R<Vec<Expr>> {
        let n = perm.iter().filter(|x| x.is_some()).count();
        let mut xs: Vec<Option<Expr>> = vec![None; n];
        let mut t = ty;
        for p in perm {
            match p {
                Some(k) => {
                    let (ys, t2) = self.forall_bounded_clean(t, 1)?;
                    if ys.len() != 1 {
                        return err("FixedParamPerm.forallTelescope: not a function type");
                    }
                    xs[*k] = Some(ys[0]);
                    t = t2;
                }
                None => {
                    if xs.iter().all(|x| x.is_some()) {
                        break;
                    }
                    let w = self.m.whnf(t)?;
                    let E::Pi(_, _, _, b) = self.m.st_ref().get(w) else { return err("FixedParamPerm.forallTelescope: not a function type") };
                    // The body may mention the varying parameter only if a later fixed parameter's type does,
                    // which the analysis rules out.
                    t = b;
                }
            }
        }
        Ok(xs.into_iter().map(|x| x.expect("fixed parameter")).collect())
    }

    /// Lean's `FixedParamPerm.instantiateForall`.
    pub(super) fn fixed_instantiate_forall(&mut self, perm: &FixedParamPerm, ty: Expr, xs: &[Expr]) -> R<Expr> {
        self.fixed_inst_go(perm, 0, ty, xs, false)
    }

    /// Lean's `FixedParamPerm.instantiateLambda`.
    pub(super) fn fixed_instantiate_lambda(&mut self, perm: &FixedParamPerm, value: Expr, xs: &[Expr]) -> R<Expr> {
        self.fixed_inst_go(perm, 0, value, xs, true)
    }

    fn fixed_inst_go(&mut self, perm: &FixedParamPerm, i: usize, e: Expr, xs: &[Expr], lambda: bool) -> R<Expr> {
        if i == perm.len() {
            return Ok(e);
        }
        match perm[i] {
            Some(k) => {
                let e = if lambda { self.instantiate_lambda(e, &[xs[k]])? } else { self.instantiate_forall(e, &[xs[k]])? };
                self.fixed_inst_go(perm, i + 1, e, xs, lambda)
            }
            None => {
                if lambda && perm[i + 1..].iter().all(|x| x.is_none()) {
                    return Ok(e);
                }
                let saved = self.m.lctx();
                let r = (|| {
                    let (ys, body) = if lambda { self.lambda_bounded(e, 1) } else { self.forall_bounded(e, 1)? };
                    if ys.len() != 1 {
                        return err("FixedParamPerm.instantiate: too few binders");
                    }
                    let body = self.fixed_inst_go(perm, i + 1, body, xs, lambda)?;
                    if lambda { self.m.mk_lambda(&ys, body) } else { self.m.mk_forall(&ys, body) }
                })();
                self.m.set_lctx(saved);
                r
            }
        }
    }
}
