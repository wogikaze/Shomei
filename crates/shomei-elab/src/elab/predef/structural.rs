//! Lean's structural recursion (`Elab/PreDefinition/Structural`): recursive calls on a structurally smaller
//! argument become projections out of `.below`, and the functions become `.brecOn` applications.
use super::super::Elab;
use super::fixed_params::{FixedParamPerm, FixedParamPerms, build_args, is_fixed, pick_varying};
use super::PreDef;
use super::termination::TerminationMeasure;
use crate::core::Core;
use crate::env::{Const, Kind};
use crate::expr::{BI, E, Expr};
use crate::level::Level;
use crate::meta::{MKind, R, err, msg_data::MsgData};
use crate::name::Name;

/// A mutually inductive group with its universe levels and parameters (Lean's `IndGroupInst`).
#[derive(Clone, Debug)]
pub struct IndGroupInst {
    pub all: Vec<Name>,
    pub num_nested: usize,
    pub levels: Vec<Level>,
    pub params: Vec<Expr>,
}

impl IndGroupInst {
    pub fn num_motives(&self) -> usize {
        self.all.len() + self.num_nested
    }
}

/// The argument a structurally recursive function recurses on (Lean's `RecArgInfo`); its terms mention the fixed
/// parameters only.
#[derive(Clone, Debug)]
pub struct RecArgInfo {
    pub fn_name: Name,
    pub perm: FixedParamPerm,
    pub rec_arg_pos: usize,
    pub indices_pos: Vec<usize>,
    pub group: IndGroupInst,
    pub ind_idx: usize,
}

/// The clique's functions defined without recursion, and each function's recursion argument.
pub(super) struct NonRec {
    pub preds: Vec<PreDef>,
    pub rec_arg_pos: Vec<usize>,
    /// The fixed parameters, those recursed on (and their indices) varying.
    pub perms: FixedParamPerms,
}

/// For each type former of the group, the functions recursing on it, in order (Lean's `Positions`).
type Positions = Vec<Vec<usize>>;

/// The `.brecOn` of each type former with levels, parameters and packed motives (Lean's `mkBRecOnConst` result).
struct BreconConst {
    names: Vec<Name>,
    levels: Vec<Level>,
    params: Vec<Expr>,
    /// The packed motives; empty while they are computed.
    packed: Vec<Expr>,
}

impl BreconConst {
    fn apply<C: Core>(&self, e: &mut Elab<C>, idx: usize) -> Expr {
        let f = e.m.st().cnst(self.names[idx], &self.levels);
        let f = e.m.st().apps(f, &self.params);
        e.m.st().apps(f, &self.packed)
    }
}

/// Lean's `RecArgInfo.pickIndicesMajor`: the indices and major argument among the varying arguments `xs`, and
/// the other varying arguments.
pub(super) fn pick_indices_major(info: &RecArgInfo, xs: &[Expr], dummy: Expr) -> (Vec<Expr>, Vec<Expr>) {
    let nf = info.perm.iter().filter(|x| x.is_some()).count();
    let xs = build_args(&info.perm, &vec![dummy; nf], xs);
    let mut pos = info.indices_pos.clone();
    pos.push(info.rec_arg_pos);
    let major: Vec<Expr> = pos.iter().map(|&j| xs[j]).collect();
    let other: Vec<Expr> = (0..xs.len()).filter(|i| !pos.contains(i) && !is_fixed(&info.perm, *i)).map(|i| xs[i]).collect();
    (major, other)
}

impl<C: Core> Elab<C> {
    fn dummy(&mut self) -> Expr {
        self.m.st().sort(Level(0))
    }

    /// Lean's `IndGroupInfo.brecOnName`.
    pub(super) fn brecon_name(&mut self, g: &IndGroupInst, idx: usize) -> Name {
        if idx < g.all.len() {
            self.m.st().names.str(g.all[idx], "brecOn")
        } else {
            let j = idx - g.all.len() + 1;
            self.m.st().names.str(g.all[0], &format!("brecOn_{j}"))
        }
    }

    /// Lean's `IndGroupInst.isDefEq`.
    fn group_def_eq(&mut self, a: &IndGroupInst, b: &IndGroupInst) -> bool {
        if a.all != b.all || a.num_nested != b.num_nested || a.levels.len() != b.levels.len() || a.params.len() != b.params.len() {
            return false;
        }
        for (&u, &v) in a.levels.iter().zip(&b.levels) {
            let u = self.m.normalize_level(u);
            let v = self.m.normalize_level(v);
            if u != v {
                return false;
            }
        }
        for (&x, &y) in a.params.iter().zip(&b.params) {
            if !self.is_def_eq_guarded(x, y) {
                return false;
            }
        }
        true
    }

    /// Lean's `IndGroupInst.nestedTypeFormers`: the nested type formers of the group, from its recursor's motives.
    fn nested_type_formers(&mut self, g: &IndGroupInst) -> R<Vec<Expr>> {
        if g.num_nested == 0 {
            return Ok(Vec::new());
        }
        let rec = self.m.st().names.str(g.all[0], "rec");
        let Some(c) = self.m.find(rec) else { return err("nestedTypeFormers: no recursor") };
        let (rec_lparams, nmotives) = match &c.kind {
            Kind::Rec { nmotives, .. } => (c.lparams.len(), *nmotives as usize),
            _ => return err("nestedTypeFormers: not a recursor"),
        };
        let lvls: Vec<Level> = if g.levels.len() == rec_lparams {
            g.levels.clone()
        } else {
            let mut v = vec![Level(0)];
            v.extend_from_slice(&g.levels);
            v
        };
        let f = self.cnst(rec, &lvls);
        let aux = self.m.st().apps(f, &g.params);
        let motives = self.infer_argument_types_n(nmotives, aux)?;
        let mut out = Vec::new();
        for &mt in &motives[g.all.len()..] {
            let saved = self.m.lctx();
            let (xs, _) = self.m.forall_telescope_reducing(mt)?;
            let r = (|| {
                let (last, init) = xs.split_last().ok_or_else(|| crate::meta::Ex::error("nestedTypeFormers: motive without arguments"))?;
                let t = self.m.infer(*last)?;
                self.m.mk_forall(init, t)
            })();
            self.m.set_lctx(saved);
            out.push(r?);
        }
        Ok(out)
    }

    /// The recursive functions as axioms (Lean's `withRecFunsAsAxioms`), for type inference over their applications.
    pub(super) fn add_rec_funs_as_axioms(&mut self, preds: &[PreDef]) {
        for p in preds {
            if self.m.find(p.name).is_none() || self.m.is_hidden(p.name) {
                let exported = self.aux_export(p.name, super::super::decl::AuxKind::Axiom);
                self.m.add_aux(Const { name: p.name, lparams: p.lparams.clone(), ty: p.ty, kind: Kind::Axiom, unsafe_: p.modifiers.unsafe_ }, exported);
            }
        }
    }

    /// Lean's `Structural.preprocess` on a value without `recApp` annotations: abstracted proofs over a recursive
    /// function unfolded (`unfoldIfArgIsAppOf`), and beta-redexes whose head mentions a recursive function reduced.
    fn structural_preprocess(&mut self, e: Expr, names: &[Name], num_section_vars: usize) -> Expr {
        let e = self.unfold_if_arg_is_app_of(e, names, num_section_vars);
        let mut cache = rustc_hash::FxHashMap::default();
        self.beta_rec_visit(e, names, &mut cache)
    }

    fn beta_rec_visit(&mut self, e: Expr, names: &[Name], cache: &mut rustc_hash::FxHashMap<Expr, Expr>) -> Expr {
        if let Some(&r) = cache.get(&e) {
            return r;
        }
        let (f, args) = self.m.st_ref().app_args(e);
        let r = if !args.is_empty() && self.m.st_ref().is_beta_fn(f) && self.mentions_any(f, names) {
            let r = self.m.st().head_beta(e);
            self.beta_rec_visit(r, names, cache)
        } else {
            match self.m.st_ref().get(e) {
                E::App(..) => {
                    let f2 = self.beta_rec_visit(f, names, cache);
                    let args2: Vec<Expr> = args.iter().map(|&a| self.beta_rec_visit(a, names, cache)).collect();
                    self.m.st().apps(f2, &args2)
                }
                E::Lam(x, bi, t, b) => {
                    let t = self.beta_rec_visit(t, names, cache);
                    let b = self.beta_rec_visit(b, names, cache);
                    self.m.st().lam(x, bi, t, b)
                }
                E::Pi(x, bi, t, b) => {
                    let t = self.beta_rec_visit(t, names, cache);
                    let b = self.beta_rec_visit(b, names, cache);
                    self.m.st().pi(x, bi, t, b)
                }
                E::Let(x, t, v, b, nd) => {
                    let t = self.beta_rec_visit(t, names, cache);
                    let v = self.beta_rec_visit(v, names, cache);
                    let b = self.beta_rec_visit(b, names, cache);
                    self.m.st().mk(E::Let(x, t, v, b, nd))
                }
                E::MData(kv, x) => {
                    let x = self.beta_rec_visit(x, names, cache);
                    self.m.st().mdata(kv, x)
                }
                E::Proj(s, i, x) => {
                    let x = self.beta_rec_visit(x, names, cache);
                    self.m.st().mk(E::Proj(s, i, x))
                }
                _ => e,
            }
        };
        cache.insert(e, r);
        r
    }

    /// Lean's `unfoldIfArgIsAppOf`: applications of a theorem to a recursive function applied to at most the
    /// section variables are unfolded.
    pub(super) fn unfold_if_arg_is_app_of(&mut self, e: Expr, names: &[Name], num_section_vars: usize) -> Expr {
        if !self.mentions_any(e, names) {
            return e;
        }
        let (f, args) = self.m.st_ref().app_args(e);
        if let E::Const(c, us) = self.m.st_ref().get(f) {
            let interesting = args.iter().any(|&a| {
                let (af, axs) = self.m.st_ref().app_args(a);
                self.m.st_ref().const_name(af).is_some_and(|n| names.contains(&n)) && axs.len() <= num_section_vars
            });
            if interesting && let Some(Const { kind: Kind::Thm { .. }, .. }) = self.m.find(c) {
                let v = self.m.instantiate_value(c, us).expect("theorem value");
                let r = self.m.st().beta(v, &args);
                return self.unfold_if_arg_is_app_of(r, names, num_section_vars);
            }
        }
        match self.m.st_ref().get(e) {
            E::App(..) => {
                let f2 = self.unfold_if_arg_is_app_of(f, names, num_section_vars);
                let args2: Vec<Expr> = args.iter().map(|&a| self.unfold_if_arg_is_app_of(a, names, num_section_vars)).collect();
                self.m.st().apps(f2, &args2)
            }
            E::Lam(x, bi, t, b) => {
                let t = self.unfold_if_arg_is_app_of(t, names, num_section_vars);
                let b = self.unfold_if_arg_is_app_of(b, names, num_section_vars);
                self.m.st().lam(x, bi, t, b)
            }
            E::Pi(x, bi, t, b) => {
                let t = self.unfold_if_arg_is_app_of(t, names, num_section_vars);
                let b = self.unfold_if_arg_is_app_of(b, names, num_section_vars);
                self.m.st().pi(x, bi, t, b)
            }
            E::Let(x, t, v, b, nd) => {
                let t = self.unfold_if_arg_is_app_of(t, names, num_section_vars);
                let v = self.unfold_if_arg_is_app_of(v, names, num_section_vars);
                let b = self.unfold_if_arg_is_app_of(b, names, num_section_vars);
                self.m.st().mk(E::Let(x, t, v, b, nd))
            }
            E::MData(kv, x) => {
                let x = self.unfold_if_arg_is_app_of(x, names, num_section_vars);
                self.m.st().mdata(kv, x)
            }
            E::Proj(s, i, x) => {
                let x = self.unfold_if_arg_is_app_of(x, names, num_section_vars);
                self.m.st().mk(E::Proj(s, i, x))
            }
            _ => e,
        }
    }

    /// Lean's `getRecArgInfo`: whether parameter `i` of `xs` (all parameters, fixed ones included) can be
    /// recursed on.
    pub(super) fn rec_arg_info(&mut self, fn_name: Name, perm: &FixedParamPerm, xs: &[Expr], i: usize) -> R<RecArgInfo> {
        if i >= xs.len() {
            return err(format!("the index #{} exceeds {}, the number of parameters", i + 1, xs.len()));
        }
        if is_fixed(perm, i) {
            return err("it is unchanged in the recursive calls");
        }
        let x = xs[i];
        let d = self.m.fdecl(self.m.fvar_id(x)).clone();
        if d.val.is_some() {
            return err("it is a let-binding");
        }
        let xt = self.whnf_d(d.ty)?;
        let (f, args) = self.m.st_ref().app_args(xt);
        let E::Const(ind, us) = self.m.st_ref().get(f) else { return err("its type is not an inductive") };
        let Some(Const { kind: Kind::Induct { nparams, all, nnested, .. }, .. }) = self.m.find(ind) else { return err("its type is not an inductive") };
        let (np, all, nnested) = (*nparams as usize, all.clone(), *nnested as usize);
        let params: Vec<Expr> = args[..np.min(args.len())].to_vec();
        let indices: Vec<Expr> = args[np.min(args.len())..].to_vec();
        if !indices.iter().all(|&j| matches!(self.m.st_ref().get(j), E::FVar(_))) {
            return self.throw_msg(crate::md!("its type ", MsgData::Name(ind),
                " is an inductive family and indices are not variables", MsgData::Indent(xt)));
        }
        for (a, &j) in indices.iter().enumerate() {
            if indices[..a].contains(&j) {
                return self.throw_msg(crate::md!("its type ", MsgData::Name(ind),
                    " is an inductive family and indices are not pairwise distinct", MsgData::Indent(xt)));
            }
        }
        let ys = pick_varying(perm, xs);
        for &index in &indices {
            let it = self.m.infer(index)?;
            for &y in &ys {
                if !indices.contains(&y) && self.depends_on_local(it, y) {
                    return self.throw_msg(crate::md!("its type ", MsgData::Name(ind), " is an inductive family",
                        MsgData::Indent(xt), "\nand index", MsgData::Indent(index), "\ndepends on the non index", MsgData::Indent(y)));
                }
            }
        }
        for &p in &params {
            for &y in &ys {
                if self.depends_on_local(p, y) {
                    return self.throw_msg(crate::md!("its type is an inductive datatype", MsgData::Indent(xt),
                        "\nand the datatype parameter", MsgData::Indent(p), "\ndepends on the function parameter",
                        MsgData::Indent(y), "\nwhich is not fixed."));
                }
            }
        }
        let ind_idx = all.iter().position(|&n| n == ind).expect("inductive in its group");
        let indices_pos = indices.iter().map(|j| xs.iter().position(|y| y == j).expect("index among the parameters")).collect();
        let levels = self.m.st_ref().lv.list_get(us).to_vec();
        Ok(RecArgInfo { fn_name, perm: perm.clone(), rec_arg_pos: i, indices_pos, group: IndGroupInst { all, num_nested: nnested, levels, params }, ind_idx })
    }

    fn pretty_rec_param(&mut self, value: Expr, pos: usize) -> MsgData {
        let name = self.m.fdecl(self.m.fvar_id(value)).name;
        if self.m.st_ref().names.has_macro_scopes(name) {
            format!("#{}", pos + 1).into()
        } else {
            MsgData::Captured(self.msg(value.into()))
        }
    }

    /// Lean's `getRecArgInfos`: the eligible parameters and the reasons the others were skipped.
    fn rec_arg_infos(&mut self, fn_name: Name, perm: &FixedParamPerm, xs: &[Expr], value: Expr, measure: Option<&TerminationMeasure>) -> R<(Vec<RecArgInfo>, Vec<MsgData>)> {
        let saved = self.m.lctx();
        let (ys, _) = self.lambda_telescope(value);
        let args = build_args(perm, xs, &ys);
        let result = (|| {
            if let Some(measure) = measure {
                return self.with_ref(&measure.ref_, |me| {
                    let result = me.structural_arg(measure).and_then(|idx| me.rec_arg_info(fn_name, perm, &args, idx));
                    match result {
                        Ok(info) => Ok((vec![info], Vec::new())),
                        Err(ex) if ex.is_error() => {
                            let Ok(message) = ex.into_error() else { unreachable!("an error") };
                            me.throw_msg(crate::md!(
                                "cannot use specified measure for structural recursion:",
                                MsgData::indent_d(MsgData::Captured(message))
                            ))
                        }
                        Err(ex) => Err(ex),
                    }
                });
            }
            let mut infos = Vec::new();
            let mut report = Vec::new();
            for (idx, &arg) in args.iter().enumerate() {
                let state = self.m.save();
                match self.rec_arg_info(fn_name, perm, &args, idx) {
                    Ok(info) => infos.push(info),
                    Err(ex) if ex.is_error() => {
                        let Ok(message) = ex.into_error() else { unreachable!("an error") };
                        self.m.restore(state);
                        let param = self.pretty_rec_param(arg, idx);
                        report.push(crate::md!("Not considering parameter ", param, " of ", MsgData::Name(fn_name),
                            ":", MsgData::indent_d(MsgData::Captured(message)), "\n"));
                    }
                    Err(ex) => return Err(ex),
                }
            }
            Ok((infos, report))
        })();
        self.m.set_lctx(saved);
        result
    }

    /// Lean's `argsInGroup`.
    pub(super) fn args_in_group(&mut self, g: &IndGroupInst, xs: &[Expr], value: Expr, infos: &[RecArgInfo]) -> R<Vec<RecArgInfo>> {
        let nested = self.nested_type_formers(g)?;
        let mut out = Vec::new();
        for info in infos {
            if self.group_def_eq(g, &info.group) {
                out.push(info.clone());
                continue;
            }
            if nested.is_empty() {
                continue;
            }
            let saved = self.m.lctx();
            let (ys, _) = self.lambda_telescope(value);
            let args = build_args(&info.perm, xs, &ys);
            let x = args[info.rec_arg_pos];
            let mut found = None;
            for (k, &ntf) in nested.iter().enumerate() {
                let ind_idx = g.all.len() + k;
                let xt = self.m.infer(x)?;
                let xt = self.whnf_d(xt)?;
                let (ms, ty) = self.forall_meta_telescope(ntf);
                if !self.is_def_eq_guarded(ty, xt) {
                    continue;
                }
                let indices: Vec<Expr> = ms.iter().map(|&m| self.m.instantiate_mvars(m)).collect();
                if !indices.iter().all(|&j| matches!(self.m.st_ref().get(j), E::FVar(_))) {
                    continue;
                }
                if indices.iter().enumerate().any(|(a, j)| indices[..a].contains(j)) {
                    continue;
                }
                let mut bad = false;
                for &index in &indices {
                    let it = self.m.infer(index)?;
                    for &y in &ys {
                        if !indices.contains(&y) && self.depends_on_local(it, y) {
                            bad = true;
                        }
                    }
                }
                if bad {
                    continue;
                }
                let indices_pos = indices.iter().map(|j| args.iter().position(|y| y == j).expect("index among the parameters")).collect();
                found = Some(RecArgInfo { indices_pos, group: g.clone(), ind_idx, ..info.clone() });
                break;
            }
            self.m.set_lctx(saved);
            if let Some(f) = found {
                out.push(f);
            }
        }
        Ok(out)
    }

    /// Lean's `forallMetaTelescope`: the binders of `t` as fresh natural metavariables, and the body.
    pub(in crate::elab) fn forall_meta_telescope(&mut self, t: Expr) -> (Vec<Expr>, Expr) {
        let mut ms = Vec::new();
        let mut t = t;
        while let E::Pi(_, _, d, b) = self.m.st_ref().get(t) {
            let d = self.m.st().instantiate_rev(d, &ms);
            ms.push(self.m.new_mvar(d, MKind::Natural));
            t = b;
        }
        let t = self.m.st().instantiate_rev(t, &ms);
        (ms, t)
    }

    /// Lean's `findRecArgCandidates` without termination measures: the candidate argument combinations, by
    /// inductive group.
    fn rec_arg_candidates(&mut self, names: &[Name], perms: &FixedParamPerms, xs: &[Expr], values: &[Expr], measures: &[Option<TerminationMeasure>]) -> R<(Vec<Vec<RecArgInfo>>, Vec<MsgData>)> {
        let mut infoss = Vec::new();
        let mut report = Vec::new();
        for (((&n, &v), perm), m) in names.iter().zip(values).zip(&perms.perms).zip(measures) {
            let (infos, reasons) = self.rec_arg_infos(n, perm, xs, v, m.as_ref())?;
            report.extend(reasons);
            // `nonIndicesFirst`.
            let index_pos: Vec<usize> = infos.iter().flat_map(|i| i.indices_pos.iter().copied()).collect();
            let (idx, non): (Vec<RecArgInfo>, Vec<RecArgInfo>) = infos.into_iter().partition(|i| index_pos.contains(&i.rec_arg_pos));
            let mut v = non;
            v.extend(idx);
            infoss.push(v);
        }
        // `inductiveGroups`.
        let mut groups: Vec<IndGroupInst> = Vec::new();
        for info in infoss.iter().flatten() {
            let mut dup = false;
            for g in groups.clone() {
                if self.group_def_eq(&g, &info.group) {
                    dup = true;
                    break;
                }
            }
            if !dup {
                groups.push(info.group.clone());
            }
        }
        let mut candidates = Vec::new();
        if groups.is_empty() {
            report.push("no parameters suitable for structural recursion".into());
        }
        for g in &groups {
            let mut infoss2 = Vec::new();
            for (&v, infos) in values.iter().zip(&infoss) {
                infoss2.push(self.args_in_group(g, xs, v, infos)?);
            }
            if let Some(idx) = infoss2.iter().position(|v| v.is_empty()) {
                let ty = self.rec_group_type(g);
                report.push(crate::md!("Skipping arguments of type ", ty, ", as ", MsgData::Name(names[idx]),
                    " has no compatible argument.\n"));
                continue;
            }
            if infoss2.iter().fold(1usize, |n, infos| n.saturating_mul(infos.len())) > 10 {
                let ty = self.rec_group_type(g);
                report.push(crate::md!("Too many possible combinations of parameters of type ", ty,
                    " (or please indicate the recursive argument explicitly using `termination_by structural`).\n"));
                continue;
            }
            fn go(xss: &[Vec<RecArgInfo>], i: usize, acc: &mut Vec<RecArgInfo>, out: &mut Vec<Vec<RecArgInfo>>) {
                if i == xss.len() {
                    out.push(acc.clone());
                    return;
                }
                for x in &xss[i] {
                    acc.push(x.clone());
                    go(xss, i + 1, acc, out);
                    acc.pop();
                }
            }
            go(&infoss2, 0, &mut Vec::new(), &mut candidates);
        }
        Ok((candidates, report))
    }

    fn rec_group_type(&mut self, group: &IndGroupInst) -> Expr {
        let head = self.cnst(group.all[0], &group.levels);
        self.m.st().apps(head, &group.params)
    }

    fn pretty_rec_params(&mut self, fixed: &[Expr], values: &[Expr], infos: &[RecArgInfo]) -> MsgData {
        let mut params = Vec::new();
        for (idx, (&value, info)) in values.iter().zip(infos).enumerate() {
            let lctx = self.m.lctx();
            let (varying, _) = self.lambda_telescope(value);
            let args = build_args(&info.perm, fixed, &varying);
            let param = self.pretty_rec_param(args[info.rec_arg_pos], info.rec_arg_pos);
            self.m.set_lctx(lctx);
            if infos.len() == 1 {
                return crate::md!("parameter ", param);
            }
            if idx > 0 {
                params.push(if idx + 1 == infos.len() { " and ".into() } else { ", ".into() });
            }
            params.push(crate::md!(param, " of ", MsgData::Name(info.fn_name)));
        }
        crate::md!("parameters ", MsgData::Compose(params))
    }

    /// Lean's `inferRecArgPos` without termination hints: the clique's functions defined by `.brecOn`.
    pub(super) fn structural_non_rec(&mut self, preds: &[PreDef], measures: &[Option<TerminationMeasure>]) -> R<NonRec> {
        let names: Vec<Name> = preds.iter().map(|p| p.name).collect();
        self.add_rec_funs_as_axioms(preds);
        let num_section_vars = preds[0].num_section_vars;
        // Each `withRecFunsAsAxioms` adds the clique as axioms anew.
        self.fork_on_add_axioms(preds.len());
        let preds: Vec<PreDef> =
            preds.iter().map(|p| PreDef { value: self.structural_preprocess(p.value, &names, num_section_vars), ..p.clone() }).collect();
        self.fork_on_add_axioms(preds.len());
        let perms = self.fixed_param_perms(&preds)?;
        let saved = self.m.lctx();
        let r = (|| {
            let xs = self.fixed_forall_telescope(&perms.perms[0], preds[0].ty)?;
            let mut values = Vec::new();
            for (p, perm) in preds.iter().zip(&perms.perms) {
                values.push(self.fixed_instantiate_lambda(perm, p.value, &xs)?);
            }
            self.fork_on_add_axioms(preds.len());
            let (candidates, mut report) = self.rec_arg_candidates(&names, &perms, &xs, &values, measures)?;
            for comb in candidates {
                // `commitIfNoEx`: the candidate's declarations and metavariable assignments survive only on success.
                let saved = self.save_elab();
                let lctx = self.m.lctx();
                let brecon = self.brecon_name(&comb[0].group, 0);
                let result = if self.m.find(brecon).is_some() {
                    self.try_rec_args(&preds, &perms, &xs, &comb)
                } else {
                    let ty = self.rec_group_type(&comb[0].group);
                    self.throw_msg(crate::md!("the type ", ty, " does not have a `.brecOn` recursor"))
                };
                match result {
                    Ok(r) => return Ok(r),
                    Err(ex) if ex.is_error() => {
                        let Ok(message) = ex.into_error() else { unreachable!("an error") };
                        self.restore_elab(&saved);
                        self.m.set_lctx(lctx);
                        let params = self.pretty_rec_params(&xs, &values, &comb);
                        report.push(crate::md!("Cannot use ", params, ":", MsgData::indent_d(MsgData::Captured(message)), "\n"));
                    }
                    Err(ex) => return Err(ex),
                }
            }
            self.throw_msg(crate::md!("failed to infer structural recursion:\n", MsgData::Compose(report)))
        })();
        self.m.set_lctx(saved);
        r
    }

    /// One candidate of `inferRecArgPos`'s `tryCandidates`.
    fn try_rec_args(&mut self, preds: &[PreDef], perms: &FixedParamPerms, xs: &[Expr], infos: &[RecArgInfo]) -> R<NonRec> {
        let to_erase: Vec<Vec<usize>> = infos
            .iter()
            .map(|i| {
                let mut v = i.indices_pos.clone();
                v.push(i.rec_arg_pos);
                v
            })
            .collect();
        let (perms2, xs2, erased) = perms.erase(xs, &to_erase);
        let infos: Vec<RecArgInfo> = infos.iter().cloned().enumerate().map(|(i, info)| RecArgInfo { perm: perms2.perms[i].clone(), ..info }).collect();
        if !erased.is_empty() {
            for info in &infos {
                for &p in &info.group.params {
                    for &y in &erased {
                        if self.depends_on_local(p, y) {
                            let dependency = if p == y { "".into() } else {
                                crate::md!("\ndepends on the function parameter", MsgData::Indent(y))
                            };
                            return self.throw_msg(crate::md!("its type is an inductive datatype and the datatype parameter",
                                MsgData::Indent(p), dependency,
                                "\nwhich cannot be fixed as it is an index or depends on an index, and indices cannot be fixed parameters when using structural recursion."));
                        }
                    }
                }
            }
        }
        self.elim_mutual_recursion(preds, &perms2, &xs2, &infos)
    }

    /// Lean's `elimMutualRecursion` for inductive types (not predicates).
    fn elim_mutual_recursion(&mut self, preds: &[PreDef], perms: &FixedParamPerms, xs: &[Expr], infos: &[RecArgInfo]) -> R<NonRec> {
        let mut values = Vec::new();
        let mut fn_types = Vec::new();
        for (p, perm) in preds.iter().zip(&perms.perms) {
            values.push(self.fixed_instantiate_lambda(perm, p.value, xs)?);
            fn_types.push(self.fixed_instantiate_forall(perm, p.ty, xs)?);
        }
        let ind0 = infos[0].group.all[0];
        let Some(Const { kind: Kind::Induct { nindices, all, nnested, .. }, ty: ind_ty, .. }) = self.m.find(ind0).cloned() else {
            return err("elimMutualRecursion: not an inductive");
        };
        let num_type_formers = all.len() + nnested as usize;
        let positions: Positions = (0..num_type_formers).map(|y| (0..infos.len()).filter(|&i| infos[i].ind_idx == y).collect()).collect();
        if self.is_inductive_predicate(ind_ty)? {
            return self.elim_mutual_recursion_ind_pred(preds, perms, xs, infos, &values, &positions, nindices);
        }
        let mut motives = Vec::new();
        for (i, info) in infos.iter().enumerate() {
            motives.push(self.mk_brecon_motive(info, values[i], fn_types[i])?);
        }
        let brecon_const = self.mk_brecon_const(infos, &positions, &motives, false)?;
        let f_types = self.infer_brecon_f_types(infos, &positions, &brecon_const)?;
        let mut f_args = Vec::new();
        for (i, info) in infos.iter().enumerate() {
            self.fork_on_add_axioms(preds.len());
            f_args.push(self.mk_brecon_f(infos, &positions, info, values[i], f_types[i])?);
        }
        // The functionals as `_f` helper definitions (abbreviations, reducible, with their body's height).
        let us: Vec<Level> = preds[0].lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        for (pred, fa) in preds.iter().zip(&mut f_args) {
            // Lean's `declName ++ `_f`: after the name's base, before its macro scopes.
            let f_name = self.m.st().names.str_scoped(pred.name, "_f");
            let f_value = self.m.mk_lambda(xs, *fa)?;
            let f_value = self.erase_rec_app_syntax(f_value);
            let f_type = self.m.infer(f_value)?;
            let f_type = self.m.instantiate_mvars(f_type);
            let f_type = self.m.let_to_have(f_type)?;
            let f_height = self.max_height(f_value);
            let kind = super::super::decl::AuxKind::Def(crate::env::Hints::Abbrev);
            self.add_aux_decl(
                super::super::decl::AuxDecl {
                    name: f_name,
                    lparams: pred.lparams.clone(),
                    ty: f_type,
                    value: f_value,
                    kind,
                    exported: self.aux_export(f_name, kind),
                    unsafe_: pred.modifiers.unsafe_,
                    partial: false,
                    check_limit: None, kernel_replacement: None,
                    all: crate::env::Block::Alone,
                },
                None,
                Some(crate::info::Red::Reducible),
            )?;
            self.fork_on_add(kind, false);
            self.height_overrides.insert(f_name, f_height);
            let c = self.cnst(f_name, &us);
            *fa = self.m.st().apps(c, xs);
        }
        let dummy = self.dummy();
        let brecon0 = brecon_const.apply(self, 0);
        let mut brecon = brecon0;
        for _ in 0..nindices as usize + 1 {
            brecon = self.m.st().app(brecon, dummy);
        }
        let packed_f_types = self.infer_argument_types_n(positions.len(), brecon)?;
        let mut packed_f_args = Vec::new();
        for (y, poss) in packed_f_types.iter().zip(&positions) {
            let es: Vec<Expr> = poss.iter().map(|&k| f_args[k]).collect();
            packed_f_args.push(self.pprod_mk_lambdas(*y, &es)?);
        }
        let mut out = Vec::new();
        for (i, info) in infos.iter().enumerate() {
            let v_new = self.mk_brecon_app(&positions, i, &brecon_const, &packed_f_args, info, values[i])?;
            let saved = self.m.lctx();
            let r = (|| {
                let (ys, _) = self.lambda_telescope(values[i]);
                let body = self.m.st().beta(v_new, &ys);
                let args = build_args(&perms.perms[i], xs, &ys);
                self.m.mk_lambda(&args, body)
            })();
            self.m.set_lctx(saved);
            let value = self.m.instantiate_mvars(r?);
            out.push(PreDef { value, ..preds[i].clone() });
        }
        Ok(NonRec { preds: out, rec_arg_pos: infos.iter().map(|i| i.rec_arg_pos).collect(), perms: perms.clone() })
    }

    /// Lean's `isInductivePredicate` on the type of an inductive.
    pub(super) fn is_inductive_predicate(&mut self, ind_ty: Expr) -> R<bool> {
        let saved = self.m.lctx();
        let (_, t) = self.m.forall_telescope_reducing(ind_ty)?;
        let t = self.whnf_d(t)?;
        self.m.set_lctx(saved);
        Ok(matches!(self.m.st_ref().get(t), E::Sort(l) if l == Level(0)))
    }

    /// Lean's `mkBRecOnMotive`.
    fn mk_brecon_motive(&mut self, info: &RecArgInfo, value: Expr, ty: Expr) -> R<Expr> {
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, _) = self.lambda_telescope(value);
            let ty = self.instantiate_forall(ty, &xs)?;
            let dummy = self.dummy();
            let (major, other) = pick_indices_major(info, &xs, dummy);
            let motive = self.m.mk_forall(&other, ty)?;
            self.m.mk_lambda(&major, motive)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `mkBRecOnConst`.
    fn mk_brecon_const(&mut self, infos: &[RecArgInfo], positions: &Positions, motives: &[Expr], ind_pred: bool) -> R<BreconConst> {
        let g = infos[0].group.clone();
        // A predicate's `brecOn` eliminates into `Prop` only: no universe of its own.
        let mut levels = Vec::new();
        if !ind_pred {
            let saved = self.m.lctx();
            let univ = (|| {
                let (_, t) = self.lambda_telescope(motives[0]);
                self.m.get_level(t)
            })();
            self.m.set_lctx(saved);
            levels.push(univ?);
        }
        levels.extend_from_slice(&g.levels);
        let names: Vec<Name> = (0..g.num_motives()).map(|i| self.brecon_name(&g, i)).collect();
        let mut bc = BreconConst { names, levels, params: g.params.clone(), packed: Vec::new() };
        let aux = bc.apply(self, 0);
        let packed_motive_types = self.infer_argument_types_n(g.num_motives(), aux)?;
        for (y, poss) in packed_motive_types.iter().zip(positions) {
            let es: Vec<Expr> = poss.iter().map(|&k| motives[k]).collect();
            bc.packed.push(self.pprod_pack_lambdas(*y, &es)?);
        }
        Ok(bc)
    }

    /// Lean's `inferBRecOnFTypes`.
    fn infer_brecon_f_types(&mut self, infos: &[RecArgInfo], positions: &Positions, brecon_const: &BreconConst) -> R<Vec<Expr>> {
        let info = &infos[0];
        let brecon = brecon_const.apply(self, info.ind_idx);
        if !self.m.is_type_correct(brecon) {
            return err("brecOn is type incorrect");
        }
        let t = self.m.infer(brecon)?;
        let saved = self.m.lctx();
        let r = (|| {
            let (_, rest) = self.forall_bounded(t, info.indices_pos.len() + 1)?;
            self.arrow_domains_n(positions.len(), rest)
        })();
        self.m.set_lctx(saved);
        let packed = r?;
        let dummy = self.dummy();
        let mut out = vec![dummy; infos.len()];
        for (pt, poss) in packed.iter().zip(positions) {
            for &k in poss {
                out[k] = *pt;
            }
        }
        Ok(out)
    }

    /// Lean's `mkBRecOnF`.
    fn mk_brecon_f(&mut self, infos: &[RecArgInfo], positions: &Positions, info: &RecArgInfo, value: Expr, f_type: Expr) -> R<Expr> {
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, body) = self.lambda_telescope(value);
            let dummy = self.dummy();
            let (major, other) = pick_indices_major(info, &xs, dummy);
            let f_type = self.instantiate_forall(f_type, &major)?;
            let (below, _) = self.forall_bounded(f_type, 1)?;
            let below = below[0];
            let body = self.replace_rec_apps(infos, positions, below, body)?;
            let mut bs = major;
            bs.push(below);
            bs.extend(other);
            self.m.mk_lambda(&bs, body)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `elimMutualRecursion` over an inductive predicate (Lean's `IndPred` path): the functions' types let-bound
    /// (`withFunTypes`), the `brecOn` of the predicate's `below`, and the functionals' recursive calls replaced through
    /// matchers rewritten to expose the `below` proofs (`mkIndPredBRecOnF`); no `_f` helpers.
    #[allow(clippy::too_many_arguments)]
    fn elim_mutual_recursion_ind_pred(&mut self, preds: &[PreDef], perms: &FixedParamPerms, xs: &[Expr], infos: &[RecArgInfo], values: &[Expr], positions: &Positions, nindices: u32) -> R<NonRec> {
        // `withFunTypes`: `funType_i := fun ys => type of the body`.
        let mut fun_types = Vec::new();
        for (i, &v) in values.iter().enumerate() {
            let saved = self.m.lctx();
            let ft = (|| {
                let (ys, body) = self.lambda_telescope(v);
                let t = self.m.infer(body)?;
                let t = self.m.st().head_beta(t);
                self.m.mk_lambda(&ys, t)
            })();
            self.m.set_lctx(saved);
            let ft = ft?;
            let fty = self.m.infer(ft)?;
            let base = self.m.n("funType");
            let name = self.append_index_after(base, i + 1);
            fun_types.push(self.m.push_local(name, fty, Some(ft), BI::Default, false));
        }
        // `mkIndPredBRecOnMotive`.
        let mut motives = Vec::new();
        for (i, info) in infos.iter().enumerate() {
            let saved = self.m.lctx();
            let r = (|| {
                let (ys, _) = self.lambda_telescope(values[i]);
                let ty = self.m.st().apps(fun_types[i], &ys);
                let dummy = self.dummy();
                let (major, other) = pick_indices_major(info, &ys, dummy);
                let m = self.m.mk_forall(&other, ty)?;
                self.m.mk_lambda(&major, m)
            })();
            self.m.set_lctx(saved);
            motives.push(r?);
        }
        let brecon_const = self.mk_brecon_const(infos, positions, &motives, true)?;
        let f_types = self.infer_brecon_f_types(infos, positions, &brecon_const)?;
        let brecon0 = brecon_const.apply(self, 0);
        let below_params = self.m.st_ref().app_args(brecon0).1.to_vec();
        let mut f_args = Vec::new();
        for (i, info) in infos.iter().enumerate() {
            self.fork_on_add_axioms(preds.len());
            f_args.push(self.mk_ind_pred_brecon_f(infos, positions, info, values[i], f_types[i], &below_params)?);
        }
        let dummy = self.dummy();
        let mut brecon = brecon0;
        for _ in 0..nindices as usize + 1 {
            brecon = self.m.st().app(brecon, dummy);
        }
        let packed_f_types = self.infer_argument_types_n(positions.len(), brecon)?;
        let mut packed_f_args = Vec::new();
        for (y, poss) in packed_f_types.iter().zip(positions) {
            let es: Vec<Expr> = poss.iter().map(|&k| f_args[k]).collect();
            packed_f_args.push(self.pprod_mk_lambdas(*y, &es)?);
        }
        let mut out = Vec::new();
        for (i, info) in infos.iter().enumerate() {
            let v_new = self.mk_brecon_app_lets(positions, i, &brecon_const, &packed_f_args, info, values[i], &fun_types)?;
            let saved = self.m.lctx();
            let r = (|| {
                let (ys, _) = self.lambda_telescope(values[i]);
                let body = self.m.st().beta(v_new, &ys);
                let args = build_args(&perms.perms[i], xs, &ys);
                self.m.mk_lambda(&args, body)
            })();
            self.m.set_lctx(saved);
            let value = self.m.instantiate_mvars(r?);
            out.push(PreDef { value, ..preds[i].clone() });
        }
        Ok(NonRec { preds: out, rec_arg_pos: infos.iter().map(|i| i.rec_arg_pos).collect(), perms: perms.clone() })
    }

    /// Lean's `mkIndPredBRecOnF`: the functional of `info`'s function, its recursive calls replaced by the motive
    /// proofs the `below` of its major premise holds.
    fn mk_ind_pred_brecon_f(&mut self, infos: &[RecArgInfo], positions: &Positions, info: &RecArgInfo, value: Expr, f_type: Expr, below_params: &[Expr]) -> R<Expr> {
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, body) = self.lambda_telescope(value);
            let dummy = self.dummy();
            let (major, other) = pick_indices_major(info, &xs, dummy);
            let f_type = self.instantiate_forall(f_type, &major)?;
            let (below, _) = self.forall_bounded(f_type, 1)?;
            let below = below[0];
            let bty = self.m.infer(below)?;
            let below_name = {
                let st = self.m.st_ref();
                let mut t = bty;
                while let E::Pi(_, _, _, b) = st.get(t) {
                    t = b;
                }
                let (f, _) = st.app_args(t);
                st.const_name(f)
            };
            let Some(below_name) = below_name else { return err("mkIndPredBRecOnF: unexpected below type") };
            let Some(&last) = major.last() else { return err("mkIndPredBRecOnF: no major premise") };
            let mut ctx = super::super::ind_pred_below::RecursionContext::default();
            ctx.belows.insert(self.m.fvar_id(last), (below_name, below));
            let body = self.with_aux_name_base(info.fn_name, |me| me.replace_ind_pred_rec_apps(infos, positions, below_params, &ctx, body))?;
            let mut bs = major;
            bs.push(below);
            bs.extend(other);
            self.m.mk_lambda(&bs, body)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `replaceIndPredRecApps`.
    fn replace_ind_pred_rec_apps(&mut self, infos: &[RecArgInfo], positions: &Positions, params: &[Expr], ctx: &super::super::ind_pred_below::RecursionContext, e: Expr) -> R<Expr> {
        let names: Vec<Name> = infos.iter().map(|i| i.fn_name).collect();
        if !self.mentions_any(e, &names) {
            return Ok(e);
        }
        match self.m.st_ref().get(e) {
            E::Lam(x, bi, d, b) | E::Pi(x, bi, d, b) => {
                let lam = matches!(self.m.st_ref().get(e), E::Lam(..));
                let d = self.replace_ind_pred_rec_apps(infos, positions, params, ctx, d)?;
                let saved = self.m.lctx();
                let r = (|| {
                    let y = self.m.push_local(x, d, None, bi, false);
                    let b = self.m.st().instantiate1(b, y);
                    let b = self.replace_ind_pred_rec_apps(infos, positions, params, ctx, b)?;
                    if lam { self.m.mk_lambda(&[y], b) } else { self.m.mk_forall(&[y], b) }
                })();
                self.m.set_lctx(saved);
                r
            }
            E::Let(x, t, v, b, nd) => {
                let t = self.replace_ind_pred_rec_apps(infos, positions, params, ctx, t)?;
                let v = self.replace_ind_pred_rec_apps(infos, positions, params, ctx, v)?;
                let saved = self.m.lctx();
                let r = (|| {
                    let y = self.m.push_local(x, t, Some(v), BI::Default, nd);
                    let b = self.m.st().instantiate1(b, y);
                    let b = self.replace_ind_pred_rec_apps(infos, positions, params, ctx, b)?;
                    self.let_close(y, b, false)
                })();
                self.m.set_lctx(saved);
                r
            }
            E::MData(kv, b) => {
                let b = self.replace_ind_pred_rec_apps(infos, positions, params, ctx, b)?;
                Ok(self.m.st().mdata(kv, b))
            }
            E::Proj(s, i, b) => {
                let b = self.replace_ind_pred_rec_apps(infos, positions, params, ctx, b)?;
                Ok(self.m.st().mk(E::Proj(s, i, b)))
            }
            E::App(..) => {
                if let Some(ma) = self.match_matcher_app(e, false) {
                    if infos.iter().all(|i| !self.rec_arg_has_loose_bvars_at(i.fn_name, i.rec_arg_pos, e)) {
                        return self.replace_ind_pred_rec_apps_app(infos, positions, params, ctx, e);
                    }
                    let nreal = infos[0].group.params.len();
                    let new_app = self.mk_below_matcher(&ma, params, nreal, ctx, &mut |me, ctx, t| {
                        me.replace_ind_pred_rec_apps(infos, positions, params, ctx, t)
                    })?;
                    // Recursive applications may still hide in the discriminants.
                    return self.replace_ind_pred_rec_apps_app(infos, positions, params, ctx, new_app.unwrap_or(e));
                }
                self.replace_ind_pred_rec_apps_app(infos, positions, params, ctx, e)
            }
            _ => self.throw_msg(crate::md!["unexpected occurrence of recursive application", MsgData::Indent(e)]),
        }
    }

    /// `processApp` of `replaceIndPredRecApps`.
    fn replace_ind_pred_rec_apps_app(&mut self, infos: &[RecArgInfo], positions: &Positions, params: &[Expr], ctx: &super::super::ind_pred_below::RecursionContext, e: Expr) -> R<Expr> {
        let (f, args) = self.m.st_ref().app_args(e);
        let args = args.to_vec();
        let mut new_args = Vec::new();
        for a in args {
            new_args.push(self.replace_ind_pred_rec_apps(infos, positions, params, ctx, a)?);
        }
        let fn_idx = self.m.st_ref().const_name(f).and_then(|n| infos.iter().position(|i| i.fn_name == n));
        if let Some(fn_idx) = fn_idx {
            return self.replace_ind_pred_rec_app(&infos[fn_idx], ctx, fn_idx, positions, e, &new_args);
        }
        let f = self.replace_ind_pred_rec_apps(infos, positions, params, ctx, f)?;
        Ok(self.m.st().apps(f, &new_args))
    }

    /// Lean's `replaceIndPredRecApp`: the recursive call on a proof the matchers exposed a motive proof for.
    fn replace_ind_pred_rec_app(&mut self, info: &RecArgInfo, ctx: &super::super::ind_pred_below::RecursionContext, fn_idx: usize, positions: &Positions, e: Expr, args: &[Expr]) -> R<Expr> {
        let Some(&rec_arg) = args.get(info.rec_arg_pos) else {
            return self.throw_msg(crate::md!["insufficient number of parameters at recursive application ", MsgData::Indent(e)]);
        };
        let rec_arg = self.m.whnf_core(rec_arg)?;
        let fail = |me: &mut Self| me.throw_msg(crate::md!["failed to eliminate recursive application", MsgData::indent_expr(e)]);
        let (h, rargs) = self.m.st_ref().app_args(rec_arg);
        let rargs = rargs.to_vec();
        let E::FVar(v) = self.m.st_ref().get(h) else { return fail(self) };
        let Some(&(motive_idx, pe)) = ctx.motives.get(&v) else { return fail(self) };
        let Some(pos) = positions[motive_idx].iter().position(|&k| k == fn_idx) else { return fail(self) };
        let rec_app = self.m.st().apps(pe, &rargs);
        let ys: Vec<Expr> = args.iter().enumerate()
            .filter(|&(i, _)| !info.indices_pos.contains(&i) && i != info.rec_arg_pos && !is_fixed(&info.perm, i))
            .map(|(_, &a)| a).collect();
        let rec_app = self.and_proj(pos, positions[motive_idx].len(), rec_app);
        Ok(self.m.st().apps(rec_app, &ys))
    }

    /// The `i`th of `n` conjuncts of `e` (Lean's `andProj`).
    fn and_proj(&mut self, i: usize, n: usize, e: Expr) -> Expr {
        let and = self.m.n("And");
        match (i, n) {
            (0, 1) => e,
            (0, _) => self.m.st().proj(and, 0, e),
            (i, n) if n > 0 => {
                let r = self.m.st().proj(and, 1, e);
                self.and_proj(i - 1, n - 1, r)
            }
            _ => e,
        }
    }

    /// Lean's `mkBRecOnApp` with the functions' types let-bound around the result (`mkLetFVars funTypes`).
    #[allow(clippy::too_many_arguments)]
    fn mk_brecon_app_lets(&mut self, positions: &Positions, fn_idx: usize, brecon_const: &BreconConst, packed_f_args: &[Expr], info: &RecArgInfo, value: Expr, fun_types: &[Expr]) -> R<Expr> {
        let saved = self.m.lctx();
        let r = (|| {
            let (ys, _) = self.lambda_telescope(value);
            let dummy = self.dummy();
            let (major, other) = pick_indices_major(info, &ys, dummy);
            let mut brecon = brecon_const.apply(self, info.ind_idx);
            brecon = self.m.st().apps(brecon, &major);
            brecon = self.m.st().apps(brecon, packed_f_args);
            let (size, idx) = positions.iter().find_map(|p| p.iter().position(|&k| k == fn_idx).map(|i| (p.len(), i))).expect("function among the positions");
            let brecon = self.pprod_proj_m(size, idx, brecon)?;
            let mut body = self.m.st().apps(brecon, &other);
            for &ft in fun_types.iter().rev() {
                body = self.let_close(ft, body, false)?;
            }
            self.m.mk_lambda(&ys, body)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `mkBRecOnApp`.
    fn mk_brecon_app(&mut self, positions: &Positions, fn_idx: usize, brecon_const: &BreconConst, packed_f_args: &[Expr], info: &RecArgInfo, value: Expr) -> R<Expr> {
        let saved = self.m.lctx();
        let r = (|| {
            let (ys, _) = self.lambda_telescope(value);
            let dummy = self.dummy();
            let (major, other) = pick_indices_major(info, &ys, dummy);
            let mut brecon = brecon_const.apply(self, info.ind_idx);
            brecon = self.m.st().apps(brecon, &major);
            brecon = self.m.st().apps(brecon, packed_f_args);
            let (size, idx) = positions.iter().find_map(|p| p.iter().position(|&k| k == fn_idx).map(|i| (p.len(), i))).expect("function among the positions");
            let brecon = self.pprod_proj_m(size, idx, brecon)?;
            let body = self.m.st().apps(brecon, &other);
            self.m.mk_lambda(&ys, body)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `replaceRecApps`: recursive calls replaced by projections out of `below`.
    fn replace_rec_apps(&mut self, infos: &[RecArgInfo], positions: &Positions, below: Expr, e: Expr) -> R<Expr> {
        let names: Vec<Name> = infos.iter().map(|i| i.fn_name).collect();
        if !self.mentions_any(e, &names) {
            return Ok(e);
        }
        match self.m.st_ref().get(e) {
            E::Lam(x, bi, d, b) | E::Pi(x, bi, d, b) => {
                let lam = matches!(self.m.st_ref().get(e), E::Lam(..));
                let d = self.replace_rec_apps(infos, positions, below, d)?;
                let saved = self.m.lctx();
                let r = (|| {
                    let y = self.m.push_local(x, d, None, bi, false);
                    let b = self.m.st().instantiate1(b, y);
                    let b = self.replace_rec_apps(infos, positions, below, b)?;
                    if lam { self.m.mk_lambda(&[y], b) } else { self.m.mk_forall(&[y], b) }
                })();
                self.m.set_lctx(saved);
                r
            }
            E::Let(x, t, v, b, nd) => {
                let t = self.replace_rec_apps(infos, positions, below, t)?;
                let v = self.replace_rec_apps(infos, positions, below, v)?;
                let saved = self.m.lctx();
                let r = (|| {
                    let y = self.m.push_local(x, t, Some(v), BI::Default, nd);
                    let b = self.m.st().instantiate1(b, y);
                    let b = self.replace_rec_apps(infos, positions, below, b)?;
                    self.let_close(y, b, false)
                })();
                self.m.set_lctx(saved);
                r
            }
            E::MData(kv, b) => {
                let b = self.replace_rec_apps(infos, positions, below, b)?;
                Ok(self.m.st().mdata(kv, b))
            }
            E::Proj(s, i, b) => {
                let b = self.replace_rec_apps(infos, positions, below, b)?;
                Ok(self.m.st().mk(E::Proj(s, i, b)))
            }
            E::App(..) => {
                if let Some(ma) = self.match_matcher_app(e, true) {
                    let loose = infos.iter().any(|i| self.rec_arg_has_loose_bvars_at(i.fn_name, i.rec_arg_pos, e));
                    if loose && let Some(mut ma) = self.matcher_app_add_arg(&ma, below) {
                        for k in 0..ma.alts.len() {
                            let n = ma.alt_num_params[k];
                            let saved = self.m.lctx();
                            let r = (|| {
                                let (xs, body) = self.lambda_bounded(ma.alts[k], n + 1);
                                if xs.len() != n + 1 {
                                    return err("unexpected matcher application alternative");
                                }
                                let body = self.replace_rec_apps(infos, positions, xs[n], body)?;
                                self.m.mk_lambda(&xs, body)
                            })();
                            self.m.set_lctx(saved);
                            ma.alts[k] = r?;
                        }
                        return Ok(self.matcher_app_to_expr(&ma));
                    }
                }
                self.replace_rec_apps_app(infos, positions, below, e)
            }
            _ => self.throw_msg(crate::md!["unexpected occurrence of recursive application", MsgData::Indent(e)]),
        }
    }

    /// `processApp` of `replaceRecApps`.
    fn replace_rec_apps_app(&mut self, infos: &[RecArgInfo], positions: &Positions, below: Expr, e: Expr) -> R<Expr> {
        let (f, args) = self.m.st_ref().app_args(e);
        let fn_idx = self.m.st_ref().const_name(f).and_then(|n| infos.iter().position(|i| i.fn_name == n));
        if let Some(fn_idx) = fn_idx {
            let info = &infos[fn_idx];
            let Some(&rec_arg) = args.get(info.rec_arg_pos) else {
                return self.throw_msg(crate::md!["insufficient number of parameters at recursive application ", MsgData::Indent(e)]);
            };
            let rec_arg = self.replace_rec_apps(infos, positions, below, rec_arg)?;
            let num_ind_params = info.group.params.len();
            let s = self.m.save();
            let g = match self.to_below(below, num_ind_params, positions, fn_idx, rec_arg) {
                Ok(g) => g,
                Err(_) => {
                    self.m.restore(s);
                    return self.throw_msg(crate::md!["failed to eliminate recursive application", MsgData::indent_expr(e)]);
                }
            };
            let ys = pick_varying(&info.perm, &args);
            let dummy = self.dummy();
            let (_, f_args) = pick_indices_major(info, &ys, dummy);
            let mut out = Vec::new();
            for a in f_args {
                out.push(self.replace_rec_apps(infos, positions, below, a)?);
            }
            Ok(self.m.st().apps(g, &out))
        } else {
            let f = self.replace_rec_apps(infos, positions, below, f)?;
            let mut out = Vec::new();
            for &a in args.iter() {
                out.push(self.replace_rec_apps(infos, positions, below, a)?);
            }
            Ok(self.m.st().apps(f, &out))
        }
    }

    /// Lean's `recArgHasLooseBVarsAt`.
    pub(super) fn rec_arg_has_loose_bvars_at(&self, fn_name: Name, pos: usize, e: Expr) -> bool {
        let st = self.m.st_ref();
        let mut seen = rustc_hash::FxHashSet::default();
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            let (f, args) = st.app_args(e);
            if st.const_name(f) == Some(fn_name) && args.len() > pos && st.ex.lbr(args[pos]) > 0 {
                return true;
            }
            match st.get(e) {
                E::App(f, a) => stack.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
        false
    }

    /// Lean's `toBelow`: the entry of `below` for the recursive call of function `fn_idx` on `rec_arg`.
    fn to_below(&mut self, below: Expr, num_ind_params: usize, positions: &Positions, fn_idx: usize, rec_arg: Expr) -> R<Expr> {
        let saved = self.m.lctx();
        let r = (|| {
            let (cs, below_dict) = self.with_below_dict(below, num_ind_params, positions)?;
            self.to_below_aux(cs[fn_idx], below_dict, rec_arg, below)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `withBelowDict`: `below`'s type with its motives replaced by fresh locals `C`.
    fn with_below_dict(&mut self, below: Expr, num_ind_params: usize, positions: &Positions) -> R<(Vec<Expr>, Expr)> {
        let ntf = positions.len();
        let below_type = self.m.infer(below)?;
        let below_type = self.m.instantiate_mvars(below_type);
        let (f, args) = self.m.st_ref().app_args(below_type);
        if num_ind_params + ntf >= args.len() {
            return err("toBelow failed: unexpected 'below' type");
        }
        let pre = self.m.st().apps(f, &args[..num_ind_params]);
        let final_args: Vec<Expr> = args[num_ind_params + ntf..].to_vec();
        let motive_types = self.infer_argument_types_n(ntf, pre)?;
        let num_motives: usize = positions.iter().map(|p| p.len()).sum();
        let dummy = self.dummy();
        let mut c_types = vec![dummy; num_motives];
        for (poss, &mt) in positions.iter().zip(&motive_types) {
            for &p in poss {
                c_types[p] = mt;
            }
        }
        let mut cs = Vec::new();
        for t in c_types {
            let n = self.m.fresh_name("C");
            cs.push(self.local(n, t));
        }
        let mut packed = Vec::new();
        for (y, poss) in motive_types.iter().zip(positions) {
            let es: Vec<Expr> = poss.iter().map(|&k| cs[k]).collect();
            packed.push(self.pprod_pack_lambdas(*y, &es)?);
        }
        let d = self.m.st().apps(pre, &packed);
        let d = self.m.st().apps(d, &final_args);
        Ok((cs, d))
    }

    /// Lean's `searchPProd`: `k` on the first component of the `PProd`/`And` nest `e` (with `F` its projection)
    /// where it succeeds.
    fn search_pprod(&mut self, e: Expr, f: Expr, k: &mut dyn FnMut(&mut Self, Expr, Expr) -> R<Expr>) -> R<Expr> {
        let w = self.m.whnf(e)?;
        let (h, args) = self.m.st_ref().app_args(w);
        let hn = self.m.st_ref().const_name(h);
        let pprod = self.m.n("PProd");
        let and = self.m.n("And");
        if let Some(n) = hn
            && (n == pprod || n == and)
            && args.len() == 2
        {
            let s = self.m.save();
            let f0 = self.m.st().proj(n, 0, f);
            match self.search_pprod(args[0], f0, k) {
                Ok(r) => return Ok(r),
                Err(_) => self.m.restore(s),
            }
            let f1 = self.m.st().proj(n, 1, f);
            return self.search_pprod(args[1], f1, k);
        }
        let punit = self.m.n("PUnit");
        let tru = self.m.n("True");
        if let Some(n) = hn
            && args.is_empty()
            && (n == punit || n == tru)
        {
            return err("toBelow failed");
        }
        k(self, w, f)
    }

    /// Lean's `toBelowAux`.
    fn to_below_aux(&mut self, c: Expr, below_dict: Expr, arg: Expr, f: Expr) -> R<Expr> {
        self.search_pprod(below_dict, f, &mut |me, below_dict, f| {
            let saved = me.m.lctx();
            let r = (|| {
                let (xs, below_dict) = me.m.forall_telescope_reducing(below_dict)?;
                let arg = me.zeta_reduce(arg);
                let (_, arg_args) = me.m.st_ref().app_args(arg);
                if arg_args.len() < xs.len() {
                    return err("toBelow failed");
                }
                let n = arg_args.len();
                let tail: Vec<Expr> = arg_args[n - xs.len()..].to_vec();
                let mut below_dict = below_dict;
                for (x, t) in xs.iter().zip(&tail) {
                    let i = me.m.fvar_id(*x);
                    below_dict = me.replace_fvar(below_dict, i, *t);
                }
                let f = me.m.st().apps(f, &tail);
                me.search_pprod(below_dict, f, &mut |me, below_dict, f| {
                    let E::App(bf, ba) = me.m.st_ref().get(below_dict) else { return err("toBelow failed") };
                    if me.m.st_ref().app_fn(bf) != c {
                        return err("toBelow failed");
                    }
                    if !me.m.is_def_eq(ba, arg)? {
                        return err("toBelow failed");
                    }
                    Ok(f)
                })
            })();
            me.m.set_lctx(saved);
            r
        })
    }

    /// Lean's `zetaReduce`: let-bound locals of the context replaced by their values, with beta reduction (a
    /// `have` of the context stays), and the expression's own `let`s and `have`s by theirs.
    pub(in crate::elab) fn zeta_reduce(&mut self, e: Expr) -> Expr {
        let mut memo = rustc_hash::FxHashMap::default();
        self.zeta_reduce_memo(e, &mut memo)
    }

    fn zeta_reduce_memo(&mut self, e: Expr, memo: &mut rustc_hash::FxHashMap<Expr, Expr>) -> Expr {
        if let Some(&r) = memo.get(&e) {
            return r;
        }
        let (f, args) = self.m.st_ref().app_args(e);
        let r = if let E::FVar(x) = self.m.st_ref().get(f)
            && !self.m.fdecl(x).nondep
            && let Some(v) = self.m.fdecl(x).val
        {
            let v = self.m.instantiate_mvars(v);
            let r = self.m.st().beta(v, &args);
            self.zeta_reduce_memo(r, memo)
        } else {
            match self.m.st_ref().get(e) {
                E::App(..) => {
                    let f2 = self.zeta_reduce_memo(f, memo);
                    let args2: Vec<Expr> = args.iter().map(|&a| self.zeta_reduce_memo(a, memo)).collect();
                    self.m.st().apps(f2, &args2)
                }
                E::Lam(x, bi, t, b) => {
                    let t = self.zeta_reduce_memo(t, memo);
                    let b = self.zeta_reduce_memo(b, memo);
                    self.m.st().lam(x, bi, t, b)
                }
                E::Pi(x, bi, t, b) => {
                    let t = self.zeta_reduce_memo(t, memo);
                    let b = self.zeta_reduce_memo(b, memo);
                    self.m.st().pi(x, bi, t, b)
                }
                E::Let(_, _, v, b, _) => {
                    let v = self.zeta_reduce_memo(v, memo);
                    let b = self.m.st().instantiate1(b, v);
                    self.zeta_reduce_memo(b, memo)
                }
                E::MData(kv, x) => {
                    let x = self.zeta_reduce_memo(x, memo);
                    self.m.st().mdata(kv, x)
                }
                E::Proj(s, i, x) => {
                    let x = self.zeta_reduce_memo(x, memo);
                    self.m.st().mk(E::Proj(s, i, x))
                }
                _ => e,
            }
        };
        memo.insert(e, r);
        r
    }
}
