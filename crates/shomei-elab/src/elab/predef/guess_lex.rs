//! Lean's `GuessLex`: without `termination_by`, a lexicographic order of measures (the parameters' sizes, and
//! differences from `Nat` comparisons in context) under which every recursive call decreases, each call checked
//! with the decreasing tactic.
use super::super::Elab;
use super::PreDef;
use super::args_packer::ArgsPacker;
use super::fixed_params::{FixedParamPerms, build_args, pick_varying};
use super::termination::TerminationMeasure;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::level::Level;
use crate::meta::{R, Transparency, err};
use crate::name::Name;
use crate::syntax::Syntax;
use smallvec::SmallVec;

/// A measure GuessLex considers (Lean's `BasicMeasure`): `natFn` is `fn` with `sizeOf` at the right type.
#[derive(Clone)]
struct BasicMeasure {
    fn_: Expr,
    nat_fn: Expr,
}

/// A recursive call with the context it is made in (Lean's `RecCallWithContext`).
struct RecCall {
    caller: usize,
    params: Vec<Expr>,
    callee: usize,
    args: Vec<Expr>,
    lctx: crate::meta::Ctx,
    reference: Syntax,
}

/// How a call relates to a measure (Lean's `GuessLexRel`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Rel {
    Lt,
    Eq,
    Le,
    NoIdea,
}

/// A measure of the lexicographic order: a basic measure index per function, or the function order.
#[derive(Clone, Debug)]
enum MutualMeasure {
    Args(Vec<usize>),
    Func(usize),
}

impl<C: Core> Elab<C> {
    /// Lean's `mkAppM ``sizeOf #[x]`: unifying `Sort ?u` with the sort of `x`'s type assigns `?u` that level normalized
    /// (`isLevelDefEqAux`).
    fn mk_size_of(&mut self, x: Expr) -> R<Expr> {
        let t = self.m.infer(x)?;
        let u = self.m.get_level(t)?;
        let u = self.m.normalize_level(u);
        let so = self.m.n("SizeOf");
        let c = self.cnst(so, &[u]);
        let goal = self.m.st().app(c, t);
        let Some(inst) = self.m.synth_instance(goal)? else { return err("no SizeOf instance") };
        let f = self.m.n("SizeOf.sizeOf");
        let f = self.cnst(f, &[u]);
        Ok(self.m.st().apps(f, &[t, inst, x]))
    }

    /// Lean's `mayOmitSizeOf`.
    fn may_omit_size_of(&mut self, is_mutual: bool, args: &[Expr], x: Expr) -> R<bool> {
        let t = self.m.infer(x)?;
        if is_mutual {
            let nat = self.m.k().nat;
            let nat = self.cnst(nat, &[]);
            return self.is_def_eq_reducible(t, nat);
        }
        if args.iter().any(|&a| self.has_local(t, a)) {
            return Ok(false);
        }
        let s = self.m.save();
        let r = (|| {
            let u = self.m.get_level(t)?;
            let wfr = self.m.n("WellFoundedRelation");
            let c = self.cnst(wfr, &[u]);
            let g = self.m.st().app(c, t);
            let Some(wfi) = self.m.synth_instance(g)? else { return Ok(false) };
            let so = self.m.n("SizeOf");
            let c = self.cnst(so, &[u]);
            let g = self.m.st().app(c, t);
            let Some(soi) = self.m.synth_instance(g)? else { return Ok(false) };
            let sw = self.m.n("sizeOfWFRel");
            let c = self.cnst(sw, &[u]);
            let r = self.m.st().apps(c, &[t, soi]);
            self.m.is_def_eq(wfi, r)
        })();
        match r {
            Ok(b) => Ok(b),
            Err(_) => {
                self.m.restore(s);
                Ok(false)
            }
        }
    }

    /// Lean's `naryVarNames`: use the declaration's parameter names, freshening inaccessible ones.
    fn measure_param_names(&mut self, names: &[Name]) -> Vec<Name> {
        let mut result = Vec::with_capacity(names.len());
        for (i, &original) in names.iter().enumerate() {
            let mut name = original;
            if self.m.st_ref().names.has_macro_scopes(name) {
                name = self.m.n(&format!("x{}", i + 1));
                while result.contains(&name) || !self.resolve_global(name).is_empty() {
                    name = self.m.st().names.append_after(name, "'");
                }
            }
            result.push(name);
        }
        result
    }

    /// Lean's `withUserNames`: replace names in the local context while retaining the local ids.
    /// The caller restores its saved context after making the measure.
    fn rename_measure_params(&mut self, params: &[Expr], names: &[Name]) {
        let mut ctx = self.m.lctx();
        let mut renames: rustc_hash::FxHashMap<_, _> = params.iter().zip(names).map(|(&x, &n)| (self.m.fvar_id(x), n)).collect();
        renames.retain(|&x, n| self.m.local_name(ctx, x) != *n);
        let mut suffix = Vec::new();
        while !renames.is_empty() {
            let Some((prev, x)) = self.m.ctx_tail(ctx) else { break };
            let name = renames.remove(&x).unwrap_or_else(|| self.m.local_name(ctx, x));
            suffix.push((x, name, self.m.local_bi(ctx, x)));
            ctx = prev;
        }
        for (x, n, bi) in suffix.into_iter().rev() {
            ctx = self.m.ctx_push_bi(ctx, x, n, bi);
        }
        self.m.set_lctx(ctx);
    }

    /// Lean's `simpleMeasures`.
    fn simple_measures(&mut self, preds: &[PreDef], perms: &FixedParamPerms, param_names: &[Vec<Name>]) -> R<Vec<Vec<BasicMeasure>>> {
        let is_mutual = preds.len() > 1;
        let mut out = Vec::new();
        for (fidx, p) in preds.iter().enumerate() {
            let saved = self.m.lctx();
            let r = (|| {
                let (params, _) = self.lambda_telescope(p.value);
                let xs = pick_varying(&perms.perms[fidx], &params);
                self.rename_measure_params(&xs, &param_names[fidx]);
                let mut ret = Vec::new();
                for &x in &xs {
                    let so = self.mk_size_of(x)?;
                    let w = self.whnf_d(so)?;
                    if matches!(self.m.st_ref().get(w), E::Nat(_) | E::BigNat(_)) {
                        continue;
                    }
                    let nat_fn = self.m.mk_lambda(&params, so)?;
                    let fn_ = if self.may_omit_size_of(is_mutual, &xs, x)? { self.m.mk_lambda(&params, x)? } else { nat_fn };
                    ret.push(BasicMeasure { fn_, nat_fn });
                }
                Ok(ret)
            })();
            self.m.set_lctx(saved);
            out.push(r?);
        }
        Ok(out)
    }

    /// Lean's `collectRecCalls` with `withRecApps`.
    fn collect_rec_calls(&mut self, unary: &PreDef, perms: &FixedParamPerms, ap: &ArgsPacker) -> R<Vec<RecCall>> {
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, body) = self.lambda_bounded(unary.value, perms.num_fixed + 1);
            if xs.len() != perms.num_fixed + 1 {
                return err("Unexpected number of lambdas in unary pre-definition");
            }
            let ys = xs[..perms.num_fixed].to_vec();
            let param = xs[perms.num_fixed];
            let mut out = Vec::new();
            self.with_rec_apps(unary.name, perms.num_fixed, param, body, &mut |me, param, args| {
                if args.len() < perms.num_fixed + 1 {
                    return err("Insufficient arguments in recursive call");
                }
                let arg = args[perms.num_fixed];
                let Some((caller, params)) = me.args_unpack(ap, param) else { return err("Cannot unpack param") };
                let Some((callee, cargs)) = me.args_unpack(ap, arg) else { return err("Cannot unpack arg") };
                let params = build_args(&perms.perms[caller], &ys, &params);
                let cargs = build_args(&perms.perms[callee], &ys, &cargs);
                out.push(RecCall { caller, params, callee, args: cargs, lctx: me.m.lctx(), reference: me.get_ref().clone() });
                Ok(())
            })?;
            Ok(out)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `withRecApps`: `k` at every saturated call of `f`, with `param` refined through matchers.
    fn with_rec_apps(&mut self, f: Name, fixed: usize, param: Expr, e: Expr, k: &mut dyn FnMut(&mut Self, Expr, &[Expr]) -> R<()>) -> R<()> {
        if !self.mentions_any(e, &[f]) {
            return Ok(());
        }
        match self.m.st_ref().get(e) {
            E::Lam(x, bi, d, b) | E::Pi(x, bi, d, b) => {
                self.with_rec_apps(f, fixed, param, d, k)?;
                let saved = self.m.lctx();
                let y = self.m.push_local(x, d, None, bi, false);
                let b = self.m.st().instantiate1(b, y);
                let r = self.with_rec_apps(f, fixed, param, b, k);
                self.m.set_lctx(saved);
                r
            }
            E::Let(x, t, v, b, nd) => {
                self.with_rec_apps(f, fixed, param, t, k)?;
                self.with_rec_apps(f, fixed, param, v, k)?;
                let saved = self.m.lctx();
                let y = self.m.push_local(x, t, Some(v), BI::Default, nd);
                let b = self.m.st().instantiate1(b, y);
                let r = self.with_rec_apps(f, fixed, param, b, k);
                self.m.set_lctx(saved);
                r
            }
            // A recursive call's syntax is the ref of what it contains.
            E::MData(kv, b) => match self.rec_app_syntax(kv) {
                Some(stx) => self.with_ref(&stx, |me| me.with_rec_apps(f, fixed, param, b, k)),
                None => self.with_rec_apps(f, fixed, param, b, k),
            },
            E::Proj(_, _, b) => self.with_rec_apps(f, fixed, param, b, k),
            E::Const(c, _) if c == f => self.with_rec_apps_rec(f, fixed, param, e, k),
            E::App(..) => {
                if let Some(ma) = self.match_matcher_app(e, true)
                    && let Some(alt_params) = self.matcher_app_refine_through(&ma, param)
                {
                    for &d in &ma.discrs {
                        self.with_rec_apps(f, fixed, param, d, k)?;
                    }
                    for (i, &alt) in ma.alts.iter().enumerate() {
                        let n = ma.alt_num_params[i];
                        let saved = self.m.lctx();
                        let r = (|| {
                            let (xs, ap2) = self.lambda_bounded(alt_params[i], n);
                            if xs.len() != n {
                                return err("unexpected `casesOn` application alternative");
                            }
                            let body = self.m.st().beta(alt, &xs);
                            self.with_rec_apps(f, fixed, ap2, body, k)
                        })();
                        self.m.set_lctx(saved);
                        r?;
                    }
                    for &a in &ma.remaining {
                        self.with_rec_apps(f, fixed, param, a, k)?;
                    }
                    return Ok(());
                }
                let (h, args) = self.m.st_ref().app_args(e);
                for &a in args.iter() {
                    self.with_rec_apps(f, fixed, param, a, k)?;
                }
                if self.m.st_ref().const_name(h) == Some(f) {
                    self.with_rec_apps_rec(f, fixed, param, e, k)
                } else {
                    self.with_rec_apps(f, fixed, param, h, k)
                }
            }
            _ => self.throw_msg(crate::md!["unexpected occurrence of recursive application", crate::meta::msg_data::MsgData::Indent(e)]),
        }
    }

    fn with_rec_apps_rec(&mut self, f: Name, fixed: usize, param: Expr, e: Expr, k: &mut dyn FnMut(&mut Self, Expr, &[Expr]) -> R<()>) -> R<()> {
        let (_, args) = self.m.st_ref().app_args(e);
        if args.len() < fixed + 1 {
            let t = self.m.infer(e)?;
            let saved = self.m.lctx();
            let r = (|| {
                let (xs, _) = self.m.forall_telescope_reducing(t)?;
                let b = self.m.st().apps(e, &xs);
                let eta = self.m.mk_lambda(&xs, b)?;
                Ok::<_, crate::meta::Ex>(eta)
            })();
            self.m.set_lctx(saved);
            return self.with_rec_apps(f, fixed, param, r?, k);
        }
        k(self, param, &args)
    }

    fn rec_call_position(&self, reference: &Syntax) -> String {
        let Some(start) = reference.head_pos() else { return String::new() };
        let pos = |offset| {
            let offset = offset as usize;
            let line = self.file_lines.partition_point(|&start| start as usize <= offset).saturating_sub(1);
            let start = self.file_lines[line] as usize;
            let column = self.parser_view.as_ref().and_then(|view| view.src.get(start..offset))
                .map_or(offset - start, |text| text.chars().count());
            (line + 1, column)
        };
        let (line, column) = pos(start);
        let mut result = format!("{line}:{column}");
        if let Some(end) = reference.tail_end() {
            let (last, end_column) = pos(end);
            if line == last {
                result.push_str(&format!("-{end_column}"));
            } else {
                result.push_str(&format!("-{last}:{end_column}"));
            }
        }
        result
    }

    /// Lean's `GuessLex.explainFailure`: the relations already tried by
    /// the lexicographic search, leaving the uninspected entries marked.
    fn explain_measure_failure(
        &mut self, preds: &[PreDef], measures: &[Vec<BasicMeasure>], calls: &[RecCall],
        results: &[rustc_hash::FxHashMap<(usize, usize), Rel>],
    ) -> R<String> {
        use std::fmt::Write;
        let mut footer = String::new();
        let mut abbreviated = 0;
        let lctx = self.m.lctx();
        let mut headers = Vec::new();
        for group in measures {
            let mut names = Vec::new();
            for measure in group {
                let (_, body) = self.lambda_telescope(measure.fn_);
                let label = self.pretty_diagnostic_term(body);
                self.m.set_lctx(lctx);
                let label = label?;
                if label.chars().count() > 5 {
                    abbreviated += 1;
                    writeln!(footer, "#{abbreviated}: {label}").unwrap();
                    names.push(format!("#{abbreviated}"));
                } else {
                    names.push(label);
                }
            }
            headers.push(names);
        }
        let rel = |matrix: &rustc_hash::FxHashMap<_, _>, i, j| {
            match matrix.get(&(i, j)) {
                None => "_",
                Some(Rel::Lt) => "<",
                Some(Rel::Eq) => "=",
                Some(Rel::Le) => "≤",
                Some(Rel::NoIdea) => "?",
            }.to_owned()
        };
        let mut out = "The basic measures relate at each recursive call as follows:\n(<, ≤, =: relation proved, ? all proofs failed, _: no proof attempted)\n".to_owned();
        if preds.len() == 1 {
            let mut table = vec![vec![String::new()]];
            table[0].extend(headers[0].iter().cloned());
            for (idx, (call, matrix)) in calls.iter().zip(results).enumerate() {
                let mut row = vec![format!("{}) {}", idx + 1, self.rec_call_position(&call.reference))];
                row.extend((0..headers[0].len()).map(|i| rel(matrix, i, i)));
                table.push(row);
            }
            out.push_str(&format_measure_table(&table));
        } else {
            for (call, matrix) in calls.iter().zip(results) {
                let names = &self.m.st_ref().names;
                writeln!(out, "Call from {} to {} at {}:", names.display(preds[call.caller].name),
                    names.display(preds[call.callee].name), self.rec_call_position(&call.reference)).unwrap();
                let caller = &headers[call.caller];
                let callee = &headers[call.callee];
                let mut table = vec![vec![String::new()]];
                table[0].extend(caller.iter().cloned());
                if call.caller == call.callee {
                    let mut row = vec![String::new()];
                    row.extend((0..caller.len()).map(|i| rel(matrix, i, i)));
                    table.push(row);
                } else {
                    for (j, name) in callee.iter().enumerate() {
                        let mut row = vec![name.clone()];
                        row.extend((0..caller.len()).map(|i| rel(matrix, i, j)));
                        table.push(row);
                    }
                }
                writeln!(out, "{}", format_measure_table(&table)).unwrap();
            }
        }
        if !footer.is_empty() {
            out.push_str("\n\n");
            out.push_str(&footer);
        }
        Ok(out)
    }

    /// Lean's `filterSubsumed`.
    fn filter_subsumed(&mut self, rcs: Vec<RecCall>) -> Vec<RecCall> {
        let mut keep = vec![true; rcs.len()];
        for i in 0..rcs.len() {
            for j in i + 1..rcs.len() {
                if !keep[i] || !keep[j] {
                    continue;
                }
                let (a, b) = (&rcs[i], &rcs[j]);
                if a.caller == b.caller && a.callee == b.callee && a.params == b.params && a.args == b.args {
                    let (fa, fb) = (self.m.ctx_fvars(a.lctx), self.m.ctx_fvars(b.lctx));
                    if fb.starts_with(&fa) {
                        keep[j] = false;
                    } else if fa.starts_with(&fb) {
                        keep[i] = false;
                    }
                }
            }
        }
        rcs.into_iter().zip(keep).filter(|(_, k)| *k).map(|(r, _)| r).collect()
    }

    /// Lean's `isNatCmp`: `(e₁, e₂)` for a `<`-like comparison of `Nat`s, `e₁ < e₂`.
    fn is_nat_cmp(&mut self, e: Expr) -> R<Option<(Expr, Expr)>> {
        let (h, args) = self.m.st_ref().app_args(e);
        let hn = self.m.st_ref().const_name(h).map(|n| self.m.st_ref().names.display(n));
        let (alpha, a, b) = match (hn.as_deref(), args.len()) {
            (Some("Not"), 1) => return Ok(self.is_nat_cmp(args[0])?.map(|(a, b)| (b, a))),
            (Some("LT.lt" | "LE.le"), 4) => (args[0], args[2], args[3]),
            (Some("GT.gt" | "GE.ge"), 4) => (args[0], args[3], args[2]),
            _ => return Ok(None),
        };
        let nat = self.m.k().nat;
        let nat = self.cnst(nat, &[]);
        Ok(if self.is_def_eq_reducible(alpha, nat)? { Some((a, b)) } else { None })
    }

    /// Lean's `complexMeasures`.
    fn complex_measures(&mut self, preds: &[PreDef], perms: &FixedParamPerms, param_names: &[Vec<Name>], rcs: &[RecCall]) -> R<Vec<Vec<BasicMeasure>>> {
        let mut out = Vec::new();
        for fidx in 0..preds.len() {
            let mut measures: Vec<BasicMeasure> = Vec::new();
            for rc in rcs {
                if rc.caller != fidx || !rc.params.iter().all(|&p| matches!(self.m.st_ref().get(p), E::FVar(_))) {
                    continue;
                }
                let varying = pick_varying(&perms.perms[fidx], &rc.params);
                let saved = self.m.lctx();
                self.m.set_lctx(rc.lctx);
                self.rename_measure_params(&varying, &param_names[fidx]);
                let r = (|| {
                    for x in self.m.ctx_fvars(rc.lctx) {
                        let t = self.m.fdecl(x).ty;
                        let Some((e1, e2)) = self.is_nat_cmp(t)? else { continue };
                        let only_params = |me: &mut Self, e: Expr| me.fvars_of(e).iter().all(|y| rc.params.iter().any(|&p| me.m.fvar_id(p) == *y));
                        if !only_params(self, e1) || !only_params(self, e2) {
                            continue;
                        }
                        let e1_const = !varying.iter().any(|&v| self.has_local(e1, v));
                        let body = if e1_const {
                            e2
                        } else {
                            let sub = self.m.n("HSub.hSub");
                            let nat = self.m.k().nat;
                            let nat = self.cnst(nat, &[]);
                            let inst = self.m.n("instSubNat");
                            let inst = self.cnst(inst, &[]);
                            let hinst = self.m.n("instHSub");
                            let hinst = self.cnst(hinst, &[Level(0)]);
                            let hinst = self.m.st().apps(hinst, &[nat, inst]);
                            let f = self.cnst(sub, &[Level(0), Level(0), Level(0)]);
                            self.m.st().apps(f, &[nat, nat, nat, hinst, e2, e1])
                        };
                        if matches!(self.m.st_ref().get(body), E::FVar(_)) {
                            continue;
                        }
                        let fn_ = self.m.mk_lambda(&rc.params, body)?;
                        let mut dup = false;
                        for m in measures.clone() {
                            if self.is_def_eq_guarded(m.fn_, fn_) {
                                dup = true;
                                break;
                            }
                        }
                        if !dup {
                            measures.push(BasicMeasure { fn_, nat_fn: fn_ });
                        }
                    }
                    Ok::<_, crate::meta::Ex>(())
                })();
                self.m.set_lctx(saved);
                r?;
            }
            out.push(measures);
        }
        Ok(out)
    }

    /// Lean's `evalRecCall`, its tactic run under `withDeclName` of the caller `caller`.
    fn eval_rec_call(&mut self, caller: Name, decr: Option<&Syntax>, caller_m: &BasicMeasure, callee_m: &BasicMeasure, rc: &RecCall) -> R<Rel> {
        let saved = self.m.lctx();
        let s = self.m.save();
        self.m.set_lctx(rc.lctx);
        let r = (|| {
            let param = self.m.st().beta(caller_m.nat_fn, &rc.params);
            let arg = self.m.st().beta(callee_m.nat_fn, &rc.args);
            for rel in [Rel::Eq, Rel::Lt, Rel::Le] {
                let goal = self.nat_rel(rel, arg, param);
                self.m.check(goal)?;
                let s2 = self.m.save();
                let mv = self.m.new_mvar(goal, crate::meta::MKind::SyntheticOpaque);
                let E::MVar(g) = self.m.st_ref().get(mv) else { unreachable!() };
                let g = self.mvar_cleanup(g)?;
                let ok = if rel == Rel::Eq {
                    self.m.with_transparency(Transparency::Default, |m| m.is_def_eq(arg, param)).unwrap_or(false)
                } else {
                    let clean = self.clean_wf_tactic();
                    let dec = Syntax::node(self.m.n("tacticDecreasing_tactic"), vec![Syntax::atom("decreasing_tactic")]);
                    let tac = decr.unwrap_or(&dec);
                    let tactics: SmallVec<[&Syntax; 2]> = clean.iter().chain(std::iter::once(tac)).collect();
                    // Under `withoutModifyingState`: what the tactics add to the environment is discarded. The tactics
                    // run under `withoutErrToSorry` and `withoutRecover`, so a failure is the proof's, not logged.
                    self.without_modifying_env(|me| me.discarding(|me| me.with_aux_name_base(caller, |me| me.without_recover(|me| me.run_tactics_on(vec![g], &tactics))))).0.is_ok_and(|rest| rest.is_empty())
                };
                self.m.restore(s2);
                if ok {
                    return Ok(rel);
                }
            }
            Ok(Rel::NoIdea)
        })();
        self.m.restore(s);
        self.m.set_lctx(saved);
        r
    }

    /// `GuessLexRel.toNatRel` applied to `a b`.
    fn nat_rel(&mut self, rel: Rel, a: Expr, b: Expr) -> Expr {
        let nat = self.m.k().nat;
        let nat = self.cnst(nat, &[]);
        let (f, inst) = match rel {
            Rel::Lt => ("LT.lt", Some("instLTNat")),
            Rel::Le => ("LE.le", Some("instLENat")),
            Rel::Eq => ("Eq", None),
            Rel::NoIdea => unreachable!(),
        };
        let fname = self.m.n(f);
        match inst {
            Some(i) => {
                let c = self.cnst(fname, &[Level(0)]);
                let i = self.m.n(i);
                let i = self.cnst(i, &[]);
                self.m.st().apps(c, &[nat, i, a, b])
            }
            None => {
                let one = self.m.st().lv.one();
                let c = self.cnst(fname, &[one]);
                self.m.st().apps(c, &[nat, a, b])
            }
        }
    }

    /// Lean's `generateCombinations?` and `generateMeasures`. The enumeration stops once it has more than 32
    /// combinations, and those it has are the ones tried: `generateCombinations?` returns the state of its
    /// enumeration, which its `failure` at the threshold only cuts short, so `generateMeasures`' "Too many
    /// combinations" is never reached.
    fn generate_measures(&self, nums: &[usize]) -> Vec<MutualMeasure> {
        let mut combs: Vec<Vec<usize>> = Vec::new();
        let mut idx = 0;
        while nums.iter().all(|&n| idx < n) {
            combs.push(vec![idx; nums.len()]);
            idx += 1;
        }
        fn go(nums: &[usize], acc: &mut Vec<usize>, combs: &mut Vec<Vec<usize>>) -> bool {
            if acc.len() == nums.len() {
                if !acc.iter().all(|&x| x == acc[0]) {
                    combs.push(acc.clone());
                }
                return combs.len() <= 32;
            }
            for i in 0..nums[acc.len()] {
                acc.push(i);
                let ok = go(nums, acc, combs);
                acc.pop();
                if !ok {
                    return false;
                }
            }
            true
        }
        go(nums, &mut Vec::new(), &mut combs);
        let mut out: Vec<MutualMeasure> = combs.into_iter().map(MutualMeasure::Args).collect();
        if nums.len() > 1 {
            out.extend((0..nums.len()).map(MutualMeasure::Func));
        }
        out
    }

    /// Lean's `toTerminationMeasures`.
    fn to_termination_measures(&mut self, preds: &[PreDef], perms: &FixedParamPerms, param_names: &[Vec<Name>], measuress: &[Vec<BasicMeasure>], solution: &[MutualMeasure]) -> R<Vec<TerminationMeasure>> {
        let mut out = Vec::new();
        for (fidx, p) in preds.iter().enumerate() {
            let saved = self.m.lctx();
            let r = (|| {
                let (params, _) = self.lambda_telescope(p.value);
                let varying = pick_varying(&perms.perms[fidx], &params);
                self.rename_measure_params(&varying, &param_names[fidx]);
                let mut args = Vec::new();
                for m in solution {
                    args.push(match m {
                        MutualMeasure::Args(idxs) => self.m.st().beta(measuress[fidx][idxs[fidx]].fn_, &params),
                        MutualMeasure::Func(f) => self.mk_nat_lit_of(if *f == fidx { 1 } else { 0 }),
                    });
                }
                let body = self.mk_prod_elem(&args)?;
                self.m.mk_lambda(&params, body)
            })();
            self.m.set_lctx(saved);
            out.push(TerminationMeasure { structural: false, fn_: r?, ref_: crate::syntax::Syntax::missing() });
        }
        Ok(out)
    }

    /// Lean's `mkNatLit`: `OfNat.ofNat Nat n (instOfNatNat n)`.
    pub(super) fn mk_nat_lit_of(&mut self, n: u64) -> Expr {
        let r = self.m.st().nat_lit(n);
        let nat = self.m.k().nat;
        let nat = self.cnst(nat, &[]);
        let of = self.m.n("OfNat.ofNat");
        let of = self.cnst(of, &[Level(0)]);
        let inst = self.m.n("instOfNatNat");
        let inst = self.cnst(inst, &[]);
        let inst = self.m.st().app(inst, r);
        self.m.st().apps(of, &[nat, r, inst])
    }

    /// Lean's `mkProdElem`: `(x₁, …, xₙ)`.
    fn mk_prod_elem(&mut self, xs: &[Expr]) -> R<Expr> {
        match xs.len() {
            0 => err("mkProdElem: no measures"),
            1 => Ok(xs[0]),
            n => {
                let mut acc = xs[n - 1];
                for &x in xs[..n - 1].iter().rev() {
                    let (ta, tb) = (self.m.infer(x)?, self.m.infer(acc)?);
                    let (u, v) = (self.m.get_level(ta)?, self.m.get_level(tb)?);
                    let (u, v) = (self.m.dec_level(u).unwrap_or(u), self.m.dec_level(v).unwrap_or(v));
                    let mk = self.m.n("Prod.mk");
                    let c = self.cnst(mk, &[u, v]);
                    acc = self.m.st().apps(c, &[ta, tb, x, acc]);
                }
                Ok(acc)
            }
        }
    }

    /// Lean's `guessLex`.
    pub(super) fn guess_lex(&mut self, preds: &[PreDef], unary: &PreDef, perms: &FixedParamPerms, ap: &ArgsPacker) -> R<Vec<TerminationMeasure>> {
        self.fork_on_add_axioms(1);
        let param_names: Vec<_> = ap.var_namess.iter().map(|ns| self.measure_param_names(ns)).collect();
        let rcs = self.collect_rec_calls(unary, perms, ap)?;
        let rcs = self.filter_subsumed(rcs);
        let simple = self.simple_measures(preds, perms, &param_names)?;
        let complex = self.complex_measures(preds, perms, &param_names, &rcs)?;
        let measuress: Vec<Vec<BasicMeasure>> = simple.into_iter().zip(complex).map(|(mut a, b)| {
            a.extend(b);
            a
        }).collect();
        let mutual = self.generate_measures(&measuress.iter().map(|m| m.len()).collect::<Vec<_>>());
        if mutual.len() == 1 {
            let measures = self.to_termination_measures(preds, perms, &param_names, &measuress, &mutual)?;
            self.report_termination_measures(preds, &measures)?;
            return Ok(measures);
        }
        let decr: Vec<Option<Syntax>> = preds.iter().map(|p| p.termination.decreasing_by.as_ref().map(|ref_| ref_.arg(1))).collect();
        let mut cache: Vec<rustc_hash::FxHashMap<(usize, usize), Rel>> = (0..rcs.len()).map(|_| Default::default()).collect();
        // Lean's `solve`: greedily the first measure under which some call decreases and none increases.
        let mut measures = mutual;
        let mut todo: Vec<usize> = (0..rcs.len()).collect();
        let mut acc = Vec::new();
        while !todo.is_empty() {
            let mut found = None;
            for (mi, m) in measures.iter().enumerate() {
                let mut has_lt = false;
                let mut all_le = true;
                let mut rest = Vec::new();
                for &ci in &todo {
                    let rc = &rcs[ci];
                    let rel = match m {
                        MutualMeasure::Args(idxs) => {
                            let key = (idxs[rc.caller], idxs[rc.callee]);
                            match cache[ci].get(&key) {
                                Some(&r) => r,
                                None => {
                                    let r = self.eval_rec_call(preds[rc.caller].name, decr[rc.caller].as_ref(), &measuress[rc.caller][key.0], &measuress[rc.callee][key.1], rc)?;
                                    cache[ci].insert(key, r);
                                    r
                                }
                            }
                        }
                        MutualMeasure::Func(f) => {
                            if rc.caller == *f && rc.callee != *f {
                                Rel::Lt
                            } else if rc.caller != *f && rc.callee == *f {
                                Rel::NoIdea
                            } else {
                                Rel::Eq
                            }
                        }
                    };
                    if rel == Rel::Lt {
                        has_lt = true;
                    } else {
                        rest.push(ci);
                        if rel != Rel::Le && rel != Rel::Eq {
                            all_le = false;
                            break;
                        }
                    }
                }
                if has_lt && all_le {
                    found = Some((mi, rest));
                    break;
                }
            }
            let Some((mi, rest)) = found else {
                let explanation = self.explain_measure_failure(preds, &measuress, &rcs, &cache)?;
                return err(format!("Could not find a decreasing measure.\n{explanation}\nPlease use `termination_by` to specify a decreasing measure."));
            };
            acc.push(measures.remove(mi));
            todo = rest;
        }
        let measures = self.to_termination_measures(preds, perms, &param_names, &measuress, &acc)?;
        self.report_termination_measures(preds, &measures)?;
        Ok(measures)
    }

    /// Lean's `reportTerminationMeasures`.
    fn report_termination_measures(&mut self, preds: &[PreDef], measures: &[TerminationMeasure]) -> R<()> {
        for (p, m) in preds.iter().zip(measures) {
            if p.termination.by_q.is_some() || self.m.opts().show_inferred_termination_by {
                self.report_termination_measure(&p.ref_, p.termination.by_q.as_ref(), p.value, m.fn_, None, p.termination.extra_params)?;
            }
        }
        Ok(())
    }
}

/// Lean's `formatTable`: the first column is left-aligned, the others right-aligned.
fn format_measure_table(rows: &[Vec<String>]) -> String {
    use std::fmt::Write;
    let mut widths = vec![0; rows[0].len()];
    for row in rows {
        for (width, cell) in widths.iter_mut().zip(row) {
            *width = (*width).max(cell.chars().count());
        }
    }
    let mut table = String::new();
    for (row_index, row) in rows.iter().enumerate() {
        if row_index > 0 { table.push('\n'); }
        for (column, (cell, width)) in row.iter().zip(&widths).enumerate() {
            if column == 0 {
                write!(table, "{cell:<width$}", width = *width).unwrap();
            } else {
                write!(table, " {cell:>width$}", width = *width).unwrap();
            }
        }
    }
    table
}
