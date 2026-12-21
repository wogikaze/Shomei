//! Eliminator-like applications (Lean's `elabAsElim` / `ElabElim`): recursors, `casesOn`/`recOn`/`brecOn` and
//! `@[elab_as_elim]` functions get their motive from the expected type by abstracting the discriminants.
use crate::meta::kabstract::Occurrences;
use crate::core::Core;
use super::app::{Arg, NamedArg};
use super::Elab;
use crate::meta::{R, err};
use crate::env::Kind;
use crate::expr::{BI, E, Expr};
use crate::meta::MKind;
use crate::meta::msg_data::MsgData;
use crate::name::Name;
use crate::syntax::Syntax;
use rustc_hash::FxHashSet;

/// Lean's `ElabElimInfo`.
pub struct ElimInfo {
    motive_pos: usize,
    /// Parameters elaborated eagerly because they help infer the motive.
    majors_pos: Vec<usize>,
}

struct ElimState {
    f: Expr,
    ftype: Expr,
    named: Vec<NamedArg>,
    args: Vec<Arg>,
    inst_mvars: Vec<u32>,
    idx: usize,
    motive: Option<Expr>,
}

/// `getNextArg?`: the argument for the binder, or `Err(())` when an explicit binder has no positional argument left.
type NextArg = Result<Option<Arg>, ()>;

impl<C: Core> Elab<C> {
    /// Lean's `shouldElabAsElim`: recursors, `casesOn`/`recOn`/`brecOn`, and `@[elab_as_elim]` functions.
    fn should_elab_as_elim(&mut self, c: Name) -> bool {
        matches!(self.m.find(c).map(|ci| &ci.kind), Some(Kind::Rec { .. }))
            || (self.m.info().aux_recursors.contains(&c)
                && matches!(self.m.st().names.last_str(c), Some("casesOn" | "recOn" | "brecOn")))
            || self.m.info().elab_as_elim.contains(&c)
    }

    /// `elabAsElim?`: the eliminator information when `f` applied to these arguments is elaborated as an eliminator
    /// (the motive is not given).
    pub fn elab_as_elim_info(&mut self, f: Expr, named: &[NamedArg], args: &[Arg], explicit: bool, ellipsis: bool) -> R<Option<ElimInfo>> {
        if !self.heed_elab_as_elim || explicit || ellipsis {
            return Ok(None);
        }
        let E::Const(c, _) = self.m.st().get(f) else { return Ok(None) };
        if !self.should_elab_as_elim(c) {
            return Ok(None);
        }
        let saved = self.m.lctx();
        let r = (|| {
            let generic = self.const_fresh(c);
            let generic_type = self.m.infer(generic)?;
            let info = self.elim_info(generic_type)?;
            let ft = self.m.infer(f)?;
            let (xs, _) = self.m.forall_telescope_reducing(ft)?;
            let mut args: &[Arg] = args;
            let mut named: Vec<Name> = named.iter().map(|n| n.name).collect();
            for &x in &xs[..info.motive_pos] {
                let d = &self.m.fdecl(self.m.fvar_id(x));
                if let Some(i) = named.iter().position(|&n| n == d.name) {
                    named.remove(i);
                } else if d.bi == BI::Default && !args.is_empty() {
                    args = &args[1..];
                }
            }
            let d = &self.m.fdecl(self.m.fvar_id(xs[info.motive_pos]));
            if named.contains(&d.name) {
                return Ok(None);
            }
            if d.bi == BI::Default {
                match args.first() {
                    Some(Arg::Expr(_)) => return Ok(None),
                    Some(Arg::Stx(s)) if s.kind() != self.k.hole => return Ok(None),
                    _ => {}
                }
            }
            Ok(Some(info))
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `getElabElimExprInfo`
    fn elim_info(&mut self, elim_type: Expr) -> R<ElimInfo> {
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, ty) = self.m.forall_telescope_reducing(elim_type)?;
            let (motive, margs) = self.m.st().app_args(ty);
            let mv = match self.m.st().get(motive) {
                E::FVar(mv) if !margs.is_empty() => mv,
                _ => return self.throw_msg(crate::md!["unexpected eliminator resulting type", MsgData::Indent(ty)]),
            };
            let mt = self.m.fdecl(mv).ty;
            let (ps, res) = self.m.forall_telescope_reducing(mt)?;
            if ps.len() != margs.len() {
                return self.throw_msg(crate::md!["unexpected number of arguments at motive type", MsgData::Indent(mt)]);
            }
            if !matches!(self.m.st().get(res), E::Sort(_)) {
                return self.throw_msg(crate::md!["motive result type must be a sort", MsgData::Indent(mt)]);
            }
            let Some(motive_pos) = xs.iter().position(|&x| x == motive) else {
                return self.throw_msg(crate::md!["unexpected eliminator type", MsgData::Indent(elim_type)]);
            };
            let mut set: FxHashSet<u32> = FxHashSet::default();
            for &a in &margs {
                self.collect_fvars(a, &mut set);
            }
            for &x in xs.iter().rev() {
                let id = self.m.fvar_id(x);
                if set.contains(&id) {
                    let t = self.m.fdecl(id).ty;
                    self.collect_fvars(t, &mut set);
                }
            }
            let mut majors_pos = Vec::new();
            for (i, &x) in xs.iter().enumerate() {
                if i == motive_pos {
                    continue;
                }
                let id = self.m.fvar_id(x);
                let t = self.m.fdecl(id).ty;
                let mut ft: FxHashSet<u32> = FxHashSet::default();
                self.collect_fvars(t, &mut ft);
                if set.contains(&id) || (self.is_first_order(t) && ft.iter().any(|v| set.contains(v))) {
                    majors_pos.push(i);
                }
            }
            Ok(ElimInfo { motive_pos, majors_pos })
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Validate `elab_as_elim` before adding its tag to the environment.
    pub(super) fn validate_elab_as_elim(&mut self, decl: Name) -> R<()> {
        self.with_new_mctx_depth(|me| {
            let f = me.const_fresh(decl);
            let ty = me.m.infer(f)?;
            if me.has_opt_auto_params(ty)? {
                return err("`[elab_as_elim]` attribute cannot be used in declarations containing optional and auto parameters");
            }
            me.elim_info(ty).map(drop)
        })
    }

    pub(super) fn collect_fvars(&self, e: Expr, out: &mut FxHashSet<u32>) {
        if !self.m.st_ref().has_fvar(e) {
            return;
        }
        match self.m.st_ref().get(e) {
            E::FVar(x) => {
                out.insert(x);
            }
            E::App(f, a) => {
                self.collect_fvars(f, out);
                self.collect_fvars(a, out);
            }
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                self.collect_fvars(t, out);
                self.collect_fvars(b, out);
            }
            E::Let(_, t, v, b, _) => {
                self.collect_fvars(t, out);
                self.collect_fvars(v, out);
                self.collect_fvars(b, out);
            }
            E::Proj(_, _, x) | E::MData(_, x) => self.collect_fvars(x, out),
            _ => {}
        }
    }

    /// Whether every application in `e` has a constant head.
    fn is_first_order(&self, e: Expr) -> bool {
        match self.m.st_ref().get(e) {
            E::App(..) => {
                let (h, args) = self.m.st_ref().app_args(e);
                matches!(self.m.st_ref().get(h), E::Const(..)) && args.iter().all(|&a| self.is_first_order(a))
            }
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => self.is_first_order(t) && self.is_first_order(b),
            E::Let(_, t, v, b, _) => self.is_first_order(t) && self.is_first_order(v) && self.is_first_order(b),
            E::Proj(_, _, x) | E::MData(_, x) => self.is_first_order(x),
            _ => true,
        }
    }

    /// `ElabElim.main`, after `elabAppArgs` decided to elaborate `f` as an eliminator.
    pub fn elab_as_elim(&mut self, f: Expr, named: Vec<NamedArg>, args: Vec<Arg>, expected: Option<Expr>, info: ElimInfo) -> R<Expr> {
        self.try_postpone_if_none_or_mvar(expected)?;
        let Some(et) = expected else { return err("failed to elaborate eliminator, expected type is not available") };
        let et = self.m.instantiate_mvars(et);
        if matches!(self.m.st_ref().get(self.m.st_ref().app_fn(et)), E::MVar(_)) {
            return err("failed to elaborate eliminator, expected type is not available");
        }
        let ftype = self.m.infer(f)?;
        let mut s = ElimState { f, ftype, named, args, inst_mvars: Vec::new(), idx: 0, motive: None };
        loop {
            let ft = self.m.whnf_forall(s.ftype)?;
            let E::Pi(x, bi, d, b) = self.m.st().get(ft) else { break };
            let v = if s.idx == info.motive_pos {
                let v = match self.elim_next_arg(&mut s, x, bi) {
                    Ok(Some(a)) => self.elim_arg(s.f, a, d)?,
                    _ => self.elim_implicit_arg(&mut s, d, bi),
                };
                s.motive = Some(v);
                v
            } else if info.majors_pos.contains(&s.idx) {
                match self.elim_next_arg(&mut s, x, bi) {
                    Ok(Some(a)) => self.elim_arg(s.f, a, d)?,
                    Err(()) => break,
                    Ok(None) => self.elim_implicit_arg(&mut s, d, bi),
                }
            } else {
                match self.elim_next_arg(&mut s, x, bi) {
                    Ok(Some(Arg::Stx(stx))) => self.postpone_elab_pub(&stx, Some(d))?,
                    Ok(Some(a @ Arg::Expr(_))) => self.elim_arg(s.f, a, d)?,
                    Err(()) => break,
                    Ok(None) => self.elim_implicit_arg(&mut s, d, bi),
                }
            };
            self.register_arg_name(v, x);
            s.f = self.m.st().app(s.f, v);
            s.ftype = self.m.instantiate_beta_rev(b, &[v]);
            s.idx += 1;
        }
        self.elim_finalize(s, et)
    }

    fn elim_next_arg(&mut self, s: &mut ElimState, x: Name, bi: BI) -> NextArg {
        if let Some(i) = s.named.iter().position(|n| n.name == x) {
            return Ok(Some(s.named.remove(i).val));
        }
        if bi == BI::Default {
            if s.args.is_empty() {
                return Err(());
            }
            return Ok(Some(s.args.remove(0)));
        }
        Ok(None)
    }

    fn elim_arg(&mut self, f: Expr, a: Arg, d: Expr) -> R<Expr> {
        let (v, reference) = match a {
            Arg::Expr(v) => (v, self.get_ref().clone()),
            Arg::Stx(stx) => (self.elab(&stx, Some(d))?, stx),
        };
        let r = self.with_ref(&reference, |me| me.ensure_has_type_of(Some(d), v, Some(f)));
        self.recover_ensuring(&reference, r, Some(d))
    }

    fn elim_implicit_arg(&mut self, s: &mut ElimState, d: Expr, bi: BI) -> Expr {
        let kind = if bi == BI::Inst { MKind::Synthetic } else { MKind::Natural };
        let mv = self.m.new_mvar(d, kind);
        if bi == BI::Inst {
            s.inst_mvars.push(self.mvar_id(mv));
        }
        mv
    }

    fn elim_finalize(&mut self, s: ElimState, et: Expr) -> R<Expr> {
        if !s.named.is_empty() {
            let mut parts = vec!["failed to elaborate eliminator, unused named arguments: [".into()];
            for (i, arg) in s.named.iter().enumerate() {
                if i != 0 {
                    parts.push(", ".into());
                }
                parts.push(MsgData::Name(arg.name));
            }
            parts.push("]".into());
            return self.throw_msg(MsgData::Compose(parts));
        }
        let Some(motive) = s.motive else { return err("failed to elaborate eliminator, insufficient number of arguments") };
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, fbody) = self.m.forall_telescope(s.ftype);
            let mut expected = et;
            let mut f = s.f;
            if !xs.is_empty() {
                let insufficient = |me: &mut Self| me.throw_msg(crate::md![
                    "failed to elaborate eliminator, insufficient number of arguments, expected type:", MsgData::Indent(et),
                ]);
                // Under-application: specialize the expected type to the remaining binders.
                for &x in &xs {
                    let w = self.m.whnf(expected)?;
                    let E::Pi(_, _, t, b) = self.m.st().get(w) else { return insufficient(self) };
                    let xt = self.m.infer(x)?;
                    if !self.m.full_approx_def_eq(t, xt)? {
                        return insufficient(self);
                    }
                    expected = self.m.st().instantiate1(b, x);
                }
            } else {
                // Over-application: generalize the extra arguments in the expected type (`revertArgs`).
                let mut vals = Vec::with_capacity(s.args.len());
                for a in s.args.iter().rev() {
                    let v = match a {
                        Arg::Expr(v) => *v,
                        Arg::Stx(stx) => self.elab(stx, None)?,
                    };
                    let v = self.m.instantiate_mvars(v);
                    vals.push(v);
                    let body = self.m.kabstract(expected, v, &Occurrences::All)?;
                    let vt = self.m.infer(v)?;
                    let vt = self.m.instantiate_mvars(vt);
                    let vt = self.drop_unused_lets(vt);
                    let x = self.fresh_binder_name();
                    expected = self.m.st().pi(x, BI::Default, vt, body);
                }
                vals.reverse();
                f = self.m.st().apps(f, &vals);
                if !self.m.is_type_correct(expected) {
                    return self.throw_msg(crate::md![
                        "failed to elaborate eliminator, after generalizing over-applied arguments, expected type is type incorrect:",
                        MsgData::Indent(expected),
                    ]);
                }
            }
            let result = self.m.st().apps(f, &xs);
            let (head, discrs) = self.m.st().app_args(fbody);
            if head != motive {
                return err("Internal error, eliminator target type isn't an application of the motive");
            }
            // `mkMotive`
            let mut mval = expected;
            for &d in discrs.iter().rev() {
                let d = self.m.instantiate_mvars(d);
                let body = self.m.kabstract(mval, d, &Occurrences::All)?;
                let dt = self.m.infer(d)?;
                let dt = self.m.instantiate_mvars(dt);
                let dt = self.drop_unused_lets(dt);
                let x = self.fresh_binder_name();
                mval = self.m.st().lam(x, BI::Default, dt, body);
            }
            if !self.m.is_type_correct(mval) {
                return self.throw_msg(crate::md!["failed to elaborate eliminator, motive is not type correct:", MsgData::indent_d(mval)]);
            }
            if !self.m.is_def_eq(motive, mval)? {
                return self.throw_msg(crate::md!["failed to elaborate eliminator, invalid motive", MsgData::Indent(mval)]);
            }
            self.synth_app_inst_mvars(&s.inst_mvars, result)?;
            let result = self.m.instantiate_mvars(result);
            self.m.mk_lambda(&xs, result)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `mkFreshBinderName`: `x` with a fresh macro scope.
    fn fresh_binder_name(&mut self) -> Name {
        self.macro_scoped("x")
    }

    pub fn postpone_elab_pub(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        self.with_term_info_context(super::info_tree::Elaborator::Anonymous, stx, expected, |me| me.postpone_elab(stx, expected))
    }
}
