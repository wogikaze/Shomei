//! Lean's `TerminationMeasure`: a `termination_by` clause elaborated to a function of the recursive function's
//! parameters.
use super::super::{Elab, Postpone};
use super::TerminationBy;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{R, err};
use crate::name::Name;

/// An elaborated `termination_by` clause (Lean's `TerminationMeasure`): `fn` takes the function's parameters, as
/// many as its value binds.
#[derive(Clone, Debug)]
pub struct TerminationMeasure {
    pub structural: bool,
    pub fn_: Expr,
    pub ref_: crate::syntax::Syntax,
}

impl<C: Core> Elab<C> {
    /// Lean's `TerminationMeasure.elab`: `ty` is the function's type, `arity` the number of parameters its value
    /// binds, `extra_params` how many of them come after the colon.
    pub(super) fn elab_termination_measure(&mut self, fn_name: Name, ty: Expr, arity: usize, extra_params: usize, hint: &TerminationBy) -> R<TerminationMeasure> {
        if hint.vars.len() > extra_params {
            let parameters = |n: usize| if n == 1 { "one parameter".to_string() } else { format!("{n} parameters") };
            use crate::meta::msg_data::MsgData;
            let mut msg = crate::md![format!("{} bound in `termination_by`, but the body of ", parameters(hint.vars.len())),
                MsgData::Name(fn_name), format!(" only binds {}.", parameters(extra_params))];
            // `Name.isSuffixOf`.
            let is_suffix = |names: &crate::name::Names, mut a: Name, mut b: Name| loop {
                if a == Name::ANON { return true; }
                if b == Name::ANON || names.part(a) != names.part(b) { return false; }
                (a, b) = (names.prefix(a), names.prefix(b));
            };
            if let Some(id) = hint.vars[0].ident_name()
                && is_suffix(&self.m.st_ref().names, id, fn_name)
            {
                msg = crate::md![msg, " (Since Lean v4.6.0, the `termination_by` clause no longer expects the function name here.)"];
            }
            return self.with_ref(&hint.ref_, |el| el.throw_msg(msg));
        }
        let saved = self.m.lctx();
        // Without `errToSorry`.
        let outer = std::mem::replace(&mut self.err_to_sorry, false);
        let r = (|| {
            let (ys, t) = self.forall_bounded_clean(ty, arity - extra_params)?;
            // `elabFunBinders` against the expected type: each variable, an explicit binder, binds the next parameter.
            let mut xs = Vec::new();
            let mut t = t;
            for v in &hint.vars {
                let w = if matches!(self.m.st_ref().get(t), E::Pi(..)) { t } else { self.m.whnf(t)? };
                let E::Pi(_, _, d, b) = self.m.st_ref().get(w) else { return err("termination_by: too many variables") };
                let name = v.ident_name().unwrap_or_else(|| self.macro_scoped("x"));
                let d = self.cleanup_annotations(d);
                let x = self.m.push_local(name, d, None, BI::Default, false);
                t = self.m.st().instantiate1(b, x);
                xs.push(x);
            }
            let body = self.elab_ensuring(&hint.body, None)?;
            self.synthesize(Postpone::No)?;
            let body = if hint.structural { self.m.instantiate_mvars(body) } else { body };
            let mut all = ys.clone();
            all.extend(xs.iter().copied());
            if hint.structural && !all.contains(&body) {
                use crate::meta::msg_data::MsgData;
                // `MessageData.andList` of the parameters, each quoted.
                let mut params = Vec::new();
                for (i, &x) in all.iter().enumerate() {
                    if i > 0 {
                        params.push(MsgData::Text(if all.len() == 2 { " and ".into() } else if i + 1 == all.len() { ", and ".into() } else { ", ".into() }));
                    }
                    params.extend([MsgData::Text("'".into()), MsgData::Expr(x), MsgData::Text("'".into())]);
                }
                if all.is_empty() { params.push(MsgData::Text("– none –".into())); }
                let msg = crate::md!["The termination measure of a structurally recursive function must be one of the parameters ",
                    MsgData::Compose(params), ", but", MsgData::indent_expr(body), "\nisn't one of these."];
                return self.with_ref(&hint.ref_, |el| el.throw_msg(msg));
            }
            let (zs, _) = self.forall_bounded(t, extra_params - hint.vars.len())?;
            all.extend(zs);
            self.m.mk_lambda(&all, body)
        })();
        self.err_to_sorry = outer;
        self.m.set_lctx(saved);
        // The measure keeps its assigned metavariables, as Lean's does: the level of its type (`getLevel` in
        // `elabWFRel`) is then built by `instantiateMVars`, `max 1 (u+1)` where instantiation of parameters gives `u+1`.
        let f = r?;
        let whole = self.m.instantiate_mvars(f);
        if self.m.st_ref().ex.has_any_mvar(whole) {
            return err("termination_by: the measure has unassigned metavariables");
        }
        if !self.m.is_type_correct(f) {
            return err("termination_by: the measure is not type correct");
        }
        Ok(TerminationMeasure { structural: hint.structural, fn_: f, ref_: hint.ref_.clone() })
    }

    /// Lean's `TerminationMeasure.structuralArg`: the position of the parameter a structural measure picks.
    pub(super) fn structural_arg(&mut self, m: &TerminationMeasure) -> R<usize> {
        let saved = self.m.lctx();
        let (ys, e) = self.lambda_telescope(m.fn_);
        self.m.set_lctx(saved);
        ys.iter().position(|&y| y == e).ok_or_else(|| crate::meta::Ex::error("structural measure: body not one of the parameters"))
    }

    pub(super) fn warn_unused_termination_hints(&mut self, hints: &super::TerminationHints, reason: &str) -> R<()> {
        use super::partial_fixpoint::FixpointType::*;
        let (reference, what) = match (&hints.by_q, &hints.by, &hints.decreasing_by, &hints.partial_fixpoint) {
            (None, None, None, None) => return Ok(()),
            (Some(r), None, None, None) => (r, "`termination_by?`"),
            (None, Some(by), None, None) => (&by.ref_, "`termination_by`"),
            (None, None, Some(r), None) => (r, "`decreasing_by`"),
            (None, None, None, Some(r)) => (r, match self.fixpoint_hint(r).0 {
                Partial => "`partial_fixpoint`", Inductive => "`inductive_fixpoint`", Coinductive => "`coinductive_fixpoint`",
            }),
            _ => (&hints.ref_, "termination hints"),
        };
        self.log_at(reference, crate::elab::log::Severity::Warning, format!("unused {what}, function is {reason}").into())
    }

    /// Lean's `checkTerminationByHints`: the first annotated member sets the recursion
    /// method. Least and greatest fixpoints can share a lattice-theoretic clique.
    pub(super) fn check_termination_by_hints(&mut self, clique: &[super::PreDef]) -> R<()> {
        use super::partial_fixpoint::FixpointType::*;
        use crate::elab::log::Severity;
        let Some(first) = clique.iter().find(|p| !p.termination.is_none()) else { return Ok(()) };
        let first_name = self.m.st_ref().names.display(first.name);
        let structural = first.termination.by.as_ref().is_some_and(|t| t.structural);
        let kind = first.termination.partial_fixpoint.as_ref().map(|r| self.fixpoint_hint(r).0);
        for p in clique {
            let hints = &p.termination;
            let fix = hints.partial_fixpoint.as_ref().map(|r| self.fixpoint_hint(r).0);
            if let Some(by) = &hints.by {
                if let (Some(r), Some(k)) = (&hints.partial_fixpoint, fix) {
                    let desc = match k { Partial => "a partial", Inductive => "an inductive", Coinductive => "a coinductive" };
                    return self.with_ref(r, |_| err(format!("conflicting annotations: this function cannot be both terminating and {desc} fixpoint")));
                }
                if !structural && kind.is_none() {
                    let missing: Vec<_> = clique.iter().filter(|q| q.termination.by.is_none())
                        .map(|q| self.m.st_ref().names.display(q.name)).collect();
                    if let Some((last, others)) = missing.split_last() {
                        let list = match others {
                            [] => last.clone(),
                            [one] => format!("{one} and {last}"),
                            _ => format!("{}, and {last}", others.join(", ")),
                        };
                        let verb = if others.is_empty() { "does" } else { "do" };
                        self.log_at(&by.ref_, Severity::Error, format!("incomplete set of termination hints:\nThis function is mutually recursive with {list}, which {verb} not have a termination hint.\nThe present clause is ignored.").into())?;
                    }
                }
                if by.structural != structural {
                    let why = if structural { "is marked as `termination_by structural` so this one also needs to be marked `structural`" }
                        else { "is not marked as `structural` so this one cannot be `structural` either" };
                    return self.with_ref(&by.ref_, |_| err(format!("Incompatible termination hint; this function is mutually recursive with {first_name}, which {why}.")));
                }
                if by.structural && let Some(r) = &hints.decreasing_by {
                    self.log_at(r, Severity::Error, "Incompatible termination hint; this function is marked as structurally recursive, so no explicit termination proof is needed.".into())?;
                }
            }
            let lattice = matches!(fix, Some(Inductive | Coinductive));
            let first_lattice = matches!(kind, Some(Inductive | Coinductive));
            if kind == Some(Partial) && fix != Some(Partial) {
                return self.with_ref(&p.ref_, |_| err(format!("Incompatible termination hint; this function is mutually recursive with {first_name}, which is marked as `partial_fixpoint` so this one also needs to be marked `partial_fixpoint`.")));
            }
            if first_lattice && !lattice {
                let kw = if kind == Some(Inductive) { "inductive_fixpoint" } else { "coinductive_fixpoint" };
                return self.with_ref(&p.ref_, |_| err(format!("Incompatible termination hint; this function is mutually recursive with {first_name}, which is marked as `{kw}` so this one also needs to be marked `inductive_fixpoint` or `coinductive_fixpoint`.")));
            }
            if let Some(r) = &hints.decreasing_by {
                // The two lattice diagnostics in Lean 4.35 both test isInductiveFixpoint.
                let labels: &[&str] = match fix { Some(Partial) => &["partial_fixpoint"], Some(Inductive) => &["inductive_fixpoint", "coinductive_fixpoint"], _ => &[] };
                for label in labels {
                    self.log_at(r, Severity::Error, format!("Invalid `decreasing_by`; this function is marked as {label}, so no explicit termination proof is needed.").into())?;
                }
            }
            let r = hints.partial_fixpoint.as_ref();
            if kind != Some(Partial) && fix == Some(Partial) {
                return self.with_ref(r.unwrap(), |_| err(format!("Incompatible termination hint; this function is mutually recursive with {first_name}, which is not also marked as `partial_fixpoint`, so this one cannot be either.")));
            }
            if !first_lattice && lattice {
                return self.with_ref(r.unwrap(), |_| err(format!("Incompatible termination hint; this function is mutually recursive with {first_name}, which is not also marked as `inductive_fixpoint` or `coinductive_fixpoint`, so this one cannot be either.")));
            }
        }
        Ok(())
    }

    /// Lean's `elabTerminationByHints`: each function's measure, if it has a `termination_by`.
    pub(super) fn elab_termination_by_hints(&mut self, preds: &[super::PreDef]) -> R<Vec<Option<TerminationMeasure>>> {
        let mut out = Vec::new();
        for p in preds {
            let saved = self.m.lctx();
            let (xs, _) = self.lambda_telescope(p.value);
            self.m.set_lctx(saved);
            out.push(match &p.termination.by {
                Some(h) => Some(self.elab_termination_measure(p.name, p.ty, xs.len(), p.termination.extra_params, h)?),
                None => None,
            });
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::Elab;
    use super::super::TerminationBy;
    use crate::{env::{Env, Store}, expr::{BI, E}, meta::Meta, syntax::Syntax};

    /// `elabFunBinders`: a `termination_by` variable is an explicit binder, whatever the binder of the parameter it
    /// binds (the measure's binders are the packed domain's under `ArgsPacker.uncurry`).
    #[test]
    fn termination_by_variables_are_explicit_binders() {
        let mut e = Elab::new(Meta::new(Store::empty(), Env::from_consts(vec![]), Default::default()));
        let prop = e.m.st.prop();
        let (a, h, f) = (e.m.n("a"), e.m.n("h"), e.m.n("f"));
        let a_ref = e.m.st.bvar(0);
        let body = e.m.st.pi(h, BI::Inst, a_ref, prop);
        let ty = e.m.st.pi(a, BI::Implicit, prop, body);
        let hint = TerminationBy { ref_: Syntax::missing(), structural: false, vars: vec![Syntax::ident(a), Syntax::ident(h)], body: Syntax::ident(h) };
        let measure = e.elab_termination_measure(f, ty, 2, 2, &hint).unwrap();
        let E::Lam(_, first, _, body) = e.m.st.get(measure.fn_) else { panic!("measure binder") };
        let E::Lam(_, second, _, _) = e.m.st.get(body) else { panic!("measure binder") };
        assert_eq!((first, second), (BI::Default, BI::Default));
    }
}
