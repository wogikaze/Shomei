//! Source diagnostics for universe metavariables, retained in the term elaboration state.
use crate::{
    core::Core,
    expr::{BI, E, Expr},
    level::LevelStore,
    meta::{Ctx, LeanThrow, LevelErrorSite, Msg, R},
    syntax::Syntax,
};
use super::{Elab, log::Severity};

#[derive(Clone)]
pub(super) struct LevelError {
    ctx: Ctx,
    expr: Expr,
    reference: Syntax,
    message: LevelMessage,
}

/// A `LevelMVarErrorInfo`'s message: a native elaborator's site, or the `msgData?` of a Lean registration.
#[derive(Clone)]
pub(super) enum LevelMessage {
    Site(LevelErrorSite),
    Lean(Option<std::sync::Arc<crate::meta::msg_data::MsgData>>),
}

pub(super) type LevelErrors = im::Vector<LevelError>;

impl<C: Core> Elab<C> {
    pub(super) fn register_level_error(&mut self, expr: Expr, reference: &Syntax, site: LevelErrorSite) {
        let ctx = self.m.lctx();
        self.register_level_message(ctx, expr, reference, LevelMessage::Site(site));
    }

    fn register_level_message(&mut self, ctx: Ctx, expr: Expr, reference: &Syntax, message: LevelMessage) {
        let at = self.level_errors.len();
        self.insert_level_message(at, ctx, expr, reference, message);
    }

    /// Lean's `registerLevelMVarErrorInfo`, at position `at` of the registry: whether it was registered.
    pub(super) fn insert_level_message(&mut self, at: usize, ctx: Ctx, expr: Expr, reference: &Syntax, message: LevelMessage) -> bool {
        // An expression metavariable may later be assigned a type containing a universe metavariable.
        let registered = self.m.st_ref().ex.has_any_mvar(expr);
        if registered {
            self.level_errors.insert(at, LevelError { ctx, expr, reference: reference.clone(), message });
        }
        registered
    }

    /// Term.logUnassignedLevelMVarsUsingErrorInfos. A prior error suppresses duplicate diagnostics
    /// but still counts as a match when the caller chooses its recovery action.
    pub(super) fn log_unassigned_levels(&mut self, pending: &[u32]) -> R<bool> {
        if pending.is_empty() { return Ok(false); }
        self.take_lean_registrations()?;
        let suppress = self.has_errors()?;
        let mut matched = false;
        for entry in self.level_errors.clone().iter().rev() {
            let expr = self.m.instantiate_mvars(entry.expr);
            let mut ids = Vec::new();
            self.collect_level_mvars(expr, &mut ids, &mut Default::default());
            if ids.iter().any(|id| pending.contains(id)) {
                matched = true;
                if !suppress {
                    match &entry.message {
                        LevelMessage::Site(site) => {
                            let outer = self.m.lctx();
                            self.m.set_lctx(entry.ctx);
                            let text = site.label(&self.m.st_ref().names);
                            let msg = Msg::Throw { lean: LeanThrow::UnassignedLevels(*site), args: vec![expr] };
                            let message = self.with_ref(&entry.reference, |me| Ok(me.structured_message(text, msg)));
                            self.m.set_lctx(outer);
                            self.log_at(&entry.reference, Severity::Error, message?)?;
                        }
                        LevelMessage::Lean(data) => self.log_unassigned_levels_lean(&entry.reference, entry.ctx, data.as_deref(), expr)?,
                    }
                }
            }
        }
        Ok(matched)
    }
    /// Lean's `forEachExprWithExposedLevelMVars` stops at the first offending expression
    /// here. Expression flags select that path without traversing the successful subtrees.
    pub(super) fn check_level_mvars(&mut self, ty: Expr, diagnostic: LeanThrow, field: Option<Expr>) -> R<()> {
        if !self.m.st_ref().ex.has_lmvar(ty) { return Ok(()); }
        let outer = self.m.lctx();
        let mut e = ty;
        let mut parent = ty;
        let mut head = false;
        let offending = loop {
            let st = self.m.st_ref();
            match st.get(e) {
                E::Sort(_) => break parent,
                E::Const(..) => break if head { parent } else { e },
                E::App(..) => {
                    let (f, args) = st.app_args(e);
                    parent = e;
                    head = st.ex.has_lmvar(f);
                    e = if head { f } else { args.into_iter().find(|&x| st.ex.has_lmvar(x)).expect("universe in application") };
                }
                E::Lam(n, bi, t, b) | E::Pi(n, bi, t, b) => {
                    parent = e;
                    head = false;
                    if st.ex.has_lmvar(t) {
                        e = t;
                    } else {
                        let x = self.m.push_local(n, t, None, bi, false);
                        e = self.m.st().instantiate1(b, x);
                    }
                }
                E::Let(n, t, v, b, nd) => {
                    parent = e;
                    head = false;
                    if st.ex.has_lmvar(t) { e = t; }
                    else if st.ex.has_lmvar(v) { e = v; }
                    else {
                        let x = self.m.push_local(n, t, Some(v), BI::Default, nd);
                        e = self.m.st().instantiate1(b, x);
                    }
                }
                E::MData(_, b) | E::Proj(_, _, b) => { parent = e; e = b; head = false; }
                _ => unreachable!("an expression with a universe metavariable"),
            }
        };
        let name = self.m.st_ref().names.display(diagnostic.name_args()[0]);
        let subject = match field {
            Some(_) => format!("Constructor field of `{name}`"),
            None if matches!(diagnostic, LeanThrow::InductiveTypeLevel(_)) => format!("Inductive type declaration `{name}`"),
            None if matches!(diagnostic, LeanThrow::DeclarationValueLevel(_)) => format!("declaration `{name}`"),
            None => format!("Constructor `{name}`"),
        };
        let text = format!("{subject} contains universe level metavariables");
        let args = field.into_iter().chain([offending, ty]).collect();
        let msg = self.structured_message(text, Msg::Throw { lean: diagnostic, args });
        self.m.set_lctx(outer);
        Err(crate::meta::Ex::error(msg))
    }

    /// Recover a predefinition body after reporting its unassigned universes. Substitution
    /// is local to this value: another declaration may need to report the same metavariable.
    pub(super) fn recover_predef_levels(&mut self, name: crate::name::Name, value: Expr) -> R<Expr> {
        if !self.m.st_ref().ex.has_lmvar(value) { return Ok(value); }
        let mut pending = Vec::new();
        self.collect_level_mvars(value, &mut pending, &mut Default::default());
        if !self.log_unassigned_levels(&pending)? && !self.has_errors()? {
            if let Err(error) = self.check_level_mvars(value, LeanThrow::DeclarationValueLevel(name), None) {
                self.log_exception(error)?;
            }
        }
        Ok(self.m.st().replace(value, &mut |st, e, _| {
            if !st.ex.has_lmvar(e) { return Some(e); }
            match st.get(e) {
                E::Sort(u) => {
                    let level = st.lv.replace_mvars(u, LevelStore::ZERO);
                    Some(st.sort(level))
                }
                E::Const(n, us) => {
                    let levels = st.lv.list_get(us).to_vec();
                    let levels: Vec<_> = levels.into_iter().map(|u| st.lv.replace_mvars(u, LevelStore::ZERO)).collect();
                    Some(st.cnst(n, &levels))
                }
                _ => None,
            }
        }))
    }
}
