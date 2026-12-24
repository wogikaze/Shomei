//! Source information for unresolved expression metavariables (Lean's `Term.MVarErrorInfo`).
use super::Elab;
use crate::{core::Core, expr::{E, Expr}, meta::{Ctx, msg_data::MsgData}, name::Name, syntax::Syntax};
use rustc_hash::FxHashSet;

/// Lean's `MVarErrorKind`.
#[derive(Clone)]
pub(super) enum Kind {
    Hole,
    ImplicitArg(Ctx, Expr),
    Custom(std::sync::Arc<MsgData>),
}

#[derive(Clone)]
struct ErrorInfo {
    id: u32,
    reference: Syntax,
    kind: Kind,
}

/// Lean's term-state error registrations and argument names (`Term.State.mvarErrorInfos`, `mvarArgNames`), for
/// native and Lean code alike. They can be registered in either order.
#[derive(Clone, Default)]
pub(super) struct MVarErrors {
    infos: im::Vector<ErrorInfo>,
    arg_names: im::HashMap<u32, Name, rustc_hash::FxBuildHasher>,
    /// Registrations of Lean code not yet read, each with the number of native ones of its registry before it.
    pub(super) lean: im::Vector<(usize, super::lean_meta::LeanRegistration)>,
}

impl MVarErrors {
    pub(super) fn len(&self) -> usize {
        self.infos.len()
    }
    pub(super) fn push_lean(&mut self, at: usize, registration: super::lean_meta::LeanRegistration) {
        self.lean.push_back((at, registration));
    }
    pub(super) fn take_lean(&mut self) -> im::Vector<(usize, super::lean_meta::LeanRegistration)> {
        std::mem::take(&mut self.lean)
    }
    pub(super) fn ptr_eq(&self, other: &Self) -> bool {
        (self.infos.is_empty() && other.infos.is_empty() || self.infos.ptr_eq(&other.infos))
            && (self.arg_names.is_empty() && other.arg_names.is_empty() || self.arg_names.ptr_eq(&other.arg_names))
            && (self.lean.is_empty() && other.lean.is_empty() || self.lean.ptr_eq(&other.lean))
    }
}

/// A position in the registrations: those made after it are handed to a Lean caller (`MVarErrors::since`).
#[derive(Clone)]
pub(in crate::elab) struct MVarErrorsMark {
    infos: usize,
    arg_names: im::HashMap<u32, Name, rustc_hash::FxBuildHasher>,
}

/// A registration as Lean's `Term.MVarErrorInfo` has it: the metavariable, the reference and the kind.
pub(in crate::elab) enum ExportedKind {
    Hole,
    ImplicitArg(Ctx, Expr),
    Custom(std::sync::Arc<MsgData>),
}

impl MVarErrors {
    pub(in crate::elab) fn mark(&self) -> MVarErrorsMark {
        MVarErrorsMark { infos: self.infos.len(), arg_names: self.arg_names.clone() }
    }

    /// The registrations and argument names made since `mark`, in registration order.
    pub(in crate::elab) fn since(&self, mark: &MVarErrorsMark) -> (Vec<(u32, Syntax, ExportedKind)>, Vec<(u32, Name)>) {
        let infos = self.infos.iter().skip(mark.infos).map(|i| {
            let kind = match &i.kind {
                Kind::Hole => ExportedKind::Hole,
                Kind::ImplicitArg(ctx, app) => ExportedKind::ImplicitArg(*ctx, *app),
                Kind::Custom(data) => ExportedKind::Custom(data.clone()),
            };
            (i.id, i.reference.clone(), kind)
        }).collect();
        let names = self.arg_names.iter().filter(|(id, n)| mark.arg_names.get(*id) != Some(*n)).map(|(&id, &n)| (id, n)).collect();
        (infos, names)
    }
}

impl<C: Core> Elab<C> {
    /// Lean's `registerMVarErrorInfo`.
    pub(super) fn register_mvar_error(&mut self, id: u32, reference: &Syntax, kind: Kind) {
        self.mvar_errors.infos.push_back(ErrorInfo { id, reference: reference.clone(), kind });
    }

    /// A registration of Lean code, where it was made among the native ones.
    pub(super) fn insert_mvar_error(&mut self, at: usize, id: u32, reference: &Syntax, kind: Kind) {
        self.mvar_errors.infos.insert(at, ErrorInfo { id, reference: reference.clone(), kind });
    }

    pub(super) fn register_hole_error(&mut self, e: Expr, reference: &Syntax) {
        let id = self.mvar_id(e);
        self.register_mvar_error(id, reference, Kind::Hole);
    }

    pub(super) fn register_implicit_error(&mut self, id: u32, reference: &Syntax, app: Expr) {
        let kind = Kind::ImplicitArg(self.m.lctx(), app);
        self.register_mvar_error(id, reference, kind);
    }

    pub(super) fn register_custom_error_if_mvar(&mut self, e: Expr, reference: &Syntax, message: impl FnOnce(&mut Self) -> MsgData) {
        let head = self.m.st_ref().app_fn(e);
        if let E::MVar(id) = self.m.st_ref().get(head) {
            let kind = Kind::Custom(std::sync::Arc::new(message(self)));
            self.register_mvar_error(id, reference, kind);
        }
    }

    pub(super) fn register_binder_error(&mut self, ty: Expr, view: &super::binders::BinderView) {
        // `registerFailedToInferBinderTypeInfo`.
        self.register_custom_error_if_mvar(ty, &view.stx, |el| {
            let names = &mut el.m.st().names;
            let msg = if names.has_macro_scopes(view.id) {
                MsgData::from("Failed to infer binder type")
            } else {
                crate::md!["Failed to infer type of binder `", MsgData::Name(view.id), "`"]
            };
            msg.tag_with_error_name(names, "lean.inferBinderTypeFailed")
        });
    }

    pub(super) fn register_let_type_error(&mut self, ty: Expr, reference: &Syntax, nondep: bool) {
        self.register_custom_error_if_mvar(ty, reference, |_| {
            let kind = if nondep { "have" } else { "let" };
            MsgData::from(format!("failed to infer `{kind}` declaration type"))
        });
    }

    pub(super) fn register_def_type_error(&mut self, ty: Expr, decl: &Syntax, explicit: Option<&Syntax>, kind: super::decl::DeclKind) {
        use super::decl::DeclKind;
        let id = if kind == DeclKind::Instance { decl.arg(3).arg(0) } else { decl.arg(1) };
        let reference = if self.in_example { decl.arg(0) } else if kind == DeclKind::Instance { decl.arg(1) } else { id.clone() };
        // `registerFailedToInferDefTypeInfo`.
        self.register_custom_error_if_mvar(ty, explicit.unwrap_or(&reference), |el| {
            let what = if el.in_example { "example" } else {
                match kind { DeclKind::Instance => "instance", DeclKind::Theorem => "theorem", _ => "definition" }
            };
            let named = !el.in_example && (kind != DeclKind::Instance || matches!(id.arg(0).1, crate::syntax::Info::Orig { .. }));
            let msg = if named {
                crate::md![format!("Failed to infer type of {what} `"), MsgData::Syntax(id.clone()), "`"]
            } else {
                MsgData::from(format!("Failed to infer type of {what}"))
            };
            msg.tag_with_error_name(&mut el.m.st().names, "lean.inferDefTypeFailed")
        });
    }

    /// `getPendingMVarErrorMessage` from `elabHeaders`, computed only for an explicitly written
    /// header that still has unassigned metavariables.
    pub(super) fn log_header_errors(&mut self, header: Expr, all_theorems: bool, single_opaque: bool, binders: &[Syntax]) -> crate::meta::R<()> {
        let pending = self.m.get_mvars(header);
        if pending.is_empty() { return Ok(()); }
        let note = if (single_opaque || self.in_example) && !binders.is_empty() && binders.iter().all(Syntax::is_ident) {
            let names: Vec<_> = binders.iter().map(|b| self.text(b)).collect();
            let list = |params: bool| {
                let xs: Vec<_> = names.iter().map(|n| if params { format!("`({n} : _)`") } else { format!("`{n}`") }).collect();
                let (last, init) = xs.split_last().expect("nonempty binders");
                match init { [] => last.clone(), [one] => format!("{one} and {last}"), _ => format!("{}, and {last}", init.join(", ")) }
            };
            let start = if single_opaque { "Multiple constants cannot be declared in a single declaration." } else { "Examples do not have names." };
            let (subject, verb, object) = if names.len() == 1 { ("identifier", "is", "a parameter") } else { ("identifiers", "are", "parameters") };
            format!("{start} The {subject} {} {verb} being interpreted as {object} {}.", list(false), list(true))
        } else if all_theorems {
            "All parameter types and holes (e.g., `_`) in the header of a theorem are resolved before the proof is processed; information from the proof cannot be used to infer what these values should be".to_string()
        } else {
            "Because this declaration's type has been explicitly provided, all parameter types and holes (e.g., `_`) in its header are resolved before its body is processed; information from the declaration body cannot be used to infer what these values should be".to_string()
        };
        self.log_unassigned_using_error_infos(&pending, Some(MsgData::from(format!("\n\nNote: {note}"))))?;
        Ok(())
    }

    pub(super) fn register_arg_name(&mut self, arg: Expr, name: Name) {
        if let E::MVar(m) = self.m.st_ref().get(arg) {
            self.register_mvar_arg_name(m, name);
        }
    }

    /// Lean's `registerMVarArgName`.
    pub(super) fn register_mvar_arg_name(&mut self, id: u32, name: Name) {
        self.mvar_errors.arg_names.insert(id, name);
    }

    /// Visit each registration's original metavariable once, using its newest registration.
    /// Its assigned expression can contain several pending holes or a delayed assignment.
    fn unassigned_error_infos(&mut self, pending: &[u32]) -> Vec<ErrorInfo> {
        if pending.is_empty() || self.mvar_errors.infos.is_empty() { return Vec::new(); }
        let pending: FxHashSet<_> = pending.iter().copied().collect();
        let mut seen = FxHashSet::default();
        let mut errors = Vec::new();
        for info in self.mvar_errors.infos.iter().rev() {
            if !seen.insert(info.id) { continue; }
            let var = self.m.st().mvar(info.id);
            if self.m.get_mvars(var).iter().any(|id| pending.contains(id)) {
                errors.push(info.clone());
            }
        }
        errors
    }
    fn log_mvar_error(&mut self, info: ErrorInfo, extra: Option<&MsgData>) -> crate::meta::R<()> {
        let (mut lead, separator, ctx, app) = match info.kind {
            Kind::Custom(data) => {
                let data = std::sync::Arc::unwrap_or_clone(data);
                let data = match extra {
                    Some(extra) => data.compose_preserving_kind(extra.clone()),
                    None => data,
                };
                // `mvarId.withContext`: in the metavariable's local context, its declaration in the message's.
                let outer = self.m.lctx();
                self.m.set_lctx(self.m.mdecl(info.id).lctx);
                let msg = self.msg_about(data, vec![info.id]);
                self.m.set_lctx(outer);
                return self.log_at(&info.reference, super::log::Severity::Error, msg);
            }
            Kind::Hole => ("don't know how to synthesize placeholder".to_owned(), " for argument", self.m.mdecl(info.id).lctx, None),
            Kind::ImplicitArg(ctx, app) => ("don't know how to synthesize implicit argument".to_owned(), "", ctx, Some(self.m.instantiate_mvars(app))),
        };
        let names = &self.m.st_ref().names;
        if let Some(&n) = self.mvar_errors.arg_names.get(&info.id) && !names.has_macro_scopes(n) {
            lead.push_str(&format!("{separator} `{}`", names.display(n)));
        }
        self.log_unassigned_mvar(&info.reference, &lead, info.id, ctx, app, extra)
    }

    /// Lean's `logUnassignedUsingErrorInfos`: an earlier error suppresses new diagnostics,
    /// while any matching registration still asks the caller to abort.
    pub(super) fn log_unassigned_using_error_infos(&mut self, pending: &[u32], extra: Option<MsgData>) -> crate::meta::R<bool> {
        self.take_lean_registrations()?;
        let infos = self.unassigned_error_infos(pending);
        if infos.is_empty() { return Ok(false); }
        if !self.has_errors()? {
            for info in infos { self.log_mvar_error(info, extra.as_ref())?; }
        }
        Ok(true)
    }

    pub(super) fn ensure_no_unassigned_mvars(&mut self, pending: &[u32]) -> crate::meta::R<()> {
        if self.log_unassigned_using_error_infos(pending, None)? { Err(crate::meta::Ex::abort()) } else { Ok(()) }
    }

    pub(super) fn log_unassigned_and_abort(&mut self, pending: &[u32]) -> crate::meta::R<()> {
        if self.log_unassigned_using_error_infos(pending, None)? { Err(crate::meta::Ex::abort_tactic()) } else { Ok(()) }
    }

}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{env::{Env, Store}, meta::{MKind, Meta}};

    #[test]
    fn unassigned_error_infos_follow_assignments_in_registration_order() {
        let mut el = Elab::new(Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default()));
        let p = el.m.st.prop();
        let hidden = el.m.new_mvar(p, MKind::Natural);
        let pending = el.m.new_mvar(hidden, MKind::SyntheticOpaque);
        let registered = el.m.new_mvar(p, MKind::Natural);
        let delayed = el.m.new_mvar(p, MKind::SyntheticOpaque);
        let assigned = el.m.new_mvar(p, MKind::Natural);
        let pid = el.mvar_id(pending);
        let rid = el.mvar_id(registered);
        let did = el.mvar_id(delayed);
        let aid = el.mvar_id(assigned);
        let reference = Syntax::missing();
        el.register_hole_error(registered, &reference);
        el.register_hole_error(delayed, &reference);
        el.register_implicit_error(rid, &reference, assigned);
        let original = el.save_elab();
        el.register_hole_error(assigned, &reference);
        el.m.assign(rid, pending);
        el.m.assign(aid, delayed);
        el.m.assign_delayed(did, Vec::new(), pid);
        let errors = el.unassigned_error_infos(&[pid]);
        assert_eq!(errors.iter().map(|i| i.id).collect::<Vec<_>>(), [aid, rid, did]);
        assert!(matches!(errors[1].kind, Kind::ImplicitArg(..)));
        let hidden_id = el.mvar_id(hidden);
        assert!(el.unassigned_error_infos(&[hidden_id]).is_empty());
        el.restore_elab(&original);
        assert_eq!(el.mvar_errors.infos.len(), 3);
        assert!(el.unassigned_error_infos(&[pid]).is_empty());
    }
}
