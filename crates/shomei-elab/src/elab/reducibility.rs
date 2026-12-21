//! The validation in `Lean.ReducibilityAttrs`, shared by reducibility attributes.
use super::{Elab, instances::AttrKind};
use crate::core::Core;
use crate::info::Red;
use crate::meta::{R, msg_data::MsgData};
use crate::name::Name;

impl<C: Core> Elab<C> {
    pub(super) fn with_unary_reducibility<T>(&mut self, from_unary: bool, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        if !from_unary {
            return f(self);
        }
        let options = self.scope.options.clone();
        self.scope.options.push(("allowUnsafeReducibility".into(), "true".into()));
        let result = f(self);
        self.scope.options = options;
        result
    }

    pub(super) fn validate_reducibility_attr(&mut self, decl: Name, status: Red, kind: AttrKind, attr: &str) -> R<()> {
        if self.scope_option("allowUnsafeReducibility").as_deref() == Some("true") {
            return Ok(());
        }
        self.with_exporting(false, |me| me.validate_reducibility_change(decl, status, kind, attr))
    }

    fn validate_reducibility_change(&mut self, decl: Name, status: Red, kind: AttrKind, attr: &str) -> R<()> {
        let name = MsgData::ConstName(decl);
        let note = MsgData::note("Use `set_option allowUnsafeReducibility true` to override reducibility status validation");
        if !self.m.find(decl).is_some_and(|c| matches!(c.kind, crate::env::Kind::Def { .. })) {
            return self.throw_msg(crate::md!["failed to set reducibility status, `", name, "` is not a definition", note]);
        }
        let old = self.m.info().red(decl);
        match kind {
            AttrKind::Scoped => return self.throw_msg(crate::md![
                "failed to set reducibility status for `", name, "`, the `scoped` modifier is not recommended for this kind of attribute", note]),
            AttrKind::Global if self.m.module_of(decl).is_some() => return self.throw_msg(crate::md![
                "failed to set reducibility status, `", name, "` has not been defined in this file, consider using the `local` modifier", note]),
            _ => {}
        }
        if kind == AttrKind::Global && status == Red::Semireducible {
            let suffix = if old == Red::Semireducible { " because it already is `[semireducible]`" } else { "" };
            return self.throw_msg(crate::md!["failed to set `[semireducible]` for `", name, "`", suffix, note]);
        }
        if kind == AttrKind::Local && status == Red::Reducible {
            return self.throw_msg(crate::md![
                "failed to set `[local reducible]` for `", name,
                "`, recall that `[reducible]` affects the term indexing data structures used by `simp` and type class resolution", note]);
        }

        let allowed = match status {
            Red::Reducible | Red::InstanceReducible => old == Red::Semireducible,
            Red::ImplicitReducible => matches!(old, Red::Semireducible | Red::InstanceReducible),
            Red::Irreducible => matches!(old, Red::Semireducible | Red::ImplicitReducible | Red::InstanceReducible),
            Red::Semireducible => old == Red::Irreducible,
        };
        if allowed {
            return Ok(());
        }

        let previous = match old {
            Red::Reducible => "`[reducible]`",
            Red::Semireducible => "`[semireducible]`",
            Red::Irreducible => "`[irreducible]`",
            Red::ImplicitReducible => "`[implicit_reducible]`",
            Red::InstanceReducible => "`[instance_reducible]`",
        };
        let wanted = match status {
            Red::Reducible | Red::InstanceReducible => "`[semireducible]`",
            Red::ImplicitReducible if kind == AttrKind::Local => "`[semireducible]` or `[instance_reducible]`",
            Red::ImplicitReducible => "`[semireducible]` nor `[instance_reducible]`",
            Red::Irreducible => "`[semireducible]`, `[implicit_reducible]` nor `[instance_reducible]`",
            Red::Semireducible => "`[irreducible]`",
        };
        if kind == AttrKind::Local {
            self.throw_msg(crate::md![format!("failed to set `[local {attr}]`, `"), name, "` is currently ", previous, ", ", wanted, " expected", note])
        } else {
            self.throw_msg(crate::md![format!("failed to set `[{attr}]`, `"), name, "` is not currently ", wanted, ", but ", previous, note])
        }
    }
}
