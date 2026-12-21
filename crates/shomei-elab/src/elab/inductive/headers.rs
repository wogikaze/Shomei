//! Elaboration and compatibility checking of the headers of a mutual inductive block.
use super::{Ctors, IndView};
use crate::core::Core;
use crate::elab::{Elab, Postpone};
use crate::expr::{BI, E, Expr};
use crate::level::Level;
use crate::meta::{R, err};
use crate::name::Name;

pub(super) struct Header {
    pub ty: Expr,
    pub params: Vec<Expr>,
    pub nindices: u32,
    level_names: Vec<Name>,
}

impl<C: Core> Elab<C> {
    pub(super) fn inductive_headers(&mut self, views: &[IndView]) -> R<Vec<Header>> {
        let ctx = self.m.lctx();
        let mut headers = Vec::with_capacity(views.len());
        for view in views {
            let header = self.with_deprecation_context(view.deprecated, |me| me.with_ref(&view.d, |me| me.inductive_header(view)));
            self.m.set_lctx(ctx);
            headers.push(header?);
        }
        let first = &headers[0];
        if headers.len() > 1 {
            let head = &views[0];
            if let Some(view) = views.iter().find(|v| v.unsafe_ != head.unsafe_) {
                let safety = |unsafe_| if unsafe_ { "unsafe" } else { "safe" };
                return self.with_ref(&view.d, |me| err(format!("Invalid mutually inductive types: `{}` is {}, but `{}` is {}\n\nNote: Safe and unsafe inductive declarations cannot both occur in the same `mutual` block",
                    me.m.st_ref().names.display(view.name), safety(view.unsafe_), me.m.st_ref().names.display(head.name), safety(head.unsafe_))));
            }
            if let Some(view) = views.iter().find(|v| v.d.kind() == self.k.class_inductive || matches!(v.ctors, Ctors::Structure { class: true, .. })) {
                return self.with_ref(&view.d, |_| err("Invalid mutually inductive type: Mutually inductive classes are not supported"));
            }
            for (view, h) in views.iter().zip(&headers) {
                if h.params.len() != first.params.len() {
                    return self.with_ref(&view.d, |me| err(format!("Invalid mutually inductive types: `{}` has {} parameter(s), but the preceding type `{}` has {}\n\nNote: All inductive types declared in the same `mutual` block must have the same parameters",
                        me.m.st_ref().names.display(view.short), h.params.len(), me.m.st_ref().names.display(views[0].short), first.params.len())));
                }
            }
            for (view, h) in views.iter().zip(&headers).skip(1) {
                let result = self.with_ref(&view.d, |me| me.check_inductive_header(h.ty, first.ty, first.params.len()));
                self.m.set_lctx(ctx);
                result?;
            }
        }
        self.synthesize(Postpone::No)?;
        for (view, h) in views.iter().zip(&headers).skip(1) {
            if h.level_names != first.level_names {
                return self.inductive_level_name_mismatch(view.name, &h.level_names, views[0].name, &first.level_names);
            }
        }
        Ok(headers)
    }

    pub(super) fn inductive_level_name_mismatch<T>(&self, name: Name, levels: &[Name], first: Name, first_levels: &[Name]) -> R<T> {
        let names = &self.m.st_ref().names;
        let list = |ns: &[Name]| ns.iter().rev().map(|&n| format!("`{}`", names.display(n))).collect::<Vec<_>>().join(", ");
        err(format!("Universe parameter mismatch in mutually inductive types: `{}` has universe parameters\n  {}\nbut the preceding declaration `{}` has\n  {}\n\nNote: All inductive declarations in the same `mutual` block must have the same universe level parameters",
            names.display(name), list(levels), names.display(first), list(first_levels)))
    }

    /// The view's resulting type (`InductiveView.type?`).
    pub(super) fn view_type_syntax(&self, view: &IndView) -> Option<crate::syntax::Syntax> {
        let spec = view.d.arg(2).arg(1);
        if spec.kind() == self.k.type_spec {
            Some(spec.arg(1))
        } else if spec.nargs() != 0 {
            Some(spec.arg(0).arg(1))
        } else if let super::Ctors::Structure { view, .. } = view.ctors {
            view.legacy_result.clone()
        } else {
            None
        }
    }

    fn inductive_header(&mut self, view: &IndView) -> R<Header> {
        let sig = view.d.arg(2);
        let binders = sig.arg(0);
        let type_stx = self.view_type_syntax(view);
        let ((ps, mut ty), autos) = self.with_auto_bound(|me| me.elab_binders_then(binders.args(), |me, ps| {
            let ctx = me.m.lctx();
            let (mut ty, indices) = me.with_auto_bound(|me| {
                let ty = if let Some(t) = &type_stx {
                    me.elab_type(t)?
                } else {
                    // `view.type?.getDM `(Sort _)`: the elaboration of `Sort _`, one term step.
                    me.fresh_macro_scope();
                    let level = me.m.new_lmvar();
                    me.m.st().sort(level)
                };
                me.synthesize(Postpone::No)?;
                Ok(me.m.instantiate_mvars(ty))
            })?;
            let indices = me.add_auto_bound(indices, Vec::new(), std::slice::from_mut(&mut ty))?;
            let ty = me.m.mk_forall(&indices, ty)?;
            me.m.set_lctx(ctx);
            Ok((ps, ty))
        }))?;
        let params = self.add_auto_bound(autos, ps, std::slice::from_mut(&mut ty))?;
        let reference = type_stx.as_ref().unwrap_or(&view.d);
        let (nindices, _) = self.with_ref(reference, |me| match view.ctors {
            Ctors::Inductive(_) => me.inductive_header_sort(ty),
            Ctors::Structure { .. } => {
                let body = me.whnf_d(ty)?;
                let E::Sort(u) = me.m.st_ref().get(body) else {
                    return err("Invalid resulting type: Expected a sort\n\nHint: Examples of valid sorts include `Type _`, `Sort _`, and `Prop`");
                };
                Ok((0, u))
            }
        })?;
        let ty = self.m.mk_forall(&params, ty)?;
        Ok(Header { ty, params, nindices, level_names: self.level_names.clone() })
    }

    pub(super) fn inductive_header_sort(&mut self, t: Expr) -> R<(u32, Level)> {
        // Most declarations have a syntactic telescope ending in a sort.
        let mut body = t;
        let mut count = 0;
        while let E::Pi(_, _, _, b) = self.m.st_ref().get(body) {
            count += 1;
            body = b;
        }
        if let E::Sort(u) = self.m.st_ref().get(body) {
            return Ok((count, u));
        }
        let ctx = self.m.lctx();
        let r = self.m.with_transparency(crate::meta::Transparency::Default, |m| m.forall_telescope_reducing(t))
            .and_then(|(indices, body)| Ok((indices, self.whnf_d(body)?)));
        self.m.set_lctx(ctx);
        let (indices, body) = r?;
        let E::Sort(u) = self.m.st_ref().get(body) else {
            return err("Invalid resulting type: Expected a sort or an indexed family of sorts\n\nHint: Examples of valid sorts include `Type _`, `Sort _`, and `Prop`");
        };
        Ok((indices.len() as u32, u))
    }

    /// `forallTelescopeCompatible` opens both headers using the current member's domains.
    /// These locals live only during checking. Constructors open the first member's header.
    fn check_inductive_header(&mut self, mut ty: Expr, mut first: Expr, nparams: usize) -> R<()> {
        for _ in 0..nparams {
            let t = self.m.whnf(ty)?;
            let f = self.m.whnf(first)?;
            let (E::Pi(n, bi, d, b), E::Pi(n0, bi0, d0, b0)) = (self.m.st_ref().get(t), self.m.st_ref().get(f)) else {
                return err("Invalid mutually inductive types: Internal error: Mismatched number of parameters when checking type compatibility");
            };
            let names = &self.m.st_ref().names;
            let display = |n| {
                let clean = names.display(names.erase_macro_scopes(n));
                if names.has_macro_scopes(n) { format!("{clean}✝") } else { clean }
            };
            if bi != bi0 {
                return err(format!("Invalid mutually inductive types: Binder annotations for parameter `{}` must match", display(n)));
            }
            if n != n0 && !(bi == BI::Inst && names.has_macro_scopes(n) && names.has_macro_scopes(n0)) {
                return err(format!("Invalid mutually inductive types: Parameter names `{}` and `{}` differ but were expected to match", display(n), display(n0)));
            }
            if !self.m.is_def_eq(d, d0)? {
                return self.throw_msg(crate::md!["Invalid mutually inductive types: Parameter `", crate::meta::msg_data::MsgData::Syntax(crate::syntax::Syntax::ident(n)), "` ", crate::meta::msg_data::MsgData::HasTypeButIsExpected(d, d0)]);
            }
            let x = self.m.push_local(n, d, None, bi, false);
            ty = self.m.st().instantiate1(b, x);
            first = self.m.st().instantiate1(b0, x);
        }
        let (_, u) = self.inductive_header_sort(ty)?;
        let (_, first_body) = self.m.forall_telescope_reducing(first)?;
        let body = self.m.st().sort(u);
        if !self.m.is_def_eq(first_body, body)? {
            return self.throw_msg(crate::md![
                "Invalid mutually inductive types: The resulting type of this declaration", crate::meta::msg_data::MsgData::Indent(body),
                "\ndiffers from a preceding one", crate::meta::msg_data::MsgData::Indent(first_body),
                crate::meta::msg_data::MsgData::note("All inductive types declared in the same `mutual` block must belong to the same type universe"),
            ]);
        }
        Ok(())
    }
}
