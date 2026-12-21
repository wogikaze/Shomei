//! Lean's `wrapInstance` (`Lean.Meta.WrapInstance`): an instance found for a source type, adjusted to the expected
//! type by `inferInstanceAs` and the default `deriving` handler, so that reducing it below default transparency does
//! not unfold the source type.
use super::decl::{AuxDecl, AuxKind};
use super::{err, CompileErrors, Elab, R};
use crate::core::Core;
use crate::env::Kind;
use crate::expr::{Expr, E};
use crate::info::Red;
use crate::meta::{Ex, MKind, Transparency as T};
use crate::name::Name;

impl<C: Core> Elab<C> {
    /// `wrapInstance inst expectedType (isMeta) (exposeAux)` at `instances` transparency, its auxiliary declarations
    /// exported as `expose_aux` says.
    pub(super) fn wrap_instance(&mut self, inst: Expr, expected: Expr, is_meta: bool, expose_aux: bool) -> R<Expr> {
        let old = self.m.transparency();
        self.m.set_transparency(T::Instances);
        let r = self.wrap_go(inst, expected, false, is_meta, expose_aux);
        self.m.set_transparency(old);
        Ok(r?.expect("wrapInstance outside eta-expansion returns an instance"))
    }

    /// `wrapInstance.go`: with `is_eta`, `None` when no sub-instance was found (eta-expansion had no effect).
    fn wrap_go(&mut self, inst: Expr, expected: Expr, is_eta: bool, is_meta: bool, expose_aux: bool) -> R<Option<Expr>> {
        let Some(class) = self.m.is_class(expected)? else { return Ok(Some(inst)) };
        if self.m.is_prop(expected)? {
            if !self.m.opts().wrap_instance_definitions {
                return Ok(Some(inst));
            }
            let base = self.aux_name_base;
            return Ok(Some(self.mk_aux_theorem(expected, inst, base, true)?));
        }
        // The instance found is a dependency, recorded before `whnf` may remove it.
        if let Some(n) = self.m.st_ref().head_const(inst) {
            self.record_extra_mod_use_from_decl(n, is_meta)?;
        }
        let reuse = self.m.opts().wrap_reuse_sub_instances;
        let w = self.m.whnf(inst)?;
        let (f, args) = self.m.st().app_args(w);
        let ctor = self.m.st().const_name(f).filter(|&c| matches!(self.m.const_kind(c), Some(Kind::Ctor { .. })));
        let Some(ctor) = ctor else {
            let inst_ty = self.m.infer(inst)?;
            if self.m.is_def_eq(expected, inst_ty)? {
                return Ok(Some(inst));
            }
            if reuse && let Some(e) = self.eta_struct_expand(inst)?
                && let Some(r) = self.wrap_go(e, expected, true, is_meta, expose_aux)?
            {
                return Ok(Some(r));
            }
            if !self.m.opts().wrap_instance_definitions {
                return Ok(Some(inst));
            }
            let name = self.mk_aux_decl_name("_aux");
            let implicit = self.m.with_transparency(T::Implicit, |m| m.is_def_eq(expected, inst_ty))?;
            let red = if implicit { Red::ImplicitReducible } else { Red::Semireducible };
            let wrapped = self.mk_aux_definition(name, expected, inst, red, expose_aux)?;
            if self.marked_meta.contains(&self.decl_name) {
                self.mark_meta(name);
            }
            // `wrapInstance`'s `enableRealizationsForConst`.
            self.enable_realizations(name);
            return Ok(Some(wrapped));
        };
        let Some(Kind::Ctor { nparams, .. }) = self.m.const_kind(ctor).cloned() else { unreachable!() };
        // `forallMetaTelescope` of the constructor's type, the binder names kept for the fields' origins.
        let mut t = self.m.infer(f)?;
        let mut mvars = Vec::new();
        let mut names = Vec::new();
        loop {
            let tw = self.m.whnf(t)?;
            let E::Pi(n, _, d, b) = self.m.st().get(tw) else { break };
            let mv = self.m.new_mvar(d, MKind::Natural);
            mvars.push(mv);
            names.push(n);
            t = self.m.st().instantiate1(b, mv);
        }
        if args.len() != mvars.len() {
            return err("wrapInstance: incorrect number of arguments for constructor application");
        }
        if !self.m.is_def_eq(expected, t)? {
            return err("wrapInstance: the expected type does not unify with the conclusion of the constructor");
        }
        let mut is_eta = is_eta;
        for i in nparams as usize..args.len() {
            let mv = mvars[i];
            let E::MVar(m) = self.m.st().get(mv) else { unreachable!() };
            let arg_ty = self.m.mdecl(m).ty;
            let arg_ty = self.m.instantiate_mvars(arg_ty);
            let arg = args[i];
            if self.m.is_prop(arg_ty)? {
                let at = self.m.infer(arg)?;
                let v = if self.m.is_def_eq(arg_ty, at)? {
                    arg
                } else {
                    let base = self.aux_name_base;
                    self.mk_aux_theorem(arg_ty, arg, base, true)?
                };
                self.m.assign(m, v);
                continue;
            }
            if self.m.is_class(arg_ty)?.is_some() {
                if reuse {
                    // An existing instance of the target type, unless it is from a non-defeq diamond.
                    let saved = self.m.save();
                    match self.m.synth_instance(arg_ty) {
                        Ok(Some(new)) if self.with_exporting(expose_aux && self.exporting(), |me| me.m.with_transparency(T::Default, |m| m.is_def_eq(new, arg))).unwrap_or(false) => {
                            self.m.assign(m, new);
                            is_eta = false;
                            continue;
                        }
                        Ok(_) => self.m.restore(saved),
                        Err(ex) if ex.is_stuck() => self.m.restore(saved),
                        Err(e) => return Err(e),
                    }
                }
                if is_eta
                    && let Some(e) = self.eta_struct_expand(arg)?
                    && let Some(r) = self.wrap_go(e, arg_ty, true, is_meta, expose_aux)?
                {
                    self.m.assign(m, r);
                    is_eta = false;
                    continue;
                }
                let r = self.wrap_go(arg, arg_ty, false, is_meta, expose_aux)?.expect("an instance");
                self.m.assign(m, r);
                continue;
            }
            // A data field without any sub-instance found: eta-expansion stops here.
            if is_eta {
                return Ok(None);
            }
            if reuse {
                let (base_class, field) = self.field_origin(class, names[i])?;
                if base_class != class
                    && let Some((base_ty, _)) = self.parent_struct_type(class, base_class, expected, |_, _, ty| Ok(ty))?
                {
                    let saved = self.m.save();
                    let reused = match self.m.synth_instance(base_ty) {
                        Ok(Some(existing)) => {
                            let proj = self.mk_projection(existing, field)?;
                            if self.with_exporting(expose_aux && self.exporting(), |me| me.m.with_transparency(T::Default, |m| m.is_def_eq(proj, arg)))? { Some(proj) } else { None }
                        }
                        Ok(None) => None,
                        Err(ex) if ex.is_stuck() => None,
                        Err(e) => return Err(e),
                    };
                    match reused {
                        Some(p) => {
                            self.m.assign(m, p);
                            continue;
                        }
                        None => self.m.restore(saved),
                    }
                }
            }
            if !self.m.opts().wrap_instance_data {
                self.m.assign(m, arg);
                continue;
            }
            let at = self.m.infer(arg)?;
            let v = if self.m.is_def_eq(arg_ty, at)? {
                arg
            } else {
                let name = self.mk_aux_decl_name("_aux");
                let implicit = self.m.with_transparency(T::Implicit, |m| m.is_def_eq(arg_ty, at))?;
                let red = if implicit { Red::ImplicitReducible } else { Red::Semireducible };
                let v = self.mk_aux_definition(name, arg_ty, arg, red, expose_aux)?;
                self.set_inline(name, 0);
                if self.marked_meta.contains(&self.decl_name) {
                    self.mark_meta(name);
                }
                // `wrapInstance`'s `enableRealizationsForConst`.
                self.enable_realizations(name);
                v
            };
            self.m.assign(m, v);
        }
        let vals: Vec<Expr> = mvars.iter().map(|&v| self.m.instantiate_mvars(v)).collect();
        Ok(Some(self.m.st().apps(f, &vals)))
    }

    /// Lean's `elabPrivateDecl` (`private_decl% e`): in an exporting context, `e` elaborated and synthesized outside
    /// it as an inlined auxiliary definition `D._private_i` (`mkAuxDefinitionFor`), `meta` when the declaration is;
    /// elsewhere `e` itself.
    pub(super) fn elab_private_decl(&mut self, stx: &crate::syntax::Syntax, expected: Option<Expr>) -> R<Expr> {
        let e = stx.arg(1);
        if !(self.module_file && self.exporting()) {
            return self.elab_term(&e, expected, true, true);
        }
        let name = self.mk_aux_decl_name("_private");
        let exporting = self.replace_exporting(false);
        let r = (|| {
            let v = self.with_synthesize(|me| me.elab_term(&e, expected, true, true))?;
            let v = self.m.instantiate_mvars(v);
            let ty = self.m.infer(v)?;
            let ty = self.m.instantiate_mvars(ty);
            let v = self.mk_aux_definition(name, ty, v, Red::Semireducible, false)?;
            self.set_inline(name, 0);
            if self.marked_meta.contains(&self.decl_name) {
                self.mark_meta(name);
            }
            Ok(v)
        })();
        self.set_exporting(exporting);
        r
    }

    /// Lean's `elabUnsafe` (`unsafe t`): `t` elaborated and synthesized as the auxiliary definition `D.unsafe_i`
    /// (`mkAuxDefinitionFor`, unsafe when it mentions an unsafe constant, always inlined and compiled), and the
    /// opaque `D.unsafe_impl_i` of its type implemented by it (`setImplementedBy`), applied to what it closes over.
    pub(super) fn elab_unsafe(&mut self, stx: &crate::syntax::Syntax, expected: Option<Expr>) -> R<Expr> {
        let t = self.with_synthesize(|me| me.elab_term(&stx.arg(1), expected, true, true))?;
        let t = self.m.instantiate_mvars(t);
        if self.m.st_ref().has_mvar(t) {
            return err("unsafe: the term has unassigned metavariables");
        }
        let name = self.mk_aux_decl_name("unsafe");
        let ty = self.m.infer(t)?;
        let ty = self.m.instantiate_mvars(ty);
        let c = self.mk_value_type_closure(ty, t, false)?;
        // `mkDefinitionValInferringUnsafe`.
        let unsafe_ = self.mentions_unsafe(c.ty) || self.mentions_unsafe(c.value);
        let kind = AuxKind::Def(self.regular_hints(c.value));
        let exported = self.aux_export(name, kind);
        self.add_aux_decl(AuxDecl { name, lparams: c.level_params.clone(), ty: c.ty, value: c.value, kind, exported, unsafe_, partial: false, check_limit: None, kernel_replacement: None, all: crate::env::Block::Alone }, None, None)?;
        self.fork_on_add(kind, false);
        let impl_name = self.mk_aux_decl_name("unsafe_impl");
        if self.marked_meta.contains(&self.decl_name) {
            self.mark_meta(name);
            self.mark_meta(impl_name);
        }
        // `setInlineAttribute unsafeFn .alwaysInline`, `compileDecls #[unsafeFn]`.
        self.set_inline(name, 4);
        self.compile_later(&[name]);
        if self.m.opts().elab_async {
            self.aux_name_idx += 1;
        }
        // `mkOfNonempty`: `Classical.ofNonempty` of the type.
        let u = self.m.get_level(c.ty)?;
        let nonempty = self.m.n("Nonempty");
        let cls = self.m.st().cnst(nonempty, &[u]);
        let cls = self.m.st().app(cls, c.ty);
        let inst = self.m.synth_instance(cls)?.ok_or_else(|| crate::meta::Ex::error("unsafe: failed to synthesize Nonempty"))?;
        let of_nonempty = self.m.n("Classical.ofNonempty");
        let f = self.m.st().cnst(of_nonempty, &[u]);
        let value = self.m.st().apps(f, &[c.ty, inst]);
        let impl_kind = AuxKind::Opaque;
        let exported = self.aux_export(impl_name, impl_kind);
        self.add_aux_decl(AuxDecl { name: impl_name, lparams: c.level_params.clone(), ty: c.ty, value, kind: impl_kind, exported, unsafe_: false, partial: false, check_limit: None, kernel_replacement: None, all: crate::env::Block::Alone }, None, None)?;
        self.fork_on_add(impl_kind, false);
        self.set_implemented_by(impl_name, name);
        let f = self.m.st().cnst(impl_name, &c.level_args);
        Ok(self.m.st().apps(f, &c.expr_args))
    }

    /// Whether `e` mentions an unsafe constant (`Environment.hasUnsafe`).
    pub(super) fn mentions_unsafe(&self, e: Expr) -> bool {
        let mut seen = rustc_hash::FxHashSet::default();
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            match self.m.st_ref().get(e) {
                E::Const(c, _) => {
                    if self.m.find(c).is_some_and(|k| k.unsafe_) {
                        return true;
                    }
                }
                E::App(f, a) => stack.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::Proj(_, _, y) | E::MData(_, y) => stack.push(y),
                _ => {}
            }
        }
        false
    }

    /// Lean's `mkAuxDefinition name type value (compile := false)` with the reducibility status `red`: the closure as
    /// a definition of regular hints, applied to what it closes over; exported unless `expose` is false
    /// (`withoutExporting`).
    fn mk_aux_definition(&mut self, name: Name, ty: Expr, value: Expr, red: Red, expose: bool) -> R<Expr> {
        let errors = if self.scope.noncomputable || self.term_decl_noncomputable()? {
            CompileErrors::Ignore
        } else {
            CompileErrors::Report
        };
        let c = self.mk_value_type_closure(ty, value, false)?;
        let kind = AuxKind::Def(self.regular_hints(c.value));
        let exporting = self.exporting();
        self.set_exporting(self.exporting() && expose);
        let exported = self.aux_export(name, kind);
        self.add_aux_decl(AuxDecl { name, lparams: c.level_params.clone(), ty: c.ty, value: c.value, kind, exported, unsafe_: false, partial: false, check_limit: None, kernel_replacement: None, all: crate::env::Block::Alone }, None, Some(red))?;
        self.fork_on_add(kind, true);
        self.queue_compile(vec![name], errors);
        self.set_exporting(exporting);
        let f = self.m.st().cnst(name, &c.level_args);
        Ok(self.m.st().apps(f, &c.expr_args))
    }

    /// Lean's `etaStructExpand?`: `e` of a non-recursive structure type (not a proposition), as the constructor
    /// applied to its projections; `None` when `e` is a constructor application already.
    fn eta_struct_expand(&mut self, e: Expr) -> R<Option<Expr>> {
        if self.m.is_constructor_app(e).is_some() {
            return Ok(None);
        }
        let t = self.m.infer(e)?;
        let t = self.m.whnf(t)?;
        let t = self.m.instantiate_mvars(t);
        let (h, targs) = self.m.st().app_args(t);
        let E::Const(ind, us) = self.m.st().get(h) else { return Ok(None) };
        let Some(si) = self.m.info().structures.get(&ind).map(|s| s.to_owned()) else { return Ok(None) };
        let Some(Kind::Induct { ctors, is_rec: false, .. }) = self.m.const_kind(ind).cloned() else { return Ok(None) };
        if self.m.is_prop(t)? {
            return Ok(None);
        }
        let Some(&ctor) = ctors.first() else { return Ok(None) };
        let Some(Kind::Ctor { nparams, nfields, .. }) = self.m.const_kind(ctor).cloned() else { return Ok(None) };
        let params = &targs[..nparams as usize];
        let c = self.m.st().cnst_l(ctor, us);
        let mut r = self.m.st().apps(c, params);
        for i in 0..nfields {
            let proj = match si.fields.get(i as usize) {
                Some(fi) => {
                    let pf = self.m.st().cnst_l(fi.proj_fn, us);
                    let pf = self.m.st().apps(pf, params);
                    self.m.st().app(pf, e)
                }
                None => self.m.st().proj(ind, i, e),
            };
            r = self.m.st().app(r, proj);
        }
        Ok(Some(r))
    }

    /// Lean's `getFieldOrigin`: the structure among `s` and its ancestors that declares `field`, and the field.
    fn field_origin(&mut self, s: Name, field: Name) -> R<(Name, Name)> {
        let Some(si) = self.m.info().structures.get(&s).map(|s| s.to_owned()) else { return err("getFieldOrigin: not a structure") };
        for p in &si.parents {
            if self.find_field(p.struct_name, field).is_some() {
                return self.field_origin(p.struct_name, field);
            }
        }
        if si.field(field).is_none() {
            return err(format!("no such field {} in {}", self.m.st_ref().names.display(field), self.m.st_ref().names.display(s)));
        }
        Ok((s, field))
    }

    /// `WrapInstance.getParentStructType?`: the type of ancestor `parent` of an instance of `ty` (structure `s`),
    /// through the projections of `getPathToBaseStructure?`. A structure instance can resolve a dependency on
    /// `self` using its inferred fields. Return `None` if the parent type still depends on the instance.
    pub(super) fn parent_struct_type(&mut self, s: Name, parent: Name, ty: Expr,
        normalize: impl FnOnce(&mut Self, Expr, Expr) -> R<Expr>) -> R<Option<(Expr, Option<Name>)>> {
        let Some(path) = self.path_to_base_pub(parent, s) else { return Ok(None) };
        let lctx = self.m.lctx();
        let self_n = self.m.n("self");
        let x = self.m.push_local(self_n, ty, None, crate::expr::BI::Default, false);
        let xid = self.m.fvar_id(x);
        let r = (|| {
            let mut e = x;
            for &proj in &path {
                let t = self.m.infer(e)?;
                let t = self.m.whnf(t)?;
                let (h, params) = self.m.st().app_args(t);
                let E::Const(_, us) = self.m.st().get(h) else { return Ok(None) };
                let f = self.m.st().cnst_l(proj, us);
                let f = self.m.st().apps(f, &params);
                e = self.m.st().app(f, e);
            }
            let pt = self.m.infer(e)?;
            let pt = self.m.whnf(pt)?;
            let pt = normalize(self, x, pt)?;
            Ok((!self.m.st().contains_fvar(pt, xid)).then(|| (pt, path.last().copied())))
        })();
        self.m.set_lctx(lctx);
        r
    }

    /// Lean's `mkProjection`: field `field` of `s`, through subobject parents when it is not `s`'s own.
    pub(super) fn mk_projection(&mut self, s: Expr, field: Name) -> R<Expr> {
        let t = self.m.infer(s)?;
        let t = self.m.whnf(t)?;
        let (head, params) = self.m.st_ref().app_args(t);
        let structure = match self.m.st_ref().get(head) {
            E::Const(sn, us) => self.m.info().structures.get(&sn).map(|info| (info, us)),
            _ => None,
        };
        let projection_error = |el: &mut Self, reason: String| {
            use crate::meta::msg_data::MsgData;
            let parts = vec![
                MsgData::Text(format!("AppBuilder for `mkProjection`, {reason}")),
                MsgData::Indent(s), MsgData::Text("\nhas type".into()), MsgData::Indent(t),
            ];
            Ex::error(el.message_from_parts(parts))
        };
        let Some((info, us)) = structure else {
            return Err(projection_error(self, "structure expected".into()));
        };
        if let Some(projection) = info.field(field).map(|f| f.proj_fn) {
            let f = self.m.st().cnst_l(projection, us);
            let f = self.m.st().apps(f, &params);
            return Ok(self.m.st().app(f, s));
        }
        // getStructureFields follows constructor order. The field metadata table follows name order.
        let mut subobjects: smallvec::SmallVec<[(usize, Name); 4]> = info.fields_iter()
            .filter(|f| f.subobject.is_some())
            .filter_map(|f| info.field_index(f.name).map(|i| (i, f.proj_fn)))
            .collect();
        subobjects.sort_unstable_by_key(|&(i, _)| i);
        for (_, proj) in subobjects {
            let f = self.m.st().cnst_l(proj, us);
            let f = self.m.st().apps(f, &params);
            let parent = self.m.st().app(f, s);
            let saved = self.m.save();
            match self.mk_projection(parent, field) {
                Ok(r) => return Ok(r),
                Err(_) => self.m.restore(saved),
            }
        }
        let reason = format!("invalid field name '{}' for", self.m.st_ref().names.display(field));
        Err(projection_error(self, reason))
    }
}
