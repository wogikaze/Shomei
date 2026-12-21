//! Lean's computed fields (`Lean.Elab.ComputedFields`): the computed fields of an inductive type, recursive functions
//! whose values its constructors store, simulated with `implemented_by`. For each type `I` with computed fields `fs`,
//! the type `I._impl` whose non-scalar constructors also take the fields' values, `I.casesOn._override`, each
//! constructor's `_override` (computing the fields when it builds a value) and each field's `_override` (reading the
//! stored value), all unsafe and opaque, implement `I.casesOn`, the constructors and the fields.
use super::Elab;
use crate::core::Core;
use crate::env::{Const, Hints, Block, Kind};
use crate::expr::{BI, E, Expr};
use crate::level::Level;
use crate::meta::msg_data::MsgData;
use crate::meta::{R, err};
use crate::name::Name;
use rustc_hash::FxHashMap;

/// `ComputedFields.Context`: the type, its universe levels as parameters, its parameters and indices and a value `val`
/// of it as locals, and its computed fields with a local for each field's value.
struct Ctx {
    name: Name,
    lparam_names: Vec<Name>,
    lparams: Vec<Level>,
    ty: Expr,
    nparams: u32,
    ctors: Vec<Name>,
    unsafe_: bool,
    params: Vec<Expr>,
    indices: Vec<Expr>,
    val: Expr,
    comp_fields: Vec<Name>,
    comp_field_vars: Vec<Expr>,
}

impl<C: Core> Elab<C> {
    /// Lean's `setComputedFields`: for each inductive type of `blocks` (a mutual block's types), with the names of its
    /// computed fields, the definitions implementing them, then their compilation (`compileDecls` of the `casesOn`
    /// overrides, then of the constructors' and the fields' overrides). The types and the fields' definitions are in
    /// the environment, the fields tagged `@[computed_field]`.
    pub fn lean_computed_fields(&mut self, blocks: &[(Name, Vec<Name>)], inlines: &FxHashMap<Name, u8>) -> R<()> {
        for (ind, fields) in blocks {
            self.mk_computed_field_overrides(*ind, fields, inlines)?;
        }
        let cases: Vec<Name> = blocks.iter().map(|&(ind, _)| self.suffixed(ind, &["casesOn", "_override"])).collect();
        self.compile_later(&cases);
        let mut to_compile = Vec::new();
        for (ind, fields) in blocks {
            for ctor in self.ctors_of(*ind)? {
                to_compile.push(self.suffixed(ctor, &["_override"]));
            }
            for &f in fields {
                if !self.extern_decls.contains(&f) {
                    to_compile.push(self.suffixed(f, &["_override"]));
                }
            }
        }
        self.compile_later(&to_compile);
        Ok(())
    }

    fn suffixed(&mut self, n: Name, parts: &[&str]) -> Name {
        parts.iter().fold(n, |n, p| self.m.st().names.str(n, p))
    }

    fn ctors_of(&self, ind: Name) -> R<Vec<Name>> {
        match self.m.env_get(ind).map(|c| &c.kind) {
            Some(Kind::Induct { ctors, .. }) => Ok(ctors.clone()),
            _ => err(format!("'{}' is not an inductive type", self.m.st_ref().names.display(ind))),
        }
    }

    /// Lean's `mkComputedFieldOverrides`.
    fn mk_computed_field_overrides(&mut self, ind: Name, comp_fields: &[Name], inlines: &FxHashMap<Name, u8>) -> R<()> {
        let Some(c) = self.m.env_get(ind).cloned() else {
            return err(format!("unknown constant '{}'", self.m.st_ref().names.display(ind)));
        };
        let Kind::Induct { nparams, ctors, .. } = c.kind.clone() else {
            return err(format!("'{}' is not an inductive type", self.m.st_ref().names.display(ind)));
        };
        if ctors.len() < 2 {
            return err("computed fields require at least two constructors");
        }
        let lctx = self.m.lctx();
        let r = (|| {
            let lparams: Vec<Level> = c.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let (params_indices, _) = self.telescope_locals(c.ty);
            let i = self.m.st().cnst(ind, &lparams);
            let i = self.m.st().apps(i, &params_indices);
            let x = self.m.n("x");
            let val = self.m.push_local(x, i, None, BI::Default, false);
            let params = params_indices[..nparams as usize].to_vec();
            let indices = params_indices[nparams as usize..].to_vec();
            let mut comp_field_vars = Vec::new();
            for &f in comp_fields {
                let mut args = params_indices.clone();
                args.push(val);
                let app = self.mk_app_m_of(f, &args)?;
                let ty = self.m.infer(app)?;
                let short = self.m.st_ref().names.last_str(f).map(str::to_string).unwrap_or_default();
                let short = self.m.st().names.str(Name::ANON, &short);
                comp_field_vars.push(self.m.push_local(short, ty, None, BI::Default, false));
            }
            let cx = Ctx {
                name: ind, lparam_names: c.lparams.clone(), lparams, ty: c.ty, nparams, ctors, unsafe_: c.unsafe_,
                params, indices, val, comp_fields: comp_fields.to_vec(), comp_field_vars,
            };
            self.validate_computed_fields(&cx)?;
            let ty = self.mk_impl_type(&cx)?;
            self.compile_later(&[ty]);
            self.override_cases_on(&cx)?;
            self.override_constructors(&cx)?;
            self.override_computed_fields(&cx, inlines)
        })();
        self.m.set_lctx(lctx);
        r
    }

    fn uses_fvar(&mut self, e: Expr, x: Expr) -> bool {
        let st = self.m.st_ref();
        let mut todo = vec![e];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(y) = todo.pop() {
            if y == x {
                return true;
            }
            if !seen.insert(y) {
                continue;
            }
            match st.get(y) {
                E::App(f, a) => todo.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([t, b]),
                E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
                E::Proj(_, _, z) | E::MData(_, z) => todo.push(z),
                _ => {}
            }
        }
        false
    }

    /// Lean's `validateComputedFields`: a field's type depends neither on the value nor on the indices.
    fn validate_computed_fields(&mut self, cx: &Ctx) -> R<()> {
        for &cf in &cx.comp_field_vars {
            let ty = self.m.infer(cf)?;
            if self.uses_fvar(ty, cx.val) {
                return self.throw_msg(crate::md!["computed field ", cf, "'s type must not depend on value", crate::meta::msg_data::MsgData::Indent(ty)]);
            }
            if cx.indices.iter().any(|&i| self.uses_fvar(ty, i)) {
                return self.throw_msg(crate::md!["computed field ", cf, "'s type must not depend on indices", crate::meta::msg_data::MsgData::Indent(ty)]);
            }
        }
        Ok(())
    }

    /// Lean's `isScalarField`: a constructor without fields.
    fn is_scalar_ctor(&self, ctor: Name) -> bool {
        matches!(self.m.env_get(ctor).map(|c| &c.kind), Some(Kind::Ctor { nfields: 0, .. }))
    }

    /// The type of constructor `ctor` at the type's parameters, as locals for its fields, and its result type.
    fn ctor_fields(&mut self, cx: &Ctx, ctor: Name) -> R<(Vec<Expr>, Expr)> {
        let k = self.m.st().cnst(ctor, &cx.lparams);
        let k = self.m.st().apps(k, &cx.params);
        let t = self.m.infer(k)?;
        Ok(self.telescope_locals(t))
    }

    /// Lean's `mkImplType`: `I._impl`, whose constructors `C._impl` also take the computed fields' values unless
    /// scalar, declared by the kernel.
    fn mk_impl_type(&mut self, cx: &Ctx) -> R<Name> {
        let name = self.suffixed(cx.name, &["_impl"]);
        let mut ctor_consts = Vec::new();
        let mut ctors = Vec::new();
        for (cidx, &ctor) in cx.ctors.iter().enumerate() {
            let lctx = self.m.lctx();
            let (fields, ret) = self.ctor_fields(cx, ctor)?;
            let (_, ret_args) = self.m.st().app_args(ret);
            let head = self.m.st().cnst(name, &cx.lparams);
            let ret = self.m.st().apps(head, &ret_args);
            let mut xs = cx.params.clone();
            if !self.is_scalar_ctor(ctor) {
                xs.extend(&cx.comp_field_vars);
            }
            let nfields = (xs.len() - cx.params.len() + fields.len()) as u32;
            xs.extend(&fields);
            let ty = self.m.mk_forall(&xs, ret);
            self.m.set_lctx(lctx);
            let ctor_name = self.suffixed(ctor, &["_impl"]);
            ctor_consts.push(Const {
                name: ctor_name,
                lparams: cx.lparam_names.clone(),
                ty: ty?,
                kind: Kind::Ctor { induct: name, cidx: cidx as u32, nparams: cx.nparams, nfields },
                unsafe_: cx.unsafe_,
            });
            ctors.push(ctor_name);
        }
        let nindices = cx.indices.len() as u32;
        let mut block = vec![Const {
            name,
            lparams: cx.lparam_names.clone(),
            ty: cx.ty,
            kind: Kind::Induct { nparams: cx.nparams, nindices, all: vec![name], ctors, is_rec: false, reflexive: false, nnested: 0 },
            unsafe_: cx.unsafe_,
        }];
        block.extend(ctor_consts);
        for k in &block {
            self.register_name_prefixes(k.name)?;
        }
        let rec = self.suffixed(name, &["rec"]);
        self.register_name_prefixes(rec)?;
        self.declare_inductive(&block, crate::env::NestedRecursors::Elaborator).map_err(crate::meta::Ex::error)?;
        let mut names: Vec<Name> = block.iter().map(|c| c.name).collect();
        names.push(rec);
        for n in names {
            let added = self.m.env_get(n).cloned().expect("a constant declare_inductive added");
            self.effects.consts.push(added);
        }
        Ok(name)
    }

    /// Lean's `mkUnsafeCastTo expected e`.
    fn mk_unsafe_cast_to(&mut self, expected: Expr, e: Expr) -> R<Expr> {
        let cast = self.m.n("unsafeCast");
        self.mk_app_opt_m(cast, &[None, Some(expected), Some(e)])
    }

    /// Lean's `whnfHeadPred e pred` with `pred` "`x` occurs".
    fn whnf_head_occurs(&mut self, mut e: Expr, x: Expr) -> R<Expr> {
        loop {
            e = self.m.whnf_core(e)?;
            if !self.uses_fvar_or_term(e, x) {
                return Ok(e);
            }
            match self.m.unfold_definition(e)? {
                Some(e2) => e = e2,
                None => return Ok(e),
            }
        }
    }

    /// `x.occurs e`: the term `x` is a subterm of `e`.
    fn uses_fvar_or_term(&mut self, e: Expr, x: Expr) -> bool {
        self.uses_fvar(e, x)
    }

    /// Lean's `getComputedFieldValue`: computed field `cf` of the constructor application `ctor_term`, unfolded (a
    /// definition by well-founded recursion through its equation info's value) until `ctor_term` is gone.
    fn computed_field_value(&mut self, cx: &Ctx, cf: Name, ctor_term: Expr) -> R<Expr> {
        let ctor = match self.m.st_ref().get(self.m.st_ref().app_fn(ctor_term)) {
            E::Const(k, _) => k,
            _ => unreachable!("a constructor application"),
        };
        let mut args = vec![None; cx.params.len() + cx.indices.len()];
        args.push(Some(ctor_term));
        let v = self.mk_app_opt_m(cf, &args)?;
        let wf = self.m.wf_info(cf).map(|w| (w.value, w.lparams.clone()));
        let v = match wf {
            Some((value, lps)) => {
                let (f, vargs) = self.m.st().app_args(v);
                let E::Const(_, us) = self.m.st_ref().get(f) else { unreachable!("a constant application") };
                let us: Vec<Level> = self.m.st_ref().lv.list_get(us).to_vec();
                let value = self.m.st().instantiate_lparams(value, &lps, &us);
                self.m.st().apps(value, &vargs)
            }
            None => match self.m.unfold_definition(v)? {
                Some(v) => v,
                None => return err(format!("failed to unfold '{}'", self.m.st_ref().names.display(cf))),
            },
        };
        let v = self.whnf_head_occurs(v, ctor_term)?;
        if !self.uses_fvar_or_term(v, ctor_term) {
            return Ok(v);
        }
        err(format!("computed field {} does not reduce for constructor {}", self.m.st_ref().names.display(cf), self.m.st_ref().names.display(ctor)))
    }

    /// `withoutExporting`.
    fn without_exporting<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let exporting = self.exporting();
        self.set_exporting(false);
        let r = f(self);
        self.set_exporting(exporting);
        r
    }

    /// An unsafe opaque definition, as `addDecl` adds it.
    fn add_unsafe_def(&mut self, cx: &Ctx, name: Name, ty: Expr, value: Expr) -> R<()> {
        let c = Const { name, lparams: cx.lparam_names.clone(), ty, kind: Kind::Def { value, hints: Hints::Opaque, all: Block::Alone, partial: false }, unsafe_: true };
        self.add_derived(c, crate::modules::Exported::AsIs, &[])
    }

    /// Lean's `overrideCasesOn`: `I._impl.casesOn`, and `I.casesOn._override` (inline) implementing `I.casesOn` by
    /// casting to `I._impl` and dropping the stored values.
    fn override_cases_on(&mut self, cx: &Ctx) -> R<()> {
        let impl_name = self.suffixed(cx.name, &["_impl"]);
        let cases_name = self.suffixed(cx.name, &["casesOn"]);
        let Some(cases_on) = self.m.env_get(cases_name).cloned() else {
            return err(format!("unknown constant '{}'", self.m.st_ref().names.display(cases_name)));
        };
        self.add_cases_on(impl_name, crate::modules::Exported::AsIs)?;
        let impl_cases = self.suffixed(impl_name, &["casesOn"]);
        let ni = cx.indices.len();
        let lctx = self.m.lctx();
        let value = (|| {
            let t = self.instantiate_forall(cases_on.ty, &cx.params)?;
            let (xs, const_motive) = self.telescope_locals(t);
            let indices = xs[1..=ni].to_vec();
            let major = xs[ni + 1];
            let minors = xs[ni + 2..].to_vec();
            let impl_ty = self.m.st().cnst(impl_name, &cx.lparams);
            let mut pi = cx.params.clone();
            pi.extend(&indices);
            let major_impl_ty = self.m.st().apps(impl_ty, &pi);
            let a = self.m.n("a");
            let inner = self.m.lctx();
            let major_impl = self.m.push_local(a, major_impl_ty, None, BI::Default, false);
            let motive_ty = self.m.infer(const_motive)?;
            let m = self.m.n("m");
            let m = self.m.push_local(m, motive_ty, Some(const_motive), BI::Default, false);
            let mut ys = vec![m];
            ys.extend(&indices);
            ys.push(major_impl);
            let motive = self.m.mk_lambda(&ys, m)?;
            self.m.set_lctx(inner);
            let cast_major = self.mk_unsafe_cast_to(major_impl_ty, major)?;
            let mut args = cx.params.clone();
            args.push(motive);
            args.extend(&indices);
            args.push(cast_major);
            for (k, &minor) in minors.iter().enumerate() {
                let ctor = cx.ctors[k];
                let here = self.m.lctx();
                let mt = self.m.infer(minor)?;
                let (margs, _) = self.telescope_locals(mt);
                let body = self.m.st().apps(minor, &margs);
                let body = self.mk_unsafe_cast_to(const_motive, body)?;
                let mut bs = if self.is_scalar_ctor(ctor) { Vec::new() } else { cx.comp_field_vars.clone() };
                bs.extend(&margs);
                let lam = self.m.mk_lambda(&bs, body)?;
                self.m.set_lctx(here);
                args.push(lam);
            }
            let us: Vec<Level> = cases_on.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let head = self.m.st().cnst(impl_cases, &us);
            let body = self.m.st().apps(head, &args);
            let mut all = cx.params.clone();
            all.extend(&xs);
            self.m.mk_lambda(&all, body)
        })();
        self.m.set_lctx(lctx);
        let value = value?;
        let name = self.suffixed(cases_name, &["_override"]);
        let c = Const { name, lparams: cases_on.lparams.clone(), ty: cases_on.ty, kind: Kind::Def { value, hints: Hints::Opaque, all: Block::Alone, partial: false }, unsafe_: true };
        self.add_derived(c, crate::modules::Exported::AsIs, &[])?;
        self.set_inline(name, 0);
        self.set_implemented_by(cases_name, name);
        Ok(())
    }

    /// Lean's `overrideConstructors`: each constructor's `_override`, building the `_impl` value with the computed
    /// fields' values.
    fn override_constructors(&mut self, cx: &Ctx) -> R<()> {
        for &ctor in &cx.ctors.clone() {
            let lctx = self.m.lctx();
            let r = (|| {
                let (fields, ret) = self.ctor_fields(cx, ctor)?;
                let k = self.m.st().cnst(ctor, &cx.lparams);
                let mut pf = cx.params.clone();
                pf.extend(&fields);
                let ctor_term = self.m.st().apps(k, &pf);
                let vals = if self.is_scalar_ctor(ctor) {
                    Vec::new()
                } else {
                    self.without_exporting(|me| cx.comp_fields.iter().map(|&f| me.computed_field_value(cx, f, ctor_term)).collect::<R<Vec<_>>>())?
                };
                let impl_ctor = self.suffixed(ctor, &["_impl"]);
                let ik = self.m.st().cnst(impl_ctor, &cx.lparams);
                let mut iargs = cx.params.clone();
                iargs.extend(&vals);
                iargs.extend(&fields);
                let built = self.m.st().apps(ik, &iargs);
                let body = self.mk_unsafe_cast_to(ret, built)?;
                let value = self.m.mk_lambda(&pf, body)?;
                let ty = self.m.infer(k)?;
                Ok::<_, crate::meta::Ex>((ty, value))
            })();
            self.m.set_lctx(lctx);
            let (ty, value) = r?;
            let name = self.suffixed(ctor, &["_override"]);
            self.add_unsafe_def(cx, name, ty, value)?;
            self.set_implemented_by(ctor, name);
            if self.is_scalar_ctor(ctor) {
                self.set_inline(name, 0);
            }
        }
        Ok(())
    }

    /// Lean's `overrideComputedFields`: each field's `_override`, reading the stored value of a non-scalar
    /// constructor and computing it for a scalar one; an `extern` field is compiled instead.
    fn override_computed_fields(&mut self, cx: &Ctx, inlines: &FxHashMap<Name, u8>) -> R<()> {
        let impl_name = self.suffixed(cx.name, &["_impl"]);
        let impl_cases = self.suffixed(impl_name, &["casesOn"]);
        let lctx = self.m.lctx();
        let r = (|| {
            let impl_ty = self.m.st().cnst(impl_name, &cx.lparams);
            let mut pi = cx.params.clone();
            pi.extend(&cx.indices);
            let x_ty = self.m.st().apps(impl_ty, &pi);
            let x = self.m.n("x");
            let x_impl = self.m.push_local(x, x_ty, None, BI::Default, false);
            for (k, &cfn) in cx.comp_fields.iter().enumerate() {
                let cf = cx.comp_field_vars[k];
                if self.extern_decls.contains(&cfn) {
                    self.compile_later(&[cfn]);
                    continue;
                }
                let cases = self.without_exporting(|me| {
                    let mut out = Vec::new();
                    for &ctor in &cx.ctors {
                        let here = me.m.lctx();
                        let r = (|| {
                            let (fields, _) = me.ctor_fields(cx, ctor)?;
                            if me.is_scalar_ctor(ctor) {
                                let k = me.m.st().cnst(ctor, &cx.lparams);
                                let mut pf = cx.params.clone();
                                pf.extend(&fields);
                                let t = me.m.st().apps(k, &pf);
                                let v = me.computed_field_value(cx, cfn, t)?;
                                me.m.mk_lambda(&fields, v)
                            } else {
                                let mut bs = cx.comp_field_vars.clone();
                                bs.extend(&fields);
                                me.m.mk_lambda(&bs, cf)
                            }
                        })();
                        me.m.set_lctx(here);
                        out.push(r?);
                    }
                    Ok(out)
                })?;
                let cf_ty = self.m.infer(cf)?;
                let mut ix = cx.indices.clone();
                ix.push(x_impl);
                let motive = self.m.mk_lambda(&ix, cf_ty)?;
                let cast = self.mk_unsafe_cast_to(x_ty, cx.val)?;
                let mut args: Vec<Option<Expr>> = cx.params.iter().map(|&p| Some(p)).collect();
                args.push(Some(motive));
                args.extend(cx.indices.iter().map(|&i| Some(i)));
                args.push(Some(cast));
                args.extend(cases.into_iter().map(Some));
                let body = self.mk_app_opt_m(impl_cases, &args)?;
                let mut piv = pi.clone();
                piv.push(cx.val);
                let ty = self.m.mk_forall(&piv, cf_ty)?;
                let value = self.m.mk_lambda(&piv, body)?;
                let name = self.suffixed(cfn, &["_override"]);
                self.add_unsafe_def(cx, name, ty, value)?;
                // Include native attributes queued for this command as well as the caller's Lean attributes.
                let inline = self.inline_marks.iter().rev().find(|&&(n, _, attr)| n == cfn && attr)
                    .map(|&(_, k, _)| k).or_else(|| inlines.get(&cfn).copied());
                if let Some(kind) = inline {
                    self.set_inline(name, kind);
                }
                self.set_implemented_by(cfn, name);
            }
            Ok(())
        })();
        self.m.set_lctx(lctx);
        r
    }
}
