//! `mutual … end` of definitions (Lean's `elabMutualDef` over several views): the headers elaborated in turn under
//! the section variables, every function a local under its short name (`withFunLocalDecls`), the bodies elaborated
//! against their headers, then the functions' locals replaced by their constants applied to the section variables
//! the block uses (`MutualClosure`), and the block's pre-definitions added together (`addPreDefinitions`).
use super::decl::{DeclKind, Elaborated, Var};
use super::predef::{ComputeKind, Modifiers, PreDef, TerminationHints};
use super::{Elab, Postpone};
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::level::Level;
use crate::meta::{R, err};
use crate::name::Name;
use crate::syntax::Syntax;

/// A definition of the block (Lean's `DefView`) with what its elaboration needs.
pub(super) struct MutualView {
    pub name: Name,
    pub private: bool,
    /// An `example` (`mkDefViewOfExample`), elaborated as a definition.
    pub example: bool,
    pub kind: DeclKind,
    short: Name,
    decl: Syntax,
    sig: Syntax,
    decl_id: Syntax,
    val: Syntax,
    unsafe_: bool,
    modifiers: Modifiers,
    termination: TerminationHints,
}

impl<C: Core> Elab<C> {
    /// Lean's `expandMutualElement`: expand non-declaration commands in place, splicing command
    /// sequences back into the block. The block's declaration namespace expansion handles declarations.
    pub(super) fn expand_mutual_element(&mut self, block: &Syntax) -> R<Option<Syntax>> {
        let members = block.arg(1);
        let mut elements = Vec::with_capacity(members.nargs());
        let mut changed = false;
        for member in members.args() {
            let expansion = if member.kind() == self.k.declaration {
                None
            } else {
                self.with_ref(member, |el| el.lean_meta_expand_macro(member).transpose())?
            };
            if let Some(expansion) = expansion {
                changed = true;
                let expanded = if expansion.kind() == self.k.null { expansion.args().to_vec() } else { vec![expansion] };
                elements.extend(expanded.iter().map(|e| self.with_decl_id_node(e)));
            } else {
                elements.push(member.clone());
            }
        }
        Ok(changed.then(|| block.set_arg(1, Syntax::node(self.k.null, elements))))
    }

    /// A declaration whose `declId` is a bare identifier (as a quotation `$id` puts it, which `expandDeclId` accepts)
    /// with the identifier in a `declId` node.
    pub(super) fn with_decl_id_node(&mut self, c: &Syntax) -> Syntax {
        let d = c.arg(1);
        let kinds = [self.k.definition, self.k.theorem, self.k.abbrev, self.k.opaque, self.k.axiom, self.k.inductive,
            self.k.class_inductive, self.k.coinductive, self.k.structure];
        let instance = d.kind() == self.k.instance;
        let id = if instance { d.arg(3).arg(0) } else { d.arg(1) };
        if c.kind() != self.k.declaration || !(instance || kinds.contains(&d.kind())) || !id.is_ident() {
            return c.clone();
        }
        let decl_id = self.m.st().names.of("Lean.Parser.Command.declId");
        let id = Syntax::node(decl_id, vec![id, Syntax::node(self.k.null, vec![])]);
        let d = if instance { d.set_arg(3, d.arg(3).set_arg(0, id)) } else { d.set_arg(1, id) };
        c.set_arg(1, d)
    }

    /// Lean's `getDeclName?`: the `declId` naming the declaration command `cmd` (an instance's optional one) and its
    /// identifier; none for the other declarations and a nameless instance.
    fn decl_name_id(&self, cmd: &Syntax) -> Option<(Syntax, Syntax)> {
        let named = [self.k.abbrev, self.k.definition, self.k.theorem, self.k.opaque, self.k.axiom, self.k.inductive, self.k.class_inductive, self.k.structure];
        let decl = cmd.arg(1);
        if cmd.kind() != self.k.declaration {
            return None;
        }
        let id = if decl.kind() == self.k.instance {
            decl.arg(3).arg(0)
        } else if named.contains(&decl.kind()) {
            decl.arg(1)
        } else {
            return None;
        };
        let ident = if id.ident_name().is_some() { id.clone() } else { id.arg(0) };
        ident.ident_name().is_some().then_some((id, ident))
    }

    /// Lean's `setDeclName`: the declaration command `cmd`, with its `declId` `id` named `name`.
    fn set_decl_name(&self, cmd: &Syntax, id: &Syntax, name: Name) -> Syntax {
        let decl = cmd.arg(1);
        let mut new_ident = Syntax::ident(name);
        new_ident.1 = id.head_info().unwrap_or(crate::syntax::Info::None);
        let id = if id.ident_name().is_some() { new_ident } else { id.set_arg(0, new_ident) };
        let decl = if decl.kind() == self.k.instance { decl.set_arg(3, decl.arg(3).set_arg(0, id)) } else { decl.set_arg(1, id) };
        cmd.set_arg(1, decl)
    }

    /// The namespace prefix `expandDeclNamespace?` strips from a declaration's name.
    pub(super) fn decl_namespace(&self, name: Name) -> Option<Name> {
        let names = &self.m.st_ref().names;
        let base = names.erase_macro_scopes(name);
        let ns = names.prefix(base);
        (!ns.is_anon() && names.root(base) != self.m.k().root_prefix && names.last_str(base).is_some()).then_some(ns)
    }

    /// Lean's `expandDeclNamespace?`: the declaration command `cmd` named `A.b` as the namespace `A` and `cmd` named
    /// `b`, its macro scopes kept; none for a declaration without a name or named by one component, and for a
    /// `_root_` name, whose namespace `ensureValidNamespace` checks.
    pub(super) fn expand_decl_namespace(&mut self, cmd: &Syntax) -> R<Option<(Name, Syntax)>> {
        let Some((id, ident)) = self.decl_name_id(cmd) else { return Ok(None) };
        let name = ident.ident_name().expect("a declaration name");
        let root = self.m.k().root_prefix;
        if let Some(rest) = self.m.st().names.strip_prefix(root, name) {
            self.ensure_valid_namespace(rest)?;
            return Ok(None);
        }
        let Some(ns) = self.decl_namespace(name) else { return Ok(None) };
        let (base, scopes) = self.split_macro_scopes(name);
        let short = self.m.st().names.strip_prefix(ns, base).expect("the name's namespace");
        let short = self.review(short, scopes);
        Ok(Some((ns, self.set_decl_name(cmd, &id, short))))
    }

    /// Lean's `expandMutualNamespace`: move a common declaration-name prefix to an enclosing
    /// namespace. Each member keeps the rest of its name and its own macro scopes.
    pub(super) fn expand_mutual_namespace(&mut self, block: &Syntax) -> R<Option<(Name, Syntax)>> {
        let mut common = None;
        for cmd in block.arg(1).args() {
            let Some((ns, _)) = self.expand_decl_namespace(cmd)? else { return Ok(None) };
            let names = &self.m.st_ref().names;
            let mut shared = common.unwrap_or(ns);
            while !names.is_prefix_of(shared, ns) {
                shared = names.prefix(shared);
            }
            common = Some(shared);
        }
        let Some(prefix) = common.filter(|n| !n.is_anon()) else { return Ok(None) };
        let mut commands = Vec::with_capacity(block.arg(1).nargs());
        for cmd in block.arg(1).args() {
            let (id, ident) = self.decl_name_id(cmd).expect("a named declaration");
            let (base, scopes) = self.split_macro_scopes(ident.ident_name().expect("a declaration name"));
            let short = self.m.st().names.strip_prefix(prefix, base).expect("common namespace prefix");
            let short = self.review(short, scopes);
            commands.push(self.set_decl_name(cmd, &id, short));
        }
        Ok(Some((prefix, block.set_arg(1, Syntax::node(self.k.null, commands)))))
    }

    /// The view of the declaration command `c` of a `mutual` block, named `name`.
    pub(super) fn mutual_view(&mut self, c: &Syntax, name: Name, private: bool, example: bool) -> R<MutualView> {
        let mods = c.arg(0);
        let d = c.arg(1);
        let k = d.kind();
        let kind = if k == self.k.theorem {
            DeclKind::Theorem
        } else if k == self.k.definition {
            DeclKind::Def
        } else if k == self.k.abbrev {
            DeclKind::Abbrev
        } else if k == self.k.instance {
            DeclKind::Instance
        } else {
            return err(format!("mutual: declaration not supported: {}", self.m.st_ref().names.display(k)));
        };
        // `instance attrKind prio? declId? sig val`.
        let (decl_id, sig, val) = if kind == DeclKind::Instance { (d.arg(3).arg(0), d.arg(4), d.arg(5)) } else { (d.arg(1), d.arg(2), d.arg(3)) };
        let id = decl_id.arg(0).ident_name().unwrap_or(Name::ANON);
        let short = self.short_decl_name(&decl_id, id, mods.arg(3).has_atom("protected"))?;
        let header_ref = self.header_ref(&d);
        self.check_not_section_var(&header_ref, short)?;
        let mut attrs = self.elab_attr_instances(mods.arg(1).arg(0).arg(1).args())?;
        self.mark_defeq_syntax(&val, &mut attrs);
        let termination = self.termination_hints(&val)?;
        let modifiers = Modifiers {
            compute_kind: self.decl_compute_kind(&mods, kind),
            unsafe_: mods.arg(5).nargs() > 0,
            partial: mods.has_atom("partial"),
            nonrec: mods.has_atom("nonrec"),
            attrs,
            doc: (mods.arg(0).nargs() > 0).then(|| mods.arg(0).arg(0)),
        };
        Ok(MutualView { name, private, example, kind, short, decl: d, sig, decl_id, val, unsafe_: modifiers.unsafe_, modifiers, termination })
    }

    /// Lean's `elabMutualDef` on the views of a `mutual` block: the block's definitions, the first returned and the
    /// others added as auxiliary declarations in the order `addPreDefinitions` adds them.
    pub(super) fn elab_mutual_defs(&mut self, views: &mut [MutualView], vars: &[Var]) -> R<Elaborated> {
        self.decl_short = Name::ANON;
        std::sync::Arc::make_mut(&mut self.aux_rec_decls).clear();
        self.section_fvars.clear();
        self.decl_doc_lctx = None;
        self.let_recs_to_lift.clear();
        self.target_height = None;
        let user_univs = self.scope.univs.clone();
        self.m.set_reducibility_scope(self.scope.red_scope.shared());
        // Lean's `elabMutualDef` tags a `meta` or `noncomputable` definition before elaborating it.
        for v in views.iter() {
            self.mark_compute_kind(v.name, v.modifiers.compute_kind);
        }
        let private_exports = (self.m.opts().private_in_public && views.iter().any(|v| v.kind == DeclKind::Theorem))
            .then(|| self.scope.options.clone());
        let r = self.elab_mutual_defs_core(views, vars, user_univs);
        if let Some(options) = private_exports {
            self.scope.options = options;
            self.m.opts_mut().private_in_public = true;
        }
        for v in views.iter() {
            if v.kind == DeclKind::Abbrev {
                self.set_inline(v.name, 0);
            }
        }
        r
    }

    fn elab_mutual_defs_core(&mut self, views: &mut [MutualView], vars: &[Var], scope_univs: Vec<Name>) -> R<Elaborated> {
        self.level_names = scope_univs;
        self.with_section_vars(vars, |me, var_fvars| me.elab_mutual_with_section_vars(views, vars, var_fvars))
    }

    fn elab_mutual_with_section_vars(&mut self, views: &mut [MutualView], vars: &[Var], var_fvars: Vec<Expr>) -> R<Elaborated> {
        self.section_fvars = vars.iter().map(|v| v.uid).zip(var_fvars[var_fvars.len() - vars.len()..].iter().copied()).collect();
        self.decl_doc_lctx = Some((self.m.lctx(), self.reset_generation));
        let var_ids: Vec<u32> = var_fvars.iter().map(|&x| self.m.fvar_id(x)).collect();
        // Headers (`elabHeaders`), each under its own name generator and from the scope's universe names, its binders'
        // locals gone after; every header must end with the same universe names (`checkLevelNames`).
        let mut headers: Vec<(Expr, usize)> = Vec::new();
        let mut header_levels: Vec<Vec<Name>> = Vec::new();
        // Each header's binders, which its parameters' info nodes are recorded at (`binderIds`).
        let mut binder_ids: Vec<Vec<Syntax>> = Vec::new();
        let mut infer_types = Vec::with_capacity(views.len());
        let scope_univs = self.level_names.clone();
        self.scope_level_names = scope_univs.clone();
        let mut first: Option<super::decl::HeaderCheck> = None;
        // Each view's header and body as an example's or a definition's (`DefView.kind`).
        let block_example = self.in_example;
        // `elabHeaders`' `withAutoBoundImplicitForbiddenPred`: no header binds a name of the block implicitly.
        let shorts: Vec<Name> = views.iter().map(|v| v.short).collect();
        for v in views.iter() {
            self.in_example = v.example;
            self.level_names = scope_univs.clone();
            self.add_decl_univs(&v.decl_id)?;
            let saved = self.m.lctx();
            let binders: Vec<Syntax> = v.sig.arg(0).args().to_vec();
            let ty_spec = v.sig.arg(1);
            let ty_stx = if ty_spec.kind() == self.k.type_spec {
                Some(ty_spec.arg(1))
            } else if ty_spec.nargs() > 0 {
                Some(ty_spec.arg(0).arg(1))
            } else {
                None
            };
            infer_types.push(ty_stx.is_none());
            let header_ref = self.header_ref(&v.decl);
            let (((ids, bfvars), ty), autos) = self.with_public_def_view(|me| {
                me.with_reuse_context(&header_ref, |me| me.with_deprecation_attrs(&v.modifiers.attrs, |me| me.with_aux_name_base(v.name, |me| me.with_auto_bound_forbidding(&shorts, |me| me.elab_binders_ex_then(&binders, |me, xs| {
                    let (ids, bfvars): (Vec<Syntax>, Vec<Expr>) = xs.into_iter().unzip();
                    let ty = me.elab_def_header_type(ty_stx.as_ref(), &v.val)?;
                    me.register_def_type_error(ty, &v.decl, ty_stx.as_ref(), v.kind);
                    me.synthesize(Postpone::No)?;
                    Ok(((ids, bfvars), ty))
                })))))
            })?;
            binder_ids.push(ids);
            let mut ty = ty;
            let bfvars = self.add_auto_bound_inferring_names(autos, bfvars, std::slice::from_mut(&mut ty))?;
            let header = self.m.mk_forall(&bfvars, ty)?;
            let header = self.m.instantiate_mvars(header);
            if ty_stx.is_some() {
                self.log_header_errors(header, views.iter().all(|v| v.kind == DeclKind::Theorem), views.len() == 1 && v.kind == DeclKind::Opaque, &binders)?;
            }
            let checked = super::decl::HeaderCheck::new(v.kind, &v.modifiers, self.level_names.clone(), v.example);
            self.check_def_header(&header_ref, &checked, first.as_ref())?;
            first.get_or_insert(checked);
            header_levels.push(self.level_names.clone());
            headers.push((header, bfvars.len()));
            self.m.set_lctx(saved);
        }
        for (i, (header, _)) in headers.iter_mut().enumerate() {
            self.level_names = header_levels[i].clone();
            if views[i].kind == DeclKind::Theorem || self.m.is_prop(*header)? {
                *header = self.level_mvar_to_param(*header, true);
                header_levels[i] = self.level_names.clone();
            }
            *header = self.m.instantiate_mvars(*header);
        }
        self.in_example = block_example;
        for (v, &(header, _)) in views.iter().zip(&headers) {
            self.instance_header_reducibility(v.kind, v.name, header, &v.modifiers.attrs)?;
        }
        // Lean's `allUserLevelNames`: the headers' universe names.
        let user_univs = header_levels.into_iter().next().unwrap_or(scope_univs);
        self.level_names = user_univs.clone();
        // `withFunLocalDecls`: every function a local under its short name, for the calls between them.
        let saved = self.m.lctx();
        let mut fun_locals = Vec::new();
        for (v, &(header, _)) in views.iter().zip(&headers) {
            let t = self.m.instantiate_mvars(header);
            fun_locals.push(self.push_fun_local(v.short, v.name, t));
        }
        let funs_lctx = self.m.lctx();
        // The bodies (`elabFunValues`), each against its header with the parameters introduced again from it.
        // Lean's `finishElab`: the bodies and the additions run outside the exporting context unless some
        // definition of the block is exposed (an `abbrev`, `@[expose]`, or a definition in an `@[expose] section`,
        // an explicit `meta def` only in a `meta section`).
        let mut exposed = false;
        for (view, &(header, _)) in views.iter_mut().zip(&headers) {
            exposed |= self.take_decl_exposure(view.kind, header, &mut view.modifiers)?;
        }
        self.set_exporting(self.exporting() && exposed);
        if views.iter().any(|v| v.kind == DeclKind::Theorem) {
            self.disable_private_decl_exports();
        }
        // `elabFunValues`; a failure is logged and every value is a `sorry` of its header (`elabMutualDef`).
        let elaborated = (|| {
            let me = &mut *self;
            let mut values = Vec::new();
            let mut theorem_vars = Vec::new();
            for (i, (v, &(header, nb))) in views.iter().zip(&headers).enumerate() {
                me.in_example = v.example;
                me.m.set_lctx(funs_lctx);
                me.decl_name = v.name;
                me.decl_short = v.short;
                let included = if me.restrict_theorem_section_vars(v.kind) {
                    let used = me.header_sec_vars(&var_ids, header)?;
                    let erase: Vec<_> = var_ids.iter().copied().filter(|id| !used.contains(id)).collect();
                    let ctx = me.m.ctx_erase(funs_lctx, &erase);
                    me.m.set_lctx(ctx);
                    Some(used)
                } else { None };
                let original_lctx = me.m.lctx();
                let clean = me.m.cleanup_lctx_types(original_lctx, crate::meta::Ctx(0));
                me.m.set_lctx(clean);
                let t = me.m.instantiate_mvars(header);
                let mut xs = Vec::with_capacity(nb);
                let mut rest = if clean == original_lctx { t } else { me.m.fvars_in_context(clean, t) };
                for _ in 0..nb {
                    let E::Pi(x, bi, d, b) = me.m.st_ref().get(rest) else { unreachable!("the header has a binder per parameter") };
                    let d = me.m.st().instantiate_rev(d, &xs);
                    let d = me.cleanup_annotations(d);
                    xs.push(me.m.push_local(x, d, None, bi, false));
                    rest = b;
                }
                // The parameters' info nodes again, for their new variables, after the auto-bound ones.
                for (id, &x) in binder_ids[i].iter().zip(&xs[nb - binder_ids[i].len()..]) {
                    me.add_local_var_info(id, x);
                }
                let ty = me.m.st().instantiate_rev(rest, &xs);
                let (kind, val, unsafe_) = (v.kind, v.val.clone(), v.unsafe_);
                let body = me.with_reuse_context(&val, |me| me.with_deprecation_attrs(&v.modifiers.attrs, |me| me.with_aux_name_base(v.name, |me| me.with_fresh_aux_names(Vec::new(), |me| {
                    me.with_parts_of(v.name, &val, kind == super::decl::DeclKind::Theorem, |me| me.elab_fun_value(kind, &val, unsafe_, header, ty))
                }))))?;
                let value = me.m.mk_lambda(&xs, body)?;
                if infer_types[i] {
                    me.check_inferred_def_type(&v.decl_id, ty)?;
                }
                let value = me.m.instantiate_mvars(value);
                let value = if clean == original_lctx {
                    value
                } else {
                    me.m.set_lctx(original_lctx);
                    me.m.fvars_in_context(original_lctx, value)
                };
                if let Some(used) = &included {
                    me.warn_unused_section_vars(&v.decl, v.name, header, value, &var_ids, used)?;
                }
                values.push(value);
                theorem_vars.push(included);
            }
            Ok((values, theorem_vars))
        })();
        self.in_example = block_example;
        let (mut values, theorem_vars) = match elaborated {
            Ok(r) => r,
            Err(ex) => {
                self.m.set_lctx(funs_lctx);
                self.log_fun_values_failure(ex)?;
                let mut values = Vec::new();
                let mut theorem_vars = Vec::new();
                for (v, &(header, _)) in views.iter().zip(&headers) {
                    let header = self.m.instantiate_mvars(header);
                    values.push(self.with_ref(&v.decl_id, |me| me.mk_labeled_sorry(header, true, true))?);
                    theorem_vars.push(if self.restrict_theorem_section_vars(v.kind) { Some(self.header_sec_vars(&var_ids, header)?) } else { None });
                }
                (values, theorem_vars)
            }
        };
        self.m.set_lctx(funs_lctx);
        // Lean's `fillHolesFromWhereFinally` for each definition in the mutual block.
        for (v, value) in views.iter().zip(values.iter_mut()) {
            *value = self.fill_holes_from_where_finally(v.name, *value, &v.val)?;
        }
        // `let rec`s and `where` declarations: `MutualClosure.main` on all the block's definitions.
        if !self.let_recs_to_lift.is_empty() {
            let mut mains = Vec::new();
            for (i, v) in views.iter().enumerate() {
                let mut termination = v.termination.clone();
                termination.extra_params = {
                    let (mut n, mut e) = (0, values[i]);
                    while let E::Lam(_, _, _, b) = self.m.st_ref().get(e) {
                        n += 1;
                        e = b;
                    }
                    n - headers[i].1
                };
                mains.push(super::let_rec::MainDef {
                    ref_: self.pre_def_ref(&v.decl),
                    declaration: v.decl.clone(),
                    name: v.name,
                    kind: v.kind,
                    example: v.example,
                    header: headers[i].0,
                    value: values[i],
                    fun_local: Some(fun_locals[i]),
                    var_ids: var_ids.clone(),
                    used: theorem_vars[i].clone(),
                    user_univs: user_univs.clone(),
                    modifiers: v.modifiers.clone(),
                    termination,
                });
            }
            self.decl_name = views[0].name;
            let r = self.let_rec_closure(mains);
            self.m.set_lctx(saved);
            return r;
        }
        // `MutualClosure`: the section variables the block uses; each function's local is its constant applied to
        // them.
        let mut es = Vec::new();
        for (&(h, _), &v) in headers.iter().zip(&values) {
            let h = self.m.instantiate_mvars(h);
            es.extend([h, v]);
        }
        let mut used = self.used_vars(&var_ids, &es);
        used.extend(theorem_vars.into_iter().flatten().flatten());
        let section_vars: Vec<u32> = var_ids.iter().copied().filter(|x| used.contains(x)).collect();
        let args: Vec<Expr> = section_vars.iter().map(|&x| self.m.st().fvar(x)).collect();
        let mut preds = Vec::new();
        for (i, v) in views.iter().enumerate() {
            let mut value = self.m.instantiate_mvars(values[i]);
            for (j, w) in views.iter().enumerate() {
                let c = self.m.st().cnst(w.name, &[]);
                let c = self.m.st().apps(c, &args);
                value = self.replace_fvar(value, fun_locals[j], c);
            }
            let header = self.m.instantiate_mvars(headers[i].0);
            self.m.set_lctx(saved);
            let ty = self.m.mk_binding(false, &section_vars, header, false)?;
            self.check_theorem_type(v.kind, v.name, ty, &v.decl)?;
            let value = self.m.mk_binding(true, &section_vars, value, false)?;
            self.m.set_lctx(funs_lctx);
            let mut termination = v.termination.clone();
            termination.extra_params = {
                let (mut n, mut e) = (0, values[i]);
                while let E::Lam(_, _, _, b) = self.m.st_ref().get(e) {
                    n += 1;
                    e = b;
                }
                n - headers[i].1
            };
            preds.push(PreDef {
                ref_: self.pre_def_ref(&v.decl),
                kind: v.kind,
                example: v.example,
                lparams: Vec::new(),
                modifiers: v.modifiers.clone(),
                name: v.name,
                binders: Syntax::missing(),
                num_section_vars: section_vars.len(),
                ty,
                value,
                termination,
            });
        }
        self.m.set_lctx(saved);
        // `levelMVarToParamTypesPreDecls` and `fixLevelParams`: the level parameters of all the definitions.
        for p in preds.iter_mut() {
            p.ty = self.level_mvar_to_param(p.ty, false);
        }
        for p in preds.iter_mut() {
            p.ty = self.m.instantiate_mvars(p.ty);
            p.value = self.m.instantiate_mvars(p.value);
        }
        let all: Vec<Expr> = preds.iter().flat_map(|p| [p.ty, p.value]).collect();
        let scope_univs = self.scope_level_names.clone();
        let lparams = self.sort_level_params(&scope_univs, &user_univs, &all)?;
        let us: Vec<Level> = lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let names: Vec<Name> = preds.iter().map(|p| p.name).collect();
        for p in preds.iter_mut() {
            for e in [&mut p.ty, &mut p.value] {
                *e = self.m.st().replace(*e, &mut |st, x, _| match st.get(x) {
                    E::Const(c, _) if names.contains(&c) => Some(st.cnst(c, &us)),
                    _ => None,
                });
            }
            p.lparams = lparams.clone();
        }
        self.decl_name = views[0].name;
        self.add_pre_definitions(preds)
    }
}
