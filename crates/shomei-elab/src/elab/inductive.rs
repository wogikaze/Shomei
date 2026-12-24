//! Lean's `inductive` and `structure` commands (`Lean.Elab.Inductive`, `Lean.Elab.Structure`, over
//! `Lean.Elab.MutualInductive`) for one inductive type: the header and the constructors elaborated under the
//! section variables, the parameters and the type as a local (`withInductiveLocalDecls`), the resulting universe
//! inferred (`inferResultingUniverse`), and the block's constants, the type's and its constructors', for the
//! kernel to declare. A structure's constructor is its fields'.
mod headers;
mod constructors;
mod universes;
mod views;

use super::lean_meta::traces::Part as TracePart;
use super::decl::Var;
use super::{Elab, Postpone};
use crate::core::Core;
use crate::env::{Const, Block, Kind};
use crate::expr::{BI, E, Expr};
use crate::level::Level;
use crate::meta::{Ex, MKind, R, err};
use crate::meta::msg_data::MsgData;
use crate::name::Name;
use crate::syntax::Syntax;

/// An inductive declaration and its recursive local name (`shortDeclName`).
pub(super) struct IndView<'a> {
    pub d: Syntax,
    pub ctors: Ctors<'a>,
    pub name: Name,
    pub user_name: Name,
    pub short: Name,
    pub unsafe_: bool,
    pub deprecated: bool,
}

/// Where a block's constructors come from.
#[derive(Clone, Copy)]
pub(super) enum Ctors<'a> {
    /// An `inductive` command's `ctor` nodes.
    Inductive(&'a Syntax),
    /// A `structure` command's constructor and fields (its optional `where` part), its `extends` clause, and
    /// whether it declares a class.
    Structure { view: &'a std::sync::Arc<StructureView>, class: bool },
}

pub(super) struct StructureView {
    name: Name,
    pub reference: Syntax,
    pub(super) ctor: Name,
    /// The constructor's `CtorView.ref`: its name, or the structure's name when it has none.
    ctor_ref: Syntax,
    parents: Vec<StructureParentView>,
    legacy_result: Option<Syntax>,
    pub(super) fields: Vec<StructureFieldView>,
}

struct StructureParentView {
    reference: Syntax,
    projection: Syntax,
    names: Option<(Name, Name)>,
    ty: Syntax,
}

pub(super) struct StructureFieldView {
    pub id: Syntax,
    pub name: Name,
    pub decl: Name,
    pub binders: Syntax,
    pub doc: Syntax,
    bi: BI,
    private: bool,
    protected: bool,
    ty: Option<Syntax>,
    default: Option<FieldDefaultSyntax>,
}

#[derive(Clone)]
enum FieldDefaultSyntax {
    Value(Syntax),
    Tactic(Syntax),
}

/// A default is elaborated after the full field telescope has been opened.
struct DefaultSite<'a> {
    field: &'a StructureFieldView,
    local: Expr,
    /// Fields stored in the constructor use their declaration telescope; embedded fields elaborate the override syntax.
    constructor_binders: Option<usize>,
}

/// The open constructor field telescope and its updates to the shared header parameters.
struct Constructor {
    name: Name,
    ty: Expr,
    binders: Vec<(usize, BI)>,
    /// The constructor's syntax (`CtorView.ref`), the declaration's for a structure's.
    reference: Syntax,
}

/// An inherited structure and its constructor-valued local.
struct Ancestor {
    s: Name,
    local: Option<Expr>,
}

#[derive(Clone, Copy)]
enum ProjectionParents<'a> {
    Constructors(&'a [Name]),
    FieldTelescope(&'a [Ancestor]),
}

struct OpenParent {
    field: Name,
    structure: Name,
    local: Expr,
    reference: Syntax,
    named: bool,
}

/// A direct parent and, when its fields share storage, its type and value abstracted over the constructor fields.
#[derive(Clone)]
pub(super) struct StructureParent {
    pub field: Name,
    pub structure: Name,
    pub copied: Option<[Expr; 2]>,
    pub reference: Syntax,
    pub named: bool,
}

/// A selected value default in declaration field order. Its value remains open until
/// constraint synthesis and universe inference finish for the entire mutual block.
pub(super) struct FieldDefault {
    pub field: Name,
    pub value: Expr,
    pub inherited: bool,
}

struct StructureField {
    name: Name,
    ty: Expr,
    reference: Syntax,
}

/// A stored field supplies both its constructor projection and the structure extension entry.
pub(super) struct ConstructorField {
    local: Expr,
    pub name: Name,
    pub projection: Name,
    pub reference: Syntax,
    pub binder_info: BI,
    pub subobject: Option<Name>,
    protected: bool,
    param_overrides: Vec<(usize, BI)>,
}

/// A structure member's state through constructor elaboration, prefinalization and finalization.
pub(super) struct StructureState {
    pub view: std::sync::Arc<StructureView>,
    pub(super) class: bool,
    field_context: crate::meta::Ctx,
    fields: Vec<StructureField>,
    pub(super) constructor_fields: Vec<ConstructorField>,
    parent_types: Vec<Expr>,
    pub(super) parents: Vec<StructureParent>,
    ordinary_fields: Vec<Expr>,
    parent_locals: rustc_hash::FxHashSet<u32>,
    ancestors: Vec<Ancestor>,
    pub(super) defaults: Vec<FieldDefault>,
    /// Tactic defaults for all constructor fields after resolving overrides and inheritance.
    resolved_tactics: rustc_hash::FxHashMap<Name, Name>,
    /// The auto-param tactics of the structure being elaborated, by field: their `S.x._autoParam` constants.
    pub(super) auto_params: Vec<(Name, Name)>,
}

/// Shared telescope and inductive-local substitution used to close structure auxiliaries.
pub(super) struct StructureParameters {
    parameters: Vec<u32>,
    inductives: Vec<u32>,
    constants: Vec<Expr>,
}

pub(super) struct InductiveBlock {
    pub structure_parameters: StructureParameters,
    pub constants: Vec<Const>,
    pub structures: Vec<(Name, StructureState)>,
    pub section_lctx: crate::meta::Ctx,
}

pub(super) struct ResolutionOrder {
    pub names: Vec<Name>,
    /// Each relaxed choice and the heads whose constraints it broke, in Lean name order.
    pub conflicts: Vec<(Name, Vec<Name>)>,
}

enum InheritedDefault {
    Value(Expr),
    Tactic(Name),
}

struct StructureFields {
    /// The containing structure from which an inherited field or parent projection first entered the telescope.
    sources: rustc_hash::FxHashMap<Name, Name>,
    state: StructureState,
    copied_fields: Vec<(Name, Name, Syntax)>,
    /// The projection identifying each inherited data field at its source.
    inherited_projections: rustc_hash::FxHashMap<Name, Name>,
    stored: Vec<Expr>,
    /// Non-constructor locals and their expressions in the constructor telescope.
    replacements: Vec<(u32, Expr)>,
    locals: rustc_hash::FxHashMap<Name, Expr>,
    ancestors: Vec<Ancestor>,
    parent_locals: rustc_hash::FxHashSet<u32>,
    inherited_defaults: rustc_hash::FxHashMap<Name, Vec<(Name, InheritedDefault)>>,
}

impl<C: Core> Elab<C> {
    /// Lean's `elabInductiveViews` for the block `views` (a `mutual` block's inductive types, or one `inductive` or
    /// `structure`): its types, then their constructors in order. The types share the first header's parameters
    /// (`checkHeaders`), each header's own parameters checked against them; the indices every constructor of the
    /// block keeps fixed become parameters, the resulting universe is inferred from all the constructors.
    /// Lean's `checkNoInductiveNameConflicts`: the block's type names and constructor names (private ones as their
    /// user names) are distinct, else an error logged at the first and thrown at the second.
    pub(super) fn check_no_inductive_name_conflicts(&mut self, views: &[IndView], coinductive: bool) -> R<()> {
        let decl = if coinductive { "coinductive predicate" } else { "inductive type" };
        let mut unique: rustc_hash::FxHashMap<Name, (bool, Syntax)> = Default::default();
        for v in views {
            let ty = self.private_to_user(v.name);
            let id = v.d.arg(1);
            if let Some((prev_is_type, prev)) = unique.get(&ty).cloned() {
                let kinds = if prev_is_type { format!("multiple {decl}s") } else { format!("an {decl} and a constructor") };
                let msg = format!("Cannot define {kinds} with the same name `{}`", self.m.st_ref().names.display(ty));
                return self.throw_errors_at(&prev, &id, msg);
            }
            unique.insert(ty, (true, id));
            let ctors: Vec<(Name, Syntax)> = match v.ctors {
                // The views' constructor names (`CtorView.declName`), before any check of them.
                Ctors::Inductive(cs) => cs.args().iter().map(|c| (self.user_ctor_name(v.user_name, &c.arg(3), &c.arg(2)), c.arg(3))).collect(),
                Ctors::Structure { view, .. } => vec![(view.ctor, view.ctor_ref.clone())],
            };
            for (ctor, id) in ctors {
                let ctor = self.private_to_user(ctor);
                if let Some((prev_is_type, prev)) = unique.get(&ctor).cloned() {
                    // Lean's text here is a plain string literal: `{declString}` is not interpolated.
                    let kinds = if prev_is_type { "an {declString} and a constructor" } else { "multiple constructors" };
                    let msg = format!("Cannot define {kinds} with the same name `{}`", self.m.st_ref().names.display(ctor));
                    return self.throw_errors_at(&prev, &id, msg);
                }
                unique.insert(ctor, (false, id));
            }
        }
        Ok(())
    }

    /// `throwErrorsAt init cur msg`: `msg` logged at `init`, then thrown at `cur`.
    fn throw_errors_at(&mut self, init: &Syntax, cur: &Syntax, msg: String) -> R<()> {
        self.log_at(init, super::log::Severity::Error, msg.clone().into())?;
        self.with_ref(cur, |_| err(msg))
    }

    pub(super) fn elab_inductives(&mut self, views: &[IndView], vars: &[Var], unsafe_: bool) -> R<InductiveBlock> {
        std::sync::Arc::make_mut(&mut self.aux_rec_decls).clear();
        self.section_fvars.clear();
        // The universe names: the scope's, those the section variables auto-bind, then the declaration's own
        // (`expandDeclId` inside `runTermElabM`), the same for every type.
        self.level_names = self.scope.univs.clone();
        // Section variables (Lean's `runTermElabM`), auto-bound implicits first.
        let (var_fvars, var_autos) = self.with_auto_bound(|me| {
            let mut xs = Vec::new();
            for v in vars {
                let t = me.elab_type(&v.ty)?;
                me.synthesize(Postpone::Yes)?;
                let n = v.local_name(me);
                xs.push(me.m.push_local(n, t, None, v.bi, false));
            }
            me.synthesize(Postpone::No)?;
            Ok(xs)
        })?;
        let var_fvars = self.add_auto_bound_inferring_names(var_autos, var_fvars, &mut [])?;
        let save_rec_app_syntax = std::mem::replace(&mut self.save_rec_app_syntax, false);
        let result = self.elab_inductive_headers_and_constructors(views, vars, var_fvars, unsafe_);
        self.save_rec_app_syntax = save_rec_app_syntax;
        result
    }

    fn elab_inductive_headers_and_constructors(
        &mut self, views: &[IndView], vars: &[Var], var_fvars: Vec<Expr>, unsafe_: bool,
    ) -> R<InductiveBlock> {
        let section_lctx = self.m.lctx();
        let scope_level_count = self.level_names.len();
        let mut member_levels = Vec::with_capacity(views.len());
        for view in views {
            self.level_names.truncate(scope_level_count);
            self.add_decl_univs(&view.d.arg(1))?;
            let levels = self.level_names.clone();
            if self.m.opts().trace_structure && matches!(view.ctors, Ctors::Structure { .. }) {
                self.with_ref(&view.d, |me| me.structure_trace(&[TracePart::Text("view.levelNames: "), TracePart::Names(&levels)]))?;
            }
            member_levels.push(levels);
        }
        for (view, levels) in views.iter().zip(&member_levels).skip(1) {
            if *levels != member_levels[0] {
                return self.with_ref(&view.d, |me| me.inductive_level_name_mismatch(view.short, levels, views[0].short, &member_levels[0]));
            }
        }
        self.section_fvars = vars.iter().map(|v| v.uid).zip(var_fvars[var_fvars.len() - vars.len()..].iter().copied()).collect();
        let var_ids: Vec<u32> = var_fvars.iter().map(|&x| self.m.fvar_id(x)).collect();
        let forbidden = self.auto_bound_forbidden.len();
        self.auto_bound_forbidden.extend(views.iter().map(|v| v.short));
        let result = self.inductive_headers(views);
        self.auto_bound_forbidden.truncate(forbidden);
        let checked = result?;
        if views.iter().any(|view| view.d.kind() == self.k.coinductive) {
            let saved = self.m.lctx();
            for (view, header) in views.iter().zip(&checked) {
                let result = self.m.forall_telescope_reducing(header.ty);
                self.m.set_lctx(saved);
                let (_, body) = result?;
                if !matches!(self.m.st_ref().get(body), E::Sort(l) if l == crate::level::LevelStore::ZERO) {
                    return self.with_ref(&view.d.arg(1), |_| err("`coinductive` keyword can only be used to define predicates"));
                }
            }
        }
        let user_univs = self.level_names.clone();
        let (params, _) = self.forall_bounded(checked[0].ty, checked[0].params.len())?;
        let mut inds = Vec::with_capacity(views.len());
        let mut headers = Vec::with_capacity(views.len());
        let mut tys = Vec::with_capacity(views.len());
        let mut nindices_of = Vec::with_capacity(views.len());
        for (v, h) in views.iter().zip(checked) {
            for (&param, orig) in params.iter().zip(h.params) {
                let id = self.m.fvar_id(param);
                self.push_info_leaf(super::info_tree::Info::FVarAlias {
                    id, base: self.m.fvar_id(orig), user_name: self.m.fdecl(id).name,
                });
            }
            tys.push(self.instantiate_forall(h.ty, &params)?);
            headers.push(h.ty);
            nindices_of.push(h.nindices);
            let ind = self.m.push_local(v.short, h.ty, None, BI::Default, false);
            self.register_aux_decl(self.m.fvar_id(ind), v.name);
            inds.push(ind);
        }
        let ind_ids: Vec<u32> = inds.iter().map(|&x| self.m.fvar_id(x)).collect();
        // The constructors (`elabCtors`): binders and type under the parameters, the type `I params` when omitted;
        // each is `∀ params, binders → type`.
        let mut ctors_of = Vec::with_capacity(views.len());
        let mut structures = Vec::new();
        for (vi, v) in views.iter().enumerate() {
            let (name, ind, nindices) = (v.name, inds[vi], nindices_of[vi]);
            self.add_local_var_info(&v.d.arg(1), ind);
            let ind_params = self.m.st().apps(ind, &params);
            let mut ctors = Vec::new();
            let cs = match v.ctors {
                Ctors::Inductive(cs) => cs.args().to_vec(),
                Ctors::Structure { view, class } => {
                    let (ctor, state) = self.with_deprecation_context(v.deprecated, |me| {
                        me.structure_ctor(&params, view, class, name, ind_params, &inds)
                    })?;
                    ctors.push(ctor);
                    structures.push((name, state));
                    Vec::new()
                }
            };
            if !cs.is_empty() {
                // Lean's `elabCtors`: `withExplicitToImplicit params` so auxiliary proofs and
                // terms elaborated inside constructors see explicit header parameters as implicit.
                let ctor_outer = self.m.lctx();
                self.enter_explicit_to_implicit(&params);
                let ctor_res: R<()> = (|| {
                for c in cs {
                    let cmods = c.arg(2);
                    let cname = self.inductive_ctor_name(v, &c, &cmods)?;
                    let csig = c.arg(4);
                    let (cbinders, binders) = self.with_deprecation_context(v.deprecated, |me| {
                        me.elab_param_info_updates(&params, csig.arg(0).args(), |_, _| true)
                    })?;
                    let cspec = csig.arg(1);
                    let cty_stx = if cspec.kind() == self.k.type_spec {
                        Some(cspec.arg(1))
                    } else if cspec.nargs() > 0 {
                        Some(cspec.arg(0).arg(1))
                    } else {
                        None
                    };
                    let lctx = self.m.lctx();
                    let exporting = self.exporting();
                    if self.m.st_ref().names.is_private(cname) { self.set_exporting(false); }
                    let result = self.with_deprecation_context(v.deprecated, |me| me.with_auto_bound(|me| me.elab_binders_then(&cbinders, |me, xs| {
                        let t = match &cty_stx {
                            Some(t) => {
                                let t = me.elab_type(t)?;
                                me.synthesize(Postpone::Yes)?;
                                t
                            }
                            None if nindices > 0 => {
                                // At the constructor (`withRef ctorView.ref`).
                                return me.with_ref(&c, |me| err(format!(
                                    "Missing resulting type for constructor `{}`: Its resulting type must be specified because it is part of an inductive family declaration",
                                    me.m.st_ref().names.display(cname)
                                )));
                            }
                            None => ind_params,
                        };
                        let mut t = me.m.instantiate_mvars(t);
                        if cty_stx.is_some() {
                            t = me.check_ctor_param_occs(t, &inds, &params)?;
                            let ctx = me.m.lctx();
                            let (_, result) = me.m.forall_telescope_reducing(t)?;
                            // `throwNamedErrorAt ctorType`.
                            let result_check = me.with_ref(cty_stx.as_ref().expect("a constructor type"), |me| me.check_ctor_result(cname, ind, result));
                            me.m.set_lctx(ctx);
                            result_check?;
                        }
                        me.synthesize(Postpone::No)?;
                        Ok((xs, t))
                    })));
                    self.set_exporting(exporting);
                    let ((xs, t), cautos) = result?;
                    let mut t = t;
                    let ctor_mvars = self.auto_bound_mvars(&cautos);
                    let xs = self.add_auto_bound(cautos, xs, std::slice::from_mut(&mut t))?;
                    // `extraCtorParams`: the type's unassigned metavariables become the first fields.
                    let t0 = t;
                    let xs = self.bind_unassigned_before(t0, xs, ctor_mvars, std::slice::from_mut(&mut t));
                    let t = self.m.instantiate_mvars(t);
                    let cty = self.m.mk_forall(&xs, t)?;
                    let cty = self.reorder_ctor_args(cty, ind)?;
                    self.m.set_lctx(lctx);
                    ctors.push(Constructor { name: cname, ty: cty, binders, reference: c.clone() });
                }
                    Ok(())
                })();
                self.m.set_lctx(ctor_outer);
                ctor_res?;
            }
            ctors_of.push(ctors);
        }
        self.synthesize(Postpone::No)?;
        for h in headers.iter_mut() {
            *h = self.m.instantiate_mvars(*h);
        }
        for cs in ctors_of.iter_mut() {
            for c in cs.iter_mut() {
                c.ty = self.m.instantiate_mvars(c.ty);
            }
        }
        // `fixedIndicesToParams`: the prefix of the indices every constructor keeps fixed become parameters, the
        // same for every type of the block.
        let promoted = self.fixed_indices_to_params(params.len(), &tys, &nindices_of, &inds, &ctors_of)?;
        let mut used_terms = headers.clone();
        used_terms.extend(ctors_of.iter().flatten().map(|c| c.ty));
        for (_, state) in &structures {
            used_terms.extend(state.fields.iter().map(|field| field.ty));
            used_terms.extend(state.defaults.iter().filter(|d| !d.inherited).map(|d| self.m.instantiate_mvars(d.value)));
        }
        let used = self.used_vars(&var_ids, &used_terms);
        let used: Vec<_> = var_ids.into_iter().filter(|x| used.contains(x)).collect();
        for header in &mut headers {
            *header = self.m.mk_binding(false, &used, *header, false)?;
            *header = self.m.instantiate_mvars(*header);
        }
        // Parameter unification may have assigned holes in the constructor types.
        for ctor in ctors_of.iter_mut().flatten() {
            ctor.ty = self.m.instantiate_mvars(ctor.ty);
        }
        let types = headers.iter().zip(&ctors_of).flat_map(|(&ty, ctors)| {
            std::iter::once(ty).chain(ctors.iter().map(|ctor| ctor.ty))
        });
        let pending = self.m.st_ref().expr_mvars(types);
        self.ensure_no_unassigned_mvars(&pending)?;
        let exporting = self.exporting();
        self.set_exporting(false);
        let checked = self.infer_inductive_universes(&mut headers, &mut ctors_of, &structures, &inds, promoted, views);
        self.set_exporting(exporting);
        checked?;
        let mut types = headers.clone();
        types.extend(ctors_of.iter().flatten().map(|c| c.ty));
        let lparams = self.with_ref(&views[0].d.arg(1), |me| me.sort_level_params(&user_univs[..scope_level_count], &user_univs, &types))?;
        let us: Vec<Level> = lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        // `replaceIndFVarsWithConsts`: each type's local becomes its constant applied to the section variables.
        let used_fvars: Vec<Expr> = used.iter().map(|&x| self.m.st().fvar(x)).collect();
        let ks: Vec<Expr> = views.iter().map(|v| {
            let k = self.m.st().cnst(v.name, &us);
            self.m.st().apps(k, &used_fvars)
        }).collect();
        let nparams = (used.len() + params.len() + promoted) as u32;
        let param_ids: Vec<u32> = params.iter().map(|&x| self.m.fvar_id(x)).collect();
        let all: Vec<Name> = views.iter().map(|v| v.name).collect();
        let mut out = Vec::new();
        for (vi, v) in views.iter().enumerate() {
            out.push(Const {
                name: v.name,
                lparams: lparams.clone(),
                ty: headers[vi],
                kind: Kind::Induct {
                    nparams,
                    nindices: nindices_of[vi] - promoted as u32,
                    all: all.clone(),
                    ctors: ctors_of[vi].iter().map(|c| c.name).collect(),
                    is_rec: false,
                    reflexive: false,
                    nnested: 0,
                },
                unsafe_,
            });
        }
        let replace_inds = |me: &mut Self, e: Expr| -> Expr {
            let ab = me.m.st().abstract_fvars(e, &ind_ids);
            me.m.st().instantiate_rev(ab, &ks)
        };
        for (name, state) in &mut structures {
            for parent in &mut state.parents {
                if let Some(terms) = &mut parent.copied {
                    for term in terms {
                        let t = replace_inds(self, *term);
                        let t = self.m.mk_binding(true, &param_ids, t, false)?;
                        let t = self.m.mk_binding(true, &used, t, false)?;
                        *term = self.closed_type(t, parent.field)?;
                    }
                }
            }
            let outer = self.m.lctx();
            self.m.set_lctx(state.field_context);
            let closed = (|| -> R<()> {
                for mut default in std::mem::take(&mut state.defaults) {
                    let value = self.m.instantiate_mvars(default.value);
                    if self.m.st_ref().ex.has_any_mvar(value) || self.has_synthetic_sorry(value) {
                        continue;
                    }
                    let v = self.default_fn_body(value, &state.ordinary_fields, &state.parent_locals)?;
                    let v = self.m.mk_binding(true, &param_ids, v, false)?;
                    let v = self.m.mk_binding(true, &used, v, false)?;
                    let v = self.lambda_implicit(v, used.len() + param_ids.len());
                    let ancestors: Vec<_> = state.ancestors.iter().map(|p| p.s).collect();
                    let v = self.reduce_field_projs(v, &ancestors);
                    let v = self.eta_struct_reduce(v, &ancestors)?;
                    let v = replace_inds(self, v);
                    default.value = self.closed_type(v, *name)?;
                    state.defaults.push(default);
                }
                Ok(())
            })();
            self.m.set_lctx(outer);
            closed?;
            for (idx, _) in state.constructor_fields.iter_mut().flat_map(|f| &mut f.param_overrides) {
                *idx += used.len();
            }
        }
        for (vi, v) in views.iter().enumerate() {
            for (cidx, ctor) in ctors_of[vi].iter().enumerate() {
                let t = replace_inds(self, ctor.ty);
                // `withExplicitToImplicit`: the section variables and the parameters are implicit in constructors.
                let t = self.m.mk_binding(false, &param_ids, t, false)?;
                let t = self.explicit_to_implicit(t, param_ids.len());
                let t = self.update_forall_binder_infos(t, 0, &ctor.binders);
                let t = self.m.mk_binding(false, &used, t, false)?;
                let t = self.explicit_to_implicit(t, used.len());
                let t = self.closed_type(t, ctor.name)?;
                let mut nfields = 0;
                let mut r = t;
                for _ in 0..nparams {
                    let E::Pi(_, _, _, b) = self.m.st_ref().get(r) else { unreachable!("a constructor binds the parameters") };
                    r = b;
                }
                while let E::Pi(_, _, _, b) = self.m.st_ref().get(r) {
                    nfields += 1;
                    r = b;
                }
                out.push(Const {
                    name: ctor.name,
                    lparams: lparams.clone(),
                    ty: t,
                    kind: Kind::Ctor { induct: v.name, cidx: cidx as u32, nparams, nfields },
                    unsafe_,
                });
            }
        }
        let mut parameters = used;
        parameters.extend(param_ids);
        let structure_parameters = StructureParameters { parameters, inductives: ind_ids, constants: ks };
        Ok(InductiveBlock { constants: out, structures, structure_parameters, section_lctx })
    }

    /// Lean's `typelessBinder?` + `elabParamInfoUpdates` (`MutualInductive.lean:430-468`):
    /// peels leading typeless bracketed binders that name header parameters (and not previously declared fields),
    /// returning the remaining binders and overrides indexed within the header parameters.
    fn elab_param_info_updates(
        &mut self,
        struct_params: &[Expr],
        binders: &[Syntax],
        maybe_param: impl Fn(&Self, u32) -> bool,
    ) -> R<(Vec<Syntax>, Vec<(usize, BI)>)> {
        let lctx = self.m.lctx();
        let mut overrides = Vec::new();
        for (i, b) in binders.iter().enumerate() {
            let k = b.kind();
            let (ids, bi) = if k == self.k.explicit_binder && b.arg(2).nargs() == 0 && b.arg(3).nargs() == 0 {
                (b.arg(1).args().to_vec(), BI::Default)
            } else if k == self.k.implicit_binder && b.arg(2).nargs() == 0 {
                (b.arg(1).args().to_vec(), BI::Implicit)
            } else if k == self.k.strict_implicit_binder && b.arg(2).nargs() == 0 {
                (b.arg(1).args().to_vec(), BI::StrictImplicit)
            } else if k == self.k.inst_binder && b.arg(1).nargs() == 0 {
                (vec![b.arg(2)], BI::Inst)
            } else {
                return Ok((binders[i..].to_vec(), overrides));
            };
            let decls: Option<Vec<_>> = ids.iter().map(|id| {
                self.m.ctx_find_name(lctx, id.ident_name()?).filter(|&fid| maybe_param(self, fid))
            }).collect();
            let Some(decls) = decls else {
                return Ok((binders[i..].to_vec(), overrides));
            };
            for (id, fid) in ids.iter().zip(decls) {
                let x = self.m.st().fvar(fid);
                self.add_term_info(id, x, None, None, super::info_tree::Elaborator::Anonymous, false);
                let Some(idx) = struct_params.iter().position(|&p| self.m.fvar_id(p) == fid) else {
                    return self.with_ref(id, |_| err("Only parameters appearing in the declaration header may have their binders kinds be overridden\n\nHint: If this is not intended to be an override, use a binder with a type: for example, `(x : _)`"));
                };
                if let Some(existing) = overrides.iter_mut().find(|(p, _)| *p == idx) {
                    existing.1 = bi;
                } else {
                    overrides.push((idx, bi));
                }
            }
        }
        Ok((Vec::new(), overrides))
    }

    /// A structure's constructor (`mkCtor`): named by `block`'s `structCtor`, `mk` otherwise, and binding its
    /// parents' subobject fields (`withParents`) and then its own fields in order, each with its binder's kind and
    /// its binders' type, before `result`.
    #[allow(clippy::too_many_arguments)]
    fn structure_ctor(
        &mut self,
        struct_params: &[Expr],
        view: &std::sync::Arc<StructureView>,
        class: bool,
        name: Name,
        result: Expr,
        mutual: &[Expr],
    ) -> R<(Constructor, StructureState)> {
        let opt = view.reference.arg(4).arg(1);
        let cname = view.ctor;
        let lctx = self.m.lctx();
        let state = StructureState {
            view: view.clone(), class, field_context: lctx, parents: vec![],
            ordinary_fields: vec![], parent_locals: Default::default(), ancestors: vec![], fields: vec![], constructor_fields: vec![], parent_types: vec![],
            defaults: vec![], resolved_tactics: Default::default(), auto_params: vec![],
        };
        let mut members = StructureFields {
            state, sources: Default::default(), stored: vec![], replacements: vec![], locals: Default::default(), ancestors: vec![],
            parent_locals: Default::default(), inherited_defaults: Default::default(), copied_fields: vec![], inherited_projections: Default::default(),
        };
        let mut parents_with_locals = Vec::new();
        let mut defaults = Vec::new();
        for parent in &view.parents {
            let entry = self.with_ref(&parent.reference, |me| me.structure_parent(parent, class, &mut members, result, mutual, &parents_with_locals))?;
            if let Some(entry) = entry { parents_with_locals.push(entry); }
        }
        self.record_copied_fields(&members)?;
        for field in &view.fields {
            let (id, n, bi) = (&field.id, field.name, field.bi);
            let ty_stx = &field.ty;
            let raw_binders = field.binders.args();
            let exporting = self.exporting();
            if self.m.st_ref().names.is_private(field.decl) { self.set_exporting(false); }
            let field_result = self.with_ref(id, |me| {
                let maybe_param = |el: &Self, fid: u32| {
                    let name = el.m.st_ref().names.erase_macro_scopes(el.m.fdecl(fid).name);
                    !members.locals.get(&name).is_some_and(|&x| el.m.fvar_id(x) == fid)
                };
                if let Some(inherited) = members.locals.get(&n).copied() {
                    let names = &me.m.st_ref().names;
                    let field_name = names.display(n);
                    if let Some(p) = parents_with_locals.iter().find(|p| p.field == n) {
                        return Err(Ex::error(me.message_with_const(format!("Field `{field_name}` has already been declared as a projection for parent `"), p.structure, "`")));
                    }
                    if let Some(p) = members.ancestors.iter().find(|p| p.local == Some(inherited)) {
                        let parents = &parents_with_locals;
                        let mut note = vec![MsgData::Text(if parents.len() == 1 {
                            "This projection was inherited from this structure's immediate parent ".into()
                        } else {
                            "This projection was inherited from one of this structure's immediate parents ".into()
                        })];
                        for (i, parent) in parents.iter().enumerate() {
                            let sep = if i == 0 { "`" } else if parents.len() == 2 { " or `" }
                                else if i + 1 == parents.len() { ", or `" } else { ", `" };
                            note.extend([MsgData::Text(sep.into()), MsgData::ConstName(parent.structure), MsgData::Text("`".into())]);
                        }
                        return Err(Ex::error(me.message_from_parts(vec![
                            MsgData::Text(format!("Field `{field_name}` has already been declared as a projection for an indirect parent structure `")),
                            MsgData::ConstName(p.s), MsgData::Text("`".into()), MsgData::Note(note),
                        ])));
                    }
                    if !members.inherited_projections.contains_key(&n) {
                        return err(format!("Field `{field_name}` has already been declared"));
                    }
                    let Some(default) = &field.default else {
                        return err(format!("Field `{field_name}` has already been declared in a parent structure"));
                    };
                    if me.info.enabled {
                        let proj = members.inherited_projections[&n];
                        let params = me.m.env_get(proj).expect("an inherited field projection").lparams.clone();
                        let levels: Vec<_> = params.into_iter().map(|p| me.m.st().lv.param(p)).collect();
                        let c = me.m.st().cnst(proj, &levels);
                        me.add_term_info(id, c, None, None, super::info_tree::Elaborator::Anonymous, false);
                        me.push_info_leaf(super::info_tree::Info::FieldRedecl { stx: id.clone() });
                    }
                    match default {
                        FieldDefaultSyntax::Value(_) => {
                            let (_, overrides) = me.elab_param_info_updates(struct_params, raw_binders, maybe_param)?;
                            if !overrides.is_empty() {
                                let mut msg = vec![MsgData::from("Cannot override structure parameter binder kinds when overriding the default value: ")];
                                for (k, &(i, _)) in overrides.iter().enumerate() {
                                    if k > 0 { msg.push(MsgData::from(", ")); }
                                    msg.push(MsgData::Expr(struct_params[i]));
                                }
                                return me.throw_msg(MsgData::Compose(msg));
                            }
                        }
                        FieldDefaultSyntax::Tactic(_) => {
                            if let Some(ty) = ty_stx {
                                return me.with_ref(ty, |_| err(format!("Invalid field: Unexpected type for field `{field_name}` when setting auto-param tactic for inherited field")));
                            }
                            if !raw_binders.is_empty() {
                                return me.with_ref(&field.binders, |_| err(format!("Invalid field: Unexpected binders for field `{field_name}` when setting auto-param tactic for inherited field")));
                            }
                        }
                    }
                    let constructor_binders = members.stored.contains(&inherited).then_some(0);
                    defaults.push(DefaultSite { field, local: inherited, constructor_binders });
                    return Ok(());
                }
                let (binders, overrides) = me.elab_param_info_updates(struct_params, raw_binders, maybe_param)?;
                // Lean's `elabFieldType`: the field's binders around its type.
                let flctx = me.m.lctx();
                me.auto_bound_forbidden.push(n);
                let elaborated = me.with_auto_bound(|me| me.elab_binders_then(&binders, |me, ys| {
                    let t = match ty_stx {
                        Some(t) => {
                            let ty = me.elab_type(t)?;
                            me.solve_parent_mvars(ty, &members.ancestors)?;
                            ty
                        }
                        None => me.m.new_type_mvar(),
                    };
                    let inst = me.m.instantiate_mvars(t);
                    let reference = ty_stx.as_ref().unwrap_or(id);
                    me.register_level_error(t, reference, crate::meta::LevelErrorSite::Field(n));
                    me.register_custom_error_if_mvar(inst, reference, |_| {
                        crate::md!["Failed to infer type of field `", crate::meta::msg_data::MsgData::ConstName(n), "`"]
                    });
                    // `synthesizeSyntheticMVarsNoPostponing`, default instances included, before the auto-bound
                    // implicits are added.
                    me.synthesize(Postpone::No)?;
                    Ok((me.m.mk_forall(&ys, t)?, ys.len()))
                }));
                me.auto_bound_forbidden.pop();
                let ((t, nys), autos) = elaborated?;
                let mut t = t;
                let autos = me.add_auto_bound(autos, Vec::new(), std::slice::from_mut(&mut t))?;
                let nbinders = autos.len() + nys;
                let t = me.m.mk_forall(&autos, t)?;
                me.m.set_lctx(flctx);
                members.state.fields.push(StructureField { name: n, ty: t, reference: id.clone() });
                let x = me.m.push_local(id.ident_name().expect("a field identifier"), t, None, bi, false);
                members.locals.insert(n, x);
                members.state.constructor_fields.push(ConstructorField {
                    local: x, name: n, projection: field.decl, reference: id.clone(), binder_info: bi,
                    subobject: None, protected: field.protected, param_overrides: overrides,
                });
                me.add_local_var_info(id, x);
                if field.default.is_some() {
                    defaults.push(DefaultSite { field, local: x, constructor_binders: Some(nbinders) });
                }
                members.stored.push(x);
                Ok(())
            });
            self.set_exporting(exporting);
            field_result?;
        }
        let mut selected = self.elab_field_defaults(&defaults, &mut members)?;
        self.synthesize(Postpone::No)?;
        let direct: Vec<_> = parents_with_locals.iter().map(|p| p.structure).collect();
        let order = self.structure_resolution_order(name, &direct, false).names;
        members.state.resolved_tactics.extend(members.state.auto_params.iter().copied());
        let ranks: rustc_hash::FxHashMap<_, _> = order.into_iter().enumerate().map(|(i, s)| (s, i)).collect();
        for field in &members.state.fields {
            let name = field.name;
            if let Some(default) = selected.remove(&name) {
                members.state.defaults.push(default);
            } else if !members.state.resolved_tactics.contains_key(&name)
                && let Some(mut candidates) = members.inherited_defaults.remove(&name)
            {
                if self.m.opts().trace_structure {
                    candidates.sort_by_key(|(parent, _)| ranks[parent]);
                    let ds = candidates.iter().map(|&(p, ref d)| match *d {
                        InheritedDefault::Value(e) => (p, false, e),
                        InheritedDefault::Tactic(n) => (p, true, self.m.st().cnst(n, &[])),
                    }).collect();
                    self.structure_trace(&[TracePart::Text("inherited defaults for '"), TracePart::Name(name),
                        TracePart::Text("' are "), TracePart::Defaults(ds)])?;
                }
                let (_, default) = candidates.into_iter().min_by_key(|(parent, _)| ranks[parent]).expect("nonempty inherited defaults");
                match default {
                    InheritedDefault::Value(value) => members.state.defaults.push(FieldDefault { field: name, value, inherited: true }),
                    InheritedDefault::Tactic(tactic) => { members.state.resolved_tactics.insert(name, tactic); }
                }
            }
        }
        let mut auto_params = Vec::new();
        for (index, &field) in members.stored.iter().enumerate() {
            let decl = self.m.fdecl(self.m.fvar_id(field));
            let name = members.state.constructor_fields[index].name;
            if let Some(&tactic) = members.state.resolved_tactics.get(&name) {
                let level = self.m.get_level(decl.ty)?;
                auto_params.push((index, tactic, level));
            }
        }
        let binders = opt.arg(0).arg(2);
        let (rest, overrides) = self.elab_param_info_updates(struct_params, binders.args(), |_, _| true)?;
        if !rest.is_empty() {
            return err("Expecting binders that update binder kinds of type parameters.");
        }
        self.structure_trace(&[TracePart::Text("constructor param overrides "), TracePart::Syntax(&binders)])?;
        // mkCtorLCtx replaces each non-constructor field with its projection or parent value.
        let mut subst = rustc_hash::FxHashMap::default();
        for &(id, expr) in &members.replacements {
            let expr = self.m.instantiate_mvars(expr);
            let value = self.subst_structure_fields(expr, &subst);
            subst.insert(id, value);
        }
        for parent in parents_with_locals {
            let OpenParent { field, structure, local, reference, named } = parent;
            let copied = if members.stored.contains(&local) {
                None
            } else {
                let decl = self.m.fdecl(self.m.fvar_id(local)).clone();
                Some([self.bind_ctor_fields(true, decl.ty, &members.stored, &subst),
                      self.bind_ctor_fields(true, local, &members.stored, &subst)])
            };
            members.state.parents.push(StructureParent { field, structure, copied, reference, named });
        }
        let t = self.bind_ctor_fields(false, result, &members.stored, &subst);
        let mut t = self.wrap_auto_params(t, 0, &auto_params);
        self.structure_trace(&[TracePart::Text("constructor type before reductions:"), TracePart::Indent(t)])?;
        // `mkCtor` puts the entire constructor type in field normal form once every parent is known, which also
        // head-beta-reduces its binder types when the structure has no parents.
        let ancestors: Vec<_> = members.ancestors.iter().map(|p| p.s).collect();
        t = self.reduce_field_projs(t, &ancestors);
        t = self.eta_struct_reduce(t, &ancestors)?;
        self.structure_trace(&[TracePart::Text("constructor type after reductions:"), TracePart::Indent(t)])?;
        if self.m.opts().trace_structure {
            let full = self.m.mk_forall(struct_params, t)?;
            let full = self.m.instantiate_mvars(full);
            let full = self.infer_implicit(full, struct_params.len());
            let full = self.update_forall_binder_infos(full, 0, &overrides);
            self.structure_trace(&[TracePart::Text("full constructor type:"), TracePart::Indent(full)])?;
        }
        members.state.field_context = self.m.lctx();
        for field in &members.state.fields {
            let id = self.m.fvar_id(members.locals[&field.name]);
            if members.parent_locals.contains(&id) {
                members.state.parent_types.push(field.ty);
            }
        }
        members.state.ordinary_fields = members.state.fields.iter().map(|f| members.locals[&f.name])
            .filter(|&x| !members.parent_locals.contains(&self.m.fvar_id(x))).collect();
        members.state.parent_locals = members.parent_locals;
        members.state.ancestors = members.ancestors;
        self.m.set_lctx(lctx);
        Ok((Constructor { name: cname, ty: t, binders: overrides, reference: view.ctor_ref.clone() }, members.state))
    }

    /// `t` with the domain of its `i`-th binder `autoParam.{u} d c` for each `(i, c, u)`.
    fn wrap_auto_params(&mut self, t: Expr, i: usize, auto_params: &[(usize, Name, Level)]) -> Expr {
        let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) else { return t };
        let b = self.wrap_auto_params(b, i + 1, auto_params);
        let d = match auto_params.iter().find(|(j, _, _)| *j == i) {
            Some(&(_, c, u)) => {
                let tac = self.m.st().cnst(c, &[]);
                let ap = self.cnst_named("autoParam", &[u]);
                self.m.st().apps(ap, &[d, tac])
            }
            None => d,
        };
        self.m.st().pi(x, bi, d, b)
    }

    /// Assign natural implicit arguments whose required type is one of the structure's parents.
    fn solve_parent_mvars(&mut self, value: Expr, ancestors: &[Ancestor]) -> R<()> {
        let goals = self.mvars_no_delayed_pub(value);
        if goals.is_empty() { return Ok(()); }
        self.synthesize(Postpone::Yes)?;
        for goal in goals {
            let decl = self.m.mdecl(goal);
            if self.m.is_assigned(goal) || decl.kind != MKind::Natural { continue; }
            let (ctx, ty) = (decl.lctx, decl.ty);
            let outer = self.m.lctx();
            self.m.set_lctx(ctx);
            let result = (|| -> R<()> {
                let reduced = self.m.whnf(ty)?;
                if let Some(head) = self.m.st_ref().head_const(reduced)
                    && let Some(parent) = ancestors.iter().find(|a| a.s == head).and_then(|a| a.local) {
                    let parent_ty = self.m.infer(parent)?;
                    if self.m.is_def_eq(ty, parent_ty)? { self.m.checked_assign(goal, parent)?; }
                }
                Ok(())
            })();
            self.m.set_lctx(outer);
            result?;
        }
        Ok(())
    }

    /// Elaborate each default under its field binders, excluding itself and its forward dependencies.
    fn elab_field_defaults(
        &mut self,
        defaults: &[DefaultSite<'_>],
        members: &mut StructureFields,
    ) -> R<rustc_hash::FxHashMap<Name, FieldDefault>> {
        let mut values = rustc_hash::FxHashMap::default();
        let mut seen = rustc_hash::FxHashSet::default();
        for site in defaults {
            let field = site.field;
            let name = field.name;
            let exporting = self.exporting();
            if self.m.st_ref().names.is_private(field.decl) { self.set_exporting(false); }
            let result = self.with_ref(&field.id, |me| {
                if !seen.insert(name) {
                    return err(format!("A default value for field `{}` has already been set for this structure", me.m.st_ref().names.display(name)));
                }
                match field.default.as_ref().expect("default site") {
                    FieldDefaultSyntax::Tactic(tactic) => {
                        let c = me.m.st().names.str_scoped(field.decl, "_autoParam");
                        me.declare_tactic_syntax(tactic, c, crate::modules::Exported::AsIs)?;
                        members.state.auto_params.push((name, c));
                    }
                    FieldDefaultSyntax::Value(stx) => {
                        let x = me.m.fvar_id(site.local);
                        let saved = me.m.lctx();
                        let deps = me.collect_forward_deps(&[x], false);
                        let ctx = me.m.ctx_erase(saved, &deps);
                        me.m.set_lctx(ctx);
                        let value = me.elab_field_value(site, stx);
                        me.m.set_lctx(saved);
                        let value = value?;
                        me.solve_parent_mvars(value, &members.ancestors)?;
                        let inst = me.m.instantiate_mvars(value);
                        me.register_custom_error_if_mvar(inst, stx, |_| {
                            crate::md!["Failed to infer default value for field `", crate::meta::msg_data::MsgData::ConstName(name), "`"]
                        });
                        me.register_level_error(value, stx, crate::meta::LevelErrorSite::FieldDefault(name));
                        values.insert(name, FieldDefault { field: name, value, inherited: false });
                    }
                }
                Ok(())
            });
            self.set_exporting(exporting);
            result?;
        }
        Ok(values)
    }

    fn elab_field_value(&mut self, site: &DefaultSite<'_>, stx: &Syntax) -> R<Expr> {
        let x = self.m.fvar_id(site.local);
        let ty = self.m.fdecl(x).ty;
        if let Some(nbinders) = site.constructor_binders {
            let (ys, ty) = self.forall_bounded(ty, nbinders)?;
            let value = self.elab_ensuring(stx, Some(ty))?;
            self.m.mk_lambda(&ys, value)
        } else {
            let mut value = stx.clone();
            if let Some(ty) = &site.field.ty {
                let spec = Syntax::node(self.k.null, vec![ty.clone()]);
                value = Syntax::node(self.k.type_ascription, vec![Syntax::atom("("), value, Syntax::atom(":"), spec, Syntax::atom(")")]);
            }
            if site.field.binders.nargs() > 0 {
                let ret = Syntax::node(self.k.null, vec![]);
                let body = Syntax::node(self.k.basic_fun, vec![site.field.binders.clone(), ret, Syntax::atom("=>"), value]);
                value = Syntax::node(self.k.fun_, vec![Syntax::atom("fun"), body]);
            }
            self.elab_ensuring(&value, Some(ty))
        }
    }

    fn check_structure_defaults(&mut self, state: &StructureState) -> R<()> {
        let outer = self.m.lctx();
        self.m.set_lctx(state.field_context);
        let mut terms = Vec::new();
        let mut levels = Vec::new();
        let mut seen = Default::default();
        for default in &state.defaults {
            let value = self.m.instantiate_mvars(default.value);
            terms.push(value);
            self.collect_level_mvars(value, &mut levels, &mut seen);
        }
        let goals = self.m.st_ref().expr_mvars(terms);
        let result = self.log_unassigned_using_error_infos(&goals, None).and_then(|logged| {
            if logged { Ok(()) } else { self.log_unassigned_levels(&levels).map(|_| ()) }
        });
        self.m.set_lctx(outer);
        result
    }

    /// `addDefault`'s value: `id v` (the marker) under a binder for each of the `fields` it mentions, in order, of
    /// the field's given type.
    fn default_fn_body(&mut self, v: Expr, fields: &[Expr], parents: &rustc_hash::FxHashSet<u32>) -> R<Expr> {
        let t = self.m.infer(v)?;
        let u = self.m.get_level(t)?;
        let id = self.cnst_named("id", &[u]);
        let mut v = self.m.st().apps(id, &[t, v]);
        v = self.expand_structure_parents(v, parents)?;
        for &f in fields.iter().rev() {
            let fid = self.m.fvar_id(f);
            let body = self.m.st().abstract_fvars(v, &[fid]);
            if self.m.st_ref().has_loose_bvar(body, 0) {
                let d = self.m.fdecl(fid);
                let (n, ty) = (d.name, d.ty);
                let ty = self.expand_structure_parents(ty, parents)?;
                v = self.m.st().lam(n, BI::Default, ty, body);
            }
        }
        Ok(v)
    }

    /// Instantiate the expression, then unfold just the constructor-valued parent lets.
    fn expand_structure_parents(&mut self, e: Expr, parents: &rustc_hash::FxHashSet<u32>) -> R<Expr> {
        let e = self.m.instantiate_mvars(e);
        if parents.is_empty() { return Ok(e); }
        self.unfold_struct_lets(e, |_, id| parents.contains(&id))
    }

    /// Merge the direct parent order first, followed by each parent's cached linearization.
    /// When constraints conflict, drop trailing rows from consideration until a head is admissible.
    pub(super) fn structure_resolution_order(&self, s: Name, direct: &[Name], strict: bool) -> ResolutionOrder {
        let mut rows = Vec::with_capacity(direct.len() + 1);
        if !direct.is_empty() { rows.push(direct.to_vec()); }
        for &parent in direct {
            let inherited = self.m.info().structures.get(&parent).map(|si| si.resolution_order);
            rows.push(match inherited {
                Some(order) if !order.is_empty() => order.to_vec(),
                _ => vec![parent],
            });
        }
        let mut names = vec![s];
        let mut conflicts = Vec::new();
        while !rows.is_empty() {
            let (head, used) = (1..=rows.len()).rev().find_map(|count| {
                let prefix = &rows[..count];
                prefix.iter().enumerate().find_map(|(i, row)| {
                    let head = row[0];
                    prefix.iter().enumerate().all(|(j, r)| i == j || !r[1..].contains(&head))
                        .then_some((head, count))
                })
            }).expect("a single row always admits its own head");
            if strict && used != rows.len() {
                let mut before: Vec<_> = rows.iter().filter(|r| r[1..].contains(&head)).map(|r| r[0]).collect();
                before.sort_unstable_by(|&a, &b| crate::level::name_cmp(&self.m.st_ref().names, a, b));
                before.dedup();
                conflicts.push((head, before));
            }
            names.push(head);
            rows.retain_mut(|row| {
                row.retain(|&parent| parent != head);
                !row.is_empty()
            });
        }
        ResolutionOrder { names, conflicts }
    }

    /// Look up an explicit parent default in the field telescope available at this point in traversal.
    /// A parent can override an embedded field, so its flattened fields are visited again after its constructor.
    fn inherit_field_default(&mut self, members: &mut StructureFields, parent: Name, params: &[Expr], field: Name) -> R<()> {
        if let Some(function) = self.field_default_fn(parent, field, "_default") {
            if let Some(default) = self.instantiate_default_fn(function, None, params, |n| members.locals.get(&n).copied())? {
                self.structure_trace(&[TracePart::Text("found default value for '"), TracePart::Name(field),
                    TracePart::Text("' from '"), TracePart::ConstName(parent), TracePart::Text("'"), TracePart::Indent(default.value)])?;
                members.inherited_defaults.entry(field).or_default().push((parent, InheritedDefault::Value(default.value)));
                return Ok(());
            }
            let names = &self.m.st_ref().names;
            let prefix = format!("Default value for field `{}` of structure `", names.display(field));
            let msg = self.message_with_const(prefix, parent, "` could not be instantiated; ignoring");
            let reference = self.get_ref().clone();
            self.log_at(&reference, super::log::Severity::Warning, msg)?;
        }
        if let Some(tactic) = self.field_default_fn(parent, field, "_autoParam") {
            self.structure_trace(&[TracePart::Text("found autoparam for '"), TracePart::Name(field),
                TracePart::Text("' from '"), TracePart::ConstName(parent), TracePart::Text("'")])?;
            members.inherited_defaults.entry(field).or_default().push((parent, InheritedDefault::Tactic(tactic)));
        }
        Ok(())
    }

    /// Lean's `withParent` for a direct `extends` entry.
    fn structure_parent(&mut self, p: &StructureParentView, class: bool, members: &mut StructureFields, result: Expr, mutual: &[Expr], direct: &[OpenParent]) -> R<Option<OpenParent>> {
        let auto_bound = self.auto_bound.take();
        let ty = self.elab_type(&p.ty);
        self.auto_bound = auto_bound;
        let t = ty?;
        self.synthesize(Postpone::No)?;
        let t = self.m.instantiate_mvars(t);
        let t = self.m.whnf(t)?;
        let head = self.m.st_ref().app_fn(t);
        if head == self.m.st_ref().app_fn(result) {
            self.log_at(&p.reference, super::log::Severity::Warning, "Structure extends itself; skipping".into())?;
            return Ok(None);
        }
        if mutual.contains(&head) {
            return err("Structure cannot extend types defined in the same mutual block");
        }
        let pn = match self.structure_name(t) {
            Ok(name) => name,
            Err(mut parts) => {
                parts.push(MsgData::Hint("This error is possibly due to a change in the `structure` syntax. Now the syntax is `structure S : Type extends P` rather than `structure S extends P : Type`.\n\nThe purpose of the change is to accommodate `structure S extends toP : P` syntax for naming parent projections.".into()));
                return self.with_ref(&p.ty, |me| Err(Ex::error(me.message_from_parts(parts))));
            }
        };
        let (raw_proj, proj) = p.names.unwrap_or_else(|| {
            let names = &self.m.st_ref().names;
            let last = names.last_str(names.erase_macro_scopes(pn)).unwrap_or_default();
            let name = self.m.n(&format!("to{last}"));
            (name, name)
        });
        if direct.iter().any(|x| x.structure == pn) {
            let message = self.message_with_const("Duplicate parent structure `", pn, "`; skipping");
            self.log_at(&p.reference, super::log::Severity::Warning, message)?;
            return Ok(None);
        }
        if direct.iter().any(|x| x.field == proj) {
            return Err(self.duplicate_parent_projection(proj));
        }
        let bi = if class && self.m.info().classes.contains_key(&pn) { BI::Inst } else { BI::Default };
        self.structure_trace(&[TracePart::Text("binfo for "), TracePart::Name(proj), TracePart::Text(" is "), TracePart::Binder(bi)])?;
        let named = p.names.is_some();
        let reference = p.projection.clone();
        let local = self.add_structure_parent(raw_proj, t, bi, None, members, &reference, None)?;
        Ok(Some(OpenParent { field: proj, structure: pn, local, reference, named }))
    }

    /// Lean's `withStruct`: embed disjoint parents as subobjects. Construct a parent whose fields
    /// overlap existing ones by sharing those fields and copying only the remaining ones.
    fn add_structure_parent(&mut self, raw_proj: Name, t: Expr, bi: BI, within: Option<Expr>, members: &mut StructureFields, proj_ref: &Syntax, source: Option<Name>) -> R<Expr> {
        let proj = self.m.st_ref().names.erase_macro_scopes(raw_proj);
        let t = self.m.whnf(t)?;
        let t = self.reduce_parent_projs(t, ProjectionParents::FieldTelescope(&members.ancestors));
        let (head, args) = self.m.st_ref().app_args(t);
        let s = self.structure_name(t).map_err(|parts| Ex::error(self.message_from_parts(parts)))?;
        let E::Const(_, us) = self.m.st_ref().get(head) else { unreachable!("structure type head") };
        let si = self.m.info().structures.at(&s).to_owned();
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        self.structure_trace(&[TracePart::Text("withStructField '"), TracePart::ConstName(s),
            TracePart::Text("', using parent field '"), TracePart::Name(proj), TracePart::Text("'")])?;
        if let Some(x) = self.existing_structure_parent(proj, s, t, members, proj_ref)? {
            return Ok(x);
        }
        let projection = self.m.st().names.append_scoped(members.state.view.name, proj);
        self.with_ref(proj_ref, |me| me.check_projection_name(projection))?;
        let flat = self.flat_fields(s);
        let elide = flat.is_empty() && !members.stored.is_empty();
        let stored = within.is_none() && !elide && flat.iter().all(|f| !members.locals.contains_key(f));
        // The field projections refer to the subobject before its local declaration exists.
        let receiver = if stored { Some(self.m.new_mvar(t, MKind::Natural)) } else { within };
        let Some((ctor, _, _)) = self.m.one_ctor_induct(s) else { return err("expected a structure constructor") };
        let ctor = self.m.st().cnst(ctor, &us);
        let ctor = self.m.st().apps(ctor, &args);
        let mut remaining = self.m.infer(ctor)?;
        let mut fields = Vec::new();
        let pos = members.ancestors.len();
        members.ancestors.push(Ancestor { s, local: None });
        self.structure_trace(&[TracePart::Text("withStructFields '"), TracePart::ConstName(s), TracePart::Text("'")])?;
        for &name in &si.field_names {
            self.structure_trace(&[TracePart::Text("withStructField '"), TracePart::ConstName(s),
                TracePart::Text("', field '"), TracePart::Name(name), TracePart::Text("'")])?;
            let Some(f) = si.field(name) else {
                let prefix = format!("Internal error in withStructField: No such field `{}` of `", self.m.st_ref().names.display(name));
                return Err(Ex::error(self.message_with_const(prefix, s, "`")));
            };
            let E::Pi(_, _, ty, rest) = self.m.st_ref().get(remaining) else { return err("expected a constructor field") };
            let ty = self.m.instantiate_mvars(ty);
            let ty = self.m.consume_type_annotations(ty);
            let x = if f.subobject.is_some() {
                self.add_structure_parent(name, ty, f.bi, receiver, members, &Syntax::missing(), Some(s))?
            } else if let Some(x) = members.locals.get(&name).copied() {
                if self.scope_option("structureDiamondWarning").as_deref() == Some("true") {
                    let names = &self.m.st_ref().names;
                    let prefix = format!("Field `{}` from `", names.display(name));
                    let msg = self.message_with_const(prefix, s, "` has already been declared");
                    let reference = self.get_ref().clone();
                    self.log_at(&reference, super::log::Severity::Warning, msg)?;
                }
                let prior = self.m.fdecl(self.m.fvar_id(x)).ty;
                if !self.m.is_def_eq(ty, prior)? {
                    return self.throw_msg(crate::md![
                        "Field type mismatch: Field `", MsgData::Name(name), "` from parent `", MsgData::ConstName(s), "` ",
                        MsgData::HasTypeButIsExpected(ty, prior),
                    ]);
                }
                x
            } else {
                let projection = self.m.st().names.append_scoped(members.state.view.name, name);
                let decl_name = if receiver.is_none() && self.m.st_ref().names.is_private(f.proj_fn) {
                    self.mk_private_name(projection)
                } else {
                    projection
                };
                self.check_projection_name(decl_name)?;
                let ty = self.reduce_parent_projs(ty, ProjectionParents::FieldTelescope(&members.ancestors));
                let x = self.m.push_local(name, ty, None, f.bi, false);
                let projection = receiver.map(|r| self.mk_projection(r, name)).transpose()?;
                members.sources.insert(name, s);
                members.state.fields.push(StructureField { name, ty, reference: self.get_ref().clone() });
                members.inherited_projections.insert(name, f.proj_fn);
                members.locals.insert(name, x);
                if let Some(p) = projection {
                    members.replacements.push((self.m.fvar_id(x), p));
                } else {
                    members.copied_fields.push((decl_name, f.proj_fn, self.get_ref().clone()));
                    members.state.constructor_fields.push(ConstructorField {
                        local: x, name, projection: decl_name, reference: self.get_ref().clone(), binder_info: f.bi,
                        subobject: None, protected: self.m.info().protected.contains(&f.proj_fn), param_overrides: Vec::new(),
                    });
                    members.stored.push(x);
                }
                x
            };
            if f.subobject.is_none() {
                self.inherit_field_default(members, s, &args, name)?;
            }
            fields.push(x);
            remaining = self.m.st().instantiate1(rest, x);
        }
        let value = self.m.st().apps(ctor, &fields);
        for p in si.parents.iter().filter(|p| !p.subobject) {
            let last = self.m.st_ref().names.last_str(p.proj_fn).expect("parent projection name").to_string();
            let f = self.m.n(&last);
            let pf = self.m.st().cnst(p.proj_fn, &us);
            let pf = self.m.st().apps(pf, &args);
            let v = self.m.st().app(pf, value);
            let ty = self.m.infer(v)?;
            self.add_structure_parent(f, ty, BI::Default, receiver, members, &Syntax::missing(), Some(s))?;
        }
        if members.locals.contains_key(&proj) {
            return self.with_ref(proj_ref, |me| Err(me.duplicate_parent_projection(proj)));
        }
        for name in flat {
            self.inherit_field_default(members, s, &args, name)?;
        }
        let local = self.m.push_local(raw_proj, t, Some(value), bi, false);
        if let Some(source) = source { members.sources.insert(proj, source); }
        members.locals.insert(proj, local);
        let id = self.m.fvar_id(local);
        if stored {
            let slot = self.mvar_id(receiver.expect("the stored parent"));
            self.m.assign(slot, local);
            members.state.constructor_fields.push(ConstructorField {
                local, name: proj, projection, reference: self.get_ref().clone(), binder_info: bi,
                subobject: Some(s), protected: false, param_overrides: Vec::new(),
            });
            members.stored.push(local);
        } else {
            members.replacements.push((id, value));
        }
        members.parent_locals.insert(id);
        members.state.fields.push(StructureField { name: proj, ty: t, reference: self.get_ref().clone() });
        members.ancestors[pos].local = Some(local);
        Ok(local)
    }

    fn parent_projection_hint() -> MsgData {
        MsgData::Hint("The `toParent : P` syntax can be used to adjust the name for the parent projection".into())
    }

    fn duplicate_parent_projection(&mut self, proj: Name) -> Ex {
        let field = self.m.st_ref().names.display(proj);
        Ex::error(self.message_from_parts(vec![
            MsgData::Text(format!("Field `{field}` has already been declared")), Self::parent_projection_hint(),
        ]))
    }

    /// Lean's `withStruct` shares a parent already reached through another inheritance path.
    fn existing_structure_parent(&mut self, proj: Name, s: Name, t: Expr, members: &StructureFields, proj_ref: &Syntax) -> R<Option<Expr>> {
        use MsgData::{ConstName, Text};
        let names = &self.m.st_ref().names;
        let describe = |parts: &mut Vec<MsgData>, name| {
            parts.push(Text(format!("field `{}`", names.display(name))));
            if let Some(&source) = members.sources.get(&name) {
                parts.extend([Text(" from `".into()), ConstName(source), Text("`".into())]);
            }
        };
        if let Some(&x) = members.locals.get(&proj) {
            let id = self.m.fvar_id(x);
            let parent = members.parent_locals.contains(&id);
            if !parent {
                let mut parts = Vec::new();
                describe(&mut parts, proj);
                parts.extend([Text(" has a name conflict with parent projection for `".into()), ConstName(s), Text("`".into()), Self::parent_projection_hint()]);
                return self.with_ref(proj_ref, |me| Err(Ex::error(me.message_from_parts(parts))));
            }
            let prior = self.m.fdecl(id).ty;
            if !self.m.is_def_eq(t, prior)? {
                return self.throw_msg(crate::md!["Parent type mismatch: ", MsgData::HasTypeButIsExpected(t, prior)]);
            }
            return Ok(Some(x));
        }
        if let Some(parent) = members.ancestors.iter().find(|p| p.s == s).and_then(|p| p.local) {
            let parent_name = self.m.fdecl(self.m.fvar_id(parent)).name;
            let mut parts = vec![Text(format!("Expected `{}` to match ", names.display(proj)))];
            describe(&mut parts, names.erase_macro_scopes(parent_name));
            parts.extend([Text(" for parent `".into()), ConstName(s), Text("`".into()), Self::parent_projection_hint()]);
            return self.with_ref(proj_ref, |me| Err(Ex::error(me.message_from_parts(parts))));
        }
        Ok(None)
    }

    fn subst_structure_fields(&mut self, e: Expr, subst: &rustc_hash::FxHashMap<u32, Expr>) -> Expr {
        self.m.st().replace(e, &mut |st, x, _| match st.get(x) {
            E::FVar(id) => subst.get(&id).copied(),
            _ if !st.has_fvar(x) => Some(x),
            _ => None,
        })
    }

    /// In the constructor telescope each stored subobject is an ordinary binder, and fields
    /// reached through it are projections. Default values use the field locals themselves.
    fn bind_ctor_fields(&mut self, lambda: bool, body: Expr, stored: &[Expr], subst: &rustc_hash::FxHashMap<u32, Expr>) -> Expr {
        let body = self.m.instantiate_mvars(body);
        let mut body = self.subst_structure_fields(body, subst);
        for &x in stored.iter().rev() {
            let id = self.m.fvar_id(x);
            let d = self.m.fdecl(id);
            let (n, bi, ty) = (d.name, d.bi, d.ty);
            let ty = self.m.instantiate_mvars(ty);
            let ty = self.subst_structure_fields(ty, subst);
            let b = self.m.st().abstract_fvars(body, &[id]);
            body = if lambda { self.m.st().lam(n, bi, ty, b) } else { self.m.st().pi(n, bi, ty, b) };
        }
        body
    }

    /// `t` with its metavariables instantiated; an error naming `n` when one is left (Lean's
    /// `ensureNoUnassignedMVars`).
    fn closed_type(&mut self, t: Expr, n: Name) -> R<Expr> {
        let t = self.m.instantiate_mvars(t);
        if self.m.st_ref().ex.has_any_mvar(t) {
            return err(format!("failed to infer universe levels in '{}'", self.m.st_ref().names.display(n)));
        }
        Ok(t)
    }

    /// The first `n` binders of the function `v` implicit (`addDefaults`' parameters).
    fn lambda_implicit(&mut self, v: Expr, n: usize) -> Expr {
        if n == 0 {
            return v;
        }
        let E::Lam(x, _, d, b) = self.m.st_ref().get(v) else { return v };
        let b = self.lambda_implicit(b, n - 1);
        self.m.st().lam(x, BI::Implicit, d, b)
    }

    /// Switch the current local context so any explicit local in `xs` has `BI::Implicit`
    /// (Lean's `withExplicitToImplicit`). Callers save and restore `self.m.lctx()`.
    pub(super) fn enter_explicit_to_implicit(&mut self, xs: &[Expr]) {
        let saved = self.m.lctx();
        let targets: Vec<u32> = xs
            .iter()
            .map(|&x| self.m.fvar_id(x))
            .filter(|&id| self.m.local_bi(saved, id) == BI::Default)
            .collect();
        if targets.is_empty() {
            return;
        }
        let fvars = self.m.ctx_fvars(saved);
        let Some(first) = fvars.iter().position(|id| targets.contains(id)) else {
            return;
        };
        let mut ctx = saved;
        let mut suffix = Vec::with_capacity(fvars.len() - first);
        for &x in fvars[first..].iter().rev() {
            let (prev, local) = self.m.ctx_tail(ctx).expect("inductive parameter context");
            assert_eq!(local, x);
            let name = self.m.local_name(ctx, x);
            let bi = if targets.contains(&x) { BI::Implicit } else { self.m.local_bi(ctx, x) };
            suffix.push((x, name, bi));
            ctx = prev;
        }
        for (x, name, bi) in suffix.into_iter().rev() {
            ctx = self.m.ctx_push_bi(ctx, x, name, bi);
        }
        self.m.set_lctx(ctx);
    }

    /// The first `n` binders of `t`, explicit ones made implicit.
    fn explicit_to_implicit(&mut self, t: Expr, n: usize) -> Expr {
        if n == 0 {
            return t;
        }
        let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) else { return t };
        let b = self.explicit_to_implicit(b, n - 1);
        let bi = if bi == BI::Default { BI::Implicit } else { bi };
        self.m.st().pi(x, bi, d, b)
    }

    /// Lean's `reorderCtorArgs`: the leading arguments of a constructor's resulting type that are its own implicit,
    /// inaccessible, independent binders move to the front, named after the type former's binders.
    fn reorder_ctor_args(&mut self, cty: Expr, ind: Expr) -> R<Expr> {
        let lctx = self.m.lctx();
        let (mut as_, ty) = self.m.forall_telescope_reducing(cty)?;
        let (_, bs) = self.m.st().app_args(ty);
        let mut prefix: Vec<Expr> = Vec::new();
        for &b in bs.iter() {
            let Some(pos) = as_.iter().position(|&a| a == b) else { break };
            let id = self.m.fvar_id(b);
            let d = self.m.fdecl(id).clone();
            if d.bi == BI::Default || !self.m.st_ref().names.has_macro_scopes(d.name) {
                break;
            }
            if as_.iter().any(|&a| self.decl_depends_on(id, self.m.fvar_id(a))) {
                break;
            }
            prefix.push(b);
            as_.remove(pos);
        }
        if prefix.is_empty() {
            self.m.set_lctx(lctx);
            return Ok(cty);
        }
        let n = prefix.len();
        prefix.extend(as_);
        let r = self.m.mk_forall(&prefix, ty)?;
        self.m.set_lctx(lctx);
        // `replaceArrowBinderNames`: the first binders named as the type former's.
        let ind_ty = self.m.infer(ind)?;
        let mut names = Vec::new();
        let mut it = self.m.instantiate_mvars(ind_ty);
        while names.len() < n {
            match self.m.st_ref().get(it) {
                E::Pi(x, _, _, b) => { names.push(x); it = b; }
                E::MData(_, b) => it = b,
                _ => break,
            }
        }
        Ok(self.rename_arrow_binders(r, &names[..n.min(names.len())]))
    }

    fn rename_arrow_binders(&mut self, t: Expr, names: &[Name]) -> Expr {
        let Some((&n, rest)) = names.split_first() else { return t };
        let E::Pi(old, bi, d, b) = self.m.st_ref().get(t) else { return t };
        let n = if self.m.st_ref().names.has_macro_scopes(old) { n } else { old };
        let b = self.rename_arrow_binders(b, rest);
        self.m.st().pi(n, bi, d, b)
    }

    /// The common prefix of indices that can become parameters of this mutual block
    /// (`fixedIndicesToParams`). Header and constructor types are already applied to the
    /// shared parameters. Every recursive occurrence must preserve each promoted index.
    fn fixed_indices_to_params(
        &mut self, nparams: usize, headers: &[Expr], nindices: &[u32], inds: &[Expr],
        ctors: &[Vec<Constructor>],
    ) -> R<usize> {
        let mut prefix = nindices.iter().copied().min().unwrap_or(0) as usize;
        if prefix == 0 || !self.m.opts().inductive_auto_promote_indices {
            return Ok(0);
        }
        let saved = self.m.lctx();
        for ctor in ctors.iter().flatten() {
            let (fields, result) = self.m.forall_telescope_reducing(ctor.ty)?;
            let (_, args) = self.m.st_ref().app_args(result);
            let indices = &args[nparams..];
            prefix = fields.iter().zip(indices).take(prefix).take_while(|(x, i)| x == i).count();
            let mut seen = rustc_hash::FxHashSet::default();
            let mut todo: Vec<_> = fields.iter().map(|&x| self.m.fdecl(self.m.fvar_id(x)).ty).collect();
            while prefix > 0 && let Some(e) = todo.pop() {
                if !self.m.st_ref().has_fvar(e) || !seen.insert(e) {
                    continue;
                }
                let st = self.m.st_ref();
                if inds.contains(&st.app_fn(e)) {
                    let (_, args) = st.app_args(e);
                    prefix = args.iter().skip(nparams).zip(indices).take(prefix).take_while(|(a, i)| a == i).count();
                    continue;
                }
                match st.get(e) {
                    E::App(f, a) | E::Pi(_, _, f, a) | E::Lam(_, _, f, a) => todo.extend([f, a]),
                    E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
                    E::MData(_, b) | E::Proj(_, _, b) => todo.push(b),
                    _ => {}
                }
            }
            self.m.set_lctx(saved);
            if prefix == 0 { return Ok(0); }
        }

        // Test domains of all other headers followed by all constructors in declaration
        // order. Unification here may assign universe metavariables, as in Eq.refl.
        let mut others: Vec<_> = headers[1..].iter().copied()
            .chain(ctors.iter().flatten().map(|c| c.ty))
            .map(|t| self.m.with_transparency(crate::meta::Transparency::Default, |m| m.whnf(t)))
            .collect::<R<_>>()?;
        let mut first = headers[0];
        let result = (|| {
            for i in 0..prefix {
                let E::Pi(_, _, dom, body) = self.m.st_ref().get(first) else { return Ok(i) };
                for &other in &others {
                    let E::Pi(_, _, other_dom, _) = self.m.st_ref().get(other) else { return Ok(i) };
                    if !self.m.is_def_eq(other_dom, dom)? { return Ok(i); }
                }
                let name = self.m.n("a");
                let param = self.m.push_local(name, dom, None, BI::Default, false);
                first = self.m.st().instantiate1(body, param);
                for other in &mut others {
                    let E::Pi(_, _, _, body) = self.m.st_ref().get(*other) else { unreachable!() };
                    let body = self.m.st().instantiate1(body, param);
                    *other = self.m.with_transparency(crate::meta::Transparency::Default, |m| m.whnf(body))?;
                }
            }
            Ok(prefix)
        })();
        self.m.set_lctx(saved);
        result
    }


}

impl<C: Core> Elab<C> {
    /// Lean's `Expr.inferImplicit n considerRange`: of the first `n` binders of `t`, the explicit ones a later
    /// explicit binder's type, or the result, mentions made implicit.
    pub(super) fn infer_implicit(&mut self, t: Expr, n: usize) -> Expr {
        if n == 0 {
            return t;
        }
        let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) else { return t };
        let b = self.infer_implicit(b, n - 1);
        let bi = if bi == BI::Default && self.loose_in_explicit_domain(b, 0) { BI::Implicit } else { bi };
        self.m.st().pi(x, bi, d, b)
    }

    /// Lean's `hasLooseBVarInExplicitDomain e i (considerRange := true)`.
    fn loose_in_explicit_domain(&self, e: Expr, i: u32) -> bool {
        let st = self.m.st_ref();
        match st.get(e) {
            E::Pi(_, bi, d, b) => (st.has_loose_bvar(d, i) && (bi == BI::Default || self.loose_in_explicit_domain(b, 0)))
                || self.loose_in_explicit_domain(b, i + 1),
            _ => st.has_loose_bvar(e, i),
        }
    }

    /// Lean's `mkProjections` for the structure `s`: per field of its constructor, `s.f : ∀ params (self : s params),
    /// T` valued `fun params self => self.i` (the kernel projection), a theorem for a proof, a definition with
    /// `abbrev` hints otherwise; `self` instance-implicit for a class. The later fields' types mention the earlier
    /// projections. Each declaration is added before the next field is processed; data projections of a non-class
    /// are reducible.
    pub(super) fn mk_projections(&mut self, s: Name, state: &StructureState) -> R<Vec<Name>> {
        let lctx = self.m.lctx();
        self.m.set_lctx(crate::meta::Ctx(0));
        let result = self.mk_projections_in_context(s, state);
        self.m.set_lctx(lctx);
        result
    }

    fn mk_projections_in_context(&mut self, s: Name, state: &StructureState) -> R<Vec<Name>> {
        let class = state.class;
        let Some(info) = self.m.env_get(s).cloned() else { return err("not an inductive type") };
        let Kind::Induct { nparams, ctors, .. } = &info.kind else { return err("not an inductive type") };
        let &[ctor_name] = ctors.as_slice() else {
            return err(format!("cannot generate projections for `{}`, does not have exactly one constructor", self.m.st_ref().names.display(s)));
        };
        let predicate = self.is_inductive_predicate_name(s)?;
        let ctor = self.m.env_get(ctor_name).expect("registered structure constructor").ty;
        let np = *nparams as usize;
        let lvls: Vec<Level> = info.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let (params, mut t) = self.forall_bounded(ctor, np)?;
        if params.len() != np {
            return err(format!("projection generation failed, `{}` is an ill-formed inductive datatype", self.m.st_ref().names.display(s)));
        }
        // The parameters' binder kinds: inferred again but for instance-implicit ones (implicit for a class) and
        // out-parameters (implicit).
        let mut bis = Vec::new();
        for &p in &params {
            let d = self.m.fdecl(self.m.fvar_id(p)).clone();
            let head = self.m.st().app_args(d.ty).0;
            let out = matches!(self.m.st_ref().get(head), E::Const(n, _) if self.m.st_ref().names.display(n) == "outParam");
            bis.push(if d.bi != BI::Inst && !out {
                BI::Default
            } else if d.bi == BI::Inst && class {
                BI::Implicit
            } else {
                d.bi
            });
        }
        let k = self.m.st().cnst(s, &lvls);
        let self_ty = self.m.st().apps(k, &params);
        let sn = self.m.n("self");
        let me = self.m.push_local(sn, self_ty, None, if class { BI::Inst } else { BI::Default }, false);
        let mut args = params;
        args.push(me);
        let mut out = Vec::with_capacity(state.constructor_fields.len());
        for (i, field) in state.constructor_fields.iter().enumerate() {
            let name = field.projection;
            let exporting = self.exporting();
            if self.m.st_ref().names.is_private(name) { self.set_exporting(false); }
            let result = self.with_ref(&field.reference, |el| {
                let failure = |el: &Self, why: &str| {
                    format!("failed to generate projection `{}` for `{}`, {why}", el.m.st_ref().names.display(name), el.m.st_ref().names.display(s))
                };
                let E::Pi(_, _, d, b) = el.m.st_ref().get(t) else { return err(failure(el, "not enough constructor fields")); };
                let overrides = &field.param_overrides;
                if overrides.iter().any(|&(p, _)| p >= np) { return err(failure(el, "too many structure parameter overrides")); }
                let d = el.m.consume_type_annotations(d);
                let is_prop = el.m.is_prop(d)?;
                if predicate && !is_prop {
                    let names = &el.m.st_ref().names;
                    let header = format!("failed to generate projection `{}` for the 'Prop'-valued type `{}`, field must be a proof, but it has type",
                        names.display(name), names.display(s));
                    let parts = vec![crate::meta::msg_data::MsgData::Text(header), crate::meta::msg_data::MsgData::Indent(d)];
                    return Err(crate::meta::Ex::error(el.message_from_parts(parts)));
                }
                let ty = el.m.mk_forall(&args, d)?;
                let ty = el.with_binder_infos(ty, &bis);
                let ty = el.infer_implicit(ty, np);
                let ty = el.update_forall_binder_infos(ty, 0, overrides);
                let pv = el.m.st().proj(s, i as u32, me);
                let value = el.m.mk_lambda(&args, pv)?;
                let value = el.with_lambda_binder_infos(value, &bis);
                let unsafe_ = el.mentions_unsafe(ty) || el.mentions_unsafe(value);
                let kind = match (is_prop, unsafe_) {
                    (true, false) => Kind::Thm { value: value.into(), all: crate::env::Block::Alone },
                    (true, true) => Kind::Opaque { value, all: crate::env::Block::Alone },
                    (false, _) => Kind::Def { value, hints: crate::env::Hints::Abbrev, all: crate::env::Block::Alone, partial: false },
                };
                let c = Const { name, lparams: info.lparams.clone(), ty, kind, unsafe_ };
                let tags: &[&str] = match (!is_prop && !class, field.protected) {
                    (true, true) => &["reducible", "protected"],
                    (true, false) => &["reducible"],
                    (false, true) => &["protected"],
                    (false, false) => &[],
                };
                el.add_structure_derived(c, tags)?;
                let rec = crate::record::Record::Projection { name, ctor: ctor_name, nparams: *nparams, i: i as u32, from_class: class };
                el.m.add_entry(&rec);
                el.effects.entries.push(rec);
                let pf = el.m.st().cnst(name, &lvls);
                let proj = el.m.st().apps(pf, &args);
                Ok(el.m.st().instantiate1(b, proj))
            });
            self.set_exporting(exporting);
            t = result?;
            out.push(name);
        }
        Ok(out)
    }

    /// Lean's `mkCoercionToCopiedParent`: substitute the child projections for the parent's
    /// constructor fields and reduce the result to field normal form.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn add_copied_parent_projection(
        &mut self, s: Name, proj: Name, parent: Name, terms: [Expr; 2], fields: &[Name], ancestors: &[Name],
        class: bool,
    ) -> R<()> {
        let info = self.m.env_get(s).cloned().expect("a structure");
        let universes: Vec<_> = info.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let saved = self.m.lctx();
        let r = (|| {
            let (params, _) = self.m.forall_telescope_reducing(info.ty)?;
            let h = self.m.st().cnst(s, &universes);
            let source_ty = self.m.st().apps(h, &params);
            let name = self.m.n("self");
            let source = self.m.push_local(name, source_ty, None, BI::Default, false);
            let mut binders = params.clone();
            binders.push(source);
            let mut args = params.clone();
            for &field in fields {
                let head = self.m.st().cnst(field, &universes);
                args.push(self.m.st().apps(head, &binders));
            }
            let [ty, value] = terms;
            let ty = self.m.st().beta(ty, &args);
            let ty = self.reduce_field_projs(ty, ancestors);
            let ty = self.eta_struct_reduce(ty, ancestors)?;
            let is_prop = self.m.is_prop(ty)?;
            let mut ty = self.m.mk_forall(&[source], ty)?;
            let instance = class && self.m.info().classes.contains_key(&parent);
            if instance {
                ty = self.with_binder_infos(ty, &[BI::Inst]);
            }
            let ty = self.m.mk_forall(&params, ty)?;
            let ty = self.infer_implicit(ty, params.len());
            let value = self.m.st().beta(value, &args);
            let value = self.reduce_field_projs(value, ancestors);
            let value = self.eta_struct_reduce(value, ancestors)?;
            let value = self.m.mk_lambda(&binders, value)?;
            let kind = match (is_prop, info.unsafe_) {
                (true, false) => Kind::Thm { value: value.into(), all: Block::Alone },
                (true, true) => Kind::Opaque { value, all: Block::Alone },
                (false, _) => Kind::Def { value, hints: crate::env::Hints::Abbrev, all: Block::Alone, partial: false },
            };
            let tags: &[&str] = if !is_prop && !instance { &["reducible"] } else { &[] };
            let c = Const { name: proj, lparams: info.lparams.clone(), ty, kind, unsafe_: info.unsafe_ };
            self.add_structure_derived(c, tags)?;
            if !is_prop {
                self.compile_later(&[proj]);
                self.lean_meta_compile()?;
            }
            let rec = crate::record::Record::AuxParentProjection { name: proj, nparams: params.len() as u32, from_class: instance };
            self.m.add_entry(&rec);
            self.effects.entries.push(rec);
            Ok(())
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `t` with its first binders' kinds `bis`.
    fn with_binder_infos(&mut self, t: Expr, bis: &[BI]) -> Expr {
        let Some((&bi, rest)) = bis.split_first() else { return t };
        let E::Pi(x, _, d, b) = self.m.st_ref().get(t) else { return t };
        let b = self.with_binder_infos(b, rest);
        self.m.st().pi(x, bi, d, b)
    }

    /// `t` with binder at index `idx` updated to `bi` for each `(idx, bi)` in `ovs` (`updateForallBinderInfos`).
    fn update_forall_binder_infos(&mut self, t: Expr, pos: usize, ovs: &[(usize, BI)]) -> Expr {
        if ovs.iter().all(|&(idx, _)| idx < pos) {
            return t;
        }
        let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) else { return t };
        let new_bi = ovs.iter().find(|&&(idx, _)| idx == pos).map_or(bi, |&(_, b)| b);
        let b = self.update_forall_binder_infos(b, pos + 1, ovs);
        self.m.st().pi(x, new_bi, d, b)
    }

    fn with_lambda_binder_infos(&mut self, t: Expr, bis: &[BI]) -> Expr {
        let Some((&bi, rest)) = bis.split_first() else { return t };
        let E::Lam(x, _, d, b) = self.m.st_ref().get(t) else { return t };
        let b = self.with_lambda_binder_infos(b, rest);
        self.m.st().lam(x, bi, d, b)
    }
}

impl<C: Core> Elab<C> {
    /// Elaborate the flat constructor in the original field telescope. The structure constructor takes
    /// its stored fields, while the flat constructor binds every non-parent field in declaration order.
    pub(super) fn mk_flat_ctor(&mut self, s: Name, state: &StructureState, context: &StructureParameters) -> R<Const> {
        let ctor = state.view.ctor;
        let lparams = self.m.env_get(s).expect("published structure").lparams.clone();
        let levels: Vec<_> = lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let saved = self.m.lctx();
        self.m.set_lctx(state.field_context);
        let result = (|| {
            let mut value = self.m.st().cnst(ctor, &levels);
            for &id in &context.parameters {
                let parameter = self.m.st().fvar(id);
                value = self.m.st().app(value, parameter);
            }
            for field in &state.constructor_fields {
                value = self.m.st().app(value, field.local);
            }
            value = self.expand_structure_parents(value, &state.parent_locals)?;
            for &field in state.ordinary_fields.iter().rev() {
                let id = self.m.fvar_id(field);
                let decl = self.m.fdecl(id);
                let (name, bi, ty) = (self.m.st_ref().names.erase_macro_scopes(decl.name), decl.bi, decl.ty);
                let ty = if let Some(&tactic) = state.resolved_tactics.get(&name) {
                    let u = self.m.get_level(ty)?;
                    let tac = self.m.st().cnst(tactic, &[]);
                    self.mk_const_app("autoParam", &[u], &[ty, tac])
                } else { ty };
                let ty = self.expand_structure_parents(ty, &state.parent_locals)?;
                let body = self.m.st().abstract_fvars(value, &[id]);
                value = self.m.st().lam(name, bi, ty, body);
            }
            let body = self.m.st().abstract_fvars(value, &context.inductives);
            let body = self.m.st().instantiate_rev(body, &context.constants);
            let value = self.m.mk_binding(true, &context.parameters, body, false)?;
            let ancestors: Vec<_> = state.ancestors.iter().map(|a| a.s).collect();
            let value = self.reduce_field_projs(value, &ancestors);
            let value = self.eta_struct_reduce(value, &ancestors)?;
            let ty = self.m.infer(value)?;
            let ty = self.m.instantiate_mvars(ty);
            let ty = self.infer_implicit(ty, context.parameters.len());
            let name = self.m.st().names.str_scoped(ctor, "_flat_ctor");
            let unsafe_ = self.mentions_unsafe(ty) || self.mentions_unsafe(value);
            Ok(Const { name, lparams, ty, kind: Kind::Def { value, hints: crate::env::Hints::Abbrev, all: crate::env::Block::Alone, partial: false }, unsafe_ })
        })();
        self.m.set_lctx(saved);
        result
    }

    /// Lean's `reduceFieldProjs`: applications of projection functions of the structures `ancestors` to their
    /// constructors reduced to the field, bottom-up, each result visited again. As `Meta.transform` rebuilds binders
    /// with `mkLambdaFVars`/`mkForallFVars`, whose `mkBinding` head-beta-reduces each binder type, lambda and forall
    /// binder types come out head-beta-reduced (a `let`'s type does not: `mkLetFVars` keeps it).
    pub(super) fn reduce_field_projs(&mut self, e: Expr, ancestors: &[Name]) -> Expr {
        self.reduce_parent_projs(e, ProjectionParents::Constructors(ancestors))
    }

    fn reduce_parent_projs(&mut self, e: Expr, parents: ProjectionParents<'_>) -> Expr {
        let e = self.m.instantiate_mvars(e);
        self.reduce_field_projs_go(e, parents, &mut rustc_hash::FxHashMap::default())
    }

    fn reduce_field_projs_go(&mut self, e: Expr, ancestors: ProjectionParents<'_>, cache: &mut rustc_hash::FxHashMap<Expr, Expr>) -> Expr {
        if let Some(&r) = cache.get(&e) {
            return r;
        }
        let r = match self.m.st_ref().get(e) {
            E::App(..) => {
                let (f, mut args) = self.m.st_ref().app_args(e);
                let f = self.reduce_field_projs_go(f, ancestors, cache);
                for arg in &mut args {
                    *arg = self.reduce_field_projs_go(*arg, ancestors, cache);
                }
                match self.field_proj_step(f, &args, ancestors) {
                    Some(r) => self.reduce_field_projs_go(r, ancestors, cache),
                    None => self.m.st().apps(f, &args),
                }
            }
            E::Lam(x, bi, t, b) => {
                let t = self.reduce_field_projs_go(t, ancestors, cache);
                let t = self.m.st().head_beta(t);
                let b = self.reduce_field_projs_go(b, ancestors, cache);
                self.m.st().lam(x, bi, t, b)
            }
            E::Pi(x, bi, t, b) => {
                let t = self.reduce_field_projs_go(t, ancestors, cache);
                let t = self.m.st().head_beta(t);
                let b = self.reduce_field_projs_go(b, ancestors, cache);
                self.m.st().pi(x, bi, t, b)
            }
            E::Let(x, t, v, b, nd) => {
                let t = self.reduce_field_projs_go(t, ancestors, cache);
                let v = self.reduce_field_projs_go(v, ancestors, cache);
                let b = self.reduce_field_projs_go(b, ancestors, cache);
                self.m.st().mk(E::Let(x, t, v, b, nd))
            }
            E::MData(kv, x) => {
                let x = self.reduce_field_projs_go(x, ancestors, cache);
                self.m.st().mk(E::MData(kv, x))
            }
            E::Proj(n, i, x) => {
                let x = self.reduce_field_projs_go(x, ancestors, cache);
                self.m.st().mk(E::Proj(n, i, x))
            }
            _ => e,
        };
        cache.insert(e, r);
        r
    }

    /// `f args` reduced when `f` is a projection function of one of `ancestors` and its structure argument a full
    /// application of the constructor. Apply any remaining arguments to the selected field as in `mkAppN`.
    fn field_proj_step(&mut self, f: Expr, args: &[Expr], parents: ProjectionParents<'_>) -> Option<Expr> {
        let E::Const(c, _) = self.m.st_ref().get(f) else { return None };
        let p = self.m.info().projections.get(&c)?;
        let Some(Kind::Ctor { induct, nparams, nfields, .. }) = self.m.find(p.ctor).map(|k| k.kind.clone()) else { return None };
        let mut major = *args.get(p.nparams as usize)?;
        match parents {
            ProjectionParents::Constructors(names) => {
                if !names.contains(&induct) { return None; }
            }
            ProjectionParents::FieldTelescope(fields) => {
                let parent = fields.iter().find(|field| field.s == induct)?.local?;
                if major == parent {
                    major = self.m.fdecl(self.m.fvar_id(parent)).val.unwrap_or(major);
                }
            }
        }
        let (h, margs) = self.m.st_ref().app_args(major);
        if !matches!(self.m.st_ref().get(h), E::Const(k, _) if k == p.ctor) || margs.len() != (nparams + nfields) as usize {
            return None;
        }
        let field = *margs.get((p.nparams + p.i) as usize)?;
        Some(self.m.st().apps(field, &args[p.nparams as usize + 1..]))
    }
}
