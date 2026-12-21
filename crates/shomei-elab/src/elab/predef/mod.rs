//! Definitions from elaborated bodies to kernel constants (Lean's `Elab/PreDefinition`): `addPreDefinitions`
//! splits a command's pre-definitions into cliques of mutual recursion and adds each clique as Lean does.
use super::decl::{AuxDecl, AuxKind, DeclKind, Elaborated, PreDefGroup};
use super::decl::PreDefRealization::{Enable, SaveOptions};
use super::Elab;
use super::lean_meta::traces::Part;
use crate::core::Core;
use crate::env::{Block, Const, Hints, Kind};
use crate::expr::{E, Expr};
use crate::meta::{Ctx, R, err};
use crate::name::Name;
use crate::syntax::Syntax;

pub mod dev;
mod eqn_types;
mod eqns;
pub(super) use eqns::EquationViews;
mod args_packer;
pub(in crate::elab) mod decreasing;
pub(in crate::elab) mod fixed_params;
mod fixpoint_induct;
pub(super) mod fun_ind;
mod guess_lex;
mod match_eqs;
mod match_rewrite;
mod matcher_app;
mod monotonicity;
mod nested_proofs;
pub(in crate::elab) mod partial_fixpoint;
mod inhabitant;
mod pprod;
mod smart_unfolding;
mod structural;
pub(super) mod termination;
mod wf;
mod wf_preprocess;
mod util;

pub use matcher_app::MatcherApp;

/// Lean's `ComputeKind` for a declaration.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum ComputeKind {
    #[default]
    Regular,
    Meta,
    Noncomputable,
}

/// The modifiers of a definition that decide how it is added (Lean's `Modifiers`).
#[derive(Clone, Debug, Default)]
pub struct Modifiers {
    pub compute_kind: ComputeKind,
    pub unsafe_: bool,
    pub partial: bool,
    pub nonrec: bool,
    /// The attribute instances, as written.
    pub attrs: Vec<Syntax>,
    /// The doc comment (`docString?`), which `addPreDefDocs` adds once the definition is compiled.
    pub doc: Option<Syntax>,
}

/// A `termination_by` clause (Lean's `TerminationBy`).
#[derive(Clone, Debug)]
pub struct TerminationBy {
    pub ref_: Syntax,
    pub structural: bool,
    /// The variables bound before `=>`.
    pub vars: Vec<Syntax>,
    pub body: Syntax,
}

/// The termination hints of a definition (Lean's `TerminationHints`).
#[derive(Clone, Debug)]
pub struct TerminationHints {
    pub ref_: Syntax,
    /// `termination_by?`.
    pub by_q: Option<Syntax>,
    pub by: Option<TerminationBy>,
    /// `partial_fixpoint`, `inductive_fixpoint` or `coinductive_fixpoint`.
    pub partial_fixpoint: Option<Syntax>,
    pub decreasing_by: Option<Syntax>,
    /// The number of parameters after the `:`.
    pub extra_params: usize,
}

impl TerminationHints {
    pub fn none() -> TerminationHints {
        TerminationHints { ref_: Syntax::missing(), by_q: None, by: None, partial_fixpoint: None, decreasing_by: None, extra_params: 0 }
    }
    pub fn is_none(&self) -> bool {
        self.by_q.is_none() && self.by.is_none() && self.partial_fixpoint.is_none() && self.decreasing_by.is_none()
    }
}

/// A definition whose value may refer to itself and to the other definitions of its command as constants
/// (Lean's `PreDefinition`).
#[derive(Clone, Debug)]
pub struct PreDef {
    pub ref_: Syntax,
    pub kind: DeclKind,
    /// Whether this declaration itself is an `example`.
    pub example: bool,
    pub lparams: Vec<Name>,
    pub modifiers: Modifiers,
    pub name: Name,
    pub binders: Syntax,
    pub num_section_vars: usize,
    pub ty: Expr,
    pub value: Expr,
    pub termination: TerminationHints,
}

impl<C: Core> Elab<C> {
    /// Lean's `ensureNoUnassignedMVarsAtPreDef`: when the errors of `p`'s unassigned metavariables are logged, its value
    /// becomes `sorry`, and the command aborts if its type still has some. Metavariables without error info reach
    /// `addDecl` in file builds.
    fn ensure_no_unassigned_mvars_at_pre_def(&mut self, p: &mut PreDef) -> R<()> {
        let unassigned = |me: &Self, p: &PreDef| me.m.st_ref().ex.has_mvar(p.ty) || me.m.st_ref().ex.has_mvar(p.value);
        if unassigned(self, p) {
            let mut pending = self.m.get_mvars(p.ty);
            pending.extend(self.m.get_mvars(p.value));
            if self.log_unassigned_using_error_infos(&pending, None)? {
                let (reference, ty) = (p.ref_.clone(), p.ty);
                p.value = self.with_ref(&reference, |me| me.mk_labeled_sorry(ty, true, true))?;
                if unassigned(self, p) {
                    return Err(crate::meta::Ex::abort());
                }
            }
        }
        if !self.in_file && (self.m.st_ref().ex.has_any_mvar(p.ty) || self.m.st_ref().ex.has_mvar(p.value)) {
            return err(format!("declaration {} has unassigned metavariables", self.m.st_ref().names.display(p.name)));
        }
        if self.m.st_ref().has_fvar(p.ty) || self.m.st_ref().has_fvar(p.value) {
            let mut names = Vec::new();
            let mut seen = rustc_hash::FxHashSet::default();
            let mut stack = vec![p.ty, p.value];
            while let Some(e) = stack.pop() {
                if !self.m.st_ref().has_fvar(e) || !seen.insert(e) {
                    continue;
                }
                match self.m.st_ref().get(e) {
                    E::FVar(x) => names.push(self.m.st_ref().names.display(self.m.fdecl(x).name)),
                    E::App(f, a) => stack.extend([f, a]),
                    E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                    E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                    E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                    _ => {}
                }
            }
            names.sort();
            names.dedup();
            return err(format!("elaborated term of {} mentions free variables {}", self.m.st_ref().names.display(p.name), names.join(", ")));
        }
        Ok(())
    }

    /// Lean's `checkAllDeclNamesDistinct`: two declarations of the block with one user name (a private one counting
    /// as its user name) are an error, logged at the first and thrown at the second.
    fn check_all_decl_names_distinct(&mut self, preds: &[PreDef]) -> R<()> {
        let mut names: rustc_hash::FxHashMap<Name, Syntax> = Default::default();
        for p in preds {
            let user = self.private_to_user(p.name);
            if let Some(dup) = names.get(&user).cloned() {
                let msg = format!("`mutual` block contains two declarations of the same name `{}`", self.m.st_ref().names.display(user));
                self.log_at(&dup, super::log::Severity::Error, msg.clone().into())?;
                return self.with_ref(&p.ref_, |_| err(msg));
            }
            names.insert(user, p.ref_.clone());
        }
        Ok(())
    }

    /// Lean's `ensureReservedNameAvailable`: the reserved name `decl.suffix` is not declared already.
    pub(super) fn ensure_reserved_name_available(&mut self, decl: Name, suffix: &str) -> R<()> {
        let reserved = self.m.st().names.str(decl, suffix);
        if self.m.find(reserved).is_some() {
            use crate::meta::msg_data::MsgData;
            return self.throw_msg(crate::md!["failed to declare `", MsgData::ConstName(decl), "` because `", MsgData::Name(reserved), "` has already been declared"]);
        }
        Ok(())
    }

    /// Lean's `ensureEqnReservedNamesAvailable`: the names of `decl`'s equation theorems.
    pub(super) fn ensure_eqn_reserved_names_available(&mut self, decl: Name) -> R<()> {
        for suffix in ["eq_unfold", "eq_def", "eq_1"] {
            self.ensure_reserved_name_available(decl, suffix)?;
        }
        Ok(())
    }

    /// Lean's `addPreDefinitions`: add the definitions of a command, clique by clique in dependency order. Every
    /// constant made goes through `add_aux_decl` except the declaration being elaborated (`decl_name`), which is
    /// returned. It runs in the exporting context the bodies were elaborated in (`elabMutualDef`'s `withoutExporting
    /// (when := …)` covers both), so in a `module` file the recursion of an exposed definition sees only exposed
    /// bodies.
    pub fn add_pre_definitions(&mut self, preds: Vec<PreDef>) -> R<Elaborated> {
        self.with_public_def_view(|me| me.add_pre_definitions_core(preds))
    }

    fn add_pre_definitions_core(&mut self, preds: Vec<PreDef>) -> R<Elaborated> {
        // `elabMutualDef`'s `checkAllDeclNamesDistinct` on `MutualClosure.main`'s pre-definitions, `let rec`s and `where`
        // declarations included.
        self.check_all_decl_names_distinct(&preds)?;
        // Generalizing the predefinition types can turn a postponed universe equality into a definite failure.
        self.finish_universe_constraints(true)?;
        let target = self.decl_name;
        if self.m.opts().trace_definition_body {
            let lctx = self.m.lctx();
            self.m.set_lctx(Ctx(0));
            let result = preds.iter().try_for_each(|p| {
                self.capture_trace("Elab.definition.body", &[
                    Part::Name(p.name), Part::Text(" : "), Part::Expr(p.ty),
                    Part::Text(" :=\n"), Part::Expr(p.value),
                ])
            });
            self.m.set_lctx(lctx);
            result?;
        }
        let mut preds = preds;
        for p in preds.iter_mut() {
            p.ty = self.m.instantiate_mvars(p.ty);
            p.value = self.m.instantiate_mvars(p.value);
            self.ensure_no_unassigned_mvars_at_pre_def(p)?;
            p.value = self.recover_predef_levels(p.name, p.value)?;
        }
        let preds = self.beta_reduce_let_rec_apps(preds);
        // Lifted declarations inherit the enclosing definition's compute kind.
        for p in &preds {
            if p.name != target {
                self.mark_compute_kind(p.name, p.modifiers.compute_kind);
            }
        }
        let mut out = None;
        let mut groups = Vec::new();
        for clique in self.partition_pre_defs(&preds) {
            let clique: Vec<PreDef> = clique.into_iter().map(|i| preds[i].clone()).collect();
            let members = clique.iter().map(|p| (p.name, p.modifiers.attrs.clone())).collect();
            let docs = clique.iter().filter_map(|p| p.modifiers.doc.clone().map(|d| (p.name, d, p.binders.clone()))).collect();
            let mut group = PreDefGroup { members, docs, ..Default::default() };
            if clique.len() == 1 && !self.mentions_any(clique[0].value, &[clique[0].name]) {
                let mut p = clique.into_iter().next().unwrap();
                // The declaration may refer to a different member of the original mutual block.
                p.value = self.erase_rec_app_syntax(p.value);
                group.realizations.extend([SaveOptions(p.name), Enable(p.name)]);
                let hints = p.termination.clone();
                self.ensure_eqn_reserved_names_available(p.name)?;
                // `addNonRec` under `withRef preDef.ref`.
                let reference = p.ref_.clone();
                if let Some(e) = self.with_ref(&reference, |me| me.add_non_rec(p, target, Block::Alone, true, true, true))? {
                    out = Some(e);
                }
                self.warn_unused_termination_hints(&hints, "not recursive")?;
            } else if clique.iter().any(|p| p.modifiers.unsafe_) {
                // The clique's declarations under `withRef preDefs[0].ref`, as `addAndCompileUnsafe` and the recursion
                // compilers add them.
                let reference = clique[0].ref_.clone();
                if let Some(e) = self.with_ref(&reference, |me| me.add_and_compile_unsafe(&clique, target))? {
                    out = Some(e);
                }
                for p in &clique { self.warn_unused_termination_hints(&p.termination, "unsafe")?; }
            } else if clique.iter().any(|p| p.modifiers.partial) {
                for p in &clique {
                    group.realizations.extend([SaveOptions(p.name), Enable(p.name)]);
                }
                if let Some(e) = self.add_partial(&clique, target)? {
                    out = Some(e);
                }
                for p in &clique { self.warn_unused_termination_hints(&p.termination, "partial")?; }
            } else {
                let mut clique = clique;
                let marker = self.m.n("_recApp");
                for predef in &mut clique {
                    predef.value = self.m.st().hoist_app_annotation(predef.value, marker);
                }
                // `ensureFunIndReservedNamesAvailable`, before the recursion compilers' error recovery.
                for p in &clique {
                    let reference = p.ref_.clone();
                    self.with_ref(&reference, |me| me.ensure_reserved_name_available(p.name, "induct"))?;
                }
                let reference = clique[0].ref_.clone();
                self.with_ref(&reference, |me| me.ensure_reserved_name_available(clique[0].name, "mutual_induct"))?;
                let provisional = self.m.aux_len();
                let result = match self.elab_recursive_clique(&clique, target, &mut group) {
                    Ok(result) => { group.recursive = true; result },
                    Err(ex) => {
                        group.realizations.clear();
                        group.packed = None;
                        // The functions' axioms the recursion compilers added are theirs alone (`withRecFunsAsAxioms`,
                        // `wfRecursion`'s `withoutModifyingEnv`): the recovery's declarations are found, not them.
                        self.m.truncate_aux(provisional);
                        self.log_exception(ex)?;
                        self.recover_recursive_clique(&clique, target)?
                    }
                };
                if result.is_some() { out = result; }
            }
            // Each clique enables its realizations before the next clique in the block elaborates
            // (`addPreDefinitions` runs cliques in order), so later cliques can realize constants
            // (such as `congr_simp`) for earlier cliques.
            for action in &group.realizations {
                if let Enable(name) = *action {
                    self.enable_realization_context(name);
                }
            }
            group.compile_end = self.compile_queue.len();
            groups.push(group);
        }
        match out {
            Some(mut e) => { e.groups = groups; Ok(e) },
            None => err(format!("the command does not define {}", self.m.st_ref().names.display(target))),
        }
    }

    fn elab_recursive_clique(&mut self, clique: &[PreDef], target: Name, group: &mut PreDefGroup) -> R<Option<Elaborated>> {
        if clique.len() > 1 { self.check_codomains_level(clique)?; }
        self.check_termination_by_hints(clique)?;
        let measures = self.elab_termination_by_hints(clique)?;
        let structural = clique.iter().any(|p| matches!(&p.termination.by, Some(b) if b.structural));
        let wf = clique.iter().any(|p| matches!(&p.termination.by, Some(b) if !b.structural) || p.termination.decreasing_by.is_some());
        if structural {
            self.structural_recursion(clique, &measures, target, group)
        } else if clique.iter().any(|p| p.termination.partial_fixpoint.is_some()) {
            self.partial_fixpoint(clique, target, group)
        } else if wf {
            self.wf_recursion(clique, measures, target, group)
        } else {
            // `orelseMergeErrors` at the first pre-definition: the structural candidate's environment and assignments
            // are discarded before the well-founded attempt.
            let reference = clique[0].ref_.clone();
            self.with_ref(&reference, |me| {
                let saved = me.save_elab();
                let lctx = me.m.lctx();
                match me.structural_recursion(clique, &measures, target, group) {
                    Ok(r) => Ok(r),
                    Err(ex) if ex.is_error() => {
                        let Ok(structural) = ex.into_error() else { unreachable!("an error") };
                        group.realizations.clear();
                        group.packed = None;
                        me.restore_elab(&saved);
                        me.m.set_lctx(lctx);
                        match me.wf_recursion(clique, measures, target, group) {
                            Ok(result) => Ok(result),
                            Err(ex) if ex.is_error() => {
                                let Ok(well_founded) = ex.into_error() else { unreachable!("an error") };
                                use crate::meta::msg_data::MsgData;
                                let names = clique.iter().enumerate().flat_map(|(i, p)| {
                                    (i != 0).then_some(MsgData::Line).into_iter().chain([MsgData::Name(p.name)])
                                }).collect();
                                me.throw_msg(crate::md!("fail to show termination for",
                                    MsgData::indent_d(MsgData::Compose(names)), "\nwith errors\n",
                                    MsgData::Captured(structural), MsgData::Line, MsgData::Line,
                                    MsgData::Captured(well_founded)))
                            }
                            Err(ex) => Err(ex),
                        }
                    }
                    Err(ex) => Err(ex),
                }
            })
        }
    }

    /// A failed recursive definition still supplies declarations to subsequent commands.
    /// `addAndCompilePartial` retains executable mutual code when compilation succeeds.
    fn recover_recursive_clique(&mut self, clique: &[PreDef], target: Name) -> R<Option<Elaborated>> {
        let definitions = clique.iter().all(|p| matches!(p.kind, DeclKind::Def | DeclKind::Instance))
            || clique.iter().all(|p| p.kind == DeclKind::Abbrev);
        if !definitions && !clique.iter().all(|p| p.kind == DeclKind::Theorem) { return Ok(None); }
        let saved = self.save_elab();
        let lctx = self.m.lctx();
        if definitions {
            let compiled_groups = self.compile_queue.len();
            let scope = self.scope.options.clone();
            let async_ = self.m.opts().elab_async;
            self.scope.options.push(("Elab.async".into(), "false".into()));
            self.m.opts_mut().elab_async = false;
            let attempt = self.publish_partial_clique(clique, target, true).and_then(|result| {
                self.compile_recovery(compiled_groups)?;
                Ok(result)
            });
            self.m.opts_mut().elab_async = async_;
            self.scope.options = scope;
            if let Ok(r) = attempt { return Ok(r); }
            self.restore_elab(&saved);
            self.m.set_lctx(lctx);
        }
        let attempt = (|| -> R<_> {
            let mut out = None;
            for p in clique {
                if self.m.env_get(p.name).is_some() { continue; }
                let value = self.mk_sorry(p.ty, true)?;
                let kind = if p.kind == DeclKind::Theorem { DeclKind::Theorem } else { DeclKind::Abbrev };
                let q = PreDef { value, kind, ..p.clone() };
                if let Some(elab) = self.add_decl_non_rec(q, target, Block::Alone, false)? { out = Some(elab); }
            }
            Ok(out)
        })();
        match attempt {
            Ok(out) => Ok(out),
            Err(_) => {
                self.restore_elab(&saved);
                self.m.set_lctx(lctx);
                Ok(None)
            }
        }
    }

    /// Lean's `checkCodomainsLevel` compares the result at each value's lambda arity.
    /// A function-valued result is part of the codomain even when its type has more binders.
    fn check_codomains_level(&mut self, clique: &[PreDef]) -> R<()> {
        let base = self.m.lctx();
        let result = (|| {
            let arity = |me: &Self, mut value| {
                let mut count = 0;
                while let E::Lam(_, _, _, body) = me.m.st_ref().get(value) {
                    count += 1;
                    value = body;
                }
                count
            };
            let first = &clique[0];
            let (_, lhs) = self.forall_bounded(first.ty, arity(self, first.value))?;
            let u = self.m.get_level(lhs)?;
            let sort = self.m.st().sort(u);
            let outer = self.m.lctx();
            for p in &clique[1..] {
                let (_, rhs) = self.forall_bounded(p.ty, arity(self, p.value))?;
                let v = self.m.get_level(rhs)?;
                let other = self.m.st().sort(v);
                if !self.m.is_def_eq(sort, other)? {
                    use crate::meta::msg_data::MsgData;
                    let lhs_type = self.m.infer(lhs)?;
                    let rhs_type = self.m.infer(rhs)?;
                    self.scope.options.push(("pp.sanitizeNames".into(), "false".into()));
                    let error = self.throw_msg(crate::md![
                        "invalid mutual definition, result types must be in the same universe level, resulting type for `",
                        MsgData::Name(first.name), "` is", MsgData::Indent(lhs), " : ", lhs_type, "\nand for `",
                        MsgData::Name(p.name), "` is", MsgData::Indent(rhs), " : ", rhs_type,
                    ]);
                    self.scope.options.pop();
                    return error;
                }
                self.m.set_lctx(outer);
            }
            Ok(())
        })();
        self.m.set_lctx(base);
        result
    }

    /// Lean's `structuralRecursion` without termination hints; returns the target if the clique defines it.
    fn structural_recursion(&mut self, clique: &[PreDef], measures: &[Option<termination::TerminationMeasure>], target: Name, group: &mut PreDefGroup) -> R<Option<Elaborated>> {
        let mut out = None;
        let nr = self.structural_non_rec(clique, measures)?;
        // `reportTermMeasure`.
        for (p, &pos) in clique.iter().zip(&nr.rec_arg_pos) {
            if let Some(by_q) = &p.termination.by_q {
                self.report_termination_measure(&p.ref_, Some(by_q), p.value, p.value, Some(pos), p.termination.extra_params)?;
            }
        }
        let names: Vec<Name> = clique.iter().map(|p| p.name).collect();
        let info = std::rc::Rc::new(fun_ind::RecEqnInfo::Structural { decl_names: names.clone(), rec_arg_pos: nr.rec_arg_pos.clone(), perms: nr.perms.clone() });
        let all = Block::of(names[0], names.clone());
        for mut p in nr.preds {
            p.value = self.erase_rec_app_syntax(p.value);
            if let Some(e) = self.add_non_rec(p, target, all.clone(), true, false, false)? {
                out = Some(e);
            }
        }
        self.add_and_compile_partial_rec(clique)?;
        let rec_fns: Vec<(Name, usize)> = clique.iter().zip(&nr.rec_arg_pos).map(|(p, &pos)| (p.name, pos)).collect();
        for (p, &pos) in clique.iter().zip(&nr.rec_arg_pos) {
            if p.kind == DeclKind::Theorem || self.m.is_prop(p.ty)? {
                continue;
            }
            let mut p = p.clone();
            self.clean_pre_def(&mut p, true)?;
            // `registerEqnsInfo` (`Structural.eqnInfoExt`), which functional induction reads.
            self.ensure_eqn_reserved_names_available(p.name)?;
            self.rec_eqn_infos.insert(p.name, info.clone());
            self.m.register_structural_eqn(p.name, crate::env::StructuralEqnInfo {
                lparams: p.lparams.clone(), ty: p.ty, value: p.value, decl_names: names.clone(),
                rec_arg_pos: pos as u32, num_fixed: nr.perms.num_fixed as u32,
                perms: nr.perms.perms.iter().map(|p| p.iter().map(|x| x.map(|k| k as u32)).collect()).collect(),
                rev_deps: nr.perms.rev_deps.iter().map(|ds| ds.iter().map(|d| d.iter().map(|&k| k as u32).collect()).collect()).collect(),
                module: u32::MAX,
            });
            self.pend_entry(crate::record::Record::StructuralRec { name: p.name, rec_arg_pos: pos as u32 });
            let su = self.smart_unfolding_pre_def(&p, &rec_fns)?;
            group.realizations.extend([SaveOptions(su.name), Enable(su.name)]);
            // `addSmartUnfoldingDef`: `addNonRec … (cleanupValue := true)`.
            self.add_non_rec(su, target, Block::Alone, true, false, true)?;
        }
        group.realizations.extend(names.iter().copied().map(SaveOptions));
        group.realizations.extend(names.into_iter().map(Enable));
        Ok(out)
    }

    /// Lean's `wfRecursion` without `wf_preprocess` and without the unfold lemmas it proves eagerly.
    pub(super) fn wf_recursion(&mut self, clique: &[PreDef], measures: Vec<Option<termination::TerminationMeasure>>, target: Name, group: &mut PreDefGroup) -> R<Option<Elaborated>> {
        let mut nr = self.wf_non_rec(clique, measures)?;
        let names: Vec<Name> = clique.iter().map(|p| p.name).collect();
        let info = std::rc::Rc::new(fun_ind::RecEqnInfo::Wf { decl_names: names.clone(), non_rec: nr.unary.name, ap: nr.ap.clone(), perms: nr.perms.clone() });
        let (info_non_rec, info_perms) = (nr.unary.name, nr.perms.clone());
        // `registerEqnsInfo` (`WF.eqnInfoExt`, which functional induction reads), unless the clique is all theorems
        // or all propositions.
        for &n in &names {
            self.ensure_eqn_reserved_names_available(n)?;
        }
        let mut all_props = true;
        for p in clique {
            if !self.m.is_prop(p.ty)? {
                all_props = false;
                break;
            }
        }
        let registered = !clique.iter().all(|p| p.kind == DeclKind::Theorem) && !all_props;
        if registered {
            for &n in &names {
                self.rec_eqn_infos.insert(n, info.clone());
            }
        }
        let mut out = None;
        let single = nr.unary.name == clique[0].name;
        nr.unary.value = self.abstract_nested_proofs_pre_def(&nr.unary, false)?;
        for p in nr.preds.iter_mut() {
            p.value = self.abstract_nested_proofs_pre_def(p, false)?;
        }
        let (unary_name, unary_value) = (nr.unary.name, nr.unary.value);
        let values: Vec<Expr> = nr.preds.iter().map(|p| p.value).collect();
        if let Some(e) = self.add_decl_non_rec(nr.unary, target, Block::Alone, false)? {
            out = Some(e);
        }
        if !single {
            group.packed = Some(unary_name);
            let all = Block::of(names[0], names.clone());
            for p in nr.preds {
                if let Some(e) = self.add_decl_non_rec(p, target, all.clone(), false)? {
                    out = Some(e);
                }
            }
        }
        self.add_and_compile_partial_rec(clique)?;
        // `cleanPreDef`, then the unfolding equations Lean proves eagerly: the unary function's, then each other
        // function's from it.
        let preprocessed = nr.preprocessed;
        let mut unary_pre = nr.unary_pre;
        self.clean_pre_def(&mut unary_pre, false)?;
        let mut clean = Vec::new();
        for p in clique {
            let mut q = p.clone();
            self.clean_pre_def(&mut q, false)?;
            clean.push(q);
        }
        if registered {
            // `registerEqnsInfo`'s entries, of the cleaned definitions.
            let perms = &info_perms;
            for p in &clean {
                self.m.register_wf_eqn(p.name, crate::env::WfEqnInfo {
                    lparams: p.lparams.clone(), ty: p.ty, value: p.value, decl_names: names.clone(), non_rec: info_non_rec,
                    num_fixed: perms.num_fixed as u32,
                    perms: perms.perms.iter().map(|p| p.iter().map(|x| x.map(|k| k as u32)).collect()).collect(),
                    rev_deps: perms.rev_deps.iter().map(|ds| ds.iter().map(|d| d.iter().map(|&k| k as u32).collect()).collect()).collect(),
                    module: u32::MAX,
                });
                self.pend_entry(crate::record::Record::Tag(crate::record::Tag::WfRec, p.name));
            }
        }
        if !self.m.is_prop(unary_pre.ty)? {
            // `WF.mkUnfoldEq` and `mkBinaryUnfoldEq`, at the reference recursion runs at.
            (|me: &mut Self| -> R<()> {
                let proved = me.wf_mk_unfold_eq(&unary_pre, unary_name, unary_value, unary_value, &preprocessed)?;
                if !proved {
                    me.realize_unfold_eq_statement(&unary_pre)?;
                }
                let pending: Vec<(Name, Expr)> = clean.iter().map(|p| p.name).zip(values.iter().copied()).collect();
                for (p, &v) in clean.iter().zip(&values) {
                    if p.name != unary_name && p.kind != DeclKind::Theorem && !me.m.is_prop(p.ty)? {
                        if proved {
                            me.wf_mk_binary_unfold_eq(p, v, unary_name, &pending)?;
                        } else {
                            me.realize_unfold_eq_statement(p)?;
                        }
                    }
                }
                Ok(())
            })(self)?;
        }
        // `wfRecursion` enables the unary function's realizations before `addPreDefAttributes`
        // marks the user definitions irreducible. For a unary definition these are the same constant.
        if self.in_file {
            self.equation_views.enable(unary_name, &self.m.info().red);
        }
        group.realizations.push(Enable(unary_name));
        group.realizations.extend(names.iter().copied().map(SaveOptions));
        group.realizations.extend(names.iter().rev().copied().map(Enable));
        for p in clique {
            let overridden = p.modifiers.attrs.iter().any(|a| {
                matches!(a.arg(1).head_token(&self.m.st_ref().names).as_str(),
                    "reducible" | "semireducible" | "instance_reducible" | "implicit_reducible")
            });
            if p.kind != DeclKind::Theorem && !overridden {
                let red_before = self.m.info().red.version();
                let prev = self.m.info_mut().red.insert(p.name, crate::info::Red::Irreducible);
                self.m.note_aux_reducibility(p.name, red_before);
                self.note_aux_registration(super::decl::AuxRestore::Red(p.name, prev));
            }
        }
        group.from_unary = true;
        Ok(out)
    }

    /// Lean's `addNonRec`, or with `compile` `addAndCompileNonRec` (code generated unless a theorem or
    /// `noncomputable`): the target is returned, any other definition becomes an auxiliary declaration. With
    /// `cleanup_value`, under `cleanup.letToHave`, a definition's value has its non-dependent `let`s as `have`s
    /// unless it is unsafe, a theorem, an opaque constant or a proof (`letToHaveValue`).
    fn add_non_rec(&mut self, p: PreDef, target: Name, all: Block, cache_proofs: bool, compile: bool, cleanup_value: bool) -> R<Option<Elaborated>> {
        let mut p = p;
        p.value = self.abstract_nested_proofs_pre_def(&p, cache_proofs)?;
        self.let_to_have_type(&mut p)?;
        if cleanup_value && self.m.opts().cleanup_let_to_have && !p.example && !p.modifiers.unsafe_ && !matches!(p.kind, DeclKind::Theorem | DeclKind::Opaque) && !self.m.is_prop(p.ty)? {
            p.value = self.m.let_to_have(p.value)?;
        }
        self.add_decl_non_rec_core(p, target, all, compile)
    }

    /// `letToHaveType`: under `cleanup.letToHave`, the type's non-dependent `let`s as `have`s, except for an example.
    fn let_to_have_type(&mut self, p: &mut PreDef) -> R<()> {
        if self.m.opts().cleanup_let_to_have && !p.example {
            p.ty = self.m.let_to_have(p.ty)?;
        }
        Ok(())
    }

    /// `addNonRec` after `abstractNestedProofs`: `letToHaveType`, then the declaration added.
    fn add_decl_non_rec(&mut self, p: PreDef, target: Name, all: Block, compile: bool) -> R<Option<Elaborated>> {
        let mut p = p;
        self.let_to_have_type(&mut p)?;
        self.add_decl_non_rec_core(p, target, all, compile)
    }

    fn add_decl_non_rec_core(&mut self, p: PreDef, target: Name, all: Block, compile: bool) -> R<Option<Elaborated>> {
        let kind = match p.kind {
            DeclKind::Theorem => AuxKind::Thm,
            DeclKind::Opaque => AuxKind::Opaque,
            DeclKind::Abbrev => AuxKind::Def(Hints::Abbrev),
            DeclKind::Instance if self.m.is_prop(p.ty)? => AuxKind::Thm,
            DeclKind::Def | DeclKind::Instance => AuxKind::Def(Hints::Regular(self.max_height(p.value) + 1)),
        };
        let st = self.m.st_ref();
        let compiled = compile && p.kind != DeclKind::Theorem && p.modifiers.compute_kind != ComputeKind::Noncomputable
            && !st.ex.has_any_mvar(p.ty) && !st.ex.has_any_mvar(p.value);
        if compiled {
            self.compile_predefinition(&[p.name]);
        }
        // `addNonRec`'s `addDecl`, at the pre-definition.
        let decl = AuxDecl { name: p.name, lparams: p.lparams, ty: p.ty, value: p.value, kind, exported: self.aux_export(p.name, kind), unsafe_: p.modifiers.unsafe_, partial: false, check_limit: None, kernel_replacement: None, all };
        self.warn_if_uses_sorry(&p.ref_, &[&decl.constant()])?;
        if p.name == target {
            let target = self.stage_target_predefinition(decl, p.kind);
            self.fork_on_add(kind, compiled);
            return Ok(Some(target));
        }
        let (name, compute_kind) = (p.name, p.modifiers.compute_kind);
        self.push_aux_decl(decl, None, None);
        // `addNonRec`'s compute kind: a `meta` or `noncomputable` clique's auxiliary functions (`_unary`) are too.
        self.mark_compute_kind(name, compute_kind);
        self.fork_on_add(kind, compiled);
        Ok(None)
    }

    /// Install the command's main declaration for later cliques and keep its place in the command's output.
    pub(super) fn stage_target_predefinition(&mut self, decl: AuxDecl, kind: DeclKind) -> Elaborated {
        self.note_decl_kernel(decl.name);
        self.add_preliminary_aux(decl.constant(), decl.exported, crate::meta::aux::Check::Ordinary);
        let hints = match decl.kind {
            AuxKind::Def(hints) => {
                if let Hints::Regular(height) = hints {
                    self.target_height = Some((decl.name, height));
                }
                Some(hints)
            }
            _ => None,
        };
        Elaborated {
            all: decl.all,
            lparams: decl.lparams,
            ty: decl.ty,
            value: decl.value,
            kind,
            aux_before: self.aux_decls.len(),
            hints,
            exported: decl.exported,
            groups: Vec::new(),
        }
    }

    /// Lean's `getRecAppSyntax?` of the annotation `kv`.
    pub(super) fn rec_app_syntax(&mut self, kv: crate::expr::KV) -> Option<Syntax> {
        let key = self.m.n("_recApp");
        match self.m.st_ref().kv_get(kv, key).cloned() {
            Some(crate::expr::KVal::Syntax(stx)) => Some(stx.to_syntax(&mut self.m.st().names)),
            _ => None,
        }
    }

    /// Lean's `mkRecAppWithSyntax`: `e` annotated with the recursive call `stx` and, when it has one, its source position
    /// (`_recAppPos`), so that calls written alike at different places stay distinct (`assignSubsumed` compares the
    /// annotated goals).
    pub(super) fn mk_rec_app_with_syntax(&mut self, e: Expr, stx: &Syntax) -> Expr {
        let source = self.parser_view.as_ref().map_or_else(|| "".into(), |view| view.src.clone());
        let syntax = crate::expr::syntax_value::SyntaxValue::capture(stx, &self.m.st_ref().names, &source);
        let key = self.m.n("_recApp");
        let mut entries = vec![(key, crate::expr::KVal::Syntax(syntax.into()))];
        if let Some(pos) = stx.head_pos() {
            entries.push((self.m.n("_recAppPos"), crate::expr::KVal::Nat(pos.into())));
        }
        let kv = self.m.st().kv(&entries);
        self.m.st().mdata(kv, e)
    }

    /// Lean's `eraseRecAppSyntaxExpr`: discard the annotations used to report recursive calls.
    pub(super) fn erase_rec_app_syntax(&mut self, value: Expr) -> Expr {
        let key = self.m.n("_recApp");
        self.m.st().strip_mdata_if(value, &|st, kv| st.kv_get(kv, key).is_some())
    }

    /// Lean's `Mutual.cleanPreDef`: prepare a recursive body for equation generation.
    fn clean_pre_def(&mut self, p: &mut PreDef, cache: bool) -> R<()> {
        p.value = self.erase_rec_app_syntax(p.value);
        p.value = self.abstract_nested_proofs_pre_def(p, cache)?;
        Ok(())
    }

    /// Lean's `abstractNestedProofs` on a pre-definition: its value's nested proofs as auxiliary lemmas named after
    /// it, except in theorems.
    fn abstract_nested_proofs_pre_def(&mut self, p: &PreDef, cache: bool) -> R<Expr> {
        if p.kind == DeclKind::Theorem {
            return Ok(p.value);
        }
        // `withDeclNameForAuxNaming` outside the body's `withDeclName`: a fresh generator.
        self.with_aux_name_base(p.name, |me| me.with_fresh_aux_names(Vec::new(), |me| me.abstract_nested_proofs(p.value, p.name, cache)))
    }

    /// Lean's `addAndCompilePartial` without code generation: each function an opaque constant whose value is an
    /// inhabitant of its type.
    pub(super) fn add_partial(&mut self, clique: &[PreDef], target: Name) -> R<Option<Elaborated>> {
        for p in clique {
            let t = self.whnf_d(p.ty)?;
            if p.modifiers.partial && !matches!(self.m.st_ref().get(t), crate::expr::E::Pi(..)) {
                let msg = crate::md![format!("invalid use of `partial`, `{}` is not a function", self.m.st_ref().names.display(p.name)), crate::meta::msg_data::MsgData::indent_expr(p.ty)];
                return self.with_ref(&p.ref_, |me| me.throw_msg(msg));
            }
        }
        self.publish_partial_clique(clique, target, false)
    }

    fn publish_partial_clique(&mut self, clique: &[PreDef], target: Name, use_sorry: bool) -> R<Option<Elaborated>> {
        let all = Block::of(clique[0].name, clique.iter().map(|p| p.name).collect());
        let mut out = None;
        for p in clique {
            let saved = self.m.lctx();
            let value = (|| {
                let (xs, ty) = self.m.forall_telescope(p.ty);
                if use_sorry {
                    let sorry = self.with_ref(&p.ref_, |me| me.mk_labeled_sorry(ty, true, true))?;
                    self.m.mk_lambda(&xs, sorry)
                } else {
                    self.mk_inhabitant_for(|| crate::md!["failed to compile 'partial' definition `", crate::meta::msg_data::MsgData::Name(p.name), "`"], &xs, ty)
                }
            })();
            self.m.set_lctx(saved);
            let q = PreDef { kind: DeclKind::Opaque, value: value?, ..p.clone() };
            // `addNonRec` under `withRef preDef.ref`.
            if let Some(e) = self.with_ref(&p.ref_, |me| me.add_non_rec(q, target, all.clone(), true, false, false))? {
                out = Some(e);
            }
        }
        // `addAndCompileUnsafe` under `withRef preDefs[0].ref`.
        let reference = clique[0].ref_.clone();
        self.with_ref(&reference, |me| me.add_and_compile_partial_rec(clique))?;
        Ok(out)
    }

    /// Lean's `betaReduceLetRecApps`: `(fun ..) d` where every argument is an application of a definition of the
    /// command is beta-reduced, so that `let rec` closures disappear before recursion is eliminated.
    fn beta_reduce_let_rec_apps(&mut self, mut preds: Vec<PreDef>) -> Vec<PreDef> {
        let names: Vec<Name> = preds.iter().map(|p| p.name).collect();
        for p in preds.iter_mut() {
            if !self.mentions_any(p.value, &names) {
                continue;
            }
            p.value = self.m.st().replace(p.value, &mut |st, e, _| {
                let (f, args) = st.app_args(e);
                if args.is_empty() || !matches!(st.get(f), E::Lam(..)) {
                    return None;
                }
                let all = args.iter().all(|&a| st.const_name(st.app_fn(a)).is_some_and(|c| names.contains(&c)));
                if !all {
                    return None;
                }
                // Lean revisits the reduct (`.visit`).
                let r = st.head_beta(e);
                Some(beta_visit(st, r, &names))
            });
        }
        preds
    }

    /// Whether `e` mentions one of the constants `names`.
    pub(in crate::elab) fn mentions_any(&self, e: Expr, names: &[Name]) -> bool {
        self.contains_expr(e, |node| matches!(node, E::Const(c, _) if names.contains(&c)))
    }

    /// Whether any subexpression is `sorryAx _ true`.
    pub(crate) fn has_synthetic_sorry(&self, e: Expr) -> bool {
        let sorry = self.m.k().sorry_ax;
        let true_ = self.m.k().bool_true;
        let st = self.m.st_ref();
        self.contains_expr(e, |node| matches!(node, E::App(f, a) if st.is_const_of(a, true_)
            && matches!(st.get(f), E::App(k, _) if st.is_const_of(k, sorry))))
    }

    fn contains_expr(&self, e: Expr, mut p: impl FnMut(E) -> bool) -> bool {
        let st = self.m.st_ref();
        let mut seen = rustc_hash::FxHashSet::default();
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            let node = st.get(e);
            if p(node) { return true; }
            match node {
                E::App(f, a) => stack.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
        false
    }

    /// The constants among `names` that `e` mentions, in the order of Lean's `foldConsts` (first occurrence,
    /// binder domains before bodies, functions before arguments).
    fn used_among(&self, e: Expr, names: &[Name]) -> Vec<Name> {
        let st = self.m.st_ref();
        let mut seen = rustc_hash::FxHashSet::default();
        let mut out: Vec<Name> = Vec::new();
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            match st.get(e) {
                E::Const(c, _) => {
                    if names.contains(&c) && !out.contains(&c) {
                        out.push(c);
                    }
                }
                E::App(f, a) => stack.extend([a, f]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([b, t]),
                E::Let(_, t, v, b, _) => stack.extend([b, v, t]),
                E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
        out
    }

    /// Lean's `partitionPreDefs`: the strongly connected components of the call graph, as `Lean.SCC.scc` orders
    /// them (dependencies first, each component in discovery order), as indices into `preds`.
    fn partition_pre_defs(&self, preds: &[PreDef]) -> Vec<Vec<usize>> {
        let names: Vec<Name> = preds.iter().map(|p| p.name).collect();
        // `foldConsts` with `declName :: successors` lists the successors in reverse first-occurrence order.
        let succs: Vec<Vec<usize>> = preds
            .iter()
            .map(|p| {
                let mut u = self.used_among(p.value, &names);
                u.reverse();
                u.iter().map(|c| names.iter().position(|n| n == c).unwrap()).collect()
            })
            .collect();
        let mut t = Tarjan { index: vec![None; preds.len()], low: vec![0; preds.len()], on_stack: vec![false; preds.len()], stack: Vec::new(), next: 0, sccs: Vec::new() };
        for v in 0..preds.len() {
            if t.index[v].is_none() {
                t.visit(v, &succs);
            }
        }
        t.sccs
    }
}

/// Lean's `Core.transform` with the pre-step of `betaReduceLetRecApps`, from a reduct on.
fn beta_visit(st: &mut crate::env::Store, e: Expr, names: &[Name]) -> Expr {
    st.replace(e, &mut |st, e, _| {
        let (f, args) = st.app_args(e);
        if args.is_empty() || !matches!(st.get(f), E::Lam(..)) {
            return None;
        }
        if !args.iter().all(|&a| st.const_name(st.app_fn(a)).is_some_and(|c| names.contains(&c))) {
            return None;
        }
        let r = st.head_beta(e);
        Some(beta_visit(st, r, names))
    })
}

struct Tarjan {
    index: Vec<Option<usize>>,
    low: Vec<usize>,
    on_stack: Vec<bool>,
    stack: Vec<usize>,
    next: usize,
    sccs: Vec<Vec<usize>>,
}

impl Tarjan {
    fn visit(&mut self, a: usize, succs: &[Vec<usize>]) {
        self.index[a] = Some(self.next);
        self.low[a] = self.next;
        self.next += 1;
        self.stack.push(a);
        self.on_stack[a] = true;
        for &b in &succs[a] {
            match self.index[b] {
                None => {
                    self.visit(b, succs);
                    self.low[a] = self.low[a].min(self.low[b]);
                }
                Some(ib) if self.on_stack[b] => self.low[a] = self.low[a].min(ib),
                _ => {}
            }
        }
        if Some(self.low[a]) == self.index[a] {
            let mut scc = Vec::new();
            loop {
                let b = self.stack.pop().unwrap();
                self.on_stack[b] = false;
                scc.push(b);
                if b == a {
                    break;
                }
            }
            scc.reverse();
            self.sccs.push(scc);
        }
    }
}
