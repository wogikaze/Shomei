//! `let rec` and `where` (Lean's `Elab/LetRec.lean`, and `MutualClosure` in `Elab/MutualDef.lean`): a `let rec` is
//! elaborated with its functions as auxiliary locals and its values registered to be lifted; after the declaration's
//! body, each is closed over the variables it uses and becomes a definition of its own, added with the declaration
//! by `addPreDefinitions`.
use super::decl::{DeclKind, Elaborated};
use super::predef::{Modifiers, PreDef, TerminationHints};
use super::Elab;
use super::info_tree::{Info, Made};
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{Ctx, MKind, R, err};
use crate::name::Name;
use crate::syntax::Syntax;
use rustc_hash::{FxHashMap, FxHashSet};

/// Lean's `LetRecToLift`.
#[derive(Clone)]
pub struct LetRecToLift {
    /// The declaration's identifier (Lean's `ref`).
    pub(crate) ref_: Syntax,
    pub(crate) fvar: u32,
    pub(crate) attrs: Vec<Syntax>,
    pub(crate) decl_name: Name,
    /// The name it is declared with (Lean's `shortDeclName`).
    pub(crate) short: Name,
    /// The doc comment (`docString?`).
    pub(crate) doc: Option<Syntax>,
    pub(crate) lctx: Ctx,
    pub(crate) ty: Expr,
    pub(crate) parent_name: Name,
    pub(crate) val: Expr,
    pub(crate) mvar: u32,
    pub(crate) termination: TerminationHints,
    pub(crate) binders: Syntax,
}

/// The declaration a command defines, as `MutualClosure.main` takes it.
pub(super) struct MainDef {
    /// The declaration's selection reference, its identifier (`PreDefinition.ref`).
    pub ref_: Syntax,
    pub declaration: Syntax,
    pub name: Name,
    pub kind: DeclKind,
    pub example: bool,
    pub header: Expr,
    pub value: Expr,
    pub fun_local: Option<u32>,
    pub var_ids: Vec<u32>,
    /// A theorem's section variables (those of its header), as `withHeaderSecVars` gives them.
    pub used: Option<Vec<u32>>,
    pub user_univs: Vec<Name>,
    pub modifiers: Modifiers,
    pub termination: TerminationHints,
}

/// A local of a closure: fvar, name, binder kind, type, and value for a `let`.
type ClosureDecl = (u32, Name, BI, Expr, Option<Expr>);

/// Lean's `LetRecClosure`.
struct LetRecClosure {
    locals: Vec<ClosureDecl>,
    closed: Expr,
    to_lift: LetRecToLift,
}

struct LetRecDeclView {
    /// The declaration's identifier (Lean's `LetRecDeclView.ref`).
    decl_id: Syntax,
    attrs: Vec<Syntax>,
    short: Name,
    doc: Option<Syntax>,
    decl_name: Name,
    binders: Syntax,
    /// The syntax each parameter is recorded at (`elabBindersEx`).
    binder_ids: Vec<Syntax>,
    ty: Expr,
    mvar: Expr,
    val_stx: Syntax,
    termination: TerminationHints,
}

impl<C: Core> Elab<C> {
    /// Lean's `expandWhereDecls`: `body where decls` as `let rec decls; body` (or `body` when only `where finally`).
    pub(super) fn expand_where_decls(&mut self, where_decls: &Syntax, body: Syntax) -> Syntax {
        let mut decls = Vec::new();
        // `getSepArgs`: the declarations, every other child (a separator is `;` or an empty node).
        for d in where_decls.arg(1).args().iter().step_by(2) {
            if !decls.is_empty() {
                decls.push(Syntax::atom(","));
            }
            decls.push(d.clone());
        }
        if decls.is_empty() {
            return body;
        }
        let null = |me: &Self, v: Vec<Syntax>| Syntax::node(me.k.null, v);
        let head = null(self, vec![Syntax::atom("let"), Syntax::atom("rec")]);
        let decls = Syntax::node(self.k.let_rec_decls, vec![null(self, decls)]);
        Syntax::node(self.k.letrec, vec![head, decls, null(self, vec![]), body])
    }

    /// Lean's `elabLetRec`: the functions as auxiliary locals, their values and then the body elaborated, the values
    /// registered to be lifted; `(fun fs => body) ?f₁ … ?fₙ`, each `?fᵢ` assigned the lifted function's closure later.
    pub(super) fn elab_letrec(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let views = self.let_rec_decl_views(stx)?;
        let saved = self.m.lctx();
        let r = (|| {
            // `withAuxLocalDecls`.
            let mut fvars = Vec::new();
            for v in &views {
                // An auxiliary declaration, no local instance (`withAuxDecl`).
                let x = self.m.push_local_raw(v.short, v.ty, None, BI::Default);
                let id = self.m.fvar_id(x);
                self.register_aux_decl(id, v.decl_name);
                fvars.push(x);
            }
            // `elabLetRecDeclValues`: under `withDeclName`.
            let mut values = Vec::new();
            for v in &views {
                let lctx = self.m.lctx();
                let r = (|| {
                    let mut xs = Vec::with_capacity(v.binder_ids.len());
                    let mut t = v.ty;
                    for id in &v.binder_ids {
                        let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) else { unreachable!("a binder per parameter") };
                        let d = self.cleanup_annotations(d);
                        let h = self.m.push_local(x, d, None, bi, false);
                        // The parameter's new variable, at its binder (`addLocalVarInfo`).
                        self.add_local_var_info(id, h);
                        xs.push(h);
                        t = self.m.st().instantiate1(b, h);
                    }
                    let outer = std::mem::replace(&mut self.decl_name, v.decl_name);
                    // The value in a body node (`mkBodyInfo`), for the unused variables linter.
                    let value = self.with_aux_name_base(v.decl_name, |me| me.with_info_context(
                        |me| {
                            let value = me.elab_ensuring(&v.val_stx, Some(t))?;
                            me.m.mk_lambda(&xs, value)
                        },
                        |_, &e| Made::Node(Info::Body { stx: v.val_stx.clone(), value: Some(e) }),
                        |_| Info::Body { stx: v.val_stx.clone(), value: None },
                    ));
                    self.decl_name = outer;
                    value
                })();
                self.m.set_lctx(lctx);
                values.push(r?);
            }
            let body = self.elab_ensuring(&stx.arg(3), expected)?;
            // `registerLetRecsToLift`: a function a `let rec` registered earlier in the declaration names.
            for v in &views {
                if self.let_recs_to_lift.iter().flatten().any(|l| l.decl_name == v.decl_name) {
                    return self.with_ref(&v.decl_id, |me| err(format!("`{}` has already been declared", me.m.st_ref().names.display(v.decl_name))));
                }
            }
            let lctx = self.m.lctx();
            let mut block = Vec::new();
            for ((v, &x), &value) in views.iter().zip(&fvars).zip(&values) {
                let mut termination = v.termination.clone();
                termination.extra_params = self.head_lambdas(value) - v.binder_ids.len();
                block.push(LetRecToLift {
                    ref_: v.decl_id.clone(),
                    fvar: self.m.fvar_id(x),
                    attrs: v.attrs.clone(),
                    decl_name: v.decl_name,
                    short: v.short,
                    doc: v.doc.clone(),
                    parent_name: self.decl_name,
                    lctx,
                    ty: v.ty,
                    val: value,
                    mvar: self.mvar_id(v.mvar),
                    termination,
                    binders: v.binders.clone(),
                });
            }
            self.let_recs_to_lift.push(block);
            let f = self.m.mk_lambda(&fvars, body)?;
            let mvars: Vec<Expr> = views.iter().map(|v| v.mvar).collect();
            Ok(self.m.st().apps(f, &mvars))
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `mkLetRecDeclView`.
    fn let_rec_decl_views(&mut self, stx: &Syntax) -> R<Vec<LetRecDeclView>> {
        let mut views: Vec<LetRecDeclView> = Vec::new();
        for d in stx.arg(1).arg(0).args() {
            if d.atom_val().is_some() {
                continue;
            }
            let doc = (d.arg(0).nargs() > 0).then(|| d.arg(0).arg(0));
            let attrs = self.elab_attr_instances(d.arg(1).arg(0).arg(1).args())?;
            let decl = d.arg(2).arg(0);
            if decl.kind() == self.k.let_pat_decl {
                return err("patterns are not allowed in 'let rec' expressions");
            }
            if decl.kind() != self.k.let_id_decl && decl.kind() != self.k.let_eqns_decl {
                return err("unsupported let rec declaration");
            }
            let Some(short) = decl.arg(0).arg(0).ident_name() else { return err("'let rec' expressions must be named") };
            let mut decl_name = self.m.st().names.append(self.decl_name, short);
            if self.module_file && !self.exporting() {
                decl_name = self.mk_private_name(decl_name);
            }
            if views.iter().any(|v| v.decl_name == decl_name) {
                let id = decl.arg(0).arg(0);
                return self.with_ref(&id, |me| err(format!("`{}` has already been declared", me.m.st_ref().names.display(decl_name))));
            }
            self.check_not_already_declared(decl_name)?;
            self.add_declaration_ranges(decl_name, &decl, &decl.arg(0).arg(0));
            let binders: Vec<Syntax> = decl.arg(1).args().to_vec();
            // `expandOptType declId optType`.
            let ty_stx = if decl.arg(2).nargs() > 0 { decl.arg(2).arg(0).arg(1) } else { self.hole_from(&decl.arg(0)) };
            let saved = self.m.lctx();
            let r = self.elab_binders_ex_then(&binders, |me, xs| {
                let t = me.elab_type(&ty_stx)?;
                me.register_custom_error_if_mvar(t, &ty_stx, |_| "failed to infer 'let rec' declaration type".into());
                let (ids, xs): (Vec<Syntax>, Vec<Expr>) = xs.into_iter().unzip();
                Ok((me.m.mk_forall(&xs, t)?, ids))
            });
            self.m.set_lctx(saved);
            let (ty, binder_ids) = r?;
            let mvar = self.m.new_mvar(ty, MKind::SyntheticOpaque);
            let val_stx = if decl.kind() == self.k.let_id_decl { decl.arg(4) } else { self.expand_match_alts_into_match(&decl, &decl.arg(3), true) };
            let termination = self.termination_suffix(&d.arg(3))?;
            views.push(LetRecDeclView { decl_id: decl.arg(0).arg(0), attrs, short, doc, decl_name, binders: decl.arg(1), binder_ids, ty, mvar, val_stx, termination });
        }
        Ok(views)
    }

    fn head_lambdas(&self, mut e: Expr) -> usize {
        let mut n = 0;
        loop {
            match self.m.st_ref().get(e) {
                E::Lam(_, _, _, b) => {
                    n += 1;
                    e = b;
                }
                E::MData(_, b) => e = b,
                _ => return n,
            }
        }
    }

    /// The `let rec` functions registered so far, in Lean's `letRecsToLift` order (blocks registered later first).
    fn take_let_recs(&mut self) -> Vec<LetRecToLift> {
        std::mem::take(&mut self.let_recs_to_lift).into_iter().rev().flatten().collect()
    }

    /// Lean's `checkLetRecsToLiftTypes`: no `let rec`'s type uses one of the functions being defined, the first it uses
    /// (`typeHasRecFun`) named as `getFunName` does.
    fn check_let_recs_to_lift_types(&mut self, fun_fvars: &[u32], lrs: &[LetRecToLift]) -> R<()> {
        let rec: FxHashSet<u32> = {
            let st = self.m.st_ref();
            fun_fvars.iter().chain(lrs.iter().map(|l| &l.fvar)).map(|&x| st.fvar_root(x)).collect()
        };
        for lr in lrs {
            let Some(x) = self.find_rec_fun(lr.ty, &rec) else { continue };
            let lctx = self.m.lctx();
            let name = match self.m.local_fvar(lctx, x) {
                Some(y) => self.m.local_name(lctx, y),
                // The free variables of nested `let rec`s are not in the current local context.
                None => match lrs.iter().find(|l| self.m.st_ref().same_fvar(l.fvar, x)) {
                    Some(l) => l.short,
                    None => return err("unknown function"),
                },
            };
            let msg = format!("invalid type in `let rec`, it uses `{}` which is being defined simultaneously", self.m.st_ref().names.display(name));
            return self.with_ref(&lr.ref_, |_| err(msg));
        }
        Ok(())
    }

    /// The first free variable in `rec` that `e` mentions, in `Expr.find?` order.
    fn find_rec_fun(&self, e: Expr, rec: &FxHashSet<u32>) -> Option<u32> {
        let st = self.m.st_ref();
        let mut seen = FxHashSet::default();
        let mut todo = vec![e];
        while let Some(e) = todo.pop() {
            if !st.has_fvar(e) || !seen.insert(e) { continue; }
            match st.get(e) {
                E::FVar(x) if rec.contains(&st.fvar_root(x)) => return Some(x),
                E::App(f, a) => todo.extend([a, f]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([b, t]),
                E::Let(_, t, v, b, _) => todo.extend([b, v, t]),
                E::Proj(_, _, a) | E::MData(_, a) => todo.push(a),
                _ => {}
            }
        }
        None
    }

    /// `instantiateMVars` and `Meta.check` under `withTrackingZetaDelta` (Lean's `preprocess` in `MutualClosure`), the
    /// let variables unfolded added to `zeta`.
    fn closure_preprocess(&mut self, e: Expr, zeta: &mut FxHashSet<u32>) -> R<Expr> {
        let e = self.m.instantiate_mvars(e);
        let (r, z) = self.m.with_zeta_delta_tracking(|m| m.check(e));
        zeta.extend(z.into_iter().map(|x| self.m.st_ref().fvar_root(x)));
        r?;
        Ok(e)
    }

    /// Lean's `MutualClosure.main` for the declarations `mains` (one, or a `mutual` block's) and the `let rec`s their
    /// elaboration registered, then `addPreDefinitions` on the definitions it makes, the `let rec`s first.
    pub(super) fn let_rec_closure(&mut self, mains: Vec<MainDef>) -> R<Elaborated> {
        let saved_lctx = self.m.lctx();
        let mut zeta = FxHashSet::default();
        let mut lrs = self.take_let_recs();
        // `instantiateMVarsAtLetRecToLift`, each in its context.
        for lr in lrs.iter_mut() {
            self.m.set_lctx(lr.lctx);
            lr.ty = self.m.instantiate_mvars(lr.ty);
            lr.val = self.m.instantiate_mvars(lr.val);
        }
        self.m.set_lctx(saved_lctx);
        let fun_locals: Vec<u32> = mains.iter().filter_map(|m| m.fun_local).collect();
        self.check_let_recs_to_lift_types(&fun_locals, &lrs)?;
        for lr in lrs.iter_mut() {
            self.m.set_lctx(lr.lctx);
            lr.ty = self.closure_preprocess(lr.ty, &mut zeta)?;
            lr.val = self.closure_preprocess(lr.val, &mut zeta)?;
        }
        self.m.set_lctx(saved_lctx);
        let main0 = &mains[0];
        let (kind0, user_univs, var_ids) = (main0.kind, main0.user_univs.clone(), main0.var_ids.clone());
        // Lean's `getModifiersForLetRecs`: the lifted definitions share the modifiers of the enclosing block.
        let modifiers = Modifiers {
            compute_kind: mains.iter().map(|m| m.modifiers.compute_kind).max().unwrap_or_default(),
            partial: mains.iter().any(|m| m.modifiers.partial),
            unsafe_: mains.iter().any(|m| m.modifiers.unsafe_),
            ..Default::default()
        };
        let mut headers: Vec<Expr> = mains.iter().map(|m| self.m.instantiate_mvars(m.header)).collect();
        let mut values: Vec<Expr> = mains.iter().map(|m| self.m.instantiate_mvars(m.value)).collect();
        // `withUsed`: the section variables the declarations and the `let rec`s use (a theorem's: its header's).
        let used = match main0.used.clone().filter(|_| mains.len() == 1) {
            Some(u) => u,
            None => {
                let mut es: Vec<Expr> = headers.iter().chain(&values).copied().collect();
                for lr in &lrs {
                    es.extend([lr.ty, lr.val]);
                }
                self.used_vars(&var_ids, &es)
            }
        };
        let section_vars: Vec<u32> = var_ids.iter().copied().filter(|x| used.contains(x)).collect();
        let mut rec_fvars: Vec<u32> = lrs.iter().map(|l| l.fvar).collect();
        rec_fvars.extend(&fun_locals);
        // `mkLetRecClosures`.
        let mut free_vars = self.let_rec_free_vars(&section_vars, &fun_locals, &rec_fvars, &lrs);
        let mut closures = Vec::new();
        for i in 0..lrs.len() {
            if self.m.st_ref().ex.has_any_mvar(lrs[i].val) {
                lrs[i].val = self.m.instantiate_mvars(lrs[i].val);
                free_vars = self.let_rec_free_vars(&section_vars, &fun_locals, &rec_fvars, &lrs);
            }
            let fv = free_vars[&lrs[i].fvar].clone();
            closures.push(self.let_rec_closure_for(lrs[i].clone(), &fv, &mut zeta)?);
        }
        self.m.set_lctx(saved_lctx);
        for h in headers.iter_mut() {
            *h = self.m.instantiate_mvars(*h);
        }
        for v in values.iter_mut() {
            *v = self.m.instantiate_mvars(*v);
        }
        for c in closures.iter_mut() {
            c.to_lift.ty = self.m.instantiate_mvars(c.to_lift.ty);
            c.to_lift.val = self.m.instantiate_mvars(c.to_lift.val);
        }
        // The replacement of the functions' locals: the declaration's constant applied to the section variables, a
        // `let rec`'s closure.
        let mut repl: Vec<(u32, Expr)> = Vec::new();
        let args: Vec<Expr> = section_vars.iter().map(|&x| self.m.st().fvar(x)).collect();
        for m in &mains {
            if let Some(f) = m.fun_local {
                let c = self.m.st().cnst(m.name, &[]);
                repl.push((f, self.m.st().apps(c, &args)));
            }
        }
        for c in &closures {
            repl.push((c.to_lift.fvar, c.closed));
        }
        let apply = |me: &mut Self, mut e: Expr| {
            for &(x, v) in &repl {
                e = me.replace_fvar(e, x, v);
            }
            e
        };
        for v in values.iter_mut() {
            *v = apply(self, *v);
        }
        for h in headers.iter_mut() {
            *h = apply(self, *h);
        }
        for c in closures.iter_mut() {
            c.to_lift.ty = apply(self, c.to_lift.ty);
            c.to_lift.val = apply(self, c.to_lift.val);
        }
        // `pushLetRecs`, then `pushMain`.
        let mut preds = Vec::new();
        for c in closures {
            let ty = self.close_decls(false, &c.locals, c.to_lift.ty);
            let val = self.close_decls(true, &c.locals, c.to_lift.val);
            self.m.set_lctx(c.to_lift.lctx);
            let prop = self.m.is_prop(c.to_lift.ty)?;
            self.m.set_lctx(saved_lctx);
            let kind = match kind0 {
                DeclKind::Def | DeclKind::Instance | DeclKind::Opaque | DeclKind::Abbrev if prop => DeclKind::Theorem,
                DeclKind::Theorem if !prop => DeclKind::Def,
                DeclKind::Theorem => DeclKind::Theorem,
                _ => DeclKind::Def,
            };
            preds.push(PreDef {
                ref_: c.to_lift.ref_.clone(),
                kind,
                example: false,
                lparams: Vec::new(),
                modifiers: Modifiers { attrs: c.to_lift.attrs.clone(), doc: c.to_lift.doc.clone(), ..modifiers.clone() },
                name: c.to_lift.decl_name,
                binders: c.to_lift.binders.clone(),
                num_section_vars: 0,
                ty,
                value: val,
                termination: c.to_lift.termination.clone(),
            });
        }
        for (i, m) in mains.into_iter().enumerate() {
            let fval = self.m.mk_binding(true, &section_vars, values[i], false)?;
            let fty = self.m.mk_binding(false, &section_vars, headers[i], false)?;
            self.check_theorem_type(m.kind, m.name, fty, &m.declaration)?;
            preds.push(PreDef {
                ref_: m.ref_.clone(),
                kind: m.kind,
                example: m.example,
                lparams: Vec::new(),
                modifiers: m.modifiers,
                name: m.name,
                binders: Syntax::missing(),
                num_section_vars: section_vars.len(),
                ty: fty,
                value: fval,
                termination: m.termination,
            });
        }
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
        let us: Vec<crate::level::Level> = lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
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
        self.add_pre_definitions(preds)
    }

    /// Lean's `mkFreeVarMap`: for each `let rec`, the free variables its closure takes, those of its context its value
    /// and type use, directly or through the `let rec`s it calls (to a fixpoint), not the functions being defined.
    fn let_rec_free_vars(&mut self, section_vars: &[u32], mains: &[u32], rec_fvars: &[u32], lrs: &[LetRecToLift]) -> FxHashMap<u32, Vec<u32>> {
        // The dependency graph is keyed by Lean FVarId. A saved tactic can refer
        // to a different declaration of the same ID than the closure's telescope.
        let roots = |ids: &[u32]| -> FxHashSet<u32> {
            let st = self.m.st_ref();
            ids.iter().map(|&x| st.fvar_root(x)).collect()
        };
        let section_vars = roots(section_vars);
        let rec_fvars = roots(rec_fvars);
        // `mkInitialUsedFVarsMap`.
        let mut used: FxHashMap<u32, FxHashSet<u32>> = FxHashMap::default();
        for &f in mains {
            used.insert(self.m.st_ref().fvar_root(f), section_vars.clone());
        }
        for lr in lrs {
            let mut set = FxHashSet::default();
            self.collect_fvars(lr.val, &mut set);
            self.collect_fvars(lr.ty, &mut set);
            for m in self.m.collect_mvars(lr.val) {
                let mut root = m;
                while let Some(d) = self.m.delayed(root) {
                    root = d.pending;
                }
                match lrs.iter().find(|l| l.mvar == root) {
                    Some(l) => {
                        set.insert(l.fvar);
                    }
                    None => {
                        if let Some(a) = self.m.assignment(root) {
                            self.collect_fvars(a, &mut set);
                        }
                    }
                }
            }
            let st = self.m.st_ref();
            used.insert(st.fvar_root(lr.fvar), set.into_iter().map(|x| st.fvar_root(x)).collect());
        }
        // `FixPoint.run` over the `let rec`s.
        loop {
            let mut modified = false;
            for lr in lrs {
                let f = self.m.st_ref().fvar_root(lr.fvar);
                let Some(mine) = used.get(&f).cloned() else { continue };
                let mut new = mine.clone();
                for &y in &mine {
                    if y == f {
                        continue;
                    }
                    if let Some(other) = used.get(&y) {
                        for &z in other {
                            if new.insert(z) {
                                modified = true;
                            }
                        }
                    }
                }
                used.insert(f, new);
            }
            if !modified {
                break;
            }
        }
        let mut out = FxHashMap::default();
        for lr in lrs {
            let f = self.m.st_ref().fvar_root(lr.fvar);
            let mut fvs: Vec<u32> = used[&f].iter().copied()
                .filter(|x| !rec_fvars.contains(x))
                .filter_map(|x| self.m.local_fvar(lr.lctx, x))
                .collect();
            fvs.sort_unstable();
            out.insert(lr.fvar, fvs);
        }
        out
    }

    /// Lean's `mkLetRecClosureFor`: the `let rec`'s parameters, then the free variables it takes (`mkClosureFor`: from
    /// the latest in the context, each bringing those its type mentions; a let variable a check unfolded stays a
    /// `let`, another becomes a parameter), its local assigned the constant applied to them.
    fn let_rec_closure_for(&mut self, lr: LetRecToLift, free_vars: &[u32], zeta: &mut FxHashSet<u32>) -> R<LetRecClosure> {
        self.m.set_lctx(lr.lctx);
        let arity = self.head_lambdas(lr.val);
        let (xs, t) = self.forall_bounded(lr.ty, arity)?;
        let val = self.m.st().beta(lr.val, &xs);
        let order = self.m.ctx_fvars(self.m.lctx());
        let pos = |x: u32| order.iter().position(|&y| y == x).unwrap_or(0);
        let mut local_decls: Vec<ClosureDecl> = xs
            .iter()
            .map(|&x| {
                let id = self.m.fvar_id(x);
                let d = self.m.fdecl(id).clone();
                (id, d.name, d.bi, d.ty, None)
            })
            .collect();
        let mut new_locals: Vec<ClosureDecl> = Vec::new();
        let mut new_lets: Vec<ClosureDecl> = Vec::new();
        let mut args: Vec<Expr> = Vec::new();
        let mut to_process: Vec<u32> = free_vars.to_vec();
        while let Some(&x) = to_process.iter().max_by_key(|&&x| pos(x)) {
            to_process.retain(|&y| y != x);
            let d = self.m.fdecl(x).clone();
            let mut fresh = FxHashSet::default();
            match d.val {
                Some(v) if !d.nondep && zeta.contains(&self.m.st_ref().fvar_root(x)) => {
                    let ty = self.closure_preprocess(d.ty, zeta)?;
                    let v = self.closure_preprocess(v, zeta)?;
                    new_lets.push((x, d.name, BI::Default, ty, Some(v)));
                    for decl in new_locals.iter_mut().chain(local_decls.iter_mut()) {
                        decl.3 = self.replace_fvar(decl.3, x, v);
                    }
                    self.collect_fvars(ty, &mut fresh);
                    self.collect_fvars(v, &mut fresh);
                }
                _ => {
                    let ty = self.closure_preprocess(d.ty, zeta)?;
                    let bi = if d.val.is_some() { BI::Default } else { d.bi };
                    new_locals.push((x, d.name, bi, ty, None));
                    args.push(self.m.st().fvar(x));
                    self.collect_fvars(ty, &mut fresh);
                }
            }
            let mut fresh: Vec<u32> = fresh.into_iter().collect();
            fresh.sort_unstable();
            for y in fresh {
                let y = self.m.local_fvar(self.m.lctx(), y).unwrap_or(y);
                if !to_process.contains(&y) {
                    to_process.push(y);
                }
            }
        }
        new_locals.reverse();
        new_lets.reverse();
        args.reverse();
        let clean: Vec<ClosureDecl> = local_decls.iter().map(|d| (d.0, d.1, d.2, self.cleanup_annotations(d.3), d.4)).collect();
        let inner_ty = self.close_decls(false, &new_lets, t);
        let ty = self.close_decls(false, &local_decls, inner_ty);
        let inner_val = self.close_decls(true, &new_lets, val);
        let val = self.close_decls(true, &clean, inner_val);
        let c = self.m.st().cnst(lr.decl_name, &[]);
        let closed = self.m.st().apps(c, &args);
        self.m.assign(lr.mvar, closed);
        Ok(LetRecClosure { locals: new_locals, closed, to_lift: LetRecToLift { ty, val, ..lr } })
    }

    /// Lean's `Closure.mkForall`/`mkLambda` over local declarations: binders, a `let` for a declaration with a value
    /// that the body mentions (`mkBinding` drops the others).
    fn close_decls(&mut self, lambda: bool, decls: &[ClosureDecl], mut body: Expr) -> Expr {
        for &(x, n, bi, ty, v) in decls.iter().rev() {
            let b = self.m.st().abstract_fvars(body, &[x]);
            body = match v {
                Some(_) if b == body => body,
                Some(v) => self.m.st().mk(E::Let(n, ty, v, b, false)),
                None if lambda => self.m.st().lam(n, bi, ty, b),
                None => self.m.st().pi(n, bi, ty, b),
            };
        }
        body
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{env::{Env, Store}, meta::Meta};

    #[test]
    fn let_rec_free_vars_use_declarations_from_the_saved_context() {
        let mut el = Elab::new(Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default()));
        let ty = el.m.st.prop();
        let local = el.m.push_local_raw(Name::ANON, ty, None, BI::Default);
        let root = el.m.fvar_id(local);
        let ctx = el.m.lctx();
        let decl = el.m.push_local_raw(Name::ANON, ty, None, BI::Default);
        let fvar = el.m.fvar_id(decl);
        el.m.set_lctx(Ctx(0));
        let alias = el.m.push_local_alias(ctx, root, ty, None, false);
        let lr = LetRecToLift {
            ref_: Syntax::missing(), fvar, attrs: Vec::new(), decl_name: Name::ANON, short: Name::ANON, doc: None,
            lctx: ctx, ty, parent_name: Name::ANON, val: alias, mvar: 0,
            termination: TerminationHints::none(), binders: Syntax::missing(),
        };
        let used = el.let_rec_free_vars(&[], &[], &[fvar], &[lr]);
        assert_eq!(used[&fvar], [root]);
    }
}
