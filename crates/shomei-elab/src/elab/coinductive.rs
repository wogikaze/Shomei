//! Lean's `coinductive` command (`Lean.Elab.Coinductive`): the block is elaborated as inductive predicates named
//! `p._functor`, made flat (`mkFlatInductive`: each predicate of the block a parameter `p._functor.call` standing
//! for its recursive occurrences), given their existential form (`mkSumOfProducts`: `p._functor.existential` and
//! `p._functor.existential_equiv`), and each `p` is defined as the greatest (`coinductive`) or least (`inductive`)
//! fixpoint of its existential form by the `partial_fixpoint` machinery. Then `p.functor_unfold` relates `p` with
//! its flat form, and the constructors `p.c` and the eliminator `p.casesOn` are stated for `p`.
use super::Elab;
use super::decl::DeclKind;
use super::predef::{Modifiers, PreDef, TerminationHints};
use crate::core::Core;
use crate::env::{Const, Hints, Block, Kind};
use crate::expr::{BI, E, Expr};
use crate::level::{Level, LevelStore};
use crate::meta::{MKind, R, err};
use crate::name::Name;
use crate::syntax::Syntax;

/// Lean's `Shape` of a constructor in `mkSumOfProducts`: which of its fields stay existentially bound, and the
/// number of index equations (`None` when the last field, a proposition, is the conjunction's end).
struct Shape {
    kept: Vec<bool>,
    neqs: Option<usize>,
}

/// `∀ xs, ind xs ↔ ⋁ᵢ ∃ bs, ⋀ eqs` with its proof, and the right-hand side as a function of `xs`.
struct InductiveIff {
    ty: Expr,
    proof: Expr,
    existential_ty: Expr,
    existential: Expr,
}

impl<C: Core> Elab<C> {
    fn rewrite_coinductive_type(&mut self, ty: Expr, eq: Expr, symm: bool) -> R<(Expr, Expr, super::tactic::Goals)> {
        let hole = self.m.new_mvar(ty, crate::meta::MKind::SyntheticOpaque);
        self.rewrite_core(self.mvar_id(hole), ty, eq, symm, &Default::default())
    }


    /// Lean's `mkFlatInductive` on the elaborated block `block` (its types, then their constructors): each type
    /// takes the block's types as parameters after its own (`T._functor.call`), and the constructors' recursive
    /// occurrences of the block's types become those parameters.
    pub(super) fn flat_inductive(&mut self, block: Vec<Const>) -> R<Vec<Const>> {
        let types: Vec<Const> = block.iter().filter(|c| matches!(c.kind, Kind::Induct { .. })).cloned().collect();
        let names: Vec<Name> = types.iter().map(|c| c.name).collect();
        let Kind::Induct { nparams, .. } = types[0].kind else { unreachable!("an inductive type") };
        let np = nparams as usize;
        let n = types.len();
        let saved = self.m.lctx();
        let r = (|| {
            let (ps, _) = self.forall_bounded(types[0].ty, np)?;
            let mut bodies = Vec::new();
            for t in &types {
                bodies.push(self.instantiate_forall(t.ty, &ps)?);
            }
            let mut calls = Vec::new();
            for (j, &b) in bodies.iter().enumerate() {
                let call = self.m.st().names.str(names[j], "call");
                calls.push(self.m.push_local(call, b, None, BI::Default, false));
            }
            let mut new_params = ps.clone();
            new_params.extend(&calls);
            let mut out = Vec::new();
            for (t, &b) in types.iter().zip(&bodies) {
                let ty = self.m.mk_forall(&new_params, b)?;
                let Kind::Induct { nparams, nindices, all, ctors, is_rec, reflexive, nnested } = t.kind.clone() else { unreachable!() };
                out.push(Const { name: t.name, lparams: t.lparams.clone(), ty, kind: Kind::Induct { nparams: nparams + n as u32, nindices, all, ctors, is_rec, reflexive, nnested }, unsafe_: t.unsafe_ });
            }
            for c in block.iter().filter(|c| matches!(c.kind, Kind::Ctor { .. })) {
                let Kind::Ctor { induct, cidx, nparams, nfields } = c.kind.clone() else { unreachable!() };
                let i = names.iter().position(|&x| x == induct).expect("a type of the block");
                let rest = self.instantiate_forall(c.ty, &ps)?;
                // The block's types applied to the parameters become the parameters standing for them.
                let rest = self.m.st().replace(rest, &mut |st, e, _| {
                    let (f, args) = st.app_args(e);
                    let E::Const(k, _) = st.get(f) else { return None };
                    let j = names.iter().position(|&x| x == k)?;
                    (args.len() >= np).then(|| {
                        let rest = args[np..].to_vec();
                        st.apps(calls[j], &rest)
                    })
                });
                let lctx = self.m.lctx();
                let (fields, concl) = self.m.forall_telescope(rest);
                let (_, idx) = self.m.st().app_args(concl);
                let idx = idx.to_vec();
                let us: Vec<Level> = c.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
                let head = self.m.st().cnst(names[i], &us);
                let concl = self.m.st().apps(head, &new_params);
                let concl = self.m.st().apps(concl, &idx);
                let ty = self.m.mk_forall(&fields, concl)?;
                self.m.set_lctx(lctx);
                let ty = self.m.mk_forall(&new_params, ty)?;
                out.push(Const { name: c.name, lparams: c.lparams.clone(), ty, kind: Kind::Ctor { induct, cidx, nparams: nparams + n as u32, nfields }, unsafe_: c.unsafe_ });
            }
            Ok(out)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `elabCoinductive` after the flat block `functors` is declared with its constructions: the existential
    /// forms, the predicates `users` by `partial_fixpoint`, their `functor_unfold` lemmas, constructors and `casesOn`,
    /// then the attributes applied after compilation (`elabInductiveViewsPostprocessing`).
    pub(super) fn elab_coinductive(&mut self, cmds: &[Syntax], users: &[Name], functors: &[Name], attrs: &[Vec<Syntax>], exported: crate::modules::Exported, section_lctx: crate::meta::Ctx) -> R<()> {
        let saved = self.m.lctx();
        self.m.set_lctx(section_lctx);
        let r = self.elab_coinductive_core(cmds, users, functors, attrs, exported);
        self.m.set_lctx(saved);
        r
    }

    fn elab_coinductive_core(&mut self, cmds: &[Syntax], users: &[Name], functors: &[Name], attrs: &[Vec<Syntax>], exported: crate::modules::Exported) -> R<()> {
        for &f in functors {
            // `mkSumOfProducts` runs in its own `MetaM.run'`, outside the section context.
            self.in_empty_lctx(|me| me.mk_sum_of_products(f, exported))?;
        }
        let infos: Vec<Const> = functors.iter().map(|&f| self.m.env_get(f).cloned().expect("a declared flat type")).collect();
        let Kind::Induct { nparams, .. } = infos[0].kind else { unreachable!("an inductive type") };
        let np = nparams as usize;
        let orig = np - infos.len();
        let lparams = infos[0].lparams.clone();
        let us: Vec<Level> = lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        // The predicates' types: the flat types without the recursive-call parameters.
        let mut tys = Vec::new();
        for info in &infos {
            let lctx = self.m.lctx();
            let (xs, body) = self.m.forall_telescope(info.ty);
            let mut keep = xs[..orig].to_vec();
            keep.extend(&xs[np..]);
            let ty = self.m.mk_forall(&keep, body);
            self.m.set_lctx(lctx);
            tys.push(ty?);
        }
        // Their values: the existential forms at the predicates themselves.
        let section_lctx = self.m.lctx();
        let values = (|| {
            let (params, _) = self.forall_bounded(infos[0].ty, orig)?;
            let consts: Vec<Expr> = users.iter().map(|&u| {
                let c = self.m.st().cnst(u, &us);
                self.m.st().apps(c, &params)
            }).collect();
            infos.iter().map(|info| {
                let ex = self.m.st().names.str(info.name, "existential");
                let k = self.m.env_get(ex).cloned().expect("the existential form");
                let v = self.m.const_value(&k).expect("a definition");
                let v = self.m.st().instantiate_lparams(v, &k.lparams, &us);
                let mut args = params.clone();
                args.extend(&consts);
                let v = self.m.st().apps(v, &args);
                self.m.mk_lambda(&params, v)
            }).collect::<R<Vec<_>>>()
        })();
        self.m.set_lctx(section_lctx);
        let values = values?;
        let mut clique = Vec::new();
        for (i, c) in cmds.iter().enumerate() {
            let d = c.arg(1);
            let greatest = d.kind() == self.k.coinductive;
            let kind = if greatest { "Lean.Parser.Termination.coinductiveFixpoint" } else { "Lean.Parser.Termination.inductiveFixpoint" };
            let kind = self.m.n(kind);
            // `monotonicity_by tacs` as the term `by tacs`.
            let mono = d.arg(7);
            let term = if mono.nargs() > 0 {
                let by = Syntax::node(self.k.by_tactic, vec![Syntax::atom("by"), mono.arg(0).arg(1)]);
                Syntax::node(self.k.null, vec![Syntax::atom("monotonicity"), by])
            } else {
                Syntax::node(self.k.null, Vec::new())
            };
            let hint = Syntax::node(kind, vec![Syntax::atom("coinductive_fixpoint"), term]);
            // The attributes applied after compilation wait for the constructors.
            let mut type_attrs = Vec::new();
            for a in &attrs[i] {
                if a.atom_val().is_some() {
                    continue;
                }
                if !self.attr_after_compilation(a) {
                    type_attrs.push(a.clone());
                }
            }
            let mods = c.arg(0);
            clique.push(PreDef {
                ref_: d.clone(),
                kind: DeclKind::Def,
                example: false,
                lparams: lparams.clone(),
                modifiers: Modifiers {
                    compute_kind: self.decl_compute_kind(&mods, DeclKind::Def),
                    attrs: type_attrs,
                    ..Default::default()
                },
                name: users[i],
                binders: d.clone(),
                num_section_vars: 0,
                ty: tys[i],
                value: values[i],
                termination: TerminationHints { ref_: d.clone(), partial_fixpoint: Some(hint), ..TerminationHints::none() },
            });
        }
        let before = self.aux_decls.len();
        let mut group = super::decl::PreDefGroup { recursive: true, members: clique.iter().map(|p| (p.name, p.modifiers.attrs.clone())).collect(), ..Default::default() };
        self.partial_fixpoint(&clique, Name::ANON, &mut group)?;
        self.commit_aux_since(before)?;
        self.apply_predef_group_attrs(&group, |me, name, attrs| {
            me.decl_attrs = true;
            let applied = me.apply_decl_attrs_at(name, attrs, false);
            me.decl_attrs = false;
            applied
        })?;
        // `partialFixpoint`'s `addPreDefAttributes` enables the predicates' realizations: the unfolding lemmas below
        // read their equations.
        self.finish_predef_realizations(&group.realizations)?;
        self.coinductive_unfold_lemmas(users, &infos, orig, &us, exported)?;
        for (i, info) in infos.iter().enumerate() {
            let Kind::Induct { ctors, .. } = info.kind.clone() else { unreachable!() };
            for c in ctors {
                self.coinductive_ctor(users, i, orig, c, &us, exported)?;
            }
        }
        for i in 0..infos.len() {
            self.coinductive_cases_on(users, &infos, i, orig, &us, exported)?;
        }
        Ok(())
    }

    /// A definition the command adds (`addDecl` of `mkDefinitionValInferringUnsafe` with opaque hints).
    fn add_opaque_def(&mut self, name: Name, lparams: Vec<Name>, ty: Expr, value: Expr, exported: crate::modules::Exported) -> R<()> {
        let ty = self.m.instantiate_mvars(ty);
        let value = self.m.instantiate_mvars(value);
        if self.m.st_ref().ex.has_any_mvar(ty) || self.m.st_ref().ex.has_any_mvar(value) {
            return err(format!("coinductive: {} has unassigned metavariables", self.m.st_ref().names.display(name)));
        }
        self.add_derived(Const { name, lparams, ty, kind: Kind::Def { value, hints: Hints::Opaque, all: Block::Alone, partial: false }, unsafe_: false }, exported, &[])
    }

    /// Lean's `generateEqLemmas`: `p.functor_unfold : ∀ params args, p params args = p._functor params ps args`, by
    /// rewriting with the existential form's equivalence and `p`'s unfolding equation.
    fn coinductive_unfold_lemmas(&mut self, users: &[Name], infos: &[Const], orig: usize, us: &[Level], exported: crate::modules::Exported) -> R<()> {
        for (i, info) in infos.iter().enumerate() {
            let Kind::Induct { nparams, .. } = info.kind else { unreachable!() };
            let np = nparams as usize;
            let lctx = self.m.lctx();
            let r = (|| {
                let (args, _) = self.m.forall_telescope_reducing(info.ty)?;
                let params = args[..orig].to_vec();
                let idx = args[np..].to_vec();
                let lhs = self.m.st().cnst(users[i], us);
                let lhs = self.m.st().apps(lhs, &params);
                let lhs = self.m.st().apps(lhs, &idx);
                let mut rhs_args = params.clone();
                for &u in users {
                    let c = self.m.st().cnst(u, us);
                    rhs_args.push(self.m.st().apps(c, &params));
                }
                rhs_args.extend(&idx);
                let rhs = self.m.st().cnst(info.name, us);
                let rhs = self.m.st().apps(rhs, &rhs_args);
                let goal = self.mk_eq(lhs, rhs)?;
                let Some(eqns) = self.eqns_for(users[i])? else { return err("did not generate unfolding theorem") };
                let [eq1] = eqns[..] else { return err("did not generate unfolding theorem") };
                let mut fix_eq = self.m.st().cnst(eq1, us);
                fix_eq = self.m.st().apps(fix_eq, &params);
                for &a in &idx {
                    fix_eq = self.mk_congr_fun(fix_eq, a)?;
                }
                let equiv = self.m.st().names.str(info.name, "existential_equiv");
                let equiv = self.m.st().cnst(equiv, us);
                let (e_new, prf, _) = self.rewrite_coinductive_type(goal, equiv, false)?;
                let v = self.eq_mpr_hinted(goal, e_new, prf, fix_eq)?;
                let mut xs = params.clone();
                xs.extend(&idx);
                let v = self.m.instantiate_mvars(v);
                let v = self.m.mk_lambda(&xs, v)?;
                let ty = self.m.infer(v)?;
                Ok((ty, v))
            })();
            self.m.set_lctx(lctx);
            let (ty, v) = r?;
            let name = self.m.st().names.str(users[i], "functor_unfold");
            self.add_opaque_def(name, info.lparams.clone(), ty, v, exported)?;
        }
        Ok(())
    }

    /// Lean's `generateCoinductiveConstructor`: the constructor `c` of the flat type `infos[i]` stated for the
    /// predicate, proved by rewriting with `functor_unfold` and applying `c`.
    fn coinductive_ctor(&mut self, users: &[Name], i: usize, orig: usize, c: Name, us: &[Level], exported: crate::modules::Exported) -> R<()> {
        let k = self.m.env_get(c).cloned().expect("a constructor");
        let Kind::Ctor { nparams, .. } = k.kind else { unreachable!() };
        let np = nparams as usize;
        let lctx = self.m.lctx();
        let r = (|| {
            let (args, body) = self.forall_bounded(k.ty, np)?;
            let params = args[..orig].to_vec();
            let preds: Vec<Expr> = users.iter().map(|&u| {
                let c = self.m.st().cnst(u, us);
                self.m.st().apps(c, &params)
            }).collect();
            let ids: Vec<u32> = args[orig..].iter().map(|&x| self.m.fvar_id(x)).collect();
            let body = self.m.st().abstract_fvars(body, &ids);
            let body = self.m.st().instantiate_rev(body, &preds);
            let (fields, concl) = self.m.forall_telescope(body);
            let (_, cargs) = self.m.st().app_args(concl);
            let idx = cargs[np..].to_vec();
            let goal = self.m.st().cnst(users[i], us);
            let goal = self.m.st().apps(goal, &params);
            let goal = self.m.st().apps(goal, &idx);
            let unfold = self.m.st().names.str(users[i], "functor_unfold");
            let unfold = self.m.st().cnst(unfold, us);
            let unfold = self.m.st().apps(unfold, &params);
            let (e_new, prf, _) = self.rewrite_coinductive_type(goal, unfold, false)?;
            let ctor = self.m.st().cnst(c, us);
            let ctor = self.m.st().apps(ctor, &params);
            let ctor = self.m.st().apps(ctor, &preds);
            let ctor = self.m.st().apps(ctor, &fields);
            let v = self.eq_mpr_hinted(goal, e_new, prf, ctor)?;
            let v = self.m.instantiate_mvars(v);
            let v = self.m.mk_lambda(&fields, v)?;
            let v = self.m.mk_lambda(&params, v)?;
            let ty = self.m.infer(v)?;
            Ok((ty, v))
        })();
        self.m.set_lctx(lctx);
        let (ty, v) = r?;
        let names = &mut self.m.st().names;
        let prefix = names.prefix(names.prefix(c));
        let name = names.mk(prefix, names.part(c));
        self.add_opaque_def(name, k.lparams.clone(), ty, v, exported)
    }

    /// Lean's `mkCasesOnCoinductive`: `p.casesOn`, the flat type's `casesOn` stated for the predicate and its
    /// constructors, its motive and major premise transported along `functor_unfold`; a `cases` eliminator.
    fn coinductive_cases_on(&mut self, users: &[Name], infos: &[Const], i: usize, orig: usize, us: &[Level], exported: crate::modules::Exported) -> R<()> {
        let info = &infos[i];
        let Kind::Induct { nparams, nindices, .. } = info.kind else { unreachable!() };
        let np = nparams as usize;
        let all_ctors: Vec<Name> = infos.iter().flat_map(|k| match &k.kind {
            Kind::Induct { ctors, .. } => ctors.clone(),
            _ => Vec::new(),
        }).collect();
        let cases_on = self.m.st().names.str(info.name, "casesOn");
        let ck = self.m.env_get(cases_on).cloned().expect("the flat type's casesOn");
        let lctx = self.m.lctx();
        let r = (|| {
            let (params, _) = self.forall_bounded(info.ty, orig)?;
            let preds: Vec<Expr> = users.iter().map(|&u| {
                let c = self.m.st().cnst(u, us);
                self.m.st().apps(c, &params)
            }).collect();
            let cus: Vec<Level> = ck.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let mut original = self.m.st().cnst(cases_on, &cus);
            original = self.m.st().apps(original, &params);
            original = self.m.st().apps(original, &preds);
            let applied_ty = self.m.infer(original)?;
            // The flat type and its constructors replaced by the predicate and its constructors.
            let (ind, user) = (info.name, users[i]);
            let names = &self.m.st_ref().names;
            let user_ctors: Vec<(Name, Name)> = all_ctors.iter().map(|&c| {
                let ty = names.prefix(c);
                let u = users[functor_index(infos, ty)];
                (c, u)
            }).collect();
            let goal_ty = self.m.st().replace(applied_ty, &mut |st, e, _| {
                if !matches!(st.get(e), E::App(..)) {
                    return None;
                }
                let (f, args) = st.app_args(e);
                let E::Const(k, _) = st.get(f) else { return None };
                let target = if k == ind {
                    user
                } else if let Some(&(_, u)) = user_ctors.iter().find(|(c, _)| *c == k) {
                    let last = st.names.last_str(k).expect("a constructor name").to_string();
                    st.names.str(u, &last)
                } else {
                    return None;
                };
                let rest = args.get(np..).unwrap_or_default().to_vec();
                let c = st.cnst(target, us);
                let c = st.apps(c, &params);
                Some(st.apps(c, &rest))
            });
            let unfold = self.m.st().names.str(user, "functor_unfold");
            let eq_proof = self.m.st().cnst(unfold, us);
            let (margs, goal_rest) = self.forall_bounded(goal_ty, 1)?;
            let motive = margs[0];
            let E::Pi(_, _, motive_ty, _) = self.m.st_ref().get(applied_ty) else { return err("casesOn: a motive expected") };
            // The motive: `fun idx t => motive idx (Eq.mp h t)`, with `h : flat idx = p idx` (`replaceLocalDecl`).
            let motive_val = {
                let lctx = self.m.lctx();
                let r = (|| {
                    let mut xs = Vec::new();
                    let mut t = motive_ty;
                    for _ in 0..=nindices {
                        let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) else { return err("casesOn: motive binders expected") };
                        let x = self.fresh_binder_name_for_tactic(x);
                        let l = self.m.push_local(x, d, None, bi, false);
                        xs.push(l);
                        t = self.m.st().instantiate1(b, l);
                    }
                    let h = *xs.last().unwrap();
                    let hty = self.m.fdecl(self.m.fvar_id(h)).ty;
                    let (h_new, prf, _) = self.rewrite_coinductive_type(hty, eq_proof, true)?;
                    let mp = self.mk_const_app("Eq.mp", &[LevelStore::ZERO], &[hty, h_new, prf, h]);
                    let mut margs = xs[..xs.len() - 1].to_vec();
                    margs.push(mp);
                    let body = self.m.st().apps(motive, &margs);
                    let body = self.m.instantiate_mvars(body);
                    self.m.mk_lambda(&xs, body)
                })();
                self.m.set_lctx(lctx);
                r?
            };
            original = self.m.st().app(original, motive_val);
            let (indices, goal_rest) = self.forall_bounded(goal_rest, nindices as usize)?;
            original = self.m.st().apps(original, &indices);
            let (targs, _) = self.forall_bounded(goal_rest, 1)?;
            let target = targs[0];
            let oty = self.m.infer(original)?;
            let oty = self.m.whnf(oty)?;
            let E::Pi(_, _, major_ty, _) = self.m.st_ref().get(oty) else { return err("casesOn: a major premise expected") };
            let (e_new, prf, _) = self.rewrite_coinductive_type(major_ty, eq_proof, true)?;
            let major = self.eq_mpr_hinted(major_ty, e_new, prf, target)?;
            original = self.m.st().app(original, major);
            let mut xs = params.clone();
            xs.push(motive);
            xs.extend(&indices);
            xs.push(target);
            let v = self.m.instantiate_mvars(original);
            let v = self.m.mk_lambda(&xs, v)?;
            let ty = self.m.mk_forall(&params, goal_ty)?;
            Ok((ty, v))
        })();
        self.m.set_lctx(lctx);
        let (ty, v) = r?;
        let name = self.m.st().names.str(users[i], "casesOn");
        self.add_opaque_def(name, ck.lparams.clone(), ty, v, exported)?;
        // `@[cases_eliminator, elab_as_elim]`.
        let rec = crate::record::Record::CustomEliminator { name, induction: false, type_names: vec![users[i]], scope: None };
        self.m.add_entry(&rec);
        self.effects.entries.push(rec);
        let rec = crate::record::Record::Tag(crate::record::Tag::ElabAsElim, name);
        self.m.add_entry(&rec);
        self.effects.entries.push(rec);
        Ok(())
    }

    /// Lean's `mkSumOfProducts` for the inductive predicate `ind`: `ind.existential_equiv : ∀ xs, ind xs ↔ ⋁ᵢ ∃ bs,
    /// ⋀ eqs` and the definition `ind.existential` of the right-hand side.
    fn mk_sum_of_products(&mut self, ind: Name, exported: crate::modules::Exported) -> R<()> {
        use crate::meta::{msg_data::MsgData, trace::Class};
        self.m.trace_data(Class::MkIffOfInductiveProp, crate::md!["Generating existential form of ", MsgData::Name(ind)]);
        let k = self.m.env_get(ind).cloned().expect("an inductive type");
        if !matches!(k.kind, Kind::Induct { .. }) {
            return err("Needs to be a definition");
        }
        let f = self.iff_of_inductive(&k, true)?;
        let name = self.m.st().names.str(ind, "existential_equiv");
        self.add_derived(Const { name, lparams: k.lparams.clone(), ty: f.ty, kind: Kind::Thm { value: f.proof.into(), all: Block::Alone }, unsafe_: false }, exported, &[])?;
        let name = self.m.st().names.str(ind, "existential");
        self.add_opaque_def(name, k.lparams.clone(), f.existential_ty, f.existential, exported)
    }

    /// Mathlib's `mk_iff` attribute (`mkIffOfInductivePropImpl`): the theorem `∀ ps is, ind ps is ↔ ⋁ⱼ ∃ cs, is = cs` of
    /// an inductive proposition, named by the attribute's identifier or after the type (`foo_iff` for `Foo`).
    pub(super) fn mk_iff_attr(&mut self, ind: Name, inst: &Syntax) -> R<()> {
        let attr = inst.arg(1);
        let (name, at) = if attr.arg(1).nargs() > 0 {
            let id = attr.arg(1).arg(0);
            let n = id.ident_name().expect("an identifier");
            let ns = self.scope.ns;
            let root = self.m.k().root_prefix;
            let n = match self.m.st().names.strip_prefix(root, n) {
                Some(rest) => rest,
                None => self.m.st().names.append(ns, n),
            };
            if self.module_file {
                return Err(super::lean_meta::unsupported("a named `mk_iff` in a module file"));
            }
            (n, id)
        } else {
            let (base, scopes) = self.split_macro_scopes(ind);
            let Some(last) = self.m.st_ref().names.last_str(base) else { return Err(super::lean_meta::unsupported("`mk_iff` of a numbered name")) };
            let last = format!("{}_iff", super::instances::recase(last, false));
            let p = self.m.st_ref().names.prefix(base);
            let n = self.m.st().names.str(p, &last);
            (self.review(n, scopes), attr)
        };
        let k = self.m.env_get(ind).cloned().ok_or_else(|| crate::meta::Ex::error("unknown constant"))?;
        if !matches!(k.kind, Kind::Induct { .. }) {
            return err("mk_iff only applies to inductive declarations");
        }
        // An attribute's handler runs in an empty local context, whatever variables the section has.
        let f = self.in_empty_lctx(|me| me.iff_of_inductive(&k, false))?;
        if self.m.st_ref().ex.has_fvar(f.ty) || self.m.st_ref().ex.has_fvar(f.proof) {
            return err("mk_iff: the theorem is not closed");
        }
        self.add_handler_const(Const { name, lparams: k.lparams.clone(), ty: f.ty, kind: Kind::Thm { value: f.proof.into(), all: Block::Alone }, unsafe_: false })?;
        let reference = self.get_ref().clone();
        self.add_declaration_ranges(name, &reference, &at);
        Ok(())
    }

    /// The equivalence of the inductive proposition `k` with its constructors' disjunction, and the disjunction as a
    /// function of the parameters and indices; `reducing` as the telescope of the type is taken.
    fn iff_of_inductive(&mut self, k: &Const, reducing: bool) -> R<InductiveIff> {
        use crate::meta::trace::Class;
        let Kind::Induct { nparams, ctors, .. } = k.kind.clone() else { unreachable!("an inductive type") };
        let us: Vec<Level> = k.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let lctx = self.m.lctx();
        let r = (|| {
            let (fvars, body) = if reducing { self.m.forall_telescope_reducing(k.ty)? } else { self.m.forall_telescope(k.ty) };
            if !matches!(self.m.st_ref().get(body), E::Sort(l) if l == LevelStore::ZERO) {
                return err("mk_iff only applies to prop-valued declarations");
            }
            let params = fvars[..nparams as usize].to_vec();
            let idxs = fvars[nparams as usize..].to_vec();
            let lhs = self.m.st().cnst(k.name, &us);
            let lhs = self.m.st().apps(lhs, &fvars);
            let mut shapes = Vec::new();
            let mut rhss = Vec::new();
            for &c in &ctors {
                let (s, r) = self.constr_to_prop(&us, &params, &idxs, c)?;
                shapes.push(s);
                rhss.push(r);
            }
            let or_list = self.mk_op_list("Or", "False", &rhss);
            let existential = self.m.mk_lambda(&fvars, or_list)?;
            let existential_ty = self.m.infer(existential)?;
            let iff = self.mk_const_app("Iff", &[], &[lhs, or_list]);
            let ty = self.m.mk_forall(&fvars, iff)?;
            if reducing {
                self.m.trace_data(Class::MkIffOfInductiveProp, crate::md!["Existential form is: ", existential]);
                self.m.trace_data(Class::MkIffOfInductiveProp, crate::md!["The type of proof of equivalence: ", ty]);
            }
            let proof = self.iff_of_inductive_proof(k, &us, &params, lhs, or_list, &shapes)?;
            let proof = self.m.mk_lambda(&fvars, proof)?;
            Ok(InductiveIff { ty, proof, existential_ty, existential })
        })();
        self.m.set_lctx(lctx);
        let mut f = r?;
        f.proof = self.m.instantiate_mvars(f.proof);
        if self.m.st_ref().ex.has_any_mvar(f.proof) {
            return err("mk_iff: the equivalence proof has unassigned metavariables");
        }
        Ok(f)
    }

    /// Lean's `mkOpList op empty`: `op x1 (op x2 ...)`, `empty` for none.
    fn mk_op_list(&mut self, op: &str, empty: &str, xs: &[Expr]) -> Expr {
        match xs {
            [] => self.mk_const_app(empty, &[], &[]),
            [e] => *e,
            [e, rest @ ..] => {
                let r = self.mk_op_list(op, empty, rest);
                self.mk_const_app(op, &[], &[*e, r])
            }
        }
    }

    /// The sort level of `t`'s type (`(← inferType t).sortLevel!`).
    fn sort_level_of(&mut self, t: Expr) -> R<Level> {
        let s = self.m.infer(t)?;
        let s = self.m.instantiate_mvars(s);
        match self.m.st_ref().get(s) {
            E::Sort(l) => Ok(l),
            _ => self.m.get_level(t),
        }
    }

    /// Lean's `mkExistsList`: `∃ arg, inner` over `args` from the last, `p ∧ inner` for a proposition `p` the rest
    /// does not mention.
    fn mk_exists_list(&mut self, args: &[Expr], inner: Expr) -> R<Expr> {
        let mut i = inner;
        for &arg in args.iter().rev() {
            let id = self.m.fvar_id(arg);
            let t = self.m.fdecl(id).ty;
            let l = self.sort_level_of(t)?;
            if self.depends_on(i, id) || l != LevelStore::ZERO {
                let lam = self.m.mk_lambda(&[arg], i)?;
                let E::Lam(x, _, d, b) = self.m.st_ref().get(lam) else { unreachable!("a lambda") };
                let lam = self.m.st().lam(x, BI::Default, d, b);
                i = self.mk_const_app("Exists", &[l], &[t, lam]);
            } else {
                i = self.mk_const_app("And", &[], &[t, i]);
            }
        }
        Ok(i)
    }

    /// Lean's `constrToProp`: the constructor `c` as the proposition `∃ bs, ⋀ idx = inst` over the indices `idxs`,
    /// fields equal to an index replaced by it (`compactRelation`).
    fn constr_to_prop(&mut self, us: &[Level], params: &[Expr], idxs: &[Expr], c: Name) -> R<(Shape, Expr)> {
        let k = self.m.env_get(c).cloned().expect("a constructor");
        let ty = self.m.st().instantiate_lparams(k.ty, &k.lparams, us);
        let ty = self.instantiate_forall(ty, params)?;
        let (fields, concl) = self.m.forall_telescope(ty);
        let (_, cargs) = self.m.st().app_args(concl);
        let insts = cargs[params.len()..].to_vec();
        // `compactRelation`.
        let mut as_ps: Vec<(Expr, Expr)> = idxs.iter().copied().zip(insts).collect();
        let mut bs: Vec<Option<Expr>> = Vec::new();
        let mut subst: Vec<(u32, Expr)> = Vec::new();
        for &b in &fields {
            match as_ps.iter().position(|&(_, p)| p == b) {
                None => bs.push(Some(b)),
                Some(j) => {
                    let (a, _) = as_ps.remove(j);
                    let bid = self.m.fvar_id(b);
                    for x in as_ps.iter_mut() {
                        x.1 = self.replace_fvar(x.1, bid, a);
                    }
                    subst.push((bid, a));
                    bs.push(None);
                }
            }
        }
        let mut eqs = Vec::new();
        for (idx, inst) in as_ps {
            let ty = self.m.fdecl(self.m.fvar_id(idx)).ty;
            let inst_ty = self.m.infer(inst)?;
            let u = self.sort_level_of(ty)?;
            eqs.push(if self.m.is_def_eq(ty, inst_ty)? {
                self.mk_const_app("Eq", &[u], &[ty, idx, inst])
            } else {
                self.mk_const_app("HEq", &[u], &[ty, idx, inst_ty, inst])
            });
        }
        let kept: Vec<Expr> = bs.iter().flatten().copied().collect();
        let (neqs, r) = match (kept.is_empty(), eqs.is_empty()) {
            (true, true) => (Some(0), self.mk_const_app("True", &[], &[])),
            (false, true) => {
                let last = *kept.last().unwrap();
                let t = self.m.fdecl(self.m.fvar_id(last)).ty;
                if self.sort_level_of(t)? == LevelStore::ZERO {
                    (None, self.mk_exists_list(&kept[..kept.len() - 1], t)?)
                } else {
                    let tr = self.mk_const_app("True", &[], &[]);
                    (Some(0), self.mk_exists_list(&kept, tr)?)
                }
            }
            _ => {
                let ands = self.mk_op_list("And", "True", &eqs);
                (Some(eqs.len()), self.mk_exists_list(&kept, ands)?)
            }
        };
        let mut r = r;
        for (b, a) in subst.into_iter().rev() {
            r = self.replace_fvar(r, b, a);
        }
        Ok((Shape { kept: bs.iter().map(|b| b.is_some()).collect(), neqs }, r))
    }

    /// A proof of `lhs ↔ or_list` (Lean's `toCases` and `toInductive`): case analysis on the predicate, each case
    /// its disjunct with the kept fields as witnesses; case analysis on the disjunction, its existentials and
    /// equations, each case the constructor.
    fn iff_of_inductive_proof(&mut self, k: &Const, us: &[Level], params: &[Expr], lhs: Expr, or_list: Expr, shapes: &[Shape]) -> R<Expr> {
        let Kind::Induct { ctors, .. } = k.kind.clone() else { unreachable!() };
        let n = ctors.len();
        let mp_ty = self.m.st().pi(Name::ANON, BI::Default, lhs, or_list);
        let mpr_ty = self.m.st().pi(Name::ANON, BI::Default, or_list, lhs);
        let mp = self.m.new_mvar(mp_ty, MKind::SyntheticOpaque);
        let mpr = self.m.new_mvar(mpr_ty, MKind::SyntheticOpaque);
        let lctx = self.m.lctx();
        // `toCases`.
        let (hs, g) = self.intro_n(self.mvar_id(mp), 1, &[], false, false)?;
        for (j, sg) in self.meta_cases(g, hs[0], &[], false, None)?.into_iter().enumerate() {
            let t = self.goal_type(sg.g);
            let kept: Vec<Expr> = shapes[j].kept.iter().zip(&sg.fields).filter(|(k, _)| **k).map(|(_, &f)| f).collect();
            // `splitThenConstructor`'s `evalTactic (← `(tactic| constructor!))`, which records the macro.
            if shapes[j].neqs.is_some() {
                let kind = self.m.n("Lean.Parser.Tactic.constructorBang");
                self.record_macro_alternative(kind, "Init.Meta")?;
            }
            let p = self.or_select(t, j, n, &kept, shapes[j].neqs)?;
            self.m.assign(sg.g, p);
        }
        // `toInductive`.
        self.m.set_lctx(lctx);
        let (hs, g) = self.intro_n(self.mvar_id(mpr), 1, &[], false, false)?;
        if n == 0 {
            self.meta_cases(g, hs[0], &[], false, None)?;
        } else {
            let mut cases = Vec::new();
            let (mut h, mut g) = (hs[0], g);
            for _ in 0..n - 1 {
                let sgs = self.meta_cases(g, h, &[], false, None)?;
                let [s1, s2] = &sgs[..] else { return err("mk_iff: expected two case subgoals") };
                cases.push((self.mvar_fvar(s1.fields[0])?, s1.g));
                h = self.mvar_fvar(s2.fields[0])?;
                g = s2.g;
            }
            cases.push((h, g));
            for ((&c, (h, g)), shape) in ctors.iter().zip(cases).zip(shapes) {
                let nk = shape.kept.iter().filter(|&&b| b).count();
                let (g, fields, fsub) = match shape.neqs {
                    None => {
                        let (g, fs, s) = self.n_cases_prod(nk - 1, g, h)?;
                        (g, fs, s)
                    }
                    Some(0) => {
                        let (g, fs, s) = self.n_cases_prod(nk, g, h)?;
                        let last = self.mvar_fvar(*fs.last().unwrap())?;
                        let g = self.try_clear(g, last);
                        (g, fs, s)
                    }
                    Some(e) => {
                        let (g1, fs, s1) = self.n_cases_prod(nk, g, h)?;
                        let last = self.mvar_fvar(*fs.last().unwrap())?;
                        let (g2, eqs, s2) = self.n_cases_prod(e - 1, g1, last)?;
                        let eq_ids: Vec<u32> = eqs.iter().map(|&x| self.mvar_fvar(x)).collect::<R<_>>()?;
                        let (_, mut g3) = self.revert(g2, &eq_ids, true)?;
                        let mut subst = s1;
                        for (x, v) in s2 {
                            subst.insert(x, v);
                        }
                        for _ in 0..eq_ids.len() {
                            let (ys, g4) = self.intro_n(g3, 1, &[], false, true)?;
                            let sgs = self.meta_cases(g4, ys[0], &[], false, None)?;
                            let [sg] = &sgs[..] else { return err("mk_iff: expected one case subgoal") };
                            for (&x, &v) in &sg.subst {
                                subst.insert(x, v);
                            }
                            g3 = sg.g;
                        }
                        (g3, fs, subst)
                    }
                };
                self.mk_iff_ctor_app(g, c, us, params.len(), &shape.kept, &fields, &fsub)?;
            }
        }
        self.m.set_lctx(lctx);
        Ok(self.mk_const_app("Iff.intro", &[], &[lhs, or_list, mp, mpr]))
    }

    /// The free variable `e` is.
    fn mvar_fvar(&mut self, e: Expr) -> R<u32> {
        match self.m.st_ref().get(e) {
            E::FVar(x) => Ok(x),
            _ => err("mk_iff: expected fvar"),
        }
    }

    /// Lean's `nCasesProd`: `cases` on the conjunction or existential `h` `n` times, with the components.
    fn n_cases_prod(&mut self, n: usize, g: u32, h: u32) -> R<(u32, Vec<Expr>, super::goal::FVarSubst)> {
        let (mut g, mut h) = (g, h);
        let mut out = Vec::new();
        let mut subst = super::goal::FVarSubst::default();
        for _ in 0..n {
            let sgs = self.meta_cases(g, h, &[], false, None)?;
            let [sg] = &sgs[..] else { return err("mk_iff: expected one case subgoal") };
            let [f1, f2] = sg.fields[..] else { return err("mk_iff: expected fvar") };
            for (&x, &v) in &sg.subst {
                subst.insert(x, v);
            }
            out.push(f1);
            h = self.mvar_fvar(f2)?;
            g = sg.g;
        }
        out.push(self.m.st().fvar(h));
        Ok((g, out, subst))
    }

    /// The constructor `c` closing the goal `g` (`toInductive`'s last step): the goal's first `nparams` variables,
    /// the kept fields, metavariables for the others, unified with the goal.
    fn mk_iff_ctor_app(&mut self, g: u32, c: Name, us: &[Level], nparams: usize, kept: &[bool], fields: &[Expr], fsub: &super::goal::FVarSubst) -> R<()> {
        let target = self.goal_type(g);
        let ps: Vec<Expr> = self.m.ctx_fvars(self.m.lctx()).into_iter().take(nparams).map(|x| self.m.st().fvar(x)).collect();
        let mut given: Vec<Option<Expr>> = ps.into_iter().map(Some).collect();
        let mut fs = fields.iter();
        for &b in kept {
            given.push(if b { fs.next().map(|&f| self.fsub_apply(fsub, f)) } else { None });
        }
        let mut e = self.m.st().cnst(c, us);
        let mut t = self.m.infer(e)?;
        for a in given {
            let t2 = self.m.whnf(t)?;
            let E::Pi(_, _, d, b) = self.m.st_ref().get(t2) else { return err("mk_iff: constructor arity") };
            let a = match a {
                Some(a) => a,
                None => self.m.new_mvar(d, MKind::Natural),
            };
            e = self.m.st().app(e, a);
            t = self.m.st().instantiate1(b, a);
        }
        let _ = self.m.is_def_eq(t, target)?;
        self.m.assign(g, e);
        Ok(())
    }

    /// The proof of the `j`-th of `n` disjuncts `t` (`select` then `existsi` and `constructor`): `kept` the witnesses.
    fn or_select(&mut self, t: Expr, j: usize, n: usize, kept: &[Expr], neqs: Option<usize>) -> R<Expr> {
        if n <= 1 {
            return self.prove_disjunct(t, kept, neqs);
        }
        let t = self.m.whnf_r(t)?;
        let (_, args) = self.m.st().app_args(t);
        let [a, b] = args[..] else { return err("mk_iff: a disjunction expected") };
        if j == 0 {
            let p = self.prove_disjunct(a, kept, neqs)?;
            Ok(self.mk_const_app("Or.inl", &[], &[a, b, p]))
        } else {
            let p = self.or_select(b, j - 1, n - 1, kept, neqs)?;
            Ok(self.mk_const_app("Or.inr", &[], &[a, b, p]))
        }
    }

    /// A proof of `∃ bs, ⋀ eqs` (or of its last proposition) with the witnesses `ws`.
    fn prove_disjunct(&mut self, t: Expr, ws: &[Expr], neqs: Option<usize>) -> R<Expr> {
        let (witnesses, last) = match neqs {
            None => (&ws[..ws.len() - 1], Some(ws[ws.len() - 1])),
            Some(_) => (ws, None),
        };
        self.prove_exists(t, witnesses, last, neqs.unwrap_or(0))
    }

    fn prove_exists(&mut self, t: Expr, ws: &[Expr], last: Option<Expr>, neqs: usize) -> R<Expr> {
        let Some((&w, rest)) = ws.split_first() else {
            return match last {
                Some(p) => Ok(p),
                None => self.prove_eqs(t, neqs),
            };
        };
        let (f, args) = self.m.st().app_args(t);
        let args = args.to_vec();
        let exists = self.m.n("Exists");
        if self.m.st_ref().is_const_of(f, exists) {
            let E::Const(_, ls) = self.m.st_ref().get(f) else { unreachable!() };
            let ls = self.m.st_ref().lv.list_get(ls).to_vec();
            let body = self.m.st().app(args[1], w);
            let body = self.m.st().head_beta(body);
            let p = self.prove_exists(body, rest, last, neqs)?;
            Ok(self.mk_const_app("Exists.intro", &ls, &[args[0], args[1], w, p]))
        } else {
            let p = self.prove_exists(args[1], rest, last, neqs)?;
            Ok(self.mk_const_app("And.intro", &[], &[args[0], args[1], w, p]))
        }
    }

    /// Proofs of `n` index equations `a = a` (and `True` for none).
    fn prove_eqs(&mut self, t: Expr, n: usize) -> R<Expr> {
        if n == 0 {
            return Ok(self.mk_const_app("True.intro", &[], &[]));
        }
        let (f, args) = self.m.st().app_args(t);
        let args = args.to_vec();
        if n > 1 {
            let a = self.prove_eqs(args[0], 1)?;
            let b = self.prove_eqs(args[1], n - 1)?;
            return Ok(self.mk_const_app("And.intro", &[], &[args[0], args[1], a, b]));
        }
        let E::Const(c, ls) = self.m.st_ref().get(f) else { return err("mk_iff: an equation expected") };
        let ls = self.m.st_ref().lv.list_get(ls).to_vec();
        if c == self.m.n("HEq") {
            Ok(self.mk_const_app("HEq.refl", &ls, &[args[0], args[1]]))
        } else {
            Ok(self.mk_const_app("Eq.refl", &ls, &[args[0], args[1]]))
        }
    }
}

/// The index of the flat type named `ty` among `infos`.
fn functor_index(infos: &[Const], ty: Name) -> usize {
    infos.iter().position(|k| k.name == ty).expect("a type of the block")
}
