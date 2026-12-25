//! Lean's `deriving` in a file build: `deriving` clauses of inductive types and structures, and the
//! `deriving instance … for …` command, run through native ports of Lean's deriving handlers
//! (`Lean.Elab.Deriving`). A handler adds the auxiliary definitions it builds as terms itself, and the commands
//! Lean's handler elaborates (instances, auxiliary functions) it builds as syntax (`deriving_stx`) for the build to
//! elaborate next in the same scope (`CommandEffects::commands`), under the names Lean's handler gives them, its
//! hygienic names from `mkFreshUserName`.
use super::Elab;
use super::lean_meta::traces::Part;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{Ex, R, err};
use crate::name::Name;
use crate::syntax::Syntax;

/// Lean's `MessageData.andList`: `a`, `a and b`, `a, b, and c`.
fn and_list(xs: &[String]) -> String {
    match xs {
        [] => "– none –".into(),
        [a] => a.clone(),
        [a, b] => format!("{a} and {b}"),
        [init @ .., last] => format!("{}, and {last}", init.join(", ")),
    }
}

/// Lean's `Deriving.Context` (`mkContext`): the instance name, the types of the derived type's mutual block, an
/// auxiliary function name for each, and whether the functions are `partial` (a nested or mutual block, or a
/// recursive type the class's functions do not recurse over structurally).
pub(super) struct DerivCtx {
    pub inst: Name,
    pub types: Vec<Induct>,
    pub aux: Vec<Name>,
    pub partial: bool,
}

impl DerivCtx {
    /// The auxiliary function of the block's type named `n`.
    pub(super) fn aux_of(&self, n: Option<Name>) -> Option<Name> {
        let n = n?;
        self.types.iter().position(|t| t.name == n).map(|i| self.aux[i])
    }
}

/// An inductive type as a handler reads it (Lean's `InductiveVal`).
#[derive(Clone)]
pub(super) struct Induct {
    pub name: Name,
    pub lparams: Vec<Name>,
    pub ty: Expr,
    pub nparams: usize,
    pub nindices: usize,
    pub ctors: Vec<Name>,
}

impl<C: Core> Elab<C> {
    /// Lean's `applyDerivingHandlers` for the inductive block declared by `cmds` (`names`): each class one of them
    /// derives, once, for every type of the block that derives it.
    pub(super) fn derive_block(&mut self, cmds: &[Syntax], names: &[Name]) -> R<()> {
        let classes_of: Vec<Vec<Syntax>> = cmds.iter().map(|c| {
            let d = c.arg(1);
            let slot = if d.kind() == self.k.inductive || d.kind() == self.k.coinductive { d.arg(6) } else { d.arg(5) };
            if slot.arg(0).nargs() == 0 { Vec::new() } else { slot.arg(0).arg(1).args().iter().filter(|a| a.atom_val().is_none()).cloned().collect() }
        }).collect();
        let key = |me: &Self, cls: &Syntax| me.m.st_ref().names.display(cls.arg(1).ident_name().unwrap_or(Name::ANON)).to_string();
        let mut processed: Vec<String> = Vec::new();
        for classes in &classes_of {
            for cls in classes {
                let k = key(self, cls);
                if processed.contains(&k) {
                    continue;
                }
                processed.push(k.clone());
                let types: Vec<Name> = names.iter().zip(&classes_of).filter(|(_, cs)| cs.iter().any(|c| key(self, c) == k)).map(|(&n, _)| n).collect();
                self.derive_class(cls, &types)?;
            }
        }
        Ok(())
    }

    /// The `deriving instance C₁, … for T₁, …` command (hook in `elab_command_core`).
    pub(super) fn derive_command(&mut self, c: &Syntax) -> R<()> {
        let mut types = Vec::new();
        let mut delta = false;
        for t in c.arg(5).args().iter().filter(|a| a.atom_val().is_none()) {
            if !t.is_ident() { return self.delta_derive_command(c) }
            let n = self.resolve_deriving_ident(t)?;
            delta |= matches!(self.m.find(n).map(|c| &c.kind), Some(crate::env::Kind::Def { .. }));
            types.push(n);
        }
        if delta {
            return self.delta_derive_command(c);
        }
        if c.arg(1).nargs() > 0 {
            return err("deriving noncomputable instance not supported yet");
        }
        for cls in c.arg(3).args().iter().filter(|a| a.atom_val().is_none()) {
            self.derive_class(cls, &types)?;
        }
        Ok(())
    }

    /// Lean's standalone delta deriving accepts applied definitions and class expressions, in command scope.
    fn delta_derive_command(&mut self, c: &Syntax) -> R<()> {
        let items = |list: Syntax| -> Vec<Syntax> { list.args().iter().filter(|a| a.atom_val().is_none()).cloned().collect() };
        self.derive_for_terms(&items(c.arg(5)), &items(c.arg(3)), c.arg(1).nargs() > 0)
    }

    /// A deriving class or target can come from a quotation with a preresolved constant.
    pub(super) fn resolve_deriving_ident(&mut self, stx: &Syntax) -> R<Name> {
        let Some(id) = stx.ident_name() else { return err("expected a deriving identifier") };
        let mut pre: Vec<_> = stx.pre().iter().filter_map(|p| match p {
            crate::syntax::Pre::Decl(n, fields) if fields.is_empty() => Some(*n),
            _ => None,
        }).collect();
        pre.sort_unstable();
        pre.dedup();
        match pre.as_slice() {
            [] => self.resolve_global_const(id),
            [name] => Ok(*name),
            _ => err(format!("ambiguous identifier '{}'", self.m.st_ref().names.display(id))),
        }
    }

    /// `realizeGlobalConstNoOverload`.
    pub(super) fn resolve_global_const(&mut self, id: Name) -> R<Name> {
        // `filterFieldList`: the candidates without fields, an unknown constant when there are none.
        let cs: Vec<Name> = self.resolve_global_logged(self.scope.ns, id)?.into_iter().filter(|(_, fs)| fs.is_empty()).map(|(n, _)| n).collect();
        match cs[..] {
            [n] => Ok(n),
            [] => Err(Ex::error(self.unknown_constant(id))),
            _ => err(format!("ambiguous identifier '{}'", self.m.st_ref().names.display(id))),
        }
    }

    /// A `derivingClass` (`@[expose]`? and the class) applied to `types` (`applyDerivingHandlers`).
    fn derive_class(&mut self, cls: &Syntax, types: &[Name]) -> R<()> {
        // `applyDerivingHandlers`: in a `meta` scope when every type is `meta`,
        let meta = self.scope.meta;
        if !meta {
            let mut all_meta = true;
            for &t in types {
                if !self.is_marked_meta(t)? {
                    all_meta = false;
                    break;
                }
            }
            self.scope.meta = all_meta;
        }
        // And public unless a type is private: the instances of a private type are private.
        let public = self.scope.public;
        self.scope.public = !types.iter().any(|&t| self.m.st_ref().names.is_private(t));
        let expose = self.scope.expose;
        self.scope.expose |= cls.arg(0).nargs() > 0;
        let class = cls.arg(1);
        let outer_ref = std::mem::replace(&mut self.deriving_ref, class.clone());
        // `DerivingClassView.applyHandlers` under `withRef view.ref`.
        let r = self.with_ref(&class, |me| me.resolve_deriving_ident(&class)
            .and_then(|class| me.derive_targets(class, types.to_vec().into_iter())));
        self.deriving_ref = outer_ref;
        self.scope.expose = expose;
        self.scope.meta = meta;
        self.scope.public = public;
        r
    }
    pub(super) fn derive_targets(&mut self, class: Name, mut targets: std::vec::IntoIter<Name>) -> R<()> {
        let name = self.m.st_ref().names.display(class);
        while let Some(&t) = targets.as_slice().first() {
            // Lean elaborates each target's generated commands before asking for the next
            // instance name or elaborating the next handler's binders.
            if !self.effects.commands.is_empty() {
                let reference = self.deriving_ref.clone();
                self.queue_handler_command(super::command::HandlerCommand::Derive { class, targets, reference });
                return Ok(());
            }
            // Whether the handler applied (Lean's handlers return it). The native ports stand in for the toolchain's
            // handlers; a class a project registered a handler for runs Lean's `applyDerivingHandlers`, the project's
            // first.
            let native = matches!(name.as_str(), "Inhabited" | "BEq" | "DecidableEq" | "Repr" | "Hashable" | "ReflBEq" | "LawfulBEq" | "SizeOf" | "Lean.ToJson");
            if native && !self.lean_meta_deriving_handlers_are_toolchain(class)? {
                return self.lean_meta_derive(class, targets.as_slice());
            }
            let handler: fn(&mut Self, Name) -> R<bool> = match name.as_str() {
                "Inhabited" => |me, t| me.derive_inhabited(t).map(|()| true),
                "BEq" => Self::derive_beq,
                "DecidableEq" => Self::derive_dec_eq,
                "Repr" => Self::derive_repr,
                "Hashable" => Self::derive_hashable,
                "Lean.ToJson" => Self::derive_to_json,
                "ReflBEq" => |me, t| me.derive_lawful_class(t, "ReflBEq").map(|()| true),
                "LawfulBEq" => |me, t| me.derive_lawful_class(t, "LawfulBEq").map(|()| true),
                "SizeOf" => |me, t| me.derive_size_of(t).map(|()| true),
                _ => return self.lean_meta_derive(class, targets.as_slice()),
            };
            // The builtin handlers run each target in `withoutExposeFromCtors`.
            let expose = self.scope.expose;
            if expose && self.has_private_deriving_ctor(t) {
                if !self.m.st_ref().names.is_private(t) {
                    use crate::meta::msg_data::MsgData;
                    return self.throw_msg(crate::md!["cannot use `deriving ... @[expose]` with `", MsgData::ConstName(t), "` as it has one or more private constructors"]);
                }
                self.scope.expose = false;
            }
            let r = handler(self, t);
            self.scope.expose = expose;
            if !r? {
                let names = &self.m.st_ref().names;
                let types: Vec<String> = targets.as_slice().iter().map(|&t| format!("`{}`", names.display(t))).collect();
                return err(format!("None of the deriving handlers for class `{name}` applied to {}", and_list(&types)));
            }
            targets.next();
        }
        Ok(())
    }

    fn has_private_deriving_ctor(&self, t: Name) -> bool {
        let Some(crate::env::Kind::Induct { all, .. }) = self.m.find(t).map(|c| &c.kind) else { return false };
        all.iter().any(|&ind| {
            matches!(self.m.find(ind).map(|c| &c.kind), Some(crate::env::Kind::Induct { ctors, .. })
                if ctors.iter().any(|&c| self.m.st_ref().names.is_private(c)))
        })
    }

    fn derive_size_of(&mut self, t: Name) -> R<()> {
        use crate::modules::Exported;
        let exported = if self.module_file && self.m.st_ref().names.is_private(t) { Exported::Absent } else { Exported::AsIs };
        let functions_export = if self.module_file && exported == Exported::AsIs && self.has_private_deriving_ctor(t) { Exported::Axiom } else { exported };
        self.add_size_of_instances(t, functions_export, exported)
    }

    pub(super) fn induct(&self, n: Name) -> R<Induct> {
        let c = self.m.find(n).ok_or_else(|| Ex::error(format!("unknown constant {}", self.m.st_ref().names.display(n))))?;
        let crate::env::Kind::Induct { nparams, nindices, ctors, .. } = &c.kind else { return err("not an inductive type") };
        Ok(Induct { name: n, lparams: c.lparams.clone(), ty: c.ty, nparams: *nparams as usize, nindices: *nindices as usize, ctors: ctors.clone() })
    }

    /// Lean's `mkContext className fnPrefix typeName supportsRec`.
    pub(super) fn deriving_context(&mut self, class: &str, prefix: &str, t: Name, supports_rec: bool) -> R<DerivCtx> {
        let Some(crate::env::Kind::Induct { all, nnested, is_rec, .. }) = self.m.find(t).map(|c| c.kind.clone()) else {
            return err("not an inductive type");
        };
        let types = all.iter().map(|&n| self.induct(n)).collect::<R<Vec<_>>>()?;
        let ind = self.induct(t)?;
        let inst = self.derived_inst_name(class, &ind)?;
        let aux = if all.len() == 1 {
            vec![self.m.st().names.str(inst, prefix)]
        } else {
            (1..=all.len()).map(|i| self.m.st().names.str(inst, &format!("{prefix}_{i}"))).collect()
        };
        Ok(DerivCtx { inst, types, aux, partial: nnested > 0 || all.len() > 1 || (is_rec && !supports_rec) })
    }

    /// `mkLocalInstanceLetDecls` and `mkLet`: `let localinst {indices} : class (@Tⱼ params indices) := ⟨auxⱼ⟩; …`
    /// around `body` for each type of the block, outermost first, `args`' parameters those of the function's header.
    pub(super) fn local_instance_lets(&mut self, ctx: &DerivCtx, class: &str, args: &[Syntax], body: Syntax) -> R<Syntax> {
        let cls = self.m.n(class);
        let mut lets = Vec::new();
        for (ind_j, &aux_j) in ctx.types.iter().zip(&ctx.aux) {
            let curr = self.induct_arg_names(ind_j)?;
            let idx: Vec<Syntax> = curr[ind_j.nparams..].to_vec();
            let binders: Vec<Syntax> = idx.iter().map(|a| self.ds_implicit_binder(a.clone())).collect();
            let mut targs: Vec<Syntax> = args[..ind_j.nparams].to_vec();
            targs.extend(idx);
            let tj = self.ds_cident(ind_j.name);
            let app = self.ds_explicit_app(tj, targs);
            let cls_id = self.ds_cident(cls);
            let ty = self.ds_app(cls_id, vec![app]);
            let val = self.ds_anon_ctor(Syntax::ident(aux_j));
            let x = self.ds_fresh("localinst");
            lets.push((x, binders, ty, val));
        }
        let mut body = body;
        for (x, binders, ty, val) in lets.into_iter().rev() {
            body = self.ds_let_typed(x, binders, ty, val, body);
        }
        Ok(body)
    }

    /// A handler's `linear_construction_threshold` option (default 10): from how many constructors on it builds its
    /// function with `mkCasesOnSameCtor`, linear in the constructors.
    pub(super) fn linear_construction_threshold(&self, option: &str) -> usize {
        self.scope_option(option).and_then(|v| v.parse().ok()).unwrap_or(10)
    }

    /// A block's auxiliary definitions as one command: a `mutual` block when there are several.
    pub(super) fn ds_aux_block(&mut self, mut defs: Vec<Syntax>) -> Syntax {
        if defs.len() == 1 { defs.pop().expect("a definition") } else { self.ds_mutual(defs) }
    }

    /// `mkInstName`: the instance's binders `{a₁} … {aₙ}` (fresh names, `mkInductArgNames`) and type `class (@T a₁ …
    /// aₙ)` as syntax, named by `mkBaseNameWithSuffix'`.
    pub(super) fn derived_inst_name(&mut self, class: &str, t: &Induct) -> R<Name> {
        let args = self.induct_arg_names(t)?;
        let binders: Vec<Syntax> = args.iter().map(|a| self.ds_implicit_binder(a.clone())).collect();
        let head = self.ds_cident(t.name);
        let ind_type = self.ds_explicit_app(head, args);
        let cls = self.m.n(class);
        let cls = self.ds_cident(cls);
        let ty = self.ds_app(cls, vec![ind_type]);
        self.base_name_with_suffix_stx("inst", &binders, &ty)
    }

    /// `NameGen.mkBaseNameWithSuffix' pre binders type`: the binders (auto-bound implicits allowed) and the type
    /// elaborated, without error recovery, and named by `mkBaseNameWithSuffix`, or a fresh `pre` when that fails; made
    /// unused in the current namespace. Unlike the `instance` command's `mkInstanceName`, it runs in the caller's
    /// elaboration: only the local context is left as it was.
    pub(super) fn base_name_with_suffix_stx(&mut self, pre: &str, binders: &[Syntax], ty: &Syntax) -> R<Name> {
        let lctx = self.m.lctx();
        let name = self.with_auto_bound(|me| me.elab_binders_then(binders, |me, xs| me.without_err_to_sorry(|me| {
            let t = me.elab_type(ty)?;
            let t = me.m.mk_forall(&xs, t)?;
            me.base_name_with_suffix(pre, t)
        })));
        self.m.set_lctx(lctx);
        let name = match name {
            Ok((n, _)) => n,
            Err(e) if e.is_runtime() => return Err(e),
            Err(_) => self.macro_scoped(pre),
        };
        self.unused_base_name(name)
    }

    /// Lean's `Inhabited` handler (`mkInhabitedInstanceHandler`): the first constructor, without and then with
    /// `Inhabited` hypotheses on the parameters, whose fields all have default values gives the auxiliary
    /// definition `instInhabitedT.default`, and the instance on it.
    fn derive_inhabited(&mut self, t: Name) -> R<()> {
        let ind = self.induct(t)?;
        for hyps in [false, true] {
            for &ctor in &ind.ctors {
                if self.inhabited_using(&ind, ctor, hyps)? {
                    return Ok(());
                }
            }
        }
        err(format!("failed to generate `Inhabited` instance for `{}`", self.m.st_ref().names.display(t)))
    }

    fn inhabited_using(&mut self, ind: &Induct, ctor: Name, hyps: bool) -> R<bool> {
        let public = !self.m.st_ref().names.is_private(ctor);
        let Some(cmd) = self.with_exporting(public, |me| me.inhabited_instance_cmd(ind, ctor, hyps))? else {
            return Ok(false);
        };
        self.ds_command(cmd);
        Ok(true)
    }

    fn inhabited_instance_cmd(&mut self, ind: &Induct, ctor: Name, hyps: bool) -> R<Option<Syntax>> {
        let inst = self.derived_inst_name("Inhabited", ind)?;
        let aux = {
            let mutual = matches!(self.m.find(ind.name).map(|c| &c.kind), Some(crate::env::Kind::Induct { all, .. }) if all.len() > 1);
            let d = self.m.n(if mutual { "default_1" } else { "default" });
            let full = self.m.st().names.append(inst, d);
            self.m.st().names.append(self.scope.ns, full)
        };
        let lctx = self.m.lctx();
        let s = self.save_elab();
        let before = self.aux_decls.len();
        let declaration = std::mem::replace(&mut self.decl_name, aux);
        let r = self.without_err_to_sorry(|me| me.with_aux_name_base(aux, |me| me.inhabited_value(ind, ctor, hyps)));
        self.decl_name = declaration;
        let (aux_ty, aux_val, used) = match r {
            Ok(v) => v,
            Err(_) => {
                self.restore_elab(&s);
                self.m.set_lctx(lctx);
                return Ok(None);
            }
        };
        self.m.set_lctx(lctx);
        self.commit_aux_since(before)?;
        let hints = self.regular_hints(aux_val);
        let unsafe_ = self.mentions_unsafe(aux_ty) || self.mentions_unsafe(aux_val);
        let c = crate::env::Const { name: aux, lparams: ind.lparams.clone(), ty: aux_ty, kind: crate::env::Kind::Def { value: aux_val, hints, all: crate::env::Block::Alone, partial: false }, unsafe_ };
        // `addDecl` in the handler's exporting context (`withExporting (isExporting := !isPrivateName ctorName)`):
        // the body is public unless the constructor is private.
        let export = if !self.module_file || self.exporting() {
            crate::modules::Exported::AsIs
        } else {
            crate::modules::Exported::Axiom
        };
        self.install_const(c, export)?;
        self.register_name_prefixes(aux)?;
        let added = self.m.env_get(aux).cloned().expect("a constant add_const added");
        self.effects.consts.push(added);
        // `addAndCompile (markMeta := isMeta)`.
        if self.is_marked_meta(ind.name)? {
            self.mark_meta(aux);
        }
        self.compile_published(&[aux])?;
        self.enable_realizations(aux);
        // The instance command (`mkInstanceCmdWith`): `instance inst {a}… [Inhabited a]… : Inhabited (@T a…) :=
        // ⟨aux⟩`.
        let mut binders = Vec::new();
        let mut args = Vec::new();
        for i in 0..ind.nparams + ind.nindices {
            let a = self.ds_fresh("a");
            binders.push(self.ds_implicit_binder(a.clone()));
            if used.contains(&i) {
                let inhabited = self.ds_q("Inhabited", &["Inhabited"]);
                let t = self.ds_app(inhabited, vec![a.clone()]);
                binders.push(self.ds_inst_binder(t));
            }
            args.push(a);
        }
        let t = self.ds_cident(ind.name);
        let t = self.ds_explicit_app(t, args);
        let inhabited = self.ds_q("Inhabited", &["Inhabited"]);
        let ty = self.ds_app(inhabited, vec![t]);
        let v = self.ds_cident(aux);
        let v = self.ds_anon_ctor(v);
        let cmd = self.ds_instance(Some(inst), binders, ty, v);
        self.deriving_trace("Elab.Deriving.inhabited", Part::Syntax(&cmd))?;
        Ok(Some(cmd))
    }

    /// `mkDefaultValue`: the constructor applied to the parameters and to default values of its fields, abstracted
    /// over the type's arguments and the `Inhabited` hypotheses it uses; and their parameter positions.
    fn inhabited_value(&mut self, ind: &Induct, ctor: Name, hyps: bool) -> R<(Expr, Expr, Vec<usize>)> {
        let mut ty = ind.ty;
        let mut xs = Vec::new();
        loop {
            if !matches!(self.m.st_ref().get(ty), E::Pi(..)) {
                ty = self.m.whnf(ty)?;
            }
            let E::Pi(n, _, dom, body) = self.m.st_ref().get(ty) else { break };
            let x = self.m.push_local(n, dom, None, BI::Implicit, false);
            xs.push(x);
            ty = self.m.st().instantiate1(body, x);
        }
        let mut insts = Vec::new();
        if hyps {
            self.inhabited_hypotheses(ind, ctor, &xs, 0, &mut insts)
        } else {
            self.inhabited_constructor_value(ind, ctor, &xs, &insts)
        }
    }

    /// Try the rest of the constructor with an `Inhabited` hypothesis, including
    /// unification and default synthesis. A failed continuation omits this hypothesis.
    fn inhabited_hypotheses(&mut self, ind: &Induct, ctor: Name, xs: &[Expr], i: usize, insts: &mut Vec<(usize, Expr)>) -> R<(Expr, Expr, Vec<usize>)> {
        if i == ind.nparams {
            return self.inhabited_constructor_value(ind, ctor, xs, insts);
        }
        let saved = self.save_elab();
        let ctx = self.m.lctx();
        let attempt = (|| {
            let t = self.mk_app_m("Inhabited", &[xs[i]])?;
            if !self.m.is_type_correct(t) { return err("invalid Inhabited hypothesis"); }
            let n = self.macro_scoped("inst");
            let inst = self.m.push_local(n, t, None, BI::Inst, false);
            insts.push((i, inst));
            let r = self.inhabited_hypotheses(ind, ctor, xs, i + 1, insts);
            insts.pop();
            r
        })();
        self.m.set_lctx(ctx);
        if attempt.is_ok() { return attempt; }
        self.restore_elab(&saved);
        self.inhabited_hypotheses(ind, ctor, xs, i + 1, insts)
    }

    fn inhabited_constructor_value(&mut self, ind: &Induct, ctor: Name, xs: &[Expr], insts: &[(usize, Expr)]) -> R<(Expr, Expr, Vec<usize>)> {
        let us: Vec<_> = ind.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let head = self.m.st().cnst(ind.name, &us);
        let ty = self.m.st().apps(head, xs);
        let val = if self.m.info().structures.contains_key(&ind.name) {
            // `struct_inst_default%`, elaborated and synthesized.
            let stx = Syntax::node(self.k.struct_inst_default, vec![Syntax::atom("struct_inst_default%")]);
            let recover = std::mem::replace(&mut self.err_to_sorry, false);
            let value = self.with_synthesize(|me| me.elab(&stx, Some(ty)));
            self.err_to_sorry = recover;
            value?
        } else {
            let ctor_c = self.m.st().cnst(ctor, &us);
            let val = self.m.st().apps(ctor_c, &xs[..ind.nparams]);
            let mut vt = self.m.infer(val)?;
            let mut args = Vec::new();
            loop {
                vt = self.m.whnf(vt)?;
                let E::Pi(_, _, d, b) = self.m.st_ref().get(vt) else { break };
                let x = self.m.new_mvar(d, crate::meta::MKind::Natural);
                args.push(x);
                vt = self.m.st().instantiate1(b, x);
            }
            if !self.m.is_def_eq(ty, vt)? {
                return err("cannot unify the type with the constructor's");
            }
            self.m.st().apps(val, &args)
        };
        let ctx = self.m.lctx();
        for m in self.mvars_no_delayed_pub(val) {
            if !self.m.is_assigned(m) {
                let ty = self.enter_goal(m);
                let d = self.mk_default(ty);
                self.m.set_lctx(ctx);
                self.m.assign(m, d?);
            }
        }
        let val = self.m.instantiate_mvars(val);
        if self.m.st_ref().ex.has_any_mvar(val) {
            return self.throw_msg(crate::md!["default value contains metavariables", crate::meta::msg_data::MsgData::InlineExprTrailing(val)]);
        }
        let mut binders = xs.to_vec();
        let mut used = Vec::new();
        if !insts.is_empty() {
            let mut fvars = rustc_hash::FxHashSet::default();
            self.collect_fvars(val, &mut fvars);
            for &(index, x) in insts {
                if fvars.contains(&self.m.fvar_id(x)) {
                    binders.push(x);
                    used.push(index);
                }
            }
        }
        let aux_type = self.m.mk_forall(&binders, ty)?;
        let aux_value = self.m.mk_lambda(&binders, val)?;
        Ok((aux_type, aux_value, used))
    }

    /// Lean's `mkDefault`: `default` of `t` (`Inhabited.default t inst`).
    pub(super) fn mk_default(&mut self, t: Expr) -> R<Expr> {
        let default = self.m.n("Inhabited.default");
        self.mk_app_opt_m(default, &[Some(t), None])
    }

    /// `mkAppM class #[arg]` for a class of one argument: its universe levels those that make `arg` fit.
    pub(super) fn mk_app_class(&mut self, class: Name, arg: Expr) -> R<Expr> {
        let n = self.m.find(class).map(|c| c.lparams.len()).ok_or_else(|| Ex::error("unknown class"))?;
        let us: Vec<_> = (0..n).map(|_| self.m.new_lmvar()).collect();
        let c = self.m.st().cnst(class, &us);
        let ct = self.m.infer(c)?;
        let ct = self.m.whnf(ct)?;
        let E::Pi(_, _, d, _) = self.m.st_ref().get(ct) else { return err("a class of no argument") };
        let at = self.m.infer(arg)?;
        if !self.m.is_def_eq(at, d)? {
            return err("the argument does not fit the class");
        }
        let app = self.m.st().app(c, arg);
        Ok(self.m.instantiate_mvars(app))
    }

    fn uses_local(&self, e: Expr, x: Expr) -> bool {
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
}

/// A handler's view of a constructor's fields: per field (in order) its name in the patterns of the two sides, and
/// what comparing it takes.
pub(super) struct FieldView {
    pub a: Syntax,
    /// The second side's name; none for a field that occurs in the constructor's result type (or in a type of one
    /// that does), whose second pattern is `.(a)`.
    pub b: Option<Syntax>,
    pub prop: bool,
    /// The head constant of its type (`isAppOf`).
    pub head: Option<Name>,
    /// A later field's type mentions it.
    pub used_later: bool,
}

/// `mkHeader className arity`: the binders `{a₁} … {aₙ}`, `[className aᵢ]` for the parameters where that is
/// type-correct, and `(x₁ : T a₁ … aₙ) …`; the argument names and target names.
pub(super) struct Header {
    pub binders: Vec<Syntax>,
    pub args: Vec<Syntax>,
    pub targets: Vec<Syntax>,
}

impl<C: Core> Elab<C> {
    pub(super) fn header(&mut self, class: &str, arity: usize, ind: &Induct) -> R<Header> {
        let args = self.induct_arg_names(ind)?;
        let mut binders: Vec<Syntax> = args.iter().map(|a| self.ds_implicit_binder(a.clone())).collect();
        let t = self.ds_cident(ind.name);
        let target_type = self.ds_explicit_app(t, args.clone());
        let targets: Vec<Syntax> = (0..arity).map(|_| self.ds_fresh("x")).collect();
        binders.extend(self.inst_implicit_binders(class, ind, &args)?);
        for t in &targets {
            binders.push(self.ds_explicit_binder(t.clone(), target_type.clone()));
        }
        Ok(Header { binders, args, targets })
    }

    /// `mkInductArgNames`: a fresh user name for each parameter and index, its binder's name without macro scopes.
    pub(super) fn induct_arg_names(&mut self, ind: &Induct) -> R<Vec<Syntax>> {
        let lctx = self.m.lctx();
        let (xs, _) = self.m.forall_telescope_reducing(ind.ty)?;
        let ctx = self.m.lctx();
        let names: Vec<Name> = xs.iter().map(|&x| {
            let id = self.m.fvar_id(x);
            self.m.local_name(ctx, id)
        }).collect();
        self.m.set_lctx(lctx);
        Ok(names.into_iter().map(|n| {
            let base = self.m.st().names.erase_macro_scopes(n);
            let k = self.fresh_macro_scope();
            Syntax::ident(self.add_scope(base, k))
        }).collect())
    }

    /// `mkInstImplicitBinders`: `[class a]` for each parameter `a` where it is type-correct.
    pub(super) fn inst_implicit_binders(&mut self, class: &str, ind: &Induct, args: &[Syntax]) -> R<Vec<Syntax>> {
        let cls = self.m.n(class);
        let mut out = Vec::new();
        for i in self.inst_implicit_params(class, ind)? {
            let c = self.ds_cident(cls);
            let t = self.ds_app(c, vec![args[i].clone()]);
            out.push(self.ds_inst_binder(t));
        }
        Ok(out)
    }

    /// `mkInstImplicitBinders`: the parameters `p` for which `class p` is type-correct.
    pub(super) fn inst_implicit_params(&mut self, class: &str, ind: &Induct) -> R<Vec<usize>> {
        let cls = self.m.n(class);
        let lctx = self.m.lctx();
        let s = self.m.save();
        let (xs, _) = self.m.forall_telescope_reducing(ind.ty)?;
        let mut out = Vec::new();
        for (i, &x) in xs[..ind.nparams].iter().enumerate() {
            if let Ok(t) = self.mk_app_class(cls, x)
                && self.m.is_type_correct(t)
            {
                out.push(i);
            }
        }
        self.m.restore(s);
        self.m.set_lctx(lctx);
        Ok(out)
    }

    /// The fields of constructor `ctor` of `ind`, named for patterns.
    pub(super) fn field_views(&mut self, ind: &Induct, ctor: Name) -> R<Vec<FieldView>> {
        let c = self.m.find(ctor).cloned().ok_or_else(|| Ex::error("unknown constructor"))?;
        let lctx = self.m.lctx();
        let (xs, ty) = self.m.forall_telescope_reducing(c.ty)?;
        let ty = self.m.st().head_beta(ty);
        let fields = &xs[ind.nparams..];
        let mut out = Vec::new();
        for (i, &x) in fields.iter().enumerate() {
            let dependent = self.occurs_or_in_type(x, ty);
            let xt = self.m.infer(x)?;
            let prop = self.m.is_prop(xt)?;
            let head = self.m.st_ref().head_const(xt);
            let mut used_later = false;
            for &y in &fields[i + 1..] {
                let yt = self.m.infer(y)?;
                if self.uses_local(yt, x) {
                    used_later = true;
                }
            }
            let a = self.ds_fresh("a");
            let b = (!dependent).then(|| self.ds_fresh("b"));
            out.push(FieldView { a, b, prop, head, used_later });
        }
        self.m.set_lctx(lctx);
        Ok(out)
    }

    /// `occursOrInType`: `x` occurs in `t`, or in the type of a local `t` mentions.
    pub(super) fn occurs_or_in_type(&mut self, x: Expr, t: Expr) -> bool {
        let st = self.m.st_ref();
        let mut todo = vec![t];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(y) = todo.pop() {
            if y == x {
                return true;
            }
            if !seen.insert(y) {
                continue;
            }
            match st.get(y) {
                E::FVar(i) => {
                    if self.uses_local(self.m.fdecl(i).ty, x) {
                        return true;
                    }
                }
                E::App(f, a) => todo.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([t, b]),
                E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
                E::Proj(_, _, z) | E::MData(_, z) => todo.push(z),
                _ => {}
            }
        }
        false
    }

    /// The `ReflBEq` and `LawfulBEq` handlers' checks: neither derives for a mutual or nested inductive type.
    pub(super) fn plain_inductive(&mut self, ind: &Induct, what: &str) -> R<()> {
        let c = self.m.find(ind.name).cloned().ok_or_else(|| Ex::error("unknown type"))?;
        let crate::env::Kind::Induct { all, nnested, .. } = &c.kind else { return err("not an inductive type") };
        if all.len() > 1 {
            return err(format!("Deriving `{what}` for mutual inductives is not supported"));
        }
        if *nnested > 0 {
            return err(format!("Deriving `{what}` for nested inductives is not supported"));
        }
        Ok(())
    }

    /// The `instance` command of `mkInstanceCmds`: `instance inst {a…} [class aᵢ]… : class (@T a…) := ⟨fn⟩`.
    pub(super) fn instance_cmd(&mut self, class: &str, ind: &Induct, inst: Name, aux: Name, anon_ctor: bool) -> R<Syntax> {
        let args = self.induct_arg_names(ind)?;
        let mut binders: Vec<Syntax> = args.iter().map(|a| self.ds_implicit_binder(a.clone())).collect();
        binders.extend(self.inst_implicit_binders(class, ind, &args)?);
        let t = self.ds_cident(ind.name);
        let t = self.ds_explicit_app(t, args);
        let cls = self.m.n(class);
        let cls_id = self.ds_cident(cls);
        let ty = self.ds_app(cls_id, vec![t]);
        let v = Syntax::ident(aux);
        let v = if anon_ctor { self.ds_anon_ctor(v) } else { v };
        Ok(self.ds_instance(Some(inst), binders, ty, v))
    }

    /// Lean's `ReflBEq` and `LawfulBEq` handlers (`mkReflBEqInstanceCmds`, `mkLawfulBEqInstanceCmds`): the instance
    /// `instance {a…} [BEq aᵢ]… [class aᵢ]… : class (@T a…)`, its proof by `deriving_ReflEq_tactic`
    /// (`where rfl := by …`) or `deriving_LawfulEq_tactic` (`:= LawfulBEq.mk (by …)`).
    fn derive_lawful_class(&mut self, t: Name, class: &str) -> R<()> {
        let ind = self.induct(t)?;
        self.plain_inductive(&ind, class)?;
        let args = self.induct_arg_names(&ind)?;
        let mut binders: Vec<Syntax> = args.iter().map(|a| self.ds_implicit_binder(a.clone())).collect();
        binders.extend(self.inst_implicit_binders("BEq", &ind, &args)?);
        binders.extend(self.inst_implicit_binders(class, &ind, &args)?);
        let t = self.ds_cident(ind.name);
        let ind_ty = self.ds_explicit_app(t, args);
        let cls = self.m.n(class);
        let cls_id = self.ds_cident(cls);
        let ty = self.ds_app(cls_id, vec![ind_ty]);
        let (cmd, trace) = if class == "ReflBEq" {
            let tac = self.ds_tactic_kind("DerivingHelpers.tacticDeriving_ReflEq_tactic", "deriving_ReflEq_tactic");
            let proof = self.ds_by(vec![tac]);
            let rfl = Syntax::ident(self.m.n("rfl"));
            (self.ds_instance_where(binders, ty, vec![(rfl, proof)]), "Elab.Deriving.reflBEq")
        } else {
            let tac = self.ds_tactic_kind("tacticDeriving_LawfulEq_tactic", "deriving_LawfulEq_tactic");
            let proof = self.ds_by(vec![tac]);
            let proof = self.ds_paren(proof);
            let mk = self.ds_q("LawfulBEq.mk", &["LawfulBEq.mk"]);
            let v = self.ds_app(mk, vec![proof]);
            (self.ds_instance(None, binders, ty, v), "Elab.Deriving.lawfulBEq")
        };
        self.deriving_trace(trace, Part::Syntaxes(std::slice::from_ref(&cmd)))?;
        self.ds_command(cmd);
        Ok(())
    }

    /// Lean's `BEq` handler (`mkBEqInstance`): the auxiliary function `instBEqT.beq` comparing constructor by
    /// constructor (`mkMatchOld`), or the constructor indices of an enumeration, the instance and its `@[method_specs]`.
    /// Lean's `BEq` handler (`mkBEqInstance`): the enumeration's `ctorIdx` comparison, or a `beq` function for each
    /// type of the block (`mkMutualBlock`, `partial` with local instances when `mkContext` says so), and the instance,
    /// with `method_specs` unless the functions are partial.
    fn derive_beq(&mut self, t: Name) -> R<bool> {
        let ctx = self.deriving_context("BEq", "beq", t, true)?;
        let ind = self.induct(t)?;
        let block = if self.is_enum_type(t) {
            // `mkBEqEnumFun`: `def aux (x y : T) : Bool := x.ctorIdx == y.ctorIdx`.
            let ctor_idx = self.m.n("ctorIdx");
            let (x, y) = (self.ds_q("x", &[]), self.ds_q("y", &[]));
            let ty = self.ds_cident(t);
            let binder = self.stx(
                r#"(Lean.Parser.Term.explicitBinder "(" (null $x $y) (null ":" $t) (null) ")")"#,
                &[("x", super::stx_tmpl::Bind::One(x.clone())), ("y", super::stx_tmpl::Bind::One(y.clone())), ("t", super::stx_tmpl::Bind::One(ty))],
            );
            let (xi, yi) = (self.ds_field(&x, ctor_idx), self.ds_field(&y, ctor_idx));
            let body = self.ds_binop("term_==_", "==", xi, yi);
            let bool_ = self.ds_q("Bool", &["Bool"]);
            self.ds_def(false, false, ctx.aux[0], vec![binder], bool_, body, None)
        } else {
            // `mkMutualBlock`: `mutual set_option match.ignoreUnusedAlts true $auxDefs* end`.
            let mut cmds = vec![self.ds_set_option_cmd("match.ignoreUnusedAlts", "true")];
            for (ind_i, &aux) in ctx.types.clone().iter().zip(&ctx.aux.clone()) {
                let h = self.header("BEq", 2, ind_i)?;
                let body = if ind_i.ctors.len() >= self.linear_construction_threshold("deriving.beq.linear_construction_threshold") {
                    self.beq_match_new(ind_i, &h, aux)?
                } else {
                    self.beq_match_old(ind_i, &h, aux)?
                };
                let body = if ctx.partial { self.local_instance_lets(&ctx, "BEq", &h.args, body)? } else { body };
                let bool_ = self.ds_q("Bool", &["Bool"]);
                cmds.push(self.ds_def(false, ctx.partial, aux, h.binders, bool_, body, None));
            }
            self.ds_mutual(cmds)
        };
        let aux = ctx.aux_of(Some(t)).expect("the type in its block");
        let cmd = self.instance_cmd("BEq", &ind, ctx.inst, aux, true)?;
        self.deriving_trace("Elab.Deriving.beq", Part::Syntaxes(&[block.clone(), cmd.clone()]))?;
        self.ds_command(block);
        self.ds_command(cmd);
        if !ctx.partial {
            let attr = self.ds_method_specs_attribute(Syntax::ident(ctx.inst));
            self.ds_command(attr);
        }
        Ok(true)
    }

    /// `trace[cls] "\n{cmds}"` of a deriving handler.
    fn deriving_trace(&mut self, class: &str, cmds: Part<'_>) -> R<()> {
        if !self.trace_enabled(class)? {
            return Ok(());
        }
        self.capture_trace(class, &[Part::Text("\n"), cmds])
    }

    /// The `rhs` of BEq's alternatives, extended by the field `(a, b)` from the last field in: `aux a b` for a field
    /// of the type itself, `if h : a == b then by cases (eq_of_beq h); exact rhs else false` when a later field's
    /// type mentions it, `a == b` otherwise, joined by `&&`.
    fn beq_field(&mut self, rhs: Option<Syntax>, a: Syntax, b: Syntax, own: Option<Name>, used_later: bool) -> Syntax {
        if let Some(aux) = own {
            let cmp = self.ds_app(Syntax::ident(aux), vec![a, b]);
            return match rhs {
                None => cmp,
                Some(r) => self.ds_binop("term_&&_", "&&", cmp, r),
            };
        }
        if used_later {
            let inner = rhs.unwrap_or_else(|| self.ds_q("true", &["Bool.true"]));
            let hh = self.ds_q("h", &[]);
            let c = self.ds_binop("term_==_", "==", a, b);
            let eq_of_beq = self.ds_q("eq_of_beq", &["LawfulBEq.eq_of_beq"]);
            let e = self.ds_app(eq_of_beq, vec![hh.clone()]);
            let e = self.ds_paren(e);
            let cases = self.ds_tac_cases(e);
            let exact = self.ds_tac_exact(inner);
            let by = self.ds_by(vec![cases, exact]);
            let fls = self.ds_q("false", &["Bool.false"]);
            return self.ds_dep_if(hh, c, by, fls);
        }
        let cmp = self.ds_binop("term_==_", "==", a, b);
        match rhs {
            None => cmp,
            Some(r) => self.ds_binop("term_&&_", "&&", cmp, r),
        }
    }

    /// BEq's `mkMatchOld`: a match on the indices and the two targets, an alternative for each constructor comparing
    /// its fields from the last in, and `false` for different constructors.
    fn beq_match_old(&mut self, ind: &Induct, h: &Header, aux: Name) -> R<Syntax> {
        let ind = ind.clone();
        let mut alts = Vec::new();
        for &ctor in &ind.ctors.clone() {
            let c = self.m.find(ctor).cloned().ok_or_else(|| Ex::error("unknown constructor"))?;
            let lctx = self.m.lctx();
            let (xs, ty) = self.m.forall_telescope_reducing(c.ty)?;
            let ty = self.m.st().head_beta(ty);
            let mut pats: Vec<Syntax> = (0..ind.nindices).map(|_| self.ds_hole()).collect();
            let (mut args1, mut args2) = (Vec::new(), Vec::new());
            let mut rhs: Option<Syntax> = None;
            let fields = &xs[ind.nparams..];
            for (pos, &x) in fields.iter().enumerate().rev() {
                if self.occurs_or_in_type(x, ty) {
                    let a = self.ds_fresh("a");
                    args1.push(a.clone());
                    args2.push(self.ds_inaccessible(a));
                    continue;
                }
                let (a, b) = (self.ds_fresh("a"), self.ds_fresh("b"));
                args1.push(a.clone());
                args2.push(b.clone());
                let xt = self.m.infer(x)?;
                if self.m.is_prop(xt)? {
                    continue;
                }
                let own = (self.m.st_ref().head_const(xt) == Some(ind.name)).then_some(aux);
                let mut used_later = false;
                for &y in &fields[pos + 1..] {
                    let yt = self.m.infer(y)?;
                    used_later |= self.uses_local(yt, x);
                }
                rhs = Some(self.beq_field(rhs, a, b, own, used_later));
            }
            self.m.set_lctx(lctx);
            for _ in 0..ind.nparams {
                args1.push(self.ds_hole());
                args2.push(self.ds_hole());
            }
            args1.reverse();
            args2.reverse();
            let cid = Syntax::ident(ctor);
            pats.push(self.ds_explicit_app(cid.clone(), args1));
            pats.push(self.ds_explicit_app(cid, args2));
            let rhs = rhs.unwrap_or_else(|| self.ds_q("true", &["Bool.true"]));
            alts.push((pats, rhs));
        }
        // `mkElseAlt`.
        let mut pats: Vec<Syntax> = (0..ind.nindices).map(|_| self.ds_hole()).collect();
        pats.push(self.ds_hole());
        pats.push(self.ds_hole());
        let fls = self.ds_q("false", &["Bool.false"]);
        alts.push((pats, fls));
        let mut discrs: Vec<Syntax> = h.args[ind.nparams..].to_vec();
        discrs.extend(h.targets.iter().cloned());
        Ok(self.ds_match(discrs, alts))
    }
}

impl<C: Core> Elab<C> {
    /// Add `c`, a constant a handler builds as a term, as `addAndCompile` adds a declaration of the file.
    pub(super) fn add_handler_const(&mut self, c: crate::env::Const) -> R<()> {
        let name = c.name;
        let kind = match c.kind {
            crate::env::Kind::Def { hints, .. } => super::decl::AuxKind::Def(hints),
            crate::env::Kind::Thm { .. } => super::decl::AuxKind::Thm,
            _ => return err("expected a definition or theorem from the declaration handler"),
        };
        let export = self.aux_export(name, kind);
        self.install_const(c, export)?;
        self.register_name_prefixes(name)?;
        let added = self.m.env_get(name).cloned().expect("a constant add_const added");
        self.effects.consts.push(added);
        // `addAndCompile`: a definition is compiled; a theorem has no code.
        if matches!(kind, super::decl::AuxKind::Def(_)) {
            self.compile_published(&[name])?;
        }
        Ok(())
    }

    /// Lean's `compatibleCtors`: whether the two constructors' result types unify (always for a type without indices).
    fn compatible_ctors(&mut self, c1: Name, c2: Name) -> R<bool> {
        let (Some(t1), Some(t2)) = (self.m.find(c1).map(|c| c.ty), self.m.find(c2).map(|c| c.ty)) else { return err("unknown constructor") };
        let s = self.m.save();
        let (_, r1) = self.forall_meta_telescope(t1);
        let (_, r2) = self.forall_meta_telescope(t2);
        let ok = self.m.is_def_eq(r1, r2)?;
        self.m.restore(s);
        Ok(ok)
    }

    /// Lean's `DecidableEq` handler (`mkDecEqInstance`): for an enumeration `T.ofNat`, `T.ofNat_ctorIdx` and an
    /// instance comparing constructor indices (`mkDecEqEnum`); otherwise the auxiliary function
    /// `instDecidableEqT.decEq` deciding constructor by constructor (`mkMatchOld`) and the instance.
    /// Lean's `DecidableEq` handler (`mkDecEqInstance`): the enumeration's instance, or for a type that is not nested
    /// a `decEq` function for each type of the block (`mkAuxFunctions`, by structural recursion over the first
    /// target for a recursive type), each field of a block type compared by its function, and the instance. Whether
    /// the handler applied.
    fn derive_dec_eq(&mut self, t: Name) -> R<bool> {
        let ind = self.induct(t)?;
        if self.is_enum_type(t) {
            self.dec_eq_enum(&ind)?;
            return Ok(true);
        }
        if matches!(self.m.find(t).map(|c| &c.kind), Some(crate::env::Kind::Induct { nnested, .. }) if *nnested > 0) {
            return Ok(false);
        }
        let ctx = self.deriving_context("DecidableEq", "decEq", t, true)?;
        let mut defs = Vec::new();
        for ind in ctx.types.clone() {
            let aux = ctx.aux_of(Some(ind.name)).expect("the type in its block");
            defs.push(self.dec_eq_aux_function(&ctx, aux, &ind)?);
        }
        // `mkAuxFunctions`: a `mutual` block, also of one function.
        let block = self.ds_mutual(defs);
        let aux = ctx.aux_of(Some(t)).expect("the type in its block");
        let cmd = self.instance_cmd("DecidableEq", &ind, ctx.inst, aux, false)?;
        self.dec_eq_trace(Part::Syntaxes(&[block.clone(), cmd.clone()]))?;
        self.ds_command(block);
        self.ds_command(cmd);
        Ok(true)
    }

    /// `trace[Elab.Deriving.decEq] "\n{cmds}"`.
    fn dec_eq_trace(&mut self, cmds: Part<'_>) -> R<()> {
        const CLASS: &str = "Elab.Deriving.decEq";
        if !self.trace_enabled(CLASS)? {
            return Ok(());
        }
        self.capture_trace(CLASS, &[Part::Text("\n"), cmds])
    }

    /// `mkAuxFunction`: `def aux binders : Decidable (x₁ = x₂) := match … termination_by structural x₁`, the
    /// suffix for a recursive type only.
    fn dec_eq_aux_function(&mut self, ctx: &DerivCtx, aux: Name, ind: &Induct) -> R<Syntax> {
        let h = self.header("DecidableEq", 2, ind)?;
        let body = if ind.ctors.len() >= self.linear_construction_threshold("deriving.decEq.linear_construction_threshold") {
            self.dec_eq_match_new(ind, &h, ctx)?
        } else {
            self.dec_eq_match_old(ind, &h, ctx)?
        };
        let rec = matches!(self.m.find(ind.name).map(|c| &c.kind), Some(crate::env::Kind::Induct { is_rec: true, .. }));
        let structural = rec.then(|| h.targets[0].clone());
        let decidable = self.ds_q("Decidable", &["Decidable"]);
        let eq = self.ds_binop("term_=_", "=", h.targets[0].clone(), h.targets[1].clone());
        let eq = self.ds_paren(eq);
        let ty = self.ds_app(decidable, vec![eq]);
        Ok(self.ds_def(false, false, aux, h.binders, ty, body, structural))
    }

    /// `mkSameCtorRhs`: for each field compared, outermost first and under a fresh macro scope, `if h : @a = @b then
    /// by subst h; exact rest else isFalse (by intro n; injection n; apply h _; assumption)` (`have h : @a = @b := rfl;
    /// by subst h; exact rest` for a proof), with `let inst := aux @a @b` for a field of the block; ``(isTrue rfl)``
    /// at the end.
    fn dec_eq_same_ctor_rhs(&mut self, todo: &[(Syntax, Syntax, Option<Name>, bool)]) -> Syntax {
        let Some(((a, b, rec_field, prop), rest)) = todo.split_first() else {
            let is_true = self.ds_q("isTrue", &["Decidable.isTrue"]);
            let rfl = self.ds_q("rfl", &["rfl"]);
            return self.ds_app(is_true, vec![rfl]);
        };
        self.with_fresh_quot_scope(|me| {
            let (ea, eb) = (me.ds_explicit(a.clone()), me.ds_explicit(b.clone()));
            let rhs = if *prop {
                let inner = me.dec_eq_same_ctor_rhs(rest);
                let h = me.ds_q("h", &[]);
                let eq = me.ds_binop("term_=_", "=", ea.clone(), eb.clone());
                let rfl = me.ds_q("rfl", &["rfl"]);
                let subst = me.ds_tac_subst(h.clone());
                let exact = me.ds_tac_exact(inner);
                let by = me.ds_by(vec![subst, exact]);
                me.ds_have(h, eq, rfl, by)
            } else {
                let same = me.dec_eq_same_ctor_rhs(rest);
                let h = me.ds_q("h", &[]);
                let eq = me.ds_binop("term_=_", "=", ea.clone(), eb.clone());
                let subst = me.ds_tac_subst(h.clone());
                let exact = me.ds_tac_exact(same);
                let by = me.ds_by(vec![subst, exact]);
                let n = me.ds_q("n", &[]);
                let intro = me.ds_tac_intro(n.clone());
                let inj = me.ds_tac_injection(n);
                let hole = me.ds_hole();
                let ap = me.ds_app(h.clone(), vec![hole]);
                let apply = me.ds_tac_apply(ap);
                let assumption = me.ds_tac_assumption();
                let no = me.ds_by(vec![intro, inj, apply, assumption]);
                let no = me.ds_paren(no);
                let is_false = me.ds_q("isFalse", &["Decidable.isFalse"]);
                let no = me.ds_app(is_false, vec![no]);
                me.ds_dep_if(h, eq, by, no)
            };
            match rec_field {
                Some(aux) => {
                    let inst = me.ds_q("inst", &[]);
                    let v = me.ds_app(Syntax::ident(*aux), vec![ea, eb]);
                    me.ds_let(inst, v, rhs)
                }
                None => rhs,
            }
        })
    }

    /// `mkMatchOld` of `DecidableEq`: an alternative for each pair of compatible constructors, `isFalse` for different
    /// ones and `mkSameCtorRhs` for the same.
    fn dec_eq_match_old(&mut self, ind: &Induct, h: &Header, ctx: &DerivCtx) -> R<Syntax> {
        let mut alts = Vec::new();
        let ctors = ind.ctors.clone();
        for &c1 in &ctors {
            for &c2 in &ctors {
                // An index's pattern: `_`.
                let mut pats: Vec<Syntax> = (0..ind.nindices).map(|_| self.ds_hole()).collect();
                if c1 == c2 {
                    let fields = self.field_views(ind, c1)?;
                    let mut p1: Vec<Syntax> = (0..ind.nparams).map(|_| self.ds_hole()).collect();
                    let mut p2 = p1.clone();
                    let mut todo = Vec::new();
                    for f in &fields {
                        p1.push(f.a.clone());
                        match &f.b {
                            None => p2.push(self.ds_inaccessible(f.a.clone())),
                            Some(b) => {
                                p2.push(b.clone());
                                todo.push((f.a.clone(), b.clone(), ctx.aux_of(f.head), f.prop));
                            }
                        }
                    }
                    let c = Syntax::ident(c1);
                    pats.push(self.ds_explicit_app(c.clone(), p1));
                    pats.push(self.ds_explicit_app(c, p2));
                    let rhs = self.dec_eq_same_ctor_rhs(&todo);
                    alts.push((pats, rhs));
                } else if self.compatible_ctors(c1, c2)? {
                    pats.extend([self.ds_ellipsis_app(Syntax::ident(c1)), self.ds_ellipsis_app(Syntax::ident(c2))]);
                    let hh = self.ds_q("h", &[]);
                    let intro = self.ds_tac_intro(hh.clone());
                    let inj = self.ds_tac_injection(hh);
                    let by = self.ds_by(vec![intro, inj]);
                    let by = self.ds_paren(by);
                    let is_false = self.ds_q("isFalse", &["Decidable.isFalse"]);
                    let rhs = self.ds_app(is_false, vec![by]);
                    alts.push((pats, rhs));
                }
            }
        }
        // `mkDiscrs`: the indices, then the targets.
        let mut discrs = h.args[ind.nparams..].to_vec();
        discrs.extend(h.targets.iter().cloned());
        Ok(self.ds_match(discrs, alts))
    }

    /// `mkMatchNew` of `DecidableEq`: the constructor indices compared, then the constructors' fields by the
    /// matcher `mkCasesOnSameCtor` makes, linear in the constructors.
    /// BEq's `mkMatchNew` (ten or more constructors): the constructor indices compared, then `x1` and `x2` split
    /// by `mkCasesOnSameCtor`, each alternative comparing the fields from the last in.
    fn beq_match_new(&mut self, ind: &Induct, h: &Header, aux: Name) -> R<Syntax> {
        let (x1, x2) = (h.targets[0].clone(), h.targets[1].clone());
        let ctor_idx = self.m.st().names.str(ind.name, "ctorIdx");
        let base = self.m.st().names.str(ind.name, "match_on_same_ctor");
        let k = self.fresh_macro_scope();
        let cases = self.add_scope(base, k);
        self.mk_cases_on_same_ctor(cases, ind)?;
        let mut alts = Vec::new();
        for &ctor in &ind.ctors {
            let c = self.m.find(ctor).cloned().ok_or_else(|| Ex::error("unknown constructor"))?;
            let lctx = self.m.lctx();
            let (xs, ty) = self.m.forall_telescope_reducing(c.ty)?;
            let ty = self.m.st().head_beta(ty);
            let mut args1 = Vec::new();
            let mut args2 = Vec::new();
            let mut rhs: Option<Syntax> = None;
            let fields = &xs[ind.nparams..];
            for (pos, &x) in fields.iter().enumerate().rev() {
                if self.uses_local(ty, x) {
                    args1.push(self.ds_hole());
                    continue;
                }
                let user = self.m.fdecl(self.m.fvar_id(x)).name;
                let prime = self.m.st().names.append_after(user, "'");
                let first_scope = self.fresh_macro_scope();
                let second_scope = self.fresh_macro_scope();
                let a = Syntax::ident(self.add_scope(user, first_scope));
                let b = Syntax::ident(self.add_scope(prime, second_scope));
                args1.push(a.clone());
                args2.push(b.clone());
                let xt = self.m.infer(x)?;
                if self.m.is_prop(xt)? {
                    continue;
                }
                let own = (self.m.st_ref().head_const(xt) == Some(ind.name)).then_some(aux);
                let mut used_later = false;
                for &y in &fields[pos + 1..] {
                    let yt = self.m.infer(y)?;
                    used_later |= self.uses_local(yt, x);
                }
                rhs = Some(self.beq_field(rhs, a, b, own, used_later));
            }
            self.m.set_lctx(lctx);
            if args1.is_empty() {
                args1.push(self.ds_unit());
            }
            args1.reverse();
            args2.reverse();
            let mut binders = args1;
            binders.extend(args2);
            let rhs = rhs.unwrap_or_else(|| self.ds_q("true", &["Bool.true"]));
            let f = self.ds_fun(binders, rhs);
            alts.push(self.ds_explicit(f));
        }
        let cases = self.ds_cident(cases);
        if ind.ctors.len() == 1 {
            let rfl = self.ds_q("rfl", &["rfl"]);
            let mut cargs = vec![x1, x2, rfl];
            cargs.extend(alts);
            return Ok(self.ds_app(cases, cargs));
        }
        let ci = self.ds_cident(ctor_idx);
        let dec_eq = self.ds_q("Nat.decEq", &["Nat.decEq"]);
        let (i1, i2) = (self.ds_app(ci.clone(), vec![x1.clone()]), self.ds_app(ci, vec![x2.clone()]));
        let (i1, i2) = (self.ds_paren(i1), self.ds_paren(i2));
        let discr = self.ds_app(dec_eq, vec![i1, i2]);
        let hh = self.ds_q("h", &[]);
        let yes_pat = self.ds_dot_app("isTrue", vec![hh.clone()]);
        let mut cargs = vec![x1, x2, hh];
        cargs.extend(alts);
        let yes = self.ds_app(cases, cargs);
        let hole = self.ds_hole();
        let no_pat = self.ds_dot_app("isFalse", vec![hole]);
        let fls = self.ds_q("false", &["Bool.false"]);
        Ok(self.ds_match(vec![discr], vec![(vec![yes_pat], yes), (vec![no_pat], fls)]))
    }

    fn dec_eq_match_new(&mut self, ind: &Induct, h: &Header, ctx: &DerivCtx) -> R<Syntax> {
        let (x1, x2) = (h.targets[0].clone(), h.targets[1].clone());
        let ctor_idx = self.m.st().names.str(ind.name, "ctorIdx");
        // `mkFreshUserName (indVal.name ++ `match_on_same_ctor)`.
        let base = self.m.st().names.str(ind.name, "match_on_same_ctor");
        let k = self.fresh_macro_scope();
        let cases = self.add_scope(base, k);
        self.mk_cases_on_same_ctor(cases, ind)?;
        let mut alts = Vec::new();
        for &ctor in &ind.ctors {
            let c = self.m.find(ctor).cloned().ok_or_else(|| Ex::error("unknown constructor"))?;
            let lctx = self.m.lctx();
            let (xs, ty) = self.m.forall_telescope_reducing(c.ty)?;
            let ty = self.m.st().head_beta(ty);
            let mut args1 = Vec::new();
            let mut args2 = Vec::new();
            let mut todo = Vec::new();
            for &x in &xs[ind.nparams..] {
                if self.uses_local(ty, x) {
                    args1.push(self.ds_hole());
                    continue;
                }
                let (a, b) = (self.ds_fresh("a"), self.ds_fresh("b"));
                args1.push(a.clone());
                args2.push(b.clone());
                let xt = self.m.infer(x)?;
                let rec_field = ctx.aux_of(self.m.st_ref().head_const(xt));
                let prop = self.m.is_prop(xt)?;
                todo.push((a, b, rec_field, prop));
            }
            self.m.set_lctx(lctx);
            if args1.is_empty() {
                args1.push(self.ds_unit());
            }
            let rhs = self.dec_eq_same_ctor_rhs(&todo);
            let mut binders = args1;
            binders.extend(args2);
            let f = self.ds_fun(binders, rhs);
            alts.push(self.ds_explicit(f));
        }
        let cases = self.ds_cident(cases);
        if ind.ctors.len() == 1 {
            let rfl = self.ds_q("rfl", &["rfl"]);
            let mut cargs = vec![x1, x2, rfl];
            cargs.extend(alts);
            return Ok(self.ds_app(cases, cargs));
        }
        let ci = self.ds_cident(ctor_idx);
        let (i1, i2) = (self.ds_app(ci.clone(), vec![x1.clone()]), self.ds_app(ci.clone(), vec![x2.clone()]));
        let (i1, i2) = (self.ds_paren(i1), self.ds_paren(i2));
        let dec_eq = self.ds_q("decEq", &["decEq"]);
        let discr = self.ds_app(dec_eq, vec![i1, i2]);
        let hh = self.ds_q("h", &[]);
        let yes_pat = self.ds_dot_app("isTrue", vec![hh.clone()]);
        let mut cargs = vec![x1, x2, hh.clone()];
        cargs.extend(alts);
        let yes = self.ds_app(cases, cargs);
        let no_pat = self.ds_dot_app("isFalse", vec![hh.clone()]);
        let h2 = self.ds_q("h'", &[]);
        let congr = self.ds_q("congrArg", &["congrArg"]);
        let ca = self.ds_app(congr, vec![ci, h2.clone()]);
        let ca = self.ds_paren(ca);
        let app = self.ds_app(hh, vec![ca]);
        let lam = self.ds_fun(vec![h2], app);
        let lam = self.ds_paren(lam);
        let is_false = self.ds_q("isFalse", &["Decidable.isFalse"]);
        let no = self.ds_app(is_false, vec![lam]);
        Ok(self.ds_match(vec![discr], vec![(vec![yes_pat], yes), (vec![no_pat], no)]))
    }

    /// `mkDecEqEnum`: `T.ofNat` (`mkEnumOfNat`, a binary search on the constructor index), the theorem
    /// `T.ofNat_ctorIdx` (`mkEnumOfNatThm`), and the instance.
    fn dec_eq_enum(&mut self, ind: &Induct) -> R<()> {
        let st = self.m.st();
        let us: Vec<_> = ind.lparams.iter().map(|&p| st.lv.param(p)).collect();
        let enum_ty = st.cnst(ind.name, &us);
        let nat = self.m.n("Nat");
        let nat_ty = self.m.st().cnst(nat, &[]);
        let ctors: Vec<Expr> = ind.ctors.iter().map(|&c| self.m.st().cnst(c, &us)).collect();
        // `mkNatLookupTable`.
        let u = self.m.get_level(enum_ty)?;
        let cond = self.m.n("cond");
        let ble = self.m.n("Nat.ble");
        let lctx = self.m.lctx();
        let nn = self.m.n("n");
        let n = self.m.push_local(nn, nat_ty, None, BI::Default, false);
        fn go<C: Core>(e: &mut Elab<C>, n: Expr, ty: Expr, u: crate::level::Level, cond: Name, ble: Name, es: &[Expr], start: usize, stop: usize) -> Expr {
            if start + 1 == stop {
                return es[start];
            }
            let mid = (start + stop) / 2;
            let low = go(e, n, ty, u, cond, ble, es, start, mid);
            let high = go(e, n, ty, u, cond, ble, es, mid, stop);
            let st = e.m.st();
            let c = st.cnst(cond, &[u]);
            let b = st.cnst(ble, &[]);
            let k = st.nat_lit((mid - 1) as u64);
            let test = st.apps(b, &[n, k]);
            st.apps(c, &[ty, test, low, high])
        }
        let body = go(self, n, enum_ty, u, cond, ble, &ctors, 0, ctors.len());
        let value = self.m.mk_lambda(&[n], body)?;
        self.m.set_lctx(lctx);
        let of_nat = self.m.st().names.str(ind.name, "ofNat");
        let ty = self.mk_arrow(nat_ty, enum_ty)?;
        self.add_handler_const(crate::env::Const { name: of_nat, lparams: ind.lparams.clone(), ty, kind: crate::env::Kind::Def { value, hints: crate::env::Hints::Abbrev, all: crate::env::Block::Alone, partial: false }, unsafe_: false })?;
        // `mkEnumOfNatThm`: `∀ x, T.ofNat (T.ctorIdx x) = x := fun x => T.casesOn x rfl …`.
        let ctor_idx = self.m.st().names.str(ind.name, "ctorIdx");
        let ci = self.m.st().cnst(ctor_idx, &us);
        let on = self.m.st().cnst(of_nat, &us);
        let eq = self.m.n("Eq");
        let refl = self.m.n("Eq.refl");
        let eq_c = self.m.st().cnst(eq, &[u]);
        let refl_c = self.m.st().cnst(refl, &[u]);
        let xn = self.m.n("x");
        let x = self.m.push_local(xn, enum_ty, None, BI::Default, false);
        let cx = self.m.st().app(ci, x);
        let ocx = self.m.st().app(on, cx);
        let result = self.m.st().apps(eq_c, &[enum_ty, ocx, x]);
        let motive = self.m.mk_lambda(&[x], result)?;
        let cases = self.m.st().names.str(ind.name, "casesOn");
        let zero = crate::level::LevelStore::ZERO;
        let mut cl = vec![zero];
        cl.extend(us.iter().copied());
        let cases_c = self.m.st().cnst(cases, &cl);
        let mut value = self.m.st().apps(cases_c, &[motive, x]);
        for &c in &ctors {
            let r = self.m.st().apps(refl_c, &[enum_ty, c]);
            value = self.m.st().app(value, r);
        }
        let value = self.m.mk_lambda(&[x], value)?;
        let ty = self.m.mk_forall(&[x], result)?;
        self.m.set_lctx(lctx);
        let thm = self.m.st().names.str(ind.name, "ofNat_ctorIdx");
        self.add_handler_const(crate::env::Const { name: thm, lparams: ind.lparams.clone(), ty, kind: crate::env::Kind::Thm { value: value.into(), all: crate::env::Block::Alone }, unsafe_: false })?;
        // The quotation's identifiers, under the command's macro scope (both `h`s are one name).
        let (x, y, h, aux, h2) = (self.ds_quoted("x"), self.ds_quoted("y"), self.ds_quoted("h"), self.ds_quoted("aux"), self.ds_quoted("h"));
        let (t, of_nat_s, thm_s) = (self.ds_cident(ind.name), Syntax::ident(of_nat), Syntax::ident(thm));
        let congr_arg = self.ds_q("congrArg", &["congrArg"]);
        let by_cases = self.stx(
            r#"(Lean.Parser.Tactic.first "first" (null (group "|" (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null (Lean.Parser.Tactic.tacticHave__ "have" (Lean.Parser.Term.letConfig (null)) (Lean.Parser.Term.letDecl (Lean.Parser.Term.letIdDecl (Lean.Parser.Term.letId $aux) (null) (null) ":=" (Lean.Parser.Term.app $congr (null $ofnat $h))))) ";" (Lean.Parser.Tactic.rwSeq "rw" (Lean.Parser.Tactic.optConfig (null)) (Lean.Parser.Tactic.rwRuleSeq "[" (null (Lean.Parser.Tactic.rwRule (null) $thm) "," (Lean.Parser.Tactic.rwRule (null) $thm)) "]") (null (Lean.Parser.Tactic.location "at" (Lean.Parser.Tactic.locationHyp (null $aux))))) ";" (Lean.Parser.Tactic.assumption "assumption"))))) (group "|" (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null (Lean.Parser.Tactic.tacticRfl "rfl")))))))"#,
            &[
                ("aux", super::stx_tmpl::Bind::One(aux)),
                ("congr", super::stx_tmpl::Bind::One(congr_arg)),
                ("ofnat", super::stx_tmpl::Bind::One(of_nat_s)),
                ("h", super::stx_tmpl::Bind::One(h.clone())),
                ("thm", super::stx_tmpl::Bind::One(thm_s)),
            ],
        );
        let is_true = self.ds_q("isTrue", &["Decidable.isTrue"]);
        let is_false = self.ds_q("isFalse", &["Decidable.isFalse"]);
        let dec_eq = self.ds_q("DecidableEq", &["DecidableEq"]);
        let seq = self.ds_tactic_seq(vec![by_cases]);
        let by = self.stx(r#"(Lean.Parser.Term.byTactic "by" $seq)"#, &[("seq", super::stx_tmpl::Bind::One(seq))]);
        let by = self.ds_paren(by);
        let yes = self.ds_app(is_true, vec![by]);
        let subst = self.ds_tac_subst(h2.clone());
        let contradiction = self.stx(r#"(Lean.Parser.Tactic.contradiction "contradiction")"#, &[]);
        let by = self.ds_by(vec![subst, contradiction]);
        let no = self.ds_fun(vec![h2], by);
        let no = self.ds_app(is_false, vec![no]);
        let ctor_idx = self.m.n("ctorIdx");
        let (xi, yi) = (self.ds_field(&x, ctor_idx), self.ds_field(&y, ctor_idx));
        let cond = self.ds_binop("term_=_", "=", xi, yi);
        let body = self.ds_dep_if(h, cond, yes, no);
        let val = self.ds_fun(vec![x, y], body);
        let ty = self.ds_app(dec_eq, vec![t]);
        let cmd = self.ds_instance(None, Vec::new(), ty, val);
        self.dec_eq_trace(Part::Syntax(&cmd))?;
        self.ds_command(cmd);
        Ok(())
    }
}

impl<C: Core> Elab<C> {
    /// `getStructureFields`: the fields of structure `t`; none when `t` is no structure.
    fn structure_fields(&mut self, t: Name) -> Option<Vec<Name>> {
        self.m.info().structures.get(&t).map(|si| si.field_names.to_vec())
    }

    /// Whether `x` is a type or a proof (`isType x <||> isProof x`).
    fn type_or_proof(&mut self, x: Expr) -> R<bool> {
        Ok(self.m.is_type(x)? || self.m.is_proof(x)?)
    }

    /// Lean's `Repr` handler (`mkReprInstanceHandler`) for `t`: `@[no_expose] def instReprT.repr … (prec : Nat) :
    /// Format` and the instance. For a type of a mutual block (`mkContext`), one `partial def instReprT.repr_<i>` for
    /// each type of the block in a `mutual` block, each binding local `Repr` instances of the block's types
    /// (`mkLocalInstanceLetDecls`); the instance takes `t`'s.
    fn derive_repr(&mut self, t: Name) -> R<bool> {
        let ctx = self.deriving_context("Repr", "repr", t, true)?;
        let mut defs = Vec::new();
        for (ind, &aux) in ctx.types.clone().iter().zip(&ctx.aux.clone()) {
            defs.push(self.repr_aux_def(ind, aux, ctx.partial.then_some(&ctx))?);
        }
        // `mkMutualBlock`: a `mutual` block, also of one function.
        let block = self.ds_mutual(defs);
        let ind = self.induct(t)?;
        let aux = ctx.aux_of(Some(t)).expect("the type in its block");
        let cmd = self.instance_cmd("Repr", &ind, ctx.inst, aux, true)?;
        self.deriving_trace("Elab.Deriving.repr", Part::Syntaxes(&[block.clone(), cmd.clone()]))?;
        self.ds_command(block);
        self.ds_command(cmd);
        Ok(true)
    }

    /// `mkAuxFunction` of the `Repr` handler: the definition `aux` of `ind`'s format, a structure's fields in braces
    /// (`mkBodyForStruct`) or a constructor application per constructor (`mkBodyForInduct`); `partial`, with the
    /// local instances of the block's types, when `mkContext` makes the functions partial (`ctx`).
    fn repr_aux_def(&mut self, ind: &Induct, aux: Name, ctx: Option<&DerivCtx>) -> R<Syntax> {
        let t = ind.name;
        let ind = ind.clone();
        // `mkReprHeader`: `mkHeader` and `(prec : Nat)`.
        let h = self.header("Repr", 1, &ind)?;
        let prec = self.ds_q("prec", &[]);
        let target = h.targets[0].clone();
        let concat = |me: &mut Self, xs: Vec<Syntax>| -> Syntax {
            let mut it = xs.into_iter();
            let first = it.next().expect("a concatenation's first part");
            it.fold(first, |acc, x| me.ds_binop("term_++_", "++", acc, x))
        };
        let format = |me: &mut Self, f: &str| -> Syntax { me.ds_q(&format!("Format.{f}"), &[&format!("Std.Format.{f}")]) };
        let body = if let Some(field_names) = self.structure_fields(t) {
            let ctor = self.m.find(ind.ctors[0]).cloned().ok_or_else(|| Ex::error("unknown constructor"))?;
            let lctx = self.m.lctx();
            let (xs, _) = self.m.forall_telescope_reducing(ctor.ty)?;
            if xs.len() != ind.nparams + field_names.len() {
                self.m.set_lctx(lctx);
                return err("'deriving Repr' failed, unexpected number of fields in structure");
            }
            let mut fields = format(self, "nil");
            for (i, &f) in field_names.iter().enumerate() {
                let fname = self.m.st_ref().names.display(f).to_string();
                let lit = self.ds_str(&fname);
                if i != 0 {
                    let comma = self.ds_str(",");
                    let line = format(self, "line");
                    fields = concat(self, vec![fields, comma, line]);
                }
                let x = xs[ind.nparams + i];
                let assign = self.ds_str(" := ");
                fields = if self.type_or_proof(x)? {
                    let u = self.ds_str("_");
                    concat(self, vec![fields, lit, assign, u])
                } else {
                    let indent = self.ds_num((fname.chars().count() + 4) as u64);
                    let fx = self.ds_field(&target, f);
                    let fx = self.ds_paren(fx);
                    let repr = self.ds_q("repr", &["repr"]);
                    let r = self.ds_app(repr, vec![fx]);
                    let r = self.ds_paren(r);
                    let nest = format(self, "nest");
                    let n = self.ds_app(nest, vec![indent, r]);
                    let n = self.ds_paren(n);
                    let group = format(self, "group");
                    let g = self.ds_app(group, vec![n]);
                    let g = self.ds_paren(g);
                    concat(self, vec![fields, lit, assign, g])
                };
            }
            self.m.set_lctx(lctx);
            let bracket = format(self, "bracket");
            let (open, close) = (self.ds_str("{ "), self.ds_str(" }"));
            self.ds_app(bracket, vec![open, fields, close])
        } else {
            let mut alts = Vec::new();
            for &ctor in &ind.ctors.clone() {
                let c = self.m.find(ctor).cloned().ok_or_else(|| Ex::error("unknown constructor"))?;
                let lctx = self.m.lctx();
                let (xs, _) = self.m.forall_telescope_reducing(c.ty)?;
                let mut pats: Vec<Syntax> = (0..ind.nindices).map(|_| self.ds_hole()).collect();
                let cname = crate::pretty::names::to_string(&self.m.st_ref().names, ctor);
                let lit = self.ds_str(&cname);
                let text = format(self, "text");
                let mut rhs = self.ds_app(text, vec![lit]);
                let mut args = Vec::new();
                for (i, &x) in xs.iter().enumerate() {
                    let a = if i < ind.nparams { h.args[i].clone() } else { self.ds_fresh("a") };
                    args.push(if i < ind.nparams { self.ds_hole() } else { a.clone() });
                    let xi = match self.m.st_ref().get(x) {
                        E::FVar(i) => i,
                        _ => unreachable!("a telescope's local"),
                    };
                    if self.m.fdecl(xi).bi == BI::Default {
                        let xt = self.m.infer(x)?;
                        let last = if self.m.st_ref().head_const(xt) == Some(t) {
                            let max = self.ds_tactic_kind("termMax_prec", "max_prec");
                            self.ds_app(Syntax::ident(aux), vec![a, max])
                        } else if self.type_or_proof(x)? {
                            self.ds_str("_")
                        } else {
                            let repr_arg = self.ds_q("reprArg", &["reprArg"]);
                            self.ds_app(repr_arg, vec![a])
                        };
                        let line = format(self, "line");
                        rhs = concat(self, vec![rhs, line, last]);
                    }
                }
                self.m.set_lctx(lctx);
                pats.push(self.ds_explicit_app(Syntax::ident(ctor), args));
                // `Repr.addAppParen (Format.group (Format.nest (if prec >= max_prec then 1 else 2) (rhs))) prec`.
                let max = self.ds_tactic_kind("termMax_prec", "max_prec");
                let cond = self.ds_binop("term_≥_", ">=", prec.clone(), max);
                let (one, two) = (self.ds_num(1), self.ds_num(2));
                let ite = self.ds_if(cond, one, two);
                let ite = self.ds_paren(ite);
                let r = self.ds_paren(rhs);
                let nest = format(self, "nest");
                let n = self.ds_app(nest, vec![ite, r]);
                let n = self.ds_paren(n);
                let group = format(self, "group");
                let g = self.ds_app(group, vec![n]);
                let g = self.ds_paren(g);
                let add_app_paren = self.ds_q("Repr.addAppParen", &["Repr.addAppParen"]);
                let rhs = self.ds_app(add_app_paren, vec![g, prec.clone()]);
                alts.push((pats, rhs));
            }
            let mut discrs: Vec<Syntax> = h.args[ind.nparams..].to_vec();
            discrs.push(target.clone());
            self.ds_match(discrs, alts)
        };
        let body = match ctx {
            Some(ctx) => self.local_instance_lets(ctx, "Repr", &h.args, body)?,
            None => body,
        };
        let nat = self.ds_q("Nat", &["Nat"]);
        let mut binders = h.binders;
        binders.push(self.ds_explicit_binder(prec, nat));
        let fmt = self.ds_q("Format", &["Std.Format"]);
        Ok(self.ds_def(true, ctx.is_some(), aux, binders, fmt, body, None))
    }

    /// Lean's `Hashable` handler (`mkHashableHandler`): `@[no_expose] def instHashableT.hash … : UInt64` mixing each
    /// constructor's index with its fields' hashes, and the instance.
    fn derive_hashable(&mut self, t: Name) -> R<bool> {
        let ctx = self.deriving_context("Hashable", "hash", t, true)?;
        let mut defs = Vec::new();
        for (ind, &aux) in ctx.types.clone().iter().zip(&ctx.aux.clone()) {
            let h = self.header("Hashable", 1, ind)?;
            let mut alts = Vec::new();
            for (idx, &ctor) in ind.ctors.iter().enumerate() {
                let c = self.m.find(ctor).cloned().ok_or_else(|| Ex::error("unknown constructor"))?;
                let lctx = self.m.lctx();
                let (xs, _) = self.m.forall_telescope_reducing(c.ty)?;
                let mut pats: Vec<Syntax> = (0..ind.nindices).map(|_| self.ds_hole()).collect();
                let mut rhs = self.ds_num(idx as u64);
                let mut args: Vec<Syntax> = (0..ind.nparams).map(|_| self.ds_hole()).collect();
                for &x in &xs[ind.nparams..] {
                    let a = self.ds_fresh("a");
                    args.push(a.clone());
                    let xt = self.m.infer(x)?;
                    let xt = self.m.whnf(xt)?;
                    // `mixHash rhs (aux a)` for a field of a type of the block, `mixHash rhs (hash a)` otherwise.
                    let h = match ctx.aux_of(self.m.st_ref().head_const(xt)) {
                        Some(f) => self.ds_app(Syntax::ident(f), vec![a]),
                        None => {
                            let hash = self.ds_q("hash", &["Hashable.hash"]);
                            self.ds_app(hash, vec![a])
                        }
                    };
                    let h = self.ds_paren(h);
                    let mix = self.ds_q("mixHash", &["mixHash"]);
                    rhs = self.ds_app(mix, vec![rhs, h]);
                }
                self.m.set_lctx(lctx);
                pats.push(self.ds_explicit_app(Syntax::ident(ctor), args));
                alts.push((pats, rhs));
            }
            let mut discrs: Vec<Syntax> = h.args[ind.nparams..].to_vec();
            discrs.push(h.targets[0].clone());
            let body = self.ds_match(discrs, alts);
            let body = if ctx.partial { self.local_instance_lets(&ctx, "Hashable", &h.args, body)? } else { body };
            let uint64 = self.ds_q("UInt64", &["UInt64"]);
            defs.push(self.ds_def(!ctx.partial, ctx.partial, aux, h.binders, uint64, body, None));
        }
        // `mkHashFuncs`: a `mutual` block, also of one function.
        let block = self.ds_mutual(defs);
        let ind = self.induct(t)?;
        let aux = ctx.aux_of(Some(t)).expect("the type in its block");
        let cmd = self.instance_cmd("Hashable", &ind, ctx.inst, aux, true)?;
        self.deriving_trace("Elab.Deriving.hashable", Part::Syntaxes(&[block.clone(), cmd.clone()]))?;
        self.ds_command(block);
        self.ds_command(cmd);
        Ok(true)
    }
}
