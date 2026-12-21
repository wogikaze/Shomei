//! Lean's `ext` attribute in a file build: its `extExtension` entry (the discrimination tree keys of
//! the type its equation is about, priority) as the elaboration-data record stock writes (`TermElab.lean meta`),
//! the `ext` theorem for a structure (`realizeExtTheorem`), and its `ext_iff` theorem (`realizeExtIffTheorem`).
use super::Elab;
use super::instances::AttrKind;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use super::stx_tmpl::Bind::{Many, One};
use crate::meta::{Ctx, Ex, R, Transparency, err};
use crate::name::{Name, Part};
use crate::syntax::Syntax;

impl<C: Core> Elab<C> {
    /// The `ext` attribute `inst` (`ext (iff := false)? (flat := false)? prio?`) on the constant `decl` (hook in
    /// `apply_attr`).
    pub(super) fn ext_attr(&mut self, decl: Name, inst: &Syntax) -> R<()> {
        self.m.set_hidden(&[]);
        let kind = AttrKind::of(&inst.arg(0));
        let attr = inst.arg(1);
        let iff = attr.arg(1).nargs() == 0;
        let flat = attr.arg(2).nargs() == 0;
        let decl = if self.m.info().structures.contains_key(&decl) {
            self.realize_structure_ext(decl, flat)?
        } else if !flat {
            return err("Unexpected `flat` configuration on `[ext]` theorem");
        } else {
            decl
        };
        let ty = self.m.find(decl).map(|c| c.ty).ok_or_else(|| Ex::error("unknown constant"))?;
        // Validate it and take the keys of the equation's type (at default transparency, as Lean's `withDefault`).
        let s = self.m.save();
        let saved_level_depth = self.m.enter_depth();
        let r = (|| {
            let mut t = ty;
            loop {
                if !matches!(self.m.st_ref().get(t), E::Pi(..)) {
                    t = self.m.with_transparency(Transparency::Default, |m| m.whnf(t))?;
                }
                let E::Pi(_, _, d, b) = self.m.st_ref().get(t) else { break };
                let x = self.m.new_mvar(d, crate::meta::MKind::Natural);
                t = self.m.st().instantiate1(b, x);
            }
            let eq = self.m.k().eq;
            let (f, args) = self.m.st_ref().app_args(t);
            let is_mvar = |m: &Self, e: Expr| matches!(m.m.st_ref().get(e), E::MVar(_));
            if self.m.st_ref().const_name(f) != Some(eq) || args.len() != 3 || !is_mvar(self, args[1]) || !is_mvar(self, args[2]) {
                return err("`[ext]` attribute only applies to structures and to theorems proving `x = y` where `x` and `y` are variables");
            }
            self.m.with_transparency(Transparency::Reducible, |m| m.dt_path(args[0], false))
        })();
        self.m.exit_depth(saved_level_depth);
        self.m.restore(s);
        let keys = r?;
        // `evalPrio (prio.getD (← `(prio| default)))`: `default` is a macro too.
        let prio = if attr.arg(3).nargs() > 0 {
            attr.arg(3).arg(0)
        } else {
            Syntax::node(self.m.n("prioDefault"), vec![Syntax::atom("default")])
        };
        let prio = self.priority(&prio)?;
        let scope = (kind == AttrKind::Scoped).then_some(self.scope.ns);
        let rec = crate::record::Record::Ext { name: decl, priority: prio, keys: keys.iter().map(|&k| self.key_string(k)).collect::<R<_>>()?, scope };
        // `extExtension.add entry kind`: a local theorem is the scope's until it ends, in Lean's environment too;
        // the others are the module's record.
        // `addEntry` takes the theorem out of the erased ones of the states it adds to: a local entry the scope's, a
        // scoped one those of the scopes where its namespace is active, a global one every scope's.
        let (ns, layer) = (self.scope.ns, self.m.local_entry_layer());
        let unerase = |s: &mut super::Scope| if s.ext_erased(decl) { s.ext_erasures.push((decl, false), layer) };
        match kind {
            AttrKind::Local => unerase(&mut self.scope),
            AttrKind::Scoped => {
                for s in self.scopes.iter_mut().map(|o| &mut o.saved).chain([&mut self.scope]) {
                    if s.active.contains(&ns) { unerase(s); }
                }
            }
            AttrKind::Global => {
                for s in self.scopes.iter_mut().map(|o| &mut o.saved).chain([&mut self.scope]) {
                    unerase(s);
                }
            }
        }
        if kind == AttrKind::Local {
            self.scope.local_ext.push(crate::info::ExtEntry { name: decl, prio, keys, scope: None }, layer);
            self.lean_meta_local_entry(&rec, "Leap.addLocalExtEntry")?;
        } else {
            self.pend_entry(rec);
        }
        if iff {
            self.realize_ext_iff(decl)?;
        }
        Ok(())
    }

    /// The ext attribute's `erase` (`ExtTheorems.erase`): a theorem in force erased from the scope's state, here and in
    /// Lean's environment.
    pub(super) fn erase_ext(&mut self, decl: Name, ident: &Syntax) -> R<()> {
        let active = &self.scope.active;
        let in_force = !self.scope.ext_erased(decl)
            && (self.m.info().ext_theorems.iter().any(|(e, _)| e.name == decl && e.scope.is_none_or(|ns| active.contains(&ns)))
                || self.scope.local_ext.iter().any(|e| e.name == decl));
        if !in_force {
            return self.throw_msg(crate::md![
                "Cannot erase `[ext]` attribute from `", crate::meta::msg_data::MsgData::ConstName(decl), "`: It does not have this attribute",
            ]);
        }
        let layer = self.m.local_entry_layer();
        self.scope.ext_erasures.push((decl, true), layer);
        if self.in_file {
            let attr = self.m.n("ext");
            self.lean_meta_erase_attribute(decl, attr, ident)?;
        }
        Ok(())
    }

    /// `realizeExtTheorem`: structure equality follows from equality of its data fields.
    fn realize_structure_ext(&mut self, structure: Name, flat: bool) -> R<Name> {
        let name = self.m.st().names.str(structure, "ext");
        if self.m.find(name).is_some() {
            return Ok(name);
        }
        let c = self.m.find(structure).cloned().ok_or_else(|| Ex::error("unknown structure"))?;
        let lctx = self.m.lctx();
        let exporting = self.exporting();
        self.m.set_lctx(Ctx(0));
        let result: R<(Expr, Expr)> = (|| {
            let mut params = Vec::new();
            let mut t = c.ty;
            while let E::Pi(n, _, d, b) = self.m.st_ref().get(t) {
                let p = self.m.push_local(n, d, None, BI::Implicit, false);
                params.push(p);
                t = self.m.st().instantiate1(b, p);
            }
            let num_params = params.len();
            let us: Vec<_> = c.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let head = self.m.st().cnst(structure, &us);
            let struct_ty = self.m.st().apps(head, &params);
            let xn = self.m.n("x");
            let yn = self.m.n("y");
            let x = self.m.push_local(xn, struct_ty, None, BI::Implicit, false);
            let y = self.m.push_local(yn, struct_ty, None, BI::Implicit, false);
            let fields = if flat { self.flat_fields(structure) } else { self.m.info().structures.at(&structure).field_names.to_vec() };
            let mut hyps = Vec::new();
            for f in fields {
                let lhs = self.mk_projection(x, f)?;
                if !self.m.is_proof(lhs)? {
                    let rhs = self.mk_projection(y, f)?;
                    hyps.push((f, self.mk_eq_heq(lhs, rhs)?));
                }
            }
            let mut t = self.mk_eq(x, y)?;
            for &(n, h) in hyps.iter().rev() {
                t = self.m.st().pi(n, BI::Default, h, t);
            }
            params.extend([x, y]);
            let ty = self.m.mk_forall(&params, t)?;
            self.m.set_lctx(Ctx(0));
            // `by intro $params* {..} {..}; intros; subst_eqs; rfl`, the parameters as `_`.
            let hole = self.stx(r#"(Lean.Parser.Term.hole "_")"#, &[]);
            let script = self.stx(EXT_SCRIPT, &[("params", Many(vec![hole; num_params]))]);
            let value = self.with_aux_name_base(name, |me| me.elab_ext_script(&script, ty, false, "ext"))?;
            Ok((ty, value))
        })();
        self.m.set_lctx(lctx);
        self.set_exporting(exporting);
        let result = result.and_then(|(ty, value)| {
            let exported = if self.m.st_ref().names.is_private(name) {
                crate::modules::Exported::Absent
            } else {
                crate::modules::Exported::AsIs
            };
            self.add_derived(crate::env::Const { name, lparams: c.lparams, ty, kind: crate::env::Kind::Thm { value: value.into(), all: crate::env::Block::Alone }, unsafe_: false }, exported, &["protected"])?;
            let reference = self.get_ref().clone();
            self.add_declaration_ranges(name, &reference, &Syntax::missing());
            Ok(name)
        });
        match result {
            Err(ex) if ex.is_error() => {
                use crate::meta::msg_data::MsgData;
                let Ok(e) = ex.into_error() else { unreachable!("an error") };
                self.throw_msg(crate::md![
                    "Failed to generate an `ext` theorem for `", MsgData::ConstName(structure), "`: ", MsgData::Captured(e),
                ])
            }
            result => result,
        }
    }

    /// Introduce both structures as `{..}` patterns, then substitute the equations between their fields.
    /// The proof of the `ext` or `ext_iff` theorem `ty` by its tactic `script`, as `realizeExtTheorem` and
    /// `realizeExtIffTheorem` elaborate it: `withoutErrToSorry`, `withoutExporting <| withSynthesize`, then
    /// `elabTermEnsuringType`, in the empty local context, under the theorem's name.
    fn elab_ext_script(&mut self, script: &Syntax, ty: Expr, implicit_lambda: bool, what: &str) -> R<Expr> {
        let before = self.aux_decls.len();
        let recover = std::mem::replace(&mut self.err_to_sorry, false);
        let r = self.with_exporting(false, |me| me.with_synthesize(|me| {
            let e = me.elab_term(script, Some(ty), true, implicit_lambda)?;
            let r = me.with_ref(script, |me| me.ensure_has_type(Some(ty), e));
            me.recover_ensuring(script, r, Some(ty))
        }));
        self.err_to_sorry = recover;
        let value = self.m.instantiate_mvars(r?);
        if self.m.st_ref().ex.has_any_mvar(value) {
            use crate::meta::msg_data::MsgData;
            return self.throw_msg(crate::md![format!("Internal error: Synthesized `{what}` proof contains metavariables"), MsgData::indent_d(value)]);
        }
        self.commit_aux_since(before)?;
        Ok(value)
    }

    /// `realizeExtIffTheorem`: `x = y ↔ h₁ ∧ … ∧ hₙ` (`mkExtIffType`) under `extName_iff`, unless it exists, proved
    /// forward along `x = y` by `rfl` or `simp` on each hypothesis and backward by the ext theorem.
    fn realize_ext_iff(&mut self, ext: Name) -> R<()> {
        let name = match self.m.st_ref().names.part(ext) {
            Part::Str(s) => {
                let s = format!("{}_iff", self.m.st_ref().names.sym_str(s));
                let p = self.m.st_ref().names.prefix(ext);
                self.m.st().names.str(p, &s)
            }
            Part::Num(_) => self.m.st().names.str(ext, "ext_iff"),
        };
        if self.m.find(name).is_some() {
            return Ok(());
        }
        let c = self.m.find(ext).cloned().ok_or_else(|| Ex::error("unknown constant"))?;
        let lctx = self.m.lctx();
        let r = self.ext_iff_decl(&c, name);
        self.m.set_lctx(lctx);
        let (ty, value) = match r {
            Err(ex) if ex.is_error() => {
                use crate::meta::msg_data::MsgData;
                let Ok(e) = ex.into_error() else { unreachable!("an error") };
                return self.throw_msg(crate::md![
                    "Failed to generate an `ext_iff` theorem from `", MsgData::ConstName(ext), "`: ", MsgData::Captured(e),
                    MsgData::Hint("Try `@[ext (iff := false)]` to prevent generating an `ext_iff` theorem.".into()),
                ]);
            }
            r => r?,
        };
        self.add_handler_const(crate::env::Const { name, lparams: c.lparams.clone(), ty, kind: crate::env::Kind::Thm { value: value.into(), all: crate::env::Block::Alone }, unsafe_: false })?;
        if !self.m.st_ref().names.prefix(name).is_anon() {
            self.pend_entry(crate::record::Record::Tag(crate::record::Tag::Protected, name));
        }
        let reference = self.get_ref().clone();
        self.add_declaration_ranges(name, &reference, &Syntax::missing());
        Ok(())
    }

    /// `mkExtIffType` and the proof of its statement.
    fn ext_iff_decl(&mut self, c: &crate::env::Const, name: Name) -> R<(Expr, Expr)> {
        use crate::meta::msg_data::MsgData;
        let (args, ty) = self.m.forall_telescope_reducing(c.ty)?;
        let eq = self.m.k().eq;
        let (f, eargs) = self.m.st_ref().app_args(ty);
        let not_eq = |me: &mut Self| me.throw_msg(crate::md![
            "Expected a theorem proving a proposition of the form `x = y`, but `", MsgData::ConstName(c.name), "` proves",
            MsgData::indent_d(ty),
        ]);
        if self.m.st_ref().const_name(f) != Some(eq) || eargs.len() != 3 {
            return not_eq(self);
        }
        let (x, y) = (eargs[1], eargs[2]);
        let (Some(xi), Some(yi)) = (args.iter().position(|&a| a == x), args.iter().position(|&a| a == y)) else {
            return not_eq(self);
        };
        if xi + 1 != yi {
            return self.throw_msg(crate::md!["Expected `", x, "` and `", y, "` to be consecutive arguments"]);
        }
        let start = yi + 1;
        let hyps: Vec<Expr> = args[start..].to_vec();
        let mut hyp_tys = Vec::new();
        for &h in &hyps {
            hyp_tys.push(self.m.infer(h)?);
        }
        // `collectFVars` of the hypotheses' types.
        let hyp_ids: Vec<u32> = hyps.iter().map(|&h| self.m.fvar_id(h)).collect();
        let mut used = rustc_hash::FxHashSet::default();
        for &t in &hyp_tys {
            for v in self.fvars_of(t) {
                used.insert(v);
            }
        }
        for (&h, &id) in hyps.iter().zip(&hyp_ids) {
            if !self.m.is_proof(h)? {
                return self.throw_msg(crate::md![
                    "Argument `", h, "` is not a proof, but all arguments after `", x, "` and `", y, "` must be proofs",
                ]);
            }
            if used.contains(&id) {
                return self.throw_msg(crate::md![
                    "Argument `", h, "` is depended upon by a subsequent argument, which is not supported for arguments after `", x,
                    "` and `", y, "`",
                ]);
            }
        }
        let and = self.m.n("And");
        let true_c = self.m.n("True");
        let iff_c = self.m.n("Iff");
        // `mkAndN`.
        let conj = match hyp_tys.split_last() {
            None => self.m.st().cnst(true_c, &[]),
            Some((&last, init)) => {
                let a = self.m.st().cnst(and, &[]);
                init.iter().rev().fold(last, |acc, &t| self.m.st().apps(a, &[t, acc]))
            }
        };
        let iff = self.m.st().cnst(iff_c, &[]);
        let body = self.m.st().apps(iff, &[ty, conj]);
        let lead = &args[..start];
        let full = self.m.mk_forall(lead, body)?;
        // Everything implicit except instance implicits.
        let full = self.implicit_but_inst(full, lead.len());
        // The proof: `realizeExtIffTheorem`'s script, the ext theorem by its preresolved name (`mkCIdent`).
        self.m.set_lctx(Ctx(0));
        let ext = Syntax::of_node(crate::syntax::Node::Ident(c.name, vec![crate::syntax::Pre::Decl(c.name, Vec::new())]));
        let script = self.stx(EXT_IFF_SCRIPT, &[("ext", One(ext))]);
        let pf = self.with_aux_name_base(name, |me| me.elab_ext_script(&script, full, true, "ext_iff"))?;
        Ok((full, pf))
    }

    /// `e` with its first `n` binders implicit unless they are instance implicit (`withNewBinderInfos`).
    fn implicit_but_inst(&mut self, e: Expr, n: usize) -> Expr {
        if n == 0 {
            return e;
        }
        let st = self.m.st();
        match st.get(e) {
            E::Pi(x, bi, t, b) => {
                let b = self.implicit_but_inst(b, n - 1);
                let bi = if matches!(bi, BI::Default | BI::StrictImplicit) { BI::Implicit } else { bi };
                self.m.st().pi(x, bi, t, b)
            }
            E::Lam(x, bi, t, b) => {
                let b = self.implicit_but_inst(b, n - 1);
                let bi = if matches!(bi, BI::Default | BI::StrictImplicit) { BI::Implicit } else { bi };
                self.m.st().lam(x, bi, t, b)
            }
            _ => e,
        }
    }
}

/// `realizeExtTheorem`'s proof: `by intro $params* {..} {..}; intros; subst_eqs; rfl`.
const EXT_SCRIPT: &str = r#"(Lean.Parser.Term.byTactic "by" (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null
    (Lean.Parser.Tactic.intro "intro" (null $params*
        (Lean.Parser.Term.structInst "{" (null) (Lean.Parser.Term.structInstFields (null)) (Lean.Parser.Term.optEllipsis (null "..")) (null) "}")
        (Lean.Parser.Term.structInst "{" (null) (Lean.Parser.Term.structInstFields (null)) (Lean.Parser.Term.optEllipsis (null "..")) (null) "}")))
    ";" (Lean.Parser.Tactic.intros "intros" (null)) ";" (Lean.Parser.Tactic.substEqs "subst_eqs") ";" (Lean.Parser.Tactic.tacticRfl "rfl")))))"#;

/// `realizeExtIffTheorem`'s proof:
/// `by intros; refine ⟨?_, ?_⟩; · intro h; cases h; and_intros <;> (intros; first | rfl | simp | fail "…")`
/// `· intro; (repeat cases ‹_ ∧ _›); apply $ext <;> assumption`.
const EXT_IFF_SCRIPT: &str = r#"(Lean.Parser.Term.byTactic "by" (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null
    (Lean.Parser.Tactic.intros "intros" (null)) (null)
    (Lean.Parser.Tactic.refine "refine" (Lean.Parser.Term.anonymousCtor "⟨" (null (Lean.Parser.Term.syntheticHole "?" "_") "," (Lean.Parser.Term.syntheticHole "?" "_")) "⟩")) (null)
    (Lean.cdot (Lean.cdotTk "·") (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null
        (Lean.Parser.Tactic.intro "intro" (null `h)) ";"
        (Lean.Parser.Tactic.cases "cases" (null (Lean.Parser.Tactic.elimTarget (null) `h)) (null) (null)) ";"
        (Lean.Parser.Tactic.tactic_<;>_ (Lean.Parser.Tactic.tacticAnd_intros "and_intros") "<;>"
            (Lean.Parser.Tactic.paren "(" (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null
                (Lean.Parser.Tactic.intros "intros" (null)) ";"
                (Lean.Parser.Tactic.first "first" (null
                    (group "|" (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null (Lean.Parser.Tactic.tacticRfl "rfl")))))
                    (group "|" (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null
                        (Lean.Parser.Tactic.simp "simp" (Lean.Parser.Tactic.optConfig (null)) (null) (null) (null) (null))))))
                    (group "|" (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null
                        (Lean.Parser.Tactic.fail "fail" (null (str "\"Failed to prove converse of ext theorem\""))))))))))))
            ")"))))))
    (null)
    (Lean.cdot (Lean.cdotTk "·") (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null
        (Lean.Parser.Tactic.intro "intro" (null)) ";"
        (Lean.Parser.Tactic.paren "(" (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null
            (Lean.Parser.Tactic.tacticRepeat_ "repeat" (Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null
                (Lean.Parser.Tactic.cases "cases" (null (Lean.Parser.Tactic.elimTarget (null)
                    (term‹_› "‹" (term_∧_ (Lean.Parser.Term.hole "_") "∧" (Lean.Parser.Term.hole "_")) "›"))) (null) (null))))))))) ")") ";"
        (Lean.Parser.Tactic.tactic_<;>_ (Lean.Parser.Tactic.apply "apply" $ext) "<;>" (Lean.Parser.Tactic.assumption "assumption"))))))))))"#;
