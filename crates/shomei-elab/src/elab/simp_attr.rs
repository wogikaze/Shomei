//! Lean's `simp` and `defeq` attributes in a file build: the simp theorems `addSimpTheorem` makes of a theorem (its
//! preprocessed forms as `_simp` auxiliary lemmas, their discrimination tree keys, `post`, `←`, permutation and
//! `rfl` flags and priority) and the `defeq` tags (`@[defeq]`, and the one `:= rfl` implies), as the
//! elaboration-data records stock writes (`TermElab.lean meta`), which importers' `simp` and `dsimp` read.
use super::Elab;
use super::instances::AttrKind;
use crate::core::Core;
use crate::env::{Const, Block, Kind};
use crate::expr::{E, Expr};
use crate::meta::msg_data::MsgData;
use crate::meta::{Ex, R, Transparency, err};
use crate::name::Name;
use crate::syntax::Syntax;

impl<C: Core> Elab<C> {
    /// Lean's `DefView.markDefEq`: a bare `:= rfl` prepends the global attribute, replacing explicit copies.
    pub(super) fn mark_defeq_syntax(&mut self, value: &Syntax, attrs: &mut Vec<Syntax>) {
        let names = &self.m.st_ref().names;
        let rfl = value.kind() == self.k.decl_val_simple
            && value.arg(1).ident_name().is_some_and(|n| {
                names.find_str(Name::ANON, "rfl") == Some(names.erase_macro_scopes(n))
            })
            && value.arg(2).args().iter().all(|a| a.nargs() == 0)
            && value.arg(3).nargs() == 0;
        if rfl {
            attrs.retain(|a| !self.attr_named(a, "defeq"));
            let name = Syntax::ident(self.m.n("defeq"));
            let attr = Syntax::node(self.m.n("Lean.Parser.Attr.simple"), vec![name, Syntax::missing()]);
            attrs.insert(0, Syntax::node(self.k.attr_instance, vec![Syntax::missing(), attr]));
        }
    }

    /// The `defeq` attribute on `decl` (hook in `apply_attr`): `validateDefEqAttr`, then the tag.
    pub(super) fn defeq_attr(&mut self, decl: Name) -> R<()> {
        self.validate_defeq_attr(decl)?;
        // `defeq ⊆ backward_defeq`: the attribute's validator also tags `backward_defeq`.
        self.tag_defeq(decl);
        self.tag_backward_defeq(decl);
        Ok(())
    }

    /// The `backward_defeq` attribute on `decl`: `validateDefEqAttr`, then the tag.
    pub(super) fn backward_defeq_attr(&mut self, decl: Name) -> R<()> {
        self.validate_defeq_attr(decl)?;
        self.tag_backward_defeq(decl);
        Ok(())
    }

    /// `validateDefEqAttr`: the conclusion of `decl`'s statement an equation whose sides are definitionally equal
    /// at default transparency, or else at all.
    fn validate_defeq_attr(&mut self, decl: Name) -> R<()> {
        let ty = self.const_type(decl)?;
        // The validator runs in AttrM with a fresh Meta.State. Its counters do
        // not belong to the enclosing declaration's Meta diagnostics.
        let outer = std::mem::take(self.m.reduction_diagnostics());
        let result = self.with_eq_sides(ty, |me, lhs, rhs| {
            if me.is_defeq_careful(lhs, rhs)? {
                return Ok(());
            }
            let private = me.exporting()
                && me.with_exporting(false, |me| me.is_defeq_careful(lhs, rhs)).unwrap_or(false);
            let diff = MsgData::ExprDiff {
                before: "Not a definitional equality: the left-hand side",
                lhs,
                between: "\nis not definitionally equal to the right-hand side",
                rhs,
                disable_smart_unfolding: true,
            };
            let msg = if private {
                crate::md![diff, MsgData::note("This theorem is exported from the current module. \
                    This requires that all definitions that need to be unfolded to prove this theorem must be exposed.")]
            } else {
                diff
            };
            me.throw_msg(msg)
        });
        *self.m.reduction_diagnostics() = outer;
        result
    }

    /// Lean's permissive check, at default transparency and then at all.
    fn is_defeq_careful(&mut self, lhs: Expr, rhs: Expr) -> R<bool> {
        let check = |m: &mut C| m.with_smart_unfolding(false, |m| {
            for transparency in [Transparency::Default, Transparency::All] {
                let state = m.save();
                let result = m.with_transparency(transparency, |m| m.is_def_eq(lhs, rhs));
                m.restore(state);
                if result? {
                    return Ok(true);
                }
            }
            Ok(false)
        });
        if self.exporting() { self.m.with_exported_lookup(check) } else { check(&mut self.m) }
    }

    /// The records of a theorem whose statement has `no_index` annotations (`TermElab.lean meta`'s `noIndex`): the
    /// keys of the simp theorems `simp [n]` and `simp [← n]` make of it, for each direction `mkSimpTheoremFromConst`
    /// accepts.
    pub(super) fn no_index_records(&mut self, n: Name) -> R<Vec<crate::record::Record>> {
        let mut out = Vec::new();
        for inv in [false, true] {
            let Ok(thms) = self.const_thms(n, inv) else { continue };
            let mut keys = Vec::new();
            for (_, ks, _) in thms {
                keys.push(ks.into_iter().map(|k| self.key_string(k)).collect::<R<Vec<_>>>()?);
            }
            out.push(crate::record::Record::NoIndex { name: n, inv, keys });
        }
        Ok(out)
    }

    pub(in crate::elab) fn tag_defeq(&mut self, decl: Name) {
        // The attribute's state is a set: one record, however often it is set.
        if self.m.info().defeq.contains(&decl) {
            return;
        }
        self.m.info_mut().defeq.insert(decl);
        self.pend_entry(crate::record::Record::Tag(crate::record::Tag::Defeq, decl));
    }

    /// `backwardDefeqAttr.setTag`.
    pub(in crate::elab) fn tag_backward_defeq(&mut self, decl: Name) {
        // The attribute's state is a set: one record, however often it is set.
        if self.m.info().backward_defeq.contains(&decl) {
            return;
        }
        self.m.info_mut().backward_defeq.insert(decl);
        self.pend_entry(crate::record::Record::Tag(crate::record::Tag::BackwardDefeq, decl));
    }

    fn const_type(&self, n: Name) -> R<Expr> {
        self.m.find(n).map(|c| c.ty).ok_or_else(|| Ex::error(format!("unknown constant {}", self.m.st_ref().names.display(n))))
    }

    /// `withEqLhsRhs`: `k` on the sides of `ty`'s conclusion, an equation after its binders at all transparency.
    fn with_eq_sides<T>(&mut self, ty: Expr, k: impl FnOnce(&mut Self, Expr, Expr) -> R<T>) -> R<T> {
        let lctx = self.m.lctx();
        let saved_t = self.m.transparency();
        self.m.set_transparency(Transparency::All);
        let r = (|| {
            let expose = |m: &mut C| {
                let (_, body) = m.forall_telescope_reducing(ty)?;
                m.whnf(body)
            };
            let body = if self.exporting() { self.m.with_exported_lookup(expose) } else { expose(&mut self.m) }?;
            let eq = self.m.k().eq;
            let (f, args) = self.m.st_ref().app_args(body);
            if self.m.st_ref().const_name(f) != Some(eq) || args.len() != 3 {
                return self.throw_msg(crate::md!(
                    "Not a definitional equality: the conclusion should be an equality, but is",
                    crate::meta::msg_data::MsgData::InlineExpr(body)
                ));
            }
            k(self, args[1], args[2])
        })();
        self.m.set_transparency(saved_t);
        self.m.set_lctx(lctx);
        r
    }

    /// Apply `mkSimpAttr`'s handler as for `simp`, and run other attributes through their Lean handlers.
    pub(super) fn other_attr(&mut self, decl: Name, inst: &Syntax, name: &str) -> R<()> {
        let n = self.m.n(name);
        match self.dependency_attribute(n) {
            Some(super::lean_meta::AttrKind::Simp) => self.simp_attr_of(n, decl, inst),
            _ => self.lean_attribute(decl, inst, name),
        }
    }

    /// Keep the declaration name generator for an attribute that runs after compilation.
    pub(super) fn defer_attribute(&mut self, decl: Name, inst: &Syntax) {
        let ctx = super::AttrCtx { decl_attrs: self.decl_attrs, check_deprecated: self.check_deprecated,
            aux_name_base: self.aux_name_base, aux_name_idx: self.aux_name_idx,
            aux_name_parents: self.aux_name_parents.clone(), ns: self.scope.ns, active: self.scope.active.clone() };
        self.after_compile.push(super::AfterCompilation::Attribute(decl, inst.clone(), ctx));
    }

    /// Lean's handler of the attribute `name` on `decl` (`inst`, an `attrInstance`).
    pub(super) fn lean_attribute(&mut self, decl: Name, inst: &Syntax, name: &str) -> R<()> {
        self.lean_meta_handler(decl, inst, name).unwrap_or_else(|| Err(super::lean_meta::unsupported(format!("the attribute `{name}`"))))
    }

    /// The `simp` attribute `inst` on the constant `decl` (hook in `apply_attr`).
    pub(super) fn simp_attr(&mut self, decl: Name, inst: &Syntax) -> R<()> {
        let simp = self.m.n("simp");
        self.simp_attr_of(simp, decl, inst)
    }

    /// The attribute `inst` of the simp set `set` on `decl`: Lean's `mkSimpAttr`'s `add`. A simproc takes the set's
    /// simproc attribute (`simpAttrNameToSimprocAttrName`) with the same syntax and kind, by Lean's handler; a theorem
    /// is added with the attribute's `↓`, `←` and priority (`addSimpTheorem`), a definition unfolded.
    fn simp_attr_of(&mut self, set: Name, decl: Name, inst: &Syntax) -> R<()> {
        self.m.set_hidden(&[]);
        if self.is_simproc(decl) || self.lean_meta_is_simproc(decl)? {
            let set_s = self.m.st_ref().names.display(set);
            let proc_attr = match set_s.as_str() {
                "simp" => "simprocAttr".to_string(),
                "seval" => "sevalprocAttr".to_string(),
                _ => format!("{set_s}_proc"),
            };
            self.lean_attribute(decl, inst, &proc_attr)?;
            if !self.in_file && set_s == "simp" {
                // Update the default set's prefix overlay in the current scope for local entries, and in its
                // saved scopes for global and scoped entries, as `ScopedEnvExtension` does.
                let layer = self.m.local_entry_layer();
                self.scope.simproc_erasures.push((decl, false), layer);
                if AttrKind::of(&inst.arg(0)) != AttrKind::Local {
                    for outer in &mut self.scopes {
                        outer.saved.simproc_erasures.push((decl, false), layer);
                    }
                }
            }
            return Ok(());
        }
        let attr = inst.arg(1);
        let kind = AttrKind::of(&inst.arg(0));
        let post = attr.arg(1).nargs() == 0 || attr.arg(1).arg(0).kind() == self.m.n("Lean.Parser.Tactic.simpPost");
        let inv = attr.arg(2).nargs() > 0;
        let prio = if attr.arg(3).nargs() > 0 { self.priority(&attr.arg(3).arg(0))? } else { 1000 };
        let ty = self.const_type(decl)?;
        if self.m.is_prop(ty)? {
            return self.add_simp_theorem(set, decl, post, inv, prio, kind);
        }
        if self.add_decl_to_unfold(set, decl, post, inv, prio, kind)? {
            return Ok(());
        }
        self.throw_msg(crate::md![
            "Cannot add `simp` attribute to `", MsgData::ConstName(decl),
            "`: It is not a proposition nor a definition (to unfold)",
            MsgData::note("The `[simp]` attribute can be added to lemmas that should be automatically used by the simplifier \
                          and to definitions that the simplifier should automatically unfold"),
        ])
    }

    /// `@[grind norm]`: the theorem `decl` in grind's normalizer `set` (`addSimpTheorem normExt`, default priority).
    pub(super) fn grind_norm(&mut self, set: Name, decl: Name, post: bool, inv: bool, kind: AttrKind) -> R<()> {
        self.add_simp_theorem(set, decl, post, inv, 1000, kind)
    }

    /// `@[grind unfold]`: `decl` unfolded by grind's normalizer `set` (`addDeclToUnfold normExt`, pre, default
    /// priority).
    pub(super) fn grind_unfold(&mut self, set: Name, decl: Name, kind: AttrKind) -> R<()> {
        if self.add_decl_to_unfold(set, decl, false, false, 1000, kind)? {
            Ok(())
        } else {
            err("cannot mark declaration to be unfolded by `grind`")
        }
    }

    /// `addDeclToUnfold`: a definition's equation theorems as simp theorems and its `unfoldThms` entry, or its
    /// `unfold` entry when Lean ignores its equations (a projection or reducible) or has none, and also when it
    /// is not recursive or has a smart unfolding (`unfoldEvenWithEqns`).
    fn add_decl_to_unfold(&mut self, set: Name, decl: Name, post: bool, inv: bool, prio: u32, kind: AttrKind) -> R<bool> {
        // `getOriginalConstKind?` recognizes an imported definition even when its public view is an
        // axiom. Inspect only its kind; the hidden target and unexposed bodies stay unavailable.
        let definition = self.m.find(decl).is_some_and(|c| {
            matches!(c.kind, Kind::Def { .. }) || (matches!(c.kind, Kind::Axiom) && !self.m.is_hidden(decl)
                && self.m.env_get(decl).is_some_and(|original| matches!(original.kind, Kind::Def { .. })))
        });
        if !definition {
            return Ok(false);
        }
        if inv {
            return self.throw_msg(crate::md![
                "Invalid `←` modifier: `", MsgData::ConstName(decl), "` is a declaration name to be unfolded",
                MsgData::note("The simplifier will automatically unfold definitions marked with the `[simp]` \
                              attribute, but it will not \"refold\" them"),
            ]);
        }
        let scope = (kind == AttrKind::Scoped).then_some(self.scope.ns);
        let unfold = crate::record::Record::SimpUnfold { set, unfold: decl, scope };
        let ignore = self.m.info().projections.contains_key(&decl) || self.m.info().red(decl) == crate::info::Red::Reducible;
        // applyAttributesCore runs exported attributes in the public environment.
        // getOriginalConstKind? still recognizes a definition with an axiom export,
        // while getEqnsFor? only generates equations when findAsync? sees a definition.
        let public = self.module_file && kind != AttrKind::Local && !self.m.st_ref().names.is_private(decl);
        if ignore || (public && !self.has_exposed_body(decl)) {
            self.add_simp_record(set, unfold, kind)?;
            return Ok(true);
        }
        let Some(eqns) = self.eqns_for(decl)? else {
            self.add_simp_record(set, unfold, kind)?;
            return Ok(true);
        };
        eqns.iter().try_for_each(|&e| self.add_simp_theorem(set, e, post, false, prio, kind))?;
        self.add_simp_record(set, crate::record::Record::SimpUnfoldThms { set, unfold: decl, thms: eqns.clone(), scope }, kind)?;
        let sunfold = self.m.st().names.str(decl, "_sunfold");
        if self.m.find(sunfold).is_some() || !self.is_recursive_definition(decl) {
            self.add_simp_record(set, unfold, kind)?;
        }
        Ok(true)
    }

    /// A simp set record of an attribute of kind `kind`: a local one in force in this scope only (`addLocalEntry`, not
    /// exported), else the module's.
    fn add_simp_record(&mut self, set: Name, rec: crate::record::Record, kind: AttrKind) -> R<()> {
        if kind == AttrKind::Local {
            self.lean_meta_local_simp(set, &rec)?;
            self.m.add_local_simp_entry(&rec, self.scope.simp_depth);
        } else {
            self.pend_entry(rec);
        }
        Ok(())
    }

    /// `addSimpTheorem` (`mkSimpTheoremFromConst`): the theorem itself when its conclusion is an equation and
    /// there is no `←`, otherwise each of its preprocessed forms as an auxiliary lemma `decl._simp_i`; each one's
    /// simp set record.
    pub(super) fn add_simp_theorem(&mut self, set: Name, decl: Name, post: bool, inv: bool, prio: u32, kind: AttrKind) -> R<()> {
        let c = self.m.find(decl).cloned().ok_or_else(|| Ex::error("unknown constant"))?;
        let us: Vec<_> = c.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let val = self.m.st().cnst(decl, &us);
        let preprocess = inv || self.should_preprocess(c.ty)?;
        let proofs = if preprocess {
            let mut out = Vec::new();
            for (p, t) in self.preprocess(val, inv, true)? {
                let t = self.m.instantiate_mvars(t);
                let defeq = inv && self.m.info().defeq.contains(&decl);
                out.push(self.mk_simp_aux_lemma(decl, c.lparams.clone(), t, p, defeq)?);
            }
            out
        } else {
            vec![decl]
        };
        for proof in proofs {
            let pv = self.m.st().cnst(proof, &us);
            let Some((keys, perm)) = self.thm_keys(pv, super::simp::SimpCfg::global_index(), Default::default(), false)? else { return err("Unexpected kind of simp theorem") };
            self.warn_simp_head(keys.first().copied())?;
            let keys = keys.iter().map(|&k| self.key_string(k)).collect::<R<Vec<_>>>()?;
            let rfl = self.m.info().defeq.contains(&proof);
            if rfl && self.m.opts().simp_rfl_check_transparency {
                self.check_const_simp_rfl(decl, proof)?;
            }
            let scope = (kind == AttrKind::Scoped).then_some(self.scope.ns);
            let rec = crate::record::Record::SimpThm { set, thm: Some(decl), proof: Some(proof), level_params: Vec::new(), inv, keys, priority: prio, post, perm, rfl, scope };
            self.add_simp_record(set, rec, kind)?;
        }
        Ok(())
    }

    /// The `checkLhs` warnings of `mkSimpTheoremKeys`, enabled when a theorem enters a simp extension.
    fn warn_simp_head(&mut self, head: Option<crate::meta::discr::Key>) -> R<()> {
        use crate::meta::discr::Key;
        let warning = match head {
            Some(Key::Star) if self.m.opts().warn_simp_var_head =>
                "Left-hand side of simp theorem has a variable as head symbol. \
                 This means the theorem will be tried on every simp step, which can be expensive. \
                 This may be acceptable for `local` or `scoped` simp lemmas.\n\
                 Use `set_option warning.simp.varHead false` to disable this warning.",
            Some(Key::Other) if self.m.opts().warn_simp_other_head =>
                "Left-hand side of simp theorem is headed by a `.other` key in the \
                 discrimination tree (e.g. because it is a lambda expression). \
                 This theorem will be tried against all expressions that also have a `.other` key as head, \
                 which can cause slowdowns. \
                 This may be acceptable for `local` or `scoped` simp lemmas.\n\
                 Use `set_option warning.simp.otherHead false` to disable this warning.",
            _ => return Ok(()),
        };
        let reference = self.get_ref().clone();
        self.log_at(&reference, super::log::Severity::Warning, warning.into())
    }

    /// `mkAuxLemma (kind := _simp) (inferRfl := true) (forceExpose := true)`: the module's auxiliary lemma of the
    /// same statement, universe parameters, privacy and `defeq` flag, or a new theorem `decl._simp_i`, a constant of
    /// the module tagged `@[defeq]` when its proof is a `rfl` proof of an equation definitionally true at implicit
    /// transparency (`inferDefEqAttr`).
    fn mk_simp_aux_lemma(&mut self, decl: Name, lparams: Vec<Name>, ty: Expr, value: Expr, defeq: bool) -> R<Name> {
        let ty = crate::env::strip_unexported_mdata(self.m.st(), ty);
        let private = !(self.module_file && self.exporting());
        if let Some(n) = self.cached_aux_lemma(&lparams, ty, private, defeq) {
            return Ok(n);
        }
        // A fresh name generator for `decl` (the attribute's, not the elaboration's), past the names already taken.
        let name = self.with_aux_name_base(Name::ANON, |me| me.with_aux_name_base(decl, |me| me.mk_aux_decl_name("_simp")));
        let value = self.m.instantiate_mvars(value);
        let value = crate::env::strip_unexported_mdata(self.m.st(), value);
        self.install_const(Const { name, lparams, ty, kind: Kind::Thm { value: value.into(), all: Block::Alone }, unsafe_: false }, crate::modules::Exported::AsIs)?;
        let added = self.m.env_get(name).cloned().expect("a constant add_const added");
        self.effects.consts.push(added);
        self.module_aux_lemmas.push(super::AuxLemma { name, ty, private, defeq, adopted: false });
        let lparams = self.m.find(name).expect("the auxiliary lemma just added").lparams.clone();
        self.share_aux_lemma(name, &lparams, ty, private, defeq);
        if defeq {
            self.tag_defeq(name);
        }
        self.infer_defeq_attr(name, ty, value)?;
        Ok(name)
    }

    /// Lean's `inferDefEqAttr` for theorem `decl` of statement `ty` and proof `value`: when the proof is a `rfl`
    /// proof (`defeq` and `backward_defeq` theorems count), the tag `backward_defeq`, and `defeq` too when the
    /// equation is definitionally true at implicit transparency.
    pub(in crate::elab) fn infer_defeq_attr(&mut self, decl: Name, ty: Expr, value: Expr) -> R<()> {
        self.infer_defeq_attr_ext(decl, ty, value, false)
    }

    pub(in crate::elab) fn infer_defeq_attr_ext(&mut self, decl: Name, ty: Expr, value: Expr, validated_rfl: bool) -> R<()> {
        if !self.is_rfl_proof(ty, value, true) {
            return Ok(());
        }
        let strict = self.with_exporting(false, |me| me.strict_defeq(ty))?;
        if strict {
            self.tag_defeq(decl);
        } else if !validated_rfl {
            let public = !self.m.st_ref().names.is_private(decl);
            if let Err(ex) = self.with_exporting(public, |me| me.validate_defeq_attr(decl)) {
                let message = ex.into_error()?;
                let message = self.msg(crate::md![
                    "Theorem ", MsgData::Name(decl), " has a `rfl`-proof but could not be validated as a definitional equality:",
                    MsgData::indent_d(MsgData::Captured(message)),
                ]);
                self.log_exception(Ex::error(message))?;
            }
        }
        self.tag_backward_defeq(decl);
        Ok(())
    }

    /// `isRflProofCore`: a proof of an equation by `Eq.refl` or `rfl`, `Eq.symm` of one, or an application of a
    /// `defeq` theorem (or `backward_defeq` one, with `include_backward`), under the type's binders.
    pub(in crate::elab) fn is_rfl_proof(&mut self, ty: Expr, proof: Expr, include_backward: bool) -> bool {
        let (st, eq) = (self.m.st_ref(), self.m.k().eq);
        match (st.get(ty), st.get(proof)) {
            (E::Pi(_, _, _, t), E::Lam(_, _, _, p)) => self.is_rfl_proof(t, p, include_backward),
            (E::Pi(..), _) => false,
            _ if st.is_app_of(ty, eq, 3) => {
                let f = st.app_fn(proof);
                let n = st.app_nargs(proof);
                match st.const_name(f).map(|c| st.names.display(c)) {
                    Some(c) if (c == "Eq.refl" || c == "rfl") && n == 2 => true,
                    Some(c) if c == "Eq.symm" && n == 4 => {
                        let a = st.app_arg(proof, 3);
                        self.is_rfl_proof(ty, a, include_backward)
                    }
                    Some(_) => {
                        let c = st.const_name(f).expect("a constant");
                        self.m.info().defeq.contains(&c) || (include_backward && self.m.info().backward_defeq.contains(&c))
                    }
                    None => false,
                }
            }
            _ => false,
        }
    }

    /// `inferDefEqAttr`'s strict check: the equation's sides definitionally equal at implicit transparency.
    pub(in crate::elab) fn strict_defeq(&mut self, ty: Expr) -> R<bool> {
        self.with_eq_sides(ty, |me, l, r| {
            let s = me.m.save();
            let result = me.m.with_transparency(Transparency::Implicit, |m| m.is_def_eq(l, r));
            me.m.restore(s);
            result
        })
    }
}

// Uses a part of leap-elab that Shomei does not have (its kernel worker, its Lean runtime or its lazily decoded terms).
#[cfg(any())]
#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn registered_simp_handlers_use_their_own_extensions() {
    use super::lean_meta::{AttrKind, set_imports};
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        set_imports(&["Lean".into()]);
        let mut e = Elab::new(crate::meta::Meta::new(crate::env::Store::empty(), crate::env::Env::from_consts(Vec::new()), crate::info::Info::default()));
        for (attr, expected) in [("simp", Some(AttrKind::Simp)), ("seval", Some(AttrKind::Simp)), ("inline", Some(AttrKind::Other)), ("missing_attr", None)] {
            let name = e.m.n(attr);
            assert_eq!(e.dependency_attribute(name), expected, "{attr}");
        }
    }).unwrap().join().unwrap();
}
