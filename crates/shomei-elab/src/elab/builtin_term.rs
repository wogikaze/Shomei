//! Lean's builtin term elaborators of `Lean/Elab/BuiltinTerm.lean`, `BuiltinNotation.lean` and their neighbours that are
//! not elaborated elsewhere: `sorry` (with `mkLabeledSorry`), `type_of%`, `value_of%`, `ensure_type_of%`,
//! `ensure_expected_type%`, `⋯`, `with_annotate_term` and `no_error_if_unused%`.
use super::Elab;
use super::app::{Arg, NamedArg};
use super::log::Severity;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{Ex, MKind, R, Transparency, err, msg_data::MsgData};
use crate::name::Name;
use crate::syntax::Syntax;

impl<C: Core> Elab<C> {
    /// The builtin term elaborator of `stx`'s kind, if this module has it.
    pub(super) fn elab_builtin_term(&mut self, stx: &Syntax, expected: Option<Expr>) -> Option<R<Expr>> {
        let k = stx.kind();
        let kk = &self.k;
        Some(if k == kk.sorry {
            self.elab_sorry(expected)
        } else if k == kk.type_of {
            self.elab_type_of(stx)
        } else if k == kk.value_of {
            self.elab_value_of(stx)
        } else if k == kk.exact_term {
            self.elab_exact_term(stx, expected)
        } else if k == kk.ensure_type_of {
            self.elab_ensure_type_of(stx)
        } else if k == kk.ensure_expected_type {
            self.elab_ensure_expected_type(stx, expected)
        } else if k == kk.omission {
            self.elab_omission(stx, expected)
        } else if k == kk.with_annotate_term {
            self.elab_with_annotate_term(stx, expected)
        } else if k == kk.for_in_term || k == kk.for_in_prime_term {
            self.elab_for_in_term(stx, expected, k == kk.for_in_prime_term)
        } else if k == kk.no_error_if_unused {
            self.elab_term(&stx.arg(1), expected, true, true)
        } else if k == kk.wait_for_expected_type {
            self.elab_wait_for_expected_type(stx, expected)
        } else if k == kk.show_term_impl {
            self.elab_show_term(stx, expected)
        } else if k == kk.by_elab {
            self.elab_by_elab(stx, expected)
        } else {
            return self.elab_checked_named_error(stx, expected);
        })
    }

    /// Lean's `elabRunElab`: compile and run a term elaborator.
    fn elab_by_elab(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let lone_term = |seq: &Syntax| {
            if seq.kind() != self.k.do_seq_indent {
                return None;
            }
            let items = seq.arg(0);
            let [item] = items.args() else { return None };
            let elem = item.arg(0);
            (elem.kind() == self.k.do_expr && item.arg(1).nargs() == 0).then(|| elem.arg(0))
        };
        // The second quotation in `elabRunElab` matches a `doSeq` containing a lambda against the extracted term.
        if let Some(value) = lone_term(&stx.arg(1))
            && let Some(term) = lone_term(&value)
            && term.kind() == self.k.fun_
        {
            let lambda = term.arg(1);
            if lambda.kind() == self.k.basic_fun && lambda.arg(1).nargs() == 0 {
                return self.lean_builtin_term("Leap.evalTermElabFunction", &value, expected);
            }
        }
        self.lean_builtin_term("Leap.evalTermElabSequence", stx, expected)
    }

    /// Lean's `elabExact?Term`.
    fn elab_exact_term(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        self.try_postpone_if_none_or_mvar(expected)?;
        let Some(ty) = expected else { return err("expected type must be known"); };
        let goal = self.m.new_mvar(ty, MKind::Natural);
        let introd = self.intros(self.mvar_id(goal))?;
        let saved = self.m.lctx();
        self.m.set_lctx(self.m.mdecl(introd).lctx);
        let result = (|| {
            if let Some(has_suggestions) = self.search_library_for_term(introd)? {
                let text = if has_suggestions {
                    "`exact?%` could not close the goal. Try `by apply?` to see partial suggestions."
                } else {
                    "`exact?%` didn't find any relevant lemmas"
                };
                self.log_at(stx, Severity::Error, text.into())?;
                self.mk_labeled_sorry(ty, true, true)
            } else {
                let value = self.m.instantiate_mvars(goal);
                let suggestion = self.m.st().head_beta(value);
                self.add_term_suggestion(stx, stx.clone(), suggestion)?;
                Ok(value)
            }
        })();
        self.m.set_lctx(saved);
        result
    }

    /// Lean's `elabCheckedNamedError`: validate the name and elaborate the expanded logging call.
    fn elab_checked_named_error(&mut self, stx: &Syntax, expected: Option<Expr>) -> Option<R<Expr>> {
        use crate::meta::msg_data::MsgData;

        let (decl, module, explicit_ref) = match self.m.st_ref().names.last_str(stx.kind())? {
            "throwNamedErrorMacro" => ("Lean.throwNamedError", "Lean.Exception", false),
            "throwNamedErrorAtMacro" => ("Lean.throwNamedErrorAt", "Lean.Exception", true),
            "logNamedErrorMacro" => ("Lean.logNamedError", "Lean.Log", false),
            "logNamedErrorAtMacro" => ("Lean.logNamedErrorAt", "Lean.Log", true),
            "logNamedWarningMacro" => ("Lean.logNamedWarning", "Lean.Log", false),
            "logNamedWarningAtMacro" => ("Lean.logNamedWarningAt", "Lean.Log", true),
            _ => return None,
        };
        let prefix = self.m.st_ref().names.prefix(stx.kind());
        if prefix != self.m.n("Lean.Parser.Term") {
            return None;
        }

        Some((|| {
            let constant = self.m.n(decl);
            if self.m.find(constant).is_none() {
                return self.throw_msg(crate::md![
                    format!("The constant `{decl}` has not been imported"),
                    MsgData::Hint(format!("Add `import {module}` to this file's header to use this macro")),
                ]);
            }
            let id = stx.arg(1 + usize::from(explicit_ref));
            let name = id.ident_name().unwrap_or(Name::ANON);
            let unscoped = self.m.st().names.erase_macro_scopes(name);
            let span = if stx.nargs() == 4 + usize::from(explicit_ref) {
                Syntax::with_info(crate::syntax::Node::Node(stx.kind(), stx.args()[..stx.nargs() - 1].to_vec()), stx.1)
            } else {
                stx.clone()
            };
            let partial = span.arg(span.nargs().saturating_sub(2));
            self.push_info_leaf(super::info_tree::Info::ErrorNameCompletion { stx: span, partial });
            self.push_info_leaf(super::info_tree::Info::ErrorName { stx: id.clone(), name: unscoped });

            match self.error_explanation_version(unscoped)? {
                Some(Some(version)) => {
                    let msg = self.msg(crate::md![
                        "The error name `", MsgData::Name(unscoped),
                        format!("` was removed in Lean version {version} and should not be used."),
                    ]);
                    self.log_at(&id, super::log::Severity::Warning, msg)?;
                }
                Some(None) => {}
                None => {
                    let msg = self.msg(crate::md![
                        "There is no explanation registered with the name `", MsgData::Name(unscoped),
                        "`. Register an explanation for this error in the `Lean.ErrorExplanation` module.",
                    ]);
                    self.log_at(&id, super::log::Severity::Error, msg)?;
                }
            }
            let expanded = self.expand_named_error(stx, decl, name, explicit_ref);
            self.elab_term(&expanded, expected, true, true)
        })())
    }

    /// Lean's `elabWaitForExpectedType` lets instance synthesis determine the expected type before elaborating its argument.
    fn elab_wait_for_expected_type(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        self.try_postpone_if_none_or_mvar(expected)?;
        self.elab_term(&stx.arg(1), expected, true, true)
    }

    /// Lean's `ShowTerm.elabShowTerm`.
    fn elab_show_term(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let value = self.elab_ensuring(&stx.arg(1), expected)?;
        self.synthesize(super::Postpone::No)?;
        let suggestion = self.m.instantiate_mvars(value);
        let suggestion = self.m.st().head_beta(suggestion);
        self.add_term_suggestion(&stx.arg(0), self.get_ref().clone(), suggestion)?;
        Ok(value)
    }

    /// Lean's `elabSorry`: a unique labeled `sorry` of the expected type, else of a fresh type.
    fn elab_sorry(&mut self, expected: Option<Expr>) -> R<Expr> {
        let ty = match expected {
            Some(t) => t,
            None => self.m.new_type_mvar(),
        };
        self.mk_labeled_sorry(ty, false, true)
    }

    /// Lean's `mkSorry`: `sorryAx type synthetic`.
    pub(crate) fn mk_sorry(&mut self, ty: Expr, synthetic: bool) -> R<Expr> {
        let sorry = self.m.k().sorry_ax;
        if self.m.find(sorry).is_none() {
            return Err(Ex::abort());
        }
        let u = self.m.get_level(ty)?;
        let b = self.mk_const_app(if synthetic { "Bool.true" } else { "Bool.false" }, &[], &[]);
        let f = self.m.st().cnst(sorry, &[u]);
        Ok(self.m.st().apps(f, &[ty, b]))
    }

    /// Lean's `mkLabeledSorry`: a `sorry` of `ty` labeled with the current reference's source range
    /// (`SorryLabelView.encode`, a fresh macro-scoped name); unique ones take the label as a `Lean.Name` argument, the
    /// others under `Function.const` so that they are defeq.
    pub(crate) fn mk_labeled_sorry(&mut self, ty: Expr, synthetic: bool, unique: bool) -> R<Expr> {
        let lean_name = self.m.n("Lean.Name");
        if self.m.find(lean_name).is_none() {
            return Err(Ex::abort());
        }
        let tag = self.sorry_label();
        let tag_e = self.name_to_expr(tag);
        let tag_n = self.m.n("tag");
        if unique {
            let name_t = self.m.st().cnst(lean_name, &[]);
            let pi = self.m.st().pi(tag_n, BI::Default, name_t, ty);
            let e = self.mk_sorry(pi, synthetic)?;
            return Ok(self.m.st().app(e, tag_e));
        }
        let unit = self.m.n("Unit");
        let unit_t = self.m.st().cnst(unit, &[]);
        let pi = self.m.st().pi(tag_n, BI::Default, unit_t, ty);
        let e = self.mk_sorry(pi, synthetic)?;
        let one = self.m.st().lv.succ(crate::level::LevelStore::ZERO);
        let name_t = self.m.st().cnst(lean_name, &[]);
        let unit_v = self.mk_const_app("Unit.unit", &[], &[]);
        let tag2 = self.mk_const_app("Function.const", &[one, one], &[unit_t, name_t, unit_v, tag_e]);
        Ok(self.m.st().app(e, tag2))
    }

    /// `SorryLabelView.encode`: `module.line.col.endLine.endCol.utf16.endUtf16._sorry` with a fresh macro scope
    /// (`mkFreshUserName`), the range the current reference's; `_sorry` alone without a position.
    fn sorry_label(&mut self) -> Name {
        let r = self.get_ref().clone();
        let range = match (r.head_pos(), r.tail_end(), self.parser_view.as_ref()) {
            (Some(p), Some(e), Some(v)) => Some((source_position(&v.src, p as usize), source_position(&v.src, e as usize))),
            _ => None,
        };
        let mut base = Name::ANON;
        if let Some(((pl, pc, pu), (el, ec, eu))) = range {
            base = self.module;
            for k in [pl, pc, el, ec, pu, eu] {
                base = self.m.st().names.num(base, k as u64);
            }
        }
        let n = self.m.st().names.str(base, "_sorry");
        let scope = self.fresh_macro_scope();
        self.add_scope(n, scope)
    }

    /// Lean's `elabTypeOf`.
    fn elab_type_of(&mut self, stx: &Syntax) -> R<Expr> {
        let e = self.elab_term(&stx.arg(1), None, true, true)?;
        self.m.infer(e)
    }

    /// Lean's `elabValueOf`: the value of the constant or let variable `stx[1]`.
    fn elab_value_of(&mut self, stx: &Syntax) -> R<Expr> {
        let id = stx.arg(1);
        self.with_ref(&id, |me| {
            let Some(e) = me.resolve_id(&id, "term", true)? else {
                let name = id.ident_name().expect("resolveId checked the syntax");
                return Err(Ex::error(me.unknown_constant(name)));
            };
            match me.m.st_ref().get(e) {
                E::Const(c, us) => {
                    if !matches!(me.m.find(c).map(|ci| &ci.kind), Some(crate::env::Kind::Def { .. })) {
                        return me.throw_msg("Constant has no value.".into());
                    }
                    Ok(me.m.instantiate_value(c, us).expect("a definition has a value"))
                }
                E::FVar(x) => match me.m.fdecl(x).visible_value() {
                    Some(value) => Ok(value),
                    None => me.throw_msg("Local declaration has no value.".into()),
                },
                _ => unreachable!("resolveId returns a constant or a local variable"),
            }
        })
    }

    /// Lean's `elabEnsureTypeOf`: `stx[3]` at the type of `stx[1]`, a mismatch reported under the header `stx[2]`.
    fn elab_ensure_type_of(&mut self, stx: &Syntax) -> R<Expr> {
        let Some(msg) = self.str_lit_of(&stx.arg(2)) else { return err("ill-formed syntax") };
        let r = self.elab_term(&stx.arg(1), None, true, true)?;
        let t = self.m.infer(r)?;
        let e = self.elab_term_ensuring_type_with_header(&stx.arg(3), Some(t), &msg)?;
        Ok(self.mk_silent_annotation_if_hole(e))
    }

    /// Lean's `elabEnsureExpectedType`.
    fn elab_ensure_expected_type(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let Some(msg) = self.str_lit_of(&stx.arg(1)) else { return err("ill-formed syntax") };
        self.elab_term_ensuring_type_with_header(&stx.arg(2), expected, &msg)
    }

    /// `elabTermEnsuringType stx expectedType? (errorMsgHeader? := header)`.
    fn elab_term_ensuring_type_with_header(&mut self, stx: &Syntax, expected: Option<Expr>, header: &str) -> R<Expr> {
        let e = self.elab_term(stx, expected, true, true)?;
        let r = self.with_ref(stx, |me| me.ensure_has_type_with_header(expected, e, header));
        self.recover_ensuring(stx, r, expected)
    }

    /// Lean's `mkSilentAnnotationIfHole`: a tactic block or postponed term marked `_silent`.
    fn mk_silent_annotation_if_hole(&mut self, e: Expr) -> Expr {
        if let E::MVar(m) = self.m.st_ref().get(e)
            && matches!(self.synth.get(&m), Some(super::SynthKind::Tactic { .. } | super::SynthKind::Postponed { .. }))
        {
            let k = self.m.n("_silent");
            return self.mk_annotation(k, e);
        }
        e
    }

    /// The value of the string literal `stx` (`isStrLit?`).
    fn str_lit_of(&mut self, stx: &Syntax) -> Option<String> {
        if stx.kind() != self.k.str {
            return None;
        }
        super::syntax_cmds::decode_str(stx.arg(0).atom_val()?)
    }

    /// Lean's `elabOmission`: a warning, then a hole.
    fn elab_omission(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        self.log_at(stx, Severity::Warning, "The '⋯' token is used by the pretty printer to indicate omitted terms, and it should not be used directly. It logs this warning and then elaborates like '_'.\n\nThe presence of '⋯' in pretty printing output is controlled by the 'pp.maxSteps', 'pp.deepTerms' and 'pp.proofs' options. These options can be further adjusted using 'pp.deepTerms.threshold' and 'pp.proofs.threshold'. If this '⋯' was copied from the Infoview, the hover there for the original '⋯' explains which of these options led to the omission.".into())?;
        self.elab_hole(stx, expected)
    }

    /// The type-directed `for_in%` and `for_in'%` terms used by the legacy do translator.
    fn elab_for_in_term(&mut self, stx: &Syntax, expected: Option<Expr>, membership: bool) -> R<Expr> {
        self.try_postpone_if_none_or_mvar(expected)?;
        let collection = self.elab(&stx.arg(1), None)?;
        let Some(expected) = expected else {
            return err("invalid 'for_in%' notation, expected type is not available");
        };
        let expected_whnf = self.m.with_transparency(Transparency::Reducible, |m| m.whnf(expected))?;
        let E::App(monad, _) = self.m.st_ref().get(expected_whnf) else {
            return self.throw_msg(crate::md![
                "invalid 'for_in%' notation, expected type is not of the form `M α`",
                MsgData::indent_expr(expected),
            ]);
        };
        let monad = self.m.instantiate_mvars(monad);
        let collection_type = self.m.infer(collection)?;
        let level = self.m.new_lmvar();
        let level = self.m.st().lv.succ(level);
        let sort = self.m.st().sort(level);
        let element_type = self.m.new_mvar(sort, MKind::Natural);
        let class = if membership {
            self.mk_app_m("Membership", &[element_type, collection_type]).and_then(|ty| {
                let mem = self.m.new_mvar(ty, MKind::Natural);
                self.mk_app_m("ForIn'", &[monad, collection_type, element_type, mem])
            })
        } else {
            self.mk_app_m("ForIn", &[monad, collection_type, element_type])
        };
        let class = match class {
            Ok(class) => class,
            Err(_) => {
                self.try_postpone()?;
                let name = if membership { "`ForIn'`" } else { "'ForIn'" };
                return self.throw_msg(crate::md![
                    format!("failed to construct {name} instance for collection"),
                    MsgData::indent_expr(collection_type), "\nand monad", MsgData::indent_expr(monad),
                ]);
            }
        };
        let inst = match self.m.synth_instance(class) {
            Ok(Some(inst)) => Some(inst),
            Ok(None) => None,
            Err(ex) if ex.is_stuck() => {
                self.try_postpone()?;
                None
            }
            Err(ex) => return Err(ex),
        };
        let Some(inst) = inst else {
            return self.throw_msg(crate::md![
                "failed to synthesize instance for 'for_in%' notation", MsgData::indent_expr(class),
            ]);
        };
        let name = self.m.n(if membership { "ForIn'.forIn'" } else { "ForIn.forIn" });
        let function = self.const_fresh(name);
        let named = [("m", monad), ("α", element_type), ("self", inst)].into_iter().map(|(name, expr)| {
            NamedArg { reference: crate::syntax::Syntax::missing(), name: self.m.n(name), val: Arg::Expr(expr), num_implicit: 0 }
        }).collect();
        let args = vec![Arg::Expr(collection), Arg::Stx(stx.arg(2)), Arg::Stx(stx.arg(3))];
        self.elab_app_args(function, named, args, Some(expected), false, false, false)
    }

    /// Lean's `elabWithAnnotateTerm`: `stx[2]` elaborated under a term info node for the syntax `stx[1]`.
    fn elab_with_annotate_term(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let (s, e) = (stx.arg(1), stx.arg(2));
        let el = super::info_tree::Elaborator::Anonymous;
        self.with_info_context(
            |me| me.elab_term(&e, expected, true, true),
            |me, &x| me.mk_term_info(el, &s, x, expected, None, false),
            |me| me.mk_partial_term_info(el, &s, expected, None),
        )
    }

}

/// Lean's `FileMap.toPosition` and `utf8PosToLspPos` at byte `pos` of `src`: the line (from 1), the column in code
/// points and in UTF-16 code units.
fn source_position(src: &str, pos: usize) -> (usize, usize, usize) {
    let pos = src.floor_char_boundary(pos.min(src.len()));
    let prefix = &src[..pos];
    let line = 1 + prefix.bytes().filter(|&b| b == b'\n').count();
    let line_text = prefix.rsplit('\n').next().unwrap_or("");
    (line, line_text.chars().count(), line_text.encode_utf16().count())
}
