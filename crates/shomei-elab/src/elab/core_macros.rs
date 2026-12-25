//! Lean's own macros, expanded natively where no dependency declares a macro for the kind: the Init notations'
//! `macro_rules` and `infix`/`notation` macros (operators, list and array literals, `if`, `xs[i]`, interpolated
//! strings, `throwError`), and the builtin macros of `structInst`, `show`, `fun`, `@fun`, `∀`, parentheses, tuples, type
//! ascriptions and a `do` block's `if`. Each macro's try takes one fresh macro scope, as `expandMacroImpl?` does.
use super::Elab;
use super::stx_tmpl::Bind::One;
use crate::core::Core;
use crate::meta::R;
use crate::name::Name;
use crate::syntax::{Info, Node, Pre, Syntax};

/// An operator notation: its syntax kind, the elaborator node its macro writes (`binop%`, …) and the function.
const OPERATORS: &[(&str, &str, &str, &str)] = &[
    // (notation kind, elaborator kind, elaborator atom, function)
    ("term_|||_", "Lean.Parser.Term.binop", "binop%", "HOr.hOr"),
    ("term_^^^_", "Lean.Parser.Term.binop", "binop%", "HXor.hXor"),
    ("term_&&&_", "Lean.Parser.Term.binop", "binop%", "HAnd.hAnd"),
    ("term_+_", "Lean.Parser.Term.binop", "binop%", "HAdd.hAdd"),
    ("term_-_", "Lean.Parser.Term.binop", "binop%", "HSub.hSub"),
    ("term_*_", "Lean.Parser.Term.binop", "binop%", "HMul.hMul"),
    ("term_/_", "Lean.Parser.Term.binop", "binop%", "HDiv.hDiv"),
    ("term_%_", "Lean.Parser.Term.binop", "binop%", "HMod.hMod"),
    ("term_^_", "Lean.Parser.Term.rightact", "rightact%", "HPow.hPow"),
    ("term_++_", "Lean.Parser.Term.binop", "binop%", "HAppend.hAppend"),
    ("term-_", "Lean.Parser.Term.unop", "unop%", "Neg.neg"),
    ("term_•_", "Lean.Parser.Term.leftact", "leftact%", "HSMul.hSMul"),
    ("term_>=_", "Lean.Parser.Term.binrel", "binrel%", "GE.ge"),
    ("term_<=_", "Lean.Parser.Term.binrel", "binrel%", "LE.le"),
    ("term_≤_", "Lean.Parser.Term.binrel", "binrel%", "LE.le"),
    ("term_<_", "Lean.Parser.Term.binrel", "binrel%", "LT.lt"),
    ("term_>_", "Lean.Parser.Term.binrel", "binrel%", "GT.gt"),
    ("term_≥_", "Lean.Parser.Term.binrel", "binrel%", "GE.ge"),
    ("term_=_", "Lean.Parser.Term.binrel", "binrel%", "Eq"),
    ("term_==_", "Lean.Parser.Term.binrel_no_prop", "binrel_no_prop%", "BEq.beq"),
    ("term_<|>_", "Lean.Parser.Term.binop_lazy", "binop_lazy%", "HOrElse.hOrElse"),
    ("term_>>_", "Lean.Parser.Term.binop_lazy", "binop_lazy%", "HAndThen.hAndThen"),
    ("term_!=_", "Lean.Parser.Term.binrel_no_prop", "binrel_no_prop%", "bne"),
    ("term_≠_", "Lean.Parser.Term.binrel", "binrel%", "Ne"),
];

/// A notation whose macro applies a function to some of its arguments (`infix`, `notation`, `macro`): its syntax
/// kind, the function, and the positions of the arguments it is applied to.
const NOTATIONS: &[(&str, &str, &[usize])] = &[
    ("term_∘_", "Function.comp", &[0, 2]),
    ("term_×_", "Prod", &[0, 2]),
    ("term_×'_", "PProd", &[0, 2]),
    ("term_<<<_", "HShiftLeft.hShiftLeft", &[0, 2]),
    ("term_>>>_", "HShiftRight.hShiftRight", &[0, 2]),
    ("term~~~_", "Complement.complement", &[1]),
    ("term_⁻¹", "Inv.inv", &[0]),
    ("term_∣_", "Dvd.dvd", &[0, 2]),
    ("term_∧_", "And", &[0, 2]),
    ("term_∨_", "Or", &[0, 2]),
    ("term¬_", "Not", &[1]),
    ("term_&&_", "Bool.and", &[0, 2]),
    ("term_||_", "Bool.or", &[0, 2]),
    ("term!_", "Bool.not", &[1]),
    ("term_∈_", "Membership.mem", &[2, 0]),
    ("term_::_", "List.cons", &[0, 2]),
    ("term_<$>_", "Functor.map", &[0, 2]),
    ("term_>>=_", "Bind.bind", &[0, 2]),
    ("term_↔_", "Iff", &[0, 2]),
    ("term_⊆_", "HasSubset.Subset", &[0, 2]),
    ("term_⊂_", "HasSSubset.SSubset", &[0, 2]),
    ("term_⊇_", "Superset", &[0, 2]),
    ("term_⊃_", "SSuperset", &[0, 2]),
    ("term_∪_", "Union.union", &[0, 2]),
    ("term_∩_", "Inter.inter", &[0, 2]),
    ("term_\\_", "SDiff.sdiff", &[0, 2]),
    ("term__[_]'_", "GetElem.getElem", &[0, 2, 4]),
    ("term__[_]_?", "GetElem?.getElem?", &[0, 3]),
    ("term__[_]_!", "GetElem?.getElem!", &[0, 3]),
];

/// An interpolated string notation (`expandInterpolatedStr`): its syntax kind, the type and the function applied to
/// each interpolated term and literal.
const INTERPOLATIONS: &[(&str, &str, &str)] = &[
    ("termS!_", "String", "ToString.toString"),
    ("Std.termF!_", "Std.Format", "Std.ToFormat.format"),
    ("Lean.termM!_", "Lean.MessageData", "Lean.ToMessageData.toMessageData"),
];

/// Lean's `String.quote`.
pub(super) fn quote_str(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            c if (c as u32) <= 31 || c == '\x7f' => out.push_str(&format!("\\x{:02x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

impl<C: Core> Elab<C> {
    /// Builtin macros shared by term elaboration and explicit macro expansion.
    pub(super) fn builtin_term_macro(&mut self, stx: &Syntax) -> Option<R<Option<Syntax>>> {
        let k = stx.kind();
        if k == self.k.struct_inst {
            return Some(self.struct_inst_macro(stx));
        }
        if k == self.k.show {
            self.fresh_macro_scope();
            // `expandShow` preserves the source of the `by` token in `show T from by ...`.
            let by = stx.arg(2);
            // What the quotation makes has the place of the whole term and none of its own (`SourceInfo.fromRef`).
            let info = stx.synth_info();
            return Some(Ok((by.kind() == self.k.by_tactic_).then(|| {
                let value = Syntax::node(self.k.by_tactic, by.args().to_vec()).quoted_at(info);
                let from = Syntax::node(self.k.from_term, vec![Syntax::atom("from").quoted_at(info), value]).quoted_at(info);
                Syntax::node(k, vec![stx.arg(0), stx.arg(1), from]).quoted_at(info)
            })));
        }
        if k == self.k.fun_ || k == self.k.explicit || k == self.k.forall {
            self.fresh_macro_scope();
            return Some(if k == self.k.fun_ {
                self.fun_macro(stx)
            } else if k == self.k.explicit {
                Ok(self.explicit_fun_macro(stx))
            } else {
                self.forall_macro(stx)
            });
        }
        None
    }

    /// The expansion of `stx` by Lean's own macro of its kind when it is one of the ported ones: `None` when the
    /// kind is not, `Some(None)` when the macro does not apply. The macro's try takes a fresh scope
    /// (`expandMacroImpl?`).
    pub(in crate::elab) fn core_macro(&mut self, stx: &Syntax) -> Option<R<Option<Syntax>>> {
        let k = stx.kind();
        if let Some(result) = self.builtin_term_macro(stx) {
            return Some(result);
        }
        if k == self.k.tuple {
            let scope = self.fresh_macro_scope();
            return Some(self.tuple_macro(stx, scope).map(Some));
        }
        if k == self.k.paren || k == self.k.type_ascription {
            self.fresh_macro_scope();
            return Some(self.paren_macro(stx));
        }
        if k == self.k.assumption_term {
            let sc = self.fresh_macro_scope();
            let [open, ty, close] = stx.args() else { return Some(Ok(None)); };
            if open.atom_val() != Some("‹") || close.atom_val() != Some("›") {
                return Some(Ok(None));
            }
            let tactic = self.ds_tac_assumption();
            let value = self.ds_by(vec![tactic]);
            let lparen = self.hygienic_lparen_in(sc);
            let ty = Syntax::node(self.k.null, vec![ty.clone()]);
            return Some(Ok(Some(Syntax::node(self.k.type_ascription, vec![
                lparen, value, Syntax::atom(":"), ty, Syntax::atom(")"),
            ]))));
        }
        if k == self.k.do_if {
            self.fresh_macro_scope();
            return Some(Ok(self.do_if_macro(stx)));
        }
        // Lean's `toDoElem`: `for`, `try`, `unless`, `return` where a term stands are a `do` block of that one element.
        let element = [
            (self.k.term_for, self.k.do_for), (self.k.term_try, self.k.do_try),
            (self.k.term_unless, self.k.do_unless), (self.k.term_return, self.k.do_return),
        ].into_iter().find(|&(term, _)| term == k);
        if let Some((_, element)) = element {
            self.fresh_macro_scope();
            let element = Syntax::with_info(Node::Node(element, stx.args().to_vec()), stx.1);
            let seq = self.do_seq(vec![element]);
            return Some(Ok(Some(Syntax::node(self.k.term_do, vec![Syntax::atom("do"), seq]))));
        }
        if k == self.k.term_assert {
            let sc = self.fresh_macro_scope();
            return Some(self.assert_macro(stx, sc).map(Some));
        }
        let kind = self.m.st_ref().names.display(k);
        if kind == "Lean.Parser.Term.unreachable" {
            self.fresh_macro_scope();
            let message = Syntax::node(self.k.str, vec![Syntax::atom(&quote_str("unreachable code has been reached"))]);
            return Some(Ok(Some(Syntax::node(self.k.term_panic, vec![Syntax::atom("panic!"), message]))));
        }
        if let Some(&(_, elab, atom, f)) = OPERATORS.iter().find(|o| o.0 == kind) {
            let sc = self.fresh_macro_scope();
            let f = self.core_macro_global(sc, f);
            let ek = self.m.st().names.of(elab);
            let args: Vec<Syntax> = stx.args().iter().filter(|a| a.atom_val().is_none()).cloned().collect();
            let mut out = vec![Syntax::atom(atom), f];
            out.extend(args);
            return Some(Ok(Some(Syntax::node(ek, out))));
        }
        if let Some(&(_, f, positions)) = NOTATIONS.iter().find(|o| o.0 == kind) {
            let sc = self.fresh_macro_scope();
            let f = self.core_macro_global(sc, f);
            let args = positions.iter().map(|&i| stx.arg(i)).collect();
            return Some(Ok(Some(self.core_macro_app(f, args))));
        }
        if let Some(&(_, ty, f)) = INTERPOLATIONS.iter().find(|o| o.0 == kind) {
            let sc = self.fresh_macro_scope();
            return Some(self.interpolated_str_macro(&stx.arg(1), sc, ty, f).map(Some));
        }
        let expand: fn(&mut Self, &Syntax, u64) -> Syntax = match kind.as_str() {
            "term[_]" => Self::list_literal_macro,
            "term%[_|_]" => Self::list_tail_macro,
            "termIfThenElse" => Self::if_then_else_macro,
            "termDepIfThenElse" => Self::dep_if_then_else_macro,
            "term__[_]" => Self::get_elem_macro,
            "term#[_,]" => Self::array_literal_macro,
            "Lean.termThrowError__" => Self::throw_error_macro,
            "Lean.termThrowErrorAt___" => Self::throw_error_macro,
            _ => return self.binder_macro(stx, &kind),
        };
        let sc = self.fresh_macro_scope();
        Some(Ok(Some(expand(self, stx, sc))))
    }

    /// Lean's `expandAssert`: `assert! c; b` is `if c then b else panic! ("assertion violation: " ++ "c")`, the
    /// condition as it is written, with the space around it (`Syntax.reprint`).
    fn assert_macro(&mut self, stx: &Syntax, sc: u64) -> R<Syntax> {
        fn written(stx: &Syntax, choice: Name, source: &str, out: &mut String) -> bool {
            match &*stx.0 {
                Node::Missing => true,
                // The readings of a choice are of the same text.
                Node::Node(kind, args) if *kind == choice => args.first().is_some_and(|a| written(a, choice, source, out)),
                Node::Node(_, args) => args.iter().all(|a| written(a, choice, source, out)),
                Node::Atom(_) | Node::Ident(..) => {
                    let Info::Orig { lead, trail, .. } = stx.1 else { return false };
                    let Some(text) = source.get(lead as usize..trail as usize) else { return false };
                    out.push_str(text);
                    true
                }
            }
        }
        let (condition, body) = (stx.arg(1), stx.arg(3));
        let mut code = String::new();
        let source = self.source();
        if !written(&condition, self.k.choice, &source, &mut code) {
            return Err(super::lean_meta::unsupported("`assert!` of a condition a macro wrote"));
        }
        let text = |me: &Self, s: &str| Syntax::node(me.k.str, vec![Syntax::atom(&quote_str(s))]);
        let append = self.m.st().names.of("term_++_");
        let message = Syntax::node(append, vec![text(self, "assertion violation: "), Syntax::atom("++"), text(self, &code)]);
        let message = self.core_macro_paren(sc, message);
        let panic = Syntax::node(self.k.term_panic, vec![Syntax::atom("panic!"), message]);
        Ok(Syntax::node(self.k.term_if_then_else, vec![
            Syntax::atom("if"), condition, Syntax::atom("then"), body, Syntax::atom("else"), panic,
        ]))
    }

    /// `if c then t else e`: `let_mvar% ?m := c; wait_if_type_mvar% ?m; ite ?m t e`.
    fn if_then_else_macro(&mut self, stx: &Syntax, sc: u64) -> Syntax {
        let ite = self.core_macro_global(sc, "ite");
        self.let_mvar_macro(sc, stx.arg(1), |me, m| me.core_macro_app(ite, vec![m, stx.arg(3), stx.arg(5)]))
    }

    /// `if h : c then t else e`: `let_mvar% ?m := c; wait_if_type_mvar% ?m; dite ?m (fun h => t) (fun h => e)`,
    /// `h` an identifier or a hole.
    fn dep_if_then_else_macro(&mut self, stx: &Syntax, sc: u64) -> Syntax {
        let dite = self.core_macro_global(sc, "dite");
        let h = stx.arg(1).arg(0);
        let fun = |me: &mut Self, b: Syntax| {
            let basic = Syntax::node(me.k.basic_fun, vec![Syntax::node(me.k.null, vec![h.clone()]), Syntax::node(me.k.null, vec![]), Syntax::atom("=>"), b]);
            let lambda = Syntax::node(me.k.fun_, vec![Syntax::atom("fun"), basic]);
            me.core_macro_paren(sc, lambda)
        };
        let (t, e) = (fun(self, stx.arg(5)), fun(self, stx.arg(7)));
        self.let_mvar_macro(sc, stx.arg(3), |me, m| me.core_macro_app(dite, vec![m, t, e]))
    }

    /// Lean's `expandFun`: `fun xs* : T => b` is `fun (x : T)* => b`; pattern binders are matched in the body
    /// (`expandFunBinders`); `fun | alts` is `expandMatchAltsIntoMatch`.
    fn fun_macro(&mut self, stx: &Syntax) -> R<Option<Syntax>> {
        let b = stx.arg(1);
        if b.kind() == self.k.match_alts {
            return Ok(Some(self.expand_match_alts_into_match(stx, &b, false)));
        }
        if b.kind() != self.k.basic_fun {
            return Ok(None);
        }
        let bs = b.arg(0);
        let binders = bs.args();
        let (binders, body) = if b.arg(1).nargs() > 0 {
            let ty = b.arg(1).arg(0).arg(1);
            let bs = binders.iter().map(|x| self.simple_binder_with_type(&ty, x)).collect::<R<Vec<_>>>()?;
            (bs, b.arg(3))
        } else {
            if binders.iter().all(|bd| self.is_fun_variable_binder(bd)) { return Ok(None); }
            let (binders, body, is_pattern) = self.expand_fun_binders(binders, &b.arg(3))?;
            if !is_pattern { return Ok(None); }
            (binders, body)
        };
        let null = self.k.null;
        let bf = Syntax::node(self.k.basic_fun, vec![Syntax::node(null, binders), Syntax::node(null, vec![]), Syntax::atom("=>"), body]);
        Ok(Some(Syntax::node(self.k.fun_, vec![Syntax::atom("fun"), bf])))
    }

    /// Lean's `expandTuple`: `()` becomes `Unit.unit`, or `mkPairs` builds the tuple using `Prod.mk`
    /// in the macro's scope. The resulting syntax may then become a `·` function.
    fn tuple_macro(&mut self, stx: &Syntax, scope: u64) -> R<Syntax> {
        let elements = stx.arg(1);
        if elements.nargs() == 0 {
            return Ok(self.core_macro_global(scope, "Unit.unit"));
        }
        let mut elems = vec![elements.arg(0)];
        elems.extend(elements.arg(2).args().iter().filter(|a| a.atom_val().is_none()).cloned());
        let mk = self.core_macro_global(scope, "Prod.mk");
        let mut acc = elems.pop().expect("a tuple element");
        while let Some(e) = elems.pop() {
            acc = self.core_macro_app(mk.clone(), vec![e, acc]);
        }
        let info = self.hygiene_info_of(&stx.arg(0));
        Ok(self.expand_cdot(&acc, info)?.unwrap_or(acc))
    }

    /// Lean's `expandParen` and `expandTypeAscription`: a term with its own `·`s becomes a function.
    fn paren_macro(&mut self, stx: &Syntax) -> R<Option<Syntax>> {
        let k = stx.kind();
        let info = self.hygiene_info_of(&stx.arg(0));
        let e = self.expand_cdot(&stx.arg(1), info)?;
        if k == self.k.paren {
            return Ok(Some(e.unwrap_or_else(|| stx.arg(1))));
        }
        Ok(e.map(|e| {
            let mut args = stx.args().to_vec();
            args[1] = e;
            Syntax::node(k, args)
        }))
    }

    /// Lean's `expandDoIf`: a `do` block's `if` with `else if`s, `if let`s or no `else` as nested `if c then t else e`s
    /// and `match`es.
    fn do_if_macro(&mut self, stx: &Syntax) -> Option<Syntax> {
        let [keyword, condition, then_kw, then_seq, else_ifs, else_branch] = stx.args() else { return None };
        if keyword.atom_val() != Some("if") || then_kw.atom_val() != Some("then") {
            return None;
        }
        let otherwise = match else_branch.args() {
            [] if !else_branch.is_missing() => None,
            [else_kw, seq] if else_kw.atom_val() == Some("else") => Some(seq),
            _ => return None,
        };
        if condition.kind() == self.k.do_if_prop && else_ifs.nargs() == 0 && otherwise.is_some() {
            return None;
        }
        let null = |me: &Self, v: Vec<Syntax>| Syntax::node(me.k.null, v);
        let seq = |me: &Self, e: Syntax| Syntax::node(me.k.do_seq_indent, vec![null(me, vec![Syntax::node(me.k.do_seq_item, vec![e, null(me, vec![])])])]);
        let mut e = otherwise.cloned().unwrap_or_else(|| {
            let skip = Syntax::with_info(Node::Atom("skip".into()), keyword.1);
            seq(self, Syntax::node(self.k.do_skip, vec![skip]))
        });
        let mut e_is_seq = true;
        let mut branches = Vec::with_capacity(else_ifs.nargs() + 1);
        for group in else_ifs.args().iter().rev() {
            let [keywords, cond, then_kw, body] = group.args() else { return None };
            let [else_kw, if_kw] = keywords.args() else { return None };
            if else_kw.atom_val() != Some("else") || if_kw.atom_val() != Some("if") || then_kw.atom_val() != Some("then") {
                return None;
            }
            branches.push((cond.clone(), body.clone()));
        }
        branches.push((condition.clone(), then_seq.clone()));
        for (cond, t) in branches {
            if !e_is_seq {
                e = seq(self, e);
            }
            e = if cond.kind() == self.k.do_if_let {
                let (pat, rhs) = (cond.arg(1), cond.arg(2));
                let d = if rhs.kind() == self.k.do_if_let_pure {
                    rhs.arg(1)
                } else if rhs.kind() == self.k.do_if_let_bind {
                    Syntax::node(self.k.nested_action, vec![rhs.arg(0), rhs.arg(1)])
                } else {
                    return None;
                };
                let alt = |me: &Self, p: Syntax, rhs: Syntax| {
                    Syntax::node(me.k.match_alt, vec![Syntax::atom("|"), null(me, vec![null(me, vec![p])]), Syntax::atom("=>"), rhs])
                };
                let hole = Syntax::node(self.k.hole, vec![Syntax::atom("_")]);
                let alts = Syntax::node(self.k.match_alts, vec![null(self, vec![alt(self, pat, t), alt(self, hole, e)])]);
                let discr = Syntax::node(self.k.match_discr, vec![null(self, vec![]), d]);
                Syntax::node(self.k.do_match, vec![
                    Syntax::atom("match"),
                    null(self, vec![]),
                    null(self, vec![]),
                    null(self, vec![]),
                    null(self, vec![discr]),
                    Syntax::atom("with"),
                    alts,
                ])
            } else if cond.kind() == self.k.do_if_prop {
                let els = null(self, vec![Syntax::atom("else"), e]);
                Syntax::node(self.k.do_if, vec![Syntax::atom("if"), cond, Syntax::atom("then"), t, null(self, vec![]), els])
            } else {
                return None;
            };
            e_is_seq = false;
        }
        Some(e)
    }

    /// Lean's `expandExplicitFun`: `@fun | alts` is `expandMatchAltsIntoMatch` with `@fun`s.
    pub(super) fn explicit_fun_macro(&mut self, stx: &Syntax) -> Option<Syntax> {
        let f = stx.arg(1);
        (f.kind() == self.k.fun_ && f.arg(1).kind() == self.k.match_alts).then(|| self.expand_match_alts_into_match(&f, &f.arg(1), true))
    }

    /// Lean's `expandForall`: `∀ xs* : T, b` is `∀ (x : T)*, b`.
    fn forall_macro(&mut self, stx: &Syntax) -> R<Option<Syntax>> {
        if stx.arg(2).nargs() == 0 {
            return Ok(None);
        }
        let ty = stx.arg(2).arg(0).arg(1);
        let bs = stx.arg(1).args().iter().map(|x| self.simple_binder_with_type(&ty, x)).collect::<R<Vec<_>>>()?;
        let mut args = stx.args().to_vec();
        args[1] = Syntax::node(self.k.null, bs);
        args[2] = Syntax::node(self.k.null, vec![]);
        Ok(Some(Syntax::node(stx.kind(), args)))
    }

    /// Lean's `expandSimpleBinderWithType`: `(x : T)` for an identifier or hole `x`.
    fn simple_binder_with_type(&mut self, ty: &Syntax, x: &Syntax) -> R<Syntax> {
        if !x.is_ident() && x.kind() != self.k.hole {
            return self.with_ref(ty, |_| crate::meta::err("unexpected type ascription"));
        }
        let null = self.k.null;
        Ok(Syntax::node(self.k.explicit_binder, vec![
            Syntax::atom("("),
            Syntax::node(null, vec![x.clone()]),
            Syntax::node(null, vec![Syntax::atom(":"), ty.clone()]),
            Syntax::node(null, vec![]),
            Syntax::atom(")"),
        ]))
    }

    /// `#[ elems,* ]`: `List.toArray [ elems,* ]`.
    fn array_literal_macro(&mut self, stx: &Syntax, sc: u64) -> Syntax {
        let f = self.core_macro_global(sc, "List.toArray");
        let kind = self.m.st().names.of("term[_]");
        let list = Syntax::node(kind, vec![Syntax::atom("["), stx.arg(1), Syntax::atom("]")]);
        self.core_macro_app(f, vec![list])
    }

    /// `throwError msg` and `throwErrorAt ref msg`: `Lean.throwError (m! msg)` for an interpolated string,
    /// `Lean.throwError msg` otherwise (`Lean.throwErrorAt ref …`).
    fn throw_error_macro(&mut self, stx: &Syntax, sc: u64) -> Syntax {
        let at = stx.nargs() == 3;
        let f = self.core_macro_global(sc, if at { "Lean.throwErrorAt" } else { "Lean.throwError" });
        let msg = stx.arg(stx.nargs() - 1);
        let msg = self.message_term_macro(msg, sc);
        let args = if at { vec![stx.arg(1), msg] } else { vec![msg] };
        self.core_macro_app(f, args)
    }

    pub(super) fn expand_named_error(&mut self, stx: &Syntax, decl: &str, name: Name, explicit_ref: bool) -> Syntax {
        let sc = self.fresh_macro_scope();
        let msg = stx.arg(stx.nargs().saturating_sub(1));
        let msg = self.message_term_macro(msg, sc);
        let name = self.quote_name(name);
        let args = if explicit_ref { vec![stx.arg(1), name, msg] } else { vec![name, msg] };
        let f = self.core_macro_global(sc, decl);
        self.core_macro_app(f, args)
    }

    fn message_term_macro(&mut self, msg: Syntax, sc: u64) -> Syntax {
        if msg.kind() == self.m.st().names.of("interpolatedStrKind") {
            let m = self.m.st().names.of("Lean.termM!_");
            let m = Syntax::node(m, vec![Syntax::atom("m!"), msg]);
            self.core_macro_paren(sc, m)
        } else {
            msg
        }
    }

    /// A quotation's `(e)`.
    pub(super) fn core_macro_paren(&mut self, sc: u64, e: Syntax) -> Syntax {
        let lparen = self.hygienic_lparen_in(sc);
        Syntax::node(self.k.paren, vec![lparen, e, Syntax::atom(")")])
    }

    /// A quotation's `hygienicLParen` in the macro scope `sc`: its `·`s are its own, not those of the syntax it is
    /// put around.
    pub(super) fn hygienic_lparen_in(&mut self, sc: u64) -> Syntax {
        let info = Syntax::node(self.k.hygiene_info, vec![Syntax::ident(self.add_scope(Name::ANON, sc))]);
        Syntax::node(self.m.st().names.of("Lean.Parser.Term.hygienicLParen"), vec![Syntax::atom("("), info])
    }

    /// A quotation's `hygienicLParen` in the current macro scope, the last one taken (an elaborator's own quotation,
    /// in `elabTermAux`'s scope).
    pub(super) fn hygienic_lparen(&mut self) -> Syntax {
        let sc = crate::elab::hygiene::next_scope() - 1;
        self.hygienic_lparen_in(sc)
    }

    /// Lean's `expandInterpolatedStr`: `(f c₁ ++ … ++ f cₙ : T)` for the chunks `cᵢ` of `interp`, its literal chunks
    /// as string literals and the empty ones left out.
    fn interpolated_str_macro(&mut self, interp: &Syntax, sc: u64, ty: &str, f: &str) -> R<Syntax> {
        let lit_kind = self.m.st().names.of("interpolatedStrLitKind");
        let append = self.m.st().names.of("term_++_");
        let mut result: Option<Syntax> = None;
        for chunk in interp.args() {
            let arg = if chunk.kind() == lit_kind {
                let src = chunk.arg(0).atom_val().unwrap_or_default().to_string();
                let Some(s) = super::syntax_cmds::decode_interp_str_lit(&src) else {
                    return crate::meta::err(format!("invalid interpolated string chunk {src}"));
                };
                if s.is_empty() {
                    continue;
                }
                Syntax::node(self.k.str, vec![Syntax::atom(&quote_str(&s))])
            } else {
                chunk.clone()
            };
            // `withRef elem`: the application has the chunk's synthetic position.
            let g = self.core_macro_global(sc, f);
            let info = chunk.synth_info();
            let elem = Syntax::with_info(Node::Node(self.k.app, vec![g, Syntax::with_info(Node::Node(self.k.null, vec![arg]), info)]), info);
            result = Some(match result {
                None => elem,
                Some(r) => Syntax::node(append, vec![r, Syntax::atom("++"), elem]),
            });
        }
        let r = match result {
            Some(r) => r,
            None => {
                let g = self.core_macro_global(sc, f);
                let empty = Syntax::node(self.k.str, vec![Syntax::atom("\"\"")]);
                self.core_macro_app(g, vec![empty])
            }
        };
        let ty = self.core_macro_global(sc, ty);
        let info = Syntax::node(self.k.hygiene_info, vec![Syntax::ident(self.add_scope(Name::ANON, sc))]);
        let lparen = Syntax::node(self.m.st().names.of("Lean.Parser.Term.hygienicLParen"), vec![Syntax::atom("("), info]);
        Ok(Syntax::node(self.k.type_ascription, vec![lparen, r, Syntax::atom(":"), Syntax::node(self.k.null, vec![ty]), Syntax::atom(")")]))
    }

    /// `xs[i]`: `getElem xs i (by get_elem_tactic)`; `xs[r]` for a range `r` is Init's slice notation
    /// (`Std.Rco.Sliceable.mkSlice xs (a...<b)` for `xs[a...b]`, and so on).
    fn get_elem_macro(&mut self, stx: &Syntax, sc: u64) -> Syntax {
        if let Some(s) = self.slice_macro(stx, sc) {
            return s;
        }
        let f = self.core_macro_global(sc, "GetElem.getElem");
        let tac = Syntax::with_info(Node::Node(self.k.tactic_get_elem, vec![Syntax::atom("get_elem_tactic")]), stx.synth_info());
        let by = self.ds_by(vec![tac]);
        self.core_macro_app(f, vec![stx.arg(0), stx.arg(2), by])
    }

    /// Init's slice notation (`Std`'s `macro_rules` on `c[r]`, tried before `getElem`'s): `c[r]` for a range `r` is
    /// `Rxx.Sliceable.mkSlice c (r')`, `r'` the range with an open upper bound written `...<`.
    fn slice_macro(&mut self, stx: &Syntax, sc: u64) -> Option<Syntax> {
        let r = stx.arg(2);
        let std = self.m.st().names.of("Std");
        let kind = r.kind();
        let names = &self.m.st_ref().names;
        if names.prefix(kind) != std {
            return None;
        }
        let k = names.last_str(kind)?.to_string();
        // The class, the range kind of the expansion, and its atom.
        let (class, out, atom) = match k.as_str() {
            "term*...*" => ("Rii", "term*...*", "*...*"),
            "term_...*" => ("Rci", "term_...*", "...*"),
            "term_<...*" => ("Roi", "term_<...*", "<...*"),
            "term*...<_" | "term*..._" => ("Rio", "term*...<_", "*...<"),
            "term_...<_" | "term_..._" => ("Rco", "term_...<_", "...<"),
            "term_<...<_" | "term_<..._" => ("Roo", "term_<...<_", "<...<"),
            "term*...=_" => ("Ric", "term*...=_", "*...="),
            "term_...=_" => ("Rcc", "term_...=_", "...="),
            "term_<...=_" => ("Roc", "term_<...=_", "<...="),
            _ => return None,
        };
        let operands: Vec<Syntax> = r.args().iter().filter(|a| a.atom_val().is_none()).cloned().collect();
        let mut args = Vec::new();
        if !out.starts_with("term*") {
            args.push(operands[0].clone());
        }
        args.push(Syntax::atom(atom));
        if out.ends_with('_') {
            args.push(operands.last().expect("a range's upper bound").clone());
        }
        let out = self.m.st().names.str(std, out);
        let range = Syntax::node(out, args);
        let range = self.core_macro_paren(sc, range);
        // The quotation's identifier `Rxx.Sliceable.mkSlice`, resolved in namespace `Std`.
        let written = format!("{class}.Sliceable.mkSlice");
        let full = self.m.st().names.of(&format!("Std.{written}"));
        let written = self.m.st().names.of(&written);
        let f = Syntax::of_node(Node::Ident(self.add_scope(written, sc), vec![Pre::Decl(full, Vec::new())]));
        Some(self.core_macro_app(f, vec![stx.arg(0), range]))
    }

    /// `let_mvar% ?m := c; wait_if_type_mvar% ?m; body ?m`, the `?m` given to `body` at `c` (`withRef c`).
    fn let_mvar_macro(&mut self, sc: u64, c: Syntax, body: impl FnOnce(&mut Self, Syntax) -> Syntax) -> Syntax {
        let m = self.m.st().names.of("m");
        let m = self.add_scope(m, sc);
        let hole = Syntax::node(self.k.synthetic_hole, vec![Syntax::atom("?"), Syntax::ident(m)]);
        let b = body(self, hole.with_ref_info(c.synth_info()));
        let wait = Syntax::node(self.k.wait_if_type_mvar, vec![Syntax::atom("wait_if_type_mvar%"), Syntax::atom("?"), Syntax::ident(m), Syntax::atom(";"), b]);
        Syntax::node(self.k.let_mvar, vec![Syntax::atom("let_mvar%"), Syntax::atom("?"), Syntax::ident(m), Syntax::atom(":="), c, Syntax::atom(";"), wait])
    }

    /// An identifier of a macro's quotation naming the global `full`, with the expansion's scope.
    pub(super) fn core_macro_global(&mut self, sc: u64, full: &str) -> Syntax {
        let n = self.m.st().names.of(full);
        let scoped = self.add_scope(n, sc);
        Syntax::of_node(Node::Ident(scoped, vec![Pre::Decl(n, Vec::new())]))
    }

    pub(super) fn core_macro_app(&mut self, f: Syntax, args: Vec<Syntax>) -> Syntax {
        Syntax::node(self.k.app, vec![f, Syntax::node(self.k.null, args)])
    }

    /// `[ elems,* ]`: `List.cons e₁ (… (List.cons eₙ List.nil))` below 64 elements and separators, else
    /// `%[ elems,* | List.nil ]`.
    fn list_literal_macro(&mut self, stx: &Syntax, sc: u64) -> Syntax {
        let elems_and_seps: Vec<Syntax> = stx.arg(1).args().to_vec();
        let nil = self.core_macro_global(sc, "List.nil");
        if elems_and_seps.len() < 64 {
            let mut result = nil;
            for e in elems_and_seps.iter().rev().filter(|a| a.atom_val() != Some(",")) {
                let cons = self.core_macro_global(sc, "List.cons");
                result = self.core_macro_app(cons, vec![e.clone(), result]);
            }
            return result;
        }
        let kind = self.m.st().names.of("term%[_|_]");
        Syntax::node(kind, vec![Syntax::atom("%["), stx.arg(1), Syntax::atom("|"), nil, Syntax::atom("]")])
    }

    /// `%[ xs,* | k ]`: `List.cons` folded over `xs` below 8 elements, else `let y := %[ ys | k ]; %[ zs | y ]` for
    /// the halves `zs ++ ys`.
    fn list_tail_macro(&mut self, stx: &Syntax, sc: u64) -> Syntax {
        let xs: Vec<Syntax> = stx.arg(1).args().iter().filter(|a| a.atom_val() != Some(",")).cloned().collect();
        let k = stx.arg(3);
        if xs.len() < 8 {
            let mut result = k;
            for x in xs.into_iter().rev() {
                let cons = self.core_macro_global(sc, "List.cons");
                result = self.core_macro_app(cons, vec![x, result]);
            }
            return result;
        }
        let m = xs.len() / 2;
        let sep = |me: &Self, v: &[Syntax]| {
            let mut out = Vec::new();
            for (i, e) in v.iter().enumerate() {
                if i > 0 {
                    out.push(Syntax::atom(","));
                }
                out.push(e.clone());
            }
            Syntax::node(me.k.null, out)
        };
        let kind = stx.kind();
        let y = {
            let n: Name = self.m.st().names.of("y");
            Syntax::ident(self.add_scope(n, sc))
        };
        let inner = Syntax::node(kind, vec![Syntax::atom("%["), sep(self, &xs[m..]), Syntax::atom("|"), k, Syntax::atom("]")]);
        let outer = Syntax::node(kind, vec![Syntax::atom("%["), sep(self, &xs[..m]), Syntax::atom("|"), y.clone(), Syntax::atom("]")]);
        self.stx(
            r#"(Lean.Parser.Term.let "let" (Lean.Parser.Term.letConfig (null)) (Lean.Parser.Term.letDecl (Lean.Parser.Term.letIdDecl (Lean.Parser.Term.letId $y) (null) (null) ":=" $v)) ";" $b)"#,
            &[("y", super::stx_tmpl::Bind::One(y)), ("v", super::stx_tmpl::Bind::One(inner)), ("b", super::stx_tmpl::Bind::One(outer))],
        )
    }
}

// Shomei's additions: macros of Lean's own libraries whose definitions are code (`Init/NotationExtra.lean`), which
// leap-elab leaves to interpreted Lean.
impl<C: Core> Elab<C> {
    /// `∃ xs, b`, `exists xs, b`, `Σ xs, b`, `Σ' xs, b`, `(xs : α) × b` and `(xs : α) ×' b`: `expandExplicitBinders`
    /// and `expandBracketedBinders` with `Exists`, `Sigma` and `PSigma`.
    fn binder_macro(&mut self, stx: &Syntax, kind: &str) -> Option<R<Option<Syntax>>> {
        let (combinator, bracketed) = match kind {
            "term∃_,_" | "termExists_,_" => ("Exists", false),
            "termΣ_,_" => ("Sigma", false),
            "termΣ'_,_" => ("PSigma", false),
            "term_×__1" => ("Sigma", true),
            "term_×'__1" => ("PSigma", true),
            "term_<|_" | "term_$__" => return Some(Ok(Some(self.pipe_left_macro(stx)))),
            _ => return None,
        };
        let sc = self.fresh_macro_scope();
        if bracketed {
            // xs:bracketedExplicitBinders " × " b
            let (binders, body) = (stx.arg(0), stx.arg(2));
            return Some(Ok(Some(self.bracketed_binders(sc, combinator, &[binders], body))));
        }
        // "∃" xs:explicitBinders ", " b
        let (binders, body) = (stx.arg(1).arg(0), stx.arg(3));
        Some(self.expand_explicit_binders(sc, combinator, &binders, body).map(Some))
    }

    /// `expandExplicitBinders`: `binders` is what is inside the `explicitBinders`.
    pub(super) fn expand_explicit_binders(&mut self, sc: u64, combinator: &str, binders: &Syntax, body: Syntax) -> R<Syntax> {
        let names = &self.m.st_ref().names;
        let kind_of = |s: &Syntax| names.display(s.kind()).to_string();
        if kind_of(binders) == "Lean.unbracketedExplicitBinders" {
            let idents: Vec<Syntax> = binders.arg(0).args().to_vec();
            let ty = (!binders.arg(1).args().is_empty()).then(|| binders.arg(1).arg(1));
            return Ok(self.explicit_binders(sc, combinator, &idents, ty.as_ref(), body));
        }
        let all: Vec<Syntax> = binders.args().to_vec();
        if all.iter().all(|b| kind_of(b) == "Lean.bracketedExplicitBinders") {
            return Ok(self.bracketed_binders(sc, combinator, &all, body));
        }
        crate::meta::err("unexpected explicit binder")
    }

    /// `f args* <| a` and `f args* $ a` (`Init/Notation.lean`): `f args* a`, and `f a` for an `f` that is no
    /// application; without `a` (missing in the source), the function alone.
    fn pipe_left_macro(&mut self, stx: &Syntax) -> Syntax {
        self.fresh_macro_scope();
        let args = stx.args();
        let (f, a) = (args[0].clone(), args[args.len() - 1].clone());
        if matches!(&*a.0, Node::Missing) {
            return f;
        }
        if f.kind() == self.k.app {
            let mut all: Vec<Syntax> = f.arg(1).args().to_vec();
            all.push(a);
            return self.core_macro_app(f.arg(0), all);
        }
        self.core_macro_app(f, vec![a])
    }

    /// `expandExplicitBindersAux`: `combinator fun x : type => …` for each identifier, the last innermost.
    fn explicit_binders(&mut self, sc: u64, combinator: &str, idents: &[Syntax], ty: Option<&Syntax>, body: Syntax) -> Syntax {
        let mut acc = body;
        for ident in idents.iter().rev() {
            // A `binderIdent`: an identifier or a hole.
            let ident = ident.arg(0);
            let binder = if ident.ident_name().is_some() { ident } else { self.ds_hole() };
            let ty = match ty {
                Some(ty) => self.stx(r#"(null (Lean.Parser.Term.typeSpec ":" $t))"#, &[("t", One(ty.clone()))]),
                None => Syntax::node(self.k.null, Vec::new()),
            };
            let fun = self.stx(
                r#"(Lean.Parser.Term.fun "fun" (Lean.Parser.Term.basicFun (null $x) $ty "=>" $b))"#,
                &[("x", One(binder)), ("ty", One(ty)), ("b", One(acc))],
            );
            let combinator = self.core_macro_global(sc, combinator);
            acc = self.core_macro_app(combinator, vec![fun]);
        }
        acc
    }

    /// `expandBracketedBindersAux`: each `(xs : type)` group, the last innermost.
    fn bracketed_binders(&mut self, sc: u64, combinator: &str, binders: &[Syntax], body: Syntax) -> Syntax {
        let mut acc = body;
        for binder in binders.iter().rev() {
            // "(" binderIdent+ " : " type ")"
            let idents: Vec<Syntax> = binder.arg(1).args().to_vec();
            let ty = binder.arg(3);
            acc = self.explicit_binders(sc, combinator, &idents, Some(&ty), acc);
        }
        acc
    }
}
