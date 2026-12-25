//! Mathlib's term notations whose macros and elaborators are code: `∑` and `∏` (`Algebra/BigOperators`), the binders
//! of `notation3` (`Util/Notation3.lean`), set builders, `⊆` and `∪` for orders (`Tactic/SetNotationForOrder.lean`),
//! `=ᶠ[l]`, matrices, `fbinop%` (`Tactic/FBinop.lean`) and `(↑)` (`Tactic/Coe.lean`).
use super::app::Arg;
use super::lean_meta::unsupported;
use super::notation::replace_ident;
use super::stx_tmpl::Bind;
use super::{Elab, Postpone};
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{Ex, R, Transparency as T, err};
use crate::name::Name;
use crate::syntax::{Node, Syntax};

/// A "functor" of `fbinop%`: a constant and its arguments before the type (`SRec`).
#[derive(Clone)]
struct Functor {
    name: Name,
    args: Vec<Expr>,
}

/// `FBinopElab.Tree`.
enum FTree {
    Leaf(Syntax, Vec<super::info_tree::Tree>, Expr),
    Op(Syntax, Expr, Box<FTree>, Box<FTree>),
    Macro(Syntax, Syntax, Box<FTree>),
}

/// `t` with the identifiers `x` and `y` replaced (`replaceM`).
fn replace_two(t: &Syntax, x: (Option<Name>, &Syntax), y: (Option<Name>, &Syntax)) -> Syntax {
    if t.ident_name().is_some() {
        return if t.ident_name() == x.0 {
            x.1.clone()
        } else if t.ident_name() == y.0 {
            y.1.clone()
        } else {
            t.clone()
        };
    }
    match &*t.0 {
        Node::Node(k, args) => Syntax::with_info(Node::Node(*k, args.iter().map(|a| replace_two(a, x, y)).collect()), t.1),
        _ => t.clone(),
    }
}

/// The elements of a separated list.
fn separated(args: &[Syntax]) -> Vec<Syntax> {
    args.iter().step_by(2).cloned().collect()
}

impl<C: Core> Elab<C> {
    pub(super) fn kind_name(&self, stx: &Syntax) -> String {
        match &*stx.0 {
            Node::Node(k, _) => self.m.st_ref().names.display(*k).to_string(),
            _ => String::new(),
        }
    }

    /// `(e)` of a quotation.
    pub(super) fn paren_stx(&mut self, e: Syntax) -> Syntax {
        let lp = self.hygienic_lparen();
        self.stx("(Lean.Parser.Term.paren $lp $e \")\")", &[("lp", Bind::One(lp)), ("e", Bind::One(e))])
    }

    /// `fun x : ty ↦ body`.
    fn fun_stx(&mut self, x: Syntax, ty: Option<Syntax>, body: Syntax) -> Syntax {
        let ty = ty.map(|t| self.stx("(Lean.Parser.Term.typeSpec \":\" $t)", &[("t", Bind::One(t))]));
        self.stx(
            "(Lean.Parser.Term.fun \"fun\" (Lean.Parser.Term.basicFun (null $x) (null $ty*) \"↦\" $body))",
            &[("x", Bind::One(x)), ("ty", Bind::Many(ty.into_iter().collect())), ("body", Bind::One(body))],
        )
    }

    pub(super) fn app_stx(&mut self, f: Syntax, args: Vec<Syntax>) -> Syntax {
        self.stx("(Lean.Parser.Term.app $f (null $args*))", &[("f", Bind::One(f)), ("args", Bind::Many(args))])
    }

    /// The expansion of `stx` by the macro `decl` of Mathlib, one whose definition is code: `None` when Shomei does
    /// not know it, `Some(Ok(None))` when it does not take the syntax.
    pub(super) fn mathlib_term_macro(&mut self, decl: Name, stx: &Syntax) -> Option<R<Option<Syntax>>> {
        let shown = self.m.st_ref().names.display(decl).to_string();
        if !shown.contains("_aux_Mathlib_") && shown != "PiNotation.replacePiNotation" {
            return None;
        }
        Some(match self.kind_name(stx).as_str() {
            "Lean.Parser.Term.structInst" if shown.contains("Mathlib_Tactic_Spread") => Ok(self.expand_spread(stx)),
            "BigOperators.bigsum" => self.big_operator(stx, "Finset.sum", "0"),
            "BigOperators.bigprod" => self.big_operator(stx, "Finset.prod", "1"),
            "Mathlib.Notation3.termExpand_binders%(_=>_)_,_" => self.expand_binders(stx),
            "Mathlib.Notation3.expandFoldl" => Ok(Some(expand_fold(stx, true))),
            "Mathlib.Notation3.expandFoldr" => Ok(Some(expand_fold(stx, false))),
            "PiNotation.piNotation" => {
                let kind = self.m.n("Lean.Parser.Term.forall");
                Ok(Some(Syntax::with_info(Node::Node(kind, stx.args().to_vec()), stx.1)))
            }
            "Mathlib.Notation.term∃!_,_" => self.exists_unique(stx).map(Some),
            "IntermediateField.term_⟮_,,⟯" => Ok(Some(self.field_adjoin(stx))),
            "Matrix.matrixNotation" | "Matrix.matrixNotationRx0" | "Matrix.matrixNotation0xC" => self.matrix_notation(stx),
            _ => return None,
        })
    }

    /// `∃! x, b`: of one binder only.
    fn exists_unique(&mut self, stx: &Syntax) -> R<Syntax> {
        let sc = self.fresh_macro_scope();
        let binders = stx.arg(1).arg(0);
        let single = if self.kind_name(&binders) == "Lean.unbracketedExplicitBinders" {
            binders.arg(0).nargs() == 1
        } else {
            binders.nargs() == 1 && binders.arg(0).arg(1).nargs() == 1
        };
        if !single {
            return err("The `ExistsUnique` notation should not be used with more than one binder.");
        }
        self.expand_explicit_binders(sc, "ExistsUnique", &binders, stx.arg(3))
    }

    /// `K⟮x₁, …, xₙ⟯` (`Mathlib/FieldTheory/IntermediateField/Adjoin/Defs.lean`).
    fn field_adjoin(&mut self, stx: &Syntax) -> Syntax {
        let sc = self.fresh_macro_scope();
        let xs: Vec<Syntax> = stx.arg(2).args().iter().step_by(2).cloned().collect();
        let set = match xs.split_last() {
            None => self.core_macro_global(sc, "EmptyCollection.emptyCollection"),
            Some((last, init)) => {
                let single = self.core_macro_global(sc, "Singleton.singleton");
                let mut set = self.core_macro_app(single, vec![last.clone()]);
                for x in init.iter().rev() {
                    let insert = self.core_macro_global(sc, "Insert.insert");
                    set = self.core_macro_app(insert, vec![x.clone(), set]);
                }
                set
            }
        };
        let adjoin = self.core_macro_global(sc, "IntermediateField.adjoin");
        self.core_macro_app(adjoin, vec![stx.arg(0), set])
    }

    /// Mathlib's rule for structure instances (`Mathlib/Tactic/Spread.lean`): the fields `__ := e` of an instance
    /// whose fields are all of the form `name := e` become sources, each bound by `let_impl_detail`.
    fn expand_spread(&mut self, stx: &Syntax) -> Option<Syntax> {
        let underscores = self.m.n("__");
        let list = stx.arg(2).arg(0);
        if !stx.arg(3).arg(0).is_missing() && stx.arg(3).arg(0).nargs() > 0 {
            return None;
        }
        let (mut spreads, mut fields) = (Vec::new(), Vec::new());
        for field in list.args().iter().step_by(2) {
            // `structInstField| $name:ident := $arg`.
            let (lval, rest) = (field.arg(0), field.arg(1));
            let def = rest.arg(2);
            let plain = lval.arg(0).is_ident()
                && lval.arg(1).nargs() == 0
                && rest.arg(0).nargs() == 0
                && rest.arg(1).nargs() == 0
                && self.kind_name(&def) == "Lean.Parser.Term.structInstFieldDef"
                && def.arg(1).nargs() == 0;
            if !plain {
                return None;
            }
            let name = lval.arg(0).ident_name().expect("an identifier");
            if self.m.st_ref().names.erase_macro_scopes(name) == underscores {
                spreads.push(def.arg(2));
            } else {
                fields.push(field.clone());
            }
        }
        if spreads.is_empty() {
            return None;
        }
        let comma = || Syntax::atom(",");
        let separated = |xs: Vec<Syntax>| xs.into_iter().enumerate().flat_map(|(i, x)| (i > 0).then(comma).into_iter().chain([x])).collect::<Vec<_>>();
        let scope = self.fresh_macro_scope();
        let base = self.m.n("__spread");
        let ids: Vec<Name> = (0..spreads.len())
            .map(|i| {
                let n = self.m.st().names.num(base, i as u64);
                self.add_scope(n, scope)
            })
            .collect();
        let mut sources: Vec<Syntax> = stx.arg(1).arg(0).args().iter().step_by(2).cloned().collect();
        sources.extend(ids.iter().map(|&n| Syntax::ident(n)));
        let binds = [("sources", Bind::Many(separated(sources))), ("fields", Bind::Many(separated(fields))), ("ty", Bind::One(stx.arg(4)))];
        let mut body = self.stx(
            r#"(Lean.Parser.Term.structInst "{" (null (null $sources*) "with") (Lean.Parser.Term.structInstFields (null $fields*)) (Lean.Parser.Term.optEllipsis (null)) $ty "}")"#,
            &binds,
        );
        for (id, val) in ids.into_iter().zip(spreads).rev() {
            let binds = [("id", Bind::One(Syntax::ident(id))), ("val", Bind::One(val)), ("body", Bind::One(body))];
            body = self.stx(r#"(letImplDetailStx "let_impl_detail " $id " := " $val "; " $body)"#, &binds);
        }
        Some(body)
    }

    /// `let_impl_detail x := v; b`: a `let` whose variable is a local instance if it is one, and an implementation
    /// detail in `b`.
    fn elab_let_impl_detail(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let (id, val, body) = (stx.arg(1), stx.arg(3), stx.arg(5));
        let val = self.elab(&val, None)?;
        let ty = self.m.infer(val)?;
        let lctx = self.m.lctx();
        let r = (|| {
            // Bound as any other local first (`kind := .default`), or its name, `__spread`, would leave it out of the
            // local instances.
            let x = self.m.push_local(id.ident_name().expect("an identifier"), ty, Some(val), BI::Default, false);
            self.add_local_var_info(&id, x);
            let xid = self.m.fvar_id(x);
            self.m.set_local_kind(xid, crate::meta::LocalKind::ImplDetail);
            let b = self.elab_ensuring(&body, expected)?;
            let b = self.m.instantiate_mvars(b);
            self.m.mk_let_fvars(&[xid], b, false)
        })();
        self.m.set_lctx(lctx);
        r
    }

    /// `processBigOpBinder`: the pattern and the finset of a binder.  Its quotations are not hygienic.
    fn big_op_binder(&mut self, binder: &Syntax) -> R<Option<(Syntax, Syntax)>> {
        let x = binder.arg(0);
        let pred = binder.arg(1).arg(0);
        if pred.is_missing() {
            if self.kind_name(&x) == "Lean.Parser.Term.paren" {
                let eq = x.arg(1);
                let sum = eq.arg(0);
                if self.kind_name(&eq) == "term_=_" && self.kind_name(&sum) == "term_+_" {
                    let binds = [("a", Bind::One(sum.arg(0))), ("b", Bind::One(sum.arg(2))), ("n", Bind::One(eq.arg(2)))];
                    let pat = self.stx("(Lean.Parser.Term.anonymousCtor \"⟨\" (null $a \",\" $b) \"⟩\")", &binds);
                    let set = self.stx("(Lean.Parser.Term.app `Finset.Nat.antidiagonal (null $n))", &binds);
                    return Ok(Some((pat, set)));
                }
            }
            return Ok(Some((x, self.stx("`Finset.univ", &[]))));
        }
        let n = pred.arg(1);
        let (kind, lp) = (self.kind_name(&pred), self.hygienic_lparen());
        let binds = [("n", Bind::One(n)), ("lp", Bind::One(lp))];
        let template = match kind.as_str() {
            "group" => "(Lean.Parser.Term.typeAscription $lp `Finset.univ \":\" (null (Lean.Parser.Term.app `Finset (null $n))) \")\")",
            "Lean.binderPred∈_" => "(finsetStx \"finset%\" $n)",
            "Lean.binderPred∉_" => "(finsetStx \"finset%\" (term_ᶜ $n \"ᶜ\"))",
            "Lean.binderPred≠_" => "(Lean.Parser.Term.app `Finset.univ.erase (null $n))",
            "Lean.binderPred<_" => "(Lean.Parser.Term.app `Finset.Iio (null $n))",
            "Lean.binderPred≤_" => "(Lean.Parser.Term.app `Finset.Iic (null $n))",
            "Lean.binderPred>_" => "(Lean.Parser.Term.app `Finset.Ioi (null $n))",
            "Lean.binderPred≥_" => "(Lean.Parser.Term.app `Finset.Ici (null $n))",
            _ => return Ok(None),
        };
        Ok(Some((x, self.stx(template, &binds))))
    }

    /// The macros of `∑` and `∏`.
    fn big_operator(&mut self, stx: &Syntax, op: &str, unit: &str) -> R<Option<Syntax>> {
        let binders = stx.arg(1).arg(0);
        let binders: Vec<Syntax> = if self.kind_name(&binders) == "BigOperators.bigOpBinderCollection" {
            binders.arg(0).args().iter().map(|b| b.arg(1)).collect()
        } else {
            vec![binders]
        };
        let (mut pats, mut sets) = (Vec::new(), Vec::new());
        for b in &binders {
            let Some((x, s)) = self.big_op_binder(b)? else { return Ok(None) };
            pats.push(x);
            sets.push(s);
        }
        let x = if pats.len() == 1 {
            pats.pop().unwrap()
        } else {
            let mut items = Vec::new();
            for p in pats {
                if !items.is_empty() {
                    items.push(Syntax::atom(","));
                }
                items.push(p);
            }
            self.stx("(Lean.Parser.Term.anonymousCtor \"⟨\" (null $xs*) \"⟩\")", &[("xs", Bind::Many(items))])
        };
        let mut set = sets.pop().unwrap();
        while let Some(s) = sets.pop() {
            let f = self.quoted_global("SProd.sprod");
            set = self.app_stx(f, vec![s, set]);
        }
        let v = stx.arg(4);
        let with = stx.arg(2).arg(0);
        let f = self.quoted_global(op);
        if with.is_missing() {
            let body = self.fun_stx(x, None, v);
            let body = self.paren_stx(body);
            return Ok(Some(self.app_stx(f, vec![set, body])));
        }
        let p = with.arg(2);
        let h = with.arg(1).arg(0);
        if h.is_missing() {
            let filter = self.quoted_global("Finset.filter");
            let p = self.fun_stx(x.clone(), None, p);
            let p = self.paren_stx(p);
            let filtered = self.app_stx(filter, vec![p, set]);
            let filtered = self.paren_stx(filtered);
            let body = self.fun_stx(x, None, v);
            let body = self.paren_stx(body);
            return Ok(Some(self.app_stx(f, vec![filtered, body])));
        }
        let unit = Syntax::node(self.m.st().names.of("num"), vec![Syntax::atom(unit)]);
        let ite = self.stx(
            "(termDepIfThenElse \"if\" $h \":\" $p \"then\" $v \"else\" $u)",
            &[("h", Bind::One(h)), ("p", Bind::One(p)), ("v", Bind::One(v)), ("u", Bind::One(unit))],
        );
        let body = self.fun_stx(x, None, ite);
        Ok(Some(self.app_stx(f, vec![set, body])))
    }

    /// `expand_binders% (x => term) binders, res`.
    fn expand_binders(&mut self, stx: &Syntax) -> R<Option<Syntax>> {
        let (x, term, res) = (stx.arg(2), stx.arg(4), stx.arg(8));
        let binders = stx.arg(6).arg(0);
        let binders: Vec<Syntax> = if self.kind_name(&binders) == "Batteries.ExtendedBinder.extBinderCollection" {
            binders.arg(0).args().iter().map(|b| b.arg(1)).collect()
        } else {
            vec![binders]
        };
        // From the last binder to the first, what the macro's own recursion does.
        let mut out = res;
        for b in binders.iter().rev() {
            let (y, pred) = (b.arg(0).arg(0), b.arg(1).arg(0));
            let f = if pred.is_missing() || self.kind_name(&pred) == "group" {
                let ty = if pred.is_missing() { self.stx("(Lean.Parser.Term.hole \"_\")", &[]) } else { pred.arg(1) };
                self.fun_stx(y, Some(ty), out)
            } else {
                let y = if y.ident_name().is_some() {
                    y
                } else {
                    let scope = self.fresh_macro_scope();
                    let n = self.m.n("x");
                    Syntax::ident(self.add_scope(n, scope))
                };
                let holds = self.stx("(Lean.termSatisfies_binder_pred%__ \"satisfies_binder_pred%\" $y $p)", &[
                    ("y", Bind::One(y.clone())),
                    ("p", Bind::One(pred)),
                ]);
                let scope = self.fresh_macro_scope();
                let h = self.m.n("h");
                let h = Syntax::ident(self.add_scope(h, scope));
                let inner = self.fun_stx(h, Some(holds), out);
                let inner = replace_ident(&term, x.ident_name(), &inner);
                self.fun_stx(y, None, inner)
            };
            out = replace_ident(&term, x.ident_name(), &f);
        }
        Ok(Some(out))
    }

    /// `!![a, b; c, d]`, `!![;;]` and `!![,,]`.
    fn matrix_notation(&mut self, stx: &Syntax) -> R<Option<Syntax>> {
        let items = stx.arg(1);
        let kind = self.kind_name(stx);
        let mut rows = Vec::new();
        let (m, n) = match kind.as_str() {
            "Matrix.matrixNotation" => {
                let all = separated(items.args());
                let n = all.first().map_or(0, |r| r.nargs().div_ceil(2));
                for row in &all {
                    let size = row.nargs().div_ceil(2);
                    if size != n {
                        return Err(Ex::error(format!(
                            "Rows must be of equal length; this row has {size} items, the previous rows have {n}"
                        )));
                    }
                    let mut items = row.args().to_vec();
                    if items.len().is_multiple_of(2) {
                        items.pop();
                    }
                    rows.push(self.stx("(Matrix.vecNotation \"![\" (null $xs*) \"]\")", &[("xs", Bind::Many(items))]));
                }
                (all.len(), n)
            }
            "Matrix.matrixNotationRx0" => {
                for _ in 0..items.nargs() {
                    rows.push(self.stx("(Matrix.vecNotation \"![\" (null) \"]\")", &[]));
                }
                (items.nargs(), 0)
            }
            _ => (0, items.nargs()),
        };
        let num = self.m.st().names.of("num");
        let size = |k: usize| Syntax::node(num, vec![Syntax::atom(&k.to_string())]);
        let mut fins = Vec::new();
        for k in [m, n] {
            let f = self.quoted_global("Fin");
            let e = self.app_stx(f, vec![size(k)]);
            fins.push(self.paren_stx(e));
        }
        let mut items = Vec::new();
        for r in rows {
            if !items.is_empty() {
                items.push(Syntax::atom(","));
            }
            items.push(r);
        }
        let of = self.quoted_global("Matrix.of");
        let fin_n = fins.pop().unwrap();
        let fin_m = fins.pop().unwrap();
        Ok(Some(self.stx(
            "(Lean.Parser.Term.app (Lean.Parser.Term.explicit \"@\" $of) (null $m $n (Lean.Parser.Term.hole \"_\") \
             (Matrix.vecNotation \"![\" (null $rows*) \"]\")))",
            &[("of", Bind::One(of)), ("m", Bind::One(fin_m)), ("n", Bind::One(fin_n)), ("rows", Bind::Many(items))],
        )))
    }

    // The elaborators.

    /// A term of a kind whose elaborator is code in Mathlib.
    pub(super) fn mathlib_term(&mut self, kind: &str, stx: &Syntax, expected: Option<Expr>) -> Option<R<Expr>> {
        const SETS: &str = "Mathlib.Meta.SetNotationForOrder.";
        if let Some(kind) = kind.strip_prefix(SETS) {
            let (rel, order, order_class, set, set_class) = match kind {
                "subsetStx'" => (true, "LE.le", "LE", "Subset", "HasSubset"),
                "ssubsetStx'" => (true, "LT.lt", "LT", "SSubset", "HasSSubset"),
                "supsetStx'" => (true, "GE.ge", "LE", "Superset", "HasSubset"),
                "ssupsetStx'" => (true, "GT.gt", "LT", "SSuperset", "HasSSubset"),
                "unionStx'" => (false, "Max.max", "Max", "Union.union", "Union"),
                "interStx'" => (false, "Min.min", "Min", "Inter.inter", "Inter"),
                _ => return None,
            };
            return Some(self.set_or_order_notation(stx, expected, rel, (order, order_class), (set, set_class)));
        }
        Some(match kind {
            "letImplDetailStx" => self.elab_let_impl_detail(stx, expected),
            // `Π x, β x` is read as `∀ x, β x` (`Mathlib/Util/Delaborators.lean`).
            "PiNotation.piNotation" => {
                let kind = self.m.n("Lean.Parser.Term.forall");
                let forall = Syntax::with_info(Node::Node(kind, stx.args().to_vec()), stx.1);
                self.elab(&forall, expected)
            }
            "finsetStx" => self.elab_finset_of(stx, expected),
            "Mathlib.Meta.setBuilder" => self.elab_set_builder(stx, expected),
            "Filter.eventuallyEqStx" => self.elab_eventually(stx, expected, "Filter.EventuallyEqSet", "Filter.EventuallyEq"),
            "Filter.eventuallyLEStx" => self.elab_eventually(stx, expected, "Filter.EventuallySubset", "Filter.EventuallyLE"),
            "Mathlib.Tactic.TermCongr.termCongr" => self.elab_term_congr(stx, expected),
            "Mathlib.Tactic.TermCongr.cHoleExpand" => self.elab_congr_hole(stx, expected),
            "Mathlib.Tactic.GCongr.gcongrHoleExpand" => self.elab_gcongr_hole(stx, expected),
            "FBinopElab.prodSyntax" => self.elab_fbinop(stx, expected),
            "Lean.Elab.Term.CoeImpl.term(↑)" => self.elab_bare_coe(expected, "↑"),
            "Lean.Elab.Term.CoeImpl.term(⇑)" => self.elab_bare_coe(expected, "⇑"),
            "Lean.Elab.Term.CoeImpl.term(↥)" => self.elab_bare_coe(expected, "↥"),
            _ => return None,
        })
    }

    /// Whether the head of `e` is a metavariable.
    fn mvar_headed(&mut self, e: Expr) -> bool {
        let e = self.m.instantiate_mvars(e);
        matches!(self.m.st_ref().get(self.m.st_ref().app_fn(e)), E::MVar(_))
    }

    fn is_app_of(&mut self, e: Expr, name: &str, arity: usize) -> bool {
        let st = self.m.st_ref();
        let (f, args) = st.app_args(e);
        args.len() == arity && matches!(st.get(f), E::Const(n, _) if st.names.display(n) == name)
    }

    /// `finset% t`.
    fn elab_finset_of(&mut self, stx: &Syntax, _expected: Option<Expr>) -> R<Expr> {
        let u = self.m.new_lmvar();
        let u1 = self.m.st().lv.succ(u);
        let sort = self.m.st().sort(u1);
        let ty = self.m.new_mvar(sort, crate::meta::MKind::Natural);
        let finset = self.m.n("Finset");
        let finset = self.m.st().cnst(finset, &[u]);
        let expected = self.m.st().app(finset, ty);
        let x = self.elab(&stx.arg(1), Some(expected))?;
        let xty = self.m.infer(x)?;
        let xty = self.m.whnf_r(xty)?;
        if self.is_app_of(xty, "Set", 1) {
            let f = self.m.n("Set.toFinset");
            let f = self.m.st().cnst(f, &[u]);
            return self.elab_app_args(f, Vec::new(), vec![Arg::Expr(x)], None, false, false, true);
        }
        Ok(x)
    }

    /// `knownToBeFinsetNotSet`: `None` for a set.
    fn known_finset(&mut self, expected: Option<Expr>) -> Option<bool> {
        let Some(e) = expected else { return Some(false) };
        // The type as given: Mathlib's code does not look through assigned metavariables here.
        let e = self.cleanup_annotations(e);
        if self.is_app_of(e, "Finset", 1) {
            Some(true)
        } else if self.is_app_of(e, "Set", 1) {
            None
        } else {
            Some(false)
        }
    }

    /// Whether `s` elaborates, on its own, to a finset; nothing of the attempt stays unless it does.
    fn elaborates_to_finset(&mut self, s: &Syntax) -> R<bool> {
        let saved = self.save_elab();
        let r = (|| {
            let e = self.elab(s, None)?;
            let ty = self.m.infer(e)?;
            let ty = self.m.whnf_r(ty)?;
            Ok(self.is_app_of(ty, "Finset", 1))
        })();
        match r {
            Ok(true) => Ok(true),
            Ok(false) => {
                self.restore_elab(&saved);
                Ok(false)
            }
            Err(ex) => {
                let ex: Ex = ex;
                ex.into_caught().map_err(crate::meta::Runtime::raise)?;
                self.restore_elab(&saved);
                Ok(false)
            }
        }
    }

    fn is_visible(&mut self, name: &str) -> bool {
        let n = self.m.n(name);
        self.m.find(n).is_some()
    }

    /// `{x | p}`, `{x : t | p}` and `{x ∈ s | p}`: a finset where the elaborators for finsets are imported and take
    /// it, else a set.
    fn elab_set_builder(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let (binder, p) = (stx.arg(1), stx.arg(3));
        let (x, pred) = (binder.arg(0).arg(0), binder.arg(1).arg(0));
        if x.ident_name().is_none() {
            return Err(unsupported("a set builder whose variable is not an identifier"));
        }
        let kind = if pred.is_missing() { String::new() } else { self.kind_name(&pred) };
        // The finset of the values, by the binder, when the notation is one for finsets.
        let module = match kind.as_str() {
            "Lean.binderPred∈_" => "Finset.filter",
            "" | "group" | "Lean.binderPred∉_" | "Lean.binderPred≠_" => "Finset.univ",
            "Lean.binderPred≤_" | "Lean.binderPred≥_" | "Lean.binderPred<_" | "Lean.binderPred>_" => "Finset.Iic",
            _ => "",
        };
        if !module.is_empty() && self.is_visible(module) {
            let takes = match self.known_finset(expected) {
                None => false,
                Some(true) => true,
                Some(false) => matches!(kind.as_str(), "Lean.binderPred∈_" | "Lean.binderPred∉_") && self.elaborates_to_finset(&pred.arg(1))?,
            };
            if takes {
                let interval = |me: &mut Self, name: &str| {
                    let f = me.quoted_global(name);
                    let e = me.app_stx(f, vec![pred.arg(1)]);
                    me.paren_stx(e)
                };
                let set = match kind.as_str() {
                    "Lean.binderPred∈_" => pred.arg(1),
                    "Lean.binderPred∉_" => self.stx("(term_ᶜ $s \"ᶜ\")", &[("s", Bind::One(pred.arg(1)))]),
                    "Lean.binderPred≠_" => {
                        let s = interval(self, "Singleton.singleton");
                        self.stx("(term_ᶜ $s \"ᶜ\")", &[("s", Bind::One(s))])
                    }
                    "Lean.binderPred≤_" => interval(self, "Finset.Iic"),
                    "Lean.binderPred≥_" => interval(self, "Finset.Ici"),
                    "Lean.binderPred<_" => interval(self, "Finset.Iio"),
                    "Lean.binderPred>_" => interval(self, "Finset.Ioi"),
                    _ => self.quoted_global("Finset.univ"),
                };
                let ty = (kind == "group").then(|| pred.arg(1));
                let f = self.fun_stx(x, ty, p);
                let f = self.paren_stx(f);
                let filter = self.quoted_global("Finset.filter");
                let e = self.app_stx(filter, vec![f, set]);
                return self.elab(&e, expected);
            }
        }
        let (ty, body) = match kind.as_str() {
            "" => (None, p),
            "group" => (Some(pred.arg(1)), p),
            _ => {
                let binds = [("x", Bind::One(x.clone())), ("b", Bind::One(pred)), ("p", Bind::One(p))];
                (None, self.stx("(term_∧_ (Lean.termSatisfies_binder_pred%__ \"satisfies_binder_pred%\" $x $b) \"∧\" $p)", &binds))
            }
        };
        let f = self.fun_stx(x, ty, body);
        let of = self.quoted_global("Set.ofPred");
        let e = self.app_stx(of, vec![f]);
        self.elab(&e, expected)
    }

    /// `elabBinSetNotation`: `a ⊆ b` and its like, an order's operation for a type tagged so.
    fn set_or_order_notation(&mut self, stx: &Syntax, expected: Option<Expr>, rel: bool, order: (&str, &str), set: (&str, &str)) -> R<Expr> {
        let aux = if rel { "SubsetElabAux" } else { "UnionInterElabAux" };
        let aux = self.quoted_global(&format!("Mathlib.Meta.SetNotationForOrder.{aux}"));
        let app = self.app_stx(aux, vec![stx.arg(0), stx.arg(2)]);
        let e = self.elab_app_stx(&app, expected)?;
        let (f, args) = {
            let (f, args) = self.m.st_ref().app_args(e);
            (f, args.to_vec())
        };
        let (&[ty, x, y], E::Const(_, us)) = (args.as_slice(), self.m.st_ref().get(f)) else {
            return err("unexpected result when elaborating a set notation");
        };
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        if self.mvar_headed(ty) {
            self.try_postpone()?;
            self.synthesize_using_defaults()?;
        }
        let uses = self.m.n("UsesSetNotationForOrder");
        let ty = self.m.instantiate_mvars(ty);
        let uses = self.m.st().cnst(uses, &us);
        let uses = self.m.st().app(uses, ty);
        let tagged = match self.m.synth_instance(uses) {
            Ok(i) => i.is_some(),
            Err(ex) if ex.is_stuck() => false,
            Err(ex) => return Err(ex),
        };
        let (op, class) = if tagged { order } else { set };
        let (op, class) = (self.m.n(op), self.m.n(class));
        let class = self.m.st().cnst(class, &us);
        let class = self.m.st().app(class, ty);
        let inst = self.mk_inst_mvar(class)?;
        let op = self.m.st().cnst(op, &us);
        Ok(self.m.st().apps(op, &[ty, inst, x, y]))
    }

    /// `elabEventuallyRelSides` and the relation for sets or functions.
    fn elab_eventually(&mut self, stx: &Syntax, expected: Option<Expr>, sets: &str, functions: &str) -> R<Expr> {
        let (x, l, y) = (stx.arg(0), stx.arg(2), stx.arg(4));
        let (mut ty, x) = self.elab_eventually_side(&x)?;
        let mut y = y;
        if self.mvar_headed(ty) {
            (ty, y) = self.elab_eventually_side(&y)?;
        }
        let rel = if self.is_app_of(ty, "Set", 1) { sets } else { functions };
        let rel = self.quoted_global(rel);
        let e = self.app_stx(rel, vec![l, x, y]);
        self.elab(&e, expected)
    }

    fn elab_eventually_side(&mut self, e: &Syntax) -> R<(Expr, Syntax)> {
        let e = self.elab(e, None)?;
        let ty = self.m.infer(e)?;
        let ty = self.m.instantiate_mvars(ty);
        let ty = self.m.whnf_r(ty)?;
        Ok((ty, self.expr_to_syntax(e)?))
    }

    /// `(↑)`, `(⇑)` and `(↥)` (`elabPartiallyAppliedCoe`).
    fn elab_bare_coe(&mut self, expected: Option<Expr>, sym: &str) -> R<Expr> {
        let Some(expected) = expected else {
            self.try_postpone()?;
            return err("expected type must be known");
        };
        let expected = self.m.instantiate_mvars(expected);
        let E::Pi(_, _, a, b) = self.m.st_ref().get(expected) else {
            self.try_postpone()?;
            return Err(Ex::error(format!("({sym}) must have a function type")));
        };
        if self.m.st_ref().has_loose_bvar(b, 0) {
            self.try_postpone()?;
            return Err(Ex::error(format!("({sym}) must have a non-dependent function type")));
        }
        if self.m.st().has_mvar(a) {
            self.try_postpone()?;
        }
        let saved = self.m.lctx();
        let name = self.m.n("x");
        let x = self.m.push_local(name, a, None, BI::Default, false);
        let r = (|| {
            let body = match sym {
                "↑" => {
                    if self.m.st().has_mvar(b) {
                        self.try_postpone()?;
                    }
                    self.coerce(x, b)?
                }
                "⇑" => self.coerce_to_function(x)?,
                _ => self.coerce_to_sort(x)?,
            };
            let Some(body) = body else { return err("cannot coerce") };
            let body = if sym == "↑" { body } else { self.ensure_has_type(Some(b), body)? };
            self.m.mk_lambda(&[x], body)
        })();
        self.m.set_lctx(saved);
        let f = r?;
        Ok(super::instances::eta_expanded_strict(self.m.st_ref(), f).unwrap_or(f))
    }

    // `fbinop%`.

    fn elab_fbinop(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let tree = self.ftree(stx)?;
        self.synthesize(Postpone::Yes)?;
        // `analyze`.
        let mut max = match expected {
            Some(e) => {
                let e = self.m.instantiate_mvars(e);
                self.extract_functor(e)?.map(|(s, _)| s)
            }
            None => None,
        };
        let mut uncomparable = false;
        self.fanalyze(&tree, &mut max, &mut uncomparable)?;
        let tree = match max {
            Some(max) if !uncomparable => self.fcoerce(tree, &max)?,
            _ => tree,
        };
        let e = self.ftree_to_expr(tree)?;
        self.ensure_has_type(expected, e)
    }

    fn ftree(&mut self, s: &Syntax) -> R<FTree> {
        match self.kind_name(s).as_str() {
            "FBinopElab.prodSyntax" => {
                let f = self.resolve_op(&s.arg(1))?;
                let l = self.ftree(&s.arg(2))?;
                let r = self.ftree(&s.arg(3))?;
                return Ok(FTree::Op(s.clone(), f, Box::new(l), Box::new(r)));
            }
            "Lean.Parser.Term.paren" => {
                let info = self.hygiene_info_of(&s.arg(0));
                if self.has_cdot(&s.arg(1), info) {
                    return self.fleaf(s);
                }
                return self.ftree(&s.arg(1));
            }
            _ => {}
        }
        self.with_ref(s, |me| match me.lean_meta_expand_macro(s) {
            Some(Ok(x)) => {
                let nested = me.with_macro_stack_entry(s, &x, |me| me.ftree(&x))?;
                Ok(FTree::Macro(s.clone(), x, Box::new(nested)))
            }
            Some(Err(e)) => Err(e),
            None => me.fleaf(s),
        })
    }

    fn fleaf(&mut self, s: &Syntax) -> R<FTree> {
        let e = self.elab(s, None)?;
        Ok(FTree::Leaf(s.clone(), self.take_info_trees(), e))
    }

    /// `extractS`.
    fn extract_functor(&mut self, mut e: Expr) -> R<Option<(Functor, Expr)>> {
        loop {
            e = match self.m.st_ref().get(e) {
                E::Let(_, _, v, b, _) => self.m.st().instantiate1(b, v),
                E::MData(_, b) => b,
                E::App(..) => break,
                _ => return Ok(None),
            };
        }
        let (f, mut args) = {
            let (f, args) = self.m.st_ref().app_args(e);
            (f, args.to_vec())
        };
        let E::Const(name, _) = self.m.st_ref().get(f) else { return Ok(None) };
        // The kinds of the parameters (`getFunInfoNArgs`).
        let mut insts = Vec::new();
        let mut fty = self.m.infer(f)?;
        for &a in &args {
            fty = self.with_transparency(T::Default, |me| me.m.whnf(fty))?;
            let E::Pi(_, bi, _, b) = self.m.st_ref().get(fty) else { break };
            insts.push(bi == BI::Inst);
            fty = self.m.st().instantiate1(b, a);
        }
        while args.len() > 1 && insts.len() == args.len() && insts.last() == Some(&true) {
            args.pop();
            insts.pop();
        }
        let x = args.pop().unwrap();
        if !self.m.is_type(x)? {
            return Ok(None);
        }
        Ok(Some((Functor { name, args }, x)))
    }

    /// `applyS`.
    fn apply_functor(&mut self, s: &Functor, x: Expr) -> R<Option<Expr>> {
        let s = s.clone();
        self.observing(|me| {
            let f = me.const_fresh(s.name);
            let args = s.args.iter().copied().chain([x]).map(Arg::Expr).collect();
            let v = me.elab_app_args(f, Vec::new(), args, None, true, false, true)?;
            me.elab_app_args(v, Vec::new(), Vec::new(), None, false, false, true)
        })
    }

    fn has_functor_coe(&mut self, from: &Functor, to: &Functor, x: Expr) -> R<bool> {
        let Some(from) = self.apply_functor(from, x)? else { return Ok(false) };
        let Some(to) = self.apply_functor(to, x)? else { return Ok(false) };
        self.has_coe(from, to)
    }

    fn fanalyze(&mut self, t: &FTree, max: &mut Option<Functor>, uncomparable: &mut bool) -> R<()> {
        if *uncomparable {
            return Ok(());
        }
        match t {
            FTree::Macro(_, _, t) => self.fanalyze(t, max, uncomparable),
            FTree::Op(_, _, l, r) => {
                self.fanalyze(l, max, uncomparable)?;
                self.fanalyze(r, max, uncomparable)
            }
            FTree::Leaf(_, _, e) => {
                let ty = self.m.infer(*e)?;
                let ty = self.m.instantiate_mvars(ty);
                let Some((s, x)) = self.extract_functor(ty)? else { return Ok(()) };
                let Some(m) = max.clone() else {
                    *max = Some(s);
                    return Ok(());
                };
                let Some(mx) = self.apply_functor(&m, x)? else { return Ok(()) };
                if self.m.new_depth(|me| me.is_def_eq(mx, ty)).unwrap_or(false) || self.has_functor_coe(&s, &m, x)? {
                    return Ok(());
                }
                if self.has_functor_coe(&m, &s, x)? {
                    *max = Some(s);
                } else {
                    *uncomparable = true;
                }
                Ok(())
            }
        }
    }

    /// `applyCoe`.
    fn fcoerce(&mut self, t: FTree, max: &Functor) -> R<FTree> {
        Ok(match t {
            FTree::Op(s, f, l, r) => {
                let l = self.fcoerce(*l, max)?;
                FTree::Op(s, f, Box::new(l), Box::new(self.fcoerce(*r, max)?))
            }
            FTree::Macro(s, x, t) => {
                let t = self.with_ref(&s, |me| me.fcoerce(*t, max))?;
                FTree::Macro(s, x, Box::new(t))
            }
            FTree::Leaf(s, trees, e) => {
                let ty = self.m.infer(e)?;
                let ty = self.m.instantiate_mvars(ty);
                let Some((_, x)) = self.extract_functor(ty)? else {
                    // A hint for the elaboration: the operators are to be homogeneous.
                    let u = self.m.new_lmvar();
                    let sort = self.m.st().sort(u);
                    let t = self.m.new_mvar(sort, crate::meta::MKind::Natural);
                    let x = self.m.new_mvar(t, crate::meta::MKind::Natural);
                    if let Some(mt) = self.apply_functor(max, x)? {
                        self.is_def_eq_guarded(mt, ty);
                    }
                    return Ok(FTree::Leaf(s, trees, e));
                };
                let Some(mt) = self.apply_functor(max, x)? else { return Ok(FTree::Leaf(s, trees, e)) };
                if self.is_def_eq_guarded(mt, ty) {
                    return Ok(FTree::Leaf(s, trees, e));
                }
                let e = self.with_ref(&s, |me| me.mk_coe_pub(mt, e))?;
                FTree::Leaf(s, trees, e)
            }
        })
    }

    fn ftree_to_expr(&mut self, t: FTree) -> R<Expr> {
        match t {
            FTree::Leaf(_, trees, e) => {
                self.restore_info_trees(trees);
                Ok(e)
            }
            FTree::Op(s, f, l, r) => self.with_ref(&s, |me| {
                let l = me.ftree_to_expr(*l)?;
                let r = me.ftree_to_expr(*r)?;
                me.elab_app_args(f, Vec::new(), vec![Arg::Expr(l), Arg::Expr(r)], None, false, false, false)
            }),
            FTree::Macro(s, x, t) => self.with_macro_expansion_info(&s, &x, |me| me.ftree_to_expr(*t)),
        }
    }
}

/// `expand_foldl% (x y => term) init [args]` and `expand_foldr%`.
fn expand_fold(stx: &Syntax, left: bool) -> Syntax {
    // The third child is the group of the `ppSpace` in the macro's syntax.
    let (x, y, term) = (stx.arg(2).ident_name(), stx.arg(4).ident_name(), stx.arg(6));
    let mut args = separated(stx.arg(10).args());
    let mut res = stx.arg(8);
    if left {
        for a in args {
            res = replace_two(&term, (x, &res), (y, &a));
        }
    } else {
        args.reverse();
        for a in args {
            res = replace_two(&term, (x, &a), (y, &res));
        }
    }
    res
}
