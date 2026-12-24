//! Lean's `match` elaborator (`Elab/Match`): discriminants and the match type, each alternative's patterns
//! elaborated and turned into dependent-elimination patterns (`ToDepElimPattern`), its right-hand side elaborated,
//! then the matcher compiled (`matcher.rs`) and applied.
use crate::meta::kabstract::Occurrences;
use super::Elab;
use super::matcher::{AltLhs, DiscrInfo, MkMatcherInput, Pattern};
use crate::core::Core;
use crate::env::Kind;
use crate::expr::{BI, E, Expr};
use crate::meta::{R, err};
use crate::meta::msg_data::MsgData;
use crate::name::Name;
use crate::syntax::Syntax;

/// Lean's `Discr`.
#[derive(Clone)]
pub(super) struct Discr {
    pub(super) expr: Expr,
    pub(super) h: Option<Name>,
}

/// Lean's `MatchAltView`: the patterns and right-hand side of one alternative.
#[derive(Clone)]
pub(super) struct AltView {
    pub(super) reference: Syntax,
    pub(super) lhs: Syntax,
    pub(super) patterns: Vec<Syntax>,
    pub(super) rhs: Syntax,
}

/// Lean's `ToDepElimPattern` state: the pattern variables found, explicit ones as variables, implicit ones as
/// metavariables.
struct DepElim {
    explicit: Vec<u32>,
    vars: Vec<Expr>,
}

impl<C: Core> Elab<C> {
    /// `match` (Lean's `elabMatch`).
    pub(super) fn elab_match(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let alts = self.match_alt_views(&stx.arg(5));
        // `elabMatchSyntax`: a match with quotation patterns is a syntax match (`match_syntax.expand`).
        if alts.iter().any(|a| a.patterns.iter().any(|p| self.is_quot(p) || p.kind() == self.k.named_pattern && self.is_quot(&p.arg(3)))) {
            let term = self.expand_syntax_match(stx)?;
            return self.elab(&term, expected);
        }
        let discrs: Vec<Syntax> = stx.arg(3).args().iter().filter(|d| d.kind() == self.k.match_discr).cloned().collect();
        let motive = stx.arg(2);
        // `match d with | y => rhs` with `y` a pattern variable: `let y := d; rhs`.
        if discrs.len() == 1 && discrs[0].arg(0).nargs() == 0 && motive.nargs() == 0 && stx.arg(1).nargs() == 0 && alts.len() == 1 && alts[0].patterns.len() == 1 {
            let y = &alts[0].patterns[0];
            if y.is_ident() && self.is_pattern_var(y)? {
                return self.expand_simple_match(&discrs[0].arg(1), y, &alts[0].rhs, expected);
            }
        }
        if motive.nargs() == 0 && !discrs.iter().all(|d| self.is_atomic_discr(&d.arg(1))) {
            return self.expand_non_atomic_discrs(stx, &discrs, expected);
        }
        if motive.nargs() > 0 && discrs.iter().any(|d| d.arg(0).nargs() > 0) {
            return err("match motive should not be provided when discriminants with equality proofs are used");
        }
        // `waitExpectedTypeAndDiscrs`.
        self.try_postpone_if_none_or_mvar(expected)?;
        if motive.nargs() == 0 {
            for d in &discrs {
                let e = self.elab(&d.arg(1), None)?;
                let t = self.m.infer(e)?;
                self.try_postpone_if_mvar(t)?;
            }
        }
        let expected = match expected {
            Some(t) => t,
            None => self.m.new_type_mvar(),
        };
        let gen_val = stx.arg(1).arg(0).arg(3).arg(0);
        let generalizing = match gen_val.atom_val() {
            Some("true") => Some(true),
            Some("false") => Some(false),
            _ => None,
        };
        self.elab_match_aux(generalizing, &discrs, alts, &motive, expected)
    }

    /// Lean's `expandMatchAltsIntoMatch`: `fun x₁ … xₙ => match x₁, …, xₙ with alts` (`@fun` when `explicit`), one
    /// fresh variable per pattern of the first alternative.
    pub(super) fn expand_match_alts_into_match(&mut self, reference: &Syntax, alts: &Syntax, explicit: bool) -> Syntax {
        let none = Syntax::node(self.k.null, vec![]);
        self.match_alts_into_match(reference, alts, explicit, &none)
    }

    /// Lean's `expandMatchAltsWhereDecls`: as `expand_match_alts_into_match` (with `@fun`), the `where` declarations
    /// of `matchAlts Termination.suffix (whereDecls)?` around the `match`.
    pub(super) fn expand_match_alts_where_decls(&mut self, maw: &Syntax, expected: Expr) -> R<Syntax> {
        let alts = maw.arg(0);
        let num_discrs = alts.arg(0).arg(0).arg(1).arg(0).args().iter().step_by(2).count();
        self.check_match_alt_pattern_counts(&alts, num_discrs, expected)?;
        Ok(self.match_alts_into_match(maw, &alts, true, &maw.arg(2)))
    }

    /// Lean's `checkMatchAltPatternCounts`: the alternatives (with one pattern group, `getMatchAlt`) of a definition
    /// by pattern matching of type `expected` have `num_discrs` patterns, at most as many as `expected` has arrows.
    fn check_match_alt_pattern_counts(&mut self, alts: &Syntax, num_discrs: usize, expected: Expr) -> R<()> {
        let sep_pats = |pats: &[Syntax]| {
            let mut parts = Vec::new();
            for (i, p) in pats.iter().enumerate() {
                if i > 0 {
                    parts.push(MsgData::Text(", ".into()));
                }
                parts.push(MsgData::Syntax(p.clone()));
            }
            MsgData::Compose(parts)
        };
        let num_patterns = |n: usize| format!("{n} {}", if n == 1 { "pattern" } else { "patterns" });
        let saved = self.m.lctx();
        let (xs, body) = self.m.forall_telescope_reducing(expected)?;
        let head = self.m.st().app_fn(body);
        let max_discrs = (!matches!(self.m.st().get(head), E::MVar(_))).then_some(xs.len());
        self.m.set_lctx(saved);
        // `(lhs, patterns)` of each alternative with one pattern group.
        let views: Vec<(Syntax, Vec<Syntax>)> = alts.arg(0).args().iter()
            .filter(|alt| alt.arg(1).nargs() == 1)
            .map(|alt| (alt.arg(1), alt.arg(1).arg(0).args().iter().step_by(2).cloned().collect()))
            .collect();
        let Some((lhs0, pats0)) = views.first() else { return Ok(()) };
        if let Some(max) = max_discrs && num_discrs > max {
            let msg = if max == 0 {
                crate::md!["Cannot define a value of type", MsgData::Indent(expected), "\nby pattern matching because it is not a function type"]
            } else {
                crate::md![format!("Too many patterns in match alternative: At most {} expected in a definition of type ", num_patterns(max)), MsgData::Indent(expected), format!("\nbut found {num_discrs}:"), MsgData::indent_d(sep_pats(pats0))]
            };
            return self.with_ref(lhs0, |me| me.throw_msg(msg));
        }
        for (lhs, pats) in &views {
            if pats.len() != num_discrs {
                let msg = crate::md![format!("Inconsistent number of patterns in match alternatives: This alternative contains {}:", num_patterns(pats.len())), MsgData::indent_d(sep_pats(pats)), format!("\nbut a preceding alternative contains {num_discrs}:"), MsgData::indent_d(sep_pats(pats0))];
                return self.with_ref(lhs, |me| me.throw_msg(msg));
            }
        }
        Ok(())
    }

    /// The `fun`s and `match` of the alternatives `alts`, the optional `where` declarations `where_opt` around the
    /// `match`.
    fn match_alts_into_match(&mut self, reference: &Syntax, alts: &Syntax, explicit: bool, where_opt: &Syntax) -> Syntax {
        use super::stx_tmpl::Bind::{Many, One};
        let n = alts.arg(0).arg(0).arg(1).arg(0).args().iter().step_by(2).count();
        let info = reference.synth_info();
        let mut xs = Vec::with_capacity(n);
        let mut discrs = Vec::with_capacity(n);
        for _ in 0..n {
            let x = Syntax::with_info(crate::syntax::Node::Ident(self.macro_scoped("x"), Vec::new()), info);
            let discr = self.stx_with_info(info, r#"(Lean.Parser.Term.matchDiscr (null) (Lean.Parser.Term.explicit "@" $x))"#,
                &[("x", One(x.clone()))]);
            xs.push(x);
            discrs.push(discr);
        }
        let comma = Syntax::with_info(crate::syntax::Node::Atom(",".into()), info);
        let discrs = Syntax::sep(self.k.null, discrs, comma);
        let alts = self.clear_in_match_alts(alts, &xs);
        let mut body = self.stx_with_info(info, r#"(Lean.Parser.Term.match "match" (null) (null) (null $ds*) "with" $as)"#,
            &[("ds", Many(discrs.args().to_vec())), ("as", One(alts))]);
        if where_opt.nargs() > 0 {
            body = self.expand_where_decls(&where_opt.arg(0), body);
        }
        for x in xs.into_iter().rev() {
            body = self.stx_with_info(info, r#"(Lean.Parser.Term.fun "fun" (Lean.Parser.Term.basicFun (null $x) (null) "=>" $body))"#,
                &[("x", One(x)), ("body", One(body))]);
            if explicit {
                body = self.stx_with_info(info, r#"(Lean.Parser.Term.explicit "@" $body)"#, &[("body", One(body))]);
            }
        }
        body
    }

    /// Lean's `clearInMatch`: each alternative's right-hand side as `clear% xₙ; …; clear% x₁; rhs`.
    fn clear_in_match_alts(&self, alts: &Syntax, xs: &[Syntax]) -> Syntax {
        let cleared = alts.arg(0).args().iter().map(|alt| {
            let rhs = xs.iter().fold(alt.arg(3), |rhs, x| {
                Syntax::node(self.k.term_clear, vec![Syntax::atom("clear%"), x.clone(), Syntax::atom(";"), rhs])
            });
            alt.set_arg(3, rhs)
        }).collect();
        alts.set_arg(0, Syntax::node(self.k.null, cleared))
    }

    /// Lean's `elabClear`, `clear% x; e`: `e` without the local `x` when neither the expected type nor another local
    /// depends on it.
    pub(super) fn elab_clear(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let x = stx.arg(1).ident_name().and_then(|n| self.resolve_local(n)).filter(|(_, ps)| ps.is_empty());
        let Some(E::FVar(x)) = x.map(|(e, _)| self.m.st_ref().get(e)) else { return err("not in scope") };
        let body = stx.arg(3);
        let lctx = self.m.lctx();
        let expected_free = expected.is_none_or(|t| {
            let t = self.m.instantiate_mvars(t);
            !self.expr_depends_on(t, x)
        });
        let can_clear = expected_free && !self.m.ctx_fvars(lctx).into_iter().any(|y| y != x && self.decl_depends_on(y, x));
        if !can_clear {
            return self.elab_term(&body, expected, true, true);
        }
        let c = self.m.ctx_erase(lctx, &[x]);
        self.m.set_lctx(c);
        let r = self.elab_term(&body, expected, true, true);
        self.m.set_lctx(lctx);
        r
    }

    /// The alternatives of a `match`, `| p₁ | p₂ => rhs` as one alternative per pattern sequence (Lean's
    /// `expandMatchAlts?`).
    pub(super) fn match_alt_views(&self, alts: &Syntax) -> Vec<AltView> {
        let mut out = Vec::new();
        for alt in alts.arg(0).args() {
            let rhs = alt.arg(3);
            for group in alt.arg(1).args() {
                if group.atom_val() == Some("|") {
                    continue;
                }
                let patterns: Vec<Syntax> = group.args().iter().filter(|p| p.atom_val() != Some(",")).cloned().collect();
                out.push(AltView { reference: alt.clone(), lhs: group.clone(), patterns, rhs: rhs.clone() });
            }
        }
        out
    }

    /// Lean's `isPatternVar`.
    pub(super) fn is_pattern_var(&mut self, stx: &Syntax) -> R<bool> {
        let atomic = |me: &mut Self| {
            let n = stx.ident_name().unwrap_or(Name::ANON);
            let n = me.m.st().names.erase_macro_scopes(n);
            me.m.st_ref().names.num_parts(n) == 1
        };
        let Some(n) = stx.ident_name() else { return Ok(false) };
        let cands = match self.resolve_name(n, stx.pre(), &[]) {
            Ok(c) => c,
            Err(_) => return Ok(atomic(self)),
        };
        let fs: Vec<Expr> = cands.into_iter().filter(|(_, p)| p.is_empty()).map(|(f, _)| f).collect();
        match fs.as_slice() {
            [f] => match self.m.st_ref().get(*f) {
                E::Const(c, _) => Ok(match self.m.const_kind(c) {
                    Some(Kind::Ctor { .. }) => false,
                    Some(_) => !self.m.info().match_patterns.contains(&c),
                    None => atomic(self),
                }),
                _ => Ok(atomic(self)),
            },
            _ => Ok(atomic(self)),
        }
    }

    /// Lean's `expandSimpleMatch`: `let y := d; rhs`.
    fn expand_simple_match(&mut self, d: &Syntax, y: &Syntax, rhs: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let null = |me: &Self, xs: Vec<Syntax>| Syntax::node(me.k.null, xs);
        let id = null(self, vec![y.clone()]);
        let decl = Syntax::node(self.k.let_id_decl, vec![id, null(self, vec![]), null(self, vec![]), Syntax::atom(":="), d.clone()]);
        let decl = Syntax::node(self.k.let_decl, vec![decl]);
        let stx = Syntax::node(self.k.let_, vec![Syntax::atom("let"), self.empty_let_config(), decl, Syntax::atom(";"), rhs.clone()]);
        self.elab_let(&stx, expected, super::binders::LetConfig::default())
    }

    /// Lean's `waitExpectedType`.
    fn wait_expected_type(&mut self, expected: Option<Expr>) -> R<Expr> {
        self.try_postpone_if_none_or_mvar(expected)?;
        Ok(match expected {
            Some(t) => t,
            None => self.m.new_type_mvar(),
        })
    }

    /// Lean's `elabNoMatch`: `nomatch d₁, …, dₙ`, the match of the discriminants without alternatives, the
    /// non-atomic ones bound first by `let_mvar%`.
    pub(super) fn elab_no_match(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let discrs: Vec<Syntax> = stx.arg(1).args().iter().filter(|d| d.atom_val() != Some(",")).cloned().collect();
        if discrs.iter().all(|d| self.is_atomic_discr(d)) {
            let expected = self.wait_expected_type(expected)?;
            // Wait for the discriminants' types.
            for d in &discrs {
                let e = self.elab(d, None)?;
                let t = self.m.infer(e)?;
                self.try_postpone_if_mvar(t)?;
            }
            let null = Syntax::node(self.k.null, vec![]);
            let discrs: Vec<Syntax> = discrs.into_iter().map(|d| Syntax::node(self.k.match_discr, vec![null.clone(), d])).collect();
            return self.elab_match_aux(None, &discrs, Vec::new(), &null, expected);
        }
        let mut new_discrs = Vec::new();
        let mut lets = Vec::new();
        for d in discrs {
            if self.is_atomic_discr(&d) {
                new_discrs.push(d);
                continue;
            }
            let x = self.macro_scoped("x");
            new_discrs.push(Syntax::node(self.k.synthetic_hole, vec![Syntax::atom("?"), Syntax::ident(x)]));
            lets.push((x, d));
        }
        let mut sep = Vec::new();
        for (i, d) in new_discrs.into_iter().enumerate() {
            if i > 0 {
                sep.push(Syntax::atom(","));
            }
            sep.push(d);
        }
        let mut args = stx.args().to_vec();
        args[1] = Syntax::node(self.k.null, sep);
        let mut body = Syntax::node(stx.kind(), args);
        for (x, t) in lets.into_iter().rev() {
            body = Syntax::node(self.k.let_mvar, vec![Syntax::atom("let_mvar%"), Syntax::atom("?"), Syntax::ident(x), Syntax::atom(":="), t, Syntax::atom(";"), body]);
        }
        self.elab_term(&body, expected, true, true)
    }

    /// Lean's `elabNoFun`: `nofun`, `fun a₁ … aₙ => nomatch a₁, …, aₙ` over the expected type's binders.
    pub(super) fn elab_no_fun(&mut self, _stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let expected_ty = self.wait_expected_type(expected)?;
        let lctx = self.m.lctx();
        let (xs, _) = self.m.forall_telescope_reducing(expected_ty)?;
        self.m.set_lctx(lctx);
        let binders: Vec<Syntax> = xs.iter().map(|_| Syntax::ident(self.macro_scoped("a"))).collect();
        let mut sep = Vec::new();
        for (i, b) in binders.iter().enumerate() {
            if i > 0 {
                sep.push(Syntax::atom(","));
            }
            sep.push(b.clone());
        }
        let null = |me: &Self, v: Vec<Syntax>| Syntax::node(me.k.null, v);
        let body = Syntax::node(self.k.nomatch, vec![Syntax::atom("nomatch"), null(self, sep)]);
        let bf = Syntax::node(self.k.basic_fun, vec![null(self, binders), null(self, vec![]), Syntax::atom("=>"), body]);
        let f = Syntax::node(self.k.fun_, vec![Syntax::atom("fun"), bf]);
        self.elab_term(&f, expected, true, true)
    }

    /// Lean's `isAtomicDiscr`.
    fn is_atomic_discr(&self, d: &Syntax) -> bool {
        d.is_ident() || (d.kind() == self.k.explicit && d.arg(1).is_ident()) || d.kind() == self.k.synthetic_hole
    }

    /// Lean's `expandNonAtomicDiscrs?`: each non-atomic discriminant `t` bound as `let_mvar% ?x := t`.
    fn expand_non_atomic_discrs(&mut self, stx: &Syntax, discrs: &[Syntax], expected: Option<Expr>) -> R<Expr> {
        let mut new_discrs = Vec::new();
        let mut lets = Vec::new();
        for d in discrs {
            if self.is_atomic_discr(&d.arg(1)) {
                new_discrs.push(d.clone());
                continue;
            }
            let x = self.macro_scoped("x");
            let hole = Syntax::node(self.k.synthetic_hole, vec![Syntax::atom("?"), Syntax::ident(x)]);
            new_discrs.push(Syntax::node(d.kind(), vec![d.arg(0), hole]));
            lets.push((x, d.arg(1)));
        }
        let mut sep = Vec::new();
        for (i, d) in new_discrs.into_iter().enumerate() {
            if i > 0 {
                sep.push(Syntax::atom(","));
            }
            sep.push(d);
        }
        let mut args = stx.args().to_vec();
        args[3] = Syntax::node(self.k.null, sep);
        let mut body = Syntax::node(stx.kind(), args);
        for (x, t) in lets.into_iter().rev() {
            body = Syntax::node(self.k.let_mvar, vec![Syntax::atom("let_mvar%"), Syntax::atom("?"), Syntax::ident(x), Syntax::atom(":="), t, Syntax::atom(";"), body]);
        }
        self.elab_term(&body, expected, true, true)
    }


    /// Lean's `elabMatchAux`.
    fn elab_match_aux(&mut self, generalizing: Option<bool>, discr_stxs: &[Syntax], mut alts: Vec<AltView>, motive: &Syntax, expected: Expr) -> R<Expr> {
        let generalizing = if motive.nargs() > 0 {
            if generalizing == Some(true) {
                return err("The '(generalizing := true)' parameter is not supported when the 'match' motive is explicitly provided");
            }
            Some(false)
        } else {
            generalizing
        };
        let (discrs, match_type, is_dep) = self.elab_match_type_and_discrs(discr_stxs, motive, expected)?;
        self.expand_match_patterns(&mut alts)?;
        let (discrs, match_type, alts, refined) = self.elab_match_alt_views(generalizing, discrs, match_type, alts)?;
        let is_dep = is_dep || refined;
        self.synthesize_using_defaults()?;
        let rhss: Vec<Expr> = alts.iter().map(|(_, r)| *r).collect();
        let match_type = self.m.instantiate_mvars(match_type);
        let lhss = self.instantiate_alt_lhss(alts.into_iter().map(|(l, _)| l).collect())?;
        if !is_dep && let Some(r) = self.is_match_unit(&lhss, &rhss) {
            return Ok(r);
        }
        let num_discrs = discrs.len();
        let name = self.mk_aux_decl_name("match");
        let mut res = self.mk_matcher(MkMatcherInput {
            name,
            match_type,
            discr_infos: discrs.iter().map(|d| DiscrInfo { h_name: d.h }).collect(),
            lhss: lhss.clone(),
            is_splitter: None,
        })?;
        self.report_matcher_result_errors(&lhss, &res)?;
        self.add_matcher(&mut res)?;
        // A private matcher, named on the command's generator (`_private.M.0`), is out of an exporting context's
        // view: Lean's use of it there fails (`throwUnknownConstant`).
        let (head, _) = self.m.st_ref().app_args(res.matcher);
        if let Some(c) = self.m.st_ref().const_name(head)
            && self.module_file
            && self.exporting()
            && self.m.st_ref().names.is_private(c)
        {
            return Err(crate::meta::Ex::error(self.unknown_constant(c)));
        }
        let saved = self.m.lctx();
        let mut t = match_type;
        let mut xs = Vec::new();
        for _ in 0..num_discrs {
            t = self.whnf_forall_pub(t)?;
            let E::Pi(n, bi, d, b) = self.m.st_ref().get(t) else { return err("match: unexpected match type") };
            let x = self.m.push_local(n, d, None, bi, false);
            xs.push(x);
            t = self.m.st().instantiate1(b, x);
        }
        let motive = self.m.mk_lambda(&xs, t)?;
        self.m.set_lctx(saved);
        let mut r = self.m.st().app(res.matcher, motive);
        let des: Vec<Expr> = discrs.iter().map(|d| d.expr).collect();
        r = self.m.st().apps(r, &des);
        r = self.m.st().apps(r, &rhss);
        Ok(r)
    }

    /// Lean's `expandMacrosInPatterns` for term and do matches, including every alternative of an
    /// overloaded pattern.
    pub(super) fn expand_match_patterns(&mut self, alts: &mut [AltView]) -> R<()> {
        for alt in alts {
            for pattern in &mut alt.patterns {
                *pattern = self.expand_term_macros(pattern)?;
            }
        }
        Ok(())
    }

    /// `synthesizeSyntheticMVarsUsingDefault`.
    pub(super) fn synthesize_using_defaults(&mut self) -> R<()> {
        self.synthesize(super::Postpone::Yes)?;
        while self.synthesize_using_default_pub()? {
            self.synthesize(super::Postpone::Yes)?;
        }
        Ok(())
    }

    /// Lean's `isMatchUnit?`: `| PUnit.unit => rhs` is `rhs`.
    fn is_match_unit(&mut self, lhss: &[AltLhs], rhss: &[Expr]) -> Option<Expr> {
        let [lhs] = lhss else { return None };
        if !lhs.fvar_decls.is_empty() {
            return None;
        }
        let [Pattern::Ctor(c, ..)] = lhs.patterns.as_slice() else { return None };
        if self.m.st_ref().names.display(*c) != "PUnit.unit" {
            return None;
        }
        match self.m.st_ref().get(rhss[0]) {
            E::Lam(_, _, _, b) if !self.m.st_ref().has_loose_bvar(b, 0) => Some(self.m.st().lower_loose(b, 1, 1)),
            _ => None,
        }
    }

    /// Lean's `instantiateAltLHSs`: no metavariables left in the pattern variables' types or the patterns.
    pub(super) fn instantiate_alt_lhss(&mut self, lhss: Vec<AltLhs>) -> R<Vec<AltLhs>> {
        let mut out = Vec::new();
        for l in lhss {
            for &x in &l.fvar_decls {
                let t = self.m.fdecl(x).ty;
                let t = self.m.instantiate_mvars(t);
                if self.m.st_ref().has_mvar(t) {
                    self.try_postpone()?;
                    self.with_existing_local_decls(&l.fvar_decls, |me| {
                        me.run_pending_tactics_at(t)?;
                        let t = me.m.instantiate_mvars(t);
                        if me.m.st_ref().has_mvar(t) {
                            let xe = me.m.st().fvar(x);
                            return me.throw_mvar_error(crate::md!["Invalid match expression: The type of pattern variable '", xe, "' contains metavariables:", MsgData::Indent(t)]);
                        }
                        Ok(())
                    })?;
                }
            }
            let mut pats = Vec::new();
            for p in &l.patterns {
                let p = self.instantiate_pattern(p);
                let e = self.pattern_expr(&p);
                if self.m.st_ref().has_mvar(e) {
                    self.try_postpone()?;
                    return self.with_existing_local_decls(&l.fvar_decls, |me| {
                        me.throw_mvar_error(crate::md!["Invalid match expression: This pattern contains metavariables:", MsgData::Indent(e)])
                    });
                }
                pats.push(p);
            }
            out.push(self.instantiate_alt_decls(AltLhs { reference: l.reference, fvar_decls: l.fvar_decls, patterns: pats }));
        }
        Ok(out)
    }

    fn instantiate_pattern(&mut self, p: &Pattern) -> Pattern {
        match p {
            Pattern::Inaccessible(e) => Pattern::Inaccessible(self.m.instantiate_mvars(*e)),
            Pattern::Val(e) => Pattern::Val(self.m.instantiate_mvars(*e)),
            Pattern::Ctor(c, us, ps, fs) => {
                let ps = ps.iter().map(|&x| self.m.instantiate_mvars(x)).collect();
                let fs = fs.iter().map(|f| self.instantiate_pattern(f)).collect();
                Pattern::Ctor(*c, us.clone(), ps, fs)
            }
            Pattern::As(x, q, h) => Pattern::As(*x, Box::new(self.instantiate_pattern(q)), *h),
            Pattern::ArrayLit(t, xs) => {
                let t = self.m.instantiate_mvars(*t);
                Pattern::ArrayLit(t, xs.iter().map(|x| self.instantiate_pattern(x)).collect())
            }
            Pattern::Var(x) => Pattern::Var(*x),
        }
    }

    /// Lean's `elabMatchTypeAndDiscrs`: the discriminants and `(x₁ : D₁) → … → expected` abstracting them, and
    /// whether the expected type depends on them.
    fn elab_match_type_and_discrs(&mut self, discr_stxs: &[Syntax], motive: &Syntax, expected: Expr) -> R<(Vec<Discr>, Expr, bool)> {
        if motive.nargs() > 0 {
            let mt = self.elab_type(&motive.arg(0).arg(3))?;
            let mut t = mt;
            let mut discrs = Vec::new();
            let mut is_dep = false;
            for d in discr_stxs {
                t = self.m.whnf(t)?;
                let E::Pi(_, _, dom, b) = self.m.st_ref().get(t) else {
                    return err(format!("Invalid motive provided to match-expression: Function type with arity {} expected", discr_stxs.len()));
                };
                // `fullApproxDefEq <| elabTermEnsuringType discr d`.
                let old = *self.m.cfg_mut();
                let cfg = self.m.cfg_mut();
                (cfg.fo_approx, cfg.ctx_approx, cfg.quasi_pattern_approx, cfg.const_approx) = (true, true, true, true);
                let e = self.elab_ensuring(&d.arg(1), Some(dom));
                *self.m.cfg_mut() = old;
                let e = e?;
                if self.m.st_ref().has_loose_bvar(b, 0) {
                    is_dep = true;
                }
                t = self.m.st().instantiate1(b, e);
                discrs.push(Discr { expr: e, h: None });
            }
            return Ok((discrs, mt, is_dep));
        }
        let mut discrs = Vec::new();
        for d in discr_stxs {
            let e = self.elab(&d.arg(1), None)?;
            let e = self.m.instantiate_mvars(e);
            let h = if d.arg(0).nargs() == 0 {
                None
            } else {
                let h = d.arg(0).arg(0);
                Some(match h.ident_name() {
                    Some(n) => n,
                    None => self.macro_scoped("h"),
                })
            };
            discrs.push(Discr { expr: e, h });
        }
        let mut mt = expected;
        let mut is_dep = false;
        for d in discrs.iter().rev() {
            let body = self.m.kabstract(mt, d.expr, &Occurrences::All)?;
            if self.m.st_ref().has_loose_bvar(body, 0) {
                is_dep = true;
            }
            let dt = self.m.infer(d.expr)?;
            let dt = self.m.instantiate_mvars(dt);
            let dt = self.drop_unused_lets(dt);
            let name = match self.m.st_ref().get(d.expr) {
                E::FVar(x) => {
                    let n = self.m.local_name(self.m.lctx(), x);
                    self.inaccessible(n)
                }
                _ => {
                    let x = self.m.n("x");
                    self.inaccessible(x)
                }
            };
            mt = self.m.st().pi(name, BI::Default, dt, body);
        }
        Ok((discrs, mt, is_dep))
    }

    /// `transform (usedLetOnly := true)`: `let`s whose variable is unused dropped.
    pub(super) fn drop_unused_lets(&mut self, e: Expr) -> Expr {
        use crate::env::{Store, TCache};

        fn visit(st: &mut Store, e: Expr, cache: &mut TCache) -> Expr {
            if let Some(result) = cache.get(e, 0) {
                return result;
            }
            let node = st.get(e);
            let updated = match node {
                E::App(f, a) => E::App(visit(st, f, cache), visit(st, a, cache)),
                E::Lam(n, bi, t, b) => E::Lam(n, bi, visit(st, t, cache), visit(st, b, cache)),
                E::Pi(n, bi, t, b) => E::Pi(n, bi, visit(st, t, cache), visit(st, b, cache)),
                E::Proj(n, i, x) => E::Proj(n, i, visit(st, x, cache)),
                E::MData(kv, x) => E::MData(kv, visit(st, x, cache)),
                E::Let(n, t, v, b, nd) => {
                    let body = visit(st, b, cache);
                    if !st.has_loose_bvar(body, 0) {
                        let result = st.lower_loose(body, 1, 1);
                        cache.put(e, 0, result);
                        return result;
                    }
                    E::Let(n, visit(st, t, cache), visit(st, v, cache), body, nd)
                }
                _ => return e,
            };
            let result = if updated == node { e } else { st.mk(updated) };
            cache.put(e, 0, result);
            result
        }

        let st = self.m.st();
        let mut cache = st.pool.take();
        let result = visit(st, e, &mut cache);
        st.pool.give(cache);
        result
    }

    /// Lean's `elabMatchAltViews`: each alternative elaborated against the match type, after generalizing the
    /// variables that depend on the discriminants; a pattern whose type mismatch an index of its discriminant's type
    /// explains has that index (and the variables depending on it) added as discriminants, and the alternatives
    /// elaborated again ("discriminant refinement").
    #[allow(clippy::type_complexity)]
    fn elab_match_alt_views(&mut self, generalizing: Option<bool>, discrs: Vec<Discr>, match_type: Expr, alts: Vec<AltView>) -> R<(Vec<Discr>, Expr, Vec<(AltLhs, Expr)>, bool)> {
        let (mut discrs, mut match_type, mut alts) = (discrs, match_type, alts);
        let mut to_clear: Vec<u32> = Vec::new();
        let mut first: Option<(super::app::ElabSaved<C>, crate::meta::Ex)> = None;
        loop {
            let s = self.save_elab();
            let (discrs2, to_clear2, match_type2, alts2, refined) = self.match_generalize(discrs.clone(), match_type, alts.clone(), generalizing)?;
            let clear: Vec<u32> = to_clear.iter().chain(&to_clear2).copied().collect();
            let mut out = Vec::new();
            let mut failure = None;
            self.pattern_refinement = None;
            for alt in &alts2 {
                match self.elab_match_alt_view(&discrs2, alt, match_type2, &clear) {
                    Ok(x) => out.push(x),
                    Err(e) => {
                        failure = Some(e);
                        break;
                    }
                }
            }
            let Some(ex) = failure else { return Ok((discrs2, match_type2, out, first.is_some() || refined)) };
            let throw = |me: &mut Self, first: Option<(super::app::ElabSaved<C>, crate::meta::Ex)>, ex: crate::meta::Ex| -> R<(Vec<Discr>, Expr, Vec<(AltLhs, Expr)>, bool)> {
                match first {
                    Some((st, e)) => {
                        me.restore_elab(&st);
                        Err(e)
                    }
                    None => Err(ex),
                }
            };
            let Some((idx, path)) = self.pattern_refinement.take() else { return throw(self, first, ex) };
            let discr = discrs[idx].clone();
            let Some(index) = self.index_to_include(discr.expr, &path)? else { return throw(self, first, ex) };
            let mut present = false;
            for d in &discrs {
                if self.m.is_def_eq(d.expr, index)? {
                    present = true;
                    break;
                }
            }
            if present {
                return throw(self, first, ex);
            }
            if first.is_none() {
                first = Some((self.save_elab(), ex));
            }
            self.restore_elab(&s);
            let exprs: Vec<Expr> = discrs.iter().map(|d| d.expr).collect();
            let indices = self.match_collect_deps(&[index], &exprs)?;
            match self.update_match_type(&indices, match_type) {
                Ok(t) => match_type = t,
                Err(_) => return throw(self, first, crate::meta::Ex::error(String::new())),
            }
            let mut wildcards = Vec::new();
            for &ix in &indices {
                let w = match self.m.st_ref().get(ix) {
                    E::FVar(x) if !self.m.st_ref().names.has_macro_scopes(self.m.local_name(self.m.lctx(), x)) => {
                        let n = self.m.local_name(self.m.lctx(), x);
                        Syntax::node(self.k.synthetic_hole, vec![Syntax::atom("?"), Syntax::ident(n)])
                    }
                    _ => Syntax::node(self.k.hole, vec![Syntax::atom("_")]),
                };
                wildcards.push(w);
            }
            alts = alts
                .into_iter()
                .map(|a| {
                    let mut patterns = wildcards.clone();
                    patterns.extend(a.patterns);
                    AltView { patterns, ..a }
                })
                .collect();
            let mut new_discrs = Vec::new();
            for &ix in &indices {
                let h = discr.h.map(|_| self.macro_scoped("h"));
                new_discrs.push(Discr { expr: ix, h });
            }
            new_discrs.extend(discrs);
            discrs = new_discrs;
            to_clear.extend(indices.iter().filter_map(|&ix| match self.m.st_ref().get(ix) {
                E::FVar(x) => Some(x),
                _ => None,
            }));
        }
    }

    /// Lean's `getIndexToInclude?`: the argument of the discriminant's type along `path`.
    fn index_to_include(&mut self, discr: Expr, path: &[usize]) -> R<Option<Expr>> {
        let mut e = self.m.infer(discr)?;
        for &i in path {
            e = self.m.with_transparency(crate::meta::Transparency::Default, |m| m.whnf(e))?;
            let args = self.m.st_ref().app_args(e).1;
            let Some(&a) = args.get(i) else { return Ok(None) };
            e = a;
        }
        Ok(Some(e))
    }

    /// `collectDeps`: the indices, with the variables the discriminants' types mention that depend on an index, in
    /// context order, the indices that are not variables after them.
    fn match_collect_deps(&mut self, indices: &[Expr], discrs: &[Expr]) -> R<Vec<Expr>> {
        let mut fvs: Vec<u32> = Vec::new();
        for &d in discrs {
            let t = self.m.infer(d)?;
            let t = self.m.instantiate_mvars(t);
            self.collect_fvars_into(t, &mut fvs);
        }
        let is_fvar_in = |me: &Self, es: &[Expr], x: u32| es.iter().any(|&e| me.m.st_ref().get(e) == E::FVar(x));
        let index_fvars: Vec<u32> = indices.iter().filter_map(|&e| match self.m.st_ref().get(e) { E::FVar(x) => Some(x), _ => None }).collect();
        let mut chosen = index_fvars.clone();
        for x in fvs {
            if is_fvar_in(self, discrs, x) || is_fvar_in(self, indices, x) || chosen.contains(&x) {
                continue;
            }
            if index_fvars.iter().any(|&i| self.decl_depends_on(x, i)) {
                chosen.push(x);
            }
        }
        let order = self.m.ctx_fvars(self.m.lctx());
        chosen.sort_by_key(|x| order.iter().position(|y| y == x).unwrap_or(usize::MAX));
        let mut out: Vec<Expr> = chosen.iter().map(|&x| self.m.st().fvar(x)).collect();
        out.extend(indices.iter().copied().filter(|&e| !matches!(self.m.st_ref().get(e), E::FVar(_))));
        Ok(out)
    }

    fn collect_fvars_into(&self, e: Expr, out: &mut Vec<u32>) {
        let mut stack = vec![e];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(e) = stack.pop() {
            if !self.m.st_ref().has_fvar(e) || !seen.insert(e) {
                continue;
            }
            match self.m.st_ref().get(e) {
                E::FVar(x) => {
                    if !out.contains(&x) {
                        out.push(x);
                    }
                }
                E::App(f, a) => stack.extend([f, a]),
                E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => stack.extend([d, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::MData(_, x) | E::Proj(_, _, x) => stack.push(x),
                _ => {}
            }
        }
    }

    /// `updateMatchType`: the match type over the new discriminants, each abstracted where it occurs (`kabstract`);
    /// an error when the result is not type correct.
    fn update_match_type(&mut self, indices: &[Expr], match_type: Expr) -> R<Expr> {
        let mut t = match_type;
        for &ix in indices.iter().rev() {
            let it = self.m.infer(ix)?;
            let body = self.m.kabstract(t, ix, &Occurrences::All)?;
            let name = match self.m.st_ref().get(ix) {
                E::FVar(x) => {
                    let n = self.m.local_name(self.m.lctx(), x);
                    self.inaccessible(n)
                }
                _ => {
                    let n = self.m.n("x");
                    self.inaccessible(n)
                }
            };
            t = self.m.st().pi(name, BI::Default, it, body);
        }
        if !self.type_correct(t) {
            return err("match: the refined match type is not type correct");
        }
        Ok(t)
    }

    /// Lean's `eraseIndices`: the inductive type `ty` with its indices fresh metavariables (and its parameters'
    /// indices erased too).
    fn erase_indices(&mut self, ty: Expr) -> R<Expr> {
        let w = self.m.with_transparency(crate::meta::Transparency::Default, |m| m.whnf(ty))?;
        let (f, args) = self.m.st_ref().app_args(w);
        let args = args.to_vec();
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(ty) };
        let Some(Kind::Induct { nparams, .. }) = self.m.const_kind(c).cloned() else { return Ok(ty) };
        let np = (nparams as usize).min(args.len());
        let mut params = Vec::new();
        for &a in &args[..np] {
            params.push(self.erase_indices(a)?);
        }
        let result = self.m.st().apps(f, &params);
        let rt = self.m.infer(result)?;
        let mut t = rt;
        let mut idx = Vec::new();
        for _ in np..args.len() {
            t = self.whnf_forall_pub(t)?;
            let E::Pi(_, _, d, b) = self.m.st_ref().get(t) else { break };
            let mv = self.m.new_mvar(d, crate::meta::MKind::Natural);
            idx.push(mv);
            t = self.m.st().instantiate1(b, mv);
        }
        Ok(self.m.st().apps(result, &idx))
    }

    /// Lean's `findDiscrRefinementPath`: the path from the pattern's type to an index argument where it differs from
    /// the expected type `d` at a variable.
    fn find_discr_refinement_path(&mut self, pattern: Expr, d: Expr) -> R<Option<Vec<usize>>> {
        let t = self.m.infer(pattern)?;
        let t = self.m.instantiate_mvars(t);
        self.refine_go_type(t, d)
    }

    fn refine_compatible_apps(&mut self, t: Expr, d: Expr) -> R<bool> {
        let (tf, ta) = self.m.st_ref().app_args(t);
        let (df, da) = self.m.st_ref().app_args(d);
        if da.is_empty() || ta.len() != da.len() {
            return Ok(false);
        }
        if !matches!(self.m.st_ref().get(tf), E::Const(..)) || !matches!(self.m.st_ref().get(df), E::Const(..)) {
            return Ok(false);
        }
        self.m.is_def_eq(tf, df)
    }

    fn refine_go_type(&mut self, t: Expr, d: Expr) -> R<Option<Vec<usize>>> {
        let t = self.m.whnf(t)?;
        let d = self.m.whnf(d)?;
        if !self.refine_compatible_apps(t, d)? {
            return Ok(None);
        }
        let Some(c) = self.m.st_ref().head_const(t) else { return Ok(None) };
        let Some(Kind::Induct { nparams, .. }) = self.m.const_kind(c).cloned() else { return Ok(None) };
        let (ta, da) = (self.m.st_ref().app_args(t).1.to_vec(), self.m.st_ref().app_args(d).1.to_vec());
        for i in 0..ta.len() {
            if self.m.is_def_eq(ta[i], da[i])? {
                continue;
            }
            let rest = if i < nparams as usize { self.refine_go_type(ta[i], da[i])? } else { self.refine_go_index(ta[i], da[i])? };
            return Ok(rest.map(|mut r| {
                r.insert(0, i);
                r
            }));
        }
        Ok(None)
    }

    fn refine_go_index(&mut self, t: Expr, d: Expr) -> R<Option<Vec<usize>>> {
        let t = self.m.with_transparency(crate::meta::Transparency::Default, |m| m.whnf(t))?;
        let d = self.m.with_transparency(crate::meta::Transparency::Default, |m| m.whnf(d))?;
        if matches!(self.m.st_ref().get(t), E::FVar(_)) || matches!(self.m.st_ref().get(d), E::FVar(_)) {
            return Ok(Some(Vec::new()));
        }
        if !self.refine_compatible_apps(t, d)? {
            return Ok(None);
        }
        let Some(c) = self.m.st_ref().head_const(t) else { return Ok(None) };
        let Some(Kind::Ctor { nparams, .. }) = self.m.const_kind(c).cloned() else { return Ok(None) };
        let (ta, da) = (self.m.st_ref().app_args(t).1.to_vec(), self.m.st_ref().app_args(d).1.to_vec());
        for i in 0..ta.len() {
            if self.m.is_def_eq(ta[i], da[i])? {
                continue;
            }
            if i < nparams as usize {
                return Ok(None);
            }
            return Ok(self.refine_go_index(ta[i], da[i])?.map(|mut r| {
                r.insert(0, i);
                r
            }));
        }
        Ok(None)
    }

    /// Lean's `generalize`: the variables that depend on the discriminants become further discriminants.
    #[allow(clippy::type_complexity)]
    fn match_generalize(&mut self, discrs: Vec<Discr>, match_type: Expr, alts: Vec<AltView>, generalizing: Option<bool>) -> R<(Vec<Discr>, Vec<u32>, Expr, Vec<AltView>, bool)> {
        if generalizing == Some(false) {
            return Ok((discrs, Vec::new(), match_type, alts, false));
        }
        let ys = self.fvars_to_generalize(&discrs);
        if ys.is_empty() {
            return Ok((discrs, Vec::new(), match_type, alts, false));
        }
        let saved = self.m.lctx();
        let r = (|| {
            let mut t = match_type;
            let mut ds = Vec::new();
            for _ in 0..discrs.len() {
                t = self.whnf_forall_pub(t)?;
                let E::Pi(n, bi, d, b) = self.m.st_ref().get(t) else { return err("match: unexpected match type") };
                let x = self.m.push_local(n, d, None, bi, false);
                ds.push(x);
                t = self.m.st().instantiate1(b, x);
            }
            let yse: Vec<Expr> = ys.iter().map(|&y| self.m.st().fvar(y)).collect();
            let mut ty = self.m.mk_forall(&yse, t)?;
            let mut s = super::goal::FVarSubst::default();
            for (d, &x) in discrs.iter().zip(&ds) {
                if let E::FVar(df) = self.m.st_ref().get(d.expr) {
                    s.insert(df, x);
                }
            }
            ty = self.fsub_apply(&s, ty);
            self.m.mk_forall(&ds, ty)
        })();
        self.m.set_lctx(saved);
        let mt2 = r?;
        if self.m.infer(mt2).is_err() || !self.type_correct(mt2) {
            return Ok((discrs, Vec::new(), match_type, alts, false));
        }
        let mut discrs = discrs;
        for &y in &ys {
            discrs.push(Discr { expr: self.m.st().fvar(y), h: None });
        }
        let mut new_alts = Vec::new();
        for a in alts {
            let (_, pvars) = self.collect_pattern_vars(&a.patterns)?;
            let mut names: Vec<Name> = Vec::new();
            for &y in ys.iter().rev() {
                let mut n = self.m.local_name(self.m.lctx(), y);
                if names.contains(&n) || pvars.iter().any(|v| v.ident_name() == Some(n)) {
                    n = self.inaccessible(n);
                }
                names.push(n);
            }
            names.reverse();
            let mut pats = a.patterns.clone();
            pats.extend(names.into_iter().map(Syntax::ident));
            new_alts.push(AltView { patterns: pats, ..a });
        }
        Ok((discrs, ys, mt2, new_alts, true))
    }

    /// Lean's `isTypeCorrect`: whether `e` type checks (`Meta.check`), without changing the state.
    fn type_correct(&mut self, e: Expr) -> bool {
        let s = self.m.save();
        let saved = self.m.lctx();
        let ok = matches!(self.check_term(e), Ok(true));
        self.m.set_lctx(saved);
        self.m.restore(s);
        ok
    }

    /// Lean's `Meta.check`: every application's argument has its function's domain type, under the binders.
    fn check_term(&mut self, e: Expr) -> R<bool> {
        match self.m.st_ref().get(e) {
            E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(e);
                let args = args.to_vec();
                if !self.check_term(f)? {
                    return Ok(false);
                }
                let mut ft = self.m.infer(f)?;
                for a in args {
                    if !self.check_term(a)? {
                        return Ok(false);
                    }
                    ft = self.whnf_forall_pub(ft)?;
                    let E::Pi(_, _, d, b) = self.m.st_ref().get(ft) else { return Ok(false) };
                    let at = self.m.infer(a)?;
                    if !self.m.is_def_eq(d, at)? {
                        return Ok(false);
                    }
                    ft = self.m.st().instantiate1(b, a);
                }
                Ok(true)
            }
            E::Lam(n, bi, d, b) | E::Pi(n, bi, d, b) => {
                if !self.check_term(d)? {
                    return Ok(false);
                }
                let x = self.m.push_local(n, d, None, bi, false);
                let b = self.m.st().instantiate1(b, x);
                self.check_term(b)
            }
            E::Let(n, t, v, b, nd) => {
                if !self.check_term(t)? || !self.check_term(v)? {
                    return Ok(false);
                }
                let vt = self.m.infer(v)?;
                if !self.m.is_def_eq(t, vt)? {
                    return Ok(false);
                }
                let x = self.m.push_local(n, t, Some(v), BI::Default, nd);
                let b = self.m.st().instantiate1(b, x);
                self.check_term(b)
            }
            E::MData(_, x) | E::Proj(_, _, x) => self.check_term(x),
            _ => Ok(true),
        }
    }

    /// Lean's `getFVarsToGeneralize` (`ignoreLetDecls`): the variables of the context whose declarations depend on a
    /// discriminant variable or on one of these, other than those the discriminants depend on
    /// (`mkGeneralizationForbiddenSet`), auxiliary declarations, instance-implicit variables and dependent `let`s
    /// (`LocalDecl.isLet`; a `have`'s is generalized).
    fn fvars_to_generalize(&mut self, discrs: &[Discr]) -> Vec<u32> {
        let ds: Vec<u32> = discrs.iter().filter_map(|d| match self.m.st_ref().get(d.expr) {
            E::FVar(x) => Some(x),
            _ => None,
        }).collect();
        if ds.is_empty() {
            return Vec::new();
        }
        // `mkGeneralizationForbiddenSet`: the discriminant variables and what their declarations mention, transitively;
        // the variables of another discriminant's type.
        let mut forbidden: rustc_hash::FxHashSet<u32> = rustc_hash::FxHashSet::default();
        let mut todo: Vec<u32> = Vec::new();
        for d in discrs {
            match self.m.st_ref().get(d.expr) {
                E::FVar(x) => todo.push(x),
                _ => {
                    if let Ok(t) = self.m.infer(d.expr) {
                        forbidden.extend(self.fvars_of(t));
                    }
                }
            }
        }
        while let Some(x) = todo.pop() {
            if !forbidden.insert(x) {
                continue;
            }
            let d = self.m.fdecl(x).clone();
            let mut fv = self.fvars_of(d.ty);
            if let Some(v) = d.val.filter(|_| !d.nondep) {
                fv.extend(self.fvars_of(v));
            }
            todo.extend(fv.into_iter().filter(|y| !forbidden.contains(y)));
        }
        let all = self.m.ctx_fvars(self.m.lctx());
        let mut deps: Vec<u32> = ds.clone();
        let mut out = Vec::new();
        for &y in &all {
            if forbidden.contains(&y) {
                continue;
            }
            let d = self.m.fdecl(y).clone();
            if self.aux_rec_name(y).is_some() || d.bi == BI::Inst || (d.val.is_some() && !d.nondep) {
                continue;
            }
            if deps.iter().any(|&x| self.decl_depends_on(y, x)) {
                deps.push(y);
                out.push(y);
            }
        }
        out
    }

    /// Lean's `elabMatchAltView`: the alternative's left-hand side and its right-hand side abstracted over the pattern
    /// variables and the equations (a `Unit` thunk without them).
    /// Lean's `elabMatchAltView`, under `withRef alt.ref`.
    fn elab_match_alt_view(&mut self, discrs: &[Discr], alt: &AltView, match_type: Expr, to_clear: &[u32]) -> R<(AltLhs, Expr)> {
        let saved = self.m.lctx();
        let r = self.with_ref(&alt.reference, |me| me.elab_match_alt_view_core(discrs, alt, match_type, to_clear));
        self.m.set_lctx(saved);
        r
    }

    fn elab_match_alt_view_core(&mut self, discrs: &[Discr], alt: &AltView, match_type: Expr, to_clear: &[u32]) -> R<(AltLhs, Expr)> {
        let (patterns, pvars) = self.collect_pattern_vars(&alt.patterns)?;
        // `withPatternVars`: the pattern variables with metavariable types.
        let mut explicit = Vec::new();
        for v in &pvars {
            let t = self.m.new_type_mvar();
            let n = v.ident_name().unwrap_or(Name::ANON);
            let x = self.m.push_binder(n, t, None, BI::Default, false);
            let E::FVar(id) = self.m.st_ref().get(x) else { unreachable!() };
            explicit.push(id);
        }
        // `elabPatterns`.
        let (ps, mt) = self.with_ref(&alt.lhs, |me| me.with_synthesize(|me| me.elab_patterns(&patterns, discrs.len(), match_type)))?;
        let (decls, pats, mt) = self.to_dep_elim_patterns(&explicit, &ps, mt)?;
        let eqs = self.alt_eqs(discrs, &pats)?;
        // The generalized pattern variables replace the locals cleared from the alternative's context.
        // Link them so info-tree readers can find uses of the original binders in the branch.
        for (&id, &base) in decls.iter().rev().zip(to_clear.iter().rev()) {
            self.push_info_leaf(super::info_tree::Info::FVarAlias {
                user_name: self.m.fdecl(id).name,
                id,
                base,
            });
        }
        let mt = self.m.instantiate_mvars(mt);
        let (h, _) = self.m.st_ref().app_args(mt);
        let mt2 = if matches!(self.m.st_ref().get(h), E::MVar(_)) { self.m.new_type_mvar() } else { mt };
        // `withToClear`: a variable the alternative's type may depend on stays (`dependsOn`, through an unassigned
        // metavariable's context too).
        let lctx = self.m.lctx();
        let mut drop = Vec::new();
        for &x in to_clear.iter().rev() {
            if self.expr_depends_on(mt2, x) {
                continue;
            }
            let others = self.m.ctx_fvars(lctx);
            if others.iter().any(|&y| y != x && !drop.contains(&y) && self.decl_depends_on(y, x)) {
                continue;
            }
            drop.push(x);
        }
        let c = self.m.ctx_erase(lctx, &drop);
        self.m.set_lctx(c);
        let rhs = self.elab_ensuring(&alt.rhs, Some(mt2))?;
        self.m.set_lctx(lctx);
        // All approximations, so that the auxiliary type is defeq to the original one (`fullApproxDefEq`).
        if !self.m.full_approx_def_eq(mt2, mt)? {
            let (a, b) = (self.m.instantiate_mvars(mt2), self.m.instantiate_mvars(mt));
            return self.throw_msg(crate::md!["Type mismatch: Alternative ", MsgData::HasTypeButIsExpected(a, b)]);
        }
        let mut xs: Vec<Expr> = decls.iter().map(|&x| self.m.st().fvar(x)).collect();
        xs.extend(eqs);
        let rhs = if xs.is_empty() {
            // `mkSimpleThunk`: `fun (_ : Unit) => rhs`.
            let unit = self.mk_const_app("Unit", &[], &[]);
            let x = self.m.n("_");
            let b = self.m.st().lift_loose(rhs, 0, 1);
            self.m.st().lam(x, BI::Default, unit, b)
        } else {
            self.m.mk_lambda(&xs, rhs)?
        };
        Ok((AltLhs { reference: alt.lhs.clone(), fvar_decls: decls, patterns: pats }, rhs))
    }

    /// Lean's `withEqs`: `h : discr = pattern` for each discriminant named `h :`.
    pub(super) fn alt_eqs(&mut self, discrs: &[Discr], pats: &[Pattern]) -> R<Vec<Expr>> {
        let mut out = Vec::new();
        for (d, p) in discrs.iter().zip(pats) {
            if let Some(h) = d.h {
                let pe = self.pattern_expr(p);
                let t = self.mk_eq_heq(d.expr, pe)?;
                out.push(self.m.push_local(h, t, None, BI::Default, false));
            }
        }
        Ok(out)
    }

    /// Lean's `checkNumPatterns`: a missing pattern becomes a hole after the diagnostic.
    pub(super) fn check_num_patterns(&mut self, pats: &[Syntax], expected: usize) -> R<Vec<Syntax>> {
        let actual = pats.len();
        if actual == expected {
            return Ok(pats.to_vec());
        }
        let kind = if actual < expected { "Not enough" } else { "Too many" };
        let shown = pats.iter().map(|p| p.text(&self.m.st_ref().names)).collect::<Vec<_>>().join(", ");
        let text = format!("{kind} patterns in match alternative: Expected {expected}, but found {actual}:\n  {shown}");
        let base = crate::meta::Msg::PatternCount { expected, patterns: pats.to_vec() };
        let message = self.structured_message(text, base);
        let reference = self.get_ref().clone();
        if actual > expected {
            return Err(crate::meta::Ex::error(message));
        }
        self.log_at(&reference, super::log::Severity::Error, message)?;
        let mut pats = pats.to_vec();
        pats.resize(expected, self.hole());
        Ok(pats)
    }

    pub(super) fn with_pattern_elab_config<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let pattern = std::mem::replace(&mut self.in_pattern, true);
        let recover = std::mem::replace(&mut self.err_to_sorry, false);
        let result = f(self);
        self.err_to_sorry = recover;
        self.in_pattern = pattern;
        result
    }

    /// Lean's `elabPatterns`: each pattern elaborated in pattern mode against the match type's next domain.
    pub(super) fn elab_patterns(&mut self, stxs: &[Syntax], num_discrs: usize, match_type: Expr) -> R<(Vec<Expr>, Expr)> {
        let stxs = self.check_num_patterns(stxs, num_discrs)?;
        let mut mt = match_type;
        let mut out = Vec::with_capacity(num_discrs);
        for (idx, p) in stxs.iter().enumerate() {
            mt = self.m.whnf(mt)?;
            let E::Pi(_, _, d, b) = self.m.st_ref().get(mt) else {
                return err(format!("Failed to elaborate match expression: Inferred {idx} discriminants, but more were found"));
            };
            let saved = self.save_elab();
            let r = self.with_synthesize(|me| me.with_pattern_elab_config(|me| me.elab_ensuring(p, Some(d))));
            let e = match r {
                Ok(e) => e,
                Err(ex) => {
                    self.restore_elab(&saved);
                    self.messages = Default::default();
                    let retry = self.with_pattern_elab_config(|me| {
                        let expected = me.erase_indices(d)?;
                        let e = me.with_synthesize(|me| me.elab(p, Some(expected)))?;
                        Ok(me.m.instantiate_mvars(e))
                    });
                    let path = match retry {
                        Ok(e) => self.has_errors().and_then(|errors| if errors { Ok(None) } else { self.find_discr_refinement_path(e, d) }),
                        _ => Ok(None),
                    };
                    self.restore_elab(&saved);
                    if let Ok(Some(path)) = path {
                        self.pattern_refinement = Some((idx, path));
                    }
                    return Err(ex);
                }
            };
            mt = self.m.st().instantiate1(b, e);
            out.push(e);
        }
        Ok((out, mt))
    }

    // `ToDepElimPattern`.

    /// Lean's `ToDepElimPattern.main`: the patterns normalized, their variables (explicit ones and the metavariables
    /// left for implicit ones) redeclared in dependency order, and the patterns as `Pattern`s over them.
    pub(super) fn to_dep_elim_patterns(&mut self, explicit: &[u32], ps: &[Expr], match_type: Expr) -> R<(Vec<u32>, Vec<Pattern>, Expr)> {
        let mut st = DepElim { explicit: explicit.to_vec(), vars: Vec::new() };
        let mut ps2 = Vec::new();
        for &p in ps {
            ps2.push(self.dep_normalize(&mut st, p, Name::ANON)?);
        }
        let vars = self.dep_top_sort(&st.vars);
        for &x in explicit {
            let xe = self.m.st().fvar(x);
            if !vars.contains(&xe) {
                let mut shown = Vec::with_capacity(2 * ps2.len());
                for (i, &p) in ps2.iter().enumerate() {
                    if i > 0 { shown.push(MsgData::from("\n\n")); }
                    shown.push(MsgData::Expr(p));
                }
                return self.with_in_pattern(|me| me.throw_msg(crate::md![
                    "Invalid pattern(s): `", xe,
                    "` is an explicit pattern variable, but it only occurs in positions that are inaccessible to pattern matching:",
                    MsgData::indent_d(MsgData::Compose(shown)),
                ]));
            }
        }
        // Infer names right to left so a variable gets its name from the pattern before its indices.
        let mut names = Vec::new();
        for &p in ps2.iter().rev() {
            let p = self.erase_pattern_refs(p);
            self.set_mvar_user_names_at(p, &vars, &mut names, &mut std::collections::HashSet::new())?;
        }
        // Check the packed telescope without the original explicit pattern variables in scope.
        let mut packed = match_type;
        for &p in &ps2 {
            packed = self.mk_app_m("PProd.mk", &[packed, p])?;
        }
        use crate::meta::binding::{BindingOpts, Bound};
        let bounds: Vec<Bound> = vars.iter().map(|&v| match self.m.st_ref().get(v) {
            E::FVar(x) => Bound::FVar(x),
            E::MVar(m) => Bound::MVar(m),
            _ => unreachable!("a pattern variable is a free variable or a metavariable"),
        }).collect();
        let mut fresh = Vec::new();
        for (&v, &bound) in vars.iter().zip(&bounds).rev() {
            if matches!(bound, Bound::MVar(m) if self.m.mdecl(m).user_name.is_anon()) {
                // The inferred names are only used during abstraction. Bind from the right,
                // taking a new macro scope only for a metavariable that still has no name.
                let name = names.iter().find(|&&(var, _)| var == v).map(|&(_, name)| name);
                fresh.push(name.unwrap_or_else(|| self.macro_scoped("x")));
            }
        }
        let opts = BindingOpts {
            lambda: true, used_only: false, used_let_only: true, eta_reduce: false, generalize_nondep: true, mvar_bi: BI::Default,
        };
        let mut packed = self.m.mk_binding_vars(&bounds, packed, opts, &fresh)?;
        let base = self.m.ctx_erase(self.m.lctx(), explicit);
        self.m.set_lctx(base);
        self.m.check(packed)?;

        // Unpack the checked expression, reusing its binder names and instantiating their types in order.
        let mut decls = Vec::with_capacity(bounds.len());
        while let E::Lam(name, _, ty, body) = self.m.st_ref().get(packed) {
            let ty = self.m.instantiate_mvars(ty);
            let ty = self.erase_pattern_annotations(ty);
            let x = self.m.push_binder(name, ty, None, BI::Default, false);
            decls.push(self.m.fvar_id(x));
            packed = self.m.st().instantiate1(body, x);
        }
        let mut pats = Vec::with_capacity(ps2.len());
        for _ in &ps2 {
            let (_, args) = self.m.st_ref().app_args(packed);
            let [_, _, previous, pattern] = *args else { unreachable!("a packed pattern is a PProd.mk") };
            pats.push(pattern);
            packed = previous;
        }
        let pats = pats.into_iter().rev().map(|pattern| {
            let pattern = self.m.instantiate_mvars(pattern);
            let pattern = self.save_pattern_info(pattern, false)?;
            self.dep_to_pattern(pattern)
        }).collect::<R<Vec<_>>>()?;
        let mt = self.m.instantiate_mvars(packed);
        let mt = self.erase_pattern_annotations(mt);
        Ok((decls, pats, mt))
    }

    /// `savePatternInfo`: restore term info in the pattern variables' context and remove its source annotations.
    fn save_pattern_info(&mut self, e: Expr, inaccessible: bool) -> R<Expr> {
        use super::info_tree::Elaborator;
        match self.m.st_ref().get(e) {
            E::MData(kv, b) => {
                let key = self.m.k().pattern_ref;
                if let Some(crate::expr::KVal::Syntax(stx)) = self.m.st_ref().kv_get(kv, key) {
                    if !self.info.enabled {
                        return self.save_pattern_info(b, inaccessible);
                    }
                    let stx = stx.clone().to_syntax(&mut self.m.st().names);
                    return self.with_info_context(
                        |me| me.save_pattern_info(b, inaccessible),
                        |me, &p| me.mk_term_info(Elaborator::Anonymous, &stx, p, None, None,
                            !inaccessible && matches!(me.m.st_ref().get(p), E::FVar(_))),
                        |me| me.mk_partial_term_info(Elaborator::Anonymous, &stx, None, None),
                    );
                }
                let inaccessible = inaccessible || self.inaccessible_of(e).is_some();
                let b = self.save_pattern_info(b, inaccessible)?;
                Ok(self.m.st().mdata(kv, b))
            }
            E::App(f, a) => {
                let f = self.save_pattern_info(f, inaccessible)?;
                let a = self.save_pattern_info(a, inaccessible)?;
                Ok(self.m.st().app(f, a))
            }
            E::Proj(n, i, x) => {
                let x = self.save_pattern_info(x, inaccessible)?;
                Ok(self.m.st().mk(E::Proj(n, i, x)))
            }
            k @ (E::Lam(n, _, t, b) | E::Pi(n, _, t, b) | E::Let(n, t, _, b, _)) => {
                let t = self.save_pattern_info(t, inaccessible)?;
                let (bi, v, nd) = match k {
                    E::Pi(_, bi, _, _) | E::Lam(_, bi, _, _) => (bi, None, false),
                    E::Let(_, _, v, _, nd) => (BI::Default, Some(self.save_pattern_info(v, inaccessible)?), nd),
                    _ => unreachable!(),
                };
                let saved = self.m.lctx();
                let x = self.m.push_local(n, t, v, bi, nd);
                let b = self.m.st().instantiate1(b, x);
                let result = self.save_pattern_info(b, inaccessible).and_then(|b| {
                    match k {
                        E::Pi(..) => self.m.mk_forall(&[x], b),
                        E::Let(..) => {
                            let id = self.m.fvar_id(x);
                            self.m.mk_let_fvars(&[id], b, true)
                        }
                        _ => self.m.mk_lambda(&[x], b),
                    }
                });
                self.m.set_lctx(saved);
                result
            }
            _ => Ok(e),
        }
    }

    fn erase_pattern_refs(&mut self, e: Expr) -> Expr {
        let key = self.m.k().pattern_ref;
        fn erase(st: &mut crate::env::Store, key: Name, e: Expr) -> Expr {
            if st.ex.flags(e) & crate::expr::F_MDATA == 0 { return e; }
            st.replace(e, &mut |st, e, _| {
                if st.ex.flags(e) & crate::expr::F_MDATA == 0 {
                    return Some(e);
                }
                match st.get(e) {
                    E::MData(kv, b) if matches!(st.kv_get(kv, key), Some(crate::expr::KVal::Syntax(_))) =>
                        Some(erase(st, key, b)),
                    _ => None,
                }
            })
        }
        erase(self.m.st(), key, e)
    }

    /// `e` with its metavariables instantiated and the pattern variables, free variables (`s`) and metavariables
    /// (`ms`), replaced by the alternative's.
    pub(super) fn unpack_mvars(&mut self, ms: &rustc_hash::FxHashMap<u32, Expr>, e: Expr) -> Expr {
        if ms.is_empty() || !self.m.st_ref().ex.has_mvar(e) {
            return e;
        }
        let e = self.m.st().replace(e, &mut |st, x, _| match st.get(x) {
            E::MVar(m) => ms.get(&m).copied(),
            _ => None,
        });
        self.m.instantiate_mvars(e)
    }

    /// Lean's `setMVarUserNamesAt`: a pattern variable left as an unnamed metavariable, an argument of an
    /// application `f … ?m`, takes the name of `f`'s parameter there (with a fresh macro scope), the first such
    /// application found naming it.
    pub(super) fn set_mvar_user_names_at(&mut self, e: Expr, targets: &[Expr], names: &mut Vec<(Expr, Name)>, seen: &mut std::collections::HashSet<Expr>) -> R<()> {
        let e = self.m.instantiate_mvars(e);
        if !seen.insert(e) {
            return Ok(());
        }
        match self.m.st_ref().get(e) {
            E::App(f, a) => {
                let (head, args) = self.m.st().app_args(e);
                for (i, &arg) in args.iter().enumerate() {
                    let E::MVar(m) = self.m.st_ref().get(arg) else { continue };
                    if !targets.contains(&arg) || !self.m.mdecl(m).user_name.is_anon() || names.iter().any(|&(y, _)| y == arg) {
                        continue;
                    }
                    // `forallBoundedTelescope (← inferType f) (some (i+1))`.
                    let mut t = self.m.infer(head)?;
                    let mut param = None;
                    for j in 0..=i {
                        if !matches!(self.m.st_ref().get(t), E::Pi(..)) {
                            t = self.m.whnf(t)?;
                        }
                        let E::Pi(x, _, _, b) = self.m.st_ref().get(t) else { break };
                        if j == i {
                            param = Some(x);
                            break;
                        }
                        t = self.m.st().instantiate1(b, args[j]);
                    }
                    if let Some(x) = param {
                        let n = self.inaccessible(x);
                        names.push((arg, n));
                    }
                }
                self.set_mvar_user_names_at(f, targets, names, seen)?;
                self.set_mvar_user_names_at(a, targets, names, seen)
            }
            E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => {
                self.set_mvar_user_names_at(d, targets, names, seen)?;
                self.set_mvar_user_names_at(b, targets, names, seen)
            }
            E::Let(_, t, v, b, _) => {
                self.set_mvar_user_names_at(t, targets, names, seen)?;
                self.set_mvar_user_names_at(v, targets, names, seen)?;
                self.set_mvar_user_names_at(b, targets, names, seen)
            }
            E::MData(_, x) | E::Proj(_, _, x) => self.set_mvar_user_names_at(x, targets, names, seen),
            _ => Ok(()),
        }
    }

    fn inaccessible_of(&mut self, e: Expr) -> Option<Expr> {
        self.annotation_of("_inaccessible", e)
    }
    fn annotation_of(&mut self, kind: &str, e: Expr) -> Option<Expr> {
        let k = self.m.n(kind);
        self.annotation(k, e)
    }
    /// Lean's `withInPattern`: `f` with the `_inPattern` option, with which the delaborator shows inaccessible terms
    /// as `.(e)`.
    pub(crate) fn with_in_pattern<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        self.scope.options.push(("_inPattern".into(), "true".into()));
        let r = f(self);
        self.scope.options.pop();
        r
    }

    fn mk_inaccessible(&mut self, e: Expr) -> Expr {
        let k = self.m.n("_inaccessible");
        self.mk_annotation(k, e)
    }

    /// `eraseInaccessibleAnnotations` and `erasePatternRefAnnotations`.
    fn erase_pattern_annotations(&mut self, e: Expr) -> Expr {
        let e = self.erase_pattern_refs(e);
        self.erase_inaccessible(e)
    }

    /// `eraseInaccessibleAnnotations`: every subterm's (`Core.transform`), `let`s and projections included.
    fn erase_inaccessible(&mut self, e: Expr) -> Expr {
        let key = self.m.n("_inaccessible");
        fn erase(st: &mut crate::env::Store, key: Name, e: Expr) -> Expr {
            if st.ex.flags(e) & crate::expr::F_MDATA == 0 { return e; }
            st.replace(e, &mut |st, e, _| {
                if st.ex.flags(e) & crate::expr::F_MDATA == 0 {
                    return Some(e);
                }
                match st.get(e) {
                    E::MData(kv, b) if matches!(st.kv_entries(kv), [(k, crate::expr::KVal::Bool(true))] if *k == key) =>
                        Some(erase(st, key, b)),
                    _ => None,
                }
            })
        }
        erase(self.m.st(), key, e)
    }

    /// `Match.isNamedPattern?`: `namedPattern α x p h`.
    fn named_pattern_args(&mut self, e: Expr) -> Option<Vec<Expr>> {
        let (f, args) = self.m.st_ref().app_args(e);
        let np = self.m.n("namedPattern");
        (self.m.st_ref().const_name(f) == Some(np) && args.len() == 4).then(|| args.to_vec())
    }

    /// Lean's `arrayLit?` and `listLit?`: recognize literal applications through metadata on their spines.
    pub(super) fn array_lit(&mut self, e: Expr) -> Option<(Expr, Vec<Expr>)> {
        let (to_array, cons, nil) = (self.m.n("List.toArray"), self.m.n("List.cons"), self.m.n("List.nil"));
        let store = self.m.st_ref();
        let peel = |mut e| loop {
            match store.get(e) {
                E::MData(_, inner) => e = inner,
                result => break result,
            }
        };
        let E::App(f, mut list) = peel(e) else { return None };
        let E::App(f, _) = peel(f) else { return None };
        if !matches!(peel(f), E::Const(c, _) if c == to_array) {
            return None;
        }
        let mut elements = Vec::new();
        loop {
            let E::App(head, tail) = peel(list) else { return None };
            match peel(head) {
                E::Const(c, _) if c == nil => return Some((tail, elements)),
                E::App(head, element) => {
                    let E::App(head, _) = peel(head) else { return None };
                    if !matches!(peel(head), E::Const(c, _) if c == cons) {
                        return None;
                    }
                    elements.push(element);
                    list = tail;
                }
                _ => return None,
            }
        }
    }

    fn is_explicit_pattern_var(&self, st: &DepElim, e: Expr) -> bool {
        matches!(self.m.st_ref().get(e), E::FVar(x) if st.explicit.contains(&x))
    }

    /// Lean's `ToDepElimPattern.normalize`: where the inaccessible annotations go, and the pattern variables
    /// (explicit variables and the metavariables left) collected.
    fn dep_normalize(&mut self, st: &mut DepElim, e: Expr, user_name: Name) -> R<Expr> {
        if let Some(x) = self.inaccessible_of(e) {
            return self.dep_process_inaccessible(st, x, user_name);
        }
        if let E::MData(kv, b) = self.m.st_ref().get(e)
            && matches!(self.m.st_ref().kv_get(kv, self.m.k().pattern_ref), Some(crate::expr::KVal::Syntax(_)))
        {
            let b = self.dep_normalize(st, b, user_name)?;
            if let E::MData(inner, _) = self.m.st_ref().get(b)
                && matches!(self.m.st_ref().kv_get(inner, self.m.k().pattern_ref), Some(crate::expr::KVal::Syntax(_)))
            {
                return Ok(b);
            }
            return Ok(self.m.st().mdata(kv, b));
        }
        if let Some((t, xs)) = self.array_lit(e) {
            let mut ys = Vec::new();
            for x in xs {
                ys.push(self.dep_normalize(st, x, user_name)?);
            }
            return Ok(self.mk_array_lit_pub(t, &ys));
        }
        if let Some(args) = self.named_pattern_args(e) {
            let (x, p, h) = (args[1], args[2], args[3]);
            let (xs, hs) = (self.m.st().strip_mdata(x), self.m.st().strip_mdata(h));
            if !matches!(self.m.st_ref().get(xs), E::FVar(_)) || !matches!(self.m.st_ref().get(hs), E::FVar(_)) {
                return err("Unexpected occurrence of auxiliary declaration 'namedPattern'");
            }
            self.dep_add_var(st, xs);
            let p = self.dep_normalize(st, p, user_name)?;
            self.dep_add_var(st, hs);
            let (f, _) = self.m.st_ref().app_args(e);
            return Ok(self.m.st().apps(f, &[args[0], x, p, h]));
        }
        if self.is_match_value(e)? {
            return Ok(e);
        }
        if let E::FVar(_) = self.m.st_ref().get(e) {
            return if self.is_explicit_pattern_var(st, e) { Ok(self.dep_process_var(st, e, user_name)) } else { Ok(self.mk_inaccessible(e)) };
        }
        let (h, _) = self.m.st_ref().app_args(e);
        if let E::MVar(m) = self.m.st_ref().get(h) {
            let user_name = if user_name.is_anon() { self.m.mdecl(m).user_name } else { user_name };
            let e2 = self.m.instantiate_mvars(e);
            if e2 != e {
                return self.dep_normalize(st, e2, user_name);
            }
            if matches!(self.m.st_ref().get(e), E::MVar(_)) {
                return Ok(self.dep_process_var(st, e, user_name));
            }
            return self.throw_msg(crate::md!["Invalid pattern", MsgData::Indent(e)]);
        }
        let e2 = self.whnf_preserving_pattern_refs(e)?;
        if e2 != e {
            return self.dep_normalize(st, e2, user_name);
        }
        let Some(c) = self.m.st_ref().const_name(h) else {
            let e2 = self.m.instantiate_mvars(e);
            let e2 = self.erase_inaccessible(e2);
            return Ok(self.mk_inaccessible(e2));
        };
        let Some(Kind::Ctor { nparams, nfields, .. }) = self.m.const_kind(c).cloned() else {
            let e2 = self.m.instantiate_mvars(e);
            let e2 = self.erase_inaccessible(e2);
            return Ok(self.mk_inaccessible(e2));
        };
        let args = self.m.st_ref().app_args(e).1.to_vec();
        if args.len() != (nparams + nfields) as usize {
            return self.throw_msg(crate::md!["Invalid pattern", MsgData::Indent(e)]);
        }
        let mut new_args = Vec::new();
        for (i, &a) in args.iter().enumerate() {
            new_args.push(if i < nparams as usize { self.m.instantiate_mvars(a) } else { self.dep_normalize(st, a, user_name)? });
        }
        Ok(self.m.st().apps(h, &new_args))
    }

    /// Keep references on surviving subterms when reduction exposes a match pattern.
    fn whnf_preserving_pattern_refs(&mut self, e: Expr) -> R<Expr> {
        let whnf = self.m.whnf(e)?;
        if whnf == e || self.m.st_ref().ex.flags(e) & crate::expr::F_MDATA == 0 || self.m.is_constructor_app(whnf).is_some() {
            return Ok(whnf);
        }
        let key = self.m.k().pattern_ref;
        let mut refs = rustc_hash::FxHashMap::default();
        self.m.st().replace(e, &mut |st, x, _| {
            if st.ex.flags(x) & crate::expr::F_MDATA == 0 { return Some(x); }
            if let E::MData(kv, b) = st.get(x)
                && matches!(st.kv_get(kv, key), Some(crate::expr::KVal::Syntax(_)))
            {
                refs.insert(b, x);
            }
            None
        });
        if refs.is_empty() { return Ok(whnf); }
        Ok(self.m.st().replace(whnf, &mut |st, x, _| {
            if let E::MData(kv, _) = st.get(x)
                && matches!(st.kv_get(kv, key), Some(crate::expr::KVal::Syntax(_)))
            {
                return Some(x);
            }
            refs.get(&x).copied()
        }))
    }

    fn dep_add_var(&mut self, st: &mut DepElim, e: Expr) {
        if !st.vars.contains(&e) {
            st.vars.push(e);
        }
    }

    fn dep_process_var(&mut self, st: &mut DepElim, e: Expr, user_name: Name) -> Expr {
        let bare = self.erase_pattern_refs(e);
        if st.vars.contains(&bare) {
            let e2 = self.erase_inaccessible(e);
            return self.mk_inaccessible(e2);
        }
        // A named pattern hole can be assigned to an unnamed implicit field.
        // Keep its outer name when abstracting the field as a pattern variable.
        if let E::MVar(m) = self.m.st_ref().get(bare)
            && !user_name.is_anon() && self.m.mdecl(m).user_name != user_name
        {
            self.m.set_mvar_user_name(m, user_name);
        }
        st.vars.push(bare);
        e
    }

    fn dep_process_inaccessible(&mut self, st: &mut DepElim, e: Expr, user_name: Name) -> R<Expr> {
        let bare = self.erase_pattern_refs(e);
        if let E::FVar(_) = self.m.st_ref().get(bare) {
            return Ok(if self.is_explicit_pattern_var(st, bare) { self.dep_process_var(st, e, user_name) } else { self.mk_inaccessible(e) });
        }
        let (h, _) = self.m.st_ref().app_args(bare);
        if let E::MVar(m) = self.m.st_ref().get(h) {
            let user_name = if user_name.is_anon() { self.m.mdecl(m).user_name } else { user_name };
            let e2 = self.m.instantiate_mvars(bare);
            if e2 != bare {
                return self.dep_process_inaccessible(st, e2, user_name);
            }
            if matches!(self.m.st_ref().get(bare), E::MVar(_)) {
                return Ok(self.dep_process_var(st, bare, user_name));
            }
            return self.throw_msg(crate::md!["Invalid pattern", MsgData::Indent(e)]);
        }
        let e2 = self.m.instantiate_mvars(e);
        let e2 = self.erase_inaccessible(e2);
        Ok(self.mk_inaccessible(e2))
    }

    /// Lean's `topSort`: the pattern variables ordered so that each comes after those its type mentions.
    fn dep_top_sort(&mut self, vars: &[Expr]) -> Vec<Expr> {
        let mut out = Vec::new();
        let mut visited = rustc_hash::FxHashSet::default();
        for &v in vars {
            self.top_visit(v, vars, &mut visited, &mut out);
        }
        out
    }
    fn top_visit(&mut self, e: Expr, vars: &[Expr], visited: &mut rustc_hash::FxHashSet<Expr>, out: &mut Vec<Expr>) {
        match self.m.st_ref().get(e) {
            E::Proj(_, _, x) | E::MData(_, x) => self.top_visit(x, vars, visited, out),
            E::Pi(_, _, d, b) | E::Lam(_, _, d, b) => {
                self.top_visit(d, vars, visited, out);
                self.top_visit(b, vars, visited, out);
            }
            E::Let(_, t, v, b, _) => {
                self.top_visit(t, vars, visited, out);
                self.top_visit(v, vars, visited, out);
                self.top_visit(b, vars, visited, out);
            }
            E::App(f, a) => {
                self.top_visit(f, vars, visited, out);
                self.top_visit(a, vars, visited, out);
            }
            E::MVar(m) => {
                let v = self.m.instantiate_mvars(e);
                if !matches!(self.m.st_ref().get(v), E::MVar(_)) {
                    self.top_visit(v, vars, visited, out);
                } else if vars.contains(&e) && visited.insert(e) {
                    let t = self.m.mdecl(m).ty;
                    self.top_visit(t, vars, visited, out);
                    out.push(e);
                }
            }
            E::FVar(x) => {
                if vars.contains(&e) && visited.insert(e) {
                    let t = self.m.fdecl(x).ty;
                    self.top_visit(t, vars, visited, out);
                    out.push(e);
                }
            }
            _ => {}
        }
    }

    /// `ToDepElimPattern.toPattern`.
    fn dep_to_pattern(&mut self, e: Expr) -> R<Pattern> {
        if let Some(x) = self.inaccessible_of(e) {
            return Ok(Pattern::Inaccessible(x));
        }
        if let Some((t, xs)) = self.array_lit(e) {
            let mut ps = Vec::new();
            for x in xs {
                ps.push(self.dep_to_pattern(x)?);
            }
            return Ok(Pattern::ArrayLit(t, ps));
        }
        if let Some(args) = self.named_pattern_args(e) {
            let p = self.dep_to_pattern(args[2])?;
            return match (self.m.st_ref().get(args[1]), self.m.st_ref().get(args[3])) {
                (E::FVar(x), E::FVar(h)) => Ok(Pattern::As(x, Box::new(p), h)),
                _ => err("Unexpected occurrence of auxiliary declaration 'namedPattern'"),
            };
        }
        if self.is_match_value(e)? {
            return Ok(Pattern::Val(self.norm_lit_value(e)?));
        }
        if let E::FVar(x) = self.m.st_ref().get(e) {
            return Ok(Pattern::Var(x));
        }
        let (h, args) = self.m.st_ref().app_args(e);
        let args = args.to_vec();
        let E::Const(c, us) = self.m.st_ref().get(h) else { return self.throw_msg(crate::md!["Invalid pattern ", e]) };
        let Some(Kind::Ctor { nparams, .. }) = self.m.const_kind(c).cloned() else { return self.throw_msg(crate::md!["Invalid pattern ", e]) };
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        let params = args[..nparams as usize].iter().map(|&p| self.m.instantiate_mvars(p)).collect();
        let mut fields = Vec::new();
        for &a in &args[nparams as usize..] {
            fields.push(self.dep_to_pattern(a)?);
        }
        Ok(Pattern::Ctor(c, us, params, fields))
    }
}
