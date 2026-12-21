//! Variables introduced by `do` patterns and local declarations (Lean.Elab.Do.PatternVar).
use super::super::{Elab, syntax_cmds::quot::antiquotation_ids};
use crate::core::Core;
use crate::meta::{R, err};
use crate::syntax::{Info, Node, Syntax};

impl<C: Core> Elab<C> {
    /// Choose one collector for the whole row. Regular patterns share duplicate-variable
    /// checks across discriminants. Quotation patterns may repeat an identifier.
    pub(super) fn do_pattern_vars(&mut self, patterns: &[Syntax]) -> R<Vec<Syntax>> {
        let mut vars = Vec::new();
        if patterns.iter().all(|p| self.do_quot_pattern_vars(p, &mut vars)) {
            return Ok(vars);
        }
        vars.clear();
        for pattern in patterns {
            let p = self.expand_term_macros(pattern)?;
            self.collect_pattern(&p, &mut vars)?;
        }
        Ok(vars)
    }

    fn do_quot_pattern_vars(&mut self, p: &Syntax, vars: &mut Vec<Syntax>) -> bool {
        if p.is_ident() {
            vars.push(p.clone());
        } else if self.is_quot(p) {
            let Ok(ids) = antiquotation_ids(&mut self.m.st().names, &p.to_stx()) else { return false };
            vars.extend(ids);
        } else if p.kind() == self.k.named_pattern && p.arg(0).is_ident() && p.arg(2).nargs() == 0 {
            if !self.do_quot_pattern_vars(&p.arg(3), vars) { return false; }
            vars.push(p.arg(0));
        } else if p.kind() != self.k.hole {
            return false;
        }
        true
    }

    /// `getLetIdVars`. An anonymous declaration binds `this` with the scopes of its parser token.
    pub(super) fn do_let_id_vars(&mut self, let_id: &Syntax) -> R<Vec<Syntax>> {
        let id = let_id.arg(0);
        if id.is_ident() { return Ok(vec![id]); }
        if id.kind() == self.k.hole { return Ok(vec![]); }
        if id.kind() == self.k.hygiene_info {
            let src = id.arg(0);
            if let Some(name) = src.ident_name() {
                let (_, scopes) = self.split_macro_scopes(name);
                let this = self.m.n("this");
                let name = self.review(this, scopes);
                let info = match src.synth_info() {
                    Info::Synth { pos, end, .. } => Info::Synth { pos, end, canonical: true },
                    info => info,
                };
                return Ok(vec![Syntax::with_info(Node::Ident(name, vec![]), info)]);
            }
        }
        err(format!("Not a letId: {}", let_id.text(&self.m.st_ref().names)))
    }

    pub(super) fn do_let_decl_vars(&mut self, decl: &Syntax) -> R<Vec<Syntax>> {
        let d = decl.arg(0);
        if d.kind() == self.k.let_id_decl || d.kind() == self.k.let_eqns_decl {
            self.do_let_id_vars(&d.arg(0))
        } else if d.kind() == self.k.let_pat_decl {
            self.do_pattern_vars(&[d.arg(0)])
        } else {
            err(format!("Not a let declaration: {}", decl.text(&self.m.st_ref().names)))
        }
    }

    pub(super) fn do_let_rec_vars(&mut self, decls: &Syntax) -> R<Vec<Syntax>> {
        if decls.kind() != self.k.let_rec_decls { return err("unsupported syntax"); }
        let mut vars = Vec::new();
        for decl in decls.arg(0).args().iter().step_by(2) {
            vars.extend(self.do_let_decl_vars(&decl.arg(2))?);
        }
        Ok(vars)
    }

    pub(super) fn do_expr_pattern_vars(&mut self, pat: &Syntax) -> R<Vec<Syntax>> {
        if !pat.arg(1).is_ident() { return err("unsupported syntax"); }
        let mut vars = Vec::new();
        if let Some(alias) = pat.arg(0).args().first() {
            if !alias.is_ident() { return err("unsupported syntax"); }
            vars.push(alias.clone());
        }
        vars.extend(pat.arg(2).args().iter().filter(|id| id.is_ident()).cloned());
        Ok(vars)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::meta::Ex;
    use crate::{env::{Env, Store}, meta::Meta, name::Name};

    fn elab() -> Elab<Meta> {
        Elab::new(Meta::new(Store::empty(), Env::from_consts(Vec::new()), Default::default()))
    }

    #[test]
    fn variables_use_one_collector_for_the_whole_row() {
        let mut el = elab();
        let x = Syntax::ident(el.m.n("x"));
        let pat = Syntax::node(el.k.named_pattern, vec![x.clone(), Syntax::atom("@"), el.null(vec![]), x.clone()]);
        assert_eq!(el.do_pattern_vars(&[pat]).unwrap().len(), 2);
        let paren = Syntax::node(el.k.paren, vec![Syntax::atom("("), x.clone(), Syntax::atom(")")]);
        let result = el.do_pattern_vars(&[x, paren]);
        assert!(result.as_ref().err().and_then(Ex::error_msg).is_some_and(|msg| msg.native_text().contains("already used")));
    }

    #[test]
    fn quotation_variables_keep_the_first_choice_and_token_positions() {
        let mut el = elab();
        let x = el.m.n("x");
        let y = el.m.n("y");
        let span = Info::Synth { pos: 8, end: 9, canonical: true };
        let id = Syntax::with_info(Node::Ident(x, vec![]), span);
        let anti = el.m.n("ident.antiquot");
        let ordinary = |el: &Elab<Meta>, id| Syntax::node(anti, vec![Syntax::atom("$"), el.null(vec![]), id]);
        let choice = Syntax::node(el.k.choice, vec![ordinary(&el, id.clone()), ordinary(&el, Syntax::ident(y))]);
        let token = Syntax::node(el.m.n("token_antiquot"), vec![Syntax::atom("if"), Syntax::atom("%"), Syntax::atom("$"), Syntax::ident(y)]);
        let escaped = Syntax::node(anti, vec![Syntax::atom("$"), el.null(vec![Syntax::atom("$")]), id]);
        let quoted = Syntax::node(el.k.dynamic_quot, vec![choice, escaped, token]);
        let vars = el.do_pattern_vars(&[quoted]).unwrap();
        assert_eq!(vars.iter().filter_map(Syntax::ident_name).collect::<Vec<_>>(), [x, y]);
        assert_eq!(vars[0].1, span);
    }

    #[test]
    fn implicit_let_name_inherits_hygiene_and_source() {
        let mut el = elab();
        let scoped = el.add_scope(Name::ANON, 42);
        let span = Info::Orig { lead: 1, pos: 2, end: 5, trail: 5 };
        let token = Syntax::with_info(Node::Ident(scoped, vec![]), span);
        let id = Syntax::node(el.k.let_id, vec![Syntax::node(el.k.hygiene_info, vec![token])]);
        let vars = el.do_let_id_vars(&id).unwrap();
        let this = el.m.n("this");
        let name = el.add_scope(this, 42);
        assert_eq!(vars[0].ident_name(), Some(name));
        assert_eq!(vars[0].1, Info::Synth { pos: 2, end: 5, canonical: true });
    }
}
