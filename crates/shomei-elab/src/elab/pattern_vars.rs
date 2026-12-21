//! Lean's `CollectPatternVars` (`Elab/PatternVar`): the variables a `match` pattern binds, in order, and the pattern
//! rewritten for elaboration. Constructor applications (and `[match_pattern]` functions) become `@f` applied to all
//! their arguments, the inaccessible ones (parameters, implicit arguments of `[match_pattern]` functions) unprocessed;
//! holes become inaccessible holes `.(_)`, which elaborate as metavariables that become pattern variables or
//! inaccessible terms.
use super::Elab;
use crate::core::Core;
use crate::env::Kind;
use crate::expr::{BI, E};
use crate::meta::{Ex, HintSuggestion, R, err, msg_data::MsgData};
use crate::name::Name;
use crate::syntax::Syntax;

/// An argument of a constructor application in a pattern.
struct CtorArgs {
    /// The named arguments: name, value and the `(x := p)` syntax.
    named: Vec<(Name, Syntax, Syntax)>,
    args: std::collections::VecDeque<Syntax>,
    ellipsis: bool,
}

impl<C: Core> Elab<C> {
    /// Lean's `collectPatternVars` over the patterns of an alternative: the rewritten patterns and the pattern
    /// variables, identifiers in the order found.
    pub(super) fn collect_pattern_vars(&mut self, pats: &[Syntax]) -> R<(Vec<Syntax>, Vec<Syntax>)> {
        let mut vars = Vec::new();
        let mut out = Vec::new();
        for p in pats {
            out.push(self.collect_pattern(p, &mut vars)?);
        }
        Ok((out, vars))
    }

    /// Lean's `collect`, under `withRef stx`: the syntax it quotes has `stx`'s synthetic position.
    pub(super) fn collect_pattern(&mut self, stx: &Syntax, vars: &mut Vec<Syntax>) -> R<Syntax> {
        self.with_ref(stx, |me| {
            me.fresh_macro_scope();
            me.collect_pattern_at(stx, vars)
        }).map(|r| r.with_ref_info(stx.synth_info()))
    }

    fn collect_pattern_at(&mut self, stx: &Syntax, vars: &mut Vec<Syntax>) -> R<Syntax> {
        let k = stx.kind();
        let kk = &self.k;
        if stx.is_ident() {
            return self.pattern_process_id(stx, vars);
        }
        if k == kk.app {
            return self.pattern_ctor_app(stx, vars);
        }
        if k == kk.anonymous_ctor {
            let mut elems = Vec::new();
            for a in stx.arg(1).args() {
                elems.push(if a.atom_val() == Some(",") { a.clone() } else { self.collect_pattern(a, vars)? });
            }
            return Ok(stx.set_arg(1, Syntax::node(self.k.null, elems)));
        }
        if k == kk.dot_ident || k == kk.inaccessible || k == kk.str || k == kk.num || k == kk.char_lit || k == kk.scientific
            || k == kk.quoted_name || k == kk.double_quoted_name
        {
            return Ok(stx.clone());
        }
        if k == kk.hole || k == kk.synthetic_hole {
            return Ok(self.mk_inaccessible_stx(stx.clone()));
        }
        if k == kk.paren {
            return self.collect_pattern(&stx.arg(1), vars);
        }
        if k == kk.type_ascription {
            let t = self.collect_pattern(&stx.arg(1), vars)?;
            let mut args = stx.args().to_vec();
            args[1] = t;
            return Ok(Syntax::node(k, args));
        }
        if k == kk.explicit_univ {
            return self.pattern_ctor_core(&stx.arg(0), stx, CtorArgs { named: Vec::new(), args: Default::default(), ellipsis: false }, vars);
        }
        if k == kk.explicit {
            return self.pattern_ctor_core(stx, stx, CtorArgs { named: Vec::new(), args: Default::default(), ellipsis: false }, vars);
        }
        if k == kk.named_pattern {
            // `x@h:p`: `namedPattern x p h`.
            let id = stx.arg(0);
            self.pattern_process_var(&id, vars)?;
            // Without a name, the quotation `(h)`: a hygienic `h`.
            let h = if stx.arg(2).nargs() == 0 { Syntax::ident(self.macro_scoped("h")) } else { stx.arg(2).arg(0) };
            let p = self.collect_pattern(&stx.arg(3), vars)?;
            self.pattern_process_var(&h, vars)?;
            let f = Syntax::ident(self.m.n("namedPattern"));
            return Ok(Syntax::node(self.k.app, vec![f, Syntax::node(self.k.null, vec![id, p, h])]));
        }
        if k == kk.binop {
            let f = stx.arg(1);
            let Some(fname) = self.pattern_resolve_const(&f, true)? else { return self.pattern_ctor_expected(&f) };
            if !self.has_match_pattern_attr(fname) {
                return self.pattern_ctor_expected(&f);
            }
            let lhs = self.collect_pattern(&stx.arg(2), vars)?;
            let rhs = self.collect_pattern(&stx.arg(3), vars)?;
            let mut args = stx.args().to_vec();
            args[2] = lhs;
            args[3] = rhs;
            return Ok(Syntax::node(k, args));
        }
        if k == kk.unop {
            let a = self.collect_pattern(&stx.arg(2), vars)?;
            let mut args = stx.args().to_vec();
            args[2] = a;
            return Ok(Syntax::node(k, args));
        }
        if k == kk.choice {
            let alts = stx.args();
            if let Some(idx) = alts.iter().position(|a| a.kind() == self.k.struct_inst) {
                self.push_info_leaf(super::info_tree::Info::ChoiceResolution { stx: stx.clone(), chosen_alt_idx: idx });
                return self.collect_pattern(&alts[idx], vars);
            }
            let alts: Vec<Syntax> = alts.to_vec();
            let saved = vars.clone();
            let first = self.collect_pattern(&alts[0], vars)?;
            let after = vars.clone();
            let mut out = vec![first];
            for a in &alts[1..] {
                *vars = saved.clone();
                out.push(self.collect_pattern(a, vars)?);
                if vars.len() != after.len() || vars.iter().zip(&after).any(|(x, y)| x.ident_name() != y.ident_name()) {
                    return err("Invalid pattern: Overloaded notation is only allowed when all alternatives have the same set of pattern variables");
                }
            }
            *vars = after;
            return Ok(Syntax::node(k, out));
        }
        if k == kk.struct_inst {
            return self.pattern_struct_inst(stx, vars);
        }
        // Collect the syntax produced by the term's macro.
        if let Some(r) = self.lean_meta_expand_macro(stx) {
            return self.collect_pattern(&r?, vars);
        }
        err("Invalid pattern")
    }

    /// `.(e)`.
    pub(super) fn mk_inaccessible_stx(&mut self, e: Syntax) -> Syntax {
        Syntax::node(self.k.inaccessible, vec![Syntax::atom(".("), e, Syntax::atom(")")])
    }

    /// Lean's `resolveId? stx "pattern"`: the unique global constant (no projections) an identifier names.
    fn pattern_resolve_const(&mut self, id: &Syntax, with_info: bool) -> R<Option<Name>> {
        Ok(self.resolve_id(id, "pattern", with_info)?.and_then(|f| self.m.st_ref().const_name(f)))
    }

    /// `throwCtorExpected`: include visible constructor and pattern names with the requested suffix.
    fn pattern_ctor_expected<T>(&mut self, ident: &Syntax) -> R<T> {
        let message = "Invalid pattern: Expected a constructor or constant marked with `[match_pattern]`";
        let Some(suffix) = ident.ident_name().filter(|n| !n.is_anon()) else { return err(message) };
        let names = &self.m.st_ref().names;
        let mut candidates: Vec<_> = self.m.env().names_since(0).chain(self.m.aux_constants().map(|c| c.name))
            .filter(|&n| self.name_is_suffix_of(suffix, n) && !names.is_private(n))
            .filter(|&n| self.m.find(n).is_some() && (matches!(self.m.const_kind(n), Some(Kind::Ctor { .. })) || self.has_match_pattern_attr(n)))
            .collect();
        if candidates.is_empty() {
            return err(message);
        }
        candidates.sort_unstable_by(|&a, &b| crate::level::name_cmp(names, a, b));
        candidates.dedup();
        let subject = match candidates.as_slice() {
            [name] => format!("`{}`", names.display(*name)),
            _ => "one of these".into(),
        };
        let category = self.m.n("term");
        let suggestions = candidates.into_iter().map(|n| HintSuggestion::constant(category, n)).collect();
        let msg = self.with_message_hint(message.into(), ident.clone(), format!("Using {subject} would be valid:").into(), suggestions);
        Err(Ex::error(msg))
    }

    fn has_match_pattern_attr(&self, c: Name) -> bool {
        self.m.info().match_patterns.contains(&c)
    }

    /// `processId`: a constructor or `[match_pattern]` constant is a pattern, anything else a variable.
    fn pattern_process_id(&mut self, stx: &Syntax, vars: &mut Vec<Syntax>) -> R<Syntax> {
        match self.pattern_resolve_const(stx, false)? {
            None => self.pattern_process_var(stx, vars),
            Some(c) => match self.m.const_kind(c) {
                Some(Kind::Ctor { .. }) => self.pattern_ctor_core(stx, stx, CtorArgs { named: Vec::new(), args: Default::default(), ellipsis: false }, vars),
                Some(_) if self.has_match_pattern_attr(c) => {
                    self.pattern_ctor_core(stx, stx, CtorArgs { named: Vec::new(), args: Default::default(), ellipsis: false }, vars)
                }
                Some(_) => self.pattern_process_var(stx, vars),
                None => self.pattern_ctor_expected(stx),
            },
        }
    }

    /// `processVar`: an atomic identifier, not used before in the patterns.
    fn pattern_process_var(&mut self, id: &Syntax, vars: &mut Vec<Syntax>) -> R<Syntax> {
        let Some(n) = id.ident_name() else { return err("Invalid pattern variable: Identifier expected") };
        let base = self.m.st().names.erase_macro_scopes(n);
        if self.m.st_ref().names.num_parts(base) != 1 {
            return err(format!("Invalid pattern variable: Variable name must be atomic, but `{}` has multiple components", self.m.st_ref().names.display(n)));
        }
        if vars.iter().any(|v| v.ident_name() == Some(n)) {
            return err(format!("Invalid pattern variable: Variable name `{}` was already used", self.m.st_ref().names.display(n)));
        }
        vars.push(id.clone());
        Ok(id.clone())
    }

    /// `processCtorApp`: `f args` in a pattern.
    fn pattern_ctor_app(&mut self, stx: &Syntax, vars: &mut Vec<Syntax>) -> R<Syntax> {
        let f = stx.arg(0);
        let mut ca = CtorArgs { named: Vec::new(), args: Default::default(), ellipsis: false };
        for a in stx.arg(1).args() {
            if a.kind() == self.k.named_argument {
                // `expandArgs`: the name without macro scopes.
                let n = a.arg(1).ident_name().map_or(Name::ANON, |n| self.m.st_ref().names.erase_macro_scopes(n));
                ca.named.push((n, a.arg(3), a.clone()));
            } else if a.kind() == self.k.ellipsis {
                ca.ellipsis = true;
            } else {
                ca.args.push_back(a.clone());
            }
        }
        if f.kind() == self.k.dot_ident {
            let mut out = Vec::new();
            for (_, v, r) in std::mem::take(&mut ca.named) {
                let v = self.collect_pattern(&v, vars)?;
                // `ref[1]` stays original for the named-argument hints.
                out.push(Syntax::node(self.k.named_argument, vec![Syntax::atom("("), r.arg(1), Syntax::atom(":="), v, Syntax::atom(")")]));
            }
            for a in std::mem::take(&mut ca.args) {
                out.push(self.collect_pattern(&a, vars)?);
            }
            if ca.ellipsis {
                out.push(Syntax::node(self.k.ellipsis, vec![Syntax::atom("..")]));
            }
            return Ok(Syntax::node(self.k.app, vec![f, Syntax::node(self.k.null, out)]));
        }
        self.pattern_ctor_core(&f, stx, ca, vars)
    }

    /// `processCtorAppCore`: `@f` applied to every parameter of `f`, an argument given or a hole, the accessible ones
    /// collected.
    fn pattern_ctor_core(&mut self, f: &Syntax, _stx: &Syntax, mut ca: CtorArgs, vars: &mut Vec<Syntax>) -> R<Syntax> {
        let (fid, explicit) = if f.is_ident() {
            (f.clone(), false)
        } else if f.kind() == self.k.explicit {
            (f.arg(1), true)
        } else {
            return self.throw_msg(MsgData::Compose(vec![MsgData::Text("Invalid pattern: Expected an identifier in function position, but found".into()), MsgData::indent_d(MsgData::Syntax(f.clone()))]));
        };
        let Some(fname) = self.pattern_resolve_const(&fid, true)? else { return self.pattern_ctor_expected(&fid) };
        let Some(c) = self.m.find(fname) else { return self.pattern_ctor_expected(&fid) };
        let fty = c.ty;
        let ctor_params = match self.m.const_kind(fname) {
            Some(Kind::Ctor { nparams, .. }) => Some(*nparams as usize),
            _ if self.has_match_pattern_attr(fname) => None,
            _ => return self.pattern_ctor_expected(&fid),
        };
        let saved = self.m.lctx();
        let mut params: Vec<(Name, BI)> = Vec::new();
        let mut t = fty;
        loop {
            if !matches!(self.m.st_ref().get(t), E::Pi(..)) {
                let w = self.m.whnf(t)?;
                if !matches!(self.m.st_ref().get(w), E::Pi(..)) {
                    break;
                }
                t = w;
            }
            let E::Pi(n, bi, d, b) = self.m.st_ref().get(t) else { unreachable!() };
            params.push((n, bi));
            let x = self.m.push_local(n, d, None, bi, false);
            t = self.m.st().instantiate1(b, x);
        }
        self.m.set_lctx(saved);
        let mut new_args = Vec::new();
        let mut used: Vec<Name> = Vec::new();
        for (i, &(pn, bi)) in params.iter().enumerate() {
            let accessible = match ctor_params {
                Some(np) => i >= np,
                None => bi == BI::Default,
            };
            let arg = if let Some(k) = ca.named.iter().position(|(n, ..)| *n == pn) {
                used.push(pn);
                ca.named.remove(k).1
            } else if bi != BI::Default && !explicit {
                Syntax::node(self.k.hole, vec![Syntax::atom("_")])
            } else {
                match ca.args.pop_front() {
                    Some(a) => a,
                    None if ca.ellipsis => Syntax::node(self.k.hole, vec![Syntax::atom("_")]),
                    None => {
                        // `throwWrongArgCount`'s `checkNamedArgs`: the named arguments of the parameters not reached.
                        for &(n, _) in &params[i + 1..] {
                            if let Some(k) = ca.named.iter().position(|(m, ..)| *m == n) {
                                ca.named.remove(k);
                                used.push(n);
                            }
                        }
                        if !ca.named.is_empty() {
                            return self.throw_invalid_pattern_named_args(&fid, &ca, &params, used);
                        }
                        return self.throw_wrong_pattern_arg_count(&fid, explicit, &params, false);
                    }
                }
            };
            new_args.push(if accessible { self.collect_pattern(&arg, vars)? } else { arg });
        }
        // `finalize`.
        if !ca.args.is_empty() {
            return self.throw_wrong_pattern_arg_count(&fid, explicit, &params, true);
        }
        if !ca.named.is_empty() {
            return self.throw_invalid_pattern_named_args(&fid, &ca, &params, used);
        }
        let fexp = Syntax::node(self.k.explicit, vec![Syntax::atom("@"), fid]);
        if new_args.is_empty() {
            return Ok(fexp);
        }
        Ok(Syntax::node(self.k.app, vec![fexp, Syntax::node(self.k.null, new_args)]))
    }

    /// `throwWrongArgCount`.
    fn throw_wrong_pattern_arg_count<T>(&mut self, fid: &Syntax, explicit: bool, params: &[(Name, BI)], too_many: bool) -> R<T> {
        let expected = if explicit { params.len() } else { params.iter().filter(|p| p.1 == BI::Default).count() };
        let (discrepancy, kind, word) = (if too_many { "Too many" } else { "Not enough" }, if explicit { "" } else { "explicit " }, if expected == 1 { "argument" } else { "arguments" });
        let mut parts = vec![MsgData::Text(format!("Invalid pattern: {discrepancy} arguments to `")), MsgData::Syntax(fid.clone()), MsgData::Text(format!("`; expected {expected} {kind}{word}"))];
        if !too_many {
            parts.push(MsgData::Hint("To ignore all remaining arguments, use the ellipsis notation `..`".into()));
        }
        self.throw_msg(MsgData::Compose(parts))
    }

    /// `throwInvalidNamedArgs`.
    fn throw_invalid_pattern_named_args<T>(&mut self, fid: &Syntax, ca: &CtorArgs, params: &[(Name, BI)], used: Vec<Name>) -> R<T> {
        let names: Vec<Name> = ca.named.iter().map(|(n, ..)| *n).collect();
        let text = format!("Invalid argument names for function `{}`", fid.text(&self.m.st_ref().names));
        let msg = crate::meta::Msg::PatternNamedArgs {
            fun_id: fid.clone(),
            refs: ca.named.iter().map(|(.., r)| r.clone()).collect(),
            names,
            params: params.iter().map(|p| p.0).collect(),
            used,
        };
        Err(Ex::error(self.structured_message(text, msg)))
    }

    /// `{ x := p, .. }` in a pattern: the field values collected.
    fn pattern_struct_inst(&mut self, stx: &Syntax, vars: &mut Vec<Syntax>) -> R<Syntax> {
        let sources = stx.arg(1);
        if sources.nargs() > 0 {
            return self.with_ref(&sources.arg(0), |_| err("Invalid struct instance pattern: `with` is not allowed in patterns"));
        }
        let fields = stx.arg(2);
        let list = fields.arg(0);
        let mut out = Vec::new();
        for f in list.args().iter().step_by(2) {
            let rest = f.arg(1);
            let def = rest.arg(2);
            if def.kind() != self.k.struct_inst_field_def { return err("Invalid pattern"); }
            let value = self.collect_pattern(&def.arg(2), vars)?;
            out.push(f.set_arg(1, rest.set_arg(2, def.set_arg(2, value))));
        }
        let fields = fields.set_arg(0, Syntax::sep(list.kind(), out, Syntax::atom(",")));
        let mut pattern = stx.set_arg(2, fields);
        // CollectPatternVars quotes a new structure pattern around the collected fields.
        pattern.1 = stx.synth_info();
        Ok(pattern)
    }
}
