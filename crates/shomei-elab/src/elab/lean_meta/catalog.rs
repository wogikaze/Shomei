//! Commands of libraries whose definitions are code and whose meaning Shomei knows (`language/catalog.md`), and what
//! Shomei does to a declaration before it elaborates it.
use super::*;
use crate::meta::R;
use crate::parse::stx::{Info, Stx};

fn node(names: &crate::name::Names, kind: &str, args: Vec<Stx>) -> Stx {
    Stx::Node(Info::None, names.of(kind), args.into())
}

fn atom(text: &str) -> Stx {
    Stx::Atom(Info::None, text.into())
}

fn kind_is(names: &crate::name::Names, stx: &Stx, kind: &str) -> bool {
    stx.node_kind() == Some(names.of(kind))
}

/// Mathlib's `lemma` (`Mathlib/Tactic/Lemma.lean`, `expandLemma`): the same declaration with `theorem`.
pub fn lemma_as_theorem(names: &crate::name::Names, stx: &Stx) -> Option<Stx> {
    if !kind_is(names, stx, "lemma") || !names.builtin_in_force(names.of("lemma")) {
        return None;
    }
    let Stx::Node(info, _, args) = stx else { return None };
    let Stx::Node(group_info, _, group) = args.get(1)? else { return None };
    let mut inner: Vec<Stx> = group.to_vec();
    let keyword = match inner.first()? {
        Stx::Atom(i, _) => Stx::Atom(*i, "theorem".into()),
        _ => return None,
    };
    inner[0] = keyword;
    let theorem = Stx::Node(*group_info, names.of("Lean.Parser.Command.theorem"), inner.into());
    Some(Stx::Node(*info, names.of("Lean.Parser.Command.declaration"), vec![args[0].clone(), theorem].into()))
}

/// The theorem `stx` declares with `sorry` for its proof, when `stx` is a `theorem` (or Mathlib's `lemma`): what is
/// elaborated to get a theorem's statement without its proof.  A theorem's statement does not depend on its proof.
pub fn theorem_without_proof(names: &crate::name::Names, stx: &Stx) -> Option<Stx> {
    let as_theorem = lemma_as_theorem(names, stx);
    let stx = as_theorem.as_ref().unwrap_or(stx);
    if !kind_is(names, stx, "Lean.Parser.Command.declaration") {
        return None;
    }
    let Stx::Node(info, kind, args) = stx else { return None };
    let theorem = args.get(1)?;
    if !kind_is(names, theorem, "Lean.Parser.Command.theorem") {
        return None;
    }
    let Stx::Node(theorem_info, theorem_kind, parts) = theorem else { return None };
    // `theorem` declId declSig declVal
    if parts.len() != 4 {
        return None;
    }
    let none = || node(names, "null", Vec::new());
    let sorry = node(names, "Lean.Parser.Term.sorry", vec![atom("sorry")]);
    let suffix = node(names, "Lean.Parser.Termination.suffix", vec![none(), none()]);
    let value = node(names, "Lean.Parser.Command.declValSimple", vec![atom(":="), sorry, suffix, none()]);
    let mut parts: Vec<Stx> = parts.to_vec();
    parts[3] = value;
    let theorem = Stx::Node(*theorem_info, *theorem_kind, parts.into());
    Some(Stx::Node(*info, *kind, vec![args[0].clone(), theorem].into()))
}

/// The theorem `stx` declares, with its proof, as a `theorem` declaration (Mathlib's `lemma` is one): what is
/// elaborated to get a theorem with the proof Shomei makes of it.
pub fn theorem_with_proof(names: &crate::name::Names, stx: &Stx) -> Option<Stx> {
    let as_theorem = lemma_as_theorem(names, stx);
    let stx = as_theorem.as_ref().unwrap_or(stx);
    if !kind_is(names, stx, "Lean.Parser.Command.declaration") {
        return None;
    }
    let theorem = stx.args().get(1)?;
    (kind_is(names, theorem, "Lean.Parser.Command.theorem") && theorem.args().len() == 4).then(|| stx.clone())
}

/// The `example` command `stx` as a theorem named `name`, when it gives a type: what is elaborated to get the
/// statement of an example, as a theorem's is.  (An example whose type is no proposition is no theorem: its
/// statement is then refused, which leaves it to the host.)
pub fn example_as_theorem(names: &crate::name::Names, stx: &Stx, name: Name) -> Option<Stx> {
    if !kind_is(names, stx, "Lean.Parser.Command.declaration") {
        return None;
    }
    let Stx::Node(info, kind, args) = stx else { return None };
    let example = args.get(1)?;
    if !kind_is(names, example, "Lean.Parser.Command.example") {
        return None;
    }
    // `example` optDeclSig declVal; optDeclSig: binders (typeSpec)?
    let Stx::Node(example_info, _, parts) = example else { return None };
    let [_, signature, value] = &parts[..] else { return None };
    let binders = signature.args().first()?.clone();
    let type_spec = signature.args().get(1)?.args().first()?.clone();
    let id = Stx::Ident(Info::None, (0, 0), name, Vec::new());
    let decl_id = node(names, "Lean.Parser.Command.declId", vec![id, node(names, "null", Vec::new())]);
    let decl_sig = node(names, "Lean.Parser.Command.declSig", vec![binders, type_spec]);
    let theorem = Stx::Node(*example_info, names.of("Lean.Parser.Command.theorem"), vec![atom("theorem"), decl_id, decl_sig, value.clone()].into());
    Some(Stx::Node(*info, *kind, vec![args[0].clone(), theorem].into()))
}

impl<C: Core> Elab<C> {
    /// The command elaborators of Lean that leap-elab leaves to interpreted Lean, by their declarations: the ones
    /// ported here.
    pub(in crate::elab) fn lean_builtin_command_syntax(&mut self, decl: &str, label: &str, _core_tactic: bool, stx: &crate::syntax::Syntax) -> R<()> {
        match decl {
            "Lean.Elab.Command.elabInclude" => self.include_command(stx),
            "Lean.Elab.Command.elabOmit" => self.omit_command(stx),
            "Lean.Elab.Command.elabSetOption" => self.set_option_command(stx),
            _ => Err(unsupported(format!("the command elaborator `{decl}` ({label})"))),
        }
    }

    /// `include ids*` (`elabInclude`): the named section variables are included in every declaration after it.
    fn include_command(&mut self, stx: &crate::syntax::Syntax) -> R<()> {
        let mut uids = Vec::new();
        for id in stx.arg(1).args() {
            let name = id.ident_name().unwrap_or(Name::ANON);
            match self.scope.vars.iter().find(|v| v.name == name) {
                Some(v) => uids.push(v.uid),
                None => {
                    let shown = self.m.st_ref().names.display(name).to_string();
                    return crate::meta::err(format!("invalid 'include', variable `{shown}` has not been declared in the current scope"));
                }
            }
        }
        self.scope.omits.retain(|u| !uids.contains(u));
        self.scope.includes.extend(uids);
        Ok(())
    }

    /// `omit omits*` (`elabOmit`): the section variables each one names (`x`, `[x : _]`) or matches by type (`[C]`) are
    /// left out of the declarations after it.
    fn omit_command(&mut self, stx: &crate::syntax::Syntax) -> R<()> {
        let omits: Vec<crate::syntax::Syntax> = stx.arg(1).args().to_vec();
        let vars = self.scope.vars.clone();
        let inst_binder = self.m.st().names.of("Lean.Parser.Term.instBinder");
        // An omit: a variable's name, or the syntax of a type to match.
        let mut by_name: Vec<Option<Name>> = Vec::with_capacity(omits.len());
        for o in &omits {
            if let Some(name) = o.ident_name() {
                by_name.push(Some(name));
            } else if o.kind() == inst_binder {
                // "[" (ident ":")? type "]"
                let named = o.arg(1);
                by_name.push((!named.args().is_empty()).then(|| named.arg(0).ident_name().unwrap_or(Name::ANON)));
            } else {
                return Err(unsupported("an `omit` of this form"));
            }
        }
        let mut used = vec![false; omits.len()];
        let mut omitted: Vec<Name> = Vec::new();
        self.reset();
        self.level_names = self.scope.univs.clone();
        let lctx = self.m.lctx();
        let result = self.with_section_vars(&vars, |me, fvars| {
            // The types the omits without a name give.
            let mut tys: Vec<Option<Expr>> = Vec::with_capacity(omits.len());
            for (o, name) in omits.iter().zip(&by_name) {
                tys.push(match name {
                    Some(_) => None,
                    None => {
                        let ty = me.elab_term(&o.arg(2), None, true, true)?;
                        me.synthesize(crate::elab::Postpone::No)?;
                        Some(me.m.instantiate_mvars(ty))
                    }
                });
            }
            for (var, fvar) in vars.iter().zip(&fvars) {
                let var_ty = me.m.infer(*fvar)?;
                let mut found = None;
                for (i, name) in by_name.iter().enumerate() {
                    let matches = match (name, tys[i]) {
                        (Some(name), _) => !var.anonymous && var.name == *name,
                        (None, Some(ty)) => {
                            let saved = me.m.save();
                            let same = me.m.is_def_eq(ty, var_ty)?;
                            me.m.restore(saved);
                            same
                        }
                        (None, None) => false,
                    };
                    if matches {
                        found = Some(i);
                        break;
                    }
                }
                if let Some(i) = found {
                    omitted.push(var.uid);
                    used[i] = true;
                }
            }
            Ok(())
        });
        self.m.set_lctx(lctx);
        result?;
        if let Some(i) = used.iter().position(|u| !u) {
            let shown = omits[i].text(&self.m.st_ref().names);
            return crate::meta::err(format!("`{}` did not match any variables in the current scope", shown.trim()));
        }
        self.scope.includes.retain(|u| !omitted.contains(u));
        self.scope.omits.extend(omitted);
        Ok(())
    }

    /// `set_option name value` (`elabSetOption`): the setting joins the scope's.
    fn set_option_command(&mut self, stx: &crate::syntax::Syntax) -> R<()> {
        let name = stx.arg(1).ident_name().unwrap_or(Name::ANON);
        let name = self.m.st_ref().names.display(name).to_string();
        // "set_option" name value: the value is the last part.
        let value = stx.args().last().cloned().unwrap_or_else(|| stx.arg(2));
        let text = match value.atom_val() {
            Some(atom) => atom.trim().to_string(),
            None => {
                // A numeral or a string literal: a node of one atom.
                let literal = value.arg(0);
                let raw = literal.atom_val().unwrap_or("").trim().to_string();
                match raw.strip_prefix('"').and_then(|r| r.strip_suffix('"')) {
                    Some(inner) => inner.to_string(),
                    None => raw,
                }
            }
        };
        self.scope.options.push((name, text));
        Ok(())
    }

    /// A term whose kind a library declares with an elaborator that is code: the ones Shomei knows.  `None`: the
    /// kind is not one of them.
    pub(in crate::elab) fn catalog_term(&mut self, stx: &crate::syntax::Syntax, expected: Option<Expr>) -> Option<R<Expr>> {
        let crate::syntax::Node::Node(kind, _) = &*stx.0 else { return None };
        let kind = self.m.st_ref().names.display(*kind).to_string();
        match kind.as_str() {
            // Mathlib's `Type*` and `Sort*` (`Mathlib/Tactic/TypeStar.lean`): a sort of a fresh universe parameter
            // `u_i`, the first not among the level names, which it joins.
            "Lean.Elab.Term.termType*" => {
                let u = self.fresh_level_param();
                let u = self.m.st().lv.succ(u);
                Some(Ok(self.m.st().sort(u)))
            }
            "Lean.Elab.Term.termSort*" => {
                let u = self.fresh_level_param();
                Some(Ok(self.m.st().sort(u)))
            }
            kind => self.mathlib_term(kind, stx, expected),
        }
    }

    /// A command whose kind a library declares with a macro or an elaborator that is code: the ones Shomei knows.
    /// `None` leaves the command to the elaborator's own handling.
    pub(in crate::elab) fn lean_meta_command(&mut self, stx: &Stx) -> Option<R<()>> {
        if let Some(theorem) = lemma_as_theorem(&self.m.st_ref().names, stx) {
            return Some(self.elab_command(&theorem));
        }
        None
    }
}
