//! Name resolution (Lean's `ResolveName.lean` and `resolveName`).
use crate::core::Core;
use super::{Elab, OpenDecl};
use crate::expr::Expr;
use crate::level::Level;
use crate::meta::{R, err, msg_data::MsgData};
use crate::name::{Name, Part};
use crate::syntax::{Pre, Syntax};

impl<C: Core> Elab<C> {
    /// Lean's `containsDeclOrReserved`: a constant, or a reserved name its action can realize.
    pub fn exists(&mut self, n: Name) -> bool {
        self.has_constant(n) || self.reserved_name(n).is_some()
    }

    /// `env.contains`: in an exporting scope of a `module` file, the public environment, without privately imported
    /// modules (`Environment.setExporting`). Private names are `isInaccessiblePrivateName`'s
    /// (`backward.privateInPublic`).
    pub(super) fn has_constant(&self, n: Name) -> bool {
        if self.module_file && self.exporting() && !self.m.st_ref().names.is_private(n) {
            self.m.contains_public(n)
        } else {
            self.m.contains(n)
        }
    }
    /// Lean's `checkPrivateInPublic` after resolving a private name in an exporting scope.
    fn warn_private_in_public(&mut self, name: Name) -> R<()> {
        if self.scope_option("backward.privateInPublic.warn").as_deref() != Some("false") {
            self.with_exporting(false, |elab| {
                let message = elab.message_with_const("Private declaration `", name,
                    "` accessed publicly; this is allowed only because the `backward.privateInPublic` option is enabled. \n\nDisable `backward.privateInPublic.warn` to silence this warning.");
                elab.log_at(&elab.get_ref().clone(), super::log::Severity::Warning, message)
            })?;
        }
        Ok(())
    }

    /// Lean's `isInaccessiblePrivateName`. Exporting code may admit private names under
    /// `backward.privateInPublic`; imported private names also require an effective `import all`.
    pub(super) fn is_inaccessible_private(&mut self, name: Name) -> R<bool> {
        if !self.m.st_ref().names.is_private(name) { return Ok(false); }
        // Lean's Environment.setExporting ignores the flag in a legacy file.
        if self.module_file && self.exporting() {
            if !self.m.opts().private_in_public { return Ok(true); }
            self.warn_private_in_public(name)?;
        }
        Ok(self.m.module_of(name).is_some_and(|module|
            !self.module_file || !self.m.import_all_modules().contains(&module)))
    }

    /// `resolveGlobalName`: candidate constants with trailing field names.
    pub fn resolve_global(&mut self, id: Name) -> Vec<(Name, Vec<Name>)> {
        let ns = self.scope.ns;
        self.resolve_global_in(ns, id)
    }

    /// Lean's effectful `resolveGlobalName`: warn about the first private candidate in an exporting scope.
    pub(super) fn resolve_global_logged(&mut self, ns: Name, id: Name) -> R<Vec<(Name, Vec<Name>)>> {
        let candidates = self.resolve_global_in(ns, id);
        if self.module_file && self.exporting()
            && let Some((name, _)) = candidates.iter().find(|(name, _)| self.m.st_ref().names.is_private(*name))
        {
            self.warn_private_in_public(*name)?;
        }
        Ok(candidates)
    }

    pub fn resolve_global_in(&mut self, ns: Name, id: Name) -> Vec<(Name, Vec<Name>)> {
        resolve_global_name(self, ns, id)
    }

    /// Lean's `unresolveNameGlobal?`: the shortest name that resolves to `n0` alone (`resolveGlobalName`) and satisfies
    /// `filter`, taken from the suffixes of `n0`'s aliases (only those exported into a parent namespace of `n0` unless
    /// `allow_horiz_aliases`) and then of `_root_.n0`, with `n0`'s macro scopes; with `full_names`, `n0` itself or
    /// `_root_.n0`. `None` when no name refers to `n0` (a private name of another module).
    pub fn unresolve_name_global(&mut self, n0: Name, full_names: bool, allow_horiz_aliases: bool, filter: &mut dyn FnMut(&mut Self, Name) -> bool) -> Option<Name> {
        let (base, scopes) = self.split_macro_scopes(n0);
        let n1 = self.private_to_user(base);
        let root = self.m.n("_root_");
        let rooted = self.m.st().names.append(root, n1);
        if full_names {
            return self.try_unresolve(n0, scopes, n1, filter).or_else(|| self.try_unresolve(n0, scopes, rooted, filter));
        }
        // `getRevAliases`: the aliases that stand for `n0`.
        let mut aliases: Vec<Name> = self.m.info().aliases.iter().filter(|(_, ts)| ts.iter().any(|&(t, _)| t == n0)).map(|(&a, _)| a).collect();
        if !allow_horiz_aliases {
            let n1_prefix = self.m.st_ref().names.prefix(n1);
            aliases.retain(|&a| {
                let p = self.m.st_ref().names.prefix(a);
                self.m.st_ref().names.is_prefix_of(p, n1_prefix)
            });
        }
        for a in aliases {
            if let Some(r) = self.unresolve_core(n0, None, a, filter) {
                return Some(r);
            }
        }
        self.unresolve_core(n0, scopes, rooted, filter)
    }

    /// `unresolveNameGlobal?.unresolveNameCore`: the suffixes of `n` (its private prefix dropped), shortest first.
    fn unresolve_core(&mut self, n0: Name, scopes: Option<Name>, n: Name, filter: &mut dyn FnMut(&mut Self, Name) -> bool) -> Option<Name> {
        if self.m.st_ref().names.has_macro_scopes(n) {
            return None;
        }
        let n = self.private_to_user(n);
        let parts = self.m.st_ref().names.parts(n);
        for i in (0..parts.len()).rev() {
            let mut cand = Name::ANON;
            for &p in &parts[i..] {
                cand = self.m.st().names.mk(cand, p);
            }
            if let Some(r) = self.try_unresolve(n0, scopes, cand, filter) {
                return Some(r);
            }
        }
        None
    }

    /// `unresolveNameGlobal?.tryResolve`: `n` with the macro scopes, when it resolves to `n0` alone and passes `filter`.
    fn try_unresolve(&mut self, n0: Name, scopes: Option<Name>, n: Name, filter: &mut dyn FnMut(&mut Self, Name) -> bool) -> Option<Name> {
        let n = self.review(n, scopes);
        let r = self.resolve_global(n);
        (r.len() == 1 && r[0].0 == n0 && filter(self, n)).then_some(n)
    }

    /// Lean's `unresolveNameGlobalAvoidingLocals`: `unresolve_name_global` of a name no local variable takes, else `n0`.
    pub fn unresolve_name_global_avoiding_locals(&mut self, n0: Name) -> Name {
        self.unresolve_name_global(n0, false, false, &mut |me, n| me.resolve_local(n).is_none()).unwrap_or(n0)
    }

        /// A name without its macro scopes, and the macro-scope suffix (from `_@`).
    pub fn split_macro_scopes(&mut self, n: Name) -> (Name, Option<Name>) {
        if !self.m.st().names.has_macro_scopes(n) {
            return (n, None);
        }
        let base = self.m.st().names.erase_macro_scopes(n);
        let suffix = self.m.st().names.strip_prefix(base, n);
        (base, suffix)
    }
    pub fn review(&mut self, base: Name, scopes: Option<Name>) -> Name {
        match scopes {
            None => base,
            Some(s) => self.m.st().names.append(base, s),
        }
    }

    /// Lean's `resolveLocalName`: a local variable named `n` (or a prefix of `n`, with the rest as fields). An
    /// auxiliary declaration of a recursive definition matches by its full name (`matchAuxRecDecl?`), and is
    /// skipped for a prefix with fields once a longer prefix named a global constant.
    pub fn resolve_local(&mut self, n: Name) -> Option<(Expr, Vec<Name>)> {
        let (base, scopes) = self.split_macro_scopes(n);
        let c = self.m.lctx();
        let mut projs: Vec<Name> = Vec::new();
        let mut cur = base;
        while !cur.is_anon() {
            let given = self.review(cur, scopes);
            let indexed = self.m.ctx_find_name(c, given);
            // Only a recursive declaration with the same last component can match a qualified
            // prefix. Keep the ordinary indexed lookup for all other names.
            let part = self.m.st_ref().names.part(cur);
            let could_match_aux = (0..self.aux_rec_decls.len()).any(|i| {
                let (x, full) = self.aux_rec_decls[i];
                if indexed.is_some_and(|y| self.m.st_ref().same_fvar(x, y)) { return true; }
                let full = self.m.st().names.erase_macro_scopes(full);
                !full.is_anon() && self.m.st_ref().names.part(full) == part && self.m.local_fvar(c, x).is_some()
            });
            let local = if could_match_aux {
                let mut longer = base;
                let mut skip_aux = false;
                while longer != cur {
                    let given = self.review(longer, scopes);
                    if self.resolve_global(given).iter().any(|(_, fs)| fs.is_empty()) {
                        skip_aux = true;
                        break;
                    }
                    longer = self.m.st_ref().names.prefix(longer);
                }
                let fvars = self.m.ctx_named(c);
                self.find_local_decl(&fvars, cur, scopes, skip_aux)
            } else {
                indexed
            };
            if let Some(x) = local {
                return Some((self.m.st().fvar(x), projs));
            }
            match self.m.st().names.part(cur) {
                Part::Str(s) => {
                    let field = self.m.st().names.mk(Name::ANON, Part::Str(s));
                    projs.insert(0, field);
                }
                Part::Num(_) => return None,
            }
            cur = self.m.st().names.prefix(cur);
        }
        None
    }

    /// Full name attached to an auxiliary declaration's Lean FVarId, shared by its context versions.
    /// Lean's `withAuxDecl`: `x` is the local of the declaration `full` (`LocalDeclKind.auxDecl`, its full name in
    /// `auxDeclToFullName`).
    pub(super) fn register_aux_decl(&mut self, x: u32, full: Name) {
        self.m.set_local_kind(x, crate::meta::LocalKind::AuxDecl(Some(full)));
        std::sync::Arc::make_mut(&mut self.aux_rec_decls).push((x, full));
    }

    pub(super) fn aux_rec_name(&self, x: u32) -> Option<Name> {
        let st = self.m.st_ref();
        let root = st.fvar_root(x);
        self.aux_rec_decls.iter().find(|&&(y, _)| st.fvar_root(y) == root).map(|&(_, name)| name)
    }

    /// `findLocalDecl?`: the latest local matching the name `base` with macro scopes `scopes`, then, unless
    /// `skip_aux`, an auxiliary declaration of exactly that name.
    fn find_local_decl(&mut self, fvars: &[(u32, Name)], base: Name, scopes: Option<Name>, skip_aux: bool) -> Option<u32> {
        let given = self.review(base, scopes);
        for &(x, name) in fvars.iter().rev() {
            match self.aux_rec_name(x) {
                Some(full) => {
                    if !skip_aux && self.match_aux_rec_decl(name, full, base, scopes) {
                        return Some(x);
                    }
                }
                None => {
                    if name == given {
                        return Some(x);
                    }
                }
            }
        }
        if skip_aux {
            return None;
        }
        fvars.iter().rev().find(|&&(x, name)| self.aux_rec_name(x).is_some() && name == given).map(|&(x, _)| x)
    }

    /// `matchAuxRecDecl?`: whether the auxiliary declaration named `local` of the definition `full` matches the given name.
    /// Under a namespace prefixing the definition's name, the local's name is a suffix of the given name and that
    /// a suffix of the definition's (as `let rec` and `where` declarations are named); otherwise the given name in
    /// the current namespace or one of its prefixes is the definition's name.
    fn match_aux_rec_decl(&mut self, local: Name, full: Name, base: Name, scopes: Option<Name>) -> bool {
        let (fbase, fscopes) = self.split_macro_scopes(full);
        let fbase = self.private_to_user(fbase);
        let full = self.review(fbase, fscopes);
        let ns = self.scope.ns;
        if self.m.st_ref().names.is_prefix_of(ns, full) {
            let (lbase, lscopes) = self.split_macro_scopes(local);
            return lscopes == scopes && self.name_is_suffix_of(lbase, base) && scopes == fscopes && self.name_is_suffix_of(base, fbase);
        }
        let mut ns = ns;
        loop {
            let qualified = self.m.st().names.append(ns, base);
            if self.review(qualified, scopes) == full {
                return true;
            }
            if ns.is_anon() || !matches!(self.m.st().names.part(ns), Part::Str(_)) {
                return false;
            }
            ns = self.m.st().names.prefix(ns);
        }
    }

    /// `Name.isSuffixOf`: whether `a`'s components end `b`'s.
    pub(super) fn name_is_suffix_of(&self, mut suffix: Name, mut name: Name) -> bool {
        let names = &self.m.st_ref().names;
        while !suffix.is_anon() {
            if name.is_anon() || names.part(suffix) != names.part(name) {
                return false;
            }
            suffix = names.prefix(suffix);
            name = names.prefix(name);
        }
        true
    }

    /// A constant with the given explicit universe levels (the rest fresh).
    /// Lean's `mkFreshLevelMVars` (behind `mkConst` and `mkConstWithFreshMVarLevels`): `n` new level
    /// metavariables, the list built by prepending, so the last parameter gets the first one. The
    /// order decides the names `levelMVarToParam` gives a declaration's universes.
    pub(super) fn fresh_levels(&mut self, n: usize) -> Vec<Level> {
        let mut us: Vec<Level> = (0..n).map(|_| self.m.new_lmvar()).collect();
        us.reverse();
        us
    }

    pub fn mk_const(&mut self, c: Name, explicit: &[Level]) -> R<Expr> {
        // `getConstVal`'s `throwUnknownConstant`.
        let Some(ci) = self.m.find(c) else { return Err(crate::meta::Ex::error(self.unknown_constant(c))) };
        let n = ci.lparams.len();
        if explicit.len() > n {
            return self.throw_msg(crate::md!["too many explicit universe levels for `", MsgData::Name(c), "`"]);
        }
        let mut us: Vec<Level> = explicit.to_vec();
        us.extend(self.fresh_levels(n - explicit.len()));
        Ok(self.m.st().cnst(c, &us))
    }

    /// Lean's `resolveId?`: resolve a bare identifier without field notation.
    pub(super) fn resolve_id(&mut self, id: &Syntax, kind: &str, with_info: bool) -> R<Option<Expr>> {
        self.with_ref(id, |me| {
            let Some(name) = id.ident_name() else { return err("identifier expected") };
            let candidates = me.resolve_name_cands(name, id.pre(), &[]).unwrap_or_default();
            let exact: Vec<_> = candidates.into_iter().filter_map(|(e, projs, _)| projs.is_empty().then_some(e)).collect();
            match exact.as_slice() {
                [] => Ok(None),
                [e] => {
                    if with_info {
                        me.add_term_info(id, *e, None, None, super::info_tree::Elaborator::Anonymous, false);
                    }
                    me.check_term_deprecation(id, *e, None, true)?;
                    Ok(Some(*e))
                }
                _ => me.throw_msg(crate::md![
                    "ambiguous ", kind, ", use fully qualified name, possible interpretations ",
                    crate::meta::msg_data::MsgData::ExprList(exact),
                ]),
            }
        })
    }

    /// `resolveName`: the candidate heads of an identifier, with trailing fields.
    pub fn resolve_name(&mut self, n: Name, pre: &[Pre], explicit: &[Level]) -> R<Vec<(Expr, Vec<Name>)>> {
        let cands = self.resolve_name_cands(n, pre, explicit)?;
        if cands.is_empty() {
            let d = self.m.st().names.erase_macro_scopes(n);
            return err(format!("Unknown identifier `{}`", self.m.st().names.display(d)));
        }
        Ok(cands.into_iter().map(|(e, fs, _)| (e, fs)).collect())
    }

    /// The candidates of `resolve_name`, none for an unknown identifier: each head, its trailing fields, and the
    /// explicit universe levels of the last field (Lean's `resolveName`: the levels apply to the last projection,
    /// not the head, when there are fields).
    pub fn resolve_name_cands(&mut self, n: Name, pre: &[Pre], explicit: &[Level]) -> R<Vec<(Expr, Vec<Name>, Vec<Level>)>> {
        // `processLocal`.
        let process_local = |me: &mut Self, e: Expr, fs: Vec<Name>| -> R<Vec<(Expr, Vec<Name>, Vec<Level>)>> {
            if !fs.is_empty() {
                return Ok(vec![(e, fs, explicit.to_vec())]);
            }
            if !explicit.is_empty() {
                use crate::meta::msg_data::MsgData;
                return me.throw_msg(crate::md!["invalid use of explicit universe parameters, `", MsgData::Expr(e), "` is a local variable"]);
            }
            Ok(vec![(e, fs, Vec::new())])
        };
        if let Some((e, fs)) = self.resolve_local(n) {
            return process_local(self, e, fs);
        }
        let pres: Vec<(Name, Vec<Name>)> = pre
            .iter()
            .filter_map(|p| match p {
                Pre::Decl(d, fs) => Some((*d, fs.iter().map(|f| self.m.st().names.str(Name::ANON, f)).collect::<Vec<_>>())),
                _ => None,
            })
            .collect();
        // A section variable a quotation captured (its unique name preresolved), ahead of global declarations.
        if let Some((x, fs)) = pres.iter().find_map(|(d, fs)| self.section_fvars.iter().find(|(u, _)| u == d).map(|&(_, x)| (x, fs.clone()))) {
            let x = self.m.fvars_in_context(self.m.lctx(), x);
            return process_local(self, x, fs);
        }
        let cands = if pres.is_empty() {
            self.realize_global_name(n)?
        } else {
            // `mkConsts preresolved`: every candidate, one that is no constant here an error (a section variable's
            // unique name outside its section).
            for (c, _) in &pres {
                if self.exists(*c) {
                    self.realize_reserved(*c)?;
                }
            }
            pres
        };
        let mut out = Vec::new();
        for (c, fs) in cands {
            // `mkConsts`: the levels apply to the last projection, not the constant.
            let (const_levels, proj_levels) = if fs.is_empty() { (explicit, Vec::new()) } else { (&[][..], explicit.to_vec()) };
            out.push((self.mk_const(c, const_levels)?, fs, proj_levels));
        }
        // Lean's `mkConsts` creates each candidate in resolution order and prepends it to the result.
        out.reverse();
        Ok(out)
    }

    /// Lean's `realizeGlobalName`: the global candidates of `n`, a reserved name kept only when its action defines it
    /// (an equation index past the last is reserved but never defined); an action's error is logged and drops it.
    pub(super) fn realize_global_name(&mut self, n: Name) -> R<Vec<(Name, Vec<Name>)>> {
        let mut out = Vec::new();
        for (c, fs) in self.resolve_global_logged(self.scope.ns, n)? {
            if !self.exists(c) {
                continue;
            }
            if self.m.contains(c) && self.contains_on_branch(c) {
                self.replay_realization_of(c);
                out.push((c, fs));
                continue;
            }
            match self.realize_reserved(c) {
                Ok(()) => {
                    if self.m.contains(c) {
                        out.push((c, fs));
                    }
                }
                Err(ex) if ex.is_error() => {
                    let Ok(cause) = ex.into_error() else { unreachable!("an error") };
                    let reference = self.get_ref().clone();
                    let message = self.msg(crate::md![
                        "Failed to realize constant ", MsgData::Name(n), ":", MsgData::indent_d(MsgData::Captured(cause)),
                    ]);
                    self.log_at(&reference, super::log::Severity::Error, message)?;
                }
                Err(ex) => return Err(ex),
            }
        }
        Ok(out)
    }

    /// Lean's `realizeGlobalConst` (`preprocessSyntaxAndResolve stx realizeGlobalConstCore`):
    /// preresolved constants without trailing fields if the syntax carries them, otherwise
    /// `realize_global_name` filtered to candidates without trailing fields.
    pub(super) fn realize_global_const(&mut self, stx: &crate::syntax::Syntax) -> R<Vec<Name>> {
        let Some(n) = stx.ident_name() else {
            return self.with_ref(stx, |_| err("expected identifier"));
        };
        let pre: Vec<Name> = stx.pre().iter().filter_map(|p| match p {
            Pre::Decl(d, fs) if fs.is_empty() => Some(*d),
            _ => None,
        }).collect();
        if !pre.is_empty() {
            return Ok(pre);
        }
        let cs: Vec<Name> = self.with_ref(stx, |me| me.realize_global_name(n))?
            .into_iter().filter(|(_, fs)| fs.is_empty()).map(|(c, _)| c).collect();
        if cs.is_empty() {
            return self.with_ref(stx, |me| Err(crate::meta::Ex::error(me.unknown_constant(n))));
        }
        Ok(cs)
    }

    /// Lean's `realizeGlobalConstNoOverload` (`ensureNonAmbiguous id (← realizeGlobalConst id)`).
    pub(super) fn realize_global_const_no_overload(&mut self, stx: &crate::syntax::Syntax) -> R<Name> {
        let cs = self.realize_global_const(stx)?;
        match cs.as_slice() {
            [c] => Ok(*c),
            _ => {
                let text = self.text(stx);
                let names = &self.m.st_ref().names;
                let choices: Vec<_> = cs.iter().map(|&c| names.display(c)).collect();
                self.with_ref(stx, |_| err(format!("ambiguous identifier `{text}`, possible interpretations: [{}]", choices.join(", "))))
            }
        }
    }

    /// Lean's `realizeGlobalConstNoOverloadWithInfo`.
    pub(super) fn realize_global_const_no_overload_with_info(&mut self, stx: &crate::syntax::Syntax) -> R<Name> {
        let c = self.realize_global_const_no_overload(stx)?;
        self.add_const_info(stx, c)?;
        Ok(c)
    }

    /// Lean's `resolveNamespace` of an identifier: the namespaces its quotation preresolved, else those its name
    /// refers to.
    pub fn resolve_namespace_id(&mut self, id: &crate::syntax::Syntax) -> R<Vec<Name>> {
        let pre: Vec<Name> = id.pre().iter().filter_map(|p| match p {
            Pre::Namespace(ns) => Some(*ns),
            _ => None,
        }).collect();
        if !pre.is_empty() {
            return Ok(pre);
        }
        self.resolve_namespace(id.ident_name().unwrap_or(Name::ANON))
    }

    /// The namespaces `open X` refers to.
    pub fn resolve_namespace(&mut self, x: Name) -> R<Vec<Name>> {
        let mut out = Vec::new();
        // The innermost enclosing namespace `ns` with `ns ++ x` a namespace; `_root_.y` is `y`.
        let mut ns = self.scope.ns;
        loop {
            if ns.is_anon() {
                let root = self.m.k().root_prefix;
                let y = self.m.st().names.strip_prefix(root, x).unwrap_or(x);
                if self.is_namespace(y) {
                    out.push(y);
                }
                break;
            }
            let c = self.m.st().names.append(ns, x);
            if self.is_namespace(c) {
                out.push(c);
                break;
            }
            ns = self.m.st().names.prefix(ns);
        }
        // Lean's `resolveNamespaceUsingOpenDecls`: the simple `open`s whose exceptions leave `x` out, most recent first.
        let opens = self.scope.opens.clone();
        for o in opens.iter().rev() {
            if let OpenDecl::Simple(ns, exs) = o
                && !exs.contains(&x)
            {
                let c = self.m.st().names.append(*ns, x);
                if self.is_namespace(c) {
                    out.push(c);
                }
            }
        }
        if out.is_empty() {
            return err(format!("unknown namespace {}", self.m.st().names.display(x)));
        }
        Ok(out)
    }
}

/// What Lean's `resolveGlobalName` reads: the declarations, `protected` names, `export` aliases, the modules whose
/// private names resolve, and the `open` declarations. The elaborator and the parser (`parserOfStack`) resolve
/// through the same `resolve_global_name`.
pub(crate) trait GlobalNames {
    fn names(&mut self) -> &mut crate::name::Names;
    /// `containsDeclOrReserved`.
    fn contains(&mut self, n: Name) -> bool;
    /// A declaration of the environment (`env.contains`).
    fn has_decl(&self, n: Name) -> bool;
    fn is_protected(&self, n: Name) -> bool;
    /// The `export` alias targets of `n` (`aliasExtension`).
    fn alias_targets(&self, n: Name) -> Vec<Name>;
    /// `resolvePrivateName`'s modules: the current one, then the effective `import all` ones; none when the scope
    /// does not see private names.
    fn private_modules(&self) -> Vec<Name>;
    /// The `open` declarations, oldest first.
    fn open_decls(&self) -> std::sync::Arc<Vec<OpenDecl>>;
}

impl<C: Core> GlobalNames for Elab<C> {
    fn names(&mut self) -> &mut crate::name::Names {
        &mut self.m.st().names
    }
    fn contains(&mut self, n: Name) -> bool {
        self.exists(n)
    }
    fn has_decl(&self, n: Name) -> bool {
        self.has_constant(n)
    }
    fn is_protected(&self, n: Name) -> bool {
        self.m.info().protected.contains(&n)
    }
    fn alias_targets(&self, n: Name) -> Vec<Name> {
        self.m.info().alias_targets(n)
    }
    fn private_modules(&self) -> Vec<Name> {
        if self.module_file && self.exporting() && !self.m.opts().private_in_public {
            return Vec::new();
        }
        let mut ms = vec![self.module];
        if self.module_file {
            ms.extend(self.m.import_all_modules().iter().copied());
        }
        ms
    }
    fn open_decls(&self) -> std::sync::Arc<Vec<OpenDecl>> {
        self.scope.opens.clone()
    }
}

/// `resolveGlobalName`'s inputs outside the elaborator, for the parser (`parserOfStack`): an environment, its
/// `protected` names and aliases when known, the modules whose private names resolve, and the `open` declarations.
/// The environment's declarations are what resolves: no reserved name (an equation lemma, a congruence theorem, …)
/// is a parser declaration.
pub(crate) struct EnvNames<'a> {
    pub names: &'a mut crate::name::Names,
    pub env: &'a crate::env::Env,
    pub info: Option<&'a crate::info::Info>,
    pub private_modules: Vec<Name>,
    pub opens: std::sync::Arc<Vec<OpenDecl>>,
}

impl GlobalNames for EnvNames<'_> {
    fn names(&mut self) -> &mut crate::name::Names {
        self.names
    }
    fn contains(&mut self, n: Name) -> bool {
        self.env.contains(n)
    }
    fn has_decl(&self, n: Name) -> bool {
        self.env.contains(n)
    }
    fn is_protected(&self, n: Name) -> bool {
        self.info.is_some_and(|i| i.protected.contains(&n))
    }
    fn alias_targets(&self, n: Name) -> Vec<Name> {
        self.info.map_or_else(Vec::new, |i| i.alias_targets(n))
    }
    fn private_modules(&self) -> Vec<Name> {
        self.private_modules.clone()
    }
    fn open_decls(&self) -> std::sync::Arc<Vec<OpenDecl>> {
        self.opens.clone()
    }
}

/// A private name of `n` in `resolvePrivateName`'s modules.
fn private_name(g: &mut impl GlobalNames, n: Name) -> Option<Name> {
    for module in g.private_modules() {
        let names = g.names();
        let p = names.of("_private");
        let p = names.append(p, module);
        let p = names.num(p, 0);
        let r = names.append(p, n);
        if g.contains(r) {
            return Some(r);
        }
    }
    None
}

/// `getAliases`: the alias targets that are declarations, protected ones dropped when `skip_protected`.
fn aliases(g: &mut impl GlobalNames, n: Name, skip_protected: bool) -> Vec<Name> {
    g.alias_targets(n).into_iter().filter(|&t| !(skip_protected && g.is_protected(t)) && g.has_decl(t)).collect()
}

fn is_atomic(g: &mut impl GlobalNames, n: Name) -> bool {
    g.names().prefix(n).is_anon()
}

/// `resolveQualifiedName`.
fn resolve_qualified(g: &mut impl GlobalNames, ns: Name, id: Name) -> Vec<Name> {
    let r = g.names().append(ns, id);
    let atomic = is_atomic(g, id);
    let mut out = aliases(g, r, atomic);
    if !atomic || !g.is_protected(r) {
        if g.contains(r) {
            out.insert(0, r);
        } else if let Some(p) = private_name(g, r) {
            out.insert(0, p);
        }
    }
    out
}

/// `resolveUsingNamespace`: the innermost enclosing namespace of `ns` in which `id` resolves.
fn resolve_using_namespace(g: &mut impl GlobalNames, id: Name, mut ns: Name) -> Vec<Name> {
    while !ns.is_anon() {
        let r = resolve_qualified(g, ns, id);
        if !r.is_empty() {
            return r;
        }
        ns = g.names().prefix(ns);
    }
    Vec::new()
}

/// `resolveExact`: a qualified name taken as is (`_root_` dropped).
fn resolve_exact(g: &mut impl GlobalNames, id: Name) -> Option<Name> {
    if is_atomic(g, id) {
        return None;
    }
    let names = g.names();
    let root = names.of("_root_");
    let r = names.strip_prefix(root, id).unwrap_or(id);
    if g.contains(r) {
        return Some(r);
    }
    private_name(g, r)
}

/// `resolveOpenDecls`, most recent first.
fn resolve_open_decls(g: &mut impl GlobalNames, id: Name, mut acc: Vec<Name>) -> Vec<Name> {
    for o in g.open_decls().iter().rev() {
        match o {
            OpenDecl::Simple(ns, exs) => {
                if exs.contains(&id) {
                    continue;
                }
                let mut r = resolve_qualified(g, *ns, id);
                r.append(&mut acc);
                acc = r;
            }
            OpenDecl::Explicit(opened, resolved) => {
                if *opened == id {
                    acc.insert(0, *resolved);
                } else if g.names().is_prefix_of(*opened, id) {
                    let names = g.names();
                    let rest = names.strip_prefix(*opened, id).unwrap();
                    let cand = names.append(*resolved, rest);
                    if g.contains(cand) {
                        acc.insert(0, cand);
                    }
                }
            }
        }
    }
    acc
}

/// Lean's `resolveGlobalName` in namespace `ns`: candidate constants with trailing field names.
pub(crate) fn resolve_global_name(g: &mut impl GlobalNames, ns: Name, id: Name) -> Vec<(Name, Vec<Name>)> {
    let (base, scopes) = {
        let names = g.names();
        if names.has_macro_scopes(id) {
            let base = names.erase_macro_scopes(id);
            (base, names.strip_prefix(base, id))
        } else {
            (id, None)
        }
    };
    let mut projs: Vec<Name> = Vec::new();
    let mut cur = base;
    loop {
        let Part::Str(s) = g.names().part(cur) else { return Vec::new() };
        if cur.is_anon() {
            return Vec::new();
        }
        let idv = match scopes {
            None => cur,
            Some(sc) => g.names().append(cur, sc),
        };
        let r = resolve_using_namespace(g, idv, ns);
        if !r.is_empty() {
            return dedup(r).into_iter().map(|n| (n, projs.clone())).collect();
        }
        if let Some(n) = resolve_exact(g, idv) {
            return vec![(n, projs)];
        }
        let mut r = Vec::new();
        if g.contains(idv) {
            r.push(idv);
        }
        if let Some(p) = private_name(g, idv) {
            r.insert(0, p);
        }
        let mut r = resolve_open_decls(g, idv, r);
        let atomic = is_atomic(g, idv);
        let mut al = aliases(g, idv, atomic);
        al.append(&mut r);
        if !al.is_empty() {
            return dedup(al).into_iter().map(|n| (n, projs.clone())).collect();
        }
        let field = g.names().mk(Name::ANON, Part::Str(s));
        projs.insert(0, field);
        cur = g.names().prefix(cur);
        if cur.is_anon() {
            return Vec::new();
        }
    }
}

fn dedup(v: Vec<Name>) -> Vec<Name> {
    let mut out: Vec<Name> = Vec::new();
    for n in v {
        if !out.contains(&n) {
            out.push(n);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Const, Env, Kind, Store};
    use crate::meta::Meta;

    fn imported_private() -> (Elab<Meta>, Name, Name) {
        let mut st = Store::empty();
        let module = st.names.of("Importer");
        let imported = st.names.of("Imported");
        let id = st.names.of("Plan.helper");
        let prefix = st.names.of("_private.Imported");
        let prefix = st.names.num(prefix, 0);
        let private = st.names.append(prefix, id);
        let ty = st.sort(Level(0));
        let env = Env::from_consts(vec![Const { name: private, lparams: Vec::new(), ty, kind: Kind::Axiom, unsafe_: false }]);
        let mut m = Meta::new(st, env, Default::default());
        m.import_all_modules = vec![imported];
        let mut e = Elab::new(m);
        e.new_file(module, true);
        e.set_exporting(false);
        (e, id, private)
    }

    #[test]
    fn private_import_resolves_qualified_name() {
        let (mut e, id, private) = imported_private();
        assert_eq!(e.resolve_global(id), vec![(private, Vec::new())]);
        e.m.import_all_modules.clear();
        assert!(e.resolve_global(id).is_empty());
    }

    #[test]
    fn current_private_name_precedes_imports() {
        let (mut e, id, _) = imported_private();
        let prefix = e.m.st.names.of("_private.Importer");
        let prefix = e.m.st.names.num(prefix, 0);
        let private = e.m.st.names.append(prefix, id);
        let ty = e.m.st.sort(Level(0));
        e.m.env.push(Const { name: private, lparams: Vec::new(), ty, kind: Kind::Axiom, unsafe_: false });
        assert_eq!(e.resolve_global(id), vec![(private, Vec::new())]);
        e.set_exporting(true);
        assert!(e.resolve_global(id).is_empty());
    }

    #[test]
    fn imported_private_name_requires_nonexporting_module_context() {
        let (mut e, id, _) = imported_private();
        e.set_exporting(true);
        assert!(e.resolve_global(id).is_empty());
        e.set_exporting(false);
        e.module_file = false;
        assert!(e.resolve_global(id).is_empty());
    }
}
