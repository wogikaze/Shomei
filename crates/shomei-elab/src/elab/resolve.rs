//! Name resolution (Lean's `ResolveName.lean`), ported from leap-elab.
//!
//! This is the part the parser shares with the elaborator
//! (`resolveGlobalName`); the elaborator's own entry points join it when
//! the elaborator is ported.
use super::OpenDecl;
use crate::name::{Name, Part};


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
    fn open_decls(&self) -> std::rc::Rc<Vec<OpenDecl>>;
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
    pub opens: std::rc::Rc<Vec<OpenDecl>>,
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
    fn open_decls(&self) -> std::rc::Rc<Vec<OpenDecl>> {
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
