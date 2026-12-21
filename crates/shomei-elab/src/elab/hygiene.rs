//! Hygienic names (Lean's `MacroScopesView`, `addMacroScope`), ported from
//! leap-elab: the names a macro expansion gives the identifiers it
//! introduces, so that they neither capture nor are captured by the
//! identifiers of the text around the expansion.
use crate::name::{Name, Names, Part};

/// Lean's `Name.append`: `a ++ b` in the name before the macro scopes of the one that has some.
pub fn name_append(names: &mut Names, a: Name, b: Name) -> Name {
    match (names.has_macro_scopes(a), names.has_macro_scopes(b)) {
        (true, true) => Name::ANON,
        (true, false) => {
            let v = extract_macro_scopes(names, a);
            let n = names.append(v.name, b);
            review(names, n, v.imported, v.ctx, &v.scopes)
        }
        (false, true) => {
            let v = extract_macro_scopes(names, b);
            let n = names.append(a, v.name);
            review(names, n, v.imported, v.ctx, &v.scopes)
        }
        (false, false) => names.append(a, b),
    }
}

/// Lean's `MacroScopesView`.
pub struct MacroScopes {
    pub name: Name,
    pub imported: Name,
    pub ctx: Name,
    pub scopes: Vec<u64>,
}

/// Lean's `MacroScopesView.review`: `name._@.imported.ctx._hyg.scopes`, `name` without scopes.
pub fn review(names: &mut Names, name: Name, imported: Name, ctx: Name, scopes: &[u64]) -> Name {
    if scopes.is_empty() {
        return name;
    }
    let mut m = names.str(name, "_@");
    m = names.append(m, imported);
    m = names.append(m, ctx);
    m = names.str(m, "_hyg");
    for &s in scopes {
        m = names.num(m, s);
    }
    m
}

/// Lean's `extractMacroScopes` of a name with macro scopes: its scopes after `_hyg`, then its context up to `_@`, which
/// ends at the last numeric component, before which the components are the imported ones.
pub fn extract_macro_scopes(names: &mut Names, n: Name) -> MacroScopes {
    let parts = names.parts(n);
    let mut i = parts.len();
    let mut scopes = Vec::new();
    while i > 0
        && let Part::Num(s) = parts[i - 1]
    {
        scopes.push(s);
        i -= 1;
    }
    scopes.reverse();
    // `_hyg`.
    i -= 1;
    let is_at = |p: &Part, names: &Names| matches!(p, Part::Str(s) if names.sym_str(*s) == "_@");
    let mut ctx_start = i;
    while ctx_start > 0 && !is_at(&parts[ctx_start - 1], names) && !matches!(parts[ctx_start - 1], Part::Num(_)) {
        ctx_start -= 1;
    }
    let mut imported_start = ctx_start;
    if ctx_start > 0 && matches!(parts[ctx_start - 1], Part::Num(_)) {
        while imported_start > 0 && !is_at(&parts[imported_start - 1], names) {
            imported_start -= 1;
        }
    }
    // A `_hyg` name without `_@`: `extractMainModule`'s or `extractImported`'s `panic`, the default view.
    if imported_start == 0 {
        return MacroScopes { name: Name::ANON, imported: Name::ANON, ctx: Name::ANON, scopes: Vec::new() };
    }
    let assemble = |names: &mut Names, ps: &[Part]| ps.iter().fold(Name::ANON, |a, p| names.mk(a, *p));
    let at = imported_start - 1;
    MacroScopes {
        name: assemble(names, &parts[..at]),
        imported: assemble(names, &parts[imported_start..ctx_start]),
        ctx: assemble(names, &parts[ctx_start..i]),
        scopes,
    }
}

/// Lean's `addMacroScope`: `n` with the scope `k` of the context `ctx` (a
/// module, or a declaration's quotation context in it).  A name with scopes
/// of another context keeps them, with that context, among its imported
/// components.
pub fn add_macro_scope(names: &mut Names, ctx: Name, n: Name, k: u64) -> Name {
    if !names.has_macro_scopes(n) {
        return review(names, n, Name::ANON, ctx, &[k]);
    }
    let v = extract_macro_scopes(names, n);
    if v.ctx == ctx {
        return names.num(n, k);
    }
    let mut imported = names.append(v.imported, v.ctx);
    for &s in &v.scopes {
        imported = names.num(imported, s);
    }
    review(names, v.name, imported, ctx, &[k])
}

/// Lean's `Name.hash`.
pub fn name_hash(names: &crate::name::Names, n: Name) -> u64 {
    names.lean_hash(n)
}
