//! Names as the pretty printer writes them: Lean's `Name.toStringWithToken` and `Name.simpMacroScopes`.
use crate::name::{Name, Names, Part};

/// `Name.toStringWithToken` with escaping: components that are no identifiers escaped with `«»`, and a last
/// component also when the name would otherwise be a token; names with macro scopes, inaccessible names and the
/// delaborator's pseudo-syntax unescaped.
pub fn to_string_with_token(names: &Names, n: Name, is_token: &dyn Fn(&str) -> bool) -> String {
    let parts = names.parts(n);
    if parts.is_empty() {
        return "[anonymous]".into();
    }
    let s = |p: &Part| match p {
        Part::Str(x) => names.sym_str(*x).to_string(),
        Part::Num(k) => k.to_string(),
    };
    let last_str = parts.iter().rev().find_map(|p| match p {
        Part::Str(x) => Some(names.sym_str(*x)),
        Part::Num(_) => None,
    });
    let inaccessible = last_str.is_some_and(|x| x.contains('✝') || x == "_inaccessible");
    let root = s(&parts[0]);
    let pseudo = (parts.len() == 1 && root == "_") || (matches!(parts[0], Part::Str(_)) && (root.starts_with('#') || root.starts_with('?')));
    let escape = !inaccessible && !names.has_macro_scopes(n) && !pseudo;
    let maybe_escape = |x: &str, force: bool| if escape { escape_part(x, force).unwrap_or_else(|| x.to_string()) } else { x.to_string() };
    go(&parts, &s, is_token, escape, &maybe_escape)
}

fn go(parts: &[Part], s: &dyn Fn(&Part) -> String, is_token: &dyn Fn(&str) -> bool, escape: bool, maybe_escape: &dyn Fn(&str, bool) -> String) -> String {
    let (last, pre) = parts.split_last().unwrap();
    match (pre.is_empty(), last) {
        (true, Part::Str(_)) => {
            let x = s(last);
            maybe_escape(&x, is_token(&x))
        }
        (true, Part::Num(_)) => s(last),
        (false, Part::Str(_)) => {
            let r = go(pre, s, is_token, escape, maybe_escape);
            let x = s(last);
            let r2 = format!("{r}.{}", maybe_escape(&x, false));
            if escape && is_token(&r2) { format!("{r}.{}", maybe_escape(&x, true)) } else { r2 }
        }
        (false, Part::Num(_)) => format!("{}.{}", go(pre, s, &|_| false, escape, maybe_escape), s(last)),
    }
}

/// `escapePart`: `s`, or `«s»` when it is no identifier (or `force`); none when it contains `»`.
fn escape_part(s: &str, force: bool) -> Option<String> {
    use crate::parse::chars::{is_id_first, is_id_rest};
    if !s.is_empty() {
        let mut cs = s.chars();
        if !force && cs.next().is_some_and(is_id_first) && cs.all(is_id_rest) {
            return Some(s.to_string());
        }
        if s.contains('»') {
            return None;
        }
    }
    Some(format!("«{s}»"))
}

/// `Name.toString`: escaped, with no token check.
pub fn to_string(names: &Names, n: Name) -> String {
    to_string_with_token(names, n, &|_| false)
}

/// Lean's `Name.toStringWithSep "." true`: each component escaped when it needs to be, a name with macro scopes too, so
/// that the text reads back as the name.
pub fn to_string_escaped(names: &Names, n: Name) -> String {
    let parts = names.parts(n);
    if parts.is_empty() {
        return "[anonymous]".into();
    }
    let s = |p: &Part| match p {
        Part::Str(x) => names.sym_str(*x).to_string(),
        Part::Num(k) => k.to_string(),
    };
    let maybe_escape = |x: &str, force: bool| escape_part(x, force).unwrap_or_else(|| x.to_string());
    go(&parts, &s, &|_| false, true, &maybe_escape)
}

/// `Name.simpMacroScopes`: a name with macro scopes without them, its trailing numeric components kept.
pub fn simp_macro_scopes(names: &mut Names, n: Name) -> Name {
    if !names.has_macro_scopes(n) {
        return n;
    }
    let mut nums = Vec::new();
    let mut m = n;
    while let Some(Part::Num(k)) = (!m.is_anon()).then(|| names.part(m)) {
        nums.push(k);
        m = names.prefix(m);
    }
    let mut r = names.erase_macro_scopes(m);
    for k in nums.into_iter().rev() {
        r = names.num(r, k);
    }
    r
}
