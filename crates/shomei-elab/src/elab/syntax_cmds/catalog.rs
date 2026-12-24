//! Commands of Lean and Mathlib that declare syntax and a macro for it, and whose own definitions are code:
//! `binder_predicate` (`Lean.Elab.BinderPredicates`) and `notation3` (`Mathlib.Util.Notation3`).  What they make is
//! what `syntax` and `macro_rules` make, so they are followed here as those are (`language/catalog.md`): the `syntax`
//! command each builds, elaborated by [`elab_syntax`], and the rule each builds, whose right side is a template.
//!
//! This file is Shomei's; it uses the helpers of the ported `notation.rs`.
use super::cmd::{SyntaxCmd, elab_syntax};
use super::descr::eval_num;
use super::notation::{antiquot, atom, mk_ident, node, null, syntax_and_pat};
use super::quot::{Pat, Q};
use super::{Error, Host, Out, R, arg, ident, is_none, kind_is, str_lit};
use crate::name::Name;
use crate::parse::module::Kind;
use crate::parse::stx::{Info, Stx};

/// How the attributes of a command are in force, from its `attrKind` node (missing: global).
fn kind_of<H: Host>(h: &mut H, attr_kind: &Stx) -> R<Kind> {
    let Some(k) = arg(attr_kind, 0).args().first().cloned() else { return Ok(Kind::Global) };
    if kind_is(h, &k, "Lean.Parser.Term.local") {
        return Ok(Kind::Local);
    }
    let ns = h.namespace();
    if ns.is_anon() {
        return Err(Error::at(attr_kind, "Scoped attributes must be used inside namespaces"));
    }
    Ok(Kind::Scoped(ns))
}

/// The priority of an optional `(priority := p)`.
fn priority<H: Host>(h: &mut H, prio: &Stx) -> R<u32> {
    if is_none(h, prio) { Ok(1000) } else { eval_num(h, &arg(&arg(prio, 0), 3), "priority") }
}

/// The macro of kind `k` with the one rule `` `($pat) => `($template) ``, declared like a `macro_rules` command's.
fn template_rule<H: Host>(h: &mut H, how: Kind, k: Name, pat: Stx, template: impl Into<super::rules::Quoted>, out: &mut Out) -> R<()> {
    let name = super::rules::rules_name(h, how, k);
    super::rules::aux_def(h, name, |h| {
        super::rules::declare_macro(k, name, how, out);
        super::rules::native(h, how, k, name, &[(Pat::Quot(pat), template.into())], out);
        Ok(())
    })
}

/// `binder_predicate x args => rhs` (`elabBinderPred`): `syntax args : binderPred`, and
/// `macro_rules | `(satisfies_binder_pred% $x $pat:binderPred) => rhs`, `pat` the node the syntax makes.
pub fn binder_predicate<H: Host>(h: &mut H, stx: &Stx, out: &mut Out) -> R<()> {
    // doc comment, attributes, attribute kind (optional), `binder_predicate`, name, priority, `x`, the arguments,
    // `=>`, the right-hand side.
    let how = kind_of(h, &arg(&arg(stx, 2), 0))?;
    let prio = priority(h, &arg(stx, 5))?;
    let x = arg(stx, 6);
    let (mut parts, mut pats) = (Vec::new(), Vec::new());
    for a in arg(stx, 7).args() {
        let a = super::notation::expand_macros(h, a)?;
        let named = !is_none(h, &arg(&a, 0));
        let id = if named {
            arg(&arg(&a, 0), 0)
        } else {
            let fresh = h.quoted_name("x");
            Stx::Ident(Info::None, (0, 0), fresh, Vec::new())
        };
        let (part, pat) = syntax_and_pat(h, named, &id, &arg(&a, 1))?;
        parts.push(part);
        pats.push(pat);
    }
    let cat = h.st().names.of("binderPred");
    let ps = null(h, parts);
    let cmd = SyntaxCmd { doc: arg(stx, 0), attrs: arg(stx, 1), kind: Some(how), prec: Stx::Missing, name: arg(stx, 4), prio, ps, cat };
    let k = elab_syntax(h, &cmd, out)?;
    h.finish_syntax(out)?;

    let satisfies = h.st().names.of("Lean.termSatisfies_binder_pred%__");
    if !h.is_node_kind(satisfies) {
        return Err("binder_predicate: `satisfies_binder_pred%` is not in scope".into());
    }
    let rhs = arg(stx, 9);
    let Some(template) = super::rules::template_rhs(&mut Q::new(&mut *h), &rhs) else {
        // A right-hand side that is code: the predicate's syntax is there, its meaning is not.
        let name = super::rules::rules_name(h, Kind::Global, satisfies);
        super::rules::declare_macro(satisfies, name, Kind::Global, out);
        return Ok(());
    };
    let term = h.st().names.of("term");
    let x_any = antiquot(h, term, true, x);
    let pat = Stx::node(satisfies, vec![atom("satisfies_binder_pred%"), x_any, Stx::node(k, pats)]);
    template_rule(h, Kind::Global, satisfies, pat, template, out)
}

/// `Syntax.replaceM` with a table: the first node from the top whose identifier is bound is replaced by its value.
fn replace(stx: &Stx, bound: &[(Name, Stx)]) -> Stx {
    match stx {
        Stx::Ident(_, _, n, _) => match bound.iter().rev().find(|(x, _)| x == n) {
            Some((_, value)) => value.clone(),
            None => stx.clone(),
        },
        Stx::Node(i, k, args) => Stx::Node(*i, *k, args.iter().map(|a| replace(a, bound)).collect()),
        _ => stx.clone(),
    }
}

/// `notation3 items => val` (Mathlib's `notation3` elaborator): the `syntax` command of the items, and
/// `macro_rules | `($pat) => `($val')`, `val'` the value with each bound name replaced: a plain variable by its
/// antiquotation, a variable with `scoped` by `expand_binders%` over the binders, a fold by `expand_foldl%` or
/// `expand_foldr%` over its elements.  (The delaborator it also makes is code for display.)
pub fn notation3<H: Host>(h: &mut H, stx: &Stx, out: &mut Out) -> R<()> {
    // doc comment, attributes, attribute kind, `notation3`, precedence, name, priority, `prettyPrint`, the items,
    // `=>`, the value.
    let how = kind_of(h, &arg(stx, 2))?;
    let prio = priority(h, &arg(stx, 6))?;
    let term = h.st().names.of("term");
    let (mut parts, mut pats): (Vec<Stx>, Vec<Stx>) = (Vec::new(), Vec::new());
    let mut bound: Vec<(Name, Stx)> = Vec::new();
    let (mut has_binders, mut has_scoped) = (false, false);
    let binders = mk_ident(h, "binders");
    // `$x:term`, for `term` with an optional precedence.
    let term_cat = |h: &mut H, prec: &Stx| {
        let cat = mk_ident(h, "term");
        node(h, "Lean.Parser.Syntax.cat", vec![cat, prec.clone()])
    };
    for item in arg(stx, 8).args() {
        let inner = arg(item, 0);
        if let Some(text) = str_lit(h, &inner) {
            parts.push(node(h, "Lean.Parser.Syntax.atom", vec![inner.clone()]));
            pats.push(atom(&text));
        } else if kind_is(h, &inner, "Mathlib.Notation3.bindersItem") {
            if has_binders {
                return Err(Error::at(item, "Cannot have more than one `(...)` item."));
            }
            has_binders = true;
            // The space Lean 3 put after the binder's atom is in `extBinders` already.
            if let Some(last) = parts.last_mut()
                && kind_is(h, last, "Lean.Parser.Syntax.atom")
                && let Some(text) = str_lit(h, &arg(last, 0))
            {
                let trimmed = format!("{:?}", text.trim_ascii_end());
                let lit = node(h, "str", vec![atom(&trimmed)]);
                *last = node(h, "Lean.Parser.Syntax.atom", vec![lit]);
            }
            // `extBinders` as the quotation in Mathlib's elaborator has it: resolved where it was written.
            let (written, decl) = (h.st().names.of("extBinders"), h.st().names.of("Batteries.ExtendedBinder.extBinders"));
            let cat = Stx::Ident(Info::None, (0, 0), written, vec![crate::syntax::Pre::Decl(decl, Vec::new())]);
            let none = null(h, vec![]);
            let ext = node(h, "Lean.Parser.Syntax.cat", vec![cat, none]);
            let (part, pat) = syntax_and_pat(h, true, &binders, &ext)?;
            parts.push(part);
            pats.push(pat);
        } else if kind_is(h, &inner, "Mathlib.Notation3.foldAction") {
            // `(id sep* prec? => kind (x y => scopedTerm) init)`.
            let (id, sep, prec, kind) = (arg(&inner, 1), arg(&inner, 2), arg(&inner, 4), arg(&inner, 6));
            let (x, y, scoped_term, init) = (arg(&inner, 8), arg(&inner, 9), arg(&inner, 11), arg(&inner, 13));
            let Some(name) = ident(&id) else { return Err("unsupported syntax".into()) };
            let each = term_cat(h, &prec);
            let (items, none) = (null(h, vec![each]), null(h, vec![]));
            let sep_by = node(h, "Lean.Parser.Syntax.sepBy", vec![atom("sepBy("), items, atom(","), sep, none.clone(), none.clone(), atom(")")]);
            let (part, pat) = syntax_and_pat(h, true, &id, &sep_by)?;
            parts.push(part);
            pats.push(pat);
            let (scoped_term, init) = (replace(&scoped_term, &bound), replace(&init, &bound));
            // `[$(.ofElems id),*]`: the elements, with commas between them whatever separated them.
            let each = antiquot(h, term, true, id.clone());
            let contents = null(h, vec![each]);
            let splice = node(h, "sepBy.antiquot_scope", vec![atom("$"), none.clone(), atom("["), contents, atom("]"), atom(",*")]);
            let elements = null(h, vec![splice]);
            let left = arg(&kind, 0);
            let (fold, keyword) = match &left {
                Stx::Atom(_, text) if text.trim() == "foldl" => ("Mathlib.Notation3.expandFoldl", "expand_foldl%"),
                Stx::Atom(_, text) if text.trim() == "foldr" => ("Mathlib.Notation3.expandFoldr", "expand_foldr%"),
                _ => return Err("unsupported syntax".into()),
            };
            let value = node(h, fold, vec![atom(keyword), atom("("), x, y, atom("=>"), scoped_term, atom(")"), init, atom("["), elements, atom("]")]);
            bound.push((name, value));
        } else if kind_is(h, &inner, "Mathlib.Notation3.identOptScoped") {
            let (lit, prec, scoped) = (arg(&inner, 0), arg(&inner, 1), arg(&inner, 2));
            let Some(name) = ident(&lit) else { return Err("unsupported syntax".into()) };
            let cat = term_cat(h, &prec);
            let (part, pat) = syntax_and_pat(h, true, &lit, &cat)?;
            parts.push(part);
            pats.push(pat);
            let own = antiquot(h, term, false, lit.clone());
            if is_none(h, &scoped) {
                bound.push((name, own));
            } else {
                // `: (scoped scopedId => scopedTerm)`.
                has_scoped = true;
                let (scoped_id, scoped_term) = (arg(&scoped, 3), replace(&arg(&scoped, 5), &bound));
                let ext = h.st().names.of("Batteries.ExtendedBinder.extBinders");
                let all = antiquot(h, ext, false, binders.clone());
                let value = node(
                    h,
                    "Mathlib.Notation3.termExpand_binders%(_=>_)_,_",
                    vec![atom("expand_binders%"), atom("("), scoped_id, atom("=>"), scoped_term, atom(")"), all, atom(","), own],
                );
                bound.push((name, value));
            }
        } else {
            return Err("unsupported syntax".into());
        }
    }
    if has_scoped && !has_binders {
        return Err("If there is a `scoped` item then there must be a `(...)` item for binders.".into());
    }
    let ps = null(h, parts);
    let cmd = SyntaxCmd { doc: arg(stx, 0), attrs: arg(stx, 1), kind: Some(how), prec: arg(stx, 4), name: arg(stx, 5), prio, ps, cat: term };
    let k = elab_syntax(h, &cmd, out)?;
    h.finish_syntax(out)?;
    let value = replace(&arg(stx, 10), &bound);
    template_rule(h, how, k, Stx::node(k, pats), value, out)
}
