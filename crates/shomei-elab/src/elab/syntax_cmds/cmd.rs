//! `syntax`, `syntax_abbrev` and `declare_syntax_cat` (Lean's `elabSyntax`, `elabSyntaxAbbrev`,
//! `elabDeclareSyntaxCat`): the definitions their generated commands declare, and the parser entries.
use super::descr::{eval_num, opt_prec, to_parser_descr};
use super::{Host, Mk, Out, R, arg, ident, is_none, kind_is, str_lit};
use crate::env::{Const, Kind as CKind};
use crate::expr::Expr;
use crate::name::{Name, Part};
use crate::parse::engine::{Behavior, MAX_PREC};
use crate::parse::module::Kind;
use crate::parse::state::Entry;
use crate::parse::stx::Stx;

const LEAD_PREC: u32 = MAX_PREC - 2;

/// How the attributes of the command `cmd`, whose `attrKind` is its argument `idx`, are in force
/// (`toAttributeKind`): global, `scoped` (inside a namespace) or `local`. The error is at the command after its
/// `attrKind`.
pub fn attr_kind<H: Host>(h: &mut H, cmd: &Stx, idx: usize) -> R<Kind> {
    let inner = arg(&arg(cmd, idx), 0);
    let Some(k) = inner.args().first() else { return Ok(Kind::Global) };
    if kind_is(h, k, "Lean.Parser.Term.local") {
        return Ok(Kind::Local);
    }
    let ns = h.namespace();
    if ns.is_anon() {
        let null = h.st().names.of("null");
        let rest = Stx::node(null, cmd.args()[idx + 1..].to_vec());
        return Err(super::Error::at(&rest, "Scoped attributes must be used inside namespaces"));
    }
    Ok(Kind::Scoped(ns))
}

/// The command after its `attrKind` (argument `idx`), where its expansion's errors are.
pub fn after_attr_kind<H: Host>(h: &mut H, cmd: &Stx, idx: usize) -> Stx {
    let null = h.st().names.of("null");
    Stx::node(null, cmd.args()[idx + 1..].to_vec())
}

/// The name a declaration `name` gets in namespace `ns` (`mkDeclName`): `_root_.n` is `n`.
fn decl_name<H: Host>(h: &mut H, ns: Name, name: Name) -> Name {
    let parts = h.st_ref().names.parts(name);
    if h.st_ref().names.display(h.st_ref().names.root(name)) == "_root_" {
        let names = &mut h.st().names;
        return parts[1..].iter().fold(Name::ANON, |n, p| names.mk(n, *p));
    }
    h.st().names.append(ns, name)
}

/// `mkPrivateName`: `_private.M.0.n`, `n` without a previous private prefix.
pub fn private_name<H: Host>(h: &mut H, n: Name) -> Name {
    let user = private_to_user(h, n);
    let names = &mut h.st().names;
    let p = names.str(Name::ANON, "_private");
    let module = h.module();
    let names = &mut h.st().names;
    let p = names.append(p, module);
    let p = names.num(p, 0);
    names.append(p, user)
}

fn private_to_user<H: Host>(h: &mut H, n: Name) -> Name {
    let names = &h.st_ref().names;
    if names.display(names.root(n)) != "_private" {
        return n;
    }
    let parts = names.parts(n);
    let Some(k) = parts.iter().position(|p| matches!(p, Part::Num(0))) else { return n };
    let names = &mut h.st().names;
    let mut out = Name::ANON;
    for p in &parts[k + 1..] {
        out = names.mk(out, *p);
    }
    out
}

/// A definition as stock adds it: no universe parameters, regular hints one above the largest height of the
/// regular definitions its value mentions.
fn def<H: Host>(h: &mut H, name: Name, ty: &str, value: Expr, attrs: &Stx) -> (Const, crate::modules::Exported) {
    let ty = Mk(h).c(ty);
    let probe = Const { name, lparams: Vec::new(), ty, kind: CKind::Def { value, hints: crate::env::Hints::Opaque, all: crate::env::Block::Alone, partial: false }, unsafe_: false };
    let exported = h.decl_export(&probe, attrs);
    let outer = h.set_exporting(exported == crate::modules::Exported::AsIs);
    let hints = h.regular_hints(value);
    h.set_exporting(outer);
    (Const { kind: CKind::Def { value, hints, all: crate::env::Block::Alone, partial: false }, ..probe }, exported)
}

/// `isAtomLikeSyntax`.
fn is_atom_like<H: Host>(h: &H, stx: &Stx) -> bool {
    if kind_is(h, stx, "null") {
        let n = stx.args().len();
        is_atom_like(h, &arg(stx, 0)) && is_atom_like(h, &arg(stx, n.wrapping_sub(1)))
    } else if kind_is(h, stx, "choice") {
        is_atom_like(h, &arg(stx, 0))
    } else if kind_is(h, stx, "Lean.Parser.Syntax.paren") {
        is_atom_like(h, &arg(stx, 1))
    } else {
        kind_is(h, stx, "Lean.Parser.Syntax.atom")
    }
}

/// `mkNameFromParserSyntax` before `mkUnusedBaseName`: the category's name with the atoms of the parser,
/// `_` for each category.
fn name_from_parser_syntax<H: Host>(h: &H, cat: Name, stx: &Stx) -> String {
    fn visit<H: Host>(h: &H, stx: &Stx, acc: &mut String) {
        if let Some(v) = str_lit(h, stx) {
            let s: String = v.trim_ascii().chars().map(|c| if matches!(c, ' ' | '\t' | '\r' | '\n') { '_' } else { c }).collect();
            let mut cs = s.chars();
            if let Some(f) = cs.next() {
                acc.push(if f.is_ascii_lowercase() { f.to_ascii_uppercase() } else { f });
                acc.extend(cs);
            }
            return;
        }
        if let Stx::Node(_, _, args) = stx {
            if kind_is(h, stx, "Lean.Parser.Syntax.cat") {
                acc.push('_');
            } else if kind_is(h, stx, "Lean.Parser.Syntax.unicodeAtom") && args.len() > 1 {
                visit(h, &args[1], acc);
            } else {
                for a in args.iter() {
                    visit(h, a, acc);
                }
            }
        }
    }
    let mut acc = String::new();
    visit(h, stx, &mut acc);
    match h.st_ref().names.last_str(cat) {
        Some(s) => format!("{s}{acc}"),
        None => acc,
    }
}

/// `Name.appendIndexAfter`: `n_i`, in the name before a hygienic name's macro scopes (`modifyBase`).
fn append_index_after<H: Host>(h: &mut H, n: Name, i: u32) -> Name {
    h.st().names.append_after(n, &format!("_{i}"))
}

/// The parts of a `syntax` command (`elabSyntax`'s pattern).
pub struct SyntaxCmd {
    pub doc: Stx,
    pub attrs: Stx,
    /// `None` when the parser attribute failed (its error logged, as `elabAttrs` logs it): the declaration is made
    /// without its parser and node kind.
    pub kind: Option<Kind>,
    /// `$[: $prec]?`, `$[(name := $name)]?` and the priority, already evaluated.
    pub prec: Stx,
    pub name: Stx,
    pub prio: u32,
    /// The parser's items, as a null node.
    pub ps: Stx,
    pub cat: Name,
}

/// `elabSyntax` on a `syntax` command.
pub fn elab_syntax_cmd<H: Host>(h: &mut H, stx: &Stx, out: &mut Out) -> R<Name> {
    let cat = ident(&arg(stx, 9)).ok_or("unsupported syntax")?;
    let kind = attr_kind(h, stx, 2);
    let kind = kind.map_err(|e| out.errors.push(e)).ok();
    // `elabSyntax` evaluates the priority in its exporting view (`notation` and `macro` before, at the command's).
    let prio_stx = arg(stx, 6);
    let outer = h.set_exporting(!matches!(kind, Some(Kind::Local)));
    let prio = if is_none(h, &prio_stx) { Ok(1000) } else { eval_num(h, &arg(&arg(&prio_stx, 0), 3), "priority") };
    h.set_exporting(outer);
    let cmd = SyntaxCmd { doc: arg(stx, 0), attrs: arg(stx, 1), kind, prec: arg(stx, 4), name: arg(stx, 5), prio: prio?, ps: arg(stx, 7), cat };
    elab_syntax(h, &cmd, out)
}

/// The node kind and declaration of a `syntax` command (`elabSyntax`), stock's names exactly.
pub fn elab_syntax<H: Host>(h: &mut H, c: &SyntaxCmd, out: &mut Out) -> R<Name> {
    // `withExporting (isExporting := !isLocalAttrKind attrKind)`.
    let outer = h.set_exporting(!matches!(c.kind, Some(Kind::Local)));
    let r = elab_syntax_exporting(h, c, out);
    h.set_exporting(outer);
    r
}

fn elab_syntax_exporting<H: Host>(h: &mut H, c: &SyntaxCmd, out: &mut Out) -> R<Name> {
    let kind = c.kind.unwrap_or(Kind::Global);
    let cat = h.st_ref().names.erase_macro_scopes(c.cat);
    let Some(cat_decl) = h.parser_scope().cats.get(&cat).map(|c| c.decl) else {
        return Err(format!("unknown category `{}`", h.st_ref().names.display(cat)).into());
    };
    // The category must be imported but is not directly referenced afterwards.
    h.record_extra_mod_use_from_decl(cat_decl, true)?;
    let ps = c.ps.clone();
    let prec_default = if is_atom_like(h, &ps) { MAX_PREC } else { LEAD_PREC };
    let prec = opt_prec(h, &c.prec)?.unwrap_or(prec_default);
    let ns = h.namespace();
    let named = c.name.clone();
    let name = if is_none(h, &named) {
        let base = name_from_parser_syntax(h, cat, &ps);
        let base = h.st().names.str(Name::ANON, &base);
        // `mkUnusedBaseName`.
        let has = |h: &mut H, n: Name| {
            let full = h.st().names.append(ns, n);
            h.find(full).is_some()
        };
        let mut base2 = base;
        if has(h, base) {
            let mut i = 1;
            loop {
                let n = append_index_after(h, base, i);
                if !has(h, n) {
                    base2 = n;
                    break;
                }
                i += 1;
            }
        }
        let mut name = base2;
        let mut i = 1;
        loop {
            let full = h.st().names.append(ns, name);
            let p = private_name(h, full);
            if h.find(full).is_none() && h.find(p).is_none() {
                break;
            }
            name = append_index_after(h, base2, i);
            i += 1;
        }
        name
    } else {
        ident(&arg(&arg(&named, 0), 3)).ok_or("unsupported syntax")?
    };
    let prio = c.prio;
    let mut node_kind = h.st().names.append(ns, name);
    if matches!(kind, Kind::Local) {
        node_kind = private_name(h, node_kind);
    }
    // `runTermElabM fun _ => Term.toParserDescr …`.
    h.take_section_variable_scopes();
    let (val, lhs_prec) = to_parser_descr(h, &ps, cat)?;
    // `elabCommand` on the parser's definition: its own scope and those of the two declaration macros Lean tries; for
    // a name in a namespace, `expandNamespacedDeclaration`'s expansion too (the sequence, `namespace`,
    // `end_local_scope`, the declaration with its scope and two macros, `end`).
    let names = &h.st_ref().names;
    let written = names.erase_macro_scopes(name);
    let namespaced = names.display(names.root(written)) != "_root_"
        && !names.prefix(written).is_anon()
        && matches!(names.part(written), Part::Str(_));
    h.take_macro_scopes(if namespaced { 10 } else { 3 });
    let mut decl = decl_name(h, ns, name);
    if matches!(kind, Kind::Local) {
        decl = private_name(h, decl);
    }
    let mut mk = Mk(h);
    let k = mk.name(node_kind);
    let p = mk.nat(prec as u64);
    let (value, ty) = match lhs_prec {
        Some(l) => {
            let l = mk.nat(l as u64);
            (mk.app("Lean.ParserDescr.trailingNode", &[k, p, l, val]), "Lean.TrailingParserDescr")
        }
        None => (mk.app("Lean.ParserDescr.node", &[k, p, val]), "Lean.ParserDescr"),
    };
    let (cst, exported) = def(h, decl, ty, value, &c.attrs);
    out.add_meta_def(h, cst, exported);
    out.decorate(h, decl, &c.doc, &c.attrs);
    // The parser attribute's `addSyntaxNodeKind` of the parser's kinds, global whatever the attribute's kind.
    if c.kind.is_some() {
        out.parser.push((Entry::Kind(node_kind), Kind::Global));
        out.parser.push((Entry::Parser { cat, decl, prio }, kind));
    }
    Ok(node_kind)
}

/// `syntax_abbrev` (`elabSyntaxAbbrev`).
pub fn elab_syntax_abbrev<H: Host>(h: &mut H, stx: &Stx, out: &mut Out) -> R<()> {
    // `withExporting (isExporting := vis? matches public, the scope's `isPublic` without one)`.
    let vis = arg(stx, 1);
    let exporting = if is_none(h, &vis) { h.scope_public() } else { kind_is(h, &arg(&vis, 0), "Lean.Parser.Command.public") };
    let outer = h.set_exporting(exporting);
    let r = elab_syntax_abbrev_exporting(h, stx, out);
    h.set_exporting(outer);
    r
}

fn elab_syntax_abbrev_exporting<H: Host>(h: &mut H, stx: &Stx, out: &mut Out) -> R<()> {
    let vis = arg(stx, 1);
    let private = !is_none(h, &vis) && kind_is(h, &arg(&vis, 0), "Lean.Parser.Command.private");
    let id = ident(&arg(stx, 3)).ok_or("unsupported syntax")?;
    let ps = arg(stx, 5);
    h.take_section_variable_scopes();
    let (val, _) = to_parser_descr(h, &ps, Name::ANON)?;
    let ns = h.namespace();
    let node_kind = h.st().names.append(ns, id);
    let mut decl = decl_name(h, ns, id);
    if private {
        decl = private_name(h, decl);
    }
    let text = crate::pretty::names::to_string(&h.st_ref().names, id);
    let mut mk = Mk(h);
    let (s, k) = (mk.str(&text), mk.name(node_kind));
    let value = mk.app("Lean.ParserDescr.nodeWithAntiquot", &[s, k, val]);
    let (c, exported) = def(h, decl, "Lean.ParserDescr", value, &Stx::Missing);
    out.add_meta_def(h, c, exported);
    out.decorate(h, decl, &arg(stx, 0), &Stx::Missing);
    Ok(())
}

/// `declare_syntax_cat` (`elabDeclareSyntaxCat`): the category, its quotation parser `cat.quot` and its
/// declaration `Lean.Parser.Category.cat`.
pub fn elab_declare_syntax_cat<H: Host>(h: &mut H, stx: &Stx, out: &mut Out) -> R<()> {
    let cat = ident(&arg(stx, 2)).ok_or("unsupported syntax")?;
    let b = arg(stx, 3);
    let behavior = if is_none(h, &b) {
        Behavior::Default
    } else if kind_is(h, &arg(&b, 3), "Lean.Parser.Command.catBehaviorBoth") {
        Behavior::Both
    } else {
        Behavior::Symbol
    };
    let cat_decl = {
        let root = h.st().names.of("Lean.Parser.Category");
        h.st().names.append(root, cat)
    };
    out.parser.push((Entry::Category { cat, decl: cat_decl, behavior }, Kind::Global));
    // `declareSyntaxCatQuotParser`.
    if let Some(suffix) = h.st_ref().names.last_str(cat).map(str::to_string) {
        let quot_sym = format!("`({suffix}| ");
        let name = {
            let names = &mut h.st().names;
            names.str(cat, "quot")
        };
        let ns = h.namespace();
        let decl = h.st().names.append(ns, name);
        let mut mk = Mk(h);
        let quot = mk.n("Lean.Parser.Term.quot");
        let qk = mk.name(quot);
        let mp = mk.nat(MAX_PREC as u64);
        let nk = mk.name(name);
        let sym = mk.str(&quot_sym);
        let sym = mk.app("Lean.ParserDescr.symbol", &[sym]);
        let c = mk.name(cat);
        let zero = mk.nat(0);
        let catp = mk.app("Lean.ParserDescr.cat", &[c, zero]);
        let close = mk.str(")");
        let close = mk.app("Lean.ParserDescr.symbol", &[close]);
        let andthen = mk.name_str("andthen");
        let inner = mk.app("Lean.ParserDescr.binary", &[andthen, catp, close]);
        let andthen = mk.name_str("andthen");
        let seq = mk.app("Lean.ParserDescr.binary", &[andthen, sym, inner]);
        let node = mk.app("Lean.ParserDescr.node", &[nk, mp, seq]);
        let value = mk.app("Lean.ParserDescr.node", &[qk, mp, node]);
        let (c, exported) = def(h, decl, "Lean.ParserDescr", value, &Stx::Missing);
        out.add_meta_def(h, c, exported);
        let term = h.st().names.str(Name::ANON, "term");
        out.parser.push((Entry::Parser { cat: term, decl, prio: 1000 }, Kind::Global));
    }
    let value = Mk(h).c("Lean.Parser.Category.mk");
    let (c, exported) = def(h, cat_decl, "Lean.Parser.Category", value, &Stx::Missing);
    out.add_meta_def(h, c, exported);
    out.decorate(h, cat_decl, &arg(stx, 0), &Stx::Missing);
    Ok(())
}
