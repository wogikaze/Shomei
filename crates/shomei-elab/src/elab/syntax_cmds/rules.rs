//! `macro_rules` (Lean's `elabMacroRules`) and the `aux_def` declarations it and `notation` make
//! (`elabAuxDef`): the definition's name as stock's declaration name generator makes it, and its value, the
//! alternatives' syntax match elaborated by the term elaborator.
use super::cmd::{attr_kind, private_name};
use super::quot::{Pat, Q};
use super::{Host, Out, R, arg, ident, is_none};
use crate::name::{Name, Part};
use crate::parse::module::Kind;
use crate::parse::stx::Stx;
use crate::syntax::{Info, Node, Syntax};

struct RuleGroup {
    kind: Name,
    alts: Vec<Stx>,
    remaining_end: Option<u32>,
}

fn tail_end(stx: &Stx) -> Option<u32> {
    match stx {
        Stx::Missing => None,
        Stx::Atom(info, _) | Stx::Ident(info, ..) => info.end(),
        Stx::Node(info, _, args) => info.end().or_else(|| args.iter().rev().find_map(tail_end)),
    }
}

/// A positioned reference spanning the given syntax, without converting its subtrees.
fn span<'a>(parts: impl DoubleEndedIterator<Item = &'a Stx> + Clone) -> Syntax {
    let pos = parts.clone().find_map(Stx::head_info).and_then(Info::pos);
    let end = parts.rev().find_map(tail_end);
    span_ref(pos, end)
}

fn span_ref(pos: Option<u32>, end: Option<u32>) -> Syntax {
    let info = match (pos, end) {
        (Some(pos), Some(end)) => Info::Synth { pos, end, canonical: false },
        _ => Info::None,
    };
    Syntax::with_info(Node::Atom("".into()), info)
}

/// The kinds of a `macro_rules` or `elab_rules` command `cmd`'s alternatives `alts`, each with its alternatives:
/// `(kind := k)` resolved, else `expandNoKindMacroRulesAux`'s grouping, the first alternative's kind first.
fn kind_groups<H: Host>(h: &mut H, opt_kind: &Stx, alts: Vec<Stx>, cmd: &str) -> R<Vec<RuleGroup>> {
    if !is_none(h, opt_kind) {
        let id = ident(&arg(opt_kind, 3)).ok_or("unsupported syntax")?;
        return Ok(vec![RuleGroup { kind: resolve_syntax_kind(h, id)?, alts, remaining_end: None }]);
    }
    let mut groups = Vec::new();
    let mut rest = alts;
    while !rest.is_empty() {
        // Each recursive expansion uses the alternatives that remain in its reference.
        let remaining_end = rest.iter().rev().find_map(tail_end);
        let mut k = alt_kind(h, &rest[0])?;
        if h.st_ref().names.last_str(k) == Some("antiquot") {
            k = h.st_ref().names.prefix(k);
        }
        if h.st_ref().names.display(k) == "choice" {
            return Err(format!(
                "invalid {cmd} alternative, multiple interpretations for pattern (solution: specify node kind using `{cmd} (kind := ...) ...`)"
            ).into());
        }
        let (mut of_k, mut others) = (Vec::new(), Vec::new());
        for a in rest {
            let ak = alt_kind(h, &a)?;
            if check_rule_kind(h, ak, k) { of_k.push(a) } else { others.push(a) }
        }
        // `(kind := k)` resolves `k` again.
        groups.push(RuleGroup { kind: resolve_syntax_kind(h, k)?, alts: of_k, remaining_end });
        rest = others;
    }
    Ok(groups)
}

/// Each syntax kind expands to a separate command. Its handlers must be compiled
/// and registered before later groups elaborate quotations of that kind.
fn elab_rule_groups<H: Host>(
    h: &mut H, groups: Vec<RuleGroup>, out: &mut Out,
    mut elaborate: impl FnMut(&mut H, usize, usize, RuleGroup, &mut Out) -> R<()>,
) -> R<()> {
    let n = groups.len();
    let several = n > 1;
    let mut errors = Vec::new();
    for (i, group) in groups.into_iter().enumerate() {
        let r = elaborate(h, i, n, group, out);
        if several {
            if let Err(e) = r.and_then(|()| h.finish_syntax(out)) {
                errors.push(e);
            }
        } else {
            r?;
        }
    }
    out.errors.extend(errors);
    Ok(())
}

/// The scopes the commands `expandNoKindMacroRulesAux` makes take before group `i` of `n` reaches its `aux_def`:
/// the command of the group's kind, after the sequence `$(mkCmd k altsK) $(mkCmd none altsNotK)` and the command of the
/// alternatives that remain for each group but the last.
fn no_kind_group_scopes(i: usize, n: usize) -> usize {
    match (i, n) {
        (_, 1) => 1,
        (0, _) => 2,
        (i, n) if i + 1 == n => 2,
        _ => 3,
    }
}

/// `elabAuxDef` on the definition `decl`: the scopes of its own `elabCommand`, the definition's and the two declaration
/// macros Lean tries on it, then `define`, the definition's elaboration (its quotations' expansion included), in its
/// quotation context.
pub fn aux_def<H: Host, T>(h: &mut H, decl: Name, define: impl FnOnce(&mut H) -> R<T>) -> R<T> {
    h.take_macro_scopes(4);
    let outer = h.enter_decl_context(decl);
    let r = define(h);
    h.leave_decl_context(outer);
    r
}

/// `elabAuxDef`'s name: `_aux_<module>___<suggestions>_<i>` in the current namespace, the first index
/// without a conflict; private when `private`.
pub fn aux_def_name<H: Host>(h: &mut H, suggestions: &[Name], private: bool) -> Name {
    let names = &h.st_ref().names;
    let mut comps: Vec<String> = vec!["_aux".into()];
    let module = h.module();
    let part = |p: Part| match p {
        Part::Str(s) => names.sym_str(s).to_string(),
        Part::Num(k) => k.to_string(),
    };
    comps.extend(names.parts(module).into_iter().map(part));
    comps.push("_".into());
    for s in suggestions {
        let s = names.erase_macro_scopes(*s);
        comps.extend(names.parts(s).into_iter().map(part));
    }
    let infix = comps.join("_");
    let ns = h.namespace();
    let mut i = 1;
    loop {
        let base = format!("{infix}_{i}");
        let n = {
            let names = &mut h.st().names;
            names.str(ns, &base)
        };
        let p = private_name(h, n);
        if h.find(n).is_none() && h.find(p).is_none() {
            return if private { p } else { n };
        }
        i += 1;
    }
}

/// `checkRuleKind`.
fn check_rule_kind<H: Host>(h: &mut H, actual: Name, expected: Name) -> bool {
    actual == expected || h.st_ref().names.last_str(actual) == Some("antiquot") && h.st_ref().names.prefix(actual) == expected
}

/// `resolveSyntaxKind`: `k` in the innermost enclosing namespace where it is a node kind.
fn resolve_syntax_kind<H: Host>(h: &mut H, k: Name) -> R<Name> {
    let mut ns = h.namespace();
    loop {
        let n = h.st().names.append(ns, k);
        if h.is_node_kind(n) {
            return Ok(n);
        }
        if ns.is_anon() {
            return Err(format!("invalid syntax node kind `{}`", h.st_ref().names.display(k)).into());
        }
        ns = h.st_ref().names.prefix(ns);
    }
}

/// The kind of an alternative's first pattern's quotation (`inferMacroRulesAltKind`).
fn alt_kind<H: Host>(h: &mut H, alt: &Stx) -> R<Name> {
    let mut pats = super::quot::alt_pats_iter(alt)?;
    let (Some(pat), None) = (pats.next(), pats.next()) else { return Err("unsupported syntax".into()) };
    let q = Q::new(&mut *h);
    if !q.is_quot(pat) {
        return Err("unsupported syntax".into());
    }
    let content = q.quot_content_pub(pat);
    Ok(quoted_kind(h, &content))
}

fn quoted_kind<H: Host>(h: &mut H, content: &Stx) -> Name {
    match content {
        Stx::Ident(..) => h.st().names.of("ident"),
        Stx::Atom(_, v) => h.st().names.str(Name::ANON, v),
        Stx::Missing => h.st().names.of("missing"),
        Stx::Node(_, k, _) => *k,
    }
}

fn rule_patterns<H: Host>(q: &mut Q<'_, H>, alt: &Stx, expected: Name, cmd: &str) -> R<Vec<Pat>> {
    let mut pats = super::quot::alt_pats_iter(alt)?;
    let first = pats.next().ok_or("unsupported syntax")?;
    if !q.is_quot(first) {
        return Err("unsupported syntax".into());
    }
    let mut quoted = q.quot_content_pub(first);
    let actual = quoted_kind(q.h, &quoted);
    if !check_rule_kind(q.h, actual, expected) {
        let choice = q.h.st().names.of("choice");
        if actual != choice {
            let actual = q.h.st_ref().names.display(actual);
            return Err(format!("invalid {cmd} alternative, unexpected syntax node kind `{actual}`").into());
        }
        let matching = quoted.args().iter().find(|alt| {
            let actual = quoted_kind(q.h, alt);
            check_rule_kind(q.h, actual, expected)
        });
        let Some(matching) = matching else {
            let expected = q.h.st_ref().names.display(expected);
            return Err(format!("invalid {cmd} alternative, expected syntax node kind `{expected}`").into());
        };
        quoted = matching.clone();
    }
    let mut compiled = vec![Pat::Quot(quoted)];
    for pat in pats {
        compiled.push(q.pat_pub(pat)?);
    }
    Ok(compiled)
}

/// A `macro_rules` command. Without `(kind := k)`, `expandNoKindMacroRulesAux`: the alternatives of the first
/// one's kind make a `macro_rules (kind := k)` command, the others again a `macro_rules` command, each with the
/// command's doc comment and attributes.
pub fn macro_rules<H: Host>(h: &mut H, stx: &Stx, out: &mut Out) -> R<()> {
    let kind = attr_kind(h, stx, 2)?;
    let alts: Vec<Stx> = arg(&arg(stx, 5), 0).args().to_vec();
    let opt_kind = arg(stx, 4);
    let explicit_kind = !is_none(h, &opt_kind);
    let keyword = arg(stx, 3);
    let keyword_pos = keyword.head_info().and_then(Info::pos);
    let doc = arg(stx, 0);
    let attrs = arg(stx, 1);
    if explicit_kind
        && let [alt] = alts.as_slice()
        && let [Stx::Ident(_, _, binder, _)] = super::quot::alt_pats(alt)?.as_slice()
    {
        let kind_id = arg(&opt_kind, 3);
        let raw_kind = ident(&kind_id).ok_or("unsupported syntax")?;
        let k = resolve_syntax_kind(h, raw_kind)?;
        let name = aux_def_name(h, &[raw_kind, raw_kind], matches!(kind, Kind::Local));
        let rhs = arg(alt, 3);
        aux_def(h, name, |h| {
            let quoted = template_rhs(&mut Q::new(&mut *h), &rhs);
            declare_macro(k, name, kind, out);
            if let Some(quoted) = quoted {
                native(h, kind, k, name, &[(Pat::Var(*binder), quoted)], out);
            }
            Ok(())
        })?;
        // `withRef (mkNullNode #[tk, rhs])`: the range leaves out the documentation and modifiers.
        let range = span([&keyword, &rhs].into_iter());
        let selection = span([&keyword, &kind_id].into_iter());
        out.ranges.push((name, range, selection));
        out.decorate(h, name, &doc, &attrs);
        return Ok(());
    }
    let groups = kind_groups(h, &opt_kind, alts, "macro_rules")?;
    let explicit_selection = explicit_kind.then(|| keyword.to_syntax());
    let mut keyword_end = tail_end(&keyword);
    elab_rule_groups(h, groups, out, |h, i, n, RuleGroup { kind: k, alts, remaining_end }, out| {
        let selection = explicit_selection.clone().unwrap_or_else(|| {
            keyword_end = remaining_end.or(keyword_end);
            span_ref(keyword_pos, keyword_end)
        });
        h.take_macro_scopes(if explicit_kind { 0 } else { no_kind_group_scopes(i, n) });
        let name = rules_name(h, kind, k);
        aux_def(h, name, |h| {
            let mut q = Q::new(&mut *h);
            // The alternatives with one pattern and a syntax quotation on the right, for native expansion.
            let mut pure = Some(Vec::new());
            for alt in &alts {
                let pats = rule_patterns(&mut q, alt, k, "macro_rules")?;
                let rhs_stx = arg(alt, 3);
                pure = match (pure, pats.as_slice(), template_rhs(&mut q, &rhs_stx)) {
                    (Some(mut v), [p], Some(content)) => {
                        v.push((p.clone(), content));
                        Some(v)
                    }
                    _ => None,
                };
            }
            declare_macro(k, name, kind, out);
            if let Some(alts) = pure {
                native(h, kind, k, name, &alts, out);
            }
            Ok(())
        })?;
        // `withRef (mkNullNode #[tk, mkNullNode alts])`: the range leaves out the documentation and modifiers.
        let range = span(std::iter::once(&keyword).chain(&alts));
        out.ranges.push((name, range, selection));
        out.decorate(h, name, &doc, &attrs);
        Ok(())
    })
}

/// The macro `name` of kind `k`, declared without its definition.  Shomei does not run the code of macros
/// (`language/syntax-extension.md`): the ones whose alternatives are templates expand natively ([`native`]); the
/// others stay opaque, and what uses them goes to the host.
pub fn declare_macro(k: Name, name: Name, kind: Kind, out: &mut Out) {
    out.macros.push((k, name, kind));
}

/// The content of a macro's quotation, and the variables of its `do` block that stand for identifiers taken as they
/// are written (`let x := mkIdent `y`), in order.
pub struct Quoted {
    pub content: Stx,
    pub idents: Vec<(Name, Name)>,
}

impl From<Stx> for Quoted {
    fn from(content: Stx) -> Quoted {
        Quoted { content, idents: Vec::new() }
    }
}

/// `let x := mkIdent `y` as a statement of a `do` block: `x` and `y`.
fn let_ident<H: Host>(q: &mut Q<'_, H>, stmt: &Stx) -> Option<(Name, Name)> {
    let shown = |q: &Q<'_, H>, s: &Stx| s.node_kind().map(|k| q.h.st_ref().names.display(k).to_string());
    if shown(q, stmt)? != "Lean.Parser.Term.doLet" || stmt.args()[1..stmt.args().len() - 1].iter().any(|a| has_atom(a)) {
        return None;
    }
    let mut decl = stmt.args().last()?.clone();
    if shown(q, &decl)? == "Lean.Parser.Term.letDecl" {
        decl = arg(&decl, 0);
    }
    if shown(q, &decl)? != "Lean.Parser.Term.letIdDecl" {
        return None;
    }
    let id = arg(&decl, 0);
    let x = ident(&id).or_else(|| ident(&arg(&id, 0)))?;
    // No binders and no type.
    if has_atom(&arg(&decl, 1)) || has_atom(&arg(&decl, 2)) {
        return None;
    }
    let value = arg(&decl, 4);
    if shown(q, &value)? != "Lean.Parser.Term.app" {
        return None;
    }
    let f = ident(&arg(&value, 0)).map(|f| q.h.st_ref().names.display(f).to_string())?;
    if f != "mkIdent" && f != "Lean.mkIdent" {
        return None;
    }
    let args = arg(&value, 1);
    let [quoted] = args.args() else { return None };
    if shown(q, quoted)? != "Lean.Parser.Term.quotedName" {
        return None;
    }
    let Stx::Atom(_, text) = arg(&arg(quoted, 0), 0) else { return None };
    let text = text.strip_prefix('`')?;
    if text.contains(['«', '`']) {
        return None;
    }
    Some((x, q.h.st().names.of(text)))
}

/// Whether anything is written in `s`.
fn has_atom(s: &Stx) -> bool {
    match s {
        Stx::Node(_, _, args) => args.iter().any(has_atom),
        Stx::Missing => false,
        _ => true,
    }
}

/// The quotation a macro's right-hand side comes to, when it is a template: a syntax quotation, possibly in
/// parentheses, after `pure` or `return`, or the last statement of a `do` block whose others name identifiers.
pub fn template_rhs<H: Host>(q: &mut Q<'_, H>, rhs: &Stx) -> Option<Quoted> {
    let mut rhs = rhs.clone();
    let mut idents = Vec::new();
    for _ in 0..16 {
        if q.is_quot(&rhs) {
            return Some(Quoted { content: q.quot_content_pub(&rhs), idents });
        }
        let kind = rhs.node_kind().map(|k| q.h.st_ref().names.display(k))?;
        rhs = match kind.as_str() {
            // `(tactic| t; …)
            "Lean.Parser.Tactic.quotSeq" => return Some(Quoted { content: arg(&rhs, 1), idents }),
            "Lean.Parser.Term.paren" => arg(&rhs, 1),
            "Lean.Parser.Term.termReturn" => arg(&rhs, 1),
            // ``(e): a quotation whose identifiers are checked where it is written.
            "Lean.Parser.Term.precheckedQuot" => arg(&rhs, 1),
            "Lean.Parser.Term.app" => {
                // `pure e`.
                let f = ident(&arg(&rhs, 0)).map(|f| q.h.st_ref().names.display(f))?;
                let args = arg(&rhs, 1);
                match (f.as_str(), args.args()) {
                    ("pure", [e]) => e.clone(),
                    _ => return None,
                }
            }
            "Lean.Parser.Term.do" => {
                // `do e`, `do return e`, `do pure e`: one statement.
                let seq = arg(&rhs, 1);
                let items = match seq.node_kind().map(|k| q.h.st_ref().names.display(k))?.as_str() {
                    "Lean.Parser.Term.doSeqIndent" => arg(&seq, 0),
                    "Lean.Parser.Term.doSeqBracketed" => arg(&seq, 1),
                    _ => return None,
                };
                let (item, lets) = items.args().split_last()?;
                for item in lets {
                    idents.push(let_ident(q, &arg(item, 0))?);
                }
                let elem = arg(item, 0);
                match elem.node_kind().map(|k| q.h.st_ref().names.display(k))?.as_str() {
                    "Lean.Parser.Term.doExpr" => arg(&elem, 0),
                    "Lean.Parser.Term.doReturn" => arg(&arg(&elem, 1), 0),
                    _ => return None,
                }
            }
            _ => return None,
        };
    }
    None
}

/// The name of `elabMacroRulesAux`'s `aux_def macroRules k`.
pub fn rules_name<H: Host>(h: &mut H, kind: Kind, k: Name) -> Name {
    let mr = h.st().names.of("macroRules");
    aux_def_name(h, &[mr, k], matches!(kind, Kind::Local))
}

/// The macro of kind `k` whose alternatives are `alts` (a pattern and its quotation's content), for native expansion
/// (`native_macro`) when each alternative is covered and its quotation's variables are its pattern's.
pub fn native<H: Host>(h: &mut H, kind: Kind, k: Name, decl: Name, alts: &[(Pat, Quoted)], out: &mut Out) {
    let built = (|| {
        let mut q = Q::new(&mut *h);
        let mut native = Vec::new();
        for (p, t) in alts {
            let p = q.native_pattern(p)?;
            let mut content = q.native_template(&t.content)?;
            for &(x, id) in t.idents.iter().rev() {
                super::native_macro::fix_ident(&mut content, x, id);
            }
            let t = content;
            if !super::native_macro::closed(&p, &t) {
                return Err(super::Error::from("native macro: a quotation variable the pattern does not bind"));
            }
            native.push((p, t));
        }
        Ok(native)
    })();
    match built {
        Ok(alts) => out.native_macros.push((kind, super::native_macro::NativeMacro { kind: k, decl, alts })),
        Err(e) => {
            if std::env::var_os("SHOMEI_DEBUG_MACROS").is_some() {
                eprintln!("[macros] {} is not a template: {e:?}", h.st_ref().names.display(k));
            }
        }
    }
}

/// An `elab_rules` command (Lean's `elabElabRules`): the alternatives grouped by kind as `macro_rules`' are.  The
/// elaborators are code, which Shomei does not run: the kinds they are for are recorded as opaque.
pub fn elab_rules<H: Host>(h: &mut H, stx: &Stx, out: &mut Out) -> R<()> {
    let kind = attr_kind(h, stx, 2)?;
    let alts: Vec<Stx> = arg(&arg(stx, 7), 0).args().to_vec();
    let groups = kind_groups(h, &arg(stx, 4), alts, "elab_rules")?;
    for group in groups {
        out.elabs.push((group.kind, kind));
    }
    Ok(())
}
