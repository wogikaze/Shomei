//! Macros whose every alternative's right side is a syntax quotation (`notation`, the mixfix commands, `macro`,
//! `macro_rules`), expanded without running code: the alternatives' patterns tested as Lean's `match_syntax` tests
//! them (`getHeadInfo`), and the quotation built with its antiquotations substituted, each identifier with the
//! expansion's macro scope in the quotation context (`addMacroScope`) and the names the quotation preresolved it to
//! where the macro was declared.
//!
//! Started from leap-elab's `native_macro.rs`, which covers antiquotations of single syntax trees.  The optional
//! parts and repetitions (`$x?`, `$xs*`, `$xs,*`, `$[…]?`, `$[…]*`, `$[…],*`) and token antiquotations are Shomei's:
//! the specification counts a macro with them among the declarative ones (`language/syntax-extension.md`).
use crate::name::{Name, Names};
use crate::syntax::{Info, Node, Pre, Syntax};
use std::sync::Arc;

/// What a pattern variable is bound to.
#[derive(Clone, Debug)]
pub enum Val {
    Stx(Syntax),
    /// Of `$x?` or a variable inside `$[…]?`: what was there, if anything.
    Opt(Option<Box<Val>>),
    /// Of `$xs*` or a variable inside `$[…]*` or `$[…],*`: one value for each repetition.
    Many(Vec<Val>),
    /// Of `$xs,*`: the elements with the separators between them (Lean's `TSepArray.elemsAndSeps`).
    Sep(Vec<Syntax>),
}

/// The variables a pattern bound, innermost last.
pub type Binds = Vec<(Name, Val)>;

/// A pattern of a macro alternative, as Lean's compiled match tests it.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub enum Pat {
    /// An atom, `_`, or an antiquotation of a syntax category: no test; binds the variable if any.
    Any(Option<Name>),
    /// An antiquotation of node kinds: one of them; binds the variable if any.
    Kinds(Vec<Name>, Option<Name>),
    /// A node of a kind (`isOfKind`), its arguments' patterns tested on `getArg`.
    Node(Name, Vec<Pat>),
    /// A `null` node of exactly as many arguments (`matchesNull`).
    Null(Vec<Pat>),
    /// An identifier, up to macro scopes (`matchesIdent`).
    Ident(Name),
    /// A literal of a kind with its text (`matchesLit`).
    Lit(Name, Arc<str>),
    /// `$xs*` as the only argument of a node: no test; the node's arguments.
    Many(Option<Name>),
    /// `$xs,*` as the only argument of a node: no test; the node's arguments, separators included.
    Sep(Option<Name>),
    /// `$x?` as the only argument of a node: no test; `Syntax.getOptional?`.
    Opt(Option<Name>),
    /// `$[…]?` as the only argument of a node: an empty node, or the contents; `ids` are the variables of the
    /// contents.
    OptScope(Box<Pat>, Vec<Name>),
    /// `$[…]*` or `$[…],*` as the only argument of a node: the contents for each argument (each other one when
    /// `sep`).
    ManyScope { each: Box<Pat>, ids: Vec<Name>, sep: bool },
    /// A node with a repetition among its arguments: the arguments before it, the arguments it takes as a `null`
    /// node, the arguments after it.  The node has at least `prefix.len() + suffix.len()` arguments; its kind is
    /// not tested (`HeadCheck.slice`).
    Slice { prefix: Vec<Pat>, slice: Box<Pat>, suffix: Vec<Pat> },
}

/// A quotation's syntax, its antiquotations variables.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub enum Tmpl {
    Atom(Arc<str>),
    /// An atom at the position of the token a variable is bound to (`tk%$x`).
    AtomAt(Arc<str>, Name),
    /// An identifier, the names the quotation preresolved it to, and whether the quotation was hygienic (the
    /// `hygiene` option): its identifiers take the expansion's macro scope.
    Ident(Name, Vec<Pre>, bool),
    Node(Name, Vec<Tmpl>),
    /// An antiquotation of a variable, and the node an identifier it binds becomes where the antiquotation's kind
    /// asks for one (`Coe Ident (TSyntax ``declId)`).
    Var(Name, Option<IdentNode>),
    /// Among a `null` node's arguments, `$xs*`: the elements of `xs`.
    Many(Name),
    /// Among a `null` node's arguments, `$xs,*`: the elements of `xs` with the separator between them.
    Sep(Name, Arc<str>),
    /// Among a `null` node's arguments, `$x?`: `x` when it is there.
    Opt(Name),
    /// Among a `null` node's arguments, `$[…]?`: the contents when every one of `ids` is there.
    OptScope(Vec<Tmpl>, Vec<Name>),
    /// Among a `null` node's arguments, `$[…]*` or `$[…],*`: the contents once for each repetition of `ids`, with
    /// the separator between them if any (`None` for `*`, the empty text for a separator that is no token).
    ManyScope { each: Box<Tmpl>, ids: Vec<Name>, sep: Option<Arc<str>> },
}

/// The node Lean's coercion of an identifier to a syntax kind builds: `mkNode kind #[id, mkNullNode #[]]`.
#[derive(Clone, Copy, Debug, serde::Serialize, serde::Deserialize)]
pub struct IdentNode {
    pub kind: Name,
    pub null: Name,
}

/// A macro the module declared, of syntax kind `kind`: its alternatives, tried in order.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct NativeMacro {
    pub decl: Name,
    pub kind: Name,
    pub alts: Vec<(Pat, Tmpl)>,
}

fn bind(binds: &mut Binds, x: &Option<Name>, v: Val) {
    if let Some(x) = x {
        binds.push((*x, v));
    }
}

/// `Syntax.isNone`.
fn is_none(names: &mut Names, s: &Syntax) -> bool {
    match &*s.0 {
        Node::Missing => true,
        Node::Node(k, args) => args.is_empty() && *k == names.of("null"),
        _ => false,
    }
}

/// Whether `s` matches `p`, the variables it binds pushed to `binds`.
pub fn matches(names: &mut Names, p: &Pat, s: &Syntax, binds: &mut Binds) -> bool {
    match p {
        Pat::Any(x) => {
            bind(binds, x, Val::Stx(s.clone()));
            true
        }
        Pat::Kinds(ks, x) => {
            let k = s.kind_in(names);
            if !ks.contains(&k) {
                return false;
            }
            bind(binds, x, Val::Stx(s.clone()));
            true
        }
        Pat::Node(k, ps) => *k == s.kind() && ps.iter().enumerate().all(|(i, p)| matches(names, p, &s.arg(i), binds)),
        Pat::Null(ps) => {
            let null = names.of("null");
            s.kind() == null && s.nargs() == ps.len() && ps.iter().zip(s.args()).all(|(p, a)| matches(names, p, a, binds))
        }
        Pat::Ident(id) => s.ident_name().is_some_and(|n| names.erase_macro_scopes(n) == names.erase_macro_scopes(*id)),
        Pat::Lit(k, v) => *k == s.kind() && s.nargs() == 1 && matches!(&*s.arg(0).0, Node::Atom(a) if a == v),
        Pat::Many(x) => {
            bind(binds, x, Val::Many(s.args().iter().cloned().map(Val::Stx).collect()));
            true
        }
        Pat::Sep(x) => {
            bind(binds, x, Val::Sep(s.args().to_vec()));
            true
        }
        Pat::Opt(x) => {
            // `Syntax.getOptional?`: the argument of a `null` node of one.
            let null = names.of("null");
            let there = (s.kind() == null && s.nargs() == 1).then(|| Box::new(Val::Stx(s.arg(0))));
            bind(binds, x, Val::Opt(there));
            true
        }
        Pat::OptScope(contents, ids) => {
            if is_none(names, s) {
                binds.extend(ids.iter().map(|&x| (x, Val::Opt(None))));
                return true;
            }
            let mut inner = Binds::new();
            if !matches(names, contents, s, &mut inner) {
                return false;
            }
            for &x in ids {
                let v = inner.iter().rev().find(|(y, _)| *y == x).map(|(_, v)| Box::new(v.clone()));
                binds.push((x, Val::Opt(v)));
            }
            true
        }
        Pat::ManyScope { each, ids, sep } => {
            let mut columns: Vec<Vec<Val>> = vec![Vec::new(); ids.len()];
            // `Array.getSepElems`: every other argument.
            for element in s.args().iter().step_by(if *sep { 2 } else { 1 }) {
                let mut inner = Binds::new();
                if !matches(names, each, element, &mut inner) {
                    return false;
                }
                for (column, &x) in columns.iter_mut().zip(ids) {
                    match inner.iter().rev().find(|(y, _)| *y == x) {
                        Some((_, v)) => column.push(v.clone()),
                        None => return false,
                    }
                }
            }
            binds.extend(ids.iter().copied().zip(columns.into_iter().map(Val::Many)));
            true
        }
        Pat::Slice { prefix, slice, suffix } => {
            let args = s.args();
            if args.len() < prefix.len() + suffix.len() {
                return false;
            }
            let end = args.len() - suffix.len();
            let null = names.of("null");
            let middle = Syntax::node(null, args[prefix.len()..end].to_vec());
            prefix.iter().zip(args).all(|(p, a)| matches(names, p, a, binds))
                && matches(names, slice, &middle, binds)
                && suffix.iter().zip(&args[end..]).all(|(p, a)| matches(names, p, a, binds))
        }
    }
}

fn lookup<'a>(binds: &'a Binds, x: Name) -> Option<&'a Val> {
    binds.iter().rev().find(|(y, _)| *y == x).map(|(_, v)| v)
}

/// `mkSepArray`: the elements with the separator between them.
fn separated(elements: Vec<Syntax>, sep: &str, info: Info, null: Name, out: &mut Vec<Syntax>) {
    for (i, element) in elements.into_iter().enumerate() {
        if i > 0 {
            // `getSepStxFromSplice`: a separator that is no token is an empty node.
            out.push(if sep.is_empty() { Syntax::with_info(Node::Node(null, Vec::new()), info) } else { Syntax::with_info(Node::Atom(sep.into()), info) });
        }
        out.push(element);
    }
}

/// What the template `t` adds to the arguments of the node it is an argument of: one syntax tree, or for a
/// repetition as many as it has.  `None` when a variable is not bound to what the template takes it for.
fn instantiate_into(t: &Tmpl, binds: &Binds, info: Info, null: Name, scoped: &mut dyn FnMut(Name) -> Name, out: &mut Vec<Syntax>) -> Option<()> {
    match t {
        Tmpl::Many(x) => match lookup(binds, *x)? {
            Val::Many(vs) => {
                for v in vs {
                    let Val::Stx(s) = v else { return None };
                    out.push(s.clone());
                }
            }
            // `TSepArray` as a `TSyntaxArray`: its elements (`getElems`).
            Val::Sep(es) => out.extend(es.iter().step_by(2).cloned()),
            _ => return None,
        },
        Tmpl::Sep(x, sep) => match lookup(binds, *x)? {
            Val::Sep(es) => out.extend(es.iter().cloned()),
            // `TSyntaxArray` as a `TSepArray`: `mkSepArray`.
            Val::Many(vs) => {
                let mut elements = Vec::with_capacity(vs.len());
                for v in vs {
                    let Val::Stx(s) = v else { return None };
                    elements.push(s.clone());
                }
                separated(elements, sep, info, null, out);
            }
            _ => return None,
        },
        Tmpl::Opt(x) => match lookup(binds, *x)? {
            Val::Opt(Some(v)) => {
                let Val::Stx(s) = &**v else { return None };
                out.push(s.clone());
            }
            Val::Opt(None) => {}
            _ => return None,
        },
        Tmpl::OptScope(contents, ids) => {
            let mut inner = binds.clone();
            for &x in ids {
                match lookup(binds, x)? {
                    Val::Opt(Some(v)) => inner.push((x, (**v).clone())),
                    Val::Opt(None) => return Some(()),
                    _ => return None,
                }
            }
            for c in contents {
                instantiate_into(c, &inner, info, null, scoped, out)?;
            }
        }
        Tmpl::ManyScope { each, ids, sep } => {
            // `Array.zip`: as many repetitions as the shortest of the variables has.
            let mut columns: Vec<Vec<Val>> = Vec::with_capacity(ids.len());
            for &x in ids {
                columns.push(match lookup(binds, x)? {
                    Val::Many(vs) => vs.clone(),
                    Val::Sep(es) => es.iter().step_by(2).cloned().map(Val::Stx).collect(),
                    _ => return None,
                });
            }
            let n = columns.iter().map(Vec::len).min().unwrap_or(0);
            let mut elements = Vec::with_capacity(n);
            for i in 0..n {
                let mut inner = binds.clone();
                inner.extend(ids.iter().copied().zip(columns.iter().map(|c| c[i].clone())));
                elements.push(instantiate(each, &inner, info, null, scoped)?);
            }
            match sep {
                Some(sep) => separated(elements, sep, info, null, out),
                None => out.extend(elements),
            }
        }
        _ => out.push(instantiate(t, binds, info, null, scoped)?),
    }
    Some(())
}

/// The syntax of the template with the variables' values in it.  Quoted syntax uses the macro invocation's source
/// information and scope; antiquoted syntax keeps its own.  `None` when a variable is not bound to what the
/// template takes it for (in Lean, the macro would not have been accepted).
pub fn instantiate(t: &Tmpl, binds: &Binds, info: Info, null: Name, scoped: &mut dyn FnMut(Name) -> Name) -> Option<Syntax> {
    let node = match t {
        Tmpl::Atom(v) => Node::Atom(v.clone()),
        Tmpl::AtomAt(v, x) => {
            // `SourceInfo.fromRef tk (canonical := true)`.
            let Val::Stx(token) = lookup(binds, *x)? else { return None };
            let at = match (token.head_pos(), token.tail_end()) {
                (Some(pos), Some(end)) => Info::Synth { pos, end, canonical: true },
                _ => info,
            };
            return Some(Syntax::with_info(Node::Atom(v.clone()), at));
        }
        Tmpl::Ident(n, pre, hygienic) => Node::Ident(if *hygienic { scoped(*n) } else { *n }, pre.clone()),
        Tmpl::Node(k, args) => {
            let mut out = Vec::with_capacity(args.len());
            for a in args {
                instantiate_into(a, binds, info, null, scoped, &mut out)?;
            }
            Node::Node(*k, out)
        }
        Tmpl::Var(x, coe) => {
            let Val::Stx(s) = lookup(binds, *x)? else { return None };
            return Some(match coe {
                Some(c) if matches!(&*s.0, Node::Ident(..)) => Syntax::node(c.kind, vec![s.clone(), Syntax::node(c.null, vec![])]),
                _ => s.clone(),
            });
        }
        // A repetition outside a node's arguments has nowhere to go.
        Tmpl::Many(_) | Tmpl::Sep(..) | Tmpl::Opt(_) | Tmpl::OptScope(..) | Tmpl::ManyScope { .. } => return None,
    };
    Some(Syntax::with_info(node, info))
}

/// The template with the identifier `id`, as it is written, for the variable `x` (`let x := mkIdent id`).
pub fn fix_ident(t: &mut Tmpl, x: Name, id: Name) {
    match t {
        Tmpl::Var(y, coe) if *y == x => {
            let written = Tmpl::Ident(id, vec![], false);
            *t = match coe {
                Some(c) => Tmpl::Node(c.kind, vec![written, Tmpl::Node(c.null, vec![])]),
                None => written,
            };
        }
        Tmpl::Node(_, ts) | Tmpl::OptScope(ts, _) => ts.iter_mut().for_each(|t| fix_ident(t, x, id)),
        Tmpl::ManyScope { each, .. } => fix_ident(each, x, id),
        _ => {}
    }
}

/// How a pattern binds a variable: as one syntax tree, as an optional one, as a repetition; a repetition of
/// repetitions, and so on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Shape {
    Stx,
    /// `$x?`, `$xs*`, `$xs,*`, or a variable of this many enclosing `$[…]` (the template checks which).
    Nested,
}

fn bound(p: &Pat, depth: usize, out: &mut Vec<(Name, Shape)>) {
    let shape = if depth == 0 { Shape::Stx } else { Shape::Nested };
    match p {
        Pat::Any(x) | Pat::Kinds(_, x) => out.extend(x.iter().map(|&x| (x, shape))),
        Pat::Many(x) | Pat::Sep(x) | Pat::Opt(x) => out.extend(x.iter().map(|&x| (x, Shape::Nested))),
        Pat::Node(_, ps) | Pat::Null(ps) => ps.iter().for_each(|p| bound(p, depth, out)),
        Pat::OptScope(p, _) | Pat::ManyScope { each: p, .. } => bound(p, depth + 1, out),
        Pat::Slice { prefix, slice, suffix } => {
            prefix.iter().for_each(|p| bound(p, depth, out));
            bound(slice, depth, out);
            suffix.iter().for_each(|p| bound(p, depth, out));
        }
        Pat::Ident(_) | Pat::Lit(..) => {}
    }
}

fn uses(t: &Tmpl, vs: &[(Name, Shape)], depth: usize) -> bool {
    let has = |x: &Name, nested: bool| vs.iter().rev().find(|(y, _)| y == x).is_some_and(|(_, s)| nested || depth > 0 || *s == Shape::Stx);
    match t {
        Tmpl::Var(x, _) | Tmpl::AtomAt(_, x) => has(x, false),
        Tmpl::Many(x) | Tmpl::Sep(x, _) | Tmpl::Opt(x) => has(x, true),
        Tmpl::Node(_, ts) => ts.iter().all(|t| uses(t, vs, depth)),
        Tmpl::OptScope(ts, ids) => ids.iter().all(|x| has(x, true)) && ts.iter().all(|t| uses(t, vs, depth + 1)),
        Tmpl::ManyScope { each, ids, .. } => ids.iter().all(|x| has(x, true)) && uses(each, vs, depth + 1),
        Tmpl::Atom(_) | Tmpl::Ident(..) => true,
    }
}

/// Whether every variable of `t` is one `p` binds.  Whether each is bound to what the template takes it for is
/// found when the template is instantiated.
pub fn closed(p: &Pat, t: &Tmpl) -> bool {
    let mut vs = Vec::new();
    bound(p, 0, &mut vs);
    uses(t, &vs, 0)
}
