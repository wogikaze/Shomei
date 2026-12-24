//! The syntax trees the parser produces, with source information as stock's `Syntax` carries it (positions are
//! byte offsets into the file).
use crate::name::Name;
use std::sync::Arc;

/// Lean's `SourceInfo`: `Orig` spans `pos..end` with leading whitespace from `lead` and trailing whitespace to
/// `trail`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[derive(serde::Serialize, serde::Deserialize)]
pub enum Info {
    None,
    Orig { lead: u32, pos: u32, trail: u32, end: u32 },
    Synth { pos: u32, end: u32, canonical: bool },
}

impl Info {
    pub fn pos(self) -> Option<u32> {
        match self {
            Info::None => None,
            Info::Orig { pos, .. } | Info::Synth { pos, .. } => Some(pos),
        }
    }
    /// Lean's `SourceInfo.getTailPos?`.
    pub fn end(self) -> Option<u32> {
        match self {
            Info::None => None,
            Info::Orig { end, .. } | Info::Synth { end, .. } => Some(end),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
#[derive(serde::Serialize, serde::Deserialize)]
pub enum Stx {
    Missing,
    Atom(Info, Arc<str>),
    /// An identifier: its source span `raw`, its value, and its preresolved names (Lean's `Syntax.Preresolved`:
    /// namespaces, and declarations with fields; only macro expansions and quotations make any).
    Ident(Info, (u32, u32), Name, Vec<crate::syntax::Pre>),
    Node(Info, Name, Arc<[Stx]>),
}

impl Stx {
    pub fn node(kind: Name, args: Vec<Stx>) -> Stx {
        Stx::Node(Info::None, kind, args.into())
    }
    /// The elaborator's tree (`crate::syntax::Syntax`), with this one's source information.
    pub fn to_syntax(&self) -> crate::syntax::Syntax {
        use crate::syntax::{Node, Syntax};
        match self {
            Stx::Missing => Syntax::missing(),
            Stx::Atom(i, v) => Syntax::with_info(Node::Atom(v.clone()), *i),
            Stx::Ident(i, _, n, pre) => Syntax::with_info(Node::Ident(*n, pre.clone()), *i),
            Stx::Node(i, k, a) => Syntax::with_info(Node::Node(*k, a.iter().map(Stx::to_syntax).collect()), *i),
        }
    }
    /// The parser's tree of an elaborator's tree, with its source information.
    pub fn of_syntax(s: &crate::syntax::Syntax) -> Stx {
        use crate::syntax::Node;
        match &*s.0 {
            Node::Missing => Stx::Missing,
            Node::Atom(v) => Stx::Atom(s.1, v.clone()),
            Node::Ident(n, pre) => {
                let span = match s.1 {
                    Info::Orig { pos, end, .. } => (pos, end),
                    _ => (0, 0),
                };
                Stx::Ident(s.1, span, *n, pre.clone())
            }
            Node::Node(k, a) => Stx::Node(s.1, *k, a.iter().map(Stx::of_syntax).collect::<Vec<_>>().into()),
        }
    }
    /// Lean's `Syntax.structEq`: equal up to source information, identifiers by value and preresolved names (not
    /// by their source text, which the tree does not keep).
    pub fn struct_eq(&self, o: &Stx) -> bool {
        match (self, o) {
            (Stx::Missing, Stx::Missing) => true,
            (Stx::Atom(_, a), Stx::Atom(_, b)) => a == b,
            (Stx::Ident(_, _, a, p), Stx::Ident(_, _, b, q)) => a == b && p == q,
            (Stx::Node(_, k, a), Stx::Node(_, l, b)) => k == l && a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x.struct_eq(y)),
            _ => false,
        }
    }
    pub fn args(&self) -> &[Stx] {
        match self {
            Stx::Node(_, _, a) => a,
            _ => &[],
        }
    }
    /// The node kind, for nodes.
    pub fn node_kind(&self) -> Option<Name> {
        match self {
            Stx::Node(_, k, _) => Some(*k),
            _ => None,
        }
    }
    /// Lean's `isNone`: missing, or an empty null node.
    pub fn is_none(&self, null: Name) -> bool {
        match self {
            Stx::Missing => true,
            Stx::Node(_, k, a) => *k == null && a.is_empty(),
            _ => false,
        }
    }
    /// The tree with `info` as the information of each atom, identifier and node that has none, as a quotation's
    /// syntax has `SourceInfo.fromRef` of its reference.
    pub fn with_ref_info(&self, info: Info) -> Stx {
        let own = |i: &Info| if matches!(i, Info::None) { info } else { *i };
        match self {
            Stx::Missing => Stx::Missing,
            Stx::Atom(i, v) => Stx::Atom(own(i), v.clone()),
            Stx::Ident(i, raw, n, pre) => Stx::Ident(own(i), *raw, *n, pre.clone()),
            Stx::Node(i, k, args) => Stx::Node(own(i), *k, args.iter().map(|a| a.with_ref_info(info)).collect()),
        }
    }
    /// Lean's `hasMissing`.
    pub fn has_missing(&self) -> bool {
        match self {
            Stx::Missing => true,
            Stx::Node(_, _, a) => a.iter().any(Stx::has_missing),
            _ => false,
        }
    }
    /// Lean's `getTailInfo?`.
    pub fn tail_info(&self) -> Option<Info> {
        match self {
            Stx::Atom(i, _) | Stx::Ident(i, ..) => Some(*i),
            Stx::Node(Info::None, _, a) => a.iter().rev().find_map(Stx::tail_info),
            Stx::Node(i, ..) => Some(*i),
            Stx::Missing => None,
        }
    }
    /// Lean's `getHeadInfo?`.
    pub fn head_info(&self) -> Option<Info> {
        match self {
            Stx::Atom(i, _) | Stx::Ident(i, ..) => Some(*i),
            Stx::Node(Info::None, _, a) => a.iter().find_map(Stx::head_info),
            Stx::Node(i, ..) => Some(*i),
            Stx::Missing => None,
        }
    }
    /// Lean's `setTailInfo`: the last atom or identifier gets `info`.
    pub fn set_tail_info(&self, info: Info) -> Stx {
        self.set_tail_aux(info).unwrap_or_else(|| self.clone())
    }
    /// Lean's `setHeadInfo`: the first atom or identifier gets `info`.
    pub fn set_head_info(&self, info: Info) -> Stx {
        self.set_head_aux(info).unwrap_or_else(|| self.clone())
    }
    fn set_head_aux(&self, info: Info) -> Option<Stx> {
        match self {
            Stx::Atom(_, v) => Some(Stx::Atom(info, v.clone())),
            Stx::Ident(_, r, v, pre) => Some(Stx::Ident(info, *r, *v, pre.clone())),
            Stx::Node(i, k, a) => {
                for j in 0..a.len() {
                    if let Some(x) = a[j].set_head_aux(info) {
                        let mut v = a.to_vec();
                        v[j] = x;
                        return Some(Stx::Node(*i, *k, v.into()));
                    }
                }
                None
            }
            Stx::Missing => None,
        }
    }
    fn set_tail_aux(&self, info: Info) -> Option<Stx> {
        match self {
            Stx::Atom(_, v) => Some(Stx::Atom(info, v.clone())),
            Stx::Ident(_, r, v, pre) => Some(Stx::Ident(info, *r, *v, pre.clone())),
            Stx::Node(i, k, a) => {
                for j in (0..a.len()).rev() {
                    if let Some(x) = a[j].set_tail_aux(info) {
                        let mut v = a.to_vec();
                        v[j] = x;
                        return Some(Stx::Node(*i, *k, v.into()));
                    }
                }
                None
            }
            Stx::Missing => None,
        }
    }
}
