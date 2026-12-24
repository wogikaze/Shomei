//! Lean syntax in expression metadata. Its source substrings and names outlive the parser and module that made it.
use crate::name::{Name, Names, Part};
use crate::syntax::{Info, Node, Pre, Syntax};
use serde::{Deserialize, Serialize};
use std::hash::{Hash, Hasher};
use std::sync::Arc;

#[derive(Clone, PartialEq, Eq, Hash, Debug, Serialize, Deserialize)]
pub(crate) enum Component {
    Str(Arc<str>),
    Num(u64),
}

#[derive(Clone, PartialEq, Eq, Hash, Debug, Serialize, Deserialize)]
pub(crate) struct SyntaxName(Box<[Component]>);

impl SyntaxName {
    pub fn capture(names: &Names, name: Name) -> Self {
        Self(
            names
                .parts(name)
                .into_iter()
                .map(|p| match p {
                    Part::Str(s) => Component::Str(names.sym_str(s).into()),
                    Part::Num(n) => Component::Num(n),
                })
                .collect(),
        )
    }

    pub fn intern(&self, names: &mut Names) -> Name {
        self.0.iter().fold(Name::ANON, |p, c| match c {
            Component::Str(s) => names.str(p, s),
            Component::Num(n) => names.num(p, *n),
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub(crate) struct Substring {
    pub source: usize,
    pub start: usize,
    pub end: usize,
}

impl Substring {
    fn text(self, sources: &[Arc<str>]) -> &str {
        let source = &sources[self.source];
        let bound = |i| {
            if source.is_char_boundary(i) {
                i
            } else {
                source.len()
            }
        };
        source.get(bound(self.start)..bound(self.end)).unwrap_or("")
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug, Serialize, Deserialize)]
pub(crate) enum Source {
    None,
    Synthetic(usize, usize, bool),
    Original(Substring, usize, Substring, usize),
}

#[derive(Clone, PartialEq, Eq, Hash, Debug, Serialize, Deserialize)]
pub(crate) enum Resolved {
    Namespace(SyntaxName),
    Decl(SyntaxName, Vec<Arc<str>>),
}

#[derive(Clone, PartialEq, Eq, Hash, Debug, Serialize, Deserialize)]
pub(crate) enum Tree {
    Missing,
    Atom(Source, Arc<str>),
    Ident(Source, Substring, SyntaxName, Vec<Resolved>),
    Node(Source, SyntaxName, Box<[Tree]>),
}

/// A syntax value owns each backing source once. Multiple raw substrings of the same file refer to its index.
#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub(crate) struct SyntaxValue {
    pub sources: Vec<Arc<str>>,
    pub tree: Tree,
}

impl Hash for SyntaxValue {
    fn hash<H: Hasher>(&self, h: &mut H) {
        self.tree.hash(h);
        for source in &self.sources {
            source.len().hash(h);
        }
    }
}

pub(crate) fn intern_source(sources: &mut Vec<Arc<str>>, s: &Arc<str>) -> usize {
    if let Some(i) = sources.iter().position(|t| Arc::ptr_eq(s, t) || s == t) {
        return i;
    }
    sources.push(s.clone());
    sources.len() - 1
}

impl SyntaxValue {
    pub fn capture(stx: &Syntax, names: &Names, src: &Arc<str>) -> Self {
        let mut sources = Vec::new();
        let tree = Tree::capture(stx, names, src, &mut sources);
        Self { sources, tree }
    }

    pub fn to_syntax(&self, names: &mut Names) -> Syntax {
        self.tree.to_syntax(names)
    }

    pub fn equiv(&self, rhs: &Self) -> bool {
        self.tree.equiv(&rhs.tree, &self.sources, &rhs.sources)
    }
}

impl Tree {
    fn capture(stx: &Syntax, names: &Names, src: &Arc<str>, sources: &mut Vec<Arc<str>>) -> Self {
        let mut span = |a: u32, b: u32| Substring {
            source: intern_source(sources, src),
            start: a as usize,
            end: b as usize,
        };
        let info = match stx.1 {
            Info::None => Source::None,
            Info::Synth {
                pos,
                end,
                canonical,
            } => Source::Synthetic(pos as usize, end as usize, canonical),
            Info::Orig {
                lead,
                pos,
                end,
                trail,
            } => Source::Original(
                span(lead, pos),
                pos as usize,
                span(end, trail),
                end as usize,
            ),
        };
        let name = |n| SyntaxName::capture(names, n);
        match &*stx.0 {
            Node::Missing => Self::Missing,
            Node::Atom(s) => Self::Atom(info, s.clone()),
            Node::Ident(n, ps) => {
                let raw = if let Info::Orig { pos, end, .. } = stx.1 {
                    span(pos, end)
                } else {
                    let source: Arc<str> = names.display(*n).into();
                    Substring {
                        start: 0,
                        end: source.len(),
                        source: intern_source(sources, &source),
                    }
                };
                let ps = ps
                    .iter()
                    .map(|p| match p {
                        Pre::Namespace(ns) => Resolved::Namespace(name(*ns)),
                        Pre::Decl(n, fs) => Resolved::Decl(name(*n), fs.clone()),
                    })
                    .collect();
                Self::Ident(info, raw, name(*n), ps)
            }
            Node::Node(k, xs) => Self::Node(
                info,
                name(*k),
                xs.iter()
                    .map(|s| Self::capture(s, names, src, sources))
                    .collect(),
            ),
        }
    }

    pub fn to_syntax(&self, names: &mut Names) -> Syntax {
        let (source, node) = match self {
            Self::Missing => return Syntax::missing(),
            Self::Atom(info, a) => (info, Node::Atom(a.clone())),
            Self::Ident(info, _, n, ps) => {
                let n = n.intern(names);
                let ps = ps
                    .iter()
                    .map(|p| match p {
                        Resolved::Namespace(n) => Pre::Namespace(n.intern(names)),
                        Resolved::Decl(n, fs) => Pre::Decl(n.intern(names), fs.clone()),
                    })
                    .collect();
                (info, Node::Ident(n, ps))
            }
            Self::Node(info, n, xs) => {
                let n = n.intern(names);
                let args = xs.iter().map(|x| x.to_syntax(names)).collect();
                (info, Node::Node(n, args))
            }
        };
        let info = match source {
            Source::None => Info::None,
            Source::Synthetic(pos, end, canonical) => Info::Synth {
                pos: *pos as u32,
                end: *end as u32,
                canonical: *canonical,
            },
            Source::Original(lead, pos, trail, end) => Info::Orig {
                lead: lead.start as u32,
                pos: *pos as u32,
                end: *end as u32,
                trail: trail.end as u32,
            },
        };
        Syntax::with_info(node, info)
    }

    /// Lean's `Syntax.structEq`: source information is ignored and identifier spelling is compared by content.
    fn equiv(&self, rhs: &Self, left: &[Arc<str>], right: &[Arc<str>]) -> bool {
        match (self, rhs) {
            (Self::Missing, Self::Missing) => true,
            (Self::Atom(_, a), Self::Atom(_, b)) => a == b,
            (Self::Ident(_, a, n, p), Self::Ident(_, b, m, q)) => {
                n == m && p == q && a.text(left) == b.text(right)
            }
            (Self::Node(_, n, a), Self::Node(_, m, b)) => {
                n == m
                    && a.len() == b.len()
                    && a.iter().zip(b).all(|(x, y)| x.equiv(y, left, right))
            }
            _ => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn syntax_equivalence_uses_raw_identifier_text_and_ignores_positions() {
        let mut names = Names::fresh();
        let name = names.of("a");
        let kind = names.of("pair");
        let capture = |source: &str, start: u32, end: u32| {
            let ident = Syntax::with_info(
                Node::Ident(name, Vec::new()),
                Info::Orig {
                    lead: start,
                    pos: start,
                    end,
                    trail: end,
                },
            );
            let pair = Syntax::node(kind, vec![ident.clone(), ident]);
            SyntaxValue::capture(&pair, &names, &source.into())
        };
        let plain = capture("a", 0, 1);
        let shifted = capture("   a", 3, 4);
        let quoted = capture("«a»", 0, 5);
        assert_eq!(plain.sources.len(), 1);
        assert_ne!(plain, shifted);
        assert!(plain.equiv(&shifted));
        assert!(!plain.equiv(&quoted));
        let bytes = bincode::serialize(&shifted).unwrap();
        assert_eq!(
            bincode::deserialize::<SyntaxValue>(&bytes).unwrap(),
            shifted
        );
    }
}
