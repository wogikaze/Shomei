//! Syntax trees as literals, for the commands and terms native code builds as Lean code builds them with quotations
//! (a deriving handler's `elabCommand`). A template is a tree in s-expression form: `(kind arg…)` a node, `"…"` an
//! atom (Rust string escapes), `` `name `` an identifier, `$x` the tree bound to `x`, and `$x*` the trees bound to
//! `x` spliced among the node's arguments.  A name with parentheses is in `«»`.
use super::Elab;
use crate::core::Core;
use crate::syntax::{Info, Node, Syntax};
use std::sync::Arc;

/// A template's tree.
#[derive(Debug)]
enum T {
    Node(String, Vec<T>),
    Atom(Arc<str>),
    Ident(String),
    Hole(String),
    Splice(String),
}

/// What a template's variable stands for.
pub enum Bind {
    One(Syntax),
    Many(Vec<Syntax>),
}

thread_local! {
    static PARSED: std::cell::RefCell<rustc_hash::FxHashMap<usize, Arc<T>>> = Default::default();
}

fn parse(src: &str) -> T {
    let mut chars = src.chars().peekable();
    let t = parse_tree(&mut chars);
    skip_ws(&mut chars);
    assert!(chars.peek().is_none(), "template: text after the tree: {src}");
    t
}

fn skip_ws(cs: &mut std::iter::Peekable<std::str::Chars>) {
    while cs.peek().is_some_and(|c| c.is_whitespace()) {
        cs.next();
    }
}

fn word(cs: &mut std::iter::Peekable<std::str::Chars>) -> String {
    let (mut w, mut quoted) = (String::new(), false);
    while let Some(&c) = cs.peek() {
        if !quoted && (c.is_whitespace() || c == '(' || c == ')') {
            break;
        }
        match c {
            '«' | '»' => quoted = c == '«',
            _ => w.push(c),
        }
        cs.next();
    }
    w
}

fn parse_tree(cs: &mut std::iter::Peekable<std::str::Chars>) -> T {
    skip_ws(cs);
    match cs.peek().copied() {
        Some('(') => {
            cs.next();
            skip_ws(cs);
            let kind = word(cs);
            let mut args = Vec::new();
            loop {
                skip_ws(cs);
                if cs.peek() == Some(&')') {
                    cs.next();
                    return T::Node(kind, args);
                }
                args.push(parse_tree(cs));
            }
        }
        Some('"') => {
            cs.next();
            let mut s = String::new();
            loop {
                match cs.next().expect("template: unterminated atom") {
                    '"' => return T::Atom(s.into()),
                    '\\' => match cs.next().expect("template: escape") {
                        'n' => s.push('\n'),
                        c => s.push(c),
                    },
                    c => s.push(c),
                }
            }
        }
        Some('`') => {
            cs.next();
            T::Ident(word(cs))
        }
        Some('$') => {
            cs.next();
            let w = word(cs);
            match w.strip_suffix('*') {
                Some(x) => T::Splice(x.to_string()),
                None => T::Hole(w),
            }
        }
        c => panic!("template: unexpected {c:?}"),
    }
}

impl<C: Core> Elab<C> {
    /// The tree of the template `src` with its variables bound by `binds`.
    pub(super) fn stx(&mut self, src: &'static str, binds: &[(&str, Bind)]) -> Syntax {
        self.stx_with_info(Info::None, src, binds)
    }

    /// Source information on quoted syntax; antiquotations keep their own information.
    pub(super) fn stx_with_info(&mut self, info: Info, src: &'static str, binds: &[(&str, Bind)]) -> Syntax {
        let t = PARSED.with(|p| p.borrow_mut().entry(src.as_ptr() as usize).or_insert_with(|| Arc::new(parse(src))).clone());
        let mut out = self.stx_go(&t, binds, info);
        assert!(out.len() == 1, "template: a splice at the root");
        out.pop().unwrap()
    }

    fn stx_go(&mut self, t: &T, binds: &[(&str, Bind)], info: Info) -> Vec<Syntax> {
        let find = |x: &str| binds.iter().find(|(y, _)| *y == x).map(|(_, b)| b).unwrap_or_else(|| panic!("template: unbound ${x}"));
        match t {
            T::Node(k, args) => {
                let kind = self.m.st().names.of(k);
                let args = args.iter().flat_map(|a| self.stx_go(a, binds, info)).collect();
                vec![Syntax::with_info(Node::Node(kind, args), info)]
            }
            T::Atom(a) => vec![Syntax::with_info(Node::Atom(a.clone()), info)],
            T::Ident(n) => vec![Syntax::with_info(Node::Ident(self.m.st().names.of(n), Vec::new()), info)],
            T::Hole(x) => match find(x) {
                Bind::One(s) => vec![s.clone()],
                Bind::Many(_) => panic!("template: ${x} is a list"),
            },
            T::Splice(x) => match find(x) {
                Bind::Many(ss) => ss.clone(),
                Bind::One(_) => panic!("template: ${x}* is one tree"),
            },
        }
    }
}
