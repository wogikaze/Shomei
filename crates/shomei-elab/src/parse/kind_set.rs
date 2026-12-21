//! Lean's `SyntaxNodeKindSet` (a `PersistentHashMap SyntaxNodeKind Unit`): the order `forM` visits its kinds in, from
//! the order they were inserted, as the parser attribute registers a parser's kinds (`collectKinds {}`, then
//! `kinds.forM addSyntaxNodeKind`).
use crate::name::{Name, Names, Part};

const SHIFT: u32 = 5;
const BRANCHING: usize = 1 << SHIFT;
const MAX_DEPTH: u32 = 7;
const MAX_COLLISIONS: usize = 4;

enum Node {
    Entries(Vec<Entry>),
    Collision(Vec<Name>),
}

enum Entry {
    Null,
    Key(Name),
    Ref(Box<Node>),
}

fn empty() -> Node {
    Node::Entries((0..BRANCHING).map(|_| Entry::Null).collect())
}

/// Lean's `Name.hash`.
fn hash(names: &Names, n: Name) -> u64 {
    if n.is_anon() {
        return 1723;
    }
    let p = hash(names, names.prefix(n));
    let k = match names.part(n) {
        Part::Str(s) => shomei_store::hash::string(names.sym_str(s).as_bytes()),
        Part::Num(v) => v,
    };
    shomei_store::hash::mix(p, k)
}

/// `PersistentHashMap.insertAux`, keys only.
fn insert(names: &Names, node: Node, h: u64, depth: u32, k: Name) -> Node {
    match node {
        Node::Collision(mut keys) => {
            if !keys.contains(&k) {
                keys.push(k);
            }
            if depth >= MAX_DEPTH || keys.len() < MAX_COLLISIONS {
                return Node::Collision(keys);
            }
            keys.into_iter().fold(empty(), |acc, k| {
                let h = hash(names, k) >> (SHIFT * (depth - 1));
                insert(names, acc, h, depth, k)
            })
        }
        Node::Entries(mut entries) => {
            let j = (h & (BRANCHING as u64 - 1)) as usize;
            entries[j] = match std::mem::replace(&mut entries[j], Entry::Null) {
                Entry::Null => Entry::Key(k),
                Entry::Ref(n) => Entry::Ref(Box::new(insert(names, *n, h >> SHIFT, depth + 1, k))),
                Entry::Key(k2) if k2 == k => Entry::Key(k),
                Entry::Key(k2) => Entry::Ref(Box::new(Node::Collision(vec![k2, k]))),
            };
            Node::Entries(entries)
        }
    }
}

fn visit(node: &Node, out: &mut Vec<Name>) {
    match node {
        Node::Collision(keys) => out.extend(keys.iter().copied()),
        Node::Entries(entries) => {
            for e in entries {
                match e {
                    Entry::Null => {}
                    Entry::Key(k) => out.push(*k),
                    Entry::Ref(n) => visit(n, out),
                }
            }
        }
    }
}

/// The kinds inserted in the order `inserted`, each once, in the order the set's `forM` visits them.
pub fn order(names: &Names, inserted: &[Name]) -> Vec<Name> {
    let mut root = empty();
    for &k in inserted {
        root = insert(names, root, hash(names, k), 1, k);
    }
    let mut out = Vec::new();
    visit(&root, &mut out);
    out
}
