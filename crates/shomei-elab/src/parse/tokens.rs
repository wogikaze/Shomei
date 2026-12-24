//! The token table: Lean's `TokenTable`, a trie of the declared tokens, matched by longest prefix; and [`TokenStr`], a token
//! as parser data holds it.
use im::HashSet;
use std::collections::VecDeque;
use std::sync::Arc;

/// A token, interned for the thread: its text is held once and never freed, so that a token is copied without a write
/// (no reference count), and parser data a lanes build's zygote made stays in the pages its lanes share. Tokens compare
/// and hash by their text, as `str` does, so a table keyed by them is looked up by a `&str`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct TokenStr(&'static str);

thread_local! {
    static TOKENS: std::cell::RefCell<rustc_hash::FxHashSet<&'static str>> = Default::default();
}

impl TokenStr {
    pub fn new(s: &str) -> TokenStr {
        TOKENS.with_borrow_mut(|set| match set.get(s) {
            Some(&t) => TokenStr(t),
            None => {
                let t: &'static str = Box::leak(s.into());
                set.insert(t);
                TokenStr(t)
            }
        })
    }
    pub fn as_str(self) -> &'static str {
        self.0
    }
}

impl std::ops::Deref for TokenStr {
    type Target = str;
    fn deref(&self) -> &str {
        self.0
    }
}

impl std::borrow::Borrow<str> for TokenStr {
    fn borrow(&self) -> &str {
        self.0
    }
}

impl std::fmt::Display for TokenStr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.0)
    }
}

impl From<&str> for TokenStr {
    fn from(s: &str) -> TokenStr {
        TokenStr::new(s)
    }
}

impl serde::Serialize for TokenStr {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(self.0)
    }
}

impl<'de> serde::Deserialize<'de> for TokenStr {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<TokenStr, D::Error> {
        let s: std::borrow::Cow<'de, str> = serde::Deserialize::deserialize(d)?;
        Ok(TokenStr::new(&s))
    }
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub struct FlatTrieNode {
    pub edge_start: u32,
    pub edge_len: u16,
    pub end: u8,
    pub _pad: u8,
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub struct FlatTrieEdge {
    pub byte: u8,
    pub _pad: [u8; 3],
    pub target: u32,
}

/// Immutable memory-mapped byte trie backing a [`TokenTable`].
#[derive(Clone)]
pub struct FlatTrie {
    mmap: Arc<memmap2::Mmap>,
    nodes_off: usize,
    nodes_len: usize,
    edges_off: usize,
    edges_len: usize,
}

impl FlatTrie {
    pub(crate) fn validate(
        mmap: &Arc<memmap2::Mmap>,
        nodes_off: usize,
        nodes_len: usize,
        edges_off: usize,
        edges_len: usize,
    ) -> Result<(), String> {
        let node_sz = std::mem::size_of::<FlatTrieNode>();
        let edge_sz = std::mem::size_of::<FlatTrieEdge>();
        if nodes_off % std::mem::align_of::<FlatTrieNode>() != 0 || nodes_len % node_sz != 0 {
            return Err("misaligned flat trie nodes".into());
        }
        if edges_off % std::mem::align_of::<FlatTrieEdge>() != 0 || edges_len % edge_sz != 0 {
            return Err("misaligned flat trie edges".into());
        }
        if nodes_off.checked_add(nodes_len).is_none_or(|e| e > mmap.len())
            || edges_off.checked_add(edges_len).is_none_or(|e| e > mmap.len())
        {
            return Err("flat trie out of bounds".into());
        }
        Ok(())
    }

    pub(crate) fn from_validated(
        mmap: Arc<memmap2::Mmap>,
        nodes_off: usize,
        nodes_len: usize,
        edges_off: usize,
        edges_len: usize,
    ) -> Self {
        Self { mmap, nodes_off, nodes_len, edges_off, edges_len }
    }

    #[inline]
    fn nodes(&self) -> &[FlatTrieNode] {
        bytemuck::cast_slice(&self.mmap[self.nodes_off..self.nodes_off + self.nodes_len])
    }

    #[inline]
    fn edges(&self) -> &[FlatTrieEdge] {
        bytemuck::cast_slice(&self.mmap[self.edges_off..self.edges_off + self.edges_len])
    }

    #[inline]
    pub fn same_as(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.mmap, &other.mmap)
            && self.nodes_off == other.nodes_off
            && self.nodes_len == other.nodes_len
            && self.edges_off == other.edges_off
            && self.edges_len == other.edges_len
    }

    pub fn contains(&self, tk: &str) -> bool {
        let nodes = self.nodes();
        if nodes.is_empty() {
            return false;
        }
        let edges = self.edges();
        let mut idx = 0usize;
        for &b in tk.as_bytes() {
            let n = nodes[idx];
            let s = n.edge_start as usize;
            let slice = &edges[s..s + n.edge_len as usize];
            match slice.binary_search_by_key(&b, |e| e.byte) {
                Ok(k) => idx = slice[k].target as usize,
                Err(_) => return false,
            }
        }
        nodes[idx].end != 0
    }

    pub fn longest_match(&self, src: &[u8], i: usize) -> Option<usize> {
        let nodes = self.nodes();
        if nodes.is_empty() {
            return None;
        }
        let edges = self.edges();
        let mut idx = 0usize;
        let mut best = None;
        let mut j = i;
        loop {
            let n = nodes[idx];
            if n.end != 0 {
                best = Some(j - i);
            }
            let Some(&b) = src.get(j) else { return best };
            let s = n.edge_start as usize;
            let slice = &edges[s..s + n.edge_len as usize];
            match slice.binary_search_by_key(&b, |e| e.byte) {
                Ok(k) => {
                    idx = slice[k].target as usize;
                    j += 1;
                }
                Err(_) => return best,
            }
        }
    }

    pub fn for_each(&self, mut cb: impl FnMut(&str)) {
        let nodes = self.nodes();
        if nodes.is_empty() {
            return;
        }
        let edges = self.edges();
        let mut buf = Vec::new();
        fn visit(idx: usize, nodes: &[FlatTrieNode], edges: &[FlatTrieEdge], buf: &mut Vec<u8>, cb: &mut impl FnMut(&str)) {
            let n = nodes[idx];
            if n.end != 0
                && let Ok(s) = std::str::from_utf8(buf)
            {
                cb(s);
            }
            let s = n.edge_start as usize;
            for e in &edges[s..s + n.edge_len as usize] {
                let next = e.target as usize;
                assert!(next > idx && next < nodes.len(), "flat trie edge out of order");
                buf.push(e.byte);
                visit(next, nodes, edges, buf, cb);
                buf.pop();
            }
        }
        visit(0, nodes, edges, &mut buf, &mut cb);
    }
}

#[derive(Default, Clone)]
struct TrieNode {
    /// Children by byte, sorted.
    next: Vec<(u8, Arc<TrieNode>)>,
    /// Whether a token ends here.
    end: bool,
}

#[derive(Clone)]
pub struct TokenTable {
    base: Option<FlatTrie>,
    set: Arc<HashSet<TokenStr>>,
    root: Arc<TrieNode>,
}

impl TokenTable {
    /// Whether the two tables are one that nothing was added to since.
    pub fn shares(&self, other: &TokenTable) -> bool {
        Arc::ptr_eq(&self.set, &other.set) && Arc::ptr_eq(&self.root, &other.root)
    }
}

impl Default for TokenTable {
    fn default() -> TokenTable {
        TokenTable { base: None, set: Arc::new(HashSet::default()), root: Arc::new(TrieNode::default()) }
    }
}

impl TokenTable {
    pub(crate) fn from_flat(base: FlatTrie) -> Self {
        Self { base: Some(base), set: Arc::new(HashSet::default()), root: Arc::new(TrieNode::default()) }
    }

    /// Encode every token in this table into a BFS-ordered flat trie (`target > node_idx`).
    pub(crate) fn encode_flat(&self) -> (Vec<FlatTrieNode>, Vec<FlatTrieEdge>) {
        let mut root = TrieNode::default();
        self.for_each(|tk| {
            if tk.is_empty() {
                return;
            }
            let mut node = &mut root;
            for &b in tk.as_bytes() {
                let i = match node.next.binary_search_by_key(&b, |&(c, _)| c) {
                    Ok(i) => i,
                    Err(i) => {
                        node.next.insert(i, (b, Arc::new(TrieNode::default())));
                        i
                    }
                };
                node = Arc::make_mut(&mut node.next[i].1);
            }
            node.end = true;
        });
        if root.next.is_empty() && !root.end {
            return (Vec::new(), Vec::new());
        }
        let mut nodes = Vec::new();
        let mut edges = Vec::new();
        let mut queue: VecDeque<&TrieNode> = VecDeque::new();
        queue.push_back(&root);
        let mut next_id = 1u32;
        while let Some(node) = queue.pop_front() {
            let edge_start = edges.len() as u32;
            let edge_len = u16::try_from(node.next.len()).expect("trie fanout <= 256");
            for (b, child) in &node.next {
                let target = next_id;
                next_id += 1;
                edges.push(FlatTrieEdge { byte: *b, _pad: [0; 3], target });
                queue.push_back(child);
            }
            nodes.push(FlatTrieNode { edge_start, edge_len, end: node.end as u8, _pad: 0 });
        }
        (nodes, edges)
    }

    pub fn for_each(&self, mut cb: impl FnMut(&str)) {
        if let Some(base) = &self.base {
            base.for_each(&mut cb);
        }
        for t in self.set.iter() {
            cb(t.as_str());
        }
    }

    pub fn shares_root(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.root, &other.root)
            && match (&self.base, &other.base) {
                (None, None) => true,
                (Some(a), Some(b)) => a.same_as(b),
                _ => false,
            }
    }

    pub fn insert(&mut self, tk: &str) {
        if tk.is_empty() || self.contains(tk) {
            return;
        }
        Arc::make_mut(&mut self.set).insert(TokenStr::new(tk));
        let mut node = Arc::make_mut(&mut self.root);
        for &b in tk.as_bytes() {
            let i = match node.next.binary_search_by_key(&b, |&(c, _)| c) {
                Ok(i) => i,
                Err(i) => {
                    node.next.insert(i, (b, Arc::new(TrieNode::default())));
                    i
                }
            };
            node = Arc::make_mut(&mut node.next[i].1);
        }
        node.end = true;
    }

    pub fn contains(&self, tk: &str) -> bool {
        self.set.contains(tk) || self.base.as_ref().is_some_and(|b| b.contains(tk))
    }

    /// Remove a token: the trie is rebuilt, as removals are rare (scoped and local syntax going out of scope).
    pub fn remove(&mut self, tk: &str) {
        if let Some(base) = &self.base
            && base.contains(tk)
        {
            let mut all = Vec::new();
            self.for_each(|t| {
                if t != tk {
                    all.push(TokenStr::new(t));
                }
            });
            *self = TokenTable::default();
            for t in all {
                self.insert(&t);
            }
            return;
        }
        if !self.set.contains(tk) {
            return;
        }
        Arc::make_mut(&mut self.set).remove(tk);
        let all: Vec<TokenStr> = self.set.iter().copied().collect();
        let base = self.base.take();
        *self = TokenTable { base, set: Arc::new(HashSet::default()), root: Arc::new(TrieNode::default()) };
        for t in all {
            self.insert(&t);
        }
    }

    /// The byte length of the longest token that `src[i..]` starts with (Lean's `Trie.matchPrefix`).
    pub fn longest_match(&self, src: &[u8], i: usize) -> Option<usize> {
        let base_best = self.base.as_ref().and_then(|b| b.longest_match(src, i));
        let dyn_best = if self.set.is_empty() {
            None
        } else {
            let mut node = &*self.root;
            let mut best = None;
            let mut j = i;
            loop {
                if node.end {
                    best = Some(j - i);
                }
                let Some(&b) = src.get(j) else { break best };
                match node.next.binary_search_by_key(&b, |&(c, _)| c) {
                    Ok(k) => {
                        node = &node.next[k].1;
                        j += 1;
                    }
                    Err(_) => break best,
                }
            }
        };
        match (base_best, dyn_best) {
            (Some(a), Some(b)) => Some(a.max(b)),
            (Some(a), None) | (None, Some(a)) => Some(a),
            (None, None) => None,
        }
    }
}

// leap-elab's tests of this file build their own stores; they wait for a port.
#[cfg(any())]
mod tests {
    use super::*;

    #[test]
    fn token_layers_preserve_longest_match_and_scoped_removal() {
        let mut base = TokenTable::default();
        for token in ["-", "->", "→", "where"] { base.insert(token); }
        let mut layer = base.clone();
        layer.insert("-->");
        layer.insert("→+");
        layer.remove("->");
        assert_eq!(base.longest_match(b"->x", 0), Some(2));
        assert_eq!(layer.longest_match(b"->x", 0), Some(1));
        assert_eq!(base.longest_match(b"-->x", 0), Some(1));
        assert_eq!(layer.longest_match(b"-->x", 0), Some(3));
        assert_eq!(base.longest_match("→+".as_bytes(), 0), Some(3));
        assert_eq!(layer.longest_match("→+".as_bytes(), 0), Some(4));
        let (nodes, edges) = layer.encode_flat();
        let path = std::env::temp_dir().join(format!("leap-flat-trie-test-{}", std::process::id()));
        let mut buf = Vec::new();
        buf.extend_from_slice(bytemuck::cast_slice(&nodes));
        let edges_off = buf.len();
        buf.extend_from_slice(bytemuck::cast_slice(&edges));
        std::fs::write(&path, &buf).unwrap();
        let file = std::fs::File::open(&path).unwrap();
        let mmap = Arc::new(leap_sys::mmap::map_immutable(&file).unwrap());
        let _ = std::fs::remove_file(&path);
        FlatTrie::validate(&mmap, 0, edges_off, edges_off, buf.len() - edges_off).unwrap();
        let restored = TokenTable::from_flat(FlatTrie::from_validated(mmap, 0, edges_off, edges_off, buf.len() - edges_off));
        assert_eq!(restored.longest_match(b"-->x", 0), Some(3));
        assert!(base.contains("->"));
        assert!(!restored.contains("->"));
    }
}
