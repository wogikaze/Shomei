//! The macros in force while a file is read, and their expansion.
//!
//! A macro is registered for a syntax kind, globally, in a namespace's
//! scope (`scoped`) or until the end of the section (`local`), like a
//! parser: the table is a stack with one level for each open `namespace`
//! and `section`, as Lean's scoped environment extensions are.
//!
//! Lean tries the macros of a kind newest first and takes the first that
//! does not decline the syntax (`Macro.Exception.unsupportedSyntax`).  A
//! macro whose alternatives are templates is expanded here; of any other
//! macro only the existence is known, and syntax it may apply to cannot be
//! expanded: it is opaque (`language/syntax-extension.md`).
use crate::elab::hygiene::add_macro_scope;
use crate::elab::syntax_cmds::native_macro::{self, Binds, NativeMacro};
use crate::name::{Name, Names};
use crate::parse::module::Kind;
use crate::syntax::{Info, Node, Syntax};
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;

/// A macro of a syntax kind.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct MacroDef {
    pub kind: Name,
    /// The declaration Lean makes for it.
    pub decl: Name,
    /// Its alternatives, when they are templates.
    pub native: Option<NativeMacro>,
    /// Whether one of Lean's own libraries (`Init`, `Std`, `Lean`) declares it.  Known when a module's macros are
    /// taken up, not written with them.
    #[serde(skip)]
    pub toolchain: bool,
}

/// The macros and elaborators in force at one point of a file: what the elaborator sees of the reader's tables.
#[derive(Clone, Default)]
pub struct Snapshot {
    macros: im::HashMap<Name, im::Vector<Arc<MacroDef>>>,
    /// The kinds with an elaborator that is code, declared outside Lean's own libraries.
    elabs: im::HashSet<Name>,
    /// The namespaces whose scoped entries `macros` and `elabs` have.
    active: im::HashSet<Name>,
    scoped: ScopedItems,
}

/// The entries scoped to a namespace, by their kind, oldest first.
type ScopedItems = im::HashMap<Name, im::Vector<(Name, Item)>>;

impl std::fmt::Debug for Snapshot {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Snapshot").field("kinds", &self.macros.len()).field("elabs", &self.elabs.len()).finish()
    }
}

impl Snapshot {
    /// The macro in force for each kind that has one: the newest.
    pub fn newest(&self) -> impl Iterator<Item = &Arc<MacroDef>> {
        self.macros.values().filter_map(|defs| defs.last())
    }

    /// The scoped entries of `kind` that came into force after this was taken: those of the namespaces that the
    /// command itself opens (`open … in`), which `active` tells.
    fn opened<'a>(&'a self, kind: Name, active: &'a dyn Fn(Name) -> bool) -> impl DoubleEndedIterator<Item = &'a Item> {
        self.scoped.get(&kind).into_iter().flatten().filter(|(ns, _)| !self.active.contains(ns) && active(*ns)).map(|(_, item)| item)
    }
}

impl crate::elab::lean_meta::SyntaxView for Snapshot {
    fn macros(&self, kind: Name, active: &dyn Fn(Name) -> bool) -> Vec<Arc<MacroDef>> {
        let opened = self.opened(kind, active).rev().filter_map(|item| match item {
            Item::Macro(m) => Some(m.clone()),
            Item::Elab(..) => None,
        });
        opened.chain(self.macros.get(&kind).into_iter().flat_map(|v| v.iter().rev().cloned())).collect()
    }
    fn outside_toolchain(&self, kind: Name, active: &dyn Fn(Name) -> bool) -> bool {
        self.macros.get(&kind).is_some_and(|v| v.iter().any(|m| !m.toolchain))
            || self.opened(kind, active).any(|item| matches!(item, Item::Macro(m) if !m.toolchain))
    }
    fn has_elab(&self, kind: Name, active: &dyn Fn(Name) -> bool) -> bool {
        self.elabs.contains(&kind) || self.opened(kind, active).any(|item| matches!(item, Item::Elab(_, false)))
    }
}

/// What is registered for a kind at one level, oldest first.
#[derive(Clone, Default)]
struct Level {
    macros: im::HashMap<Name, im::Vector<Arc<MacroDef>>>,
    /// The kinds with an elaborator that is code (`elab`, `elab_rules`).
    elabs: im::HashSet<Name>,
    /// Those of them declared outside Lean's own libraries.
    outside_elabs: im::HashSet<Name>,
    /// The namespaces whose scoped entries are in force.
    active: im::HashSet<Name>,
}

#[derive(Clone)]
enum Item {
    Macro(Arc<MacroDef>),
    /// An elaborator of a kind, and whether one of Lean's own libraries declares it.
    Elab(Name, bool),
}

impl Level {
    fn apply(&mut self, item: &Item) {
        match item {
            Item::Macro(m) => self.macros.entry(m.kind).or_default().push_back(m.clone()),
            Item::Elab(k, toolchain) => {
                self.elabs.insert(*k);
                if !toolchain {
                    self.outside_elabs.insert(*k);
                }
            }
        }
    }
}

/// The result of asking for the expansion of a piece of syntax.
pub enum Expansion {
    /// No macro is registered for its kind.
    None,
    /// A macro that may apply cannot be expanded here: it is code.
    Opaque(Name),
    /// Every macro of the kind declined the syntax.
    Declined,
    To(Syntax),
}

#[derive(Clone)]
pub struct Macros {
    /// Innermost level last.
    levels: Vec<Level>,
    /// Whether each level delimits `local` entries (`ScopedEnvExtension.State.delimitsLocal`).
    delimits_local: Vec<bool>,
    scoped: Arc<FxHashMap<Name, Vec<Item>>>,
    /// The same entries by their kind.
    scoped_by_kind: ScopedItems,
}

impl Default for Macros {
    fn default() -> Self {
        Self { levels: vec![Level::default()], delimits_local: vec![true], scoped: Default::default(), scoped_by_kind: im::HashMap::new() }
    }
}

impl Macros {
    /// Whether two states of the macros that come from one are the same: they share what nothing was added to.
    pub(super) fn same(&self, other: &Macros) -> bool {
        self.delimits_local == other.delimits_local
            && Arc::ptr_eq(&self.scoped, &other.scoped)
            && self.levels.len() == other.levels.len()
            && self.levels.iter().zip(&other.levels).all(|(a, b)| a.macros.ptr_eq(&b.macros) && a.elabs.ptr_eq(&b.elabs) && a.outside_elabs.ptr_eq(&b.outside_elabs) && (a.active.ptr_eq(&b.active) || a.active == b.active))
    }

    fn top(&mut self) -> &mut Level {
        self.levels.last_mut().expect("a level")
    }

    pub fn push(&mut self) {
        let top = self.levels.last().expect("a level").clone();
        self.levels.push(top);
        self.delimits_local.push(true);
    }

    pub fn pop(&mut self) {
        if self.levels.len() > 1 {
            self.levels.pop();
            self.delimits_local.pop();
        }
    }

    /// `end_local_scope depth`: the innermost `depth` levels let `local` entries through.
    pub fn end_local_scope(&mut self, depth: usize) {
        let n = self.delimits_local.len();
        for d in &mut self.delimits_local[n.saturating_sub(depth)..] {
            *d = false;
        }
    }

    /// `activateScoped`: the entries scoped to `ns` come into force at the innermost level.
    pub fn activate(&mut self, ns: Name) {
        if self.top().active.insert(ns).is_some() {
            return;
        }
        let items = self.scoped.get(&ns).cloned().unwrap_or_default();
        let top = self.top();
        for item in &items {
            top.apply(item);
        }
    }

    fn add(&mut self, how: Kind, item: Item) {
        // Lean's `stateStackModify`: the top, and each level below a top that does not delimit local entries.
        let local_from = self.delimits_local.iter().rposition(|&d| d).unwrap_or(0);
        if let Kind::Scoped(ns) = how {
            Arc::make_mut(&mut self.scoped).entry(ns).or_default().push(item.clone());
            let kind = match &item {
                Item::Macro(m) => m.kind,
                Item::Elab(kind, _) => *kind,
            };
            self.scoped_by_kind.entry(kind).or_default().push_back((ns, item.clone()));
        }
        for (i, level) in self.levels.iter_mut().enumerate() {
            let applies = match how {
                Kind::Global => true,
                Kind::Scoped(ns) => level.active.contains(&ns),
                Kind::Local => i >= local_from,
            };
            if applies {
                level.apply(&item);
            }
        }
    }

    pub fn add_macro(&mut self, how: Kind, def: MacroDef) -> Arc<MacroDef> {
        let def = Arc::new(def);
        self.add(how, Item::Macro(def.clone()));
        def
    }

    pub fn add_elab(&mut self, how: Kind, kind: Name) {
        self.add(how, Item::Elab(kind, false));
    }

    /// [`Macros::add_elab`], of an elaborator one of Lean's own libraries declares.
    pub fn add_toolchain_elab(&mut self, how: Kind, kind: Name) {
        self.add(how, Item::Elab(kind, true));
    }

    /// What is in force now.
    pub fn snapshot(&self) -> Snapshot {
        let top = self.levels.last().expect("a level");
        Snapshot { macros: top.macros.clone(), elabs: top.outside_elabs.clone(), active: top.active.clone(), scoped: self.scoped_by_kind.clone() }
    }

    /// Whether an elaborator that is code is registered for `kind`.
    pub fn has_elab(&self, kind: Name) -> bool {
        self.levels.last().is_some_and(|l| l.elabs.contains(&kind))
    }

    /// The macros of `kind` in force, newest first.
    pub fn of_kind(&self, kind: Name) -> Vec<Arc<MacroDef>> {
        self.levels.last().and_then(|l| l.macros.get(&kind)).map(|v| v.iter().rev().cloned().collect()).unwrap_or_default()
    }

    /// Whether any macro is registered for `kind`.
    pub fn has_macro(&self, kind: Name) -> bool {
        self.levels.last().is_some_and(|l| l.macros.get(&kind).is_some_and(|v| !v.is_empty()))
    }
}

/// The hygiene of one expansion: the context scopes are numbered in, and the
/// next scope.
pub struct Scopes {
    pub ctx: Name,
    pub next: u64,
}

impl Scopes {
    pub fn new(ctx: Name) -> Self {
        // Lean's `firstFrontendMacroScope + 1`: the scopes below are the
        // frontend's own.
        Self { ctx, next: 2 }
    }

    pub fn fresh(&mut self) -> u64 {
        let k = self.next;
        self.next += 1;
        k
    }
}

/// The source information an expansion's syntax takes from the syntax it
/// replaces (`SourceInfo.fromRef`): its span, marked as made up.
fn ref_info(stx: &Syntax) -> Info {
    match (stx.head_pos(), stx.tail_end()) {
        (Some(pos), Some(end)) => Info::Synth { pos, end, canonical: false },
        _ => Info::None,
    }
}

/// One step of expansion of `stx` by the macros `defs` of its kind (newest
/// first), as Lean's `expandMacroImpl?` does it: the first macro that takes
/// the syntax decides.
pub fn expand_with(names: &mut Names, defs: &[Arc<MacroDef>], stx: &Syntax, scopes: &mut Scopes) -> Expansion {
    if defs.is_empty() {
        return Expansion::None;
    }
    let null = names.of("null");
    for def in defs {
        let Some(native) = &def.native else { return Expansion::Opaque(def.decl) };
        // Each macro's try takes one fresh macro scope.
        let scope = scopes.fresh();
        for (pat, template) in &native.alts {
            let mut binds = Binds::new();
            if !native_macro::matches(names, pat, stx, &mut binds) {
                continue;
            }
            let ctx = scopes.ctx;
            let mut scoped = |n: Name| add_macro_scope(names, ctx, n, scope);
            return match native_macro::instantiate(template, &binds, ref_info(stx), null, &mut scoped) {
                Some(expansion) => Expansion::To(expansion),
                // The template does not fit what the pattern bound: Lean would not have accepted the macro.
                None => Expansion::Opaque(def.decl),
            };
        }
    }
    Expansion::Declined
}

/// The result of expanding all of a syntax tree.
pub struct Expanded {
    pub syntax: Syntax,
    /// The kinds that have macros which could not be expanded.
    pub opaque: Vec<Name>,
    /// The number of expansions made.
    pub steps: usize,
}

/// Expand every macro application in `stx`, outermost first, as far as the
/// macros of `macros` go.
///
/// A syntax tree is shared, not copied, when a template mentions a variable
/// several times.  The expansion of a shared subtree is made once and shared
/// too, so that the work is proportional to the number of distinct nodes,
/// not to the size of the tree written out: a macro that doubles its
/// argument, nested `n` deep, is expanded in `n` steps and not `2^n`.
/// The identifiers a shared expansion introduces are then the same names at
/// each of its places.  They cannot meet: a tree does not contain itself.
pub fn expand_all(names: &mut Names, macros: &Macros, stx: &Syntax, scopes: &mut Scopes) -> Expanded {
    struct Walk<'a> {
        names: &'a mut Names,
        macros: &'a Macros,
        scopes: &'a mut Scopes,
        /// By the address of a node: its expansion, and the node itself, which keeps the address its own.
        done: FxHashMap<*const Node, (Syntax, Syntax)>,
        opaque: FxHashSet<Name>,
        steps: usize,
    }
    impl Walk<'_> {
        fn go(&mut self, stx: &Syntax) -> Syntax {
            let Node::Node(kind, args) = &*stx.0 else { return stx.clone() };
            let key: *const Node = &*stx.0;
            if let Some((expansion, _)) = self.done.get(&key) {
                return expansion.clone();
            }
            let defs = self.macros.of_kind(*kind);
            let result = match expand_with(self.names, &defs, stx, self.scopes) {
                Expansion::To(expansion) => {
                    self.steps += 1;
                    self.go(&expansion)
                }
                other => {
                    if let Expansion::Opaque(_) = other {
                        self.opaque.insert(*kind);
                    }
                    let mut changed = false;
                    let new: Vec<Syntax> = args
                        .iter()
                        .map(|a| {
                            let b = self.go(a);
                            changed |= !Arc::ptr_eq(&a.0, &b.0);
                            b
                        })
                        .collect();
                    if changed { Syntax::with_info(Node::Node(*kind, new), stx.1) } else { stx.clone() }
                }
            };
            self.done.insert(key, (result.clone(), stx.clone()));
            result
        }
    }
    let mut walk = Walk { names, macros, scopes, done: FxHashMap::default(), opaque: FxHashSet::default(), steps: 0 };
    let syntax = walk.go(stx);
    let mut opaque: Vec<Name> = walk.opaque.into_iter().collect();
    opaque.sort_unstable_by_key(|n| n.0);
    Expanded { syntax, opaque, steps: walk.steps }
}
