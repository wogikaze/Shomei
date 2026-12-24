//! What a declaration's elaboration appends to the engine: free variables, local contexts, metavariables.  Terms
//! refer to these by number, so a state of a proof is only a state together with them.  Kept apart from the engine
//! ([`Meta::arena_since`]), they are put back at the same numbers ([`Meta::arena_extend`]) in another elaboration
//! that has come to the same point ([`Meta::ground`], [`Meta::stands_on`]).
use super::{BI, CtxNode, Delayed, Expr, FVarDecl, LAZY_LET_VAL, LMVarDecl, Level, MVarDecl, Meta};

/// How much of everything there is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Marks {
    fvars: usize,
    ctx_nodes: usize,
    mvars: usize,
    lmvars: usize,
    owners: usize,
}

/// What was appended from a point on.
#[derive(Clone)]
pub struct Arena {
    from: Marks,
    to: Marks,
    fvars: Vec<FVarDecl>,
    ctx_nodes: Vec<CtxNode>,
    ctx_bis: Vec<(u32, BI)>,
    mvars: Vec<MVarDecl>,
    lmvars: Vec<LMVarDecl>,
    aliases: Vec<(u32, u32)>,
    owners: Vec<(u32, usize)>,
}

/// All that a declaration's elaboration has made up to a point, for telling whether another came to the same.
pub struct Ground {
    arena: Arena,
    massign: Vec<Option<Expr>>,
    lassign: Vec<Option<Level>>,
    dassign: Vec<(u32, Delayed)>,
    lctx: u32,
    depth: u32,
    heartbeats: u64,
    /// The free variables' declarations as far as they can change later.
    fresh: (u64, u64),
}

fn same_fvar(a: &FVarDecl, b: &FVarDecl) -> bool {
    a.name == b.name && a.ty == b.ty && a.val == b.val && a.bi == b.bi && a.nondep == b.nondep && a.home == b.home && a.inst == b.inst && a.kind == b.kind
}

fn same_node(a: &CtxNode, b: &CtxNode) -> bool {
    a.fvar == b.fvar && a.name == b.name && a.prev == b.prev && a.len == b.len && a.last_inst == b.last_inst
}

impl Arena {
    /// How many entries it holds: what keeping it costs.
    pub fn size(&self) -> usize {
        self.fvars.len() + self.ctx_nodes.len() + self.mvars.len() + self.lmvars.len()
    }

    fn same(&self, other: &Arena) -> bool {
        self.from == other.from
            && self.to == other.to
            && self.fvars.iter().zip(&other.fvars).all(|(a, b)| same_fvar(a, b))
            && self.ctx_nodes.iter().zip(&other.ctx_nodes).all(|(a, b)| same_node(a, b))
            && self.ctx_bis == other.ctx_bis
            && self.mvars == other.mvars
            && self.lmvars.iter().zip(&other.lmvars).all(|(a, b)| a.depth == b.depth && a.order == b.order)
            && self.aliases == other.aliases
            && self.owners == other.owners
    }
}

impl Meta {
    pub fn arena_marks(&self) -> Marks {
        Marks { fvars: self.fvars.len(), ctx_nodes: self.ctx_nodes.len(), mvars: self.mvars.len(), lmvars: self.lmvars.len(), owners: self.tactic_owners.len() }
    }

    /// What was appended since `from`.
    pub fn arena_since(&mut self, from: Marks) -> Arena {
        self.materialize_lazy_mvar_tys();
        let lazy: Vec<u32> = self.lazy_lets.keys().copied().collect();
        for x in lazy {
            if self.fvars[x as usize].val == Some(LAZY_LET_VAL) {
                self.materialize_fvar_val(x);
            }
        }
        let mut ctx_bis: Vec<(u32, BI)> = self.ctx_bis.iter().filter(|(c, _)| **c as usize >= from.ctx_nodes).map(|(&c, &bi)| (c, bi)).collect();
        ctx_bis.sort_unstable_by_key(|(c, _)| *c);
        let mut aliases: Vec<(u32, u32)> = self.st.fvar_alias.iter().filter(|(x, _)| **x as usize >= from.fvars).map(|(&x, &root)| (x, root)).collect();
        aliases.sort_unstable();
        Arena {
            from,
            to: self.arena_marks(),
            fvars: self.fvars[from.fvars..].to_vec(),
            ctx_nodes: self.ctx_nodes[from.ctx_nodes..].to_vec(),
            ctx_bis,
            mvars: self.mvars[from.mvars..].to_vec(),
            lmvars: self.lmvars[from.lmvars..].to_vec(),
            aliases,
            owners: self.tactic_owners[from.owners..].to_vec(),
        }
    }

    /// Append what `arena` holds, at its numbers: the engine is where the arena begins.  The metavariables are
    /// unassigned: a snapshot taken with the arena assigns them (`goto`).
    pub fn arena_extend(&mut self, arena: &Arena) {
        assert_eq!(self.arena_marks(), arena.from, "a kept state is put on another ground than its own");
        self.fvars.extend(arena.fvars.iter().cloned());
        self.ctx_nodes.extend(arena.ctx_nodes.iter().copied());
        self.ctx_bis.extend(arena.ctx_bis.iter().copied());
        self.mvars.extend(arena.mvars.iter().cloned());
        self.massign.resize(self.mvars.len(), None);
        self.lmvars.extend(arena.lmvars.iter().copied());
        self.lassign.resize(self.lmvars.len(), None);
        for &(alias, root) in &arena.aliases {
            self.record_fvar_alias(alias, root);
        }
        self.tactic_owners.extend(arena.owners.iter().copied());
    }

    /// The engine has new entries that did not come one by one: what is remembered about the contexts and the
    /// assignments is worked out again.
    pub fn arena_extended(&mut self) {
        self.clear_ctx_membership();
        self.bump_epoch();
    }

    /// Where the declaration's elaboration is.
    pub fn ground(&mut self) -> Ground {
        let from = Marks { fvars: 1, ctx_nodes: 1, mvars: 0, lmvars: 0, owners: 0 };
        let arena = self.arena_since(from);
        let mut dassign: Vec<(u32, Delayed)> = self.dassign.iter().map(|(&m, d)| (m, d.clone())).collect();
        dassign.sort_unstable_by_key(|(m, _)| *m);
        Ground {
            arena,
            massign: self.massign.clone(),
            lassign: self.lassign.clone(),
            dassign,
            lctx: self.lctx.0,
            depth: self.depth,
            heartbeats: self.opts.max_heartbeats,
            fresh: (self.fresh, self.lean_fresh),
        }
    }

    /// Whether two elaborations are at the same point.
    pub fn stands_on(a: &Ground, b: &Ground) -> bool {
        a.lctx == b.lctx && a.depth == b.depth && a.heartbeats == b.heartbeats && a.fresh == b.fresh && a.massign == b.massign && a.lassign == b.lassign && a.dassign == b.dassign && a.arena.same(&b.arena)
    }

    /// The counters of fresh names.
    pub fn fresh_counters(&self) -> (u64, u64) {
        (self.fresh, self.lean_fresh)
    }

    pub fn set_fresh_counters(&mut self, (fresh, lean_fresh): (u64, u64)) {
        (self.fresh, self.lean_fresh) = (fresh, lean_fresh);
    }

    /// Whether the free variables that were there at `ground` are declared as they were.
    pub fn keeps_ground(&self, ground: &Ground) -> bool {
        ground.arena.fvars.iter().zip(&self.fvars[1..]).all(|(a, b)| same_fvar(a, b))
    }
}

impl Ground {
    pub fn marks(&self) -> Marks {
        self.arena.to
    }
}

impl Arena {
    pub fn end(&self) -> Marks {
        self.to
    }
}
