//! Declaration-local native context carried with an asynchronous body.
use super::{
    Ctx, CtxNode, Delayed, FVarDecl, LMVarDecl, LMVarOrder, LocalKind, MKind, MVarDecl, Meta,
};
use crate::branch_terms::{BranchTerms, TermRoots};
use crate::expr::{BI, Expr};
use crate::level::Level;
use crate::name::Name;
use rustc_hash::FxHashMap;

struct Roots {
    values: TermRoots,
}

impl Roots {
    fn new(values: TermRoots) -> Self {
        Self { values }
    }
    fn name(&mut self, name: Name) -> u32 {
        let index = self.values.names.len() as u32;
        self.values.names.push(name);
        index
    }
    fn expr(&mut self, expr: Expr) -> u32 {
        let index = self.values.exprs.len() as u32;
        self.values.exprs.push(expr);
        index
    }
    fn level(&mut self, level: Level) -> u32 {
        let index = self.values.levels.len() as u32;
        self.values.levels.push(level);
        index
    }
}

struct FreeVar {
    name: u32,
    ty: u32,
    val: Option<u32>,
    bi: BI,
    nondep: bool,
    home: Ctx,
    inst: bool,
    kind: FreeVarKind,
}

enum FreeVarKind {
    Default,
    ImplDetail,
    AuxDecl(Option<u32>),
}

struct MetaVar {
    ty: u32,
    lctx: Ctx,
    kind: MKind,
    depth: u32,
    user_name: u32,
    num_scope_args: u32,
    instance_typed: bool,
}

/// The local native state a proof branch reads, with every store handle in one term packet.
/// IDs of free variables, metavariables and context nodes are kept because expressions refer to them by number.
pub(crate) struct BranchContext {
    terms: BranchTerms,
    body_names: usize,
    body_levels: usize,
    body_exprs: usize,
    fvars: Vec<FreeVar>,
    ctx_nodes: Vec<(u32, u32, Ctx, u32, Ctx, Ctx, Ctx)>,
    ctx_names: Vec<(u32, Vec<(u32, u32)>)>,
    ctx_bis: Vec<(u32, BI)>,
    lctx: Ctx,
    mvars: Vec<MetaVar>,
    user_names: Vec<(u32, u32)>,
    massign: Vec<Option<u32>>,
    dassign: Vec<(u32, Delayed)>,
    lmvars: Vec<(u32, u32, u32)>,
    lassign: Vec<Option<u32>>,
    fvar_alias: FxHashMap<u32, u32>,
    aliased_roots: FxHashMap<u32, u32>,
}

impl BranchContext {
    pub(crate) fn capture(m: &Meta, body: TermRoots) -> Self {
        let body_names = body.names.len();
        let body_levels = body.levels.len();
        let body_exprs = body.exprs.len();
        let mut roots = Roots::new(body);
        let fvars = m
            .fvars
            .iter()
            .skip(1)
            .map(|d| FreeVar {
                name: roots.name(d.name),
                ty: roots.expr(d.ty),
                val: d.val.map(|e| roots.expr(e)),
                bi: d.bi,
                nondep: d.nondep,
                home: d.home,
                inst: d.inst,
                kind: match d.kind {
                    LocalKind::Default => FreeVarKind::Default,
                    LocalKind::ImplDetail => FreeVarKind::ImplDetail,
                    LocalKind::AuxDecl(name) => FreeVarKind::AuxDecl(name.map(|n| roots.name(n))),
                },
            })
            .collect();
        let ctx_nodes = m
            .ctx_nodes
            .iter()
            .map(|n| {
                (
                    n.fvar,
                    roots.name(n.name),
                    n.prev,
                    n.len,
                    n.last_inst,
                    n.run,
                    n.jump,
                )
            })
            .collect();
        let ctx_names = m
            .ctx_names
            .iter()
            .map(|(&ctx, names)| {
                (
                    ctx,
                    names
                        .iter()
                        .map(|(&name, &fvar)| (roots.name(name), fvar))
                        .collect(),
                )
            })
            .collect();
        let ctx_bis = m.ctx_bis.iter().map(|(&ctx, &bi)| (ctx, bi)).collect();
        let mvars = m
            .mvars
            .iter()
            .map(|d| MetaVar {
                ty: roots.expr(d.ty),
                lctx: d.lctx,
                kind: d.kind,
                depth: d.depth,
                user_name: roots.name(d.user_name),
                num_scope_args: d.num_scope_args,
                instance_typed: d.instance_typed,
            })
            .collect();
        let user_names = m
            .user_names
            .iter()
            .map(|(&name, &id)| (roots.name(name), id))
            .collect();
        let massign = m.massign.iter().map(|e| e.map(|e| roots.expr(e))).collect();
        let dassign = m.dassign.iter().map(|(&id, d)| (id, d.clone())).collect();
        let lmvars = m
            .lmvars
            .iter()
            .map(|d| {
                (
                    d.depth,
                    d.order.created_after,
                    roots.name(d.order.lean_name),
                )
            })
            .collect();
        let lassign = m
            .lassign
            .iter()
            .map(|l| l.map(|l| roots.level(l)))
            .collect();
        let terms = BranchTerms::capture(&m.st, &roots.values);
        Self {
            terms,
            body_names,
            body_levels,
            body_exprs,
            fvars,
            ctx_nodes,
            ctx_names,
            ctx_bis,
            lctx: m.lctx,
            mvars,
            user_names,
            massign,
            dassign,
            lmvars,
            lassign,
            fvar_alias: m.st.fvar_alias.clone(),
            aliased_roots: m.st.aliased_roots.clone(),
        }
    }

    /// Install the context in a fresh branch Meta and return its body roots in capture order.
    pub(crate) fn replay(self, m: &mut Meta) -> TermRoots {
        assert_eq!(m.fvars.len(), 1, "branch context needs a fresh Meta");
        assert_eq!(m.ctx_nodes.len(), 1, "branch context needs a fresh Meta");
        assert!(
            m.mvars.is_empty() && m.lmvars.is_empty(),
            "branch context needs a fresh Meta"
        );
        let roots = self.terms.replay(&mut m.st);
        let names = &roots.names;
        let exprs = &roots.exprs;
        let levels = &roots.levels;
        m.fvars.truncate(1);
        m.fvars.extend(
            self.fvars
                .into_iter()
                .map(|d| FVarDecl {
                    name: names[d.name as usize],
                    ty: exprs[d.ty as usize],
                    val: d.val.map(|i| exprs[i as usize]),
                    bi: d.bi,
                    nondep: d.nondep,
                    home: d.home,
                    inst: d.inst,
                    kind: match d.kind {
                        FreeVarKind::Default => LocalKind::Default,
                        FreeVarKind::ImplDetail => LocalKind::ImplDetail,
                        FreeVarKind::AuxDecl(name) => {
                            LocalKind::AuxDecl(name.map(|i| names[i as usize]))
                        }
                    },
                }),
        );
        let mut ctx_nodes: Vec<CtxNode> = Vec::with_capacity(self.ctx_nodes.len());
        for (i, (fvar, name, prev, len, last_inst, run, jump)) in self.ctx_nodes.into_iter().enumerate() {
            let max_root = if i == 0 {
                0
            } else {
                ctx_nodes[prev.0 as usize].max_root.max(m.st.fvar_root(fvar))
            };
            ctx_nodes.push(CtxNode {
                fvar,
                name: names[name as usize],
                prev,
                len,
                last_inst,
                run,
                jump,
                max_root,
            });
        }
        m.ctx_nodes = ctx_nodes;
        m.ctx_names = self
            .ctx_names
            .into_iter()
            .map(|(ctx, values)| {
                (
                    ctx,
                    values
                        .into_iter()
                        .map(|(name, fvar)| (names[name as usize], fvar))
                        .collect(),
                )
            })
            .collect();
        m.ctx_bis = self.ctx_bis.into_iter().collect();
        m.lctx = self.lctx;
        m.mvars = self
            .mvars
            .into_iter()
            .map(|d| MVarDecl {
                ty: exprs[d.ty as usize],
                lctx: d.lctx,
                kind: d.kind,
                depth: d.depth,
                user_name: names[d.user_name as usize],
                num_scope_args: d.num_scope_args,
                instance_typed: d.instance_typed,
            })
            .collect();
        m.user_names = self
            .user_names
            .into_iter()
            .map(|(name, id)| (names[name as usize], id))
            .collect();
        m.massign = self
            .massign
            .into_iter()
            .map(|e| e.map(|i| exprs[i as usize]))
            .collect();
        m.dassign = self.dassign.into_iter().collect();
        m.lmvars = self
            .lmvars
            .into_iter()
            .map(|(depth, created_after, lean_name)| LMVarDecl {
                depth,
                order: LMVarOrder {
                    created_after,
                    lean_name: names[lean_name as usize],
                },
            })
            .collect();
        m.lassign = self
            .lassign
            .into_iter()
            .map(|l| l.map(|i| levels[i as usize]))
            .collect();
        m.assign_epoch += 1;
        m.last_lassign_change = m.assign_epoch;
        if m.st.fvar_alias != self.fvar_alias {
            m.st.fvar_alias_ver = m.st.fvar_alias_ver.wrapping_add(1);
        }
        m.st.fvar_alias = self.fvar_alias;
        m.st.aliased_roots = self.aliased_roots;
        m.clear_ctx_membership();
        TermRoots {
            names: roots.names.into_iter().take(self.body_names).collect(),
            levels: roots.levels.into_iter().take(self.body_levels).collect(),
            exprs: roots.exprs.into_iter().take(self.body_exprs).collect(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Env, Store};
    use crate::expr::E;
    use crate::info::Info;
    use crate::level::LNode;

    fn meta() -> Meta {
        Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default())
    }

    #[test]
    fn branch_context_round_trip_between_stores() {
        fn assert_send<T: Send>() {}
        assert_send::<BranchContext>();
        let mut source = meta();
        let name = source.st.names.of("branch.local");
        let renamed = source.st.names.of("branch.renamed");
        let mname = source.st.names.of("branch.goal");
        let type_name = source.st.names.of("Nat");
        let ty = source.st.cnst(type_name, &[]);
        let fvar = source.push_local(name, ty, None, BI::Default, false);
        let fvar_id = source.fvar_id(fvar);
        source.lctx = source.push_named(Ctx(0), fvar_id, renamed);
        let goal = source.new_mvar_in(ty, source.lctx, MKind::Natural, mname);
        let E::MVar(goal_id) = source.st.get(goal) else {
            unreachable!()
        };
        source.assign(goal_id, fvar);
        let level = source.new_lmvar();
        let level_id = match source.st.lv.get(level) {
            LNode::MVar(id) => id,
            _ => unreachable!(),
        };
        source.lassign_set(level_id, Level(0));
        let body = TermRoots {
            names: vec![name],
            levels: vec![level],
            exprs: vec![goal],
        };
        let packet = BranchContext::capture(&source, body);

        let mut target = meta();
        target.st.names.of("unrelated.name");
        target.st.mk(E::Nat(47));
        let copied = packet.replay(&mut target);
        assert_eq!(
            target.st.names.display(target.fdecl(fvar_id).name),
            "branch.local"
        );
        assert_eq!(
            target
                .st
                .names
                .display(target.ctx_nodes[target.lctx.0 as usize].name),
            "branch.renamed"
        );
        assert_eq!(
            target.st.names.display(target.mdecl(goal_id).user_name),
            "branch.goal"
        );
        assert_eq!(
            target.massign[goal_id as usize],
            Some(target.st.fvar(fvar_id))
        );
        assert_eq!(target.lassignment(level_id), Some(Level(0)));
        assert_eq!(target.st.get(copied.exprs[0]), E::MVar(goal_id));
        assert_eq!(target.st.names.display(copied.names[0]), "branch.local");
        assert_eq!(target.st.lv.get(copied.levels[0]), LNode::MVar(level_id));
    }
}
