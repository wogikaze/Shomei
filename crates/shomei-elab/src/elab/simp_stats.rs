//! Lean's simp statistics (`Simp.Stats`, `Meta/Tactic/Simp/Types.lean`): the theorems a run used, in the order of
//! their first use, and the diagnostics counters `set_option diagnostics true` reports. Every simp entry point
//! takes the statistics so far and returns them extended, so that one tactic's several runs (`simpa`'s hypothesis
//! and goal) accumulate into one value.
use super::Elab;
use super::simp::SimpCtx;
use crate::core::Core;
use crate::name::Name;
use crate::meta::R;
use crate::name::Part;
use crate::syntax::{Node, Syntax};

/// Lean's `Simp.Origin`: what a simp theorem came from. It identifies the theorem in the statistics and for
/// erasure. A declaration's phase (`post`) is kept for display (`↓` in `simp?`) and takes no part in its identity.
#[derive(Clone, Debug)]
pub enum Origin {
    /// A global declaration, used right to left when `inv`.
    Decl { name: Name, post: bool, inv: bool },
    /// A hypothesis or let-variable of the local context (the engine's variable).
    Fvar(u32),
    /// A term given to one `simp` call: the identifier `elabSimpArgs` made for it and the argument's syntax.
    Stx { id: Name, stx: Syntax },
    /// Anything else, named so as not to collide with the other kinds.
    Other(Name),
}

/// An origin's identity (Lean's `BEq Origin` and `Hashable Origin`): a declaration by name and direction, the others
/// by their key.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum OriginId {
    Decl(Name, bool),
    Fvar(u32),
    Key(Name),
}

impl Origin {
    /// `.decl name` with Lean's defaults (`post := true`, `inv := false`).
    pub fn decl(name: Name) -> Origin {
        Origin::Decl { name, post: true, inv: false }
    }

    pub fn id(&self) -> OriginId {
        match *self {
            Origin::Decl { name, inv, .. } => OriginId::Decl(name, inv),
            Origin::Fvar(x) => OriginId::Fvar(x),
            Origin::Stx { id, .. } | Origin::Other(id) => OriginId::Key(id),
        }
    }

    /// Lean's `Origin.converse`: a declaration in the other direction.
    pub fn converse(&self) -> Option<Origin> {
        match *self {
            Origin::Decl { name, post, inv } => Some(Origin::Decl { name, post, inv: !inv }),
            _ => None,
        }
    }
}

/// Lean's `Simp.UsedSimps`: the origins used, each with the index of its first use. Persistent, so that a saved
/// copy is cheap.
#[derive(Clone, Default)]
pub struct UsedSimps {
    map: im::HashMap<OriginId, (u32, Origin)>,
}

impl UsedSimps {
    pub fn contains(&self, o: &Origin) -> bool {
        self.map.contains_key(&o.id())
    }

    /// `UsedSimps.insert`: a new origin gets the next index, a known one keeps its first.
    pub fn insert(&mut self, o: Origin) {
        let n = self.map.len() as u32;
        self.map.entry(o.id()).or_insert((n, o));
    }

    /// `UsedSimps.toArray`: the origins in the order of their first use.
    pub fn to_array(&self) -> Vec<Origin> {
        let mut v: Vec<&(u32, Origin)> = self.map.values().collect();
        v.sort_by_key(|e| e.0);
        v.into_iter().map(|e| e.1.clone()).collect()
    }

    pub fn len(&self) -> usize {
        self.map.len()
    }

    pub fn is_empty(&self) -> bool {
        self.map.is_empty()
    }
}

/// Lean's `Simp.Diagnostics`, counted only when the `diagnostics` option is on.
#[derive(Clone, Default)]
pub struct SimpDiag {
    /// How often each theorem was used (`usedThmCounter`).
    pub used: im::HashMap<OriginId, (Origin, u32)>,
    /// How often each theorem was tried (`triedThmCounter`).
    pub tried: im::HashMap<OriginId, (Origin, u32)>,
    /// How often each congruence theorem was tried (`congrThmCounter`).
    pub congr: im::HashMap<Name, u32>,
    pub bad_keys: Vec<(Origin, Vec<crate::meta::discr::Key>, crate::expr::Expr)>,
}

fn count(m: &mut im::HashMap<OriginId, (Origin, u32)>, o: &Origin) {
    m.entry(o.id()).or_insert_with(|| (o.clone(), 0)).1 += 1;
}

/// Lean's `Simp.Stats`.
#[derive(Clone, Default)]
pub struct SimpStats {
    pub used: UsedSimps,
    pub diag: SimpDiag,
}

impl SimpCtx {
    /// `eraseTheorem o` on the run's theorems; whether `o` was not erased before.
    pub fn erase_origin(&mut self, o: &Origin) -> bool {
        self.overlay_version += 1;
        self.erased.insert(o.id())
    }

    /// Undo an `erase_origin` that returned `true`.
    pub fn unerase_origin(&mut self, o: &Origin) {
        self.overlay_version += 1;
        self.erased.remove(&o.id());
    }

    /// The call's first theorem set's simp set.
    pub fn base_set(&self) -> Option<Name> {
        self.base
    }
}

impl<C: Core> Elab<C> {
    /// Lean's `recordSimpTheorem`: `o` counted as used and recorded among the used theorems; an equation theorem
    /// (`f.eq_1`) used left to right is recorded as its definition.
    pub(crate) fn record_simp_theorem(&mut self, ctx: &mut SimpCtx, o: Origin) {
        if self.m.opts().diagnostics {
            count(&mut ctx.stats.diag.used, &o);
        }
        let o = match o {
            Origin::Decl { name, post, inv: false } => match self.eqn_thm_owner.get(&name) {
                Some(&d) => Origin::Decl { name: d, post, inv: false },
                None => o,
            },
            o => o,
        };
        ctx.stats.used.insert(o);
    }

    /// Lean's `recordTriedSimpTheorem`.
    pub(crate) fn record_tried_simp_theorem(&mut self, ctx: &mut SimpCtx, o: &Origin) {
        if self.m.opts().diagnostics {
            count(&mut ctx.stats.diag.tried, o);
        }
    }

    /// Lean's `recordCongrTheorem`.
    pub(crate) fn record_congr_theorem(&mut self, ctx: &mut SimpCtx, n: Name) {
        if self.m.opts().diagnostics {
            *ctx.stats.diag.congr.entry(n).or_insert(0) += 1;
        }
    }

    /// Lean's `warnUnusedSimpArgs`: for the `simp` call `stx`, which of its arguments `args` the run used, as the info
    /// the `unusedSimpArgs` linter reads. An argument that adds theorems is used when one of them is (an equation
    /// theorem as its definition), one that unfolds or adds a simproc or let variable when that is; the others count
    /// as used.
    pub(crate) fn warn_unused_simp_args(&mut self, stx: &Syntax, args: &[(Syntax, super::simp_args::SimpArgResult)], used: &UsedSimps) {
        use super::simp_args::{SimpArgResult, SimpEntry};
        if args.is_empty() {
            return;
        }
        let mask = args.iter().map(|(_, arg)| match arg {
            SimpArgResult::AddEntries(entries) => entries.iter().any(|e| match e {
                SimpEntry::Thm(thm) => {
                    // `usedThmIdOfSimpTheorem`.
                    let o = match thm.origin {
                        Origin::Decl { name, post, inv: false } => Origin::Decl { name: self.is_eqn_thm(name).unwrap_or(name), post, inv: false },
                        ref o => o.clone(),
                    };
                    used.contains(&o)
                }
                &SimpEntry::ToUnfold(n) => used.contains(&Origin::decl(n)),
            }),
            &SimpArgResult::AddSimproc { name, post } => used.contains(&Origin::Decl { name, post, inv: false }),
            &SimpArgResult::AddLetToUnfold(x) => used.contains(&Origin::Fvar(x)),
            SimpArgResult::Ext(_) | SimpArgResult::Erase(_) | SimpArgResult::EraseSimproc(_) | SimpArgResult::Star | SimpArgResult::None => true,
        }).collect();
        self.push_info_leaf(super::info_tree::Info::UnusedSimpArgs { stx: stx.clone(), mask });
    }

    /// `Linter.getLinterValue linter.unusedSimpArgs`: on unless set off, or `linter.all` set off.
    pub(crate) fn unused_simp_args_linter(&self) -> bool {
        let o = self.m.opts();
        o.linter_unused_simp_args.or(o.linter_all).unwrap_or(true)
    }

    /// Lean's `registerEqnThms`: `thms` are the equation theorems of `decl` (`eqnsExt`'s `mapInv`).
    pub(crate) fn register_eqn_thms(&mut self, decl: Name, thms: &[Name]) {
        for &t in thms {
            self.eqn_thm_owner.insert(t, decl);
        }
    }

    /// Lean's `isEqnThm?`: the definition whose registered equation theorem `n` is.
    pub(crate) fn is_eqn_thm(&self, n: Name) -> Option<Name> {
        self.eqn_thm_owner.get(&n).copied()
    }

    /// Lean's `traceSimpCall`: `Try this: ` and the `simp only` call `mkSimpOnly` makes, at the tactic's keyword.
    pub(crate) fn trace_simp_call(&mut self, stx: &Syntax, used: &UsedSimps) -> R<()> {
        let only = self.mk_simp_only(stx, used)?;
        let msg = self.msg(crate::md!["Try this: ", crate::meta::msg_data::MsgData::Syntax(only)]);
        self.log_at(&stx.arg(0), super::log::Severity::Information, msg)
    }

    /// Lean's `mkSimpOnly`: `stx` (a `simp`, `simp_all` or `dsimp` call) as `… only [args]` with exactly the theorems
    /// `used` records. Declarations appear by the shortest names that refer to them (`unresolveNameGlobalAvoidingLocals`),
    /// with `↓` and `←` as used, except `eq_self` and `iff_self` used left to right and match equations; then builtin
    /// simprocs. Term arguments appear as written, and hypotheses by their names, or `*` for all of them when one
    /// has no usable name. For `simp_all`, only let variables appear among the hypotheses.
    pub(crate) fn mk_simp_only(&mut self, stx: &Syntax, used: &UsedSimps) -> R<Syntax> {
        let k_null = self.k.null;
        let is_simp_all = stx.kind() == self.m.n("Lean.Parser.Tactic.simpAll");
        let mut stx = stx.clone();
        if stx.arg(3).nargs() == 0 {
            stx = set_arg(&stx, 3, Syntax::node(k_null, vec![Syntax::atom("only")]));
        }
        let builtins = [self.m.n("eq_self"), self.m.n("iff_self")];
        let lctx = self.m.lctx();
        let mut args = Vec::new();
        let mut locals: Option<Vec<Name>> = Some(Vec::new());
        for o in used.to_array() {
            match o {
                Origin::Decl { name, post, inv } => {
                    if self.m.find(name).is_some() && (inv || !builtins.contains(&name)) && !self.is_match_eqn_theorem(name) {
                        let id = self.unresolve_name_global_avoiding_locals(name);
                        args.push(self.simp_lemma_stx(Syntax::ident(id), post, inv));
                    } else if self.lean_meta_is_simproc(name)? {
                        args.push(self.simp_lemma_stx(Syntax::ident(name), post, false));
                    }
                }
                Origin::Fvar(x) => {
                    // `lctx.find?`: a hypothesis of the context; one of a scope `contextual` entered is gone.
                    if !self.m.ctx_fvars(lctx).contains(&x) {
                        continue;
                    }
                    let (user, has_value) = {
                        let d = self.m.fdecl(x);
                        (d.name, d.val.is_some())
                    };
                    if is_simp_all && !has_value {
                        continue;
                    }
                    let usable = !self.is_inaccessible_user_name(user)
                        && !self.m.st_ref().names.has_macro_scopes(user)
                        && self.m.ctx_find_name(lctx, user) == Some(x);
                    locals = locals.filter(|_| usable).map(|mut ls| {
                        ls.push(user);
                        ls
                    });
                }
                Origin::Stx { stx: arg, .. } => args.push(arg),
                Origin::Other(_) => {}
            }
        }
        match locals {
            Some(ls) => {
                for n in ls {
                    args.push(self.simp_lemma_stx(Syntax::ident(n), true, false));
                }
            }
            None => {
                let star = self.m.n("Lean.Parser.Tactic.simpStar");
                args.push(Syntax::node(star, vec![Syntax::atom("*")]));
            }
        }
        // `setSimpParams`.
        let params = if args.is_empty() {
            Syntax::node(k_null, vec![])
        } else {
            let mut sep = Vec::with_capacity(2 * args.len());
            for (i, a) in args.into_iter().enumerate() {
                if i > 0 {
                    sep.push(Syntax::atom(","));
                }
                sep.push(a);
            }
            Syntax::node(k_null, vec![Syntax::atom("["), Syntax::node(k_null, sep), Syntax::atom("]")])
        };
        Ok(set_arg(&stx, 4, params))
    }

    /// A `simpLemma` argument: `↓` unless `post`, `←` when `inv`, then `term`.
    fn simp_lemma_stx(&mut self, term: Syntax, post: bool, inv: bool) -> Syntax {
        let k_null = self.k.null;
        let pre = if post {
            Syntax::node(k_null, vec![])
        } else {
            let k = self.m.n("Lean.Parser.Tactic.simpPre");
            Syntax::node(k_null, vec![Syntax::node(k, vec![Syntax::atom("↓")])])
        };
        let rev = Syntax::node(k_null, if inv { vec![Syntax::atom("←")] } else { vec![] });
        let k = self.m.n("Lean.Parser.Tactic.simpLemma");
        Syntax::node(k, vec![pre, rev, term])
    }

    /// Lean's `Match.isMatchEqnTheorem`: one of the equations registered for a matcher.
    pub(in crate::elab) fn is_match_eqn_theorem(&mut self, n: Name) -> bool {
        let names = &self.m.st_ref().names;
        let Some(i) = names.last_str(names.erase_macro_scopes(n))
            .and_then(|s| s.strip_prefix("eq_"))
            .and_then(|s| s.parse::<usize>().ok()) else { return false };
        let matcher = names.prefix(n);
        if self.m.info().matchers.get(&matcher).is_some_and(|mi| i > 0 && i <= mi.alt_num_params.len()) {
            return true;
        }
        let user = self.private_to_user(matcher);
        self.m.info().matchers.get(&user).is_some_and(|mi| i > 0 && i <= mi.alt_num_params.len())
    }

    /// Lean's `Name.isInaccessibleUserName`.
    fn is_inaccessible_user_name(&self, mut n: Name) -> bool {
        let names = &self.m.st_ref().names;
        loop {
            match names.part(n) {
                Part::Str(_) => {
                    let s = names.last_str(n).unwrap_or_default();
                    return s.contains('✝') || s == "_inaccessible";
                }
                Part::Num(_) => n = names.prefix(n),
            }
            if n.is_anon() {
                return false;
            }
        }
    }
}

/// `stx` with its `i`-th argument replaced (Lean's `Syntax.setArg`), its source information kept.
fn set_arg(stx: &Syntax, i: usize, x: Syntax) -> Syntax {
    let mut args = stx.args().to_vec();
    if i < args.len() {
        args[i] = x;
    }
    Syntax::with_info(Node::Node(stx.kind(), args), stx.1.clone())
}
