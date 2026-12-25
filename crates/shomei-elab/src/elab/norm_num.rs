//! Mathlib's `norm_num` (`Mathlib/Tactic/NormNum/Core.lean` and the extensions of `Mathlib/Tactic/NormNum/`), as Shomei's
//! own: `simp` with a step that evaluates numerical terms by the extensions (`@[norm_num]`) whose patterns match.
//!
//! Which extensions there are, and in what order they are tried, is read from what the environment records of
//! `normNumExt`: one that no import brings is not used, and one that Shomei has no version of makes the proof
//! unsupported where it could apply (`language/subset-guarantee.md`, S1).  The proofs are the applications of
//! Mathlib's lemmas that Mathlib's code makes.

mod big_ops;
mod extensions;
mod logs;
mod mod_char;
mod numbers;
pub(super) mod result;

use super::Elab;
use super::lean_meta::unsupported;
use super::location::Location;
use super::simp::{SRes, SimpCtx, Step};
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::discr::Trie;
use crate::meta::{R, Transparency, err};
use crate::name::Name;
use crate::syntax::Syntax;
use num_bigint::BigInt;
use num_integer::Integer;
pub(in crate::elab) use extensions::Op;
pub(in crate::elab) use result::{NRes, Rat, Ty};
use std::hash::{Hash, Hasher};
use std::sync::Arc;

/// The extension that `@[norm_num]` declares into, as the records name it.
pub(crate) const NORM_NUM_EXT: &str = "Mathlib.Meta.NormNum.normNumExt";

/// The extension that `@[positivity]` declares into.
pub(in crate::elab) const POSITIVITY_EXT: &str = "Mathlib.Meta.Positivity.positivityExt";

/// The extensions in force and the tree of their patterns.
pub(in crate::elab) struct NormNums {
    key: u64,
    pub names: Vec<Name>,
    pub tree: Trie,
}

/// The entries of an extension of a library in force at one place (`Info::lib_entries`), and the tree of their keys.
pub(in crate::elab) struct LibTable {
    key: u64,
    pub entries: Vec<usize>,
    pub tree: Trie,
}

/// How `transformAtLocation` treats what the tactic `what` finds.
pub(in crate::elab) struct How {
    pub what: &'static str,
    /// `BehaviorIfUnchanged.error`, or silence.
    pub error_if_unchanged: bool,
    /// Whether a hypothesis that becomes `False` closes the goal.
    pub close_from_hyp: bool,
    /// Whether `*` is the hypotheses that are propositions nothing depends on, or all.
    pub nondep_props: bool,
}

impl<C: Core> Elab<C> {
    /// The state here of the extension `set`, `normNumExt` or `positivityExt`.
    pub(in crate::elab) fn ext_table(&mut self, set: &'static str) -> Arc<NormNums> {
        let slot = usize::from(set == POSITIVITY_EXT);
        let set = self.m.n(set);
        let chosen: Vec<usize> = {
            let info = self.m.info();
            let active = &self.scope.active;
            info.simprocs
                .iter()
                .enumerate()
                .filter(|(_, s)| s.set == set && self.m.visible_module(s.module) && s.scope.is_none_or(|ns| active.contains(&ns)))
                .map(|(i, _)| i)
                .collect()
        };
        let mut hasher = rustc_hash::FxHasher::default();
        chosen.hash(&mut hasher);
        let key = hasher.finish();
        if let Some(table) = &self.norm_nums[slot]
            && table.key == key
        {
            return table.clone();
        }
        let mut table = NormNums { key, names: Vec::new(), tree: Trie::new() };
        for i in chosen {
            let entry = &self.m.info().simprocs[i];
            table.tree.insert(&entry.keys, table.names.len() as u32);
            table.names.push(entry.name);
        }
        let table = Arc::new(table);
        self.norm_nums[slot] = Some(table.clone());
        table
    }

    /// The entries here of the library extension `set`, indexed by their keys.
    pub(in crate::elab) fn lib_table(&mut self, set: &str) -> Arc<LibTable> {
        let set = self.m.n(set);
        let entries: Vec<usize> = {
            let info = self.m.info();
            let active = &self.scope.active;
            info.lib_entries
                .iter()
                .enumerate()
                .filter(|(_, s)| s.set == set && self.m.visible_module(s.module) && s.scope.is_none_or(|ns| active.contains(&ns)))
                .map(|(i, _)| i)
                .collect()
        };
        let mut hasher = rustc_hash::FxHasher::default();
        entries.hash(&mut hasher);
        let key = hasher.finish();
        if let Some(table) = self.lib_tables.get(&set)
            && table.key == key
        {
            return table.clone();
        }
        let mut tree = Trie::new();
        for (at, &i) in entries.iter().enumerate() {
            tree.insert(&self.m.info().lib_entries[i].keys, at as u32);
        }
        let table = Arc::new(LibTable { key, entries, tree });
        self.lib_tables.insert(set, table.clone());
        table
    }

    /// `inferTypeQ'`: the type of `e`, which is a `Type`.
    pub(in crate::elab) fn infer_ty(&mut self, e: Expr) -> R<Ty> {
        let ty = self.m.infer(e)?;
        let ty = self.m.instantiate_mvars(ty);
        let sort = self.m.infer(ty)?;
        let sort = self.m.whnf(sort)?;
        let E::Sort(l) = self.m.st_ref().get(sort) else { return self.nn_fail() };
        let l = self.m.instantiate_level(l);
        match self.level_dec(l) {
            Some(u) => Ok(Ty { u, ty }),
            None => self.nn_fail(),
        }
    }

    /// `derive`: the first extension that evaluates `e`, a term of the type `t`.
    pub(in crate::elab) fn nn_derive(&mut self, t: Ty, e: Expr) -> R<NRes> {
        if self.raw_nat_lit(e).is_some() {
            let inst = self.mk_const_app("Nat.instAddMonoidWithOne", &[], &[]);
            let p = self.nn("IsNat.raw_refl", &[], &[e]);
            return Ok(NRes::Nat { inst, lit: e, p });
        }
        if !self.m.tick() {
            return Err(self.m.limit_error("norm_num"));
        }
        let table = self.ext_table(NORM_NUM_EXT);
        let found = self.m.dt_get_match(&table.tree, e)?;
        for i in found {
            let declared = table.names[i as usize];
            let name = self.m.st_ref().names.display(declared).to_string();
            self.builtin_known(declared, || format!("the norm_num extension `{name}`"))?;
            let saved = self.m.save();
            let old = self.m.transparency();
            self.m.set_transparency(Transparency::Instances);
            let r = self.with_inc_rec_depth(|me| me.nn_extension(&name, t, e));
            self.m.set_transparency(old);
            match r {
                Ok(r) => return Ok(r),
                Err(ex) => {
                    ex.into_caught().map_err(crate::meta::Runtime::raise)?;
                    self.m.restore(saved);
                }
            }
        }
        self.nn_fail()
    }

    /// `eval`: `e` as `simp` takes it when it is a number.
    pub(super) fn nn_eval(&mut self, e: Expr) -> R<SRes> {
        if self.is_explicit_number(e) {
            return Ok(SRes::same(e));
        }
        let t = self.infer_ty(e)?;
        let r = self.nn_derive(t, e)?;
        self.to_simp_result(t, e, &r)
    }

    /// Mathlib's `Expr.isExplicitNumber`: a literal, a numeral, its negation, or `n / d` (by `Div.div`) in lowest terms.
    fn is_explicit_number(&self, mut e: Expr) -> bool {
        let st = self.m.st_ref();
        while let E::MData(_, inner) = st.get(e) {
            e = inner;
        }
        if matches!(st.get(e), E::Nat(_) | E::BigNat(_) | E::Str(_)) {
            return true;
        }
        let (f, a) = st.app_args(e);
        if a.len() == 4 && st.const_name(f).is_some_and(|c| st.names.display(c) == "Div.div") {
            let (Some(n), Some(d)) = (self.numeral_int(a[2]), self.numeral_nat(a[3])) else { return false };
            let one = num_bigint::BigUint::from(1u32);
            return d != one && d != num_bigint::BigUint::from(0u32) && n.magnitude().gcd(&d) == one;
        }
        self.numeral_int(e).is_some()
    }

    /// `Expr.nat?`: the number of `OfNat.ofNat _ n _`.
    pub(super) fn numeral_nat(&self, e: Expr) -> Option<num_bigint::BigUint> {
        let st = self.m.st_ref();
        let (f, a) = st.app_args(e);
        (a.len() == 3 && st.const_name(f) == Some(self.m.k().of_nat)).then(|| self.raw_nat_lit(a[1])).flatten()
    }

    /// `Expr.int?`: a numeral or the negation of one that is not zero.
    pub(super) fn numeral_int(&self, e: Expr) -> Option<BigInt> {
        let st = self.m.st_ref();
        let (f, a) = st.app_args(e);
        if a.len() == 3 && st.const_name(f) == Some(self.m.k().neg_neg) {
            let n = self.numeral_nat(a[2])?;
            return (n != num_bigint::BigUint::from(0u32)).then(|| -BigInt::from(n));
        }
        self.numeral_nat(e).map(BigInt::from)
    }

    /// `tryNormNum`: done when `e` is a number, else on to what comes next.
    pub(in crate::elab) fn try_norm_num(&mut self, ctx: &SimpCtx, e: Expr) -> R<Step> {
        // As the simprocs, outside the configuration that `simp` gives its own steps.
        let (on, set) = self.caller_zeta(ctx);
        let zeta = self.m.enter_zeta_delta(on, set);
        let saved = self.m.save();
        let r = self.nn_eval(e);
        self.m.exit_zeta_delta(zeta);
        match r {
            Ok(r) => Ok(Step::Done(r)),
            Err(ex) => {
                ex.into_caught().map_err(crate::meta::Runtime::raise)?;
                self.m.restore(saved);
                Ok(Step::Continue(None))
            }
        }
    }

    /// `norm_num cfg only? args loc` and `norm_num1 loc` (`elabNormNum`).
    pub(in crate::elab) fn tac_norm_num(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let null = Syntax::node(self.k.null, vec![]);
        let alone = stx.kind() == self.m.n("Mathlib.Tactic.normNum1");
        let (cfg, only, args, loc) = if alone {
            (null.clone(), true, null, stx.arg(1))
        } else {
            // `(simpArgs)?`: the brackets are in a node of their own.
            let args = stx.arg(3);
            let args = if args.nargs() > 0 { args.arg(0) } else { args };
            (stx.arg(1), stx.arg(2).nargs() > 0, args, stx.arg(4))
        };
        let simp = self.m.n("simp");
        let mut ctx = self.mk_simp_context(&cfg, only, &args, super::simp_args::SimpKind::Simp, simp, goals)?.ctx;
        ctx.set_norm_num(!alone);
        let how = How { what: "norm_num", error_if_unchanged: false, close_from_hyp: true, nondep_props: true };
        self.transform_at_location(&how, &loc, goals, &mut |me, x, e| {
            // `x` is no theorem while it is rewritten.
            let id = x.map(super::simp_stats::OriginId::Fvar);
            let fresh = id.clone().is_some_and(|id| ctx.erased.insert(id));
            ctx.overlay_version += 1;
            let r = me.simp_main(&mut ctx, e);
            if fresh && let Some(id) = &id {
                ctx.erased.remove(id);
            }
            ctx.overlay_version += 1;
            r
        })
    }

    /// `transformAtLocation` and `transformAtNondepPropLocation` (`Mathlib/Util/AtLocation.lean`) with `m`, which takes
    /// the hypothesis (none for the target) and the expression to transform.
    pub(in crate::elab) fn transform_at_location(
        &mut self,
        how: &How,
        loc: &Syntax,
        goals: &mut Goals,
        m: &mut dyn FnMut(&mut Self, Option<u32>, Expr) -> R<SRes>,
    ) -> R<()> {
        let loc = self.expand_location(loc);
        let wanted = match &loc {
            Location::Wildcard if how.nondep_props => {
                let g = self.main_goal(goals)?;
                Some(self.nondep_prop_hyps(g)?)
            }
            _ => None,
        };
        self.with_location(
            &loc,
            goals,
            |me, x, goals| {
                let g = me.main_goal(goals)?;
                let next = match x {
                    Some(x) => {
                        if wanted.as_ref().is_some_and(|w| !w.contains(&x)) {
                            return err("not a nondependent Prop hypothesis");
                        }
                        me.transform_hyp(how, g, x, m)?
                    }
                    None => me.transform_target(how, g, m)?,
                };
                goals.splice(0..1, next);
                Ok(())
            },
            |_, _| err(format!("`{}` made no progress anywhere", how.what)),
        )
    }

    /// `transformAtTarget`: the goal left, none when it closed.
    pub(super) fn transform_target(&mut self, how: &How, g: u32, m: &mut dyn FnMut(&mut Self, Option<u32>, Expr) -> R<SRes>) -> R<Option<u32>> {
        let ty = self.m.mdecl(g).ty;
        let ty = self.m.instantiate_mvars(ty);
        let r = m(self, None, ty)?;
        let (old, new) = (self.cleanup_annotations(ty), self.cleanup_annotations(r.expr));
        let unchanged = self.m.st_ref().expr_eqv(old, new);
        if unchanged && how.error_if_unchanged {
            return err(format!("`{}` made no progress on the goal", how.what));
        }
        if self.is_true(r.expr) {
            let proof = self.get_proof(r)?;
            let v = self.mk_of_eq_true(proof)?;
            self.m.assign(g, v);
            return Ok(None);
        }
        if unchanged {
            return Ok(Some(g));
        }
        self.apply_simp_to_target(&mut SimpCtx::default(), g, ty, r)
    }

    /// `transformAtLocalDecl`.
    pub(super) fn transform_hyp(&mut self, how: &How, g: u32, x: u32, m: &mut dyn FnMut(&mut Self, Option<u32>, Expr) -> R<SRes>) -> R<Option<u32>> {
        let ty = self.m.fdecl(x).ty;
        let ty = self.m.instantiate_mvars(ty);
        let r = m(self, Some(x), ty)?;
        if how.error_if_unchanged {
            let (old, new) = (self.cleanup_annotations(ty), self.cleanup_annotations(r.expr));
            if self.m.st_ref().expr_eqv(old, new) {
                return err(format!("`{}` made no progress at a hypothesis", how.what));
            }
        }
        let xe = self.m.st().fvar(x);
        let closed = how.close_from_hyp && self.is_false(r.expr);
        let Some(p) = r.proof else {
            // `replaceLocalDeclDefEq`, the variable in its place.
            if closed {
                self.close_by_false(g, xe)?;
                return Ok(None);
            }
            let old = self.m.fdecl(x).ty;
            if self.m.st_ref().expr_equal(r.expr, old, true) {
                return Ok(Some(g));
            }
            return Ok(Some(self.replace_local_defeq(g, x, r.expr)?.1));
        };
        let u = self.m.get_level(ty)?;
        let h = self.mk_const_app("Eq.mp", &[u], &[ty, r.expr, p, xe]);
        if closed {
            self.close_by_false(g, h)?;
            return Ok(None);
        }
        let old = self.m.fdecl(x).ty;
        if self.m.st_ref().expr_eqv(old, r.expr) {
            return Ok(Some(g));
        }
        Ok(Some(self.replace_hyp_simp_result(g, x, r.expr, h)?))
    }

    fn close_by_false(&mut self, g: u32, h: Expr) -> R<()> {
        let target = self.m.mdecl(g).ty;
        let u = self.m.get_level(target)?;
        let v = self.mk_const_app("False.elim", &[u], &[target, h]);
        self.m.assign(g, v);
        Ok(())
    }

    /// An extension of `norm_num` that Shomei has no version of, where it could apply.
    fn nn_unsupported<T>(&self, name: &str) -> R<T> {
        Err(unsupported(format!("the norm_num extension `{name}`")))
    }
}
