//! Tactics over hypotheses and the target (Lean's `BuiltinTactic.lean`, `Change.lean` and the
//! `by_cases`, `exfalso`, `left`/`right` and `funext` macros).
use crate::meta::kabstract::Occurrences;
use super::Elab;
use super::goal::FVarSubst;
use super::tactic::Goals;
use super::stx_tmpl::Bind::One;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{Ex, MKind, R, Transparency as T, err};
use crate::name::Name;
use crate::syntax::Syntax;
use crate::meta::msg_data::MsgData;

/// Lean's `Elab.Tactic.GuardExpr.MatchKind`.
#[derive(Clone, Copy)]
enum GuardKind {
    Syntactic,
    DefEq(T),
    Alpha,
}

/// The options read by Lean's `evalDecideCore`.
#[derive(Default)]
pub(super) struct DecideConfig {
    pub(super) kernel: bool,
    pub(super) native: bool,
    pub(super) revert: bool,
}

/// The pattern mismatch reported by `elabChange` for each caller.
#[derive(Clone, Copy)]
pub(super) enum ChangeError {
    Change,
    Show,
    ShowMany,
}

impl<C: Core> Elab<C> {
    fn ident_list(&mut self, stx: &Syntax) -> Vec<Name> {
        stx.args().iter().map(|a| {
            let i = if a.ident_name().is_some() { a.clone() } else { a.arg(0) };
            i.ident_name().unwrap_or_else(|| self.m.n("_"))
        }).collect()
    }

    /// Lean's `getFVarIds`: elaborate each reference in the main goal's context.
    pub(super) fn local_ids(&mut self, stx: &Syntax) -> R<Vec<u32>> {
        stx.args().iter().map(|id| self.location_fvar(id)).collect()
    }

    /// `intros xs*` (all binders, inaccessible, when no names are given).
    pub(super) fn tac_intros(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        let args = stx.arg(1);
        if args.args().is_empty() {
            goals[0] = self.intros(g)?;
        } else {
            let names = self.ident_list(&args);
            let (xs, ng) = self.intro_n(g, names.len(), &names, false, false)?;
            goals[0] = ng;
            self.goal_type(ng);
            for (stx, x) in args.args().iter().zip(xs) {
                let fvar = self.m.st().fvar(x);
                self.add_local_var_info(stx, fvar);
            }
        }
        Ok(())
    }

    /// `rename_i xs*`.
    pub(super) fn tac_rename_i(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        goals[0] = self.rename_inaccessibles(g, stx.arg(1).args())?;
        Ok(())
    }

    /// Lean's `evalRename`, `rename e => h`: the last hypothesis whose type unifies with `e` (elaborated in a new
    /// metavariable context, its holes free) named `h`.
    pub(super) fn tac_rename(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        self.goal_type(g);
        let Some(h) = stx.arg(3).ident_name() else { return err("rename: identifier expected") };
        let lctx = self.m.lctx();
        let fvars = self.m.ctx_fvars(lctx);
        let saved = self.m.save();
        let saved_level_depth = self.m.enter_depth();
        // `withoutRecover`: an elaboration error is the tactic's, not a `sorry` whose type no hypothesis has.
        let found = (|| {
            let t = self.without_err_to_sorry(|me| {
                let t = me.elab_term(&stx.arg(1), None, true, true)?;
                me.synthesize(super::Postpone::Yes)?;
                Ok(t)
            })?;
            for &x in fvars.iter().rev() {
                // `findLocalDeclWithType?`.
                if self.m.fdecl(x).is_implementation_detail() {
                    continue;
                }
                let xt = self.m.fdecl(x).ty;
                let s = self.m.save();
                if self.m.is_def_eq(t, xt)? {
                    return Ok(x);
                }
                self.m.restore(s);
            }
            let t = self.m.instantiate_mvars(t);
            self.throw_msg(crate::md!["Failed to find a hypothesis with type", crate::meta::msg_data::MsgData::Indent(t)])
        })();
        self.m.exit_depth(saved_level_depth);
        self.m.restore(saved);
        self.m.set_lctx(lctx);
        let x = found?;
        goals[0] = self.rename_hyps(g, &fvars, &[(x, h)])?;
        Ok(())
    }

    /// Lean's `renameInaccessibles`: rename the last locals outside the caller's
    /// macro scope or shadowed by newer locals, skipping implementation details.
    pub(super) fn rename_inaccessibles(&mut self, goal: u32, binders: &[Syntax]) -> R<u32> {
        let ident = |binder: &Syntax| {
            if binder.is_ident() { binder.clone() } else { binder.arg(0) }
        };
        let Some(caller) = binders.iter().find_map(|binder| ident(binder).ident_name()) else {
            return Ok(goal);
        };
        let (_, caller_scope) = self.split_macro_scopes(caller);
        let decl = self.m.mdecl(goal);
        let (original, ty) = (decl.lctx, decl.ty);
        let mut ctx = original;
        let mut prefix = (original, 0);
        let mut suffix = Vec::new();
        let mut seen = rustc_hash::FxHashSet::default();
        let mut remaining = binders;
        let mut info = Vec::new();
        while let Some((prev, local)) = self.m.ctx_tail(ctx) {
            let name = self.m.local_name(ctx, local);
            let bi = self.m.local_bi(ctx, local);
            let mut new_name = name;
            ctx = prev;
            if !self.m.fdecl(local).is_implementation_detail() {
                let (_, scope) = self.split_macro_scopes(name);
                let shadowed = !seen.insert(name);
                if scope != caller_scope || shadowed {
                    let (binder, rest) = remaining.split_last().expect("a binder to rename");
                    remaining = rest;
                    let stx = ident(binder);
                    if let Some(name) = stx.ident_name() {
                        new_name = name;
                        info.push((local, stx));
                        prefix = (prev, suffix.len() + 1);
                    }
                }
            }
            suffix.push((local, new_name, bi));
            if remaining.is_empty() {
                break;
            }
        }
        if !remaining.is_empty() {
            self.log_at(&self.get_ref().clone(), super::log::Severity::Error, "too many variable names provided".into())?;
        }
        // The oldest renamed variable determines which part of the telescope
        // needs rebuilding. The existing free-variable identities are preserved.
        suffix.truncate(prefix.1);
        ctx = prefix.0;
        for (local, name, bi) in suffix.into_iter().rev() {
            ctx = self.m.ctx_push_bi(ctx, local, name, bi);
        }
        let outer = self.m.lctx();
        self.m.set_lctx(ctx);
        let next = self.new_goal_of(goal, ty);
        let result = self.with_save_info_context(|el| {
            for (local, stx) in info {
                let var = el.m.st().fvar(local);
                el.add_local_var_info(&stx, var);
            }
            Ok(())
        });
        self.m.set_lctx(outer);
        result?;
        self.m.assign(goal, next);
        Ok(self.mvar_id(next))
    }

    /// Lean's `MVarId.exposeNames` (`getLCtxWithExposedNames`): every hypothesis with macro scopes, and every one a
    /// later one shadows, renamed to its name without them (`h` for a proof named `x` or `a`), the first index from
    /// which the name is free appended, in context order.
    pub(super) fn expose_names(&mut self, g: u32) -> R<u32> {
        self.goal_type(g);
        let fvars = self.m.ctx_fvars(self.m.lctx());
        let mut taken: Vec<(Name, u32)> = Vec::new();
        let mut to_rename: Vec<u32> = Vec::new();
        for &x in &fvars {
            let n = self.m.local_name(self.m.lctx(), x);
            if self.m.st_ref().names.has_macro_scopes(n) {
                to_rename.push(x);
            } else {
                if let Some(&(_, y)) = taken.iter().find(|(m, _)| *m == n) {
                    to_rename.push(y);
                }
                taken.retain(|(m, _)| *m != n);
                taken.push((n, x));
            }
        }
        to_rename.sort_by_key(|x| fvars.iter().position(|y| y == x));
        let (x_name, a_name, h_name) = (self.m.n("x"), self.m.n("a"), self.m.n("h"));
        let mut next: Vec<(Name, u64)> = Vec::new();
        let mut renames = Vec::new();
        for x in to_rename {
            let d = self.m.fdecl(x).clone();
            let mut base = self.m.local_name(self.m.lctx(), x);
            if self.m.st_ref().names.has_macro_scopes(base) {
                base = self.m.st().names.erase_macro_scopes(base);
                if (base == x_name || base == a_name) && self.m.is_prop(d.ty)? {
                    base = h_name;
                }
            }
            let mut i = next.iter().find(|(b, _)| *b == base).map_or(0, |&(_, i)| i);
            let mut user = base;
            while taken.iter().any(|(m, _)| *m == user) {
                i += 1;
                user = self.m.st().names.append_after(base, &format!("_{i}"));
            }
            next.retain(|(b, _)| *b != base);
            next.push((base, i));
            taken.push((user, x));
            renames.push((x, user));
        }
        self.rename_hyps(g, &fvars, &renames)
    }

    /// The goal `g` with the hypotheses `renames` renamed, retaining each free-variable identity.
    fn rename_hyps(&mut self, g: u32, fvars: &[u32], renames: &[(u32, Name)]) -> R<u32> {
        let Some(first) = fvars.iter().position(|x| renames.iter().any(|(y, _)| y == x)) else {
            return Ok(g);
        };
        let decl = self.m.mdecl(g);
        let (mut ctx, ty) = (decl.lctx, decl.ty);
        let mut suffix = Vec::with_capacity(fvars.len() - first);
        for &x in fvars[first..].iter().rev() {
            let (prev, local) = self.m.ctx_tail(ctx).expect("goal local context");
            assert_eq!(local, x);
            let name = renames.iter().find(|(y, _)| *y == x)
                .map_or_else(|| self.m.local_name(ctx, x), |&(_, name)| name);
            suffix.push((x, name, self.m.local_bi(ctx, x)));
            ctx = prev;
        }
        for (x, name, bi) in suffix.into_iter().rev() {
            ctx = self.m.ctx_push_bi(ctx, x, name, bi);
        }
        let outer = self.m.lctx();
        self.m.set_lctx(ctx);
        let next = self.new_goal_of(g, ty);
        self.m.set_lctx(outer);
        self.m.assign(g, next);
        Ok(self.mvar_id(next))
    }

    /// `getCaseGoals`' `notFound`: the error for the missing tag `tag` (written `tag_stx`), with the goals' tags as
    /// suggestions.
    fn case_tag_not_found(&mut self, goals: &Goals, tag: Name, tag_stx: &Syntax) -> crate::meta::Ex {
        use crate::meta::{HintSuggestion, msg_data::MsgData};
        let show = |me: &Self, n: Name| format!("`{}`", me.m.st_ref().names.display(n));
        let first = format!("Case tag {} not found.", show(self, tag));
        let original = matches!(tag_stx.head_info(), Some(crate::syntax::Info::Orig { .. }));
        // An anonymous goal is not offered: users should not be encouraged to write `case anonymous`.
        let available: Vec<Name> = goals.iter().map(|&g| self.m.mdecl(g).user_name).filter(|n| !n.is_anon()).collect();
        let suggestion = |me: &Self, n: Name, many: bool| {
            let text = me.m.st_ref().names.display(n).to_string();
            let s = HintSuggestion::at_reference(text.clone()).with_title(format!("Change case name: {text}"));
            if many { s.with_pre_info(format!("`{text}`: ")) } else { s }
        };
        let (text, suggestions) = match available.as_slice() {
            [] => return crate::meta::Ex::error(self.msg(crate::md![first, MsgData::note("There are no cases to select.")])),
            [n] => (format!("The only available case tag is {}.", show(self, *n)), vec![suggestion(self, *n, false)]),
            ns => ("Available tags:".to_string(), ns.iter().map(|&n| suggestion(self, n, true)).collect()),
        };
        if !original {
            let list = if available.len() > 1 { format!(" {}", available.iter().map(|&n| show(self, n)).collect::<Vec<_>>().join(", ")) } else { String::new() };
            return crate::meta::Ex::error(self.msg(crate::md![first, MsgData::Hint(format!("{text}{list}"))]));
        }
        let msg = self.msg(crate::md![first]);
        crate::meta::Ex::error(self.with_message_hint(msg, tag_stx.clone(), text.into(), suggestions))
    }

    /// Lean's `case` (`closed`) and `case'`: for each `tag hs*`, the goal it names (`findTag?`, the main goal for
    /// `_`) with its inaccessible hypotheses renamed `hs`, the tactic run on it alone, and for `case` the goal
    /// required to be closed; `case'` keeps what the tactic leaves, before the other goals.
    pub(super) fn tac_case(&mut self, stx: &Syntax, goals: &mut Goals, closed: bool) -> R<()> {
        let tac = stx.arg(3);
        let mut acc = Vec::new();
        for arg in stx.arg(1).args().to_vec() {
            if arg.atom_val().is_some() {
                continue;
            }
            self.prune(goals);
            let tag = arg.arg(0);
            let i = match tag.arg(0).ident_name() {
                Some(t) => {
                    let t = self.m.st().names.erase_macro_scopes(t);
                    match self.find_tag(goals, t) {
                        Some(i) => i,
                        None => return Err(self.case_tag_not_found(goals, t, &tag)),
                    }
                }
                None => {
                    if goals.is_empty() {
                        return err("No goals to be solved");
                    }
                    0
                }
            };
            let g = goals.remove(i);
            let g = self.rename_inaccessibles(g, arg.arg(1).args())?;
            let original_tag = self.m.mdecl(g).user_name;
            if closed {
                self.m.set_mvar_user_name(g, Name::ANON);
            }
            let mut gs = vec![g];
            // The states of the body are recorded at `case … =>` (`withTacticInfoContext (mkNullNode #[caseTk, arr])`).
            let shown = Syntax::node(self.k.null, vec![stx.arg(0), stx.arg(2)]);
            let kind = stx.kind();
            if closed {
                // `withCaseRef arr tac <| closeUsingOrAdmit (evalTactic tac)`.
                let r = Syntax::node(self.k.null, vec![stx.arg(2), tac.clone()]);
                self.with_ref(&r, |me| me.close_using_or_admit(&tac, &mut gs, |me, gs| me.with_tactic_info(&shown, kind, gs, |me, gs| me.eval_tactic(&tac, gs))))?;
            } else {
                self.with_tactic_info(&shown, kind, &mut gs, |me, gs| me.eval_tactic(&tac, gs))?;
                self.prune(&mut gs);
                if let [remaining] = gs.as_slice() {
                    self.m.set_mvar_user_name(*remaining, original_tag);
                }
                acc.extend(gs);
            }
        }
        goals.splice(0..0, acc);
        Ok(())
    }

    /// Lean's `evalMatch`: the term `match` of `mkAuxiliaryMatchTerm` (one alternative per pattern group; a `_`
    /// right side a hole tagged `parent.match_i` when there are several alternatives, the parent tag otherwise; a
    /// tactic block a fresh `?rhs`) through `refine no_implicit_lambda% …`, then `case rhs => tac` for each tactic
    /// block in order.
    pub(super) fn tac_match(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let parent = self.m.mdecl(g).user_name;
        let alts: Vec<Syntax> = stx.arg(5).arg(0).args().to_vec();
        let (hole_k, synth_k, alt_k) = (self.k.hole, self.k.synthetic_hole, self.k.match_alt);
        let mut new_alts = Vec::new();
        let mut cases = Vec::new();
        let mut next = 1;
        for alt in &alts {
            let rhs = alt.arg(3);
            for group in alt.arg(1).args().iter().step_by(2) {
                let new_rhs = if rhs.kind() == synth_k {
                    rhs.clone()
                } else if rhs.kind() == hole_k {
                    let tag = if alts.len() > 1 {
                        let suffix = self.m.n(&format!("match_{next}"));
                        super::hygiene::append_tag(&mut self.m.st().names, parent, suffix)
                    } else {
                        parent
                    };
                    next += 1;
                    Syntax::node(synth_k, vec![Syntax::atom("?"), Syntax::ident(tag)])
                } else {
                    let name = self.macro_scoped("rhs");
                    cases.push((name, rhs.clone()));
                    Syntax::node(synth_k, vec![Syntax::atom("?"), Syntax::ident(name)])
                };
                let mut args = alt.args().to_vec();
                args[1] = Syntax::node(Name::ANON, vec![group.clone()]);
                args[3] = new_rhs;
                new_alts.push(Syntax::node(alt_k, args));
            }
        }
        let mut args = stx.args().to_vec();
        args[5] = Syntax::node(self.k.match_alts, vec![Syntax::node(Name::ANON, new_alts)]);
        let term = Syntax::node(self.k.match_, args);
        let term = Syntax::node(self.k.no_implicit_lambda, vec![Syntax::atom("no_implicit_lambda%"), term]);
        let refine = Syntax::node(self.k.tactic_refine, vec![Syntax::atom("refine"), term]);
        self.eval_tactic(&refine, goals)?;
        let (case_arg, binder_ident) = (self.m.st().names.of("Lean.Parser.Tactic.caseArg"), self.m.st().names.of("Lean.binderIdent"));
        for (name, tac) in cases {
            let arg = Syntax::node(case_arg, vec![Syntax::node(binder_ident, vec![Syntax::ident(name)]), Syntax::node(Name::ANON, vec![])]);
            let case = Syntax::node(self.k.tactic_case, vec![Syntax::atom("case"), Syntax::node(Name::ANON, vec![arg]), Syntax::atom("=>"), tac]);
            self.tac_case(&case, goals, true)?;
        }
        Ok(())
    }

    /// Lean's `repeat' tac` (`Meta.repeat'Core` with `evalTacticAtRaw`): `tac` on each goal under `observing?`,
    /// a success's goals visited before the rest, a failure's goal kept; at most 100000 runs; the goals left
    /// that are not assigned.
    pub(super) fn tac_repeat_prime(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let tac = stx.arg(1);
        let mut n: u32 = 100_000;
        let mut acc: Vec<u32> = Vec::new();
        let mut stk: Vec<std::collections::VecDeque<u32>> = vec![goals.iter().copied().collect()];
        while let Some(top) = stk.last_mut() {
            let Some(g) = top.pop_front() else {
                stk.pop();
                continue;
            };
            if self.m.is_assigned(g) {
                continue;
            }
            if n == 0 {
                acc.push(g);
                for list in stk.drain(..).rev() {
                    acc.extend(list);
                }
                break;
            }
            n -= 1;
            let mut gs = vec![g];
            match self.backtracking(&mut gs, |me, gs| me.eval_tactic(&tac, gs))? {
                Ok(()) => stk.push(gs.into_iter().collect()),
                Err(_) => acc.push(g),
            }
        }
        acc.retain(|&g| !self.m.is_assigned(g));
        *goals = acc;
        Ok(())
    }

    /// Lean's `MatchKind` of a `guard_*` relation (`equal`, `colon`, `colonEq`): the plain token is
    /// definitional equality at reducible transparency, `~` at default transparency, `ₛ` syntactic equality,
    /// `ₐ` alpha-equivalence.
    fn guard_match_kind(tok: &Syntax) -> R<GuardKind> {
        fn atom(s: &Syntax) -> Option<&str> {
            s.atom_val().or_else(|| s.args().iter().find_map(atom))
        }
        let t = atom(tok).unwrap_or("").trim();
        Ok(if t.ends_with('~') {
            GuardKind::DefEq(T::Default)
        } else if t.ends_with('ₛ') {
            GuardKind::Syntactic
        } else if t.ends_with('ₐ') {
            GuardKind::Alpha
        } else if matches!(t, "=" | ":" | ":=") {
            GuardKind::DefEq(T::Reducible)
        } else {
            return err(format!("unsupported guard relation `{t}`"));
        })
    }

    /// `MatchKind.isEq`.
    fn guard_is_eq(&mut self, kind: GuardKind, a: Expr, b: Expr) -> bool {
        match kind {
            GuardKind::Syntactic => {
                let strip = |me: &Self, mut e: Expr| {
                    while let E::MData(_, x) = me.m.st_ref().get(e) {
                        e = x;
                    }
                    e
                };
                let (a, b) = (strip(self, a), strip(self, b));
                self.alpha_eq(a, b)
            }
            GuardKind::Alpha => self.alpha_eq(a, b),
            // `withoutModifyingState <| withTransparency red <| isDefEqGuarded a b`.
            GuardKind::DefEq(t) => {
                let s = self.m.save();
                let ok = self.m.with_transparency(t, |m| m.is_def_eq(a, b)).unwrap_or(false);
                self.m.restore(s);
                ok
            }
        }
    }

    /// Lean's `Tactic.elabTerm`: the term elaborated against `expected`, pending metavariables synthesized
    /// without postponing, instantiated.
    fn guard_elab(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let e = self.with_synthesize(|el| el.elab_term(stx, expected, true, true))?;
        Ok(self.m.instantiate_mvars(e))
    }

    /// Lean's `guard_target r` (`evalGuardTarget`): the main target against `r`, elaborated at the target's type.
    pub(super) fn tac_guard_target(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let t = self.goal_type(g);
        let tt = self.m.infer(t)?;
        let r = self.guard_elab(&stx.arg(2), Some(tt))?;
        let kind = Self::guard_match_kind(&stx.arg(1))?;
        if !self.guard_is_eq(kind, r, t) {
            return self.throw_msg(crate::md!["The main goal is", MsgData::indent_expr(t), "\nbut was expected to be", MsgData::indent_expr(r)]);
        }
        Ok(())
    }

    /// Lean's `guard_hyp h : ty := val` (`evalGuardHyp`).
    pub(super) fn tac_guard_hyp(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.goal_type(g);
        let h = stx.arg(1);
        let hname = h.ident_name().map(|n| self.m.st_ref().names.display(n).to_string()).unwrap_or_default();
        let x = self.location_fvar(&h)?;
        let (ty, val) = (self.m.fdecl(x).ty, self.m.fdecl(x).visible_value());
        let ty_part = stx.arg(2);
        if ty_part.nargs() == 2 {
            let kind = Self::guard_match_kind(&ty_part.arg(0))?;
            let e = self.guard_elab(&ty_part.arg(1), None)?;
            let hty = self.m.instantiate_mvars(ty);
            if !self.guard_is_eq(kind, e, hty) {
                return self.throw_msg(crate::md![format!("Hypothesis `{hname}` has type"), MsgData::indent_expr(hty), "\nbut was expected to have type", MsgData::indent_expr(e)]);
            }
        }
        let val_part = stx.arg(3);
        match (val, val_part.nargs() == 2) {
            (None, true) => return err(format!("`{hname}` is not a let binding")),
            (Some(_), false) => return err(format!("`{hname}` is a let binding")),
            (Some(hval), true) => {
                let kind = Self::guard_match_kind(&val_part.arg(0))?;
                let e = self.guard_elab(&val_part.arg(1), Some(ty))?;
                let hval = self.m.instantiate_mvars(hval);
                if !self.guard_is_eq(kind, e, hval) {
                    return self.throw_msg(crate::md![format!("Hypothesis `{hname}` has value"), MsgData::indent_expr(hval), "\nbut was expected to have value", MsgData::indent_expr(e)]);
                }
            }
            (None, false) => {}
        }
        Ok(())
    }

    /// Lean's `rotate_left n` / `rotate_right n` (`List.rotateLeft`, `List.rotateRight`; `n` 1 when omitted).
    pub(super) fn tac_rotate(&mut self, stx: &Syntax, goals: &mut Goals, left: bool) -> R<()> {
        let n = match stx.arg(1).args().first() {
            Some(lit) => lit.arg(0).atom_val().and_then(|s| s.parse::<usize>().ok()).unwrap_or(0),
            None => 1,
        };
        if goals.len() > 1 {
            let k = n % goals.len();
            if left { goals.rotate_left(k) } else { goals.rotate_right(k) }
        }
        Ok(())
    }

    /// Lean's `delta c₁ … cₙ (at loc)?` (`evalDelta`): `deltaExpand` of the constants at each location, a location
    /// it leaves unchanged an error (`withLocation`, at `*` an error only when no location changed).
    pub(super) fn tac_delta(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let mut cs = Vec::new();
        for id in stx.arg(1).args() {
            cs.push(self.realize_global_const_no_overload_with_info(id)?);
        }
        let names: Vec<String> = cs.iter().map(|&c| self.m.st_ref().names.display(c).to_string()).collect();
        // `{declNames}`: an array's message is its list's.
        let names = format!("[{}]", names.join(", "));
        self.with_location(&self.expand_location(&stx.arg(2)), goals, |el, hyp, gs| match hyp {
            Some(x) => el.delta_local(&cs, &names, x, gs),
            None => el.delta_target(&cs, &names, gs),
        }, |el, g| el.throw_tactic_ex("delta", g, format!("did not delta reduce {names}").into()))
    }

    /// Lean's `deltaTarget`: the main target delta-expanded (`replaceTargetDefEq`), or an error if unchanged.
    pub(super) fn delta_target(&mut self, cs: &[Name], names: &str, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let target = self.goal_type(g);
        let new = self.delta_expand(target, cs, &mut Default::default());
        if new == target {
            return self.throw_tactic_ex("delta", g, format!("did not delta reduce {names}").into());
        }
        let ng = self.new_goal_of(g, new);
        let u = self.m.get_level(target)?;
        let value = self.mk_const_app("id", &[u], &[target, ng]);
        self.m.assign(g, value);
        goals[0] = self.mvar_id(ng);
        Ok(())
    }

    /// Lean's `deltaLocalDecl`: hypothesis `x`'s type delta-expanded (`replaceLocalDeclDefEq`), or an error if
    /// unchanged.
    fn delta_local(&mut self, cs: &[Name], names: &str, x: u32, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let ty = self.m.fdecl(x).ty;
        let new = self.delta_expand(ty, cs, &mut Default::default());
        if new == ty {
            let user = self.m.st_ref().names.display(self.m.local_name(self.m.lctx(), x)).to_string();
            return self.throw_tactic_ex("delta", g, format!("did not delta reduce {names} at {user}").into());
        }
        let (_, g2) = self.replace_local_defeq(g, x, new)?;
        goals[0] = g2;
        Ok(())
    }

    /// Lean's `findTag?`: the goal whose tag is `tag`, else one it is a suffix of, else one it is a prefix of.
    pub(super) fn find_tag(&self, goals: &[u32], tag: Name) -> Option<usize> {
        let names = &self.m.st_ref().names;
        let mut suffix = None;
        let mut prefix = None;
        for (i, &goal) in goals.iter().enumerate() {
            let name = names.erase_macro_scopes(self.m.mdecl(goal).user_name);
            if name == tag {
                return Some(i);
            }
            if suffix.is_none() && self.name_is_suffix_of(tag, name) {
                suffix = Some(i);
            }
            if prefix.is_none() && names.is_prefix_of(tag, name) {
                prefix = Some(i);
            }
        }
        suffix.or(prefix)
    }

    /// Lean's `fail msg?`: an error with the message and the goals.
    pub(super) fn tac_fail(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let msg = match stx.arg(1).arg(0).arg(0).atom_val() {
            Some(lit) => super::syntax_cmds::decode_str(lit).ok_or_else(|| crate::meta::Ex::error(format!("invalid string literal {lit}")))?,
            None => "Failed: `fail` tactic was invoked".to_string(),
        };
        self.throw_msg(crate::md![msg, "\n", MsgData::goals(goals)])
    }

    /// `revert xs*`.
    pub(super) fn tac_revert(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        self.goal_type(g);
        let xs = self.local_ids(&stx.arg(1))?;
        let (_, ng) = self.revert(g, &xs, false)?;
        goals[0] = ng;
        Ok(())
    }

    /// `clear xs*`, the later ones first.
    pub(super) fn tac_clear(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let mut g = self.main_goal_pub(goals)?;
        self.goal_type(g);
        // `sortFVarIds`: cleared from the last in the context.
        let mut xs = self.local_ids(&stx.arg(1))?;
        let order = self.m.ctx_fvars(self.m.lctx());
        xs.sort_by_key(|x| order.iter().position(|y| y == x));
        for &x in xs.iter().rev() {
            g = self.clear(g, x)?;
        }
        goals[0] = g;
        Ok(())
    }

    /// `exfalso`: `refine @False.elim _ ?_`.
    pub(super) fn tac_exfalso(&mut self, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        let t = self.goal_type(g);
        let u = self.m.get_level(t)?;
        let f = self.m.n("False");
        let fe = self.m.st().cnst(f, &[]);
        let ng = self.m.new_mvar(fe, MKind::SyntheticOpaque);
        let v = self.mk_const_app("False.elim", &[u], &[t, ng]);
        self.m.assign(g, v);
        goals[0] = self.mvar_id(ng);
        Ok(())
    }

    /// `change t (at h)?`: the target (or `h`'s type) replaced by a definitionally
    /// equal `t`, whose holes it fills.
    pub(super) fn tac_change(&mut self, t_stx: &Syntax, loc: &Syntax, goals: &mut Goals) -> R<()> {
        self.with_location(&self.expand_location(loc), goals, |el, hyp, gs| el.change_at(t_stx, hyp, gs, ChangeError::Change),
            |_, _| err("`change` tactic failed"))
    }

    /// `show` elaborates against each goal in order, restoring the elaboration state between attempts.
    pub(super) fn tac_show(&mut self, t_stx: &Syntax, goals: &mut Goals) -> R<()> {
        self.main_goal_pub(goals)?;
        let simple = ChangeError::Show;
        for i in 0..goals.len() {
            let mut candidate = vec![goals[i]];
            let probe = i + 1 < goals.len() || (i > 0 && self.tactic_recover);
            let ok = if probe {
                self.discarding(|el| el.backtracking(&mut candidate, |el, gs| {
                    el.without_recover(|el| el.change_at(t_stx, None, gs, simple))
                }))?.is_ok()
            } else {
                self.change_at(t_stx, None, &mut candidate, simple)?;
                true
            };
            if ok {
                goals.remove(i);
                let mut candidate = candidate.into_iter();
                goals.insert(0, candidate.next().expect("replacement goal"));
                goals.splice(i + 1..i + 1, candidate);
                return Ok(());
            }
        }
        self.change_at(t_stx, None, goals, ChangeError::ShowMany)
    }

    fn change_at(&mut self, t_stx: &Syntax, hyp: Option<u32>, goals: &mut Goals, error: ChangeError) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        let target = self.goal_type(g);
        let old = hyp.map_or(target, |x| self.m.fdecl(x).ty);
        let mark = self.m.num_mvars() as u32;
        let label = if matches!(error, ChangeError::Change) { "change" } else { "show" };
        let t = self.elab_change(t_stx, old, error)?;
        let tag = self.m.mdecl(g).user_name;
        let suffix = self.m.n(label);
        let holes = self.collect_goal_holes(t, mark, tag, suffix, false)?;
        match hyp {
            None => goals[0] = self.replace_target_def_eq(g, t)?,
            Some(h) => goals[0] = self.change_local_decl(g, h, t)?,
        }
        goals.splice(1..1, holes);
        Ok(())
    }

    pub(super) fn elab_change(&mut self, t_stx: &Syntax, old: Expr, error: ChangeError) -> R<Expr> {
        use super::Postpone;
        // Lean's `elabChange`: `runTermElab` synthesizes everything (tactic blocks included) after
        // unifying with the old type, retried once after synthesizing with postponement.
        let t = self.run_term_elab(Postpone::No, |el| {
            let expected = el.m.infer(old)?;
            let t = el.elab_ensuring(t_stx, Some(expected))?;
            if !el.m.is_def_eq(t, old)? {
                el.synthesize(Postpone::Partial)?;
                el.m.is_def_eq(t, old)?;
            }
            Ok(t)
        })?;
        let ok = {
            let o = self.m.cfg_mut().assign_synthetic_opaque;
            self.m.cfg_mut().assign_synthetic_opaque = true;
            let r = self.m.is_def_eq(t, old);
            self.m.cfg_mut().assign_synthetic_opaque = o;
            r?
        };
        if !ok {
            let (before, between) = match error {
                ChangeError::Change => ("'change' tactic failed, pattern", "\nis not definitionally equal to target"),
                ChangeError::Show => ("`show` tactic failed, pattern", "\nis not definitionally equal to target"),
                ChangeError::ShowMany => (
                    "`show` tactic failed, no goals unify with the given pattern.\n\nIn the first goal, the pattern",
                    "\nis not definitionally equal to the target",
                ),
            };
            let diff = MsgData::ExprDiff { before, lhs: t, between, rhs: old, disable_smart_unfolding: false };
            let msg = if matches!(error, ChangeError::ShowMany) {
                crate::md![diff, "\n(Errors for other goals omitted)"]
            } else {
                diff
            };
            return self.throw_msg(msg);
        }
        Ok(self.m.instantiate_mvars(t))
    }

    /// `by_cases h : p`: `open Classical in refine if h : p then ?pos else ?neg` (`classical_cases`).
    pub(super) fn tac_by_cases(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        let h = match stx.arg(1).nargs() {
            0 => {
                let h = self.m.n("h");
                Syntax::ident(self.inaccessible(h))
            }
            _ => {
                let b = stx.arg(1).arg(0);
                if b.ident_name().is_some() { b } else { b.arg(0) }
            }
        };
        // The macro's `?pos` and `?neg`, hygienic: each expansion's holes are its own.
        let scope = self.fresh_macro_scope();
        let pos = self.scoped_hole("pos", scope);
        let neg = self.scoped_hole("neg", scope);
        let new = self.classical_cases(g, &stx.arg(2), h, pos, neg)?;
        goals.splice(0..1, new);
        Ok(())
    }

    /// Lean's `changeLocalDecl`: hypothesis `h` reverted with the locals depending on it and introduced again with the
    /// definitionally equal type `t`, after the others.
    pub(super) fn change_local_decl(&mut self, g: u32, h: u32, t: Expr) -> R<u32> {
        // The reverted variables' names in the goal's context.
        let lctx0 = self.m.mdecl(g).lctx;
        let (reverted, g2) = self.revert(g, &[h], true)?;
        let gt = self.raw_goal_type(g2);
        let nt = match self.m.st_ref().get(gt) {
            E::Pi(n, bi, _, b) => self.m.st().pi(n, bi, t, b),
            E::Let(n, _, v, b, nondep) => self.m.st().mk(E::Let(n, t, v, b, nondep)),
            _ => return err("changeLocalDecl: unexpected auxiliary target"),
        };
        let ng = self.replace_target_def_eq(g2, nt)?;
        let names: Vec<Name> = reverted.iter().map(|&x| self.m.local_name(lctx0, x)).collect();
        let (reintroduced, g3) = self.intro_n(ng, reverted.len(), &names, false, true)?;
        let g3_lctx = self.m.mdecl(g3).lctx;
        for (&base, &id) in reverted.iter().zip(&reintroduced) {
            let user_name = self.m.local_name(g3_lctx, id);
            self.push_info_leaf(super::info_tree::Info::FVarAlias { user_name, id, base });
        }
        Ok(g3)
    }

    /// Lean's `replaceLocalDeclDefEq`. Keep the context prefix and independent declarations.
    /// Changed declarations have new engine handles for the same Lean free variables.
    pub(super) fn replace_local_defeq(&mut self, g: u32, h: u32, t: Expr) -> R<(FVarSubst, u32)> {
        let goal = self.m.mdecl(g).clone();
        if !self.m.ctx_contains(goal.lctx, h) {
            return err("replaceLocalDeclDefEq: unknown hypothesis");
        }
        self.m.set_lctx(goal.lctx);
        let old = self.m.fdecl(h).ty;
        let mut subst = FVarSubst::default();
        // Lean's `Expr.equal`: binder names and annotations count, terms stored apart do not.
        if self.m.st_ref().expr_equal(t, old, true) {
            return Ok((subst, g));
        }
        let ty = self.m.instantiate_mvars(t);
        if self.m.st_ref().expr_equal(ty, old, true) {
            return Ok((subst, g));
        }
        let cache_type = ty == self.m.instantiate_mvars(old);
        let mut suffix = Vec::new();
        let mut prefix = goal.lctx;
        while let Some((prev, x)) = self.m.ctx_tail(prefix) {
            suffix.push((prefix, x));
            prefix = prev;
            if x == h { break; }
        }
        self.m.set_lctx(prefix);
        for (node, x) in suffix.into_iter().rev() {
            let decl = self.m.fdecl(x).clone();
            let domain = if x == h { ty } else { self.fsub_apply(&subst, decl.ty) };
            let value = decl.val.map(|v| self.fsub_apply(&subst, v));
            if domain == decl.ty && value == decl.val {
                let name = self.m.local_name(node, x);
                let bi = self.m.local_bi(node, x);
                let ctx = self.m.ctx_push_bi(self.m.lctx(), x, name, bi);
                self.m.set_lctx(ctx);
            } else {
                let var = self.m.push_local_alias(node, x, domain, value, decl.nondep);
                subst.insert(x, var);
            }
        }
        let target = self.fsub_apply(&subst, goal.ty);
        let ctx = self.m.lctx();
        let next = if cache_type {
            self.m.redeclare_mvar(g, target, ctx, goal.kind, goal.depth, goal.user_name);
            g
        } else {
            let next = self.m.new_mvar_named(target, goal.kind, goal.user_name);
            self.m.assign(g, next);
            self.mvar_id(next)
        };
        Ok((subst, next))
    }

    /// `if (h :)? c then pos else neg` (Lean's `expandIfThenElse`): `open Classical in refine if h : c
    /// then ?pos else ?neg; case pos => pos; case neg => neg`, a hole branch left as a goal.
    pub(super) fn tac_if(&mut self, stx: &Syntax, dep: bool, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        let a = if dep { 3 } else { 1 };
        let h = match dep.then(|| stx.arg(1).arg(0)).filter(|b| b.ident_name().is_some()) {
            Some(b) => b,
            None => {
                let h = self.m.n("h");
                Syntax::ident(self.inaccessible(h))
            }
        };
        // Lean's `expandIfThenElse`: a branch that is a synthetic hole stays one, `_` becomes `?pos` (`?neg`), and a
        // tactic block becomes a fresh hole that `case` then solves with it.
        let mut cases = Vec::new();
        let mut holes = Vec::new();
        let scope = self.fresh_macro_scope();
        for (branch, tag) in [(stx.arg(a + 2), "pos"), (stx.arg(a + 4), "neg")] {
            if branch.kind() == self.k.synthetic_hole {
                holes.push(branch);
            } else if branch.kind() == self.k.hole {
                holes.push(self.scoped_hole(tag, scope));
            } else {
                let fresh = self.fresh_macro_scope();
                let hole = self.scoped_hole(tag, fresh);
                cases.push((hole.arg(1).ident_name().expect("a hole's name"), branch));
                holes.push(hole);
            }
        }
        let neg = holes.pop().unwrap();
        let pos = holes.pop().unwrap();
        let mut new = self.classical_cases(g, &stx.arg(a), h, pos, neg)?;
        for (tag, branch) in cases {
            let Some(i) = new.iter().position(|&x| self.m.mdecl(x).user_name == tag) else {
                return err("Case tag not found");
            };
            let mut gs: Goals = vec![new.remove(i)];
            self.eval_tactic(&branch, &mut gs)?;
            self.prune(&mut gs);
            if !gs.is_empty() {
                return self.throw_msg(crate::md!["unsolved goals\n", crate::meta::msg_data::MsgData::goals(&gs)]);
            }
        }
        goals.splice(0..1, new);
        Ok(())
    }

    /// `?tag` with the macro scope `scope`, as a quotation in a macro expansion makes it.
    fn scoped_hole(&mut self, tag: &str, scope: u64) -> Syntax {
        let base = self.m.n(tag);
        let name = self.add_scope(base, scope);
        self.stx("(Lean.Parser.Term.syntheticHole \"?\" $x)", &[("x", One(Syntax::ident(name)))])
    }

    /// `open Classical in refine if h : c then pos else neg`, as `by_cases` (at `?pos` and `?neg`) and the tactic `if`
    /// expand: the goals `refine` leaves.
    fn classical_cases(&mut self, g: u32, c: &Syntax, h: Syntax, pos: Syntax, neg: Syntax) -> R<Goals> {
        // The macros' `Classical`, as their quotation makes it: hygienic and preresolved to the root namespace, so a
        // namespace `Classical` inside the current one does not take its place.
        let n = self.m.n("Classical");
        let scope = self.fresh_macro_scope();
        let scoped = self.add_scope(n, scope);
        let id = Syntax::of_node(crate::syntax::Node::Ident(scoped, vec![crate::syntax::Pre::Namespace(n)]));
        let classical = Syntax::node(self.k.open_simple, vec![Syntax::node(self.k.null, vec![id])]);
        let term = self.ds_dep_if(h, c.clone(), pos, neg);
        self.with_open(&classical, |me| {
            let mut new = vec![g];
            me.tac_refine(&term, &mut new)?;
            Ok(new)
        })
    }

    /// Lean's `MVarId.byCasesDec` at the `dite` universe `u`.
    pub(super) fn by_cases_dec(&mut self, g: u32, p: Expr, inst: Expr, u: crate::level::Level, name: Name, tags: (Name, Name)) -> R<(u32, u32)> {
        let target = self.goal_type(g);
        let lctx = self.m.lctx();
        let branch = |me: &mut Self, ty: Expr, tag: Name| -> R<(Expr, u32)> {
            let h = me.m.push_local(name, ty, None, BI::Default, false);
            let m = me.m.new_mvar_named(target, MKind::SyntheticOpaque, tag);
            let l = me.m.mk_lambda(&[h], m)?;
            me.m.set_lctx(lctx);
            Ok((l, me.mvar_id(m)))
        };
        let (pos, gp) = branch(self, p, tags.0)?;
        let notp = self.mk_const_app("Not", &[], &[p]);
        let (neg, gn) = branch(self, notp, tags.1)?;
        let v = self.mk_const_app("dite", &[u], &[target, p, inst, pos, neg]);
        self.m.assign(g, v);
        Ok((gp, gn))
    }

    /// Lean's `evalDecideCore`.
    pub(super) fn tac_decide(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let native = stx.kind() == self.k.tactic_native_decide;
        let tactic = if native { "native_decide" } else { "decide" };
        let mut config = self.decide_config(&stx.arg(1), goals, native)?;
        config.native |= native;
        if config.revert {
            let g = self.main_goal_pub(goals)?;
            let g = self.mvar_cleanup(g)?;
            let locals = self.m.ctx_fvars(self.m.mdecl(g).lctx);
            goals[0] = self.revert_clearing_aux(g, &locals, false)?.1;
        }
        self.decide_core(tactic, config, goals)
    }

    fn decide_core(&mut self, tactic: &str, config: DecideConfig, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        let p = self.goal_type(g);
        if config.kernel && config.native {
            return self.throw_msg(format!("Tactic `{tactic}` failed: Cannot simultaneously set both `+kernel` and `+native`").into());
        }
        let p = if self.m.st_ref().has_fvar(p) { self.zeta_reduce(p) } else { p };
        if self.m.st_ref().ex.has_any_mvar(p) {
            return self.throw_msg(crate::md![
                "Expected type must not contain metavariables", MsgData::indent_expr(p),
            ]);
        }
        if self.m.st_ref().has_fvar(p) {
            return self.throw_msg(crate::md![
                "Expected type must not contain free variables", MsgData::indent_expr(p),
                MsgData::Hint("Use the `+revert` option to automatically clean up and revert free variables".into()),
            ]);
        }
        let mark = self.m.num_mvars() as u32;
        let dec = self.mk_const_app("Decidable", &[], &[p]);
        let Some(inst) = self.m.synth_instance(dec)? else {
            return Err(self.inst_error(crate::meta::InstanceFailure::Missing, vec![dec], None));
        };
        let d = self.mk_const_app("Decidable.decide", &[], &[p, inst]);
        let value = if config.native {
            let name = self.m.n(tactic);
            let proof = self.native_decide_proof(name, p, d)?;
            self.mk_const_app("of_decide_eq_true", &[], &[p, inst, proof])
        } else {
            self.build_decide_tactic_proof(g, config.kernel, p, inst, d)?
        };
        let unassigned = self.fresh_term_mvars(value, mark);
        self.log_unassigned_and_abort(&unassigned)?;
        if !self.m.checked_assign(g, value)? {
            return self.throw_tactic_ex(tactic, g, crate::md![
                "attempting to close the goal using", MsgData::indent_expr(value),
                "\nthis is often due to an occurs-check failure",
            ]);
        }
        goals.remove(0);
        Ok(())
    }

    fn build_decide_tactic_proof(&mut self, g: u32, kernel: bool, p: Expr, inst: Expr, d: Expr) -> R<Expr> {
        let tru = self.mk_const_app("Bool.true", &[], &[]);
        if !kernel {
            let t = if self.m.transparency() == T::All { T::All } else { T::Default };
            let r = self.m.with_transparency(t, |m| m.whnf(d))?;
            if self.m.take_rec_depth_exceeded() {
                return Err(crate::meta::Runtime::limit(
                    crate::meta::RuntimeLimit::RecDepth,
                    crate::meta::MAX_REC_DEPTH_MESSAGE,
                ).raise());
            }
            if r != tru {
                // `doElab`'s lazily diagnosed failure.
                let goal = self.m.st().mvar(g);
                let msg = crate::meta::Msg::Throw { lean: crate::meta::LeanThrow::DecideFailed, args: vec![goal] };
                return Err(crate::meta::Ex::error(self.structured_message("decide: the proposition did not reduce to true".into(), msg)));
            }
        }
        let one = self.m.st().lv.one();
        let boolc = self.mk_const_app("Bool", &[], &[]);
        let eq = self.mk_const_app("Eq", &[one], &[boolc, d, tru]);
        let refl = self.mk_const_app("Eq.refl", &[one], &[boolc, tru]);
        let hint = self.mk_const_app("id", &[crate::level::LevelStore::ZERO], &[eq, refl]);
        let mut v = self.mk_const_app("of_decide_eq_true", &[], &[p, inst, hint]);
        if kernel {
            // `doKernel`: the proof as an auxiliary lemma (`mkAuxLemma`, cached by its statement), over the
            // universe parameters of `p` in the ambient order.
            let mut ps = Vec::new();
            self.collect_lparams_pub(p, &mut ps);
            let lps: Vec<Name> = self.level_names.iter().copied().filter(|n| ps.contains(n)).collect();
            let saved = self.save_env();
            let made = self.module_aux_lemmas.len();
            let n = self.mk_aux_lemma_kind(lps.clone(), p, v, "_proof", true, false, false)?;
            // `mkAuxLemma` under `Elab.async := false`: the kernel's verdict on a new lemma is the tactic's.
            // Check the actual queued `AuxDecl` (never `m.find`, which may return an exported axiom or provisional
            // overlay). For a closed, safe, standalone theorem, keep the checked lemma in an owned pending tentative
            // layer so identical publication consumes it without re-checking.
            if self.module_aux_lemmas.len() > made {
                let a = self.aux_decls.last().filter(|a| a.name == n)
                    .expect("new aux lemma must be queued at the end of aux_decls")
                    .clone();
                let (ty, value) = (
                    crate::env::strip_unexported_mdata(self.m.st(), a.ty),
                    crate::env::strip_unexported_mdata(self.m.st(), a.value),
                );
                let c = crate::env::Const {
                    name: a.name,
                    lparams: a.lparams.clone(),
                    ty,
                    kind: a.const_kind(value),
                    unsafe_: a.unsafe_,
                };
                match self.native_decl_open_refusal(&c) {
                    Ok(Some(ex)) => {
                        self.restore_env(&saved);
                        return self.decide_kernel_failure(g, d, ex, None);
                    }
                    Err(e) => {
                        self.restore_env(&saved);
                        return Err(e);
                    }
                    Ok(None) => {}
                }
                let verdict = if !a.unsafe_
                    && a.kind == super::decl::AuxKind::Thm
                    && a.kernel_replacement.is_none()
                {
                    self.m.check_pending_decide(&c)
                } else {
                    let verdict = self.m.check_declarations(&[&c]);
                    self.m.retract_declarations(&[n])?;
                    verdict
                };
                if let Err(e) = verdict {
                    let report = self.m.take_kernel_report();
                    self.restore_env(&saved);
                    return self.decide_kernel_failure(g, d, e, report.as_ref());
                }
            }
            let us: Vec<crate::level::Level> = lps.iter().map(|&l| self.m.st().lv.param(l)).collect();
            v = self.m.st().cnst(n, &us);
        }
        Ok(v)
    }

    /// `doKernel`'s error when the kernel refuses the lemma: the kernel's exception when the elaborator reduces the
    /// instance to `true`, else `decide`'s diagnosis of the reduction.
    fn decide_kernel_failure<A>(
        &mut self, g: u32, d: Expr, ex: crate::meta::Ex, report: Option<&crate::kernel::report::Report>,
    ) -> R<A> {
        use crate::meta::Ex;

        let tru = self.mk_const_app("Bool.true", &[], &[]);
        let t = if self.m.transparency() == T::All { T::All } else { T::Default };
        // `tryCatchRuntimeEx … fun _ => return ex.toMessageData`: a diagnosis that fails, a runtime limit included,
        // gives the kernel's message; an interrupt goes on.
        let reduced = match self.m.with_transparency(t, |m| m.whnf(d)) {
            Ok(r) => Some(r),
            Err(e) => {
                e.catch_runtime()?;
                None
            }
        };
        if matches!(reduced, Some(r) if r != tru) {
            let goal = self.m.st().mvar(g);
            let msg = crate::meta::Msg::Throw { lean: crate::meta::LeanThrow::DecideFailed, args: vec![goal] };
            return Err(Ex::error(self.structured_message("decide: the proposition did not reduce to true".into(), msg)));
        }
        let kernel = match report {
            Some(report) => self.kernel_refusal_exception(report)?,
            None => ex,
        };
        if reduced.is_none() || !kernel.is_error() {
            return Err(kernel);
        }
        let Ok(kernel) = kernel.into_error() else { unreachable!("an error") };
        let decidable = self.m.n("Decidable");
        self.throw_msg(crate::md![
            "Tactic `decide` failed. The elaborator is able to reduce the `", MsgData::ConstName(decidable),
            "` instance, but the kernel fails with:\n", MsgData::indent_d(MsgData::Captured(kernel.clone())),
        ])
    }

    /// `generalize (h :)? e = x, … (at loc)?` (Lean's `evalGeneralize` and `generalizeHyp`): the
    /// hypotheses of `loc` that mention one of the terms are reverted, generalized with the target,
    /// and introduced again.
    pub(super) fn tac_generalize(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        self.goal_type(g);
        let hyps = match self.expand_location(&stx.arg(2)) {
            super::location::Location::Targets(hs, _) => hs.iter().map(|h| self.location_fvar(h)).collect::<R<Vec<_>>>()?,
            super::location::Location::Wildcard => self.local_hyps(),
        };
        let mut args = Vec::new();
        for (i, a) in stx.arg(1).args().iter().enumerate() {
            if i % 2 == 1 {
                continue;
            }
            let h = if a.arg(0).nargs() > 0 { a.arg(0).arg(0).ident_name() } else { None };
            let e = self.with_synthesize(|el| el.elab_term(&a.arg(1), None, true, true))?;
            args.push((e, a.arg(3).ident_name(), h));
        }
        let mut revert = Vec::new();
        for x in hyps {
            let t = self.m.fdecl(x).ty;
            let t = self.m.instantiate_mvars(t);
            let mut found = false;
            for &(e, _, _) in &args {
                let e = self.m.instantiate_mvars(e);
                // `generalizeHyp`: a hypothesis is reverted when its type has an occurrence at the generalization's
                // transparency, `instances`.
                let a = self.m.with_transparency(T::Instances, |m| m.kabstract(t, e, &Occurrences::All))?;
                found |= self.m.st_ref().ex.lbr(a) > 0;
            }
            if found {
                revert.push(x);
            }
        }
        if revert.is_empty() {
            let (_, g2) = self.generalize(g, &args)?;
            goals[0] = g2;
            return Ok(());
        }
        // The reverted variables' names in the goal's context.
        let lctx0 = self.m.mdecl(g).lctx;
        let (reverted, g1) = self.revert(g, &revert, true)?;
        let (_, g2) = self.generalize(g1, &args)?;
        let names: Vec<Name> = reverted.iter().map(|&x| self.m.local_name(lctx0, x)).collect();
        let (reintroduced, g3) = self.intro_n(g2, reverted.len(), &names, false, true)?;
        let g3_lctx = self.m.mdecl(g3).lctx;
        for (&base, &id) in reverted.iter().zip(&reintroduced) {
            let user_name = self.m.local_name(g3_lctx, id);
            self.push_info_leaf(super::info_tree::Info::FVarAlias { user_name, id, base });
        }
        goals[0] = g3;
        Ok(())
    }

    /// `classical tacs` (Lean's `Elab.Tactic.classical`): `tacs` with `Classical.propDecidable` a
    /// local instance at priority 10.
    pub(super) fn tac_classical(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        self.with_classical(|me| me.eval_tactic(&stx.arg(1), goals))
    }

    /// `f` with `Classical.propDecidable` a local instance at priority 10.
    pub(super) fn with_classical<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let saved = self.scope.instance_scope.clone();
        let instance = self.m.n("Classical.propDecidable");
        // The tactic's own, gone when it ends.
        self.scope.instance_event(self.m.info(), crate::info::InstanceScopeAction::Local(instance, 10.into()), crate::record::MODULE_LAYER);
        self.scope.sync(&mut self.m);
        let r = f(self);
        self.scope.instance_scope = saved;
        self.scope.sync(&mut self.m);
        r
    }

    /// `trivial`: the first of its `macro_rules` expansions that succeeds, the latest first:
    /// `apply And.intro <;> trivial`, `apply True.intro`, `decide`, `contradiction`, `rfl`,
    /// `assumption`.
    pub(super) fn tac_trivial(&mut self, goals: &mut Goals) -> R<()> {
        let and_intro = self.m.n("And.intro");
        let Err(and) = self.backtracking(goals, |me, gs| {
            let g = me.main_goal_pub(gs)?;
            let mut inner = vec![g];
            me.apply_const_pub(and_intro, &mut inner)?;
            let mut out = Vec::new();
            for h in inner {
                let mut one = vec![h];
                me.tac_trivial(&mut one)?;
                out.extend(one);
            }
            gs.splice(0..1, out);
            Ok(())
        })? else {
            return Ok(());
        };
        let true_intro = self.m.n("True.intro");
        let alts: [fn(&mut Self, &mut Goals) -> R<()>; 4] = [
            |me, gs| me.decide_core("decide", DecideConfig::default(), gs),
            |me, gs| me.tac_contradiction(gs),
            |me, gs| me.tac_rfl(gs),
            |me, gs| me.tac_assumption_pub(gs),
        ];
        if self.backtracking(goals, |me, gs| me.apply_const_pub(true_intro, gs))?.is_ok() {
            return Ok(());
        }
        for alt in alts {
            if self.backtracking(goals, alt)?.is_ok() {
                return Ok(());
            }
        }
        Err(and.raise())
    }

    /// `contradiction` (Lean's `MVarId.contradictionCore` with the default configuration): a proof
    /// of `False` nested in the target as `False.elim`, or a hypothesis that refutes itself: `¬p`
    /// with `p` among the hypotheses, `a ≠ a`, an equation between different constructors, a
    /// closed proposition that `decide` evaluates to `false`, or a type that `cases` eliminates
    /// without alternatives.
    pub(super) fn tac_contradiction(&mut self, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        if !self.contradiction_core(g)? {
            return err("contradiction: failed");
        }
        goals.remove(0);
        Ok(())
    }

    /// Lean's `MVarId.contradictionCore` with the default configuration: whether `g` was closed.
    pub(super) fn contradiction_core(&mut self, g: u32) -> R<bool> {
        self.contradiction_with_gen_diseq(g, false)
    }

    pub(super) fn contradiction_with_gen_diseq(&mut self, g: u32, gen_diseq: bool) -> R<bool> {
        let target = self.goal_type(g);
        let u = self.m.get_level(target)?;
        if let Some(p) = self.nested_false_elim(target) {
            let v = self.mk_const_app("False.elim", &[u], &[target, p]);
            self.m.assign(g, v);
            return Ok(true);
        }
        // Implementation details (a recursive declaration's own local among them) take no part.
        let xs: Vec<u32> = self.m.ctx_fvars(self.m.lctx()).into_iter().filter(|&x| !self.m.fdecl(x).is_implementation_detail()).collect();
        for &x in &xs {
            let t = self.m.fdecl(x).ty;
            let t = self.m.instantiate_mvars(t);
            let h = self.m.st().fvar(x);
            // `(h : ¬p) (h' : p)`.
            if let Some(p) = self.match_not(t)?
                && let Some(hy) = self.local_of_type(p)?
            {
                let f = self.m.st().app(h, hy);
                let v = self.mk_const_app("False.elim", &[u], &[target, f]);
                self.m.assign(g, v);
                return Ok(true);
            }
            // `(h : Nat.hasNotBit mask i)` with that bit set.
            if let Some(prf) = self.refutable_has_not_bit(t)? {
                let p = self.m.infer(prf)?;
                let v = self.mk_const_app("absurd", &[u], &[p, target, prf, h]);
                self.m.assign(g, v);
                return Ok(true);
            }
            let tw = self.m.whnf_r(t)?;
            let (f, args) = self.m.st_ref().app_args(tw);
            let head = self.m.st_ref().const_name(f).map(|c| self.m.st_ref().names.display(c));
            // `(h : x ≠ x)`.
            if let Some((_, lhs, rhs)) = self.match_ne(t)? {
                let s = self.m.save();
                if self.m.is_def_eq(lhs, rhs)? {
                    let refl = self.mk_eq_refl(lhs)?;
                    let eq = self.mk_eq(lhs, lhs)?;
                    let v = self.mk_const_app("absurd", &[u], &[eq, target, refl, h]);
                    self.m.assign(g, v);
                    return Ok(true);
                }
                self.m.restore(s);
            }
            let is_eq = head.as_deref() == Some("Eq") && args.len() == 3;
            // `(h : ctor₁ … = ctor₂ …)`.
            if is_eq && self.different_ctors(args[1], args[2])? {
                let v = self.mk_no_confusion(target, h)?;
                self.m.assign(g, v);
                return Ok(true);
            }
            // `(h : p)` with `decide p` evaluating to `false`.
            if !self.m.st_ref().has_fvar(t) && !self.m.st_ref().has_mvar(t) && self.m.is_prop(t)? {
                let dec = self.mk_const_app("Decidable", &[], &[t]);
                if let Ok(Some(inst)) = self.m.synth_instance(dec) {
                    let d = self.mk_const_app("Decidable.decide", &[], &[t, inst]);
                    let fls = self.mk_const_app("Bool.false", &[], &[]);
                    let r = self.m.with_transparency(T::Default, |m| m.whnf(d))?;
                    if r == fls {
                        let one = self.m.st().lv.one();
                        let boolc = self.mk_const_app("Bool", &[], &[]);
                        let refl = self.mk_const_app("Eq.refl", &[one], &[boolc, d]);
                        let hn = self.mk_const_app("of_decide_eq_false", &[], &[t, inst, refl]);
                        let v = self.mk_const_app("absurd", &[u], &[t, target, h, hn]);
                        self.m.assign(g, v);
                        return Ok(true);
                    }
                }
            }
            // `(h : HEq (ctor₁ …) (ctor₂ …))` over one type.
            let is_heq = head.as_deref() == Some("HEq") && args.len() == 4;
            if is_heq && self.different_ctors(args[1], args[3])? {
                let s = self.m.save();
                if self.m.is_def_eq(args[0], args[2])? {
                    let u = self.m.get_level(args[0])?;
                    let eq = self.mk_const_app("eq_of_heq", &[u], &[args[0], args[1], args[3], h]);
                    let v = self.mk_no_confusion(target, eq)?;
                    self.m.assign(g, v);
                    return Ok(true);
                }
                self.m.restore(s);
            }
            if gen_diseq && self.is_eqn_thm_hypothesis(t)?
                && let Some(proof) = self.with_new_mctx_depth(|me| me.process_gen_diseq(h, t))?
            {
                let v = self.mk_const_app("False.elim", &[u], &[target, proof]);
                self.m.assign(g, v);
                return Ok(true);
            }
            // `(h : T)` for an inductive `T` without constructors or with indices.
            if !is_eq && !is_heq && self.elim_empty_candidate(t)? {
                let s = self.save_elab();
                let g2 = self.exfalso_goal(g)?;
                let mut fuel = 16;
                if self.elim_empty_inductive(g2, x, &mut fuel)? {
                    return Ok(true);
                }
                self.restore_elab(&s);
                self.goal_type(g);
            }
        }
        Ok(false)
    }

    /// Instantiate a generalized disequality, using reflexivity only for equalities without forward dependencies.
    fn process_gen_diseq(&mut self, h: Expr, ty: Expr) -> R<Option<Expr>> {
        let (args, _) = self.forall_meta_telescope(ty);
        let mut ty = ty;
        for &arg in &args {
            let E::Pi(_, _, _, body) = self.m.st_ref().get(ty) else { unreachable!() };
            if !self.m.st_ref().has_loose_bvar(body, 0) {
                let domain = self.m.infer(arg)?;
                let refl = if let Some((_, lhs, _)) = self.match_eq(domain)? {
                    self.mk_eq_refl(lhs)?
                } else if let Some((_, lhs, _, _)) = self.match_heq(domain)? {
                    self.mk_heq_refl(lhs)?
                } else {
                    ty = body;
                    continue;
                };
                if !self.m.is_def_eq(arg, refl)? { return Ok(None); }
            }
            ty = body;
        }
        let proof = self.m.st().apps(h, &args);
        let proof = self.m.instantiate_mvars(proof);
        Ok((!self.m.has_assignable_mvar(proof)).then_some(proof))
    }

    /// Lean's `ElimEmptyInductive.elim`: `cases` on `x` leaves only goals with a field that is itself eliminated.
    fn elim_empty_inductive(&mut self, g: u32, x: u32, fuel: &mut usize) -> R<bool> {
        if *fuel == 0 {
            return Ok(false);
        }
        *fuel -= 1;
        let s = self.save_elab();
        let subgoals = match self.meta_cases(g, x, &[], false, None) {
            Ok(gs) => gs,
            Err(ex) if ex.is_runtime() => return Err(ex),
            Err(_) => {
                self.restore_elab(&s);
                return Ok(false);
            }
        };
        for sg in subgoals {
            self.goal_type(sg.g);
            let mut found = false;
            for &f in &sg.fields {
                let f = self.fsub_apply(&sg.subst, f);
                if let E::FVar(y) = self.m.st_ref().get(f) {
                    let yt = self.m.fdecl(y).ty;
                    if self.elim_empty_candidate(yt)? && self.elim_empty_inductive(sg.g, y, fuel)? {
                        found = true;
                        break;
                    }
                }
            }
            if !found {
                self.restore_elab(&s);
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Lean's `refutableHasNotBit?`: a proof that the bit `Nat.hasNotBit mask i` denies is set, for a closed `i`.
    fn refutable_has_not_bit(&mut self, t: Expr) -> R<Option<Expr>> {
        let (f, args) = self.m.st_ref().app_args(t);
        let hnb = self.m.n("Nat.hasNotBit");
        if self.m.st_ref().const_name(f) != Some(hnb) || args.len() != 2 {
            return Ok(None);
        }
        let (mask, bit) = (args[0], args[1]);
        let bit = self.m.whnf(bit)?;
        if self.m.st_ref().has_fvar(bit) {
            return Ok(None);
        }
        let t2 = self.mk_const_app("Nat.hasNotBit", &[], &[mask, bit]);
        let Some(ne) = self.m.unfold_definition(t2)? else { return Ok(None) };
        let ne = self.m.st().head_beta(ne);
        let (_, nargs) = self.m.st_ref().app_args(ne);
        if nargs.len() != 3 {
            return Ok(None);
        }
        let (lhs, rhs) = (nargs[1], nargs[2]);
        if !self.m.is_def_eq(lhs, rhs)? {
            return Ok(None);
        }
        let one = self.m.st().lv.one();
        let b = self.mk_const_app("Bool", &[], &[]);
        let tt = self.mk_const_app("Bool.true", &[], &[]);
        let rfl = self.mk_const_app("Eq.refl", &[one], &[b, tt]);
        Ok(Some(self.mk_const_app("Nat.eq_of_beq_eq_true", &[], &[lhs, rhs, rfl])))
    }

    /// Lean's `nestedFalseElim`: the proof `p` of some `False.elim p` in `e` without loose bound
    /// variables.
    fn nested_false_elim(&mut self, e: Expr) -> Option<Expr> {
        let fe = self.m.n("False.elim");
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            let (f, args) = self.m.st_ref().app_args(e);
            if self.m.st_ref().const_name(f) == Some(fe) && args.len() == 2 && self.m.st_ref().ex.lbr(args[1]) == 0 {
                return Some(args[1]);
            }
            match self.m.st_ref().get(e) {
                E::App(f, a) => stack.extend([f, a]),
                E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => stack.extend([d, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
        None
    }

    /// Lean's `matchNot?`: `p` of `¬p` or `p → False`.
    pub(super) fn match_not(&mut self, t: Expr) -> R<Option<Expr>> {
        // `matchHelper?`: the term itself, else its weak head normal form.
        if let Some(p) = self.not_or_arrow_false(t)? {
            return Ok(Some(p));
        }
        let w = self.m.whnf(t)?;
        self.not_or_arrow_false(w)
    }

    /// `matchNot?`'s test: `Not p`, or `p → b` with `b` `False` (`matchFalse`, itself or in weak head normal form).
    fn not_or_arrow_false(&mut self, t: Expr) -> R<Option<Expr>> {
        let (f, args) = self.m.st_ref().app_args(t);
        if self.m.st_ref().const_name(f) == Some(self.m.n("Not")) && args.len() == 1 {
            return Ok(Some(args[0]));
        }
        if let E::Pi(_, _, d, b) = self.m.st_ref().get(t)
            && self.m.st_ref().ex.lbr(b) == 0
        {
            let false_ = self.m.n("False");
            if self.m.st_ref().const_name(b) == Some(false_) {
                return Ok(Some(d));
            }
            let bw = self.m.whnf(b)?;
            if self.m.st_ref().const_name(bw) == Some(false_) {
                return Ok(Some(d));
            }
        }
        Ok(None)
    }

    /// Lean's `matchNe?`: `a ≠ b` or `¬ a = b`, as `(α, a, b)`, of `t` or its weak head normal form.
    fn match_ne(&mut self, t: Expr) -> R<Option<(Expr, Expr, Expr)>> {
        let w = self.m.whnf(t)?;
        for e in [t, w] {
            let (f, args) = self.m.st_ref().app_args(e);
            if self.m.st_ref().const_name(f) == Some(self.m.n("Ne")) && args.len() == 3 {
                return Ok(Some((args[0], args[1], args[2])));
            }
            if let Some(p) = self.match_not(e)?
                && let Some(r) = self.match_eq(p)?
            {
                return Ok(Some(r));
            }
        }
        Ok(None)
    }

    /// Whether `a` and `b` are applications of different constructors.
    fn different_ctors(&mut self, a: Expr, b: Expr) -> R<bool> {
        let (Some(ca), Some(cb)) = (self.ctor_app_pub(a)?, self.ctor_app_pub(b)?) else { return Ok(false) };
        Ok(ca != cb)
    }

    /// Lean's `isElimEmptyInductiveCandidate`: an inductive type without constructors, or with
    /// indices.
    fn elim_empty_candidate(&mut self, t: Expr) -> R<bool> {
        let t = self.m.with_transparency(T::Default, |m| m.whnf(t))?;
        let f = self.m.st_ref().app_fn(t);
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(false) };
        Ok(matches!(self.m.const_kind(c), Some(crate::env::Kind::Induct { ctors, nindices, .. }) if ctors.is_empty() || *nindices > 0))
    }

    /// `funext x y …`: `apply funext; intro x` per term; without terms, `repeat (apply funext; intro)`.
    pub(super) fn tac_funext(&mut self, names: &Syntax, goals: &mut Goals) -> R<()> {
        let funext = self.m.n("funext");
        if names.nargs() == 0 {
            while self
                .backtracking(goals, |me, goals| {
                    me.apply_const_pub(funext, goals)?;
                    let g = me.main_goal_pub(goals)?;
                    goals[0] = me.intro1(g, None)?;
                    Ok(())
                })?
                .is_ok()
            {}
            return Ok(());
        }
        // `apply funext; intro $x:term` for each, a pattern matched as `intro` matches it.
        for x in names.args() {
            self.apply_const_pub(funext, goals)?;
            let intro = self.ds_tac_intro(x.clone());
            self.tac_intro(&intro, goals)?;
        }
        Ok(())
    }

    /// `left`/`right` (`MVarId.nthConstructor`): the first/second constructor of the two-constructor inductive type
    /// the target reduces to (`getType'`), applied at the target's universe levels.
    pub(super) fn tac_left_right(&mut self, right: bool, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        let t = self.goal_type(g);
        let t = self.m.instantiate_mvars(t);
        let t = self.m.whnf(t)?;
        let tactic = if right { "right" } else { "left" };
        let f = self.m.st_ref().app_fn(t);
        let E::Const(c, us) = self.m.st_ref().get(f) else {
            return self.throw_tactic_ex(tactic, g, "target is not an inductive datatype".into());
        };
        let Some(crate::env::Kind::Induct { ctors, .. }) = self.m.const_kind(c) else {
            return self.throw_tactic_ex(tactic, g, "target is not an inductive datatype".into());
        };
        let [left_ctor, right_ctor] = ctors.as_slice() else {
            return self.throw_tactic_ex(tactic, g, format!("{tactic} tactic works for inductive types with exactly 2 constructors").into());
        };
        let ctor = if right { *right_ctor } else { *left_ctor };
        let ctor = self.m.st().cnst_l(ctor, us);
        let new = self.apply_core(g, ctor)?;
        goals.splice(0..1, new);
        Ok(())
    }
}
