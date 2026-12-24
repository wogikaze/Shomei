//! Tactics of Mathlib and Batteries that split goals or put them together from others: `fin_cases`, `split_ifs`,
//! `ext1`, `congr … with`, `fail_if_no_progress`, `trans` and `choose`.
use super::Elab;
use super::Postpone;
use super::lean_meta::unsupported;
use super::location::Location;
use super::simp::{SimpCfg, SimpCtx};
use super::stx_tmpl::Bind;
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::level::{Level, LevelStore};
use crate::meta::{MKind, R, Transparency as T, err};
use crate::name::Name;
use crate::syntax::Syntax;
use std::collections::VecDeque;

pub(super) const TRANS_EXT: &str = "Batteries.Tactic.transExt";

/// `ChooseArg`: what a new variable is called, the syntax for it, and the type it is given.
struct ChooseArg {
    stx: Syntax,
    name: Option<Name>,
    ty: Option<Syntax>,
}

/// `ElimStatus`.
#[derive(PartialEq, Eq)]
enum Elim {
    Success,
    Failure,
}

impl<C: Core> Elab<C> {
    /// `evalTactic (tac₁ <;> tac₂)` for the goals `tac₁` has left.
    fn on_each(&mut self, tac: &Syntax, goals: &mut Goals) -> R<()> {
        self.each_goal(goals, &mut |me, goals| me.eval_tactic(tac, goals))
    }

    // `fin_cases`.

    /// `unfoldCases`: the cases of a membership in a list that is written out.
    fn unfold_cases(&mut self, g: u32, h: u32, pre: Name, counter: usize, out: &mut Goals) -> R<()> {
        let cases = self.meta_cases(g, h, &[], false, None)?;
        let [head, tail] = cases.as_slice() else { return Ok(()) };
        let (first, second, h) = (head.g, tail.g, tail.fields.get(2).copied());
        let tag = self.m.st_ref().names.str(pre, &counter.to_string());
        self.m.set_mvar_user_name(first, tag);
        let Some(E::FVar(h)) = h.map(|h| self.m.st_ref().get(h)) else { return err("fin_cases: no membership in the tail") };
        let at = out.len();
        out.push(first);
        // Lean drops the cases there are when one fails: the goal then has no proof.
        if self.caught(|me| me.unfold_cases(second, h, pre, counter + 1, out))?.is_none() {
            out.truncate(at);
        }
        Ok(())
    }

    /// `finCasesAt`.
    fn fin_cases_at(&mut self, g: u32, x: u32) -> R<Goals> {
        self.enter_goal(g);
        let ty = self.m.fdecl(x).ty;
        let ty = self.m.instantiate_mvars(ty);
        let (f, args) = self.m.st_ref().app_args(ty);
        let head = |me: &Self, f: Expr| me.m.st_ref().const_name(f).map(|c| me.m.st_ref().names.display(c).to_string()).unwrap_or_default();
        if head(self, f) == "Membership.mem" && args.len() == 5 {
            let (f, args) = self.m.st_ref().app_args(args[1]);
            if args.len() != 1 || !matches!(head(self, f).as_str(), "List" | "Multiset" | "Finset") {
                return err("Hypothesis must be of type `x ∈ (A : List α)`, `x ∈ (A : Finset α)`, or `x ∈ (A : Multiset α)`");
            }
            let tag = self.m.mdecl(g).user_name;
            let mut out = Vec::new();
            self.unfold_cases(g, x, tag, 0, &mut out)?;
            return Ok(out);
        }
        let class = self.mk_app_m("Fintype", &[ty])?;
        let Some(inst) = self.m.synth_instance(class)? else { return err("failed to synthesize a `Fintype` instance") };
        let h = self.m.st().fvar(x);
        let (elems, complete) = (self.m.n("Fintype.elems"), self.m.n("Fintype.complete"));
        let elems = self.mk_app_opt_m(elems, &[Some(ty), Some(inst)])?;
        let mem = self.mk_app_m("Membership.mem", &[elems, h])?;
        let proof = self.mk_app_opt_m(complete, &[Some(ty), Some(inst), Some(h)])?;
        let this = self.m.n("this");
        let g = self.assert_hyp(g, this, mem, proof)?;
        let (xs, g) = self.intro_n(g, 1, &[], false, true)?;
        self.fin_cases_at(g, xs[0])
    }

    pub(super) fn tac_fin_cases(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let hyps: Vec<Syntax> = stx.arg(1).args().iter().step_by(2).cloned().collect();
        if stx.arg(2).nargs() > 0 || hyps.is_empty() || !hyps.iter().all(Syntax::is_ident) {
            return err("unsupported syntax");
        }
        let g = self.main_goal(goals)?;
        let mut inner = vec![g];
        for h in &hyps {
            self.each_goal(&mut inner, &mut |me, goals| {
                let g = me.main_goal(goals)?;
                me.enter_goal(g);
                let x = me.location_fvar(h)?;
                *goals = me.fin_cases_at(g, x)?;
                Ok(())
            })?;
        }
        goals.splice(0..1, inner);
        Ok(())
    }

    // `split_ifs`.

    /// `findIfToSplit?`: the condition of the first conditional, or one in that condition.
    fn split_ifs_cond(&mut self, e: Expr) -> Option<Expr> {
        let (ite, dite) = (self.m.k().ite, self.m.k().dite);
        let mut seen = rustc_hash::FxHashSet::default();
        let mut todo = vec![e];
        let st = self.m.st_ref();
        let mut found = None;
        while let Some(e) = todo.pop() {
            if !seen.insert(e) {
                continue;
            }
            let (f, args) = st.app_args(e);
            if args.len() == 5 && st.const_name(f).is_some_and(|c| c == ite || c == dite) && st.ex.lbr(args[1]) == 0 {
                found = Some(args[1]);
                break;
            }
            match st.get(e) {
                E::App(f, a) => todo.extend([a, f]),
                E::Pi(_, _, t, b) | E::Lam(_, _, t, b) => todo.extend([b, t]),
                E::Let(_, t, v, b, _) => todo.extend([b, v, t]),
                E::Proj(_, _, b) | E::MData(_, b) => todo.push(b),
                _ => {}
            }
        }
        let cond = found?;
        Some(self.split_ifs_cond(cond).unwrap_or(cond))
    }

    /// `findIfCondAt`.
    fn split_ifs_find(&mut self, loc: &Location, g: u32) -> R<Option<Expr>> {
        let target = self.enter_goal(g);
        let (hyps, with_target) = match loc {
            Location::Wildcard => (self.m.ctx_fvars(self.m.lctx()), true),
            Location::Targets(hyps, target) => (hyps.iter().map(|h| self.location_fvar(h)).collect::<R<_>>()?, *target),
        };
        if with_target && let Some(cond) = self.split_ifs_cond(target) {
            return Ok(Some(cond));
        }
        for x in hyps {
            let ty = self.m.fdecl(x).ty;
            let ty = self.m.instantiate_mvars(ty);
            if let Some(cond) = self.split_ifs_cond(ty) {
                return Ok(Some(cond));
            }
        }
        Ok(None)
    }

    /// `reduceIfsAt`.
    fn split_ifs_reduce(&mut self, loc: &Syntax, goals: &mut Goals) -> R<()> {
        self.main_goal(goals)?;
        let cfg = SimpCfg { dsimp: false, fail_if_unchanged: false, let_to_have: true, ..SimpCfg::neutral() };
        let mut ctx = SimpCtx::new(Vec::new(), cfg);
        ctx.simproc_only = Some("reduceCtorEq");
        let reduce_ctor_eq = self.m.n("reduceCtorEq");
        ctx.native_phases.insert((reduce_ctor_eq, false));
        ctx.split_disch = Some((Vec::new(), true));
        ctx.split_disch_discharges = true;
        for c in ["ite_eq_left", "ite_eq_right", "dite_eq_left", "dite_eq_right"] {
            let c = self.m.n(c);
            self.add_local_thm_pub(&mut ctx, c)?;
        }
        self.simp_location(&mut ctx, loc, goals)?;
        Ok(())
    }

    /// `valueKnown`.
    fn split_ifs_known(&mut self, cond: Expr) -> bool {
        let not = self.mk_const_app("Not", &[], &[cond]);
        self.local_hyps().into_iter().any(|x| {
            let ty = self.m.fdecl(x).ty;
            let ty = self.m.instantiate_mvars(ty);
            ty == cond || ty == not
        })
    }

    /// `splitIfsCore`.
    fn split_ifs_core(&mut self, loc: &Syntax, names: &mut VecDeque<Syntax>, done: &[Expr], goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let location = self.expand_location(loc);
        let Some(mut cond) = self.split_ifs_find(&location, g)? else {
            return self.throw_tactic_ex("split_ifs", g, "no if-then-else conditions to split".into());
        };
        let not = self.m.n("Not");
        let (f, args) = self.m.st_ref().app_args(cond);
        if args.len() == 1 && self.m.st_ref().const_name(f) == Some(not) {
            cond = args[0];
        }
        if done.contains(&cond) {
            return Ok(());
        }
        let mut done = done.to_vec();
        done.insert(0, cond);
        let mut inner = vec![g];
        if self.split_ifs_known(cond) {
            self.split_ifs_reduce(loc, &mut inner)?;
        } else {
            let h = match names.pop_front() {
                None => {
                    let h = self.m.n("h");
                    let h = self.inaccessible(h);
                    Syntax::ident(h)
                }
                Some(n) if n.arg(0).is_ident() => n.arg(0),
                Some(_) => Syntax::ident(self.m.n("_")),
            };
            let p = self.expr_to_syntax(cond)?;
            let cases = self.stx(r#"(tacticBy_cases_:_ "by_cases" (null $h ":") $p)"#, &[("h", Bind::One(h)), ("p", Bind::One(p))]);
            self.eval_tactic(&cases, &mut inner)?;
            self.each_goal(&mut inner, &mut |me, goals| me.split_ifs_reduce(loc, goals))?;
        }
        self.each_goal(&mut inner, &mut |me, goals| {
            let _ = me.backtracking(goals, |me, goals| me.split_ifs_core(loc, names, &done, goals))?;
            Ok(())
        })?;
        goals.splice(0..1, inner);
        Ok(())
    }

    pub(super) fn tac_split_ifs(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let mut names: VecDeque<Syntax> = if stx.arg(2).nargs() > 0 { stx.arg(2).arg(1).args().iter().cloned().collect() } else { VecDeque::new() };
        self.split_ifs_core(&stx.arg(1), &mut names, &[], goals)?;
        for unused in names {
            let msg = self.msg("unused name".into());
            self.log_at(&unused, super::log::Severity::Warning, msg)?;
        }
        Ok(())
    }

    // `ext1`, `congr … with`.

    /// `ext1 pats*`: `apply_ext_theorem`, then `intros` or `rintro pats*`.
    pub(super) fn tac_ext1(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let pats: Vec<Syntax> = stx.arg(1).args().iter().map(|p| if self.last_kind(p) == "group" { p.arg(p.nargs() - 1) } else { p.clone() }).collect();
        let g = self.main_goal(goals)?;
        let mut inner = self.apply_ext_theorem_at(g)?;
        let intro = if pats.is_empty() {
            self.stx(r#"(Lean.Parser.Tactic.intros "intros" (null))"#, &[])
        } else {
            self.stx(r#"(Lean.Parser.Tactic.rintro "rintro" (null $xs*) (null))"#, &[("xs", Bind::Many(pats))])
        };
        self.on_each(&intro, &mut inner)?;
        goals.splice(0..1, inner);
        Ok(())
    }

    /// `congr n? with pats* (: k)?`: `congr n? <;> ext pats* (: k)?`.
    pub(super) fn tac_congr_with(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        if stx.arg(1).nargs() > 0 {
            return Err(unsupported("a configuration of `congr`"));
        }
        let g = self.main_goal(goals)?;
        let mut inner = vec![g];
        let congr = Syntax::node(self.k.tactic_congr, vec![Syntax::atom("congr"), stx.arg(2)]);
        self.eval_tactic(&congr, &mut inner)?;
        let ext = Syntax::node(self.k.tactic_ext, vec![Syntax::atom("ext"), stx.arg(4), stx.arg(5)]);
        self.on_each(&ext, &mut inner)?;
        goals.splice(0..1, inner);
        Ok(())
    }

    // `fail_if_no_progress`.

    /// `lctxIsDefEq` and the comparison of the targets.
    fn same_goal(&mut self, old: u32, new: u32) -> R<bool> {
        let new_target = self.enter_goal(new);
        let new_xs = self.m.ctx_fvars(self.m.lctx());
        let target = self.enter_goal(old);
        let xs = self.m.ctx_fvars(self.m.lctx());
        if xs.len() != new_xs.len() {
            return Ok(false);
        }
        for (x, y) in xs.into_iter().zip(new_xs) {
            let (a, b) = (self.m.fdecl(x).clone(), self.m.fdecl(y).clone());
            let (v, w) = (a.visible_value(), b.visible_value());
            if v.is_some() != w.is_some() || self.m.st_ref().fvar_root(x) != self.m.st_ref().fvar_root(y) || !self.m.is_def_eq(a.ty, b.ty)? {
                return Ok(false);
            }
            if let (Some(v), Some(w)) = (v, w)
                && !self.m.is_def_eq(v, w)?
            {
                return Ok(false);
            }
        }
        self.m.is_def_eq(new_target, target)
    }

    pub(super) fn tac_fail_if_no_progress(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let mut inner = vec![g];
        self.eval_tactic(&stx.arg(1), &mut inner)?;
        self.prune(&mut inner);
        if let [new] = inner[..] {
            let same = self.caught(|me| me.with_new_mctx_depth(|me| me.at_transparency(T::Reducible, |me| me.same_goal(g, new))))?;
            if same == Some(true) {
                return self.throw_msg(crate::md!["no progress made on\n", crate::meta::msg_data::MsgData::Goal(g)]);
            }
        }
        goals.splice(0..1, inner);
        Ok(())
    }

    // `trans`.

    /// `mkAppM' f xs`.
    pub(super) fn mk_app_m_fn(&mut self, f: Expr, xs: &[Expr]) -> R<Expr> {
        self.with_new_mctx_depth(|me| {
            let ty = me.m.infer(f)?;
            match me.mk_app_m_args(f, ty, xs)? {
                super::app_builder::Outcome::Application(b) => Ok(me.m.st().apps(b.head, &b.args)),
                super::app_builder::Outcome::Mismatch(..) => err("mkAppM': the arguments do not fit"),
            }
        })
    }

    /// Whether `rel x z`, its implicit arguments found again, is `target`.
    fn is_explicit_rel(&mut self, target: Expr, rel: Expr, x: Expr, z: Expr) -> R<bool> {
        Ok(self.caught(|me| {
            let folded = me.mk_app_m_fn(rel, &[x, z])?;
            me.m.is_def_eq(folded, target)
        })? == Some(true))
    }

    /// `getRel` of an application: the relation without the arguments that the sides determine, and the sides.
    fn trans_rel(&mut self, target: Expr) -> R<Option<(Expr, Expr, Expr)>> {
        let E::App(mut f, z) = self.m.st_ref().get(target) else { return Ok(None) };
        while let E::App(rel, x) = self.m.st_ref().get(f) {
            if !self.is_explicit_rel(target, rel, x, z)? {
                f = rel;
                continue;
            }
            let mut rel = rel;
            while let E::App(less, _) = self.m.st_ref().get(rel) {
                if !self.is_explicit_rel(target, less, x, z)? {
                    break;
                }
                rel = less;
            }
            return Ok(Some((rel, x, z)));
        }
        Ok(None)
    }

    /// `elabTermWithHoles t expected tag`.
    fn trans_middle(&mut self, t: Option<&Syntax>, expected: Option<Expr>, g: u32) -> R<Option<(Expr, Goals)>> {
        let Some(t) = t else { return Ok(None) };
        let mark = self.m.num_mvars() as u32;
        let e = match expected {
            Some(ty) => self.elab_term_ensuring(t, ty)?,
            None => self.elab_tactic_term(t, None, Postpone::No)?,
        };
        let tag = self.m.mdecl(g).user_name;
        let new = self.collect_goal_holes(e, mark, tag, tag, false)?;
        Ok(Some((self.m.instantiate_mvars(e), new)))
    }

    /// The step of `trans` with one lemma; `ty` is the type of the middle term when it is known.
    fn trans_by(&mut self, g: u32, lem: Name, rel: Expr, x: Expr, z: Expr, middle: Option<&(Expr, Goals)>, ty: Option<Expr>) -> R<Goals> {
        let lem_ty = match self.m.find(lem) {
            Some(c) => c.ty,
            None => return err("unknown constant"),
        };
        let lctx = self.m.lctx();
        let arity = self.at_transparency(T::Reducible, |me| me.m.forall_telescope_reducing(lem_ty))?.0.len();
        self.m.set_lctx(lctx);
        let y = match middle {
            Some((y, _)) => *y,
            None => {
                let ty = ty.unwrap_or_else(|| self.m.new_type_mvar());
                self.m.new_mvar(ty, MKind::Natural)
            }
        };
        let mut sides = [(x, y), (y, z)];
        // The heterogeneous case makes the second goal first.
        if ty.is_none() {
            sides.reverse();
        }
        let mut made = Vec::new();
        for (a, b) in sides {
            let t = self.mk_app_m_fn(rel, &[a, b])?;
            made.push(self.m.new_mvar(t, MKind::Synthetic));
        }
        if ty.is_none() {
            made.reverse();
        }
        let mut args = vec![None; arity.saturating_sub(2)];
        args.extend(made.iter().copied().map(Some));
        let proof = self.mk_app_opt_m(lem, &args)?;
        self.m.assign(g, proof);
        let mut new: Goals = made.into_iter().map(|m| self.mvar_id(m)).collect();
        match middle {
            Some((_, holes)) => new.extend(holes),
            None => new.push(self.mvar_id(y)),
        }
        Ok(new)
    }

    fn trans_lemmas(&mut self, rel: Expr, more: &[&str]) -> R<Vec<Name>> {
        let table = self.lib_table(TRANS_EXT);
        let found = self.m.dt_get_unify(&table.tree, rel)?;
        let mut out: Vec<Name> = found.into_iter().map(|i| self.m.info().lib_entries[table.entries[i as usize]].name).collect();
        out.extend(more.iter().map(|n| self.m.n(n)));
        Ok(out)
    }

    pub(super) fn tac_trans(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let target = self.enter_goal(g);
        let target = self.cleanup_annotations(target);
        let t = (stx.arg(1).nargs() > 0).then(|| {
            // `(ppSpace colGt term)?`: the space is an empty node of its own.
            let t = stx.arg(1);
            t.arg(t.nargs() - 1)
        });
        let t = t.map(|t| if self.last_kind(&t) == "group" { t.arg(t.nargs() - 1) } else { t });
        if let E::Pi(name, bi, x, z) = self.m.st_ref().get(target) {
            if self.m.st_ref().has_loose_bvar(z, 0) {
                return err("`trans` is not implemented for dependent arrows");
            }
            let ty = self.m.new_type_mvar();
            let middle = self.trans_middle(t.as_ref(), Some(ty), g)?;
            let y = match &middle {
                Some((y, _)) => *y,
                None => self.m.new_mvar(ty, MKind::Natural),
            };
            let (t1, t2) = (self.m.st().pi(name, bi, x, y), self.m.st().pi(name, bi, y, z));
            let (g1, g2) = (self.m.new_mvar(t1, MKind::Synthetic), self.m.new_mvar(t2, MKind::Synthetic));
            let b = self.m.st().bvar(0);
            let b = self.m.st().app(g1, b);
            let b = self.m.st().app(g2, b);
            let proof = self.m.st().lam(name, BI::Default, x, b);
            self.m.assign(g, proof);
            let mut new = vec![self.mvar_id(g1), self.mvar_id(g2)];
            match middle {
                Some((_, holes)) => new.extend(holes),
                None => new.push(self.mvar_id(y)),
            }
            goals.splice(0..1, new);
            self.prune(goals);
            return Ok(());
        }
        let Some((rel, x, z)) = self.trans_rel(target)? else {
            return err("transitivity lemmas only apply to binary relations and non-dependent arrows");
        };
        // The homogeneous case; when only its lemmas fail, Lean's tactic ends without an error, the goal as it was.
        let homogeneous = self.backtracking(goals, |me, goals| {
            let ty = me.m.infer(x)?;
            let middle = me.trans_middle(t.as_ref(), Some(ty), g)?;
            for lem in me.trans_lemmas(rel, &["Trans.simple"])? {
                if let Ok(new) = me.backtracking(goals, |me, _| me.trans_by(g, lem, rel, x, z, middle.as_ref(), Some(ty)))? {
                    goals.splice(0..1, new);
                    break;
                }
            }
            Ok(())
        })?;
        if homogeneous.is_ok() {
            self.prune(goals);
            return Ok(());
        }
        let middle = self.trans_middle(t.as_ref(), None, g)?;
        for lem in self.trans_lemmas(rel, &["HEq.trans", "Trans.trans"])? {
            if let Ok(new) = self.backtracking(goals, |me, _| me.trans_by(g, lem, rel, x, z, middle.as_ref(), None))? {
                goals.splice(0..1, new);
                self.prune(goals);
                return Ok(());
            }
        }
        err("no applicable transitivity lemma found")
    }

    // `choose`.

    fn choose_arg(&self, stx: &Syntax) -> R<ChooseArg> {
        let inner = stx.arg(0);
        let of = |id: &Syntax, ty: Option<Syntax>| {
            let x = id.arg(0);
            match x.ident_name() {
                Some(name) if x.is_ident() => ChooseArg { stx: x, name: Some(name), ty },
                _ => ChooseArg { stx: id.clone(), name: None, ty },
            }
        };
        if self.last_kind(&inner) == "binderIdent" {
            return Ok(of(&inner, None));
        }
        // `(` binderIdent (`:` type)? `)`
        let binder = inner.arg(1);
        let rest = binder.arg(1);
        if rest.nargs() == 0 {
            return Ok(ChooseArg { stx: stx.clone(), name: None, ty: None });
        }
        let typed = if rest.arg(0).atom_val() == Some(":") { rest } else { rest.arg(0) };
        if typed.arg(0).atom_val() != Some(":") {
            return err("binder predicates like '< n' are not supported by choose");
        }
        Ok(of(&binder.arg(0), Some(typed.arg(1))))
    }

    /// `mkSometimes`: `val` without the propositions of `xs`, and `spec` about it.
    fn mk_sometimes(&mut self, u: Level, ty: Expr, nonempty: Expr, p: Expr, xs: &[Expr], (mut val, mut spec): (Expr, Expr)) -> R<(Expr, Expr)> {
        for &x in xs.iter().rev() {
            let t = self.m.infer(x)?;
            if self.m.is_prop(t)? {
                let f = self.m.mk_lambda(&[x], val)?;
                val = self.mk_const_app("Function.sometimes", &[LevelStore::ZERO, u], &[t, ty, nonempty, f]);
                spec = self.mk_const_app("Function.sometimes_spec", &[u], &[t, ty, nonempty, p, f, x, spec]);
            }
        }
        Ok((val, spec))
    }

    /// The part of `choose1` that looks for an element of `ty` among the instances and the variables `xs`.
    fn choose_nonempty(&mut self, u: Level, ty: Expr, xs: &[Expr]) -> R<Option<Expr>> {
        let class = self.mk_const_app("Nonempty", &[u], &[ty]);
        let m = self.m.new_mvar(class, MKind::Natural);
        let mut g = self.mvar_id(m);
        let lctx = self.m.lctx();
        for &x in xs {
            if self.m.is_proof(x)? {
                continue;
            }
            let t = self.m.infer(x)?;
            let t = self.m.whnf(t)?;
            let class = self.mk_const_app("Nonempty", &[u], &[t]);
            let proof = self.mk_const_app("Nonempty.intro", &[u], &[t, x]);
            g = self.assert_hyp(g, Name::ANON, class, proof)?;
        }
        let g = self.intros(g)?;
        let target = self.enter_goal(g);
        let inst = self.m.synth_instance(target);
        let found = match inst {
            Ok(Some(inst)) => {
                self.m.assign(g, inst);
                Some(self.m.instantiate_mvars(m))
            }
            Ok(None) => None,
            Err(ex) => return Err(ex),
        };
        self.m.set_lctx(lctx);
        Ok(found)
    }

    /// `choose1`: the first variable of what `h` gives, the new goal, and whether a dependency was eliminated.
    fn choose_one(&mut self, g: u32, nondep: bool, h: Option<Expr>, name: Option<Name>) -> R<(Elim, Expr, u32)> {
        let (g, h) = match h {
            Some(h) => (g, h),
            None => {
                let (xs, g) = self.intro_n(g, 1, &[], false, true)?;
                (g, self.m.st().fvar(xs[0]))
            }
        };
        self.enter_goal(g);
        let outer = self.m.lctx();
        let h = self.m.instantiate_mvars(h);
        let t = self.m.infer(h)?;
        let (xs, t) = self.m.forall_telescope_reducing(t)?;
        let t = self.at_transparency(T::All, |me| me.m.whnf(t))?;
        let (f, args) = self.m.st_ref().app_args(t);
        let args = args.to_vec();
        let E::Const(c, us) = self.m.st_ref().get(f) else { return err("expected a term of the shape `∀ xs, ∃ a, p xs a` or `∀ xs, p xs ∧ q xs`") };
        let head = self.m.st_ref().names.display(c).to_string();
        let hx = self.m.st().apps(h, &xs);
        let base = |me: &mut Self, base: Option<Name>| {
            let base = base.unwrap_or_else(|| me.m.n("h"));
            me.inaccessible(base)
        };
        let clear = |me: &mut Self, g: u32| match me.m.st_ref().get(h) {
            E::FVar(x) => me.clear(g, x),
            _ => Ok(g),
        };
        match (head.as_str(), args.as_slice()) {
            ("Exists", &[ty, p]) => {
                let u = self.m.st_ref().lv.list_get(us)[0];
                let name = match name {
                    Some(name) => name,
                    None => {
                        let p = self.m.whnf_r(p)?;
                        let binder = match self.m.st_ref().get(p) {
                            E::Lam(n, ..) | E::Pi(n, ..) => Some(n),
                            _ => None,
                        };
                        base(self, binder)
                    }
                };
                let nonempty = if nondep { self.choose_nonempty(u, ty, &xs)? } else { None };
                let status = if nonempty.is_some() { Elim::Success } else { Elim::Failure };
                let mut on = Vec::new();
                for &x in &xs {
                    if nonempty.is_none() || !self.m.is_proof(x)? {
                        on.push(x);
                    }
                }
                let data_ty = self.m.mk_forall(&on, ty)?;
                let mut val = self.mk_const_app("Classical.choose", &[u], &[ty, p, hx]);
                let mut spec = self.mk_const_app("Classical.choose_spec", &[u], &[ty, p, hx]);
                if let Some(nonempty) = nonempty {
                    (val, spec) = self.mk_sometimes(u, ty, nonempty, p, &xs, (val, spec))?;
                }
                let val = self.m.mk_lambda(&on, val)?;
                let spec = self.m.mk_lambda(&xs, spec)?;
                let d = self.m.push_local(Name::ANON, data_ty, None, BI::Default, false);
                let at = self.m.st().apps(d, &on);
                let at = self.m.st().app(p, at);
                let at = self.m.st().head_beta(at);
                let spec_ty = self.m.mk_forall(&xs, at)?;
                self.m.set_lctx(outer);
                let new_d = self.m.push_local(name, data_ty, None, BI::Default, false);
                let E::FVar(d) = self.m.st_ref().get(d) else { unreachable!("a variable") };
                let spec_ty = self.replace_fvar(spec_ty, d, new_d);
                let target = self.m.mdecl(g).ty;
                let new_ty = self.mk_arrow_fresh(spec_ty, target);
                let goal = self.new_goal_of(g, new_ty);
                let f = self.m.mk_lambda(&[new_d], goal)?;
                let proof = self.m.st().apps(f, &[val, spec]);
                self.m.set_lctx(outer);
                self.m.assign(g, proof);
                let g = self.mvar_id(goal);
                let g = clear(self, g)?;
                Ok((status, new_d, g))
            }
            ("And", &[p, q]) => {
                let name = name.unwrap_or_else(|| base(self, None));
                let left = self.mk_const_app("And.left", &[], &[p, q, hx]);
                let right = self.mk_const_app("And.right", &[], &[p, q, hx]);
                let (left, right) = (self.m.mk_lambda(&xs, left)?, self.m.mk_lambda(&xs, right)?);
                let (t1, t2) = (self.m.infer(left)?, self.m.infer(right)?);
                self.m.set_lctx(outer);
                let g = self.assert_hyp(g, Name::ANON, t2, right)?;
                let g = self.assert_hyp(g, name, t1, left)?;
                let (ys, g) = self.intro_n(g, 1, &[], false, true)?;
                let g = clear(self, g)?;
                let y = self.m.st().fvar(ys[0]);
                Ok((Elim::Success, y, g))
            }
            _ => err("expected a term of the shape `∀ xs, ∃ a, p xs a` or `∀ xs, p xs ∧ q xs`"),
        }
    }

    /// The type annotation of a `choose` argument, on the variable `x`.
    fn choose_typed(&mut self, g: u32, x: Expr, arg: &ChooseArg) -> R<u32> {
        self.enter_goal(g);
        self.add_local_var_info(&arg.stx, x);
        let Some(ty) = &arg.ty else { return Ok(g) };
        let actual = self.m.infer(x)?;
        let ty = self.elab_type(ty)?;
        if !self.m.is_def_eq(actual, ty)? {
            return err("type mismatch for an argument of `choose`");
        }
        let E::FVar(x) = self.m.st_ref().get(x) else { return err("not a variable") };
        self.change_local_decl(g, x, ty)
    }

    pub(super) fn tac_choose(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let mut g = self.main_goal(goals)?;
        self.enter_goal(g);
        let nondep = stx.arg(1).nargs() > 0;
        let mut h = match stx.arg(3).nargs() {
            0 => None,
            _ => Some(self.elab_tactic_term(&stx.arg(3).arg(1), None, Postpone::No)?),
        };
        let args: Vec<ChooseArg> = stx.arg(2).args().iter().map(|a| self.choose_arg(a)).collect::<R<_>>()?;
        let Some((last, args)) = args.split_last() else { return err("expect list of variables") };
        let mut status = Elim::Failure;
        g = self.without_err_to_sorry(|me| {
            for arg in args {
                let (one, x, new) = me.choose_one(g, nondep, h.take(), arg.name)?;
                if one == Elim::Success {
                    status = Elim::Success;
                }
                g = me.choose_typed(new, x, arg)?;
            }
            if nondep && status == Elim::Failure {
                return err("choose!: failed to synthesize any nonempty instances");
            }
            let names: Vec<Name> = last.name.into_iter().collect();
            let (xs, new) = me.intro_n(g, 1, &names, false, false)?;
            let x = me.m.st().fvar(xs[0]);
            me.choose_typed(new, x, last)
        })?;
        goals[0] = g;
        Ok(())
    }
}
