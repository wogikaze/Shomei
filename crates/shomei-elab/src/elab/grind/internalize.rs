//! Adding terms to a branch (Lean's `Grind/Internalize.lean`): each subterm that congruence looks at gets a node, the
//! theorems its symbols activate are activated, and the case splits it offers are noted.
#![forbid(unsafe_code)]
use super::{Grind, Head, InjInfo, InjThm, Node, Origin, Prf, SplitArg, SplitInfo, Thm, Todo};
use crate::core::Core;
use crate::elab::Elab;
use crate::expr::{E, Expr};
use crate::meta::whnf::Matcher;
use crate::meta::{R, Transparency as T, catch};
use crate::name::Name;
use std::sync::Arc;

impl<C: Core> Elab<C> {
    /// `isInterpreted`: `True`, `False` or a literal value.
    fn gr_interpreted(&mut self, g: &Grind, e: Expr) -> R<bool> {
        if e == g.sym.shared.true_ || e == g.sym.shared.false_ {
            return Ok(true);
        }
        self.is_match_value(e)
    }

    /// `isConstructorAppCore?`: an application of a constructor to all its arguments, literals not among them.
    pub(super) fn gr_ctor_core(&mut self, e: Expr) -> Option<Name> {
        match self.m.st_ref().get(e) {
            E::Nat(_) | E::BigNat(_) => None,
            _ => self.m.is_constructor_app(e),
        }
    }

    pub(super) fn gr_mk_node_core(&mut self, g: &mut Grind, e: Expr, interpreted: bool, ctor: bool, gen_: u32, fun_cc: bool) {
        let mut n = Node::new(e, gen_, g.g.exprs.len() as u32);
        n.interpreted = interpreted;
        n.ctor = ctor;
        n.fun_cc = fun_cc;
        n.has_lambdas = matches!(self.m.st_ref().get(e), E::Lam(..));
        n.mt = g.g.ematch.gmt;
        g.g.nodes.insert(e, n);
        g.g.exprs.push(e);
    }

    /// `mkENode`.
    pub(super) fn gr_mk_node(&mut self, g: &mut Grind, e: Expr, gen_: u32, fun_cc: bool) -> R<()> {
        if g.g.has(e) {
            return Ok(());
        }
        let ctor = self.gr_ctor_core(e).is_some();
        let interpreted = self.gr_interpreted(g, e)?;
        self.gr_mk_node_core(g, e, interpreted, ctor, gen_, fun_cc);
        Ok(())
    }

    /// `isCongruentCheck`: congruent applications whose functions have one type.
    fn gr_congruent_check(&mut self, g: &mut Grind, a: Expr, b: Expr) -> R<bool> {
        if g.g.n(a).fun_cc {
            let (mut a, mut b) = (a, b);
            loop {
                let (E::App(f, _), E::App(f2, _)) = (self.m.st_ref().get(a), self.m.st_ref().get(b)) else { return Ok(false) };
                if f == f2 || self.gr_same_type(g, f, f2)? {
                    return Ok(true);
                }
                (a, b) = (f, f2);
            }
        }
        let (f, f2) = (self.m.st_ref().app_fn(a), self.m.st_ref().app_fn(b));
        Ok(f == f2 || self.gr_same_type(g, f, f2)?)
    }

    /// `addCongrTable`.
    pub(super) fn gr_add_congr(&mut self, g: &mut Grind, e: Expr) -> R<()> {
        let k = self.gr_key(g, e);
        let Some(&x) = g.g.congr.get(&k) else {
            g.g.congr.insert(k, e);
            return Ok(());
        };
        if matches!(self.m.st_ref().get(e), E::App(..)) && !self.gr_congruent_check(g, e, x)? {
            return Ok(());
        }
        let eqs = (self.eq_args(e), self.eq_args(x));
        let symm = matches!(eqs, (Some((_, a1, b1)), Some((_, a2, b2))) if g.g.eqv(a1, b2) && g.g.eqv(b1, a2));
        let heq = !self.gr_same_type(g, e, x)?;
        self.gr_push_eq_core(g, e, x, if symm { Prf::EqCongrSymm } else { Prf::Congr }, heq);
        if eqs.0.is_some() && self.gr_is_false(g, e) && !self.gr_is_false(g, x) {
            g.g.congr.insert(k, e);
            if let Some(n) = g.g.nodes.get_mut(&x) {
                n.congr = e;
            }
            g.g.nodes.get_mut(&e).expect("a node").congr = e;
        } else if let Some(n) = g.g.nodes.get_mut(&e) {
            n.congr = x;
        }
        Ok(())
    }

    // Case splits.

    pub(super) fn gr_add_split(&mut self, g: &mut Grind, s: SplitInfo) {
        if g.g.split.added.insert(s) {
            g.g.split.candidates.push(s);
            self.gr_note_split_pos(g, s);
        }
    }

    fn gr_note_split_pos(&mut self, g: &mut Grind, s: SplitInfo) {
        if let SplitInfo::Arg { a, b, i, .. } = s {
            g.g.split.arg_pos.entry((a, b)).or_default().push(i);
        }
    }

    fn gr_add_lookahead(&mut self, g: &mut Grind, s: SplitInfo) {
        g.g.split.lookaheads.push(s);
        self.gr_note_split_pos(g, s);
    }

    /// `checkAndAddSplitCandidate`.
    fn gr_check_split(&mut self, g: &mut Grind, e: Expr) -> R<()> {
        match self.m.st_ref().get(e) {
            E::App(..) => {
                let (f, n) = self.m.st_ref().app_head(e);
                let c = self.m.st_ref().const_name(f);
                if g.cfg.split_ite && n >= 5 && (c == Some(g.n.ite) || c == Some(g.n.dite)) {
                    self.gr_add_split(g, SplitInfo::Default(e));
                    return Ok(());
                }
                if let Some((t, _, _)) = self.eq_args(e)
                    && self.is_prop_sort(t)
                {
                    self.gr_add_split(g, SplitInfo::Default(e));
                    return Ok(());
                }
                let Some(c) = c else { return Ok(()) };
                if g.cfg.split_match && self.m.info().matchers.get(&c).is_some() {
                    if !matches!(self.m.reduce_matcher(e)?, Matcher::Reduced(_)) {
                        self.gr_add_split(g, SplitInfo::Default(e));
                    }
                    return Ok(());
                }
                if c == self.m.k().eq || c == g.n.heq || c == g.n.true_ || c == g.n.false_ {
                    return Ok(());
                }
                if !matches!(self.m.const_kind(c), Some(crate::env::Kind::Induct { .. })) || !self.is_inductive_predicate_name(c)? {
                    return Ok(());
                }
                if g.exts.cases.contains(&c) || g.cfg.split_ind_pred {
                    self.gr_add_split(g, SplitInfo::Default(e));
                }
            }
            E::FVar(_) => {
                let t = self.gr_infer(g, e)?;
                let t = self.m.whnf(t)?;
                if self.m.st_ref().head_const(t).is_some_and(|c| g.exts.cases.contains(&c)) {
                    self.gr_add_split(g, SplitInfo::Default(e));
                }
            }
            E::Pi(_, _, d, _) => {
                if g.cfg.split_imp {
                    if self.m.is_prop(d)? {
                        self.gr_add_split(g, SplitInfo::Imp(e));
                    }
                } else if self.gr_relevant_pred(g, d)? {
                    if g.cfg.lookahead {
                        self.gr_add_lookahead(g, SplitInfo::Imp(e));
                    }
                    self.gr_add_split(g, SplitInfo::Imp(e));
                } else if let E::Pi(_, _, _, b) = self.m.st_ref().get(d)
                    && self.has_loose(b)
                    && self.m.is_prop(d)?
                {
                    self.gr_add_split(g, SplitInfo::Imp(e));
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// `isRelevantPred`: a proposition of the arithmetic solvers.
    fn gr_relevant_pred(&mut self, g: &mut Grind, e: Expr) -> R<bool> {
        let (f, args) = self.m.st_ref().app_args(e);
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(false) };
        let n = &g.n;
        match args.len() {
            1 if c == n.not => self.gr_relevant_pred(g, args[0]),
            2 if c == n.and || c == n.or => Ok(self.gr_relevant_pred(g, args[0])? || self.gr_relevant_pred(g, args[1])?),
            4 if c == n.le || c == n.lt || c == n.dvd => self.gr_arith_type(g, args[0]),
            3 if c == self.m.k().eq => self.gr_arith_type(g, args[0]),
            _ => Ok(false),
        }
    }

    /// `addSplitCandidatesForExt`: an argument of the same type at the same place of the same function.
    fn gr_split_for_ext(&mut self, g: &mut Grind, arg: Expr, gen_: u32, parent: Option<Expr>) -> R<()> {
        let Some(parent) = parent else { return Ok(()) };
        let (f, args) = self.m.st_ref().app_args(parent);
        if args.is_empty() {
            return Ok(());
        }
        if let Some(c) = self.m.st_ref().const_name(f)
            && (c == self.m.k().eq || c == g.n.heq || c == g.n.dite || c == g.n.ite || c == g.n.exists || c == g.n.subtype)
        {
            return Ok(());
        }
        let ty = self.gr_infer(g, arg)?;
        if self.type_former_level(ty)?.is_some_and(|u| u != crate::level::LevelStore::ZERO) {
            return Ok(());
        }
        for i in (0..args.len()).rev() {
            if args[i] != arg {
                continue;
            }
            let key = (f, i as u32);
            let others = g.g.split.args_at.get(&key).cloned().unwrap_or_default();
            for o in others.iter().rev() {
                if self.gr_def_eq_d(g, ty, o.ty)? {
                    let u = self.gr_level(g, ty)?;
                    let eq = self.mk_const_app("Eq", &[u], &[ty, arg, o.arg]);
                    let eq = self.gr_share(g, eq)?;
                    self.gr_internalize(g, eq, gen_, None)?;
                    self.gr_add_split(g, SplitInfo::Arg { a: o.app, b: parent, i: i as u32, eq });
                }
            }
            let mut v = others;
            v.push(SplitArg { arg, ty, app: parent });
            g.g.split.args_at.insert(key, v);
        }
        Ok(())
    }

    // Theorems.

    /// `internalizePattern`: the ground parts of a pattern are terms of the branch.
    fn gr_internalize_pattern(&mut self, g: &mut Grind, p: Expr, gen_: u32, origin: Origin) -> R<Expr> {
        let p = self.sym_share_unchecked(&mut g.sym, p);
        self.gr_internalize_pattern_go(g, p, gen_, origin)
    }

    fn gr_internalize_pattern_go(&mut self, g: &mut Grind, p: Expr, gen_: u32, origin: Origin) -> R<Expr> {
        if matches!(self.m.st_ref().get(p), E::BVar(_)) || self.gr_is_dont_care(p) {
            return Ok(p);
        }
        if let Some(e) = self.gr_ground_pattern(p) {
            let e = self.gr_preprocess_light(g, e)?;
            let e = if matches!(origin, Origin::Decl(_)) && self.has_level_param(e) {
                self.level_params_to_mvars(e)
            } else {
                self.gr_internalize(g, e, gen_, None)?;
                e
            };
            return Ok(self.gr_mk_ground_pattern(e));
        }
        let (f, args) = self.m.st_ref().app_args(p);
        let args: Vec<Expr> = args.iter().map(|&a| self.gr_internalize_pattern_go(g, a, gen_, origin)).collect::<R<_>>()?;
        Ok(self.m.st().apps(f, &args))
    }

    /// `activateTheorem`.
    pub(super) fn gr_activate(&mut self, g: &mut Grind, thm: &Thm, gen_: u32) -> R<()> {
        let proof = self.gr_share(g, thm.proof)?;
        let patterns = thm.patterns.iter().map(|&p| self.gr_internalize_pattern(g, p, gen_, thm.origin)).collect::<R<_>>()?;
        g.g.ematch.new_thms.push(Arc::new(Thm { proof, patterns, ..thm.clone() }));
        Ok(())
    }

    /// `addMatchEqns`: the congruence equations of a matcher met for the first time.
    fn gr_match_eqns(&mut self, g: &mut Grind, f: Expr, gen_: u32) -> R<()> {
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(()) };
        if !g.cfg.match_eqs || self.m.info().matchers.get(&c).is_none() || !g.g.ematch.match_eq_names.insert(c) {
            return Ok(());
        }
        for eqn in self.match_congr_eqns(c)? {
            let thm = self.gr_mk_eq_thm(g, eqn, false)?;
            self.gr_activate(g, &thm, gen_)?;
        }
        Ok(())
    }

    /// `activateTheorems`: the theorems that wait for the symbol `c`; those that wait for more are put back.
    pub(super) fn gr_activate_for(&mut self, g: &mut Grind, c: Name, gen_: u32) -> R<()> {
        for thm in self.gr_take_thms(g, c)? {
            let symbols: Vec<Head> = thm.symbols.iter().copied().filter(|s| !g.g.indices.contains(s)).collect();
            if symbols.is_empty() {
                self.gr_activate(g, &thm, gen_)?;
            } else {
                self.gr_wait_thm(g, Thm { symbols, ..(*thm).clone() });
            }
        }
        if g.cfg.inj {
            for thm in self.gr_take_inj_thms(g, c)? {
                let symbols: Vec<Name> = thm.symbols.iter().copied().filter(|&s| !g.g.indices.contains(&Head::Const(s))).collect();
                if symbols.is_empty() {
                    self.gr_activate_inj(g, &thm, gen_)?;
                } else {
                    let first = symbols[0];
                    let t = InjThm { symbols: symbols[1..].to_vec(), ..(*thm).clone() };
                    g.g.ematch.map.extra_inj.entry(first).or_default().push(Arc::new(t));
                }
            }
        }
        Ok(())
    }

    /// The E-matching theorem of an injectivity theorem with hypotheses or variables.
    fn gr_inj_ematch(&mut self, g: &mut Grind, thm: &InjThm) -> R<Option<Thm>> {
        use super::pattern::Kind;
        for kind in [Kind::Fwd, Kind::Default(false)] {
            let r = self.gr_mk_thm_with_kind(g, thm.origin, &thm.level_params, thm.proof, kind, false, true);
            if let Some(t) = crate::meta::none_on_error(r)? {
                return Ok(Some(t));
            }
        }
        Ok(None)
    }

    /// `activateInjectiveTheorem`.
    pub(super) fn gr_activate_inj(&mut self, g: &mut Grind, thm: &InjThm, gen_: u32) -> R<()> {
        let ty = self.m.infer(thm.proof)?;
        if !matches!(self.m.st_ref().get(ty), E::Pi(..)) {
            self.gr_new_fact(g, thm.proof, ty, gen_);
            return Ok(());
        }
        if let Some(t) = self.gr_inj_ematch(g, thm)? {
            self.gr_activate(g, &t, gen_)?;
        }
        Ok(())
    }

    /// `activateTheoremsForConstsIn`: `Expr.forEach'` over a term whose parts get no nodes.
    fn gr_activate_consts_in(&mut self, g: &mut Grind, e: Expr, gen_: u32) -> R<()> {
        let mut seen = rustc_hash::FxHashSet::default();
        let mut stack = vec![e];
        while let Some(x) = stack.pop() {
            if !seen.insert(x) {
                continue;
            }
            match self.m.st_ref().get(x) {
                E::Const(c, _) => {
                    self.gr_found_const(g, c);
                    self.gr_activate_for(g, c, gen_)?;
                }
                E::App(f, a) => {
                    if self.m.st_ref().head_const(x).is_some_and(|c| self.gr_opaque_for_indexing(c)) {
                        continue;
                    }
                    stack.extend([a, f]);
                }
                E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => stack.extend([b, d]),
                E::Let(_, t, v, b, _) => stack.extend([b, v, t]),
                E::MData(_, b) | E::Proj(_, _, b) => stack.push(b),
                _ => {}
            }
        }
        Ok(())
    }

    // Terms.

    /// `pushCastHEqs`.
    fn gr_cast_heqs(&mut self, g: &mut Grind, e: Expr) {
        let (f, a) = self.m.st_ref().app_args(e);
        let E::Const(c, us) = self.m.st_ref().get(f) else { return };
        let (v, thm) = match a.len() {
            4 if c == g.n.cast => (a[3], "cast_heq"),
            6 if c == g.n.eq_rec => (a[3], "Lean.Grind.eqRec_heq"),
            6 if c == g.n.eq_ndrec => (a[3], "Lean.Grind.eqNDRec_heq"),
            6 if c == g.n.eq_rec_on => (a[5], "Lean.Grind.eqRecOn_heq"),
            _ => return,
        };
        let t = self.m.n(thm);
        let t = self.m.st().cnst_l(t, us);
        let h = self.m.st().apps(t, &a);
        self.gr_push_heq(g, e, v, h);
    }

    /// `propagateEtaStruct`: a term of a structure whose extensionality `grind` uses equals its constructor applied to its
    /// projections.
    fn gr_eta_struct(&mut self, g: &mut Grind, a: Expr, gen_: u32) -> R<()> {
        if !g.cfg.eta_struct {
            return Ok(());
        }
        let ty = self.gr_infer(g, a)?;
        let ty = self.m.whnf(ty)?;
        let (h, targs) = self.m.st_ref().app_args(ty);
        let E::Const(ind, us) = self.m.st_ref().get(h) else { return Ok(()) };
        let Some((ctor, nparams, nfields)) = self.m.is_structure_like(ind) else { return Ok(()) };
        if self.m.st_ref().head_const(a) == Some(ctor) || !(g.exts.ext.contains(&ind) || nfields == 0) {
            return Ok(());
        }
        let params = targs[..nparams as usize].to_vec();
        let c = self.m.st().cnst_l(ctor, us);
        let mut e = self.m.st().apps(c, &params);
        for i in 0..nfields {
            let mut p = self.m.engine().mk_proj_fn(ind, us, &params, i, a);
            if self.m.is_proof(p)? {
                p = self.gr_mark_proof(g, p)?;
            }
            e = self.m.st().app(e, p);
        }
        let e = self.gr_preprocess_light(g, e)?;
        self.gr_internalize(g, e, gen_, None)?;
        let u = self.m.get_level(ty)?;
        let eq = self.mk_const_app("Eq", &[u], &[ty, a, e]);
        let refl = self.mk_const_app("Eq.refl", &[u], &[ty, a]);
        let h = self.mk_const_app("id", &[crate::level::LevelStore::ZERO], &[eq, refl]);
        self.gr_push_eq(g, a, e, h);
        Ok(())
    }

    /// `useFunCongrAtFn`: whether the partial applications of `f` are terms of their own.
    fn gr_fun_cc_at(&mut self, g: &mut Grind, f: Expr) -> R<bool> {
        if !g.cfg.fun_cc {
            return Ok(false);
        }
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(true) };
        if let Some(&r) = g.memo.fun_cc.get(&c) {
            return Ok(r);
        }
        let r = self.gr_fun_cc_decl(g, c)?;
        g.memo.fun_cc.insert(c, r);
        Ok(r)
    }

    fn gr_fun_cc_decl(&mut self, g: &Grind, c: Name) -> R<bool> {
        if g.exts.fun_cc.contains(&c) {
            return Ok(true);
        }
        if self.m.info().red(c) == crate::info::Red::InstanceReducible {
            return Ok(false);
        }
        let Some(p) = self.m.info().projections.get(&c).map(|p| p.to_owned()) else { return Ok(false) };
        if p.from_class {
            return Ok(false);
        }
        let Some(ty) = self.m.find(c).map(|k| k.ty) else { return Ok(false) };
        let saved = self.m.lctx();
        let r = (|| {
            let (_, t) = self.forall_bounded(ty, p.nparams as usize + 1)?;
            let t = self.m.whnf(t)?;
            Ok(matches!(self.m.st_ref().get(t), E::Pi(..)))
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `isNonParametricLitValue`.
    fn gr_plain_literal(&mut self, e: Expr) -> R<bool> {
        Ok(self.nat_value(e)?.is_some() || self.int_value(e)?.is_some() || matches!(self.m.st_ref().get(e), E::Str(_))
            || self.char_value(e)?.is_some() || self.uint_value(e)?.is_some())
    }

    /// `isOfNatFinBitVecLiteral`.
    fn gr_width_literal(&mut self, g: &Grind, e: Expr) -> R<bool> {
        let Some(a) = self.gr_args(e, g.n.of_nat, 3) else { return Ok(false) };
        if self.gr_args(a[0], g.n.bitvec, 1).is_some() {
            return Ok(self.bitvec_value(e)?.is_some());
        }
        if self.gr_args(a[0], g.n.fin, 1).is_some() {
            return Ok(self.fin_value(e)?.is_some());
        }
        Ok(false)
    }

    /// `tryEta`.
    fn gr_try_eta(&mut self, g: &mut Grind, e: Expr, gen_: u32) -> R<()> {
        let e2 = self.sym_eta_reduce(e);
        if e != e2 {
            let e2 = self.gr_share(g, e2)?;
            self.gr_internalize(g, e2, gen_, None)?;
            let h = self.gr_refl(g, e, false)?;
            self.gr_push_eq(g, e, e2, h);
        }
        Ok(())
    }

    /// `internalize`.
    pub(super) fn gr_internalize(&mut self, g: &mut Grind, e: Expr, gen_: u32, parent: Option<Expr>) -> R<()> {
        if g.g.has(e) {
            return self.gr_solvers_internalize(g, e, parent);
        }
        self.with_inc_rec_depth(|me| {
            me.gr_internalize_new(g, e, gen_, parent)?;
            me.gr_eta_struct(g, e, gen_)
        })
    }

    fn gr_internalize_new(&mut self, g: &mut Grind, e: Expr, gen_: u32, parent: Option<Expr>) -> R<()> {
        match self.m.st_ref().get(e) {
            E::BVar(_) => return crate::meta::err("internal `grind` error, loose bound variable"),
            E::Sort(_) | E::MVar(_) | E::MData(..) | E::Proj(..) => self.gr_mk_node_core(g, e, false, false, gen_, false),
            E::FVar(_) => {
                self.gr_mk_node_core(g, e, false, false, gen_, false);
                self.gr_check_split(g, e)?;
            }
            E::Let(..) => {
                self.gr_mk_node_core(g, e, false, false, gen_, false);
                self.gr_activate_consts_in(g, e, gen_)?;
            }
            E::Lam(..) => {
                if g.cfg.funext {
                    self.gr_split_for_ext(g, e, gen_, parent)?;
                }
                self.gr_mk_node_core(g, e, false, false, gen_, false);
                self.gr_activate_consts_in(g, e, gen_)?;
                self.gr_try_eta(g, e, gen_)?;
            }
            E::Pi(_, _, d, b) => {
                self.gr_mk_node_core(g, e, false, false, gen_, false);
                self.gr_internalize(g, d, gen_, Some(e))?;
                self.gr_register_parent(g, e, d);
                if self.has_loose(b) {
                    self.gr_activate_consts_in(g, b, gen_)?;
                } else {
                    self.gr_internalize(g, b, gen_, Some(e))?;
                    self.gr_register_parent(g, e, b);
                    self.gr_add_congr(g, e)?;
                }
                if self.m.is_prop(d)? && self.m.is_prop(e)? {
                    g.g.todo.push(Todo::PropagateUp(e));
                    self.gr_check_split(g, e)?;
                }
            }
            E::Nat(_) | E::BigNat(_) | E::Str(_) => self.gr_mk_node(g, e, gen_, false)?,
            E::Const(c, _) => {
                self.gr_found_const(g, c);
                self.gr_mk_node(g, e, gen_, false)?;
                self.gr_activate_for(g, c, gen_)?;
            }
            E::App(..) => return self.gr_internalize_app(g, e, gen_, parent),
        }
        self.gr_solvers_internalize(g, e, parent)
    }

    fn gr_internalize_app(&mut self, g: &mut Grind, e: Expr, gen_: u32, parent: Option<Expr>) -> R<()> {
        if self.gr_plain_literal(e)? {
            self.gr_mk_node(g, e, gen_, false)?;
            self.gr_activate_consts_in(g, e, gen_)?;
            return self.gr_solvers_internalize(g, e, parent);
        }
        if self.gr_width_literal(g, e)? {
            self.gr_mk_node(g, e, gen_, false)?;
            self.gr_solvers_internalize(g, e, parent)?;
            let a = self.m.st_ref().app_args(e).1;
            for x in [a[0], a[2]] {
                self.gr_internalize(g, x, gen_, Some(e))?;
            }
            for x in [a[0], a[2]] {
                self.gr_register_parent(g, e, x);
            }
            let c = g.n.of_nat;
            self.gr_found_const(g, c);
            return self.gr_activate_for(g, c, gen_);
        }
        if self.gr_args(e, g.n.match_cond, 1).is_some() {
            return self.gr_internalize_match_cond(g, e, gen_);
        }
        let (f, args) = self.m.st_ref().app_args(e);
        let fun_cc = self.gr_fun_cc_at(g, f)?;
        self.gr_mk_node(g, e, gen_, fun_cc)?;
        self.gr_note_app(g, e);
        self.gr_check_split(g, e)?;
        self.gr_match_eqns(g, f, gen_)?;
        self.gr_internalize_args(g, e, f, &args, fun_cc, gen_)?;
        self.gr_cast_heqs(g, e);
        self.gr_add_congr(g, e)?;
        self.gr_solvers_internalize(g, e, parent)?;
        g.g.todo.push(Todo::PropagateUp(e));
        self.gr_beta_new_app(g, e)?;
        self.gr_mk_inj_eq(g, e)
    }

    fn gr_internalize_args(&mut self, g: &mut Grind, e: Expr, f: Expr, args: &[Expr], fun_cc: bool, gen_: u32) -> R<()> {
        let c = self.m.st_ref().const_name(f);
        if args.len() == 2 && (c == Some(g.n.nested_proof) || c == Some(g.n.nested_decidable)) {
            self.gr_internalize(g, args[0], gen_, Some(e))?;
            self.gr_register_parent(g, e, args[0]);
            if c == Some(g.n.nested_proof) {
                let h = self.mk_const_app("eq_true", &[], &[args[0], args[1]]);
                self.gr_push_true(g, args[0], h);
            }
            return Ok(());
        }
        if args.len() == 5 && c == Some(g.n.ite) {
            self.gr_internalize(g, args[1], gen_, Some(e))?;
            for &a in args {
                self.gr_register_parent(g, e, a);
            }
            return Ok(());
        }
        if let Some(c) = c {
            self.gr_activate_for(g, c, gen_)?;
            if fun_cc {
                self.gr_internalize(g, f, gen_, Some(e))?;
            }
        } else {
            self.gr_internalize(g, f, gen_, Some(e))?;
        }
        self.gr_register_parent(g, e, f);
        if !fun_cc {
            for &a in args {
                self.gr_internalize(g, a, gen_, Some(e))?;
                self.gr_register_parent(g, e, a);
            }
            return Ok(());
        }
        let E::App(cur, a) = self.m.st_ref().get(e) else { unreachable!("an application") };
        self.gr_internalize(g, a, gen_, Some(e))?;
        self.gr_traverse_fun(g, e, cur, gen_)?;
        self.gr_register_parent(g, e, a);
        self.gr_register_parent(g, e, cur);
        Ok(())
    }

    /// The partial applications of `e`, terms of their own.
    fn gr_traverse_fun(&mut self, g: &mut Grind, e: Expr, cur: Expr, gen_: u32) -> R<()> {
        let E::App(f, a) = self.m.st_ref().get(cur) else { return Ok(()) };
        self.gr_mk_node(g, cur, gen_, true)?;
        self.gr_internalize(g, a, gen_, Some(e))?;
        self.gr_traverse_fun(g, e, f, gen_)?;
        self.gr_register_parent(g, cur, a);
        self.gr_register_parent(g, cur, f);
        self.gr_add_congr(g, cur)
    }

    // Injective functions (`PropagateInj.lean`).

    /// `mkInjEq`: the left inverse of an injective function applied to `f a` is `a`.
    pub(super) fn gr_mk_inj_eq(&mut self, g: &mut Grind, e: Expr) -> R<()> {
        let E::App(f, a) = self.m.st_ref().get(e) else { return Ok(()) };
        let Some(info) = g.g.inj_fns.get(&f).cloned() else { return Ok(()) };
        let (inv, heq) = match info.inv {
            Some(r) => r,
            None => {
                let ne = self.mk_const_app("Nonempty.intro", &[info.us[0]], &[info.alpha, a]);
                let inv = self.mk_const_app("Lean.Grind.leftInv", &info.us, &[info.alpha, info.beta, f, info.h, ne]);
                let inv = self.gr_preprocess_light(g, inv)?;
                let args = self.m.st_ref().app_args(inv).1;
                let heq = self.mk_const_app("Lean.Grind.leftInv_eq", &info.us, &args);
                g.g.inj_fns.insert(f, InjInfo { inv: Some((inv, heq)), ..info });
                (inv, heq)
            }
        };
        let app = self.m.st().app(inv, e);
        let app = self.gr_share(g, app)?;
        let gen_ = g.g.generation(e);
        self.gr_internalize(g, app, gen_, None)?;
        let h = self.m.st().app(heq, a);
        self.gr_push_eq(g, app, a, h);
        Ok(())
    }

    /// `initInjFn`.
    pub(super) fn gr_init_inj(&mut self, g: &mut Grind, f: Expr, info: InjInfo) -> R<()> {
        g.g.inj_fns.insert(f, info);
        let h = self.gr_head(f);
        for &e in g.g.apps_of(h).iter().rev() {
            if matches!(self.m.st_ref().get(e), E::App(x, _) if x == f) {
                self.gr_mk_inj_eq(g, e)?;
            }
        }
        Ok(())
    }

    /// Whether `f` gives a value without a failure (`try … catch _ => none`): a runtime failure stays one.
    pub(super) fn gr_try<A>(&mut self, f: impl FnOnce(&mut Self) -> R<Option<A>>) -> R<Option<A>> {
        let r = f(self);
        catch(r, |_| Ok(None))
    }

    pub(super) fn gr_whnf_r(&mut self, e: Expr) -> R<Expr> {
        self.m.with_transparency(T::Reducible, |m| m.whnf(e))
    }
}
