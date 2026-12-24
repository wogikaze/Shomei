//! The tactics: Lean's `Lean/Elab/Tactic/Grind/{Main,Param}.lean`, and `Main.lean`, what a run starts from.
use super::pattern::Kind;
use super::{Config, EMatchState, Exts, Goal, Grind, Head, InjThm, Memo, NewFact, Origin, Thm, ThmMap};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::lean_meta::unsupported;
use crate::elab::tactic::Goals;
use crate::elab::tactic_config::CfgVal;
use crate::expr::{E, Expr};
use crate::level::LevelStore;
use crate::meta::{MKind, R, err};
use crate::name::Name;
use crate::syntax::Syntax;
use std::rc::Rc;

/// `Grind.Params`: the settings, the theorems given, and the attributes' sets.
pub(super) struct Params {
    cfg: Config,
    /// The attributes whose theorems are used, and those whose marks are.
    sets: Vec<Name>,
    marks: Vec<Name>,
    cases: Vec<(Name, bool)>,
    not_cases: Vec<Name>,
    fun_cc: Vec<Name>,
    prios: Vec<(Name, u32)>,
    erased: Vec<Name>,
    extra: Vec<Thm>,
    extra_inj: Vec<InjThm>,
    facts: Vec<Expr>,
}

/// Lean's `AttrKind`, those that a parameter may have.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Modifier {
    Infer,
    Pattern(Kind),
    /// `_=_`.
    Both(bool),
    User,
    Cases(bool),
    Intro,
    Inj,
    FunCc,
    Symbol(u32),
}

impl<C: Core> Elab<C> {
    /// `grind`, `lia`, `grobner`, `grind_linarith`, `grind_order`.
    pub(in crate::elab) fn tac_grind(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let kind = self.m.st_ref().names.display(stx.kind()).to_string();
        let short = kind.rsplit('.').next().unwrap_or("").to_string();
        let default = match short.as_str() {
            "grind" => Config::default(),
            "lia" => Config::cutsat(),
            "grobner" => Config { ring: true, ..Config::noop() },
            "grind_linarith" => Config { linarith: true, splits: 9, ..Config::noop() },
            "grind_order" => Config { order: true, splits: 9, ..Config::noop() },
            _ => return Err(unsupported(format!("the tactic `{short}`"))),
        };
        let cfg = self.grind_config(&stx.arg(1), default, &short)?;
        let is_grind = short == "grind";
        let only = is_grind && stx.arg(2).nargs() > 0;
        if is_grind && stx.arg(4).nargs() > 0 {
            return Err(unsupported("grind => …"));
        }
        let list = match short.as_str() {
            "grind" => stx.arg(3),
            "lia" | "grobner" => stx.arg(2),
            _ => Syntax::node(self.k.null, vec![]),
        };
        let items: Vec<Syntax> = if list.nargs() > 0 { list.arg(1).args().iter().step_by(2).cloned().collect() } else { Vec::new() };
        if short == "grobner" && !items.is_empty() {
            return Err(unsupported("grobner with parameters"));
        }
        let g = self.main_goal_pub(goals)?;
        if self.m.opts().terminal_tactics_as_sorry {
            self.admit_goal(g, true)?;
            goals.remove(0);
            return Ok(());
        }
        self.enter_goal(g);
        let grind = self.m.n("grind");
        let lia = self.m.n("lia");
        let (sets, marks) = match short.as_str() {
            "lia" => (vec![lia], vec![grind, lia]),
            _ if only => (vec![], vec![grind]),
            _ => (vec![grind], vec![grind]),
        };
        let mut p = Params {
            cfg,
            sets,
            marks,
            cases: Vec::new(),
            not_cases: Vec::new(),
            fun_cc: Vec::new(),
            prios: Vec::new(),
            erased: Vec::new(),
            extra: Vec::new(),
            extra_inj: Vec::new(),
            facts: Vec::new(),
        };
        self.grind_params(&mut p, &items, only)?;
        self.grind_close(g, p)?;
        goals.remove(0);
        Ok(())
    }

    /// The goal `g` closed by `grind` as `grind`'s defaults have it (a discharger, `by grind` of other tactics).
    #[allow(dead_code)]
    pub(in crate::elab) fn grind_goal(&mut self, g: u32) -> R<()> {
        let grind = self.m.n("grind");
        let p = Params {
            cfg: Config::default(),
            sets: vec![grind],
            marks: vec![grind],
            cases: Vec::new(),
            not_cases: Vec::new(),
            fun_cc: Vec::new(),
            prios: Vec::new(),
            erased: Vec::new(),
            extra: Vec::new(),
            extra_inj: Vec::new(),
            facts: Vec::new(),
        };
        self.grind_close(g, p)
    }

    fn grind_config(&mut self, stx: &Syntax, default: Config, of: &str) -> R<Config> {
        let mut c = default;
        for item in self.config_items(stx, of)? {
            let Some((field, value)) = item else {
                c = default;
                continue;
            };
            let refuse = || unsupported(format!("the setting `{field}` of `{of}`"));
            match value {
                CfgVal::Bool(b) => {
                    let at = match field.as_str() {
                        "matchEqs" => &mut c.match_eqs,
                        "splitMatch" => &mut c.split_match,
                        "splitIte" => &mut c.split_ite,
                        "splitIndPred" => &mut c.split_ind_pred,
                        "splitImp" => &mut c.split_imp,
                        "ext" => &mut c.ext,
                        "extAll" => &mut c.ext_all,
                        "etaStruct" => &mut c.eta_struct,
                        "funext" => &mut c.funext,
                        "lookahead" => &mut c.lookahead,
                        "clean" => &mut c.clean,
                        "qlia" => &mut c.qlia,
                        "mbtc" => &mut c.mbtc,
                        "zetaDelta" => &mut c.zeta_delta,
                        "zeta" => &mut c.zeta,
                        "ring" => &mut c.ring,
                        "linarith" => &mut c.linarith,
                        "lia" => &mut c.lia,
                        "ac" => &mut c.ac,
                        "inj" => &mut c.inj,
                        "order" => &mut c.order,
                        "revert" => &mut c.revert,
                        "funCC" => &mut c.fun_cc,
                        "reducible" => &mut c.reducible,
                        "verbose" => continue,
                        _ => return Err(refuse()),
                    };
                    *at = b;
                }
                CfgVal::Nat(n) => {
                    let at = match field.as_str() {
                        "splits" => &mut c.splits,
                        "ematch" => &mut c.ematch,
                        "gen" => &mut c.gen_,
                        "genLocal" => &mut c.gen_local,
                        "instances" => &mut c.instances,
                        "ringSteps" => &mut c.ring_steps,
                        "ringMaxDegree" => &mut c.ring_max_degree,
                        "liaSteps" => &mut c.lia_steps,
                        "acSteps" => &mut c.ac_steps,
                        "exp" => &mut c.exp,
                        "min" | "detailed" | "canonHeartbeats" => continue,
                        _ => return Err(refuse()),
                    };
                    *at = u32::try_from(n).map_err(|_| refuse())?;
                }
                _ => return Err(refuse()),
            }
        }
        // Not ported: these settings change what a run does.
        if !c.zeta_delta || !c.zeta || !c.reducible {
            return Err(unsupported(format!("`{of}` without zeta or at the default transparency")));
        }
        Ok(c)
    }

    // Parameters.

    /// `getAttrKindCore`.
    fn grind_modifier(&mut self, stx: &Syntax) -> R<Modifier> {
        let text = self.text(stx);
        let words: Vec<&str> = text.split_whitespace().collect();
        let gen_ = words.last() == Some(&"gen");
        let head: String = if gen_ { words[..words.len() - 1].concat() } else { words.concat() };
        Ok(match head.as_str() {
            "=" => Modifier::Pattern(Kind::EqLhs(gen_)),
            "=_" => Modifier::Pattern(Kind::EqRhs(gen_)),
            "_=_" => Modifier::Both(gen_),
            "." | "·" | "" => Modifier::Pattern(Kind::Default(gen_)),
            "←" | "<-" => Modifier::Pattern(Kind::Bwd(gen_)),
            "→" | "->" if !gen_ => Modifier::Pattern(Kind::Fwd),
            "←=" | "<-=" if !gen_ => Modifier::Pattern(Kind::EqBwd),
            "=>" | "⇒" if !gen_ => Modifier::Pattern(Kind::LeftRight),
            "<=" | "⇐" if !gen_ => Modifier::Pattern(Kind::RightLeft),
            "usr" => Modifier::User,
            "cases" => Modifier::Cases(false),
            "caseseager" => Modifier::Cases(true),
            "intro" => Modifier::Intro,
            "inj" => Modifier::Inj,
            "funCC" => Modifier::FunCc,
            s => match s.strip_prefix("symbol").and_then(|p| p.parse().ok()) {
                Some(p) => Modifier::Symbol(p),
                None => return Err(unsupported(format!("the `grind` modifier `{text}`"))),
            },
        })
    }

    /// `elabGrindParams`.
    fn grind_params(&mut self, p: &mut Params, items: &[Syntax], only: bool) -> R<()> {
        for item in items {
            let x = item.arg(0);
            let kind = self.m.st_ref().names.display(x.kind()).to_string();
            let (min, x) = match kind.rsplit('.').next().unwrap_or("") {
                "grindErase" => {
                    let c = self.realize_global_const_no_overload(&x.arg(1))?;
                    self.grind_erase(p, c)?;
                    continue;
                }
                "grindLemma" => (false, (x.arg(0), x.arg(1))),
                "grindLemmaMin" => (true, (x.arg(1), x.arg(2))),
                _ => return Err(unsupported("a `grind` anchor")),
            };
            let modifier = if x.0.nargs() > 0 { self.grind_modifier(&x.0.arg(0))? } else { Modifier::Infer };
            let term = x.1;
            let ident = term.ident_name();
            match ident {
                Some(n) if !self.resolve_local(n).is_some_and(|(_, fields)| !fields.is_empty()) => {
                    self.grind_const_param(p, n, &term, modifier, min, only)?;
                }
                _ => self.with_ref(item, |me| me.grind_term_param(p, &term, modifier, min))?,
            }
        }
        Ok(())
    }

    /// A parameter `-c`.
    fn grind_erase(&mut self, p: &mut Params, c: Name) -> R<()> {
        if let Some(crate::env::Kind::Induct { .. }) = self.m.const_kind(c) {
            let builtin = ["And", "Exists", "True", "False", "Unit", "Empty"].iter().any(|&n| self.m.n(n) == c);
            if builtin {
                return err("a built-in case-split for `grind` cannot be erased");
            }
            if p.marks.len() > 1 {
                return Err(unsupported("erasing a case-split from `lia`"));
            }
            p.not_cases.push(c);
            return Ok(());
        }
        let is_def = matches!(self.m.const_kind(c), Some(crate::env::Kind::Def { .. }));
        let names = if is_def { self.eqns_for(c)?.unwrap_or_default() } else { vec![c] };
        let base = self.grind_base(&p.sets, &p.marks);
        if names.is_empty() || !names.iter().all(|n| base.1.ematch_decls.contains(n) || base.1.inj_decls.contains(n)) {
            return err("the declaration is not marked with the `[grind]` attribute");
        }
        p.erased.extend(names);
        Ok(())
    }

    fn grind_symbol_run(&mut self, p: &Params) -> R<Grind> {
        self.grind_start(p, 0)
    }

    /// `processParam`.
    fn grind_const_param(&mut self, p: &mut Params, n: Name, id: &Syntax, modifier: Modifier, min: bool, only: bool) -> R<()> {
        let c = match self.realize_global_const_no_overload_with_info(id) {
            Ok(c) => c,
            Err(ex) => {
                if ex.is_runtime() || self.resolve_local(n).is_some() {
                    return Err(ex);
                }
                // Another `grind` attribute's set, by its name.
                let known = self.m.info().grind.entries.iter().any(|e| e.set == n);
                if known && modifier == Modifier::Infer {
                    p.sets.push(n);
                    p.marks.push(n);
                    return Ok(());
                }
                if !self.m.st_ref().names.prefix(n).is_anon() {
                    return self.grind_term_param(p, id, modifier, min);
                }
                return Err(ex);
            }
        };
        let induct = matches!(self.m.const_kind(c), Some(crate::env::Kind::Induct { .. }));
        let ctors: Vec<Name> = match self.m.const_kind(c) {
            Some(crate::env::Kind::Induct { ctors, .. }) => ctors.to_vec(),
            _ => Vec::new(),
        };
        match modifier {
            Modifier::User => {
                let _ = only;
                Err(unsupported("the `grind` modifier `usr`"))
            }
            Modifier::Pattern(_) | Modifier::Both(_) => self.grind_decl_param(p, c, modifier, min),
            Modifier::Cases(eager) => {
                let ok = matches!(self.m.const_kind(c), Some(crate::env::Kind::Induct { is_rec, .. }) if !is_rec || !eager);
                if min || !ok {
                    return err("invalid `[grind cases]` parameter");
                }
                p.cases.push((c, eager));
                Ok(())
            }
            Modifier::Intro => {
                if !induct || !self.is_inductive_predicate_name(c)? {
                    return err("invalid use of `intro` modifier, not an inductive predicate");
                }
                for k in ctors {
                    self.grind_decl_param(p, k, Modifier::Pattern(Kind::Default(false)), min)?;
                }
                Ok(())
            }
            Modifier::Inj => {
                let thm = self.grind_inj_thm(p, c)?;
                p.extra_inj.push(thm);
                Ok(())
            }
            Modifier::FunCc => {
                p.fun_cc.push(c);
                Ok(())
            }
            Modifier::Symbol(prio) => {
                p.prios.push((c, prio));
                Ok(())
            }
            Modifier::Infer if induct => {
                p.cases.push((c, false));
                if self.is_inductive_predicate_name(c)? {
                    for k in ctors {
                        self.grind_decl_param(p, k, Modifier::Pattern(Kind::Default(false)), min)?;
                    }
                }
                Ok(())
            }
            Modifier::Infer => {
                if self.grind_is_fact(p, c)? {
                    if min {
                        return err("redundant modifier `!` in `grind` parameter");
                    }
                    let e = self.m.st().cnst(c, &[]);
                    p.facts.push(e);
                    return Ok(());
                }
                self.grind_decl_param(p, c, Modifier::Infer, min)
            }
        }
    }

    /// `isFactDecl`: a statement of no variables whose patterns cannot be found.
    fn grind_is_fact(&mut self, p: &Params, c: Name) -> R<bool> {
        use crate::env::Kind as K;
        let Some(d) = self.m.find(c) else { return Ok(false) };
        if !matches!(d.kind, K::Thm { .. } | K::Axiom | K::Ctor { .. }) || !d.lparams.is_empty() {
            return Ok(false);
        }
        let ty = d.ty;
        let w = self.m.whnf_r(ty)?;
        if matches!(self.m.st_ref().get(w), E::Pi(..)) || !self.m.is_prop(ty)? {
            return Ok(false);
        }
        let e = self.m.st().cnst(c, &[]);
        let mut g = self.grind_symbol_run(p)?;
        Ok(self.gr_mk_thm_with_kind(&mut g, Origin::Decl(c), &[], e, Kind::Default(false), true, false)?.is_none())
    }

    /// `addEMatchTheorem`.
    fn grind_decl_param(&mut self, p: &mut Params, c: Name, modifier: Modifier, min: bool) -> R<()> {
        use crate::env::Kind as K;
        let mut g = self.grind_symbol_run(p)?;
        let is_def = match self.m.const_kind(c) {
            Some(K::Thm { .. } | K::Axiom | K::Ctor { .. }) => false,
            Some(K::Def { .. }) => true,
            _ => return err("invalid `grind` parameter, not a theorem, definition, or inductive type"),
        };
        if is_def {
            if self.m.info().red(c) == crate::info::Red::Reducible {
                return err("a reducible definition, `grind` automatically unfolds them");
            }
            if min || !matches!(modifier, Modifier::Infer | Modifier::Pattern(Kind::EqLhs(_) | Kind::Default(_))) {
                return err("invalid `grind` parameter of a definition");
            }
            let Some(eqns) = self.eqns_for(c)? else { return err("failed to generate equation theorems") };
            for e in eqns {
                let t = self.gr_mk_eq_thm(&mut g, e, true)?;
                p.extra.push(t);
            }
            return Ok(());
        }
        let mut make = |me: &mut Self, kind: Kind| -> R<Thm> {
            let proof = me.gr_proof_for(c)?;
            me.gr_mk_thm_with_kind(&mut g, Origin::Decl(c), &[], proof, kind, true, min)?.ok_or_else(|| crate::meta::Ex::error("failed to find patterns"))
        };
        match modifier {
            Modifier::Both(gen_) => {
                if min {
                    return err("redundant modifier `!` in `grind` parameter");
                }
                let (a, b) = (make(self, Kind::EqLhs(gen_))?, make(self, Kind::EqRhs(gen_))?);
                p.extra.extend([a, b]);
            }
            Modifier::Pattern(kind) => {
                if min && matches!(kind, Kind::EqLhs(_) | Kind::EqRhs(_)) {
                    return err("redundant modifier `!` in `grind` parameter");
                }
                let t = make(self, kind)?;
                p.extra.push(t);
            }
            _ => {
                let t = self.gr_infer_thm(&mut g, c, min, true)?;
                p.extra.push(t);
            }
        }
        Ok(())
    }

    /// `mkInjectiveTheorem`, of a parameter.
    fn grind_inj_thm(&mut self, _p: &Params, _c: Name) -> R<InjThm> {
        Err(unsupported("the `grind` modifier `inj`"))
    }

    /// `processTermParam`.
    fn grind_term_param(&mut self, p: &mut Params, term: &Syntax, modifier: Modifier, min: bool) -> R<()> {
        if p.cfg.revert {
            return err("invalid `grind` parameter, only global declarations are allowed when `+revert` is used");
        }
        let kind = match modifier {
            Modifier::Infer => Modifier::Pattern(Kind::Default(false)),
            Modifier::Pattern(_) | Modifier::Both(_) => modifier,
            _ => return err("invalid `grind` parameter, only global declarations are allowed with this kind of modifier"),
        };
        let r = self.without_modifying_elab_meta_state_with_info(|me| {
            let e = me.with_synthesize_stuck_tc(crate::elab::Postpone::No, true, |el| el.elab_term(term, None, true, true))?;
            let e = me.m.instantiate_mvars(e);
            if me.has_synthetic_sorry(e) {
                return Ok(None);
            }
            let e = me.expr_eta(e);
            if !me.m.st_ref().ex.has_any_mvar(e) && !me.m.st_ref().ex.has_lmvar(e) {
                return Ok(Some((e, Vec::new(), false)));
            }
            let holes = me.m.collect_mvars(e);
            let mut proofs = true;
            for m in holes {
                let m = me.m.st().mvar(m);
                proofs &= me.m.is_proof(m)?;
            }
            let (e, us) = me.abstract_term_mvars(e)?;
            let mut names = Vec::new();
            for &l in me.m.st_ref().lv.list_get(us) {
                if let crate::level::LNode::Param(n) = me.m.st_ref().lv.get(l) {
                    names.push(n);
                }
            }
            Ok(Some((e, names, proofs)))
        })?;
        let Some((proof, level_params, proof_holes)) = r else { return Ok(()) };
        let ty = self.m.infer(proof)?;
        if !self.m.is_prop(ty)? {
            return err("invalid `grind` parameter, proof term expected");
        }
        let forall = matches!(self.m.st_ref().get(ty), E::Pi(..));
        if forall && !(proof_holes && level_params.is_empty() && modifier == Modifier::Infer) {
            let mut g = self.grind_symbol_run(p)?;
            let origin = Origin::Stx(p.extra.len() as u32);
            let mut make = |me: &mut Self, kind: Kind| -> R<Thm> {
                me.gr_mk_thm_with_kind(&mut g, origin, &level_params, proof, kind, true, min)?
                    .ok_or_else(|| crate::meta::Ex::error("invalid `grind` parameter, failed to infer patterns"))
            };
            let redundant = min && !matches!(kind, Modifier::Pattern(k) if !matches!(k, Kind::EqLhs(_) | Kind::EqRhs(_)));
            if redundant {
                return err("redundant modifier `!` in `grind` parameter");
            }
            match kind {
                Modifier::Both(gen_) => {
                    let (a, b) = (make(self, Kind::EqLhs(gen_))?, make(self, Kind::EqRhs(gen_))?);
                    p.extra.extend([a, b]);
                }
                Modifier::Pattern(k) => {
                    let t = make(self, k)?;
                    p.extra.push(t);
                }
                _ => {}
            }
            return Ok(());
        }
        if modifier != Modifier::Infer {
            return err("invalid `grind` parameter, modifier is redundant since the parameter type is not a `forall`");
        }
        if !level_params.is_empty() {
            return err("invalid `grind` parameter, parameter type is not a `forall` and is universe polymorphic");
        }
        p.facts.push(proof);
        Ok(())
    }

    // A run.

    /// `mkGoalCore` of the goal `mvar`, with the attributes' state that `p` says.
    fn grind_start(&mut self, p: &Params, mvar: u32) -> R<Grind> {
        let base = self.grind_base(&p.sets, &p.marks);
        let mut exts = base.0;
        if !(p.cases.is_empty() && p.not_cases.is_empty() && p.fun_cc.is_empty() && p.prios.is_empty()) {
            let e: &mut Exts = Rc::make_mut(&mut exts);
            for &(c, eager) in &p.cases {
                e.cases.insert(c);
                if eager { e.cases_eager.insert(c) } else { e.cases_eager.remove(&c) };
            }
            for c in &p.not_cases {
                if !e.cases.remove(c) {
                    return err("the declaration is not marked with the `[grind]` attribute");
                }
                e.cases_eager.remove(c);
            }
            e.fun_cc.extend(p.fun_cc.iter().copied());
            e.prios.extend(p.prios.iter().copied());
        }
        let n = super::names::GNames::new(&mut self.m.st().names);
        // Always split, whatever the attributes say.
        if ![n.and, n.exists, n.true_, n.false_, n.unit, n.empty].iter().all(|c| exts.cases.contains(c) && exts.cases_eager.contains(c)) {
            let e: &mut Exts = Rc::make_mut(&mut exts);
            for c in [n.and, n.exists, n.true_, n.false_, n.unit, n.empty] {
                e.cases.insert(c);
                e.cases_eager.insert(c);
            }
        }
        let sym = self.sym_new(Default::default());
        let simp = self.gr_simp_ctx(&p.cfg)?;
        let map = ThmMap { base: base.1, erased: p.erased.iter().copied().collect(), ..Default::default() };
        let g = Goal { mvar, ematch: EMatchState { map, ..Default::default() }, ..Default::default() };
        let mut g = Grind { cfg: p.cfg, n, sym, simp, exts, cheap_cases: false, memo: Memo::default(), g };
        let s = &g.sym.shared;
        let nodes = [(s.false_, true, false), (s.true_, true, false), (s.btrue, false, true), (s.bfalse, false, true), (s.nat_zero, true, false), (s.ord_eq, false, true)];
        for (e, interpreted, ctor) in nodes {
            if let Some(c) = self.m.st_ref().const_name(e) {
                g.g.indices.insert(Head::Const(c));
            }
            self.gr_mk_node_core(&mut g, e, interpreted, ctor, 0, false);
        }
        Ok(g)
    }

    /// `withProtectedMCtx` of `main`: the goal `g` closed by a run.
    fn grind_close(&mut self, g: u32, p: Params) -> R<()> {
        self.goal_type(g);
        let saved = self.m.lctx();
        let ty = self.goal_type(g);
        let depth = self.m.enter_depth();
        let r = (|| -> R<Expr> {
            let fresh = self.m.new_mvar(ty, MKind::SyntheticOpaque);
            let m = self.mvar_id(fresh);
            let ok = self.at_transparency(crate::meta::Transparency::Reducible, |me| me.grind_run(m, &p))?;
            if !ok {
                // Lean's may do more (the homomorphisms are not ported): what it would have done is not known.
                return Err(unsupported("`grind` failed here"));
            }
            let v = self.m.instantiate_mvars(fresh);
            if self.m.st_ref().ex.has_any_mvar(v) {
                if std::env::var_os("SHOMEI_DEBUG_GRIND").is_some() {
                    for m in self.m.collect_mvars(v) {
                        let t = self.m.mdecl(m).ty;
                        let e = self.m.st().mvar(m);
                        eprintln!("[grind] unresolved {} : {}", self.show(e), self.show(t));
                        if let Some(pending) = self.m.delayed(m).map(|d| d.pending) {
                            let pending = self.m.st().mvar(pending);
                            let pending = self.m.instantiate_mvars(pending);
                            eprintln!("[grind]   delayed: {}", self.show(pending));
                        }
                    }
                    eprintln!("[grind] in {}", self.show(v));
                }
                return err("`grind` failed, proof contains unresolved internal metavariable");
            }
            Ok(v)
        })();
        self.m.exit_depth(depth);
        self.m.set_lctx(saved);
        let v = r?;
        if std::env::var_os("SHOMEI_DEBUG_GRIND").is_some() {
            let r = self.at_transparency(crate::meta::Transparency::All, |me| me.m.check(v));
            if let Err(x) = r {
                let x = self.ex_text(&x);
                eprintln!("[grind] the proof does not check: {x}");
            }
            let t = self.m.infer(v)?;
            if !self.at_transparency(crate::meta::Transparency::All, |me| me.m.is_def_eq(t, ty))? {
                eprintln!("[grind] the proof does not check: it has the type {} and not {}", self.show(t), self.show(ty));
            }
            let base = self.aux_name_base;
            eprintln!("[grind] {}: {}", self.m.st_ref().names.display(base), self.show(v));
        }
        let v = if self.m.is_prop(ty)? {
            let base = self.aux_name_base;
            self.mk_aux_theorem(ty, v, base, true)?
        } else {
            return Err(unsupported("`grind` on a goal that is not a proposition"));
        };
        self.m.assign(g, v);
        Ok(())
    }

    /// `initCore`, `assertExtra` and `solve`.
    fn grind_run(&mut self, mut m: u32, p: &Params) -> R<bool> {
        self.goal_type(m);
        if p.cfg.revert {
            let lctx = self.m.lctx();
            for x in self.m.ctx_fvars(lctx).into_iter().rev() {
                if self.m.fdecl(x).is_implementation_detail() {
                    m = self.clear(m, x)?;
                }
            }
            self.goal_type(m);
            let xs = self.m.ctx_fvars(self.m.lctx());
            m = self.revert(m, &xs, true)?.1;
        }
        let ty = self.goal_type(m);
        let t = self.sym_unfold_reducible(ty)?;
        let t = self.sym_beta_reduce_all(t);
        if t != ty {
            m = self.replace_target_def_eq(m, t)?;
        }
        let mut g = self.grind_start(p, m)?;
        self.goal_type(m);
        if !p.cfg.revert {
            self.grind_hypotheses(&mut g)?;
        }
        for &h in &p.facts {
            let prop = self.m.infer(h)?;
            g.g.new_facts.push_back(NewFact { proof: h, prop, generation: 0 });
        }
        for t in &p.extra {
            self.gr_activate(&mut g, t, 0)?;
        }
        for t in &p.extra_inj {
            self.gr_activate_inj(&mut g, t, 0)?;
        }
        self.gr_solve(&mut g)
    }

    /// `processHypotheses`.
    fn grind_hypotheses(&mut self, g: &mut Grind) -> R<()> {
        for x in self.m.ctx_fvars(self.m.lctx()) {
            if g.g.inconsistent {
                break;
            }
            let d = self.m.fdecl(x);
            if d.is_implementation_detail() {
                continue;
            }
            let ty = d.ty;
            let e = self.m.st().fvar(x);
            let ty = self.m.instantiate_mvars(ty);
            if self.m.is_prop(ty)? {
                let r = self.gr_preprocess_hyp(g, ty)?;
                let h = match r.proof {
                    None => e,
                    Some(h) => self.mk_const_app("Eq.mp", &[LevelStore::ZERO], &[ty, r.expr, h, e]),
                };
                self.gr_add(g, r.expr, h, 0)?;
            } else {
                self.grind_local(g, e)?;
            }
        }
        Ok(())
    }

    /// `internalizeLocalDecl`.
    fn grind_local(&mut self, g: &mut Grind, x: Expr) -> R<()> {
        let x = self.gr_share(g, x)?;
        self.gr_internalize(g, x, 0, None)?;
        self.gr_process(g)
    }
}
