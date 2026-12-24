//! Mathlib's `order` (`Mathlib/Tactic/Order.lean`): facts `=`, `≠`, `≤`, `<` and their negations about atoms of an
//! ordered type, contradicted on the graph of `≤`. The last resort in a linear order with `⊔` or `⊓`, a translation to
//! `ℤ` for `omega`, is refused; without those the graph decides already.
use super::Elab;
use super::ring::Atoms;
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::level::Level;
use crate::meta::{MKind, R, Transparency as T, err};
use crate::syntax::Syntax;
use rustc_hash::{FxHashMap, FxHashSet};

/// `AtomicFact`, with the atoms as their numbers.
#[derive(Clone, Copy)]
enum Fact {
    Eq(usize, usize, Expr),
    Ne(usize, usize, Expr),
    Le(usize, usize, Expr),
    Nle(usize, usize, Expr),
    Lt(usize, usize, Expr),
    Nlt(usize, usize, Expr),
    Top(usize),
    Bot(usize),
    Inf(usize, usize, usize),
    Sup(usize, usize, usize),
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Linear,
    Partial,
    Pre,
}

/// The edges `v ≤ u` from each `v`, in the order they were added.
type Graph = FxHashMap<usize, Vec<(usize, Expr)>>;

/// The facts of each type, and the atoms of all.
struct Facts {
    atoms: Atoms,
    list: Vec<Expr>,
    types: Vec<(Expr, Vec<Fact>)>,
}

impl<C: Core> Elab<C> {
    /// `order_core only? [args]? neg_goal`.
    pub(super) fn tac_order_core(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        self.enter_goal(g);
        let args = stx.arg(1);
        let only = args.arg(0).nargs() > 0;
        let neg = self.elab_term(&stx.arg(2), None, true, true)?;
        let mut hyps = Vec::new();
        for (i, t) in args.arg(1).arg(1).args().iter().enumerate() {
            if i % 2 == 0 {
                hyps.push(self.elab_without_new_mvars(t, g)?);
            }
        }
        let mut facts = Facts { atoms: self.atoms(T::Reducible)?, list: Vec::new(), types: Vec::new() };
        for h in hyps {
            self.order_fact(&mut facts, h)?;
        }
        self.order_fact(&mut facts, neg)?;
        if !only {
            for x in self.m.ctx_fvars(self.m.lctx()) {
                let h = self.m.st().fvar(x);
                if !self.m.fdecl(x).is_implementation_detail() && h != neg {
                    self.order_fact(&mut facts, h)?;
                }
            }
        }
        let mut refused = false;
        for (ty, raw) in std::mem::take(&mut facts.types) {
            let Some(kind) = self.order_kind(ty)? else { continue };
            let raw = self.order_bounds(&facts, raw)?;
            let done = self.order_preprocess(&facts, &raw, kind)?;
            let mut graph = Graph::default();
            for f in &done {
                if let Fact::Le(a, b, p) = *f {
                    graph.entry(a).or_default().push((b, p));
                }
            }
            self.order_grow(&facts, &mut graph, &done)?;
            if let Some(p) = self.order_contradiction(&facts, &graph, &done, kind)? {
                self.m.assign(g, p);
                self.prune(goals);
                return Ok(());
            }
            refused |= kind == Kind::Linear && raw.iter().any(|f| matches!(f, Fact::Inf(..) | Fact::Sup(..)));
        }
        if refused {
            return Err(super::lean_meta::unsupported("`order` by a translation to `ℤ`"));
        }
        err("No contradiction found.\n\nAdditional diagnostic information may be available using the `set_option trace.order true` command.")
    }

    /// `processExpr`.
    fn order_fact(&mut self, facts: &mut Facts, h: Expr) -> R<()> {
        let ty = self.m.infer(h)?;
        if !self.m.is_prop(ty)? {
            return Ok(());
        }
        let (head, args) = self.order_shape(ty)?;
        let (negated, head, args) = match (head.as_str(), &args[..]) {
            ("Not", &[p]) => {
                let (head, args) = self.order_shape(p)?;
                (true, head, args)
            }
            _ => (false, head, args),
        };
        let make: fn(usize, usize, Expr) -> Fact = match (negated, head.as_str(), args.len()) {
            (false, "Eq", 3) => Fact::Eq,
            (false, "Ne", 3) => Fact::Ne,
            (false, "LE.le", 4) => Fact::Le,
            (false, "LT.lt", 4) => Fact::Lt,
            (true, "LE.le", 4) => Fact::Nle,
            (true, "LT.lt", 4) => Fact::Nlt,
            (false, "And", 2) => {
                for side in ["And.left", "And.right"] {
                    let h = self.mk_const_app(side, &[], &[args[0], args[1], h]);
                    self.order_fact(facts, h)?;
                }
                return Ok(());
            }
            (false, "Exists", 2) => {
                let u = self.m.get_level(args[0])?;
                let h = self.mk_const_app("Exists.choose_spec", &[u], &[args[0], args[1], h]);
                return self.order_fact(facts, h);
            }
            _ => return Ok(()),
        };
        let of = args[0];
        // `Eq (α : Type _)`: no equation of propositions or of proofs.
        if self.type_level(of)?.is_none() {
            return Ok(());
        }
        if args.len() == 3 {
            let class = self.mk_app_m("Preorder", &[of])?;
            if self.m.synth_instance(class)?.is_none() {
                return Ok(());
            }
        }
        // `addType`.
        let mut at = None;
        for i in 0..facts.types.len() {
            let known = facts.types[i].0;
            if self.with_transparency(T::Instances, |me| me.m.is_def_eq(of, known))? {
                at = Some(i);
                break;
            }
        }
        let at = at.unwrap_or_else(|| {
            facts.types.push((of, Vec::new()));
            facts.types.len() - 1
        });
        let (a, b) = (args[args.len() - 2], args[args.len() - 1]);
        let a = self.order_atom(facts, at, a)?;
        let b = self.order_atom(facts, at, b)?;
        facts.types[at].1.push(make(a, b, h));
        Ok(())
    }

    /// The head of a proposition and its arguments, seen through reducible definitions but for `≠`, one itself.
    fn order_shape(&mut self, p: Expr) -> R<(String, Vec<Expr>)> {
        let p = self.m.instantiate_mvars(p);
        let (head, args) = self.head_name_args(p);
        if matches!(head.as_str(), "Eq" | "Ne" | "LE.le" | "LT.lt" | "Not" | "And" | "Exists") {
            return Ok((head, args));
        }
        let p = self.m.whnf_r(p)?;
        Ok(self.head_name_args(p))
    }

    /// The `u` of a type in `Type u`.
    fn type_level(&mut self, ty: Expr) -> R<Option<Level>> {
        let u = self.m.get_level(ty)?;
        let u = self.m.instantiate_level(u);
        Ok(self.level_dec(u))
    }

    /// `addAtom`.
    fn order_atom(&mut self, facts: &mut Facts, at: usize, x: Expr) -> R<usize> {
        let (i, x) = self.add_atom(&mut facts.atoms, x)?;
        if i < facts.list.len() {
            return Ok(i);
        }
        facts.list.push(x);
        let y = self.m.instantiate_mvars(x);
        let y = self.m.whnf_r(y)?;
        let (head, args) = self.head_name_args(y);
        match (head.as_str(), &args[..]) {
            ("Top.top", &[_, inst]) if self.order_inst(inst, "OrderTop.toTop")? => facts.types[at].1.push(Fact::Top(i)),
            ("Bot.bot", &[_, inst]) if self.order_inst(inst, "OrderBot.toBot")? => facts.types[at].1.push(Fact::Bot(i)),
            ("Max.max", &[_, inst, a, b]) if self.order_inst(inst, "SemilatticeSup.toMax")? => {
                let (a, b) = (self.order_atom(facts, at, a)?, self.order_atom(facts, at, b)?);
                facts.types[at].1.push(Fact::Sup(a, b, i));
            }
            ("Min.min", &[_, inst, a, b]) if self.order_inst(inst, "SemilatticeInf.toMin")? => {
                let (a, b) = (self.order_atom(facts, at, a)?, self.order_atom(facts, at, b)?);
                facts.types[at].1.push(Fact::Inf(a, b, i));
            }
            _ => {}
        }
        Ok(i)
    }

    /// Whether the instance is one by the projection `proj`, up to unification as the pattern of a quotation has it.
    fn order_inst(&mut self, inst: Expr, proj: &str) -> R<bool> {
        let ty = self.m.infer(inst)?;
        let (_, args) = self.head_name_args(ty);
        let Some(&of) = args.first() else { return Ok(false) };
        let Some(u) = self.type_level(of)? else { return Ok(false) };
        let made = self.observing(|me| {
            let mut e = me.mk_const_app(proj, &[u], &[of]);
            loop {
                let ty = me.m.infer(e)?;
                let ty = me.m.whnf_r(ty)?;
                let E::Pi(_, _, t, _) = me.m.st_ref().get(ty) else { break };
                let hole = me.m.new_mvar(t, MKind::Natural);
                e = me.m.st().apps(e, &[hole]);
            }
            if me.with_transparency(T::Reducible, |me| me.m.is_def_eq(e, inst))? { Ok(()) } else { err("another instance") }
        })?;
        Ok(made.is_some())
    }

    /// `findBestOrderInstance`.
    fn order_kind(&mut self, ty: Expr) -> R<Option<Kind>> {
        for (class, kind) in [("LinearOrder", Kind::Linear), ("PartialOrder", Kind::Partial), ("Preorder", Kind::Pre)] {
            let class = self.mk_app_m(class, &[ty])?;
            if self.m.synth_instance(class)?.is_some() {
                return Ok(Some(kind));
            }
        }
        Ok(None)
    }

    /// `replaceBotTop`.
    fn order_bounds(&mut self, facts: &Facts, raw: Vec<Fact>) -> R<Vec<Fact>> {
        let mut out = Vec::new();
        for f in raw {
            let (of, top) = match f {
                Fact::Top(i) => (i, true),
                Fact::Bot(i) => (i, false),
                f => {
                    out.push(f);
                    continue;
                }
            };
            let ty = self.m.infer(facts.list[of])?;
            for (i, &atom) in facts.list.iter().enumerate() {
                let its = self.m.infer(atom)?;
                if i == of || !self.with_transparency(T::Reducible, |me| me.m.is_def_eq(ty, its))? {
                    continue;
                }
                let lemma = self.m.n(if top { "le_top" } else { "bot_le" });
                let p = self.mk_app_opt_m(lemma, &[None, None, None, Some(atom)])?;
                out.push(if top { Fact::Le(i, of, p) } else { Fact::Le(of, i, p) });
            }
        }
        Ok(out)
    }

    /// `preprocessFacts`.
    fn order_preprocess(&mut self, facts: &Facts, raw: &[Fact], kind: Kind) -> R<Vec<Fact>> {
        let mut out = Vec::new();
        for &f in raw {
            match f {
                Fact::Lt(a, b, p) if kind == Kind::Pre => {
                    out.push(Fact::Le(a, b, self.mk_app_m("le_of_lt", &[p])?));
                    out.push(Fact::Nle(b, a, self.mk_app_m("not_le_of_gt", &[p])?));
                }
                Fact::Lt(a, b, p) => {
                    out.push(Fact::Ne(a, b, self.mk_app_m("ne_of_lt", &[p])?));
                    out.push(Fact::Le(a, b, self.mk_app_m("le_of_lt", &[p])?));
                }
                Fact::Eq(a, b, p) => {
                    out.push(Fact::Le(a, b, self.mk_app_m("le_of_eq", &[p])?));
                    out.push(Fact::Le(b, a, self.mk_app_m("ge_of_eq", &[p])?));
                }
                Fact::Ne(..) if kind == Kind::Pre => {}
                Fact::Nle(a, b, p) if kind != Kind::Pre => {
                    out.push(Fact::Ne(a, b, self.mk_app_m("ne_of_not_le", &[p])?));
                    out.push(if kind == Kind::Linear {
                        Fact::Le(b, a, self.mk_app_m("le_of_not_ge", &[p])?)
                    } else {
                        Fact::Nlt(a, b, self.mk_app_m("Mathlib.Tactic.Order.not_lt_of_not_le", &[p])?)
                    });
                }
                Fact::Nlt(a, b, p) if kind == Kind::Linear => out.push(Fact::Le(b, a, self.mk_app_m("le_of_not_gt", &[p])?)),
                Fact::Sup(a, b, i) | Fact::Inf(a, b, i) if kind != Kind::Pre => {
                    let sup = matches!(f, Fact::Sup(..));
                    let args = [None, None, Some(facts.list[a]), Some(facts.list[b])];
                    for (x, lemma) in if sup { [(a, "le_sup_left"), (b, "le_sup_right")] } else { [(a, "inf_le_left"), (b, "inf_le_right")] } {
                        let lemma = self.m.n(lemma);
                        let p = self.mk_app_opt_m(lemma, &args)?;
                        out.push(if sup { Fact::Le(x, i, p) } else { Fact::Le(i, x, p) });
                    }
                    out.push(f);
                }
                f => out.push(f),
            }
        }
        Ok(out)
    }

    /// `buildTransitiveLeProof`: a proof of `s ≤ t` by a path of the graph.
    fn order_le(&mut self, facts: &Facts, graph: &Graph, s: usize, t: usize) -> R<Option<Expr>> {
        // The path first, in the order of a search in depth; then its proof, from the end.
        fn path(graph: &Graph, v: usize, t: usize, seen: &mut FxHashSet<usize>, out: &mut Vec<Expr>) -> bool {
            seen.insert(v);
            if v == t {
                return true;
            }
            for &(u, p) in graph.get(&v).into_iter().flatten() {
                if !seen.contains(&u) {
                    out.push(p);
                    if path(graph, u, t, seen, out) {
                        return true;
                    }
                    out.pop();
                }
            }
            false
        }
        let mut edges = Vec::new();
        if !path(graph, s, t, &mut FxHashSet::default(), &mut edges) {
            return Ok(None);
        }
        let Some(mut p) = edges.pop() else { return Ok(Some(self.mk_app_m("le_refl", &[facts.list[t]])?)) };
        while let Some(q) = edges.pop() {
            p = self.mk_app_m("le_trans", &[q, p])?;
        }
        Ok(Some(p))
    }

    /// `updateGraphWithNltInfSup`.
    fn order_grow(&mut self, facts: &Facts, graph: &mut Graph, all: &[Fact]) -> R<()> {
        let mut vertices: Vec<usize> = graph.iter().flat_map(|(&v, es)| std::iter::once(v).chain(es.iter().map(|e| e.0))).collect();
        vertices.sort_unstable();
        vertices.dedup();
        let mut used = FxHashSet::default();
        loop {
            let mut changed = false;
            for (i, f) in all.iter().enumerate() {
                match *f {
                    Fact::Nlt(a, b, p) if !used.contains(&i) => {
                        let Some(q) = self.order_le(facts, graph, a, b)? else { continue };
                        let p = self.mk_app_m("Mathlib.Tactic.Order.le_of_not_lt_le", &[p, q])?;
                        graph.entry(b).or_default().push((a, p));
                        used.insert(i);
                        changed = true;
                    }
                    Fact::Sup(a, b, s) => {
                        for &v in &vertices {
                            let Some(p) = self.order_le(facts, graph, a, v)? else { continue };
                            let Some(q) = self.order_le(facts, graph, b, v)? else { continue };
                            if self.order_le(facts, graph, s, v)?.is_none() {
                                let p = self.mk_app_m("sup_le", &[p, q])?;
                                graph.entry(s).or_default().push((v, p));
                                changed = true;
                            }
                        }
                    }
                    Fact::Inf(a, b, s) => {
                        for &v in &vertices {
                            let Some(p) = self.order_le(facts, graph, v, a)? else { continue };
                            let Some(q) = self.order_le(facts, graph, v, b)? else { continue };
                            if self.order_le(facts, graph, v, s)?.is_none() {
                                let p = self.mk_app_m("le_inf", &[p, q])?;
                                graph.entry(v).or_default().push((s, p));
                                changed = true;
                            }
                        }
                    }
                    _ => {}
                }
            }
            if !changed {
                return Ok(());
            }
        }
    }

    /// `findContradictionWithNle` of a preorder, `findContradictionWithNe` of the others.
    fn order_contradiction(&mut self, facts: &Facts, graph: &Graph, all: &[Fact], kind: Kind) -> R<Option<Expr>> {
        for &f in all {
            match f {
                Fact::Nle(a, b, p) if kind == Kind::Pre => {
                    if let Some(q) = self.order_le(facts, graph, a, b)? {
                        return Ok(Some(self.m.st().apps(p, &[q])));
                    }
                }
                Fact::Ne(a, b, p) if kind != Kind::Pre => {
                    let eq = if a == b {
                        self.mk_app_m("Eq.refl", &[facts.list[a]])?
                    } else {
                        let Some(q) = self.order_le(facts, graph, a, b)? else { continue };
                        let Some(r) = self.order_le(facts, graph, b, a)? else { continue };
                        self.mk_app_m("le_antisymm", &[q, r])?
                    };
                    return Ok(Some(self.m.st().apps(p, &[eq])));
                }
                _ => {}
            }
        }
        Ok(None)
    }
}
