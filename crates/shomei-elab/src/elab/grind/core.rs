//! Adding equalities and facts to a branch: merging classes, and the queue of what follows from a merge (Lean's
//! `Grind/Core.lean`, `Beta.lean`, `Diseq.lean`).
#![forbid(unsafe_code)]
use super::{CKey, Goal, Grind, Head, NewFact, Node, Prf, Solver, SOLVERS, Todo};
use crate::core::Core;
use crate::elab::Elab;
use crate::expr::{E, Expr};
use crate::meta::{R, Transparency as T};
use std::sync::Arc;

/// What merging two classes leaves to tell the solvers (`PendingSolverPropagations`).
enum Pending {
    Eq(Solver, Expr, Expr),
    Diseqs(Solver, Arc<Vec<Expr>>),
}

impl<C: Core> Elab<C> {
    // Queueing.

    pub(super) fn gr_push_eq_core(&mut self, g: &mut Grind, lhs: Expr, rhs: Expr, proof: Prf, heq: bool) {
        g.g.todo.push(Todo::Eq { lhs, rhs, proof, heq });
    }

    pub(super) fn gr_push_eq(&mut self, g: &mut Grind, lhs: Expr, rhs: Expr, proof: Expr) {
        self.gr_push_eq_core(g, lhs, rhs, Prf::Term(proof, false), false);
    }

    pub(super) fn gr_push_heq(&mut self, g: &mut Grind, lhs: Expr, rhs: Expr, proof: Expr) {
        self.gr_push_eq_core(g, lhs, rhs, Prf::Term(proof, true), true);
    }

    pub(super) fn gr_push_true(&mut self, g: &mut Grind, a: Expr, proof: Expr) {
        let t = g.sym.shared.true_;
        self.gr_push_eq(g, a, t, proof);
    }

    pub(super) fn gr_push_false(&mut self, g: &mut Grind, a: Expr, proof: Expr) {
        let f = g.sym.shared.false_;
        self.gr_push_eq(g, a, f, proof);
    }

    pub(super) fn gr_push_btrue(&mut self, g: &mut Grind, a: Expr, proof: Expr) {
        let t = g.sym.shared.btrue;
        self.gr_push_eq(g, a, t, proof);
    }

    pub(super) fn gr_push_bfalse(&mut self, g: &mut Grind, a: Expr, proof: Expr) {
        let f = g.sym.shared.bfalse;
        self.gr_push_eq(g, a, f, proof);
    }

    /// `addNewRawFact`.
    pub(super) fn gr_new_fact(&mut self, g: &mut Grind, proof: Expr, prop: Expr, generation: u32) {
        g.g.new_facts.push_back(NewFact { proof, prop, generation });
    }

    /// `pushNewFact'`: a fact normalized, then queued.
    pub(super) fn gr_push_new_fact(&mut self, g: &mut Grind, prop: Expr, proof: Expr, generation: u32) -> R<()> {
        let r = self.gr_preprocess(g, prop)?;
        let proof = match r.proof {
            Some(h) => self.mk_const_app("Eq.mp", &[crate::level::LevelStore::ZERO], &[prop, r.expr, h, proof]),
            None => proof,
        };
        g.g.todo.push(Todo::Fact { prop: r.expr, proof, generation });
        Ok(())
    }

    // Queries.

    pub(super) fn gr_is_true(&self, g: &Grind, e: Expr) -> bool {
        g.g.root(e) == g.sym.shared.true_
    }
    pub(super) fn gr_is_false(&self, g: &Grind, e: Expr) -> bool {
        g.g.root(e) == g.sym.shared.false_
    }
    pub(super) fn gr_is_btrue(&self, g: &Grind, e: Expr) -> bool {
        g.g.root(e) == g.sym.shared.btrue
    }
    pub(super) fn gr_is_bfalse(&self, g: &Grind, e: Expr) -> bool {
        g.g.root(e) == g.sym.shared.bfalse
    }

    /// `getDiseqFor?`: an equality between the classes of `a` and `b` known to be false.
    pub(super) fn gr_diseq(&self, g: &Grind, a: Expr, b: Expr) -> Option<Expr> {
        let e = *g.g.congr.get(&eq_key(&g.g, a, b))?;
        self.gr_is_false(g, e).then_some(e)
    }

    /// `mkDiseqProofUsing`: a proof of `a ≠ b` from the equality `eq` between their classes, known to be false.
    pub(super) fn gr_diseq_proof_using(&mut self, g: &mut Grind, a: Expr, b: Expr, eq: Expr) -> R<Expr> {
        let Some((alpha, c, d)) = self.eq_args(eq) else { return crate::meta::err("`grind` internal error, equality expected") };
        let u = self.gr_level(g, alpha)?;
        let h = self.gr_false_proof(g, eq)?;
        let h = self.mk_const_app("of_eq_false", &[], &[eq, h]);
        let (c, d, h) = if g.g.eqv(a, c) && g.g.eqv(b, d) {
            (c, d, h)
        } else {
            let h = self.mk_const_app("Ne.symm", &[u], &[alpha, c, d, h]);
            (d, c, h)
        };
        let h = if a == c {
            h
        } else {
            let p = self.gr_eq_proof(g, a, c)?;
            self.mk_const_app("Lean.Grind.ne_of_ne_of_eq_left", &[u], &[alpha, a, c, d, p, h])
        };
        if b == d {
            return Ok(h);
        }
        let p = self.gr_eq_proof(g, b, d)?;
        Ok(self.mk_const_app("Lean.Grind.ne_of_ne_of_eq_right", &[u], &[alpha, b, a, d, p, h]))
    }

    /// `mkDiseqProof?`.
    pub(super) fn gr_diseq_proof(&mut self, g: &mut Grind, a: Expr, b: Expr) -> R<Option<Expr>> {
        match self.gr_diseq(g, a, b) {
            Some(eq) => self.gr_diseq_proof_using(g, a, b, eq).map(Some),
            None => Ok(None),
        }
    }

    /// `forEachDiseq`: the sides of the equalities among `parents` known to be false.
    fn gr_diseqs_in(&self, g: &Grind, parents: &[Expr]) -> Vec<(Expr, Expr)> {
        let mut r = Vec::new();
        for &p in parents {
            let Some((_, b, c)) = self.eq_args(p) else { continue };
            if self.gr_is_false(g, p) {
                if g.g.eqv(b, c) {
                    return r;
                }
                r.push((b, c));
            }
        }
        r
    }

    // Parents.

    pub(super) fn gr_register_parent(&mut self, g: &mut Grind, parent: Expr, child: Expr) {
        let root = g.g.root(child);
        insert_parent(&mut g.g, root, parent);
    }

    /// Whether congruence looks at a parent (`isCongrRelevant`).
    fn gr_congr_relevant(&self, g: &Grind, parent: Expr) -> bool {
        match self.m.st_ref().get(parent) {
            E::App(..) => !self.m.st_ref().is_app_of(parent, g.n.match_cond, 1),
            E::Pi(_, _, _, b) => !self.has_loose(b),
            _ => false,
        }
    }

    // The congruence table.

    pub(super) fn gr_key(&self, g: &Grind, e: Expr) -> CKey {
        let st = self.m.st_ref();
        if let E::Pi(_, _, d, b) = st.get(e) {
            return CKey::Arrow(g.g.root(d), g.g.root(b));
        }
        let (h, n) = st.app_head(e);
        if let E::Const(c, _) = st.get(h) {
            if n == 2 && (c == g.n.nested_proof || c == g.n.nested_decidable) {
                let p = g.g.root(st.app_arg(e, 0));
                return if c == g.n.nested_proof { CKey::Proof(p) } else { CKey::Decidable(p) };
            }
            if n == 3 && c == self.m.k().eq {
                let a = st.app_args(e).1;
                return eq_key(&g.g, a[1], a[2]);
            }
        }
        let E::App(f, a) = st.get(e) else { return CKey::Leaf(g.g.root(e)) };
        if g.g.node(e).is_some_and(|n| n.fun_cc) {
            return CKey::FunCC(g.g.root(f), g.g.root(a));
        }
        let mut parts = Vec::with_capacity(n as usize + 1);
        let mut cur = e;
        while let E::App(f, a) = st.get(cur) {
            parts.push(g.g.root(a));
            cur = f;
        }
        parts.push(g.g.root(cur));
        CKey::App(parts.into())
    }

    fn gr_remove_parents(&mut self, g: &mut Grind, root: Expr) -> Arc<Vec<Expr>> {
        let parents = g.g.parents_of(root);
        for &p in parents.iter() {
            if self.gr_congr_relevant(g, p) && g.g.is_congr_root(p) {
                let k = self.gr_key(g, p);
                g.g.congr.remove(&k);
            }
        }
        parents
    }

    fn gr_reinsert_parents(&mut self, g: &mut Grind, parents: &[Expr]) -> R<()> {
        for &p in parents {
            if self.gr_congr_relevant(g, p) && g.g.is_congr_root(p) {
                self.gr_add_congr(g, p)?;
            }
        }
        Ok(())
    }

    // Closing.

    /// `closeGoal`: the branch is refuted by `proof : False`.
    pub(super) fn gr_close(&mut self, g: &mut Grind, proof: Expr) -> R<()> {
        g.g.inconsistent = true;
        if !self.m.is_assigned(g.g.mvar) {
            let target = self.goal_type(g.g.mvar);
            let f = g.sym.shared.false_;
            let v = if self.is_false(target) {
                self.mk_const_app("id", &[crate::level::LevelStore::ZERO], &[f, proof])
            } else {
                let u = self.m.get_level(target)?;
                self.mk_const_app("False.elim", &[u], &[target, proof])
            };
            self.m.assign(g.g.mvar, v);
        }
        Ok(())
    }

    fn gr_close_true_eq_false(&mut self, g: &mut Grind) -> R<()> {
        let (t, f) = (g.sym.shared.true_, g.sym.shared.false_);
        let h = self.gr_eq_proof(g, t, f)?;
        let intro = self.mk_const_app("True.intro", &[], &[]);
        let p = self.mk_const_app("Eq.mp", &[crate::level::LevelStore::ZERO], &[t, f, h, intro]);
        self.gr_close(g, p)
    }

    /// Two different values are equal.
    fn gr_close_values(&mut self, g: &mut Grind, lhs: Expr, rhs: Expr) -> R<()> {
        let p = self.gr_eq(g, lhs, rhs)?;
        let hp = self.gr_eq_proof(g, lhs, rhs)?;
        let d = self.mk_const_app("Decidable", &[], &[p]);
        let Some(inst) = self.m.synth_instance(d)? else { return crate::meta::err("failed to synthesize a `Decidable` instance") };
        let b = self.mk_const_app("Bool.false", &[], &[]);
        let bool_ = self.mk_const_app("Bool", &[], &[]);
        let one = self.m.st().lv.of_nat(1);
        let refl = self.mk_const_app("Eq.refl", &[one], &[bool_, b]);
        let ne = self.mk_const_app("eq_false_of_decide", &[], &[p, inst, refl]);
        let f = g.sym.shared.false_;
        let q = self.mk_const_app("Eq.mp", &[crate::level::LevelStore::ZERO], &[p, f, ne, hp]);
        self.gr_close(g, q)
    }

    // Beta.

    /// The abstractions in the class of the root `n` (`getEqcLambdas`).
    pub(super) fn gr_lambdas(&self, g: &Grind, n: &Node) -> Vec<Expr> {
        if !n.has_lambdas {
            return Vec::new();
        }
        g.g.eqc(n.this).into_iter().filter(|&e| matches!(self.m.st_ref().get(e), E::Lam(..))).collect()
    }

    /// `getFnRoots`: the roots of the heads of the terms of a class.
    fn gr_fn_roots(&self, g: &Grind, e: Expr) -> Vec<Expr> {
        let mut r = Vec::new();
        for x in g.g.eqc(e) {
            let f = g.g.root(self.m.st_ref().app_fn(x));
            if !r.contains(&f) {
                r.push(f);
            }
        }
        r
    }

    /// `propagateBetaEqs`: `f args`, whose `f` is equal to the abstractions `lams`, equals each of them applied.
    fn gr_beta_eqs(&mut self, g: &mut Grind, lams: &[Expr], f: Expr, args: &[Expr]) -> R<()> {
        if args.is_empty() {
            return Ok(());
        }
        for &lam in lams {
            let rhs = self.m.st().beta(lam, args);
            if matches!(self.m.st_ref().get(rhs), E::Lam(..)) {
                continue;
            }
            let gen_ = args.iter().map(|&a| g.g.generation(a)).fold(g.g.generation(lam).max(g.g.generation(f)), u32::max) + 1;
            if gen_ >= g.cfg.gen_ {
                return Ok(());
            }
            let lhs = self.m.st().apps(f, args);
            if self.gr_same_type(g, f, lam)? {
                let mut h = self.gr_eq_proof(g, f, lam)?;
                for &a in args {
                    h = self.mk_congr_fun(h, a)?;
                }
                let eq = self.gr_mk_eq(lhs, rhs)?;
                self.gr_new_fact(g, h, eq, gen_);
            }
        }
        Ok(())
    }

    /// `mkEq` of terms that are not shared.
    pub(super) fn gr_mk_eq(&mut self, a: Expr, b: Expr) -> R<Expr> {
        let t = self.m.infer(a)?;
        let u = self.m.get_level(t)?;
        Ok(self.mk_const_app("Eq", &[u], &[t, a, b]))
    }

    fn gr_propagate_beta(&mut self, g: &mut Grind, lams: &[Expr], fns: &[Expr]) -> R<()> {
        let Some(&last) = lams.last() else { return Ok(()) };
        let root = g.g.root(last);
        for &f in fns {
            for &parent in g.g.parents_of(f).iter() {
                let mut args = Vec::new();
                let mut cur = parent;
                loop {
                    if g.g.eqv(cur, root) {
                        let a: Vec<Expr> = args.iter().rev().copied().collect();
                        self.gr_beta_eqs(g, lams, cur, &a)?;
                    }
                    let E::App(f, a) = self.m.st_ref().get(cur) else { break };
                    let gen_ = g.g.generation(parent);
                    self.gr_internalize(g, cur, gen_, None)?;
                    args.push(a);
                    cur = f;
                }
            }
        }
        Ok(())
    }

    /// `propagateBetaForNewApp`.
    pub(super) fn gr_beta_new_app(&mut self, g: &mut Grind, e: Expr) -> R<()> {
        let mut cur = e;
        let mut target = false;
        while let E::App(f, _) = self.m.st_ref().get(cur) {
            if g.g.has(f) && g.g.root_node(f).has_lambdas {
                target = true;
                break;
            }
            cur = f;
        }
        if !target {
            return Ok(());
        }
        let (mut cur, mut args) = (e, Vec::new());
        loop {
            if !args.is_empty() && g.g.has(cur) {
                let root = g.g.root_node(cur);
                if root.has_lambdas {
                    let lams = self.gr_lambdas(g, &root);
                    let a: Vec<Expr> = args.iter().rev().copied().collect();
                    self.gr_beta_eqs(g, &lams, cur, &a)?;
                }
            }
            let E::App(f, a) = self.m.st_ref().get(cur) else { return Ok(()) };
            cur = f;
            args.push(a);
        }
    }

    /// `propagateUnitConstFuns`: constant functions over an inhabited type that are equal have equal values.
    fn gr_unit_const_funs(&mut self, g: &mut Grind, l1: &[Expr], l2: &[Expr]) -> R<()> {
        if l1.is_empty() || l2.is_empty() {
            return Ok(());
        }
        for &lam in l1 {
            let E::Lam(_, _, d1, b1) = self.m.st_ref().get(lam) else { continue };
            let u = self.gr_level(g, d1)?;
            let inh = self.mk_const_app("Inhabited", &[u], &[d1]);
            let Some(inst) = self.gr_synth(g, inh)? else { continue };
            let target = if !self.has_loose(b1) {
                true
            } else {
                let sub = self.mk_const_app("Subsingleton", &[u], &[d1]);
                self.gr_synth(g, sub)?.is_some()
            };
            if !target {
                continue;
            }
            let b2 = l2.iter().find_map(|&l| match self.m.st_ref().get(l) {
                E::Lam(_, _, d, b) if d == d1 => Some(b),
                _ => None,
            });
            let Some(b2) = b2 else { continue };
            let val = self.mk_const_app("Inhabited.default", &[u], &[d1, inst]);
            let val = self.gr_preprocess_light(g, val)?;
            let lhs = self.m.st().instantiate1(b1, val);
            let rhs = self.m.st().instantiate1(b2, val);
            let h = self.gr_eq_proof(g, l1[0], l2[0])?;
            let h = self.mk_congr_fun(h, val)?;
            let p = self.gr_mk_eq(lhs, rhs)?;
            let h = self.mk_const_app("id", &[crate::level::LevelStore::ZERO], &[p, h]);
            self.gr_push_new_fact(g, p, h, 0)?;
        }
        Ok(())
    }

    // Merging.

    fn gr_invert_trans(&mut self, g: &mut Grind, e: Expr) {
        let (mut cur, mut flipped, mut target) = (e, false, None);
        loop {
            let n = g.g.nodes.get_mut(&cur).expect("a node of the class");
            let (old_target, old_flipped) = (n.target, n.flipped);
            n.target = target;
            n.flipped = flipped;
            let Some((next, proof)) = old_target else { return };
            target = Some((cur, proof));
            flipped = !old_flipped;
            cur = next;
        }
    }

    fn gr_update_mt(&mut self, g: &mut Grind, root: Expr) {
        let gmt = g.g.ematch.gmt;
        let mut stack = vec![root];
        while let Some(r) = stack.pop() {
            for &p in g.g.parents_of(r).iter() {
                if let Some(n) = g.g.nodes.get_mut(&p)
                    && n.mt < gmt
                {
                    n.mt = gmt;
                    stack.push(p);
                }
            }
        }
    }

    fn gr_add_eq_step(&mut self, g: &mut Grind, lhs: Expr, rhs: Expr, proof: Prf, heq: bool) -> R<()> {
        let (ln, rn) = (g.g.n(lhs), g.g.n(rhs));
        if ln.root == rn.root {
            return Ok(());
        }
        let (lr, rr) = (g.g.n(ln.root), g.g.n(rn.root));
        let (mut values, mut true_false) = (false, false);
        if lr.interpreted && rr.interpreted {
            let t = g.sym.shared.true_;
            if ln.root == t || rn.root == t {
                g.g.inconsistent = true;
                true_false = true;
            } else {
                let has_heq = heq || lr.heq_proofs || rr.heq_proofs;
                values = !has_heq || self.gr_same_type(g, lr.this, rr.this)?;
            }
        }
        if (lr.interpreted && !rr.interpreted) || (lr.ctor && !rr.ctor) || (lr.size > rr.size && !rr.interpreted && !rr.ctor) {
            self.gr_merge(g, rhs, lhs, rn, ln, rr, lr, true, proof, heq)?;
        } else {
            self.gr_merge(g, lhs, rhs, ln, rn, lr, rr, false, proof, heq)?;
        }
        if true_false && !self.m.is_assigned(g.g.mvar) {
            self.gr_close_true_eq_false(g)?;
        }
        if !g.g.inconsistent && lr.ctor && rr.ctor {
            self.gr_propagate_ctor(g, lr.this, rr.this)?;
        }
        if !g.g.inconsistent && values {
            self.gr_close_values(g, lr.this, rr.this)?;
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn gr_merge(&mut self, g: &mut Grind, lhs: Expr, rhs: Expr, ln: Node, rn: Node, lr: Node, rr: Node, flipped: bool, proof: Prf, heq: bool) -> R<()> {
        self.gr_invert_trans(g, lhs);
        {
            // Lean writes the node back as it was read, with the new edge.
            let n = g.g.nodes.get_mut(&lhs).expect("a node of the class");
            *n = Node { target: Some((rhs, proof)), flipped, ..ln };
        }
        let lams1 = self.gr_lambdas(g, &lr);
        let lams2 = self.gr_lambdas(g, &rr);
        let fns1 = if lams1.is_empty() { Vec::new() } else { self.gr_fn_roots(g, rr.this) };
        let fns2 = if lams2.is_empty() { Vec::new() } else { self.gr_fn_roots(g, lr.this) };
        let parents = self.gr_remove_parents(g, lr.this);
        self.gr_update_roots(g, lhs, rn.root);
        self.gr_reinsert_parents(g, &parents)?;
        let down = g.g.eqc(lhs);
        g.g.nodes.get_mut(&ln.root).expect("a root").next = rr.next;
        {
            // Lean writes the root back as it was read before the parents were reinserted.
            let n = g.g.nodes.get_mut(&rn.root).expect("a root");
            *n = Node {
                next: lr.next,
                size: rr.size + lr.size,
                has_lambdas: rr.has_lambdas || lr.has_lambdas,
                heq_proofs: heq || rr.heq_proofs || lr.heq_proofs,
                ..rr
            };
        }
        self.gr_propagate_beta(g, &lams1, &fns1)?;
        self.gr_propagate_beta(g, &lams2, &fns2)?;
        let pending = self.gr_merge_terms(g, &rr, &lr);
        g.g.parents.remove(&lr.this);
        for &p in parents.iter() {
            insert_parent(&mut g.g, rn.root, p);
        }
        if !g.g.inconsistent {
            self.gr_update_mt(g, rr.this);
        }
        if g.g.inconsistent {
            return Ok(());
        }
        for &p in parents.iter() {
            self.gr_propagate_up(g, p)?;
        }
        for &e in &down {
            self.gr_propagate_down(g, e)?;
        }
        self.gr_unit_const_funs(g, &lams1, &lams2)?;
        for p in pending {
            match p {
                Pending::Eq(s, a, b) => {
                    let root = g.g.root_node(a);
                    if !root.heq_proofs || self.gr_same_type(g, a, b)? {
                        self.gr_solver_eq(g, s, a, b)?;
                    }
                }
                Pending::Diseqs(s, ps) => {
                    for (a, b) in self.gr_diseqs_in(g, &ps) {
                        if let (Some(x), Some(y)) = (g.g.root_node(a).terms[s as usize], g.g.root_node(b).terms[s as usize]) {
                            self.gr_solver_diseq(g, s, x, y)?;
                        }
                    }
                }
            }
        }
        if rn.root == g.sym.shared.true_ && !g.g.inconsistent && !g.g.ematch.delayed.is_empty() {
            for &e in &down {
                if let Some(ds) = g.g.ematch.delayed.remove(&e) {
                    for d in ds {
                        self.gr_add_instance(g, d.thm, d.proof, d.prop, d.generation, d.guards)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn gr_update_roots(&mut self, g: &mut Grind, lhs: Expr, root: Expr) {
        let is_false = root == g.sym.shared.false_;
        let f = g.sym.shared.false_;
        for e in g.g.eqc(lhs) {
            let n = g.g.nodes.get_mut(&e).expect("a node of the class");
            n.root = root;
            let congr_root = n.congr == e;
            if is_false && !congr_root && self.eq_args(e).is_some() {
                let k = self.gr_key(g, e);
                if let Some(&x) = g.g.congr.get(&k)
                    && x != f
                    && g.g.root(x) != f
                {
                    g.g.congr.insert(k, e);
                    g.g.nodes.get_mut(&e).expect("a node").congr = e;
                    if let Some(n) = g.g.nodes.get_mut(&x) {
                        n.congr = e;
                    }
                }
            }
        }
    }

    /// `Solvers.mergeTerms`.
    fn gr_merge_terms(&mut self, g: &mut Grind, rr: &Node, lr: &Node) -> Vec<Pending> {
        let mut out = Vec::new();
        let mut terms = rr.terms;
        for s in SOLVERS {
            let i = s as usize;
            match (rr.terms[i], lr.terms[i]) {
                (None, None) => {}
                (None, Some(t)) => {
                    terms[i] = Some(t);
                    out.push(Pending::Diseqs(s, g.g.parents_of(rr.this)));
                }
                (Some(_), None) => out.push(Pending::Diseqs(s, g.g.parents_of(lr.this))),
                (Some(r), Some(l)) => out.push(Pending::Eq(s, l, r)),
            }
        }
        g.g.nodes.get_mut(&rr.this).expect("a root").terms = terms;
        out
    }

    /// `SolverExtension.markTerm`: `e` is a term of the solver `s`.
    pub(super) fn gr_mark_term(&mut self, g: &mut Grind, s: Solver, e: Expr) -> R<()> {
        let root = g.g.root_node(e);
        if let Some(t) = root.terms[s as usize] {
            if !root.heq_proofs || self.gr_same_type(g, e, t)? {
                g.g.todo.push(Todo::SolverEq(s, e, t));
            }
            return Ok(());
        }
        g.g.nodes.get_mut(&root.this).expect("a root").terms[s as usize] = Some(e);
        let ps = g.g.parents_of(root.this);
        for (a, b) in self.gr_diseqs_in(g, &ps) {
            if let (Some(x), Some(y)) = (g.g.root_node(a).terms[s as usize], g.g.root_node(b).terms[s as usize]) {
                g.g.todo.push(Todo::SolverDiseq(s, x, y));
            }
        }
        Ok(())
    }

    /// `Solvers.propagateDiseqs`.
    pub(super) fn gr_propagate_diseqs(&mut self, g: &mut Grind, lhs: Expr, rhs: Expr) -> R<()> {
        let (a, b) = (g.g.root_node(lhs).terms, g.g.root_node(rhs).terms);
        for s in SOLVERS {
            if let (Some(x), Some(y)) = (a[s as usize], b[s as usize]) {
                self.gr_solver_diseq(g, s, x, y)?;
            }
        }
        Ok(())
    }

    // Facts.

    /// `processToDo`.
    pub(super) fn gr_process(&mut self, g: &mut Grind) -> R<()> {
        loop {
            if g.g.inconsistent {
                g.g.todo.clear();
                return Ok(());
            }
            if !self.m.check_system() {
                return Err(self.m.limit_error("grind"));
            }
            let Some(t) = g.g.todo.pop() else { return Ok(()) };
            match t {
                Todo::Eq { lhs, rhs, proof, heq } => self.gr_add_eq_step(g, lhs, rhs, proof, heq)?,
                Todo::Fact { prop, proof, generation } => self.gr_add_fact_step(g, prop, proof, generation)?,
                Todo::PropagateUp(e) => self.gr_propagate_up(g, e)?,
                Todo::SolverEq(s, a, b) => self.gr_solver_eq(g, s, a, b)?,
                Todo::SolverDiseq(s, a, b) => self.gr_solver_diseq(g, s, a, b)?,
            }
        }
    }

    fn gr_add_eq(&mut self, g: &mut Grind, lhs: Expr, rhs: Expr, proof: Prf, heq: bool) -> R<()> {
        self.gr_add_eq_step(g, lhs, rhs, proof, heq)?;
        self.gr_process(g)
    }

    fn gr_add_fact_step(&mut self, g: &mut Grind, fact: Expr, proof: Expr, gen_: u32) -> R<()> {
        let (p, neg) = match self.gr_args(fact, g.n.not, 1) {
            Some(a) => (a[0], true),
            None => (fact, false),
        };
        let sides = match self.eq_args(p) {
            Some((alpha, a, b)) if !self.is_prop_sort(alpha) => Some((a, b, false)),
            Some(_) => None,
            None => self.gr_args(p, g.n.heq, 4).map(|a| (a[1], a[3], true)),
        };
        let (t, f) = (g.sym.shared.true_, g.sym.shared.false_);
        if neg {
            self.gr_internalize(g, p, gen_, None)?;
            let h = self.mk_const_app("eq_false", &[], &[p, proof]);
            return self.gr_add_eq(g, p, f, Prf::Term(h, false), false);
        }
        if let Some((a, b, heq)) = sides {
            self.gr_internalize(g, a, gen_, Some(p))?;
            self.gr_internalize(g, b, gen_, Some(p))?;
            self.gr_solvers_internalize(g, p, None)?;
            return self.gr_add_eq(g, a, b, Prf::Term(proof, heq), heq);
        }
        self.gr_internalize(g, p, gen_, None)?;
        let h = self.mk_const_app("eq_true", &[], &[p, proof]);
        self.gr_add_eq(g, p, t, Prf::Term(h, false), false)
    }

    /// `addNewEq`.
    pub(super) fn gr_add_new_eq(&mut self, g: &mut Grind, lhs: Expr, rhs: Expr, proof: Expr, gen_: u32) -> R<()> {
        let eq = self.gr_eq(g, lhs, rhs)?;
        self.gr_internalize(g, lhs, gen_, Some(eq))?;
        self.gr_internalize(g, rhs, gen_, Some(eq))?;
        self.gr_add_eq(g, lhs, rhs, Prf::Term(proof, false), false)
    }

    /// `add`: a normalized fact with its proof.
    pub(super) fn gr_add(&mut self, g: &mut Grind, fact: Expr, proof: Expr, gen_: u32) -> R<()> {
        if fact == g.sym.shared.true_ || g.g.inconsistent {
            return Ok(());
        }
        self.gr_process(g)?;
        if g.g.inconsistent {
            return Ok(());
        }
        self.gr_add_fact_step(g, fact, proof, gen_)
    }

    /// Whether `e` is the sort of propositions.
    pub(super) fn is_prop_sort(&self, e: Expr) -> bool {
        matches!(self.m.st_ref().get(e), E::Sort(l) if l == crate::level::LevelStore::ZERO)
    }

    /// `getFunHeadIndex`'s applications of `e`'s head recorded with it.
    pub(super) fn gr_note_app(&mut self, g: &mut Grind, e: Expr) {
        let h = self.gr_head(e);
        g.g.indices.insert(h);
        Arc::make_mut(g.g.apps.entry(h).or_default()).push(e);
    }

    pub(super) fn gr_whnf_d(&mut self, e: Expr) -> R<Expr> {
        self.m.with_transparency(T::Default, |m| m.whnf(e))
    }

    /// A constant's index.
    pub(super) fn gr_found_const(&mut self, g: &mut Grind, c: crate::name::Name) {
        g.g.indices.insert(Head::Const(c));
    }
}

/// `ParentSet.insert` (`List.insert`): a parent not among them yet comes first.
fn insert_parent(g: &mut Goal, root: Expr, parent: Expr) {
    let ps = Arc::make_mut(g.parents.entry(root).or_default());
    if !ps.contains(&parent) {
        ps.insert(0, parent);
    }
}

pub(super) fn eq_key(g: &Goal, a: Expr, b: Expr) -> CKey {
    let (a, b) = (g.root(a), g.root(b));
    if a.0 <= b.0 { CKey::Eq(a, b) } else { CKey::Eq(b, a) }
}
