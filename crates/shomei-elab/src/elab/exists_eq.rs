//! Mathlib's simproc `existsAndEq` (`Mathlib/Tactic/Simproc/ExistsAndEq.lean`): `∃ a, P` where `P` has the conjunct
//! `a = a'` becomes `P` at `a'`, the quantifiers `a'` stands under moved to the front.
use super::Elab;
use super::goal::FVarSubst;
use super::simp::{SRes, Step};
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::level::Level;
use crate::meta::{MKind, R, err};
use crate::name::Name;

/// `GoTo`: a step of the path to the equation.
#[derive(Clone, Copy, PartialEq, Eq)]
enum GoTo {
    Left,
    Right,
    /// Into the type of a quantifier, which stays where it is.
    Type,
    /// Into the body of a quantifier, which moves to the front.
    Body,
}

/// `VarQ`: a variable of a quantifier on the path, with its type and the type's universe.
#[derive(Clone, Copy)]
struct Var {
    level: Level,
    ty: Expr,
    var: Expr,
}

/// What a proposition on the path is.
enum Shape {
    Eq(Expr, Expr),
    And(Expr, Expr),
    Exists(Level, Expr, Expr),
}

/// The end of [`Elab::ee_destruct`]: a proof of the goal from the leaves, and the equation with its type.
type Finish<'a, C> = &'a mut dyn FnMut(&mut Elab<C>, &[Expr], Expr, Expr) -> R<Expr>;

/// `Path.forResult`: the path in the result, whose quantifiers come first.
fn for_result(path: &[GoTo]) -> Vec<GoTo> {
    let (mut out, rest): (Vec<GoTo>, Vec<GoTo>) = path.iter().partition(|&&s| s == GoTo::Body);
    out.extend(rest);
    out
}

impl<C: Core> Elab<C> {
    fn ee_shape(&self, p: Expr) -> Option<Shape> {
        let st = self.m.st_ref();
        let mut p = p;
        while let E::MData(_, q) = st.get(p) {
            p = q;
        }
        let (f, args) = st.app_args(p);
        let E::Const(name, us) = st.get(f) else { return None };
        match (st.names.display(name).to_string().as_str(), args.as_slice()) {
            ("Eq", &[_, a, b]) => Some(Shape::Eq(a, b)),
            ("And", &[a, b]) => Some(Shape::And(a, b)),
            ("Exists", &[ty, body]) => Some(Shape::Exists(st.lv.list_get(us)[0], ty, body)),
            _ => None,
        }
    }

    fn ee_mentions(&mut self, e: Expr, a: Expr) -> bool {
        let E::FVar(x) = self.m.st_ref().get(a) else { return false };
        self.m.st().contains_fvar(e, x)
    }

    /// `eqDetermines`.
    fn ee_determines(&mut self, a: Expr, x: Expr, y: Expr) -> bool {
        a == x && !self.ee_mentions(y, a)
    }

    /// `findEqPath`, here on a body whose bound variables are loose.
    fn ee_path(&mut self, a: Expr, p: Expr) -> Option<Vec<GoTo>> {
        let (step, rest) = match self.ee_shape(p)? {
            Shape::Eq(x, y) => return (self.ee_determines(a, x, y) || self.ee_determines(a, y, x)).then(Vec::new),
            Shape::And(l, r) => match self.ee_path(a, l) {
                Some(path) => (GoTo::Left, path),
                None => (GoTo::Right, self.ee_path(a, r)?),
            },
            Shape::Exists(_, ty, body) => {
                if self.ee_mentions(ty, a) {
                    (GoTo::Type, self.ee_path(a, ty)?)
                } else {
                    let E::Lam(_, _, _, b) = self.m.st_ref().get(body) else { return None };
                    (GoTo::Body, self.ee_path(a, b)?)
                }
            }
        };
        let mut path = vec![step];
        path.extend(rest);
        Some(path)
    }

    fn ee_local(&mut self, ty: Expr) -> Expr {
        self.m.push_local(Name::ANON, ty, None, BI::Default, false)
    }

    fn ee_and_intro(&mut self, l: Expr, r: Expr, pl: Expr, pr: Expr) -> Expr {
        self.mk_const_app("And.intro", &[], &[l, r, pl, pr])
    }

    /// `proveFromHoisted`: `t` from `h : t2`, which is `t` without its quantifiers on the path.
    fn ee_from_hoisted(&mut self, t: Expr, t2: Expr, h: Expr, exs: &[Var], path: &[GoTo]) -> R<Expr> {
        if !path.contains(&GoTo::Body) {
            return Ok(h);
        }
        match (path[0], self.ee_shape(t), self.ee_shape(t2)) {
            (step @ (GoTo::Left | GoTo::Right), Some(Shape::And(l, r)), Some(Shape::And(l2, r2))) => {
                let left = self.mk_const_app("And.left", &[], &[l2, r2, h]);
                let right = self.mk_const_app("And.right", &[], &[l2, r2, h]);
                let (pl, pr) = if step == GoTo::Left {
                    (self.ee_from_hoisted(l, l2, left, exs, &path[1..])?, right)
                } else {
                    (left, self.ee_from_hoisted(r, r2, right, exs, &path[1..])?)
                };
                Ok(self.ee_and_intro(l, r, pl, pr))
            }
            (GoTo::Body, Some(Shape::Exists(u, ty, body)), _) => {
                let e = exs[0].var;
                let at = self.m.st().beta(body, &[e]);
                let proof = self.ee_from_hoisted(at, t2, h, &exs[1..], &path[1..])?;
                Ok(self.mk_const_app("Exists.intro", &[u], &[ty, body, e, proof]))
            }
            (GoTo::Type, Some(Shape::Exists(u, s, c)), Some(Shape::Exists(u2, s2, c2))) => {
                let saved = self.m.lctx();
                let k = self.ee_local(s2);
                let at = self.m.st().beta(c2, &[k]);
                let hc = self.ee_local(at);
                let w = self.ee_from_hoisted(s, s2, k, exs, &path[1..])?;
                let inner = self.mk_const_app("Exists.intro", &[u], &[s, c, w, hc]);
                let f = self.m.mk_lambda(&[k, hc], inner);
                self.m.set_lctx(saved);
                let f = f?;
                Ok(self.mk_const_app("Exists.elim", &[u2], &[s2, c2, t, h, f]))
            }
            _ => err("existsAndEq: the path does not fit the proposition"),
        }
    }

    /// `findEq`: the variables of the quantifiers on the path, which are left in the local context, `p` without
    /// these quantifiers, and what the equation at the end says `a` is.
    fn ee_find(&mut self, a: Expr, p: Expr, path: &[GoTo]) -> R<(Vec<Var>, Expr, Expr)> {
        let Some(&step) = path.first() else {
            return match self.ee_shape(p) {
                Some(Shape::Eq(x, y)) if self.ee_determines(a, x, y) => Ok((Vec::new(), p, y)),
                Some(Shape::Eq(x, y)) if self.ee_determines(a, y, x) => Ok((Vec::new(), p, x)),
                _ => err("existsAndEq: the path does not end at an equation"),
            };
        };
        match (step, self.ee_shape(p)) {
            (GoTo::Left, Some(Shape::And(l, r))) => {
                let (vars, l, val) = self.ee_find(a, l, &path[1..])?;
                Ok((vars, self.mk_const_app("And", &[], &[l, r]), val))
            }
            (GoTo::Right, Some(Shape::And(l, r))) => {
                let (vars, r, val) = self.ee_find(a, r, &path[1..])?;
                Ok((vars, self.mk_const_app("And", &[], &[l, r]), val))
            }
            (GoTo::Type, Some(Shape::Exists(_, ty, body))) => {
                let (vars, t, val) = self.ee_find(a, ty, &path[1..])?;
                let saved = self.m.lctx();
                let h = self.ee_local(t);
                let anchor = self.ee_from_hoisted(ty, t, h, &vars, &path[1..])?;
                let at = self.m.st().beta(body, &[anchor]);
                let f = self.m.mk_lambda(&[h], at);
                self.m.set_lctx(saved);
                let f = f?;
                let zero = crate::level::LevelStore::ZERO;
                Ok((vars, self.mk_const_app("Exists", &[zero], &[t, f]), val))
            }
            (GoTo::Body, Some(Shape::Exists(level, ty, body))) => {
                let E::Lam(name, bi, _, b) = self.m.st_ref().get(body) else { return err("existsAndEq: not a lambda") };
                let var = self.m.push_local(name, ty, None, bi, false);
                let b = self.m.st().instantiate1(b, var);
                let (mut vars, p, val) = self.ee_find(a, b, &path[1..])?;
                vars.insert(0, Var { level, ty, var });
                Ok((vars, p, val))
            }
            _ => err("existsAndEq: the path does not fit the proposition"),
        }
    }

    /// `destruct`: `h : p` taken apart along the path, what is beside it given to `finish` as the leaves.
    #[allow(clippy::too_many_arguments)]
    fn ee_destruct(&mut self, h: Expr, p: Expr, goal: Expr, exs: &[Var], path: &[GoTo], leaves: &mut Vec<Expr>, finish: Finish<'_, C>) -> R<Expr> {
        let Some(&step) = path.first() else { return finish(self, leaves, h, p) };
        let saved = self.m.lctx();
        let rest = &path[1..];
        let made = match (step, self.ee_shape(p)) {
            (GoTo::Body, Some(Shape::Exists(u, ty, body))) => {
                let e = exs[0].var;
                let at = self.m.st().beta(body, &[e]);
                let h2 = self.ee_local(at);
                let proof = self.ee_destruct(h2, at, goal, &exs[1..], rest, leaves, finish)?;
                let f = self.m.mk_lambda(&[e, h2], proof)?;
                self.mk_const_app("Exists.elim", &[u], &[ty, body, goal, h, f])
            }
            (GoTo::Type, Some(Shape::Exists(u, ty, body))) => {
                let h2 = self.ee_local(ty);
                let at = self.m.st().beta(body, &[h2]);
                let leaf = self.ee_local(at);
                leaves.push(leaf);
                let proof = self.ee_destruct(h2, ty, goal, exs, rest, leaves, finish)?;
                let f = self.m.mk_lambda(&[h2, leaf], proof)?;
                self.mk_const_app("Exists.elim", &[u], &[ty, body, goal, h, f])
            }
            (GoTo::Left | GoTo::Right, Some(Shape::And(l, r))) => {
                let (hl, hr) = (self.ee_local(l), self.ee_local(r));
                let (leaf, h2, p2) = if step == GoTo::Left { (hr, hl, l) } else { (hl, hr, r) };
                leaves.push(leaf);
                let proof = self.ee_destruct(h2, p2, goal, exs, rest, leaves, finish)?;
                let f = self.m.mk_lambda(&[hl, hr], proof)?;
                let zero = crate::level::LevelStore::ZERO;
                self.mk_const_app("And.elim", &[zero], &[l, r, goal, f, h])
            }
            _ => return err("existsAndEq: the path does not fit the proposition"),
        };
        self.m.set_lctx(saved);
        Ok(made)
    }

    /// `construct`: a proof of `goal` from the leaves.
    fn ee_construct(&mut self, goal: Expr, exs: &[Var], path: &[GoTo], leaves: &[Expr]) -> R<Expr> {
        let shape = self.ee_shape(goal);
        let Some(&step) = path.first() else {
            let Some(Shape::Eq(x, _)) = shape else { return err("existsAndEq: the goal is not an equation") };
            return self.mk_eq_refl(x);
        };
        let rest = &path[1..];
        match (step, shape) {
            (GoTo::Body, Some(Shape::Exists(u, ty, body))) => {
                let e = exs[0].var;
                let at = self.m.st().beta(body, &[e]);
                let proof = self.ee_construct(at, &exs[1..], rest, leaves)?;
                Ok(self.mk_const_app("Exists.intro", &[u], &[ty, body, e, proof]))
            }
            (GoTo::Type, Some(Shape::Exists(u, ty, body))) => {
                let w = self.ee_construct(ty, exs, rest, &leaves[1..])?;
                Ok(self.mk_const_app("Exists.intro", &[u], &[ty, body, w, leaves[0]]))
            }
            (GoTo::Left, Some(Shape::And(l, r))) => {
                let proof = self.ee_construct(l, exs, rest, &leaves[1..])?;
                Ok(self.ee_and_intro(l, r, proof, leaves[0]))
            }
            (GoTo::Right, Some(Shape::And(l, r))) => {
                let proof = self.ee_construct(r, exs, rest, &leaves[1..])?;
                Ok(self.ee_and_intro(l, r, leaves[0], proof))
            }
            _ => err("existsAndEq: the path does not fit the goal"),
        }
    }

    /// `mkBeforeToAfter`: a proof of `e → after`, `e` being `∃ a : ty, body a`.
    #[allow(clippy::too_many_arguments)]
    fn ee_forward(&mut self, e: Expr, u: Level, ty: Expr, body: Expr, after: Expr, vars: &[Var], path: &[GoTo]) -> R<Expr> {
        let h = self.ee_local(e);
        let a = self.ee_local(ty);
        let at = self.m.st().beta(body, &[a]);
        let ha = self.ee_local(at);
        let result_path = for_result(path);
        let mut finish = |me: &mut Self, leaves: &[Expr], eq: Expr, eq_ty: Expr| -> R<Expr> {
            let Some(Shape::Eq(x, _)) = me.ee_shape(eq_ty) else { return err("existsAndEq: the end of the path is not an equation") };
            let goal = me.m.new_mvar(after, MKind::SyntheticOpaque);
            let E::FVar(eq) = me.m.st_ref().get(eq) else { return err("existsAndEq: not a variable") };
            let g = me.mvar_id(goal);
            let (subst, g) = me.subst_core(g, eq, x != a, FVarSubst::default(), false)?;
            let after = me.enter_goal(g);
            let leaves: Vec<Expr> = leaves.iter().map(|&l| me.fsub_apply(&subst, l)).collect();
            let proof = me.ee_construct(after, vars, &result_path, &leaves)?;
            me.m.assign(g, proof);
            Ok(me.m.instantiate_mvars(goal))
        };
        let proof = self.ee_destruct(ha, at, after, vars, path, &mut Vec::new(), &mut finish)?;
        let f = self.m.mk_lambda(&[a, ha], proof)?;
        let proof = self.mk_const_app("Exists.elim", &[u], &[ty, body, after, h, f]);
        self.m.mk_lambda(&[h], proof)
    }

    /// `mkAfterToBefore`: a proof of `after → ∃ a : ty, body a`, by `val`.
    #[allow(clippy::too_many_arguments)]
    fn ee_backward(&mut self, e: Expr, u: Level, ty: Expr, body: Expr, after: Expr, val: Expr, vars: &[Var], path: &[GoTo]) -> R<Expr> {
        let h = self.ee_local(after);
        let mut finish = |me: &mut Self, leaves: &[Expr], _: Expr, _: Expr| -> R<Expr> {
            let at = me.m.st().beta(body, &[val]);
            let proof = me.ee_construct(at, vars, path, leaves)?;
            Ok(me.mk_const_app("Exists.intro", &[u], &[ty, body, val, proof]))
        };
        let proof = self.ee_destruct(h, after, e, vars, &for_result(path), &mut Vec::new(), &mut finish)?;
        self.m.mk_lambda(&[h], proof)
    }

    /// `existsAndEqCore`: the result for `e`, which has no metavariables, and its proof.
    fn exists_and_eq_core(&mut self, e: Expr) -> R<Option<(Expr, Expr)>> {
        let Some(Shape::Exists(u, ty, pred)) = self.ee_shape(e) else { return Ok(None) };
        let E::Lam(name, bi, _, body) = self.m.st_ref().get(pred) else { return Ok(None) };
        let a = self.m.push_local(name, ty, None, bi, false);
        let body = self.m.st().instantiate1(body, a);
        let Some(path) = self.ee_path(a, body) else { return Ok(None) };
        let (vars, body, val) = self.ee_find(a, body, &path)?;
        let E::FVar(x) = self.m.st_ref().get(a) else { unreachable!("a variable") };
        let mut after = self.replace_fvar(body, x, val);
        for v in vars.iter().rev() {
            let f = self.m.mk_lambda(&[v.var], after)?;
            after = self.mk_const_app("Exists", &[v.level], &[v.ty, f]);
        }
        let lctx = self.m.lctx();
        let forward = self.ee_forward(e, u, ty, pred, after, &vars, &path)?;
        self.m.set_lctx(lctx);
        let backward = self.ee_backward(e, u, ty, pred, after, val, &vars, &path)?;
        self.m.set_lctx(lctx);
        let iff = self.mk_const_app("Iff.intro", &[], &[e, after, forward, backward]);
        Ok(Some((after, self.mk_const_app("propext", &[], &[e, after, iff]))))
    }

    /// The simproc on `e`: `withAbstractMVars e existsAndEqCore`.
    pub(super) fn exists_and_eq(&mut self, e: Expr) -> R<Step> {
        let e = self.m.instantiate_mvars(e);
        let saved = self.m.lctx();
        let (e, mvars, xs) = self.mvars_to_locals(e)?;
        let found = self.exists_and_eq_core(e);
        self.m.set_lctx(saved);
        let Some((after, proof)) = found? else { return Ok(Step::Continue(None)) };
        let mut back = |t: Expr| {
            if xs.is_empty() {
                return t;
            }
            let t = self.m.st().abstract_fvars(t, &xs);
            let t = self.m.st().instantiate_rev(t, &mvars);
            self.m.instantiate_mvars(t)
        };
        let (after, proof) = (back(after), back(proof));
        Ok(Step::Visit(SRes::new(after, Some(proof))))
    }
}
