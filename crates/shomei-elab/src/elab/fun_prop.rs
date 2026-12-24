//! Mathlib's `fun_prop` (`Mathlib/Tactic/FunProp`): function properties by the theorems tagged with it.
use super::Elab;
use super::tactic::Goals;
use super::tactic_config::CfgVal;
use crate::core::Core;
use crate::expr::{BI, E, Expr, ProjIndex};
use crate::info::CoeKind;
use crate::meta::{Ctx, LocalKind, MKind, R, Transparency as T, err};
use crate::name::Name;
use crate::syntax::Syntax;
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;

const DECLS: &str = "Mathlib.Meta.FunProp.funPropDeclsExt";
const LAMBDA: &str = "Mathlib.Meta.FunProp.lambdaTheoremsExt";
const FUNCTION: &str = "Mathlib.Meta.FunProp.functionTheoremsExt";
const TRANSITION: &str = "Mathlib.Meta.FunProp.transitionTheoremsExt";
const MORPHISM: &str = "Mathlib.Meta.FunProp.morTheoremsExt";

/// The bits of `iota` and `zeta` in the key of a configuration, and of `zetaDelta`.
const IOTA: u64 = 1 << 12;
const ZETA: u64 = 1 << 14;
const ZETA_DELTA: u64 = 1 << 15;

/// `FunPropDecl`: a function property and the place of the function among its arguments.
#[derive(Clone, Copy)]
struct Prop {
    name: Name,
    arg: usize,
}

/// `Origin`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin {
    Decl(Name),
    Local(u32),
    Other,
}

/// `Mor.Arg`: an argument, and the coercion to functions its function goes through.
#[derive(Clone, Copy)]
struct Arg {
    expr: Expr,
    coe: Option<Expr>,
}

/// `FunctionData`: `fun x ↦ f y₁ … yₙ` in the context where `x` is.
#[derive(Clone)]
struct Data {
    lctx: Ctx,
    head: Expr,
    args: Vec<Arg>,
    main: Expr,
    main_args: Vec<usize>,
}

/// `MaybeFunctionData`.
enum Shape {
    Let(Expr),
    Lam(Expr),
    Data(Data),
}

/// `MorApplication`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mor {
    Under,
    Exact,
    Over,
    None,
}

/// `DecompositionResult`.
#[derive(Clone, Copy)]
enum Parts {
    Comp(Expr, Expr),
    Uncurried,
    Failed,
}

/// `FunctionTheorem`.
#[derive(Clone)]
struct FunThm {
    origin: Origin,
    main_args: Vec<usize>,
    applied: usize,
    comp: bool,
}

/// A key of a `RefinedDiscrTree`, with the number of terms that follow it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(in crate::elab) enum RKey {
    Star,
    /// A metavariable of a pattern, by the order of the first occurrences.
    Labelled(u32),
    Const(Name, u32),
    Local(u32, u32),
    Bound(u32, u32),
    Lit(Expr),
    Sort,
    Lam,
    Forall,
    Proj(Name, u32, u32),
    Opaque,
}

impl RKey {
    fn arity(&self) -> usize {
        match *self {
            RKey::Const(_, n) | RKey::Local(_, n) | RKey::Bound(_, n) => n as usize,
            RKey::Lam => 1,
            RKey::Forall => 2,
            RKey::Proj(_, _, n) => n as usize + 1,
            _ => 0,
        }
    }
}

/// The state and the context of a run.
struct Run {
    max_transitions: usize,
    max_steps: u64,
    transitions: usize,
    steps: u64,
    disch: Option<Syntax>,
    unfold: crate::meta::CanUnfold,
    done: FxHashMap<Expr, Expr>,
    failed: FxHashSet<Expr>,
}

/// `isOrderedSubsetOf`.
fn ordered_subset(a: &[usize], b: &[usize]) -> bool {
    let mut at = 0;
    for x in b {
        if at < a.len() && a[at] == *x {
            at += 1;
        }
    }
    at == a.len()
}

/// Lean's `Array.qsort`, which is not stable.
pub(in crate::elab) fn lean_qsort<X>(xs: &mut [X], lt: &dyn Fn(&X, &X) -> bool) {
    if xs.len() < 2 {
        return;
    }
    let hi = xs.len() - 1;
    let mid = hi / 2;
    if lt(&xs[mid], &xs[0]) {
        xs.swap(0, mid);
    }
    if lt(&xs[hi], &xs[0]) {
        xs.swap(0, hi);
    }
    if lt(&xs[mid], &xs[hi]) {
        xs.swap(mid, hi);
    }
    let mut at = 0;
    for k in 0..hi {
        if lt(&xs[k], &xs[hi]) {
            xs.swap(at, k);
            at += 1;
        }
    }
    xs.swap(at, hi);
    if at >= hi {
        return;
    }
    lean_qsort(&mut xs[..=at], lt);
    lean_qsort(&mut xs[at + 1..], lt);
}

impl<C: Core> Elab<C> {
    /// `fun_prop`.
    pub(in crate::elab) fn tac_fun_prop(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let target = self.enter_goal(g);
        let lctx = self.m.lctx();
        let found = self.at_transparency(T::Reducible, |me| {
            let ty = me.m.whnf_r(target)?;
            let (_, b) = me.m.forall_telescope_reducing(ty)?;
            me.fun_prop_of(b)
        });
        self.m.set_lctx(lctx);
        if found?.is_none() {
            return err("not a `fun_prop` goal");
        }
        let (mut max_transitions, mut max_steps) = (1, 100_000);
        for item in self.config_items(&stx.arg(1), "fun_prop")? {
            match item {
                None => (max_transitions, max_steps) = (1, 100_000),
                Some((field, CfgVal::Nat(n))) if field == "maxTransitionDepth" => max_transitions = n as usize,
                Some((field, CfgVal::Nat(n))) if field == "maxSteps" => max_steps = n,
                Some((field, _)) => return err(format!("`{field}` is not a setting of `fun_prop`")),
            }
        }
        // `(disch := tac)`
        let disch = stx.arg(2).args().first().map(|d| d.arg(3));
        let mut names: FxHashSet<Name> =
            ["id", "Function.comp", "Function.const", "Function.HasUncurry.uncurry", "Function.uncurry"].iter().map(|n| self.m.n(n)).collect();
        for id in stx.arg(3).arg(1).args() {
            if id.is_ident() {
                names.insert(self.realize_global_const_no_overload_with_info(id)?);
            }
        }
        let unfold: crate::meta::CanUnfold = Arc::new(move |m: &mut crate::meta::Meta, n: Name| names.contains(&n) || m.can_unfold_default(n));
        let mut run = Run { max_transitions, max_steps, transitions: 0, steps: 0, disch, unfold, done: Default::default(), failed: Default::default() };
        let proof = self.fun_prop(&mut run, target)?;
        self.m.set_lctx(lctx);
        let Some(proof) = proof else { return err("`fun_prop` was unable to prove the goal") };
        let proof = self.m.instantiate_mvars(proof);
        self.m.assign(g, proof);
        goals.remove(0);
        Ok(())
    }

    /// `infer_param`.
    pub(in crate::elab) fn tac_infer_param(&mut self, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let target = self.enter_goal(g);
        if let Some(value) = self.opt_param_default(target) {
            self.m.assign(g, value);
            goals.remove(0);
            return Ok(());
        }
        let Some(tactic) = self.auto_param_tactic(target) else {
            return err("`infer_param` only solves goals of the form `optParam _ _` or `autoParam _ _`");
        };
        let code = self.eval_syntax_constant(tactic)?;
        let ty = self.m.consume_type_annotations(target);
        let new = self.m.new_mvar(ty, MKind::SyntheticOpaque);
        self.m.assign(g, new);
        let E::MVar(new) = self.m.st_ref().get(new) else { unreachable!() };
        goals[0] = new;
        self.eval_tactic(&code, goals)
    }

    fn with_lctx<X>(&mut self, lctx: Ctx, f: impl FnOnce(&mut Self) -> X) -> X {
        let old = self.m.lctx();
        self.m.set_lctx(lctx);
        let r = f(self);
        self.m.set_lctx(old);
        r
    }

    /// `f` in the current context, whose extensions by `f` are dropped.
    fn in_context<X>(&mut self, f: impl FnOnce(&mut Self) -> X) -> X {
        let lctx = self.m.lctx();
        self.with_lctx(lctx, f)
    }

    /// `f` with the settings `off` turned off, unfolding as `unfold` says.
    fn with_settings_off<X>(&mut self, off: u64, unfold: Option<crate::meta::CanUnfold>, f: impl FnOnce(&mut Self) -> X) -> X {
        let key = self.m.meta_config_key() & !off;
        let saved = self.m.enter_meta_config(key, Default::default(), false, false, false, unfold);
        let r = f(self);
        self.m.exit_meta_config(saved);
        r
    }

    /// `Expr.consumeMData`.
    fn without_mdata(&self, mut e: Expr) -> Expr {
        while let E::MData(_, b) = self.m.st_ref().get(e) {
            e = b;
        }
        e
    }

    // Statements.

    /// `getFunProp?`.
    fn fun_prop_of(&mut self, e: Expr) -> R<Option<(Prop, Expr)>> {
        let table = self.lib_table(DECLS);
        let found = self.m.dt_get_match(&table.tree, e)?;
        let &[at] = found.as_slice() else {
            return if found.is_empty() { Ok(None) } else { err("`fun_prop`: several function properties match") };
        };
        let entry = &self.m.info().lib_entries[table.entries[at as usize]];
        let prop = Prop { name: entry.name, arg: entry.nums[0] as usize };
        let (_, args) = self.m.st_ref().app_args(e);
        Ok(args.get(prop.arg).map(|&f| (prop, f)))
    }

    /// `isFunPropGoal`.
    fn is_fun_prop_goal(&mut self, e: Expr) -> R<bool> {
        self.in_context(|me| {
            let (_, b) = me.m.forall_telescope(e);
            Ok(me.fun_prop_of(b)?.is_some())
        })
    }

    /// `Expr.setArg`.
    fn set_arg(&mut self, e: Expr, i: usize, a: Expr) -> Expr {
        let (f, args) = self.m.st_ref().app_args(e);
        let mut args = args.to_vec();
        args[i] = a;
        self.m.st().apps(f, &args)
    }

    // Functions, some of them bundled morphisms.

    /// `Mor.isCoeFun`.
    fn is_coe_fun(&mut self, e: Expr) -> bool {
        let (f, n) = self.m.st_ref().app_head(e);
        let Some(c) = self.m.st_ref().const_name(f) else { return false };
        self.m.info().coes.get(&c).is_some_and(|i| i.kind == CoeKind::CoeFun && i.num_args == n + 1)
    }

    /// `Mor.isMorApp?`: the coercion, the morphism and the argument.
    fn mor_app(&mut self, e: Expr) -> Option<(Expr, Expr, Expr)> {
        let E::App(cf, x) = self.m.st_ref().get(e) else { return None };
        let E::App(c, f) = self.m.st_ref().get(cf) else { return None };
        self.is_coe_fun(c).then_some((c, f, x))
    }

    fn mor_apply(&mut self, f: Expr, a: Arg) -> Expr {
        let f = match a.coe {
            Some(c) => self.m.st().app(c, f),
            None => f,
        };
        self.m.st().app(f, a.expr)
    }

    /// `Mor.mkAppN`.
    fn mor_apps(&mut self, f: Expr, args: &[Arg]) -> Expr {
        args.iter().fold(f, |f, &a| self.mor_apply(f, a))
    }

    /// `Mor.whnf`, where `zeta` is off.
    fn mor_whnf(&mut self, e: Expr) -> R<Expr> {
        let e = self.m.whnf_r(e)?;
        let Some((c, f, x)) = self.mor_app(e) else { return Ok(e) };
        let f = self.mor_whnf(f)?;
        self.in_context(|me| {
            let (xs, f) = me.open_lets(f);
            let f = me.mor_apply(f, Arg { expr: x, coe: Some(c) });
            me.close_lets(&xs, f, false)
        })
    }

    /// `letTelescope`: the variables of the lets around `e`, and what is under them.
    fn open_lets(&mut self, mut e: Expr) -> (Vec<u32>, Expr) {
        let mut xs = Vec::new();
        loop {
            match self.m.st_ref().get(e) {
                E::Let(x, t, v, b, nondep) => {
                    let y = self.m.push_local(x, t, Some(v), BI::Default, nondep);
                    xs.push(self.m.fvar_id(y));
                    e = self.m.st().instantiate1(b, y);
                }
                _ => return (xs, e),
            }
        }
    }

    fn close_lets(&mut self, xs: &[u32], e: Expr, used_only: bool) -> R<Expr> {
        if xs.is_empty() { Ok(e) } else { self.m.mk_let_fvars(xs, e, used_only) }
    }

    /// `headBetaThroughLet`.
    fn head_beta_through_let(&mut self, e: Expr) -> Expr {
        let (f, args) = {
            let (f, args) = self.m.st_ref().app_args(e);
            (f, args.to_vec())
        };
        if args.is_empty() || !self.is_beta_target_through_let(f) {
            return e;
        }
        self.beta_through_let(f, &args)
    }

    /// `isHeadBetaTargetFn true`.
    fn is_beta_target_through_let(&self, mut f: Expr) -> bool {
        loop {
            match self.m.st_ref().get(f) {
                E::Lam(..) => return true,
                E::Let(_, _, _, b, _) => f = b,
                E::MData(_, b) => f = b,
                _ => return false,
            }
        }
    }

    fn beta_through_let(&mut self, f: Expr, args: &[Expr]) -> Expr {
        let Some((&a, rest)) = args.split_first() else { return f };
        match self.m.st_ref().get(f) {
            E::Lam(_, _, _, b) => {
                let b = self.m.st().instantiate1(b, a);
                self.beta_through_let(b, rest)
            }
            E::Let(x, t, v, b, nondep) => {
                let args: Vec<Expr> = args.iter().map(|&a| self.m.st().lift_loose(a, 0, 1)).collect();
                let b = self.beta_through_let(b, &args);
                self.m.st().mk(E::Let(x, t, v, b, nondep))
            }
            E::MData(_, b) => self.beta_through_let(b, args),
            _ => self.m.st().apps(f, args),
        }
    }

    /// `Mor.withApp`: the head of `e` and its arguments, through the coercions of morphisms.
    fn mor_app_args(&mut self, mut e: Expr) -> R<(Expr, Vec<Arg>)> {
        let mut args = Vec::new();
        loop {
            match self.m.st_ref().get(e) {
                E::MData(_, b) => e = b,
                E::App(f, x) => {
                    if let E::App(c, g) = self.m.st_ref().get(f)
                        && self.is_coe_fun(c)
                    {
                        args.push(Arg { expr: x, coe: Some(c) });
                        e = g;
                    } else if let E::Proj(..) = self.m.st_ref().get(f) {
                        let f = self.projection_app(f)?;
                        e = self.m.st().app(f, x);
                    } else {
                        args.push(Arg { expr: x, coe: None });
                        e = f;
                    }
                }
                E::Pi(x, bi, t, b) => {
                    let p = self.m.st().lam(x, bi, t, b);
                    e = self.mk_app_m("Mathlib.Meta.FunProp.Forall", &[p])?;
                    args.clear();
                }
                _ => {
                    args.reverse();
                    return Ok((e, args));
                }
            }
        }
    }

    /// The primitive projection `e` by its projection function.
    fn projection_app(&mut self, e: Expr) -> R<Expr> {
        let E::Proj(s, ProjIndex::Small(i), x) = self.m.st_ref().get(e) else { return err("a projection without a function") };
        let function = self.m.info().structures.get(&s).and_then(|si| si.field(*si.field_names.get(i as usize)?).map(|f| f.proj_fn));
        let Some(function) = function else { return err("a projection without a function") };
        self.mk_app_m_of(function, &[x])
    }

    /// `getFunctionData`, of a function whose body is no lambda.
    fn function_data(&mut self, f: Expr) -> R<Data> {
        self.in_context(|me| {
            let E::Lam(n, bi, t, b) = me.m.st_ref().get(f) else { return err("`fun_prop`: a function expected") };
            let main = me.m.push_local(n, t, None, bi, false);
            let b = me.m.st().instantiate1(b, main);
            let (mut head, mut args) = me.mor_app_args(b)?;
            if let E::Proj(..) = me.m.st_ref().get(head) {
                let p = me.projection_app(head)?;
                let (f, first) = {
                    let (f, first) = me.m.st_ref().app_args(p);
                    (f, first.to_vec())
                };
                head = f;
                args.splice(0..0, first.into_iter().map(|expr| Arg { expr, coe: None }));
            }
            let x = me.m.fvar_id(main);
            let main_args = (0..args.len()).filter(|&i| me.m.st().contains_fvar(args[i].expr, x)).collect();
            Ok(Data { lctx: me.m.lctx(), head, args, main, main_args })
        })
    }

    /// `getFunctionData?`.
    fn function_shape(&mut self, run: &Run, f: Expr) -> R<Shape> {
        let unfold = run.unfold.clone();
        self.with_settings_off(ZETA | ZETA_DELTA, None, |me| {
            let ty = me.m.infer(f)?;
            let ty = me.m.instantiate_mvars(ty);
            let E::Pi(n, _, t, _) = me.m.st_ref().get(ty) else { return err("`fun_prop`: a function expected") };
            me.in_context(|me| {
                let x = me.m.push_local(n, t, None, BI::Default, false);
                let fx = me.m.st().beta(f, &[x]);
                let fx = me.expr_eta(fx);
                let fx = me.with_settings_off(0, Some(unfold), |me| me.mor_whnf(fx))?;
                let fx = me.head_beta_through_let(fx);
                let f = me.m.mk_lambda(&[x], fx)?;
                Ok(match me.m.st_ref().get(fx) {
                    E::Let(..) => Shape::Let(f),
                    E::Lam(..) => Shape::Lam(f),
                    _ => Shape::Data(me.function_data(f)?),
                })
            })
        })
    }

    /// `FunctionData.toExpr`.
    fn data_expr(&mut self, d: &Data) -> R<Expr> {
        self.with_lctx(d.lctx, |me| {
            let b = me.mor_apps(d.head, &d.args);
            me.m.mk_lambda(&[d.main], b)
        })
    }

    fn mentions_main(&mut self, d: &Data, e: Expr) -> bool {
        let x = self.m.fvar_id(d.main);
        self.m.st().contains_fvar(e, x)
    }

    /// `FunctionData.getFnOrigin`.
    fn function_origin(&self, d: &Data) -> Origin {
        match self.m.st_ref().get(d.head) {
            E::FVar(x) => Origin::Local(x),
            E::Const(c, _) => Origin::Decl(c),
            _ => Origin::Other,
        }
    }

    /// `FunctionData.unfoldHeadFVar?`.
    fn unfold_head_local(&mut self, d: &Data) -> R<Option<Expr>> {
        let E::FVar(x) = self.m.st_ref().get(d.head) else { return Ok(None) };
        let decl = self.m.fdecl(x);
        let Some(v) = decl.val.filter(|_| !decl.nondep) else { return Ok(None) };
        self.with_lctx(d.lctx, |me| {
            let b = me.mor_apps(v, &d.args);
            let b = me.head_beta_through_let(b);
            me.m.mk_lambda(&[d.main], b).map(Some)
        })
    }

    /// `FunctionData.isMorApplication`.
    fn mor_application(&mut self, d: &Data) -> Mor {
        if let E::Const(c, _) = self.m.st_ref().get(d.head)
            && self.m.info().coes.get(&c).is_some_and(|i| i.kind == CoeKind::CoeFun)
            && let Some(mut ty) = self.m.find(c).map(|k| k.ty)
        {
            let mut arity = 0;
            while let E::Pi(_, _, _, b) = self.m.st_ref().get(ty) {
                arity += 1;
                ty = b;
            }
            return match arity.cmp(&d.args.len()) {
                std::cmp::Ordering::Equal => Mor::Exact,
                std::cmp::Ordering::Less => Mor::Over,
                std::cmp::Ordering::Greater => Mor::Under,
            };
        }
        match d.args.last() {
            None => Mor::None,
            Some(a) if a.coe.is_some() => Mor::Exact,
            _ if d.args.iter().any(|a| a.coe.is_some()) => Mor::Over,
            _ => Mor::None,
        }
    }

    // Decompositions.

    /// `mkProdElem`.
    fn prod_of(&mut self, xs: &[Expr]) -> R<Expr> {
        let Some((&last, init)) = xs.split_last() else { return err("`fun_prop`: an empty product") };
        init.iter().rev().try_fold(last, |p, &x| self.mk_app_m("Prod.mk", &[x, p]))
    }

    /// `mkProdSplitElem`.
    fn prod_parts(&mut self, x: Expr, n: usize) -> R<Vec<Expr>> {
        (0..n)
            .map(|i| {
                let (mut x, mut i, mut n) = (x, i, n);
                while n > 1 {
                    if i == 0 {
                        return self.mk_app_m("Prod.fst", &[x]);
                    }
                    x = self.at_transparency(T::All, |me| me.mk_app_m("Prod.snd", &[x]))?;
                    (i, n) = (i - 1, n - 1);
                }
                Ok(x)
            })
            .collect()
    }

    /// `mkUncurryFun n f` of a function of the variables `xs`, of the body `b`.
    fn uncurry_over(&mut self, xs: &[Expr], b: Expr) -> R<Expr> {
        let f = self.m.mk_lambda(xs, b)?;
        if xs.len() < 2 {
            return Ok(f);
        }
        self.in_context(|me| {
            let p = me.prod_of(xs)?;
            let ty = me.m.infer(p)?;
            let mut name = String::new();
            for &x in xs {
                let x = me.m.fvar_id(x);
                let names = &me.m.st_ref().names;
                name += &names.display(names.erase_macro_scopes(me.m.fdecl(x).name)).to_string();
            }
            let name = me.m.n(&name);
            let y = me.m.push_local(name, ty, None, BI::Default, false);
            let ys = me.prod_parts(y, xs.len())?;
            let b = me.m.st().beta(f, &ys);
            me.m.mk_lambda(&[y], b)
        })
    }

    /// `FunctionData.peeloffArgDecomposition`.
    fn peel_off(&mut self, d: &Data) -> R<Parts> {
        let Some((&last, init)) = d.args.split_last() else { return Ok(Parts::Failed) };
        if self.mentions_main(d, last.expr) || (init.is_empty() && d.main == d.head) {
            return Ok(Parts::Failed);
        }
        self.with_lctx(d.lctx, |me| {
            let mut b = me.mor_apps(d.head, init);
            if let Some(c) = last.coe {
                b = me.m.st().app(c, b);
            }
            let g = me.m.mk_lambda(&[d.main], b)?;
            let ty = me.m.infer(b)?;
            let x = me.m.st().bvar(0);
            let fx = me.m.st().app(x, last.expr);
            let name = me.m.n("f");
            let f = me.m.st().lam(name, BI::Default, ty, fx);
            Ok(Parts::Comp(f, g))
        })
    }

    /// `FunctionData.decomposition`.
    fn decomposition(&mut self, d: &Data) -> R<Parts> {
        if self.mentions_main(d, d.head) {
            return self.peel_off(d);
        }
        if d.main_args.is_empty() {
            return Ok(Parts::Failed);
        }
        let parts = self.with_lctx(d.lctx, |me| {
            let main = me.m.fvar_id(d.main);
            let base = {
                let names = &me.m.st_ref().names;
                names.display(names.erase_macro_scopes(me.m.fdecl(main).name)).to_string()
            };
            let mut args = d.args.clone();
            let (mut vars, mut vals) = (Vec::new(), Vec::new());
            for &i in &d.main_args {
                let v = args[i].expr;
                let ty = me.m.infer(v)?;
                if me.m.st().contains_fvar(ty, main) {
                    return Ok(None);
                }
                let name = me.m.n(&format!("{base}_{i}"));
                let y = me.m.push_local(name, ty, None, BI::Default, false);
                vars.push(y);
                vals.push(v);
                args[i].expr = y;
            }
            let p = me.prod_of(&vals)?;
            let g = me.m.mk_lambda(&[d.main], p)?;
            let b = me.mor_apps(d.head, &args);
            let f = me.uncurry_over(&vars, b)?;
            Ok(Some((f, g)))
        })?;
        let Some((f, g)) = parts else { return Ok(Parts::Failed) };
        let whole = self.data_expr(d)?;
        if self.at_transparency(T::Instances, |me| me.m.is_def_eq(whole, f))? {
            return Ok(Parts::Uncurried);
        }
        if self.at_transparency(T::Instances, |me| me.m.is_def_eq(whole, g))? {
            return Ok(Parts::Failed);
        }
        Ok(Parts::Comp(f, g))
    }

    /// `FunctionData.decompositionOverArgs`.
    fn decomposition_over(&mut self, d: &Data, over: &[usize]) -> R<Option<(Expr, Expr)>> {
        if !ordered_subset(&d.main_args, over) || self.mentions_main(d, d.head) {
            return Ok(None);
        }
        let run = |me: &mut Self| -> R<(Expr, Expr)> {
            let vals: Vec<Expr> = over.iter().map(|&i| d.args[i].expr).collect();
            let p = me.prod_of(&vals)?;
            let g = me.m.mk_lambda(&[d.main], p)?;
            let ty = me.m.infer(p)?;
            let name = me.m.n("y");
            let y = me.m.push_local(name, ty, None, BI::Default, false);
            let ys = me.prod_parts(y, vals.len())?;
            let mut args = d.args.clone();
            for (&i, y) in over.iter().zip(ys) {
                args[i].expr = y;
            }
            let b = me.mor_apps(d.head, &args);
            let f = me.m.mk_lambda(&[y], b)?;
            Ok((f, g))
        };
        match self.with_lctx(d.lctx, run) {
            Ok(parts) => Ok(Some(parts)),
            Err(ex) => {
                ex.into_caught().map_err(crate::meta::Runtime::raise)?;
                Ok(None)
            }
        }
    }

    // Theorems.

    /// `synthesizeInstance`.
    fn fun_prop_instance(&mut self, x: Expr, ty: Expr) -> R<bool> {
        let found = match self.m.synth_instance(ty) {
            Ok(found) => found,
            Err(ex) if ex.is_stuck() => None,
            Err(ex) => return Err(ex),
        };
        match found {
            Some(v) => self.at_transparency(T::Instances, |me| me.m.is_def_eq(x, v)),
            None => Ok(false),
        }
    }

    /// `synthesizeArgs`.
    fn fun_prop_args(&mut self, run: &mut Run, xs: &[Expr]) -> R<bool> {
        let mut postponed = Vec::new();
        for &x in xs {
            let ty = self.m.infer(x)?;
            if !self.is_open(x) {
                continue;
            }
            if self.m.is_class(ty)?.is_some() {
                if self.fun_prop_instance(x, ty)? {
                    continue;
                }
            } else if self.is_fun_prop_goal(ty)? {
                if let Some(p) = self.fun_prop(run, ty)? {
                    if self.m.is_def_eq(x, p)? {
                        continue;
                    }
                    return Ok(false);
                }
            } else {
                let corners = self.m.n("ModelWithCorners");
                if (self.m.is_prop(ty)? || self.m.st_ref().is_app_of(ty, corners, 7))
                    && let Some(p) = self.fun_prop_discharge(run, ty)?
                {
                    if self.m.is_def_eq(x, p)? {
                        continue;
                    }
                    return Ok(false);
                }
            }
            if self.m.is_prop(ty)? {
                return Ok(false);
            }
            postponed.push(x);
        }
        Ok(!postponed.into_iter().any(|x| self.is_open(x)))
    }

    fn is_open(&mut self, x: Expr) -> bool {
        let x = self.m.instantiate_mvars(x);
        matches!(self.m.st_ref().get(x), E::MVar(_))
    }

    /// `tacticToDischarge` of `first | with_reducible assumption | infer_param | (tac)`.
    fn fun_prop_discharge(&mut self, run: &Run, ty: Expr) -> R<Option<Expr>> {
        let ty = self.m.instantiate_mvars(ty);
        let goal = self.m.new_mvar(ty, MKind::SyntheticOpaque);
        let E::MVar(g) = self.m.st_ref().get(goal) else { unreachable!() };
        let disch = run.disch.clone();
        let tried = self.in_context(|me| {
            me.backtracking(&mut Vec::new(), |me, _| {
                if me.backtracking(&mut Vec::new(), |me, _| me.at_transparency(T::Reducible, |me| me.assumption(g)))?.is_ok() {
                    return Ok(());
                }
                let tactic = |me: &mut Self, f: &mut dyn FnMut(&mut Self, &mut Goals) -> R<()>| {
                    me.backtracking(&mut Vec::new(), |me, _| {
                        let mut goals = vec![g];
                        me.with_synthesize(|me| f(me, &mut goals))
                    })
                };
                if tactic(me, &mut |me, goals| me.tac_infer_param(goals))?.is_ok() {
                    return Ok(());
                }
                match &disch {
                    Some(t) if tactic(me, &mut |me, goals| me.eval_tactic(t, goals))?.is_ok() => Ok(()),
                    _ => err("the discharger failed"),
                }
            })
        })?;
        if tried.is_err() {
            return Ok(None);
        }
        let p = self.m.instantiate_mvars(goal);
        Ok((!self.m.st_ref().has_mvar(p) || self.m.get_mvars(p).is_empty()).then_some(p))
    }

    /// `tryTheoremWithHint?`.
    fn fun_prop_try(&mut self, run: &mut Run, e: Expr, origin: Origin, hints: &[(usize, Expr)]) -> R<Option<Expr>> {
        let value = match origin {
            Origin::Decl(c) => self.const_fresh(c),
            Origin::Local(x) => self.m.st().fvar(x),
            Origin::Other => return err("`fun_prop`: a theorem without a name"),
        };
        let ty = self.m.infer(value)?;
        let mut ty = self.m.instantiate_mvars(ty);
        // `forallMetaTelescope`, which does not reduce.
        let mut xs = Vec::new();
        while let E::Pi(n, bi, d, b) = self.m.st_ref().get(ty) {
            let d = self.m.st().instantiate_rev(d, &xs);
            let kind = if bi == BI::Inst { MKind::Synthetic } else { MKind::Natural };
            xs.push(self.m.new_mvar_named(d, kind, n));
            ty = b;
        }
        let ty = self.m.st().instantiate_rev(ty, &xs);
        for &(i, v) in hints {
            let (t, vt) = (self.m.infer(xs[i])?, self.m.infer(v)?);
            let same = match self.m.is_def_eq(t, vt) {
                Ok(same) => same,
                Err(ex) => {
                    ex.into_caught().map_err(crate::meta::Runtime::raise)?;
                    false
                }
            };
            let E::MVar(m) = self.m.st_ref().get(xs[i]) else { unreachable!() };
            if !same || self.m.is_assigned(m) {
                break;
            }
            self.m.assign(m, v);
        }
        if !self.m.is_def_eq(ty, e)? || !self.fun_prop_args(run, &xs)? {
            return Ok(None);
        }
        let p = self.m.st().apps(value, &xs);
        Ok(Some(self.m.instantiate_mvars(p)))
    }

    /// The lambda theorems of a property that are of a type (`getLambdaTheorems`), with the places of the functions
    /// in the theorem on compositions.
    fn lambda_theorems(&mut self, prop: Prop, of: u32) -> Vec<(Name, Vec<usize>)> {
        let table = self.lib_table(LAMBDA);
        let info = self.m.info();
        let entries = table.entries.iter().map(|&i| &info.lib_entries[i]);
        let ours = entries.filter(|t| t.names[0] == prop.name && t.nums[0] == of);
        ours.map(|t| (t.name, t.nums[1..].iter().map(|&n| n as usize).collect())).collect()
    }

    /// `applyIdRule`, `applyConstRule`, `applyApplyRule` and `applyPiRule`, by the type of the theorem.
    fn fun_prop_rule(&mut self, run: &mut Run, prop: Prop, of: u32, e: Expr) -> R<Option<Expr>> {
        for (thm, _) in self.lambda_theorems(prop, of) {
            if let Some(p) = self.fun_prop_try(run, e, Origin::Decl(thm), &[])? {
                return Ok(Some(p));
            }
        }
        Ok(None)
    }

    /// `applyCompRule`.
    fn fun_prop_comp(&mut self, run: &mut Run, prop: Prop, e: Expr, f: Expr, g: Expr) -> R<Option<Expr>> {
        for (thm, at) in self.lambda_theorems(prop, 3) {
            if let Some(p) = self.fun_prop_try(run, e, Origin::Decl(thm), &[(at[0], f), (at[1], g)])? {
                return Ok(Some(p));
            }
        }
        Ok(None)
    }

    /// `letCase`: `P (fun x ↦ let y := v; b)`.
    fn fun_prop_let(&mut self, run: &mut Run, prop: Prop, e: Expr, f: Expr) -> R<Option<Expr>> {
        let E::Lam(xn, xbi, xt, lets) = self.m.st_ref().get(f) else { return err("`fun_prop`: a function expected") };
        let E::Let(yn, yt, v, b, _) = self.m.st_ref().get(lets) else { return err("`fun_prop`: a let expected") };
        let yt = self.without_mdata(yt);
        let yt = self.m.st().head_beta(yt);
        let (v, b) = (self.without_mdata(v), self.without_mdata(b));
        if self.m.st_ref().has_loose_bvar(yt, 0) {
            return err("`fun_prop`: a dependent type");
        }
        let yt = self.m.st().lower_loose(yt, 1, 1);
        if !self.m.st_ref().has_loose_bvar(v, 0) {
            let v = self.m.st().lower_loose(v, 1, 1);
            let e2 = self.in_context(|me| {
                let y = me.m.push_local(yn, yt, Some(v), BI::Default, false);
                let y1 = me.m.fvar_id(y);
                let x = me.m.push_local(xn, xt, None, xbi, false);
                let b = me.m.st().instantiate_rev(b, &[x, y]);
                let f = me.m.mk_lambda(&[x], b)?;
                let e = me.set_arg(e, prop.arg, f);
                me.m.mk_let_fvars(&[y1], e, false)
            })?;
            return self.fun_prop(run, e2);
        }
        match (self.m.st_ref().has_loose_bvar(b, 0), self.m.st_ref().has_loose_bvar(b, 1)) {
            (true, true) => {
                let (f, g) = self.in_context(|me| -> R<_> {
                    let x = me.m.push_local(xn, xt, None, xbi, false);
                    let v = me.m.st().instantiate1(v, x);
                    let pair = me.m.n("Prod.mk");
                    let pair = me.const_fresh(pair);
                    let pair = me.m.st().apps(pair, &[xt, yt, x, v]);
                    let g = me.m.mk_lambda(&[x], pair)?;
                    let y = me.m.push_local(yn, yt, None, BI::Default, false);
                    let b = me.m.st().instantiate_rev(b, &[x, y]);
                    Ok((me.uncurry_over(&[x, y], b)?, g))
                })?;
                self.fun_prop_comp(run, prop, e, f, g)
            }
            (true, false) => {
                let f = self.m.st().lam(yn, BI::Default, yt, b);
                let g = self.m.st().lam(xn, BI::Default, xt, v);
                self.fun_prop_comp(run, prop, e, f, g)
            }
            (false, _) => {
                let b = self.m.st().lower_loose(b, 1, 1);
                let f = self.m.st().lam(xn, xbi, xt, b);
                let e = self.set_arg(e, prop.arg, f);
                self.fun_prop(run, e)
            }
        }
    }

    /// `applyMorRules`.
    fn fun_prop_mor(&mut self, run: &mut Run, prop: Prop, e: Expr, d: &Data) -> R<Option<Expr>> {
        for thm in self.general_theorems(MORPHISM, prop, e)? {
            if let Some(p) = self.fun_prop_try(run, e, Origin::Decl(thm), &[])? {
                return Ok(Some(p));
            }
        }
        match self.mor_application(d) {
            Mor::None => err("`fun_prop`: no application of a morphism"),
            Mor::Under => self.fun_prop_rule(run, prop, 4, e),
            Mor::Over => {
                let Parts::Comp(f, g) = self.peel_off(d)? else { return Ok(None) };
                self.fun_prop_comp(run, prop, e, f, g)
            }
            Mor::Exact => Ok(None),
        }
    }

    /// `applyTransitionRules`.
    fn fun_prop_transition(&mut self, run: &mut Run, prop: Prop, e: Expr) -> R<Option<Expr>> {
        if run.transitions + 1 > run.max_transitions {
            return Ok(None);
        }
        run.transitions += 1;
        let mut found = Ok(None);
        for thm in self.general_theorems(TRANSITION, prop, e)? {
            found = self.fun_prop_try(run, e, Origin::Decl(thm), &[]);
            if !matches!(found, Ok(None)) {
                break;
            }
        }
        run.transitions -= 1;
        found
    }

    /// `removeArgRule`.
    fn fun_prop_remove_arg(&mut self, run: &mut Run, prop: Prop, e: Expr, d: &Data) -> R<Option<Expr>> {
        match d.args.last() {
            None => err("`fun_prop`: no argument to remove"),
            Some(a) if a.coe.is_some() => self.fun_prop_mor(run, prop, e, d),
            Some(_) => {
                let Parts::Comp(f, g) = self.peel_off(d)? else { return Ok(None) };
                self.fun_prop_comp(run, prop, e, f, g)
            }
        }
    }

    /// `getDeclTheorems`.
    fn global_theorems(&mut self, prop: Prop, function: Name, d: &Data) -> Vec<FunThm> {
        let table = self.lib_table(FUNCTION);
        let info = self.m.info();
        let entries = table.entries.iter().map(|&i| &info.lib_entries[i]);
        let mut thms: Vec<FunThm> = entries
            .filter(|t| t.names[0] == prop.name && t.names[1] == function)
            .map(|t| FunThm {
                origin: Origin::Decl(t.name),
                main_args: t.nums[3..].iter().map(|&n| n as usize).collect(),
                applied: t.nums[0] as usize,
                comp: t.nums[2] == 1,
            })
            .filter(|t| ordered_subset(&d.main_args, &t.main_args))
            .collect();
        sort_theorems(&mut thms, d.args.len());
        thms
    }

    /// `getLocalTheorems`.
    fn local_theorems(&mut self, run: &Run, prop: Prop, of: Origin, d: &Data) -> R<Vec<FunThm>> {
        let lctx = self.m.lctx();
        let mut thms = Vec::new();
        for x in self.m.ctx_fvars(lctx) {
            let decl = self.m.fdecl(x);
            if !matches!(decl.kind, LocalKind::Default | LocalKind::ImplDetail) {
                continue;
            }
            let ty = decl.ty;
            let ty = self.m.instantiate_mvars(ty);
            let thm = self.in_context(|me| {
                let (_, b) = me.m.forall_telescope(ty);
                let b = me.m.whnf_r(b)?;
                let Some((p, f)) = me.fun_prop_of(b)? else { return Ok(None) };
                if p.name != prop.name {
                    return Ok(None);
                }
                let Shape::Data(h) = me.function_shape(run, f)? else { return Ok(None) };
                if me.function_origin(&h) != of || !ordered_subset(&d.main_args, &h.main_args) {
                    return Ok(None);
                }
                let comp = !matches!(me.decomposition(&h)?, Parts::Uncurried);
                Ok(Some(FunThm { origin: Origin::Local(x), applied: h.args.len(), main_args: h.main_args, comp }))
            })?;
            thms.extend(thm);
        }
        sort_theorems(&mut thms, d.args.len());
        Ok(thms)
    }

    /// `tryTheorems`.
    fn fun_prop_theorems(&mut self, run: &mut Run, prop: Prop, e: Expr, d: &Data, thms: &[FunThm]) -> R<Option<Expr>> {
        let mut parts = None;
        for thm in thms {
            let found = match thm.applied.cmp(&d.args.len()) {
                std::cmp::Ordering::Less => self.fun_prop_remove_arg(run, prop, e, d)?,
                std::cmp::Ordering::Greater => self.fun_prop_rule(run, prop, 4, e)?,
                std::cmp::Ordering::Equal if thm.comp => self.fun_prop_try(run, e, thm.origin, &[])?,
                std::cmp::Ordering::Equal if thm.main_args.len() == d.main_args.len() => {
                    let of = match parts {
                        Some(of) => of,
                        None => self.decomposition(d)?,
                    };
                    parts = Some(of);
                    match of {
                        Parts::Comp(f, g) => self.fun_prop_comp(run, prop, e, f, g)?,
                        _ => self.fun_prop_try(run, e, thm.origin, &[])?,
                    }
                }
                std::cmp::Ordering::Equal => match self.decomposition_over(d, &thm.main_args)? {
                    Some((f, g)) => self.fun_prop_comp(run, prop, e, f, g)?,
                    None => None,
                },
            };
            if found.is_some() {
                return Ok(found);
            }
        }
        Ok(None)
    }

    /// `bvarAppCase`: the head is the variable of the function.
    fn fun_prop_main_app(&mut self, run: &mut Run, prop: Prop, e: Expr, d: &Data) -> R<Option<Expr>> {
        if self.mor_application(d) != Mor::None {
            return self.fun_prop_mor(run, prop, e, d);
        }
        match self.decomposition(d)? {
            Parts::Comp(f, g) => self.fun_prop_comp(run, prop, e, f, g),
            _ => self.fun_prop_rule(run, prop, 2, e),
        }
    }

    /// `fvarAppCase`.
    fn fun_prop_local_app(&mut self, run: &mut Run, prop: Prop, e: Expr, d: &Data) -> R<Option<Expr>> {
        if let Parts::Comp(f, g) = self.decomposition(d)? {
            return self.fun_prop_comp(run, prop, e, f, g);
        }
        let thms = self.local_theorems(run, prop, self.function_origin(d), d)?;
        if let Some(p) = self.fun_prop_theorems(run, prop, e, d, &thms)? {
            return Ok(Some(p));
        }
        if let Some(f) = self.unfold_head_local(d)? {
            let e = self.set_arg(e, prop.arg, f);
            if let Some(p) = self.fun_prop(run, e)? {
                return Ok(Some(p));
            }
        }
        if self.mor_application(d) != Mor::None
            && let Some(p) = self.fun_prop_mor(run, prop, e, d)?
        {
            return Ok(Some(p));
        }
        self.fun_prop_transition(run, prop, e)
    }

    /// `constAppCase`.
    fn fun_prop_const_app(&mut self, run: &mut Run, prop: Prop, e: Expr, d: &Data, c: Name) -> R<Option<Expr>> {
        let global = self.global_theorems(prop, c, d);
        if let Some(p) = self.fun_prop_theorems(run, prop, e, d, &global)? {
            return Ok(Some(p));
        }
        let local = self.local_theorems(run, prop, Origin::Decl(c), d)?;
        if let Some(p) = self.fun_prop_theorems(run, prop, e, d, &local)? {
            return Ok(Some(p));
        }
        if self.mor_application(d) != Mor::None
            && let Some(p) = self.fun_prop_mor(run, prop, e, d)?
        {
            return Ok(Some(p));
        }
        match self.decomposition(d)? {
            Parts::Comp(f, g) => self.fun_prop_comp(run, prop, e, f, g),
            _ => self.fun_prop_transition(run, prop, e),
        }
    }

    /// `funProp`: a proof of `e`.
    fn fun_prop(&mut self, run: &mut Run, e: Expr) -> R<Option<Expr>> {
        let e = self.m.instantiate_mvars(e);
        if let Some(&p) = run.done.get(&e) {
            return Ok(Some(p));
        }
        if run.failed.contains(&e) {
            return Ok(None);
        }
        let found = match self.m.st_ref().get(e) {
            E::Let(..) => self.in_context(|me| {
                let (xs, b) = me.open_lets(e);
                let Some(p) = me.fun_prop(run, b)? else { return Ok(None) };
                me.close_lets(&xs, p, true).map(Some)
            })?,
            E::Pi(..) => self.in_context(|me| {
                let (xs, b) = me.m.forall_telescope(e);
                let Some(p) = me.fun_prop(run, b)? else { return Ok(None) };
                me.m.mk_lambda(&xs, p).map(Some)
            })?,
            E::MData(_, e) => return self.fun_prop(run, e),
            _ => {
                let found = self.with_inc_rec_depth(|me| me.fun_prop_step(run, e))?;
                if found.is_none() {
                    run.failed.insert(e);
                }
                found
            }
        };
        if let Some(p) = found {
            run.done.insert(e, p);
        }
        Ok(found)
    }

    /// `main`.
    fn fun_prop_step(&mut self, run: &mut Run, e: Expr) -> R<Option<Expr>> {
        let Some((prop, f)) = self.fun_prop_of(e)? else { return Ok(None) };
        if run.steps > run.max_steps {
            return err("`fun_prop` failed, maximum number of steps exceeded");
        }
        run.steps += 1;
        if let E::Let(..) = self.m.st_ref().get(f) {
            let e = self.in_context(|me| {
                let (xs, f) = me.open_lets(f);
                let e = me.set_arg(e, prop.arg, f);
                me.close_lets(&xs, e, false)
            })?;
            return self.fun_prop(run, e);
        }
        let d = match self.function_shape(run, f)? {
            Shape::Let(f) => {
                let e = self.set_arg(e, prop.arg, f);
                return self.fun_prop_let(run, prop, e, f);
            }
            Shape::Lam(f) => {
                let e = self.set_arg(e, prop.arg, f);
                return self.fun_prop_rule(run, prop, 4, e);
            }
            Shape::Data(d) => d,
        };
        let f = self.data_expr(&d)?;
        let e = self.set_arg(e, prop.arg, f);
        if d.args.is_empty()
            && d.head == d.main
            && let Some(p) = self.fun_prop_rule(run, prop, 0, e)?
        {
            return Ok(Some(p));
        }
        if d.main_args.is_empty()
            && !self.mentions_main(&d, d.head)
            && let Some(p) = self.fun_prop_rule(run, prop, 1, e)?
        {
            return Ok(Some(p));
        }
        match self.m.st_ref().get(d.head) {
            E::FVar(_) if d.head == d.main => self.fun_prop_main_app(run, prop, e, &d),
            E::FVar(_) => self.fun_prop_local_app(run, prop, e, &d),
            E::Const(c, _) => self.fun_prop_const_app(run, prop, e, &d, c),
            _ => Ok(None),
        }
    }

    // The trees of the theorems on morphisms and of those from one property to another.

    /// `getMorphismTheorems` and `getTransitionTheorems`: the theorems whose statement matches `e`, the closest first.
    fn general_theorems(&mut self, set: &str, prop: Prop, e: Expr) -> R<Vec<Name>> {
        let table = self.lib_table(set);
        let thms: Vec<Name> = {
            let info = self.m.info();
            table.entries.iter().map(|&i| &info.lib_entries[i]).filter(|t| t.names[0] == prop.name).map(|t| t.name).collect()
        };
        if thms.is_empty() {
            return Ok(thms);
        }
        let keys = self.with_settings_off(IOTA | ZETA, None, |me| me.refined_keys(e, false))?;
        let keys = &keys[0];
        let mut found = Vec::new();
        for thm in thms {
            let patterns = match self.fun_prop_keys.get(&thm) {
                Some(patterns) => patterns.clone(),
                None => {
                    let value = self.const_fresh(thm);
                    let ty = self.m.infer(value)?;
                    let ty: Arc<Vec<Vec<RKey>>> = self.in_context(|me| -> R<_> {
                        let (_, _, b) = me.open_statement(ty);
                        Ok(Arc::new(me.refined_keys(b, true)?))
                    })?;
                    self.fun_prop_keys.insert(thm, ty.clone());
                    ty
                }
            };
            for pattern in patterns.iter() {
                if let Some((score, path)) = self.refined_match(pattern, keys)? {
                    found.push((score, path, thm));
                }
            }
        }
        found.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        Ok(found.into_iter().map(|(_, _, thm)| thm).collect())
    }

    /// `forallMetaTelescope`: new metavariables for the binders of `ty`.
    fn open_statement(&mut self, mut ty: Expr) -> (Vec<Expr>, Vec<BI>, Expr) {
        let (mut xs, mut bis) = (Vec::new(), Vec::new());
        while let E::Pi(n, bi, d, b) = self.m.st_ref().get(ty) {
            let d = self.m.st().instantiate_rev(d, &xs);
            let kind = if bi == BI::Inst { MKind::Synthetic } else { MKind::Natural };
            xs.push(self.m.new_mvar_named(d, kind, n));
            bis.push(bi);
            ty = b;
        }
        let ty = self.m.st().instantiate_rev(ty, &xs);
        (xs, bis, ty)
    }

    /// The keys of `e`: for a pattern (`initializeLazyEntryWithEta`), one list for each way of taking apart what may be
    /// an eta redex; else (`encodeExpr`) one list.
    fn refined_keys(&mut self, e: Expr, pattern: bool) -> R<Vec<Vec<RKey>>> {
        self.at_transparency(T::Reducible, |me| {
            me.in_context(|me| {
                let mut stars = pattern.then(Vec::new);
                let lctx = me.m.lctx();
                me.refined_encode(Some(e), lctx, &[], true, &mut stars)
            })
        })
    }

    fn refined_encode(&mut self, e: Option<Expr>, lctx: Ctx, bound: &[u32], root: bool, stars: &mut Option<Vec<u32>>) -> R<Vec<Vec<RKey>>> {
        let Some(mut e) = e else { return Ok(vec![vec![RKey::Star]]) };
        self.with_lctx(lctx, |me| {
            let mut bound = bound.to_vec();
            let mut lams = 0;
            loop {
                if me.is_no_index(e) {
                    let mut keys = vec![RKey::Lam; lams];
                    keys.push(RKey::Star);
                    return Ok(vec![keys]);
                }
                e = me.m.dt_reduce(e, false)?;
                let E::Lam(n, bi, t, b) = me.m.st_ref().get(e) else { break };
                let x = me.m.push_local(n, t, None, bi, false);
                bound.push(me.m.fvar_id(x));
                e = me.m.st().instantiate1(b, x);
                lams += 1;
            }
            let mut out = Vec::new();
            loop {
                let mut taken = stars.clone();
                for tail in me.refined_term(e, &bound, root, &mut taken)? {
                    out.push([vec![RKey::Lam; lams], tail].concat());
                }
                if out.len() == 1 {
                    *stars = taken;
                }
                // `etaPossibilities`.
                let E::App(f, a) = me.m.st_ref().get(e) else { break };
                if stars.is_none() || lams == 0 {
                    break;
                }
                let x = me.m.st().fvar(bound[bound.len() - 1]);
                if !me.is_star_with_arg(x, a) || matches!(me.m.st_ref().get(me.m.st_ref().app_fn(f)), E::MVar(_)) {
                    break;
                }
                e = f;
                lams -= 1;
                bound.pop();
            }
            Ok(out)
        })
    }

    fn is_no_index(&mut self, e: Expr) -> bool {
        matches!(self.m.st_ref().get(e), E::MData(kv, _) if self.m.st_ref().kv_entries(kv).iter().any(|(k, _)| self.m.st_ref().names.display(*k).as_str() == "noindex"))
    }

    fn applied_mvar(&self, e: Expr) -> bool {
        let st = self.m.st_ref();
        st.is_app(e) && matches!(st.get(st.app_fn(e)), E::MVar(_))
    }

    /// Whether `e` is a metavariable applied to arguments, among them `x`.
    fn is_star_with_arg(&self, x: Expr, e: Expr) -> bool {
        self.applied_mvar(e) && self.m.st_ref().app_args(e).1.contains(&x)
    }

    /// The keys of `e`, which is reduced and no lambda (`encodingStepAux` and what follows it).
    fn refined_term(&mut self, e: Expr, bound: &[u32], root: bool, stars: &mut Option<Vec<u32>>) -> R<Vec<Vec<RKey>>> {
        let (f, args) = {
            let (f, args) = self.m.st_ref().app_args(e);
            (f, args.to_vec())
        };
        let n = args.len() as u32;
        let lctx = self.m.lctx();
        // The key, and the terms before and after the arguments whose keys follow.
        let mut terms: Vec<(Option<Expr>, Ctx, Vec<u32>)> = Vec::new();
        let key = match self.m.st_ref().get(f) {
            E::Const(c, _) => {
                if !root && let Some(v) = self.refined_literal(c, &args) {
                    return Ok(vec![vec![RKey::Lit(v)]]);
                }
                RKey::Const(c, n)
            }
            E::Proj(s, ProjIndex::Small(i), x) => {
                let class = self.m.info().classes.contains_key(&s);
                terms.push(((!class).then_some(x), lctx, bound.to_vec()));
                RKey::Proj(s, i, n)
            }
            E::FVar(x) => match bound.iter().rev().position(|&b| b == x) {
                Some(i) => RKey::Bound(i as u32, n),
                None => RKey::Local(x, n),
            },
            E::MVar(m) => {
                return Ok(vec![vec![match stars {
                    Some(stars) if n == 0 => {
                        let i = stars.iter().position(|&s| s == m).unwrap_or_else(|| {
                            stars.push(m);
                            stars.len() - 1
                        });
                        RKey::Labelled(i as u32)
                    }
                    _ => RKey::Star,
                }]]);
            }
            E::Pi(x, bi, t, b) => {
                terms.push((Some(t), lctx, bound.to_vec()));
                let y = self.m.push_local(x, t, None, bi, false);
                let b = self.m.st().instantiate1(b, y);
                let mut inner = bound.to_vec();
                inner.push(self.m.fvar_id(y));
                terms.push((Some(b), self.m.lctx(), inner));
                self.m.set_lctx(lctx);
                RKey::Forall
            }
            E::Nat(_) | E::BigNat(_) | E::Str(_) => return Ok(vec![vec![RKey::Lit(e)]]),
            E::Sort(_) => return Ok(vec![vec![RKey::Sort]]),
            _ => return Ok(vec![vec![RKey::Opaque]]),
        };
        // `getStackEntries`: the arguments that count.
        if !args.is_empty() {
            let mut ty = self.m.infer(f)?;
            let mut start = 0;
            for (i, &a) in args.iter().enumerate() {
                if !matches!(self.m.st_ref().get(ty), E::Pi(..)) {
                    ty = self.m.st().instantiate_rev(ty, &args[start..i]);
                    start = i;
                    ty = self.whnf_d(ty)?;
                }
                let E::Pi(_, bi, d, b) = self.m.st_ref().get(ty) else { return err("`fun_prop`: a function expected") };
                let out = self.m.n("outParam");
                let ignored = self.m.st_ref().head_const(d) == Some(out)
                    || match bi {
                        BI::Inst => true,
                        BI::Implicit | BI::StrictImplicit => !self.m.is_type(a)?,
                        BI::Default => self.m.is_proof(a)?,
                    };
                terms.push(((!ignored).then_some(a), lctx, bound.to_vec()));
                ty = b;
            }
        }
        let mut lists = vec![(vec![key], stars.clone())];
        for (term, lctx, bound) in terms {
            let mut next = Vec::new();
            for (keys, taken) in lists {
                let mut taken = taken;
                for tail in self.refined_encode(term, lctx, &bound, false, &mut taken)? {
                    let mut keys = keys.clone();
                    keys.extend(tail);
                    next.push((keys, taken.clone()));
                }
            }
            lists = next;
        }
        if let [(_, taken)] = lists.as_slice() {
            *stars = taken.clone();
        }
        Ok(lists.into_iter().map(|(keys, _)| keys).collect())
    }

    /// `toNatLit?`, of the numerals `OfNat.ofNat _ n _`.
    fn refined_literal(&mut self, c: Name, args: &[Expr]) -> Option<Expr> {
        let of_nat = self.m.n("OfNat.ofNat");
        if c != of_nat || args.len() != 3 {
            return None;
        }
        matches!(self.m.st_ref().get(args[1]), E::Nat(_) | E::BigNat(_)).then_some(args[1])
    }

    /// The score of a match of `pattern` with `keys`, and the choices on the path, those tried first the smallest.
    fn refined_match(&mut self, pattern: &[RKey], keys: &[RKey]) -> R<Option<(u32, Vec<u32>)>> {
        let end = |from: usize| {
            let (mut at, mut open) = (from, 1);
            while open > 0 {
                open = open - 1 + keys[at].arity();
                at += 1;
            }
            at
        };
        let mut stars: FxHashMap<u32, (usize, usize)> = Default::default();
        let (mut at, mut score, mut path) = (0, 0, Vec::new());
        for key in pattern {
            if at >= keys.len() {
                return Ok(None);
            }
            match key {
                RKey::Star => {
                    at = end(at);
                    path.push(u32::MAX);
                }
                RKey::Labelled(i) => {
                    let to = end(at);
                    match stars.get(i) {
                        Some(&(a, b)) => {
                            if keys[a..b] != keys[at..to] {
                                return Ok(None);
                            }
                            for key in &keys[at..to] {
                                score += self.refined_score(key);
                            }
                        }
                        None => {
                            stars.insert(*i, (at, to));
                        }
                    }
                    at = to;
                    path.push(u32::MAX - 1 - i);
                }
                key => {
                    if *key != keys[at] || *key == RKey::Opaque {
                        return Ok(None);
                    }
                    at += 1;
                    score += 1;
                    path.push(0);
                }
            }
        }
        Ok((at == keys.len()).then_some((score, path)))
    }

    /// `Key.score`: the types count less.
    fn refined_score(&self, key: &RKey) -> u32 {
        let mut ty = match *key {
            RKey::Const(c, _) => match self.m.find(c) {
                Some(k) => k.ty,
                None => return 10,
            },
            RKey::Local(x, _) => self.m.fdecl(x).ty,
            _ => return 10,
        };
        loop {
            match self.m.st_ref().get(ty) {
                E::Pi(_, _, _, b) => ty = b,
                E::Sort(_) => return 1,
                _ => return 10,
            }
        }
    }
}

fn sort_theorems(thms: &mut [FunThm], applied: usize) {
    lean_qsort(thms, &|a, b| {
        let of = |t: &FunThm| (t.applied.abs_diff(applied), t.main_args.len());
        of(a) < of(b)
    });
}
