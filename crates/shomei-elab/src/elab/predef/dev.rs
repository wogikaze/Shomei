//! Development corpus for the definition machinery, independent of the front end: a structurally recursive
//! constant's `_sunfold` holds its pre-definition value (recursive calls as constants, nested proofs abstracted), so
//! `add_pre_definitions` can run on stock's pre-definition and the gate compares the constants it makes with
//! stock's. The constants under the target that value mentions (matchers, abstracted proofs) are copied from stock
//! as auxiliary declarations, standing in for the front end's.
use crate::meta::alpha_eq;
use super::super::Elab;
use super::super::decl::{AuxDecl, AuxKind, Elaborated};
use super::termination::TerminationMeasure;
use super::{Modifiers, PreDef, TerminationHints};
use crate::core::Core;
use crate::env::{Block, Kind};
use crate::expr::{E, Expr, ProjIndex};
use crate::meta::{Meta, R, err};
use crate::name::Name;
use crate::syntax::Syntax;

/// The constants mentioned by `es` that are strictly under `target`, and those they mention in turn, dependencies
/// first.
fn deps_under(m: &Meta, target: Name, es: &[Expr]) -> Vec<Name> {
    fn visit(m: &Meta, target: Name, e: Expr, out: &mut Vec<Name>, seen: &mut rustc_hash::FxHashSet<Expr>) {
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            match m.st.get(e) {
                E::Const(c, _) => {
                    if c != target && under_target(&m.st.names, target, c) && !out.contains(&c) {
                        let Some(k) = m.env.get(&m.st, c) else { continue };
                        let (ty, v) = (k.ty, m.env.value(&m.st, k));
                        visit(m, target, ty, out, seen);
                        if let Some(v) = v {
                            visit(m, target, v, out, seen);
                        }
                        if !out.contains(&c) {
                            out.push(c);
                        }
                    }
                }
                E::App(f, a) => stack.extend([a, f]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([b, t]),
                E::Let(_, t, v, b, _) => stack.extend([b, v, t]),
                E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
    }
    let mut out = Vec::new();
    let mut seen = rustc_hash::FxHashSet::default();
    for &e in es {
        visit(m, target, e, &mut out, &mut seen);
    }
    out
}

/// `predef-lines ENV OUT`: a corpus line for each structurally recursive constant of the environment that is not
/// mutually recursive, with `"predefDev": true`.
pub fn lines(m: &mut Meta, out: &str) {
    use std::io::Write;
    let mut names: Vec<Name> = m.info.structural_rec.keys();
    names.sort_by_key(|&n| m.st.names.display(n));
    let mut sunfolds: rustc_hash::FxHashMap<Name, Expr> = Default::default();
    for &n in &names {
        let su = m.st.names.str(n, "_sunfold");
        if let Some(v) = m.env.get(&m.st, su).and_then(|c| m.env.value(&m.st, c)) {
            sunfolds.insert(n, v);
        }
    }
    let mut w = std::io::BufWriter::new(std::fs::File::create(out).expect("out"));
    let mut count = 0;
    for n in names {
        let su = m.st.names.str(n, "_sunfold");
        let f = m.st.names.str_scoped(n, "_f");
        let Some(v) = m.env.get(&m.st, su).and_then(|c| m.env.value(&m.st, c)) else { continue };
        // A mutual block appears once, under its first member.
        let group = structural_group(n, &mut |c| sunfolds.get(&c).copied(), &m.st);
        if group.iter().any(|&g| m.st.names.display(g) < m.st.names.display(n)) {
            continue;
        }
        let mut aux = Vec::new();
        for &g in &group {
            let ty = m.env.get(&m.st, g).map(|c| c.ty).unwrap();
            let gsu = m.st.names.str(g, "_sunfold");
            let gv = m.env.get(&m.st, gsu).and_then(|c| m.env.value(&m.st, c)).unwrap();
            if g != n {
                aux.push(g);
            }
            for d in deps_under(m, g, &[ty, gv]) {
                if !aux.contains(&d) {
                    aux.push(d);
                }
            }
            let gf = m.st.names.str_scoped(g, "_f");
            if m.env.contains(gf) {
                aux.push(gf);
            }
            aux.push(gsu);
        }
        let _ = (f, v);
        let aux: Vec<serde_json::Value> = aux.iter().map(|&a| crate::name::name_json(&m.st.names, a)).collect();
        let line = serde_json::json!({
            "module": "dev",
            "name": crate::name::name_json(&m.st.names, n),
            "kind": "definition",
            "preamble": [],
            "decl": null,
            "aux": aux,
            "predefDev": true,
        });
        writeln!(w, "{line}").unwrap();
        count += 1;
    }
    // Well-founded recursion: each function's pre-definition is the right side of its `eq_def`; a mutual block,
    // whose functions call the same `_mutual` function, appears once, under its first member.
    let mut wfs: Vec<Name> = m.info.wf_rec.to_vec();
    wfs.sort_by_key(|&n| m.st.names.display(n));
    let heads: Vec<(Name, Option<Name>)> = wfs.iter().map(|&n| (n, wf_head(m, n))).collect();
    for &(n, head) in &heads {
        let Some(head) = head else { continue };
        let group: Vec<Name> = if head == n { vec![n] } else { heads.iter().filter(|(_, h)| *h == Some(head)).map(|(g, _)| *g).collect() };
        if group[0] != n {
            continue;
        }
        let mut aux = Vec::new();
        let mut ok = true;
        for &g in &group {
            let ed = m.st.names.str(g, "eq_def");
            let (Some(c), Some(eq)) = (m.env.get(&m.st, g), m.env.get(&m.st, ed)) else {
                ok = false;
                break;
            };
            if g != n {
                aux.push(g);
            }
            for d in deps_under(m, g, &[c.ty, eq.ty]) {
                if !aux.contains(&d) {
                    aux.push(d);
                }
            }
        }
        if !ok {
            continue;
        }
        if head != n {
            aux.push(head);
        }
        // The unfolding equations Lean proves eagerly.
        for &g in group.iter().chain(std::iter::once(&head)) {
            let ed = m.st.names.str(g, "eq_def");
            if m.env.contains(ed) && !aux.contains(&ed) {
                aux.push(ed);
            }
        }
        let aux: Vec<serde_json::Value> = aux.iter().map(|&a| crate::name::name_json(&m.st.names, a)).collect();
        let line = serde_json::json!({
            "module": "dev",
            "name": crate::name::name_json(&m.st.names, n),
            "kind": "definition",
            "preamble": [],
            "decl": null,
            "aux": aux,
            "predefDev": true,
        });
        writeln!(w, "{line}").unwrap();
        count += 1;
    }
    // `partial` definitions: opaque constants compiled through `f._unsafe_rec`.
    let mut partials: Vec<Name> = Vec::new();
    for i in 0..m.st.names.len() as u32 {
        let n = Name(i);
        if matches!(m.env.get(&m.st, n).map(|c| &c.kind), Some(Kind::Opaque { .. })) {
            let ur = m.st.names.str(n, "_unsafe_rec");
            if m.env.contains(ur) {
                partials.push(n);
            }
        }
    }
    partials.sort_by_key(|&n| m.st.names.display(n));
    for n in partials {
        let ty = m.env.get(&m.st, n).unwrap().ty;
        let aux: Vec<serde_json::Value> = deps_under(m, n, &[ty]).iter().map(|&a| crate::name::name_json(&m.st.names, a)).collect();
        let line = serde_json::json!({
            "module": "dev",
            "name": crate::name::name_json(&m.st.names, n),
            "kind": "definition",
            "preamble": [],
            "decl": null,
            "aux": aux,
            "predefDev": true,
        });
        writeln!(w, "{line}").unwrap();
        count += 1;
    }
    eprintln!("{count} declarations");
}

impl<C: Core> Elab<C> {
    /// The development driver: stock's pre-definition of `decl_name` through `add_pre_definitions`, read with
    /// `hidden` lifted: from `_unsafe_rec` for a `partial` definition, from `_sunfold` for structural recursion,
    /// and from `eq_def` for well-founded recursion, with its termination measure from stock's relation.
    pub fn predef_dev(&mut self, hidden: &[Name]) -> R<Elaborated> {
        let d = self.predef_dev_core(hidden)?;
        if std::env::var_os("LEAP_PREDEF_FUNIND").is_some() {
            self.dev_fun_ind_check(hidden, &d);
        }
        Ok(d)
    }

    /// `LEAP_PREDEF_FUNIND`: the functional induction and case splitting principles stock has for the definitions,
    /// derived from ours with stock's hidden, statements compared and values type checked.
    fn dev_fun_ind_check(&mut self, hidden: &[Name], d: &Elaborated) {
        let target = self.decl_name;
        let Some(info) = self.rec_eqn_infos.get(&target).cloned() else { return };
        let (names, non_rec) = match &*info {
            super::fun_ind::RecEqnInfo::Wf { decl_names, non_rec, .. } => (decl_names.clone(), Some(*non_rec)),
            super::fun_ind::RecEqnInfo::Structural { decl_names, .. } => (decl_names.clone(), None),
        };
        if !self.m.find(target).is_some_and(|c| c.has_value()) {
            let hints = self.regular_hints(d.value);
            self.add_realized(crate::env::Const { name: target, lparams: d.lparams.clone(), ty: d.ty, kind: Kind::Def { value: d.value, hints, all: Block::Alone, partial: false }, unsafe_: false });
        }
        let suffixes = ["induct", "induct_unfolding", "mutual_induct", "mutual_induct_unfolding", "fun_cases", "fun_cases_unfolding"];
        let mut fns = names.clone();
        fns.extend(non_rec.filter(|n| !names.contains(n)));
        let mut stock: Vec<Name> = Vec::new();
        for &f in &fns {
            for s in suffixes {
                let n = self.m.st().names.str(f, s);
                if self.m.env_get(n).is_some() {
                    stock.push(n);
                }
            }
        }
        let mut hide = hidden.to_vec();
        hide.extend(stock.iter().copied());
        for &n in &stock {
            let (f, s) = (self.m.st_ref().names.prefix(n), self.m.st_ref().names.last_str(n).unwrap().to_string());
            self.m.set_hidden(&hide);
            let unfolding = s.ends_with("_unfolding");
            let r = if s.starts_with("fun_cases") { self.derive_cases(unfolding, f) } else if names.contains(&f) { self.derive_induction(unfolding, f) } else { self.derive_induction(unfolding, names[0]) };
            let shown = self.m.st_ref().names.display(n);
            let ours = self.m.find(n).cloned();
            self.m.set_hidden(hidden);
            let theirs = self.m.env_get(n).cloned().unwrap();
            match (r, ours) {
                (Err(e), _) => eprintln!("funind-check {shown}: failed: {}", &format!("{e:?}")[..format!("{e:?}").len().min(300)]),
                (Ok(_), None) => eprintln!("funind-check {shown}: failed: not made"),
                (Ok(_), Some(c)) => {
                    let same = alpha_eq(self.m.st_ref(), c.ty, theirs.ty, &mut rustc_hash::FxHashSet::default()) && c.lparams == theirs.lparams;
                    let checks = match self.m.const_value(&c) {
                        Some(v) => self.m.infer(v).and_then(|t| self.m.is_def_eq(t, c.ty)).unwrap_or(false),
                        None => false,
                    };
                    let verdict = if same {
                        "same"
                    } else if c.lparams == theirs.lparams && alpha_eq_proofs(self, c.ty, theirs.ty, &mut rustc_hash::FxHashSet::default()) {
                        "same up to aux-lemma names"
                    } else {
                        "differ"
                    };
                    eprintln!("funind-check {shown}: {verdict}{}", if checks { "" } else { " (value does not check)" });
                    if !same && std::env::var_os("LEAP_PREDEF_SHOW").is_some() {
                        let (x, y) = first_diff(self.m.st_ref(), c.ty, theirs.ty);
                        eprintln!("  ours:  {}\n  stock: {}", self.show(x), self.show(y));
                        if let Some(depth) = std::env::var("LEAP_PREDEF_FULL").ok().and_then(|d| d.parse().ok()) {
                            eprintln!("  ours full:  {}\n  stock full: {}", crate::pp::pp(&self.m, c.ty, depth), crate::pp::pp(&self.m, theirs.ty, depth));
                        }
                        // The unfolding equations the `_unfolding` variants rewrite with.
                        for g in fns.clone() {
                            let eq = self.eq_like_name(g, "eq_def");
                            let ours = self.m.find(eq).map(|k| k.ty);
                            let stock = self.m.env_get(eq).map(|k| k.ty);
                            if let (Some(a), Some(b)) = (ours, stock)
                                && !alpha_eq(self.m.st_ref(), a, b, &mut rustc_hash::FxHashSet::default())
                            {
                                let (x, y) = first_diff(self.m.st_ref(), a, b);
                                eprintln!("  {} ours:  {}\n  {} stock: {}", self.m.st_ref().names.display(eq), self.show(x), self.m.st_ref().names.display(eq), self.show(y));
                            }
                        }
                    }
                }
            }
        }
        self.m.set_hidden(hidden);
    }

    /// Whether the fixpoint of our unary function for `target` (`WellFounded.fix` or `WellFounded.Nat.fix`, with its
    /// relation or measure) is stock's.
    fn dev_wf_relation_is_stocks(&mut self, target: Name, d: Option<&Elaborated>) -> bool {
        let Some(info) = self.rec_eqn_infos.get(&target).cloned() else { return true };
        let super::fun_ind::RecEqnInfo::Wf { non_rec, .. } = &*info else { return true };
        let ours = if *non_rec == target {
            d.map(|d| d.value)
        } else {
            self.aux_decls.iter().find(|a| a.name == *non_rec).map(|a| a.value)
        };
        let stock = self.m.env_get(*non_rec).and_then(|k| self.m.const_value(k));
        let (Some(a), Some(b)) = (ours, stock) else { return true };
        let fix_of = |st: &crate::env::Store, mut e: Expr| {
            while let E::Lam(_, _, _, b) = st.get(e) {
                e = b;
            }
            let (f, args) = st.app_args(e);
            (st.const_name(f), args.get(2).copied())
        };
        let ((fa, ra), (fb, rb)) = (fix_of(self.m.st_ref(), a), fix_of(self.m.st_ref(), b));
        fa == fb
            && match (ra, rb) {
                (Some(x), Some(y)) => alpha_eq(self.m.st_ref(), x, y, &mut rustc_hash::FxHashSet::default()),
                _ => ra.is_none() && rb.is_none(),
            }
    }

    fn predef_dev_core(&mut self, hidden: &[Name]) -> R<Elaborated> {
        let target = self.decl_name;
        self.m.set_hidden(&[]);
        let read = self.dev_read(target);
        self.m.set_hidden(hidden);
        let (preds, consts, measure) = read?;
        let p = preds[0].clone();
        self.copy_aux(consts)?;
        match measure {
            Some(ms) => {
                // GuessLex first, as for definitions without `termination_by`; stock's measures when it fails.
                let aux0 = self.aux_decls.len();
                let s = self.m.save();
                let lctx = self.m.lctx();
                // A relation other than stock's means the source had `termination_by`, which the corpus line lacks.
                let guessed = match self.wf_recursion(&preds, vec![None; preds.len()], target, &mut Default::default()) {
                    Ok(d) if self.dev_wf_relation_is_stocks(target, d.as_ref()) => Ok(d),
                    Ok(_) => Err("guessLex chose another relation than stock's".to_string()),
                    Err(e) => Err(format!("guessLex failed: {e:?}")),
                };
                let d = match guessed {
                    Ok(d) => d,
                    Err(why) => {
                        eprintln!("predef-dev: {}: {why}, using stock's measures", self.m.st_ref().names.display(target));
                        self.m.restore(s);
                        self.m.set_lctx(lctx);
                        self.aux_decls.truncate(aux0);
                        self.wf_recursion(&preds, ms.into_iter().map(Some).collect(), target, &mut Default::default())?
                    }
                };
                let d = d.ok_or_else(|| crate::meta::Ex::error("no target"))?;
                self.dev_report(target, aux0, &d);
                Ok(d)
            }
            // A stock opaque constant comes from a recursive clique of `partial` definitions, possibly with others
            // the development corpus leaves out, so it takes the `partial` path even when it does not call itself.
            None if p.modifiers.partial => {
                let aux0 = self.aux_decls.len();
                let d = self.add_partial(std::slice::from_ref(&p), target)?.ok_or_else(|| crate::meta::Ex::error("no target"))?;
                self.dev_report(target, aux0, &d);
                Ok(d)
            }
            None => self.add_pre_definitions_dev(preds),
        }
    }

    /// The stock pre-definition of `target`, the constants under it that it mentions, and for well-founded
    /// recursion its termination measure.
    fn dev_read(&mut self, target: Name) -> R<(Vec<PreDef>, Vec<crate::env::Const>, Option<Vec<TerminationMeasure>>)> {
        let Some(f) = self.m.find(target).cloned() else { return err("no target") };
        let mk = |value: Expr, partial: bool, num_section_vars: usize| PreDef {
            ref_: Syntax::missing(),
            kind: super::super::decl::DeclKind::Def,
            example: false,
            lparams: f.lparams.clone(),
            modifiers: Modifiers { partial, ..Modifiers::default() },
            name: target,
            binders: Syntax::missing(),
            num_section_vars,
            ty: f.ty,
            value,
            termination: TerminationHints::none(),
        };
        let ur = self.m.st().names.str(target, "_unsafe_rec");
        if let (Kind::Opaque { .. }, Some(v)) = (&f.kind, self.m.find(ur).and_then(|u| self.m.const_value(u))) {
            // A `partial` definition: its compiled `_unsafe_rec` is the pre-definition, recursive calls renamed.
            let value = self.m.st().replace(v, &mut |st, e, _| match st.get(e) {
                E::Const(c, us) if c == ur => Some(st.cnst_l(target, us)),
                _ => None,
            });
            let deps = deps_under_find(self, target, &[f.ty]);
            return Ok((vec![mk(value, true, 0)], deps, None));
        }
        if self.m.info().wf_rec.contains(&target) {
            let (preds, consts, measures) = self.dev_wf_group(target, &mk)?;
            return Ok((preds, consts, Some(measures)));
        }
        // Structural recursion, with the other members of a mutual block in the order of their functionals in
        // the target's `.brecOn`.
        let sunfold = |me: &mut Self, c: Name| -> Option<Expr> {
            if !me.m.info().structural_rec.contains_key(&c) {
                return None;
            }
            let su = me.m.st().names.str(c, "_sunfold");
            me.m.find(su).and_then(|k| me.m.const_value(k))
        };
        let mut sus: rustc_hash::FxHashMap<Name, Expr> = Default::default();
        let mut todo = vec![target];
        while let Some(c) = todo.pop() {
            if sus.contains_key(&c) {
                continue;
            }
            let Some(v) = sunfold(self, c) else { continue };
            sus.insert(c, v);
            let st = self.m.st_ref();
            let mut stack = vec![v];
            let mut seen = rustc_hash::FxHashSet::default();
            while let Some(e) = stack.pop() {
                if !seen.insert(e) {
                    continue;
                }
                match st.get(e) {
                    E::Const(k, _) => todo.push(k),
                    E::App(x, y) => stack.extend([x, y]),
                    E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                    E::Let(_, t, x, b, _) => stack.extend([t, x, b]),
                    E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                    _ => {}
                }
            }
        }
        let mut group = structural_group(target, &mut |c| sus.get(&c).copied(), self.m.st_ref());
        if group.len() > 1 {
            let fs: Vec<Name> = group.iter().map(|&g| self.m.st().names.str_scoped(g, "_f")).collect();
            let fv = self.m.const_value(&f).ok_or_else(|| crate::meta::Ex::error("target without value"))?;
            let order = self.used_among(fv, &fs);
            let mut keyed: Vec<(usize, Name)> = group.iter().zip(&fs).map(|(&g, gf)| (order.iter().position(|o| o == gf).unwrap_or(usize::MAX), g)).collect();
            keyed.sort_by_key(|&(k, _)| k);
            group = keyed.into_iter().map(|(_, g)| g).collect();
        }
        let mut preds = Vec::new();
        let mut all_consts: Vec<crate::env::Const> = Vec::new();
        for &g in &group {
            let Some(gc) = self.m.find(g).cloned() else { return err("no group member") };
            let value = sus[&g];
            let consts = deps_under_find(self, g, &[gc.ty, value]);
            let (value, consts, nsv) = self.dev_inline_proofs(g, value, consts);
            for c in consts {
                if !all_consts.iter().any(|k| k.name == c.name) {
                    all_consts.push(c);
                }
            }
            preds.push(PreDef { name: g, lparams: gc.lparams.clone(), ty: gc.ty, ..mk(value, false, nsv) });
        }
        Ok((preds, all_consts, None))
    }

    /// Stock's abstracted proofs back inline: the pre-definition before `abstractNestedProofs`. A proof that takes
    /// the function applied to its section variables was abstracted before (in its body's elaboration) and stays,
    /// as in the pre-definition; the section variables are those arguments.
    fn dev_inline_proofs(&mut self, target: Name, value: Expr, consts: Vec<crate::env::Const>) -> (Expr, Vec<crate::env::Const>, usize) {
        let mut num_section_vars = 0;
        let mut kept: Vec<Name> = Vec::new();
        // Stock's `_f` helper of structural recursion is the pre-definition's functional without
        // `abstractNestedProofs`: the proofs it mentions were abstracted before.
        let f_name = self.m.st().names.str_scoped(target, "_f");
        if let Some(fv) = self.m.env_get(f_name).and_then(|k| self.m.const_value(k)) {
            let st = self.m.st_ref();
            let mut todo = vec![fv];
            let mut seen = rustc_hash::FxHashSet::default();
            while let Some(e) = todo.pop() {
                if !seen.insert(e) {
                    continue;
                }
                match st.get(e) {
                    E::Const(c, _) if st.names.last_str(c).is_some_and(|s| s.starts_with("_proof_")) => {
                        if !kept.contains(&c) {
                            kept.push(c);
                        }
                    }
                    E::App(f, a) => todo.extend([f, a]),
                    E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([t, b]),
                    E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
                    E::Proj(_, _, x) | E::MData(_, x) => todo.push(x),
                    _ => {}
                }
            }
        }
        let mut stack = vec![value];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            let (h, args) = self.m.st_ref().app_args(e);
            if let Some(c) = self.m.st_ref().const_name(h) {
                for &a in args.iter() {
                    let (ah, aargs) = self.m.st_ref().app_args(a);
                    if self.m.st_ref().const_name(ah) == Some(target) && matches!(self.m.find(c).map(|k| &k.kind), Some(Kind::Thm { .. })) {
                        num_section_vars = num_section_vars.max(aargs.len());
                        if !kept.contains(&c) {
                            kept.push(c);
                        }
                    }
                }
            }
            match self.m.st_ref().get(e) {
                E::App(f, a) => stack.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
        let is_proof = |me: &Self, c: &crate::env::Const| {
            matches!(c.kind, Kind::Thm { .. }) && me.m.st_ref().names.last_str(c.name).is_some_and(|s| s.starts_with("_proof_")) && !kept.contains(&c.name)
        };
        let (mut proofs, consts): (Vec<_>, Vec<_>) = consts.into_iter().partition(|c| is_proof(self, c));
        // Lean's auxiliary lemma cache reuses the proofs of other declarations: those are inlined too.
        let mut todo = vec![value];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(e) = todo.pop() {
            if !seen.insert(e) {
                continue;
            }
            match self.m.st_ref().get(e) {
                E::Const(c, _) => {
                    if let Some(k) = self.m.find(c).cloned()
                        && is_proof(self, &k)
                        && !proofs.iter().any(|p| p.name == c)
                    {
                        todo.push(self.m.const_value(&k).unwrap());
                        proofs.push(k);
                    }
                }
                E::App(f, a) => todo.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([t, b]),
                E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
                E::Proj(_, _, x) | E::MData(_, x) => todo.push(x),
                _ => {}
            }
        }
        let proof_vals: Vec<(Name, Vec<Name>, Expr)> = proofs.iter().map(|p| (p.name, p.lparams.clone(), self.m.const_value(p).unwrap())).collect();
        let names: Vec<Name> = proof_vals.iter().map(|(n, _, _)| *n).collect();
        let mut value = value;
        while self.mentions_any(value, &names) {
            value = self.m.st().replace(value, &mut |st, e, _| {
                let (h, args) = st.app_args(e);
                let E::Const(c, us) = st.get(h) else { return None };
                let (_, lparams, v) = proof_vals.iter().find(|(n, _, _)| *n == c)?;
                let us = st.lv.list_get(us).to_vec();
                let v = st.instantiate_lparams(*v, lparams, &us);
                Some(st.beta(v, &args))
            });
        }
        // The export drops `nonDep`; the `let`s of stock's values are `have`s (Lean's `letToHave`).
        let value = to_have(self.m.st(), value);
        (value, consts, num_section_vars)
    }

    /// The pre-definitions of `target`'s block of well-founded recursion, in the order of their packing, with the
    /// constants under them and their termination measures from stock's relation: the packed measure of its
    /// `invImage` (or `WellFounded.Nat.fix`) applied to each function's packed parameters.
    fn dev_wf_group(&mut self, target: Name, mk: &dyn Fn(Expr, bool, usize) -> PreDef) -> R<(Vec<PreDef>, Vec<crate::env::Const>, Vec<TerminationMeasure>)> {
        let Some(head) = self.dev_wf_head(target) else { return err("no unary function") };
        let mut members: Vec<(usize, Name)> = Vec::new();
        if head == target {
            members.push((0, target));
        } else {
            let wfs: Vec<Name> = self.m.info().wf_rec.to_vec();
            for g in wfs {
                if self.dev_wf_head(g) == Some(head) {
                    let idx = self.dev_wf_index(g)?;
                    members.push((idx, g));
                }
            }
            members.sort_by_key(|&(i, _)| i);
        }
        let Some(hv) = self.m.find(head).and_then(|c| self.m.const_value(c)) else { return err("unary function without value") };
        let saved = self.m.lctx();
        let r = (|| {
            let (fixed, body) = self.lambda_telescope(hv);
            let (h, args) = self.m.st_ref().app_args(body);
            let hn = self.m.st_ref().const_name(h).map(|n| self.m.st_ref().names.display(n));
            let packed = match hn.as_deref() {
                Some("WellFounded.Nat.fix") => args[2],
                Some("WellFounded.fix") => {
                    let E::Proj(_, ProjIndex::Small(0), rel) = self.m.st_ref().get(args[2]) else { return err("unexpected relation") };
                    let (ih, iargs) = self.m.st_ref().app_args(rel);
                    if self.m.st_ref().const_name(ih).map(|n| self.m.st_ref().names.display(n)).as_deref() != Some("invImage") {
                        return err("relation is not an invImage");
                    }
                    iargs[2]
                }
                _ => return err("unary value is not a fixpoint"),
            };
            let E::Lam(_, _, dom, _) = self.m.st_ref().get(packed) else { return err("packed measure is not a function") };
            let n = members.len();
            let mut preds = Vec::new();
            let mut consts: Vec<crate::env::Const> = Vec::new();
            let mut measures = Vec::new();
            for &(_, g) in &members {
                let Some(gc) = self.m.find(g).cloned() else { return err("no member") };
                let ed = self.m.st().names.str(g, "eq_def");
                let Some(eq) = self.m.find(ed).cloned() else { return err("no eq_def") };
                let saved2 = self.m.lctx();
                let value = (|| {
                    let (xs, body) = self.m.forall_telescope(eq.ty);
                    let Some((_, _, rhs)) = self.match_eq(body)? else { return err("eq_def is not an equation") };
                    self.m.mk_lambda(&xs, rhs)
                })();
                self.m.set_lctx(saved2);
                let value = value?;
                let cs = deps_under_find(self, g, &[gc.ty, value]);
                let (value, cs, nsv) = self.dev_inline_proofs(g, value, cs);
                for c in cs {
                    if !consts.iter().any(|k| k.name == c.name) {
                        consts.push(c);
                    }
                }
                let value = to_have(self.m.st(), value);
                preds.push(PreDef { name: g, lparams: gc.lparams.clone(), ty: gc.ty, ..mk(value, false, nsv) });
            }
            // Each member's measure: its parameters in declaration order, the fixed ones (in `FixedParamPerms`
            // order) for the unary function's fixed prefix, the varying ones packed and injected.
            self.add_rec_funs_as_axioms(&preds);
            let perms = self.fixed_param_perms(&preds)?;
            for (i, p) in preds.iter().enumerate() {
                let saved2 = self.m.lctx();
                let m = (|| {
                    let (params, _) = self.forall_bounded(p.ty, perms.perms[i].len())?;
                    let fx = super::fixed_params::pick_fixed(&perms.perms[i], &params);
                    let ys = super::fixed_params::pick_varying(&perms.perms[i], &params);
                    if fx.len() != fixed.len() {
                        return err("fixed parameters differ from stock's");
                    }
                    let mut packed_i = packed;
                    for (&s, &o) in fixed.iter().zip(&fx) {
                        let si = self.m.fvar_id(s);
                        packed_i = self.replace_fvar(packed_i, si, o);
                    }
                    let summand = self.dev_summand(dom, i, n)?;
                    let tuple = self.dev_pack(summand, &ys)?;
                    let arg = self.dev_inject(dom, i, n, tuple)?;
                    let body = self.m.st().beta(packed_i, &[arg]);
                    let body = self.m.whnf_core(body)?;
                    self.m.mk_lambda(&params, body)
                })();
                self.m.set_lctx(saved2);
                measures.push(TerminationMeasure { structural: false, fn_: m?, ref_: crate::syntax::Syntax::missing() });
            }
            Ok((preds, consts, measures))
        })();
        self.m.set_lctx(saved);
        r
    }

    /// The unary function a well-founded definition's value calls (`_unary`, `_mutual`), or itself when its own
    /// value is the fixpoint.
    fn dev_wf_head(&mut self, c: Name) -> Option<Name> {
        let v = self.m.find(c).and_then(|k| self.m.const_value(k))?;
        let mut b = v;
        while let E::Lam(_, _, _, x) = self.m.st_ref().get(b) {
            b = x;
        }
        let h = self.m.st_ref().app_fn(b);
        let hn = self.m.st_ref().const_name(h)?;
        let names = &self.m.st_ref().names;
        match names.last_str(names.erase_macro_scopes(hn)) {
            Some("_unary" | "_mutual") => Some(hn),
            _ => Some(c),
        }
    }

    /// The position of a mutual block's function in the packing: the `PSum.inr`s around its argument.
    fn dev_wf_index(&mut self, c: Name) -> R<usize> {
        let Some(v) = self.m.find(c).and_then(|k| self.m.const_value(k)) else { return err("no value") };
        let mut b = v;
        while let E::Lam(_, _, _, x) = self.m.st_ref().get(b) {
            b = x;
        }
        let (_, args) = self.m.st_ref().app_args(b);
        let Some(&a) = args.last() else { return err("unary call without argument") };
        let inr = self.m.n("PSum.inr");
        let mut a = a;
        let mut i = 0;
        loop {
            let (h, xs) = self.m.st_ref().app_args(a);
            if self.m.st_ref().const_name(h) == Some(inr) && xs.len() == 3 {
                i += 1;
                a = xs[2];
            } else {
                return Ok(i);
            }
        }
    }

    /// Summand `i` of the `PSum` nest `t` of `n` summands.
    fn dev_summand(&mut self, t: Expr, i: usize, n: usize) -> R<Expr> {
        if n == 1 {
            return Ok(t);
        }
        let (_, args) = self.m.st_ref().app_args(t);
        if args.len() != 2 {
            return err("expected PSum");
        }
        if i == 0 { Ok(args[0]) } else { self.dev_summand(args[1], i - 1, n - 1) }
    }

    /// `x` of summand `i` injected into the `PSum` nest `t` of `n` summands.
    fn dev_inject(&mut self, t: Expr, i: usize, n: usize, x: Expr) -> R<Expr> {
        if n == 1 {
            return Ok(x);
        }
        let (h, args) = self.m.st_ref().app_args(t);
        let E::Const(_, us) = self.m.st_ref().get(h) else { return err("expected PSum") };
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        if i == 0 {
            let c = self.m.n("PSum.inl");
            let c = self.cnst(c, &us);
            return Ok(self.m.st().apps(c, &[args[0], args[1], x]));
        }
        let inner = self.dev_inject(args[1], i - 1, n - 1, x)?;
        let c = self.m.n("PSum.inr");
        let c = self.cnst(c, &us);
        Ok(self.m.st().apps(c, &[args[0], args[1], inner]))
    }

    /// `PSigma.mk` nest of `ys` of type `t`.
    fn dev_pack(&mut self, t: Expr, ys: &[Expr]) -> R<Expr> {
        if ys.len() == 1 {
            return Ok(ys[0]);
        }
        let (h, args) = self.m.st_ref().app_args(t);
        let E::Const(_, us) = self.m.st_ref().get(h) else { return err("expected PSigma") };
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        let b = self.m.st().beta(args[1], &[ys[0]]);
        let rest = self.dev_pack(b, &ys[1..])?;
        let mk = self.m.n("PSigma.mk");
        let c = self.cnst(mk, &us);
        Ok(self.m.st().apps(c, &[args[0], args[1], ys[0], rest]))
    }

    /// Stock's constants `consts`, under the target, as auxiliary declarations, dependencies first.
    fn copy_aux(&mut self, mut consts: Vec<crate::env::Const>) -> R<()> {
        let mut ordered: Vec<crate::env::Const> = Vec::new();
        while !consts.is_empty() {
            let names: Vec<Name> = consts.iter().map(|c| c.name).collect();
            let i = (0..consts.len())
                .find(|&i| {
                    let others: Vec<Name> = names.iter().copied().filter(|&n| n != consts[i].name).collect();
                    let mut es = vec![consts[i].ty];
                    es.extend(self.m.const_value(&consts[i]));
                    !es.iter().any(|&e| self.mentions_any(e, &others))
                })
                .expect("acyclic dependencies");
            ordered.push(consts.remove(i));
        }
        for c in ordered {
            let (value, kind) = match c.kind {
                Kind::Def { value, hints, .. } => (value, AuxKind::Def(hints)),
                Kind::Thm { value, .. } => (self.m.thm_value(&value), AuxKind::Thm),
                _ => return err("unexpected dependency kind"),
            };
            let mi = self.m.info().matchers.get(&c.name).map(|m| m.to_owned());
            let red = self.m.info().red.get(&c.name).copied();
            let name = c.name;
            self.add_aux_decl(AuxDecl { name, lparams: c.lparams, ty: c.ty, value, kind, exported: self.aux_export(name, kind), unsafe_: false, partial: false, check_limit: None, kernel_replacement: None, all: crate::env::Block::Alone }, mi, red)?;
            self.fork_on_add(kind, true);
            self.compile_later(&[name]);
        }
        Ok(())
    }

    /// `add_pre_definitions` on one pre-definition, reporting where the constants made differ from stock's beyond
    /// binder names.
    fn add_pre_definitions_dev(&mut self, preds: Vec<PreDef>) -> R<Elaborated> {
        let target = self.decl_name;
        let aux0 = self.aux_decls.len();
        let d = self.add_pre_definitions(preds)?;
        self.dev_report(target, aux0, &d);
        Ok(d)
    }

    /// Report where the target `d` and the auxiliary declarations from `aux0` on differ from stock's beyond binder
    /// names.
    fn dev_report(&mut self, target: Name, aux0: usize, d: &Elaborated) {
        let mut made: Vec<(Name, Expr, Option<Expr>)> = vec![(target, d.ty, Some(d.value))];
        made.extend(self.aux_decls[aux0..].iter().map(|a| (a.name, a.ty, (a.kind != AuxKind::Thm).then_some(a.value))));
        for (n, ty, v) in made {
            for (what, x) in [("type", Some(ty)), ("value", v)] {
                if let Some(x) = x
                    && (self.m.st_ref().ex.has_fvar(x) || self.m.st_ref().ex.has_any_mvar(x))
                {
                    eprintln!("predef-dev: {} {what} has a free or meta variable", self.m.st_ref().names.display(n));
                }
            }
            let Some(c) = self.m.env_get(n).cloned() else { continue };
            let cv = self.m.const_value(&c);
            for (what, ours, stock) in [("type", Some(ty), Some(c.ty)), ("value", v, cv)] {
                let (Some(a), Some(b)) = (ours, stock) else { continue };
                if alpha_eq(self.m.st_ref(), a, b, &mut rustc_hash::FxHashSet::default()) {
                    continue;
                }
                eprintln!("predef-dev: {} {what} differs from stock beyond binder names", self.m.st_ref().names.display(n));
                if std::env::var_os("LEAP_PREDEF_SHOW").is_some() {
                    let (x, y) = first_diff(self.m.st_ref(), a, b);
                    let lv = |e: &Self, z: Expr| match e.m.st_ref().get(z) {
                        E::Const(_, us) => e.m.st_ref().lv.list_get(us).iter().map(|&l| level_str(e.m.st_ref(), l)).collect::<Vec<_>>().join(", "),
                        E::Sort(l) => level_str(e.m.st_ref(), l),
                        _ => String::new(),
                    };
                    eprintln!("  ours:  {} {{{}}}\n  stock: {} {{{}}}", self.show(x), lv(self, x), self.show(y), lv(self, y));
                }
                if std::env::var_os("LEAP_PREDEF_FULL").is_some() {
                    let depth = std::env::var("LEAP_PREDEF_FULL").ok().and_then(|d| d.parse().ok()).unwrap_or(6);
                    eprintln!("  ours full:  {}\n  stock full: {}", crate::pp::pp(&self.m, a, depth), crate::pp::pp(&self.m, b, depth));
                }
            }
        }
    }
}

/// The constants under `target` that `es` mention, and those they mention in turn, as `find` sees them.
fn deps_under_find<C: Core>(e: &mut Elab<C>, target: Name, es: &[Expr]) -> Vec<crate::env::Const> {
    let mut deps: Vec<Name> = Vec::new();
    let mut stack = es.to_vec();
    let mut seen = rustc_hash::FxHashSet::default();
    while let Some(x) = stack.pop() {
        if !seen.insert(x) {
            continue;
        }
        match e.m.st_ref().get(x) {
            E::Const(c, _) => {
                if c != target && under_target(&e.m.st_ref().names, target, c) && !deps.contains(&c) {
                    let k = e.m.find(c).cloned().expect("dependency");
                    stack.push(k.ty);
                    stack.extend(e.m.const_value(&k));
                    deps.push(c);
                }
            }
            E::App(f, a) => stack.extend([a, f]),
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([b, t]),
            E::Let(_, t, v, b, _) => stack.extend([b, v, t]),
            E::Proj(_, _, y) | E::MData(_, y) => stack.push(y),
            _ => {}
        }
    }
    deps.iter().map(|&c| e.m.find(c).cloned().unwrap()).collect()
}

/// Whether `a` and `b` are equal up to binder names and binder infos. The let/have flag is not compared: stock's
/// environment exports have `nondep := false` on every let.
/// `alpha_eq` with abstracted proofs (`_proof_i`) of equal statements identified: ours (`a`'s) and stock's (`b`'s)
/// may name the same lemma differently, as Lean's module-wide auxiliary lemma cache picks an earlier declaration's.
fn alpha_eq_proofs<C: Core>(e: &Elab<C>, a: Expr, b: Expr, seen: &mut rustc_hash::FxHashSet<(Expr, Expr)>) -> bool {
    if a == b || !seen.insert((a, b)) {
        return true;
    }
    let st = e.m.st_ref();
    match (st.get(a), st.get(b)) {
        (E::Const(c, us), E::Const(d, vs)) => {
            let is_proof = |n: Name| st.names.last_str(n).is_some_and(|s| s.starts_with("_proof_"));
            us == vs
                && is_proof(c)
                && is_proof(d)
                && match (e.m.find(c), e.m.env_get(d)) {
                    (Some(x), Some(y)) => alpha_eq(st, x.ty, y.ty, &mut rustc_hash::FxHashSet::default()),
                    _ => false,
                }
        }
        (E::App(f, x), E::App(g, y)) => alpha_eq_proofs(e, f, g, seen) && alpha_eq_proofs(e, x, y, seen),
        (E::Lam(_, _, t, x), E::Lam(_, _, u, y)) | (E::Pi(_, _, t, x), E::Pi(_, _, u, y)) => alpha_eq_proofs(e, t, u, seen) && alpha_eq_proofs(e, x, y, seen),
        (E::Let(_, t, v, x, _), E::Let(_, u, w, y, _)) => alpha_eq_proofs(e, t, u, seen) && alpha_eq_proofs(e, v, w, seen) && alpha_eq_proofs(e, x, y, seen),
        (E::Proj(s, i, x), E::Proj(t, j, y)) => s == t && i == j && alpha_eq_proofs(e, x, y, seen),
        (E::MData(_, x), _) => alpha_eq_proofs(e, x, b, seen),
        (_, E::MData(_, y)) => alpha_eq_proofs(e, a, y, seen),
        _ => false,
    }
}

/// The outermost subterms where `a` and `b` differ beyond binder names (loose bound variables kept).
fn first_diff(st: &crate::env::Store, a: Expr, b: Expr) -> (Expr, Expr) {
    let mut seen = rustc_hash::FxHashSet::default();
    let pairs: Vec<(Expr, Expr)> = match (st.get(a), st.get(b)) {
        (E::App(f, x), E::App(g, y)) => vec![(f, g), (x, y)],
        (E::Lam(_, _, t, x), E::Lam(_, _, u, y)) | (E::Pi(_, _, t, x), E::Pi(_, _, u, y)) => vec![(t, u), (x, y)],
        (E::Let(_, t, v, x, _), E::Let(_, u, w, y, _)) => vec![(t, u), (v, w), (x, y)],
        (E::Proj(s, i, x), E::Proj(t, j, y)) if s == t && i == j => vec![(x, y)],
        (E::MData(_, x), _) => return first_diff(st, x, b),
        (_, E::MData(_, y)) => return first_diff(st, a, y),
        _ => vec![],
    };
    for (x, y) in pairs {
        if !alpha_eq(st, x, y, &mut seen) {
            return first_diff(st, x, y);
        }
    }
    (a, b)
}

/// The members of `n`'s block of mutual structural recursion: the constants on a cycle with `n` of the "its
/// `_sunfold` mentions" relation, `sunfold` giving each structurally recursive constant's value.
fn structural_group(n: Name, sunfold: &mut dyn FnMut(Name) -> Option<Expr>, st: &crate::env::Store) -> Vec<Name> {
    let mut succ: rustc_hash::FxHashMap<Name, Vec<Name>> = Default::default();
    let mut todo = vec![n];
    while let Some(a) = todo.pop() {
        if succ.contains_key(&a) {
            continue;
        }
        let Some(v) = sunfold(a) else {
            succ.insert(a, Vec::new());
            continue;
        };
        let mut out = Vec::new();
        let mut stack = vec![v];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            match st.get(e) {
                E::Const(c, _) if c != a && !out.contains(&c) => out.push(c),
                E::App(x, y) => stack.extend([x, y]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Let(_, t, x, b, _) => stack.extend([t, x, b]),
                E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
        let out: Vec<Name> = out.into_iter().filter(|&c| sunfold(c).is_some()).collect();
        todo.extend(out.iter().copied());
        succ.insert(a, out);
    }
    // Those reachable from `n` that reach `n`.
    let reaches_n = |start: Name| {
        let mut seen = vec![start];
        let mut todo = vec![start];
        while let Some(a) = todo.pop() {
            for &b in succ.get(&a).map(|v| v.as_slice()).unwrap_or(&[]) {
                if b == n {
                    return true;
                }
                if !seen.contains(&b) {
                    seen.push(b);
                    todo.push(b);
                }
            }
        }
        false
    };
    let mut group = vec![n];
    for &c in succ.keys() {
        if c != n && reaches_n(c) {
            group.push(c);
        }
    }
    group
}


/// The components of `n` without the `_private.<module>.0` prefix of a private name.
fn user_parts(names: &crate::name::Names, n: Name) -> Vec<crate::name::Part> {
    let parts = names.parts(n);
    if names.is_private(n)
        && let Some(i) = parts.iter().position(|p| matches!(p, crate::name::Part::Num(_)))
    {
        return parts[i + 1..].to_vec();
    }
    parts
}

/// Whether `c` is strictly under `target`, private names compared by their user names.
fn under_target(names: &crate::name::Names, target: Name, c: Name) -> bool {
    let (t, c) = (user_parts(names, target), user_parts(names, c));
    c.len() > t.len() && c[..t.len()] == t[..]
}

/// The unary function a well-founded definition's value calls (`_unary`, `_mutual`), or itself.
fn wf_head(m: &Meta, c: Name) -> Option<Name> {
    let v = m.env.get(&m.st, c).and_then(|k| m.env.value(&m.st, k))?;
    let mut b = v;
    while let E::Lam(_, _, _, x) = m.st.get(b) {
        b = x;
    }
    let h = m.st.app_fn(b);
    let hn = m.st.const_name(h)?;
    match m.st.names.last_str(m.st.names.erase_macro_scopes(hn)) {
        Some("_unary" | "_mutual") => Some(hn),
        _ => Some(c),
    }
}

/// `match-eqs-check ENV`: for each matcher whose equations some module realized, its equations as leap-elab makes
/// them against stock's, statement by statement up to binder names.
pub fn match_eqs_check<C: Core>(e: &mut Elab<C>) {
    // Stock's realized equations: `_private.<module>.0.<matcher>.eq_i`, keyed by the matcher.
    let mut stock: rustc_hash::FxHashMap<Name, Vec<Name>> = Default::default();
    let n = e.m.st_ref().names.len() as u32;
    for i in 0..n {
        let c = Name(i);
        if e.m.env_get(c).is_none() || !e.m.st_ref().names.is_private(c) {
            continue;
        }
        let Some(last) = e.m.st_ref().names.last_str(c).map(|s| s.to_string()) else { continue };
        let Some(k) = last.strip_prefix("eq_").and_then(|d| d.parse::<usize>().ok()) else { continue };
        let base = e.m.st_ref().names.prefix(c);
        let m = e.private_to_user(base);
        if !e.m.info().matchers.contains_key(&m) {
            continue;
        }
        let v = stock.entry(m).or_default();
        if v.len() < k {
            v.resize(k, Name::ANON);
        }
        v[k - 1] = c;
    }
    let mut ms: Vec<Name> = stock.keys().copied().collect();
    ms.sort_by_key(|&m| e.m.st_ref().names.display(m));
    let (mut same, mut differ, mut failed) = (0, 0, 0);
    let mut reasons: rustc_hash::FxHashMap<String, usize> = Default::default();
    for m in ms {
        e.reset();
        let r = e.match_eqns(m);
        if let Err(x) = &r {
            *reasons.entry(format!("{x:?}")).or_default() += 1;
        }
        let base = e.mk_private_name(m);
        let names: Vec<Name> = (1..=stock[&m].len()).map(|i| e.m.st().names.str(base, &format!("eq_{i}"))).collect();
        if e.m.find(names[0]).is_none() {
            failed += 1;
            continue;
        }
        let mut ok = true;
        for (k, &s) in stock[&m].iter().enumerate() {
            if s == Name::ANON {
                continue;
            }
            let ours = e.m.find(names[k]).map(|c| c.ty);
            let theirs = e.m.env_get(s).map(|c| c.ty);
            if let (Some(a), Some(b)) = (ours, theirs)
                && !alpha_eq(e.m.st_ref(), a, b, &mut rustc_hash::FxHashSet::default())
            {
                ok = false;
                if std::env::var_os("LEAP_PREDEF_SHOW").is_some() {
                    let (x, y) = first_diff(e.m.st_ref(), a, b);
                    eprintln!("{} eq_{}:\n  ours:  {}\n  stock: {}", e.m.st_ref().names.display(m), k + 1, e.show(x), e.show(y));
                }
            }
        }
        if ok { same += 1 } else { differ += 1 }
    }
    eprintln!("match equations: {same} matchers as stock, {differ} differ, {failed} not made; errors (splitters included):");
    let mut rs: Vec<(String, usize)> = reasons.into_iter().collect();
    rs.sort_by_key(|(_, k)| std::cmp::Reverse(*k));
    for (r, k) in rs.iter().take(8) {
        eprintln!("  {k} {}", &r[..r.len().min(150)]);
    }
}

/// `match-congr-check ENV`: for each matcher whose congruence equations some module realized (`m.congr_eq_i`), the
/// statements leap-elab makes against stock's, up to binder names.
pub fn match_congr_check<C: Core>(e: &mut Elab<C>) {
    let mut stock: rustc_hash::FxHashMap<Name, Vec<Name>> = Default::default();
    let n = e.m.st_ref().names.len() as u32;
    for i in 0..n {
        let c = Name(i);
        if e.m.env_get(c).is_none() {
            continue;
        }
        let Some(last) = e.m.st_ref().names.last_str(c).map(|s| s.to_string()) else { continue };
        let Some(k) = last.strip_prefix("congr_eq_").and_then(|d| d.parse::<usize>().ok()) else { continue };
        let m = e.m.st_ref().names.prefix(c);
        if !e.m.info().matchers.contains_key(&m) {
            continue;
        }
        let v = stock.entry(m).or_default();
        if v.len() < k {
            v.resize(k, Name::ANON);
        }
        v[k - 1] = c;
    }
    let mut ms: Vec<Name> = stock.keys().copied().collect();
    ms.sort_by_key(|&m| e.m.st_ref().names.display(m));
    let (mut same, mut differ, mut failed) = (0, 0, 0);
    let mut reasons: rustc_hash::FxHashMap<String, usize> = Default::default();
    for m in ms {
        e.reset();
        let theirs = stock[&m].clone();
        e.m.set_hidden(&theirs);
        let r = e.match_congr_eqns(m);
        let names = match r {
            Ok(ns) => ns,
            Err(x) => {
                failed += 1;
                *reasons.entry(format!("{x:?}")).or_default() += 1;
                continue;
            }
        };
        let mut ok = names.len() == theirs.len();
        for (k, &s) in theirs.iter().enumerate() {
            if s == Name::ANON || k >= names.len() {
                continue;
            }
            let ours = e.m.find(names[k]).map(|c| c.ty);
            let stock_ty = e.m.env_get(s).map(|c| c.ty);
            if let (Some(a), Some(b)) = (ours, stock_ty)
                && !alpha_eq(e.m.st_ref(), a, b, &mut rustc_hash::FxHashSet::default())
            {
                ok = false;
                if std::env::var_os("LEAP_PREDEF_SHOW").is_some() {
                    let (x, y) = first_diff(e.m.st_ref(), a, b);
                    eprintln!("{} congr_eq_{}:\n  ours:  {}\n  stock: {}", e.m.st_ref().names.display(m), k + 1, e.show(x), e.show(y));
                }
            }
        }
        if ok { same += 1 } else { differ += 1 }
    }
    e.m.set_hidden(&[]);
    eprintln!("match congruence equations: {same} matchers as stock, {differ} differ, {failed} not made");
    let mut rs: Vec<(String, usize)> = reasons.into_iter().collect();
    rs.sort_by_key(|(_, k)| std::cmp::Reverse(*k));
    for (r, k) in rs.iter().take(8) {
        eprintln!("  {k} {}", &r[..r.len().min(150)]);
    }
}

/// `matcher-transform-check ENV`: each matcher applied to locals, transformed onto its splitter with equations added
/// (`MatcherApp.transform (useSplitter := true) (addEqualities := true)`) and identity callbacks; counts how many
/// results type-check.
pub fn matcher_transform_check<C: Core>(e: &mut Elab<C>) {
    let mut ms: Vec<Name> = e.m.info().matchers.keys();
    ms.sort_by_key(|&m| e.m.st_ref().names.display(m));
    let (mut ok, mut bad, mut failed) = (0, 0, 0);
    let mut reasons: rustc_hash::FxHashMap<String, usize> = Default::default();
    for m in ms {
        e.reset();
        let Some(c) = e.m.find(m).cloned() else { continue };
        let saved = e.m.lctx();
        let r = (|| {
            let (xs, _) = e.m.forall_telescope_reducing(c.ty)?;
            let us: Vec<crate::level::Level> = c.lparams.iter().map(|&p| e.m.st().lv.param(p)).collect();
            let f = e.m.st().cnst(m, &us);
            let app = e.m.st().apps(f, &xs);
            let Some(mut ma) = e.match_matcher_app(app, false) else { return Err(crate::meta::Ex::error("not a matcher application")) };
            // A motive and alternatives as `mkMatcher` makes them: lambdas.
            ma.motive = e.eta_expand(ma.motive)?;
            for k in 0..ma.alts.len() {
                ma.alts[k] = e.eta_expand(ma.alts[k])?;
            }
            let t = e.matcher_app_transform(&ma, true, true, &mut |_, x| Ok(x), &mut |_, _, b| Ok(b), &mut |_, _, _, _, alt| Ok(alt), &mut |_, r| Ok(r.to_vec()))?;
            let out = e.matcher_app_to_expr(&t);
            Ok(e.m.is_type_correct(out))
        })();
        e.m.set_lctx(saved);
        match r {
            Ok(true) => ok += 1,
            Ok(false) => {
                bad += 1;
                if std::env::var_os("LEAP_PREDEF_SHOW").is_some() {
                    eprintln!("ill-typed: {}", e.m.st_ref().names.display(m));
                }
            }
            Err(x) => {
                failed += 1;
                let s = format!("{x:?}");
                if std::env::var_os("LEAP_PREDEF_SHOW").is_some() && s.contains("pre-splitter") {
                    eprintln!("pre-splitter: {}", e.m.st_ref().names.display(m));
                }
                *reasons.entry(s[..s.len().min(120)].to_string()).or_default() += 1;
            }
        }
    }
    eprintln!("matcher transforms: {ok} type-correct, {bad} ill-typed, {failed} failed");
    let mut rs: Vec<(String, usize)> = reasons.into_iter().collect();
    rs.sort_by_key(|(_, k)| std::cmp::Reverse(*k));
    for (r, k) in rs.iter().take(8) {
        eprintln!("  {k} {r}");
    }
}

/// `eqns-check ENV`: for each definition whose equation lemmas some module realized, the statements leap-elab
/// makes against stock's, up to binder names.
pub fn eqns_check<C: Core>(e: &mut Elab<C>) {
    let mut stock: rustc_hash::FxHashMap<Name, Vec<Name>> = Default::default();
    let n = e.m.st_ref().names.len() as u32;
    for i in 0..n {
        let c = Name(i);
        if e.m.env_get(c).is_none() {
            continue;
        }
        let Some(last) = e.m.st_ref().names.last_str(c).map(|s| s.to_string()) else { continue };
        let Some(k) = last.strip_prefix("eq_").and_then(|d| d.parse::<usize>().ok()) else { continue };
        // The definition the equation is about: the head of its left side.
        let Some(d) = eq_lhs_head(e, e.m.env_get(c).unwrap().ty) else { continue };
        if e.m.info().matchers.contains_key(&d) || !matches!(e.m.env_get(d).map(|k| &k.kind), Some(Kind::Def { .. })) {
            continue;
        }
        let v = stock.entry(d).or_default();
        if v.len() < k {
            v.resize(k, Name::ANON);
        }
        v[k - 1] = c;
    }
    let mut ds: Vec<Name> = stock.keys().copied().collect();
    ds.sort_by_key(|&d| e.m.st_ref().names.display(d));
    let (mut same, mut differ, mut count_differ, mut failed) = (0, 0, 0, 0);
    let mut reasons: rustc_hash::FxHashMap<String, usize> = Default::default();
    let only = std::env::var("LEAP_PREDEF_ONLY").ok();
    for c in std::env::var("LEAP_PREDEF_TYPES").unwrap_or_default().split(',').filter(|c| !c.is_empty()) {
        let mut n = Name::ANON;
        for part in c.split('.') {
            n = match part.parse::<u64>() {
                Ok(k) => e.m.st().names.num(n, k),
                Err(_) => e.m.st().names.str(n, part),
            };
        }
        if let Some(t) = e.m.env_get(n).map(|k| k.ty) {
            eprintln!("{c} : {}", crate::pp::pp(&e.m, t, 40));
        }
    }
    for d in ds {
        if only.as_ref().is_some_and(|o| *o != e.m.st_ref().names.display(d)) {
            continue;
        }
        e.reset();
        let types = match e.eqn_statements(d) {
            Ok(t) => t,
            Err(x) => {
                failed += 1;
                let s = format!("{x:?}");
                *reasons.entry(s[..s.len().min(120)].to_string()).or_default() += 1;
                continue;
            }
        };
        let theirs = &stock[&d];
        if only.is_some() {
            for &a in &types {
                eprintln!("ours:  {}", crate::pp::pp(&e.m, a, 40));
            }
            for &s in theirs {
                if let Some(b) = e.m.env_get(s).map(|c| c.ty) {
                    eprintln!("stock: {}", crate::pp::pp(&e.m, b, 40));
                }
            }
        }
        if types.len() != theirs.len() {
            count_differ += 1;
            if std::env::var_os("LEAP_PREDEF_SHOW").is_some() {
                eprintln!("{}: {} equations, stock {}", e.m.st_ref().names.display(d), types.len(), theirs.len());
            }
            continue;
        }
        let mut ok = true;
        for (k, (&a, &s)) in types.iter().zip(theirs).enumerate() {
            let Some(b) = e.m.env_get(s).map(|c| c.ty) else { continue };
            if !alpha_eq_levels(e, a, b, &mut rustc_hash::FxHashSet::default()) {
                ok = false;
                if std::env::var_os("LEAP_PREDEF_SHOW").is_some() {
                    let (x, y) = first_diff(e.m.st_ref(), a, b);
                    let lv = |e: &Elab<C>, z: Expr| match e.m.st_ref().get(z) {
                        E::Const(_, us) => e.m.st_ref().lv.list_get(us).iter().map(|&l| level_str(e.m.st_ref(), l)).collect::<Vec<_>>().join(", "),
                        _ => String::new(),
                    };
                    eprintln!("{} eq_{}:\n  ours:  {} {{{}}}\n  stock: {} {{{}}}", e.m.st_ref().names.display(d), k + 1, e.show(x), lv(e, x), e.show(y), lv(e, y));
                }
            }
        }
        if ok { same += 1 } else { differ += 1 }
    }
    eprintln!("equation lemmas: {same} definitions as stock, {differ} differ, {count_differ} with another number of equations, {failed} not made");
    let mut rs: Vec<(String, usize)> = reasons.into_iter().collect();
    rs.sort_by_key(|(_, k)| std::cmp::Reverse(*k));
    for (r, k) in rs.iter().take(10) {
        eprintln!("  {k} {r}");
    }
}

fn level_str(st: &crate::env::Store, l: crate::level::Level) -> String {
    use crate::level::LNode;
    match st.lv.get(l) {
        LNode::Zero => "0".into(),
        LNode::Succ(a) => format!("({}+1)", level_str(st, a)),
        LNode::Max(a, b) => format!("max({}, {})", level_str(st, a), level_str(st, b)),
        LNode::IMax(a, b) => format!("imax({}, {})", level_str(st, a), level_str(st, b)),
        LNode::Param(n) => st.names.display(n),
        LNode::MVar(i) => format!("?{i}"),
    }
}

/// `alpha_eq` with universe levels compared after normalization.
pub(crate) fn alpha_eq_levels<C: Core>(e: &mut Elab<C>, a: Expr, b: Expr, seen: &mut rustc_hash::FxHashSet<(Expr, Expr)>) -> bool {
    if a == b || !seen.insert((a, b)) {
        return true;
    }
    match (e.m.st_ref().get(a), e.m.st_ref().get(b)) {
        (E::Const(c, us), E::Const(d, vs)) => {
            let (us, vs) = (e.m.st_ref().lv.list_get(us).to_vec(), e.m.st_ref().lv.list_get(vs).to_vec());
            c == d && us.len() == vs.len() && us.iter().zip(&vs).all(|(&u, &v)| e.m.normalize_level(u) == e.m.normalize_level(v))
        }
        (E::Sort(u), E::Sort(v)) => e.m.normalize_level(u) == e.m.normalize_level(v),
        (E::App(f, x), E::App(g, y)) => alpha_eq_levels(e, f, g, seen) && alpha_eq_levels(e, x, y, seen),
        (E::Lam(_, _, t, x), E::Lam(_, _, u, y)) | (E::Pi(_, _, t, x), E::Pi(_, _, u, y)) => alpha_eq_levels(e, t, u, seen) && alpha_eq_levels(e, x, y, seen),
        (E::Let(_, t, v, x, _), E::Let(_, u, w, y, _)) => alpha_eq_levels(e, t, u, seen) && alpha_eq_levels(e, v, w, seen) && alpha_eq_levels(e, x, y, seen),
        (E::Proj(s, i, x), E::Proj(t, j, y)) => s == t && i == j && alpha_eq_levels(e, x, y, seen),
        (E::MData(_, x), _) => alpha_eq_levels(e, x, b, seen),
        (_, E::MData(_, y)) => alpha_eq_levels(e, a, y, seen),
        _ => false,
    }
}

fn to_have(st: &mut crate::env::Store, e: Expr) -> Expr {
    st.replace(e, &mut |st, x, _| match st.get(x) {
        E::Let(n, t, v, b, false) => {
            let t = to_have(st, t);
            let v = to_have(st, v);
            let b = to_have(st, b);
            Some(st.mk(E::Let(n, t, v, b, true)))
        }
        _ => None,
    })
}

/// The constant at the head of the left side of `∀ xs, lhs = rhs`.
fn eq_lhs_head<C: Core>(e: &Elab<C>, ty: Expr) -> Option<Name> {
    let st = e.m.st_ref();
    let mut t = ty;
    while let E::Pi(_, _, _, b) = st.get(t) {
        t = b;
    }
    let (f, args) = st.app_args(t);
    if st.const_name(f).map(|n| st.names.display(n)).as_deref() != Some("Eq") || args.len() != 3 {
        return None;
    }
    st.const_name(st.app_fn(args[1]))
}

/// `rec-census ENV`: theorems whose values recurse through a `.brecOn` (structural recursion), counted by whether
/// the inductive is a predicate (Lean's `IndPred` path) and by root namespace.
pub fn rec_census<C: Core>(e: &mut Elab<C>) {
    let mut by_root: rustc_hash::FxHashMap<(String, bool), usize> = Default::default();
    let mut examples: rustc_hash::FxHashMap<bool, Vec<String>> = Default::default();
    let n = e.m.st_ref().names.len() as u32;
    for i in 0..n {
        let c = Name(i);
        let Some(k) = e.m.env_get(c).cloned() else { continue };
        let Kind::Thm { ref value, .. } = k.kind else { continue };
        let value = e.m.thm_value(value);
        let mut inds: Vec<Name> = Vec::new();
        let mut stack = vec![value];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(x) = stack.pop() {
            if !seen.insert(x) {
                continue;
            }
            match e.m.st_ref().get(x) {
                E::Const(d, _) if e.m.st_ref().names.last_str(d) == Some("brecOn") => {
                    let ind = e.m.st_ref().names.prefix(d);
                    if !inds.contains(&ind) {
                        inds.push(ind);
                    }
                }
                E::App(f, a) => stack.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::Proj(_, _, y) | E::MData(_, y) => stack.push(y),
                _ => {}
            }
        }
        let Some(&ind) = inds.first() else { continue };
        let Some(ity) = e.m.env_get(ind).map(|k| k.ty) else { continue };
        let Ok(pred) = e.is_inductive_predicate(ity) else { continue };
        let name = e.m.st_ref().names.display(c);
        let root = name.split('.').next().unwrap_or("").to_string();
        *by_root.entry((root, pred)).or_default() += 1;
        let ex = examples.entry(pred).or_default();
        if ex.len() < 5 && !name.starts_with("Lean.") && !name.starts_with("Std.") {
            ex.push(name);
        }
    }
    let mut rows: Vec<_> = by_root.into_iter().collect();
    rows.sort_by_key(|(_, k)| std::cmp::Reverse(*k));
    for ((root, pred), k) in rows.iter().take(25) {
        eprintln!("{k:6} {} {root}", if *pred { "indpred" } else { "data   " });
    }
    eprintln!("examples: {examples:?}");
    let mut fi: rustc_hash::FxHashMap<String, usize> = Default::default();
    for i in 0..n {
        let c = Name(i);
        if e.m.env_get(c).is_none() {
            continue;
        }
        if let Some(s) = e.m.st_ref().names.last_str(c)
            && matches!(s, "induct" | "mutual_induct" | "fun_cases" | "induct_unfolding" | "mutual_induct_unfolding")
        {
            *fi.entry(s.to_string()).or_default() += 1;
        }
        if e.m.st_ref().names.last_str(c).is_some_and(|s| s.starts_with("congr_eq_")) {
            *fi.entry("congr_eq_i".to_string()).or_default() += 1;
        }
    }
    eprintln!("functional induction constants: {fi:?}");
    if std::env::var_os("LEAP_PREDEF_SHOW").is_some() {
        for i in 0..n {
            let c = Name(i);
            if e.m.env_get(c).is_none() {
                continue;
            }
            if let Some(s) = e.m.st_ref().names.last_str(c)
                && matches!(s, "induct" | "mutual_induct" | "fun_cases" | "induct_unfolding" | "mutual_induct_unfolding")
            {
                let f = e.m.st_ref().names.prefix(c);
                let i = e.m.info();
                let kind = if i.structural_rec.contains_key(&f) { "structural" } else if i.wf_rec.contains(&f) { "wf" } else { "other" };
                eprintln!("funind {s} {kind} {}", e.m.st_ref().names.display(f));
            }
        }
    }
}
