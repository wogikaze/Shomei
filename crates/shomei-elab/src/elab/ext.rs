//! `ext` (Lean's `Elab/Tactic/Ext.lean`): `@[ext]` theorems applied as far as they go, with
//! `rintro` patterns for the variables they introduce.
use super::Elab;
use super::rcases::Pat;
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::E;
use crate::meta::{R, Transparency as T, err};
use crate::name::Name;
use crate::syntax::Syntax;

impl<C: Core> Elab<C> {
    /// `ext pats* (: depth)?`, the depth 100 by default; `linter.unusedRCasesPattern` on the patterns no branch
    /// consumed.
    pub(super) fn tac_ext(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let pats = self.expand_rintro_patterns(stx.arg(1).args(), None)?;
        let depth = if stx.arg(2).nargs() > 0 {
            stx.arg(2).arg(1).arg(0).atom_val().and_then(|n| n.parse().ok()).ok_or_else(|| crate::meta::Ex::error("ext: depth expected"))?
        } else {
            100
        };
        let g = self.main_goal_pub(goals)?;
        let (used, gs) = self.ext_n(g, &pats, depth, true)?;
        // `RCases.linter.unusedRCasesPattern.get`: the option itself, on by default, whatever `linter.all` is.
        if used < pats.len() && self.scope_option("linter.unusedRCasesPattern").as_deref() != Some("false") {
            use crate::meta::msg_data::MsgData;
            let mut stxs = Vec::new();
            self.rintro_pattern_stxs(stx.arg(1).args(), None, &mut stxs);
            let shown: Vec<MsgData> = stxs[used..].iter().map(|(p, ty)| match ty {
                Some(ty) => crate::md!["`(", MsgData::Syntax(p.clone()), " : ", MsgData::Syntax(ty.clone()), ")`"],
                None => crate::md!["`", MsgData::Syntax(p.clone()), "`"],
            }).collect();
            let msg = self.msg(crate::md!["`ext` did not consume the patterns ", MsgData::and_list(shown)]);
            let reference = Syntax::node(Name::ANON, stxs[used..].iter().map(|(p, _)| p.clone()).collect());
            let option = self.m.n("linter.unusedRCasesPattern");
            self.log_lint(option, &reference, msg)?;
        }
        goals.splice(0..1, gs);
        Ok(())
    }

    /// `withExtN`: below the first level, a goal no theorem applies to is left as it is. With the goals, the most
    /// patterns a branch consumed.
    fn ext_n(&mut self, g: u32, pats: &[Pat], depth: u32, fail_if_unchanged: bool) -> R<(usize, Goals)> {
        if depth == 0 {
            return Ok((0, vec![g]));
        }
        let s = self.save_elab();
        match self.ext_1(g, pats, depth - 1) {
            Err(ex) if !fail_if_unchanged && !ex.is_runtime() => {
                self.restore_elab(&s);
                Ok((0, vec![g]))
            }
            r => r,
        }
    }

    /// `withExt1`: one theorem, then the patterns, then `ext_n` on each new goal.
    fn ext_1(&mut self, g: u32, pats: &[Pat], depth: u32) -> R<(usize, Goals)> {
        let mut out = Vec::new();
        let mut used = 0;
        for g2 in self.apply_ext_theorem_at(g)? {
            let (n, gs) = self.ext_intros(g2, pats, depth)?;
            used = used.max(n);
            out.extend(gs);
        }
        Ok((used, out))
    }

    /// `tryIntros`: each pattern `rintro`s a binder of a `∀` target; without patterns, `intros`.
    fn ext_intros(&mut self, g: u32, pats: &[Pat], depth: u32) -> R<(usize, Goals)> {
        match pats.split_first() {
            None => {
                let mut t = self.goal_type(g);
                let mut n = 0;
                while let E::Pi(_, _, _, b) | E::Let(_, _, _, b, _) = self.m.st_ref().get(t) {
                    n += 1;
                    t = b;
                }
                let (_, g2) = self.intro_n(g, n, &[], false, false)?;
                self.ext_n(g2, &[], depth, false)
            }
            Some((p, rest)) => {
                let t = self.goal_type(g);
                let t = self.m.whnf(t)?;
                if !matches!(self.m.st_ref().get(t), E::Pi(..)) {
                    return self.ext_n(g, pats, depth, false);
                }
                let mut out = Vec::new();
                let mut used = 0;
                for g2 in self.rintro(g, std::slice::from_ref(p))? {
                    let (n, gs) = self.ext_intros(g2, rest, depth)?;
                    used = used.max(n);
                    out.extend(gs);
                }
                Ok((used + 1, out))
            }
        }
    }

    /// `applyExtTheoremAt`: the first `@[ext]` theorem for the equation's type, highest priority
    /// first, whose conclusion unifies with the target, applied with every new goal.
    pub(super) fn apply_ext_theorem_at(&mut self, g: u32) -> R<Goals> {
        let tgt = self.goal_type(g);
        let tgt = self.m.whnf(tgt)?;
        let Some((alpha, _, _)) = self.match_eq(tgt)? else { return err("ext: the target is not an equation") };
        for name in self.ext_theorems_of(alpha)? {
            let s = self.save_elab();
            // The theorem's conclusion must unify with the target as it is (`withNewMCtxDepth`).
            let fits = {
                let saved = self.m.save();
                let saved_level_depth = self.m.enter_depth();
                let c = self.const_fresh(name);
                let r = (|| -> R<bool> {
                    let ty = self.m.infer(c)?;
                    let old = self.m.transparency();
                    self.m.set_transparency(T::Default);
                    let concl = self.expected_num_args(ty).and_then(|(n, _)| self.meta_telescope(ty, n));
                    self.m.set_transparency(old);
                    let (_, _, concl) = concl?;
                    self.m.is_def_eq(tgt, concl)
                })();
                self.m.exit_depth(saved_level_depth);
                self.m.restore(saved);
                crate::meta::catch(r, |_| Ok(false))?
            };
            if fits {
                let c = self.const_fresh(name);
                match self.apply_core(g, c) {
                    Ok(mut gs) => {
                        // `newGoals := .all`: the new goals in the order they were made.
                        gs.sort();
                        return Ok(gs);
                    }
                    Err(ex) if ex.is_runtime() => return Err(ex),
                    Err(_) => {}
                }
            }
            self.restore_elab(&s);
        }
        self.throw_msg(crate::md![
            "No applicable extensionality theorem found for type", crate::meta::msg_data::MsgData::Indent(alpha),
            crate::meta::msg_data::MsgData::note("Extensionality theorems can be registered by marking them with the `[ext]` attribute"),
        ])
    }

    /// `getExtTheorems`: the extensionality theorems in force for the type `alpha`, the one to be tried first first.
    pub(super) fn ext_theorems_of(&mut self, alpha: crate::expr::Expr) -> R<Vec<crate::name::Name>> {
        // `getExtTheorems`: the matches of the type among the theorems in force (global ones, scoped ones of the
        // active namespaces, then the scope's local ones, as `extExtension`'s state adds them), stably sorted by
        // priority, reversed, without the erased ones.
        let scope = &self.scope;
        let info = self.m.info();
        let mut global: Vec<&(crate::info::ExtEntry, u32)> = info.ext_theorems.iter()
            .filter(|(e, _)| e.scope.is_none_or(|ns| scope.active.contains(&ns))).collect();
        info.entry_rank.sort(&mut global, |&&(_, m)| m);
        let theorems: Vec<(crate::name::Name, u32, &[crate::meta::discr::Key])> = global.into_iter().map(|(e, _)| e)
            .chain(scope.local_ext.iter())
            .filter(|e| !scope.ext_erased(e.name))
            .map(|e| (e.name, e.prio, e.keys.as_slice())).collect();
        let mut trie = crate::meta::discr::Trie::new();
        for (i, &(_, _, keys)) in theorems.iter().enumerate() {
            trie.insert(keys, i as u32);
        }
        let theorems: Vec<(crate::name::Name, u32)> = theorems.into_iter().map(|(n, p, _)| (n, p)).collect();
        let mut cands: Vec<u32> = self.m.dt_get_match_with_extra(&trie, alpha)?.into_iter().filter(|&(_, extra)| extra == 0).map(|(i, _)| i).collect();
        cands.sort_by_key(|&i| theorems[i as usize].1);
        cands.reverse();
        Ok(cands.into_iter().map(|i| theorems[i as usize].0).collect())
    }
}
