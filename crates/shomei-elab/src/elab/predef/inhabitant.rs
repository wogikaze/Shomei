//! Lean's `mkInhabitantFor`: the value of a `partial` definition, an inhabitant of its type found from a
//! parameter, an `Inhabited` or `Nonempty` instance (each parameter a local `Inhabited` instance), or by unfolding.
use super::super::Elab;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::R;
use crate::meta::msg_data::MsgData;

impl<C: Core> Elab<C> {
    /// Lean's `mkInhabitantFor`: an inhabitant of `∀ xs, ty`; `failed` begins the error when there is none.
    pub(super) fn mk_inhabitant_for(&mut self, failed: impl FnOnce() -> MsgData, xs: &[Expr], ty: Expr) -> R<Expr> {
        let saved = self.m.lctx();
        let r = (|| {
            let insts = self.with_inhabited_instances(xs)?;
            if let Some(v) = self.mk_inhabitant_for_aux(xs.to_vec(), insts.clone(), ty, false)? {
                return Ok(v);
            }
            if let Some(v) = self.mk_inhabitant_for_aux(xs.to_vec(), insts, ty, true)? {
                return Ok(v);
            }
            let ty = self.m.mk_forall(xs, ty)?;
            let (inhabited, nonempty) = (self.m.n("Inhabited"), self.m.n("Nonempty"));
            self.throw_msg(crate::md![
                failed(),
                ", could not prove that the type",
                MsgData::Indent(ty),
                "\nis nonempty.\n\nThis process uses multiple strategies:\n- It looks for a parameter that matches the return type.\n- It tries synthesizing '",
                MsgData::ConstName(inhabited),
                "' and '",
                MsgData::ConstName(nonempty),
                "' instances for the return type, while making every parameter into a local '",
                MsgData::ConstName(inhabited),
                "' instance.\n- It tries unfolding the return type.\n\nIf the return type is defined using the 'structure' or 'inductive' command, you can try adding a 'deriving Nonempty' clause to it.",
            ])
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `withInhabitedInstances`: `inst : Inhabited T := ⟨x⟩` for each `x : T`, as let-bound locals.
    fn with_inhabited_instances(&mut self, xs: &[Expr]) -> R<Vec<Expr>> {
        let mut insts = Vec::new();
        for &x in xs {
            let t = self.m.infer(x)?;
            let u = self.m.get_level(t)?;
            let inhabited = self.m.n("Inhabited");
            let mk = self.m.n("Inhabited.mk");
            let f = self.cnst(inhabited, &[u]);
            let ity = self.m.st().app(f, t);
            let g = self.cnst(mk, &[u]);
            let ival = self.m.st().apps(g, &[t, x]);
            let n = self.m.n("inst");
            insts.push(self.m.push_local(n, ity, Some(ival), BI::Default, false));
        }
        Ok(insts)
    }

    /// Lean's `mkInhabitant?`: `default` or `Classical.ofNonempty` at `ty`, if the instance is found.
    fn mk_inhabitant(&mut self, ty: Expr, use_of_nonempty: bool) -> R<Option<Expr>> {
        let f = if use_of_nonempty { "Classical.ofNonempty" } else { "Inhabited.default" };
        let s = self.m.save();
        match self.app_opt_m(f, &[Some(ty), None]) {
            Ok(value) => Ok(Some(value)),
            _ => {
                self.m.restore(s);
                Ok(None)
            }
        }
    }

    /// Lean's `mkInhabitantForAux?`.
    fn mk_inhabitant_for_aux(&mut self, xs: Vec<Expr>, insts: Vec<Expr>, ty: Expr, use_of_nonempty: bool) -> R<Option<Expr>> {
        if let Some(v) = self.mk_inhabitant(ty, use_of_nonempty)? {
            // `mkLetFVars (usedLetOnly := true) insts val`.
            let used: Vec<Expr> = insts.iter().copied().filter(|&i| self.has_local(v, i)).collect();
            let body = self.m.mk_lambda(&used, v)?;
            return Ok(Some(self.m.mk_lambda(&xs, body)?));
        }
        let t = self.m.whnf_core(ty)?;
        if matches!(self.m.st_ref().get(t), E::Pi(..)) {
            let saved = self.m.lctx();
            let r = (|| {
                let (ys, t2) = self.m.forall_telescope(t);
                let insts2 = self.with_inhabited_instances(&ys)?;
                let mut xs = xs;
                xs.extend(ys);
                let mut insts = insts;
                insts.extend(insts2);
                self.mk_inhabitant_for_aux(xs, insts, t2, use_of_nonempty)
            })();
            self.m.set_lctx(saved);
            return r;
        }
        match self.m.unfold_definition(t)? {
            Some(t2) => self.mk_inhabitant_for_aux(xs, insts, t2, use_of_nonempty),
            None => Ok(None),
        }
    }
}
