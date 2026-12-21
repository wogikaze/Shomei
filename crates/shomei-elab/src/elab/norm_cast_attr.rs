//! Lean's `norm_cast` attribute (`Lean.Meta.NormCast`): a lemma classified as an elim, move or squash lemma by the
//! coercions of its sides (or as its label says), and added to `push_cast` and `norm_cast`'s `up`, `down` and
//! `squash` simp sets accordingly, as the elaboration-data records stock writes.
use super::Elab;
use super::instances::AttrKind;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::{Ex, R, err};
use crate::meta::msg_data::MsgData;
use crate::name::Name;
use crate::syntax::Syntax;

/// Lean's `NormCast.Label`.
#[derive(Clone, Copy, PartialEq)]
enum Label {
    Elim,
    Move,
    Squash,
}

impl<C: Core> Elab<C> {
    /// The `norm_cast` attribute `inst` (`norm_cast (elim | move | squash)? prio?`) on `decl` (hook in `apply_attr`).
    pub(super) fn norm_cast_attr(&mut self, decl: Name, inst: &Syntax) -> R<()> {
        self.m.set_hidden(&[]);
        let kind = AttrKind::of(&inst.arg(0));
        let attr = inst.arg(1);
        let prio = match self.syntax_nat_lit(&attr.arg(2).arg(0)) {
            Some(n) => u32::try_from(n).map_err(|_| Ex::error("invalid priority"))?,
            None => super::simp::DEFAULT_PRIO,
        };
        let label_stx = attr.arg(1).arg(0);
        let label = if label_stx.kind() == self.k.str && label_stx.nargs() == 1 {
            label_stx.arg(0).atom_val().and_then(super::syntax_cmds::decode_str)
        } else {
            None
        };
        let label = match label.as_deref() {
            Some("elim") => Label::Elim,
            Some("move") => Label::Move,
            Some("squash") => Label::Squash,
            Some(_) => return err("invalid `norm_cast` label"),
            None => {
                let ty = self.m.find(decl).map(|c| c.ty).ok_or_else(|| Ex::error("unknown constant"))?;
                let lctx = self.m.lctx();
                let result = self.classify_type(ty);
                self.m.set_lctx(lctx);
                result?
            }
        };
        let set = |me: &mut Self, s: &str| me.m.n(s);
        match label {
            // `addElim`.
            Label::Elim => {
                let up = set(self, "Lean.Meta.NormCast.normCastExt.up");
                self.add_simp_theorem(up, decl, true, false, prio, kind)
            }
            // `addMove`.
            Label::Move => {
                let (push, up, down) = (set(self, "push_cast"), set(self, "Lean.Meta.NormCast.normCastExt.up"), set(self, "Lean.Meta.NormCast.normCastExt.down"));
                self.add_simp_theorem(push, decl, true, false, prio, kind)?;
                self.add_simp_theorem(up, decl, true, true, prio, kind)?;
                self.add_simp_theorem(down, decl, true, false, prio, kind)
            }
            // `addSquash`.
            Label::Squash => {
                let (push, squash, down) = (set(self, "push_cast"), set(self, "Lean.Meta.NormCast.normCastExt.squash"), set(self, "Lean.Meta.NormCast.normCastExt.down"));
                self.add_simp_theorem(push, decl, true, false, prio, kind)?;
                self.add_simp_theorem(squash, decl, true, false, prio, kind)?;
                self.add_simp_theorem(down, decl, true, false, prio, kind)
            }
        }
    }

    /// `classifyType`.
    fn classify_type(&mut self, ty: Expr) -> R<Label> {
        let (_, t) = self.m.forall_telescope_reducing(ty)?;
        let t = self.m.whnf(t)?;
        let (eq, iff) = (self.m.n("Eq"), self.m.n("Iff"));
        let (f, args) = self.m.st_ref().app_args(t);
        let head = self.m.st_ref().const_name(f);
        let (lhs, rhs) = if head == Some(eq) && args.len() == 3 {
            (args[1], args[2])
        } else if head == Some(iff) && args.len() == 2 {
            (args[0], args[1])
        } else {
            return self.throw_msg(crate::md![
                "Invalid `norm_cast` lemma: Expected an equality or iff, but found", MsgData::indent_expr(t),
            ]);
        };
        let coe_note = || MsgData::note("coe functions are registered using the `[coe]` attribute");
        if self.count_coes(lhs)? == 0 {
            return self.throw_msg(crate::md![
                "Invalid `norm_cast` lemma: At least one coe function must appear in the left-hand side",
                MsgData::indent_expr(lhs), coe_note(),
            ]);
        }
        let lhs_head = self.count_head_coes(lhs);
        let rhs_head = self.count_head_coes(rhs);
        let rhs_internal = self.count_coes(rhs)? - rhs_head;
        if lhs_head == 0 {
            return Ok(Label::Elim);
        }
        if lhs_head == 1 {
            if rhs_head != 0 {
                return self.throw_msg(crate::md![
                    "Invalid `norm_cast` lemma: The right-hand side cannot start with a coe function",
                    MsgData::indent_expr(rhs), coe_note(),
                ]);
            }
            return Ok(if rhs_internal == 0 { Label::Squash } else { Label::Move });
        }
        if rhs_head < lhs_head {
            return Ok(Label::Squash);
        }
        self.throw_msg(crate::md![
            "Invalid `norm_cast` squash lemma: The right-hand side must have fewer coe functions in head position than the left-hand side",
            MsgData::indent_expr(t), coe_note(),
        ])
    }

    /// The coercion function heading `e`, applied to at least its arguments: its coerced argument and its arity.
    fn coe_head(&self, e: Expr) -> Option<(usize, usize)> {
        let st = self.m.st_ref();
        let (f, args) = st.app_args(e);
        let E::Const(c, _) = st.get(f) else { return None };
        let info = self.m.info().coes.get(&c)?;
        (args.len() >= info.num_args as usize).then_some((info.coercee as usize, info.num_args as usize))
    }

    /// `countHeadCoes`.
    fn count_head_coes(&mut self, e: Expr) -> usize {
        match self.coe_head(e) {
            Some((coercee, _)) => {
                let a = self.m.st_ref().app_args(e).1[coercee];
                self.count_head_coes(a) + 1
            }
            None => 0,
        }
    }

    /// `countCoes`.
    fn count_coes(&mut self, e: Expr) -> R<usize> {
        let lctx = self.m.lctx();
        let r = (|| {
            let mut e = e;
            while let E::Lam(x, bi, d, b) = self.m.st_ref().get(e) {
                let v = self.m.push_local(x, d, None, bi, false);
                e = self.m.st().instantiate1(b, v);
            }
            let args = self.m.st_ref().app_args(e).1.to_vec();
            if let Some((coercee, n)) = self.coe_head(e) {
                let mut coes = self.count_head_coes(args[coercee]) + 1;
                for &a in &args[n..] {
                    coes += self.count_coes(a)?;
                }
                return Ok(coes);
            }
            // `getSimpArgs`: the arguments the simp congruence lemma rewrites.
            let f = self.m.st_ref().app_fn(e);
            let f = self.m.instantiate_mvars(f);
            let f = self.cleanup_annotations(f);
            let eqs = self.congr_simp_eq_args(f)?;
            let mut n = 0;
            for (i, &a) in args.iter().enumerate() {
                if eqs.get(i).copied().unwrap_or(false) {
                    n += self.count_coes(a)?;
                }
            }
            Ok(n)
        })();
        self.m.set_lctx(lctx);
        r
    }
}
