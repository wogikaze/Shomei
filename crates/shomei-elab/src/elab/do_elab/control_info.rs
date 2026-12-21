//! Lean's `InferControlInfo`: which control effects a `do` element or block has, read off its syntax.
use super::super::Elab;
use crate::core::Core;
use crate::meta::{R, err};
use crate::name::Name;
use crate::syntax::Syntax;
use rustc_hash::FxHashSet;

/// Lean's `ControlInfo`.
#[derive(Clone, Debug)]
pub(in crate::elab) struct ControlInfo {
    pub breaks: bool,
    pub continues: bool,
    pub returns_early: bool,
    /// The native continuation builder distinguishes zero, one, and multiple regular exits.
    pub num_regular_exits: u8,
    /// Control never falls through to the next element.
    pub no_fallthrough: bool,
    /// The variables reassigned somewhere in the block.
    pub reassigns: FxHashSet<Name>,
}

impl ControlInfo {
    /// `ControlInfo.pure`.
    pub fn pure() -> Self {
        ControlInfo { breaks: false, continues: false, returns_early: false, num_regular_exits: 1, no_fallthrough: false, reassigns: FxHashSet::default() }
    }

    /// `ControlInfo.empty`.
    pub fn empty() -> Self {
        ControlInfo { num_regular_exits: 0, no_fallthrough: true, ..Self::pure() }
    }

    fn union(mut a: FxHashSet<Name>, mut b: FxHashSet<Name>) -> FxHashSet<Name> {
        if a.len() < b.len() { std::mem::swap(&mut a, &mut b); }
        a.extend(b);
        a
    }

    /// `ControlInfo.sequence`.
    pub fn sequence(self, b: ControlInfo) -> ControlInfo {
        ControlInfo {
            breaks: self.breaks || b.breaks,
            continues: self.continues || b.continues,
            returns_early: self.returns_early || b.returns_early,
            reassigns: Self::union(self.reassigns, b.reassigns),
            num_regular_exits: b.num_regular_exits,
            no_fallthrough: self.no_fallthrough || b.no_fallthrough,
        }
    }

    /// `ControlInfo.alternative`.
    pub fn alternative(self, b: ControlInfo) -> ControlInfo {
        ControlInfo {
            breaks: self.breaks || b.breaks,
            continues: self.continues || b.continues,
            returns_early: self.returns_early || b.returns_early,
            reassigns: Self::union(self.reassigns, b.reassigns),
            num_regular_exits: (self.num_regular_exits + b.num_regular_exits).min(2),
            no_fallthrough: self.no_fallthrough && b.no_fallthrough,
        }
    }
}

impl<C: Core> Elab<C> {
    /// `InferControlInfo.ofSeq`.
    pub(super) fn control_info_seq(&mut self, seq: &Syntax) -> R<ControlInfo> {
        let mut info = ControlInfo::pure();
        for el in self.do_elems(seq) {
            let i = self.control_info_elem(&el)?;
            info = info.sequence(i);
        }
        Ok(info)
    }

    fn control_info_opt_seq(&mut self, seq: Option<Syntax>) -> R<ControlInfo> {
        match seq {
            Some(s) => self.control_info_seq(&s),
            None => Ok(ControlInfo::pure()),
        }
    }

    /// `InferControlInfo.ofElem`.
    pub(super) fn control_info_elem(&mut self, stx: &Syntax) -> R<ControlInfo> {
        if let Some(r) = self.lean_meta_expand_macro(stx) {
            let s = r?;
            return self.control_info_elem(&s);
        }
        let k = stx.kind();
        let kk = &self.k;
        if k == kk.do_break {
            return Ok(ControlInfo { breaks: true, ..ControlInfo::empty() });
        }
        if k == kk.do_continue {
            return Ok(ControlInfo { continues: true, ..ControlInfo::empty() });
        }
        if k == kk.do_return {
            return Ok(ControlInfo { returns_early: true, ..ControlInfo::empty() });
        }
        if k == kk.do_expr {
            if let Some(arg) = self.match_do_forward(&stx.arg(0)) {
                let info = self.control_info_seq(&arg.body)?;
                return Ok(ControlInfo { no_fallthrough: false, num_regular_exits: 1, ..info });
            }
            return Ok(ControlInfo::pure());
        }
        if k == kk.do_erased || k == kk.do_let || k == kk.do_have || k == kk.do_let_rec || k == kk.do_skip || k == kk.do_dbg_trace || k == kk.do_assert || k == kk.do_assertion || k == kk.do_debug_assert {
            return Ok(ControlInfo::pure());
        }
        if k == kk.do_nested {
            return self.control_info_seq(&stx.arg(1));
        }
        if k == kk.do_let_expr || k == kk.do_let_meta_expr {
            let otherwise = self.control_info_seq(&stx.arg(5))?;
            let body = stx.arg(6);
            let body = self.control_info_opt_seq((body.nargs() != 0).then(|| body.arg(0)))?;
            return Ok(otherwise.alternative(body));
        }
        if k == kk.do_let_else {
            let body = (stx.arg(8).nargs() > 0).then(|| stx.arg(8).arg(0));
            return self.control_info_let(Vec::new(), None, Some(stx.arg(7)), body);
        }
        if k == kk.do_let_arrow {
            return self.control_info_arrow(false, &stx.arg(3));
        }
        if k == kk.do_reassign {
            let d = stx.arg(0);
            let vars = if d.kind() == self.k.let_id_decl_no_binders {
                self.do_let_id_vars(&d.arg(0))?
            } else {
                self.do_pattern_vars(&[d.arg(0)])?
            };
            return self.control_info_let(vars, None, None, None);
        }
        if k == kk.do_reassign_arrow {
            return self.control_info_arrow(true, &stx.arg(0));
        }
        if k == kk.do_match {
            let mut info = ControlInfo::empty();
            for alt in stx.arg(6).arg(0).args() {
                let i = self.control_info_seq(&alt.arg(3))?;
                info = info.alternative(i);
            }
            return Ok(info);
        }
        if k == kk.do_match_expr {
            let alts = stx.arg(4);
            let mut info = self.control_info_seq(&alts.arg(1).arg(3))?;
            for alt in alts.arg(0).args() {
                let i = self.control_info_seq(&alt.arg(3))?;
                info = i.alternative(info);
            }
            return Ok(info);
        }
        if k == kk.do_if {
            let els = (stx.arg(5).nargs() > 0).then(|| stx.arg(5).arg(1));
            let mut info = self.control_info_opt_seq(els)?;
            for g in stx.arg(4).args().iter().rev() {
                let t = self.control_info_seq(&g.arg(3))?;
                info = t.alternative(info);
            }
            let t = self.control_info_seq(&stx.arg(3))?;
            return Ok(t.alternative(info));
        }
        if k == kk.do_unless {
            let i = self.control_info_seq(&stx.arg(3))?;
            return Ok(ControlInfo::pure().alternative(i));
        }
        if k == kk.do_for {
            let i = self.control_info_seq(&stx.arg(5))?;
            return Ok(ControlInfo { num_regular_exits: 1, continues: false, breaks: false, no_fallthrough: false, ..i });
        }
        if k == kk.do_repeat {
            let i = self.control_info_seq(&stx.arg(3))?;
            return Ok(ControlInfo { num_regular_exits: u8::from(i.breaks), continues: false, breaks: false, no_fallthrough: !i.breaks, ..i });
        }
        if k == kk.do_try {
            let mut info = self.control_info_seq(&stx.arg(1))?;
            for c in stx.arg(2).args() {
                if c.kind() == self.k.do_catch {
                    let i = self.control_info_seq(&c.arg(4))?;
                    info = i.alternative(info);
                } else if c.kind() == self.k.do_catch_match {
                    for alt in c.arg(1).arg(0).args() {
                        let i = self.control_info_seq(&alt.arg(3))?;
                        info = info.alternative(i);
                    }
                } else {
                    return err(format!("Not a catch or catch match: {}", self.text(c)));
                }
            }
            let fin = (stx.arg(3).nargs() > 0).then(|| stx.arg(3).arg(0).arg(1));
            let f = self.control_info_opt_seq(fin)?;
            return Ok(info.sequence(f));
        }
        self.registered_do_control_info(stx)
    }

    /// `ofLetOrReassignArrow`.
    fn control_info_arrow(&mut self, reassign: bool, decl: &Syntax) -> R<ControlInfo> {
        if decl.kind() == self.k.do_id_decl {
            let vars = if reassign { vec![decl.arg(0)] } else { Vec::new() };
            return self.control_info_let(vars, Some(decl.arg(3)), None, None);
        }
        if decl.kind() != self.k.do_pat_decl {
            return err(format!("Not a let or reassignment declaration: {}", self.text(decl)));
        }
        let vars = if reassign { self.do_pattern_vars(&[decl.arg(0)])? } else { Vec::new() };
        let alt = decl.arg(4);
        let (otherwise, body) = if alt.nargs() > 0 { (Some(alt.arg(1)), (alt.arg(2).nargs() > 0).then(|| alt.arg(2).arg(0))) } else { (None, None) };
        self.control_info_let(vars, Some(decl.arg(3)), otherwise, body)
    }

    /// `ofLetOrReassign`.
    fn control_info_let(&mut self, reassigned: Vec<Syntax>, rhs: Option<Syntax>, otherwise: Option<Syntax>, body: Option<Syntax>) -> R<ControlInfo> {
        let rhs = match rhs {
            Some(r) => self.control_info_elem(&r)?,
            None => ControlInfo::pure(),
        };
        let otherwise = self.control_info_opt_seq(otherwise)?;
        let body = self.control_info_opt_seq(body)?;
        let mut info = rhs.sequence(body.alternative(otherwise));
        info.reassigns.extend(reassigned.iter().filter_map(Syntax::ident_name));
        Ok(info)
    }
}
