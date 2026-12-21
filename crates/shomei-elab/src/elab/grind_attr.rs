//! Lean's `grind` attributes (`grind`, `grind!`, `grind?`, `grind!?`, `lia`, …; `mkGrindAttr`) in a file build. The
//! kinds that need no E-matching pattern are native: `cases`, `ext`, `funCC`, `symbol`, and `norm` and `unfold`
//! (grind's normalizer, a simp set). Their entries are the elaboration-data records stock writes (`TermElab.lean
//! meta`'s `emitGrindEntries`). The pattern kinds (`=`, `.`, `→`, `←`, `intro`, a bare attribute and the rest) and
//! `inj` (whose handler traces `grind.inj`) run Lean's own attribute code on the meta layer, which gives the records.
use super::Elab;
use super::instances::AttrKind;
use crate::core::Core;
use crate::env::Kind;
use crate::meta::{Ex, R, err};
use crate::name::Name;
use crate::syntax::Syntax;

impl<C: Core> Elab<C> {
    /// A `grind`-family attribute `inst`, written `name`, on the constant `decl` (hook in `apply_attr`).
    pub(super) fn grind_attr(&mut self, decl: Name, inst: &Syntax, name: &str) -> R<()> {
        self.m.set_hidden(&[]);
        let kind = AttrKind::of(&inst.arg(0));
        let ext = name.trim_end_matches(['!', '?']);
        let modifier = inst.arg(1).arg(1);
        let m = if modifier.nargs() > 0 { self.text(&modifier.arg(0)) } else { String::new() };
        let toks: Vec<&str> = m.split_whitespace().collect();
        let simple = matches!(toks.as_slice(), ["cases"] | ["cases", "eager"] | ["ext"] | ["funCC"] | ["symbol", ..] | ["norm", ..] | ["unfold"]);
        if kind == AttrKind::Local || !simple {
            return self.lean_meta_grind_attribute(decl, inst, name);
        }
        let set = self.m.st().names.str(Name::ANON, ext);
        let scope = (kind == AttrKind::Scoped).then_some(self.scope.ns);
        let decl_kind = self.m.find(decl).map(|c| c.kind.clone()).ok_or_else(|| Ex::error("unknown constant"))?;
        let only_grind = |what: &str| if ext == "grind" { Ok(()) } else { err(format!("{what} must be set using the default `[grind]` attribute")) };
        let rec = match toks.as_slice() {
            ["cases", rest @ ..] => {
                let eager = !rest.is_empty();
                // `validateCasesAttr`: an inductive type, not recursive when eager; the error names the attribute.
                let candidate = matches!(decl_kind, Kind::Induct { is_rec, .. } if !is_rec || !eager);
                if !candidate {
                    let d = self.m.st_ref().names.display(decl);
                    return err(if eager {
                        format!("invalid `[grind cases eager]`, `{d}` is not a non-recursive inductive datatype or an alias for one")
                    } else {
                        format!("invalid `[grind cases]`, `{d}` is not an inductive datatype or an alias for one")
                    });
                }
                crate::record::Record::GrindCases { set, cases: decl, eager, scope }
            }
            ["ext"] => {
                // `validateExtAttr`: an `[ext]` theorem or a structure.
                let ext_thm = self.new_entries.iter().any(|r| matches!(r, crate::record::Record::Ext { name, .. } if *name == decl)) || self.m.info().ext_theorems.iter().any(|(e, _)| e.name == decl);
                if !ext_thm && !self.m.info().structures.contains_key(&decl) {
                    return err(format!("invalid `[grind ext]`, `{}` is neither tagged with `[ext]` nor is a structure", self.m.st_ref().names.display(decl)));
                }
                crate::record::Record::GrindExt { set, ext: decl, scope }
            }
            ["funCC"] => crate::record::Record::GrindFunCC { set, fun_cc: decl, scope },
            ["symbol", prio @ ..] => {
                only_grind("symbol priorities")?;
                // A numeral or one of `Init.Notation`'s named priorities.
                let p: u32 = match prio.join(" ").as_str() {
                    "default" => 1000,
                    "low" => 100,
                    "mid" => 500,
                    "high" => 10000,
                    s => s.parse().map_err(|_| Ex::error("priority expected"))?,
                };
                crate::record::Record::GrindSymbolPrio { name: decl, prio: p, scope }
            }
            ["norm", rest @ ..] => {
                only_grind("normalizer")?;
                let post = !rest.contains(&"↓");
                let inv = rest.contains(&"←");
                let set = self.m.n("Lean.Meta.Grind.normExt");
                return self.grind_norm(set, decl, post, inv, kind);
            }
            ["unfold"] => {
                only_grind("declaration to unfold")?;
                let set = self.m.n("Lean.Meta.Grind.normExt");
                return self.grind_unfold(set, decl, kind);
            }
            _ => unreachable!("a simple kind"),
        };
        self.pend_entry(rec);
        Ok(())
    }
}
