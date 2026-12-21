//! Lean's `addAndCompileUnsafe` and `addAndCompilePartialRec` (`PreDefinition/Basic.lean`): a recursive `unsafe`
//! definition added as itself, and the `f._unsafe_rec` definition the compiler runs for a `partial` definition and for
//! one by structural or well-founded recursion, the clique's recursive calls renamed to their `_unsafe_rec`.
use super::Elab;
use super::decl::{AuxDecl, AuxKind, DeclKind, Elaborated};
use super::predef::{ComputeKind, PreDef};
use crate::core::Core;
use crate::env::Hints;
use crate::expr::E;
use crate::meta::R;
use crate::name::Name;

impl<C: Core> Elab<C> {
    /// `addAndCompileUnsafe`'s `addDecl` of the clique `decls` as one mutual declaration: `warnIfUsesSorry` at `reference`.
    fn warn_if_clique_uses_sorry(&mut self, reference: &crate::syntax::Syntax, decls: &[AuxDecl]) -> R<()> {
        let consts: Vec<crate::env::Const> = decls.iter().map(AuxDecl::constant).collect();
        self.warn_if_uses_sorry(reference, &consts.iter().collect::<Vec<_>>())
    }

    /// `addAndCompileUnsafe`: each pre-definition a definition with opaque hints, unsafe; the one named `target` is
    /// the declaration's own.
    pub(super) fn add_and_compile_unsafe(&mut self, clique: &[PreDef], target: Name) -> R<Option<Elaborated>> {
        let names: Vec<_> = clique.iter().map(|p| p.name).collect();
        let all = crate::env::Block::of(names[0], names.clone());
        let kind = AuxKind::Def(Hints::Opaque);
        let decls: Vec<AuxDecl> = clique.iter().map(|p| {
            let value = self.erase_rec_app_syntax(p.value);
            let exported = self.clique_export(p.name, kind, clique.len());
            AuxDecl { name: p.name, lparams: p.lparams.clone(), ty: p.ty, value, kind, exported, unsafe_: true, partial: false, check_limit: None, kernel_replacement: None, all: all.clone() }
        }).collect();
        self.warn_if_clique_uses_sorry(&clique[0].ref_, &decls)?;
        self.unsafe_cliques.extend(names.iter().copied());
        let mut out = None;
        for (p, d) in clique.iter().zip(decls) {
            if p.name == target {
                out = Some(self.stage_target_predefinition(d, p.kind));
            } else {
                self.push_aux_decl(d, None, None);
            }
        }
        // One mutual declaration: one `addDecl`, one `compileDecl`.
        self.fork_on_add(AuxKind::Def(Hints::Opaque), true);
        self.compile_predefinition(&names);
        Ok(out)
    }

    /// `addAndCompilePartialRec`: when code is generated for every pre-definition (none a theorem or
    /// `noncomputable`), `f._unsafe_rec` for each, its value the pre-definition's with the clique's constants renamed
    /// to their `_unsafe_rec`.
    pub(super) fn add_and_compile_partial_rec(&mut self, clique: &[PreDef]) -> R<()> {
        if !clique.iter().all(|p| p.kind != DeclKind::Theorem && p.modifiers.compute_kind != ComputeKind::Noncomputable) {
            return Ok(());
        }
        let names: Vec<Name> = clique.iter().map(|p| p.name).collect();
        let recs: Vec<Name> = names.iter().map(|&n| self.m.st().names.str(n, "_unsafe_rec")).collect();
        let decls: Vec<AuxDecl> = clique.iter().zip(&recs).map(|(p, &rec)| {
            let value = self.m.st().replace(p.value, &mut |st, e, _| match st.get(e) {
                E::Const(n, us) => names.iter().position(|&m| m == n).map(|i| st.cnst_l(recs[i], us)),
                _ => None,
            });
            let value = self.erase_rec_app_syntax(value);
            let exported = self.clique_export(rec, AuxKind::Def(Hints::Opaque), clique.len());
            AuxDecl { name: rec, lparams: p.lparams.clone(), ty: p.ty, value, kind: AuxKind::Def(Hints::Opaque), exported, unsafe_: false, partial: true, check_limit: None, kernel_replacement: None, all: crate::env::Block::of(rec, recs.clone()) }
        }).collect();
        self.warn_if_clique_uses_sorry(&clique[0].ref_, &decls)?;
        self.unsafe_cliques.extend(recs.iter().copied());
        for d in decls {
            self.push_aux_decl(d, None, None);
        }
        // `addAndCompileUnsafe`: one mutual declaration, one `addDecl` and one `compileDecl`.
        self.fork_on_add(AuxKind::Def(Hints::Opaque), true);
        self.compile_predefinition(&recs);
        Ok(())
    }
}
