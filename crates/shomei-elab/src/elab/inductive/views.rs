//! Source references the mutual inductive driver publishes before elaborating any of its members.
use super::{FieldDefaultSyntax, StructureView, StructureFieldView, StructureFields, StructureParentView};
use crate::core::Core;
use crate::expr::BI;
use crate::elab::Elab;
use crate::meta::{ErrMsg, Ex, HintSuggestion, R, err};
use crate::name::Name;
use crate::syntax::{Node, Syntax};
use rustc_hash::FxHashMap;
use std::sync::Arc;

struct DeclRef {
    name: Name,
    is_type: bool,
    range: Syntax,
    selection: Syntax,
    id: Syntax,
}

impl<C: Core> Elab<C> {
    fn structure_visibility_error(&mut self, message: &str, whole: &Syntax, hint: &str,
        edit: Option<HintSuggestion>) -> Ex {
        let mut msg = ErrMsg::from(message);
        if let Some(edit) = edit {
            let mods = whole.arg(0).set_arg(0, Syntax::node(self.k.null, Vec::new()));
            let edit = edit.with_preview(whole.set_arg(0, mods));
            msg = self.with_message_hint(msg, whole.clone(), hint.into(), vec![edit]);
        }
        Ex::error(msg)
    }

    fn redundant_private(&mut self, whole: &Syntax, description: &str, hint: &str) -> Ex {
        let mods = whole.arg(0);
        let edit = matches!(mods.head_info(), Some(crate::syntax::Info::Orig { .. }))
            .then(|| mods.arg(2).range_with_trailing()).flatten()
            .map(|span| HintSuggestion::text("", span).with_title("Delete `private` modifier"));
        self.structure_visibility_error(description, whole, hint, edit)
    }

    fn require_private_ctor(&mut self, ctor: &Syntax) -> Ex {
        let edit = (|| {
            if !matches!(ctor.head_info(), Some(crate::syntax::Info::Orig { .. })) { return None; }
            let mods = ctor.arg(0);
            let visibility = mods.arg(2);
            let (replacement, span) = if let (Some(start), Some(end)) = (visibility.head_pos(), visibility.tail_end()) {
                ("private", start..end)
            } else {
                let pos = mods.arg(0).range_with_trailing().map(|r| r.end)
                    .or_else(|| mods.head_pos()).or_else(|| ctor.arg(1).head_pos())?;
                ("private ", pos..pos)
            };
            Some(HintSuggestion::text(replacement, span).with_title("Mark constructor private"))
        })();
        self.structure_visibility_error("Constructor must be `private` because one or more of this structure's fields are `private`",
            ctor, "Mark constructor as `private`", edit)
    }

    /// Lean's `checkNotAlreadyDeclared` checks the private environment and records the
    /// declaration being shadowed at the reference of the new field or constructor.
    pub(super) fn check_projection_name(&mut self, name: Name) -> R<()> {
        self.with_exporting(false, |me| {
            let user = me.private_to_user(name);
            let private = me.mk_private_name(name);
            let conflict = if me.m.find(name).is_some() {
                (name, if user == name { "" } else { "private declaration " })
            } else if me.declaration_name_reserved(user)? || me.declaration_name_reserved(private)? {
                return err(format!("`{}` is a reserved name", me.m.st_ref().names.display(user)));
            } else if me.m.find(private).is_some() {
                (private, "a private declaration ")
            } else if user != name && me.m.find(user).is_some() {
                (user, "a non-private declaration ")
            } else {
                return Ok(());
            };
            if me.info.enabled {
                let levels = me.m.find(conflict.0).expect("the conflicting declaration").lparams.clone();
                let levels: Vec<_> = levels.into_iter().map(|l| me.m.st().lv.param(l)).collect();
                let term = me.m.st().cnst(conflict.0, &levels);
                let reference = me.get_ref().clone();
                me.add_term_info(&reference, term, None, Some(crate::meta::Ctx(0)), crate::elab::info_tree::Elaborator::Anonymous, false);
            }
            err(format!("{}`{}` has already been declared", conflict.1, me.m.st_ref().names.display(user)))
        })
    }

    pub(in crate::elab) fn structure_view(&mut self, cmd: &Syntax, owner: Name) -> R<Arc<StructureView>> {
        let reference = cmd.arg(1);
        let body = reference.arg(4);
        let extends = reference.arg(3).arg(0);
        let result = extends.arg(2).arg(0);
        let legacy_result = if result.is_missing() { None } else {
            let before_extends = reference.arg(2).arg(1).nargs() != 0;
            let severity = if before_extends { crate::elab::log::Severity::Error } else { crate::elab::log::Severity::Warning };
            let message = if before_extends {
                "Unexpected additional resulting type. The syntax is now `structure S : Type extends P` rather than `structure S extends P : Type`."
            } else {
                "The syntax is now `structure S : Type extends P` rather than `structure S extends P : Type`"
            };
            self.log_at(&result, severity, format!("{message}\n\nNote: The purpose of this change is to accommodate `structure S extends toP : P` syntax for naming parent projections.").into())?;
            (!before_extends).then(|| result.arg(1))
        };
        let mut parents = Vec::new();
        for parent in extends.arg(1).args().iter().step_by(2) {
            let id = parent.arg(0).arg(0);
            let names = if let Some(raw) = id.ident_name() {
                let names = &self.m.st_ref().names;
                let name = names.erase_macro_scopes(raw);
                if !names.prefix(name).is_anon() {
                    return self.with_ref(&id, |me| err(format!("Invalid parent projection name `{}`: Name must be atomic", me.m.st_ref().names.display(name))));
                }
                Some((raw, name))
            } else { None };
            let projection = if names.is_some() { id } else { parent.clone() };
            parents.push(StructureParentView { reference: parent.clone(), projection, names, ty: parent.arg(1) });
        }
        if body.arg(0).atom_val() == Some(":=") {
            self.lean_builtin_command("Leap.structureDeprecatedSyntax", "structure syntax", false, &reference.to_stx())?;
        }
        let mut fields = Vec::new();
        let private_owner = cmd.arg(0).arg(2).has_atom("private");
        for field in body.arg(2).arg(0).args() {
            self.with_ref(field, |me| {
                let kind = me.m.st_ref().names.display(field.kind());
                let (bi, ids, sig, val) = match kind.as_str() {
                    "Lean.Parser.Command.structSimpleBinder" => (BI::Default, vec![field.arg(1)], field.arg(2), field.arg(3)),
                    "Lean.Parser.Command.structExplicitBinder" => (BI::Default, field.arg(2).args().to_vec(), field.arg(3), field.arg(4)),
                    "Lean.Parser.Command.structImplicitBinder" => (BI::Implicit, field.arg(2).args().to_vec(), field.arg(3), Syntax::missing()),
                    "Lean.Parser.Command.structInstBinder" => (BI::Inst, field.arg(2).args().to_vec(), field.arg(3), Syntax::missing()),
                    _ => return err(format!("Found an unexpected binder type for field\n  {}", me.text(field))),
                };
                let mods = field.arg(0);
                for (i, modifier) in [(4, "noncomputable"), (6, "partial"), (5, "unsafe")] {
                    if mods.arg(i).has_atom(modifier) {
                        return err(format!("Invalid modifier: Fields cannot be marked as `{modifier}`"));
                    }
                }
                if mods.arg(1).nargs() > 0 { return err("Invalid attribute: Attributes cannot be added to fields"); }
                let private = mods.arg(2).has_atom("private");
                let protected = mods.arg(3).has_atom("protected");
                if private && private_owner {
                    return Err(me.redundant_private(field, "Field cannot be marked `private` because it is already in a `private` structure",
                        "Remove `private` modifier from field"));
                }
                if protected && private_owner { return err("Field cannot be marked `protected` because this structure is `private`"); }
                let spec = sig.arg(1);
                let ty = if spec.kind() == me.k.type_spec { Some(spec.arg(1)) }
                    else if spec.nargs() > 0 { Some(spec.arg(0).arg(1)) } else { None };
                let default = if val.nargs() == 0 { None }
                    else if val.arg(0).kind() == me.k.binder_tactic { Some(FieldDefaultSyntax::Tactic(val.arg(0).arg(2))) }
                    else { Some(FieldDefaultSyntax::Value(val.arg(0).arg(1))) };
                for id in ids {
                    let raw = id.ident_name().unwrap_or(Name::ANON);
                    let name = me.m.st().names.erase_macro_scopes(raw);
                    if !me.m.st_ref().names.prefix(name).is_anon() {
                        return me.with_ref(&id, |me| err(format!("Invalid field name `{}`: Field names must be atomic", me.m.st_ref().names.display(name))));
                    }
                    let decl = me.m.st().names.append_scoped(owner, name);
                    let decl = if private { me.mk_private_name(decl) } else { decl };
                    me.with_ref(&id, |me| me.check_projection_name(decl))?;
                    fields.push(StructureFieldView {
                        id, name, decl, binders: sig.arg(0), doc: mods.arg(0), bi, private, protected,
                        ty: ty.clone(), default: default.clone(),
                    });
                }
                Ok(())
            })?;
        }
        let force_private = self.module_file && fields.iter().any(|field| field.private);
        let explicit = body.arg(1);
        let ctor_ref = if explicit.nargs() == 0 { reference.arg(1) } else { explicit.arg(0).arg(1) };
        let ctor = if explicit.nargs() == 0 {
            let mk = self.m.n("mk");
            let name = self.m.st().names.append_scoped(owner, mk);
            let name = if force_private { self.mk_private_name(name) } else { name };
            self.check_projection_name(name)?;
            name
        } else {
            let syntax = explicit.arg(0);
            self.with_ref(&syntax, |me| {
                let mods = syntax.arg(0);
                Self::check_valid_ctor_modifiers(&mods)?;
                let private = mods.arg(2).has_atom("private");
                let protected = mods.arg(3).has_atom("protected");
                if private && private_owner {
                    return Err(me.redundant_private(&syntax, "Constructor cannot be marked `private` because it is already in a `private` structure",
                        "Remove `private` modifier from constructor"));
                }
                if protected && private_owner {
                    return err("Constructor cannot be `protected` because this structure is `private`");
                }
                if !private && force_private { return Err(me.require_private_ctor(&syntax)); }
                let name = me.user_ctor_name(owner, &syntax.arg(1), &mods);
                me.check_projection_name(name)?;
                if protected {
                    me.pend_entry(crate::record::Record::Tag(crate::record::Tag::Protected, name));
                }
                Ok(name)
            })?
        };
        if let Some(field) = fields.iter().find(|f| f.decl == ctor) {
            return self.with_ref(&field.id, |me| err(format!("Invalid field name `{}`: This is the name of the structure constructor",
                me.m.st_ref().names.display(field.name))));
        }
        Ok(Arc::new(StructureView { name: owner, reference, ctor, ctor_ref, parents, legacy_result, fields }))
    }

    pub(in crate::elab) fn declaration_range_entry(&self, name: Name, range: &Syntax, selection: &Syntax) -> Syntax {
        let span = |s: &Syntax| Syntax::with_info(Node::Atom(Arc::from("")), s.synth_info());
        Syntax::node(self.k.null, vec![Syntax::ident(name), span(range), span(selection)])
    }

    pub(in crate::elab) fn add_inductive_ranges(&mut self, entries: Vec<Syntax>) -> R<()> {
        if entries.is_empty() || !crate::elab::lean_meta::in_file_build() { return Ok(()); }
        let ranges = Syntax::node(self.k.null, entries);
        self.lean_builtin_command("Leap.inductiveRanges", "inductive declaration ranges", false, &ranges.to_stx())
    }

    pub(super) fn record_copied_fields(&mut self, members: &StructureFields) -> R<()> {
        if members.copied_fields.is_empty() || !crate::elab::lean_meta::in_file_build() { return Ok(()); }
        let mut entries = Vec::new();
        for &(name, source, ref reference) in &members.copied_fields {
            entries.push(Syntax::node(self.k.null, vec![Syntax::ident(name), Syntax::ident(source),
                self.declaration_range_entry(name, reference, reference)]));
        }
        self.lean_builtin_command("Leap.copiedStructureFields", "inherited field documentation and ranges", false,
            &Syntax::node(self.k.null, entries).to_stx())
    }

    /// `inductiveSyntaxToView` and `checkNoInductiveNameConflicts`. The range extension
    /// uses resolved names; conflict checking compares the underlying user names.
    pub(in crate::elab) fn prepare_inductive_views(&mut self, cmds: &[Syntax], names: &[Name], structures: &[Option<Arc<StructureView>>], coinductive: bool, inherit_meta: bool) -> R<bool> {
        let mut refs = Vec::new();
        let mut field_ranges = Vec::new();
        for ((cmd, &owner), structure) in cmds.iter().zip(names).zip(structures) {
            let d = cmd.arg(1);
            let id = d.arg(1);
            let first = refs.len();
            refs.push(DeclRef {
                name: owner, is_type: true, range: Syntax::node(self.k.null, vec![cmd.arg(0), d.clone()]),
                selection: id.arg(0), id: id.clone(),
            });
            if let Some(view) = structure {
                let block = d.arg(4);
                let name = view.ctor;
                field_ranges.extend(view.fields.iter().map(|f| self.declaration_range_entry(f.decl, &f.id, &f.id)));
                let ctor = block.arg(1).arg(0).arg(1);
                let id = if ctor.is_ident() { ctor } else { id };
                refs.push(DeclRef { name, is_type: false, range: id.clone(), selection: id.clone(), id });
            } else {
                for ctor in d.arg(4).args() {
                    let leading = ctor.arg(0);
                    let mods = ctor.arg(2);
                    if leading.nargs() > 0 && mods.arg(0).nargs() > 0 {
                        self.log_at(&leading.arg(0), crate::elab::log::Severity::Error, "Duplicate doc string".into())?;
                    }
                    self.with_ref(ctor, |me| me.check_ctor_modifiers(ctor, &mods,
                        cmd.arg(0).arg(2).has_atom("private"), d.kind() == me.k.coinductive))?;
                    let id = ctor.arg(3);
                    let name = self.user_ctor_name(owner, &id, &mods);
                    refs.push(DeclRef { name, is_type: false, range: ctor.clone(), selection: id.clone(), id });
                }
                let keyword = d.arg(3);
                if keyword.arg(0).atom_val() == Some(":=") {
                    self.lean_builtin_command("Leap.inductiveDeprecatedSyntax", "inductive syntax", false, &keyword.to_stx())?;
                }
            }
            if inherit_meta || cmd.arg(0).has_atom("meta") {
                for decl in &refs[first..] {
                    self.mark_meta(decl.name);
                }
            }
        }
        // A range needs only its two byte offsets. Avoid transferring the whole constructor/type twice.
        let mut entries: Vec<_> = refs.iter().filter(|d| d.range.head_pos().is_some()).map(|d| {
            self.declaration_range_entry(d.name, &d.range, &d.selection)
        }).collect();
        entries.append(&mut field_ranges);
        self.add_inductive_ranges(entries)?;
        let kind = if coinductive { "coinductive predicate" } else { "inductive type" };
        let mut seen = FxHashMap::default();
        for d in &refs {
            let name = self.private_to_user(d.name);
            if let Some(first) = seen.insert(name, d) {
                let kinds = match (first.is_type, d.is_type) {
                    (true, true) => format!("multiple {kind}s"),
                    (false, false) => "multiple constructors".to_string(),
                    _ => format!("an {kind} and a constructor"),
                };
                let msg = format!("Cannot define {kinds} with the same name `{}`", self.m.st_ref().names.display(name));
                self.log_at(&first.id, crate::elab::log::Severity::Error, msg.clone().into())?;
                self.log_at(&d.id, crate::elab::log::Severity::Error, msg.into())?;
                return Ok(false);
            }
        }
        Ok(true)
    }
}
