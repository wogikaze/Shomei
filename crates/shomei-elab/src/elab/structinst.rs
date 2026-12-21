//! Structure instances `{ x := v, .. }` and `{ s with x := v }` (after Lean's `StructInst.lean`).
mod hint;

use crate::core::Core;
use super::Elab;
use super::stx_tmpl::Bind::{Many, One};
use super::lean_meta::traces::{Field as TraceField, Node as TraceNode, Part};
use crate::expr::{E, Expr, BI};
use crate::level::Level;
use crate::meta::{Ex, MKind, R, err};
use crate::meta::msg_data::MsgData;
use crate::name::Name;
use crate::syntax::{Node, Syntax};
use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Clone)]
struct ExplicitSource {
    stx: Syntax,
    local: Expr,
    structure: Name,
}

/// One flat constructor field. Nested updates keep each reference until the value is elaborated.
struct Field {
    ident: Syntax,
    val: FieldVal,
}

enum FieldVal {
    Term(Syntax),
    Proj(usize),
    Source(Expr),
    Nested { fields: Vec<Syntax>, refs: Vec<Syntax>, sources: Vec<ExplicitSource> },
}

/// A parent given whole (`toP := e`): its term, elaborated once at the parent's type into `local`, `e` itself when a
/// local, else Lean's lifted implementation-detail local `__P`.
struct Lifted {
    ident: Syntax,
    stx: Syntax,
    parent: Name,
    local: Option<Expr>,
}

/// The structure an instance is built of, its type, and its resolution order (Lean's `structNameSet`: the structures
/// whose projections of constructors field types reduce).
struct Top {
    stx: Syntax,
    name: Name,
    ty: Expr,
    order: Vec<Name>,
    use_defaults: bool,
}

/// The flat constructor and its telescope after applying the structure parameters.
struct CtorHeader {
    ty: Expr,
    value: Expr,
    fields_ty: Expr,
    levels: Vec<Level>,
    params: Vec<Expr>,
}

/// The unapplied field names of a default function record its dependencies even when a field
/// has a metavariable as its current value.
pub(super) struct FieldDefault {
    pub(super) value: Expr,
    dependencies: Vec<Name>,
}

struct OmittedField {
    name: Name,
    value: Expr,
    ty: Expr,
    required: bool,
}

struct PendingField {
    field: OmittedField,
    default: Option<FieldDefault>,
}

/// The pre-order part of a Lean expression transformation.
enum StructVisit {
    Continue,
    Done(Expr),
    Visit(Expr),
}

impl<C: Core> Elab<C> {
    pub fn elab_struct_inst(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        if let Some(e) = self.expand_non_atomic_sources(stx)? {
            return self.with_macro_expansion_info(stx, &e, |me| me.elab(&e, expected));
        }
        let sources = self.struct_sources(stx)?;
        let fields = stx.arg(2).arg(0);
        if let Some(field) = self.modify_op_field(&fields)? {
            self.inst_trace(&[Part::Text("modifyOp: "), Part::Syntax(field)])?;
            return self.elab_modify_op(stx, field, &sources, expected);
        }
        let (sname, sty) = self.struct_inst_name(expected, &sources)?;
        let ellipsis = stx.arg(3).arg(0).nargs() > 0;
        self.with_inst_node(TraceNode::Instance(sname, false), |me| {
            if me.m.opts().trace_struct_inst {
                me.inst_trace(&[Part::Text("StructInstView:"), Part::View(stx, sources.iter().map(|s| s.local).collect())])?;
            }
            me.with_synthesize_partial(|me| me.elab_struct_inst_view(stx, &sources, sname, sty, expected, false, ellipsis))
        })
    }

    fn local_source(&mut self, stx: &Syntax) -> Option<Expr> {
        let (value, projections) = self.resolve_local(stx.ident_name()?)?;
        projections.is_empty().then_some(value)
    }

    fn struct_sources(&mut self, stx: &Syntax) -> R<Vec<ExplicitSource>> {
        let syntax = stx.arg(1).arg(0);
        let mut sources = Vec::new();
        for source in syntax.args().iter().step_by(2) {
            let Some(local) = self.local_source(source) else { return Err(Ex::abort_term()) };
            self.add_term_info(source, local, None, None, super::info_tree::Elaborator::Anonymous, false);
            let ty = self.m.infer(local)?;
            let ty = self.m.whnf(ty)?;
            self.try_postpone_if_mvar(ty)?;
            let structure = self.structure_name(ty).map_err(|parts| Ex::error(self.message_from_parts(parts)))?;
            sources.push(ExplicitSource { stx: source.clone(), local, structure });
        }
        Ok(sources)
    }

    /// Lean's getStructureName reads the head of an already weak-head-normalized type.
    pub(super) fn structure_name(&self, ty: Expr) -> Result<Name, Vec<MsgData>> {
        let Some(name) = self.m.st_ref().head_const(ty) else { return Err(vec![MsgData::Text("expected structure".into())]); };
        if self.m.info().structures.contains_key(&name) { return Ok(name); }
        Err(vec![MsgData::Text("`".into()), MsgData::ConstName(name), MsgData::Text("` is not a structure".into())])
    }

    fn modify_op_field<'a>(&mut self, fields: &'a Syntax) -> R<Option<&'a Syntax>> {
        let mut first: Option<&Syntax> = None;
        let index_kind = self.k.struct_inst_array_ref;
        let array_update = |f: &Syntax| f.arg(0).arg(0).kind() == index_kind;
        for field in fields.args().iter().step_by(2) {
            if field.arg(1).arg(2).kind() != self.k.struct_inst_field_def { continue; }
            if let Some(prior) = first {
                if array_update(field) && array_update(prior) {
                    return self.with_ref(field, |_| err("invalid {...} notation, can have at most one `[..]` at a given level"));
                }
                if array_update(field) || array_update(prior) {
                    return self.with_ref(field, |_| err("invalid {...} notation, can't mix field and `[..]` at a given level"));
                }
            } else {
                first = Some(field);
            }
        }
        Ok(first.filter(|f| array_update(f)))
    }

    /// Lean's `elabModifyOp`: `{ src with [i] rest := v }` is `src.modifyOp (idx := i) (fun s => v')`, `v'` being `v`
    /// without `rest`, else `{ s with rest := v }`.
    fn elab_modify_op(&mut self, stx: &Syntax, field: &Syntax, srcs: &[ExplicitSource], expected: Option<Expr>) -> R<Expr> {
        if srcs.len() != 1 {
            return err("invalid {...} notation, exactly one explicit source is required when using '[<index>] := <value>' update notation");
        }
        if stx.arg(3).arg(0).nargs() > 0 {
            return self.with_ref(&stx.arg(3), |_| err("invalid {...} notation, '[<index>] := <value>' update notation does not support ellipsis"));
        }
        let null = self.k.null;
        let lval = field.arg(0);
        let idx = lval.arg(0).arg(1);
        let rest = lval.arg(1);
        let scope = self.fresh_macro_scope();
        let info = stx.synth_info();
        let quoted_ident = |me: &mut Self, text| {
            let name = me.m.n(text);
            Syntax::with_info(Node::Ident(me.add_scope(name, scope), Vec::new()), info)
        };
        let s = quoted_ident(self, "s");
        let val = if rest.nargs() == 0 {
            field.arg(1).arg(2).arg(2)
        } else {
            let comps = rest.args();
            let first = if comps[0].kind() == self.k.struct_inst_array_ref { comps[0].clone() } else { comps[0].arg(1) };
            let val_field = field.set_arg(0, Syntax::node(lval.kind(), vec![first, Syntax::node(null, comps[1..].to_vec())]));
            let with = Syntax::node(null, vec![Syntax::node(null, vec![s.clone()]), Syntax::with_info(Node::Atom("with ".into()), info)]);
            let fields = Syntax::node(stx.arg(2).kind(), vec![Syntax::node(null, vec![val_field])]);
            let val = stx.set_arg(1, with).set_arg(2, fields);
            if self.m.opts().trace_modify_op {
                self.capture_trace("Elab.structInst.modifyOp", &[Part::Syntax(stx), Part::Text("\nval: "), Part::Syntax(&val)])?;
            }
            val
        };
        let modify_op = quoted_ident(self, "modifyOp");
        let idx_name = quoted_ident(self, "idx");
        let hygiene = Syntax::with_info(Node::Ident(self.add_scope(Name::ANON, scope), Vec::new()), info);
        let app = self.stx_with_info(info, r#"(Lean.Parser.Term.app
            (Lean.Parser.Term.proj $source "." $modify)
            (null (Lean.Parser.Term.namedArgument "(" $idxName ":=" $idx ")")
                (Lean.Parser.Term.paren (Lean.Parser.Term.hygienicLParen "(" (hygieneInfo $hygiene))
                    (Lean.Parser.Term.fun "fun" (Lean.Parser.Term.basicFun (null $s) (null) "=>" $val)) ")")))"#,
            &[("source", One(srcs[0].stx.clone())), ("modify", One(modify_op)), ("idxName", One(idx_name)),
              ("idx", One(idx)), ("hygiene", One(hygiene)), ("s", One(s)), ("val", One(val))]);
        if self.m.opts().trace_modify_op {
            self.capture_trace("Elab.structInst.modifyOp", &[Part::Syntax(stx), Part::Text("\n===>\n"), Part::Syntax(&app)])?;
        }
        self.with_macro_expansion_info(stx, &app, |me| me.elab(&app, expected))
    }

    /// Lean's `getStructName`: postponed while the expected type is unknown, then the structure of the expected type
    /// (`Some` of it in whnf), else that of the first source (`useSource`).
    fn struct_inst_name(&mut self, expected: Option<Expr>, srcs: &[ExplicitSource]) -> R<(Name, Option<Expr>)> {
        let type_error = |me: &mut Self, message: &str, ty: Expr| {
            let parts = vec![MsgData::Text(message.into()), MsgData::Indent(ty)];
            Ex::error(me.message_from_parts(parts))
        };
        let expected = expected.map(|t| self.m.instantiate_mvars(t));
        match expected {
            None => self.try_postpone()?,
            Some(t) => {
                let w = self.m.with_transparency(crate::meta::Transparency::Reducible, |m| m.whnf(t))?;
                if matches!(self.m.st_ref().get(self.m.st_ref().app_fn(w)), E::MVar(_)) {
                    self.try_postpone()?;
                }
            }
        }
        if let Some(t) = expected {
            let w = self.m.whnf(t)?;
            if let E::Const(c, _) = self.m.st_ref().get(self.m.st_ref().app_fn(w)) {
                if !self.m.info().structures.contains_key(&c) {
                    return Err(type_error(self, "invalid {...} notation, structure type expected", w));
                }
                return Ok((c, Some(w)));
            }
        }
        if let Some(src) = srcs.first() {
            return Ok((src.structure, None));
        }
        match expected {
            Some(t) if !matches!(self.m.st_ref().get(self.m.st_ref().app_fn(t)), E::MVar(_)) => {
                Err(type_error(self, "invalid {...} notation, expected type is not of the form (C ...)", t))
            }
            _ => err("invalid {...} notation, expected type is not known"),
        }
    }

    /// Lean's `elabStructInstDefault` (`struct_inst_default%`): the instance of the expected type with no fields
    /// given, each field from its default value or else from `Inhabited`.
    pub(super) fn elab_struct_inst_default(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let (name, ty) = self.struct_inst_name(expected, &[])?;
        self.with_inst_node(TraceNode::Instance(name, true), |me|
            me.with_synthesize_partial(|me| me.elab_struct_inst_view(stx, &[], name, ty, expected, true, false)))
    }

    /// Lean's `elabStructInstView` of the instance of structure `sname`, of the structure type `sty` when known, with
    /// `fields` and sources `srcs`, at the type `expected`; `use_inhabited` lets the fields without a value or
    /// default, and the parents, come from `Inhabited`.
    fn elab_struct_inst_view(&mut self, stx: &Syntax, srcs: &[ExplicitSource], sname: Name, sty: Option<Expr>, expected: Option<Expr>, use_inhabited: bool, ellipsis: bool) -> R<Expr> {
        let header = self.ctor_header(sname, sty)?;
        let (mut fields, mut lifted) = self.expand_struct_fields(sname, stx)?;
        self.add_source_fields(sname, srcs, &mut fields);
        if self.m.opts().trace_struct_inst {
            let mut expanded = Vec::with_capacity(fields.len());
            for (&name, field) in &fields {
                let val = match &field.val {
                    FieldVal::Term(s) => TraceField::Term(s.clone()),
                    FieldVal::Source(e) => TraceField::Source(*e),
                    FieldVal::Proj(i) => {
                        let parent = &lifted[*i];
                        TraceField::Proj(parent.stx.clone(), parent.parent, parent.ident.ident_name().expect("parent field"))
                    }
                    FieldVal::Nested { fields, sources, .. } => {
                        let stx = self.nested_struct_syntax(&field.ident, fields, &[], &Syntax::node(self.k.null, vec![]));
                        let locals = sources.iter().map(|s| s.local).collect();
                        TraceField::Nested(stx, locals)
                    }
                };
                expanded.push((name, val));
            }
            self.inst_trace(&[Part::Text("expanded fields:\n"), Part::Expanded(expanded)])?;
        }
        // Patterns bind omitted fields instead of taking defaults or filling them from instances.
        let use_defaults = !self.in_pattern || use_inhabited;
        let order = self.m.info().structures.at(&sname).resolution_order.to_vec();
        let top = Top { stx: stx.clone(), name: sname, ty: header.ty, order, use_defaults };
        let mut values = if use_defaults {
            self.parent_instance_fields(&top, &fields, use_inhabited)?
        } else {
            FxHashMap::default()
        };
        let mut omitted = Vec::new();
        let lctx = self.m.lctx();
        let r = (|| {
            let (e, ids, instances) = self.build_struct(&top, &header, &fields, &mut values, &mut omitted, &mut lifted)?;
            let value = self.with_inst_node(TraceNode::Finalize, |me| {
                me.inst_trace(&[Part::Text("constructor"), Part::Indent(e)])?;
                me.synth_app_inst_mvars(&instances, e)?;
                me.inst_trace(&[Part::Text("constructor after synthesizing instMVars"), Part::Indent(e)])?;
                me.resolve_defaults(&top, &header, &values, omitted, use_inhabited, ellipsis)?;
                me.inst_trace(&[Part::Text("constructor after synthesizing defaults"), Part::Indent(e)])?;
                let e = me.eta_struct_reduce(e, &top.order)?;
                let e = me.m.instantiate_mvars(e);
                if me.in_pattern {
                    if ids.is_empty() { Ok(e) } else {
                        let lifted: FxHashSet<_> = ids.iter().copied().collect();
                        me.unfold_struct_lets(e, |_, id| lifted.contains(&id))
                    }
                } else {
                    me.m.mk_let_fvars(&ids, e, true)
                }
            })?;
            self.ensure_has_type(expected, value)
        })();
        self.m.set_lctx(lctx);
        r
    }

    /// A structure auxiliary's constant info in the elaborating declaration's environment.
    fn structure_aux_info(&self, name: Name) -> Option<&crate::env::Const> {
        if self.module_file && self.exporting() && !self.m.contains_public(name) { return None; }
        self.m.find(name)
    }

    /// Look up a generated flat constructor in the declaration environment at this use site.
    fn flat_constructor<T>(&mut self, ctor: Name, read: impl FnOnce(&crate::env::Const) -> T) -> R<T> {
        let flat = self.m.st().names.str_scoped(ctor, "_flat_ctor");
        if let Some(c) = self.structure_aux_info(flat) {
            return Ok(read(c));
        }
        Err(Ex::error(self.unknown_constant(flat)))
    }

    /// `instantiateValueLevelParams` for flat constructors and field defaults uses definition and theorem bodies.
    fn structure_aux_value(&mut self, name: Name, levels: crate::level::Levels) -> R<Expr> {
        if (!self.module_file || !self.exporting() || self.has_exposed_body(name))
            && matches!(self.m.const_kind(name), Some(crate::env::Kind::Def { .. } | crate::env::Kind::Thm { .. }))
            && let Some(value) = self.m.instantiate_value(name, levels)
        {
            return Ok(value);
        }
        err(format!("Not a definition or theorem: {}", self.m.st_ref().names.display(name)))
    }

    /// Lean's `mkCtorHeader`: apply the flat constructor to fresh parameters, unify the structure with its
    /// expected type, and synthesize the instance parameters before elaborating its fields.
    fn ctor_header(&mut self, sname: Name, wt: Option<Expr>) -> R<CtorHeader> {
        let Some(crate::env::Kind::Induct { ctors, nparams, .. }) = self.m.const_kind(sname) else { return err("structure expected") };
        let &[ctor] = ctors.as_slice() else { return err("structure expected") };
        let nparams = *nparams;
        if self.is_inaccessible_private(ctor)? {
            return Err(Ex::error(self.message_with_const("invalid {...} notation, constructor for `", sname, "` is marked as private")));
        }
        let (flat, cty, lps) = self.flat_constructor(ctor, |c| (c.name, c.ty, c.lparams.clone()))?;
        // `mkFreshLevelMVars`: the last universe parameter gets the first metavariable, which decides how
        // `Level.normalize` orders the metavariables in a `max` the constructor's levels reach.
        let us = self.fresh_levels(lps.len());
        let mut t = self.m.st().instantiate_lparams(cty, &lps, &us);
        let mut params = Vec::with_capacity(nparams as usize);
        let mut insts = Vec::new();
        for _ in 0..nparams {
            let E::Pi(_, bi, d, b) = self.m.st().get(t) else { return err("unexpected constructor type") };
            let d = self.m.instantiate_beta_rev(d, &params);
            let mv = if bi == BI::Inst {
                let mv = self.m.new_mvar(d, MKind::Synthetic);
                insts.push(self.mvar_id(mv));
                mv
            } else {
                self.m.new_mvar(d, MKind::Natural)
            };
            params.push(mv);
            t = b;
        }
        let t = self.m.instantiate_beta_rev(t, &params);
        let c = self.m.st().cnst(sname, &us);
        let sty = self.m.st().apps(c, &params);
        if let Some(wt) = wt {
            let _ = self.m.is_def_eq(wt, sty)?;
        }
        let levels = self.m.st().lv.list(&us);
        let value = self.structure_aux_value(flat, levels)?;
        let value = self.m.st().beta(value, &params);
        self.synth_app_inst_mvars(&insts, value)?;
        Ok(CtorHeader { ty: sty, value, fields_ty: t, levels: us, params })
    }

    /// Lean's `normalizeExpr`: unfold implementation-detail lets in propositions, reduce field projections,
    /// and compact constructors.
    fn normalize_field_type(&mut self, d: Expr, top: &Top) -> R<Expr> {
        let d = self.m.instantiate_mvars(d);
        let d = if self.m.st_ref().has_fvar(d) {
            self.map_struct_expr(d, &mut |me, e| {
                if !me.m.st_ref().has_fvar(e) { return Ok(StructVisit::Done(e)); }
                if me.m.is_prop(e)? {
                    let value = me.unfold_struct_lets(e, |me, id| me.m.fdecl(id).is_implementation_detail())?;
                    return Ok(StructVisit::Done(value));
                }
                Ok(StructVisit::Continue)
            }, &mut |_, e| Ok(e))?
        } else { d };
        let d = self.reduce_field_projs(d, &top.order);
        self.eta_struct_reduce(d, &top.order)
    }

    /// Zeta-reduce selected locals at the head of an application, revisiting the result after
    /// beta reduction so dependencies between lifted lets are unfolded in the same traversal.
    pub(super) fn unfold_struct_lets(&mut self, e: Expr, selected: impl Fn(&Self, u32) -> bool) -> R<Expr> {
        self.map_struct_expr(e, &mut |me, e| {
            if !me.m.st_ref().has_fvar(e) { return Ok(StructVisit::Done(e)); }
            let head = me.m.st_ref().app_fn(e);
            if let E::FVar(id) = me.m.st_ref().get(head)
                && selected(me, id)
                && let Some(value) = me.m.fdecl(id).val
            {
                let value = me.m.instantiate_mvars(value);
                let (_, args) = me.m.st_ref().app_args(e);
                return Ok(StructVisit::Visit(me.m.st().beta(value, &args)));
            }
            Ok(StructVisit::Continue)
        }, &mut |_, e| Ok(e))
    }

    /// Lean's `findParentProjStruct?`: the parent whose projection `name` ends, of `s` or else of its ancestors in
    /// order.
    fn find_parent_proj_struct(&self, s: Name, name: Name, seen: &mut FxHashSet<Name>) -> Option<Name> {
        if seen.contains(&s) {
            return None;
        }
        let si = self.m.info().structures.get(&s)?;
        let names = &self.m.st_ref().names;
        if let Some(pi) = si.parents_iter().find(|pi| names.last_str(pi.proj_fn).is_some() && names.last_str(pi.proj_fn) == names.last_str(name)) {
            return Some(pi.struct_name);
        }
        seen.insert(s);
        si.parents_iter().find_map(|pi| self.find_parent_proj_struct(pi.struct_name, name, seen))
    }

    /// Split identifiers before resolving field numbers and walking parent projection prefixes.
    /// The remaining tail belongs to a nested update, whose expected type is known at its field binder.
    fn field_components(&mut self, lval: &Syntax) -> R<Vec<Syntax>> {
        let mut out = Vec::new();
        for part in std::iter::once(lval.arg(0)).chain(lval.arg(1).args().iter().cloned()) {
            let part = if part.kind() == self.k.group { part.arg(1) } else { part };
            if let Some(name) = part.ident_name() {
                let names = &mut self.m.st().names;
                let name = names.erase_macro_scopes(name);
                let parts = names.parts(name);
                let spans = if parts.len() > 1 {
                    super::lean_meta::with_file_source::<C, _>(|text| part.identifier_component_spans(text, parts.len()))
                } else { Vec::new() };
                for (index, &p) in parts.iter().enumerate() {
                    let mut id = Syntax::ident(names.mk(Name::ANON, p));
                    id.1 = spans.get(index).copied().unwrap_or(part.1);
                    out.push(id);
                }
            } else if part.kind() == self.k.field_idx || part.kind() == self.k.struct_inst_array_ref {
                out.push(part);
            } else {
                return err("unexpected structure syntax");
            }
        }
        Ok(out)
    }

    fn expand_struct_fields(&mut self, target: Name, stx: &Syntax) -> R<(FxHashMap<Name, Field>, Vec<Lifted>)> {
        let mut fields = FxHashMap::default();
        let mut lifted = Vec::new();
        for field in stx.arg(2).arg(0).args().iter().step_by(2) {
            let lval = field.arg(0);
            let components = self.field_components(&lval)?;
            if let Err(ex) = self.expand_struct_field(target, field, &components, &mut fields, &mut lifted) {
                if !self.err_to_sorry { return Err(ex); }
                self.log_exception(ex)?;
            }
        }
        Ok((fields, lifted))
    }

    fn expand_struct_field(&mut self, target: Name, field: &Syntax, components: &[Syntax],
                           fields: &mut FxHashMap<Name, Field>, lifted: &mut Vec<Lifted>) -> R<()> {
        let val = field.arg(1).arg(2).arg(2);
        let mut structure = target;
        for (i, component) in components.iter().enumerate() {
            let rest = &components[i+1..];
            let ident = if component.kind() == self.k.field_idx {
                let number = component.arg(0);
                let index = number.atom_val().and_then(|s| s.parse::<usize>().ok());
                if index == Some(0) {
                    return self.with_ref(component, |_| err("invalid field index, index must be greater than 0"));
                }
                let si = self.m.info().structures.at(&structure);
                let Some(&name) = index.and_then(|idx| si.field_names.get(idx - 1)) else {
                    let count = si.field_names.len();
                    return self.with_ref(component, |me| Err(Ex::error(me.message_with_const("invalid field index, structure `", structure, format!("` has only {count} fields")))));
                };
                let mut ident = Syntax::ident(name);
                ident.1 = component.synth_info();
                ident
            } else { component.clone() };
            let Some(name) = ident.ident_name() else { return err("unexpected structure syntax") };
            self.push_info_leaf(super::info_tree::Info::FieldCompletion { stx: ident.clone(), name, lctx: self.m.lctx(), structure });
            if let Some(parent) = self.find_parent_proj_struct(structure, name, &mut FxHashSet::default()) {
                if !rest.is_empty() {
                    structure = parent;
                    continue;
                }
                let flat_fields = self.flat_fields(parent);
                if flat_fields.iter().any(|flat| fields.contains_key(flat)) {
                    return self.with_ref(&ident, |me| {
                        let names = &me.m.st_ref().names;
                        let prefix = format!("field `{}` from structure `", names.display(name));
                        Err(Ex::error(me.message_with_const(prefix, parent, "` has already been specified")))
                    });
                }
                let index = lifted.len();
                lifted.push(Lifted { stx: val.clone(), ident: ident.clone(), parent, local: None });
                for flat in flat_fields {
                    fields.insert(flat, Field { ident: ident.clone(), val: FieldVal::Proj(index) });
                }
            } else {
                if self.find_field(structure, name).is_none() {
                    return self.with_ref(&ident, |me| {
                        let names = &me.m.st_ref().names;
                        let prefix = format!("`{}` is not a field of structure `", names.display(name));
                        Err(Ex::error(me.message_with_const(prefix, structure, "`")))
                    });
                }
                if let Some(prev) = fields.get_mut(&name) {
                    if !rest.is_empty() && let FieldVal::Nested { fields: sub, refs, .. } = &mut prev.val {
                        sub.push(self.nested_field_syntax(field, rest));
                        refs.push(ident);
                    } else {
                        return self.with_ref(&ident, |me| err(format!("field `{}` has already been specified", me.m.st_ref().names.display(name))));
                    }
                } else {
                    let value = if rest.is_empty() { FieldVal::Term(val.clone()) } else {
                        FieldVal::Nested { fields: vec![self.nested_field_syntax(field, rest)], refs: Vec::new(), sources: Vec::new() }
                    };
                    fields.insert(name, Field { ident, val: value });
                }
            }
            break;
        }
        Ok(())
    }

    fn nested_field_syntax(&self, field: &Syntax, path: &[Syntax]) -> Syntax {
        let tail = path[1..].iter().map(|comp| {
            if comp.kind() == self.k.struct_inst_array_ref { return comp.clone(); }
            let mut dot = Syntax::atom(".");
            dot.1 = comp.synth_info();
            Syntax::node(self.k.group, vec![dot, comp.clone()])
        }).collect();
        let lval = Syntax::node(field.arg(0).kind(), vec![path[0].clone(), Syntax::node(self.k.null, tail)]);
        field.set_arg(0, lval)
    }

    fn nested_struct_syntax(&mut self, ident: &Syntax, fields: &[Syntax], sources: &[ExplicitSource], ellipsis: &Syntax) -> Syntax {
        let name = ident.ident_name().expect("a normalized field name");
        let projected = sources.iter().map(|source| {
            let mut proj_name = Syntax::ident(name);
            proj_name.1 = source.stx.synth_info();
            let atom = |text| {
                let mut token = Syntax::atom(text);
                token.1 = source.stx.synth_info();
                token
            };
            let proj = Syntax::node(self.k.proj, vec![source.stx.clone(), atom("."), proj_name]);
            Syntax::node(self.k.explicit, vec![atom("@"), proj])
        }).collect::<Vec<_>>();
        let info = ident.synth_info();
        let comma = Syntax::with_info(Node::Atom(",".into()), info);
        let sources = Syntax::sep(self.k.null, projected, comma.clone());
        let fields = Syntax::sep(self.k.null, fields.iter().cloned(), comma);
        let dots = if ellipsis.arg(0).nargs() == 0 { Vec::new() } else {
            let info = match (ellipsis.head_pos_canonical(), ellipsis.tail_info()) {
                (Some(pos), Some(crate::syntax::Info::Orig { end, .. } | crate::syntax::Info::Synth { end, canonical: true, .. })) =>
                    crate::syntax::Info::Synth { pos, end, canonical: true },
                _ => ellipsis.synth_info(),
            };
            vec![Syntax::with_info(Node::Atom("..".into()), info)]
        };
        self.stx_with_info(info, r#"(Lean.Parser.Term.structInst "{"
            (null (null $sources*) "with") (Lean.Parser.Term.structInstFields (null $fields*))
            (Lean.Parser.Term.optEllipsis (null $dots*)) (null) "}")"#,
            &[("sources", Many(sources.args().to_vec())), ("fields", Many(fields.args().to_vec())), ("dots", Many(dots))])
    }

    fn elab_flat_field(&mut self, top: &Top, name: Name, field: &Field, term: &Syntax, ty: Expr) -> R<Expr> {
        let ty = self.normalize_field_type(ty, top)?;
        let val = self.with_inst_node(TraceNode::Field(name, ty), |me| me.elab_ensuring(term, Some(ty)))?;
        if self.info.enabled && let Some(owner) = self.find_field(top.name, name)
            && let Some(proj) = self.m.info().structures.at(&owner).field(name).map(|f| f.proj_fn)
        {
            let extra = match &field.val { FieldVal::Nested { refs, .. } => refs.as_slice(), _ => &[] };
            for stx in std::iter::once(&field.ident).chain(extra) {
                self.push_info_leaf(super::info_tree::Info::Field { proj, field: name, lctx: self.m.lctx(), val, stx: stx.clone() });
            }
        }
        Ok(val)
    }

    /// The lifted parent `i`'s local, elaborating its term at the parent's type (Lean's `getParentStructType`) the
    /// first time.
    fn lifted_local(&mut self, top: &Top, parent_field: &mut Lifted, bound: &mut Vec<u32>, values: &FxHashMap<Name, Expr>) -> R<Expr> {
        if let Some(x) = parent_field.local {
            return Ok(x);
        }
        let parent = parent_field.parent;
        let (pt, proj) = match self.struct_inst_parent_type(top, parent, values)? {
            Some(result) => result,
            None => {
                let c = self.const_fresh(parent);
                let ty = self.m.infer(c)?;
                let (params, _, _) = self.m.meta_telescope_reducing(ty)?;
                (self.m.st().apps(c, &params), None)
            }
        };
        let stx = parent_field.stx.clone();
        let v = self.elab_ensuring(&stx, Some(pt))?;
        if let Some(proj) = proj {
            let field = parent_field.ident.ident_name().expect("a parent field");
            self.push_info_leaf(super::info_tree::Info::Field { proj, field, lctx: self.m.lctx(), val: v, stx: parent_field.ident.clone() });
        }
        let v = self.m.instantiate_mvars(v);
        let x = if matches!(self.m.st_ref().get(v), E::FVar(_)) {
            v
        } else {
            let last = self.m.st_ref().names.last_str(self.m.st_ref().names.erase_macro_scopes(parent)).map(|s| s.to_string());
            let n = self.macro_scoped(&match last { Some(s) => format!("__{s}"), None => "__psrc".to_string() });
            // `withExistingLocalDecls` adds the implementation-detail parent without a local instance.
            let x = self.m.push_local_raw(n, pt, Some(v), BI::Default);
            let id = self.m.fvar_id(x);
            self.m.set_local_kind(id, crate::meta::LocalKind::ImplDetail);
            bound.push(id);
            x
        };
        parent_field.local = Some(x);
        Ok(x)
    }

    /// Lean's `expandNonAtomicExplicitSources`: a source that is not a local (or is a function) bound first,
    /// `let __src := s; { __src, … with … }`, so that the fields taken from it project a local.
    fn expand_non_atomic_sources(&mut self, stx: &Syntax) -> R<Option<Syntax>> {
        let with = stx.arg(1);
        if with.nargs() == 0 { return Ok(None); }
        let list = with.arg(0);
        if list.is_missing() { return Err(Ex::abort_term()); }
        let sources: Vec<_> = list.args().iter().step_by(2).collect();
        let locals: Vec<_> = sources.iter().map(|s| self.local_source(s)).collect();
        if locals.iter().all(Option::is_some) { return Ok(None); }
        if sources.iter().any(|s| s.is_missing()) { return Err(Ex::abort_term()); }
        let info = stx.synth_info();
        let mut new_sources = Vec::with_capacity(sources.len());
        let mut bindings = Vec::new();
        for (source, local) in sources.into_iter().zip(locals) {
            if let Some(local) = local {
                let ty = self.m.infer(local)?;
                let ty = self.m.whnf(ty)?;
                if !matches!(self.m.st_ref().get(ty), E::Pi(..)) {
                    new_sources.push(source.clone());
                    continue;
                }
            }
            let name = Syntax::with_info(Node::Ident(self.macro_scoped("__src"), Vec::new()), info);
            new_sources.push(name.clone());
            bindings.push((name, source));
        }
        let comma = Syntax::with_info(Node::Atom(", ".into()), info);
        let list = Syntax::sep(self.k.null, new_sources, comma);
        let mut body = stx.set_arg(1, with.set_arg(0, list));
        for (name, source) in bindings.into_iter().rev() {
            body = self.stx_with_info(info, r#"(Lean.Parser.Term.let "let" (Lean.Parser.Term.letConfig (null))
                (Lean.Parser.Term.letDecl (Lean.Parser.Term.letIdDecl (Lean.Parser.Term.letId $x) (null) (null) ":=" $v)) ";" $body)"#,
                &[("x", One(name)), ("v", One(source.clone())), ("body", One(body))]);
        }
        Ok(Some(body))
    }

    /// Lean's `getStructureFieldsFlattened (includeSubobjectFields := false)`: the fields of `s`, those of its
    /// subobject parents in their place.
    pub(super) fn flat_fields(&self, s: Name) -> Vec<Name> {
        let mut fields = Vec::new();
        self.collect_flat_fields(s, &mut fields);
        fields
    }

    fn collect_flat_fields(&self, s: Name, fields: &mut Vec<Name>) {
        let Some(info) = self.m.info().structures.get(&s) else { return };
        let subobjects: smallvec::SmallVec<[(Name, Name); 4]> = info.fields_iter()
            .filter_map(|f| Some((f.name, f.subobject?)))
            .collect();
        if subobjects.is_empty() {
            fields.extend_from_slice(info.field_names);
            return;
        }
        for &name in info.field_names {
            if let Some(&(_, parent)) = subobjects.iter().find(|(field, _)| *field == name) {
                self.collect_flat_fields(parent, fields);
            } else {
                fields.push(name);
            }
        }
    }

    /// `getParentStructType?` reduces parent projections of `self` using the fields already inferred by the
    /// structure instance. A parent can depend on a preceding subobject, as `OrderTop` depends on `LE`.
    fn struct_inst_parent_type(&mut self, top: &Top, parent: Name, fields: &FxHashMap<Name, Expr>) -> R<Option<(Expr, Option<Name>)>> {
        self.parent_struct_type(top.name, parent, top.ty, |me, x, ty| {
            let ty = me.normalize_field_type(ty, top)?;
            let id = me.m.fvar_id(x);
            if !me.m.st().contains_fvar(ty, id) { return Ok(ty); }
            let ty = me.reduce_self_projs(ty, x, top, fields)?;
            let ty = me.normalize_field_type(ty, top)?;
            if me.m.opts().trace_struct_inst && me.m.st().contains_fvar(ty, id) {
                me.inst_trace(&[Part::Text("getParentStructType? `"), Part::Name(parent),
                    Part::Text("`, failed, computed type depends on "), Part::Expr(x), Part::Indent(ty)])?;
            }
            Ok(ty)
        })
    }

    fn reduce_self_projs(&mut self, ty: Expr, x: Expr, top: &Top, fields: &FxHashMap<Name, Expr>) -> R<Expr> {
        let saved = self.m.lctx();
        let r = self.map_struct_expr(ty, &mut |me, e| {
            if !me.m.st_ref().has_fvar(e) { return Ok(StructVisit::Done(e)); }
            let Some(parent) = me.self_subobject(e, x, &top.order) else { return Ok(StructVisit::Continue) };
            let Some(values) = me.flat_fields(parent).iter()
                .map(|f| fields.get(f).copied()).collect::<Option<Vec<_>>>() else {
                return Ok(StructVisit::Done(e));
            };
            let t = me.m.infer(e)?;
            let t = me.m.whnf(t)?;
            let (h, params) = me.m.st_ref().app_args(t);
            let E::Const(_, us) = me.m.st_ref().get(h) else { return Ok(StructVisit::Done(e)) };
            let Some((ctor, np, _)) = me.m.one_ctor_induct(parent) else { return Ok(StructVisit::Done(e)) };
            if params.len() != np as usize { return Ok(StructVisit::Done(e)); }
            let flat = me.flat_constructor(ctor, |c| c.name)?;
            let val = me.structure_aux_value(flat, us)?;
            let mut args = Vec::with_capacity(params.len() + values.len());
            for p in params {
                args.push(me.normalize_field_type(p, top)?);
            }
            args.extend(values);
            Ok(StructVisit::Visit(me.m.st().beta(val, &args)))
        }, &mut |_, e| Ok(e));
        self.m.set_lctx(saved);
        r
    }

    /// The outer parent of a chain of saturated subobject projections rooted at `self`.
    fn self_subobject(&self, mut e: Expr, x: Expr, structs: &[Name]) -> Option<Name> {
        let mut parent = None;
        while e != x {
            let E::App(_, major) = self.m.st_ref().get(e) else { return None };
            let (head, args) = self.m.st_ref().app_args(e);
            let proj = self.m.st_ref().const_name(head)?;
            let info = self.m.info().projections.get(&proj)?;
            if args.len() != info.nparams as usize + 1 { return None; }
            let crate::env::Kind::Ctor { induct, .. } = self.m.find(info.ctor)?.kind else { return None };
            if !structs.contains(&induct) { return None; }
            let sub = self.m.info().structures.get(&induct)?.field_by_proj(proj)?.subobject?;
            parent.get_or_insert(sub);
            e = major;
        }
        parent
    }

    /// Lean's `addParentInstanceFields`: for each parent class in resolution order whose fields are all missing and
    /// one of them still unfilled, the fields of a synthesized instance of it.
    fn parent_instance_fields(&mut self, top: &Top, fields: &FxHashMap<Name, Field>, use_inhabited: bool) -> R<FxHashMap<Name, Expr>> {
        let allowed: FxHashSet<_> = self.flat_fields(top.name).into_iter().filter(|n| !fields.contains_key(n)).collect();
        let mut values = FxHashMap::default();
        if allowed.is_empty() { return Ok(values); }
        let mut parents: std::collections::VecDeque<_> = top.order.iter().copied()
            .filter(|&p| p != top.name && (use_inhabited || self.m.info().classes.contains_key(&p)))
            .map(|p| (p, self.flat_fields(p))).collect();
        let mut remaining = allowed.clone();
        let mut deferred = Vec::new();
        while let Some((parent, names)) = parents.pop_front() {
            if !names.iter().any(|n| remaining.contains(n)) || !names.iter().all(|n| allowed.contains(n)) { continue; }
            let Some((ty, _)) = self.struct_inst_parent_type(top, parent, &values)? else {
                self.inst_trace(&[Part::Text("could not calculate type for parent `"), Part::ConstName(parent), Part::Text("`")])?;
                deferred.push((parent, names));
                continue;
            };
            let instance = match self.synth_struct_parent(parent, ty, use_inhabited) {
                Ok(Some(value)) => value,
                Ok(None) => {
                    self.inst_trace(&[Part::Text("failed to synthesize instance for parent "), Part::Expr(ty)])?;
                    continue;
                }
                Err(ex) if ex.is_stuck() => {
                    self.inst_trace(&[Part::Text("instance synthesis stuck for parent "), Part::Expr(ty)])?;
                    deferred.push((parent, names));
                    continue;
                }
                Err(e) => return Err(e),
            };
            let saved = self.save_elab();
            let new_fields: R<Vec<(Name, Expr)>> = (|| {
                let mut added = Vec::new();
                for &name in &names {
                    let proj = self.mk_projection(instance, name)?;
                    let proj = self.normalize_field_type(proj, top)?;
                    if let Some(&existing) = values.get(&name) {
                        let proj_ty = self.m.infer(proj)?;
                        let existing_ty = self.m.infer(existing)?;
                        let mismatch = if !self.m.is_def_eq(proj_ty, existing_ty)? {
                            Some(vec![MsgData::HasTypeButIsExpected(proj, existing_ty)])
                        } else if !self.m.is_def_eq(proj, existing)? {
                            Some(vec![MsgData::Indent(proj), MsgData::Text("\nis not definitionally equal to overlapping field".into()), MsgData::Indent(existing)])
                        } else { None };
                        if let Some(mut msg) = mismatch {
                            let label = format!("parent field `{}`", self.m.st_ref().names.display(name));
                            msg.insert(0, MsgData::Text(if matches!(msg.first(), Some(MsgData::HasTypeButIsExpected(..))) { label + " " } else { label }));
                            return Err(Ex::error(self.message_from_parts(msg)));
                        }
                        self.inst_trace(&[Part::Text("field `"), Part::Name(name), Part::Text("` from parent `"), Part::Expr(ty),
                            Part::Text("` is definitionally equal to existing inferred field")])?;
                    } else {
                        self.inst_trace(&[Part::Text("added inferred field `"), Part::Name(name), Part::Text("` from parent `"), Part::Expr(ty), Part::Text("`")])?;
                        added.push((name, proj));
                    }
                }
                Ok(added)
            })();
            match new_fields {
                Ok(added) => {
                    values.extend(added);
                    for n in &names { remaining.remove(n); }
                    while let Some(p) = deferred.pop() { parents.push_front(p); }
                }
                Err(ex) => {
                    self.restore_elab(&saved);
                    self.inst_trace(&[Part::Text("failed to use instance for "), Part::Expr(ty), Part::Text("\n"), Part::Exception(&ex)])?;
                }
            }
        }
        Ok(values)
    }

    fn synth_struct_parent(&mut self, parent: Name, ty: Expr, use_inhabited: bool) -> R<Option<Expr>> {
        if self.m.info().classes.contains_key(&parent)
            && let Some(inst) = self.m.synth_instance(ty)?
        {
            return Ok(Some(inst));
        }
        if !use_inhabited { return Ok(None); }
        let u = self.m.get_level(ty)?;
        let inhabited = self.mk_const_app("Inhabited", &[u], &[ty]);
        let Some(inst) = self.m.synth_instance(inhabited)? else { return Ok(None) };
        Ok(Some(self.mk_const_app("Inhabited.default", &[u], &[ty, inst])))
    }

    fn build_struct(
        &mut self,
        top: &Top,
        header: &CtorHeader,
        fields: &FxHashMap<Name, Field>,
        values: &mut FxHashMap<Name, Expr>,
        omitted: &mut Vec<OmittedField>,
        lifted: &mut [Lifted],
    ) -> R<(Expr, Vec<u32>, Vec<u32>)> {
        let mut bound = Vec::new();
        let mut instance_fields = Vec::new();
        let mut ct = header.fields_ty;
        let mut args = Vec::new();
        while let E::Pi(fname, bi, raw, b) = self.m.st_ref().get(ct) {
            let raw = self.m.instantiate_beta_rev(raw, &args);
            let d = self.m.consume_type_annotations(raw);
            if self.m.opts().trace_struct_inst {
                if let Some(&value) = values.get(&fname) {
                    self.inst_trace(&[Part::Text("processing inferred field `"), Part::Name(fname), Part::Text("` : "), Part::Expr(raw),
                        Part::Text("\ninferred value:"), Part::InlineTrailing(value)])?;
                } else if let Some(field) = fields.get(&fname) {
                    self.with_ref(&field.ident, |me| me.inst_trace(&[Part::Text("processing provided field `"), Part::Name(fname), Part::Text("` : "), Part::Expr(d)]))?;
                } else {
                    self.inst_trace(&[Part::Text("processing absent field `"), Part::Name(fname), Part::Text("` : "), Part::Expr(raw)])?;
                }
            }
            let v = if let Some(&value) = values.get(&fname) {
                let ty = self.m.infer(value)?;
                if !self.m.is_def_eq(raw, ty)? {
                    return self.throw_msg(crate::md![
                        "field `", MsgData::Name(fname), "` inferred from a parent class ", MsgData::HasTypeButIsExpected(ty, raw),
                    ]);
                }
                value
            } else if let Some(field) = fields.get(&fname) {
                match &field.val {
                    FieldVal::Term(stx) => self.with_ref(stx, |me| me.elab_flat_field(top, fname, field, stx, d))?,
                    FieldVal::Nested { fields, sources, .. } => {
                        let stx = self.nested_struct_syntax(&field.ident, fields, sources, &top.stx.arg(3));
                        self.with_ref(&field.ident, |me| me.elab_flat_field(top, fname, field, &stx, d))?
                    }
                    FieldVal::Source(src) => {
                        self.with_ref(&field.ident, |me| {
                            let value = me.mk_projection(*src, fname)?;
                            me.ensure_has_type(Some(d), value)
                        })?
                    }
                    FieldVal::Proj(i) => {
                        self.with_ref(&field.ident, |me| {
                            let parent = lifted[*i].parent;
                            let local = me.lifted_local(top, &mut lifted[*i], &mut bound, values)?;
                            let projected = me.project_parent_field(local, parent, fname, d);
                            match projected {
                                Err(ex) if me.err_to_sorry => me.exception_to_sorry(ex, Some(d)),
                                result => result,
                            }
                        })?
                    }
                }
            } else if top.use_defaults && bi == BI::Inst {
                let d = self.normalize_field_type(d, top)?;
                let mv = self.m.new_mvar(d, MKind::Synthetic);
                instance_fields.push(self.mvar_id(mv));
                mv
            } else if top.use_defaults && let Some(tac) = self.auto_param_tactic(raw) {
                // Lean's `processNoField`: an absent auto-param field is its tactic's block.
                let code = self.eval_syntax_constant(tac)?;
                let d = self.normalize_field_type(d, top)?;
                self.auto_param_hole(code, &top.stx, d, super::tactic::TacticKind::FieldAutoParam(fname, top.name))?
            } else {
                let ty = self.normalize_field_type(d, top)?;
                let mv = self.m.new_mvar(ty, MKind::Natural);
                omitted.push(OmittedField { name: fname, value: mv, ty: d, required: bi == BI::Default });
                mv
            };
            if self.m.opts().trace_struct_inst {
                let reference = fields.get(&fname).map_or(&top.stx, |f| match &f.val {
                    FieldVal::Term(stx) => stx, _ => &f.ident,
                });
                self.with_ref(reference, |me| me.inst_trace(&[Part::Text("field "), Part::Name(fname), Part::Text(" := "), Part::Nest(v)]))?;
            }
            values.insert(fname, v);
            args.push(v);
            ct = b;
        }
        let value = self.m.st().beta(header.value, &args);
        Ok((value, bound, instance_fields))
    }

    fn project_parent_field(&mut self, local: Expr, parent: Name, field: Name, expected: Expr) -> R<Expr> {
        let value = self.mk_projection(local, field)?;
        let actual = self.m.infer(value)?;
        if self.m.is_def_eq(actual, expected)? { return Ok(value); }
        self.throw_msg(crate::md![
            "type of field `", MsgData::Name(field), "` from structure `", MsgData::ConstName(parent), "` ",
            MsgData::HasTypeButIsExpected(actual, expected),
        ])
    }

    /// Missing fields come from the first source with the field. Nested fields keep every such
    /// source in order for the recursively elaborated structure instance.
    fn add_source_fields(&self, target: Name, sources: &[ExplicitSource], fields: &mut FxHashMap<Name, Field>) {
        if sources.is_empty() { return; }
        let target_fields: FxHashSet<_> = self.flat_fields(target).into_iter().collect();
        for source in sources {
            for name in self.flat_fields(source.structure) {
                if !target_fields.contains(&name) { continue; }
                match fields.entry(name) {
                    std::collections::hash_map::Entry::Vacant(entry) => {
                        let mut ident = source.stx.clone();
                        ident.1 = source.stx.synth_info();
                        entry.insert(Field { ident, val: FieldVal::Source(source.local) });
                    }
                    std::collections::hash_map::Entry::Occupied(mut entry) => {
                        if let FieldVal::Nested { sources, .. } = &mut entry.get_mut().val {
                            sources.push(source.clone());
                        }
                    }
                }
            }
        }
    }

    /// Lean's `getFnForFieldUsing?` for an ancestor's value or tactic default.
    pub(super) fn field_default_fn(&mut self, s: Name, f: Name, suffix: &str) -> Option<Name> {
        let proj = self.m.info().structures.get(&s).and_then(|si| si.field(f)).map(|fi| fi.proj_fn);
        let base = match proj {
            Some(p) => p,
            None => self.m.st().names.append_scoped(s, f),
        };
        let name = self.m.st_ref().names.find_str_scoped(base, suffix)?;
        self.structure_aux_info(name).map(|c| c.name)
    }

    /// Instantiate the structure parameters, then bind fields by name until the default's body.
    /// Structure declarations infer the universe arguments. An instance already has its constructor's levels.
    pub(super) fn instantiate_default_fn(&mut self, dfn: Name, levels: Option<&[Level]>, params: &[Expr], field: impl Fn(Name) -> Option<Expr>) -> R<Option<FieldDefault>> {
        let c = match levels {
            Some(us) => self.m.st().cnst(dfn, us),
            None => self.const_fresh(dfn),
        };
        let E::Const(_, us) = self.m.st_ref().get(c) else { unreachable!() };
        let mut value = self.structure_aux_value(dfn, us)?;
        for &param in params {
            let E::Lam(_, _, domain, body) = self.m.st_ref().get(value) else { return Ok(None) };
            if levels.is_none() {
                let ty = self.m.infer(param)?;
                if !self.m.is_def_eq(ty, domain)? { return Ok(None); }
            }
            value = self.m.st().instantiate1(body, param);
        }
        let mut dependencies = Vec::new();
        while let E::Lam(name, _, domain, body) = self.m.st_ref().get(value) {
            let Some(arg) = field(name) else { return Ok(None) };
            let ty = self.m.infer(arg)?;
            if !self.m.is_def_eq(ty, domain)? { return Ok(None); }
            dependencies.push(name);
            value = self.m.st().instantiate1(body, arg);
        }
        let (head, args) = self.m.st_ref().app_args(value);
        if args.len() == 2 && self.m.st_ref().const_name(head) == Some(self.m.k().id) {
            value = args[1];
        }
        Ok(Some(FieldDefault { value, dependencies }))
    }

    fn field_mvar(&mut self, value: Expr) -> Option<u32> {
        let value = self.m.instantiate_mvars(value);
        match self.m.st_ref().get(value) {
            E::MVar(id) => Some(id),
            _ => None,
        }
    }

    /// Structure defaults are tried in rounds. A dependency leaves the pending set only after its
    /// assignment succeeded or it was already inferred. Failed assignments are retried after progress.
    fn resolve_defaults(&mut self, top: &Top, header: &CtorHeader, values: &FxHashMap<Name, Expr>, omitted: Vec<OmittedField>, use_inhabited: bool, ellipsis: bool) -> R<()> {
        if omitted.is_empty() { return Ok(()); }
        let traced = self.m.opts().trace_struct_inst || self.m.opts().trace_profiler;
        let fields = if traced { omitted.iter().map(|f| (f.name, f.required)).collect() } else { Vec::new() };
        self.with_inst_node(TraceNode::Defaults(fields), |me| me.synth_default_fields(top, header, values, omitted, use_inhabited, ellipsis))
    }

    fn synth_default_fields(&mut self, top: &Top, header: &CtorHeader, values: &FxHashMap<Name, Expr>, omitted: Vec<OmittedField>, use_inhabited: bool, ellipsis: bool) -> R<()> {
        self.synthesize_with_defaults()?;
        self.inst_trace(&[Part::Text("field values before default value synth:"), Part::Values(values)])?;
        let mut pending = Vec::new();
        for field in omitted {
            if !field.required && self.field_mvar(field.value).is_none() { continue; }
            let mut default = None;
            if top.use_defaults && let Some(dfn) = self.field_default_fn(top.name, field.name, "_default")
                .or_else(|| self.field_default_fn(top.name, field.name, "_inherited_default"))
            {
                default = self.instantiate_default_fn(dfn, Some(&header.levels), &header.params, |n| values.get(&n).copied())?;
                if default.is_none() {
                    let names = &self.m.st_ref().names;
                    let prefix = format!("default value for field `{}` of structure `", names.display(field.name));
                    let msg = self.message_with_const(prefix, top.name, "` could not be instantiated, ignoring");
                    self.log_at(&top.stx, super::log::Severity::Error, msg)?;
                }
            }
            if default.is_none() && use_inhabited {
                let saved = self.m.save();
                match self.mk_default(field.ty) {
                    Ok(value) => default = Some(FieldDefault { value, dependencies: Vec::new() }),
                    Err(_) => self.m.restore(saved),
                }
            }
            if let Some(d) = &default {
                self.inst_trace(&[Part::Text("default value for `"), Part::Name(field.name), Part::Text("`:"), Part::Default(d.value, &d.dependencies)])?;
            } else {
                self.inst_trace(&[Part::Text("no default value for `"), Part::Name(field.name), Part::Text("`")])?;
            }
            pending.push(PendingField { field, default });
        }
        let mut unresolved: FxHashSet<_> = pending.iter().map(|p| p.field.name).collect();
        while !unresolved.is_empty() {
            let mut solved = Vec::new();
            let mut errors = Vec::new();
            for p in &mut pending {
                let Some(default) = &p.default else { continue };
                if default.dependencies.iter().any(|n| unresolved.contains(n)) { continue; }
                let field = &p.field;
                if let Some(id) = self.field_mvar(field.value) {
                    let ty = self.m.infer(default.value)?;
                    if !self.m.is_def_eq(field.ty, ty)? {
                        errors.push(MsgData::Text(format!("\n\ndefault value for field `{}` ", self.m.st_ref().names.display(field.name))));
                        errors.push(MsgData::HasTypeButIsExpected(ty, field.ty));
                        continue;
                    }
                    if !self.m.checked_assign(id, default.value)? {
                        errors.push(MsgData::Text(format!("\n\nOccurs check failed: Field `{}` of type", self.m.st_ref().names.display(field.name))));
                        errors.push(MsgData::Indent(field.ty));
                        errors.push(MsgData::Text("\ncannot be assigned the default value".into()));
                        errors.push(MsgData::Indent(default.value));
                        continue;
                    }
                } else if field.required {
                    p.default = None;
                }
                solved.push(field.name);
            }
            if solved.is_empty() {
                if ellipsis {
                    for p in &pending {
                        if let Some(id) = self.field_mvar(p.field.value) {
                            let mv = self.m.st().mvar(id);
                            self.register_custom_error_if_mvar(mv, &top.stx, |el| {
                                format!("Cannot synthesize placeholder for field `{}`", el.m.st_ref().names.display(p.field.name)).into()
                            });
                        }
                    }
                    return Ok(());
                }
                return self.missing_struct_fields(&top.stx, &pending, errors);
            }
            for n in solved { unresolved.remove(&n); }
            pending.retain(|p| p.default.is_none() || unresolved.contains(&p.field.name));
        }
        Ok(())
    }

    fn missing_struct_fields(&mut self, stx: &Syntax, pending: &[PendingField], mut reasons: Vec<MsgData>) -> R<()> {
        let all_have_defaults = pending.iter().all(|p| p.default.is_some());
        let mut missing = Vec::new();
        for p in pending {
            let field = &p.field;
            let name = self.m.st_ref().names.display(field.name);
            let value = self.m.instantiate_mvars(field.value);
            let inferred = !matches!(self.m.st_ref().get(value), E::MVar(_));
            if inferred {
                reasons.push(MsgData::Text(format!("\n\nField `{name}` must be explicitly provided; its synthesized value is")));
                reasons.push(MsgData::Indent(value));
            }
            if p.default.is_none() || all_have_defaults {
                missing.push((name, inferred.then_some(value)));
            }
        }
        let names: Vec<_> = missing.iter().map(|(name, _)| format!("`{name}`")).collect();
        let header = format!("Fields missing: {}", names.join(", "));
        reasons.insert(0, MsgData::Text(header));
        let message = self.message_from_parts(reasons);
        let message = self.missing_fields_hint(message, stx, &missing)?;
        if !self.err_to_sorry { return Err(Ex::error(message)); }
        for p in pending {
            if let Some(id) = self.field_mvar(p.field.value) {
                let ty = self.m.mdecl(id).ty;
                let sorry = self.with_ref(stx, |me| me.mk_labeled_sorry(ty, true, true))?;
                self.m.assign(id, sorry);
            }
        }
        self.log_at(stx, super::log::Severity::Error, message)
    }
}

impl<C: Core> Elab<C> {
    /// Lean's builtin macros of `structInst`, the latest first: `expandStructInstFields` (each field that is an
    /// abbreviation or has binders, a type, equations or `private` written `x := v`), else
    /// `expandStructInstExpectedType` (`{ … : T }` as `({ … } : T)`); `None` when neither applies.
    pub(in crate::elab) fn struct_inst_macro(&mut self, stx: &Syntax) -> R<Option<Syntax>> {
        let scope = self.fresh_macro_scope();
        if let Some(expanded) = self.with_macro_scope(scope, |me| me.expand_struct_inst_fields(stx))? {
            return Ok(Some(expanded));
        }

        // Each builtin macro attempt has its own scope, even when it declines.
        let scope = self.fresh_macro_scope();
        let ascr = stx.arg(4);
        if ascr.nargs() == 0 {
            return Ok(None);
        }
        let inner = stx.set_arg(4, Syntax::node(self.k.null, vec![]));
        let expanded = self.with_macro_scope(scope, |me| me.stx_with_info(stx.synth_info(),
            r#"(Lean.Parser.Term.typeAscription (Lean.Parser.Term.hygienicLParen "(" (hygieneInfo `[anonymous])) $e ":" (null $t) ")")"#,
            &[("e", One(inner)), ("t", One(ascr.arg(1)))],
        ));
        Ok(Some(expanded))
    }

    fn expand_struct_inst_fields(&mut self, stx: &Syntax) -> R<Option<Syntax>> {
        let fields_stx = stx.arg(2);
        let list = fields_stx.arg(0);
        let mut changed = false;
        let mut args = Vec::new();
        for f in list.args().iter().step_by(2) {
            let rest = f.arg(1);
            let expanded = rest.nargs() > 0
                && rest.arg(0).nargs() == 0
                && rest.arg(1).nargs() == 0
                && rest.arg(2).kind() == self.k.struct_inst_field_def
                && rest.arg(2).arg(1).nargs() == 0;
            if expanded {
                args.push(f.clone());
                continue;
            }
            let val = if rest.nargs() == 0 {
                // An abbreviation `{ x }`.
                let id = f.arg(0).arg(0);
                if !id.is_ident() || f.arg(0).arg(1).nargs() > 0 {
                    return self.with_ref(&f.arg(0), |_| err("unsupported structure instance field abbreviation, expecting identifier"));
                }
                id
            } else {
                let Some(val) = self.expand_struct_inst_field(f, &rest) else { return Ok(None) };
                val
            };
            let field = self.stx_with_info(f.synth_info(), r#"(Lean.Parser.Term.structInstField $lval
                (null (null) (null) (Lean.Parser.Term.structInstFieldDef ":=" (null) $v)))"#,
                &[("lval", One(f.arg(0))), ("v", One(val))]);
            args.push(field);
            changed = true;
        }
        if changed {
            let mut comma = Syntax::atom(", ");
            comma.1 = stx.synth_info();
            let list = Syntax::sep(self.k.null, args, comma);
            return Ok(Some(stx.set_arg(2, fields_stx.set_arg(0, list))));
        }
        Ok(None)
    }

    /// Lean's `expandStructInstField`: ascribe the body, apply its visibility, then add the field binders.
    fn expand_struct_inst_field(&mut self, field: &Syntax, rest: &Syntax) -> Option<Syntax> {
        let decl = rest.arg(2);
        let (private, mut val) = if decl.kind() == self.k.struct_inst_field_def {
            (decl.arg(1).nargs() > 0, decl.arg(2))
        } else if decl.kind() == self.k.struct_inst_field_eqns {
            (decl.arg(0).nargs() > 0, self.expand_match_alts_into_match(field, &decl.arg(1), false))
        } else {
            return None;
        };
        let info = field.synth_info();
        let ty = rest.arg(1);
        if ty.nargs() > 0 {
            val = self.stx_with_info(info, r#"(Lean.Parser.Term.typeAscription
                (Lean.Parser.Term.hygienicLParen "(" (hygieneInfo `[anonymous])) $v ":" (null $t) ")")"#,
                &[("v", One(val)), ("t", One(ty.arg(0).arg(1)))]);
        }
        if private {
            val = self.stx_with_info(info, r#"(Lean.Parser.Term.privateDecl "private_decl%" $v)"#, &[("v", One(val))]);
        }
        let binders = rest.arg(0);
        if binders.nargs() > 0 {
            val = self.stx_with_info(info, r#"(Lean.Parser.Term.fun "fun" (Lean.Parser.Term.basicFun (null $bs*) (null) "=>" $v))"#,
                &[("bs", Many(binders.args().to_vec())), ("v", One(val))]);
        }
        Some(val)
    }
}

impl<C: Core> Elab<C> {
    /// Lean's `etaStructReduce` (`finalize`'s constructor compaction): every `S.mk params x.1 … x.n` in `e`, `n > 0`
    /// and `S` among `structs`, replaced by `x`, inside out (`Meta.transform`'s `post`).
    pub(super) fn eta_struct_reduce(&mut self, e: Expr, structs: &[Name]) -> R<Expr> {
        let e = self.m.instantiate_mvars(e);
        let saved = self.m.lctx();
        let r = self.map_struct_expr(e, &mut |_, _| Ok(StructVisit::Continue), &mut |me, v| Ok(me.eta_struct(v, structs)?.unwrap_or(v)));
        self.m.set_lctx(saved);
        r
    }

    /// Traverse shared subexpressions once, opening binders in their lexical local context.
    fn map_struct_expr(&mut self, e: Expr, pre: &mut impl FnMut(&mut Self, Expr) -> R<StructVisit>,
        post_app: &mut impl FnMut(&mut Self, Expr) -> R<Expr>) -> R<Expr> {
        self.map_struct_expr_go(e, pre, post_app, &mut FxHashMap::default())
    }

    fn map_struct_expr_go(&mut self, e: Expr, pre: &mut impl FnMut(&mut Self, Expr) -> R<StructVisit>,
        post_app: &mut impl FnMut(&mut Self, Expr) -> R<Expr>, cache: &mut FxHashMap<Expr, Expr>) -> R<Expr> {
        if let Some(&result) = cache.get(&e) { return Ok(result); }
        let result = match pre(self, e)? {
            StructVisit::Done(result) => result,
            StructVisit::Visit(replacement) => self.map_struct_expr_go(replacement, pre, post_app, cache)?,
            StructVisit::Continue => match self.m.st_ref().get(e) {
                E::App(..) => {
                    let (f, args) = self.m.st_ref().app_args(e);
                    let mut f = self.map_struct_expr_go(f, pre, post_app, cache)?;
                    for a in args {
                        let a = self.map_struct_expr_go(a, pre, post_app, cache)?;
                        f = self.m.st().app(f, a);
                    }
                    post_app(self, f)?
                }
                E::Lam(x, bi, d, b) | E::Pi(x, bi, d, b) => {
                    let pi = matches!(self.m.st_ref().get(e), E::Pi(..));
                    let d = self.map_struct_expr_go(d, pre, post_app, cache)?;
                    let saved = self.m.lctx();
                    let xv = self.m.push_local(x, d, None, bi, false);
                    let b = self.m.st().instantiate1(b, xv);
                    let result = self.map_struct_expr_go(b, pre, post_app, cache).and_then(|b| {
                        if pi { self.m.mk_forall(&[xv], b) } else { self.m.mk_lambda(&[xv], b) }
                    });
                    self.m.set_lctx(saved);
                    result?
                }
                E::Let(x, t, v, b, nd) => {
                    let t = self.map_struct_expr_go(t, pre, post_app, cache)?;
                    let v = self.map_struct_expr_go(v, pre, post_app, cache)?;
                    let saved = self.m.lctx();
                    let xv = self.m.push_local(x, t, Some(v), BI::Default, nd);
                    let b = self.m.st().instantiate1(b, xv);
                    let body = self.map_struct_expr_go(b, pre, post_app, cache);
                    self.m.set_lctx(saved);
                    let id = self.m.fvar_id(xv);
                    let b = self.m.st().abstract_fvars(body?, &[id]);
                    self.m.st().mk(E::Let(x, t, v, b, nd))
                }
                E::MData(kv, b) => {
                    let b = self.map_struct_expr_go(b, pre, post_app, cache)?;
                    self.m.st().mdata(kv, b)
                }
                E::Proj(s, i, b) => {
                    let b = self.map_struct_expr_go(b, pre, post_app, cache)?;
                    self.m.st().mk(E::Proj(s, i, b))
                }
                _ => e,
            },
        };
        cache.insert(e, result);
        Ok(result)
    }

    /// Lean's `etaStruct?`: `x` for `S.mk params x.1 … x.n`, `n > 0` and `S` among `structs`, each `x.i` a native
    /// projection or a projection function application with the same parameters.
    fn eta_struct(&mut self, e: Expr, structs: &[Name]) -> R<Option<Expr>> {
        let (f, args) = self.m.st_ref().app_args(e);
        let E::Const(ctor, _) = self.m.st_ref().get(f) else { return Ok(None) };
        let Some(crate::env::Kind::Ctor { induct, nparams, nfields, .. }) = self.m.find(ctor).map(|k| k.kind.clone()) else { return Ok(None) };
        let (np, nf) = (nparams as usize, nfields as usize);
        if !structs.contains(&induct) || nf == 0 || args.len() != np + nf {
            return Ok(None);
        }
        let params = &args[..np];
        let Some(x) = self.projected_expr(ctor, induct, params, 0, args[np], None)? else { return Ok(None) };
        for i in 1..nf {
            if self.projected_expr(ctor, induct, params, i, args[np + i], Some(x))?.is_none() {
                return Ok(None);
            }
        }
        Ok(Some(x))
    }

    /// `etaStruct?`'s `getProjectedExpr`: the object `e` projects as field `idx` of `ctor` with parameters `params`
    /// (and `x`, when given).
    fn projected_expr(&mut self, ctor: Name, induct: Name, params: &[Expr], idx: usize, e: Expr, x: Option<Expr>) -> R<Option<Expr>> {
        if let E::Proj(s, i, y) = self.m.st_ref().get(e) {
            if i.small().map(|i| i as usize) == Some(idx) && s == induct && x.is_none_or(|x| self.alpha_eq(x, y)) {
                let t = self.m.infer(e)?;
                let t = self.m.whnf(t)?;
                let ps = self.m.st_ref().app_args(t).1;
                if self.same_params(params, &ps) {
                    return Ok(Some(y));
                }
            }
            return Ok(None);
        }
        let (h, args) = self.m.st_ref().app_args(e);
        if let E::Const(fname, _) = self.m.st_ref().get(h)
            && let Some(pi) = self.m.info().projections.get(&fname)
            && pi.ctor == ctor
            && pi.i as usize == idx
            && args.len() == pi.nparams as usize + 1
        {
            let y = *args.last().unwrap();
            if x.is_none_or(|x| self.alpha_eq(x, y)) && self.same_params(params, &args[..args.len() - 1]) {
                return Ok(Some(y));
            }
        }
        Ok(None)
    }

    /// `etaStruct?`'s `sameParams`: pairwise definitionally equal, at a new metavariable context depth.
    fn same_params(&mut self, a: &[Expr], b: &[Expr]) -> bool {
        a.len() == b.len() && self.m.new_depth(|m| a.iter().zip(b).all(|(&p, &q)| m.is_def_eq(p, q).unwrap_or(false)))
    }
}
