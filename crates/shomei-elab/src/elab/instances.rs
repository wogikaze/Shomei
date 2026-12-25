//! Lean's `instance` command and `instance` attribute in a file build: the name `mkInstanceName` gives a nameless
//! instance, the `instance_reducible` default of `elabMutualDef`, and `addInstance`'s entry (its discrimination tree
//! keys, priority and synthesis order) as the elaboration-data record stock writes (`TermElab.lean meta`), which
//! importers' instance search reads.
use super::Elab;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{R, err};
use crate::name::{Name, Part};
use crate::record::InstancePriority;
use crate::syntax::Syntax;
use rustc_hash::{FxHashMap, FxHashSet};

/// An attribute's kind (Lean's `AttributeKind`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum AttrKind {
    Global,
    Local,
    Scoped,
}

impl AttrKind {
    pub(super) fn require_global(self, attr: &str) -> R<()> {
        let scope = match self {
            Self::Global => return Ok(()),
            Self::Local => "local",
            Self::Scoped => "scoped",
        };
        err(format!("Invalid attribute scope: Attribute `[{attr}]` must be global, not `{scope}`"))
    }

    /// The kind `Term.attrKind` syntax gives.
    pub(super) fn of(stx: &Syntax) -> AttrKind {
        if stx.has_atom("local") {
            AttrKind::Local
        } else if stx.has_atom("scoped") {
            AttrKind::Scoped
        } else {
            AttrKind::Global
        }
    }
}

pub(super) enum InstanceDiagnostic {
    NonClass(Name, Expr),
    Impossible(Vec<u32>, Vec<Expr>),
    Stuck(Name, Expr, Vec<Expr>),
    OutParams(Expr),
    SynthOrder(Name, Vec<u32>, Vec<Expr>),
}

impl InstanceDiagnostic {
    pub(super) fn roots(&self) -> Vec<Expr> {
        match self {
            Self::NonClass(_, target) | Self::OutParams(target) => vec![*target],
            Self::Impossible(_, args) | Self::SynthOrder(_, _, args) => args.clone(),
            Self::Stuck(_, ty, args) => std::iter::once(*ty).chain(args.iter().copied()).collect(),
        }
    }
}

/// The winnowed expressions already printed and the constants contributing to the name.
/// Winnowing interns terms with canonical binders, so one expression index suffices as a key.
#[derive(Default)]
struct NameState {
    seen: FxHashSet<Expr>,
    consts: Vec<Name>,
}

/// Lean's `String.capitalize` and `decapitalize`: the first character's ASCII case changed.
pub(super) fn recase(s: &str, upper: bool) -> String {
    let mut cs = s.chars();
    match cs.next() {
        Some(c) => (if upper { c.to_ascii_uppercase() } else { c.to_ascii_lowercase() }).to_string() + cs.as_str(),
        None => String::new(),
    }
}

impl NameState {
    fn visit(&mut self, store: &crate::env::Store, e: Expr, omit_top_forall: bool, out: &mut String) {
        if !self.seen.insert(e) {
            return;
        }
        match store.get(e) {
            E::Const(n, _) => {
                self.consts.push(n);
                if let Some(part) = store.names.last_str(store.names.erase_macro_scopes(n)) {
                    out.push_str(&recase(part, true));
                }
            }
            E::App(f, x) => {
                self.visit(store, f, false, out);
                self.visit(store, x, false, out);
            }
            E::Pi(_, _, ty, body) => {
                let at = out.len();
                out.push_str("Forall");
                self.visit(store, ty, false, out);
                let omit = omit_top_forall && out.len() == at + "Forall".len();
                if omit {
                    out.truncate(at);
                }
                self.visit(store, body, omit, out);
            }
            E::Sort(l) => out.push_str(match store.lv.get(l) {
                crate::level::LNode::Zero => "Prop",
                crate::level::LNode::Succ(_) => "Type",
                _ => "Sort",
            }),
            _ => {}
        }
    }
    /// `mkBaseNameAux`: the top-level foralls named with `Of`, after the body.
    fn base(&mut self, store: &crate::env::Store, mut e: Expr) -> String {
        let mut binders = Vec::new();
        while let E::Pi(_, _, ty, body) = store.get(e) {
            binders.push(ty);
            e = body;
        }
        let mut out = String::new();
        self.visit(store, e, false, &mut out);
        let mut suffixes = Vec::new();
        for ty in binders.into_iter().rev() {
            let mut suffix = String::new();
            self.visit(store, ty, true, &mut suffix);
            if !suffix.is_empty() {
                suffixes.push(suffix);
            }
        }
        for suffix in suffixes.into_iter().rev() {
            out.push_str("Of");
            out.push_str(&suffix);
        }
        out
    }
}

/// Lean's `Expr.etaExpandedStrict?`: `f` when `e` is `fun x₁ … xₙ => f x₁ … xₙ` with `n ≥ 1` and `f` not mentioning
/// the `xᵢ`.
pub(super) fn eta_expanded_strict(st: &crate::env::Store, e: Expr) -> Option<Expr> {
    let mut n = 0;
    let mut b = e;
    while let E::Lam(_, _, _, body) = st.get(b) {
        b = body;
        n += 1;
    }
    if n == 0 {
        return None;
    }
    for i in 0..n {
        match st.get(b) {
            E::App(f, a) if st.get(a) == E::BVar(i) => b = f,
            _ => return None,
        }
    }
    (st.ex.lbr(b) == 0).then_some(b)
}

impl<C: Core> Elab<C> {
    /// Build the instance view before elaborating its header: resolve its attribute priority
    /// in the enclosing scope and give anonymous declarations their hygienic name.
    pub(super) fn instance_decl(&mut self, c: &Syntax) -> R<Syntax> {
        let d = c.arg(1);
        if d.kind() != self.k.instance { return Ok(c.clone()); }
        // `mkDefViewOfInstance`'s `toAttributeKind` uses the declaration's current namespace.
        if AttrKind::of(&d.arg(0)) == AttrKind::Scoped && self.scope.ns.is_anon() {
            return self.with_ref(c, |_| err("Scoped attributes must be used inside namespaces"));
        }
        // `mkDefViewOfInstance`'s `expandOptNamedPrio`, under `elabMutualDef`'s `withExporting (isExporting :=
        // modifiers.visibility.isInferredPublic env)`: a `public instance`'s priority macros are exported uses.
        let priority = if d.arg(2).nargs() > 0 {
            let prio = d.arg(2).arg(0).arg(3);
            let exporting = !self.decl_private(&c.arg(0));
            self.with_exporting(exporting, |me| me.priority::<num_bigint::BigUint>(&prio))?
        } else {
            1000u32.into()
        };
        let numeral = Syntax::node(self.k.num, vec![Syntax::atom(&priority.to_string())]);
        let param = Syntax::node(self.k.null, vec![numeral]);
        let kind = self.m.n("Lean.Parser.Attr.instance");
        let attr = Syntax::node(kind, vec![Syntax::atom("instance"), param]);
        let attr = Syntax::node(self.k.attr_instance, vec![d.arg(0), attr]);
        let mods = c.arg(0);
        let mut attrs: Vec<_> = mods.arg(1).arg(0).arg(1).args().iter().step_by(2).cloned().collect();
        attrs.push(attr);
        let c = c.set_arg(0, mods.set_arg(1, self.attributes(attrs)));
        let declared = d.arg(3);
        let tracing = self.m.opts().trace_instance_name;
        if declared.nargs() > 0 && !tracing { return Ok(c.clone()); }
        let sig = d.arg(4);
        // The previous declaration's name is hidden until the next one sets its own.
        self.m.set_hidden(&[]);
        // `elabMutualDef` makes the view exporting when the declaration is inferred public.
        let exporting = !self.decl_private(&mods);
        let name = self.without_modifying_quot(|me| me.mk_instance_name(sig.arg(0).args(), &sig.arg(1).arg(1), exporting))?;
        if tracing {
            let full = self.m.st().names.append(self.scope.ns, name);
            let input = Syntax::node(self.k.null, vec![d.arg(1), Syntax::ident(full), declared.clone()]);
            self.lean_builtin_command("Leap.traceInstanceName", "instance name", false, &input.to_stx())?;
        }
        if declared.nargs() > 0 { return Ok(c.clone()); }
        let (null, decl_id) = (self.k.null, self.m.n("Lean.Parser.Command.declId"));
        let mut ident = Syntax::ident(name);
        if let crate::syntax::Info::Synth { pos, end, .. } = d.arg(1).synth_info() {
            ident.1 = crate::syntax::Info::Synth { pos, end, canonical: true };
        }
        let id = Syntax::node(null, vec![Syntax::node(decl_id, vec![ident, Syntax::node(null, Vec::new())])]);
        Ok(c.set_arg(1, d.set_arg(3, id)))
    }

    /// Lean's `expandWhereStructInst`: the body `where f₁ := v₁; …` of a declaration as the structure instance
    /// `{ f₁ := v₁, … }`, with trailing helper declarations expanded as `let rec`.
    pub(super) fn expand_where_struct_inst(&mut self, val: &Syntax) -> R<Syntax> {
        use crate::syntax::Info;

        let null = self.k.null;
        let fields = val.arg(1);
        let source_fields = fields.arg(0);
        let info = val.synth_info();
        let comma = Syntax::with_info(crate::syntax::Node::Atom(",".into()), info);
        let entries = Syntax::sep(null, source_fields.args().iter().step_by(2).cloned(), comma);
        let mut body = self.stx_with_info(info, r#"(Lean.Parser.Term.structInst "{" (null)
            (Lean.Parser.Term.structInstFields (null $fields*)) (Lean.Parser.Term.optEllipsis (null)) (null) "}")"#,
            &[("fields", super::stx_tmpl::Bind::Many(entries.args().to_vec()))]);
        let keyword = val.arg(0);
        body.1 = match (keyword.head_pos(), fields.tail_info().or_else(|| keyword.tail_info())) {
            (Some(pos), Some(Info::Orig { trail: end, .. })) => Info::Synth { pos, end, canonical: true },
            _ => Info::None,
        };
        Ok(if val.arg(2).nargs() > 0 {
            self.expand_where_decls(&val.arg(2).arg(0), body)
        } else {
            body
        })
    }

    /// Lean's `mkInstanceName`: the binders and type elaborated on their own (with the section variables, as
    /// `runTermElabM` has them; `exporting` as the declaration's view is made), named by `mkBaseNameWithSuffix "inst"`, and made unused in the current namespace
    /// (`mkUnusedBaseName`). The elaboration leaves nothing behind (`set savedState`), auxiliary declarations
    /// included.
    fn mk_instance_name(&mut self, binders: &[Syntax], ty: &Syntax, exporting: bool) -> R<Name> {
        self.with_scopes_restored(|me| me.mk_instance_name_saved(binders, ty, exporting))
    }

    fn mk_instance_name_saved(&mut self, binders: &[Syntax], ty: &Syntax, exporting: bool) -> R<Name> {
        // `runTermElabM`: a fresh elaboration, nothing of the command before it cached (its own names were hidden).
        self.reset();
        self.scope.sync(&mut self.m);
        let saved = self.save_elab();
        let info = std::mem::take(&mut self.info);
        self.info.enabled = info.enabled;
        let aux_gen = (self.aux_name_base, self.aux_name_idx, self.command_aux_name_idx, std::mem::take(&mut self.aux_name_parents));
        // `runTermElabM` names auxiliary declarations, a matcher of the type say, on the command's generator (prefix
        // `_private.M.0`): under exporting, a type that needs a new one fails and the name is the fresh `inst`.
        self.aux_name_base = self.mk_private_name(Name::ANON);
        self.aux_name_idx = self.command_aux_name_idx;
        let exporting = self.replace_exporting(exporting);
        let saved_errors = std::mem::take(&mut self.errors);
        let lctx = self.m.lctx();
        let univs = std::mem::replace(&mut self.level_names, self.scope.univs.clone());
        let vars = self.scope.vars.clone();
        // `runTermElabM`'s `sectionFVars`: the variables' unique names stand for these locals.
        let section_fvars = std::mem::take(&mut self.section_fvars);
        let name: R<Name> = (|| {
            // Auto-implicit binder types may depend on the section variables in scope at the restart.
            let (locals, autos) = self.elab_section_vars(&vars, vars.len())?;
            let locals = self.add_auto_bound_inferring_names(autos, locals, &mut [])?;
            let declared = &locals[locals.len() - vars.len()..];
            self.section_fvars.extend(vars.iter().map(|v| v.uid).zip(declared.iter().copied()));
            let (name, _) = self.with_auto_bound(|me| me.elab_binders_then(binders, |me, xs| {
                me.without_err_to_sorry(|me| {
                    let t = me.elab_type(ty)?;
                    let t = me.m.instantiate_mvars(t);
                    let t = me.m.mk_forall(&xs, t)?;
                    me.base_name_with_suffix("inst", t)
                })
            }))?;
            Ok(name)
        })();
        let name = match name {
            Ok(n) => n,
            Err(_) => {
                let inst = self.m.n("inst");
                let k = self.fresh_macro_scope();
                self.add_scope(inst, k)
            }
        };
        self.set_exporting(exporting);
        let result = self.unused_base_name(name);
        self.restore_elab(&saved);
        self.m.set_lctx(lctx);
        self.level_names = univs;
        self.section_fvars = section_fvars;
        self.info = info;
        self.errors = saved_errors;
        (self.aux_name_base, self.aux_name_idx, self.command_aux_name_idx, self.aux_name_parents) = aux_gen;
        result
    }

    /// `mkUnusedBaseName`: `name`, or `name_i` for the first `i` from 1 on, whichever the current namespace does not
    /// have yet, in its private or its public form (`Macro.hasDecl`).
    pub(super) fn unused_base_name(&mut self, name: Name) -> R<Name> {
        let ns = self.scope.ns;
        let taken = |me: &mut Self, n: Name| {
            let full = me.m.st().names.append_scoped(ns, n);
            let private = me.mk_private_name(full);
            let public = me.private_to_user(full);
            let exporting = me.replace_exporting(false);
            let used = me.m.find(private).is_some() || me.m.find(public).is_some();
            me.set_exporting(exporting);
            used
        };
        if !taken(self, name) {
            return Ok(name);
        }
        for i in 1.. {
            let n = self.m.st().names.append_after(name, &format!("_{i}"));
            if !taken(self, n) {
                return Ok(n);
            }
        }
        unreachable!()
    }

    /// `mkBaseNameWithSuffix pre type`: the winnowed type named, with the project's module suffix when the name
    /// mentions nothing of the current module or project.
    pub(super) fn base_name_with_suffix(&mut self, pre: &str, ty: Expr) -> R<Name> {
        let original_type = ty;
        let ty = self.m.instantiate_mvars(ty);
        let mut st = NameState::default();
        // `visitNamespace`: each prefix of the namespace that is a constant counts as seen.
        let mut ns = self.scope.ns;
        while !ns.is_anon() {
            if matches!(self.m.st_ref().names.part(ns), Part::Str(_)) && self.m.find(ns).is_some() {
                st.seen.insert(self.m.st().cnst(ns, &[]));
                st.consts.push(ns);
            }
            ns = self.m.st_ref().names.prefix(ns);
        }
        let mut cache = rustc_hash::FxHashMap::default();
        let w = self.winnow(ty, &mut cache)?;
        let body = st.base(self.m.st_ref(), w);
        let name = format!("{pre}{body}");
        let project = self.m.st_ref().names.root(self.module);
        let project_local = st.consts.iter().any(|&c| self.m.module_of(c).is_none_or(|m| self.m.st_ref().names.root(m) == project));
        let name = if project_local {
            name
        } else {
            let mut suffix = String::new();
            let names = &self.m.st_ref().names;
            for p in names.parts(project) {
                if let Part::Str(s) = p {
                    suffix.push('_');
                    suffix.push_str(&recase(names.sym_str(s), false));
                }
            }
            name + &suffix
        };
        let name = self.m.st().names.str(Name::ANON, &name);
        Ok(if self.has_hygienic_const(original_type) {
            let scope = self.fresh_macro_scope();
            self.add_scope(name, scope)
        } else {
            name
        })
    }

    /// Whether `e` mentions a constant whose name has macro scopes.
    fn has_hygienic_const(&mut self, e: Expr) -> bool {
        let mut todo = vec![e];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(x) = todo.pop() {
            if !seen.insert(x) {
                continue;
            }
            match self.m.st_ref().get(x) {
                E::Const(c, _) if self.m.st_ref().names.has_macro_scopes(c) => return true,
                E::App(f, a) => todo.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([t, b]),
                E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
                E::Proj(_, _, y) | E::MData(_, y) => todo.push(y),
                _ => {}
            }
        }
        false
    }

    /// `getParentProjArg`: the structure `e` projects to a parent of, when `e` is a parent projection applied to
    /// its parameters and one structure.
    fn parent_proj_arg(&mut self, e: Expr) -> Option<Expr> {
        let (f, args) = self.m.st_ref().app_args(e);
        let E::Const(c, _) = self.m.st_ref().get(f) else { return None };
        let part @ Part::Str(_) = self.m.st_ref().names.part(c) else { return None };
        let info = self.m.info().projections.get(&c)?;
        if args.len() != info.nparams as usize + 1 {
            return None;
        }
        let crate::env::Kind::Ctor { induct, .. } = self.m.find(info.ctor)?.kind else { return None };
        let field = self.m.st().names.mk(Name::ANON, part);
        self.m.info().structures.get(&induct)?.field(field)?.subobject?;
        args.last().copied()
    }

    /// `isTypeFormer`: whether `e`'s type is a sort after its binders.
    pub(super) fn is_type_former(&mut self, e: Expr) -> R<bool> {
        let mut ty = self.m.infer(e)?;
        let mut result = ty;
        while let E::Pi(_, _, _, body) = self.m.st_ref().get(result) {
            result = body;
        }
        if matches!(self.m.st_ref().get(result), E::Sort(_)) { return Ok(true); }

        // Only open the telescope when reducing a dependent result actually needs its locals.
        let saved = self.m.lctx();
        let mut locals = Vec::new();
        let is_former = loop {
            while let E::Pi(name, bi, domain, body) = self.m.st_ref().get(ty) {
                let domain = self.m.st().instantiate_rev(domain, &locals);
                locals.push(self.m.push_local_raw(name, domain, None, bi));
                ty = body;
            }
            ty = self.m.st().instantiate_rev(ty, &locals);
            locals.clear();
            ty = self.whnf_d(ty)?;
            if !matches!(self.m.st_ref().get(ty), E::Pi(..)) {
                break matches!(self.m.st_ref().get(ty), E::Sort(_));
            }
        };
        self.m.set_lctx(saved);
        Ok(is_former)
    }

    /// `winnowExpr`: the parts of `e` that name it, proofs and implicit arguments other than types left out.
    fn winnow(&mut self, e: Expr, cache: &mut FxHashMap<Expr, Expr>) -> R<Expr> {
        if let Some(&w) = cache.get(&e) {
            return Ok(w);
        }
        let w = self.winnow_core(e, cache)?;
        cache.insert(e, w);
        Ok(w)
    }

    fn winnow_core(&mut self, e: Expr, cache: &mut FxHashMap<Expr, Expr>) -> R<Expr> {
        if self.m.is_proof(e)? {
            return Ok(self.m.st().bvar(0));
        }
        Ok(match self.m.st_ref().get(e) {
            E::App(..) => {
                if let Some(x) = self.parent_proj_arg(e) {
                    return self.winnow(x, cache);
                }
                let (f, args) = self.m.st_ref().app_args(e);
                // The explicit arguments, and the type and type family arguments.
                let mut fty = self.m.infer(f)?;
                let mut j = 0;
                let mut w = self.winnow(f, cache)?;
                for i in 0..args.len() {
                    if !matches!(self.m.st_ref().get(fty), E::Pi(..)) {
                        let t = self.m.st().instantiate_rev(fty, &args[j..i]);
                        fty = self.m.with_transparency(crate::meta::Transparency::All, |m| m.whnf(t))?;
                        j = i;
                    }
                    let E::Pi(_, bi, _, body) = self.m.st_ref().get(fty) else { return err("instance name: a function type expected") };
                    fty = body;
                    let arg = args[i];
                    let is_sort = matches!(self.m.st_ref().get(arg), E::Sort(_));
                    if (bi == BI::Default || (!is_sort && self.is_type_former(arg)?)) && !self.m.is_proof(arg)? {
                        let a = self.winnow(arg, cache)?;
                        w = self.m.st().app(w, a);
                    }
                }
                w
            }
            E::Pi(n, bi, ty, body) => {
                let saved = self.m.lctx();
                let x = self.m.push_local(n, ty, None, bi, false);
                let result = (|| {
                    let ty_w = if self.m.st_ref().ex.lbr(body) > 0 { self.m.st().bvar(0) } else { self.winnow(ty, cache)? };
                    let b = self.m.st().instantiate1(body, x);
                    let body_w = self.winnow(b, cache)?;
                    Ok(self.m.st().pi(Name::ANON, BI::Default, ty_w, body_w))
                })();
                self.m.set_lctx(saved);
                return result;
            }
            E::Lam(n, bi, ty, body) => {
                if let Some(f) = eta_expanded_strict(self.m.st_ref(), e) {
                    return self.winnow(f, cache);
                }
                let saved = self.m.lctx();
                let x = self.m.push_local(n, ty, None, bi, false);
                let b = self.m.st().instantiate1(body, x);
                let result = self.winnow(b, cache);
                self.m.set_lctx(saved);
                return result;
            }
            E::Let(_, _, v, b, _) => {
                let b = self.m.st().instantiate1(b, v);
                self.winnow(b, cache)?
            }
            E::Sort(l) => {
                use crate::level::{LevelStore, LNode};
                let l = match self.m.st_ref().lv.get(l) {
                    LNode::Zero => LevelStore::ZERO,
                    LNode::Succ(_) => self.m.st().lv.succ(LevelStore::ZERO),
                    _ => {
                        let u = self.m.n("u");
                        self.m.st().lv.param(u)
                    }
                };
                self.m.st().sort(l)
            }
            E::Const(c, _) => self.m.st().cnst(c, &[]),
            E::MData(_, x) => self.winnow(x, cache)?,
            _ => self.m.st().bvar(0),
        })
    }

    /// `elabMutualDef` establishes the default transparency of data instances after checking
    /// the headers, before any member's body or declaration attributes run.
    pub(super) fn instance_header_reducibility(&mut self, kind: super::decl::DeclKind, name: Name, header: Expr, attrs: &[Syntax]) -> R<()> {
        if kind == super::decl::DeclKind::Instance && !self.m.is_prop(header)?
            && !attrs.iter().any(|a| matches!(self.attr_inst_name(a).as_str(),
                "reducible" | "instance_reducible" | "implicit_reducible" | "irreducible"))
        {
            self.set_instance_reducible(name);
        }
        Ok(())
    }

    pub(super) fn set_instance_reducible(&mut self, name: Name) {
        if self.m.info().red(name) != crate::info::Red::InstanceReducible {
            let rec = crate::record::Record::Reducibility { name, status: "instanceReducible".into(), scope: None };
            self.m.add_entry(&rec);
            self.effects.entries.push(rec);
        }
    }

    /// Lean.Meta.registerInstance sets the transparency before validating and registering the instance.
    pub(super) fn register_instance(&mut self, name: Name, kind: AttrKind, priority: u32) -> R<()> {
        self.set_instance_reducible(name);
        self.add_instance(name, kind, priority.into())
    }

    pub(super) fn instance_priority(&mut self, attr: &Syntax) -> R<InstancePriority> {
        if attr.arg(1).nargs() == 0 { return Ok(1000.into()); }
        Ok(self.priority::<num_bigint::BigUint>(&attr.arg(1).arg(0))?.into())
    }

    /// The `instance` attribute `inst` (an `attrInstance`) on the constant `decl` (hook in `apply_attr`).
    pub(super) fn instance_attr(&mut self, decl: Name, inst: &Syntax) -> R<()> {
        let attr = inst.arg(1);
        let prio = self.instance_priority(&attr)?;
        self.add_instance(decl, AttrKind::of(&inst.arg(0)), prio)
    }

    /// The `default_instance` attribute `inst` on the constant `decl` (Lean's `addDefaultInstance`): the record of
    /// the class `decl` is an instance of, with the attribute's priority.
    pub(super) fn default_instance_attr(&mut self, decl: Name, inst: &Syntax) -> R<()> {
        let attr = inst.arg(1);
        let prio = if attr.arg(1).nargs() > 0 { self.priority(&attr.arg(1).arg(0))? } else { 1000 };
        AttrKind::of(&inst.arg(0)).require_global("default_instance")?;
        let name = self.m.st_ref().names.display(decl);
        let Some(ty) = self.m.find(decl).map(|c| c.ty) else { return Err(crate::meta::Ex::error(self.unknown_constant(decl))); };
        let saved = self.m.lctx();
        let (_, target) = self.m.forall_telescope_reducing(ty)?;
        let class = self.m.st_ref().head_const(target);
        self.m.set_lctx(saved);
        let Some(class) = class else {
            return err(format!("invalid default instance `{name}`, type must be of the form `(C ...)` where `C` is a type class"));
        };
        if !self.m.info().classes.contains_key(&class) {
            let class = self.m.st_ref().names.display(class);
            return err(format!("invalid default instance `{name}`, it has type `({class} ...)`, but `{class}` is not a type class"));
        }
        self.pend_entry(crate::record::Record::DefaultInstance { name: decl, class, priority: prio });
        self.publish_pending_entries();
        Ok(())
    }

    /// Lean's `addInstance`: a local instance in the scope (and in the local scope of the Lean environment's
    /// `instanceExtension`, where Lean code finds it), or the instance record (`instanceExtension`'s entry), global or
    /// scoped to the current namespace.
    pub(super) fn add_instance(&mut self, decl: Name, kind: AttrKind, prio: InstancePriority) -> R<()> {
        let mut rec = self.instance_record(decl, prio.clone())?;
        if kind == AttrKind::Local {
            self.scope_instance_event(crate::info::InstanceScopeAction::Local(decl, prio));
            return self.lean_meta_local_entry(&rec, "Leap.addLocalInstanceEntry");
        }
        if kind == AttrKind::Scoped && let crate::record::Record::Instance { scope, .. } = &mut rec {
            *scope = Some(self.scope.ns);
        }
        self.pend_entry(rec);
        Ok(())
    }

    /// The record of `decl` as a global instance of priority `prio`.
    pub(super) fn instance_record(&mut self, decl: Name, prio: InstancePriority) -> R<crate::record::Record> {
        let Some(ty) = self.m.find(decl).map(|c| c.ty) else { return Err(crate::meta::Ex::error(self.unknown_constant(decl))); };
        if !self.has_sorry(ty) {
            self.check_instance_type(decl, ty)?;
        }
        let (keys, class) = self.instance_keys(ty)?;
        self.check_instance_reducibility(decl)?;
        let synth_order = self.synth_order(decl)?;
        Ok(crate::record::Record::Instance { name: decl, class, priority: prio, synth_order, scope: None, keys })
    }

    /// `checkNonClassInstance` followed by `checkImpossibleInstance`, both in the declaration's telescope.
    fn check_instance_type(&mut self, decl: Name, ty: Expr) -> R<()> {
        let outer = self.m.lctx();
        let (_, result) = self.m.forall_telescope_reducing(ty)?;
        let check = if self.m.is_class(result)?.is_none() {
            self.instance_diagnostic(InstanceDiagnostic::NonClass(decl, result)).and_then(err)
        } else { Ok(()) };
        self.m.set_lctx(outer);
        check?;

        // Every inferable non-instance binder occurs later in the telescope. Only an unused
        // binder requires opening it to classify all transitively unreachable parameters.
        let mut body = ty;
        loop {
            body = self.m.consume_type_annotations(body);
            match self.m.st_ref().get(body) {
                E::MData(_, inner) => body = inner,
                E::Pi(_, bi, _, b) => {
                    if bi != BI::Inst && !self.m.st_ref().has_loose_bvar(b, 0) { break; }
                    body = b;
                }
                E::Let(_, _, _, b, _) => body = b,
                _ => return Ok(()),
            }
        }
        let (vars, result) = self.m.forall_telescope(ty);
        let mut possible = rustc_hash::FxHashSet::default();
        self.collect_fvars(result, &mut possible);
        let mut missing = Vec::new();
        for (i, &var) in vars.iter().enumerate().rev() {
            let id = self.m.fvar_id(var);
            let local = self.m.fdecl(id);
            if local.bi == BI::Inst || possible.contains(&id) {
                self.collect_fvars(local.ty, &mut possible);
            } else {
                missing.push((i as u32 + 1, var));
            }
        }
        let check = if missing.is_empty() { Ok(()) } else {
            let (positions, args) = missing.into_iter().rev().unzip();
            self.instance_diagnostic(InstanceDiagnostic::Impossible(positions, args)).and_then(err)
        };
        self.m.set_lctx(outer);
        check
    }

    fn check_instance_reducibility(&mut self, decl: Name) -> R<()> {
        use crate::{env::Kind, info::Red};
        let status = self.m.info().red(decl);
        if status != Red::Semireducible { return Ok(()); }
        let name = self.m.st_ref().names.display(decl);
        let definition = self.m.find(decl).is_some_and(|c| matches!(c.kind, Kind::Def { .. }));
        let body_visible = !self.module_file || !self.exporting() || self.has_exposed_body(decl);
        let msg = if definition && body_visible {
            return self.warn_class_def_reducibility(decl);
        } else if self.m.env_get(decl).is_some_and(|c| matches!(c.kind, Kind::Def { .. })) {
            format!("instance `{name}` must be marked with `@[expose]`")
        } else { return Ok(()); };
        self.log_at(&self.get_ref().clone(), super::log::Severity::Warning, msg.into())
    }

    fn warn_class_def_reducibility(&mut self, decl: Name) -> R<()> {
        if !self.m.opts().warn_class_def_reducibility { return Ok(()); }
        let name = self.m.st_ref().names.display(decl);
        let message = format!("Definition `{name}` of class type is semireducible. Most type class instances should be instance-reducible, so consider marking this\ndefinition with `@[instance_reducible]`. If it is intentionally semireducible, this warning can be disabled with `set_option warn.classDefReducibility false`.");
        self.log_at(&self.get_ref().clone(), super::log::Severity::Warning, message.into())
    }

    /// `elabMutualDef` checks class-typed definitions after their attributes, including attributes applied by handlers.
    pub(super) fn check_class_definition(&mut self, decl: Name) -> R<()> {
        if !self.m.opts().warn_class_def_reducibility || self.m.info().red(decl) != crate::info::Red::Semireducible {
            return Ok(());
        }
        let Some(ty) = self.m.find(decl).map(|c| c.ty) else { return Ok(()); };
        if self.m.is_class(ty)?.is_none() { return Ok(()); }
        let mut body = ty;
        while let E::Pi(_, _, _, b) = self.m.st_ref().get(body) { body = b; }
        if let Some(head) = self.m.st_ref().head_const(body) {
            if [self.m.k().decidable, self.m.n("DecidableEq"), self.m.n("Setoid")].contains(&head) { return Ok(()); }
        }
        self.warn_class_def_reducibility(decl)
    }

    /// `mkInstanceKey`: the discrimination tree keys of `decl`'s type after its binders, as stock writes them,
    /// and its class.
    fn instance_keys(&mut self, ty: Expr) -> R<(Vec<String>, Option<Name>)> {
        let s = self.m.save();
        let saved_level_depth = self.m.enter_depth();
        let r = (|| {
            let (_, _, t) = self.m.meta_telescope_reducing(ty)?;
            let keys = self.m.with_transparency(crate::meta::Transparency::Reducible, |m| m.dt_path(t, false))?;
            let class = match keys.first() { Some(crate::meta::discr::Key::Const(n, _)) => Some(*n), _ => None };
            let keys = keys.iter().map(|&k| self.key_string(k)).collect::<R<Vec<_>>>()?;
            Ok((keys, class))
        })();
        self.m.exit_depth(saved_level_depth);
        self.m.restore(s);
        r
    }

    /// A discrimination tree key as `TermElab.lean`'s `keyToString` writes it.
    pub(super) fn key_string(&self, k: crate::meta::discr::Key) -> R<String> {
        use crate::meta::discr::Key;
        let names = &self.m.st_ref().names;
        let name = |n: Name| crate::pretty::names::to_string_escaped(names, n);
        Ok(match k {
            Key::Const(n, a) => format!("const:{}:{a}", name(n)),
            Key::FVar(..) => "fvar".into(),
            Key::Lit(v) => format!("lit:{v}"),
            Key::BigLit(i) => match self.m.info().big_lits.iter().find(|(_, j)| **j == i) {
                Some((v, _)) => format!("lit:{v}"),
                None => return err("a key's literal is not in the literal table"),
            },
            Key::Str(n) => format!("lit:{}", super::core_macros::quote_str(names.last_str(n).expect("literal string component"))),
            Key::Star => "*".into(),
            Key::Other => "other".into(),
            Key::Arrow => "arrow".into(),
            Key::Proj(n, i, a) => format!("proj:{}:{i}:{a}", name(n)),
        })
    }

    /// Compute and render Lean's synthesis order diagnostics in the same telescope.
    fn synth_order(&mut self, decl: Name) -> R<Vec<u32>> {
        use crate::meta::synth_order::SynthOrder;
        let saved = self.m.save();
        let lctx = self.m.lctx();
        let (strict, trace) = (self.m.opts().check_synth_order, self.m.opts().trace_synth_order);
        let saved_level_depth = self.m.enter_depth();
        let result = (|| match self.m.compute_synth_order(decl, strict, trace)? {
            SynthOrder::Ready { order, types } => {
                if trace {
                    self.instance_diagnostic(InstanceDiagnostic::SynthOrder(decl, order.clone(), types))?;
                }
                Ok(order)
            }
            SynthOrder::Stuck(args) => {
                let ty = self.m.find(decl).unwrap().ty;
                err(self.instance_diagnostic(InstanceDiagnostic::Stuck(decl, ty, args))?)
            }
            SynthOrder::OutParams(result) => err(self.instance_diagnostic(InstanceDiagnostic::OutParams(result))?),
        })();
        self.m.exit_depth(saved_level_depth);
        self.m.set_lctx(lctx);
        self.m.restore(saved);
        result
    }
}
