//! Scope commands and declarations (Lean's `Command.lean`, `MutualDef.lean`).
use crate::core::Core;
use super::{Elab, OpenDecl, Postpone};
use super::predef::ComputeKind;
use crate::expr::{E, Expr, BI};
use crate::info::Red;
use crate::level::{LNode, Level};
use crate::meta::{Ex, R, err};
use crate::name::Name;
use crate::syntax::Syntax;
use crate::branch_terms::{BranchSyntax, TermRoots};
use crate::meta::branch::BranchContext;

/// A section variable: one bound name with its binder syntax.
#[derive(Clone, Debug)]
pub struct Var {
    pub name: Name,
    /// Lean's `varUIds` entry: the name with a fresh macro scope, which quotations in the section preresolve the
    /// variable to.
    pub uid: Name,
    pub bi: BI,
    pub ty: Syntax,
    /// An anonymous instance binder (`[C]`), named afresh by each declaration that elaborates it.
    pub anonymous: bool,
    /// The tactic of a `(x : T := by tac)` binder (`ty` is `T`), with the index of the binder's first variable: each
    /// elaboration of the variables declares the tactic's syntax once for the binder.
    pub tactic: Option<(usize, Syntax)>,
}

impl Var {
    /// The name a declaration binds the variable under: a fresh hygienic one for an anonymous instance binder, as
    /// Lean's `expandOptIdent` gives it in each declaration.
    pub fn local_name<C: Core>(&self, e: &mut Elab<C>) -> Name {
        if self.anonymous { e.macro_scoped("inst") } else { self.name }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DeclKind {
    Theorem,
    Def,
    Abbrev,
    Instance,
    /// An opaque constant (a `partial def`).
    Opaque,
}

/// What Lean's `check` reads of an elaborated definition header.
pub(super) struct HeaderCheck {
    theorem: bool,
    example: bool,
    unsafe_: bool,
    partial: bool,
    compute: super::predef::ComputeKind,
    /// The universe names once the header is elaborated.
    pub(super) levels: Vec<Name>,
}

impl HeaderCheck {
    pub(super) fn new(kind: DeclKind, modifiers: &super::predef::Modifiers, levels: Vec<Name>, example: bool) -> Self {
        HeaderCheck { theorem: kind == DeclKind::Theorem, example, unsafe_: modifiers.unsafe_, partial: modifiers.partial, compute: modifiers.compute_kind, levels }
    }
}

pub struct Elaborated {
    pub all: crate::env::Block,
    pub lparams: Vec<Name>,
    pub ty: Expr,
    pub value: Expr,
    pub kind: DeclKind,
    /// The number of auxiliary declarations added before the declaration itself.
    pub aux_before: usize,
    /// The reducibility hints `addDecl` gives a definition, when not its regular ones (a recursive `unsafe`
    /// definition's are opaque).
    pub hints: Option<crate::env::Hints>,
    /// The export chosen in the context of the predefinition's `addDecl`.
    pub exported: crate::modules::Exported,
    /// Predefinition cliques in dependency order, including lifted definitions.
    pub groups: Vec<PreDefGroup>,
}

/// Inputs to a declaration body after its header and section-variable context have been elaborated.
/// Syntax is owned so the body does not borrow the header command's stack.
struct DeclBodyInputs {
    kind: DeclKind,
    decl: Syntax,
    val: Syntax,
    decl_id: Syntax,
    decl_name: Name,
    unsafe_: bool,
    header: Expr,
    ty: Expr,
    ty_stx: Option<Syntax>,
    saved: crate::meta::Ctx,
    header_ids: Vec<u32>,
    bfvars: Vec<Expr>,
    body_lctx: Option<crate::meta::Ctx>,
    used_for_thm: Option<Vec<u32>>,
    var_ids: Vec<u32>,
    fun_local: Option<u32>,
    termination: super::predef::TerminationHints,
    user_univs: Vec<Name>,
    modifiers: super::predef::Modifiers,
    fork: bool,
}

/// Declaration-body inputs and native context owned independently of the command thread.
struct BranchBodyInputs {
    context: BranchContext,
    kind: DeclKind,
    decl: BranchSyntax,
    val: BranchSyntax,
    decl_id: BranchSyntax,
    unsafe_: bool,
    ty_stx: Option<BranchSyntax>,
    saved: crate::meta::Ctx,
    header_ids: Vec<u32>,
    bfvar_count: usize,
    body_lctx: Option<crate::meta::Ctx>,
    used_for_thm: Option<Vec<u32>>,
    var_ids: Vec<u32>,
    fun_local: Option<u32>,
    termination: BranchTerminationHints,
    modifiers: BranchModifiers,
    fork: bool,
}

struct BranchTerminationBy {
    ref_: BranchSyntax,
    structural: bool,
    vars: Vec<BranchSyntax>,
    body: BranchSyntax,
}

struct BranchTerminationHints {
    ref_: BranchSyntax,
    by_q: Option<BranchSyntax>,
    by: Option<BranchTerminationBy>,
    partial_fixpoint: Option<BranchSyntax>,
    decreasing_by: Option<BranchSyntax>,
    extra_params: usize,
}

struct BranchModifiers {
    compute_kind: super::predef::ComputeKind,
    unsafe_: bool,
    partial: bool,
    nonrec: bool,
    attrs: Vec<BranchSyntax>,
    doc: Option<BranchSyntax>,
}

impl BranchBodyInputs {
    fn capture(inputs: DeclBodyInputs, m: &crate::meta::Meta, source: &std::sync::Arc<str>) -> Self {
        let DeclBodyInputs {
            kind, decl, val, decl_id, decl_name, unsafe_, header, ty, ty_stx, saved,
            header_ids, bfvars, body_lctx, used_for_thm, var_ids, fun_local, termination,
            user_univs, modifiers, fork,
        } = inputs;
        let syntax = |s: &Syntax| BranchSyntax::capture(s, &m.st, source);
        let roots = TermRoots {
            names: std::iter::once(decl_name).chain(user_univs).collect(),
            levels: Vec::new(),
            exprs: std::iter::once(header).chain(std::iter::once(ty)).chain(bfvars.iter().copied()).collect(),
        };
        let bfvar_count = bfvars.len();
        let context = BranchContext::capture(m, roots);
        let termination = BranchTerminationHints {
            ref_: syntax(&termination.ref_),
            by_q: termination.by_q.as_ref().map(syntax),
            by: termination.by.as_ref().map(|by| BranchTerminationBy {
                ref_: syntax(&by.ref_), structural: by.structural,
                vars: by.vars.iter().map(syntax).collect(), body: syntax(&by.body),
            }),
            partial_fixpoint: termination.partial_fixpoint.as_ref().map(syntax),
            decreasing_by: termination.decreasing_by.as_ref().map(syntax),
            extra_params: termination.extra_params,
        };
        let modifiers = BranchModifiers {
            compute_kind: modifiers.compute_kind, unsafe_: modifiers.unsafe_,
            partial: modifiers.partial, nonrec: modifiers.nonrec,
            attrs: modifiers.attrs.iter().map(syntax).collect(),
            doc: modifiers.doc.as_ref().map(syntax),
        };
        Self {
            context, kind, decl: syntax(&decl), val: syntax(&val), decl_id: syntax(&decl_id),
            unsafe_, ty_stx: ty_stx.as_ref().map(syntax), saved, header_ids, bfvar_count,
            body_lctx, used_for_thm, var_ids, fun_local, termination, modifiers, fork,
        }
    }

    fn replay(self, m: &mut crate::meta::Meta) -> DeclBodyInputs {
        let roots = self.context.replay(m);
        assert_eq!(roots.exprs.len(), self.bfvar_count + 2);
        let mut exprs = roots.exprs.into_iter();
        let (header, ty) = (exprs.next().unwrap(), exprs.next().unwrap());
        let mut names = roots.names.into_iter();
        let decl_name = names.next().unwrap();
        let syntax = |s: BranchSyntax, m: &mut crate::meta::Meta| s.replay(&mut m.st);
        let termination = super::predef::TerminationHints {
            ref_: syntax(self.termination.ref_, m),
            by_q: self.termination.by_q.map(|s| syntax(s, m)),
            by: self.termination.by.map(|by| super::predef::TerminationBy {
                ref_: syntax(by.ref_, m), structural: by.structural,
                vars: by.vars.into_iter().map(|s| syntax(s, m)).collect(),
                body: syntax(by.body, m),
            }),
            partial_fixpoint: self.termination.partial_fixpoint.map(|s| syntax(s, m)),
            decreasing_by: self.termination.decreasing_by.map(|s| syntax(s, m)),
            extra_params: self.termination.extra_params,
        };
        let modifiers = super::predef::Modifiers {
            compute_kind: self.modifiers.compute_kind,
            unsafe_: self.modifiers.unsafe_, partial: self.modifiers.partial,
            nonrec: self.modifiers.nonrec,
            attrs: self.modifiers.attrs.into_iter().map(|s| syntax(s, m)).collect(),
            doc: self.modifiers.doc.map(|s| syntax(s, m)),
        };
        DeclBodyInputs {
            kind: self.kind, decl: syntax(self.decl, m), val: syntax(self.val, m),
            decl_id: syntax(self.decl_id, m), decl_name, unsafe_: self.unsafe_, header, ty,
            ty_stx: self.ty_stx.map(|s| syntax(s, m)), saved: self.saved,
            header_ids: self.header_ids, bfvars: exprs.collect(), body_lctx: self.body_lctx,
            used_for_thm: self.used_for_thm, var_ids: self.var_ids, fun_local: self.fun_local,
            termination, user_univs: names.collect(), modifiers, fork: self.fork,
        }
    }
}

#[cfg(test)]
mod branch_body_tests {
    use super::*;
    use crate::env::{Env, Store};
    use crate::info::Info;

    #[test]
    fn body_inputs_cross_store_and_thread_boundary() {
        fn assert_send<T: Send>() {}
        assert_send::<BranchBodyInputs>();
        let mut source = crate::meta::Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
        let name = source.st.names.of("Proof.body");
        let nat = source.st.names.of("Nat");
        let ty = source.st.cnst(nat, &[]);
        let inputs = DeclBodyInputs {
            kind: DeclKind::Theorem,
            decl: Syntax::ident(name),
            val: Syntax::atom("by"),
            decl_id: Syntax::ident(name),
            decl_name: name,
            unsafe_: false,
            header: ty,
            ty,
            ty_stx: Some(Syntax::atom("Nat")),
            saved: crate::meta::Ctx(0),
            header_ids: Vec::new(),
            bfvars: Vec::new(),
            body_lctx: None,
            used_for_thm: None,
            var_ids: Vec::new(),
            fun_local: None,
            termination: super::super::predef::TerminationHints::none(),
            user_univs: Vec::new(),
            modifiers: super::super::predef::Modifiers::default(),
            fork: true,
        };
        let packet = BranchBodyInputs::capture(inputs, &source, &std::sync::Arc::from(""));
        let mut target = crate::meta::Meta::new(Store::empty(), Env::from_consts(Vec::new()), Info::default());
        target.st.names.of("other.first");
        let copied = packet.replay(&mut target);
        assert_eq!(target.st.names.display(copied.decl_name), "Proof.body");
        assert_eq!(copied.val.atom_val(), Some("by"));
        assert_eq!(copied.ty_stx.unwrap().atom_val(), Some("Nat"));
        let crate::expr::E::Const(copied_nat, _) = target.st.get(copied.ty) else { panic!("body type") };
        assert_eq!(target.st.names.display(copied_nat), "Nat");
        assert!(copied.fork);
    }
}

/// The command branch's data for checking and recording an asynchronous proof result.
struct AsyncProofCommit {
    lparams: Vec<Name>,
    ty: Expr,
    decl_name: Name,
    decl: Syntax,
    decl_id: Syntax,
    fun_local: Option<u32>,
    fun_lctx: crate::meta::Ctx,
    info_enabled: bool,
}

#[derive(Default)]
pub struct PreDefGroup {
    pub members: Vec<(Name, Vec<Syntax>)>,
    /// The members' doc comments with their parameter binders, which `addPreDefDocs` adds after the clique compiles.
    pub docs: Vec<(Name, Syntax, Syntax)>,
    pub realizations: Vec<PreDefRealization>,
    /// Structural and fixed-point translations mark their source definitions as recursive.
    pub recursive: bool,
    /// The separate packed fixed point, when the source definitions wrap one.
    pub packed: Option<Name>,
    /// `addPreDefsFromUnary` applies after-type-checking attributes with `allowUnsafeReducibility`.
    pub from_unary: bool,
    /// The length of the compile queue once the clique is added: the definitions compiled before the next clique's
    /// attributes apply (`addAndCompileNonRec` compiles each clique as it adds it).
    pub compile_end: usize,
}

/// Operations on a predefinition's equation options and saved environment, in publication order.
pub enum PreDefRealization {
    SaveOptions(Name),
    Enable(Name),
}

/// An entry of the elaboration data an auxiliary declaration replaced.
#[derive(Clone)]
pub enum AuxRestore {
    Matcher(Name, Option<crate::info::MatcherInfo>),
    Sparse(Name, Option<crate::info::SparseCasesOnInfo>),
    Red(Name, Option<crate::info::Red>),
}

/// A declaration the elaboration of the current one added (a matcher, a `where` helper, an equation lemma), under
/// the name Lean gives it.
#[derive(Clone)]
pub struct AuxDecl {
    pub name: Name,
    pub lparams: Vec<Name>,
    pub ty: Expr,
    pub value: Expr,
    pub kind: AuxKind,
    /// The exported view fixed in the context that added the declaration, including reserved-name realizations.
    pub exported: crate::modules::Exported,
    /// Unsafe (a member of an `unsafe` clique).
    pub unsafe_: bool,
    /// A definition of Lean's `DefinitionSafety.partial` (a `partial` definition's `_unsafe_rec`).
    pub partial: bool,
    /// Lean's addDecl options can go out of scope before this auxiliary is published.
    pub check_limit: Option<crate::kernel::worker::CheckLimit>,
    /// The synchronous kernel's checked axiom when elaboration keeps the refused constant.
    pub kernel_replacement: Option<Box<crate::env::Const>>,
    /// The mutual block (Lean's `all`).
    pub all: crate::env::Block,
}

impl AuxDecl {
    /// The kind of the constant the declaration adds, with the value `value`.
    pub fn const_kind(&self, value: Expr) -> crate::env::Kind {
        use crate::env::Kind;
        let all = self.all.clone();
        match self.kind {
            AuxKind::Thm | AuxKind::ExposedThm => Kind::Thm { value: value.into(), all },
            AuxKind::Def(hints) => Kind::Def { value, hints, all, partial: self.partial },
            AuxKind::Opaque => Kind::Opaque { value, all },
            AuxKind::Axiom => Kind::Axiom,
        }
    }

    /// The constant the declaration adds.
    pub fn constant(&self) -> crate::env::Const {
        crate::env::Const { name: self.name, lparams: self.lparams.clone(), ty: self.ty, kind: self.const_kind(self.value), unsafe_: self.unsafe_ }
    }
}

/// What an auxiliary declaration is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AuxKind {
    Thm,
    /// A theorem whose proof importers see (`addDecl (forceExpose := true)`).
    ExposedThm,
    /// A definition with its reducibility hints.
    Def(crate::env::Hints),
    Opaque,
    /// An axiom (`nativeEqTrue`'s `e = true`); its value is unused.
    Axiom,
}

/// A binder of `addAutoBoundImplicits` or `extraCtorParams`: a variable, or a metavariable left unassigned.
enum Binder {
    MVar(u32),
    FVar(Expr),
}

impl<C: Core> Elab<C> {
    /// Lean's `mkDeclName` short name after namespaced declaration expansion, at the declaration's identifier
    /// `decl_id` (`withRef declId`). A protected declaration's recursive local includes the last namespace component.
    pub(super) fn short_decl_name(&mut self, decl_id: &Syntax, id: Name, protected: bool) -> R<Name> {
        self.with_ref(decl_id, |me| me.short_decl_name_core(id, protected))
    }

    fn short_decl_name_core(&mut self, id: Name, protected: bool) -> R<Name> {
        let (base, scopes) = self.split_macro_scopes(id);
        let root = self.m.k().root_prefix;
        let rooted = self.m.st_ref().names.root(base) == root;
        if base == root { return err("invalid declaration name `_root_`, `_root_` is a prefix used to refer to the 'root' namespace"); }
        let short = if rooted {
            let part = self.m.st_ref().names.part(base);
            self.m.st().names.mk(Name::ANON, part)
        } else {
            self.review(base, scopes)
        };
        if !protected { return Ok(short); }
        let ns = if rooted {
            let prefix = self.m.st_ref().names.prefix(base);
            self.m.st().names.strip_prefix(root, prefix).expect("root-qualified declaration")
        } else { self.scope.ns };
        if let Some(s) = self.m.st_ref().names.last_str(ns).map(str::to_owned) {
            let q = self.m.n(&s);
            Ok(self.m.st().names.append(q, short))
        } else if self.m.st_ref().names.prefix(short).is_anon() {
            err("protected declarations must be in a namespace")
        } else {
            Ok(short)
        }
    }

    /// `addDeclCore`'s public view override for a private single declaration in a module.
    pub(super) fn private_decl_export(&self, name: Name) -> Option<crate::modules::Exported> {
        use crate::modules::Exported;
        (self.module_file && self.m.st_ref().names.is_private(name)).then(|| {
            if self.m.opts().private_in_public { Exported::AsIs } else { Exported::Absent }
        })
    }

    /// Lean's `finishElab` disables private exports after elaborating theorem headers.
    pub(super) fn disable_private_decl_exports(&mut self) {
        if self.m.opts().private_in_public {
            self.scope.options.push(("backward.privateInPublic".into(), "false".into()));
            self.m.opts_mut().private_in_public = false;
        }
    }

    /// `addDeclCore`'s exported view for an auxiliary added in the current declaration context.
    pub(crate) fn aux_export(&self, name: Name, kind: AuxKind) -> crate::modules::Exported {
        use crate::modules::Exported;
        if let Some(export) = self.private_decl_export(name) {
            export
        } else if !self.module_file {
            Exported::AsIs
        } else if kind == AuxKind::Axiom {
            Exported::AsIs
        } else if kind == AuxKind::Thm || (!self.exporting() && kind != AuxKind::ExposedThm) {
            Exported::Axiom
        } else {
            Exported::AsIs
        }
    }

    /// `addDeclCore` exports single definitions through its ordinary rules and
    /// mutual definitions unchanged through its synchronous path.
    pub(crate) fn clique_export(&self, name: Name, kind: AuxKind, n: usize) -> crate::modules::Exported {
        if n == 1 {
            self.aux_export(name, kind)
        } else {
            crate::modules::Exported::AsIs
        }
    }

    /// Lean's `addDecl` of an auxiliary declaration of the current declaration (a matcher when `matcher` is given,
    /// with the reducibility `red`) at the current reference: `warnIfUsesSorry`, then `push_aux_decl`.
    pub fn add_aux_decl(&mut self, d: AuxDecl, matcher: Option<crate::info::MatcherInfo>, red: Option<Red>) -> R<()> {
        let reference = self.get_ref().clone();
        self.warn_if_uses_sorry(&reference, &[&d.constant()])?;
        self.push_aux_decl(d, matcher, red);
        Ok(())
    }

    /// Add an auxiliary declaration whose `addDecl` has run `warnIfUsesSorry` already (a matcher when `matcher` is
    /// given, with the reducibility `red`): later elaboration sees it in place of the hidden stock constant of the
    /// same name, and the gate checks it.
    pub fn push_aux_decl(&mut self, d: AuxDecl, matcher: Option<crate::info::MatcherInfo>, red: Option<Red>) {
        let name = d.name;
        self.queue_aux_decl(d);
        self.lean_code_aux(name);
        if let Some(mi) = matcher {
            let prev = self.m.info_mut().matchers.insert(name, mi);
            self.note_aux_registration(AuxRestore::Matcher(name, prev));
        }
        if let Some(r) = red {
            let red_before = self.m.info().red.version();
            let prev = self.m.info_mut().red.insert(name, r);
            self.m.note_aux_reducibility(name, red_before);
            self.note_aux_registration(AuxRestore::Red(name, prev));
        }
    }

    /// Stage an auxiliary for publication. The code adding it binds it in its environment.
    pub(super) fn queue_aux_decl(&mut self, d: AuxDecl) {
        self.install_queued_aux(&d);
        self.aux_decls.push(d);
    }

    pub(super) fn install_queued_aux(&mut self, d: &AuxDecl) {
        self.note_decl_kernel(d.name);
        self.note_added(d.name);
        if self.async_proof {
            self.branch_decls.insert(d.name);
        }
        let c = d.constant();
        let val = self.m.const_value(&c);
        let st = self.m.st_ref();
        if let Some(axiom) = &d.kernel_replacement
            && std::iter::once(c.ty).chain(val).any(|e| st.ex.has_any_mvar(e) || st.has_fvar(e))
        {
            self.m.add_aux((**axiom).clone(), d.exported);
        } else {
            let check = d.check_limit.map_or(crate::meta::aux::Check::Ordinary, crate::meta::aux::Check::Staged);
            self.add_preliminary_aux(c, d.exported, check);
        }
    }

    /// Keep the native declaration overlay closed so it can survive a realization snapshot. The pending
    /// declaration retains its original terms for `addDecl` and its diagnostic.
    pub(super) fn add_preliminary_aux(&mut self, mut c: crate::env::Const, exported: crate::modules::Exported, check: crate::meta::aux::Check) {
        let val = self.m.const_value(&c);
        let st = self.m.st_ref();
        if std::iter::once(c.ty).chain(val).any(|e| st.ex.has_any_mvar(e) || st.has_fvar(e)) {
            c = self.provisional_malformed_const(&c).0;
        }
        self.m.add_staged_aux(c, exported, check);
    }

    /// `f` with the declaration name generator fresh (index 1, the branch indices `parents`), as a scope that sets it
    /// anew (`withDeclName`, `withDeclNameForAuxNaming` under a changed prefix) gives it; restored after.
    pub(super) fn with_fresh_aux_names<T>(&mut self, parents: Vec<usize>, f: impl FnOnce(&mut Self) -> T) -> T {
        self.with_aux_names_at(parents, 1, f)
    }

    /// `f` with the declaration name generator at index `idx` with the branch indices `parents`; restored after.
    pub(super) fn with_aux_names_at<T>(&mut self, parents: Vec<usize>, idx: usize, f: impl FnOnce(&mut Self) -> T) -> T {
        let saved_idx = std::mem::replace(&mut self.aux_name_idx, idx);
        let saved_parents = std::mem::replace(&mut self.aux_name_parents, parents);
        let r = f(self);
        self.aux_name_idx = saved_idx;
        self.aux_name_parents = saved_parents;
        r
    }

    /// Lean's `withDeclNameForAuxNaming`: run `f` with auxiliary declarations named after `base`, the name
    /// generator's index reset unless the base is unchanged.
    pub fn with_aux_name_base<T>(&mut self, base: Name, f: impl FnOnce(&mut Self) -> T) -> T {
        if self.aux_name_base == base {
            return f(self);
        }
        self.with_fresh_aux_name_base(base, f)
    }

    /// Run `f` with a fresh declaration name generator rooted at `base` (index 1, no parent branches),
    /// unconditionally saving and restoring the caller's generator even when `base` is unchanged.
    /// Matches `Core.State`'s fresh `auxDeclNGen` inside `realizeConst` and `Meta.realizeValue`.
    pub fn with_fresh_aux_name_base<T>(&mut self, base: Name, f: impl FnOnce(&mut Self) -> T) -> T {
        let cmd_prefix = self.mk_private_name(Name::ANON);
        let from_cmd = self.aux_name_base == cmd_prefix && self.aux_name_parents.is_empty();
        if from_cmd {
            self.command_aux_name_idx = self.aux_name_idx;
        }
        let saved = std::mem::replace(&mut self.aux_name_base, base);
        let saved_idx = std::mem::replace(&mut self.aux_name_idx, 1);
        let saved_parents = std::mem::take(&mut self.aux_name_parents);
        let r = f(self);
        self.aux_name_base = saved;
        self.aux_name_idx = if from_cmd { self.command_aux_name_idx } else { saved_idx };
        self.aux_name_parents = saved_parents;
        r
    }

    /// Whether `owner`'s realization keyed on `key` runs in an exporting environment (see `realize_const`).
    pub(in crate::elab) fn realization_exporting(&self, owner: Name, key: Name) -> bool {
        self.m.module_of(owner).is_none() && !self.m.st_ref().names.is_private(key)
    }

    /// Run `f` as a realization for `owner` (`realizeConst`'s action): in the environment `owner`'s context holds
    /// ([`Elab::can_realize_for`]).
    pub(in crate::elab) fn as_realization_of<T>(&mut self, owner: Name, f: impl FnOnce(&mut Self) -> T) -> T {
        self.realizing.push(owner);
        let r = f(self);
        self.realizing.pop();
        r
    }

    /// Lean's `realizeConst` keyed on `key`: `realize` runs with a declaration name generator of its own under `key`,
    /// re-privatized under this module when private (`withDeclNameForAuxNaming`) and the context's options; unless the branch has `key` already (`realizes`), it
    /// runs on a branch (`wrapAsyncAsSnapshot`), which forks the caller's generator (`mkChild`), its index moving past
    /// one. What it logs is reported in a snapshot task of the command's (`realizeAndReport`).
    pub(in crate::elab) fn realize_const<T>(&mut self, owner: Name, key: Name, realize: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let fresh = self.realizes(key);
        // A realization starts outside the enclosing equation generator's local override.
        let suppressed = std::mem::take(&mut self.suppress_tactic_hygiene);
        // Its environment is the one the declaration enabled realizations in (`enableRealizationsForConst`), public
        // for a public declaration of this module, whatever scope asks for it. An imported declaration's realizations
        // run in the environment after import (`importRealizationCtx?`), which exports nothing: their auxiliary
        // declarations are private to the realizing module, and two modules that realize them independently do not
        // both declare one public name.
        let real_exp = self.realization_exporting(owner, key);
        let exporting = self.replace_exporting(real_exp);
        let view = (!real_exp).then(|| self.m.enter_view(false)).flatten();
        // The realization's additions to the module-local caches (`matcherExt`, `sparseCasesOnCacheExt`,
        // `auxLemmasExt`: `asyncMode := .local`) stay in its environment branch.
        let (matchers, aux_lemmas) = (self.module_matchers.len(), self.module_aux_lemmas.len());
        let start = self.realization_start();
        let imported_owner = self.m.module_of(owner).is_some();
        let prev_imp = self.in_imported_realization;
        if imported_owner { self.in_imported_realization = true; }
        let prev_local = if imported_owner { std::mem::take(&mut self.realization_local_consts) } else { Default::default() };
        let saved_branch = std::mem::take(&mut self.branch_realized);
        let (mcap, acap) = if imported_owner {
            (0, 0)
        } else {
            self.realization_snap.get(&owner).map_or((matchers, aux_lemmas), |&(m, a)| (m.min(matchers), a.min(aux_lemmas)))
        };
        let prev_mskip = std::mem::replace(&mut self.realization_matcher_skip, (mcap, matchers));
        let prev_askip = std::mem::replace(&mut self.realization_aux_lemma_skip, (acap, aux_lemmas));
        // A private constant's auxiliary declarations are named under the realizing module, as Lean re-privatizes the
        // prefix: two modules that realize it independently declare distinct auxiliaries, which an importer of both takes.
        let base = if self.m.st_ref().names.is_private(key) { self.mk_private_name(key) } else { key };
        // `realizeAndReport` runs in a fresh `Core.State` and `Meta.Context` (`Transparency::Default`); its info
        // trees never merge into the caller's command.
        let info_enabled = std::mem::replace(&mut self.info.enabled, false);
        let saved_transparency = self.m.transparency();
        self.m.set_transparency(crate::meta::Transparency::Default);
        let hb = self.m.enter_realization_heartbeats();
        let mut r = self.as_realization_of(owner, |me| me.in_task_log(|me| me.with_realization_quot_context(|me| me.with_fresh_aux_name_base(base, realize))));
        self.m.leave_realization_heartbeats(hb);
        self.m.set_transparency(saved_transparency);
        self.info.enabled = info_enabled;
        self.in_imported_realization = prev_imp;
        if imported_owner {
            self.realization_local_consts = prev_local;
        }
        if fresh && r.is_ok()
            && let Err(x) = self.commit_realization_aux(&start)
        {
            r = Err(x);
        }
        self.branch_realized = saved_branch;
        self.realization_matcher_skip = prev_mskip;
        self.realization_aux_lemma_skip = prev_askip;
        let fresh_made = if fresh && r.is_ok() {
            self.memoize_realization(key, start);
            let made = self.realized_by[&key].consts.clone();
            for &n in made.iter() { self.note_realization_owner(n, owner); }
            self.bind_native_realization(&made);
            Some(made)
        } else {
            None
        };
        let replayed = if fresh { None } else { self.realized_by.get(&key).map(|r| r.consts.clone()) };
        if let Some(made) = &replayed {
            self.replayed.extend(made.iter().copied());
        }
        self.truncate_module_lists(self.aux_decls.len(), aux_lemmas, matchers);
        self.suppress_tactic_hygiene = suppressed;
        self.m.leave_view(view);
        self.set_exporting(exporting);
        if fresh {
            self.merge_realized(key, fresh_made.as_deref().unwrap_or_default());
            self.aux_name_idx += 1;
        }
        // The memoized realization replayed here: one a branch the environment left made is the module's again,
        // whether a Lean caller or the native elaborator asked.
        for &n in replayed.iter().flat_map(|made| made.iter()) {
            self.restore_held_realization(n);
        }
        r
    }

    /// Lean's `mkAuxDeclName (kind)`: `D.kind_p…_i` from the declaration name generator (its branches' indices `p…`,
    /// outermost first, then its own), whose index is shared by every kind and moves past existing names; private
    /// (`_private.M.0.D.kind_i`) in a `module` file outside an exporting context.
    pub fn mk_aux_decl_name(&mut self, kind: &str) -> Name {
        loop {
            let base = self.aux_name_base;
            let mut s = kind.to_string();
            for p in &self.aux_name_parents {
                s.push_str(&format!("_{p}"));
            }
            s.push_str(&format!("_{}", self.aux_name_idx));
            let n = self.m.st().names.str_scoped(base, &s);
            let n = if self.module_file && !self.exporting() && !self.is_private_name(n) { self.mk_private_name(n) } else { n };
            if !self.aux_name_conflict(n) {
                return n;
            }
            self.aux_name_idx += 1;
        }
    }

    fn is_private_name(&self, n: Name) -> bool {
        let names = &self.m.st_ref().names;
        let r = names.root(n);
        names.display(r) == "_private"
    }

    /// Whether `n`, its private form or its public form names a constant (`isConflict`): the declaration's own
    /// auxiliary declarations so far, or a constant of the environment other than the stock ones it hides. An
    /// auxiliary declaration a backtracked elaboration made is gone, as Lean's environment rolls back with it.
    fn aux_name_conflict(&mut self, n: Name) -> bool {
        // The stock constants the declaration hides include the private forms of their names.
        let hidden = |me: &mut Self, x: Name| {
            let user = me.private_to_user_name(x);
            me.m.is_hidden(x) || me.m.is_hidden(user)
        };
        let taken = |me: &mut Self, x: Name| me.aux_decls.iter().any(|d| d.name == x) || (!hidden(me, x) && me.m.sees_name(x));
        if taken(self, n) {
            return true;
        }
        if self.is_private_name(n) {
            let user = self.private_to_user_name(n);
            taken(self, user)
        } else {
            let p = self.mk_private_name(n);
            taken(self, p)
        }
    }

    /// Lean's `checkNotAlreadyDeclared`: `n` names no constant of the environment, private ones included, is not a
    /// reserved name, and neither its private nor its public form is taken. The constant found gets an info leaf
    /// at the current reference, as Lean adds one.
    pub(super) fn check_not_already_declared(&mut self, n: Name) -> R<()> {
        let names = &self.m.st_ref().names;
        let private = names.is_private(n);
        let shown = |me: &Self, n: Name| me.m.st_ref().names.display(n).to_string();
        // As the caller's environment has the module's constants (`Meta::sees_name_in_view`).
        let declared = |me: &Self, x: Name| me.m.sees_name_in_view(x);
        if declared(self, n) {
            self.add_declared_info(n);
            let user = self.private_to_user_name(n);
            return err(if private {
                format!("private declaration `{}` has already been declared", shown(self, user))
            } else {
                format!("`{}` has already been declared", shown(self, n))
            });
        }
        let user = self.private_to_user_name(n);
        let as_private = if private { n } else { self.mk_private_name(n) };
        if self.reserved_name(user).is_some() || self.reserved_name(as_private).is_some() {
            return err(format!("`{}` is a reserved name", shown(self, n)));
        }
        if !private && declared(self, as_private) {
            self.add_declared_info(as_private);
            return err(format!("a private declaration `{}` has already been declared", shown(self, n)));
        }
        if private && declared(self, user) {
            self.add_declared_info(user);
            return err(format!("a non-private declaration `{}` has already been declared", shown(self, user)));
        }
        Ok(())
    }

    /// `checkNotAlreadyDeclared`'s info leaf: the constant `n` with its universe parameters, at the current
    /// reference, in an empty local context.
    fn add_declared_info(&mut self, n: Name) {
        let Some(lparams) = self.m.find(n).map(|c| c.lparams.clone()) else { return };
        let us: Vec<crate::level::Level> = lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let e = self.m.st().cnst(n, &us);
        let stx = self.get_ref().clone();
        self.add_term_info(&stx, e, None, Some(crate::meta::Ctx(0)), super::info_tree::Elaborator::Anonymous, false);
    }

    /// Check a synchronous `addDecl` from term elaboration in the kernel's tentative environment.
    pub(super) fn check_staged_aux(&mut self, cs: &[&crate::env::Const], mutual: bool, limits: &crate::kernel::worker::Limits) -> R<()> {
        if self.aux_decls.is_empty() {
            return self.m.check_staged_declaration_batch(&[], cs, mutual, limits);
        }
        let by_name: rustc_hash::FxHashMap<_, _> = self.aux_decls.iter().enumerate()
            .filter(|(_, d)| !self.m.branch_hides(d.name))
            .map(|(i, d)| (d.name, i)).collect();
        let mut reached = rustc_hash::FxHashSet::default();
        let mut todo: Vec<_> = cs.iter().flat_map(|c| std::iter::once(c.ty).chain(self.m.const_value(c))).collect();
        let mut names = Vec::new();
        while let Some(e) = todo.pop() {
            self.m.st_ref().find_const(e, &mut |name| {
                if by_name.contains_key(&name) {
                    names.push(name);
                }
                false
            });
            while let Some(name) = names.pop() {
                let Some(&i) = by_name.get(&name) else { continue };
                if !reached.insert(i) {
                    continue;
                }
                let d = &self.aux_decls[i];
                if let Some(axiom) = &d.kernel_replacement {
                    todo.push(axiom.ty);
                } else {
                    todo.push(d.ty);
                    if d.kind != AuxKind::Axiom {
                        todo.push(d.value);
                    }
                    if let crate::env::Block::Mutual(all) = &d.all {
                        names.extend(all);
                    }
                }
            }
        }
        let mut reached: Vec<_> = reached.into_iter().collect();
        reached.sort_unstable();
        let native = crate::kernel::worker::Limits::from_options(self.m.opts()).check_limit();
        let prefix: Vec<_> = reached.into_iter().map(|i| {
            let d = &self.aux_decls[i];
            let limit = d.check_limit.unwrap_or(native);
            if let Some(axiom) = &d.kernel_replacement {
                return ((**axiom).clone(), limit);
            }
            let c = d.constant();
            let val = self.m.const_value(&c);
            let st = self.m.st_ref();
            let c = if std::iter::once(c.ty).chain(val).any(|e| st.ex.has_any_mvar(e) || st.has_fvar(e)) {
                let (preliminary, _, axiom) = self.provisional_malformed_const(&c);
                axiom.unwrap_or(preliminary)
            } else {
                c
            };
            (c, limit)
        }).collect();
        self.m.check_staged_declaration_batch(&prefix, cs, mutual, limits)
    }

    /// Lean's `addAsAxiom` after the kernel refused a declaration: for a single definition or theorem a safe axiom at
    /// its type (`at_type`), else `axiom n : sorryAx.{1} Prop true` for the first of its names (`Declaration.getNames`)
    /// the kernel accepts one for. The accepted axiom, checked as a tentative layer.
    pub(crate) fn add_as_axiom(
        &mut self, names: &[Name], at_type: Option<crate::env::Const>, limits: &crate::kernel::worker::Limits,
    ) -> Option<crate::env::Const> {
        self.add_as_axiom_with(names, at_type, |me, a| me.m.check_declaration_batch(&[a], false, limits))
    }

    pub(super) fn add_as_axiom_with(
        &mut self,
        names: &[Name],
        at_type: Option<crate::env::Const>,
        mut check: impl FnMut(&mut Self, &crate::env::Const) -> R<()>,
    ) -> Option<crate::env::Const> {
        use crate::env::{Const, Kind};
        let mut try_axiom = |me: &mut Self, a: &Const| {
            if check(me, a).is_ok() { return Some(true) }
            (!me.m.take_kernel_report().is_some_and(|r| r.exhausted())).then_some(false)
        };
        if let Some(a) = at_type && try_axiom(self, &a)? {
            return Some(a);
        }
        let st = self.m.st();
        let sorry = st.names.of("sorryAx");
        let one = st.lv.succ(crate::level::LevelStore::ZERO);
        let f = st.cnst(sorry, &[one]);
        let prop = st.prop();
        let tt = st.names.of("Bool.true");
        let tt = st.cnst(tt, &[]);
        let ty = st.apps(f, &[prop, tt]);
        for &name in names {
            let a = Const { name, lparams: Vec::new(), ty, kind: Kind::Axiom, unsafe_: false };
            if try_axiom(self, &a)? { return Some(a) }
        }
        None
    }

    /// `addAsAxiom` for a rejected mutual declaration with no preliminary constant.
    pub(super) fn publish_refused_mutual(&mut self, names: &[Name], limits: &crate::kernel::worker::Limits) -> R<Option<Name>> {
        let names: Vec<_> = names.iter().copied().filter(|&n| !self.m.sees_name_in_view(n)).collect();
        let Some(axiom) = self.add_as_axiom(&names, None, limits) else { return Ok(None) };
        let name = axiom.name;
        self.publish_lean_const(axiom, crate::modules::Exported::AsIs, limits.check_limit())?;
        Ok(Some(name))
    }

    /// Publish `addAsAxiom`'s replacements for a synchronous `addDecl` the kernel refused. A singleton's preliminary
    /// constant stays for elaboration while the kernel holds its axiom.
    pub(super) fn publish_refused(
        &mut self, decls: Vec<(crate::env::Const, crate::modules::Exported)>, mutual: bool, limits: &crate::kernel::worker::Limits,
        exhausted: bool,
    ) -> R<Option<Name>> {
        use crate::env::{Const, Kind};
        let names: Vec<Name> = decls.iter().map(|(c, _)| c.name).collect();
        if mutual && decls.len() != 1 {
            if exhausted { return Ok(None) }
            return self.publish_refused_mutual(&names, limits);
        }
        let at_type = match &decls[..] {
            [(c, _)] if !mutual && matches!(c.kind, Kind::Def { .. } | Kind::Thm { .. }) =>
                Some(Const { name: c.name, lparams: c.lparams.clone(), ty: c.ty, kind: Kind::Axiom, unsafe_: false }),
            _ => None,
        };
        let axiom = if exhausted { None } else { self.add_as_axiom(&names, at_type, limits) };
        let Some(axiom) = axiom else {
            // addConstAsync commits preliminary information before checking.
            // Nothing from a failed recovery belongs in the module artifact.
            let (c, export) = decls.into_iter().next().expect("singleton declaration");
            let name = c.name;
            if self.m.sees_name_in_view(name) { return Ok(None) }
            self.install_const_with_limit(c, export, limits.check_limit())?;
            self.m.kernel_omit(name);
            self.register_name_prefixes(name)?;
            return Ok(Some(name));
        };
        let name = axiom.name;
        if decls.len() == 1 {
            let (c, export) = decls.into_iter().next().expect("one declaration");
            let mut axiom = axiom;
            axiom.ty = self.m.st().persist(axiom.ty).expect("the persistent segment is full");
            self.publish_lean_const_held(c, export, limits.check_limit(), axiom.clone())?;
            let published = self.effects.consts.iter_mut().rfind(|c| c.name == name).expect("the published declaration's entry");
            *published = axiom;
            self.refused_consts.push(name);
        } else {
            self.publish_lean_const(axiom, crate::modules::Exported::AsIs, limits.check_limit())?;
        }
        Ok(Some(name))
    }

    /// The kernel and the module artifact use the axiom after refusal. The elaborator retains its constant.
    pub(super) fn keep_refused_kernel_form(&mut self, mut axiom: crate::env::Const) {
        axiom.ty = self.m.st().persist(axiom.ty).expect("the persistent segment is full");
        let name = axiom.name;
        let published = self.effects.consts.iter_mut().rfind(|c| c.name == name).expect("the published declaration's entry");
        *published = axiom.clone();
        self.m.kernel_holds(axiom);
        self.refused_consts.push(name);
    }

    /// Whether a declaration would be exposed in this scope, without an explicit attribute.
    pub(super) fn default_decl_exposure(&mut self, kind: DeclKind, ty: Expr, modifiers: &super::predef::Modifiers) -> R<bool> {
        Ok(match kind {
            DeclKind::Abbrev => true,
            DeclKind::Instance => !self.m.is_prop(ty)?,
            DeclKind::Def => self.scope.expose && (modifiers.compute_kind != ComputeKind::Meta || self.scope.meta),
            DeclKind::Theorem | DeclKind::Opaque => false,
        })
    }

    /// The synchronous declaration view consumes exposure attributes before handler application.
    pub(super) fn take_decl_exposure(
        &mut self, kind: DeclKind, ty: Expr, modifiers: &mut super::predef::Modifiers,
    ) -> R<bool> {
        let default = self.default_decl_exposure(kind, ty, modifiers)?;
        self.warn_expose_attributes(modifiers, default)?;
        let mut expose = false;
        let mut no_expose = false;
        modifiers.attrs.retain(|attr| {
            if self.attr_named(attr, "expose") {
                expose = true;
                false
            } else if self.attr_named(attr, "no_expose") {
                no_expose = true;
                false
            } else {
                true
            }
        });
        Ok(!no_expose && (expose || default))
    }

    pub(super) fn warn_expose_attributes(&mut self, modifiers: &super::predef::Modifiers, exposed: bool) -> R<()> {
        if modifiers.attrs.is_empty() { return Ok(()); }
        let warn_private = self.scope_option("warn.exposeOnPrivate").as_deref() != Some("false");
        let warn_redundant = self.scope_option("warn.redundantExpose").as_deref() != Some("false");
        let has_expose = modifiers.attrs.iter().any(|a| self.attr_named(a, "expose"));
        for attr in &modifiers.attrs {
            let reference = attr.arg(1);
            if !matches!(reference.head_info(), Some(crate::syntax::Info::Orig { .. })) {
                continue;
            }
            let expose = self.attr_named(attr, "expose");
            let no_expose = self.attr_named(attr, "no_expose");
            if expose && warn_private && self.module_file && !self.exporting() {
                self.log_at(&reference, super::log::Severity::Warning,
                    "Redundant `[expose]` attribute, it is meaningful on public definitions only".into())?;
            }
            if !warn_redundant || !(expose || no_expose) { continue; }
            let warning = if !self.module_file {
                Some(if expose { "`@[expose]` has no effect outside a `module` file" }
                    else { "`@[no_expose]` has no effect outside a `module` file" })
            } else if self.exporting() && expose && exposed {
                Some("`@[expose]` has no effect; this declaration would be exposed by default")
            } else if self.exporting() && no_expose && !exposed && !has_expose {
                Some("`@[no_expose]` has no effect; this declaration would not be exposed by default")
            } else {
                None
            };
            if let Some(warning) = warning {
                self.log_at(&reference, super::log::Severity::Warning, warning.into())?;
            }
        }
        Ok(())
    }

    /// Lean's `privateToUserName`: `n` without its `_private.M.0` prefix.
    fn private_to_user_name(&mut self, n: Name) -> Name {
        let parts = self.m.st().names.parts(n);
        let Some(k) = parts.iter().position(|p| matches!(p, crate::name::Part::Num(0))) else { return n };
        let mut out = Name::ANON;
        for &p in &parts[k + 1..] {
            out = self.m.st().names.mk(out, p);
        }
        out
    }

    /// Add a constant realized for an older declaration (an equation lemma Lean makes on demand): later elaboration
    /// of the current declaration sees it, and it is not the command's own, so the gate does not check it.
    pub fn add_realized(&mut self, c: crate::env::Const) {
        use crate::{env::Kind, modules::Exported};
        let exported = match c.kind {
            Kind::Def { hints, .. } => self.aux_export(c.name, AuxKind::Def(hints)),
            Kind::Thm { .. } => self.aux_export(c.name, AuxKind::Thm),
            Kind::Opaque { .. } => self.aux_export(c.name, AuxKind::Opaque),
            Kind::Axiom => self.aux_export(c.name, AuxKind::Axiom),
            _ => self.private_decl_export(c.name).unwrap_or(Exported::AsIs),
        };
        self.m.add_aux(c, exported);
    }

    /// The hints Lean gives a definition it adds with `mkDefinitionValInferringUnsafe` and regular hints:
    /// one more than `getMaxHeight`, the largest height of the regular definitions its value mentions.
    pub fn regular_hints(&self, e: Expr) -> crate::env::Hints {
        crate::env::Hints::Regular(self.max_height(e) + 1)
    }
    /// Lean's `getMaxHeight`.
    pub(super) fn max_height(&self, e: Expr) -> u32 {
        let mut seen = rustc_hash::FxHashSet::default();
        let mut stack = vec![e];
        let mut h = 0;
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            match self.m.st_ref().get(e) {
                // A height override first (`defHeightOverrideExt`).
                E::Const(c, _) if self.height_overrides.contains_key(&c) => h = h.max(self.height_overrides[&c]),
                E::Const(c, _) if self.target_height.is_some_and(|(t, _)| t == c) => h = h.max(self.target_height.unwrap().1),
                // `getMaxHeight` reads the environment as the declaration's context sees it: when exporting, a
                // definition whose body is not exposed is an axiom.
                E::Const(c, _) if !self.exporting() || self.has_exposed_body(c) => {
                    if let Some(crate::env::Kind::Def { hints: crate::env::Hints::Regular(k), .. }) = self.m.const_kind(c) {
                        h = h.max(*k);
                    }
                }
                E::App(f, a) => stack.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
        h
    }

    /// Lean's `evalPrio`: the priority `stx` with its macros expanded (`expandMacros`, which records them), a numeral.
    pub(super) fn priority<T: num_traits::Num>(&mut self, stx: &Syntax) -> R<T> {
        let e = self.expand_term_macros(stx)?;
        let value = (e.kind() == self.k.num).then(|| e.arg(0).atom_val().and_then(super::syntax_cmds::decode_numeral)).flatten();
        match value {
            Some(v) => Ok(v),
            None => self.with_ref(&e, |_| err("unexpected priority")),
        }
    }

    fn lint_open_namespace(&mut self, id: &Syntax, resolved: &[Name]) -> R<()> {
        if !super::lean_meta::in_file_build() || self.scope.ns.is_anon()
            || !matches!(id.head_info(), Some(crate::syntax::Info::Orig { .. }))
        {
            return Ok(());
        }
        let names = Syntax::node(self.k.null, resolved.iter().copied().map(Syntax::ident).collect());
        let stx = Syntax::node(self.k.null, vec![id.clone(), names]);
        self.lean_builtin_command("Leap.lintOpenNamespace", "open namespace linter", false, &stx.to_stx())
    }

    pub(super) fn process_open(&mut self, o: &Syntax) -> R<()> {
        let k = o.kind();
        if k == self.k.open_simple {
            for id in o.arg(0).args() {
                let resolved = self.resolve_namespace_id(id)?;
                self.lint_open_namespace(id, &resolved)?;
                for ns in resolved {
                    std::sync::Arc::make_mut(&mut self.scope.opens).push(OpenDecl::Simple(ns, Vec::new()));
                    self.scope_open(ns);
                }
            }
        } else if k == self.k.open_scoped {
            for id in o.arg(1).args() {
                let resolved = self.resolve_namespace_id(id)?;
                self.lint_open_namespace(id, &resolved)?;
                for ns in resolved {
                    self.scope_open(ns);
                }
            }
        } else if k == self.k.open_only {
            let id = o.arg(0);
            let nss = self.resolve_namespace_id(&id)?;
            self.lint_open_namespace(&id, &nss)?;
            for id in o.arg(2).args() {
                if let Some(x) = id.ident_name() {
                    let full = self.resolve_name_using_namespaces(&nss, id)?;
                    std::sync::Arc::make_mut(&mut self.scope.opens).push(OpenDecl::Explicit(x, full));
                }
            }
        } else if k == self.k.open_hiding {
            let id = o.arg(0);
            let ns = self.resolve_namespace_id(&id)?[0];
            self.lint_open_namespace(&id, &[ns])?;
            // `resolveId` of each hidden name: it must name a declaration of `ns` (an alias included).
            for i in o.arg(2).args() {
                if i.ident_name().is_some() {
                    self.resolve_name_using_namespaces(&[ns], i)?;
                }
            }
            let hidden: Vec<Name> = o.arg(2).args().iter().filter_map(|i| i.ident_name()).collect();
            std::sync::Arc::make_mut(&mut self.scope.opens).push(OpenDecl::Simple(ns, hidden));
            self.scope_open(ns);
        } else if k == self.k.open_renaming {
            let id = o.arg(0);
            let ns = self.resolve_namespace_id(&id)?[0];
            self.lint_open_namespace(&id, &[ns])?;
            for item in o.arg(2).args() {
                if item.kind() == self.k.open_renaming_item {
                    // `resolveId`: the declaration `ns ++ from`, or what it resolves to (an alias).
                    let to = item.arg(2).ident_name().unwrap_or(Name::ANON);
                    let full = self.resolve_name_using_namespaces(&[ns], &item.arg(0))?;
                    std::sync::Arc::make_mut(&mut self.scope.opens).push(OpenDecl::Explicit(to, full));
                }
            }
        }
        Ok(())
    }

    pub(super) fn process_attribute(&mut self, c: &Syntax) -> R<()> {
        let mut idents = Vec::new();
        for i in c.arg(4).args() {
            if i.ident_name().is_some() {
                idents.push(i.clone());
            }
        }
        let mut additions = Vec::new();
        let mut erasures = Vec::new();
        for a in c.arg(2).args() {
            if a.kind() == self.k.attr_instance {
                additions.push(a.clone());
            } else if a.kind() == self.k.erase_attr {
                let Some(attr) = a.arg(1).ident_name() else { continue };
                let attr = self.m.st().names.erase_macro_scopes(attr);
                if self.in_file && self.dependency_attribute(attr).is_none() {
                    let msg = self.msg(crate::md!["unknown attribute [", crate::meta::msg_data::MsgData::Name(attr), "]"]);
                    self.log_at(a, super::log::Severity::Error, msg)?;
                } else {
                    erasures.push(attr);
                }
            }
        }
        let additions = self.elab_attr_instances(&additions)?;
        if self.in_file {
            let global = additions.iter().find(|a| !a.arg(0).has_atom("local"));
            for ident in &idents {
                let decl = self.attribute_target(ident)?;
                let before = self.aux_decls.len();
                self.realize_reserved(decl)?;
                self.commit_aux_since(before)?;
                self.publish_pending_entries();
                // `elabAttr`: the declaration is a dependency, exported unless it is private or every attribute local.
                let exporting = !self.m.st_ref().names.is_private(decl) && global.is_some();
                self.with_exporting(exporting, |me| me.record_extra_mod_use_from_decl(decl, false))?;
                // `applyAttributesCore` suppresses deprecation warnings if the target is deprecated or being deprecated.
                let deprecated = additions.iter().any(|a| self.attr_named(a, "deprecated")) || self.is_deprecated_decl(decl)?;
                self.with_deprecation_context(deprecated, |me| {
                    for attr in &additions {
                        // Each handler runs in the environment its preceding handlers leave.
                        let before = me.aux_decls.len();
                        me.with_aux_name_base(decl, |me| me.apply_attr(decl, attr))?;
                        me.commit_aux_since(before)?;
                        me.publish_pending_entries();
                    }
                    Ok(())
                })?;
                for &attr in &erasures {
                    self.erase_attribute(decl, attr, ident)?;
                }
                // An imported declaration given a non-local attribute: its uses depend on this module too.
                if self.m.module_of(decl).is_some()
                    && let Some(kind) = global.and_then(|a| self.elab_attr_name(a))
                {
                    self.record_indirect_mod_use(kind, decl);
                }
            }
            return Ok(());
        }
        let targets: Vec<Vec<Name>> = idents.iter().map(|ident| self.attribute_target(ident).map(|d| vec![d])).collect::<R<_>>()?;
        for a in &additions {
            let local = a.arg(0).has_atom("local") || a.arg(0).has_atom("scoped");
            let attr = a.arg(1);
            let name = attr.head_token(&self.m.st().names);
            let red = match name.as_str() {
                "instance" => {
                    if local {
                        let prio = self.instance_priority(&attr)?;
                        for &n in targets.iter().flatten() {
                            self.scope_instance_event(crate::info::InstanceScopeAction::Local(n, prio.clone()));
                        }
                    }
                    continue;
                }
                "irreducible" => Red::Irreducible,
                "reducible" => Red::Reducible,
                "semireducible" => Red::Semireducible,
                "instance_reducible" => Red::InstanceReducible,
                "implicit_reducible" => Red::ImplicitReducible,
                _ => continue,
            };
            if local {
                for &n in targets.iter().flatten() {
                    self.scope_reducibility(n, red);
                }
            }
        }
        for &attr in &erasures {
            for (ident, decls) in idents.iter().zip(&targets) {
                for &decl in decls {
                    self.erase_attribute(decl, attr, ident)?;
                }
            }
        }
        Ok(())
    }

    /// Lean's `addConstInfo`: the constant `c` at its level parameters, elaborated at `stx` in the empty local context.
    pub(super) fn add_const_info(&mut self, stx: &Syntax, c: Name) -> R<()> {
        if !self.info.enabled {
            return Ok(());
        }
        let Some(k) = self.m.find(c) else {
            return self.with_ref(stx, |me| Err(Ex::error(me.unknown_constant(c))));
        };
        let lparams = k.lparams.clone();
        let us: Vec<_> = lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let e = self.m.st().cnst(c, &us);
        self.add_term_info(stx, e, None, Some(crate::meta::Ctx::default()), super::info_tree::Elaborator::Anonymous, false);
        Ok(())
    }

    /// `elabAttr`'s declaration of the identifier `ident`: `realizeGlobalConstWithInfos`, else a builtin simproc of
    /// that name (so that `attribute [-simp]` can disable one), else `throwUnknownConstantAt`; then
    /// `ensureNonAmbiguous`.
    fn attribute_target(&mut self, ident: &Syntax) -> R<Name> {
        let decls = match self.realize_global_const(ident).and_then(|decls| {
            for &d in &decls {
                self.add_const_info(ident, d)?;
            }
            Ok(decls)
        }) {
            Ok(decls) => decls,
            Err(ex) if !ex.is_error() => return Err(ex),
            Err(_) => {
                let n = ident.ident_name().unwrap_or(Name::ANON);
                let name = self.m.st().names.erase_macro_scopes(n);
                if !self.is_builtin_simproc_decl(name) {
                    return self.with_ref(ident, |me| Err(Ex::error(me.unknown_constant(name))));
                }
                vec![name]
            }
        };
        match decls[..] {
            [d] => Ok(d),
            _ => {
                let id = self.text(ident);
                let names = &self.m.st_ref().names;
                let cs: Vec<String> = decls.iter().map(|&d| names.display(d)).collect();
                self.with_ref(ident, |_| err(format!("ambiguous identifier `{id}`, possible interpretations: [{}]", cs.join(", "))))
            }
        }
    }

    fn erase_attribute(&mut self, decl: Name, attr: Name, ident: &Syntax) -> R<()> {
        match self.m.st_ref().names.display(attr).as_str() {
            "simp" => {
                // The simp attribute's `erase`: a simproc's attribute erased, else the declaration from the set.
                if self.is_simproc_decl(decl)? {
                    if self.in_file {
                        self.with_ref(ident, |me| me.lean_meta_erase_attribute(decl, attr, ident))?;
                    } else {
                        self.scope.simproc_erasures.push((decl, true), self.m.local_entry_layer());
                    }
                } else {
                    let (simp, depth) = (self.m.n("simp"), self.scopes.len());
                    let origins = self.with_simp_scope(|scope| self.m.simp_set(simp).and_then(|s| s.erase_origins(decl, scope)));
                    if let Some(origins) = origins {
                        self.m.erase_simp(simp, origins, depth);
                        // Lean code's `getSimpTheorems` reads the extension state the attribute's `erase` modifies.
                        self.lean_meta_erase_local_simp(simp, decl)?;
                    } else {
                        let key = self.m.st_ref().names.display(decl);
                        self.log_at(ident, super::log::Severity::Warning, format!("`{key}` does not have the `[simp]` attribute").into())?;
                    }
                }
            }
            "instance" => self.scope_instance_event(crate::info::InstanceScopeAction::Erase(decl)),
            "ext" => self.with_ref(ident, |me| me.erase_ext(decl, ident))?,
            _ => {
                self.attr_erased = true;
                if self.in_file {
                    self.with_ref(ident, |me| me.lean_meta_erase_attribute(decl, attr, ident))?;
                }
            }
        }
        Ok(())
    }

    /// `elabVariable`'s unique names of the new variables, after their elaboration: `withFreshMacroScope <|
    /// addMacroScope` of each one's name (anonymous for `[C]`), in the command's quotation context.
    pub(super) fn variable_uids(&mut self, vars: &mut [Var]) {
        for v in vars {
            let n = if v.anonymous { Name::ANON } else { v.name };
            let k = self.fresh_macro_scope();
            v.uid = self.add_scope(n, k);
        }
    }

    /// The variables of the binder `b`, one of the scope's `varDecls`, added to `vars`, their unique names (`uid`)
    /// left to the caller.
    pub(super) fn add_variable(&mut self, vars: &mut Vec<Var>, b: &Syntax) -> R<()> {
        // `[C]`: Lean keeps the binder as written, and each declaration that elaborates it names it afresh
        // (`expandOptIdent`).
        let anonymous = b.kind() == self.k.inst_binder && b.arg(1).nargs() == 0;
        if anonymous {
            // Named by each elaboration (`local_name`), not here.
            vars.push(Var { name: Name::ANON, uid: Name::ANON, bi: BI::Inst, ty: b.arg(2), anonymous, tactic: None });
            return Ok(());
        }
        let first = vars.len();
        for v in self.binder_views(b)? {
            let tactic = v.tactic.map(|t| (first, t));
            vars.push(Var { name: v.id, uid: Name::ANON, bi: v.bi, ty: v.ty, anonymous, tactic });
        }
        Ok(())
    }

    /// The section variables of the scope's `varDecls` with their `varUIds`, in order.
    pub(super) fn vars_of_decls(&mut self, decls: &[Syntax], uids: &[Name]) -> R<Vec<Var>> {
        let mut vars = Vec::new();
        for b in decls {
            self.add_variable(&mut vars, b)?;
        }
        for (v, &u) in vars.iter_mut().zip(uids) {
            v.uid = u;
        }
        Ok(vars)
    }

    /// Lean's `typelessBinder?`: the identifiers (or holes) and annotation of `(xs)`, `{xs}`, `⦃xs⦄` or `[x]`.
    fn typeless_binder(&self, b: &Syntax) -> Option<(Vec<Syntax>, BI)> {
        let k = b.kind();
        if k == self.k.inst_binder {
            return (b.arg(1).nargs() == 0 && b.arg(2).is_ident()).then(|| (vec![b.arg(2)], BI::Inst));
        }
        let bi = if k == self.k.explicit_binder {
            if b.arg(3).nargs() != 0 { return None }
            BI::Default
        } else if k == self.k.implicit_binder {
            BI::Implicit
        } else if k == self.k.strict_implicit_binder {
            BI::StrictImplicit
        } else {
            return None;
        };
        (b.arg(2).nargs() == 0).then(|| (b.arg(1).args().to_vec(), bi))
    }

    /// The binder of the one identifier `id` with annotation `bi` and type `ty` (`mkBinder`): `($id : $ty)`,
    /// `{$id : $ty}`, `{{$id : $ty}}` or `[$id : $ty]`.
    fn single_binder(&self, id: &Syntax, bi: BI, ty: Option<&Syntax>) -> Syntax {
        let null = |xs: Vec<Syntax>| Syntax::node(self.k.null, xs);
        let ty_spec = || null(ty.map(|t| vec![Syntax::atom(":"), t.clone()]).unwrap_or_default());
        match bi {
            BI::Default => Syntax::node(self.k.explicit_binder, vec![Syntax::atom("("), null(vec![id.clone()]), ty_spec(), null(vec![]), Syntax::atom(")")]),
            BI::Implicit => Syntax::node(self.k.implicit_binder, vec![Syntax::atom("{"), null(vec![id.clone()]), ty_spec(), Syntax::atom("}")]),
            BI::StrictImplicit => Syntax::node(self.k.strict_implicit_binder, vec![Syntax::atom("{{"), null(vec![id.clone()]), ty_spec(), Syntax::atom("}}")]),
            BI::Inst => Syntax::node(self.k.inst_binder, vec![Syntax::atom("["), null(vec![id.clone(), Syntax::atom(":")]),
                ty.cloned().expect("an instance binder's type"), Syntax::atom("]")]),
        }
    }

    /// Lean's `replaceBinderAnnotation` for the `variable` binder `binder`: a typeless binder naming variables of the
    /// scope updates their annotation in `varDecls` (each binder holding one is split into one binder per identifier),
    /// and the identifiers it does not name are the residue it returns; any other binder is returned as it is.
    pub(super) fn replace_binder_annotation(&mut self, binder: &Syntax) -> R<Vec<Syntax>> {
        let Some((mut binder_ids, bi)) = self.typeless_binder(binder) else { return Ok(vec![binder.clone()]) };
        let contains = |ids: &[Syntax], id: &Syntax| id.is_ident() && ids.iter().any(|i| i.ident_name() == id.ident_name());
        let initial = binder_ids.len();
        let decls = self.scope.var_decls.clone();
        let mut new_rev: Vec<Syntax> = Vec::new();
        let mut modified = false;
        // In reverse, to respect shadowing.
        for decl in decls.iter().rev() {
            let k = decl.kind();
            let (ids, ty, bi2): (Vec<Syntax>, Option<Syntax>, BI) = if k == self.k.explicit_binder {
                let ids = decl.arg(1).args().to_vec();
                if decl.arg(3).nargs() != 0
                    && let Some(id) = binder_ids.iter().find(|b| contains(&ids, b))
                {
                    return self.with_ref(id, |_| err("cannot update binder annotation of variables with default values/tactics"));
                }
                (ids, (decl.arg(2).nargs() > 0).then(|| decl.arg(2).arg(1)), BI::Default)
            } else if k == self.k.implicit_binder || k == self.k.strict_implicit_binder {
                let bi2 = if k == self.k.implicit_binder { BI::Implicit } else { BI::StrictImplicit };
                (decl.arg(1).args().to_vec(), (decl.arg(2).nargs() > 0).then(|| decl.arg(2).arg(1)), bi2)
            } else if k == self.k.inst_binder && decl.arg(1).nargs() > 0 {
                (vec![decl.arg(1).arg(0)], Some(decl.arg(2)), BI::Inst)
            } else {
                new_rev.push(decl.clone());
                continue;
            };
            if bi == bi2 {
                if let Some(id) = binder_ids.iter().find(|b| contains(&ids, b)) {
                    return self.with_ref(id, |_| err("redundant binder annotation update"));
                }
                new_rev.push(decl.clone());
            } else if binder_ids.iter().all(|b| !contains(&ids, b)) {
                new_rev.push(decl.clone());
            } else {
                for id in ids.iter().rev() {
                    let found = binder_ids.iter().position(|b| b.is_ident() && b.ident_name() == id.ident_name());
                    match found {
                        Some(i) => {
                            binder_ids.remove(i);
                            modified = true;
                            if bi == BI::Inst {
                                use crate::meta::msg_data::MsgData;
                                let error = |cause: MsgData| crate::md![
                                    "cannot update binder annotation of variable `", MsgData::Syntax(id.clone()),
                                    "` to instance implicit:\n", cause,
                                ];
                                let Some(t) = &ty else {
                                    return self.with_ref(binder, |me| me.throw_msg(error("variable was originally declared without an explicit type".into())));
                                };
                                // The new binder elaborated, to make sure it is valid as instance implicit.
                                let b = self.single_binder(id, bi, Some(t));
                                let mut vars = self.scope.vars.clone();
                                self.add_variable(&mut vars, &b)?;
                                let saved = self.save_elab();
                                let before = self.aux_decls.len();
                                let lctx = self.m.lctx();
                                let r = self.with_command_aux_names(|me| me.elab_section_vars(&vars, vars.len()));
                                self.m.set_lctx(lctx);
                                if let Err(e) = r {
                                    self.restore_elab(&saved);
                                    let cause = match e.into_error() {
                                        Ok(msg) => MsgData::Captured(msg),
                                        Err(e) if e.is_runtime() => return Err(e),
                                        Err(e) => self.ex_text(&e).into(),
                                    };
                                    return self.with_ref(binder, |me| me.throw_msg(error(cause)));
                                }
                                self.publish_aux_decls_from(before)?;
                            }
                            new_rev.push(self.single_binder(id, bi, ty.as_ref()));
                        }
                        None => new_rev.push(self.single_binder(id, bi2, ty.as_ref())),
                    }
                }
            }
        }
        if modified {
            new_rev.reverse();
            self.scope.var_decls = new_rev;
        }
        if binder_ids.len() == initial {
            return Ok(vec![binder.clone()]);
        }
        binder_ids.iter().map(|id| match bi {
            BI::Inst => err("unsupported syntax"),
            _ => Ok(self.single_binder(id, bi, None)),
        }).collect()
    }

    /// The section variables' types as `runTermElabM` elaborates them, on the command's name generator: a tactic
    /// default's syntax declared for each binder, outside an exporting context.
    pub(super) fn section_var_types(&mut self, vars: &[Var]) -> R<Vec<Syntax>> {
        let exporting = self.replace_exporting(false);
        let r = self.section_var_types_core(vars);
        self.set_exporting(exporting);
        r
    }

    /// Publish the auxiliary declarations queued since `before` (`aux_decls[before..]`) into the command's
    /// environment, as `runTermElabM` does for `variable`, `example`, and `replaceBinderAnnotation`.
    pub(super) fn publish_aux_decls_from(&mut self, before: usize) -> R<()> {
        let made: Vec<AuxDecl> = self.aux_decls.drain_from(before).collect();
        for a in made {
            let kind = a.const_kind(a.value);
            let c = crate::env::Const { name: a.name, lparams: a.lparams, ty: a.ty, kind, unsafe_: a.unsafe_ };
            if let Some(axiom) = a.kernel_replacement {
                self.publish_decl(c, a.exported, Some(*axiom), a.check_limit)?;
            } else {
                self.add_derived(c, a.exported, &[])?;
                self.apply_aux_limit(a.name, a.check_limit);
            }
        }
        Ok(())
    }

    /// `f` on the command's declaration name generator (prefix `_private.M.0`), where a command names auxiliary
    /// declarations outside any declaration's `withDeclName`; its index carried to the rest of the file.
    pub(crate) fn with_command_aux_names<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let command_prefix = self.mk_private_name(Name::ANON);
        if self.aux_name_base == command_prefix && self.aux_name_parents.is_empty() {
            return f(self);
        }
        let idx = self.command_aux_name_idx;
        let saved = (
            std::mem::replace(&mut self.aux_name_base, command_prefix),
            std::mem::replace(&mut self.aux_name_idx, idx),
            std::mem::take(&mut self.aux_name_parents),
        );
        let r = f(self);
        self.command_aux_name_idx = self.aux_name_idx;
        (self.aux_name_base, self.aux_name_idx, self.aux_name_parents) = saved;
        r
    }

    fn section_var_types_core(&mut self, vars: &[Var]) -> R<Vec<Syntax>> {
        let r = (|| {
            let mut declared: Vec<(usize, Name)> = Vec::new();
            let mut out = Vec::new();
            for v in vars {
                let Some((group, tac)) = &v.tactic else {
                    out.push(v.ty.clone());
                    continue;
                };
                let mut d = declared.iter().find(|(g, _)| g == group).map(|&(_, n)| n);
                let ty = self.binder_type(&v.ty, &Some(tac.clone()), &mut d)?;
                if let Some(n) = d && !declared.iter().any(|(g, _)| g == group) {
                    declared.push((*group, n));
                }
                out.push(ty);
            }
            Ok(out)
        })();
        r
    }

    /// `runTermElabM`'s section variables: their tactic defaults declared, then `elabBinders` of each (its name by
    /// `expandOptIdent`, then its type), under `withAutoBoundImplicit`; the locals and the auto-bound implicits.
    /// `runTermElabM`'s section variables `vars`: the messages elaborating `vars[..kept]` logs are dropped
    /// (`Core.resetMessageLog`), the `variable` commands that declared them having logged them.
    pub(super) fn elab_section_vars(&mut self, vars: &[Var], kept: usize) -> R<(Vec<Expr>, Vec<Expr>)> {
        let var_tys = self.section_var_types(vars)?;
        let messages = self.messages.clone();
        let (existing, added) = vars.split_at(kept);
        let (existing_types, added_types) = var_tys.split_at(kept);
        let push = |me: &mut Self, vars: &[Var], types: &[Syntax]| -> R<Vec<Expr>> {
            let mut xs = Vec::with_capacity(vars.len());
            for (v, ty) in vars.iter().zip(types) {
                let n = v.local_name(me);
                let t = me.elab_type(ty)?;
                me.check_binder_annotation(v.bi, t, ty)?;
                me.synthesize(Postpone::Yes)?;
                xs.push(me.m.push_local(n, t, None, v.bi, false));
            }
            Ok(xs)
        };
        let (mut xs, mut autos) = self.with_auto_bound(|me| {
            let xs = push(me, existing, existing_types)?;
            me.synthesize(Postpone::No)?;
            Ok(xs)
        })?;
        self.messages = messages;
        if !added.is_empty() {
            // `elabVariable`: the new binders have their own auto-bound scope. Its `withSynthesize`
            // runs the postponed elaborators after that scope has been left.
            let (more, more_autos) = self.with_synthesize(|me| {
                me.with_auto_bound(|me| push(me, added, added_types))
            })?;
            xs.extend(more);
            autos.extend(more_autos);
        }
        Ok((xs, autos))
    }

    /// Elaborate a declaration of the corpus.
    pub(crate) fn elab_declaration(&mut self, stx: &Syntax, vars: &[Var]) -> R<Elaborated> {
        self.decl_short = Name::ANON;
        std::sync::Arc::make_mut(&mut self.aux_rec_decls).clear();
        self.section_fvars.clear();
        self.decl_doc_lctx = None;
        self.let_recs_to_lift.clear();
        self.target_height = None;
        let d = stx.arg(1);
        let k = d.kind();
        let kind = if k == self.k.theorem {
            DeclKind::Theorem
        } else if k == self.k.definition {
            DeclKind::Def
        } else if k == self.k.abbrev {
            DeclKind::Abbrev
        } else if k == self.k.instance {
            DeclKind::Instance
        } else if k == self.k.opaque {
            DeclKind::Opaque
        } else {
            return err("unsupported declaration kind");
        };
        let (decl_id, sig, val) = match kind {
            DeclKind::Instance => (d.arg(3).arg(0), d.arg(4), d.arg(5)),
            // `opaque id sig (:= val)?`.
            DeclKind::Opaque => (d.arg(1), d.arg(2), if d.arg(3).nargs() > 0 { d.arg(3).arg(0) } else { Syntax::missing() }),
            _ => (d.arg(1), d.arg(2), d.arg(3)),
        };
        let unsafe_ = stx.arg(0).arg(5).nargs() > 0;
        self.decl_short = if let Some(id) = decl_id.arg(0).ident_name() {
            self.short_decl_name(&decl_id, id, stx.arg(0).arg(3).has_atom("protected"))?
        } else {
            // The corpus supplies the expanded target name for an anonymous instance.
            let user = self.private_to_user_name(self.decl_name);
            let (base, scopes) = self.split_macro_scopes(user);
            let part = self.m.st_ref().names.part(base);
            let short = self.m.st().names.mk(Name::ANON, part);
            self.review(short, scopes)
        };
        let header_ref = self.header_ref(&d);
        self.check_not_section_var(&header_ref, self.decl_short)?;
        self.level_names = self.scope.univs.clone();

        let mods = stx.arg(0);
        let mut attrs = self.elab_attr_instances(mods.arg(1).arg(0).arg(1).args())?;
        if !self.in_example {
            self.mark_defeq_syntax(&val, &mut attrs);
        }
        self.m.set_reducibility_scope(self.scope.red_scope.shared());
        let termination = self.termination_hints(&val)?;
        let modifiers = super::predef::Modifiers {
            compute_kind: self.decl_compute_kind(&mods, kind),
            unsafe_,
            partial: mods.has_atom("partial"),
            nonrec: mods.has_atom("nonrec"),
            attrs,
            doc: (mods.arg(0).nargs() > 0).then(|| mods.arg(0).arg(0)),
        };
        // Lean's `elabMutualDef` tags a `meta` or `noncomputable` definition before elaborating it.
        self.mark_compute_kind(self.decl_name, modifiers.compute_kind);
        let abbrev = matches!(kind, DeclKind::Abbrev);
        let private_exports = (kind == DeclKind::Theorem && self.m.opts().private_in_public).then(|| self.scope.options.clone());
        let r = self.elab_decl_core(kind, &d, &sig, &val, unsafe_, vars, &decl_id, termination, modifiers);
        if let Some(options) = private_exports {
            self.scope.options = options;
            self.m.opts_mut().private_in_public = true;
        }
        // `mkDefViewOfAbbrev`'s `@[inline]`, an attribute after the declaration's own.
        if abbrev {
            self.set_inline_attr(self.decl_name, 0);
        }
        r
    }

    /// Lean's `withAuxDecl` binds the function without registering it as a local instance.
    pub(super) fn push_fun_local(&mut self, short: Name, full: Name, ty: Expr) -> u32 {
        let f = self.m.push_local_raw(short, ty, None, BI::Default);
        let id = self.m.fvar_id(f);
        self.register_aux_decl(id, full);
        id
    }

    /// Lean's `declValToTerminationHint` and `elabTerminationHints`: the `termination_by` and `decreasing_by` of a
    /// declaration's body.
    pub(super) fn termination_hints(&mut self, val: &Syntax) -> R<super::predef::TerminationHints> {
        let suffix = if val.kind() == self.k.decl_val_simple {
            val.arg(2)
        } else if val.kind() == self.k.decl_val_eqns {
            val.arg(0).arg(1)
        } else {
            return Ok(super::predef::TerminationHints::none());
        };
        self.termination_suffix(&suffix)
    }

    /// Lean's `elabTerminationHints` on a `Termination.suffix`.
    pub(super) fn termination_suffix(&mut self, suffix: &Syntax) -> R<super::predef::TerminationHints> {
        let suffix = suffix.clone();
        let mut h = super::predef::TerminationHints::none();
        h.ref_ = suffix.clone();
        let t = suffix.arg(0).arg(0);
        if !t.is_missing() {
            let tk = t.kind();
            if tk == self.k.termination_by {
                let vars_stx = t.arg(2);
                let vars: Vec<Syntax> = if vars_stx.nargs() > 0 { vars_stx.arg(0).args().to_vec() } else { Vec::new() };
                if vars_stx.nargs() > 0 && vars.is_empty() {
                    return self.with_ref(&t, |el| el.throw_msg("no extra parameters bounds, please omit the `=>`".into()));
                }
                h.by = Some(super::predef::TerminationBy { ref_: t.clone(), structural: t.arg(1).nargs() > 0, vars, body: t.arg(3) });
            } else if tk == self.k.termination_by_q {
                h.by_q = Some(t.clone());
            } else {
                h.partial_fixpoint = Some(t.clone());
            }
        }
        let d = suffix.arg(1).arg(0);
        if !d.is_missing() {
            h.decreasing_by = Some(d);
        }
        Ok(h)
    }

    /// `f` with the body `val`'s `by` block, if it is one without `where` declarations, run incrementally (Lean's
    /// `mkTacTask` of `getBodyTerm?`).
    fn with_incremental_body<T>(&mut self, val: &Syntax, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let by = (val.kind() == self.k.decl_val_simple && val.arg(3).nargs() == 0 && val.arg(1).kind() == self.k.by_tactic).then(|| val.arg(1));
        let saved = std::mem::replace(&mut self.incremental_by, by);
        let r = f(self);
        self.incremental_by = saved;
        r
    }

    /// Lean's `check` in `elabHeaders`, under the header's reference: the modifiers a theorem and a `partial`
    /// definition allow, and in a `mutual` block agreement with the `first` header.
    pub(super) fn check_def_header(&mut self, header_ref: &Syntax, new: &HeaderCheck, first: Option<&HeaderCheck>) -> R<()> {
        use super::predef::ComputeKind::{Meta, Noncomputable};
        let noncomputable = new.compute == Noncomputable;
        let msg = if new.theorem && new.unsafe_ {
            "'unsafe' theorems are not allowed".to_string()
        } else if new.theorem && new.partial {
            "'partial' theorems are not allowed, 'partial' is a code generation directive".to_string()
        } else if new.theorem && new.compute == Meta {
            "'meta' theorems are not allowed, 'meta' is a code generation directive".to_string()
        } else if new.theorem && noncomputable {
            "'theorem' subsumes 'noncomputable', code is not generated for theorems".to_string()
        } else if noncomputable && new.partial {
            "'noncomputable partial' is not allowed".to_string()
        } else if new.partial && new.unsafe_ {
            "'unsafe' subsumes 'partial'".to_string()
        } else if let Some(first) = first {
            // `checkModifiers` and `checkKinds`.
            let mismatch = if new.levels != first.levels {
                "universe parameters mismatch"
            } else if new.unsafe_ != first.unsafe_ {
                "cannot mix unsafe and safe definitions"
            } else if noncomputable != (first.compute == Noncomputable) {
                "cannot mix computable and non-computable definitions"
            } else if new.partial != first.partial {
                "cannot mix partial and non-partial definitions"
            } else if new.example != first.example {
                "cannot mix examples and definitions"
            } else if new.theorem != first.theorem {
                "cannot mix theorems and definitions"
            } else {
                return Ok(());
            };
            format!("invalid mutually recursive definitions, {mismatch}")
        } else {
            return Ok(());
        };
        self.with_ref(header_ref, |_| err(msg))
    }

    /// `elabMutualDef`'s `catch ex => logException ex` around the bodies (`elabFunValues`): an error or an abort is
    /// logged, and each value becomes a `sorry` of its header at its name; runtime errors and the other exceptions
    /// propagate.
    pub(super) fn log_fun_values_failure(&mut self, ex: crate::meta::Ex) -> R<()> {
        if ex.is_error() || ex.is_abort() || ex.is_abort_term() || ex.is_abort_tactic() {
            self.log_exception(ex)
        } else {
            Err(ex)
        }
    }

    /// `Term.expandDeclId` under `reference`: no section variable has the declaration's short name `short`.
    pub(super) fn check_not_section_var(&mut self, reference: &Syntax, short: Name) -> R<()> {
        if !self.scope.vars.iter().any(|v| v.name == short) {
            return Ok(());
        }
        let msg = format!("invalid declaration name `{}`, there is a section variable with the same name", self.m.st_ref().names.display(short));
        self.with_ref(reference, |_| err(msg))
    }

    /// Lean's `DefView.headerRef`: the keyword, name and signature of the declaration `d`.
    pub(super) fn header_ref(&self, d: &Syntax) -> Syntax {
        // `stx.getArgs[*...n]`, as many as a partial (error-recovered) declaration has.
        let n = if d.kind() == self.k.instance { 5 } else if d.kind() == self.k.example { 2 } else { 3 };
        Syntax::node(self.k.null, d.args()[..n.min(d.nargs())].to_vec())
    }

    /// Lean's `cleanupOfNat` on an instance's type: `OfNat T (OfNat.ofNat Nat n _)` as `OfNat T n`.
    fn cleanup_of_nat(&mut self, e: Expr) -> Expr {
        let (of_nat, of_nat_of_nat, nat) = (self.m.n("OfNat"), self.m.n("OfNat.ofNat"), self.m.n("Nat"));
        if !self.mentions_any(e, &[of_nat]) {
            return e;
        }
        self.m.st().replace(e, &mut |st, x, _| {
            let (h, args) = st.app_args(x);
            if st.const_name(h) != Some(of_nat) || args.len() != 2 {
                return None;
            }
            let (g, lit) = st.app_args(args[1]);
            if st.const_name(g) != Some(of_nat_of_nat) || lit.len() != 3 || !st.is_const_of(lit[0], nat) {
                return None;
            }
            let t = st.app(h, args[0]);
            Some(st.app(t, lit[1]))
        })
    }

    /// Lean's `declValToTerm`: the body, `declValEqns` as `@fun x₁ … xₙ => match x₁, …, xₙ with alts`; an
    /// `opaque` without one is `default_or_ofNonempty%` (`mkDefViewOfOpaque`).
    fn decl_value_term(&mut self, kind: DeclKind, val: &Syntax, unsafe_: bool, header: Expr) -> R<Syntax> {
        Ok(if kind == DeclKind::Opaque && val.is_missing() {
            let unsafe_ = if unsafe_ { vec![Syntax::atom("unsafe")] } else { Vec::new() };
            Syntax::node(self.k.default_or_of_nonempty, vec![Syntax::atom("default_or_ofNonempty%"), Syntax::node(self.k.null, unsafe_)])
        } else if val.kind() == self.k.decl_val_simple {
            // `expandWhereDeclsOpt`.
            if val.arg(3).nargs() > 0 { self.expand_where_decls(&val.arg(3).arg(0), val.arg(1)) } else { val.arg(1) }
        } else if val.kind() == self.k.decl_val_eqns {
            self.expand_match_alts_where_decls(&val.arg(0), header)?
        } else if val.kind() == self.k.where_struct_inst {
            self.expand_where_struct_inst(&val)?
        } else {
            return err("unsupported declaration body");
        })
    }

    /// The body elaboration of Lean's `elabFunValues`, with the header's parameters in scope.
    pub(super) fn elab_fun_value(&mut self, kind: DeclKind, val: &Syntax, unsafe_: bool, header: Expr, ty: Expr) -> R<Expr> {
        let ty = self.m.instantiate_mvars(ty);
        let body = self.decl_value_term(kind, val, unsafe_, header)?;
        if kind == DeclKind::Theorem && self.m.opts().proof_as_sorry && self.m.find(self.m.k().sorry_ax).is_some() {
            return self.mk_sorry(ty, false);
        }
        // Retain the instantiated body for consumers of the info tree.
        self.with_incremental_body(val, |me| me.with_body_info(&body, |me| {
            me.with_public_def_view(|me| {
                let value = me.elab_ensuring(&body, Some(ty))?;
                me.synthesize(Postpone::No)?;
                Ok(me.m.instantiate_mvars(value))
            })
        }))
    }

    /// In an exporting scope, elaborate public headers and exposed bodies with only exposed definitions reducible.
    pub(super) fn with_public_def_view<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let view = if self.module_file && self.exporting() { self.m.enter_public_view() } else { None };
        let result = f(self);
        self.m.leave_view(view);
        result
    }

    /// `elabFunValues` checks the inferred type of a public definition elaborated in the private scope.
    pub(super) fn check_inferred_def_type(&mut self, decl_id: &Syntax, ty: Expr) -> R<()> {
        if !self.module_file || self.exporting() || self.in_example || self.m.st_ref().names.is_private(self.decl_name) {
            return Ok(());
        }
        let view = self.m.enter_view(true);
        let result = self.with_ref(decl_id, |me| {
            let ty = me.m.instantiate_mvars(ty);
            me.m.check(ty)
        });
        self.m.leave_view(view);
        result
    }

    fn elab_decl_core(&mut self, kind: DeclKind, decl: &Syntax, sig: &Syntax, val: &Syntax, unsafe_: bool, vars: &[Var], decl_id: &Syntax, termination: super::predef::TerminationHints, modifiers: super::predef::Modifiers) -> R<Elaborated> {
        self.with_section_vars(vars, |me, var_fvars| {
            me.elab_decl_with_section_vars(kind, decl, sig, val, unsafe_, vars, decl_id, termination, modifiers, var_fvars)
        })
    }

    /// `elabHeaders` elaborates a hole at the declaration value's reference when the result type is omitted.
    pub(super) fn elab_def_header_type(&mut self, ty: Option<&Syntax>, value: &Syntax) -> R<Expr> {
        match ty {
            Some(ty) => self.elab_type(ty),
            None => {
                let token = Syntax::with_info(crate::syntax::Node::Atom("_".into()), value.synth_info());
                let hole = Syntax::node(self.k.hole, vec![token]);
                self.elab_type(&hole)
            }
        }
    }

    /// Lean's `runTermElabM` runs the declaration inside the successful
    /// `withAutoBoundImplicit` pass for its section variables.
    pub(super) fn with_section_vars<T>(&mut self, vars: &[Var], f: impl FnOnce(&mut Self, Vec<Expr>) -> R<T>) -> R<T> {
        let auto_implicit = self.m.opts().auto_implicit;
        // Under `elabDeclaration`'s `withExporting (isExporting := scope.isPublic)`, before the declaration's own view.
        let (var_fvars, var_autos) = self.with_exporting(self.scope.public, |me| me.elab_section_vars(vars, vars.len()))?;
        let depth = if auto_implicit { var_autos.len() + 1 } else { 0 };
        self.with_section_depth(depth, |me| {
            let var_fvars = me.add_auto_bound_inferring_names(var_autos, var_fvars, &mut [])?;
            f(me, var_fvars)
        })
    }

    fn with_section_depth<T>(&mut self, depth: usize, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        if depth == 0 {
            f(self)
        } else {
            self.with_inc_rec_depth(|me| me.with_section_depth(depth - 1, f))
        }
    }

    fn elab_decl_with_section_vars(&mut self, kind: DeclKind, decl: &Syntax, sig: &Syntax, val: &Syntax, unsafe_: bool, vars: &[Var], decl_id: &Syntax, termination: super::predef::TerminationHints, mut modifiers: super::predef::Modifiers, var_fvars: Vec<Expr>) -> R<Elaborated> {
        // `expandDeclId` inside `runTermElabM`: the declaration's own universes after the scope's and those the section
        // variables bound.
        self.scope_level_names = self.level_names.clone();
        self.add_decl_univs(decl_id)?;
        self.section_fvars = vars.iter().map(|v| v.uid).zip(var_fvars[var_fvars.len() - vars.len()..].iter().copied()).collect();
        self.decl_doc_lctx = Some((self.m.lctx(), self.reset_generation));
        // Header (Lean's `elabHeaders`).
        let binders: Vec<Syntax> = sig.arg(0).args().to_vec();
        let ty_spec = sig.arg(1);
        let ty_stx = if ty_spec.kind() == self.k.type_spec {
            Some(ty_spec.arg(1))
        } else if ty_spec.nargs() > 0 {
            Some(ty_spec.arg(0).arg(1))
        } else {
            None
        };
        // The header under `withDeclName`: a fresh name generator.
        let decl_name = self.decl_name;
        let header_ref = self.header_ref(decl);
        let short = [self.decl_short];
        let (((binder_ids, bfvars), ty), autos) = self.with_public_def_view(|me| {
            me.with_reuse_context(&header_ref, |me| me.with_deprecation_attrs(&modifiers.attrs, |me| me.with_aux_name_base(decl_name, |me| me.with_auto_bound_forbidding(&short, |me| me.elab_binders_ex_then(&binders, |me, xs| {
                let (binder_ids, bfvars): (Vec<Syntax>, Vec<Expr>) = xs.into_iter().unzip();
                let ty = me.elab_def_header_type(ty_stx.as_ref(), val)?;
                me.register_def_type_error(ty, decl, ty_stx.as_ref(), kind);
                me.synthesize(Postpone::No)?;
                Ok(((binder_ids, bfvars), ty))
            })))))
        })?;
        let mut ty = ty;
        let mut bfvars = self.add_auto_bound_inferring_names(autos, bfvars, std::slice::from_mut(&mut ty))?;
        // The type is bound as it is: `elimMVarDeps` applies what its metavariables were assigned to by beta alone,
        // so that a `let` there stays around the value (`(let f := v; fun h => b) h`), as in Lean.
        if kind == DeclKind::Instance {
            let whole = self.m.instantiate_mvars(ty);
            let clean = self.cleanup_of_nat(whole);
            if clean != whole {
                ty = clean;
            }
        }
        let header = self.m.mk_forall(&bfvars, ty)?;
        let mut header = self.m.instantiate_mvars(header);
        let is_prop = {
            let t = self.m.infer(header)?;
            let t = self.m.whnf(t)?;
            self.m.st().get(t) == E::Sort(Level(0))
        };
        let thm_like = kind == DeclKind::Theorem || is_prop;
        if thm_like {
            header = self.level_mvar_to_param(header, true);
        }
        if ty_stx.is_some() {
            self.log_header_errors(header, kind == DeclKind::Theorem, kind == DeclKind::Opaque, &binders)?;
        }
        let checked = HeaderCheck::new(kind, &modifiers, self.level_names.clone(), self.in_example);
        self.check_def_header(&header_ref, &checked, None)?;
        self.instance_header_reducibility(kind, decl_name, header, &modifiers.attrs)?;
        // Lean's `allUserLevelNames`: the universe names once the header is elaborated.
        let user_univs = self.level_names.clone();
        // Section variables of the declaration.
        let var_ids: Vec<u32> = var_fvars.iter().map(|&x| self.m.fvar_id(x)).collect();
        let used_for_thm = if self.restrict_theorem_section_vars(kind) {
            Some(self.header_sec_vars(&var_ids, header)?)
        } else { None };
        // Body.
        let saved = self.m.lctx();
        // The header's binders: the values are elaborated in a telescope of their own, and the pre-definitions are
        // added outside it (`elabMutualDef`), so a goal they report does not show them.
        let header_ids: Vec<u32> = bfvars.iter().map(|&x| self.m.fvar_id(x)).collect();
        if let Some(used) = &used_for_thm {
            let erase: Vec<u32> = var_ids.iter().copied().filter(|x| !used.contains(x)).collect();
            let c = self.m.ctx_erase(self.m.lctx(), &erase);
            self.m.set_lctx(c);
        }
        // Lean's `finishElab`: the body is elaborated outside the exporting context unless the declaration is
        // exposed: an `abbrev`, an instance of a non-proposition, or `@[expose]`. An `@[expose] section` exposes
        // definitions by default, including explicit `meta def`s only in a `meta section`.
        let header_now = self.m.instantiate_mvars(header);
        let fork = self.m.opts().elab_async && self.restrict_theorem_section_vars(kind)
            && !self.m.st_ref().ex.has_any_mvar(header_now);
        let signature = if fork {
            let export = self.async_theorem_export(decl_name);
            let committed = (|| {
                let included = used_for_thm.as_ref().expect("an async theorem has header section variables");
                let vars: Vec<u32> = var_ids.iter().copied().filter(|x| included.contains(x)).collect();
                let ty = self.m.mk_binding(false, &vars, header, false)?;
                let ty = self.level_mvar_to_param(ty, false);
                let scope_univs = self.scope_level_names.clone();
                let lparams = self.sort_level_params(&scope_univs, &user_univs, &[ty])?;
                // Lean commits the closed, cleaned signature on the command before starting the proof snapshot.
                let ty = if self.m.opts().cleanup_let_to_have {
                    self.with_ref(decl_id, |me| me.m.let_to_have(ty))?
                } else {
                    ty
                };
                Ok((lparams, ty))
            })();
            match committed {
                Ok((lparams, ty)) => Some((lparams, ty, export)),
                Err(x) => {
                    // `addConstAsync` ran before the signature failed: the constant stays with the fallback's
                    // signature (`sigPromise.resultD`), its proof never committed.
                    let ty = self.fallback_theorem_type();
                    let sig = crate::env::Const { name: decl_name, lparams: Vec::new(), ty, kind: crate::env::Kind::Axiom, unsafe_: false };
                    self.install_abandoned_theorem(sig, export)?;
                    return Err(x);
                }
            }
        } else {
            None
        };
        // Async theorem attributes are applied on the main branch, independently of the proof.
        let exposed = !fork && self.take_decl_exposure(kind, ty, &mut modifiers)?;
        self.set_exporting(self.exporting() && exposed);
        if kind == DeclKind::Theorem {
            self.disable_private_decl_exports();
        }
        // Lean's `withFunLocalDecls`: the function as a local under its short name, for recursive calls: an
        // auxiliary declaration, no local instance, that tactics do not use as a hypothesis and Lean code sees as
        // `.auxDecl` (a tactic may apply it to a recursive goal). The parameters come after it, introduced again from the header (Lean's
        // `forallBoundedTelescope` with `cleanupAnnotations`), so that a parameter of the same name shadows it and
        // the value's binders have no `optParam`/`autoParam` annotations.
        let proof_info = (fork && self.info.enabled).then(|| self.info.trees.len());
        let (fun_local, fun_lctx, body_lctx) = {
            let short = self.decl_short;
            let t = self.m.instantiate_mvars(header);
            let ids: Vec<u32> = bfvars.iter().map(|&x| self.m.fvar_id(x)).collect();
            let c = self.m.ctx_erase(self.m.lctx(), &ids);
            self.m.set_lctx(c);
            let f = (!modifiers.nonrec).then(|| self.push_fun_local(short, self.decl_name, t));
            let body_lctx = self.m.lctx();
            let clean = self.m.cleanup_lctx_types(body_lctx, crate::meta::Ctx(0));
            self.m.set_lctx(clean);
            let mut xs = Vec::with_capacity(bfvars.len());
            let mut rest = if clean == body_lctx { t } else { self.m.fvars_in_context(clean, t) };
            for _ in 0..bfvars.len() {
                let E::Pi(x, bi, d, b) = self.m.st_ref().get(rest) else { unreachable!("the header has a binder per parameter") };
                let d = self.m.st().instantiate_rev(d, &xs);
                let d = self.cleanup_annotations(d);
                xs.push(self.m.push_local(x, d, None, bi, false));
                rest = b;
            }
            ty = self.m.st().instantiate_rev(rest, &xs);
            // The parameters' info nodes again, for their new variables, after the auto-bound ones.
            let skip = xs.len() - binder_ids.len();
            for (id, &x) in binder_ids.iter().zip(&xs[skip..]) {
                self.add_local_var_info(id, x);
            }
            bfvars = xs;
            (f, body_lctx, (clean != body_lctx).then_some(body_lctx))
        };
        // Under `Elab.async` the theorem's body is elaborated and added in a task (`elabAsync`), whose messages the
        // command reports after its own (attributes are applied on the main branch). The task's exception is among
        // them (`wrapAsyncAsSnapshot` logs it), and the declaration ends with it.
        let attrs = modifiers.attrs.clone();
        let inputs = DeclBodyInputs {
            kind, decl: decl.clone(), val: val.clone(), decl_id: decl_id.clone(), decl_name, unsafe_,
            header, ty, ty_stx, saved, header_ids, bfvars, body_lctx, used_for_thm, var_ids,
            fun_local, termination, user_univs, modifiers, fork,
        };
        let result = if let Some((lparams, ty, export)) = signature {
            let abandoned = crate::env::Const { name: decl_name, lparams: lparams.clone(), ty, kind: crate::env::Kind::Axiom, unsafe_: false };
            let commit = AsyncProofCommit { lparams, ty, decl_name, decl: decl.clone(), decl_id: decl_id.clone(),
                fun_local, fun_lctx, info_enabled: proof_info.is_some() };
            self.in_decl_task_log(decl_name, |me| me.elaborate_decl_body(inputs).and_then(|proof| {
                me.commit_async_decl_body(proof, commit)
            }).or_else(|ex| {
                // `commitSignature` ran before the proof: the signature stays whatever the proof's exception.
                me.install_abandoned_theorem(abandoned, export)?;
                me.abandoned_theorem = Some((decl_name, attrs));
                me.log_async_exception(ex)?;
                Err(Ex::abort())
            }))
        } else {
            self.elaborate_decl_body(inputs)
        };
        if let Some(start) = proof_info {
            use super::info_tree::{Context, Info, Tree};
            let children = self.info.trees.split_off(start);
            let body = Tree::Node(Info::AsyncBody { stx: val.clone() }, children);
            // The proof's tree retains the options in force while its enclosing declaration elaborates.
            let context = match self.lean_meta_command_info_context() {
                Some(Ok(context)) => Context::SavedCommand(context),
                Some(Err(message)) => return Err(Ex::error(message)),
                None => Context::Command,
            };
            self.info.trees.push(Tree::Context(context, Box::new(body)));
        }
        result
    }

    /// `addConstAsync`'s exported view of an asynchronous theorem (`exportedKind?`): an axiom at its signature, unless
    /// it is private outside `backward.privateInPublic`.
    fn async_theorem_export(&self, name: Name) -> crate::modules::Exported {
        use crate::modules::Exported;
        if !self.module_file {
            return Exported::AsIs;
        }
        match self.private_decl_export(name) {
            Some(Exported::Absent) => Exported::Absent,
            _ => Exported::Axiom,
        }
    }

    /// `mkFallbackConstInfo`'s type: `sorryAx Prop true`.
    fn fallback_theorem_type(&mut self) -> Expr {
        let st = self.m.st();
        let sorry = st.names.of("sorryAx");
        let one = st.lv.succ(crate::level::LevelStore::ZERO);
        let f = st.cnst(sorry, &[one]);
        let prop = st.prop();
        let tt = st.names.of("Bool.true");
        let tt = st.cnst(tt, &[]);
        st.apps(f, &[prop, tt])
    }

    /// The main branch's constant of an asynchronous theorem whose proof never reached `commitConst`, at the signature
    /// `sig` (an axiom's) that `commitSignature` committed: the elaborator keeps its signature, Lean code's `find?`
    /// sees `mkFallbackConstInfo`, and the kernel never receives it.
    fn install_abandoned_theorem(&mut self, sig: crate::env::Const, export: crate::modules::Exported) -> R<()> {
        let name = sig.name;
        // A proof the kernel refused left its own constant.
        if self.m.sees_name_in_view(name) {
            return Ok(());
        }
        // Shomei: a signature that is not closed cannot stand for the theorem (its elaboration ended in an error
        // that left it open): nothing is installed.
        if self.m.st_ref().has_fvar(sig.ty) || self.m.st_ref().ex.has_any_mvar(sig.ty) {
            return Ok(());
        }
        // The value nothing reads: the elaborator unfolds no theorem, and Lean code sees the fallback's.
        let value = {
            let st = self.m.st();
            let sorry = st.names.of("sorryAx");
            let f = st.cnst(sorry, &[crate::level::LevelStore::ZERO]);
            let tt = st.names.of("Bool.true");
            let tt = st.cnst(tt, &[]);
            st.apps(f, &[sig.ty, tt])
        };
        let c = crate::env::Const { kind: crate::env::Kind::Thm { value: value.into(), all: crate::env::Block::Alone }, ..sig };
        self.install_const_with_limit(c, export, crate::kernel::worker::CheckLimit::default())?;
        self.m.kernel_omit(name);
        self.m.abandon_commit(name);
        self.register_name_prefixes(name)
    }

    /// Check a proof against its committed signature and add the branch's binder info.
    fn commit_async_decl_body(&mut self, mut proof: Elaborated, commit: AsyncProofCommit) -> R<Elaborated> {
        let AsyncProofCommit { lparams, ty, decl_name, decl, decl_id, fun_local, fun_lctx, info_enabled } = commit;
        // `commitConst` requires the proof declaration to agree with the main branch's signature.
        if proof.lparams != lparams {
            let names = |ps: &[Name]| ps.iter().map(|&p| self.m.st_ref().names.display(p)).collect::<Vec<_>>().join(", ");
            return err(format!("AddConstAsyncResult.commitConst: constant has level params [{}] but expected [{}]",
                names(&proof.lparams), names(&lparams)));
        }
        if !crate::meta::alpha_eq(self.m.st_ref(), proof.ty, ty, &mut rustc_hash::FxHashSet::default()) {
            return self.throw_msg(crate::md!["AddConstAsyncResult.commitConst: constant has type ", proof.ty, " but expected ", ty]);
        }
        proof.ty = ty;
        proof.lparams = lparams;
        if info_enabled {
            use super::info_tree::{Context, Elaborator, Made, Tree};
            // `addPreDefInfo`: the constant's binder is part of the proof branch.
            let levels: Vec<_> = proof.lparams.iter().map(|&n| self.m.st().lv.param(n)).collect();
            let term = self.m.st().cnst(decl_name, &levels);
            let selection = self.pre_def_ref(&decl);
            let Made::Node(binder) = self.mk_term_info(Elaborator::Anonymous, &selection, term, None, None, true)
                else { unreachable!("a constant binder is not postponed") };
            let context = match self.lean_meta_command_info_context() {
                Some(Ok(context)) => Context::SavedCommand(context),
                Some(Err(message)) => return Err(Ex::error(message)),
                None => Context::Command,
            };
            self.info.trees.push(Tree::Context(context, Box::new(Tree::Node(binder, Vec::new()))));
            // `finishElab` also records the auxiliary local used for recursive references.
            if let Some(local) = fun_local {
                let term = self.m.st().fvar(local);
                self.add_term_info(&decl_id, term, None, Some(fun_lctx), Elaborator::Anonymous, true);
            }
        }
        Ok(proof)
    }

    /// Elaborate a declaration body from the state captured after its header.
    fn elaborate_decl_body(&mut self, inputs: DeclBodyInputs) -> R<Elaborated> {
        let DeclBodyInputs {
            kind, decl, val, decl_id, decl_name, unsafe_, header, ty, ty_stx, saved,
            header_ids, bfvars, body_lctx, used_for_thm, var_ids, fun_local, termination,
            user_univs, modifiers, fork,
        } = inputs;
        // The branch's additions to `auxLemmasExt` and `matcherExt` (`asyncMode := .local`) are discarded with the
        // branch.
        // The body under `withDeclName`: a fresh name generator, whose child the branch takes (`mkChild` of index 1).
        let aux_lemmas = self.module_aux_lemmas.len();
        let matchers = self.module_matchers.len();
        let lean_aux_lemmas = if fork { self.aux_lemma_cache_mark() } else { None };
        if fork {
            self.proof_branch_starts.insert(decl_name, self.effects.consts.len());
        }
        let body = self.with_aux_name_base(decl_name, |me| me.with_fresh_aux_names(if fork { vec![1] } else { Vec::new() }, |me| {
            let saved = (me.async_branch, me.async_proof);
            me.async_branch |= fork;
            me.async_proof |= fork;
            // `wrapAsync`'s `withCurrHeartbeats`: the proof's own budget, until its pre-definitions are added.
            if fork {
                me.command_heartbeats = Some(me.m.hb_core_init());
                me.m.begin_heartbeats();
            }
            let r = me.with_reuse_context(&val, |me| me.with_deprecation_attrs(&modifiers.attrs, |me| {
                me.elab_fun_value(kind, &val, unsafe_, header, ty)
            }));
            let r = r.and_then(|value| {
                if ty_stx.is_none() {
                    me.check_inferred_def_type(&decl_id, ty)?;
                }
                Ok(value)
            });
            (me.async_branch, me.async_proof) = saved;
            (r, me.aux_name_idx)
        }));
        // The branch's name generator, which its pre-definitions continue (`addPreDefinitions` runs on the branch).
        let (body, branch_idx) = body;
        let branch = fork.then_some(branch_idx);
        let result = (|| -> R<Elaborated> {
        let outer = self.m.ctx_erase(saved, &header_ids);
        self.m.set_lctx(outer);
        let header = self.m.instantiate_mvars(header);
        let value = match body {
            Ok(body) => {
                let value = self.m.mk_lambda(&bfvars, body)?;
                body_lctx.map_or(value, |ctx| self.m.fvars_in_context(ctx, value))
            }
            Err(ex) => {
                self.log_fun_values_failure(ex)?;
                self.with_ref(&decl_id, |me| me.mk_labeled_sorry(header, true, true))?
            }
        };
        if let Some(included) = &used_for_thm {
            self.warn_unused_section_vars(&decl, self.decl_name, header, value, &var_ids, included)?;
        }
        let value = self.fill_holes_from_where_finally(self.decl_name, value, &val)?;
        let recursive = fun_local.is_some_and(|f| self.depends_on(value, f));
        let mut termination = termination;
        termination.extra_params = {
            let (mut n, mut e) = (0, value);
            while let E::Lam(_, _, _, b) = self.m.st_ref().get(e) {
                n += 1;
                e = b;
            }
            n - bfvars.len()
        };
        // `let rec`s and `where` declarations: `MutualClosure.main` and `addPreDefinitions` on all the definitions.
        if !self.let_recs_to_lift.is_empty() {
            let main = super::let_rec::MainDef { ref_: self.pre_def_ref(&decl), declaration: decl.clone(), name: self.decl_name, kind, example: self.in_example, header, value, fun_local, var_ids: var_ids.clone(), used: used_for_thm, user_univs, modifiers, termination };
            return self.add_on_branch(branch, |me| me.let_rec_closure(vec![main]));
        }
        let used: Vec<u32> = match used_for_thm {
            Some(u) => u,
            None => self.used_vars(&var_ids, &[header, value]),
        };
        let used_ordered: Vec<u32> = var_ids.iter().copied().filter(|x| used.contains(x)).collect();
        let fty = self.m.mk_binding(false, &used_ordered, header, false)?;
        self.check_theorem_type(kind, self.decl_name, fty, &decl)?;
        let fval = self.m.mk_binding(true, &used_ordered, value, false)?;
        let fty = self.level_mvar_to_param(fty, false);
        let fty = self.m.instantiate_mvars(fty);
        let fval = self.m.instantiate_mvars(fval);
        let scope_univs = self.scope_level_names.clone();
        let lparams = self.sort_level_params(&scope_univs, &user_univs, &[fty, fval])?;
        // Lean's `MutualClosure`: the function's local replaced by its constant, applied to the section
        // variables the declaration takes.
        let fval = match fun_local.filter(|_| recursive) {
            Some(f) => {
                let us: Vec<Level> = lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
                let c = self.m.st().cnst(self.decl_name, &us);
                let used_args: Vec<Expr> = used_ordered.iter().map(|&x| self.m.st().fvar(x)).collect();
                let c = self.m.st().apps(c, &used_args);
                let value = self.replace_fvar(value, f, c);
                let fval = self.m.mk_binding(true, &used_ordered, value, false)?;
                self.m.instantiate_mvars(fval)
            }
            None => fval,
        };
        // The pre-definition added (`addNonRec`, or structural or well-founded recursion).
        let pd = super::predef::PreDef {
            ref_: self.pre_def_ref(&decl),
            kind,
            example: self.in_example,
            lparams,
            modifiers,
            name: self.decl_name,
            binders: Syntax::missing(),
            num_section_vars: used_ordered.len(),
            ty: fty,
            value: fval,
            termination,
        };
        self.add_on_branch(branch, |me| me.add_pre_definitions(vec![pd]))
        })();
        if fork {
            self.truncate_module_lists(self.aux_decls.len(), aux_lemmas, matchers);
            if let Some(mark) = lean_aux_lemmas {
                self.restore_aux_lemma_cache(mark);
            }
        }
        result
    }

    /// `pushMain` checks a theorem's type once its body and section variables have been elaborated.
    pub(super) fn check_theorem_type(&mut self, kind: DeclKind, name: Name, ty: Expr, reference: &Syntax) -> R<()> {
        if kind != DeclKind::Theorem || self.m.is_prop(ty)? {
            return Ok(());
        }
        use crate::meta::msg_data::MsgData;
        self.with_ref(reference, |me| {
            me.throw_msg(crate::md!["type of theorem `", MsgData::Name(name), "` is not a proposition", MsgData::Indent(ty)])
        })
    }

    /// The pre-definitions added: on the command's name generator (`addPreDefinitions` runs outside `withDeclName`),
    /// or for a theorem elaborated on a branch (`branch`: the index its body's name generator reached), on the branch,
    /// continuing the body's generator, named after the declaration.
    fn add_on_branch<T>(&mut self, branch: Option<usize>, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        if let Some(idx) = branch {
            let decl_name = self.decl_name;
            // On the proof's branch: what it adds to environment extensions with `asyncMode := .local` (namespaces among
            // them) stays there.
            let saved = self.async_proof;
            self.async_proof = true;
            let r = self.with_aux_name_base(decl_name, |me| me.with_aux_names_at(vec![1], idx, f));
            // The command's budget again, without what the proof spent.
            if let Some(command) = self.command_heartbeats.take() {
                let spent = self.m.heartbeats() - self.m.hb_core_init();
                let max = self.m.opts().max_heartbeats.saturating_mul(1000);
                self.m.replace_core_budget((command + spent, max));
            }
            self.async_proof = saved;
            if r.is_ok() {
                self.branch_decls.insert(decl_name);
            }
            r
        } else {
            f(self)
        }
    }

    /// `n` constants added outside any declaration's name generator under `Elab.async`, each `addDecl` checking
    /// in a task and forking the command's generator.
    /// Lean's `logGoalsAccomplishedSnapshotTask` after `elabMutualDef` succeeds, on the command's name generator: in
    /// the language server (`Elab.inServer`) a task (`Term.wrapAsyncAsSnapshot`), whose `mkChild` forks the generator
    /// and logs a silent `goalsAccomplished` message for each theorem or `Prop`-typed example when the mutual block
    /// is error- and `sorry`-free.
    pub(in crate::elab) fn log_goals_accomplished_fork(&mut self, commands: &[Syntax], names: &[Name], examples: &[bool]) {
        if !self.m.opts().in_server {
            return;
        }
        self.aux_name_idx += 1;
        let log_has_err_or_sorry = |log: &super::log::MessageLog| -> bool {
            log.has_errors()
                || log.iter().any(|m| m.severity == super::log::Severity::Error || m.flags.has_sorry)
        };
        if self.has_errors().unwrap_or(false)
            || log_has_err_or_sorry(&self.messages)
            || self.task_had_err_or_sorry
            || self.task_logs.iter().any(|t| log_has_err_or_sorry(&t.log))
        {
            return;
        }
        let any_const_sorry = names.iter().any(|&name| {
            let Some(c) = self.m.find(name) else { return false };
            let ty = c.ty;
            let val = self.m.const_value(c);
            self.has_sorry(ty) || val.is_some_and(|v| self.has_sorry(v))
        });
        if any_const_sorry {
            return;
        }
        for ((cmd, &name), &is_example) in commands.iter().zip(names).zip(examples) {
            let is_theorem = !is_example && cmd.arg(1).kind() == self.k.theorem;
            let is_prop_example = is_example
                && self.m.find(name).map(|c| c.ty).is_some_and(|ty| self.m.is_prop(ty).unwrap_or(false));
            if !is_theorem && !is_prop_example {
                continue;
            }
            let decl_stx = cmd.arg(1);
            let reference = if decl_stx.head_pos().is_some() {
                decl_stx
            } else if cmd.head_pos().is_some() {
                cmd.clone()
            } else {
                self.get_ref().clone()
            };
            let _ = self.emit_silent_tagged_message(
                &reference,
                super::log::Severity::Information,
                "goalsAccomplished",
                "Goals accomplished!",
            );
        }
    }

    pub(in crate::elab) fn fork_command_aux_names(&mut self, n: usize) {
        if self.m.opts().elab_async {
            let cmd_prefix = self.mk_private_name(Name::ANON);
            if self.aux_name_base == cmd_prefix && self.aux_name_parents.is_empty() {
                self.aux_name_idx += n;
            } else {
                self.command_aux_name_idx += n;
            }
        }
    }

    /// The forks of `n` constants added as axioms (`addAsAxiom`) under `Elab.async`, each `addDecl` checking in a
    /// task and forking the declaration name generator.
    pub(in crate::elab) fn fork_on_add_axioms(&mut self, n: usize) {
        if self.m.opts().elab_async {
            self.aux_name_idx += n;
        }
    }

    /// Lean's `elabModifiers` and `mkDefView`: a meta section supplies the kind for regular definitions.
    pub(super) fn decl_compute_kind(&self, modifiers: &Syntax, kind: DeclKind) -> ComputeKind {
        let stx = modifiers.arg(4);
        if stx.has_atom("noncomputable") {
            ComputeKind::Noncomputable
        } else if stx.has_atom("meta") || self.scope.meta && kind != DeclKind::Theorem && !self.in_example {
            ComputeKind::Meta
        } else {
            ComputeKind::Regular
        }
    }

    pub(super) fn mark_compute_kind(&mut self, name: Name, kind: ComputeKind) {
        match kind {
            ComputeKind::Regular => (),
            ComputeKind::Meta => self.mark_meta(name),
            ComputeKind::Noncomputable => {
                let tag = crate::record::Record::Tag(crate::record::Tag::Noncomputable, name);
                if !self.new_entries.contains(&tag) {
                    self.pend_entry(tag);
                }
            }
        }
    }

    /// Lean's `markMeta`: `n` is a `meta` declaration from now on (the compiler sees it), recorded for its importers.
    pub(in crate::elab) fn mark_meta(&mut self, n: Name) {
        if self.marked_meta.insert(n) {
            let rec = crate::record::Record::Tag(crate::record::Tag::Meta, n);
            self.m.add_entry(&rec);
            self.effects.entries.push(rec);
        }
    }

    /// Lean's `setInlineAttribute` of `n` with the kind numbered `kind` (`InlineAttributeKind`), set before the
    /// command's definitions are compiled.
    pub(in crate::elab) fn set_inline(&mut self, n: Name, kind: u8) {
        self.inline_marks.push((n, kind, false));
    }

    /// The inline attribute of kind `kind` applied to `n` (`@[inline]`, …): the attribute's own `add`, whose entry
    /// replaces one an earlier inline attribute of `n` set (`@[inline, always_inline]`).
    pub(in crate::elab) fn set_inline_attr(&mut self, n: Name, kind: u8) {
        self.inline_marks.push((n, kind, true));
    }

    /// Lean's `setImplementedBy n imp`: the compiler runs `imp` for `n`, from before the command's definitions are
    /// compiled.
    pub(in crate::elab) fn set_implemented_by(&mut self, n: Name, imp: Name) {
        self.implemented_by.push((n, imp));
    }

    /// Lean's `compileDecl` of the definitions `names`, run once the command has added its constants.
    pub(in crate::elab) fn compile_later(&mut self, names: &[Name]) {
        self.queue_compile(names.to_vec(), super::CompileErrors::Report);
    }

    /// `PreDefinition.compileDecl` reports failures in a noncomputable section only for meta declarations.
    pub(super) fn compile_predefinition(&mut self, names: &[Name]) {
        let errors = if self.scope.noncomputable { super::CompileErrors::MetaOnly } else { super::CompileErrors::Report };
        self.queue_compile(names.to_vec(), errors);
    }

    /// Compile `names` once the command has added its constants, at the current reference, as Lean compiles them.
    pub(in crate::elab) fn queue_compile(&mut self, names: Vec<Name>, errors: super::CompileErrors) {
        let reference = self.reference.clone();
        self.compile_queue.push(super::CompileGroup { names, errors, reference, realized_for: None });
    }

    /// `queue_compile` of the constants a realization for `for_const` made (`realizeConst` compiles them in the
    /// environment `enableRealizationsForConst` saved for it).
    pub(in crate::elab) fn queue_realization_compile(&mut self, names: Vec<Name>, errors: super::CompileErrors, for_const: Name) {
        let reference = self.reference.clone();
        self.compile_queue.push(super::CompileGroup { names, errors, reference, realized_for: Some(for_const) });
    }

    /// The forks of the declaration name generator when a declaration of `kind` is added under `Elab.async`:
    /// `addDecl` checks it in a task, and `compileDecl` (when `compiled`) compiles a definition in one, each forking
    /// the generator (`wrapAsync`'s `mkChild`).
    pub(in crate::elab) fn fork_on_add(&mut self, kind: AuxKind, compiled: bool) {
        if self.m.opts().elab_async {
            self.aux_name_idx += match kind {
                AuxKind::Thm | AuxKind::ExposedThm | AuxKind::Axiom => 1,
                AuxKind::Def(_) | AuxKind::Opaque => 1 + compiled as usize,
            };
        }
    }

    /// `with_auto_bound` under `withAutoBoundImplicitForbiddenPred`: the names `forbidden` (the declarations a
    /// header belongs to) are not bound implicitly.
    pub(super) fn with_auto_bound_forbidding<T>(&mut self, forbidden: &[Name], k: impl FnMut(&mut Self) -> R<T>) -> R<(T, Vec<Expr>)> {
        let n = self.auto_bound_forbidden.len();
        self.auto_bound_forbidden.extend_from_slice(forbidden);
        let r = self.with_auto_bound(k);
        self.auto_bound_forbidden.truncate(n);
        r
    }

    /// Lean's `withAutoBoundImplicit`: run `k`; when it meets an unbound name that may be bound
    /// implicitly, restore the state, add the name as an implicit local of a fresh type, and run `k`
    /// again. Returns `k`'s result with the locals bound, oldest first.
    pub(super) fn with_auto_bound<T>(&mut self, mut k: impl FnMut(&mut Self) -> R<T>) -> R<(T, Vec<Expr>)> {
        let outer = self.auto_bound.replace(Vec::new());
        if !self.m.opts().auto_implicit {
            let result = k(self);
            self.auto_bound = outer;
            return Ok((result?, Vec::new()));
        }
        // Lean's `loop` recurses under `withIncRecDepth`: each pass one level deeper.
        let mut depth = 0;
        let r = loop {
            if let Err(e) = self.m.inc_rec_depth() {
                break Err(e);
            }
            depth += 1;
            let s = self.save_elab();
            let lctx = self.m.lctx();
            let r = k(self);
            let Some(n) = r.as_ref().err().and_then(Ex::auto_bound_name) else { break r };
            self.restore_elab(&s);
            self.m.set_lctx(lctx);
            let t = self.m.new_type_mvar();
            let x = self.m.push_local(n, t, None, BI::Implicit, false);
            self.auto_bound.as_mut().unwrap().push(x);
        };
        for _ in 0..depth {
            self.m.dec_rec_depth();
        }
        let autos = std::mem::replace(&mut self.auto_bound, outer).unwrap();
        Ok((r?, autos))
    }

    /// Lean's `addAutoBoundImplicits`: the auto-bound variables, each after the unassigned metavariables of its type
    /// (those of their types first), then `xs`, with `terms` (elaborated over them) substituted (`rebind`), the
    /// metavariables abstracted as `mkForallFVars` does.
    pub(super) fn add_auto_bound(&mut self, autos: Vec<Expr>, xs: Vec<Expr>, terms: &mut [Expr]) -> R<Vec<Expr>> {
        self.add_auto_bound_with(autos, xs, terms, false)
    }

    /// `add_auto_bound` with the metavariables abstracted as `mkForallFVars'` does (definition headers and the
    /// section variables of `runTermElabM`): one without a name takes that of the parameter it is an argument of.
    pub(super) fn add_auto_bound_inferring_names(&mut self, autos: Vec<Expr>, xs: Vec<Expr>, terms: &mut [Expr]) -> R<Vec<Expr>> {
        self.add_auto_bound_with(autos, xs, terms, true)
    }

    fn add_auto_bound_with(&mut self, autos: Vec<Expr>, xs: Vec<Expr>, terms: &mut [Expr], infer_names: bool) -> R<Vec<Expr>> {
        let ids: Vec<u32> = xs.iter().map(|&x| self.m.fvar_id(x)).collect();
        let mut order = Vec::new();
        let mut seen = rustc_hash::FxHashSet::default();
        for &a in &autos {
            let t = self.m.fdecl(self.m.fvar_id(a)).ty;
            self.unassigned_binders(t, &mut seen, &mut order);
            let t = self.m.instantiate_mvars(t);
            let deps = self.fvars_of(t);
            if let Some(&x) = xs.iter().zip(&ids).find_map(|(x, id)| deps.contains(id).then_some(x)) {
                return self.throw_msg(crate::md![
                    "invalid auto implicit argument `", a, "`, it depends on explicitly provided argument `", x, "`",
                ]);
            }
            order.push(Binder::FVar(a));
        }
        order.extend(xs.into_iter().map(Binder::FVar));
        self.rebind(order, terms, infer_names)
    }

    /// The metavariables `add_auto_bound` makes binders of for the auto-bound implicits `autos`.
    pub(super) fn auto_bound_mvars(&mut self, autos: &[Expr]) -> rustc_hash::FxHashSet<u32> {
        let mut seen = rustc_hash::FxHashSet::default();
        for &a in autos {
            let t = self.m.fdecl(self.m.fvar_id(a)).ty;
            self.unassigned_binders(t, &mut seen, &mut Vec::new());
        }
        seen
    }

    /// `extraCtorParams`: the unassigned metavariables of `t` (those of their types first) as binders before `xs`,
    /// with `terms` substituted (`rebind`). Those of `except`, the constructor's own parameters, are left out, their
    /// types unexplored (`collectUnassignedMVars`'s `except`): binders after these, they stay metavariables in the
    /// types of the binders before them.
    pub(super) fn bind_unassigned_before(&mut self, t: Expr, xs: Vec<Expr>, except: rustc_hash::FxHashSet<u32>, terms: &mut [Expr]) -> Vec<Expr> {
        let mut order = Vec::new();
        let mut seen = except;
        self.unassigned_binders(t, &mut seen, &mut order);
        order.extend(xs.into_iter().map(Binder::FVar));
        self.rebind(order, terms, false).expect("binders without inferred names")
    }

    /// The unassigned metavariables of `t`, after those of their types, not in `seen`.
    fn unassigned_binders(&mut self, t: Expr, seen: &mut rustc_hash::FxHashSet<u32>, out: &mut Vec<Binder>) {
        for m in self.m.collect_mvars(t) {
            if self.m.is_assigned(m) || !seen.insert(m) {
                continue;
            }
            let mt = self.m.mdecl(m).ty;
            self.unassigned_binders(mt, seen, out);
            out.push(Binder::MVar(m));
        }
    }

    /// The binders `order` as variables. Lean keeps a metavariable among them as a binder, which `mkForallFVars`
    /// abstracts; here the binders are made again in order, each metavariable a variable before the binders whose
    /// types have it, the later ones' types and `terms` substituted, nothing assigned. Without a metavariable, the
    /// variables as they are. With `infer_names` (`mkForallFVars'`), a metavariable without a name is named by
    /// `setMVarUserNamesAt` over the binders' types and then `terms`.
    fn rebind(&mut self, order: Vec<Binder>, terms: &mut [Expr], infer_names: bool) -> R<Vec<Expr>> {
        if !order.iter().any(|b| matches!(b, Binder::MVar(_))) {
            return Ok(order.into_iter().map(|b| match b {
                Binder::FVar(x) => x,
                Binder::MVar(_) => unreachable!(),
            }).collect());
        }
        let mut inferred: Vec<(Expr, crate::name::Name)> = Vec::new();
        if infer_names && order.iter().any(|b| matches!(b, Binder::MVar(m) if self.m.mdecl(*m).user_name == crate::name::Name::ANON)) {
            let targets: Vec<Expr> = order.iter().filter_map(|b| match b {
                Binder::MVar(m) => Some(self.m.st().mvar(*m)),
                Binder::FVar(_) => None,
            }).collect();
            let types: Vec<Expr> = order.iter().map(|b| match b {
                Binder::MVar(m) => self.m.mdecl(*m).ty,
                Binder::FVar(x) => self.m.fdecl(self.m.fvar_id(*x)).ty,
            }).collect();
            for e in types.into_iter().chain(terms.iter().copied()) {
                self.set_mvar_user_names_at(e, &targets, &mut inferred, &mut std::collections::HashSet::new())?;
            }
        }
        let old: Vec<u32> = order.iter().filter_map(|b| match b {
            Binder::FVar(x) => Some(self.m.fvar_id(*x)),
            Binder::MVar(_) => None,
        }).collect();
        let base = self.m.ctx_erase(self.m.lctx(), &old);
        self.m.set_lctx(base);
        // A nested tactic may have instantiated a binder's declaration under the
        // same Lean FVarId. Replace all versions when making the new telescope.
        let mut fs = rustc_hash::FxHashMap::default();
        let mut fs_lo = u32::MAX;
        let mut fs_ver = 0u32;
        let mut remap_cache: Option<Box<crate::env::TCache>> = None;
        let rebind_term = |el: &mut Self, fs: &rustc_hash::FxHashMap<u32, u32>, fs_lo: u32, fs_ver: u32, cache: &mut Option<Box<crate::env::TCache>>, ms: &_, e| {
            let e = el.m.instantiate_mvars(e);
            let e = if fs.is_empty() || e.0 < fs_lo {
                e
            } else {
                let c = cache.get_or_insert_with(|| el.m.st().pool.take());
                el.m.st().remap_fvars_in(e, fs, fs_ver, fs_lo, c)
            };
            el.unpack_mvars(ms, e)
        };
        let mut ms = rustc_hash::FxHashMap::default();
        let mut out = Vec::with_capacity(order.len());
        for b in order {
            match b {
                Binder::MVar(m) => {
                    // `mkBinding`: the metavariable's name, else a fresh `x`; its type head-beta-reduced.
                    let (ty, un) = {
                        let d = self.m.mdecl(m);
                        (d.ty, d.user_name)
                    };
                    let ty = rebind_term(self, &fs, fs_lo, fs_ver, &mut remap_cache, &ms, ty);
                    let ty = self.m.st().head_beta(ty);
                    let mv = self.m.st().mvar(m);
                    let n = match inferred.iter().find(|&&(y, _)| y == mv) {
                        _ if un != crate::name::Name::ANON => un,
                        Some(&(_, n)) => n,
                        None => self.macro_scoped("x"),
                    };
                    let x = self.m.push_local(n, ty, None, BI::Implicit, false);
                    ms.insert(m, x);
                    out.push(x);
                }
                Binder::FVar(a) => {
                    let d = self.m.fdecl(self.m.fvar_id(a)).clone();
                    let ty = rebind_term(self, &fs, fs_lo, fs_ver, &mut remap_cache, &ms, d.ty);
                    let val = d.val.map(|v| rebind_term(self, &fs, fs_lo, fs_ver, &mut remap_cache, &ms, v));
                    let y = self.m.push_local(d.name, ty, val, d.bi, d.nondep);
                    let root = self.m.st_ref().fvar_root(self.m.fvar_id(a));
                    fs_lo = fs_lo.min(self.m.st_ref().fvar_lower_bound(root));
                    fs.insert(root, self.m.fvar_id(y));
                    fs_ver = fs_ver.wrapping_add(1);
                    out.push(y);
                }
            }
        }
        for t in terms {
            *t = rebind_term(self, &fs, fs_lo, fs_ver, &mut remap_cache, &ms, *t);
        }
        if let Some(c) = remap_cache {
            self.m.st().pool.give(c);
        }
        Ok(out)
    }

    /// Lean's `checkValidAutoBoundImplicitName`.
    pub fn auto_bound_name_ok(&self, n: Name) -> bool {
        if !self.m.opts().auto_implicit || self.auto_bound_forbidden.contains(&n) {
            return false;
        }
        let names = &self.m.st_ref().names;
        if !names.prefix(n).is_anon() {
            return false;
        }
        match names.last_str(n) {
            Some(s) => !s.is_empty() && (self.m.opts().relaxed_auto_implicit || auto_bound_suffix_ok(s)),
            None => false,
        }
    }

    /// Lean's `isValidAutoBoundLevelName`.
    pub fn auto_bound_level_ok(&self, n: Name) -> bool {
        let names = &self.m.st_ref().names;
        if !names.prefix(n).is_anon() {
            return false;
        }
        match names.last_str(n) {
            Some(s) => {
                !s.is_empty() && (self.m.opts().relaxed_auto_implicit || (s.starts_with(|c: char| c.is_ascii_lowercase()) && auto_bound_suffix_ok(s)))
            }
            None => false,
        }
    }

    pub(super) fn restrict_theorem_section_vars(&self, kind: DeclKind) -> bool {
        kind == DeclKind::Theorem && self.scope_option("deprecated.oldSectionVars").as_deref() != Some("true")
    }

    /// Lean's `unusedSectionVars` at the end of a theorem's body.
    pub(super) fn warn_unused_section_vars(&mut self, reference: &Syntax, name: Name, header: Expr, value: Expr,
        vars: &[u32], included: &[u32]) -> R<()> {
        if included.is_empty()
            || !self.default_on_linter_enabled("linter.unusedSectionVars")?
            || self.has_sorry(header) || self.has_sorry(value)
        {
            return Ok(());
        }
        let mut used = self.fvars_of(header);
        used.extend(self.fvars_of(value));
        for &id in vars.iter().filter(|id| included.contains(id)) {
            let decl = self.m.fdecl(id);
            let ty = decl.ty;
            if self.scope.includes.contains(&decl.name) { used.push(id); }
            used.extend(self.fvars_of(ty));
        }
        let mut unused = Vec::new();
        for &id in vars.iter().filter(|id| included.contains(id) && !used.contains(id)) {
            let decl = self.m.fdecl(id);
            let info = if decl.bi == BI::Inst && self.m.st_ref().names.has_macro_scopes(decl.name) {
                crate::md!["[", decl.ty, "]"]
            } else {
                self.m.st().fvar(id).into()
            };
            unused.push(info);
        }
        if unused.is_empty() { return Ok(()); }
        let shown: Vec<_> = unused.iter().flat_map(|var| ["\n  ".into(), var.clone()]).collect();
        let omitted: Vec<_> = unused.into_iter().flat_map(|var| [" ".into(), var]).collect();
        use crate::meta::msg_data::MsgData;
        let msg = self.msg(crate::md![
            "automatically included section variable(s) unused in theorem `", MsgData::Name(name), "`:",
            MsgData::Compose(shown), "\nconsider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:\n  omit",
            MsgData::Compose(omitted), " in theorem ..."
        ]);
        let option = self.m.n("linter.unusedSectionVars");
        self.log_lint(option, reference, msg)
    }

    /// Lean's `withHeaderSecVars`: variables used in the header, included,
    /// their dependencies, and instance variables whose types they cover.
    pub(super) fn header_sec_vars(&mut self, var_ids: &[u32], header: Expr) -> R<Vec<u32>> {
        let mut used = self.fvars_of(header);
        let names: rustc_hash::FxHashMap<_, _> = self.section_fvars.iter().map(|&(uid, e)| (self.m.fvar_id(e), uid)).collect();
        for &id in var_ids {
            if names.get(&id).is_some_and(|uid| self.scope.includes.contains(uid)) && !used.contains(&id) {
                used.push(id);
            }
        }
        self.add_dependencies(&mut used);
        let is_omitted = |me: &Self, id: u32| names.get(&id).is_some_and(|uid| me.scope.omits.contains(uid));
        for &id in &used {
            if is_omitted(self, id) {
                let var = self.m.st().fvar(id);
                return self.throw_msg(crate::md!["cannot omit referenced section variable `", var, "`"]);
            }
        }
        for &id in var_ids {
            if !is_omitted(self, id) && self.m.fdecl(id).bi == BI::Inst && !used.contains(&id) {
                let ty = self.m.fdecl(id).ty;
                if self.fvars_of(ty).iter().all(|id| used.contains(id)) {
                    used.push(id);
                }
            }
        }
        Ok(used)
    }

    /// `removeUnused`: variables used by `es`, with dependencies.
    pub(super) fn used_vars(&mut self, var_ids: &[u32], es: &[Expr]) -> Vec<u32> {
        let mut used = Vec::new();
        for &e in es {
            for f in self.fvars_of(e) {
                if !used.contains(&f) {
                    used.push(f);
                }
            }
        }
        // Dependencies, from the last variable backwards.
        for &x in var_ids.iter().rev() {
            if used.contains(&x) {
                let t = self.m.fdecl(x).ty;
                for f in self.fvars_of(t) {
                    if !used.contains(&f) {
                        used.push(f);
                    }
                }
            }
        }
        used
    }

    fn add_dependencies(&mut self, used: &mut Vec<u32>) {
        let mut i = 0;
        while i < used.len() {
            let x = used[i];
            let t = self.m.fdecl(x).ty;
            for f in self.fvars_of(t) {
                if !used.contains(&f) {
                    used.push(f);
                }
            }
            i += 1;
        }
    }

    /// Free variables in occurrence order, using each Lean FVarId's declaration in
    /// the receiving context. Terms from saved tactic contexts may use another version.
    pub fn fvars_of(&mut self, e: Expr) -> Vec<u32> {
        let e = self.m.instantiate_mvars(e);
        let mut out = Vec::new();
        let mut seen = rustc_hash::FxHashSet::default();
        let mut todo = vec![e];
        while let Some(e) = todo.pop() {
            if !self.m.st().has_fvar(e) || !seen.insert(e) {
                continue;
            }
            match self.m.st().get(e) {
                E::FVar(x) => {
                    let x = if self.m.st_ref().fvar_alias.is_empty() {
                        x
                    } else {
                        self.m.local_fvar(self.m.lctx(), x).unwrap_or(x)
                    };
                    if !out.contains(&x) {
                        out.push(x)
                    }
                }
                E::App(f, a) => {
                    todo.push(a);
                    todo.push(f)
                }
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                    todo.push(b);
                    todo.push(t)
                }
                E::Let(_, t, v, b, _) => {
                    todo.push(b);
                    todo.push(v);
                    todo.push(t)
                }
                E::Proj(_, _, x) | E::MData(_, x) => todo.push(x),
                _ => {}
            }
        }
        out
    }

    /// `expandDeclId`'s universes, after those of the scope and the section variables.
    pub(super) fn add_decl_univs(&mut self, decl_id: &Syntax) -> R<()> {
        for id in decl_id.arg(1).arg(1).args().iter().step_by(2) {
            let u = id.ident_name().unwrap_or(Name::ANON);
            if self.level_names.contains(&u) {
                return self.with_ref(id, |me| err(format!("a universe level named `{}` has already been declared", me.m.st_ref().names.display(u))));
            }
            self.level_names.push(u);
        }
        Ok(())
    }

    /// `sortDeclLevelParams`: the universes of `user` that `es` use in order, then the others by `Name.lt`; an
    /// error for the last declared of `user` that `es` do not use and that is not one of the `scope`'s.
    pub(super) fn sort_level_params(&mut self, scope: &[Name], user: &[Name], es: &[Expr]) -> R<Vec<Name>> {
        let mut used: Vec<Name> = Vec::new();
        for &e in es {
            self.collect_lparams(e, &mut used, &mut rustc_hash::FxHashSet::default());
        }
        if let Some(&u) = user.iter().rev().find(|u| !used.contains(u) && !scope.contains(u)) {
            return err(format!("unused universe parameter '{}'", self.m.st_ref().names.display(u)));
        }
        let mut out: Vec<Name> = user.iter().copied().filter(|u| used.contains(u)).collect();
        let mut rest: Vec<Name> = used.into_iter().filter(|u| !user.contains(u)).collect();
        let names = &self.m.st().names;
        rest.sort_by(|a, b| {
            if crate::level::name_lt(names, *a, *b) {
                std::cmp::Ordering::Less
            } else if crate::level::name_lt(names, *b, *a) {
                std::cmp::Ordering::Greater
            } else {
                std::cmp::Ordering::Equal
            }
        });
        out.extend(rest);
        Ok(out)
    }
    pub fn collect_lparams_pub(&self, e: Expr, out: &mut Vec<Name>) {
        self.collect_lparams(e, out, &mut rustc_hash::FxHashSet::default());
    }
    fn collect_lparams(&self, e: Expr, out: &mut Vec<Name>, seen: &mut rustc_hash::FxHashSet<Expr>) {
        if !self.m.st_ref().ex.has_lparam(e) || !seen.insert(e) {
            return;
        }
        match self.m.st_ref().get(e) {
            E::Sort(l) => self.level_params_of(l, out),
            E::Const(_, us) => {
                for &l in self.m.st_ref().lv.list_get(us) {
                    self.level_params_of(l, out);
                }
            }
            E::App(f, a) => {
                self.collect_lparams(f, out, seen);
                self.collect_lparams(a, out, seen);
            }
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                self.collect_lparams(t, out, seen);
                self.collect_lparams(b, out, seen);
            }
            E::Let(_, t, v, b, _) => {
                self.collect_lparams(t, out, seen);
                self.collect_lparams(v, out, seen);
                self.collect_lparams(b, out, seen);
            }
            E::Proj(_, _, x) | E::MData(_, x) => self.collect_lparams(x, out, seen),
            _ => {}
        }
    }
    pub(super) fn level_params_of(&self, l: Level, out: &mut Vec<Name>) {
        match self.m.st_ref().lv.get(l) {
            LNode::Param(n) => {
                if !out.contains(&n) {
                    out.push(n)
                }
            }
            LNode::Succ(a) => self.level_params_of(a, out),
            LNode::Max(a, b) | LNode::IMax(a, b) => {
                self.level_params_of(a, out);
                self.level_params_of(b, out);
            }
            _ => {}
        }
    }
}

/// Lean's `isValidAutoBoundSuffix`: after the first character, digits, subscripts, `_` and `'` only.
fn auto_bound_suffix_ok(s: &str) -> bool {
    s.chars().skip(1).all(|c| {
        c.is_ascii_digit() || ('₀'..='₉').contains(&c) || (('ₐ'..='ₜ').contains(&c) && c != 'ₔ') || ('ᵢ'..='ᵪ').contains(&c) || c == '_' || c == '\''
    })
}
