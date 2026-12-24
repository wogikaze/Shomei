//! The declarations of a command other than a theorem, as Shomei makes them (M3): elaborated where the command
//! stands, handed out for a comparison with the host's, and given up again.
use super::{FileElab, Outcome, Syntax};
use crate::elab::command::HandlerCommand;
use crate::env::{Const, Kind, Store};
use crate::modules::Exported;
use crate::name::Name;
use crate::parse::stx::Stx;
use crate::record::Record;
use shomei_store::Decl;
use shomei_store::decl::{ConstVal, Constructor, InductiveType, RecRule, Recursor};
use std::collections::VecDeque;

/// What a command that declares something made of it.
pub struct Declared {
    /// The declarations, as the kernel takes them, in the order they were made.  None for one whose terms are not
    /// closed (something in them was left for later), with its name.
    pub decls: Vec<Result<Decl, Name>>,
    /// How the file shows each constant to its importers.
    pub shown: Vec<(Name, Exported)>,
    /// What else the environment records of them.
    pub records: Vec<Record>,
    pub outcome: Outcome,
}

impl FileElab {
    /// Elaborate the command `stx`, which declares something, and the commands its deriving handlers elaborate
    /// after it.  Nothing of it stays: not in the environment, not in the scope (what stands for the command is the
    /// caller's to say: [`FileElab::adopt`]).
    ///
    /// The instance answers it found stay, as those of a statement do ([`FileElab::statement`]), when it went
    /// without an error.
    pub fn declared(&mut self, stx: &Stx, syntax: Syntax) -> Declared {
        crate::elab::lean_meta::set_syntax_view(syntax);
        crate::elab::lean_meta::take_unsupported();
        let e = &mut self.e;
        e.enter_top_level_command(stx, &self.src);
        e.suppress_elab_errors = false;
        let top = stx.to_syntax();
        // What the command before left for its own use is gone with the reset above: this is the state between
        // commands.
        let before = e.save_command_snapshot();
        let answered = e.m.xcache.stored;
        // The proofs in a definition are not taken apart.
        let parts = e.sub_proofs.take();
        let mut errors = Vec::new();
        let (mut consts, mut records): (Vec<Const>, Vec<Record>) = Default::default();
        // The command, then those it elaborates next (a deriving handler's), each in the scope the ones before leave.
        let mut todo = VecDeque::from([(HandlerCommand::Elaborate(stx.clone()), None)]);
        while let Some((command, scope)) = todo.pop_front() {
            let mut result = e.run_handler_command(command, scope);
            if result.is_ok() {
                result = e.add_no_index_records();
            }
            if let Err(x) = result {
                let text = e.ex_text(&x);
                if e.with_ref(&top, |e| e.log_command_exception(x)).is_err() {
                    errors.push(text);
                }
            }
            let effects = e.take_effects();
            consts.extend(effects.consts);
            records.extend(effects.entries.into_records());
            for (at, (command, scope)) in effects.commands.into_iter().enumerate() {
                todo.insert(at, (command, Some(scope)));
            }
        }
        e.leave_top_level_command();
        errors.extend(e.logged_errors());
        if errors.is_empty() && consts.iter().any(|c| std::iter::once(c.ty).chain(c.value_if_ready()).any(|x| e.has_synthetic_sorry(x))) {
            errors.push("an error that was not logged: `sorry` stands in what was made".to_string());
        }
        self.demanded = errors.is_empty().then(|| {
            let asked: Vec<Name> = consts.iter().map(|c| c.name).collect();
            asked.into_iter().filter(|&n| e.reserved_name(n).is_some() && e.contains_on_branch(n)).collect()
        });
        // Those of the commands before that it asked for: from here on they are the module's.
        let (asked, unasked): (Vec<Name>, Vec<Name>) = std::mem::take(&mut self.unasked).into_iter().partition(|&n| e.contains_on_branch(n));
        self.unasked = unasked;
        let shown = consts.iter().map(|c| (c.name, shown_form(&e.m, c.name))).collect();
        let decls = decls_of_consts(&mut e.m.st, &consts);
        let mut unsupported = crate::elab::lean_meta::take_unsupported();
        unsupported.extend(self.always.iter().cloned());
        let e = &mut self.e;
        e.sub_proofs = parts;
        let mut answers = crate::core::Core::stash_xcache(&mut e.m);
        if !(errors.is_empty() && unsupported.is_empty()) {
            answers.keep_stored_by(answered);
        }
        e.restore_command_snapshot(&before);
        asked.into_iter().for_each(|n| e.note_on_the_main_branch(n));
        let now = crate::core::Core::stash_xcache(&mut e.m);
        e.m.xcache = answers.outlive(now, e.m.env.len());
        crate::elab::lean_meta::set_syntax_view(None);
        Declared { decls, shown, records, outcome: Outcome { consts, errors, unsupported } }
    }
}

/// How the file's module shows the constant `name` to importers.
fn shown_form(m: &crate::meta::Meta, name: Name) -> Exported {
    let (Some(modules), Some(index)) = (&m.modules, m.env.index_of(name)) else { return Exported::AsIs };
    modules.current.and_then(|current| modules.exported_form(current, index)).unwrap_or(Exported::AsIs)
}

/// The constants `consts` as declarations for the kernel: the parts of an inductive type together.  Unsafe and partial
/// ones (what the compiler runs for a recursive function, `f._unsafe_rec`) are none of the kernel's, and the host leaves
/// them out.
fn decls_of_consts(st: &mut Store, consts: &[Const]) -> Vec<Result<Decl, Name>> {
    let mut out = Vec::new();
    for c in consts {
        match &c.kind {
            _ if c.unsafe_ => {}
            Kind::Def { partial: true, .. } => {}
            Kind::Induct { all, .. } if all.first() == Some(&c.name) => out.push(inductive(st, consts, all).ok_or(c.name)),
            // With the first type of its block.
            Kind::Induct { .. } | Kind::Ctor { .. } | Kind::Rec { .. } => {}
            _ => out.push(crate::env::decl_of_const(st, c).ok_or(c.name)),
        }
    }
    out
}

fn inductive(st: &mut Store, consts: &[Const], block: &[Name]) -> Option<Decl> {
    let ids = |names: &[Name]| names.iter().map(|n| n.id()).collect::<Vec<_>>();
    fn val(st: &mut Store, c: &Const) -> Option<ConstVal> {
        Some(ConstVal { name: c.name.id(), lparams: c.lparams.iter().map(|n| n.id()).collect(), ty: lasting(st, c.ty)? })
    }
    let find = |name: Name| consts.iter().find(|c| c.name == name);
    let (mut types, mut ctors, mut recs) = (Vec::new(), Vec::new(), Vec::new());
    for &name in block {
        let c = find(name)?;
        let Kind::Induct { nparams, nindices, all, ctors: made, is_rec, reflexive, nnested } = &c.kind else { return None };
        types.push(InductiveType {
            val: val(st, c)?,
            num_params: *nparams,
            num_indices: *nindices,
            all: ids(all),
            ctors: ids(made),
            num_nested: *nnested,
            is_rec: *is_rec,
            is_unsafe: c.unsafe_,
            is_reflexive: *reflexive,
        });
        for &ctor in made {
            let c = find(ctor)?;
            let Kind::Ctor { induct, cidx, nparams, nfields } = &c.kind else { return None };
            ctors.push(Constructor { val: val(st, c)?, induct: induct.id(), cidx: *cidx, num_params: *nparams, num_fields: *nfields, is_unsafe: c.unsafe_ });
        }
    }
    for c in consts {
        let Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } = &c.kind else { continue };
        if all != block {
            continue;
        }
        let val = val(st, c)?;
        let rules = rules.iter().map(|r| Some(RecRule { ctor: r.ctor.id(), nfields: r.nfields, rhs: lasting(st, r.rhs)? })).collect::<Option<Vec<_>>>()?;
        recs.push(Recursor {
            val,
            all: ids(all),
            num_params: *nparams,
            num_indices: *nindices,
            num_motives: *nmotives,
            num_minors: *nminors,
            rules,
            k: *k,
            is_unsafe: c.unsafe_,
        });
    }
    Some(Decl::Inductive { types, ctors, recs })
}

fn lasting(st: &mut Store, e: crate::expr::Expr) -> Option<shomei_store::ExprId> {
    let closed = !st.ex.has_fvar(e) && !st.ex.has_any_mvar(e);
    closed.then(|| st.persist(e)).flatten().map(Into::into)
}
