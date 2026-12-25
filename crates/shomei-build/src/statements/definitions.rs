//! The declarations of a project that are no theorems, made by Shomei and compared with the host's (M3).
//!
//! A command that declares something else than a theorem is elaborated by Shomei where it stands, and given up again.
//! What it made — every constant with its universe parameters, its type and its value up to proofs, how the file
//! shows it to importers, and what else the environment records of it — is compared with what the host made of the
//! same command, which is what stays in the environment either way.  When the two are the same the declarations are
//! Shomei's own; when they are not, that is a discrepancy (a candidate violation of S2), and the host's stand.
//!
//! What Lean makes only when something refers to it (`f.eq_1`, `f.induct`) is found among the host's constants of
//! the command too, but no part of what the command made: it is left out of the comparison and stays the host's.
use super::*;
use crate::kernel::{Checker, Outcome as KernelOutcome};
use crate::project::Origin;
use shomei_elab::driver::Declared;
use shomei_elab::record::Tag;
use shomei_store::env::View;
use shomei_store::s2::{Comparison, Mismatch, first_difference};
use std::rc::Rc;

/// What came of a command that declares something else than a theorem.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Made {
    /// All that Shomei made is what the host made.
    Own,
    /// All that S2 compares is the host's, but the lemmas that a proof inside a term became (`f._proof_1`) are others
    /// or numbered otherwise: no user can name them.  What Shomei made cannot stand among the host's, so the host's
    /// stands, and this is no declaration of Shomei's own.
    Inner(String),
    /// Shomei made something else than the host: an S2 violation, unless the host's is taken (it is).
    Differs(String),
    Unsupported(String),
    /// Shomei's elaboration ended in an error, with nothing unsupported noted.
    Failed(String),
}

impl Made {
    /// Why the declarations are the host's.
    pub fn reason(&self) -> Option<String> {
        match self {
            Made::Own => None,
            Made::Inner(_) => Some("the lemmas of the proofs inside it are numbered otherwise than the host's".into()),
            Made::Differs(_) => Some("what Shomei made is not the host's".into()),
            Made::Unsupported(why) => Some(format!("unsupported: {}", first_line(why))),
            Made::Failed(why) => Some(format!("failed: {}", first_line(why))),
        }
    }
}

#[derive(Clone, Debug)]
pub struct DefinitionRecord {
    pub module: String,
    /// The kind of the command (`definition`, `instance`, `structure`, …), with the way it recurses when it does.
    pub kind: String,
    /// The host's first declaration of the command.
    pub name: String,
    pub line: usize,
    pub made: Made,
    pub seconds: f64,
    /// The host's declarations that the command made, by their main names, and with [`Made::Own`] Shomei's of the
    /// ones that are not the host's term for term (their proofs are others, or the numbers of their hygienic names).
    pub names: Vec<String>,
    pub own: Vec<Decl>,
    /// The host's declarations placed with the command that were made on demand.
    pub on_demand: Vec<String>,
}

/// The command of the kinds this is about, by a word; none for another.
fn kind_word(names: &Names, inner: &Stx) -> Option<String> {
    let of_declaration = |d: &Stx| {
        let kind = kind_name(names, d).rsplit('.').next().unwrap_or_default().to_string();
        match kind.as_str() {
            "theorem" | "example" => None,
            "structure" if d.args().first().is_some_and(|k| kind_name(names, k).ends_with("classTk")) => Some("class".to_string()),
            _ => Some(kind),
        }
    };
    match kind_name(names, inner).as_str() {
        "Lean.Parser.Command.declaration" => of_declaration(inner.args().get(1)?),
        "Lean.Parser.Command.mutual" => {
            let members = inner.args().get(1)?.args();
            let kinds: Vec<String> = members.iter().filter_map(|m| of_declaration(m.args().get(1)?)).collect();
            Some(format!("mutual {}", kinds.first()?))
        }
        "Lean.Parser.Command.deriving" => Some("deriving".into()),
        _ => None,
    }
}

/// The modifier (`partial`, `unsafe`) by which a declaration, or one of a `mutual` block, is no part of what is
/// proved (`language/declarations.md`: left to the host).
fn left_modifier(names: &Names, inner: &Stx) -> Option<&'static str> {
    let modified = |d: &Stx, word: &str| kind_name(names, d) == "Lean.Parser.Command.declaration" && d.args().first().is_some_and(|m| m.args().iter().skip(3).any(|slot| has_atom(slot, word)));
    let members: Vec<&Stx> = match kind_name(names, inner).as_str() {
        "Lean.Parser.Command.mutual" => inner.args().get(1).map(|l| l.args().iter().collect()).unwrap_or_default(),
        _ => vec![inner],
    };
    ["partial", "unsafe"].into_iter().find(|word| members.iter().any(|d| modified(d, word)))
}

/// Whether the record says something of a declaration that Shomei keeps too.  Not: where it stands in the file, what
/// is the compiler's, what modules use.
fn is_compared(record: &Record) -> bool {
    !matches!(
        record,
        Record::DeclRanges { .. } | Record::Alias { .. } | Record::ExtraModUse { .. } | Record::IndirectModUse { .. } | Record::Tag(Tag::Namespace | Tag::Noncomputable | Tag::Meta, _)
    )
}

fn describe(store: &shomei_store::Store, host: &Decl, own: &Decl, what: &Mismatch) -> String {
    let name = |n: &NameId| store.names.display(*n).to_string();
    let constant = |d: &Decl, n: &NameId| d.consts().into_iter().find(|c| c.name == *n).cloned();
    let value = |d: &Decl| match d {
        Decl::Def { value, .. } | Decl::Opaque { value, .. } => Some(*value),
        _ => None,
    };
    let differ = |a, b| match (a, b) {
        (Some(a), Some(b)) => first_difference(store, a, b).unwrap_or_default(),
        _ => String::new(),
    };
    match what {
        Mismatch::Kind { left, right } => format!("`{}` is a {right} for the host's {left}", name(&host.main_name())),
        Mismatch::Names => format!("the constants of `{}` have other names", name(&host.main_name())),
        Mismatch::LevelParams(n) => format!("the universe parameters of `{}`", name(n)),
        Mismatch::Type(n) => format!("the type of `{}`: {}", name(n), differ(constant(own, n).map(|c| c.ty), constant(host, n).map(|c| c.ty))),
        Mismatch::Value(n) => format!("the value of `{}`: {}", name(n), differ(value(own), value(host))),
        Mismatch::Field(n, field) => format!("the {field} of `{}`", name(n)),
    }
}

/// What a command that declares something came to, before the host's part of it is taken up.
pub(super) struct Attempt {
    kind: String,
    made: std::result::Result<Declared, String>,
    seconds: f64,
}

impl Run<'_> {
    /// Elaborate the command when it declares something else than a theorem.
    pub(super) fn define(&mut self, stx: &Stx, k: usize, syntax: &Syntax) -> Option<Attempt> {
        if !self.work.judge || !self.work.proofs || self.work.native || self.work.holes {
            return None;
        }
        let names = self.elab.names();
        let inner = innermost(names, stx);
        let mut kind = kind_word(names, inner)?;
        let left = left_modifier(names, inner);
        let guarded = map_innermost(names, stx, &mut |inner| Some(inner.clone())).is_none();
        let host = &self.placement.decls_of[k];
        let records = self.placement.records_of[k].iter().map(|&i| &self.placement.records[i]);
        // What the host made nothing of (an error under `#guard_msgs`) or for metaprograms only (D25) is not asked
        // for.
        let first = host.first().map(|&i| self.work.module.elab_decls[i].main_name())?;
        for record in records {
            match record {
                Record::Tag(Tag::Meta, n) if n.id() == first => return None,
                Record::StructuralRec { .. } if !kind.ends_with(')') => kind.push_str(" (structural)"),
                Record::Tag(Tag::WfRec, _) if !kind.ends_with(')') => kind.push_str(" (well-founded)"),
                Record::Tag(Tag::PartialFixpoint, _) if !kind.ends_with(')') => kind.push_str(" (fixpoint)"),
                _ => {}
            }
        }
        let left_out = match (&self.tainted, left, guarded) {
            (Some(why), ..) => Some(format!("after {why}")),
            (_, Some(word), _) => Some(format!("a declaration that is `{word}`")),
            (.., true) => Some("a declaration under `#guard_msgs`".into()),
            _ => None,
        };
        if let Some(why) = left_out {
            return Some(Attempt { kind, made: Err(why), seconds: 0.0 });
        }
        let started = Instant::now();
        shomei_elab::tactic_dump::pause(true);
        let made = self.elab.declared(stx, syntax.clone());
        shomei_elab::tactic_dump::pause(false);
        Some(Attempt { kind, made: Ok(made), seconds: started.elapsed().as_secs_f64() })
    }

    /// Compare what the command came to with the host's, which has been taken up.
    pub(super) fn compare_definition(&mut self, attempt: Attempt, k: usize, line: usize) {
        let (module, store) = (self.work.module, &self.work.env.store);
        let show = |n: NameId| store.names.display(n).to_string();
        // The host's of the command: what it made, and what was made on demand later.
        let (mut host, mut on_demand): (Vec<&Decl>, Vec<&Decl>) = Default::default();
        let mut elsewhere: Vec<&Decl> = Vec::new();
        let mut demanded: FxHashSet<NameId> = FxHashSet::default();
        for &i in &self.placement.decls_of[k] {
            let decl = &module.elab_decls[i];
            if self.is_on_demand(decl.main_name()) {
                demanded.extend(decl.consts().iter().map(|c| c.name));
                on_demand.push(decl);
            } else {
                host.push(decl);
            }
        }
        // One made on demand of another module's constant is placed with no command, and one of a command before may
        // have been made for this one.
        if let Ok(d) = &attempt.made {
            let placed: FxHashSet<NameId> = host.iter().chain(&on_demand).map(|d| d.main_name()).collect();
            let more: FxHashSet<NameId> = d.decls.iter().flatten().map(|d| d.main_name()).filter(|n| !placed.contains(n)).collect();
            let more: Vec<&Decl> = module.elab_decls.iter().filter(|d| more.contains(&d.main_name())).collect();
            for decl in more {
                if self.is_on_demand(decl.main_name()) {
                    demanded.extend(decl.consts().iter().map(|c| c.name));
                    elsewhere.push(decl);
                }
            }
        }
        // Or the environment has one of its name already, of a module that the file does not see: the project's
        // declarations have it once.
        let known: Vec<Decl> = match &attempt.made {
            Ok(d) => {
                let found: FxHashSet<NameId> = host.iter().chain(&on_demand).chain(&elsewhere).map(|d| d.main_name()).collect();
                let more: Vec<NameId> = d.decls.iter().flatten().map(|d| d.main_name()).filter(|n| !found.contains(n)).collect();
                let more: Vec<NameId> = more.into_iter().filter(|&n| self.is_on_demand(n)).collect();
                more.iter().filter_map(|&n| self.work.env.find_anywhere(n)).map(|c| self.work.env.decl(c.row.unit)).collect()
            }
            Err(_) => Vec::new(),
        };
        demanded.extend(known.iter().flat_map(|d| d.consts()).map(|c| c.name));
        elsewhere.extend(&known);
        let mut own = Vec::new();
        let made = match &attempt.made {
            Err(why) => Made::Unsupported(why.clone()),
            Ok(d) if !d.outcome.unsupported.is_empty() => Made::Unsupported(d.outcome.unsupported.join("; ")),
            Ok(d) if !d.outcome.errors.is_empty() => Made::Failed(d.outcome.errors[0].clone()),
            Ok(d) => {
                elsewhere.extend(&on_demand);
                let (differences, inner) = self.differences(d, &host, &elsewhere, &demanded, k);
                if differences.is_empty() && !inner.is_empty() {
                    Made::Inner(inner.join("\n"))
                } else if differences.is_empty() {
                    let hosts: FxHashSet<NameId> = host.iter().map(|d| d.main_name()).collect();
                    own = d.decls.iter().flatten().filter(|d| hosts.contains(&d.main_name()) && !host.contains(d)).cloned().collect();
                    Made::Own
                } else {
                    Made::Differs(differences.join("\n"))
                }
            }
        };
        let name = host.iter().chain(&on_demand).map(|d| show(d.main_name())).next().unwrap_or_default();
        if let Ok(wanted) = std::env::var("SHOMEI_DEBUG_DEFINITION")
            && name.ends_with(&wanted)
            && let Ok(d) = &attempt.made
        {
            self.debug_definition(&name, d, &host, k);
            eprintln!("[debug] {name}: on demand {:?}", on_demand.iter().map(|d| show(d.main_name())).collect::<Vec<_>>());
            eprintln!("[debug] {name}: {made:?}");
        }
        self.report.definitions.push(DefinitionRecord {
            module: module.display.clone(),
            kind: attempt.kind,
            name,
            line,
            made,
            seconds: attempt.seconds,
            names: host.iter().map(|d| show(d.main_name())).collect(),
            own,
            on_demand: on_demand.iter().map(|d| show(d.main_name())).collect(),
        });
    }

    fn debug_definition(&self, name: &str, d: &Declared, host: &[&Decl], k: usize) {
        for c in &d.outcome.consts {
            eprintln!("[debug] {name}: made {} : {}", self.elab.display(c.name), self.elab.show(c.ty));
            if let Some(value) = c.value_if_ready() {
                eprintln!("[debug]     := {}", self.elab.show(value));
            }
        }
        for c in host.iter().flat_map(|d| consts_of_decl(d)) {
            eprintln!("[debug] {name}: host {} : {}", self.elab.display(c.name), self.elab.show(c.ty));
            if let Some(value) = c.value_if_ready() {
                eprintln!("[debug]     := {}", self.elab.show(value));
            }
        }
        let names = self.elab.names();
        d.records.iter().for_each(|r| eprintln!("[debug] {name}: record {}", r.to_json(names)));
        self.placement.records_of[k].iter().for_each(|&i| eprintln!("[debug] {name}: host's record {}", self.placement.records[i].to_json(names)));
        d.outcome.errors.iter().for_each(|e| eprintln!("[debug] {name}: error: {e}"));
    }

    /// Whether a constant is one Lean makes when something refers to it (or a part of one).
    fn is_on_demand(&mut self, name: NameId) -> bool {
        let mut at = Name::from(name);
        while at != Name::ANON {
            if self.elab.is_reserved_name(at.id()) || self.is_of_a_matcher(at) || self.is_of_a_packed_function(at) {
                return true;
            }
            at = self.elab.names().prefix(at);
        }
        false
    }

    /// Whether a constant is one of those Lean realizes of a matcher: its splitter, its equations, the lemma that moves
    /// an argument into its alternatives.
    fn is_of_a_matcher(&mut self, name: Name) -> bool {
        let names = self.elab.names();
        let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit() || b == b'_');
        let matcher = |s: &str| s == "casesOn" || ["match_", "_sparseCasesOn_"].iter().any(|k| s.strip_prefix(k).is_some_and(digits));
        let of = |s: &str| s == "splitter" || s == "_arg_pusher" || ["eq_", "congr_eq_"].iter().any(|k| s.strip_prefix(k).is_some_and(digits));
        names.last_str(name).is_some_and(of) && names.last_str(names.prefix(name)).is_some_and(matcher)
    }

    /// Whether a constant is the induction principle of the function of one argument that a well-founded recursion is
    /// packed into: Lean makes it on the way to the principle of the functions themselves, under a name that nothing
    /// can refer to before.
    fn is_of_a_packed_function(&self, name: Name) -> bool {
        let names = self.elab.names();
        names.last_str(name).is_some_and(|s| matches!(s, "induct" | "induct_unfolding"))
            && names.last_str(names.prefix(name)).is_some_and(|s| matches!(s, "_unary" | "_mutual"))
    }

    /// Whether a constant is by its name a lemma that a proof inside a term became: `f._proof_3`, `f._simp_1_2`.
    fn is_inner_lemma(&self, name: NameId) -> bool {
        self.elab.names().last_str(Name::from(name)).is_some_and(|last| {
            let mut parts = last.strip_prefix('_').unwrap_or_default().split('_');
            let kind = parts.next().is_some_and(|k| !k.is_empty() && k.bytes().all(|b| b.is_ascii_alphabetic()));
            let numbers: Vec<&str> = parts.collect();
            kind && !numbers.is_empty() && numbers.iter().all(|k| !k.is_empty() && k.bytes().all(|b| b.is_ascii_digit()))
        })
    }

    /// Every way in which what Shomei made of a command is not what the host made of it: what S2 speaks of, and apart
    /// from it what is of the lemmas inside alone.
    fn differences(&mut self, made: &Declared, host: &[&Decl], on_demand: &[&Decl], demanded: &FxHashSet<NameId>, k: usize) -> (Vec<String>, Vec<String>) {
        let store = &self.work.env.store;
        let show = |n: NameId| store.names.display(n).to_string();
        let (mut out, mut inside) = (Vec::new(), Vec::new());
        let theorems: FxHashSet<NameId> = host.iter().chain(on_demand).copied().chain(made.decls.iter().flatten()).filter(|d| matches!(d, Decl::Thm { .. })).map(|d| d.main_name()).collect();
        let env = self.work.env.clone();
        let everything = View::everything(env.module_count());
        let is_theorem = |n: NameId| theorems.contains(&n) || env.find_const(&everything, n).is_some_and(|c| ConstKind::from_index(c.row.kind) == ConstKind::Thm);
        let mut comparison = Comparison::new(store, &is_theorem);
        // What the command made on demand is compared as the rest, but nothing is missing when it did not make it: the
        // host may have made it for something later.
        let hosts: FxHashMap<NameId, &Decl> = host.iter().chain(on_demand).map(|&d| (d.main_name(), d)).collect();
        let mut seen: FxHashSet<NameId> = FxHashSet::default();
        for decl in &made.decls {
            let decl = match decl {
                Ok(decl) => decl,
                Err(name) => {
                    out.push(format!("`{}`: its terms are not closed", self.elab.display(*name)));
                    continue;
                }
            };
            seen.insert(decl.main_name());
            let out = if theorems.contains(&decl.main_name()) && self.is_inner_lemma(decl.main_name()) { &mut inside } else { &mut out };
            match hosts.get(&decl.main_name()) {
                None => out.push(format!("`{}`, which the host does not make", show(decl.main_name()))),
                Some(host) => out.extend(comparison.compare(host, decl).iter().map(|what| describe(store, host, decl, what))),
            }
        }
        for decl in host.iter().filter(|d| !seen.contains(&d.main_name())) {
            let inner = matches!(decl, Decl::Thm { .. }) && self.is_inner_lemma(decl.main_name());
            (if inner { &mut inside } else { &mut out }).push(format!("the host's `{}` is not made", show(decl.main_name())));
        }
        // How the file shows the constants to importers.
        if let Some(kinds) = exported_kinds(self.work.module) {
            for (name, shown) in &made.shown {
                let Some(decl) = host.iter().find(|d| d.consts().iter().any(|c| c.name == name.id())) else { continue };
                let hosts = match kinds.get(&name.id()) {
                    None => Exported::Absent,
                    Some(kind) if *kind == kind_of(decl, name.id()) => Exported::AsIs,
                    Some(_) => Exported::Axiom,
                };
                if hosts != *shown {
                    out.push(format!("`{}` is shown to importers as {shown:?} for the host's {hosts:?}", self.elab.display(*name)));
                }
            }
        }
        // What else is recorded: as many of each, in whatever order.
        let names = self.elab.names();
        let mut balance: std::collections::BTreeMap<(bool, String), i32> = Default::default();
        let told = |record: &Record| is_compared(record) && subject(record).is_some_and(|s| !demanded.contains(&s.id()));
        let key = |record: &Record| {
            let inner = subject(record).is_some_and(|s| theorems.contains(&s.id()) && self.is_inner_lemma(s.id()));
            (inner, record.to_json(names).to_string())
        };
        for record in made.records.iter().filter(|r| told(r)) {
            *balance.entry(key(record)).or_default() += 1;
        }
        for &i in &self.placement.records_of[k] {
            let record = &self.placement.records[i];
            if told(record) {
                *balance.entry(key(record)).or_default() -= 1;
            }
        }
        for ((inner, record), n) in balance.into_iter().filter(|(_, n)| *n != 0) {
            (if inner { &mut inside } else { &mut out }).push(match n > 0 {
                true => format!("a record the host does not have: {record}"),
                false => format!("the host's record is not made: {record}"),
            });
        }
        (out, inside)
    }
}

/// Where the declarations of the commands judged come from, for the project check: by the name of each.
#[derive(Default)]
pub(crate) struct Definitions {
    records: Vec<Rc<DefinitionRecord>>,
    of: FxHashMap<String, (Rc<DefinitionRecord>, bool)>,
}

impl Definitions {
    /// Take up what was found of a module; the discrepancies among it are told.
    pub(crate) fn extend(&mut self, records: Vec<DefinitionRecord>, discrepancies: &mut Vec<String>) {
        for record in records {
            if let Made::Differs(how) = &record.made {
                discrepancies.push(format!("{}:{}: {}: what Shomei made is not the host's: {}", record.module, record.line, record.name, first_line(how)));
            }
            let record = Rc::new(record);
            self.records.push(record.clone());
            self.of.extend(record.names.iter().map(|n| (n.clone(), (record.clone(), false))));
            self.of.extend(record.on_demand.iter().map(|n| (n.clone(), (record.clone(), true))));
        }
    }

    /// All of it, in order.
    pub(crate) fn into_records(self) -> Vec<DefinitionRecord> {
        drop(self.of);
        self.records.into_iter().map(|r| Rc::try_unwrap(r).unwrap_or_else(|r| (*r).clone())).collect()
    }

    /// The origin of the host's declaration `decl`, called `name`: Shomei's own when Shomei made the same of its
    /// command and the kernel accepts it as Shomei made it (what is the host's term for term is checked as the host's).
    pub(crate) fn origin(&self, name: &str, store: &shomei_store::Store, checker: Option<&mut Checker>, view: &View, discrepancies: &mut Vec<String>) -> (Origin, Duration, Option<String>) {
        let Some((record, on_demand)) = self.of.get(name) else { return (Origin::DeclFallback, Duration::ZERO, None) };
        if *on_demand {
            return (Origin::DeclFallback, Duration::ZERO, Some("made on demand".into()));
        }
        // The time is the command's, told once.
        let time = if record.names.first().is_some_and(|n| n == name) { Duration::from_secs_f64(record.seconds) } else { Duration::ZERO };
        if let Some(reason) = record.made.reason() {
            return (Origin::DeclFallback, time, Some(reason));
        }
        let Some(checker) = checker else { return (Origin::DeclFallback, time, Some("the kernel is not asked".into())) };
        let own = record.own.iter().find(|d| store.names.display(d.main_name()) == name);
        match own.map(|decl| checker.check_dry(view, decl)) {
            None | Some(KernelOutcome::Accepted) => (Origin::Own, time, None),
            Some(KernelOutcome::Rejected(message)) => {
                discrepancies.push(format!("{}: {name}: the kernel rejects the declaration Shomei made: {}", record.module, first_line(&message)));
                (Origin::DeclFallback, time, Some("the kernel rejects the declaration Shomei made".into()))
            }
            Some(KernelOutcome::Undecided(message)) => (Origin::DeclFallback, time, Some(format!("the kernel has no verdict on the declaration Shomei made: {}", first_line(&message)))),
            Some(KernelOutcome::Refused(_)) => (Origin::DeclFallback, time, Some("the declaration Shomei made mentions something that is not in the environment".into())),
        }
    }
}
