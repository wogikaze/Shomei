//! The proofs of a module taken apart (`architecture/pipeline.md`, 証明の中の独立な部分): the elaborators of
//! several threads go through the module alike, each leaving to the others the parts it does not get, and what they
//! made is put together.
use crate::statements::{ModuleWork, Proof, StatementReport, elaborate_module};
use rustc_hash::{FxHashMap, FxHashSet};
use shomei_elab::elab::sub_proof::{PartOutcome, Share};
use shomei_elab::name::Names;
use shomei_host::HostError;
use shomei_store::Decl;
use shomei_store::name::NameId;
use std::sync::{Arc, Mutex};

/// How proofs are taken apart.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Parts {
    /// The elaborators that share the parts of a module.
    pub workers: usize,
    /// The fewest tokens of a part.
    pub least: usize,
    /// The tokens from which on a proof with parts in it is not a part itself.
    pub split: usize,
}

impl Default for Parts {
    fn default() -> Self {
        Parts { workers: 1, least: 24, split: 160 }
    }
}

/// [`Parts`] as one of the elaborators has them.
#[derive(Clone)]
pub(crate) struct PartsWork {
    pub share: Share,
    pub least: usize,
    pub split: usize,
}

/// A part of a theorem's proof, and what became of it.
#[derive(Clone, Debug)]
pub struct PartRecord {
    /// The name of its theorem.
    pub name: String,
    pub outcome: PartOutcome,
    /// Where its tactics stand in the source.
    pub range: Option<(u32, u32)>,
    /// Whether its context has a variable with a value.
    pub has_let: bool,
    pub seconds: f64,
}

/// [`elaborate_module`] by several elaborators, when `parts` says so: the report is as the first one's, with every
/// part as made by the one that got it.
pub(crate) fn elaborate_module_in_parts(work: &ModuleWork, names: &mut Names, report: &mut StatementReport, parts: Option<Parts>) -> Result<crate::statements::Elaborated, HostError> {
    let Some(parts) = parts else { return elaborate_module(work, names, report) };
    if parts.workers <= 1 || !work.judge || !work.proofs {
        let taken = PartsWork { share: Share::All, least: parts.least, split: parts.split };
        let mut own = StatementReport::default();
        let elaborated = elaborate_module(&ModuleWork { parts: Some(&taken), ..*work }, names, &mut own)?;
        settle(&mut own);
        report.absorb(own);
        return Ok(elaborated);
    }
    // A part goes to whoever reaches it first.
    let taken: Arc<Mutex<FxHashSet<String>>> = Default::default();
    let claim = {
        let taken = taken.clone();
        move |name: &str| taken.lock().unwrap().insert(name.to_string())
    };
    let shared = PartsWork { share: Share::Asked(Arc::new(claim)), least: parts.least, split: parts.split };
    let work = ModuleWork { parts: Some(&shared), ..*work };
    let (mut first, mut others) = (None, Vec::new());
    std::thread::scope(|scope| -> Result<(), HostError> {
        let helpers: Vec<_> = (1..parts.workers)
            .map(|_| {
                let (work, mut names) = (&work, names.clone());
                std::thread::Builder::new()
                    .stack_size(1 << 30)
                    .spawn_scoped(scope, move || {
                        let mut report = StatementReport::default();
                        elaborate_module(work, &mut names, &mut report).map(|_| report)
                    })
                    .map_err(|e| HostError(format!("a thread to elaborate on: {e}")))
            })
            .collect::<Result<_, _>>()?;
        let mut own = StatementReport::default();
        let elaborated = elaborate_module(&work, names, &mut own)?;
        first = Some((elaborated, own));
        for helper in helpers {
            others.push(helper.join().map_err(|_| HostError("an elaborator of a module's parts stopped".into()))??);
        }
        Ok(())
    })?;
    let (elaborated, mut own) = first.expect("the first elaborator's");
    put_together(work.env, &mut own, others);
    settle(&mut own);
    report.absorb(own);
    Ok(elaborated)
}

/// The parts the others elaborated in the places the first left them.
fn put_together(env: &shomei_store::env::Env, own: &mut StatementReport, others: Vec<StatementReport>) {
    let store = &env.store;
    let name_of = |d: &Decl| store.names.display(d.main_name()).to_string();
    for (index, record) in own.theorems.iter_mut().enumerate() {
        let theirs: Vec<_> = others.iter().map(|o| &o.theorems[index]).collect();
        debug_assert!(theirs.iter().all(|t| t.name == record.name));
        record.proof_seconds += theirs.iter().map(|t| t.proof_seconds).sum::<f64>();
        for theirs in &theirs {
            record.split += theirs.split;
        }
        // Whoever has the reason has it for all.
        if !matches!(record.proof, Proof::Own { .. }) {
            continue;
        }
        if let Some(other) = theirs.iter().find(|t| !matches!(t.proof, Proof::Own { .. })) {
            record.proof = Proof::Failed(format!("the elaborators of the proof's parts disagree: {:?}", other.proof));
            continue;
        }
        let Proof::Own { theorem, apart } = &mut record.proof else { continue };
        let mut made: FxHashMap<String, Decl> = FxHashMap::default();
        let mut diverged = None;
        for decl in std::mem::take(apart).into_iter().chain(theirs.iter().flat_map(|t| match &t.proof {
            Proof::Own { apart, .. } => apart.clone(),
            _ => Vec::new(),
        })) {
            let name = name_of(&decl);
            match made.get(&name) {
                // A hole gives way to what fills it.
                Some(Decl::Axiom { .. }) | None => {
                    made.insert(name, decl);
                }
                Some(_) if matches!(decl, Decl::Axiom { .. }) => {}
                Some(there) => {
                    if there != &decl {
                        diverged = Some(name);
                    }
                }
            }
        }
        for t in &theirs {
            if let Proof::Own { theorem: other, .. } = &t.proof
                && other != theorem
            {
                diverged = Some(record.name.clone());
            }
            for (mine, other) in record.parts.iter_mut().zip(&t.parts) {
                if mine.outcome == PartOutcome::Left && other.outcome != PartOutcome::Left {
                    *mine = other.clone();
                }
            }
            // The parts of parts, which only the elaborator of the outer one has.
            let known: FxHashSet<&str> = record.parts.iter().map(|p| p.name.as_str()).collect();
            let more: Vec<PartRecord> = t.parts.iter().filter(|p| !known.contains(p.name.as_str())).cloned().collect();
            record.parts.extend(more);
        }
        *apart = in_order(env, made.into_values().collect());
        if let Some(what) = diverged {
            record.proof = Proof::Failed(format!("the elaborators of the proof's parts made `{what}` differently"));
        }
    }
}

/// A theorem with a part that nobody proved is not proved: the first such part's reason is the theorem's.
fn settle(report: &mut StatementReport) {
    for record in &mut report.theorems {
        if !matches!(record.proof, Proof::Own { .. }) {
            continue;
        }
        let missing = record.parts.iter().find_map(|p| match &p.outcome {
            PartOutcome::Proved => None,
            PartOutcome::Left => Some(Proof::Failed(format!("no elaborator took the part {}", p.name))),
            PartOutcome::Unsupported(why) => Some(Proof::Unsupported(why.clone())),
            PartOutcome::Failed(why) => Some(Proof::Failed(why.clone())),
        });
        if let Some(proof) = missing {
            record.proof = proof;
        }
    }
}

/// The declarations so that each comes after the ones it mentions; alike whatever order they are given in.
fn in_order(env: &shomei_store::env::Env, mut decls: Vec<Decl>) -> Vec<Decl> {
    let display = |d: &Decl| env.store.names.display(d.main_name()).to_string();
    decls.sort_by_key(display);
    let place: FxHashMap<NameId, usize> = decls.iter().enumerate().flat_map(|(i, d)| d.consts().into_iter().map(move |c| (c.name, i))).collect();
    let needs: Vec<Vec<usize>> = decls
        .iter()
        .map(|d| {
            let (mut seen, mut names) = (FxHashSet::default(), Vec::new());
            for e in d.exprs() {
                crate::kernel::mentioned(env, e, &mut seen, &mut names);
            }
            names.iter().filter_map(|n| place.get(n).copied()).collect()
        })
        .collect();
    fn visit(i: usize, needs: &[Vec<usize>], done: &mut [bool], out: &mut Vec<usize>) {
        if std::mem::replace(&mut done[i], true) {
            return;
        }
        for &j in &needs[i] {
            visit(j, needs, done, out);
        }
        out.push(i);
    }
    let (mut done, mut order) = (vec![false; decls.len()], Vec::new());
    for i in 0..decls.len() {
        visit(i, &needs, &mut done, &mut order);
    }
    let mut decls: Vec<Option<Decl>> = decls.into_iter().map(Some).collect();
    order.into_iter().filter_map(|i| decls[i].take()).collect()
}
