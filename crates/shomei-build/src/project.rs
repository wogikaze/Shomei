//! Checking a project (`architecture/pipeline.md`, `fallback.md`).
//!
//! The host builds the project and writes each module's declarations and
//! auxiliary information.  The modules are processed in import order.  Of
//! each, Shomei elaborates what it can itself, which at this stage of the
//! roadmap is the statements of theorems: a theorem whose statement Shomei
//! made takes its proof from the host (the proof-body stage), every other
//! declaration is the host's (the declaration stage).  With Leap as the
//! host, which writes no elaboration data, a module is the host's whole
//! (the module stage).  The bundled kernel checks every declaration on top
//! of the dependencies' pack, and the module joins the environment, so
//! that the modules downstream see it like a dependency.
//!
//! A theorem's statement that Shomei made is the host's term for term
//! (`shomei_store::s2`, up to the numbering of hygienic binder names, which
//! the kernel does not see), so the kernel's check of the host's
//! declaration is the check of the host's proof against Shomei's
//! statement.  A statement that is not the host's is recorded as a
//! discrepancy (a candidate violation of S2), and the declaration is the
//! host's.
//!
//! What was found of a module is kept by the key of what it was processed
//! from (`toolchain/build-and-cache.md`): its source and what the modules
//! it imports show.  A module whose key is the same is not elaborated or
//! checked again.

mod ahead;
mod module;

use crate::{
    kernel::{Checker, Outcome, Refusal, mentioned},
    measure::{Meter, Part, Stage, peak_memory, stages_json},
    pack_build::{PackOptions, build_pack, is_current, locate},
};
use module::{Before, Found, Plan, Progress, ProjectModule, Source};
use rustc_hash::{FxHashMap, FxHashSet};
use sha2::{Digest, Sha256};
use shomei_elab::clock::{self, Split, Timer, WORKS};
use shomei_host::{
    DeclFiles, ExportRequest, Host, HostError, Level, Workspace,
    read::{read_aux, read_decls, read_modules},
    tool,
    toolchain::LEAN_VERSION,
};
use shomei_store::{
    Decl, NameId, Store,
    aux::{AuxInfo, ConstKind, Entry},
    env::{Env, ModuleAux, View},
    pack::{self, Pack, PackInfo},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
    sync::Arc,
    time::Duration,
};

type Result<T> = std::result::Result<T, HostError>;

fn fail<T>(message: impl Into<String>) -> Result<T> {
    Err(HostError(message.into()))
}

/// When the bundled kernel checks the declarations (`toolchain/cli.md`).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum KernelPolicy {
    /// Each declaration when it is made.
    #[default]
    EachDecl,
    /// Every declaration after the last was made.  While all modules come
    /// from the host whole, this is the same as [`KernelPolicy::EachDecl`].
    AtEnd,
    /// Not at all: the declarations are recorded as not verified.
    Skip,
}

impl KernelPolicy {
    pub fn name(self) -> &'static str {
        match self {
            KernelPolicy::EachDecl => "decl",
            KernelPolicy::AtEnd => "end",
            KernelPolicy::Skip => "none",
        }
    }

    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "decl" => Some(KernelPolicy::EachDecl),
            "end" => Some(KernelPolicy::AtEnd),
            "none" => Some(KernelPolicy::Skip),
            _ => None,
        }
    }
}

/// How a project is checked.
#[derive(Clone, Debug)]
pub struct ProjectOptions {
    /// Modules to check, with the modules of the project they import.
    /// Empty for the project's default targets.
    pub targets: Vec<String>,
    /// The modules whose import closure is the dependencies' pack.  The
    /// default is the roots of the libraries the project imports
    /// ([`dependency_roots`]).  Modules of the dependencies that the pack
    /// does not hold are taken from the host like the project's own, so a
    /// pack of a large library can be shared by projects that add others.
    pub pack_roots: Option<Vec<String>>,
    /// The dependencies' pack.  The default is a file in the cache named
    /// after the dependencies, made when it does not exist.
    pub pack: Option<PathBuf>,
    pub pack_options: PackOptions,
    /// Where the host's files for the project's own modules are written.
    /// The default is `.lake/shomei` in the project.
    pub exports: Option<PathBuf>,
    /// Use the host's files of an earlier run when the sources, the
    /// configuration and the dependencies are the same.
    pub reuse_exports: bool,
    /// The limit for each run of the host.
    pub timeout: Duration,
    pub kernel: KernelPolicy,
    /// The kernel's budget for one declaration.
    pub fuel: Option<usize>,
    /// Axioms a declaration may depend on besides the three standard ones.
    pub allowed_axioms: Vec<String>,
    /// Accept proofs that depend on an axiom that trusts the compiler
    /// (`native_decide`, `bv_decide`), recording the dependency (D21).
    pub allow_compiler_trust: bool,
    /// Take the modules through the stages below the module's (Shomei
    /// elaborates what it can).  Without it, or with a host that writes no
    /// elaboration data, every module is the host's whole.
    pub stages: bool,
    /// Elaborate each module once before anything of the host's is there
    /// for it, and keep what stands when the host's part arrives.
    pub optimistic: bool,
    /// Keep what is found of each module, and do not process again a
    /// module whose source and upstream interfaces are the same.
    pub reuse_modules: bool,
    /// Elaborate the proofs of the theorems whose statements Shomei makes, and take the theorems the kernel
    /// accepts as Shomei proved them for its own.
    pub proofs: bool,
    /// Take the builtins for the code of libraries whose fingerprints are not registered too (D32): their results
    /// are the kernel's to judge, but may not be what the library's own code gives.
    pub unregistered_builtins: bool,
    /// Take the proofs apart, for several elaborators to share (`architecture/pipeline.md`).
    pub parts: Option<crate::parts::Parts>,
    /// Texts to elaborate in the places of the sources of some modules, by module.  The host's part is of the
    /// sources as they are on disk: a text here has to declare the same things at the same places (the line and
    /// column each declaration begins at), as a copy with changes inside proofs does.  For judging changed
    /// proofs (`quality/conformance.md`, 証明破壊) without building the project again.
    pub overlay: Option<std::sync::Arc<FxHashMap<String, String>>>,
    /// The threads that work on the modules at once (1: one after the other, each when all before it are checked).
    /// The report is the same whatever this is.
    pub jobs: usize,
    /// Divide the processor time of the elaboration by kinds of work ([`shomei_elab::clock`]).
    pub clock: bool,
    /// Have the official Lean say what time each declaration takes it ([`crate::host_times`]), with so many of its
    /// processes at once: the weights of the self rate.  None: not asked for.
    pub host_times: Option<usize>,
}

impl Default for ProjectOptions {
    fn default() -> Self {
        Self {
            targets: Vec::new(),
            pack_roots: None,
            pack: None,
            pack_options: PackOptions::default(),
            exports: None,
            reuse_exports: true,
            timeout: Duration::from_secs(4 * 3600),
            kernel: KernelPolicy::default(),
            fuel: None,
            allowed_axioms: Vec::new(),
            allow_compiler_trust: false,
            stages: true,
            optimistic: false,
            reuse_modules: true,
            proofs: true,
            unregistered_builtins: false,
            parts: None,
            overlay: None,
            jobs: 1,
            clock: false,
            host_times: None,
        }
    }
}

/// Where a declaration in the checked environment comes from
/// (`architecture/fallback.md`, "記録する内訳").
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Origin {
    /// Elaborated by Shomei.
    Own,
    /// A theorem whose statement Shomei elaborated, with the host's proof.
    ProofFallback,
    /// Taken from the host, the declaration alone.
    DeclFallback,
    /// Taken from the host with its whole module.
    ModuleFallback,
}

impl Origin {
    pub fn name(self) -> &'static str {
        match self {
            Origin::Own => "own",
            Origin::ProofFallback => "proofBody",
            Origin::DeclFallback => "declaration",
            Origin::ModuleFallback => "module",
        }
    }

    pub fn from_name(name: &str) -> Option<Self> {
        [Origin::Own, Origin::ProofFallback, Origin::DeclFallback, Origin::ModuleFallback].into_iter().find(|o| o.name() == name)
    }
}

/// The state of a declaration (`toolchain/server-api.md`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Status {
    /// The kernel accepted it.
    Checked,
    /// It is in error: the kernel rejected it, or it depends on a
    /// declaration that is.  It is not part of the environment.
    Failed(String),
    /// The kernel accepted it, and it depends on an axiom that is not
    /// allowed.
    Disallowed(String),
    /// It depends on `sorryAx`; the kernel accepted the rest of it.
    Incomplete,
    /// The kernel used up its budget.
    Undecided(String),
    /// The kernel was not asked (`--kernel none`).
    Unverified,
}

impl Status {
    pub fn name(&self) -> &'static str {
        match self {
            Status::Checked => "checked",
            Status::Failed(_) => "failed",
            Status::Disallowed(_) => "disallowed",
            Status::Incomplete => "incomplete",
            Status::Undecided(_) => "undecided",
            Status::Unverified => "unverified",
        }
    }
}

/// What a proof Shomei made costs.
#[derive(Clone, Copy, Debug, Default)]
pub struct ProofCost {
    /// The time the proof took to make.
    pub making: Duration,
    /// Loading what the proof mentions of the libraries into the kernel, where nothing had before.
    pub loading: Duration,
    /// The time the kernel took for it, with the declarations the proof made for itself.
    pub kernel: Duration,
    /// The number of distinct terms in it, with those declarations, and in the host's proof with its own.
    pub size: usize,
    pub host_size: usize,
}

/// One declaration unit of the project.
#[derive(Clone, Debug)]
pub struct DeclRecord {
    pub name: String,
    pub kind: &'static str,
    pub origin: Origin,
    /// Why a theorem is the host's whole: what Shomei met in its
    /// statement.
    pub reason: Option<String>,
    pub status: Status,
    /// The axioms the declaration depends on, sorted.
    pub axioms: Vec<String>,
    /// Depends on an axiom that trusts the compiler.
    pub compiler_trust: bool,
    /// The processor time of the kernel's check of the declaration.
    pub kernel_time: Duration,
    /// The processor time of the kernel's check of the theorem as Shomei proved it, when it proved it: what the
    /// check costs of a theorem that is Shomei's own.
    pub own_kernel_time: Duration,
    /// The processor time Shomei took to elaborate what it made of the declaration.
    pub elab_time: Duration,
    /// Where that went ([`ProjectOptions::clock`]).
    pub split: Split,
    /// The processor time the official Lean takes for the command that declares it, when it was asked
    /// ([`ProjectOptions::host_times`]) and this is the first declaration of the command.
    pub host_time: Option<Duration>,
    /// What the proof Shomei made costs, for a theorem of its own processed in this run (`kernel_time` is the
    /// time of what the environment gets, which is the host's declaration).
    pub proof_cost: Option<ProofCost>,
    /// The parts its proof was taken into ([`ProjectOptions::parts`]).
    pub parts: Vec<crate::parts::PartRecord>,
}

/// One module of the project.
#[derive(Clone, Debug)]
pub struct ModuleRecord {
    pub name: String,
    /// A module of the dependencies that the pack does not hold.  Its
    /// declarations are checked by the kernel like the project's; they are
    /// not the project's, and do not count in its totals.
    pub dependency: bool,
    pub uses_module_system: bool,
    /// What an earlier run found of the module was taken: its source and
    /// what its imports show are the same.
    pub reused: bool,
    pub decls: Vec<DeclRecord>,
    /// The time the host reported for building the module, when it built it.
    pub host_time: Option<Duration>,
    /// What the official Lean takes for the module besides its declarations, when it was asked: its imports, and
    /// the commands that declare nothing.
    pub host_rest: Option<(Duration, Duration)>,
}

/// The result of checking a project.
pub struct ProjectReport {
    pub project: String,
    pub host: &'static str,
    pub pack: PackInfo,
    /// The modules whose import closure is the pack.
    pub roots: Vec<String>,
    /// Where the host's files the pack is made from are kept.
    pub pack_exports: PathBuf,
    pub kernel: KernelPolicy,
    /// The modules of code of the pack's libraries, by whether their builtins are in force
    /// ([`crate::catalog`]); and whether the ones of unregistered code were taken all the same, as asked.
    pub builtins: crate::catalog::Verdict,
    pub unregistered_builtins: bool,
    /// The modules went through the stages below the module's.
    pub staged: bool,
    /// The processor time of the elaboration was divided by kinds of work.
    pub clocked: bool,
    pub modules: Vec<ModuleRecord>,
    /// Statements Shomei made that are not the host's (candidates for a
    /// violation of S2): the declarations are the host's.
    pub discrepancies: Vec<String>,
    /// What came of the commands that declare something else than a theorem (of the modules processed in this run).
    pub definitions: Vec<crate::statements::DefinitionRecord>,
    /// The theorems as Shomei proved them that the kernel turned down (each is among the discrepancies): kept
    /// for asking another kernel why.
    pub rejected: Vec<Decl>,
    /// The stages and what each cost.
    pub stages: Vec<Stage>,
    /// The host's files of an earlier run were used.
    pub reused_exports: bool,
    /// Units of the dependencies the kernel registered on demand.
    pub dependency_units: usize,
    /// The checked environment: the pack with the project's modules.
    pub env: Arc<Env>,
    /// The project's modules in the environment's tables.
    pub module_indices: Vec<u32>,
}

/// The totals of a report.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Totals {
    pub decls: usize,
    pub checked: usize,
    pub failed: usize,
    pub disallowed: usize,
    pub incomplete: usize,
    pub undecided: usize,
    pub unverified: usize,
    pub own: usize,
    /// By the stage of the fallback each came through.
    pub proof_body: usize,
    pub declaration: usize,
    pub module: usize,
}

fn quote(s: &str) -> String {
    let mut out = Vec::new();
    shomei_store::json::write_string(s, &mut out);
    String::from_utf8(out).expect("JSON is UTF-8")
}

impl ProjectReport {
    pub fn totals(&self) -> Totals {
        let mut t = Totals::default();
        for decl in self.modules.iter().filter(|m| !m.dependency).flat_map(|m| &m.decls) {
            t.decls += 1;
            match decl.status {
                Status::Checked => t.checked += 1,
                Status::Failed(_) => t.failed += 1,
                Status::Disallowed(_) => t.disallowed += 1,
                Status::Incomplete => t.incomplete += 1,
                Status::Undecided(_) => t.undecided += 1,
                Status::Unverified => t.unverified += 1,
            }
            match decl.origin {
                Origin::Own => t.own += 1,
                Origin::ProofFallback => t.proof_body += 1,
                Origin::DeclFallback => t.declaration += 1,
                Origin::ModuleFallback => t.module += 1,
            }
        }
        t
    }

    /// The share of the declarations that are Shomei's own, weighted by the time the official Lean takes for each.
    /// None when it was not asked for its times.
    pub fn self_rate_by_time(&self) -> Option<f64> {
        let (mut own, mut all) = (Duration::ZERO, Duration::ZERO);
        for decl in self.modules.iter().filter(|m| !m.dependency).flat_map(|m| &m.decls) {
            let Some(time) = decl.host_time else { continue };
            all += time;
            if decl.origin == Origin::Own {
                own += time;
            }
        }
        (!all.is_zero()).then(|| own.as_secs_f64() / all.as_secs_f64())
    }

    /// The parts of proofs ([`ProjectOptions::parts`]) Shomei proved, and all of them.
    pub fn parts(&self) -> (usize, usize) {
        let parts = || self.modules.iter().filter(|m| !m.dependency).flat_map(|m| &m.decls).flat_map(|d| &d.parts);
        (parts().filter(|p| p.outcome == shomei_elab::elab::sub_proof::PartOutcome::Proved).count(), parts().count())
    }

    /// What the declarations cost: how many Shomei elaborated something of (`own` alone, or all), the processor time
    /// of that by kind of work, and the kernel's.
    pub fn costs(&self, own: bool) -> (usize, Split, Duration) {
        let mut costs = (0, Split::default(), Duration::ZERO);
        for decl in self.modules.iter().filter(|m| !m.dependency).flat_map(|m| &m.decls) {
            if (own && decl.origin != Origin::Own) || decl.elab_time.is_zero() {
                continue;
            }
            costs.0 += 1;
            costs.1 += decl.split;
            costs.2 += decl.own_kernel_time;
        }
        costs
    }

    /// The exit code of `shomei check` (`toolchain/cli.md`): 0 when every
    /// declaration is checked, 1 when one is in error, 2 when none is in
    /// error but one is left without a verdict.
    pub fn exit_code(&self) -> i32 {
        let t = self.totals();
        let dependency = |wanted: fn(&Status) -> bool| {
            self.modules.iter().filter(|m| m.dependency).flat_map(|m| &m.decls).any(|d| wanted(&d.status))
        };
        if dependency(|s| matches!(s, Status::Failed(_))) {
            1
        } else if dependency(|s| matches!(s, Status::Undecided(_))) && t.failed + t.disallowed + t.incomplete == 0 {
            2
        } else if t.failed > 0 || t.disallowed > 0 || t.incomplete > 0 {
            1
        } else if t.undecided > 0 || t.unverified > 0 {
            2
        } else {
            0
        }
    }

    /// The declarations that are not checked, as `module: name: reason`.
    pub fn problems(&self) -> Vec<String> {
        let mut out = Vec::new();
        for module in &self.modules {
            for decl in &module.decls {
                let reason = match &decl.status {
                    Status::Checked | Status::Unverified => continue,
                    Status::Failed(message) | Status::Disallowed(message) => message.clone(),
                    Status::Incomplete => "the proof is not complete (it depends on sorryAx)".to_string(),
                    Status::Undecided(message) => format!("no verdict: {message}"),
                };
                out.push(format!("{}: {}: {reason}", module.name, decl.name));
            }
        }
        out
    }

    /// The report as JSON (`toolchain/cli.md`, "出力").
    pub fn to_json(&self) -> String {
        let t = self.totals();
        let mut out = String::from("{");
        out.push_str(&format!("\"project\":{},\"host\":{},", quote(&self.project), quote(self.host)));
        out.push_str(&format!(
            "\"versions\":{{\"shomei\":{},\"aitp\":{},\"lean\":{},\"hostTool\":{}}},",
            quote(env!("CARGO_PKG_VERSION")),
            quote(shomei_aitp::VERSION),
            quote(LEAN_VERSION),
            quote(&tool::version_id())
        ));
        out.push_str(&format!(
            "\"machine\":{{\"os\":{},\"arch\":{},\"cores\":{}}},",
            quote(std::env::consts::OS),
            quote(std::env::consts::ARCH),
            std::thread::available_parallelism().map_or(1, |n| n.get())
        ));
        out.push_str(&format!(
            "\"pack\":{{\"identity\":{},\"checked\":{},\"roots\":[{}]}},",
            quote(&self.pack.identity_hex()),
            self.pack.checked,
            self.roots.iter().map(|r| quote(r)).collect::<Vec<_>>().join(",")
        ));
        out.push_str(&format!("\"kernel\":{},", quote(self.kernel.name())));
        out.push_str(&format!(
            "\"catalog\":{{\"inForce\":{},\"unregistered\":[{}],\"unregisteredTaken\":{}}},",
            self.builtins.in_force.len(),
            self.builtins.unregistered.iter().map(|m| quote(m)).collect::<Vec<_>>().join(","),
            self.unregistered_builtins
        ));
        out.push_str(&format!(
            "\"totals\":{{\"declarations\":{},\"checked\":{},\"failed\":{},\"disallowed\":{},\"incomplete\":{},\"undecided\":{},\"unverified\":{}}},",
            t.decls, t.checked, t.failed, t.disallowed, t.incomplete, t.undecided, t.unverified
        ));
        // The share of declarations Shomei elaborated itself, by number and
        // weighted by the host's time (`null` when the host was not asked
        // for its times); with none of its own, both are zero.
        let rate = if t.decls == 0 { 0.0 } else { t.own as f64 / t.decls as f64 };
        let by_time = match self.self_rate_by_time() {
            _ if t.own == 0 => "0.000000".to_string(),
            Some(rate) => format!("{rate:.6}"),
            None => "null".to_string(),
        };
        let by_part = match self.parts() {
            (_, 0) => "null".to_string(),
            (proved, all) => format!("{:.6}", proved as f64 / all as f64),
        };
        out.push_str(&format!("\"selfRate\":{{\"byCount\":{rate:.6},\"byTime\":{by_time},\"byPart\":{by_part}}},"));
        for (what, own) in [("elaborated", false), ("own", true)] {
            let (count, split, kernel) = self.costs(own);
            let works: Vec<String> = WORKS.iter().map(|&w| format!("{}:{:.6}", quote(w.name()), split.of(w).as_secs_f64())).collect();
            out.push_str(&format!(
                "\"{what}Cost\":{{\"declarations\":{count},\"elabSeconds\":{:.6},\"divided\":{},\"byWork\":{{{}}},\"kernelSeconds\":{:.6}}},",
                split.total().as_secs_f64(),
                self.clocked,
                works.join(","),
                kernel.as_secs_f64()
            ));
        }
        out.push_str(&format!(
            "\"fallback\":{{\"module\":{},\"declaration\":{},\"proofBody\":{},\"partialProof\":0}},",
            t.module, t.declaration, t.proof_body
        ));
        // Why theorems are the host's whole, by what Shomei met in their statements.
        let mut reasons: BTreeMap<&str, usize> = BTreeMap::new();
        for decl in self.modules.iter().filter(|m| !m.dependency).flat_map(|m| &m.decls) {
            if let Some(reason) = &decl.reason {
                *reasons.entry(reason.as_str()).or_default() += 1;
            }
        }
        let reasons: Vec<String> = reasons.iter().map(|(reason, count)| format!("{}:{count}", quote(reason))).collect();
        out.push_str(&format!("\"unsupported\":{{{}}},\"adoptionMismatches\":{},", reasons.join(","), self.discrepancies.len()));
        out.push_str(&format!(
            "\"staged\":{},\"reusedModules\":{},",
            self.staged,
            self.modules.iter().filter(|m| m.reused).count()
        ));
        out.push_str(&format!(
            "\"reusedExports\":{},\"dependencyUnits\":{},\"peakMemoryBytes\":{},",
            self.reused_exports,
            self.dependency_units,
            peak_memory()
        ));
        out.push_str(&format!("\"stages\":{},\"modules\":[", stages_json(&self.stages)));
        for (i, module) in self.modules.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str(&format!(
                "{{\"name\":{},\"dependency\":{},\"usesModuleSystem\":{},\"reused\":{},",
                quote(&module.name),
                module.dependency,
                module.uses_module_system,
                module.reused
            ));
            match module.host_time {
                Some(time) => out.push_str(&format!("\"hostSeconds\":{:.3},", time.as_secs_f64())),
                None => out.push_str("\"hostSeconds\":null,"),
            }
            if let Some((imports, other)) = module.host_rest {
                out.push_str(&format!("\"hostImportSeconds\":{:.6},\"hostOtherSeconds\":{:.6},", imports.as_secs_f64(), other.as_secs_f64()));
            }
            out.push_str("\"declarations\":[");
            for (j, decl) in module.decls.iter().enumerate() {
                if j > 0 {
                    out.push(',');
                }
                out.push_str(&format!(
                    "{{\"name\":{},\"kind\":{},\"origin\":{},\"status\":{}",
                    quote(&decl.name),
                    quote(decl.kind),
                    quote(decl.origin.name()),
                    quote(decl.status.name())
                ));
                if let Status::Failed(message) | Status::Disallowed(message) | Status::Undecided(message) = &decl.status {
                    out.push_str(&format!(",\"message\":{}", quote(message)));
                }
                if let Some(reason) = &decl.reason {
                    out.push_str(&format!(",\"reason\":{}", quote(reason)));
                }
                out.push_str(&format!(",\"elabSeconds\":{:.6}", decl.elab_time.as_secs_f64()));
                if self.clocked && !decl.elab_time.is_zero() {
                    let works: Vec<String> = WORKS.iter().map(|&w| format!("{}:{:.6}", quote(w.name()), decl.split.of(w).as_secs_f64())).collect();
                    out.push_str(&format!(",\"byWork\":{{{}}}", works.join(",")));
                }
                if let Some(time) = decl.host_time {
                    out.push_str(&format!(",\"hostElabSeconds\":{:.6}", time.as_secs_f64()));
                }
                let axioms: Vec<String> = decl.axioms.iter().map(|a| quote(a)).collect();
                out.push_str(&format!(
                    ",\"axioms\":[{}],\"compilerTrust\":{},\"ownKernelSeconds\":{:.6},\"kernelSeconds\":{:.6}}}",
                    axioms.join(","),
                    decl.compiler_trust,
                    decl.own_kernel_time.as_secs_f64(),
                    decl.kernel_time.as_secs_f64()
                ));
            }
            out.push_str("]}");
        }
        out.push_str("]}");
        out
    }

    /// The breakdown of the run for people (`shomei report`).
    pub fn summary(&self) -> String {
        let t = self.totals();
        let mut out = String::new();
        out.push_str(&format!("project {} (host: {}, kernel: {})\n", self.project, self.host, self.kernel.name()));
        out.push_str(&format!(
            "pack {} ({})\n",
            &self.pack.identity_hex()[..16],
            if self.pack.checked { "checked" } else { "dependencies not checked" }
        ));
        out.push_str(&format!(
            "{} declarations in {} modules: {} checked, {} failed, {} disallowed, {} incomplete, {} undecided, {} unverified\n",
            t.decls,
            self.modules.iter().filter(|m| !m.dependency).count(),
            t.checked,
            t.failed,
            t.disallowed,
            t.incomplete,
            t.undecided,
            t.unverified
        ));
        let rate = if t.decls == 0 { 0.0 } else { 100.0 * t.own as f64 / t.decls as f64 };
        out.push_str(&format!("self rate: {rate:.1}% of declarations ({} of {})", t.own, t.decls));
        if let Some(rate) = self.self_rate_by_time() {
            out.push_str(&format!(", {:.1}% weighted by the time of the official Lean", 100.0 * rate));
        }
        if let (proved, all @ 1..) = self.parts() {
            out.push_str(&format!(", {:.1}% of the parts of proofs ({proved} of {all})", 100.0 * proved as f64 / all as f64));
        }
        out.push('\n');
        if self.clocked {
            for (what, own) in [("what Shomei elaborated", false), ("its own", true)] {
                let (count, split, kernel) = self.costs(own);
                let each = |time: Duration| 1e3 * time.as_secs_f64() / count.max(1) as f64;
                let works: Vec<String> = WORKS.iter().map(|&w| format!("{} {:.2}", w.name(), each(split.of(w)))).collect();
                out.push_str(&format!("processor time for each of {what} ({count}), in ms: {}, kernel {:.2}\n", works.join(", "), each(kernel)));
            }
        }
        out.push_str(&format!(
            "fallback: module {}, declaration {}, proof body {}, partial proof 0\n",
            t.module, t.declaration, t.proof_body
        ));
        if !self.builtins.unregistered.is_empty() {
            out.push_str(&self.builtins.describe(self.unregistered_builtins));
            out.push('\n');
        }
        let reused = self.modules.iter().filter(|m| m.reused).count();
        if reused > 0 {
            out.push_str(&format!("{reused} modules as an earlier run found them (same source, same interfaces upstream)\n"));
        }
        for discrepancy in &self.discrepancies {
            out.push_str(&format!("discrepancy: {discrepancy}\n"));
        }
        let outside: Vec<&ModuleRecord> = self.modules.iter().filter(|m| m.dependency).collect();
        if !outside.is_empty() {
            out.push_str(&format!(
                "{} modules of the dependencies outside the pack ({} declarations) taken from the host\n",
                outside.len(),
                outside.iter().map(|m| m.decls.len()).sum::<usize>()
            ));
        }
        let compiler_trust =
            self.modules.iter().filter(|m| !m.dependency).flat_map(|m| &m.decls).filter(|d| d.compiler_trust).count();
        if compiler_trust > 0 {
            out.push_str(&format!("{compiler_trust} declarations depend on axioms that trust the compiler\n"));
        }
        for stage in &self.stages {
            out.push_str(&format!(
                "  {:<32} {:>9.3} s  cpu {:>9.3} s{}\n",
                stage.name,
                stage.wall.as_secs_f64(),
                stage.cpu.as_secs_f64(),
                stage.instructions.map_or(String::new(), |n| format!("  {:.3e} instructions", n as f64))
            ));
        }
        out
    }
}

/// The project's own modules with their sources: the modules of its
/// default targets, or `targets` with the modules of the project those
/// import.  A target is a module name or the path of a source file.
pub fn project_modules(workspace: &Workspace, targets: &[String]) -> Result<BTreeMap<String, PathBuf>> {
    let mut modules = BTreeMap::new();
    if targets.is_empty() {
        let wanted: Vec<&str> = workspace.default_targets.iter().map(String::as_str).collect();
        let chosen: Vec<_> = workspace.libs.iter().filter(|l| wanted.contains(&l.name.as_str())).collect();
        // Default targets that are not libraries (executables) name no modules.
        let chosen = if chosen.is_empty() { workspace.libs.iter().collect() } else { chosen };
        for lib in chosen {
            modules.extend(workspace.lib_modules(lib)?);
        }
        return Ok(modules);
    }
    let mut pending: Vec<String> = Vec::new();
    for target in targets {
        if !target.ends_with(".lean") {
            pending.push(target.clone());
            continue;
        }
        let file = std::fs::canonicalize(target).map_err(|e| HostError(format!("{target}: {e}")))?;
        let module = workspace.libs.iter().find_map(|lib| {
            let src = std::fs::canonicalize(&lib.src_dir).ok()?;
            let relative = file.strip_prefix(&src).ok()?.with_extension("");
            let name: Vec<String> = relative.iter().map(|part| part.to_string_lossy().into_owned()).collect();
            Some(name.join("."))
        });
        match module {
            Some(module) => pending.push(module),
            None => return fail(format!("{target}: the file is not in a library of the project")),
        }
    }
    if let Some(unknown) = pending.iter().find(|m| workspace.find_module(m).is_none()) {
        return fail(format!("{unknown}: no such module in the project"));
    }
    while let Some(module) = pending.pop() {
        if modules.contains_key(&module) {
            continue;
        }
        // What is imported from outside the project is the dependencies'.
        let Some((_, path)) = workspace.find_module(&module) else { continue };
        let source = std::fs::read_to_string(&path).map_err(|e| HostError(format!("{}: {e}", path.display())))?;
        pending.extend(shomei_syntax::scan::read_header(&source).imports.into_iter().map(|i| i.module));
        modules.insert(module, path);
    }
    Ok(modules)
}

/// The modules the project imports from outside.
fn outside_imports(modules: &BTreeMap<String, PathBuf>) -> Result<BTreeSet<String>> {
    let mut imports = BTreeSet::new();
    for path in modules.values() {
        let source = std::fs::read_to_string(path).map_err(|e| HostError(format!("{}: {e}", path.display())))?;
        let header = shomei_syntax::scan::read_header(&source);
        if !header.is_prelude {
            imports.insert("Init".to_string());
        }
        imports.extend(header.imports.into_iter().map(|i| i.module).filter(|m| !modules.contains_key(m)));
    }
    Ok(imports)
}

/// Where the sources of the dependencies' modules are.
fn dependency_sources(workspace: &Workspace, host: &Host) -> Vec<PathBuf> {
    let mut roots: Vec<PathBuf> = workspace.packages.iter().map(|p| p.dir.clone()).collect();
    roots.push(host.lean.root.join("src/lean"));
    roots.push(host.lean.root.join("src/lean/lake"));
    roots
}

/// The modules whose import closure is the project's dependencies: for each
/// module the project imports from outside, the root of its library
/// (`Mathlib` for `Mathlib.Data.Nat.Basic`) when that root exists.  A
/// library that another of them is built on is left out: its root is in
/// the other's closure, or nearly (what is not is found later and taken
/// from the host).  The libraries that come with Lean (`Std`, `Lean`) are
/// always roots.  Projects with the same dependencies come to the same
/// roots, and share a pack.
pub fn dependency_roots(workspace: &Workspace, host: &Host, modules: &BTreeMap<String, PathBuf>) -> Result<Vec<String>> {
    let sources = dependency_sources(workspace, host);
    let mut roots = BTreeSet::new();
    for module in outside_imports(modules)? {
        let top = module.split('.').next().unwrap_or(&module).to_string();
        let has_root = sources.iter().any(|r| r.join(format!("{top}.lean")).is_file());
        roots.insert(if has_root { top } else { module });
    }
    // The package of each root; none for the toolchain's libraries, which
    // every package is built on.
    let package_of = |root: &str| -> Option<&str> {
        let top = root.split('.').next().unwrap_or(root);
        workspace
            .packages
            .iter()
            .find(|p| p.dir.join(format!("{top}.lean")).is_file() || p.dir.join(top).is_dir())
            .map(|p| p.name.as_str())
    };
    let all: Vec<String> = roots.iter().cloned().collect();
    let below = |root: &str, other: &str| -> bool {
        match (package_of(root), package_of(other)) {
            (Some(mine), Some(theirs)) if mine != theirs => {
                crate::pack_build::dependency_packages(workspace, &[other.to_string()]).iter().any(|(name, _)| name == mine)
            }
            _ => false,
        }
    };
    roots.retain(|root| !all.iter().any(|other| other != root && below(root, other)));
    // The libraries that come with Lean are part of every pack, whole: they
    // are the same for every project, and Shomei reads Lean's own grammar
    // from them.  `Init` is in their closure.
    roots.remove("Init");
    roots.insert("Lean".to_string());
    roots.insert("Std".to_string());
    Ok(roots.into_iter().collect())
}

/// The modules of the dependencies that the project needs and the pack
/// does not hold, with their sources: what the project imports from
/// outside the pack, and what those import, down to the pack.
pub(crate) fn outside_pack(
    workspace: &Workspace,
    host: &Host,
    env: &Env,
    project: &BTreeMap<String, PathBuf>,
) -> Result<BTreeMap<String, PathBuf>> {
    let sources = dependency_sources(workspace, host);
    let in_pack = |module: &str| env.store.names.find_dotted(module).and_then(|n| env.module_index(n)).is_some();
    let mut found: BTreeMap<String, PathBuf> = BTreeMap::new();
    let mut pending: Vec<String> = outside_imports(project)?.into_iter().filter(|m| !in_pack(m)).collect();
    while let Some(module) = pending.pop() {
        if found.contains_key(&module) || project.contains_key(&module) {
            continue;
        }
        let relative = PathBuf::from(module.replace('.', "/")).with_extension("lean");
        let path = sources
            .iter()
            .flat_map(|root| [root.join(&relative), root.join("src").join(&relative)])
            .find(|path| path.is_file());
        let Some(path) = path else {
            return fail(format!(
                "{module} is imported, is not in the pack of the dependencies, and its source was not found"
            ));
        };
        let source = std::fs::read_to_string(&path).map_err(|e| HostError(format!("{}: {e}", path.display())))?;
        let header = shomei_syntax::scan::read_header(&source);
        if !header.is_prelude && !in_pack("Init") {
            pending.push("Init".to_string());
        }
        pending.extend(header.imports.into_iter().map(|i| i.module).filter(|m| !in_pack(m)));
        found.insert(module, path);
    }
    Ok(found)
}

/// The time the host reported for each module it built
/// (`✔ [3/9] Built Foo.Bar (1.2s)`).
fn host_times(output: &str) -> FxHashMap<String, Duration> {
    let mut times = FxHashMap::default();
    for line in output.lines() {
        let Some(rest) = line.split("] Built ").nth(1) else { continue };
        let Some((module, time)) = rest.rsplit_once(" (") else { continue };
        let time = time.trim_end_matches(')');
        let seconds = if let Some(ms) = time.strip_suffix("ms") {
            ms.parse::<f64>().ok().map(|v| v / 1e3)
        } else if let Some(s) = time.strip_suffix('s') {
            s.parse::<f64>().ok()
        } else {
            None
        };
        if let Some(seconds) = seconds {
            times.insert(module.trim().to_string(), Duration::from_secs_f64(seconds));
        }
    }
    times
}

fn is_compiler_trust(name: &str) -> bool {
    name.contains("._native.") || matches!(name, "Lean.ofReduceBool" | "Lean.ofReduceNat" | "Lean.trustCompiler")
}

const STANDARD_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// What the host's files for the project's modules depend on: the host,
/// the tool, the dependencies, the configuration and the sources.
fn export_fingerprint(
    host: &Host,
    workspace: &Workspace,
    pack: &PackInfo,
    modules: &BTreeMap<String, PathBuf>,
) -> Result<String> {
    let mut h = Sha256::new();
    h.update(host.kind.name().as_bytes());
    h.update(tool::version_id().as_bytes());
    h.update(pack.identity);
    for file in ["lakefile.toml", "lakefile.lean", "lake-manifest.json", "lean-toolchain"] {
        if let Ok(bytes) = std::fs::read(workspace.root.join(file)) {
            h.update(file.as_bytes());
            h.update(Sha256::digest(&bytes));
        }
    }
    for (module, path) in modules {
        let bytes = std::fs::read(path).map_err(|e| HostError(format!("{}: {e}", path.display())))?;
        h.update(module.as_bytes());
        h.update([0]);
        h.update(Sha256::digest(&bytes));
    }
    Ok(h.finalize().iter().map(|b| format!("{b:02x}")).collect())
}

/// Wait until no other check of the project runs, and keep others waiting until the value is dropped: what the host
/// makes of a project is kept in files beside it, which a check writes and reads.
fn alone(workspace: &Workspace) -> Result<std::fs::File> {
    let dir = workspace.root.join(".lake/shomei");
    let path = dir.join("lock");
    let failed = |e: std::io::Error| HostError(format!("{}: {e}", path.display()));
    std::fs::create_dir_all(&dir).map_err(failed)?;
    let file = std::fs::OpenOptions::new().create(true).append(true).open(&path).map_err(failed)?;
    file.lock().map_err(failed)?;
    Ok(file)
}

/// Check the project at `workspace` with every module taken from the host.
pub fn check_project(host: &Host, workspace: &Workspace, options: &ProjectOptions) -> Result<ProjectReport> {
    let _alone = alone(workspace)?;
    // The kernel needs a deep stack, and its tables belong to a thread.
    if options.jobs > 1 {
        // Several modules at once count on the kernel accepting what the host made.  When it does not, what comes
        // of the modules after that is for the run that takes them in order to say.
        if let Some(report) = shomei_aitp::embed::with_stack(|| check_on_this_thread(host, workspace, options))? {
            return Ok(report);
        }
    }
    let options = ProjectOptions { jobs: 1, ..options.clone() };
    let report = shomei_aitp::embed::with_stack(|| check_on_this_thread(host, workspace, &options))?;
    Ok(report.expect("a run in order goes to its end"))
}

/// The check; nothing when it was begun with several modules at once and has to be done in order.
fn check_on_this_thread(host: &Host, workspace: &Workspace, options: &ProjectOptions) -> Result<Option<ProjectReport>> {
    let mut meter = Meter::start();

    let project = project_modules(workspace, &options.targets)?;
    if project.is_empty() {
        return fail(format!("{}: the project has no modules to check", workspace.root.display()));
    }
    meter.lap("scan: project");

    // The host builds the project (and with it the dependencies) once, the
    // first time something of it is needed.
    let mut host_time = FxHashMap::default();
    let mut built = false;
    let mut build = |meter: &mut Meter, host_time: &mut FxHashMap<String, Duration>| -> Result<()> {
        if built {
            return Ok(());
        }
        let targets: Vec<String> =
            if options.targets.is_empty() { Vec::new() } else { project.keys().map(|m| format!("+{m}")).collect() };
        let output = host.build(workspace, &targets, options.timeout)?;
        if !output.success {
            return fail(format!("the host failed to build the project:\n{}", output.diagnostics()));
        }
        *host_time = host_times(&format!("{}\n{}", output.stdout, output.stderr));
        built = true;
        meter.lap("host: build");
        Ok(())
    };

    // Which library a module belongs to is read from the packages'
    // sources: the host fetches the ones that are not there yet.
    if workspace.packages.iter().any(|p| !p.dir.is_dir()) {
        build(&mut meter, &mut host_time)?;
    }
    let roots = match &options.pack_roots {
        Some(roots) => roots.clone(),
        None => dependency_roots(workspace, host, &project)?,
    };

    // The dependencies' pack.  A pack given by the user is taken as it is;
    // the one in the cache is made when it is not there, and again when
    // this version of Shomei would make another.
    let open = |path: &Path| pack::open(path).map_err(|e| HostError(format!("{}: {e}", path.display())));
    let location = locate(workspace, &roots)?;
    // Its data for the elaborator, too, are those of this version (without them every module would be the host's).
    let elaborates = options.stages && host.kind == shomei_host::HostKind::Lean;
    let with_data = |path: &Path, pack: Pack| -> Result<(Pack, Option<shomei_elab::info::Info>)> {
        let data = (elaborates && crate::elab_data::is_present(path, &pack.info)).then(|| crate::elab_data::open(path, &pack.info)).transpose()?;
        Ok((pack, data))
    };
    // One that cannot be read (another version's format) is as good as none.
    let find = || {
        let pack = location.pack.is_file().then(|| open(&location.pack).ok()).flatten().filter(|p| is_current(&p.info))?;
        with_data(&location.pack, pack).ok().filter(|(_, data)| !elaborates || data.is_some())
    };
    let (pack, base_info) = match &options.pack {
        Some(path) => with_data(path, open(path)?)?,
        None => crate::elab_data::found_or_made(&location.pack, find, || {
            build(&mut meter, &mut host_time)?;
            let pack_options = PackOptions {
                exports: options.pack_options.exports.clone().or_else(|| Some(location.exports.clone())),
                ..options.pack_options.clone()
            };
            build_pack(host, workspace, &roots, &location.pack, &pack_options)?;
            meter.lap("pack: build");
            with_data(&location.pack, open(&location.pack)?)
        })?,
    };
    // The builtins in force over the libraries of the pack.
    let pack_path = options.pack.as_deref().unwrap_or(&location.pack);
    crate::catalog::read_or_make(workspace, pack_path, options.pack_options.threads)?;
    let verdict = crate::catalog::enforce(&pack.env, pack_path, options.unregistered_builtins);
    let builtins = crate::catalog::stamp(&verdict, options.unregistered_builtins);
    meter.lap("pack: open");

    // What goes through the module stage: the project's modules, and the
    // modules of the dependencies that the pack does not hold.
    let outside = outside_pack(workspace, host, &pack.env, &project)?;
    let mut modules = project.clone();
    modules.extend(outside.iter().map(|(module, path)| (module.clone(), path.clone())));

    // The host's files for these modules.  When an earlier run left them
    // for the same sources, the host is not needed.
    let exports = options.exports.clone().unwrap_or_else(|| workspace.root.join(".lake/shomei"));
    let files = DeclFiles {
        decls: exports.join("decls.ndjson"),
        modules: exports.join("decls.modules.ndjson"),
        axioms: None,
    };
    let (aux_private, aux_exported) = (exports.join("aux.private.ndjson"), exports.join("aux.exported.ndjson"));
    let note = exports.join("export.ok");
    let fingerprint = export_fingerprint(host, workspace, &pack.info, &modules)?;
    let reused_exports = options.reuse_exports
        && std::fs::read_to_string(&note).is_ok_and(|v| v == fingerprint)
        && [&files.decls, &files.modules, &aux_private, &aux_exported].iter().all(|f| f.is_file());
    if !reused_exports {
        build(&mut meter, &mut host_time)?;
        std::fs::create_dir_all(&exports).map_err(|e| HostError(format!("{}: {e}", exports.display())))?;
        let _ = std::fs::remove_file(&note);
        let module_names: Vec<String> = modules.keys().cloned().collect();
        let request =
            ExportRequest { roots: module_names.clone(), only: Some(module_names), ..ExportRequest::default() };
        host.export_decls(workspace, &request, &exports, options.timeout)?;
        host.export_aux(workspace, &request, Level::Private, &aux_private, options.timeout)?;
        // The view importers have exists for files of the module system.
        let scratch = Store::new();
        let module_system: Vec<String> = read_modules(&scratch, &files.modules)?
            .iter()
            .filter(|m| m.info.is_module)
            .map(|m| scratch.names.display(m.info.name))
            .filter(|m| modules.contains_key(m))
            .collect();
        if module_system.is_empty() {
            std::fs::write(&aux_exported, b"").map_err(|e| HostError(format!("{}: {e}", aux_exported.display())))?;
        } else {
            let request =
                ExportRequest { roots: module_system.clone(), only: Some(module_system), ..ExportRequest::default() };
            host.export_aux(workspace, &request, Level::Exported, &aux_exported, options.timeout)?;
        }
        // Taken again: the host's build may have written the manifest.
        let fingerprint = export_fingerprint(host, workspace, &pack.info, &modules)?;
        std::fs::write(&note, &fingerprint).map_err(|e| HostError(format!("{}: {e}", note.display())))?;
        meter.lap("host: export");
    }
    // With the official Lean as the host, and a pack that carries what elaboration needs, a module goes through
    // the stages below the module's: Shomei elaborates what it can itself.
    let staged = base_info.is_some();
    let Pack { env, info: pack_info, parser, macros, .. } = pack;
    let env = Arc::new(env);
    let store = &env.store;

    // The declarations in the order the host wrote them: what a
    // declaration mentions comes before it.
    let mut stream: Vec<(u32, Decl)> = Vec::new();
    let listed = read_decls(store, &files, |module, decl| {
        stream.push((module, decl));
        Ok(())
    })?;
    let private = read_aux(store, &aux_private)?;
    let exported = read_aux(store, &aux_exported)?;
    meter.lap("read: project");

    // The modules that are processed, in import order.
    let mut stages: Vec<ProjectModule> = Vec::new();
    let mut stage_of_block: FxHashMap<u32, usize> = FxHashMap::default();
    for (index, listed_module) in listed.iter().enumerate() {
        let display = store.names.display(listed_module.info.name);
        if !modules.contains_key(&display) {
            continue;
        }
        let entries = entries_of(&private, listed_module.info.name);
        let lists: FxHashSet<NameId> = entries
            .iter()
            .filter_map(|e| match e {
                Entry::Consts { names, .. } => Some(names.iter().copied()),
                _ => None,
            })
            .flatten()
            .collect();
        stage_of_block.insert(index as u32, stages.len());
        stages.push(ProjectModule {
            module: listed_module,
            is_dependency: outside.contains_key(&display),
            display,
            entries,
            lists,
            planned: Vec::new(),
        });
    }

    // The module each declaration is a unit of: where the host wrote it,
    // unless something it mentions is a unit of a later module, or that
    // module does not list it.  (Lean lets two modules declare a theorem of
    // the same name and type with proofs of their own, and of the two the
    // host hands over one, which need not be the one of the module it is
    // first listed in.)
    let mut mentions: Vec<Vec<NameId>> = Vec::with_capacity(stream.len());
    let mut home_of: FxHashMap<NameId, usize> = FxHashMap::default();
    // The declarations that are units of a module after the one they are written in: the stage each is written
    // in, the stage it is a unit of, its index.
    let mut late: Vec<(usize, usize, usize)> = Vec::new();
    for (index, (block, decl)) in stream.iter().enumerate() {
        let (mut seen, mut names) = (FxHashSet::default(), Vec::new());
        for e in decl.exprs() {
            mentioned(&env, e, &mut seen, &mut names);
        }
        let mut home = stage_of_block.get(block).copied().unwrap_or(0);
        for name in &names {
            if let Some(&other) = home_of.get(name) {
                home = home.max(other);
            }
        }
        let main = decl.main_name();
        if !stages.is_empty()
            && !stages[home].lists.contains(&main)
            && let Some(lists_it) = (home..stages.len()).find(|&s| stages[s].lists.contains(&main))
        {
            home = lists_it;
        }
        if std::env::var("SHOMEI_DEBUG_HOME").is_ok_and(|w| w == "ROOTS")
            && let Some(&written) = stage_of_block.get(block)
            && home != written
            && !names.iter().any(|n| home_of.get(n).is_some_and(|&h| h > written))
        {
            let listers: Vec<String> = stages.iter().filter(|s| s.lists.contains(&main)).map(|s| s.display.clone()).collect();
            eprintln!("[debug] root: {} ({}): written in {}, a unit of {}; listed by {listers:?}", store.names.display(main), decl.kind(), stages[written].display, stages[home].display);
        }
        if let Ok(wanted) = std::env::var("SHOMEI_DEBUG_HOME")
            && store.names.display(main).ends_with(&wanted)
        {
            let written = stage_of_block.get(block).copied();
            let later: Vec<String> = names.iter().filter(|n| home_of.get(n).is_some_and(|&h| Some(h) > written)).map(|n| format!("{} (in {})", store.names.display(*n), stages[home_of[n]].display)).collect();
            eprintln!(
                "[debug] {}: written in {:?}, a unit of {}; mentions of later modules: {later:?}",
                store.names.display(main),
                written.map(|s| stages[s].display.clone()),
                stages.get(home).map(|s| s.display.clone()).unwrap_or_default()
            );
        }
        for constant in decl.consts() {
            home_of.insert(constant.name, home);
        }
        if let Some(stage) = stages.get_mut(home) {
            stage.planned.push(index);
        }
        if let Some(&written) = stage_of_block.get(block)
            && home > written
        {
            late.push((written, home, index));
        }
        mentions.push(names);
    }
    meter.lap("plan: project declarations");

    // What elaborating the modules needs, when they go through the stages.
    let mut staging = match base_info {
        Some(info) => {
            let loaded = crate::statements::Loaded {
                env: env.clone(),
                parser: parser.as_slice(),
                macros: macros.as_slice(),
                info,
                listed: &listed,
                stream: &stream,
                private: &private,
                exported: &exported,
                exports: &exports,
            };
            let prepared = crate::statements::prepare_with(host, workspace, loaded, project.clone(), modules.clone(), options.timeout)?;
            meter.lap("host: elaboration data");
            Some(prepared)
        }
        None => None,
    };

    let host_files = match options.host_times {
        Some(jobs) if staged => {
            let timed: Vec<crate::host_times::Timed> = project
                .iter()
                .map(|(module, path)| crate::host_times::Timed { module: module.clone(), path: path.clone(), options: crate::statements::lean_options(workspace, module) })
                .collect();
            let files = crate::host_times::host_files(host, workspace, &timed, jobs, options.timeout)?;
            meter.lap("host: times of declarations");
            files
        }
        _ => FxHashMap::default(),
    };
    clock::turn(options.clock);

    // The kernel checks every declaration with the whole environment in
    // view, not with the view of the declaration's module (see above: the
    // proof the host hands over may be another module's).  What the kernel
    // accepts this way is an environment that holds together as a whole,
    // which is what is claimed of declarations the host made.
    let checker = match options.kernel {
        KernelPolicy::Skip => None,
        _ => {
            let mut checker = Checker::new(env.clone()).map_err(HostError)?;
            checker.set_fuel(options.fuel);
            Some(checker)
        }
    };
    let allowed: FxHashSet<&str> =
        STANDARD_AXIOMS.iter().copied().chain(options.allowed_axioms.iter().map(String::as_str)).collect();
    let artifacts = exports.join("modules");
    let plan = Plan {
        host,
        workspace,
        options,
        pack_info: &pack_info,
        env: &env,
        staged,
        builtins: &builtins,
        stages: &stages,
        modules: &modules,
        stream: &stream,
        mentions: &mentions,
        home_of: &home_of,
        late: &late,
        exported: &exported,
        allowed: &allowed,
        artifacts: &artifacts,
        host_time: &host_time,
    };
    let mut progress = Progress { checker, ..Progress::default() };
    let times = |position: usize, source: &Source| -> Result<Option<crate::host_times::ModuleTimes>> {
        // What the official Lean takes for each declaration, when it was asked.
        match (host_files.get(&stages[position].display), source.text.as_deref()) {
            (Some(file), Some(text)) => crate::host_times::module_times(&mut shomei_elab::name::Names::new(env.clone()), file, &source.records_bytes, text).map(Some),
            _ => Ok(None),
        }
    };
    if options.jobs > 1 && staging.is_some() {
        let prepared = staging.as_mut().expect("what elaborating needs");
        if !ahead::run(&plan, prepared, &times, &mut progress)? {
            return Ok(None);
        }
        meter.lap("modules: elaborated and checked");
    } else {
        let (mut elaboration, mut kernel_work) = (Part::new("elaborate: statements"), Part::new("kernel: project declarations"));
        for position in 0..stages.len() {
            let source = plan.source(position, staging.as_ref());
            let extent = env.extent();
            elaboration.begin();
            let mut elaborated = {
                let before = Before { interfaces: &|module| progress.interface_of.get(&module).cloned(), info: staging.as_ref().map(|p| &p.info), extent, joined: &progress.joined };
                plan.elaborate(position, &source, staging.as_ref(), &before, options.parts, &mut |_| ())?
            };
            elaboration.end();
            let times = times(position, &source)?;
            kernel_work.begin();
            let judged = plan.judge(position, &source, &mut elaborated, extent, times.as_ref(), &mut progress);
            kernel_work.end();
            let added = plan.join(position, &judged.accepted, &judged.aux_entries, &mut progress.joined)?;
            if let Some(prepared) = staging.as_mut() {
                shomei_elab::driver::add_module_records(&mut prepared.info, &mut prepared.names, &source.records_bytes, added, &stages[position].display);
            }
            let interface = plan.interface(position, &source, &judged.accepted, elaborated.reader_interface.as_deref(), &|module| progress.interface_of.get(&module).cloned());
            plan.record(position, elaborated, judged, added, interface, &mut progress)?;
        }
        meter.split(&[elaboration, kernel_work], "project: the rest");
    }
    clock::turn(false);
    let Progress { checker, joined, records, discrepancies, rejected, definitions, .. } = progress;
    let module_indices = joined.module_indices;
    let dependency_units = checker.as_ref().map_or(0, |c| c.units_loaded);
    drop(checker);

    Ok(Some(ProjectReport {
        project: workspace.package.clone(),
        host: host.kind.name(),
        pack: pack_info,
        roots,
        pack_exports: options.pack_options.exports.clone().unwrap_or(location.exports),
        kernel: options.kernel,
        builtins: verdict,
        unregistered_builtins: options.unregistered_builtins,
        staged,
        clocked: options.clock,
        modules: records,
        discrepancies,
        rejected,
        stages: meter.stages,
        reused_exports,
        definitions: definitions.into_records(),
        dependency_units,
        env: env.clone(),
        module_indices,
    }))
}

/// The auxiliary information the host wrote of a module.
fn entries_of(aux: &AuxInfo, module: NameId) -> Vec<Entry> {
    aux.module_index(module).map(|i| aux.entries_of(i).cloned().collect()).unwrap_or_default()
}

/// What the kernel said of a declaration, apart from what its axioms make of it.
#[derive(Clone, Debug, PartialEq)]
enum Verdict {
    Accepted,
    Failed(String),
    Undecided(String),
    Unverified,
    /// It mentions a declaration that is in error.
    Broken(NameId),
}

/// What was found of a declaration in an earlier run.
struct Known {
    origin: Origin,
    reason: Option<String>,
    verdict: Verdict,
    kernel_time: Duration,
    elab_time: Duration,
}

/// What an earlier run found of a module (`toolchain/build-and-cache.md`, the module's artifact): kept by the
/// key of what the module was processed from, so that the same source over the same interfaces is not
/// processed again.
struct Artifact {
    decls: FxHashMap<String, Known>,
    /// What the module gives its importers to read with, the macros as the elaborator finished them.
    reader_interface: Option<Vec<u8>>,
}

impl Artifact {
    fn paths(dir: &Path, module: &str) -> (PathBuf, PathBuf) {
        (dir.join(format!("{module}.json")), dir.join(format!("{module}.syntax")))
    }

    fn read(dir: &Path, module: &str, key: &str) -> Option<Artifact> {
        let (record, syntax) = Self::paths(dir, module);
        let value: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(record).ok()?).ok()?;
        if value.get("key")?.as_str()? != key {
            return None;
        }
        let mut decls = FxHashMap::default();
        for decl in value.get("declarations")?.as_array()? {
            let text = |field: &str| decl.get(field).and_then(serde_json::Value::as_str);
            let seconds = |field: &str| Duration::from_secs_f64(decl.get(field).and_then(serde_json::Value::as_f64).unwrap_or(0.0));
            let message = || text("message").unwrap_or_default().to_string();
            let verdict = match text("verdict")? {
                "accepted" => Verdict::Accepted,
                "failed" => Verdict::Failed(message()),
                "undecided" => Verdict::Undecided(message()),
                "unverified" => Verdict::Unverified,
                _ => return None,
            };
            let origin = Origin::from_name(text("origin")?)?;
            let known = Known { origin, reason: text("reason").map(str::to_string), verdict, kernel_time: seconds("kernelSeconds"), elab_time: seconds("elabSeconds") };
            decls.insert(text("name")?.to_string(), known);
        }
        let reader_interface = match value.get("syntax")?.as_bool()? {
            true => Some(std::fs::read(syntax).ok()?),
            false => None,
        };
        Some(Artifact { decls, reader_interface })
    }

    fn write(
        dir: &Path,
        module: &str,
        key: &str,
        interface: &str,
        decls: &[Found],
        reader_interface: Option<&[u8]>,
    ) -> Result<()> {
        let io = |e: std::io::Error| HostError(format!("{}: {e}", dir.display()));
        std::fs::create_dir_all(dir).map_err(io)?;
        let (record, syntax) = Self::paths(dir, module);
        let declarations: Vec<serde_json::Value> = decls
            .iter()
            .map(|(name, origin, verdict, kernel_time, elab_time, reason)| {
                let (verdict, message) = match verdict {
                    Verdict::Accepted => ("accepted", None),
                    Verdict::Failed(message) => ("failed", Some(message.as_str())),
                    Verdict::Undecided(message) => ("undecided", Some(message.as_str())),
                    Verdict::Unverified | Verdict::Broken(_) => ("unverified", None),
                };
                serde_json::json!({
                    "name": name,
                    "origin": origin.name(),
                    "reason": reason,
                    "verdict": verdict,
                    "message": message,
                    "kernelSeconds": kernel_time.as_secs_f64(),
                    "elabSeconds": elab_time.as_secs_f64(),
                })
            })
            .collect();
        if let Some(bytes) = reader_interface {
            std::fs::write(&syntax, bytes).map_err(io)?;
        }
        let value = serde_json::json!({ "key": key, "interface": interface, "syntax": reader_interface.is_some(), "declarations": declarations });
        std::fs::write(&record, value.to_string()).map_err(io)
    }
}

fn hex(digest: impl AsRef<[u8]>) -> String {
    digest.as_ref().iter().map(|b| format!("{b:02x}")).collect()
}

/// The key of what a module is processed from: its source, what the host made of it (`made`, a hash of its
/// declarations and of what is registered about them), what the modules it imports show (each as the hash of its
/// interface; `pack` for one of the pack, whose identity is in the key), and what else decides the outcome.
#[allow(clippy::too_many_arguments)]
fn module_key(
    host: &Host,
    pack: &PackInfo,
    options: &ProjectOptions,
    staged: bool,
    builtins: &str,
    lean: &[(String, String)],
    text: Option<&str>,
    made: &str,
    upstream: &[(String, String)],
) -> String {
    let mut hasher = Sha256::new();
    let mut put = |part: &str| {
        hasher.update((part.len() as u64).to_le_bytes());
        hasher.update(part.as_bytes());
    };
    put(env!("CARGO_PKG_VERSION"));
    put(shomei_aitp::VERSION);
    put(&tool::version_id());
    put(&tool::elab_meta_version_id());
    put(host.kind.name());
    put(&pack.identity_hex());
    put(options.kernel.name());
    put(&format!("{:?} {staged} {} {}", options.fuel, options.proofs, shomei_elab::REVISION));
    put(builtins);
    for (name, value) in lean {
        put(name);
        put(value);
    }
    put(text.unwrap_or("\0no source"));
    put(made);
    for (module, interface) in upstream {
        put(module);
        put(interface);
    }
    hex(hasher.finalize())
}

/// What the modules that import a module can tell of it (`toolchain/build-and-cache.md`), as a hash: the names,
/// kinds and types of its declarations and the values of those that are no theorems (a proof is not seen from
/// outside), what it registers about them, what it gives to read with, and the same of the modules it imports.
#[allow(clippy::too_many_arguments)]
fn interface_hash(
    store: &Store,
    uses_module_system: bool,
    upstream: &[(String, String)],
    accepted: &[Decl],
    lists: &BTreeSet<String>,
    entries: &[Entry],
    records: &[u8],
    reader_interface: Option<&[u8]>,
) -> String {
    let mut hasher = Sha256::new();
    hasher.update([uses_module_system as u8]);
    for (module, interface) in upstream {
        hasher.update(module.as_bytes());
        hasher.update(interface.as_bytes());
    }
    // The declarations as they are written out, a theorem without its proof.
    let mut writer = shomei_store::ndjson::Writer::new(store);
    let mut bytes = Vec::new();
    for decl in accepted {
        bytes.clear();
        hasher.update(decl.kind().as_bytes());
        match decl {
            Decl::Thm { val, .. } => writer.decl(&Decl::Axiom { val: val.clone(), is_unsafe: false }, &mut bytes),
            other => writer.decl(other, &mut bytes),
        }
        hasher.update(&bytes);
    }
    for name in lists {
        hasher.update(name.as_bytes());
        hasher.update([0]);
    }
    // What the module shows of its constants to importers, and what is for metaprograms only.
    for entry in entries {
        match entry {
            Entry::Consts { names, kinds } => {
                for (name, kind) in names.iter().zip(kinds) {
                    hasher.update(store.names.display(*name).as_bytes());
                    hasher.update(format!("{kind:?}").as_bytes());
                }
            }
            Entry::Meta(names) => {
                for name in names {
                    hasher.update(b"meta ");
                    hasher.update(store.names.display(*name).as_bytes());
                }
            }
            _ => {}
        }
    }
    // What the host registered about them, but where they are in the file.
    for line in records.split(|&b| b == b'\n').filter(|line| !line.starts_with(b"{\"declRanges\"")) {
        hasher.update(line);
        hasher.update(b"\n");
    }
    if let Some(bytes) = reader_interface {
        hasher.update(bytes);
    }
    hex(hasher.finalize())
}

/// Split a module's entries into what it shows to everyone and to importers.
fn module_aux(uses_module_system: bool, entries: Vec<Entry>, shown: Option<Vec<Entry>>) -> ModuleAux {
    let plain = |entries: Vec<Entry>| -> Vec<Entry> {
        entries.into_iter().filter(|e| !matches!(e, Entry::Consts { .. } | Entry::Meta(_))).collect()
    };
    if !uses_module_system {
        return ModuleAux { exported: None, entries: plain(entries), exported_entries: None, also_holds: Vec::new() };
    }
    let shown = shown.unwrap_or_default();
    let mut kinds: FxHashMap<NameId, ConstKind> = FxHashMap::default();
    for entry in &shown {
        if let Entry::Consts { names, kinds: k } = entry {
            kinds.extend(names.iter().copied().zip(k.iter().copied()));
        }
    }
    // The axioms behind a constant are known wherever the constant is.
    let mut exported_entries = plain(shown);
    exported_entries.extend(entries.iter().filter(|e| matches!(e, Entry::Axioms { .. })).cloned());
    ModuleAux {
        exported: Some(kinds),
        entries: plain(entries),
        exported_entries: Some(exported_entries),
        also_holds: Vec::new(),
    }
}

/// The axioms a declaration depends on: the axioms of everything it
/// mentions (`mentions`), proofs included, sorted by name.
pub(crate) fn axioms_of(
    env: &Env,
    view: &View,
    decl: &Decl,
    mentions: &[NameId],
    own: &FxHashMap<NameId, Vec<NameId>>,
) -> Vec<NameId> {
    let mut axioms: FxHashSet<NameId> = FxHashSet::default();
    if let Decl::Axiom { val, .. } = decl {
        axioms.insert(val.name);
    }
    for &name in mentions {
        if let Some(known) = own.get(&name) {
            axioms.extend(known.iter().copied());
        } else if let Some(constant) = env.find_const(view, name) {
            axioms.extend(env.axioms(view, name).iter().copied());
            if ConstKind::from_index(constant.row.kind) == ConstKind::Axiom {
                axioms.insert(name);
            }
        }
    }
    let mut sorted: Vec<NameId> = axioms.into_iter().collect();
    sorted.sort_by(|&a, &b| env.store.names.cmp(a, b));
    sorted
}
