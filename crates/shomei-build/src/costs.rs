//! What the proofs of the decision procedures cost (M2.2, 証明項の健全性と大きさの検査): for the theorems Shomei
//! proves itself, by the procedures their proofs are written with, the time the kernel takes for the proof against
//! the time it takes to make, and the size of the proof against the host's.
//!
//! A theorem counts for every procedure its proof names; a theorem whose whole proof is one call of a procedure
//! counts among those of the procedure alone, where the costs are the procedure's.
use crate::mutation::written_proofs;
use crate::project::{ProjectReport, project_modules};
use rustc_hash::FxHashMap;
use shomei_host::{HostError, Workspace};
use std::time::Duration;

/// The procedures, by the words they are written with.
pub const PROCEDURES: [(&str, &[&str]); 10] = [
    ("norm_num", &["norm_num", "norm_num1"]),
    ("omega", &["omega"]),
    ("linarith", &["linarith"]),
    ("nlinarith", &["nlinarith"]),
    ("ring", &["ring", "ring1", "ring_nf"]),
    ("positivity", &["positivity"]),
    ("decide", &["decide"]),
    ("lia", &["lia"]),
    ("grind", &["grind"]),
    ("(none of them)", &[]),
];

/// The cost of one theorem's proof.
#[derive(Clone, Debug)]
pub struct Cost {
    pub theorem: String,
    pub making: Duration,
    /// Loading what the proof is the first to mention of the libraries, which `kernel` leaves out.
    pub loading: Duration,
    pub kernel: Duration,
    pub size: usize,
    pub host_size: usize,
}

/// The theorems of one procedure.
#[derive(Clone, Debug, Default)]
pub struct Costs {
    pub theorems: Vec<Cost>,
}

/// The value at `share` (0 to 1) of the values, sorted.
fn quantile(mut values: Vec<Duration>, share: f64) -> Duration {
    values.sort_unstable();
    let last = values.len().saturating_sub(1);
    values.get((last as f64 * share).round() as usize).copied().unwrap_or_default()
}

impl Costs {
    pub fn kernel(&self) -> Duration {
        self.theorems.iter().map(|t| t.kernel).sum()
    }

    pub fn making(&self) -> Duration {
        self.theorems.iter().map(|t| t.making).sum()
    }

    /// The sizes of Shomei's proofs and of the host's, summed.
    pub fn sizes(&self) -> (usize, usize) {
        (self.theorems.iter().map(|t| t.size).sum(), self.theorems.iter().map(|t| t.host_size).sum())
    }

    pub fn summary(&self) -> String {
        let ms = |d: Duration| d.as_secs_f64() * 1e3;
        let at = |of: fn(&Cost) -> Duration, share| ms(quantile(self.theorems.iter().map(of).collect(), share));
        let (size, host) = self.sizes();
        format!(
            "{} theorems; making: median {:.1} ms, p95 {:.1} ms, sum {:.2} s; kernel: median {:.2} ms, p95 {:.2} ms, sum {:.3} s ({:.1} % of making), loading libraries {:.3} s; terms: {size}, the host's {host} ({:.2})",
            self.theorems.len(),
            at(|t| t.making, 0.5),
            at(|t| t.making, 0.95),
            self.making().as_secs_f64(),
            at(|t| t.kernel, 0.5),
            at(|t| t.kernel, 0.95),
            self.kernel().as_secs_f64(),
            100.0 * self.kernel().as_secs_f64() / self.making().as_secs_f64().max(1e-9),
            self.theorems.iter().map(|t| t.loading).sum::<Duration>().as_secs_f64(),
            size as f64 / host.max(1) as f64,
        )
    }

    /// The `n` theorems with the most of `key`.
    pub fn most<K: PartialOrd>(&self, n: usize, key: impl Fn(&Cost) -> K) -> Vec<&Cost> {
        let mut out: Vec<&Cost> = self.theorems.iter().collect();
        out.sort_by(|a, b| key(b).partial_cmp(&key(a)).unwrap_or(std::cmp::Ordering::Equal).then_with(|| a.theorem.cmp(&b.theorem)));
        out.truncate(n);
        out
    }
}

impl std::fmt::Display for Cost {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: kernel {:.1} ms, making {:.1} ms, {} terms, the host's {}", self.theorem, self.kernel.as_secs_f64() * 1e3, self.making.as_secs_f64() * 1e3, self.size, self.host_size)
    }
}

/// The costs of one procedure.
#[derive(Clone, Debug)]
pub struct ByProcedure {
    pub procedure: &'static str,
    /// The theorems whose proofs name it, and those it proves alone.
    pub used: Costs,
    pub alone: Costs,
}

/// The costs of the project's own theorems, by procedure.
pub fn by_procedure(workspace: &Workspace, targets: &[String], report: &ProjectReport) -> Result<Vec<ByProcedure>, HostError> {
    let mut out: Vec<ByProcedure> = PROCEDURES.iter().map(|(procedure, _)| ByProcedure { procedure, used: Costs::default(), alone: Costs::default() }).collect();
    let sources = project_modules(workspace, targets)?;
    for module in report.modules.iter().filter(|m| !m.dependency) {
        let Some(text) = sources.get(&module.name).and_then(|path| std::fs::read_to_string(path).ok()) else { continue };
        let proofs: FxHashMap<String, String> = written_proofs(&text).into_iter().collect();
        for decl in &module.decls {
            let Some(cost) = decl.proof_cost else { continue };
            // A private theorem's name has `_private.MODULE.0.` before the one written.
            let written = decl.name.strip_prefix("_private.").and_then(|n| n.split_once(".0.")).map_or(decl.name.as_str(), |(_, n)| n);
            let Some(proof) = proofs.get(written) else { continue };
            let cost = Cost { theorem: decl.name.clone(), making: cost.making, loading: cost.loading, kernel: cost.kernel, size: cost.size, host_size: cost.host_size };
            let words: Vec<&str> = proof.split(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '.' | '\''))).filter(|w| !w.is_empty()).collect();
            let single = proof.trim().lines().count() == 1 && !proof.contains([';', '·']);
            let mut any = false;
            for (procedure, by) in PROCEDURES.iter().zip(&mut out) {
                if procedure.1.iter().any(|p| words.contains(p)) {
                    any = true;
                    by.used.theorems.push(cost.clone());
                    if single && procedure.1.contains(&words[0]) && !words.contains(&"by") {
                        by.alone.theorems.push(cost.clone());
                    }
                }
            }
            if !any && let Some(rest) = out.last_mut() {
                rest.used.theorems.push(cost);
            }
        }
    }
    Ok(out)
}
