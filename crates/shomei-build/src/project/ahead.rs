//! Several modules at once: every module joins the environment first, as the kernel is expected to leave it, and the
//! modules are elaborated by several threads, each over the environment as it was before the module
//! ([`shomei_store::env::Extent`]) and the elaboration data as they were then.  A module waits for the modules it
//! imports only as long as what they give their importers to read with is not certain.
//!
//! The kernel follows in the modules' order on the thread that started the run, so that what is found is found as when
//! the modules are taken one after the other, and nothing counts before all it builds on is accepted.  When the
//! kernel does not accept something the host made, the environment is not what was expected, and the run is given up
//! for one that takes the modules in order.
//!
//! The threads are one budget: a thread without a module to begin is lent to one that begins, for the parts of its
//! proofs ([`crate::parts`]).
use super::module::{Before, Elaborated, Joined, Plan, Progress, Source};
use super::*;
use crate::host_times::ModuleTimes;
use crate::statements::Prepared;
use shomei_elab::info::Info;
use shomei_store::env::Extent;
use std::sync::{Condvar, Mutex, MutexGuard};

/// What the modules are elaborated over, by module.
struct Laid {
    sources: Vec<Source>,
    /// The environment and the elaboration data before the module.
    extents: Vec<Extent>,
    infos: Vec<Info>,
    joined: Joined,
}

/// What the threads tell each other.
struct State {
    /// For each module, how many of the modules it imports have not shown themselves yet.
    missing: Vec<usize>,
    /// The modules that can begin, the ones first on which the most work waits.
    ready: BTreeSet<(std::cmp::Reverse<u64>, usize)>,
    /// What each module shows its importers, as a hash.
    interfaces: Vec<Option<String>>,
    made: Vec<Option<Result<Elaborated>>>,
    /// The modules that nobody began.
    left: usize,
    /// The threads at work, and the ones lent to them.
    busy: usize,
    /// The run is over, or given up.
    stop: bool,
}

struct Shared<'a> {
    plan: &'a Plan<'a>,
    prepared: &'a Prepared,
    laid: &'a Laid,
    position_of: FxHashMap<NameId, usize>,
    /// The modules that import each module.
    importers: Vec<Vec<usize>>,
    /// The size of the longest chain of modules that begins with each module.
    chain: Vec<u64>,
    state: Mutex<State>,
    changed: Condvar,
}

/// Wakes the others up when a thread stops within a module.
struct Alarm<'a, 'b>(&'a Shared<'b>);

impl Drop for Alarm<'_, '_> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            self.0.state.lock().unwrap_or_else(|e| e.into_inner()).stop = true;
            self.0.changed.notify_all();
        }
    }
}

impl Shared<'_> {
    fn state(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Begin a module that can begin, when a thread is free for it: the module, and the threads for it.
    fn begin(&self, state: &mut State) -> Option<(usize, usize)> {
        let jobs = self.plan.options.jobs;
        if state.stop || state.busy >= jobs {
            return None;
        }
        let (_, position) = state.ready.pop_first()?;
        state.left -= 1;
        // Threads that would find nothing to begin.
        let idle = (jobs - state.busy - 1).saturating_sub(state.ready.len());
        let threads = 1 + self.plan.options.parts.map_or(0, |parts| idle.min(parts.workers.saturating_sub(1)));
        state.busy += threads;
        Some((position, threads))
    }

    /// Elaborate the module that was begun.
    fn work(&self, (position, threads): (usize, usize)) {
        let (plan, laid) = (self.plan, self.laid);
        let source = &laid.sources[position];
        // Those it imports have all shown themselves.
        let upstream: FxHashMap<NameId, String> = {
            let state = self.state();
            let imports = plan.stages[position].module.info.imports.iter();
            imports.filter_map(|i| Some((i.module, state.interfaces[*self.position_of.get(&i.module)?].clone()?))).collect()
        };
        let interfaces = |module: NameId| upstream.get(&module).cloned();
        let before = Before { interfaces: &interfaces, info: Some(&laid.infos[position]), extent: laid.extents[position], joined: &laid.joined };
        let parts = plan.options.parts.map(|parts| crate::parts::Parts { workers: threads, ..parts });
        let made = plan.elaborate(position, source, Some(self.prepared), &before, parts, &mut |reader_interface| {
            let accepted: Vec<Decl> = plan.stages[position].planned.iter().map(|&i| plan.stream[i].1.clone()).collect();
            let interface = plan.interface(position, source, &accepted, reader_interface, &interfaces);
            let mut state = self.state();
            state.interfaces[position] = Some(interface);
            for &importer in &self.importers[position] {
                state.missing[importer] -= 1;
                if state.missing[importer] == 0 {
                    state.ready.insert((std::cmp::Reverse(self.chain[importer]), importer));
                }
            }
            self.changed.notify_all();
        });
        let mut state = self.state();
        state.busy -= threads;
        // Its importers would wait for ever.
        state.stop |= made.is_err();
        state.made[position] = Some(made);
        self.changed.notify_all();
    }

    /// Elaborate modules until none is left to begin.
    fn help(&self) {
        let _alarm = Alarm(self);
        let mut state = self.state();
        while !state.stop && state.left > 0 {
            match self.begin(&mut state) {
                Some(begun) => {
                    drop(state);
                    self.work(begun);
                    state = self.state();
                }
                None => state = self.changed.wait(state).unwrap_or_else(|e| e.into_inner()),
            }
        }
    }

    /// What was made of the module at `position`, once it is there; until then the calling thread works on others.
    fn made(&self, position: usize) -> Result<Elaborated> {
        let mut state = self.state();
        loop {
            if let Some(made) = state.made[position].take() {
                return made;
            }
            if state.stop {
                // A module before this one would have said why.
                let error = state.made.iter_mut().find_map(|m| m.take_if(|m| m.is_err()));
                return error.unwrap_or_else(|| fail("a thread that elaborates modules stopped"));
            }
            match self.begin(&mut state) {
                Some(begun) => {
                    drop(state);
                    self.work(begun);
                    state = self.state();
                }
                None => state = self.changed.wait(state).unwrap_or_else(|e| e.into_inner()),
            }
        }
    }
}

/// Every module joins the environment and the elaboration data, in order, with all the host made of it.
fn lay(plan: &Plan, prepared: &mut Prepared) -> Result<Laid> {
    let mut laid = Laid { sources: Vec::new(), extents: Vec::new(), infos: Vec::new(), joined: Joined::default() };
    let mut axioms = FxHashMap::default();
    for position in 0..plan.stages.len() {
        let source = plan.source(position, Some(prepared));
        laid.extents.push(plan.env.extent());
        laid.infos.push(prepared.info.clone());
        let (accepted, aux_entries) = plan.as_accepted(position, &mut axioms);
        let added = plan.join(position, &accepted, &aux_entries, &mut laid.joined)?;
        shomei_elab::driver::add_module_records(&mut prepared.info, &mut prepared.names, &source.records_bytes, added, &plan.stages[position].display);
        laid.sources.push(source);
    }
    Ok(laid)
}

/// Elaborate and check the modules, `options.jobs` at once.  False: given up, since the kernel did not accept all the
/// host made (see above).
pub(super) fn run(
    plan: &Plan,
    prepared: &mut Prepared,
    times: &dyn Fn(usize, &Source) -> Result<Option<ModuleTimes>>,
    progress: &mut Progress,
) -> Result<bool> {
    let laid = lay(plan, prepared)?;
    let count = plan.stages.len();
    let position_of: FxHashMap<NameId, usize> = plan.stages.iter().enumerate().map(|(i, s)| (s.module.info.name, i)).collect();
    let mut importers: Vec<Vec<usize>> = vec![Vec::new(); count];
    let mut missing = vec![0; count];
    for (position, stage) in plan.stages.iter().enumerate() {
        let imports: BTreeSet<usize> = stage.module.info.imports.iter().filter_map(|i| position_of.get(&i.module).copied()).collect();
        missing[position] = imports.len();
        for import in imports {
            importers[import].push(position);
        }
    }
    let mut chain = vec![0u64; count];
    for position in (0..count).rev() {
        let after = importers[position].iter().map(|&i| chain[i]).max().unwrap_or(0);
        chain[position] = after + 1 + laid.sources[position].text.as_ref().map_or(0, |t| t.len() as u64);
    }
    let ready = (0..count).filter(|&i| missing[i] == 0).map(|i| (std::cmp::Reverse(chain[i]), i)).collect();
    let state = State { missing, ready, interfaces: vec![None; count], made: (0..count).map(|_| None).collect(), left: count, busy: 0, stop: false };
    let shared = Shared { plan, prepared, laid: &laid, position_of, importers, chain, state: Mutex::new(state), changed: Condvar::new() };
    let accepted = std::thread::scope(|scope| {
        for _ in 1..plan.options.jobs.min(count) {
            std::thread::Builder::new()
                .stack_size(1 << 30)
                .spawn_scoped(scope, || shared.help())
                .map_err(|e| HostError(format!("a thread to elaborate on: {e}")))
                .inspect_err(|_| shared.stop())?;
        }
        let _alarm = Alarm(&shared);
        let outcome = in_order(&shared, times, progress);
        shared.stop();
        outcome
    })?;
    progress.joined = laid.joined;
    Ok(accepted)
}

impl Shared<'_> {
    fn stop(&self) {
        self.state().stop = true;
        self.changed.notify_all();
    }
}

/// The kernel on what was made of the modules, in their order.
fn in_order(shared: &Shared, times: &dyn Fn(usize, &Source) -> Result<Option<ModuleTimes>>, progress: &mut Progress) -> Result<bool> {
    let Shared { plan, laid, .. } = *shared;
    for (position, source) in laid.sources.iter().enumerate() {
        let mut elaborated = shared.made(position)?;
        let times = times(position, source)?;
        shared.state().busy += 1;
        let judged = plan.judge(position, source, &mut elaborated, laid.extents[position], times.as_ref(), progress);
        shared.state().busy -= 1;
        shared.changed.notify_all();
        if !progress.failed.is_empty() {
            return Ok(false);
        }
        let interface = shared.state().interfaces[position].clone().expect("shown when it was made");
        plan.record(position, elaborated, judged, laid.joined.module_indices[position], interface, progress)?;
    }
    Ok(true)
}
