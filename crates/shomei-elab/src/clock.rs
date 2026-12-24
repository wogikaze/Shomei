//! Where the processor time of an elaboration goes (`quality/performance.md`, 段ごとに測る): `simp`, type class
//! synthesis, definitional equality, decision procedures, and the rest.
//!
//! The times are exclusive: at every moment the clock runs for the innermost kind of work that was entered, so that
//! what `simp` spends on instances counts as instances, and the kinds add up to the whole.  While the clock is off,
//! [`enter`] is one load and one branch; while it is on, a change of kind reads the processor's time stamp counter.
//! The counter runs on when the thread does not, so it only divides: what is divided is the thread's processor time
//! ([`thread_time`]), read at the two ends of what is measured.
use std::cell::Cell;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

/// A kind of work.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Work {
    Rest,
    Simp,
    Instances,
    DefEq,
    Decision,
}

pub const WORKS: [Work; 5] = [Work::Rest, Work::Simp, Work::Instances, Work::DefEq, Work::Decision];

impl Work {
    pub fn name(self) -> &'static str {
        match self {
            Work::Rest => "rest",
            Work::Simp => "simp",
            Work::Instances => "typeClasses",
            Work::DefEq => "definitionalEquality",
            Work::Decision => "decisionProcedures",
        }
    }
}

/// Processor time by kind of work, in [`WORKS`] order.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Split(pub [Duration; WORKS.len()]);

impl Split {
    pub fn total(&self) -> Duration {
        self.0.iter().sum()
    }
    pub fn of(&self, work: Work) -> Duration {
        self.0[work as usize]
    }
}

impl std::ops::AddAssign for Split {
    fn add_assign(&mut self, other: Split) {
        for (mine, theirs) in self.0.iter_mut().zip(other.0) {
            *mine += theirs;
        }
    }
}

static ON: AtomicBool = AtomicBool::new(false);

thread_local! {
    static CURRENT: Cell<Work> = const { Cell::new(Work::Rest) };
    static LAST: Cell<u64> = const { Cell::new(0) };
    static SPENT: [Cell<u64>; WORKS.len()] = const { [const { Cell::new(0) }; WORKS.len()] };
}

/// Turn the clock on or off, for every thread.  What is being measured at that moment is not divided rightly.
pub fn turn(on: bool) {
    ON.store(on, Ordering::Relaxed);
}

pub fn is_on() -> bool {
    ON.load(Ordering::Relaxed)
}

#[cfg(target_arch = "x86_64")]
#[inline(always)]
fn stamp() -> u64 {
    // SAFETY: every x86-64 processor has the instruction.
    unsafe { core::arch::x86_64::_rdtsc() }
}

#[cfg(not(target_arch = "x86_64"))]
fn stamp() -> u64 {
    static START: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();
    START.get_or_init(std::time::Instant::now).elapsed().as_nanos() as u64
}

/// The processor time the calling thread has used.
pub fn thread_time() -> Duration {
    let mut time: libc::timespec = unsafe { std::mem::zeroed() };
    // SAFETY: `time` is a timespec to write to.
    if unsafe { libc::clock_gettime(libc::CLOCK_THREAD_CPUTIME_ID, &mut time) } != 0 {
        return Duration::ZERO;
    }
    Duration::new(time.tv_sec as u64, time.tv_nsec as u32)
}

fn change(work: Work) {
    let now = stamp();
    let before = CURRENT.replace(work);
    let last = LAST.replace(now);
    SPENT.with(|s| s[before as usize].set(s[before as usize].get() + now.saturating_sub(last)));
}

/// The kind of work before this one, taken up again when this is dropped.
#[must_use]
pub struct Scope(Option<Work>);

impl Drop for Scope {
    #[inline(always)]
    fn drop(&mut self) {
        if let Some(before) = self.0 {
            change(before);
        }
    }
}

/// From here to the end of the scope, the time is `work`'s, but for what is entered within.
#[inline(always)]
pub fn enter(work: Work) -> Scope {
    if ON.load(Ordering::Relaxed) { enter_measured(work) } else { Scope(None) }
}

#[inline(never)]
fn enter_measured(work: Work) -> Scope {
    let before = CURRENT.get();
    if before == work {
        return Scope(None);
    }
    change(work);
    Scope(Some(before))
}

/// Something measured on the calling thread, from [`Timer::start`] on.
pub struct Timer {
    from: Duration,
    spent: [u64; WORKS.len()],
}

impl Timer {
    pub fn start() -> Timer {
        change(CURRENT.get());
        Timer { from: thread_time(), spent: SPENT.with(|s| std::array::from_fn(|i| s[i].get())) }
    }

    /// The processor time since the start, and how it divides (all of it `rest`, while the clock is off).
    pub fn stop(&self) -> (Duration, Split) {
        let whole = thread_time().saturating_sub(self.from);
        change(CURRENT.get());
        let spent: [u64; WORKS.len()] = SPENT.with(|s| std::array::from_fn(|i| s[i].get() - self.spent[i]));
        let all = spent.iter().sum::<u64>().max(1) as f64;
        (whole, Split(spent.map(|part| whole.mul_f64(part as f64 / all))))
    }
}

/// The kind of work of the tactics that are decision procedures, by the kind of their syntax.
pub(crate) fn is_decision_procedure(kind: &str) -> bool {
    const KINDS: &[&str] = &[
        "Lean.Parser.Tactic.omega",
        "Lean.Parser.Tactic.grind",
        "Lean.Parser.Tactic.grindTrace",
        "Lean.Parser.Tactic.lia",
        "Lean.Parser.Tactic.cutsat",
        "Lean.Parser.Tactic.grind_order",
        "Lean.Parser.Tactic.grind_linarith",
        "Lean.Parser.Tactic.grobner",
        "Lean.Parser.Tactic.decide",
        "Lean.Parser.Tactic.nativeDecide",
        "Lean.Parser.Tactic.decide_cbv",
        "Mathlib.Tactic.linarith",
        "Mathlib.Tactic.nlinarith",
        "Mathlib.Tactic.Ring.ring1",
        "Mathlib.Tactic.RingNF.ring1NF",
        "Mathlib.Tactic.RingNF.ringNF",
        "Mathlib.Tactic.RingNF.ringNFConv",
        "Mathlib.Tactic.RingNF.ring",
        "Mathlib.Tactic.normNum",
        "Mathlib.Tactic.normNum1",
        "Mathlib.Tactic.Positivity.positivity",
        "Mathlib.Tactic.FieldSimp.field",
        "Mathlib.Tactic.Abel.abel",
        "Mathlib.Tactic.Abel.abel1",
        "Mathlib.Tactic.Order.order_core",
        "Mathlib.Tactic.Tauto.tauto",
        "Mathlib.Tactic.Group.group",
        "Mathlib.Tactic.Module.tacticModule",
        "Mathlib.Tactic.Module.tacticMatch_scalars",
        "Mathlib.Tactic.LinearCombination.linearCombination",
    ];
    KINDS.contains(&kind)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_kinds_add_up_and_nest() {
        let spin = |n: u64| std::hint::black_box((0..n).fold(1u64, |x, i| std::hint::black_box(x.wrapping_mul(31).wrapping_add(i))));
        turn(true);
        let timer = Timer::start();
        spin(200_000);
        {
            let _simp = enter(Work::Simp);
            spin(2_000_000);
            {
                let _defeq = enter(Work::DefEq);
                let _again = enter(Work::DefEq);
                spin(2_000_000);
            }
        }
        let (whole, split) = timer.stop();
        turn(false);
        assert!(split.total().abs_diff(whole) < Duration::from_micros(1), "{split:?} {whole:?}");
        assert!(split.of(Work::Simp) > split.of(Work::Rest) && split.of(Work::DefEq) > split.of(Work::Rest), "{split:?}");
        assert_eq!((split.of(Work::Instances), split.of(Work::Decision)), (Duration::ZERO, Duration::ZERO));
    }
}
