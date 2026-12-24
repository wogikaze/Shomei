//! The measurement harness: time and instructions per stage
//! (`quality/performance.md`, "測り方").
//!
//! A [`Meter`] is started on the thread that drives a run, before it
//! starts other threads or processes.  It reports, for each stage, the
//! wall-clock time, the CPU time of this process and of the processes it
//! waited for, and the instructions executed in user mode by this thread
//! and everything started from it (the host's processes included).
//! Instruction counts come from the processor's counters; where the
//! system does not give access to them, they are absent.

use std::time::{Duration, Instant};

/// A counter of instructions executed in user mode by the calling thread
/// and the threads and processes started from it afterwards.
pub struct Instructions {
    fd: libc::c_int,
}

impl Instructions {
    /// `None` when the system has no such counter or does not allow it.
    pub fn start() -> Option<Self> {
        // struct perf_event_attr, first version (64 bytes).
        const SIZE: usize = 64;
        const PERF_TYPE_HARDWARE: u32 = 0;
        const PERF_COUNT_HW_INSTRUCTIONS: u64 = 1;
        const INHERIT: u64 = 1 << 1;
        const EXCLUDE_KERNEL: u64 = 1 << 5;
        const EXCLUDE_HV: u64 = 1 << 6;
        let mut attr = [0u8; SIZE];
        attr[0..4].copy_from_slice(&PERF_TYPE_HARDWARE.to_ne_bytes());
        attr[4..8].copy_from_slice(&(SIZE as u32).to_ne_bytes());
        attr[8..16].copy_from_slice(&PERF_COUNT_HW_INSTRUCTIONS.to_ne_bytes());
        attr[40..48].copy_from_slice(&(INHERIT | EXCLUDE_KERNEL | EXCLUDE_HV).to_ne_bytes());
        // This thread, on any processor, no group, no flags.
        let fd = unsafe { libc::syscall(libc::SYS_perf_event_open, attr.as_ptr(), 0, -1, -1, 0) };
        if fd < 0 {
            return None;
        }
        let counter = Self { fd: fd as libc::c_int };
        counter.read().map(|_| counter)
    }

    /// Instructions since the counter was started.
    pub fn read(&self) -> Option<u64> {
        let mut value = 0u64;
        let n = unsafe { libc::read(self.fd, (&mut value as *mut u64).cast(), 8) };
        (n == 8).then_some(value)
    }
}

impl Drop for Instructions {
    fn drop(&mut self) {
        unsafe { libc::close(self.fd) };
    }
}

/// CPU time (user and system) of this process and of the children it has
/// waited for.
pub fn cpu_time() -> Duration {
    let of = |who: libc::c_int| {
        let mut usage: libc::rusage = unsafe { std::mem::zeroed() };
        if unsafe { libc::getrusage(who, &mut usage) } != 0 {
            return Duration::ZERO;
        }
        let time = |t: libc::timeval| Duration::new(t.tv_sec as u64, t.tv_usec as u32 * 1000);
        time(usage.ru_utime) + time(usage.ru_stime)
    };
    of(libc::RUSAGE_SELF) + of(libc::RUSAGE_CHILDREN)
}

/// The largest resident set of this process so far, in bytes.
pub fn peak_memory() -> u64 {
    let mut usage: libc::rusage = unsafe { std::mem::zeroed() };
    if unsafe { libc::getrusage(libc::RUSAGE_SELF, &mut usage) } != 0 {
        return 0;
    }
    usage.ru_maxrss as u64 * 1024
}

/// What one stage of a run cost.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stage {
    pub name: &'static str,
    pub wall: Duration,
    pub cpu: Duration,
    pub instructions: Option<u64>,
}

/// One of several kinds of work that alternate within a stage, to be told apart at its end ([`Meter::split`]).
pub struct Part {
    name: &'static str,
    wall: Duration,
    cpu: Duration,
    begun: (Instant, Duration),
}

impl Part {
    pub fn new(name: &'static str) -> Self {
        Self { name, wall: Duration::ZERO, cpu: Duration::ZERO, begun: (Instant::now(), cpu_time()) }
    }

    pub fn begin(&mut self) {
        self.begun = (Instant::now(), cpu_time());
    }

    /// What passed since [`Part::begin`] was this part's: the time, and the processor time of every thread.
    pub fn end(&mut self) {
        self.wall += self.begun.0.elapsed();
        self.cpu += cpu_time().saturating_sub(self.begun.1);
    }
}

/// Records the stages of a run.
pub struct Meter {
    counter: Option<Instructions>,
    wall: Instant,
    cpu: Duration,
    instructions: Option<u64>,
    pub stages: Vec<Stage>,
}

impl Default for Meter {
    fn default() -> Self {
        Self::start()
    }
}

impl Meter {
    pub fn start() -> Self {
        let counter = Instructions::start();
        let instructions = counter.as_ref().and_then(Instructions::read);
        Self { counter, wall: Instant::now(), cpu: cpu_time(), instructions, stages: Vec::new() }
    }

    /// End the stage that began at the last call (or at the start).
    pub fn lap(&mut self, name: &'static str) {
        let (wall, cpu) = (Instant::now(), cpu_time());
        let instructions = self.counter.as_ref().and_then(Instructions::read);
        self.stages.push(Stage {
            name,
            wall: wall - self.wall,
            cpu: cpu.saturating_sub(self.cpu),
            instructions: match (self.instructions, instructions) {
                (Some(before), Some(now)) => Some(now.saturating_sub(before)),
                _ => None,
            },
        });
        (self.wall, self.cpu, self.instructions) = (wall, cpu, instructions);
    }

    /// End the stage that began at the last call as several: `parts`, each with what was measured for it inside the
    /// stage, and `rest` with what is left.
    pub fn split(&mut self, parts: &[Part], rest: &'static str) {
        self.lap(rest);
        let whole = self.stages.pop().expect("the stage just ended");
        for part in parts {
            self.stages.push(Stage { name: part.name, wall: part.wall, cpu: part.cpu, instructions: None });
        }
        let taken = |of: fn(&Part) -> Duration| -> Duration { parts.iter().map(of).sum() };
        self.stages.push(Stage { name: rest, wall: whole.wall.saturating_sub(taken(|p| p.wall)), cpu: whole.cpu.saturating_sub(taken(|p| p.cpu)), instructions: whole.instructions });
    }

    /// The sum of the stages.
    pub fn total(&self) -> Stage {
        Stage {
            name: "total",
            wall: self.stages.iter().map(|s| s.wall).sum(),
            cpu: self.stages.iter().map(|s| s.cpu).sum(),
            instructions: self.stages.iter().map(|s| s.instructions).sum(),
        }
    }
}

/// The stages as a JSON object: name to `{wallSeconds, cpuSeconds, instructions}`.
pub fn stages_json(stages: &[Stage]) -> String {
    let mut out = String::from("{");
    for (i, stage) in stages.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let mut name = Vec::new();
        shomei_store::json::write_string(stage.name, &mut name);
        out.push_str(&format!(
            "{}:{{\"wallSeconds\":{:.6},\"cpuSeconds\":{:.6},\"instructions\":{}}}",
            String::from_utf8_lossy(&name),
            stage.wall.as_secs_f64(),
            stage.cpu.as_secs_f64(),
            stage.instructions.map_or("null".to_string(), |n| n.to_string())
        ));
    }
    out.push('}');
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stages_are_recorded_in_order() {
        let mut meter = Meter::start();
        let mut x = 0u64;
        for i in 0..2_000_000u64 {
            x = x.wrapping_mul(31).wrapping_add(i);
        }
        std::hint::black_box(x);
        meter.lap("first");
        meter.lap("second");
        assert_eq!(meter.stages.iter().map(|s| s.name).collect::<Vec<_>>(), ["first", "second"]);
        // Where the counter exists, the loop shows in it.
        if let Some(n) = meter.stages[0].instructions {
            assert!(n > 2_000_000, "{n}");
        }
        assert_eq!(meter.total().wall, meter.stages[0].wall + meter.stages[1].wall);
        assert!(stages_json(&meter.stages).starts_with("{\"first\":{\"wallSeconds\":"));
    }
}
