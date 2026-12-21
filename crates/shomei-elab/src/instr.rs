//! Instruction counts for profiles.  Shomei does not read hardware counters: every count is 0.

pub fn count() -> u64 {
    0
}

pub fn enabled() -> bool {
    false
}
