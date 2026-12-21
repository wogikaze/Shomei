//! Per-thread counters for the Rust Meta entry points. Inclusive times overlap.
//! Self time excludes other instrumented scopes only.
use std::cell::RefCell;
use std::time::Instant;
use std::collections::BTreeMap;

#[derive(Default)]
struct Stats {
    counts: BTreeMap<&'static str, [u64; 3]>,
    children: Vec<u64>,
}

pub(crate) struct Module<'a>(&'a str);

pub(crate) fn module(name: &str) -> Module<'_> {
    STATS.with_borrow_mut(|s| s.counts.clear());
    Module(name)
}

impl Drop for Module<'_> {
    fn drop(&mut self) {
        STATS.with_borrow(|s| {
            let record = serde_json::json!({"module": self.0, "stats": s.counts});
            eprintln!("META_PROFILE {record}");
        });
    }
}

thread_local! {
    static STATS: RefCell<Stats> = RefCell::default();
}

pub(super) struct Scope(&'static str, Instant);

pub(super) fn enter(name: &'static str) -> Scope {
    STATS.with_borrow_mut(|s| s.children.push(0));
    Scope(name, Instant::now())
}

impl Drop for Scope {
    fn drop(&mut self) {
        let ns = self.1.elapsed().as_nanos() as u64;
        STATS.with_borrow_mut(|s| {
            let own = ns - s.children.pop().unwrap();
            if let Some(parent) = s.children.last_mut() {
                *parent += ns;
            }
            let row = s.counts.entry(self.0).or_default();
            row[0] += 1;
            row[1] += ns;
            row[2] += own;
        });
    }
}

pub(super) fn count(name: &'static str) {
    STATS.with_borrow_mut(|s| s.counts.entry(name).or_default()[0] += 1);
}
