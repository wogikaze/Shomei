//! Check a lean4export file one declaration at a time through the embedding
//! API, reading it into the term store first.  Prints progress and memory.
//!
//!     cargo run --release -p shomei-aitp --example sessions_check -- FILE.ndjson

use shomei_aitp::embed::{self, Base, Bundle, Replay, Session, Snapshot, Verdict};
use shomei_store::{Decl, Store, ndjson};
use std::{fs::File, io::BufReader, sync::Arc, time::Instant};

/// Registers a declaration again from the store, so that a snapshot holds
/// no text.
struct FromStore(Arc<Store>, Decl);

impl Replay for FromStore {
    fn records(&self) -> Vec<u8> {
        ndjson::bundle(&self.0, &self.1)
    }
}

fn rss_mib() -> u64 {
    let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    let field = |key: &str| {
        status
            .lines()
            .find(|l| l.starts_with(key))
            .and_then(|l| l.split_whitespace().nth(1))
            .and_then(|kb| kb.parse::<u64>().ok())
            .unwrap_or(0)
    };
    field("RssAnon:") / 1024
}

fn main() {
    let path = std::env::args().nth(1).expect("usage: sessions_check FILE.ndjson");
    let code = embed::with_stack(move || {
        let start = Instant::now();
        let store = Arc::new(Store::new());
        let mut session = Session::new(&Snapshot::new(Base::empty())).expect("session");
        let mut count = 0usize;
        let trim_every: usize = std::env::var("TRIM_EVERY").ok().and_then(|v| v.parse().ok()).unwrap_or(0);
        let result = ndjson::read(&store, BufReader::new(File::open(&path).expect("open")), |decl| {
            let bundle = Bundle::with_replay(ndjson::bundle(&store, &decl), Arc::new(FromStore(store.clone(), decl)));
            match session.check(&bundle, true) {
                Verdict::Accepted => {
                    count += 1;
                    if trim_every != 0 && count % trim_every == 0 {
                        session.trim();
                    }
                    if count % 50_000 == 0 {
                        eprintln!(
                            "{count} declarations, {} terms, {} MiB anonymous memory, {:.0} s",
                            store.persistent_len(),
                            rss_mib(),
                            start.elapsed().as_secs_f64()
                        );
                    }
                    Ok(())
                }
                Verdict::Rejected(e) | Verdict::Undecided(e) => Err(e.message),
            }
        });
        match result {
            Ok(()) => {
                eprintln!(
                    "accepted: {count} declarations, {} terms, {} MiB anonymous memory, {:.0} s",
                    store.persistent_len(),
                    rss_mib(),
                    start.elapsed().as_secs_f64()
                );
                0
            }
            Err(e) => {
                eprintln!("rejected: {e}");
                1
            }
        }
    });
    std::process::exit(code);
}
