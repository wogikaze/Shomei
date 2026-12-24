//! What Shomei does not support of an open file, made by the host and judged by the kernel here (`toolchain/lsp.md`;
//! `architecture/fallback.md`, サーバでのフォールバック).
//!
//! It is asked when the file is done, of a server of its own that is given the text as a client of `check` gives it,
//! and what comes back is told when it comes.  A verdict is about a text: the one from the beginning of the file to the
//! end of the command.  An edit after the command leaves it standing.
use crate::fallback::{Policy, Side};
use crate::server::{Limits, Server, Status};
use sha2::{Digest, Sha256};
use shomei_host::{Host, Workspace};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::mpsc::{Receiver, Sender, channel};
use std::time::Duration;

/// A text by its digest.
pub type Key = [u8; 32];

/// What is asked of the host.
#[derive(Clone, Debug)]
pub struct Question {
    pub imports: Vec<String>,
    /// The commands of the file, as far as the last one asked about.
    pub body: String,
    /// The commands asked about, by their number among the commands of the body, each with the key of its verdict.
    pub commands: Vec<(usize, Key)>,
}

/// What came of a command.
#[derive(Clone, Debug)]
pub struct Settled {
    pub status: Status,
    pub messages: Vec<String>,
    /// Of errors: the line of each, from the first line of the command.
    pub lines: Vec<usize>,
}

/// The key of the verdict about the last command of `text`: the space after it is not of it.
pub fn key(text: &str) -> Key {
    Sha256::digest(text.trim_end()).into()
}

/// The options of the file's library as commands before the ones of the file, on one line, and how many they are.
/// What only concerns linters and printing is left out: it changes no declaration.
pub fn options_as_commands(options: &[(String, String)]) -> (String, usize) {
    let mut out = String::new();
    let mut count = 0;
    for (name, value) in options {
        if ["weak.", "linter.", "pp."].iter().any(|p| name.starts_with(p)) {
            continue;
        }
        let plain = value == "true" || value == "false" || (!value.is_empty() && value.bytes().all(|b| b.is_ascii_digit()));
        let value = if plain { value.clone() } else { format!("{value:?}") };
        out.push_str(&format!("set_option {name} {value} "));
        count += 1;
    }
    if count > 0 {
        out.push('\n');
    }
    (out, count)
}

/// Begin the thread that asks: `tell` is given what is settled of each question.  It ends when the sender is dropped.
pub fn begin(pack: &Path, host: Host, workspace: Workspace, tell: impl Fn(Vec<(Key, Settled)>) + Send + 'static) -> Sender<Question> {
    let (ask, questions): (Sender<Question>, Receiver<Question>) = channel();
    let pack: PathBuf = pack.to_path_buf();
    std::thread::Builder::new()
        .name("shomei-file-host".into())
        .spawn(move || {
            let mut server: Option<Arc<Server>> = None;
            while let Ok(mut question) = questions.recv() {
                // Only the text as it is last is of interest.
                while let Ok(later) = questions.try_recv() {
                    question = later;
                }
                if server.is_none() {
                    let Ok(side) = Side::new(&host, &workspace, 1, Duration::from_secs(600)) else { return };
                    let made = Server::new(1, None);
                    made.set_host(side);
                    server = Some(made);
                }
                let server = server.as_ref().expect("it was made");
                let Ok(snapshot) = server.open(&pack, &question.imports) else { continue };
                let limits = Limits { fallback: Policy::Unsupported, ..Limits::default() };
                let found = server.check(snapshot, &question.body, &limits, false);
                server.release(snapshot);
                let Ok(found) = found else { continue };
                let settled = question
                    .commands
                    .iter()
                    .filter_map(|&(i, key)| {
                        let command = found.commands.get(i).filter(|c| c.origin == "fallback")?;
                        Some((key, Settled { status: command.status, messages: command.messages.clone(), lines: command.error_lines.clone() }))
                    })
                    .collect();
                tell(settled);
            }
        })
        .expect("spawn the thread that asks the host");
    ask
}
