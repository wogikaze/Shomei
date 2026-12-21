//! The kernel as leap-elab's meta layer knows it: a worker that checks declarations beside the elaborator.
//!
//! Shomei's elaborator has no kernel of its own: every declaration it makes is judged afterwards by the bundled AITP
//! kernel, outside the elaborator (D9).  The types here keep the ported code's shape; no worker exists, so the paths
//! that talk to one are never taken.
use crate::env::{Const, Env, Kind, Store};
use crate::expr::Expr;
use crate::name::Name;

/// A question for a kernel about terms.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Op {
    Whnf,
    IsDefEq,
    Check,
}

impl Op {
    pub fn arity(self) -> usize {
        match self {
            Op::Whnf | Op::Check => 1,
            Op::IsDefEq => 2,
        }
    }
}

/// A kernel's answer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Answer {
    Whnf(Expr),
    IsDefEq(bool),
    Checked,
}

/// A kernel in this process.  None exists.
pub enum Kernel {}

impl Kernel {
    pub fn empty(_threads: std::num::NonZeroUsize) -> Kernel {
        unreachable!("the elaborator has no kernel")
    }
}

pub mod report {
    /// A kernel's structured report of a refusal.
    #[derive(Clone, Debug)]
    pub struct Report {
        pub text: String,
    }

    impl Report {
        /// Whether the kernel ran out of its budget.
        pub(crate) fn exhausted(&self) -> bool {
            false
        }
    }
}

pub mod worker {
    use super::*;

    #[derive(Clone, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
    pub enum Component {
        Str(String),
        Num(u64),
    }

    pub type WireName = Vec<Component>;

    #[derive(Clone, Debug)]
    pub struct NativeModule<A = (u32, WireName)> {
        pub index: u32,
        pub name: String,
        pub imports: Vec<(u32, crate::artifact::Hash)>,
        pub(crate) partial_axioms: Vec<A>,
    }

    #[derive(Clone, Debug)]
    pub struct SectionAt {
        pub path: std::path::PathBuf,
        pub offset: u64,
        pub len: u64,
        pub hash: crate::artifact::Hash,
    }

    #[derive(Clone, Default)]
    pub struct KernelSources {
        pub image: Option<(std::path::PathBuf, Vec<(u32, crate::artifact::Hash)>)>,
        pub imported: Vec<(NativeModule, SectionAt)>,
        pub partial_axioms: Vec<(u32, WireName)>,
    }

    impl KernelSources {
        pub(crate) fn image_index(&self, index: u32) -> u32 {
            index
        }
        pub(crate) fn closure(&self, _imports: &[u32]) -> Vec<&(NativeModule, SectionAt)> {
            Vec::new()
        }
    }

    /// Give freed memory back to the system.  The allocator is the system's.
    pub fn collect_pages() {}

    pub fn allocator_after_fork() {}

    pub const LOST_IDLE: &str = "kernel lost while idle";
    pub const LOST_IN_REQUEST: &str = "kernel lost during a request";

    #[derive(Clone, Copy, Default, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
    pub struct CheckLimit {
        pub heartbeats: u64,
        pub max_rec_depth: u32,
    }

    pub struct Limits<'a> {
        pub heartbeats: u64,
        pub max_rec_depth: u32,
        pub cancelled: &'a dyn Fn() -> bool,
    }

    impl Limits<'_> {
        pub(crate) fn check_limit(&self) -> CheckLimit {
            CheckLimit { heartbeats: self.heartbeats, max_rec_depth: self.max_rec_depth }
        }
    }

    impl Limits<'static> {
        pub(crate) fn from_options(opts: &crate::meta::Opts) -> Self {
            Self { heartbeats: opts.max_heartbeats.saturating_mul(1000), max_rec_depth: opts.max_rec_depth, cancelled: &|| false }
        }
        pub const NONE: Self = Limits { heartbeats: 0, max_rec_depth: 0, cancelled: &|| false };
    }

    pub(crate) struct Installation {
        pub(crate) name: Name,
        pub(crate) index: usize,
    }

    /// A declaration a kernel refused.
    #[derive(Clone, Debug)]
    pub struct Refusal {
        pub(crate) name: WireName,
        pub message: String,
        pub report: Option<super::report::Report>,
        pub fallback: Fallback,
    }

    impl Refusal {
        pub fn name(&self, st: &mut Store) -> Name {
            self.name.iter().fold(Name::ANON, |p, c| match c {
                Component::Str(s) => st.names.str(p, s),
                Component::Num(n) => st.names.num(p, *n),
            })
        }
    }

    /// What stands for a refused declaration.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum Fallback {
        /// An axiom of the declaration's type.
        AtType,
        /// `sorryAx Prop true`.
        Sorry,
        None,
    }

    impl Fallback {
        /// `addAsAxiom`'s replacement, with the refused declaration's name.
        pub fn replacement(self, st: &mut Store, c: &Const) -> Option<Const> {
            let (ty, lparams) = match self {
                Self::AtType => (c.ty, c.lparams.clone()),
                Self::Sorry => {
                    let sorry = st.names.of("sorryAx");
                    let one = st.lv.succ(crate::level::LevelStore::ZERO);
                    let f = st.cnst(sorry, &[one]);
                    let prop = st.prop();
                    let tt = st.names.of("Bool.true");
                    let tt = st.cnst(tt, &[]);
                    (st.apps(f, &[prop, tt]), Vec::new())
                }
                Self::None => return None,
            };
            Some(Const { name: c.name, lparams, ty, kind: Kind::Axiom, unsafe_: false })
        }
    }

    /// A kernel that checks beside the elaborator.  None exists: no value of this type is ever made, and every
    /// method that would start one fails.
    pub enum BuildKernel {}

    impl BuildKernel {
        #[allow(clippy::too_many_arguments)]
        pub(crate) fn retract(&mut self, _env: &Env, _names: &[Name]) -> Vec<Installation> {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub(crate) fn park(&mut self, _installations: impl IntoIterator<Item = Installation>) {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub fn discard_parked(&mut self, _names: &[Name]) {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub fn from_sources(_sources: &KernelSources, _imported: Vec<(NativeModule, SectionAt)>) -> Result<Self, String> {
            Err("the elaborator has no kernel".into())
        }
        #[allow(clippy::too_many_arguments)]
        pub fn submit(&mut self, _st: &Store, _env: &Env, _cs: &[&Const]) -> Result<(), String> {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub(crate) fn published(&mut self, _st: &Store, _env: &Env, _index: usize) {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub fn has_parked(&self) -> bool {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub fn start() -> Result<Self, String> {
            Err("the elaborator has no kernel".into())
        }
        #[allow(clippy::too_many_arguments)]
        pub fn open_session_on(_pid: u32) -> Result<Self, String> {
            Err("the elaborator has no kernel".into())
        }
        #[allow(clippy::too_many_arguments)]
        pub(crate) fn open_root_with(_start: impl FnOnce() -> Result<Self, String>, _sources: &KernelSources, _imported: &[(NativeModule, SectionAt)], _root: u32, _name: &str, _imports: &[u32], _partial_axioms: &[(u32, WireName)], _own_from: usize) -> Result<Self, String> {
            Err("the elaborator has no kernel".into())
        }
        #[allow(clippy::too_many_arguments)]
        pub fn worker_pid(&self) -> Option<u32> {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub fn take_report(&mut self) -> Option<super::report::Report> {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub fn take_refusals_of(&mut self, _st: &Store, _names: &[Name]) -> Vec<Refusal> {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub fn select_branch(&mut self, _st: &Store, _env: &Env, _branch: Option<&crate::meta::BranchView>) {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub(crate) fn retract_pending_decide(&mut self, _env: &Env, _names: &[Name]) {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub(crate) fn retract_all_pending_decide(&mut self, _env: &Env) {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub fn replace_lost(&mut self, _new: Self) {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub fn refuse(&mut self, _n: Name, _message: String, _fallback: Fallback, _replacement: Option<Const>) {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub(crate) fn published_held(&mut self, _st: &Store, _env: &Env, _index: usize, _replacement: Const) {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub(crate) fn probe_declarations(&mut self, _st: &mut Store, _env: &Env, _pending: &[&Const], _staged: &[(Const, CheckLimit)], _candidates: &[&Const], _mutual: bool, _limits: &Limits) -> Result<Vec<Refusal>, String> {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub fn preliminary_only(&self, _index: usize) -> bool {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub fn omit(&mut self, _env: &Env, _n: Name) {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub fn limit_pending(&mut self, _index: usize, _heartbeats: u64, _max_rec_depth: u32) {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub fn inductive(&mut self, _st: &mut Store, _env: &Env, _block: &[Const]) -> Result<Vec<Const>, String> {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub fn hold(&mut self, _env: &Env, _n: Name, _replacement: Const) {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub fn finish(&mut self) -> Result<(), String> {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub fn declared(&mut self, _st: &Store, _n: Name) -> bool {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub fn checked_replacement(&mut self, _st: &mut Store, _env: &Env, _n: Name) -> Result<Option<Option<Const>>, String> {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub fn check(&mut self, _st: &Store, _env: &Env, _cs: &[&Const]) -> Result<(), String> {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub fn check_tentative(&mut self, _st: &mut Store, _env: &Env, _pending: &[&Const], _candidates: &[&Const], _mutual: bool, _limits: &Limits) -> Result<(), String> {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub fn check_pending_decide(&mut self, _st: &mut Store, _env: &Env, _pending: &[&Const], _candidate: &Const, _limits: &Limits) -> Result<(), String> {
            match *self {}
        }
        #[allow(clippy::too_many_arguments)]
        pub fn alive(&mut self) -> bool {
            match *self {}
        }
    }
}

impl crate::meta::Meta {
    /// Name the binders of an inductive block's recursors as Lean's kernel names them.  The kernel makes the
    /// recursors: without one there are none to name.
    pub(crate) fn name_inductive_recursors(&mut self, _checked: &mut [Const]) -> Result<(), String> {
        Err("the elaborator has no kernel".into())
    }

    /// What a kernel query of the terms `roots` needs.
    pub(crate) fn kernel_inputs(&mut self, _roots: &[Expr]) -> crate::meta::R<(Vec<u32>, Vec<Name>, Vec<Const>)> {
        Err(crate::meta::Ex::error("the elaborator has no kernel"))
    }
}
