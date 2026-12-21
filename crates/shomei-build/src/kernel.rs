//! Checking declarations with the bundled kernel on top of an environment
//! (`architecture/trust-and-kernel.md`).
//!
//! The kernel does not load the dependencies up front.  A [`Checker`]
//! registers a constant of the environment in its session the first time a
//! declaration mentions it, together with what that constant mentions, and
//! takes it as checked: the pack's declarations were checked when the pack
//! was made, and a project module's when the module was adopted.

use rustc_hash::{FxHashMap, FxHashSet};
use shomei_aitp::embed::{Base, Bundle, Replay, Session, Snapshot, Verdict};
use shomei_store::{
    Decl, E, ExprId, NameId,
    env::{Access, CONST_BODY_EXPORTED, Env, View},
    ndjson,
};
use std::sync::Arc;

/// A unit of the environment as the kernel of a view takes it: a definition
/// whose body the view does not see, and a theorem, are axioms.
pub fn kernel_decl(env: &Env, unit: u32, full: bool) -> Decl {
    let decl = env.decl(unit);
    if full {
        return decl;
    }
    match decl {
        Decl::Def { val, .. } | Decl::Opaque { val, .. }
            if env.const_row(env.unit(unit).first_const).flags & CONST_BODY_EXPORTED == 0 =>
        {
            Decl::Axiom { val, is_unsafe: false }
        }
        Decl::Thm { val, .. } => Decl::Axiom { val, is_unsafe: false },
        other => other,
    }
}

/// Registers a unit of the environment again when a session is rebuilt.
struct FromEnv {
    env: Arc<Env>,
    unit: u32,
    full: bool,
}

impl Replay for FromEnv {
    fn records(&self) -> Vec<u8> {
        ndjson::bundle(&self.env.store, &kernel_decl(&self.env, self.unit, self.full))
    }
}

/// Registers a declaration that is not in the environment's tables yet.
struct Pending {
    env: Arc<Env>,
    decl: Decl,
}

impl Replay for Pending {
    fn records(&self) -> Vec<u8> {
        ndjson::bundle(&self.env.store, &self.decl)
    }
}

/// The constants a term mentions.
pub fn mentioned(env: &Env, root: ExprId, seen: &mut FxHashSet<ExprId>, out: &mut Vec<NameId>) {
    let mut stack = vec![root];
    while let Some(e) = stack.pop() {
        if !seen.insert(e) {
            continue;
        }
        let node = env.store.node(e);
        match node.view() {
            E::Const(name, _) => out.push(name),
            E::Proj(name, ..) => out.push(name),
            _ => {}
        }
        let (children, n) = node.children();
        stack.extend_from_slice(&children[..n]);
    }
}

/// Why a declaration was not handed to the kernel.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Refusal {
    /// The declaration mentions a constant its module does not see.
    NotVisible(NameId),
}

/// The kernel's verdict on a declaration, or the reason it was not asked.
#[derive(Debug, Clone)]
pub enum Outcome {
    Accepted,
    Rejected(String),
    Undecided(String),
    Refused(Refusal),
}

impl Outcome {
    pub fn is_accepted(&self) -> bool {
        matches!(self, Outcome::Accepted)
    }
}

/// A kernel session that follows the modules being processed, one after
/// the other.
///
/// A checker belongs to the thread that made it, and a thread has one at a
/// time: the kernel keeps tables per thread.
pub struct Checker {
    env: Arc<Env>,
    /// The empty environment the session starts from, and starts again from.
    base: Arc<Base>,
    session: Session,
    /// The units of the environment registered in the session, and whether
    /// each was registered in full or as importers see it.
    loaded: FxHashMap<u32, bool>,
    /// The declarations accepted here that are not in the environment's
    /// tables yet (the module being processed), in order, and their
    /// constants.
    pending: Vec<Decl>,
    pending_names: FxHashSet<NameId>,
    /// Units registered on demand, for reports.
    pub units_loaded: usize,
    /// How often the session started again because a constant was needed
    /// in another form than it held.
    pub restarts: usize,
}

impl Checker {
    pub fn new(env: Arc<Env>) -> Result<Self, String> {
        let base = Base::empty();
        let session = Session::new(&Snapshot::new(base.clone())).map_err(|e| e.message)?;
        Ok(Self {
            env,
            base,
            session,
            loaded: FxHashMap::default(),
            pending: Vec::new(),
            pending_names: FxHashSet::default(),
            units_loaded: 0,
            restarts: 0,
        })
    }

    /// Limit the kernel's work on one declaration.
    pub fn set_fuel(&mut self, fuel: Option<usize>) {
        self.session.set_fuel(fuel);
    }

    /// Start over with an empty kernel, and register the accepted
    /// declarations of the module being processed again, with what they
    /// mention as `view` sees it.
    ///
    /// The kernel holds one form of a constant.  A module sees its own
    /// declarations in full and the ones of a `module` it imports as
    /// importers do, so what one module left in the session need not be
    /// what the next may see.
    fn restart(&mut self, view: &View) -> Result<(), String> {
        self.session.goto(&Snapshot::new(self.base.clone())).map_err(|e| e.message)?;
        self.loaded.clear();
        self.restarts += 1;
        let pending = std::mem::take(&mut self.pending);
        let mut outcome = Ok(());
        for decl in &pending {
            outcome = self.register_pending(view, decl);
            if outcome.is_err() {
                break;
            }
        }
        self.pending = pending;
        outcome
    }

    /// Register an accepted declaration of the module being processed
    /// without checking it again.
    fn register_pending(&mut self, view: &View, decl: &Decl) -> Result<(), String> {
        for unit in self.units_mentioned(view, decl).map_err(|name| {
            format!("{} is not visible any more", self.env.store.names.display(name))
        })? {
            if !self.ensure(view, unit)? {
                return Err("the kernel session mixes two views of a module".into());
            }
        }
        let replay: Arc<dyn Replay> = Arc::new(Pending { env: self.env.clone(), decl: decl.clone() });
        let bundle = Bundle::with_replay(ndjson::bundle(&self.env.store, decl), replay);
        let next = self.session.at().extended(&bundle);
        self.session.goto(&next).map_err(|e| e.message)
    }

    /// The units of the environment `decl` mentions, or the constant it
    /// mentions that the view does not show.
    fn units_mentioned(&self, view: &View, decl: &Decl) -> Result<Vec<u32>, NameId> {
        let (mut seen, mut names) = (FxHashSet::default(), Vec::new());
        for e in decl.exprs() {
            mentioned(&self.env, e, &mut seen, &mut names);
        }
        let own: FxHashSet<NameId> = decl.consts().iter().map(|c| c.name).collect();
        let mut units = Vec::new();
        for &name in &names {
            if own.contains(&name) || self.pending_names.contains(&name) {
                continue;
            }
            match self.unit_of(view, name) {
                Some(unit) => units.push(unit),
                None => return Err(name),
            }
        }
        Ok(units)
    }

    /// The units that the kernel takes together with `unit`, in the order
    /// it takes them.  The four constants of the quotient are one
    /// declaration to the kernel, which wants them one after the other
    /// (and the equality type before them: `Quot.lift` mentions it).
    fn group(&self, view: &View, unit: u32) -> Vec<u32> {
        if !matches!(self.env.decl(unit), Decl::Quot { .. }) {
            return vec![unit];
        }
        let names = &self.env.store.names;
        let parts: Vec<u32> = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]
            .iter()
            .filter_map(|part| names.find_dotted(part))
            .filter_map(|name| self.unit_of(view, name))
            .collect();
        if parts.len() == 4 && parts.contains(&unit) { parts } else { vec![unit] }
    }

    /// Register `unit` and what it mentions, as the view sees them.
    /// `Ok(false)` when a unit is registered in another form than the view
    /// asks for (the kernel holds one form of a constant).
    fn ensure(&mut self, view: &View, unit: u32) -> Result<bool, String> {
        enum Work {
            /// Look at a unit: what it needs comes first.
            Visit(u32),
            /// Register units whose needs are registered.
            Register(Vec<u32>),
        }
        // Depth-first, a unit after the units it mentions.
        let mut stack = vec![Work::Visit(unit)];
        let (mut seen, mut names) = (FxHashSet::default(), Vec::new());
        while let Some(work) = stack.pop() {
            match work {
                Work::Visit(u) => {
                    let full = view.access(self.env.unit(u).module) == Access::All;
                    match self.loaded.get(&u) {
                        Some(&form) if form == full => continue,
                        Some(_) => return Ok(false),
                        None => {}
                    }
                    let group = self.group(view, u);
                    names.clear();
                    seen.clear();
                    for &member in &group {
                        let full = view.access(self.env.unit(member).module) == Access::All;
                        for e in kernel_decl(&self.env, member, full).exprs() {
                            mentioned(&self.env, e, &mut seen, &mut names);
                        }
                    }
                    stack.push(Work::Register(group.clone()));
                    for &name in &names {
                        match self.unit_of(view, name) {
                            Some(dep) if !group.contains(&dep) && !self.loaded.contains_key(&dep) => {
                                stack.push(Work::Visit(dep))
                            }
                            _ => {}
                        }
                    }
                }
                Work::Register(group) => {
                    for u in group {
                        let full = view.access(self.env.unit(u).module) == Access::All;
                        match self.loaded.get(&u) {
                            Some(&form) if form == full => continue,
                            Some(_) => return Ok(false),
                            None => {}
                        }
                        let decl = kernel_decl(&self.env, u, full);
                        let replay: Arc<dyn Replay> = Arc::new(FromEnv { env: self.env.clone(), unit: u, full });
                        let bundle = Bundle::with_replay(ndjson::bundle(&self.env.store, &decl), replay);
                        let next = self.session.at().extended(&bundle);
                        self.session.goto(&next).map_err(|e| {
                            format!(
                                "the kernel refuses {} of the environment: {}",
                                self.env.store.names.display(decl.main_name()),
                                e.message
                            )
                        })?;
                        self.loaded.insert(u, full);
                        self.units_loaded += 1;
                    }
                }
            }
        }
        Ok(true)
    }

    /// The unit that declares `name` for the view.
    fn unit_of(&self, view: &View, name: NameId) -> Option<u32> {
        self.env.find_const(view, name).map(|c| c.row.unit)
    }

    /// Check `decl`, a declaration of the module whose view is `view`, and
    /// keep it for the declarations that follow.
    pub fn check(&mut self, view: &View, decl: &Decl) -> Outcome {
        let units = match self.units_mentioned(view, decl) {
            Ok(units) => units,
            // The elaborator works on the same view, so this is a defect
            // of whoever made the declaration; the kernel would call the
            // constant unknown.
            Err(name) => return Outcome::Refused(Refusal::NotVisible(name)),
        };
        for attempt in 0..2 {
            let mut consistent = true;
            for &unit in &units {
                match self.ensure(view, unit) {
                    Ok(true) => {}
                    Ok(false) => {
                        consistent = false;
                        break;
                    }
                    Err(message) => return Outcome::Rejected(message),
                }
            }
            if consistent {
                break;
            }
            // The session holds a constant in the form another module saw.
            if attempt == 1 {
                return Outcome::Rejected("the kernel session mixes two views of a module".into());
            }
            if let Err(message) = self.restart(view) {
                return Outcome::Rejected(message);
            }
        }
        let replay: Arc<dyn Replay> = Arc::new(Pending { env: self.env.clone(), decl: decl.clone() });
        let bundle = Bundle::with_replay(ndjson::bundle(&self.env.store, decl), replay);
        match self.session.check(&bundle, true) {
            Verdict::Accepted => {
                self.pending_names.extend(decl.consts().iter().map(|c| c.name));
                self.pending.push(decl.clone());
                Outcome::Accepted
            }
            Verdict::Rejected(e) => Outcome::Rejected(e.message),
            Verdict::Undecided(e) => Outcome::Undecided(e.message),
        }
    }

    /// The module being processed was added to the environment's tables as
    /// `module`: its declarations, registered here in full, are units now.
    pub fn module_added(&mut self, module: u32) {
        let row = self.env.module(module);
        self.loaded.extend((row.first_unit..row.first_unit + row.units).map(|u| (u, true)));
        self.pending.clear();
        self.pending_names.clear();
    }

    /// The bundles the session holds, and the units and pending
    /// declarations this checker takes it to hold.
    pub fn sizes(&self) -> (usize, usize, usize) {
        (self.session.at().len(), self.loaded.len(), self.pending.len())
    }

    /// How often the session had to rebuild its kernel.
    pub fn rebuilds(&self) -> usize {
        self.session.rebuilds()
    }
}
