//! The independent parts of a proof (Shomei-spec `architecture/pipeline.md`): a part whose goal is a proposition
//! that is settled where it stands — no metavariable in the goal or its context — is elaborated apart from the
//! rest, as a theorem of its own closed over the whole local context.  The rest of the proof refers to that theorem
//! only, so it comes out the same whether the part was elaborated here, by another worker, or not at all.
//!
//! A part is taken only where its failure would be logged and its goal admitted: there, and only there, does the
//! rest of the proof go on in the same way whatever becomes of the part.  Its name is the theorem's (or the
//! enclosing part's) with the count of the parts before it, which every worker reaches alike.
use super::*;
use crate::elab::decl::{AuxDecl, AuxKind};
use crate::elab::tactic::Goals;
use crate::syntax::{Node, Syntax};
use std::sync::Arc;

/// Which of the parts this elaborator elaborates itself.
#[derive(Clone)]
pub enum Share {
    /// All of them.
    All,
    /// The ones it is told to by name; the others are left as holes.
    Asked(Arc<dyn Fn(&str) -> bool + Send + Sync>),
}

/// What became of a part of a proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PartOutcome {
    /// Elaborated: its theorem is among the constants the command made.
    Proved,
    /// Left to another worker.
    Left,
    Unsupported(String),
    Failed(String),
}

/// A part of a proof that was taken apart.
#[derive(Clone, Debug)]
pub struct Part {
    /// The name of its theorem.
    pub name: Name,
    pub outcome: PartOutcome,
    /// Where its tactics stand in the source.
    pub range: Option<(u32, u32)>,
    /// How many of its theorem's variables are applied to it, and whether its context has a variable with a value
    /// (Lean's `as_aux_lemma` cannot be used on one that has).
    pub has_let: bool,
    pub seconds: f64,
}

/// The taking apart of the current theorem's proof.
pub struct SubProofs {
    pub share: Share,
    /// The fewest tokens a part has.
    pub least: usize,
    /// The tokens from which on a proof is not a part when it has parts in it: they are taken instead, and what
    /// is around them belongs to what the proof is in.
    pub split: usize,
    /// The theorem or the part being elaborated, and how many parts it had so far.
    base: Option<(Name, usize)>,
    pub parts: Vec<Part>,
}

impl SubProofs {
    pub fn new(share: Share, least: usize, split: usize) -> Self {
        SubProofs { share, least, split, base: None, parts: Vec::new() }
    }
}

/// Where a part of a proof was met: the theorem or part it is in and the count of the parts before it there, and its
/// closed statement.
struct PartAt {
    base: Name,
    count: usize,
    xs: Vec<u32>,
    closed: Expr,
    has_let: bool,
    lparams: Vec<Name>,
}

/// How many tokens `stx` has, counted up to `most`.
fn tokens(stx: &Syntax, most: usize) -> usize {
    match &*stx.0 {
        Node::Missing => 0,
        Node::Atom(_) | Node::Ident(..) => 1,
        Node::Node(_, args) => {
            let mut n = 0;
            for a in args {
                n += tokens(a, most - n);
                if n >= most {
                    return most;
                }
            }
            n
        }
    }
}

impl<C: Core> Elab<C> {
    /// `f` on the proof of the theorem `name`, whose parts are taken apart when the elaborator is asked for that.
    /// Not those of a theorem that names itself: a proof by recursion is one piece.
    pub(super) fn with_parts_of<T>(&mut self, name: Name, body: &Syntax, theorem: bool, f: impl FnOnce(&mut Self) -> T) -> T {
        let Some(on) = self.sub_proofs.as_ref().map(|s| s.base) else { return f(self) };
        let short = self.m.st_ref().names.display(name).rsplit('.').next().unwrap_or_default().to_string();
        let base = (theorem && !self.names_itself(body, &short)).then_some((name, 0));
        if let Some(s) = &mut self.sub_proofs {
            s.base = base;
        }
        let r = f(self);
        if let Some(s) = &mut self.sub_proofs {
            s.base = on;
        }
        r
    }

    fn has_mvar_in(&self, e: Expr) -> bool {
        self.m.st_ref().ex.has_any_mvar(e)
    }

    /// `e` over the variables `xs`: all of them, one with a value as a `let` (one whose value is hidden as a
    /// variable).
    fn bind_context(&mut self, lambda: bool, xs: &[u32], e: Expr) -> R<Expr> {
        use crate::meta::binding::{BindingOpts, Bound};
        let xs: Vec<Bound> = xs.iter().map(|&x| Bound::FVar(x)).collect();
        let options = BindingOpts { lambda, used_only: false, used_let_only: false, eta_reduce: false, generalize_nondep: true, mvar_bi: BI::Implicit };
        self.m.mk_binding_vars(&xs, e, options, &[])
    }

    fn names_itself(&self, stx: &Syntax, short: &str) -> bool {
        match &*stx.0 {
            Node::Missing | Node::Atom(_) => false,
            // `foo`, `N.foo`, and `foo.symm`, which is a field of `foo`.
            Node::Ident(n, _) => self.m.st_ref().names.display(*n).split('.').any(|part| part == short),
            Node::Node(_, args) => args.iter().any(|a| self.names_itself(a, short)),
        }
    }

    /// Whether some proof within `stx` is written as one of its own and long enough for a part.
    fn has_part(&self, stx: &Syntax, least: usize) -> bool {
        let k = &self.k;
        stx.args().iter().any(|a| {
            let own = [k.by_tactic, k.tactic_cdot, k.tactic_case, k.induction_alt].contains(&a.kind());
            (own && tokens(a, least) >= least) || self.has_part(a, least)
        })
    }

    /// The closed statement of the goal `g`: the variables of its context, its type over them, and whether one of
    /// them has a value.  None when the goal is not one to take apart.
    fn part_statement(&mut self, g: u32) -> R<Option<(Vec<u32>, Expr, bool)>> {
        self.m.instantiate_mvar_decl_mvars(g);
        let d = self.m.mdecl(g).clone();
        let saved = self.m.lctx();
        self.m.set_lctx(d.lctx);
        let r = (|| {
            let ty = self.m.instantiate_mvars(d.ty);
            if self.has_mvar_in(ty) || !self.m.is_prop(ty)? {
                return Ok(None);
            }
            let mut xs = Vec::new();
            let mut has_let = false;
            for x in self.m.ctx_fvars(d.lctx) {
                let decl = self.m.fdecl(x).clone();
                if matches!(decl.kind, crate::meta::LocalKind::AuxDecl(_)) {
                    continue;
                }
                let xty = self.m.instantiate_mvars(decl.ty);
                if self.has_mvar_in(xty) {
                    return Ok(None);
                }
                if let Some(v) = decl.visible_value() {
                    let v = self.m.instantiate_mvars(v);
                    if self.has_mvar_in(v) {
                        return Ok(None);
                    }
                    has_let = true;
                }
                xs.push(x);
            }
            let closed = self.bind_context(false, &xs, ty)?;
            // One that mentions the declaration being made is not closed.
            if self.m.st_ref().ex.has_fvar(closed) || self.has_mvar_in(closed) {
                return Ok(None);
            }
            Ok(Some((xs, closed, has_let)))
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Close the goal `g` by `run`, the tactics `site`, as a part of its own when it is one; `run` is given back when
    /// it is not.  A part that fails leaves a hole and is noted with its reason.
    pub(super) fn sub_proof<F: FnOnce(&mut Self, u32) -> R<()>>(&mut self, site: &Syntax, g: u32, run: F) -> Result<R<()>, F> {
        match self.part_at(site, g) {
            Ok(Some(at)) => Ok(self.elab_part(at, g, site, run)),
            Ok(None) => Err(run),
            Err(x) => Ok(Err(x)),
        }
    }

    fn part_at(&mut self, site: &Syntax, g: u32) -> R<Option<PartAt>> {
        let Some(s) = &self.sub_proofs else { return Ok(None) };
        let (Some((base, count)), least, split) = (s.base, s.least, s.split) else { return Ok(None) };
        // What the exporting context of a module does with proofs is Lean's own way of taking them apart.
        if (self.module_file && self.exporting()) || tokens(site, least) < least {
            return Ok(None);
        }
        if tokens(site, split) >= split && self.has_part(site, least) {
            return Ok(None);
        }
        let Some((xs, closed, has_let)) = self.part_statement(g)? else { return Ok(None) };
        let lparams = {
            let (mut used, mut all) = (Vec::new(), self.level_names.clone());
            self.collect_lparams_pub(closed, &mut used);
            all.reverse();
            if used.iter().any(|u| !all.contains(u)) {
                return Ok(None);
            }
            all
        };
        Ok(Some(PartAt { base, count, xs, closed, has_let, lparams }))
    }

    fn elab_part(&mut self, at: PartAt, g: u32, site: &Syntax, run: impl FnOnce(&mut Self, u32) -> R<()>) -> R<()> {
        let PartAt { base, count, xs, closed, has_let, lparams } = at;
        let name = self.m.st().names.str(base, &format!("_part_{}", count + 1));
        if let Some(s) = &mut self.sub_proofs {
            s.base = Some((base, count + 1));
        }
        let range = site.range_with_trailing().map(|r| (r.start, r.end));
        let text = self.m.st_ref().names.display(name).to_string();
        let mine = match &self.sub_proofs.as_ref().expect("parts are taken").share {
            Share::All => true,
            Share::Asked(asked) => asked(&text),
        };
        let started = std::time::Instant::now();
        let mut proof = None;
        let outcome = if mine {
            // What the part makes and remembers for itself (auxiliary lemmas, matchers, messages) is its own: the
            // rest of the proof does not come to depend on whether it was elaborated here.
            let kept = self.kept_mark();
            let log = std::mem::take(&mut self.messages);
            let unsupported = super::lean_meta::take_unsupported();
            if let Some(s) = &mut self.sub_proofs {
                s.base = Some((name, 0));
            }
            let pending = std::mem::take(&mut self.pending);
            // A goal like `g`, which itself is closed by the part's theorem.
            let d = self.m.mdecl(g).clone();
            let saved = self.m.lctx();
            self.m.set_lctx(d.lctx);
            let own = self.m.new_mvar(d.ty, d.kind);
            self.m.set_lctx(saved);
            let own_id = self.mvar_id(own);
            self.m.set_mvar_user_name(own_id, d.user_name);
            let r = self.with_fresh_aux_name_base(name, |me| run(me, own_id));
            self.pending = pending;
            if let Some(s) = &mut self.sub_proofs {
                s.base = Some((base, count + 1));
            }
            let errors = self.logged_errors();
            let met = super::lean_meta::take_unsupported();
            super::lean_meta::note_unsupported(unsupported);
            self.messages = log;
            self.module_matchers.truncate(kept.matchers);
            self.module_aux_lemmas.truncate(kept.aux_lemmas);
            if let Err(x) = r {
                // An error is the part's; what is not one (an interruption) is not.
                if !x.is_error() && !x.is_abort_tactic() {
                    return Err(x);
                }
                PartOutcome::Failed(if x.is_error() { self.ex_text(&x) } else { errors.first().cloned().unwrap_or_default() })
            } else if !met.is_empty() {
                PartOutcome::Unsupported(met.join("; "))
            } else if let Some(e) = errors.first() {
                PartOutcome::Failed(e.clone())
            } else {
                let e = self.m.instantiate_mvars(own);
                match self.bind_context(true, &xs, e) {
                    Ok(v) if self.has_mvar_in(v) || self.m.st_ref().ex.has_fvar(v) => PartOutcome::Failed("the proof is not closed".into()),
                    Ok(v) if self.has_synthetic_sorry(v) => PartOutcome::Failed("an error that was not logged".into()),
                    Ok(v) => {
                        proof = Some(v);
                        PartOutcome::Proved
                    }
                    Err(x) => PartOutcome::Failed(self.ex_text(&x)),
                }
            }
        } else {
            PartOutcome::Left
        };
        // A hole is an axiom here: no one is given it but as the name of what another makes.
        let kind = if proof.is_some() { AuxKind::Thm } else { AuxKind::Axiom };
        let exported = self.aux_export(name, kind);
        let decl = AuxDecl {
            name,
            lparams: lparams.clone(),
            ty: closed,
            value: proof.unwrap_or(closed),
            kind,
            exported,
            unsafe_: false,
            partial: false,
            check_limit: None,
            kernel_replacement: None,
            all: crate::env::Block::Alone,
        };
        self.push_aux_decl(decl, None, None);
        let levels: Vec<crate::level::Level> = lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let f = self.m.st().cnst(name, &levels);
        let given: Vec<u32> = xs.iter().copied().filter(|&x| self.m.fdecl(x).visible_value().is_none()).collect();
        let args: Vec<Expr> = given.iter().map(|&x| self.m.st().fvar(x)).collect();
        let value = self.m.st().apps(f, &args);
        self.m.set_assignment(g, value);
        if let Some(s) = &mut self.sub_proofs {
            s.parts.push(Part { name, outcome, range, has_let, seconds: started.elapsed().as_secs_f64() });
        }
        Ok(())
    }
}
