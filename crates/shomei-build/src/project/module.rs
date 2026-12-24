//! One module of a project check, step by step: what it is made from ([`Plan::source`]), what Shomei makes of it
//! ([`Plan::elaborate`]), the kernel on each of its declarations ([`Plan::judge`]), and what the modules after it
//! and the next run see of it ([`Plan::record`]).
use super::*;

/// A module that is processed, with the constants the host lists for it.
pub(super) struct ProjectModule<'l> {
    pub module: &'l shomei_host::read::ModuleDecls,
    pub display: String,
    pub is_dependency: bool,
    pub entries: Vec<Entry>,
    pub lists: FxHashSet<NameId>,
    /// The declarations that are the module's units (indices into the stream), in the host's order.
    pub planned: Vec<usize>,
}

/// What a project check is of, the same for each of its modules.
pub(super) struct Plan<'a> {
    pub host: &'a Host,
    pub workspace: &'a Workspace,
    pub options: &'a ProjectOptions,
    pub pack_info: &'a PackInfo,
    pub env: &'a Arc<Env>,
    /// Whether the modules go through the stages below the module's.
    pub staged: bool,
    /// The modules in import order.
    pub stages: &'a [ProjectModule<'a>],
    /// The sources of the modules, by name.
    pub modules: &'a BTreeMap<String, PathBuf>,
    /// The declarations in the order the host wrote them, each with the block it is written in.
    pub stream: &'a [(u32, Decl)],
    /// The constants each declaration of the stream mentions.
    pub mentions: &'a [Vec<NameId>],
    /// The module (an index into `stages`) each constant is a unit of.
    pub home_of: &'a FxHashMap<NameId, usize>,
    /// The declarations that are units of a module after the one they are written in: the stage each is written
    /// in, the stage it is a unit of, its index.
    pub late: &'a [(usize, usize, usize)],
    /// What the host shows of the modules of the module system.
    pub exported: &'a AuxInfo,
    pub allowed: &'a FxHashSet<&'a str>,
    /// Where what is found of each module is kept.
    pub artifacts: &'a Path,
    pub host_time: &'a FxHashMap<String, Duration>,
}

/// What a module is made from.
pub(super) struct Source {
    /// Its text (None: it cannot be read, and the module is the host's).
    pub text: Option<String>,
    /// The Lean options it is built with.
    pub lean: Vec<(String, String)>,
    /// What the host registered about its declarations.
    pub records_bytes: Vec<u8>,
}

/// What Shomei made of a module before the kernel is asked, or an earlier run found of it.
pub(super) struct Elaborated {
    key: String,
    known: Option<Artifact>,
    /// What the module gives its importers to read with.
    reader_interface: Option<Vec<u8>>,
    theorems: Vec<crate::statements::TheoremRecord>,
}

/// What the kernel made of a module's declarations.
pub(super) struct Judged {
    decls: Vec<DeclRecord>,
    /// The ones that join the environment.
    accepted: Vec<Decl>,
    aux_entries: Vec<Entry>,
    /// What is kept for the next run.
    written: Vec<Found>,
}

/// What was found of a declaration, to be kept: its name, origin, verdict, the kernel's time, the elaborator's, why
/// the origin is not Shomei.
pub(super) type Found = (String, Origin, Verdict, Duration, Duration, Option<String>);

/// What a project check has found so far.
#[derive(Default)]
pub(super) struct Progress {
    pub checker: Option<Checker>,
    /// The constants of declarations in error.
    pub failed: FxHashSet<NameId>,
    /// The axioms behind the constants declared so far.
    pub own_axioms: FxHashMap<NameId, Vec<NameId>>,
    /// What each module processed so far shows the modules after it, as a hash.
    pub interface_of: FxHashMap<NameId, String>,
    /// The names a module holds whose unit is in a module after it: held once that module is there.
    pub holders_waiting: FxHashMap<usize, Vec<(usize, NameId)>>,
    /// The index in the environment of each module processed so far, and how it shows its constants.
    pub module_indices: Vec<u32>,
    pub shown_kinds: Vec<Option<FxHashMap<NameId, ConstKind>>>,
    /// What Shomei made of the statements of the theorems so far, by name.  (A declaration is a unit of the
    /// module its theorem is written in, or of a later one: see [`check_on_this_thread`].)
    pub statements: FxHashMap<String, crate::statements::TheoremRecord>,
    pub records: Vec<ModuleRecord>,
    pub discrepancies: Vec<String>,
    /// The theorems as Shomei proved them that the kernel turned down.
    pub rejected: Vec<Decl>,
}

impl Plan<'_> {
    /// What the module at `position` is made from.
    pub fn source(&self, position: usize, prepared: Option<&crate::statements::Prepared>) -> Source {
        let Plan { workspace, options, modules, .. } = *self;
        let stage = &self.stages[position];
        let text = match options.overlay.as_ref().and_then(|overlay| overlay.get(&stage.display)) {
            Some(text) => Some(text.clone()),
            None => modules.get(&stage.display).and_then(|path| std::fs::read_to_string(path).ok()),
        };
        let lean = if stage.is_dependency { Vec::new() } else { crate::statements::lean_options(workspace, &stage.display) };

        // What the host registered about the module's declarations, for elaborating it and the modules after it.
        let records_bytes = match prepared {
            Some(prepared) => prepared.module(&stage.display).map(|m| prepared.records_bytes(&prepared.modules[m])).unwrap_or_default(),
            None => Vec::new(),
        };
        Source { text, lean, records_bytes }
    }

    /// What the modules that the module at `position` imports show of themselves.
    fn upstream(&self, position: usize, progress: &Progress) -> Vec<(String, String)> {
        let of = |module: &NameId| progress.interface_of.get(module).cloned().unwrap_or_else(|| "pack".into());
        let imports = &self.stages[position].module.info.imports;
        imports.iter().map(|i| (self.env.store.names.display(i.module), of(&i.module))).collect()
    }

    /// What Shomei makes of the module at `position` itself, unless an earlier run did.
    pub fn elaborate(&self, position: usize, source: &Source, prepared: Option<&mut crate::statements::Prepared>, progress: &Progress) -> Result<Elaborated> {
        let Plan { host, options, pack_info, staged, stream, late, artifacts, .. } = *self;
        let (stage, store) = (&self.stages[position], &self.env.store);
        let Source { text, lean, records_bytes } = source;
        let text = text.as_deref();
        // The same source and the same declarations of the host over the same interfaces were processed before:
        // what was found then stands.  (The declarations are in the key whole, proofs too: a verdict of the
        // kernel is about a term, and is not taken for another.)
        let key = {
            let upstream = self.upstream(position, progress);
            let mut hasher = Sha256::new();
            let mut writer = shomei_store::ndjson::Writer::new(store);
            let mut bytes = Vec::new();
            for &index in &stage.planned {
                bytes.clear();
                writer.decl(&stream[index].1, &mut bytes);
                hasher.update(&bytes);
            }
            hasher.update(records_bytes);
            module_key(host, pack_info, options, staged, lean, text, &hex(hasher.finalize()), &upstream)
        };
        let known = match options.reuse_modules {
            true => Artifact::read(artifacts, &stage.display, &key),
            false => None,
        };
        let known = known.filter(|a| stage.planned.iter().all(|&i| a.decls.contains_key(&store.names.display(stream[i].1.main_name()))));

        // What Shomei makes of the module itself: the statements of its theorems.
        let mut reader_interface: Option<Vec<u8>> = None;
        let mut theorems = Vec::new();
        if let (Some(prepared), Some(text)) = (prepared, text)
            && let Some(m) = prepared.module(&stage.display)
        {
            let parsed = prepared.session.read(&stage.display, text);
            let mut interface = parsed.interface.clone();
            match &known {
                Some(artifact) => {
                    // The macros as the elaborator finished them then.
                    if let Some(bytes) = &artifact.reader_interface {
                        let then = shomei_elab::front::Interface::from_bytes(&prepared.names, bytes).map_err(HostError)?;
                        interface.macros = then.macros;
                    }
                }
                None => {
                    let host_module = &prepared.modules[m];
                    let judge = !stage.is_dependency;
                    // The declarations written in the modules before this one that are units of this module or
                    // of one after it: not in the environment yet.
                    let ahead: Vec<crate::statements::Ahead> = late
                        .iter()
                        .filter(|&&(written, home, _)| written < position && home >= position)
                        .map(|&(written, _, index)| crate::statements::Ahead { module: progress.module_indices[written], shown: progress.shown_kinds[written].as_ref(), decl: &stream[index].1 })
                        .collect();
                    let before = match options.optimistic && judge {
                        true => Some(crate::statements::elaborate_with_holes(prepared, host_module, text, &parsed, lean)?),
                        false => None,
                    };
                    let work = crate::statements::ModuleWork {
                        env: &prepared.env,
                        info: &prepared.info,
                        module: host_module,
                        text,
                        parsed: &parsed,
                        records_bytes,
                        options: lean,
                        judge,
                        marked: None,
                        native: false,
                        holes: false,
                        optimistic: before.as_deref(),
                        proofs: options.proofs,
                        ahead: &ahead,
                        parts: None,
                    };
                    let mut report = crate::statements::StatementReport::default();
                    let finished = crate::parts::elaborate_module_in_parts(&work, &mut prepared.names, &mut report, options.parts)?.macros;
                    for (_, def) in &mut interface.macros {
                        if let Some(done) = finished.get(&def.decl) {
                            *def = done.clone();
                        }
                    }
                    theorems = report.theorems;
                }
            }
            reader_interface = Some(interface.to_bytes(&prepared.names, false));
            prepared.session.add_module(&stage.display, &interface);
        }
        Ok(Elaborated { key, known, reader_interface, theorems })
    }

    /// Where a declaration comes from, what elaborating it took, and why it is not Shomei's: Shomei made the
    /// statement of a theorem and the host its proof, or the host made all of it.  `then`: what an earlier run found.
    fn origin_of(
        &self,
        stage: &ProjectModule,
        has_text: bool,
        name: &str,
        decl: &Decl,
        then: Option<&Known>,
        statement: Option<&crate::statements::TheoremRecord>,
        everything: &View,
        proof_auxiliaries: &FxHashMap<NameId, &Decl>,
        asked: Asked,
    ) -> (Origin, Duration, Option<String>, Option<ProofCost>) {
        let store = &self.env.store;
        let Asked { checker, discrepancies, rejected } = asked;
        match (then, self.staged, stage.is_dependency || !has_text) {
            (Some(then), ..) => (then.origin, then.elab_time, then.reason.clone(), None),
            (None, false, _) | (None, true, true) => (Origin::ModuleFallback, Duration::ZERO, None, None),
            (None, true, false) => match statement.map(|s| (&s.verdict, s.seconds)) {
                Some((crate::statements::Verdict::Agrees, seconds)) => {
                    // The proof Shomei made, when it made one: the theorem is its own when the kernel accepts
                    // it as Shomei proved it.  What the proof needs besides (auxiliary declarations) must be
                    // what the host made under the same names: the environment is the host's.
                    let statement = statement.expect("a statement that agrees");
                    let time = Duration::from_secs_f64(seconds + statement.proof_seconds);
                    match &statement.proof {
                        crate::statements::Proof::NotTried => (Origin::ProofFallback, time, None, None),
                        crate::statements::Proof::Unsupported(why) => (Origin::ProofFallback, time, Some(format!("unsupported: {}", crate::statements::first_line(why))), None),
                        crate::statements::Proof::Failed(why) => (Origin::ProofFallback, time, Some(format!("failed: {}", crate::statements::first_line(why))), None),
                        crate::statements::Proof::Own { theorem, apart } => match checker {
                            None => (Origin::ProofFallback, time, Some("the kernel is not asked".to_string()), None),
                            Some(checker) => {
                                // What the proof made for itself goes to the kernel under names of its own,
                                // and stays there beside the host's; the theorem is only asked about (the
                                // host's is what the environment gets).
                                let mut refused = None;
                                // What the proof mentions of the libraries is loaded first: the first proof of a
                                // session to mention it would pay for all the later ones, the host's among them.
                                let load_at = Instant::now();
                                for decl in apart.iter().chain([theorem]) {
                                    checker.load(everything, decl);
                                }
                                let loading = load_at.elapsed();
                                let asked_at = Instant::now();
                                for extra in apart {
                                    // What the host made the same is the host's: an axiom here is one of
                                    // Shomei's own, which nothing stands behind.
                                    if let Decl::Axiom { .. } = extra {
                                        refused = Some(format!("the proof Shomei made needs an axiom of its own, {}", store.names.display(extra.main_name())));
                                        break;
                                    }
                                    match checker.check(everything, extra) {
                                        Outcome::Accepted => {}
                                        Outcome::Undecided(message) => refused = Some(format!("the kernel has no verdict on what the proof Shomei made needs: {}", crate::statements::first_line(&message))),
                                        Outcome::Rejected(message) => {
                                            discrepancies.push(format!("{}: {name}: the kernel rejects {}, which the proof Shomei made needs: {}", stage.display, store.names.display(extra.main_name()), crate::statements::first_line(&message)));
                                            refused = Some("the kernel rejects what the proof Shomei made needs".to_string());
                                        }
                                        Outcome::Refused(Refusal::NotVisible(constant)) => {
                                            refused = Some(format!("what the proof Shomei made needs mentions `{}`, which is not in the environment", store.names.display(constant)));
                                        }
                                    }
                                    if refused.is_some() {
                                        break;
                                    }
                                }
                                match refused {
                                    Some(why) => (Origin::ProofFallback, time, Some(why), None),
                                    None => match checker.check_dry(everything, theorem) {
                                        Outcome::Accepted => {
                                            let kernel = asked_at.elapsed();
                                            let auxiliary = |name: NameId| proof_auxiliaries.get(&name).copied();
                                            let size = crate::kernel::term_size(self.env, apart.iter().chain([theorem]), auxiliary);
                                            let host_size = crate::kernel::term_size(self.env, [decl], auxiliary);
                                            let cost = ProofCost { making: Duration::from_secs_f64(statement.proof_seconds), loading, kernel, size, host_size };
                                            (Origin::Own, time, None, Some(cost))
                                        }
                                        Outcome::Undecided(message) => (Origin::ProofFallback, time, Some(format!("the kernel has no verdict on the proof Shomei made: {}", crate::statements::first_line(&message))), None),
                                        Outcome::Rejected(message) => {
                                            rejected.push(theorem.clone());
                                            discrepancies.push(format!("{}: {name}: the kernel rejects the proof Shomei made: {}", stage.display, crate::statements::first_line(&message)));
                                            (Origin::ProofFallback, time, Some("the kernel rejects the proof Shomei made".to_string()), None)
                                        }
                                        Outcome::Refused(Refusal::NotVisible(constant)) => {
                                            (Origin::ProofFallback, time, Some(format!("the proof Shomei made mentions `{}`, which is not in the environment", store.names.display(constant))), None)
                                        }
                                    },
                                }
                            }
                        },
                    }
                }
                Some((verdict, seconds)) => {
                    let reason = match verdict {
                        crate::statements::Verdict::Unsupported(why) => format!("unsupported: {}", crate::statements::first_line(why)),
                        crate::statements::Verdict::Failed(why) => format!("failed: {}", crate::statements::first_line(why)),
                        crate::statements::Verdict::Differs(how) => {
                            discrepancies.push(format!("{}: {name}: the statement Shomei made is not the host's: {}", stage.display, crate::statements::first_line(how)));
                            "the statement Shomei made is not the host's".to_string()
                        }
                        crate::statements::Verdict::NotInHost | crate::statements::Verdict::Agrees => String::new(),
                    };
                    (Origin::DeclFallback, Duration::from_secs_f64(seconds), Some(reason), None)
                }
                None => (Origin::DeclFallback, Duration::ZERO, None, None),
            },
        }
    }

    /// The kernel on each declaration that is a unit of the module at `position`, in the host's order.
    pub fn judge(&self, position: usize, source: &Source, elaborated: &mut Elaborated, progress: &mut Progress) -> Judged {
        let Plan { options, env, stream, mentions, allowed, .. } = *self;
        let (stage, store) = (&self.stages[position], &env.store);
        progress.statements.extend(std::mem::take(&mut elaborated.theorems).into_iter().map(|t| (t.name.clone(), t)));
        let known = &elaborated.known;
        let everything = View::everything(env.module_count());
        let mut decl_records = Vec::with_capacity(stage.planned.len());
        let mut accepted: Vec<Decl> = Vec::new();
        let mut aux_entries = stage.entries.clone();
        let mut written: Vec<Found> = Vec::new();
        // The declarations of the module the host's proofs made for themselves.
        let proof_auxiliaries: FxHashMap<NameId, &Decl> = stage
            .planned
            .iter()
            .map(|&index| &stream[index].1)
            .filter(|d| {
                let name = store.names.display(d.main_name());
                ["._proof_", "._simp_", ".match_"].iter().any(|part| name.contains(part))
            })
            .map(|d| (d.main_name(), d))
            .collect();
        for &index in &stage.planned {
            let decl = &stream[index].1;
            let names = &mentions[index];
            let name = store.names.display(decl.main_name());
            let then = known.as_ref().and_then(|a| a.decls.get(&name));

            let statement = progress.statements.get(&name).filter(|_| matches!(decl, Decl::Thm { .. }));
            let asked = Asked { checker: progress.checker.as_mut(), discrepancies: &mut progress.discrepancies, rejected: &mut progress.rejected };
            let (origin, elab_time, reason, proof_cost) = self.origin_of(stage, source.text.is_some(), &name, decl, then, statement, &everything, &proof_auxiliaries, asked);

            let clock = Instant::now();
            // A declaration that builds on one in error is in error, and the
            // kernel is not asked: it never saw what is missing.
            let verdict = match (names.iter().find(|n| progress.failed.contains(n)), then) {
                (Some(&broken), _) => Verdict::Broken(broken),
                (None, Some(then)) => then.verdict.clone(),
                (None, None) => match progress.checker.as_mut().map(|checker| checker.check(&everything, decl)) {
                    None => Verdict::Unverified,
                    Some(Outcome::Accepted) => Verdict::Accepted,
                    Some(Outcome::Rejected(message)) => Verdict::Failed(format!("the kernel rejects the declaration: {message}")),
                    Some(Outcome::Undecided(message)) => Verdict::Undecided(message),
                    Some(Outcome::Refused(Refusal::NotVisible(constant))) => {
                        Verdict::Failed(format!("the declaration mentions {}, which is not in the environment", store.names.display(constant)))
                    }
                },
            };
            let kernel_time = then.map_or_else(|| clock.elapsed(), |then| then.kernel_time);
            let axioms = axioms_of(env, &everything, decl, names, &progress.own_axioms);
            let status = match &verdict {
                Verdict::Unverified => Status::Unverified,
                Verdict::Broken(broken) => Status::Failed(format!("depends on {}, which is in error", store.names.display(*broken))),
                Verdict::Failed(message) => Status::Failed(message.clone()),
                Verdict::Undecided(message) => Status::Undecided(message.clone()),
                // A module of the dependencies is held to what the pack's
                // are: the kernel's verdict.
                Verdict::Accepted if stage.is_dependency => Status::Checked,
                Verdict::Accepted => {
                    let is_sorry = |a: &NameId| store.names.display(*a) == "sorryAx";
                    let forbidden = axioms.iter().find(|a| {
                        let name = store.names.display(**a);
                        name != "sorryAx" && !allowed.contains(name.as_str()) && !(options.allow_compiler_trust && is_compiler_trust(&name))
                    });
                    if axioms.iter().any(is_sorry) {
                        Status::Incomplete
                    } else if let Some(axiom) = forbidden {
                        Status::Disallowed(format!("depends on the axiom {}, which is not allowed", store.names.display(*axiom)))
                    } else {
                        Status::Checked
                    }
                }
            };
            if matches!(status, Status::Failed(_) | Status::Undecided(_)) {
                progress.failed.extend(decl.consts().iter().map(|c| c.name));
            } else {
                for constant in decl.consts() {
                    progress.own_axioms.insert(constant.name, axioms.clone());
                }
                accepted.push(decl.clone());
                if !axioms.is_empty() {
                    for constant in decl.consts() {
                        aux_entries.push(Entry::Axioms { name: constant.name, axioms: axioms.clone() });
                    }
                }
            }
            let axiom_names: Vec<String> = axioms.iter().map(|&a| store.names.display(a)).collect();
            // A verdict that is another declaration's doing is found again each time.
            if !matches!(verdict, Verdict::Broken(_)) {
                written.push((name.clone(), origin, verdict, kernel_time, elab_time, reason.clone()));
            }
            decl_records.push(DeclRecord {
                name,
                kind: decl.kind(),
                origin,
                reason,
                status,
                compiler_trust: axiom_names.iter().any(|a| is_compiler_trust(a)),
                axioms: axiom_names,
                kernel_time,
                elab_time,
                proof_cost,
                parts: statement.map(|s| s.parts.clone()).unwrap_or_default(),
            });
        }
        Judged { decls: decl_records, accepted, aux_entries, written }
    }

    /// The module at `position` joins the environment, and what was found of it the report and what the next run finds.
    pub fn record(&self, position: usize, source: &Source, elaborated: Elaborated, judged: Judged, prepared: Option<&mut crate::statements::Prepared>, progress: &mut Progress) -> Result<()> {
        let Plan { options, env, home_of, artifacts, .. } = *self;
        let (stage, store) = (&self.stages[position], &env.store);
        let info = &stage.module.info;
        let records_bytes = &source.records_bytes;
        let Elaborated { key, known, reader_interface, .. } = elaborated;
        let Judged { decls: decl_records, accepted, aux_entries, written } = judged;
        // The module joins the environment with the declarations the
        // kernel did not turn down.
        let shown = info.is_module.then(|| entries_of(self.exported, info.name));
        let aux = module_aux(info.is_module, aux_entries, shown);
        let added = env.add_module(info.name, info.is_module, &info.imports, &accepted, &aux).map_err(HostError)?;
        match (&mut progress.checker, &known) {
            // What the kernel checked just now is in its session.
            (Some(checker), None) => checker.module_added(added),
            // What it checked in an earlier run is registered when something mentions it.
            (Some(checker), Some(_)) => checker.module_reused(),
            (None, _) => {}
        }
        // A module also holds the constants the host lists for it that are
        // units of another module: the ones Lean makes again wherever they
        // are referred to, and theorems that several modules declare.
        for &name in &stage.lists {
            match home_of.get(&name) {
                Some(&home) if home < position => env.add_holder(added, name, aux.exported.as_ref()),
                Some(&home) if home > position => progress.holders_waiting.entry(home).or_default().push((position, name)),
                _ => {}
            }
        }
        for (holder, name) in progress.holders_waiting.remove(&position).unwrap_or_default() {
            env.add_holder(progress.module_indices[holder], name, progress.shown_kinds[holder].as_ref());
        }
        if let Some(prepared) = prepared {
            shomei_elab::driver::add_module_records(&mut prepared.info, &mut prepared.names, records_bytes, added, &stage.display);
        }

        // What the modules after this one see of it, and what was found, for the next run.
        let interface = {
            let upstream = self.upstream(position, progress);
            let lists: BTreeSet<String> = stage.lists.iter().map(|&n| store.names.display(n)).collect();
            interface_hash(store, info.is_module, &upstream, &accepted, &lists, &stage.entries, records_bytes, reader_interface.as_deref())
        };
        progress.interface_of.insert(info.name, interface.clone());
        if known.is_none() && options.reuse_modules {
            Artifact::write(artifacts, &stage.display, &key, &interface, &written, reader_interface.as_deref())?;
        }
        progress.shown_kinds.push(aux.exported.clone());
        progress.module_indices.push(added);
        progress.records.push(ModuleRecord {
            name: stage.display.clone(),
            dependency: stage.is_dependency,
            uses_module_system: info.is_module,
            reused: known.is_some(),
            decls: decl_records,
            host_time: self.host_time.get(&stage.display).copied(),
        });
        Ok(())
    }
}

/// Who is asked about a proof Shomei made, and where what they say goes.
struct Asked<'a> {
    checker: Option<&'a mut Checker>,
    discrepancies: &'a mut Vec<String>,
    rejected: &'a mut Vec<Decl>,
}
