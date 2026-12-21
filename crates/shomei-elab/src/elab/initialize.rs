//! `initialize` and `builtin_initialize` (Lean's `elabInitialize`, `Lean.Elab.Declaration`): a module initializer is
//! declared as Lean's quotation expands the command, `initFn` a hygienic name of its own,
//!
//! - `initialize id : T ← seq`: `@[no_expose] private def initFn : IO T := with_decl_name% id do seq` and
//!   `@[init initFn, attrs…] opaque id : T`, the modifiers as given (`builtin_init` for `builtin_initialize`);
//! - `initialize seq`: `@[no_expose, attrs…, init] private def initFn : IO Unit := do seq`.
//!
//! The initializer runs when an importer loads the module (`lean_meta::begin_module`), never in the module itself.
use super::Elab;
use crate::core::Core;
use crate::meta::{R, err};
use crate::name::Name;
use crate::syntax::{Node, Pre, Syntax};

impl<C: Core> Elab<C> {
    pub(super) fn elab_initialize(&mut self, c: &Syntax) -> R<()> {
        let (mods, kw, head, seq) = (c.arg(0), c.arg(1), c.arg(2), c.arg(3));
        let attr = if kw.has_atom("builtin_initialize") { "builtin_init" } else { "init" };
        // `declModifiers`: docComment, attributes, visibility, protected, meta | noncomputable, unsafe,
        // partial | nonrec.
        if mods.arg(3).nargs() > 0 || mods.arg(4).has_atom("noncomputable") || mods.arg(6).nargs() > 0 {
            return err("invalid initialization command, unexpected modifiers");
        }
        let meta = mods.arg(4);
        let unsafe_ = mods.arg(5);
        let init_fn = self.hygienic("initFn")?;
        let reference = c.synth_info();
        let fn_id = Syntax::with_info(Node::Ident(init_fn, Vec::new()), reference);
        let user_attrs: Vec<Syntax> = attr_instances(&mods.arg(1));
        if head.nargs() > 0 {
            // `id : T ←`: ident, typeSpec, `←`.
            let id = head.arg(0);
            let ty = head.arg(1).arg(1);
            let id_name = id.ident_name().unwrap_or(Name::ANON);
            let full = self.m.st().names.append(self.scope.ns, id_name);
            let full = if self.decl_private(&mods) { self.mk_private_name(full) } else { full };
            let block = self.do_block(&seq);
            let body = self.syn("Lean.Parser.Term.withDeclName", vec![Syntax::atom("with_decl_name%"), Syntax::node(Name::ANON, vec![]), Syntax::ident(full), block]);
            let no_expose = self.attr_simple("no_expose", None);
            let def_mods = self.modifiers(Syntax::node(Name::ANON, vec![]), vec![no_expose], true, &meta, &unsafe_);
            let io = self.io(ty.clone());
            let def = self.definition(&fn_id, io, body);
            let init_def = self.declaration(def_mods, def);
            let init_def = Syntax(init_def.0, reference);
            let mut attrs = vec![self.attr_simple(attr, Some(&fn_id))];
            attrs.extend(user_attrs);
            let attrs = self.attributes(attrs);
            let opaque_mods = self.syn("Lean.Parser.Command.declModifiers", vec![mods.arg(0), attrs, mods.arg(2), Syntax::node(Name::ANON, vec![]), meta.clone(), Syntax::node(Name::ANON, vec![]), Syntax::node(Name::ANON, vec![])]);
            let did = self.decl_id(&id);
            let spec = self.type_spec(ty);
            let sig = self.syn("Lean.Parser.Command.declSig", vec![Syntax::node(Name::ANON, vec![]), spec]);
            let opaque = self.syn("Lean.Parser.Command.opaque", vec![Syntax::atom("opaque"), did, sig, Syntax::node(Name::ANON, vec![])]);
            let opaque_decl = self.declaration(opaque_mods, opaque);
            let opaque_decl = Syntax(opaque_decl.0, reference);
            let name = self.file_decl_name(&opaque_decl)?;
            self.add_builtin_declaration_ranges(name, &opaque_decl);
            // `elabCommand` on the sequence of the two.
            self.take_macro_scopes(1);
            self.elab_nested_command(&init_def.to_stx())?;
            self.elab_nested_command(&opaque_decl.to_stx())
        } else {
            let mut attrs = vec![self.attr_simple("no_expose", None)];
            attrs.extend(user_attrs);
            attrs.push(self.attr_simple(attr, None));
            let unit = self.quoted_const("Unit");
            let def_mods = self.modifiers(mods.arg(0), attrs, true, &meta, &unsafe_);
            let io = self.io(unit);
            let block = self.do_block(&seq);
            let def = self.definition(&fn_id, io, block);
            let init_def = self.declaration(def_mods, def);
            let init_def = Syntax(init_def.0, reference);
            self.elab_nested_command(&init_def.to_stx())
        }
    }

    /// The `@[init f]` and `@[builtin_init f]` attributes (Lean's `registerInitAttr`): `decl` runs `f`, or itself
    /// when no `f` is given, when the module is imported. Lean's handler adds the entry to the attribute's extension,
    /// which the module exports (`[init]` in its `.ir`); the module's own build does not run its initializers.
    pub(super) fn apply_init_attr(&mut self, decl: Name, inst: &Syntax, name: &str) -> R<()> {
        self.lean_attribute(decl, inst, name)
    }

    /// `with_decl_name% id e` (Lean's `elabWithDeclName`): `e` elaborated as part of the declaration `id`, its
    /// auxiliary declarations named after it; `with_decl_name% ?id e` takes `id` in the current namespace.
    pub(super) fn elab_with_decl_name(&mut self, stx: &Syntax, expected: Option<crate::expr::Expr>) -> R<crate::expr::Expr> {
        let id = stx.arg(2).ident_name().unwrap_or(Name::ANON);
        let id = if stx.arg(1).nargs() == 0 { id } else { self.m.st().names.append(self.scope.ns, id) };
        let saved = std::mem::replace(&mut self.decl_name, id);
        let r = self.with_aux_name_base(id, |e| e.elab(&stx.arg(3), expected));
        self.decl_name = saved;
        r
    }

    /// `decl_name%` (Lean's `elabDeclName`): the declaration being elaborated as a term, `quote declName`
    /// elaborated: a name of strings only is the quoted name `` `n `` (its `toExpr`: `Name.mkStrₖ` of up to eight
    /// strings, else the `Name.str` chain), any other the `Name.mkStr`/`Name.mkNum` applications `quote` writes.
    /// Lean's `elabPanic` (`panic! msg`): `panicWithPosWithDecl "M" "D" line col msg` (`panicWithPos` outside a
    /// declaration), at the position of its syntax in the command's source (`getRefPosition`: the line from 1, the
    /// column in characters).
    pub(super) fn elab_panic(&mut self, stx: &crate::syntax::Syntax, expected: Option<crate::expr::Expr>) -> R<crate::expr::Expr> {
        let pos = stx.head_pos().unwrap_or(0) as usize;
        let (line, col) = match &self.parser_view {
            Some(v) => {
                let before = &v.src[..pos.min(v.src.len())];
                let line = before.matches('\n').count() + 1;
                let col = before.rsplit('\n').next().map_or(0, |l| l.chars().count());
                (line, col)
            }
            None => (1, 0),
        };
        let module = self.m.st_ref().names.display(self.module).to_string();
        let arg = stx.arg(1);
        let (line, col) = (self.ds_num(line as u64), self.ds_num(col as u64));
        let m = self.ds_str(&module);
        let new = if self.decl_name.is_anon() {
            let f = self.m.n("panicWithPos");
            let f = self.ds_root(f)?;
            self.ds_app(f, vec![m, line, col, arg])
        } else {
            let d = self.m.st_ref().names.display(self.decl_name).to_string();
            let d = self.ds_str(&d);
            let f = self.m.n("panicWithPosWithDecl");
            let f = self.ds_root(f)?;
            self.ds_app(f, vec![m, d, line, col, arg])
        };
        self.elab(&new, expected)
    }

    pub(super) fn elab_decl_name(&mut self) -> R<crate::expr::Expr> {
        let n = self.decl_name;
        if n.is_anon() {
            return err("invalid `decl_name%` macro, the declaration name is not available");
        }
        let parts = self.m.st_ref().names.parts(n);
        let strings: Option<Vec<String>> = parts
            .iter()
            .map(|p| match p {
                crate::name::Part::Str(s) => Some(self.m.st_ref().names.sym_str(*s).to_string()),
                _ => None,
            })
            .collect();
        // `getEscapedNameParts?`: string components, none containing `»`.
        match strings {
            Some(ss) if !ss.iter().any(|s| s.contains('»')) => {
                if ss.len() <= 8 {
                    let args: Vec<crate::expr::Expr> = ss.iter().map(|s| self.name_part_lit(s)).collect();
                    let f = format!("Lean.Name.mkStr{}", ss.len());
                    Ok(self.mk_const_app(&f, &[], &args))
                } else {
                    let mut e = self.mk_const_app("Lean.Name.anonymous", &[], &[]);
                    for s in &ss {
                        let l = self.name_part_lit(s);
                        e = self.mk_const_app("Lean.Name.str", &[], &[e, l]);
                    }
                    Ok(e)
                }
            }
            _ => {
                let mut e = self.mk_const_app("Lean.Name.anonymous", &[], &[]);
                for p in parts {
                    e = match p {
                        crate::name::Part::Str(s) => {
                            let s = self.m.st_ref().names.sym_str(s).to_string();
                            let l = self.name_part_lit(&s);
                            self.mk_const_app("Lean.Name.mkStr", &[], &[e, l])
                        }
                        crate::name::Part::Num(k) => {
                            let l = self.mk_nat_lit(k);
                            self.mk_const_app("Lean.Name.mkNum", &[], &[e, l])
                        }
                    };
                }
                Ok(e)
            }
        }
    }

    fn name_part_lit(&mut self, s: &str) -> crate::expr::Expr {
        let i = self.m.st().ex.strs.intern(s.into());
        self.m.st().mk(crate::expr::E::Str(i))
    }

    /// `base` with a fresh macro scope of the module (`base._@.M._hyg.k`), as a quotation gives an identifier of its
    /// own.
    /// Enter the top-level command `stx` of the module's source `text` (Lean's `elabCommandTopLevel`): its quotation
    /// context from the hash of its source between its first and last token, without surrounding whitespace, the
    /// index past those the module has used, its macro scopes starting afresh.
    pub fn enter_top_level_command(&mut self, stx: &crate::parse::stx::Stx, text: &str) {
        // Each command elaborates in a fresh engine state, as each of Lean's runs in a fresh `Meta` state: a
        // declaration's terms and metavariables are not carried into the commands after it, whose runs of Lean code
        // would otherwise take them in.
        self.reset();
        self.top_level_commands += 1;
        self.end_of_input = false;
        self.m.begin_heartbeats();
        self.begin_command_records();
        // The command's term elaboration starts with no postponed problems (`runTermElabM`'s fresh `Term.State`): a
        // failed command's are dropped with it.
        self.pending = super::Pending::new();
        self.level_errors.clear();
        self.mvar_errors = Default::default();
        // Messages and info trees are per command.
        self.info = super::info_tree::State { enabled: self.info.enabled, ..Default::default() };
        let span = source_span(stx);
        // The end of input begins where the file's text ends.
        self.command_pos = span.map_or(text.len() as u32, |(a, _)| a);
        self.start_output(self.command_pos);
        let hint = span.and_then(|(a, b)| text.get(a as usize..b as usize))
            .map(|src| crate::lean_rt::name::string_hash(src.trim_matches([' ', '\t', '\r', '\n']).as_bytes()));
        self.enter_command_quot_context(hint);
    }

    /// The end of a top-level command (`elabCommandTopLevel`): clear per-command synchronous kernel refusals.
    /// Command-level `auxDeclNGen` forks from async linters are recorded by `lean_meta_frontend_linters_with_trees`
    /// running under `with_command_aux_names`, matching stock `elabCommandTopLevel` (including skipping `#guard_msgs`).
    pub fn leave_top_level_command(&mut self) {
        self.clear_sync_kernel_refusals();
        self.decl_kernel.clear();
        self.decl_kernel_seq = 0;
        self.sorry_marker_decls.clear();
        self.task_had_err_or_sorry = false;
    }

    /// The hygienic name `base` a quotation of the command's elaborator makes, under the command's scope:
    /// `base._@.<module>.<idx>._hygCtx._hyg.<scope>`.
    fn hygienic(&mut self, base: &str) -> R<Name> {
        let b = self.m.n(base);
        Ok(self.add_scope(b, self.command_scope))
    }

    fn syn(&mut self, kind: &str, args: Vec<Syntax>) -> Syntax {
        let k = self.m.n(kind);
        Syntax::node(k, args)
    }

    /// The identifier of the constant `n` as the command's quotation writes it: `n` with the command's macro scope,
    /// preresolved to `n`.
    fn quoted_const(&mut self, n: &str) -> Syntax {
        let c = self.m.n(n);
        let scoped = self.add_scope(c, self.command_scope);
        Syntax::of_node(Node::Ident(scoped, vec![Pre::Decl(c, Vec::new())]))
    }

    fn io(&mut self, ty: Syntax) -> Syntax {
        let io = self.quoted_const("IO");
        self.syn("Lean.Parser.Term.app", vec![io, Syntax::node(Name::ANON, vec![ty])])
    }

    fn do_block(&mut self, seq: &Syntax) -> Syntax {
        self.syn("Lean.Parser.Term.do", vec![Syntax::atom("do"), seq.clone()])
    }

    fn type_spec(&mut self, ty: Syntax) -> Syntax {
        self.syn("Lean.Parser.Term.typeSpec", vec![Syntax::atom(":"), ty])
    }

    fn decl_id(&mut self, id: &Syntax) -> Syntax {
        self.syn("Lean.Parser.Command.declId", vec![id.clone(), Syntax::node(Name::ANON, vec![])])
    }

    /// `def id : ty := body`.
    fn definition(&mut self, id: &Syntax, ty: Syntax, body: Syntax) -> Syntax {
        let spec = self.type_spec(ty);
        let sig = self.syn("Lean.Parser.Command.optDeclSig", vec![Syntax::node(Name::ANON, vec![]), Syntax::node(Name::ANON, vec![spec])]);
        let suffix = self.syn("Lean.Parser.Termination.suffix", vec![Syntax::node(Name::ANON, vec![]), Syntax::node(Name::ANON, vec![])]);
        let val = self.syn("Lean.Parser.Command.declValSimple", vec![Syntax::atom(":="), body, suffix, Syntax::node(Name::ANON, vec![])]);
        let did = self.decl_id(id);
        self.syn("Lean.Parser.Command.definition", vec![Syntax::atom("def"), did, sig, val, Syntax::node(Name::ANON, vec![])])
    }

    fn declaration(&mut self, mods: Syntax, d: Syntax) -> Syntax {
        self.syn("Lean.Parser.Command.declaration", vec![mods, d])
    }

    /// `doc @[attrs] private? meta? unsafe?` (private when `private_`).
    fn modifiers(&mut self, doc: Syntax, attrs: Vec<Syntax>, private_: bool, meta: &Syntax, unsafe_: &Syntax) -> Syntax {
        let attrs = self.attributes(attrs);
        let vis = if private_ {
            let p = self.syn("Lean.Parser.Command.private", vec![Syntax::atom("private")]);
            Syntax::node(Name::ANON, vec![p])
        } else {
            Syntax::node(Name::ANON, vec![])
        };
        self.syn("Lean.Parser.Command.declModifiers", vec![doc, attrs, vis, Syntax::node(Name::ANON, vec![]), meta.clone(), unsafe_.clone(), Syntax::node(Name::ANON, vec![])])
    }

    /// `@[a₁, a₂, …]`, or nothing for no attributes.
    pub(super) fn attributes(&mut self, insts: Vec<Syntax>) -> Syntax {
        if insts.is_empty() {
            return Syntax::node(Name::ANON, vec![]);
        }
        let mut xs = Vec::new();
        for (i, a) in insts.into_iter().enumerate() {
            if i > 0 {
                xs.push(Syntax::atom(","));
            }
            xs.push(a);
        }
        let a = self.syn("Lean.Parser.Term.attributes", vec![Syntax::atom("@["), Syntax::node(Name::ANON, xs), Syntax::atom("]")]);
        Syntax::node(Name::ANON, vec![a])
    }

    /// `name arg?` as an `attrInstance` of `Attr.simple`.
    fn attr_simple(&mut self, name: &str, arg: Option<&Syntax>) -> Syntax {
        let kind = self.syn("Lean.Parser.Term.attrKind", vec![Syntax::node(Name::ANON, vec![])]);
        let n = self.m.n(name);
        let arg = Syntax::node(Name::ANON, arg.into_iter().cloned().collect());
        let simple = self.syn("Lean.Parser.Attr.simple", vec![Syntax::ident(n), arg]);
        self.syn("Lean.Parser.Term.attrInstance", vec![kind, simple])
    }
}

/// The `attrInstance`s of an optional `attributes` node (`@[a, b]`), separators dropped.
fn attr_instances(attrs: &Syntax) -> Vec<Syntax> {
    if attrs.nargs() == 0 {
        return Vec::new();
    }
    attrs.arg(0).arg(1).args().iter().filter(|a| a.atom_val().is_none()).cloned().collect()
}

/// The source span of `stx` from its first token's start to its last token's end (`getSubstring?` without leading
/// and trailing whitespace), when both come from the source.
fn source_span(stx: &crate::parse::stx::Stx) -> Option<(u32, u32)> {
    use crate::parse::stx::{Info, Stx};
    fn info(s: &Stx) -> Option<Info> {
        match s {
            Stx::Atom(i, _) | Stx::Ident(i, ..) if *i != Info::None => Some(*i),
            _ => None,
        }
    }
    fn first(s: &Stx) -> Option<Info> {
        match s {
            Stx::Node(_, _, args) => args.iter().find_map(first),
            s => info(s),
        }
    }
    fn last(s: &Stx) -> Option<Info> {
        match s {
            Stx::Node(_, _, args) => args.iter().rev().find_map(last),
            s => info(s),
        }
    }
    match (first(stx)?, last(stx)?) {
        (Info::Orig { pos, .. }, Info::Orig { end, .. }) => Some((pos, end)),
        _ => None,
    }
}
