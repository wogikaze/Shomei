//! The syntax a deriving handler's commands are made of (`stx_tmpl` templates): terms, tactic blocks, binders and
//! the `def`, `instance` and `attribute` commands, as Lean's handlers build them with quotations.
use super::Elab;
use super::stx_tmpl::Bind::{Many, One};
use crate::core::Core;
use crate::meta::{R, err};
use crate::name::Name;
use crate::syntax::Syntax;

impl<C: Core> Elab<C> {
    /// An identifier of the constant `c` from the root namespace, `_root_.c`.
    pub(super) fn ds_root(&mut self, c: Name) -> R<Syntax> {
        let names = &mut self.m.st().names;
        if names.has_macro_scopes(c) {
            return err(format!("a deriving handler's command would name {}, which has macro scopes", names.display(c)));
        }
        let root = names.of("_root_");
        Ok(Syntax::ident(names.append(root, c)))
    }

    /// `mkCIdent c`: an identifier of the constant `c` preresolved to it, its name `c` with the reserved macro scope of
    /// `_internal` (`addMacroScope `_internal c reservedMacroScope`), which no local captures.
    pub(super) fn ds_cident(&mut self, c: Name) -> Syntax {
        let names = &mut self.m.st().names;
        // A name with macro scopes of its own keeps them (no local has them either).
        let n = if names.has_macro_scopes(c) {
            c
        } else {
            let at = names.str(c, "_@");
            let internal = names.str(at, "_internal");
            let hyg = names.str(internal, "_hyg");
            names.num(hyg, 0)
        };
        Syntax::of_node(crate::syntax::Node::Ident(n, vec![crate::syntax::Pre::Decl(c, Vec::new())]))
    }

    /// `()`.
    pub(super) fn ds_unit(&mut self) -> Syntax {
        self.stx(r#"(Lean.Parser.Term.tuple (Lean.Parser.Term.hygienicLParen "(" (hygieneInfo `[anonymous])) (null) ")")"#, &[])
    }

    /// The pattern `.c x…`, `c` with the quotation's macro scope.
    pub(super) fn ds_dot_app(&mut self, c: &str, args: Vec<Syntax>) -> Syntax {
        let c = self.ds_q(c, &[]);
        let d = self.stx(r#"(Lean.Parser.Term.dotIdent "." $c)"#, &[("c", One(c))]);
        self.ds_app(d, args)
    }

    /// An identifier of `n` as a handler's quotation writes it.
    pub(super) fn ds_id(&mut self, n: &str) -> Syntax {
        Syntax::ident(self.m.st().names.of(n))
    }

    /// A hygienic identifier, `mkIdent (← mkFreshUserName base)`.
    pub(super) fn ds_fresh(&mut self, base: &str) -> Syntax {
        Syntax::ident(self.macro_scoped(base))
    }

    /// An identifier a handler's quotation writes: `base` with the quotation's macro scope.
    pub(super) fn ds_quoted(&mut self, base: &str) -> Syntax {
        self.ds_q(base, &[])
    }

    /// An identifier as a handler's quotation writes it: `n` with the quotation's macro scope (`withFreshMacroScope`'s,
    /// the command's outside one), preresolved to the constants `resolved` the quotation resolved it to where Lean's
    /// handler is written.
    pub(super) fn ds_q(&mut self, n: &str, resolved: &[&str]) -> Syntax {
        let b = self.m.n(n);
        let k = self.deriving_quot_scope.unwrap_or(self.command_scope);
        let id = self.add_scope(b, k);
        let pre = resolved.iter().map(|r| crate::syntax::Pre::Decl(self.m.n(r), Vec::new())).collect();
        Syntax::of_node(crate::syntax::Node::Ident(id, pre))
    }

    /// `withFreshMacroScope f`: `f`'s quotations under a fresh macro scope.
    pub(super) fn with_fresh_quot_scope<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let k = self.fresh_macro_scope();
        let outer = self.deriving_quot_scope.replace(k);
        let r = f(self);
        self.deriving_quot_scope = outer;
        r
    }

    /// `@$f $args*`: an application node, also without arguments.
    pub(super) fn ds_explicit_app(&mut self, f: Syntax, args: Vec<Syntax>) -> Syntax {
        let f = self.ds_explicit(f);
        self.stx("(Lean.Parser.Term.app $f (null $args*))", &[("f", One(f)), ("args", Many(args))])
    }

    /// The identifier `x.f`: the field `f` of the variable `x`, with `x`'s macro scopes.
    pub(super) fn ds_field(&mut self, x: &Syntax, f: Name) -> Syntax {
        let n = x.ident_name().expect("an identifier");
        let names = &mut self.m.st().names;
        let base = names.erase_macro_scopes(n);
        let scopes = names.strip_prefix(base, n);
        let field = names.append(base, f);
        Syntax::ident(match scopes {
            Some(sc) => names.append(field, sc),
            None => field,
        })
    }

    pub(super) fn ds_app(&mut self, f: Syntax, args: Vec<Syntax>) -> Syntax {
        if args.is_empty() {
            return f;
        }
        self.stx("(Lean.Parser.Term.app $f (null $args*))", &[("f", One(f)), ("args", Many(args))])
    }

    /// `@t`.
    pub(super) fn ds_explicit(&mut self, t: Syntax) -> Syntax {
        self.stx(r#"(Lean.Parser.Term.explicit "@" $t)"#, &[("t", One(t))])
    }

    /// `(t)`.
    pub(super) fn ds_paren(&mut self, t: Syntax) -> Syntax {
        self.stx(r#"(Lean.Parser.Term.paren (Lean.Parser.Term.hygienicLParen "(" (hygieneInfo `[anonymous])) $t ")")"#, &[("t", One(t))])
    }

    pub(super) fn ds_hole(&mut self) -> Syntax {
        self.stx(r#"(Lean.Parser.Term.hole "_")"#, &[])
    }

    /// `.(t)`.
    pub(super) fn ds_inaccessible(&mut self, t: Syntax) -> Syntax {
        self.stx(r#"(Lean.Parser.Term.inaccessible ".(" $t ")")"#, &[("t", One(t))])
    }

    /// `c ..`.
    pub(super) fn ds_ellipsis_app(&mut self, c: Syntax) -> Syntax {
        self.stx(r#"(Lean.Parser.Term.app $c (null (Lean.Parser.Term.ellipsis "..")))"#, &[("c", One(c))])
    }

    /// The binary operator application `a op b` of the notation `kind`.
    pub(super) fn ds_binop(&mut self, kind: &str, op: &str, a: Syntax, b: Syntax) -> Syntax {
        let k = self.m.st().names.of(kind);
        Syntax::node(k, vec![a, Syntax::atom(op), b])
    }

    /// The string literal of `s`.
    pub(super) fn ds_str(&mut self, s: &str) -> Syntax {
        let mut lit = String::from("\"");
        for c in s.chars() {
            match c {
                '"' => lit.push_str("\\\""),
                '\\' => lit.push_str("\\\\"),
                '\n' => lit.push_str("\\n"),
                c => lit.push(c),
            }
        }
        lit.push('"');
        let k = self.m.st().names.of("str");
        Syntax::node(k, vec![Syntax::atom(&lit)])
    }

    pub(super) fn ds_num(&mut self, n: u64) -> Syntax {
        let k = self.m.st().names.of("num");
        Syntax::node(k, vec![Syntax::atom(&n.to_string())])
    }

    /// `if h : c then t else e`.
    pub(super) fn ds_dep_if(&mut self, h: Syntax, c: Syntax, t: Syntax, e: Syntax) -> Syntax {
        self.stx(
            r#"(termDepIfThenElse "if" (Lean.binderIdent $h) ":" $c "then" $t "else" $e)"#,
            &[("h", One(h)), ("c", One(c)), ("t", One(t)), ("e", One(e))],
        )
    }

    /// `if c then t else e`.
    pub(super) fn ds_if(&mut self, c: Syntax, t: Syntax, e: Syntax) -> Syntax {
        self.stx(r#"(termIfThenElse "if" $c "then" $t "else" $e)"#, &[("c", One(c)), ("t", One(t)), ("e", One(e))])
    }

    /// `fun xs => b`.
    pub(super) fn ds_fun(&mut self, xs: Vec<Syntax>, b: Syntax) -> Syntax {
        self.stx(r#"(Lean.Parser.Term.fun "fun" (Lean.Parser.Term.basicFun (null $xs*) (null) "=>" $b))"#, &[("xs", Many(xs)), ("b", One(b))])
    }

    /// `let x := v; b`.
    pub(super) fn ds_let(&mut self, x: Syntax, v: Syntax, b: Syntax) -> Syntax {
        self.stx(
            r#"(Lean.Parser.Term.let "let" (Lean.Parser.Term.letConfig (null)) (Lean.Parser.Term.letDecl (Lean.Parser.Term.letIdDecl (Lean.Parser.Term.letId $x) (null) (null) ":=" $v)) ";" $b)"#,
            &[("x", One(x)), ("v", One(v)), ("b", One(b))],
        )
    }

    /// `let x binders : t := v; b`.
    pub(super) fn ds_let_typed(&mut self, x: Syntax, binders: Vec<Syntax>, t: Syntax, v: Syntax, b: Syntax) -> Syntax {
        self.stx(
            r#"(Lean.Parser.Term.let "let" (Lean.Parser.Term.letConfig (null)) (Lean.Parser.Term.letDecl (Lean.Parser.Term.letIdDecl (Lean.Parser.Term.letId $x) (null $binders*) (null (Lean.Parser.Term.typeSpec ":" $t)) ":=" $v)) ";" $b)"#,
            &[("x", One(x)), ("binders", Many(binders)), ("t", One(t)), ("v", One(v)), ("b", One(b))],
        )
    }

    /// `mutual cmds end`.
    pub(super) fn ds_mutual(&mut self, cmds: Vec<Syntax>) -> Syntax {
        self.stx(r#"(Lean.Parser.Command.mutual "mutual" (null $cmds*) "end")"#, &[("cmds", Many(cmds))])
    }

    /// `have x : t := v; b`.
    pub(super) fn ds_have(&mut self, x: Syntax, t: Syntax, v: Syntax, b: Syntax) -> Syntax {
        self.stx(
            r#"(Lean.Parser.Term.have "have" (Lean.Parser.Term.letConfig (null)) (Lean.Parser.Term.letDecl (Lean.Parser.Term.letIdDecl (Lean.Parser.Term.letId $x) (null) (null (Lean.Parser.Term.typeSpec ":" $t)) ":=" $v)) ";" $b)"#,
            &[("x", One(x)), ("t", One(t)), ("v", One(v)), ("b", One(b))],
        )
    }

    /// `⟨t⟩`.
    pub(super) fn ds_anon_ctor(&mut self, t: Syntax) -> Syntax {
        self.stx(r#"(Lean.Parser.Term.anonymousCtor "⟨" (null $t) "⟩")"#, &[("t", One(t))])
    }

    /// `match d₁, … with | p₁, … => rhs …`.
    pub(super) fn ds_match(&mut self, discrs: Vec<Syntax>, alts: Vec<(Vec<Syntax>, Syntax)>) -> Syntax {
        let discrs: Vec<Syntax> = discrs.into_iter().map(|d| self.stx("(Lean.Parser.Term.matchDiscr (null) $d)", &[("d", One(d))])).collect();
        let discrs = sep(discrs, ",");
        let alts: Vec<Syntax> = alts
            .into_iter()
            .map(|(pats, rhs)| {
                let pats = sep(pats, ",");
                self.stx(r#"(Lean.Parser.Term.matchAlt "|" (null (null $pats*)) "=>" $rhs)"#, &[("pats", Many(pats)), ("rhs", One(rhs))])
            })
            .collect();
        self.stx(
            r#"(Lean.Parser.Term.match "match" (null) (null) (null $discrs*) "with" (Lean.Parser.Term.matchAlts (null $alts*)))"#,
            &[("discrs", Many(discrs)), ("alts", Many(alts))],
        )
    }

    /// `by t₁; …; tₙ`.
    pub(super) fn ds_by(&mut self, tacs: Vec<Syntax>) -> Syntax {
        let seq = self.ds_tactic_seq(tacs);
        self.stx(r#"(Lean.Parser.Term.byTactic "by" $seq)"#, &[("seq", One(seq))])
    }

    /// The tactic sequence `t₁; …; tₙ`.
    pub(super) fn ds_tactic_seq(&mut self, tacs: Vec<Syntax>) -> Syntax {
        let tacs = sep(tacs, ";");
        self.stx("(Lean.Parser.Tactic.tacticSeq (Lean.Parser.Tactic.tacticSeq1Indented (null $ts*)))", &[("ts", Many(tacs))])
    }

    pub(super) fn ds_tac_subst(&mut self, h: Syntax) -> Syntax {
        self.stx(r#"(Lean.Parser.Tactic.subst "subst" (null $h))"#, &[("h", One(h))])
    }

    pub(super) fn ds_tac_exact(&mut self, t: Syntax) -> Syntax {
        self.stx(r#"(Lean.Parser.Tactic.exact "exact" $t)"#, &[("t", One(t))])
    }

    pub(super) fn ds_tac_intro(&mut self, h: Syntax) -> Syntax {
        self.stx(r#"(Lean.Parser.Tactic.intro "intro" (null $h))"#, &[("h", One(h))])
    }

    pub(super) fn ds_tac_injection(&mut self, h: Syntax) -> Syntax {
        self.stx(r#"(Lean.Parser.Tactic.injection "injection" $h (null))"#, &[("h", One(h))])
    }

    pub(super) fn ds_tac_apply(&mut self, t: Syntax) -> Syntax {
        self.stx(r#"(Lean.Parser.Tactic.apply "apply" $t)"#, &[("t", One(t))])
    }

    pub(super) fn ds_tac_assumption(&mut self) -> Syntax {
        self.stx(r#"(Lean.Parser.Tactic.assumption "assumption")"#, &[])
    }

    /// `cases t`.
    pub(super) fn ds_tac_cases(&mut self, t: Syntax) -> Syntax {
        self.stx(r#"(Lean.Parser.Tactic.cases "cases" (null (Lean.Parser.Tactic.elimTarget (null) $t)) (null) (null))"#, &[("t", One(t))])
    }

    /// `{x}`.
    pub(super) fn ds_implicit_binder(&mut self, x: Syntax) -> Syntax {
        self.stx(r#"(Lean.Parser.Term.implicitBinder "{" (null $x) (null) "}")"#, &[("x", One(x))])
    }

    /// `[t]`.
    pub(super) fn ds_inst_binder(&mut self, t: Syntax) -> Syntax {
        self.stx(r#"(Lean.Parser.Term.instBinder "[" (null) $t "]")"#, &[("t", One(t))])
    }

    /// `(x : t)`.
    pub(super) fn ds_explicit_binder(&mut self, x: Syntax, t: Syntax) -> Syntax {
        self.stx(r#"(Lean.Parser.Term.explicitBinder "(" (null $x) (null ":" $t) (null) ")")"#, &[("x", One(x)), ("t", One(t))])
    }

    /// `@[no_expose]` when `no_expose`, the declaration modifiers otherwise empty.
    fn ds_modifiers(&mut self, no_expose: bool, partial: bool) -> Syntax {
        let attrs = if no_expose {
            vec![self.stx(
                r#"(Lean.Parser.Term.attributes "@[" (null (Lean.Parser.Term.attrInstance (Lean.Parser.Term.attrKind (null)) (Lean.Parser.Attr.simple `no_expose (null)))) "]")"#,
                &[],
            )]
        } else {
            Vec::new()
        };
        let p: Vec<Syntax> = if partial { vec![self.stx(r#"(Lean.Parser.Command.partial "partial")"#, &[])] } else { Vec::new() };
        self.stx("(Lean.Parser.Command.declModifiers (null) (null $attrs*) (null) (null) (null) (null) (null $p*))", &[("attrs", Many(attrs)), ("p", Many(p))])
    }

    /// `def name binders : ty := val`, with `termination_by structural x` when `structural` is `x`.
    pub(super) fn ds_def(&mut self, no_expose: bool, partial: bool, name: Name, binders: Vec<Syntax>, ty: Syntax, val: Syntax, structural: Option<Syntax>) -> Syntax {
        let mods = self.ds_modifiers(no_expose, partial);
        let term = match structural {
            Some(x) => vec![self.stx(r#"(Lean.Parser.Termination.terminationBy "termination_by" (null "structural") (null) $x)"#, &[("x", One(x))])],
            None => Vec::new(),
        };
        self.stx(
            r#"(Lean.Parser.Command.declaration $mods (Lean.Parser.Command.definition "def" (Lean.Parser.Command.declId $name (null)) (Lean.Parser.Command.optDeclSig (null $binders*) (null (Lean.Parser.Term.typeSpec ":" $ty))) (Lean.Parser.Command.declValSimple ":=" $val (Lean.Parser.Termination.suffix (null $term*) (null)) (null)) (null)))"#,
            &[("mods", One(mods)), ("name", One(Syntax::ident(name))), ("binders", Many(binders)), ("ty", One(ty)), ("val", One(val)), ("term", Many(term))],
        )
    }

    /// `instance name binders : ty := val`, anonymous without `name`.
    pub(super) fn ds_instance(&mut self, name: Option<Name>, binders: Vec<Syntax>, ty: Syntax, val: Syntax) -> Syntax {
        let mods = self.ds_modifiers(false, false);
        let id: Vec<Syntax> = name.map(|n| self.stx("(Lean.Parser.Command.declId $n (null))", &[("n", One(Syntax::ident(n)))])).into_iter().collect();
        self.stx(
            r#"(Lean.Parser.Command.declaration $mods (Lean.Parser.Command.instance (Lean.Parser.Term.attrKind (null)) "instance" (null) (null $id*) (Lean.Parser.Command.declSig (null $binders*) (Lean.Parser.Term.typeSpec ":" $ty)) (Lean.Parser.Command.declValSimple ":=" $val (Lean.Parser.Termination.suffix (null) (null)) (null))))"#,
            &[("mods", One(mods)), ("id", Many(id)), ("binders", Many(binders)), ("ty", One(ty)), ("val", One(val))],
        )
    }

    /// `instance binders : ty where f := v …`, anonymous.
    pub(super) fn ds_instance_where(&mut self, binders: Vec<Syntax>, ty: Syntax, fields: Vec<(Syntax, Syntax)>) -> Syntax {
        let mods = self.ds_modifiers(false, false);
        let mut fs = Vec::new();
        for (i, (x, v)) in fields.into_iter().enumerate() {
            if i > 0 {
                fs.push(self.stx("(null)", &[]));
            }
            fs.push(self.stx(
                r#"(Lean.Parser.Term.structInstField (Lean.Parser.Term.structInstLVal $x (null)) (null (null) (null) (Lean.Parser.Term.structInstFieldDef ":=" (null) $v)))"#,
                &[("x", One(x)), ("v", One(v))],
            ));
        }
        let val = self.stx(r#"(Lean.Parser.Command.whereStructInst "where" (Lean.Parser.Term.structInstFields (null $fs*)) (null))"#, &[("fs", Many(fs))]);
        self.stx(
            r#"(Lean.Parser.Command.declaration $mods (Lean.Parser.Command.instance (Lean.Parser.Term.attrKind (null)) "instance" (null) (null) (Lean.Parser.Command.declSig (null $binders*) (Lean.Parser.Term.typeSpec ":" $ty)) $val))"#,
            &[("mods", One(mods)), ("binders", Many(binders)), ("ty", One(ty)), ("val", One(val))],
        )
    }

    /// A tactic of the syntax kind `kind` made of the one atom `atom`.
    pub(super) fn ds_tactic_kind(&mut self, kind: &str, atom: &str) -> Syntax {
        let k = self.m.n(kind);
        Syntax::node(k, vec![Syntax::atom(atom)])
    }

    /// The command `set_option name value`.
    pub(super) fn ds_set_option_cmd(&mut self, name: &str, value: &str) -> Syntax {
        let k = self.k.set_option;
        let n = self.m.n(name);
        Syntax::node(k, vec![Syntax::atom("set_option"), Syntax::ident(n), Syntax::node(self.k.null, Vec::new()), Syntax::atom(value)])
    }

    /// `set_option match.ignoreUnusedAlts true in cmd`.
    pub(super) fn ds_ignore_unused_alts_in(&mut self, cmd: Syntax) -> Syntax {
        self.stx(
            r#"(Lean.Parser.Command.in (Lean.Parser.Command.set_option "set_option" `match.ignoreUnusedAlts (null) "true") "in" $cmd)"#,
            &[("cmd", One(cmd))],
        )
    }

    /// `attribute [grind =] c`.
    pub(super) fn ds_grind_eq_attribute(&mut self) -> Syntax {
        self.stx(
            r#"(Lean.Parser.Term.attrInstance (Lean.Parser.Term.attrKind (null)) (Lean.Parser.Attr.grind "grind" (null (Lean.Parser.Attr.grindMod (Lean.Parser.Attr.grindEq "=" (null))))))"#,
            &[],
        )
    }

    /// `attribute [method_specs] c`.
    pub(super) fn ds_method_specs_attribute(&mut self, c: Syntax) -> Syntax {
        self.stx(
            r#"(Lean.Parser.Command.attribute "attribute" "[" (null (Lean.Parser.Term.attrInstance (Lean.Parser.Term.attrKind (null)) (Lean.Parser.Attr.simple `method_specs (null)))) "]" (null $c))"#,
            &[("c", One(c))],
        )
    }

    /// Queue the command `cmd` for elaboration after the current one (a handler's `elabCommand`).
    pub(super) fn ds_command(&mut self, cmd: Syntax) {
        self.queue_handler_command(super::command::HandlerCommand::Elaborate(crate::parse::stx::Stx::of_syntax(&cmd)));
    }
}

/// `xs` separated by atoms `s`.
pub(super) fn sep(xs: Vec<Syntax>, s: &str) -> Vec<Syntax> {
    let mut out = Vec::with_capacity(xs.len() * 2);
    for (i, x) in xs.into_iter().enumerate() {
        if i > 0 {
            out.push(Syntax::atom(s));
        }
        out.push(x);
    }
    out
}
