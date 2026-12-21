//! Lean's `Lean.Elab.ConfigEval` commands: the `declare_*_config_elab` macros, `def_eval_config_item`
//! (`defEvalConfigItem`) and the `EvalTerm`/`EvalExpr` instances it derives (`ensureEvalTerm`, `ensureEvalExpr`).
//! Their commands are built as Lean's quotations build them and elaborated in turn.
use super::Elab;
use super::stx_tmpl::Bind::{Many, One};
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{Ex, R, Transparency, err};
use crate::name::{Name, Part};
use crate::parse::stx::Stx;
use crate::syntax::{Node, Pre, Syntax};

/// Which `declare_*_config_elab` command, by the monad of the elaborator it declares.
#[derive(Clone, Copy, PartialEq)]
enum ConfigMonad {
    Core,
    Term,
    Tactic,
    Command,
}

/// `EvalConfigItemHandler`.
#[derive(Clone)]
struct Handler {
    key: Vec<String>,
    exact: bool,
    body: Syntax,
    proj_fn: Option<Name>,
}

/// `HandlerTrie`.
#[derive(Clone, Default)]
struct Trie {
    exact: Option<Handler>,
    children: Vec<(String, Trie)>,
    wildcard: Option<Handler>,
    proj_fn: Option<Name>,
    struct_: Option<Name>,
}

impl Trie {
    /// `HandlerTrie.find?`: the handler that applies to `key` (the exact one when `exact`), and its trie key.
    fn find(&self, key: &[String], exact: bool) -> Option<(Vec<String>, Handler)> {
        let Some((root, rest)) = key.split_first() else {
            let h = if exact { self.exact.clone() } else { self.wildcard.clone() };
            return h.map(|h| (Vec::new(), h));
        };
        if let Some((_, child)) = self.children.iter().find(|(s, _)| s == root)
            && let Some((k, h)) = child.find(rest, exact)
        {
            let mut out = vec![root.clone()];
            out.extend(k);
            return Some((out, h));
        }
        self.wildcard.clone().map(|h| (key.to_vec(), h))
    }

    /// `HandlerTrie.insert`.
    fn insert(&mut self, h: Handler, key: &[String]) {
        match key.split_first() {
            None => {
                self.proj_fn = self.proj_fn.or(h.proj_fn);
                if h.exact {
                    self.exact = Some(h);
                } else {
                    self.wildcard = Some(h);
                }
            }
            Some((root, rest)) => match self.children.iter_mut().find(|(s, _)| s == root) {
                Some((_, child)) => child.insert(h, rest),
                None => {
                    let mut child = Trie::default();
                    child.insert(h, rest);
                    self.children.push((root.clone(), child));
                }
            },
        }
    }

    /// `HandlerTrie.insertStruct`.
    fn insert_struct(&mut self, key: &[String], s: Name) {
        match key.split_first() {
            None => self.struct_ = Some(self.struct_.unwrap_or(s)),
            Some((root, rest)) => match self.children.iter_mut().find(|(c, _)| c == root) {
                Some((_, child)) => child.insert_struct(rest, s),
                None => {
                    let mut child = Trie::default();
                    child.insert_struct(rest, s);
                    self.children.push((root.clone(), child));
                }
            },
        }
    }
}

/// `defEvalConfigItem`'s state: the types to derive instances for, by class, and the fields still to omit.
struct Collect {
    to_derive: Vec<(Name, Vec<Expr>)>,
    to_omit: Vec<Name>,
}

/// `EvalConfigItemView`.
struct View {
    omit: Vec<Name>,
    handlers: Vec<Handler>,
}

impl<C: Core> Elab<C> {
    /// The command kinds of `Lean.Elab.ConfigEval` this module elaborates; `None` for other commands.
    pub(super) fn config_eval_command(&mut self, c: &Syntax) -> Option<R<()>> {
        let k = self.m.st_ref().names.display(c.kind());
        let monad = match k.as_str() {
            "Lean.Elab.ConfigEval.declareCoreConfigElab" => ConfigMonad::Core,
            "Lean.Elab.ConfigEval.declareTermConfigElab" => ConfigMonad::Term,
            "Lean.Elab.ConfigEval.declareTacticConfig" => ConfigMonad::Tactic,
            "Lean.Elab.ConfigEval.declareCommandConfig" => ConfigMonad::Command,
            "Lean.Elab.ConfigEval.defEvalConfigItemCmd" => return Some(self.elab_def_eval_config_item(c)),
            _ => return None,
        };
        Some(self.expand_declare_config_elab(c, monad))
    }

    // Identifiers of quotations.

    /// An identifier of a quotation: `s` with the quotation's macro scope `k`.
    fn q(&mut self, k: u64, s: &str) -> Syntax {
        let n = self.m.st().names.of(s);
        Syntax::ident(self.add_scope(n, k))
    }

    /// An identifier of a quotation naming a global: `s` with the scope `k`, preresolved to `full`.
    fn qg(&mut self, k: u64, s: &str, full: &str) -> Syntax {
        let n = self.m.st().names.of(s);
        let n = self.add_scope(n, k);
        let full = self.m.st().names.of(full);
        Syntax::of_node(Node::Ident(n, vec![Pre::Decl(full, Vec::new())]))
    }

    /// `quote n` for a name: the name literal `` `n `` when its components can be written, else
    /// `Name.mkStr`/`Name.mkNum` applications.
    pub(super) fn quote_name(&mut self, n: Name) -> Syntax {
        let parts = self.m.st_ref().names.parts(n);
        let mut text = Vec::new();
        for p in &parts {
            match p {
                Part::Str(s) => {
                    let s = self.m.st_ref().names.sym_str(*s).to_string();
                    let plain = s.chars().next().is_some_and(|c| c.is_alphabetic() || c == '_')
                        && s.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '\'' || c == '!' || c == '?');
                    if plain {
                        text.push(s);
                    } else if !s.contains('»') {
                        text.push(format!("«{s}»"));
                    } else {
                        return self.quote_name_mk(n);
                    }
                }
                Part::Num(_) => return self.quote_name_mk(n),
            }
        }
        let lit = Syntax::node(self.m.st().names.of("name"), vec![Syntax::atom(&format!("`{}", text.join(".")))]);
        self.stx("(Lean.Parser.Term.quotedName $l)", &[("l", One(lit))])
    }

    /// `quoteNameMk`.
    fn quote_name_mk(&mut self, n: Name) -> Syntax {
        if n.is_anon() {
            let a = self.m.n("Lean.Name.anonymous");
            return self.ds_cident(a);
        }
        let pre = self.m.st_ref().names.prefix(n);
        let p = self.quote_name_mk(pre);
        match self.m.st_ref().names.part(n) {
            Part::Str(s) => {
                let s = self.m.st_ref().names.sym_str(s).to_string();
                let f = self.m.n("Lean.Name.mkStr");
                let f = self.ds_cident(f);
                let s = self.ds_str(&s);
                self.ds_app(f, vec![p, s])
            }
            Part::Num(i) => {
                let f = self.m.n("Lean.Name.mkNum");
                let f = self.ds_cident(f);
                let i = self.ds_num(i);
                self.ds_app(f, vec![p, i])
            }
        }
    }

    // Term builders.

    fn q_app(&mut self, f: Syntax, args: Vec<Syntax>) -> Syntax {
        self.stx("(Lean.Parser.Term.app $f (null $args*))", &[("f", One(f)), ("args", Many(args))])
    }

    fn q_bind(&mut self, a: Syntax, b: Syntax) -> Syntax {
        self.ds_binop("term_>>=_", ">>=", a, b)
    }

    fn q_tuple(&mut self, xs: Vec<Syntax>) -> Syntax {
        let mut it = xs.into_iter();
        let inner = match it.next() {
            None => Vec::new(),
            Some(first) => {
                let rest: Vec<Syntax> = it.collect();
                let mut sep = Vec::new();
                for (i, r) in rest.into_iter().enumerate() {
                    if i > 0 {
                        sep.push(Syntax::atom(","));
                    }
                    sep.push(r);
                }
                vec![first, Syntax::atom(","), Syntax::node(self.k.null, sep)]
            }
        };
        self.stx(r#"(Lean.Parser.Term.tuple (Lean.Parser.Term.hygienicLParen "(" (hygieneInfo `[anonymous])) (null $xs*) ")")"#, &[("xs", Many(inner))])
    }

    pub(super) fn q_ascription(&mut self, e: Syntax, t: Syntax) -> Syntax {
        self.stx(
            r#"(Lean.Parser.Term.typeAscription (Lean.Parser.Term.hygienicLParen "(" (hygieneInfo `[anonymous])) $e ":" (null $t) ")")"#,
            &[("e", One(e)), ("t", One(t))],
        )
    }

    pub(super) fn q_arrow(&mut self, a: Syntax, b: Syntax) -> Syntax {
        self.stx(r#"(Lean.Parser.Term.arrow $a "→" $b)"#, &[("a", One(a)), ("b", One(b))])
    }

    /// `args[i]!`.
    fn q_get_elem(&mut self, a: Syntax, i: usize) -> Syntax {
        let i = self.ds_num(i as u64);
        self.stx(r#"(term__[_]_! $a (group) "[" $i "]" (group) "!")"#, &[("a", One(a)), ("i", One(i))])
    }

    /// `[]`.
    fn q_nil(&mut self) -> Syntax {
        self.stx(r#"(term[_] "[" (null) "]")"#, &[])
    }

    /// `(x : t)`, with the default `:= d` when given.
    fn q_binder(&mut self, x: Syntax, t: Syntax, d: Option<Syntax>) -> Syntax {
        let d: Vec<Syntax> = d.map(|d| self.stx(r#"(Lean.Parser.Term.binderDefault ":=" $d)"#, &[("d", One(d))])).into_iter().collect();
        self.stx(r#"(Lean.Parser.Term.explicitBinder "(" (null $x) (null ":" $t) (null $d*) ")")"#, &[("x", One(x)), ("t", One(t)), ("d", Many(d))])
    }

    /// `have x bs* := v` and then `body`, separated by `;` when `semi`.
    fn q_have(&mut self, x: Syntax, bs: Vec<Syntax>, v: Syntax, semi: bool, body: Syntax) -> Syntax {
        let sep = if semi { Syntax::atom(";") } else { Syntax::node(self.k.null, vec![]) };
        self.stx(
            r#"(Lean.Parser.Term.have "have" (Lean.Parser.Term.letConfig (null)) (Lean.Parser.Term.letDecl (Lean.Parser.Term.letIdDecl (Lean.Parser.Term.letId $x) (null $bs*) (null) ":=" $v)) $sep $body)"#,
            &[("x", One(x)), ("bs", Many(bs)), ("v", One(v)), ("sep", One(sep)), ("body", One(body))],
        )
    }

    /// The `letIdDecl` `x bs* (: t)? := v`.
    fn q_let_id_decl(&mut self, x: Syntax, bs: Vec<Syntax>, t: Option<Syntax>, v: Syntax) -> Syntax {
        let t: Vec<Syntax> = t.map(|t| self.stx(r#"(Lean.Parser.Term.typeSpec ":" $t)"#, &[("t", One(t))])).into_iter().collect();
        self.stx(
            r#"(Lean.Parser.Term.letIdDecl (Lean.Parser.Term.letId $x) (null $bs*) (null $t*) ":=" $v)"#,
            &[("x", One(x)), ("bs", Many(bs)), ("t", Many(t)), ("v", One(v))],
        )
    }

    /// `do` with the elements `elems` (`doSeqIndent`).
    fn q_do(&mut self, elems: Vec<Syntax>) -> Syntax {
        let items: Vec<Syntax> = elems.into_iter().map(|e| self.stx("(Lean.Parser.Term.doSeqItem $e (null))", &[("e", One(e))])).collect();
        self.stx(r#"(Lean.Parser.Term.do "do" (Lean.Parser.Term.doSeqIndent (null $items*)))"#, &[("items", Many(items))])
    }

    fn q_do_let(&mut self, decl: Syntax) -> Syntax {
        self.stx(r#"(Lean.Parser.Term.doLet "let" (null) (Lean.Parser.Term.letConfig (null)) (Lean.Parser.Term.letDecl $d))"#, &[("d", One(decl))])
    }

    fn q_do_have(&mut self, decl: Syntax) -> Syntax {
        self.stx(r#"(Lean.Parser.Term.doHave "have" (Lean.Parser.Term.letConfig (null)) (Lean.Parser.Term.letDecl $d))"#, &[("d", One(decl))])
    }

    fn q_do_expr(&mut self, e: Syntax) -> Syntax {
        self.stx("(Lean.Parser.Term.doExpr $e)", &[("e", One(e))])
    }

    /// `(n := v)`.
    fn q_named_arg(&mut self, n: Syntax, v: Syntax) -> Syntax {
        self.stx(r#"(Lean.Parser.Term.namedArgument "(" $n ":=" $v ")")"#, &[("n", One(n)), ("v", One(v))])
    }

    /// A structure instance field `x bs* (: t)? := v`.
    fn q_field(&mut self, x: Syntax, bs: Vec<Syntax>, t: Option<Syntax>, v: Syntax) -> Syntax {
        let t: Vec<Syntax> = t.map(|t| self.stx(r#"(Lean.Parser.Term.typeSpec ":" $t)"#, &[("t", One(t))])).into_iter().collect();
        self.stx(
            r#"(Lean.Parser.Term.structInstField (Lean.Parser.Term.structInstLVal $x (null)) (null (null $bs*) (null $t*) (Lean.Parser.Term.structInstFieldDef ":=" (null) $v)))"#,
            &[("x", One(x)), ("bs", Many(bs)), ("t", Many(t)), ("v", One(v))],
        )
    }

    /// `where` and the fields, one per line.
    fn q_where(&mut self, fields: Vec<Syntax>) -> Syntax {
        let mut sep = Vec::new();
        for (i, f) in fields.into_iter().enumerate() {
            if i > 0 {
                sep.push(Syntax::node(self.k.null, vec![]));
            }
            sep.push(f);
        }
        self.stx(r#"(Lean.Parser.Command.whereStructInst "where" (Lean.Parser.Term.structInstFields (null $fs*)) (null))"#, &[("fs", Many(sep))])
    }

    /// Declaration modifiers: the documentation comment and visibility slots as given, `partial` when `partial`.
    fn q_mods(&mut self, doc: Syntax, vis: Syntax, partial: bool) -> Syntax {
        let p: Vec<Syntax> = if partial { vec![self.stx(r#"(Lean.Parser.Command.partial "partial")"#, &[])] } else { Vec::new() };
        self.stx(
            "(Lean.Parser.Command.declModifiers $doc (null) $vis (null) (null) (null) (null $p*))",
            &[("doc", One(doc)), ("vis", One(vis)), ("p", Many(p))],
        )
    }

    /// `def x bs* : t` with the body `val`, a `where` structure instance when `where_`.
    fn q_def(&mut self, mods: Syntax, x: Syntax, bs: Vec<Syntax>, t: Syntax, val: Syntax, where_: bool) -> Syntax {
        let body = if where_ {
            val
        } else {
            self.stx(r#"(Lean.Parser.Command.declValSimple ":=" $v (Lean.Parser.Termination.suffix (null) (null)) (null))"#, &[("v", One(val))])
        };
        // A generated declaration identifier points to the supplied function name.
        let id = self.stx_with_info(x.synth_info(), "(Lean.Parser.Command.declId $x (null))", &[("x", One(x))]);
        self.stx(
            r#"(Lean.Parser.Command.declaration $mods (Lean.Parser.Command.definition "def" $id (Lean.Parser.Command.optDeclSig (null $bs*) (null (Lean.Parser.Term.typeSpec ":" $t))) $body (null)))"#,
            &[("mods", One(mods)), ("id", One(id)), ("bs", Many(bs)), ("t", One(t)), ("body", One(body))],
        )
    }

    /// `kind instance x : t where fields`.
    fn q_instance(&mut self, mods: Syntax, kind: Syntax, x: Syntax, t: Syntax, fields: Vec<Syntax>) -> Syntax {
        let w = self.q_where(fields);
        self.stx(
            r#"(Lean.Parser.Command.declaration $mods (Lean.Parser.Command.instance $kind "instance" (null) (null (Lean.Parser.Command.declId $x (null))) (Lean.Parser.Command.declSig (null) (Lean.Parser.Term.typeSpec ":" $t)) $w))"#,
            &[("mods", One(mods)), ("kind", One(kind)), ("x", One(x)), ("t", One(t)), ("w", One(w))],
        )
    }

    /// `elabCommand` of a command built here; the commands after it in this one see its scoped instances.
    fn q_elab(&mut self, cmd: &Syntax) -> R<()> {
        let mut cmd = Stx::of_syntax(cmd);
        if let crate::syntax::Info::Synth { pos, end, canonical } = self.get_ref().synth_info() {
            cmd = cmd.with_ref_info(crate::parse::stx::Info::Synth { pos, end, canonical });
        }
        self.elab_command(&cmd)?;
        let scope = self.scope.clone();
        scope.sync(&mut self.m);
        Ok(())
    }

    // `declare_*_config_elab`.

    /// `mkElabConfigCmd`: `private local def_eval_config_item elabName.evalConfigItem binders* for type entries?`,
    /// then the elaborator `def elabName binders* (cfg : Syntax) (init : type := {}) (logExceptions : Bool := d) :
    /// monad type`.
    fn expand_declare_config_elab(&mut self, c: &Syntax, monad: ConfigMonad) -> R<()> {
        let k = self.fresh_macro_scope();
        let (doc, vis, elab_name, ty, entries) = (c.arg(0), c.arg(1), c.arg(3), c.arg(4), c.arg(6));
        let reference = Syntax::node(self.k.null, vec![c.arg(2), elab_name.clone(), ty.clone()]);
        let binders: Vec<Syntax> = c.arg(5).args().to_vec();
        let elab_id = elab_name.ident_name().ok_or_else(|| Ex::error("config elaborator name"))?;
        let suffix = self.m.n("evalConfigItem");
        let fn_id = super::hygiene::name_append(&mut self.m.st().names, elab_id, suffix);
        let fn_name = Syntax::with_info(crate::syntax::Node::Ident(fn_id, Vec::new()), elab_name.synth_info());
        let mut binder_args = Vec::new();
        for b in &binders {
            binder_args.extend(self.bracketed_binder_args(b)?);
        }
        let (cfg, init, log) = (self.ds_id("cfg"), self.ds_id("init"), self.ds_id("logExceptions"));
        let log_default = if monad == ConfigMonad::Core { "Bool.false" } else { "Bool.true" };
        let log_default = {
            let n = self.m.n(log_default);
            self.ds_cident(n)
        };
        let log_term = match monad {
            ConfigMonad::Core | ConfigMonad::Command => log.clone(),
            ConfigMonad::Term | ConfigMonad::Tactic => {
                let read = self.qg(k, "read", "MonadReader.read");
                let field = self.q(k, if monad == ConfigMonad::Term { "errToSorry" } else { "recover" });
                let nested = self.stx(
                    r#"(Lean.Parser.Term.paren (Lean.Parser.Term.hygienicLParen "(" (hygieneInfo `[anonymous])) (Lean.Parser.Term.nestedAction "←" (Lean.Parser.Term.doExpr $r)) ")")"#,
                    &[("r", One(read))],
                );
                let proj = self.stx(r#"(Lean.Parser.Term.proj $e "." $f)"#, &[("e", One(nested)), ("f", One(field))]);
                self.ds_binop("term_&&_", "&&", log.clone(), proj)
            }
        };
        let monad_id = {
            let n = self.m.n(match monad {
                ConfigMonad::Core => "Lean.Core.CoreM",
                ConfigMonad::Term => "Lean.Elab.Term.TermElabM",
                ConfigMonad::Tactic => "Lean.Elab.Tactic.TacticM",
                ConfigMonad::Command => "Lean.Elab.Command.CommandElabM",
            });
            self.ds_cident(n)
        };
        let (eval, on_err) = (self.q(k, "eval"), self.q(k, "onErr"));
        let set_config = self.qg(k, "EvalConfigItem.setConfig'", "Lean.Elab.ConfigEval.EvalConfigItem.setConfig'");
        let (on_err_n, log_n) = (self.q(k, "onErr"), self.q(k, "logExceptions"));
        let a1 = self.q_named_arg(on_err_n, on_err.clone());
        let a2 = self.q_named_arg(log_n, log_term);
        let mut go = self.q_app(set_config, vec![eval.clone(), init.clone(), cfg.clone(), a1, a2]);
        if monad == ConfigMonad::Command {
            let lift = self.qg(k, "Command.liftTermElabM", "Lean.Elab.Command.liftTermElabM");
            go = self.q_app(lift, vec![go]);
        }
        // `private local def_eval_config_item …`.
        let item_cmd = self.stx(
            r#"(Lean.Elab.ConfigEval.defEvalConfigItemCmd (null) (null (Lean.Parser.Command.private "private")) (Lean.Parser.Term.attrKind (null (Lean.Parser.Term.local "local"))) "def_eval_config_item" $f (null $bs*) "for" $t $e)"#,
            &[("f", One(fn_name.clone())), ("bs", Many(binders.clone())), ("t", One(ty.clone())), ("e", One(entries))],
        );
        // The elaborator.
        let syntax_ty = self.qg(k, "Lean.Syntax", "Lean.Syntax");
        let b_cfg = self.q_binder(cfg, syntax_ty, None);
        let empty = self.stx(
            r#"(choice (term{} "{" "}") (Lean.Parser.Term.structInst "{" (null) (Lean.Parser.Term.structInstFields (null)) (Lean.Parser.Term.optEllipsis (null)) (null) "}"))"#,
            &[],
        );
        let b_init = self.q_binder(init, ty.clone(), Some(empty));
        let bool_ = self.qg(k, "Bool", "Bool");
        let b_log = self.q_binder(log, bool_, Some(log_default));
        let mut bs = binders;
        bs.extend([b_cfg, b_init, b_log]);
        let ret = self.q_app(monad_id, vec![ty.clone()]);
        let eci = self.qg(k, "EvalConfigItem", "Lean.Elab.ConfigEval.EvalConfigItem");
        let eval_ty = self.q_app(eci, vec![ty.clone()]);
        let explicit_fn = self.ds_explicit(fn_name);
        let eval_val = self.q_app(explicit_fn, binder_args);
        let d1 = self.q_let_id_decl(eval, Vec::new(), Some(eval_ty), eval_val);
        let mk_const = self.qg(k, "mkConst", "Lean.mkConst");
        let qty = self.stx(r#"(Lean.Parser.Term.doubleQuotedName "`" "`" $t)"#, &[("t", One(ty))]);
        let mk = self.q_app(mk_const, vec![qty]);
        let cfg_type = self.q(k, "cfgType?");
        let na = self.q_named_arg(cfg_type, mk);
        let default_on_err = self.qg(k, "EvalConfigItem.defaultOnErr", "Lean.Elab.ConfigEval.EvalConfigItem.defaultOnErr");
        let on_err_val = self.q_app(default_on_err, vec![na]);
        let d2 = self.q_let_id_decl(on_err, Vec::new(), None, on_err_val);
        let e1 = self.q_do_let(d1);
        let e2 = self.q_do_let(d2);
        let e3 = self.q_do_expr(go);
        let body = self.q_do(vec![e1, e2, e3]);
        let mods = self.q_mods(doc, vis, false);
        let def = self.q_def(mods, elab_name, bs, ret, body, false);
        self.with_ref(&reference, |me| {
            me.q_elab(&item_cmd)?;
            me.q_elab(&def)
        })
    }

    /// `getBracketedBinderArgs`: the arguments a binder binds, `_` for an anonymous instance.
    fn bracketed_binder_args(&mut self, b: &Syntax) -> R<Vec<Syntax>> {
        let k = self.m.st_ref().names.display(b.kind());
        match k.as_str() {
            "Lean.Parser.Term.explicitBinder" | "Lean.Parser.Term.implicitBinder" | "Lean.Parser.Term.strictImplicitBinder" => {
                Ok(b.arg(1).args().iter().filter(|a| a.is_ident()).cloned().collect())
            }
            "Lean.Parser.Term.instBinder" => {
                if b.arg(1).nargs() > 0 {
                    Ok(vec![b.arg(1).arg(0).clone()])
                } else {
                    Ok(vec![self.ds_hole()])
                }
            }
            _ => err("Unsupported binder"),
        }
    }

    // `def_eval_config_item`.

    /// `mkEvalConfigItemView`.
    fn eval_config_item_view(&mut self, entries: &Syntax) -> R<View> {
        let mut view = View { omit: Vec::new(), handlers: Vec::new() };
        if entries.nargs() == 0 {
            return Ok(view);
        }
        for entry in entries.arg(0).arg(1).args().to_vec() {
            if self.m.st_ref().names.display(entry.kind()) != "Lean.Elab.ConfigEval.configEntry" {
                continue;
            }
            let e = entry.arg(0);
            match self.m.st_ref().names.display(e.kind()).as_str() {
                "Lean.Elab.ConfigEval.configEntryOmit" => {
                    for f in e.arg(1).args().iter().filter(|a| a.is_ident()) {
                        let n = f.ident_name().unwrap();
                        view.omit.push(self.m.st().names.erase_macro_scopes(n));
                    }
                }
                "Lean.Elab.ConfigEval.configEntryHandler" => {
                    let key = e.arg(1).arg(0);
                    let (name, exact) = match self.m.st_ref().names.display(key.kind()).as_str() {
                        "Lean.Elab.ConfigEval.configEntryHandlerKeyPrefix" => {
                            let n = key.arg(0).ident_name().ok_or_else(|| Ex::error("configuration key"))?;
                            (self.m.st().names.erase_macro_scopes(n), key.arg(1).nargs() == 0)
                        }
                        "Lean.Elab.ConfigEval.configEntryHandlerKeyWildcard" => (Name::ANON, false),
                        _ => return err("unsupported configuration key"),
                    };
                    let key = self.key_parts(name);
                    view.handlers.push(Handler { key, exact, body: e.arg(3), proj_fn: None });
                }
                _ => return err("unsupported configuration entry"),
            }
        }
        Ok(view)
    }

    fn key_parts(&self, n: Name) -> Vec<String> {
        let names = &self.m.st_ref().names;
        names.parts(n).iter().map(|p| match p {
            Part::Str(s) => names.sym_str(*s).to_string(),
            Part::Num(i) => i.to_string(),
        }).collect()
    }

    /// `elabDefEvalConfigItemCmd` and `defEvalConfigItem`: the instances the structure's fields lack derived, then
    /// `def f binders* : EvalConfigItem struct where set config item := …`, the handlers matched by a trie on the
    /// option's name.
    fn elab_def_eval_config_item(&mut self, c: &Syntax) -> R<()> {
        let (doc, vis, kind, fn_id, struct_id, entries) = (c.arg(0), c.arg(1), c.arg(2), c.arg(4), c.arg(7), c.arg(8));
        let extra: Vec<Syntax> = c.arg(5).args().to_vec();
        let view = self.eval_config_item_view(&entries)?;
        let s = self.realize_global_const_no_overload_with_info(&struct_id)?;
        // Pass one: the instances to derive.
        let k1 = self.fresh_macro_scope();
        let mut st = Collect { to_derive: Vec::new(), to_omit: view.omit.clone() };
        self.mk_config_trie(s, true, &view, &struct_id, k1, &mut st)?;
        if let Some(&n) = st.to_omit.first() {
            return err(format!("No such field `{}` of `{}`", self.m.st_ref().names.display(n), self.m.st_ref().names.display(s)));
        }
        for cls in ["Lean.Elab.ConfigEval.EvalTerm", "Lean.Elab.ConfigEval.EvalExpr"] {
            let cls = self.m.n(cls);
            let tys = st.to_derive.iter().find(|(c, _)| *c == cls).map(|(_, t)| t.clone()).unwrap_or_default();
            for ty in tys {
                self.ensure_eval_instance(cls, &vis, &kind, ty)?;
            }
        }
        // Pass two: the command.
        let k = self.fresh_macro_scope();
        let mut st = Collect { to_derive: Vec::new(), to_omit: view.omit.clone() };
        let trie = self.mk_config_trie(s, false, &view, &struct_id, k, &mut st)?;
        let (item, item_p, config) = (self.q(k, "item"), self.q(k, "item'"), self.q(k, "config"));
        let invalid = self.q(k, "invalidOption");
        let on_fail = self.q_app(invalid.clone(), vec![item.clone()]);
        let body = self.assemble_trie(&trie, on_fail, &struct_id, k)?;
        let config_item = self.qg(k, "ConfigItem", "Lean.Elab.ConfigEval.ConfigItem");
        let term_elab = self.qg(k, "TermElabM", "Lean.Elab.Term.TermElabM");
        let ret = self.q_app(term_elab.clone(), vec![struct_id.clone()]);
        let throw = self.q(k, "item.throwInvalidOption");
        let some = self.qg(k, "some", "Option.some");
        let qs = self.quote_name(s);
        let some_s = self.q_app(some, vec![qs]);
        let some_s = self.ds_paren(some_s);
        let throw = self.q_app(throw, vec![some_s]);
        let b_item = self.q_binder(item.clone(), config_item.clone(), None);
        let d1 = self.q_let_id_decl(invalid, vec![b_item.clone()], Some(ret.clone()), throw);
        let d2 = self.q_let_id_decl(item_p, Vec::new(), None, item);
        let (e1, e2, e3) = (self.q_do_have(d1), self.q_do_let(d2), self.q_do_expr(body));
        let set_body = self.q_do(vec![e1, e2, e3]);
        let b_config = self.q_binder(config, struct_id.clone(), None);
        let set = self.q(k, "set");
        let field = self.q_field(set, vec![b_config, b_item], Some(ret), set_body);
        let w = self.q_where(vec![field]);
        let eci = self.qg(k, "EvalConfigItem", "Lean.Elab.ConfigEval.EvalConfigItem");
        let t = self.q_app(eci, vec![struct_id]);
        let mods = self.q_mods(doc, vis, false);
        let def = self.q_def(mods, fn_id, extra, t, w, true);
        self.q_elab(&def)
    }

    /// `checkStruct`.
    fn check_config_struct(&mut self, s: Name) -> R<()> {
        if !self.m.info().structures.contains_key(&s) {
            return err(format!("`{}` is not a structure", self.m.st_ref().names.display(s)));
        }
        let ok = matches!(self.m.find(s).map(|c| (&c.kind, c.lparams.is_empty())),
            Some((crate::env::Kind::Induct { nparams: 0, nindices: 0, .. }, true)));
        if !ok {
            return err(format!("`{}` must not have parameters, indices, or universe parameters", self.m.st_ref().names.display(s)));
        }
        Ok(())
    }

    /// `hasInstance`: whether `cls ty` has an instance; when not, `ty` is noted to derive one for.
    fn config_has_instance(&mut self, cls: Name, ty: Expr, st: &mut Collect) -> R<bool> {
        let saved = self.m.save();
        let found = match self.mk_app_class(cls, ty) {
            Ok(goal) => matches!(self.m.synth_instance(goal), Ok(Some(_))),
            Err(_) => false,
        };
        if found {
            return Ok(true);
        }
        self.m.restore(saved);
        if !self.m.st_ref().has_fvar(ty) {
            match st.to_derive.iter_mut().find(|(c, _)| *c == cls) {
                Some((_, tys)) => {
                    if !tys.contains(&ty) {
                        tys.push(ty);
                    }
                }
                None => st.to_derive.push((cls, vec![ty])),
            }
        }
        Ok(false)
    }

    /// `mkTrie`.
    fn mk_config_trie(&mut self, s: Name, allow_failure: bool, view: &View, struct_id: &Syntax, k: u64, st: &mut Collect) -> R<Trie> {
        let mut trie = Trie::default();
        trie.insert_struct(&[], s);
        for h in &view.handlers {
            if h.key.is_empty() && h.exact {
                return err("Unexpected empty key for handler");
            }
            if let Some((key, _)) = trie.find(&h.key, h.exact) {
                return err(format!("Duplicate handler for key `{}`", key.join(".")));
            }
            trie.insert(h.clone(), &h.key.clone());
        }
        let trie = self.visit_config_struct(trie, &[], s, allow_failure, k, st)?;
        let mut trie = trie;
        let config = self.m.n("config");
        let omitted = match st.to_omit.iter().position(|&n| n == config) {
            Some(i) => {
                st.to_omit.remove(i);
                true
            }
            None => false,
        };
        let key = vec!["config".to_string()];
        if !omitted && trie.find(&key, true).is_none() {
            let sty = self.m.st().cnst(s, &[]);
            let eval_expr = self.m.n("Lean.Elab.ConfigEval.EvalExpr");
            if self.config_has_instance(eval_expr, sty, st)? {
                let item = self.q(k, "item");
                let eval = self.qg(k, "evalExprWithElab", "Lean.Elab.ConfigEval.evalExprWithElab");
                let iv = self.q(k, "item.value");
                let ac = self.ds_anon_ctor(iv);
                let app = self.q_app(eval, vec![ac]);
                let term_elab = self.qg(k, "TermElabM", "Lean.Elab.Term.TermElabM");
                let t = self.q_app(term_elab, vec![struct_id.clone()]);
                let asc = self.q_ascription(app, t);
                let hole = self.ds_hole();
                let body = self.ds_fun(vec![hole, item], asc);
                trie.insert(Handler { key: key.clone(), exact: true, body, proj_fn: None }, &key);
            }
        }
        Ok(trie)
    }

    /// `visitStruct`: a handler for each field of `s` under `prefix` without one, from `Bool` or the field type's
    /// `EvalTerm`/`EvalExpr` instances, the fields of structure-valued fields visited in turn.
    fn visit_config_struct(&mut self, mut trie: Trie, prefix: &[String], s: Name, allow_failure: bool, k: u64, st: &mut Collect) -> R<Trie> {
        self.check_config_struct(s)?;
        let fields = self.flat_fields(s);
        let lctx = self.m.lctx();
        let self_n = self.m.n("self");
        let sty = self.m.st().cnst(s, &[]);
        let x = self.m.push_local(self_n, sty, None, BI::Default, false);
        let r = (|| {
            for f in fields {
                let mut key = prefix.to_vec();
                key.extend(self.key_parts(f));
                let proj = self.elab_app_lvals_pub(x, vec![super::app::LVal::Field(f, Vec::new(), None, Syntax::missing(), None)])?;
                let proj = self.m.instantiate_mvars(proj);
                let proj_fn = self.m.st_ref().head_const(proj).ok_or_else(|| Ex::error("invalid projection"))?;
                let key_name = self.m.st().names.of(&key.join("."));
                if let Some(i) = st.to_omit.iter().position(|&n| n == key_name) {
                    st.to_omit.remove(i);
                    continue;
                }
                let field_ty = self.m.infer(proj)?;
                let field_ty = self.m.instantiate_mvars(field_ty);
                let exact_handler = trie.find(&key, true);
                let mut has_exact = exact_handler.as_ref().is_some_and(|(k2, _)| *k2 == key);
                let has_wildcard = trie.find(&key, false).is_some();
                let mut synthesized = false;
                if !has_exact {
                    let (config, value) = (self.q(k, "config"), self.q(k, "value"));
                    let key_id = Syntax::ident(key_name);
                    let si = self.stx(
                        r#"(Lean.Parser.Term.structInst "{" (null (null $c) "with") (Lean.Parser.Term.structInstFields (null (Lean.Parser.Term.structInstField (Lean.Parser.Term.structInstLVal $k (null)) (null (null) (null) (Lean.Parser.Term.structInstFieldDef ":=" (null) $v))))) (Lean.Parser.Term.optEllipsis (null)) (null) "}")"#,
                        &[("c", One(config.clone())), ("k", One(key_id)), ("v", One(value.clone()))],
                    );
                    let pure = self.qg(k, "pure", "Pure.pure");
                    let body0 = self.q_app(pure, vec![si]);
                    let bool_ty = {
                        let b = self.m.n("Bool");
                        self.m.st().cnst(b, &[])
                    };
                    let is_bool = self.m.with_transparency(Transparency::Reducible, |m| m.is_def_eq(field_ty, bool_ty))?;
                    let item = self.q(k, "item");
                    if is_bool {
                        let ebi = self.qg(k, "evalBoolItem", "Lean.Elab.ConfigEval.evalBoolItem");
                        let ev = self.q_app(ebi, vec![item.clone()]);
                        let inner = self.ds_fun(vec![value], body0);
                        let b = self.q_bind(ev, inner);
                        let body = self.ds_fun(vec![config, item], b);
                        trie.insert(Handler { key: key.clone(), exact: true, body, proj_fn: Some(proj_fn) }, &key);
                        has_exact = true;
                        synthesized = true;
                    } else {
                        let et = self.m.n("Lean.Elab.ConfigEval.EvalTerm");
                        let ee = self.m.n("Lean.Elab.ConfigEval.EvalExpr");
                        let has_term = self.config_has_instance(et, field_ty, st)?;
                        let has_expr = self.config_has_instance(ee, field_ty, st)?;
                        has_exact = has_term || has_expr;
                        synthesized = synthesized || has_term || has_expr;
                        let iv = self.q(k, "item.value");
                        let ac = self.ds_anon_ctor(iv);
                        let eval = match (has_term, has_expr) {
                            (true, true) => Some(self.qg(k, "evalTermOrExprWithElab", "Lean.Elab.ConfigEval.evalTermOrExprWithElab")),
                            (false, true) => Some(self.qg(k, "evalExprWithElab", "Lean.Elab.ConfigEval.evalExprWithElab")),
                            (true, false) => Some(self.qg(k, "evalTermWithRef", "Lean.Elab.ConfigEval.evalTermWithRef")),
                            (false, false) => None,
                        };
                        let body = match eval {
                            Some(f) => {
                                let ev = self.q_app(f, vec![ac]);
                                let inner = self.ds_fun(vec![value], body0);
                                let b = self.q_bind(ev, inner);
                                let hole = self.ds_hole();
                                let b = self.ds_fun(vec![hole], b);
                                let check = self.q(k, "item.checkNotBool");
                                self.q_bind(check, b)
                            }
                            None => {
                                let t = self.q(k, "item.throwCannotSetOption");
                                let qs = self.quote_name(s);
                                self.q_app(t, vec![qs])
                            }
                        };
                        let hole = self.ds_hole();
                        let body = self.ds_fun(vec![hole, item], body);
                        trie.insert(Handler { key: key.clone(), exact: true, body, proj_fn: Some(proj_fn) }, &key);
                    }
                }
                let w = self.m.with_transparency(Transparency::Reducible, |m| m.whnf(field_ty))?;
                if let E::Const(s2, _) = self.m.st_ref().get(w)
                    && self.m.info().structures.contains_key(&s2)
                {
                    trie.insert_struct(&key, s2);
                    let saved = self.m.save();
                    let ok = self.check_config_struct(s2).is_ok();
                    self.m.restore(saved);
                    if ok {
                        let allow = allow_failure || has_exact || exact_handler.is_some();
                        trie = self.visit_config_struct(trie, &key, s2, allow, k, st)?;
                    }
                }
                if !(allow_failure || has_exact || has_wildcard || synthesized) {
                    let (et, ee) = (self.m.n("Lean.Elab.ConfigEval.EvalTerm"), self.m.n("Lean.Elab.ConfigEval.EvalExpr"));
                    return self.throw_msg(crate::md![
                        format!("Field `{}` of type", key.join(".")),
                        crate::meta::msg_data::MsgData::InlineExpr(field_ty),
                        "is missing both `", crate::meta::msg_data::MsgData::ConstName(et), "` and `", crate::meta::msg_data::MsgData::ConstName(ee), "` instances.",
                        crate::meta::msg_data::MsgData::note("The scoped `ensure_eval_term_instance` and `ensure_eval_expr_instance` commands in `Lean.Elab.ConfigEval` were not able to derive instances."),
                    ]);
                }
            }
            Ok(trie)
        })();
        self.m.set_lctx(lctx);
        r
    }

    /// `assemble`: the matcher of the option's name against the trie, `item` its remaining components.
    fn assemble_trie(&mut self, trie: &Trie, on_fail: Syntax, struct_id: &Syntax, k: u64) -> R<Syntax> {
        let applied = |me: &mut Self, h: &Handler| -> Syntax {
            let config_item = me.qg(k, "ConfigItem", "Lean.Elab.ConfigEval.ConfigItem");
            let term_elab = me.qg(k, "TermElabM", "Lean.Elab.Term.TermElabM");
            let ret = me.q_app(term_elab, vec![struct_id.clone()]);
            let a2 = me.q_arrow(config_item, ret);
            let a1 = me.q_arrow(struct_id.clone(), a2);
            let asc = me.q_ascription(h.body.clone(), a1);
            let (config, item_p) = (me.q(k, "config"), me.q(k, "item'"));
            let app = me.q_app(asc, vec![config, item_p]);
            me.ds_paren(app)
        };
        let handle_children = |me: &mut Self, on_fail: Syntax| -> R<Syntax> {
            if trie.children.is_empty() {
                return Ok(on_fail);
            }
            let mut cases = Vec::new();
            for (s, t) in &trie.children {
                cases.push((s.clone(), me.assemble_trie(t, on_fail.clone(), struct_id, k)?));
            }
            let root = me.q(k, "root");
            let body = me.string_matcher(root.clone(), cases, on_fail);
            let (item, item_p) = (me.q(k, "item"), me.q(k, "item'"));
            let shift = me.q(k, "item.shift");
            let h3 = me.q_have(item.clone(), Vec::new(), shift, false, body);
            let h2 = me.q_have(item_p, Vec::new(), item, false, h3);
            let root_str = me.q(k, "item.getRootStr");
            Ok(me.q_have(root, Vec::new(), root_str, false, h2))
        };
        let wildcard = match &trie.wildcard {
            Some(h) => {
                let body = applied(self, h);
                if trie.children.is_empty() {
                    body
                } else {
                    let jk = self.fresh_macro_scope();
                    let jp = self.q(jk, "doWildcard");
                    let unit_arg = self.q_tuple(Vec::new());
                    let call = self.q_app(jp.clone(), vec![unit_arg]);
                    let body2 = handle_children(self, call)?;
                    let hole = self.ds_hole();
                    let unit = self.qg(k, "Unit", "Unit");
                    let b = self.q_binder(hole, unit, None);
                    self.q_have(jp, vec![b], body, true, body2)
                }
            }
            None => handle_children(self, on_fail.clone())?,
        };
        let on_anon = match &trie.exact {
            Some(h) => applied(self, h),
            None => on_fail,
        };
        let is_anon = self.q(k, "item.isAnonymous");
        let mut body = self.ds_if(is_anon, on_anon, wildcard);
        if let Some(p) = trie.proj_fn {
            let add = self.q(k, "item'.addConstInfo");
            let qp = self.quote_name(p);
            let a = self.q_app(add, vec![qp]);
            let hole = self.ds_hole();
            let f = self.ds_fun(vec![hole], body);
            body = self.q_bind(a, f);
        }
        if let Some(s) = trie.struct_ {
            let add = self.q(k, "item.addCompletionInfo");
            let qs = self.quote_name(s);
            let a = self.q_app(add, vec![qs]);
            let hole = self.ds_hole();
            let f = self.ds_fun(vec![hole], body);
            body = self.q_bind(a, f);
        }
        Ok(body)
    }

    /// `makeStringMatcher`: `match discr with cases | _ => on_fail` for a string, as a decision tree of `<`
    /// comparisons ending in `==` chains of at most five.
    fn string_matcher(&mut self, discr: Syntax, mut cases: Vec<(String, Syntax)>, on_fail: Syntax) -> Syntax {
        cases.sort_by(|a, b| a.0.cmp(&b.0));
        self.string_matcher_build(&discr, &cases, &on_fail)
    }

    fn string_matcher_build(&mut self, discr: &Syntax, cases: &[(String, Syntax)], on_fail: &Syntax) -> Syntax {
        if cases.len() <= 5 {
            let mut res = on_fail.clone();
            for (s, body) in cases.iter().rev() {
                let lit = self.ds_str(s);
                let c = self.ds_binop("term_==_", "==", discr.clone(), lit);
                res = self.ds_if(c, body.clone(), res);
            }
            return res;
        }
        let mid = cases.len() / 2;
        let lit = self.ds_str(&cases[mid].0);
        let low = self.string_matcher_build(discr, &cases[..mid], on_fail);
        let high = self.string_matcher_build(discr, &cases[mid..], on_fail);
        let c = self.ds_binop("term_<_", "<", discr.clone(), lit);
        self.ds_if(c, low, high)
    }

    // `ensureEvalTerm` and `ensureEvalExpr`.

    /// `withClassInstDeps` for `EvalTerm`/`EvalExpr` (`cls`): the derivation plan's instances declared in turn.
    /// A plan or command that cannot be made leaves the environment as before (`defEvalConfigItem` ignores it).
    fn ensure_eval_instance(&mut self, cls: Name, vis: &Syntax, kind: &Syntax, ty: Expr) -> R<()> {
        let saved = self.m.save();
        let plan = match self.plan_derivation(cls, ty) {
            Ok(p) => p,
            Err(_) => {
                self.m.restore(saved);
                return Ok(());
            }
        };
        let saved = self.m.save();
        let marks = (self.effects.consts.len(), self.effects.entries.len(), self.new_entries.len());
        // The records made since are logged for Lean code (`pend_entry`).
        let lean_environment = super::lean_meta::environment_checkpoint::<C>();
        for t in plan {
            let k = self.fresh_macro_scope();
            let cmds = match self.mk_eval_instance_cmds(cls, t, k, vis, kind) {
                Ok(c) => c,
                Err(_) => {
                    self.m.restore(saved);
                    super::lean_meta::restore_environment::<C>(&lean_environment, false);
                    self.effects.consts.truncate(marks.0);
                    self.effects.entries.truncate(marks.1);
                    self.new_entries.truncate(marks.2);
                    return Ok(());
                }
            };
            for c in cmds {
                self.q_elab(&c)?;
            }
        }
        Ok(())
    }

    /// `planDerivation`: the types whose `cls` instances would give one for `ty`, by the existing conditional
    /// instances, dependencies first.
    fn plan_derivation(&mut self, cls: Name, ty: Expr) -> R<Vec<Expr>> {
        self.plan_go(cls, Vec::new(), vec![ty], ty)
    }

    fn plan_go(&mut self, cls: Name, plan: Vec<Expr>, processing: Vec<Expr>, ty: Expr) -> R<Vec<Expr>> {
        if plan.contains(&ty) {
            return Ok(plan);
        }
        let goal = self.mk_app_class(cls, ty)?;
        let insts = self.m.instance_candidates(goal)?;
        for (val, order) in insts {
            let saved = self.m.save();
            match self.plan_try_inst(cls, plan.clone(), processing.clone(), goal, val, &order) {
                Ok(p) => return Ok(p),
                Err(_) => self.m.restore(saved),
            }
        }
        let deps = self.eval_extra_deps(ty)?;
        let mut plan = self.plan_use_deps(cls, plan, processing, deps)?;
        plan.push(ty);
        Ok(plan)
    }

    /// `tryInst`.
    fn plan_try_inst(&mut self, cls: Name, plan: Vec<Expr>, processing: Vec<Expr>, goal: Expr, val: Expr, order: &[u32]) -> R<Vec<Expr>> {
        let t = self.m.infer(val)?;
        let (xs, _, body) = self.m.meta_telescope_reducing(t)?;
        if !self.m.is_def_eq(goal, body)? {
            return err("instance does not apply");
        }
        let mut deps = Vec::new();
        for &i in order {
            let x = xs[i as usize];
            let xt = self.m.infer(x)?;
            let xt = self.m.whnf(xt)?;
            let xt = self.m.instantiate_mvars(xt);
            let (h, args) = self.m.st().app_args(xt);
            if self.m.st_ref().const_name(h) == Some(cls) && args.len() == 1 {
                deps.push(args[0]);
            } else {
                let E::MVar(m) = self.m.st_ref().get(x) else { unreachable!("a telescope's metavariable") };
                if !self.synth_inst_core(m)? {
                    return err("instance argument not synthesized");
                }
            }
        }
        for (i, &x) in xs.iter().enumerate() {
            if !order.contains(&(i as u32)) {
                let x = self.m.instantiate_mvars(x);
                if self.m.st_ref().ex.has_any_mvar(x) {
                    return err("instance argument not solved");
                }
            }
        }
        self.plan_use_deps(cls, plan, processing, deps)
    }

    /// `useDepTypes`.
    fn plan_use_deps(&mut self, cls: Name, mut plan: Vec<Expr>, processing: Vec<Expr>, deps: Vec<Expr>) -> R<Vec<Expr>> {
        let deps: Vec<Expr> = deps.into_iter().map(|d| self.m.instantiate_mvars(d)).collect();
        if deps.iter().any(|&d| self.m.st_ref().ex.has_any_mvar(d)) {
            return err("dependency has metavariables");
        }
        let deps: Vec<Expr> = deps.into_iter().filter(|d| !plan.contains(d)).collect();
        if deps.iter().any(|d| processing.contains(d)) {
            return err("cyclic dependency");
        }
        for d in deps {
            let mut p = processing.clone();
            p.push(d);
            plan = self.plan_go(cls, plan, p, d)?;
        }
        Ok(plan)
    }

    /// `getIndType`: the inductive type `ty` names, without universes, parameters or indices, and not nested or
    /// reflexive; with its constructors.
    fn eval_ind_type(&mut self, ty: Expr) -> R<(Name, Vec<Name>)> {
        let w = self.m.with_transparency(Transparency::Reducible, |m| m.whnf(ty))?;
        let E::Const(n, _) = self.m.st_ref().get(w) else { return err("not a constant") };
        let Some(c) = self.m.find(n) else { return err("unknown constant") };
        let crate::env::Kind::Induct { nparams, nindices, ctors, reflexive, nnested, .. } = &c.kind else {
            return err("not an inductive type");
        };
        if !c.lparams.is_empty() || *nparams != 0 || *nindices != 0 {
            return err("has universe parameters, parameters, or indices");
        }
        if *reflexive || *nnested > 0 {
            return err("has unsupported recursion");
        }
        Ok((n, ctors.clone()))
    }

    /// `useCtor`.
    fn eval_use_ctor(&self, ind: Name, ctor: Name) -> bool {
        let names = &self.m.st_ref().names;
        matches!(names.part(ctor), Part::Str(_)) && !names.has_macro_scopes(ctor) && !names.is_private(ctor) && names.prefix(ctor) == ind
    }

    /// `extraDeps`: the types of the constructors' fields, other than the type itself.
    fn eval_extra_deps(&mut self, ty: Expr) -> R<Vec<Expr>> {
        let (ind, ctors) = self.eval_ind_type(ty)?;
        let mut deps = Vec::new();
        for ctor in ctors {
            if !self.eval_use_ctor(ind, ctor) {
                continue;
            }
            let ct = self.m.find(ctor).map(|c| c.ty).ok_or_else(|| Ex::error("unknown constructor"))?;
            let (xs, bis, _) = self.m.meta_telescope_reducing(ct)?;
            if bis.iter().any(|&bi| bi != BI::Default) {
                return err("Every field of the constructor must be explicit");
            }
            for x in xs {
                let xt = self.m.infer(x)?;
                if self.m.st_ref().ex.has_any_mvar(xt) {
                    return err("a field is dependent");
                }
                if xt != ty {
                    deps.push(xt);
                }
            }
        }
        Ok(deps)
    }

    /// The `partial def` evaluating the inductive type `t` and its `EvalTerm` or `EvalExpr` instance (`cls`).
    fn mk_eval_instance_cmds(&mut self, cls: Name, t: Expr, k: u64, vis: &Syntax, kind: &Syntax) -> R<Vec<Syntax>> {
        let term = self.m.st_ref().names.display(cls) == "Lean.Elab.ConfigEval.EvalTerm";
        let (ind, ctors) = self.eval_ind_type(t)?;
        let ind_id = self.ds_cident(ind);
        let ind_c = self.m.st().cnst(ind, &[]);
        let inst_ty = self.mk_app_class(cls, ind_c)?;
        let inst_name = self.base_name_with_suffix("inst", inst_ty)?;
        let inst_name = self.unused_base_name(inst_name)?;
        let def_name = {
            let s = if term { "evalTerm" } else { "evalExpr" };
            self.m.st().names.str(inst_name, s)
        };
        let def_id = Syntax::ident(def_name);
        let (ctor_v, args) = (self.q(k, "ctor"), self.q(k, "args"));
        let mut cases = Vec::new();
        for ctor in ctors {
            if !self.eval_use_ctor(ind, ctor) {
                continue;
            }
            let ct = self.m.find(ctor).map(|c| c.ty).ok_or_else(|| Ex::error("unknown constructor"))?;
            let (xs, _, _) = self.m.meta_telescope_reducing(ct)?;
            let short = self.m.st_ref().names.last_str(ctor).unwrap_or_default().to_string();
            let vs: Vec<Syntax> = xs.iter().map(|_| self.ds_fresh("v")).collect();
            let es: Vec<Syntax> = if term { xs.iter().map(|_| self.ds_fresh("e")).collect() } else { Vec::new() };
            let mut rec = Vec::new();
            for &x in &xs {
                let xt = self.m.infer(x)?;
                let xt = self.m.instantiate_mvars(xt);
                rec.push(xt == t);
            }
            let ctor_id = self.ds_cident(ctor);
            let pure = self.qg(k, "pure", "Pure.pure");
            let qc = self.quote_name(ctor);
            let mut val = if term {
                let expr_const = self.qg(k, "Expr.const", "Lean.Expr.const");
                let nil = self.q_nil();
                let mut expr = self.q_app(expr_const, vec![qc.clone(), nil]);
                for e in &es {
                    let expr_app = self.qg(k, "Expr.app", "Lean.Expr.app");
                    expr = self.q_app(expr_app, vec![expr, e.clone()]);
                }
                let c = self.q_app(ctor_id, vs.clone());
                let tup = self.q_tuple(vec![c, expr]);
                self.q_app(pure, vec![tup])
            } else {
                let c = self.q_app(ctor_id, vs.clone());
                let c = self.ds_paren(c);
                self.q_app(pure, vec![c])
            };
            for i in (0..xs.len()).rev() {
                let f = if rec[i] {
                    def_id.clone()
                } else if term {
                    self.qg(k, "EvalTerm.evalTerm", "Lean.Elab.ConfigEval.EvalTerm.evalTerm")
                } else {
                    self.qg(k, "EvalExpr.evalExpr", "Lean.Elab.ConfigEval.EvalExpr.evalExpr")
                };
                let a = self.q_get_elem(args.clone(), i);
                let call = self.q_app(f, vec![a]);
                let pat = if term { self.q_tuple(vec![vs[i].clone(), es[i].clone()]) } else { vs[i].clone() };
                let lam = self.ds_fun(vec![pat], val);
                val = self.q_bind(call, lam);
            }
            let n = self.ds_num(xs.len() as u64);
            let check = if term {
                let f = self.qg(k, "checkExpectedNumberOfArguments", "Lean.Elab.ConfigEval.EvalTerm.checkExpectedNumberOfArguments");
                self.q_app(f, vec![qc, n, args.clone()])
            } else {
                let size = self.q(k, "args.size");
                let eq = self.ds_binop("term_==_", "==", size, n);
                let eq = self.ds_paren(eq);
                let guard = self.qg(k, "guard", "guard");
                self.q_app(guard, vec![eq])
            };
            val = self.ds_binop("term_*>_", "*>", check, val);
            cases.push((short, val));
        }
        let on_fail = if term {
            self.qg(k, "throwUnsupportedSyntax", "Lean.Elab.throwUnsupportedSyntax")
        } else {
            self.qg(k, "throwUnsupportedExpr", "Lean.Elab.ConfigEval.throwUnsupportedExpr")
        };
        let matcher = self.string_matcher(ctor_v.clone(), cases, on_fail);
        let qi = self.quote_name(ind);
        let lam = self.ds_fun(vec![ctor_v, args], matcher);
        let expr_id = self.qg(k, "Expr", "Lean.Expr");
        let (with_simple, fn_ty) = if term {
            let ws = self.qg(k, "withSimpleEvalStx", "Lean.Elab.ConfigEval.EvalTerm.withSimpleEvalStx");
            let term_t = self.qg(k, "Term", "Lean.Syntax.Term");
            let te = self.qg(k, "TermElabM", "Lean.Elab.Term.TermElabM");
            let prod = self.ds_binop("term_×_", "×", ind_id.clone(), expr_id.clone());
            let prod = self.ds_paren(prod);
            let ret = self.q_app(te, vec![prod]);
            (ws, self.q_arrow(term_t, ret))
        } else {
            let ws = self.qg(k, "withSimpleEvalExpr", "Lean.Elab.ConfigEval.EvalExpr.withSimpleEvalExpr");
            let mm = self.qg(k, "MetaM", "Lean.Meta.MetaM");
            let ret = self.q_app(mm, vec![ind_id.clone()]);
            (ws, self.q_arrow(expr_id, ret))
        };
        let body = self.q_app(with_simple, vec![qi.clone(), lam]);
        let null = Syntax::node(self.k.null, vec![]);
        let mods = self.q_mods(null.clone(), vis.clone(), true);
        let def = self.q_def(mods, def_id.clone(), Vec::new(), fn_ty, body, false);
        // The instance.
        let expr_const = self.qg(k, "Expr.const", "Lean.Expr.const");
        let nil = self.q_nil();
        let ty_expr = self.q_app(expr_const, vec![qi, nil]);
        let (f1, f2) = if term {
            let n1 = self.q(k, "evalTerm");
            let n2 = self.q(k, "typeExpr");
            (self.q_field(n1, Vec::new(), None, def_id), self.q_field(n2, Vec::new(), None, ty_expr))
        } else {
            let n1 = self.q(k, "evalExpr");
            let n2 = self.q(k, "expectedType?");
            let some = self.qg(k, "some", "Option.some");
            let te = self.ds_paren(ty_expr);
            let v = self.q_app(some, vec![te]);
            (self.q_field(n1, Vec::new(), None, def_id), self.q_field(n2, Vec::new(), None, v))
        };
        let cls_id = if term {
            self.qg(k, "EvalTerm", "Lean.Elab.ConfigEval.EvalTerm")
        } else {
            self.qg(k, "EvalExpr", "Lean.Elab.ConfigEval.EvalExpr")
        };
        let it = self.q_app(cls_id, vec![ind_id]);
        let mods = self.q_mods(null, vis.clone(), false);
        let inst = self.q_instance(mods, kind.clone(), Syntax::ident(inst_name), it, vec![f1, f2]);
        Ok(vec![def, inst])
    }
}
