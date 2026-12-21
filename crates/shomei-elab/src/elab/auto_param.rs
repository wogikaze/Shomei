//! Auto-param arguments (Lean's `autoParam T tac`): the tactic constant's `Syntax` value, which
//! `evalSyntaxConstant` evaluates, read natively from the terms `quoteAutoTactic` builds it of.
use super::Elab;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::{R, err};
use crate::name::Name;
use crate::syntax::{Node, Pre, Syntax};

/// The constants of `quoteAutoTactic`'s terms and of the `ToExpr` instances it uses.
struct Quote {
    node: Name,
    atom: Name,
    mk_atom: Name,
    ident: Name,
    missing: Name,
    anonymous: Name,
    str: Name,
    num: Name,
    mk_str: Name,
    mk_num: Name,
    mk_str_n: Vec<Name>,
    array_empty: Name,
    array_push: Name,
    nil: Name,
    cons: Name,
    namespace: Name,
    decl: Name,
    of_nat: Name,
}

impl<C: Core> Elab<C> {
    /// Lean's `evalSyntaxConstant`: the `Syntax` the closed constant `c` evaluates to.
    pub(super) fn eval_syntax_constant(&mut self, c: Name) -> R<Syntax> {
        let Some(v) = self.m.find(c).and_then(|k| self.m.const_value(k)) else {
            return err(format!("auto-param tactic `{}` is not a definition", self.m.st_ref().names.display(c)));
        };
        let names = &mut self.m.st().names;
        let q = Quote {
            node: names.of("Lean.Syntax.node"),
            atom: names.of("Lean.Syntax.atom"),
            mk_atom: names.of("Lean.mkAtom"),
            ident: names.of("Lean.Syntax.ident"),
            missing: names.of("Lean.Syntax.missing"),
            anonymous: names.of("Lean.Name.anonymous"),
            str: names.of("Lean.Name.str"),
            num: names.of("Lean.Name.num"),
            mk_str: names.of("Lean.Name.mkStr"),
            mk_num: names.of("Lean.Name.mkNum"),
            mk_str_n: (1..=8).map(|i| names.of(&format!("Lean.Name.mkStr{i}"))).collect(),
            array_empty: names.of("Array.empty"),
            array_push: names.of("Array.push"),
            nil: names.of("List.nil"),
            cons: names.of("List.cons"),
            namespace: names.of("Lean.Syntax.Preresolved.namespace"),
            decl: names.of("Lean.Syntax.Preresolved.decl"),
            of_nat: names.of("OfNat.ofNat"),
        };
        self.quoted_syntax(&q, v)
    }

    /// The head constant of `e` and its arguments.
    fn quoted_app(&self, e: Expr) -> R<(Name, Vec<Expr>)> {
        let (f, args) = self.m.st_ref().app_args(e);
        match self.m.st_ref().const_name(f) {
            Some(c) => Ok((c, args.to_vec())),
            None => err("auto-param tactic value is not a quoted Syntax term"),
        }
    }

    fn unexpected<T>(&self, what: &str, c: Name) -> R<T> {
        err(format!("auto-param tactic value has `{}` where {what} is expected", self.m.st_ref().names.display(c)))
    }

    fn quoted_syntax(&mut self, q: &Quote, e: Expr) -> R<Syntax> {
        let (c, a) = self.quoted_app(e)?;
        if c == q.node && a.len() == 3 {
            let kind = self.quoted_name(q, a[1])?;
            let mut args = Vec::new();
            for x in self.quoted_array(q, a[2])? {
                args.push(self.quoted_syntax(q, x)?);
            }
            Ok(Syntax::node(kind, args))
        } else if c == q.mk_atom && a.len() == 1 || c == q.atom && a.len() == 2 {
            let s = self.quoted_string(a[a.len() - 1])?;
            Ok(Syntax::atom(&s))
        } else if c == q.ident && a.len() == 4 {
            let n = self.quoted_name(q, a[2])?;
            let mut pre = Vec::new();
            for p in self.quoted_list(q, a[3])? {
                pre.push(self.quoted_preresolved(q, p)?);
            }
            Ok(Syntax::of_node(Node::Ident(n, pre)))
        } else if c == q.missing {
            Ok(Syntax::missing())
        } else {
            self.unexpected("a Syntax", c)
        }
    }

    fn quoted_preresolved(&mut self, q: &Quote, e: Expr) -> R<Pre> {
        let (c, a) = self.quoted_app(e)?;
        if c == q.namespace && a.len() == 1 {
            Ok(Pre::Namespace(self.quoted_name(q, a[0])?))
        } else if c == q.decl && a.len() == 2 {
            let d = self.quoted_name(q, a[0])?;
            let mut fs = Vec::new();
            for f in self.quoted_list(q, a[1])? {
                fs.push(self.quoted_string(f)?.into());
            }
            Ok(Pre::Decl(d, fs))
        } else {
            self.unexpected("a preresolved name", c)
        }
    }

    /// `ToExpr Name`: `Name.mkStr1` … `Name.mkStr8` of strings, else a `Name.mkStr`/`Name.mkNum` chain.
    fn quoted_name(&mut self, q: &Quote, e: Expr) -> R<Name> {
        let (c, a) = self.quoted_app(e)?;
        if c == q.anonymous {
            Ok(Name::ANON)
        } else if (c == q.str || c == q.mk_str) && a.len() == 2 {
            let p = self.quoted_name(q, a[0])?;
            let s = self.quoted_string(a[1])?;
            Ok(self.m.st().names.str(p, &s))
        } else if (c == q.num || c == q.mk_num) && a.len() == 2 {
            let p = self.quoted_name(q, a[0])?;
            let i = self.quoted_nat(q, a[1])?;
            Ok(self.m.st().names.num(p, i))
        } else if let Some(i) = q.mk_str_n.iter().position(|&m| m == c)
            && a.len() == i + 1
        {
            let mut n = Name::ANON;
            for &s in &a {
                let s = self.quoted_string(s)?;
                n = self.m.st().names.str(n, &s);
            }
            Ok(n)
        } else {
            self.unexpected("a name", c)
        }
    }

    /// `ToExpr Nat`: a literal, or `OfNat.ofNat Nat n _` of one.
    fn quoted_nat(&self, q: &Quote, e: Expr) -> R<u64> {
        let st = self.m.st_ref();
        let (f, a) = st.app_args(e);
        let lit = if st.const_name(f) == Some(q.of_nat) && a.len() == 3 { a[1] } else { e };
        match st.get(lit) {
            E::Nat(i) => Ok(i),
            _ => err("auto-param tactic value has a natural number that is not a literal"),
        }
    }

    fn quoted_string(&self, e: Expr) -> R<String> {
        match self.m.st_ref().get(e) {
            E::Str(i) => Ok(self.m.st_ref().ex.strs[i as usize].to_string()),
            _ => err("auto-param tactic value has a string that is not a literal"),
        }
    }

    /// `Array.push (… (Array.push (Array.empty T) x₁) …) xₙ`.
    fn quoted_array(&self, q: &Quote, e: Expr) -> R<Vec<Expr>> {
        let (c, a) = self.quoted_app(e)?;
        if c == q.array_empty && a.len() == 1 {
            Ok(Vec::new())
        } else if c == q.array_push && a.len() == 3 {
            let mut xs = self.quoted_array(q, a[1])?;
            xs.push(a[2]);
            Ok(xs)
        } else {
            self.unexpected("an array", c)
        }
    }

    fn quoted_list(&self, q: &Quote, mut e: Expr) -> R<Vec<Expr>> {
        let mut out = Vec::new();
        loop {
            let (c, a) = self.quoted_app(e)?;
            if c == q.nil {
                return Ok(out);
            }
            if c != q.cons || a.len() != 3 {
                return self.unexpected("a list", c);
            }
            out.push(a[1]);
            e = a[2];
        }
    }
}

impl<C: Core> Elab<C> {
    /// Lean's `declareTacticSyntax` under the name `name`: the definition `name : Lean.Syntax` of the tactic's
    /// quotation (`quoteAutoTactic`), with opaque hints, a constant of the module.
    pub(super) fn declare_tactic_syntax(&mut self, tactic: &Syntax, name: Name, exported: crate::modules::Exported) -> R<()> {
        let value = self.quote_auto_tactic(tactic)?;
        let ty = self.cnst_named("Lean.Syntax", &[]);
        let c = crate::env::Const { name, lparams: Vec::new(), ty, kind: crate::env::Kind::Def { value, hints: crate::env::Hints::Opaque, all: crate::env::Block::Alone, partial: false }, unsafe_: false };
        self.add_derived(c, exported, &[])?;
        self.fork_on_add(super::decl::AuxKind::Def(crate::env::Hints::Opaque), false);
        // `declareTacticSyntax`: the tactic's syntax is `meta`.
        self.mark_meta(name);
        self.compile_published(&[name])
    }

    /// `declareTacticSyntax` of a binder's tactic (under a fresh macro scope, named by `mkAuxDeclName `_auto`), an
    /// auxiliary declaration of the command.
    pub(super) fn declare_binder_tactic(&mut self, tactic: &Syntax) -> R<Name> {
        self.fresh_macro_scope();
        let name = self.mk_aux_decl_name("_auto");
        self.declare_tactic_syntax_aux(tactic, name)?;
        Ok(name)
    }

    /// `declareTacticSyntax` within a declaration: `tactic`'s syntax as the auxiliary definition `name`.
    fn declare_tactic_syntax_aux(&mut self, tactic: &Syntax, name: Name) -> R<()> {
        let value = self.quote_auto_tactic(tactic)?;
        let ty = self.cnst_named("Lean.Syntax", &[]);
        let kind = super::decl::AuxKind::Def(crate::env::Hints::Opaque);
        let exported = self.aux_export(name, kind);
        self.add_aux_decl(super::decl::AuxDecl { name, lparams: Vec::new(), ty, value, kind, exported, unsafe_: false, partial: false, check_limit: None, kernel_replacement: None, all: crate::env::Block::Alone }, None, None)?;
        // `declareTacticSyntax`: the tactic's syntax is `meta`.
        self.mark_meta(name);
        self.fork_on_add(kind, true);
        self.compile_later(&[name]);
        Ok(())
    }

    /// Lean's `quoteAutoTactic`: the term that builds `stx` without source information.
    fn quote_auto_tactic(&mut self, stx: &Syntax) -> R<Expr> {
        match &*stx.0 {
            Node::Ident(val, pre) => {
                let none = self.cnst_named("Lean.SourceInfo.none", &[]);
                let raw = self.m.st_ref().names.display(*val);
                let raw = self.quoted_str_lit(&raw);
                let raw = self.app_named("String.toRawSubstring", &[], &[raw]);
                let v = self.name_to_expr(*val);
                let mut items = Vec::new();
                for p in pre {
                    items.push(match p {
                        Pre::Namespace(ns) => {
                            let ns = self.name_to_expr(*ns);
                            self.app_named("Lean.Syntax.Preresolved.namespace", &[], &[ns])
                        }
                        Pre::Decl(d, fields) => {
                            let d = self.name_to_expr(*d);
                            let fs: Vec<Expr> = fields.iter().map(|f| self.quoted_str_lit(f)).collect();
                            let string = self.cnst_named("String", &[]);
                            let fs = self.list_to_expr(string, &fs);
                            self.app_named("Lean.Syntax.Preresolved.decl", &[], &[d, fs])
                        }
                    });
                }
                let pre_ty = self.cnst_named("Lean.Syntax.Preresolved", &[]);
                let pre = self.list_to_expr(pre_ty, &items);
                Ok(self.app_named("Lean.Syntax.ident", &[], &[none, raw, v, pre]))
            }
            Node::Node(k, args) => {
                if self.is_antiquot(stx) {
                    return err("invalid auto tactic, antiquotation is not allowed");
                }
                let ty = self.cnst_named("Lean.Syntax", &[]);
                let z = crate::level::LevelStore::ZERO;
                let mut quoted = self.app_named("Array.empty", &[z], &[ty]);
                for a in args {
                    let q = self.quote_auto_tactic(a)?;
                    quoted = self.app_named("Array.push", &[z], &[ty, quoted, q]);
                }
                let none = self.cnst_named("Lean.SourceInfo.none", &[]);
                let k = self.name_to_expr(*k);
                Ok(self.app_named("Lean.Syntax.node", &[], &[none, k, quoted]))
            }
            Node::Atom(val) => {
                let s = self.quoted_str_lit(val);
                Ok(self.app_named("Lean.mkAtom", &[], &[s]))
            }
            Node::Missing => err("invalid auto tactic, tactic is missing"),
        }
    }

    /// `ToExpr (List α)` at universe 0: `List.cons α x (… (List.nil α))`.
    fn list_to_expr(&mut self, ty: Expr, xs: &[Expr]) -> Expr {
        let z = crate::level::LevelStore::ZERO;
        let mut e = self.app_named("List.nil", &[z], &[ty]);
        for &x in xs.iter().rev() {
            e = self.app_named("List.cons", &[z], &[ty, x, e]);
        }
        e
    }

    fn quoted_str_lit(&mut self, s: &str) -> Expr {
        let i = self.m.st().ex.strs.intern(s.into());
        self.m.st().mk(E::Str(i))
    }

    fn app_named(&mut self, f: &str, us: &[crate::level::Level], args: &[Expr]) -> Expr {
        let f = self.cnst_named(f, us);
        self.m.st().apps(f, args)
    }
}
