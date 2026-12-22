//! What the commands that extend syntax (`crate::elab::syntax_cmds`) need of
//! their surroundings, given from a file being read: no term is elaborated,
//! and the definitions Lean makes for macros and elaborators are not made.
use super::{Note, Reading};
use crate::elab::syntax_cmds::{Definition, Error, Host, Out, R};
use crate::env::{Const, Hints, Store};
use crate::modules::Exported;
use crate::name::Name;
use crate::parse::engine::Scope;
use crate::parse::parsers::AliasInfo;
use crate::parse::stx::Stx;
use crate::syntax::{Node, Syntax};

pub(super) struct CmdHost<'r, 'a, 'b> {
    pub r: &'r mut Reading<'a, 'b>,
}

impl CmdHost<'_, '_, '_> {
    fn kind_name(&self, stx: &Stx) -> String {
        stx.node_kind().map(|k| self.r.fs.st.names.display(k)).unwrap_or_default()
    }

    fn num(&self, value: u64) -> Stx {
        let num = self.r.fs.st.names.of("num");
        Stx::node(num, vec![Stx::Atom(crate::parse::stx::Info::None, value.to_string().into())])
    }

    /// The value of a precedence or priority, for the arithmetic of `prec + 1`.
    fn number(&mut self, stx: &Stx) -> Option<u64> {
        let mut stx = stx.clone();
        for _ in 0..64 {
            if self.kind_name(&stx) == "num" {
                let Stx::Atom(_, text) = stx.args().first()? else { return None };
                return crate::elab::syntax_cmds::decode_nat_lit(text);
            }
            stx = self.expand_macro(&stx)?.ok()?;
        }
        None
    }

    /// Lean's own macros of the categories `prec` and `prio` (`Init.Prelude`, `Init.Meta`): the commands that
    /// extend syntax evaluate precedences and priorities with them.
    fn builtin_macro(&mut self, stx: &Stx) -> Option<Stx> {
        let arg = |i: usize| stx.args().get(i).cloned().unwrap_or(Stx::Missing);
        Some(match self.kind_name(stx).as_str() {
            "precMax" => self.num(1024),
            "precArg" => self.num(1023),
            "precLead" => self.num(1022),
            "precMin" => self.num(10),
            "precMin1" => self.num(11),
            "prioDefault" => self.num(1000),
            "prioLow" => self.num(100),
            "prioMid" => self.num(500),
            "prioHigh" => self.num(10000),
            "prec(_)" | "prio(_)" => arg(1),
            "Lean.Parser.Syntax.addPrec" | "Lean.Parser.Syntax.addPrio" => {
                let (a, b) = (self.number(&arg(0))?, self.number(&arg(2))?);
                self.num(a + b)
            }
            "Lean.Parser.Syntax.subPrec" | "Lean.Parser.Syntax.subPrio" => {
                let (a, b) = (self.number(&arg(0))?, self.number(&arg(2))?);
                self.num(a.saturating_sub(b))
            }
            _ => return None,
        })
    }
}

impl Host for CmdHost<'_, '_, '_> {
    fn st(&mut self) -> &mut Store {
        self.r.fs.st
    }
    fn st_ref(&self) -> &Store {
        self.r.fs.st
    }
    fn find(&self, n: Name) -> Option<&Const> {
        self.r.fs.env.get_eager(n)
    }
    fn finish_syntax(&mut self, out: &mut Out) -> R<()> {
        self.r.apply(std::mem::take(out));
        Ok(())
    }
    fn namespace(&self) -> Name {
        self.r.fs.frame().ns
    }
    fn module(&self) -> Name {
        self.r.fs.module
    }
    fn parser_scope(&self) -> &Scope {
        self.r.fe.scope()
    }
    fn resolve_global(&mut self, id: Name) -> Vec<(Name, Vec<String>)> {
        let opens = self.r.fs.frame().opens.clone();
        let found = self.r.fs.resolve_quoted(id, opens);
        found.into_iter().map(|(n, fields)| (n, fields.iter().map(|f| self.r.fs.st.names.display(*f)).collect())).collect()
    }
    fn resolve_parser_name(&mut self, id: Name) -> Vec<(Name, Vec<String>)> {
        let found = self.r.fs.resolve_parser(id);
        found.into_iter().map(|(n, fields)| (n, fields.iter().map(|f| self.r.fs.st.names.display(*f)).collect())).collect()
    }
    fn find_parser(&self, n: Name) -> Option<&Const> {
        // A parser is read from its declaration whatever the file may see of the declaration: a name that
        // resolved to it is enough.
        let fs = &self.r.fs;
        fs.env.get_eager(n).or_else(|| fs.full.get_eager(n))
    }
    fn resolve_namespace(&mut self, id: Name) -> Vec<Name> {
        self.r.fs.resolve_namespace(id)
    }
    fn section_var_uid(&self, _: Name) -> Option<Name> {
        // The section's variables are the elaborator's.
        None
    }
    fn source(&self) -> &str {
        &self.r.fs.text
    }
    fn log_error(&mut self, reference: &Syntax, message: String) -> R<()> {
        let pos = reference.head_pos().unwrap_or(self.r.fs.command_pos);
        self.r.fs.notes.push(Note::Syntax { pos, message });
        Ok(())
    }
    fn fresh_name(&mut self, base: &str) -> Name {
        self.r.fs.fresh_name(base)
    }
    fn quoted_name(&mut self, base: &str) -> Name {
        self.r.fs.fresh_name(base)
    }
    fn take_macro_scopes(&mut self, _: usize) {
        // The scopes Lean's elaboration of the generated commands takes number its hygienic names.  The numbers
        // are not compared (a hygienic name is compared by the name it was made from), and are not followed here.
    }
    fn take_section_variable_scopes(&mut self) {}
    type DeclContext = ();
    fn enter_decl_context(&mut self, _: Name) {}
    fn leave_decl_context(&mut self, _: ()) {}
    fn quot_vars(&mut self) -> [Name; 3] {
        ["info", "scp", "quotCtx"].map(|base| self.r.fs.fresh_name(base))
    }
    fn hygiene(&self) -> bool {
        self.r.fs.frame().hygiene
    }
    fn is_node_kind(&self, n: Name) -> bool {
        self.r.fe.scope().kinds.contains(&n)
    }
    fn elab_value(&mut self, _: &Syntax, _: Name, _: Name, _: &Stx) -> R<Definition> {
        // The definitions of macros and elaborators are code, which is neither made nor run.
        Ok(Definition::default())
    }
    fn decl_export(&self, _: &Const, _: &Stx) -> Exported {
        Exported::AsIs
    }
    fn regular_hints(&self, _: crate::expr::Expr) -> Hints {
        // Parser descriptions are read, not unfolded.
        Hints::Regular(1)
    }
    fn expand_macro(&mut self, stx: &Stx) -> Option<R<Stx>> {
        if let Some(expansion) = self.builtin_macro(stx) {
            return Some(Ok(expansion));
        }
        let kind = stx.node_kind()?;
        let defs = self.r.fs.macros.of_kind(kind);
        let syntax = stx.to_syntax();
        let fs = &mut self.r.fs;
        match super::macros::expand_with(&mut fs.st.names, &defs, &syntax, &mut fs.scopes) {
            super::macros::Expansion::To(expansion) => Some(Ok(expansion.to_stx())),
            super::macros::Expansion::Opaque(decl) => {
                Some(Err(Error::from(format!("the macro {} is code, which does not run here", fs.st.names.display(decl)))))
            }
            super::macros::Expansion::None | super::macros::Expansion::Declined => None,
        }
    }
    fn alias(&self, n: Name) -> Option<AliasInfo> {
        self.r.ps.alias_info.get(&n).copied()
    }
    fn set_exporting(&mut self, exporting: bool) -> bool {
        std::mem::replace(&mut self.r.fs.exporting, exporting)
    }
    fn scope_public(&self) -> bool {
        self.r.fs.frame().public
    }
    fn record_extra_mod_use_from_decl(&mut self, _: Name, _: bool) -> R<()> {
        Ok(())
    }
    fn precheck_notation(&mut self, _: &Stx, _: bool) -> R<()> {
        // The precheck warns about identifiers that resolve to nothing; it rejects no notation that Lean made.
        Ok(())
    }
    fn has_cdot(&self, stx: &Stx) -> bool {
        fn go(stx: &Syntax) -> bool {
            match &*stx.0 {
                Node::Atom(text) => &**text == "·",
                Node::Node(_, args) => args.iter().any(go),
                _ => false,
            }
        }
        go(&stx.to_syntax())
    }
    fn expand_cdot(&mut self, _: &Stx, _: Option<Name>) -> R<Option<Stx>> {
        // `·` is expanded where the term is elaborated.
        Ok(None)
    }
}
