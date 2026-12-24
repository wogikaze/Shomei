//! What the elaborator sees of the parser while it elaborates a command.
//!
//! In Shomei the commands that extend syntax are followed when the file is read (`front`), before elaboration:
//! the elaborator only carries the view.
use crate::name::Name;
use crate::parse::parsers::AliasInfo;
use crate::parse::engine::Scope;
use crate::syntax::Syntax;
use rustc_hash::FxHashMap;
use std::sync::Arc;

/// The declaration ranges of the definitions a syntax command makes: the parser definitions', the category
/// declaration's (with its name), and the other definitions', each a range and a selection, or none.
#[derive(Clone, Default)]
pub struct SyntaxRanges {
    pub parser: Option<(Syntax, Syntax)>,
    pub category: Option<(Name, Syntax, Syntax)>,
    pub other: Option<(Syntax, Syntax)>,
}

/// The parser state a command was parsed in, the parser aliases, and the file's text.
#[derive(Clone)]
pub struct ParserView {
    pub scope: Arc<Scope>,
    pub aliases: Arc<FxHashMap<Name, AliasInfo>>,
    pub src: Arc<str>,
}

impl<C: crate::core::Core> crate::elab::Elab<C> {
    /// Set what the elaborator sees of the parser for the next command.
    pub fn set_parser_view(&mut self, v: ParserView) {
        self.parser_view = Some(v);
    }
}
