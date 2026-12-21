//! Lean's `MessageData` for messages the native elaborator makes: text, terms, goals and names composed as Lean
//! composes them, rendered by Lean's pretty printer (`Leap.NativeMsg.toMessageData`) in the message's local context
//! when the message is logged or raised.
use crate::expr::Expr;
use crate::name::Name;

#[derive(Clone, Debug)]
pub enum MsgData {
    /// `MessageData.ofFormat` of a string.
    Text(String),
    /// `MessageData.ofExpr`.
    Expr(Expr),
    /// `MessageData.ofLevel`.
    Level(crate::level::Level),
    /// `MessageData.ofList` over universe levels.
    LevelList(Vec<crate::level::Level>),
    /// A failed or stuck universe constraint and the equality that produced it.
    UniverseConstraint { entry: super::Postponed, stuck: bool, roots: Vec<Expr> },
    /// `MessageData.ofGoal` of a metavariable.
    Goal(u32),
    /// `MessageData.ofConstName`.
    ConstName(Name),
    /// `MessageData.ofName`.
    Name(Name),
    /// `Format.line`.
    Line,
    /// `MessageData.nest`.
    Nest(u32, Box<MsgData>),
    /// `++` of the parts in order.
    Compose(Vec<MsgData>),
    /// `indentExpr`.
    Indent(Expr),
    /// `inlineExpr`.
    InlineExpr(Expr),
    /// `inlineExprTrailing`.
    InlineExprTrailing(Expr),
    /// `mkHasTypeButIsExpectedMsg actual expected`.
    HasTypeButIsExpected(Expr, Expr),
    /// A pair of indented terms with `addPPExplicitToExposeDiff` applied when rendered.
    ExprDiff { before: &'static str, lhs: Expr, between: &'static str, rhs: Expr, disable_smart_unfolding: bool },
    /// `MessageData.note` of the parts composed.
    Note(Vec<MsgData>),
    /// `MessageData.hint'`.
    Hint(String),
    ExprArray(Vec<Expr>),
    ExprList(Vec<Expr>),
    /// An error message that already owns its local context.
    Captured(super::ErrMsg),
    /// `MessageData.tagged`.
    Tagged(Name, Box<MsgData>),
    /// An array of optional expression arguments.
    OptionalExprArray(Vec<Option<Expr>>),
    /// Syntax formatted by Lean with the command's pretty-printing context.
    Syntax(crate::syntax::Syntax),
    /// The hint for an auto-bound identifier used with an incompatible type.
    AutoImplicitFailure { name: Name, expected: &'static str },
}

impl From<&str> for MsgData {
    fn from(s: &str) -> MsgData {
        MsgData::Text(s.into())
    }
}

impl From<String> for MsgData {
    fn from(s: String) -> MsgData {
        MsgData::Text(s)
    }
}

impl From<Expr> for MsgData {
    fn from(e: Expr) -> MsgData {
        MsgData::Expr(e)
    }
}

/// The value of an `Option`, else `Ok(None)` from the enclosing function, which returns `R<Option<_>>`.
#[macro_export]
macro_rules! or_none {
    ($e:expr) => {
        match $e {
            Some(v) => v,
            None => return Ok(None),
        }
    };
}

/// `m!"…"`: the parts composed in order, each converted with `MsgData::from`.
#[macro_export]
macro_rules! md {
    ($($part:expr),* $(,)?) => {
        $crate::meta::msg_data::MsgData::Compose(vec![$($crate::meta::msg_data::MsgData::from($part)),*])
    };
}

impl MsgData {
    /// Lean's `goalsToMessageData`.
    pub fn goals(goals: &[u32]) -> MsgData {
        let mut parts = Vec::new();
        for (i, &goal) in goals.iter().enumerate() {
            if i != 0 {
                parts.push(MsgData::from("\n\n"));
            }
            parts.push(MsgData::Goal(goal));
        }
        MsgData::Compose(parts)
    }

    /// `indentD m`: `m` on a new line, indented by 2.
    pub fn indent_d(m: impl Into<MsgData>) -> MsgData {
        MsgData::Nest(2, Box::new(MsgData::Compose(vec![MsgData::Line, m.into()])))
    }

    /// `indentExpr e`.
    pub fn indent_expr(e: Expr) -> MsgData {
        MsgData::Indent(e)
    }

    /// `MessageData.andList xs`.
    pub fn and_list(mut xs: Vec<MsgData>) -> MsgData {
        match xs.len() {
            0 => MsgData::from("– none –"),
            1 => xs.pop().unwrap(),
            2 => {
                let b = xs.pop().unwrap();
                let a = xs.pop().unwrap();
                MsgData::Compose(vec![a, MsgData::from(" and "), b])
            }
            _ => {
                let last = xs.pop().unwrap();
                let mut parts = Vec::with_capacity(2 * xs.len() + 1);
                for (i, x) in xs.into_iter().enumerate() {
                    if i > 0 { parts.push(MsgData::from(", ")); }
                    parts.push(x);
                }
                parts.push(MsgData::from(", and "));
                parts.push(last);
                MsgData::Compose(parts)
            }
        }
    }

    /// `MessageData.note m`.
    pub fn note(m: impl Into<MsgData>) -> MsgData {
        MsgData::Note(vec![m.into()])
    }

    /// `MessageData.tagWithErrorName self name`: the message tagged with `kindOfErrorName name`
    /// (`name ++ "_namedError"`), which Lean renders as `error(name)`.
    pub fn tag_with_error_name(self, names: &mut crate::name::Names, name: &str) -> MsgData {
        let name = names.of(name);
        MsgData::Tagged(names.str(name, "_namedError"), Box::new(self))
    }

    /// `MessageData.composePreservingKind self other`: `self ++ other`, inside `self`'s tag.
    pub fn compose_preserving_kind(self, other: MsgData) -> MsgData {
        match self {
            MsgData::Tagged(tag, m) => MsgData::Tagged(tag, Box::new(MsgData::Compose(vec![*m, other]))),
            m => MsgData::Compose(vec![m, other]),
        }
    }

    /// `MessageData.hasTag p`: whether a tag of the message (through compositions, nesting and tags) satisfies `p`.
    pub fn has_tag(&self, p: &mut impl FnMut(Name) -> bool) -> bool {
        match self {
            MsgData::Nest(_, m) => m.has_tag(p),
            MsgData::Compose(ms) | MsgData::Note(ms) => ms.iter().any(|m| m.has_tag(p)),
            MsgData::Tagged(n, m) => p(*n) || m.has_tag(p),
            _ => false,
        }
    }

    /// `mkTacticExMsg tactic goal msg`.
    pub fn tactic_ex(tactic: &str, goal: u32, msg: MsgData) -> MsgData {
        MsgData::Compose(vec![MsgData::Text(format!("Tactic `{tactic}` failed: ")), msg, MsgData::from("\n\n"), MsgData::Goal(goal)])
    }

    /// The terms the message mentions (goals as their metavariables), which Lean's metavariable context must have.
    pub fn roots(&self, st: &mut crate::env::Store, out: &mut Vec<Expr>) {
        match self {
            MsgData::Expr(e) | MsgData::InlineExpr(e) | MsgData::InlineExprTrailing(e) | MsgData::Indent(e) => out.push(*e),
            MsgData::Level(l) => out.push(st.sort(*l)),
            MsgData::LevelList(ls) => out.extend(ls.iter().map(|&l| st.sort(l))),
            MsgData::UniverseConstraint { roots, .. } => out.extend(roots),
            MsgData::HasTypeButIsExpected(a, b) => out.extend([*a, *b]),
            MsgData::ExprDiff { lhs, rhs, .. } => out.extend([*lhs, *rhs]),
            MsgData::Goal(g) => out.push(st.mvar(*g)),
            MsgData::ExprArray(es) | MsgData::ExprList(es) => out.extend(es),
            MsgData::OptionalExprArray(es) => out.extend(es.iter().flatten()),
            MsgData::Nest(_, m) | MsgData::Tagged(_, m) => m.roots(st, out),
            MsgData::Compose(ms) | MsgData::Note(ms) => ms.iter().for_each(|m| m.roots(st, out)),
            MsgData::Text(_) | MsgData::ConstName(_) | MsgData::Name(_) | MsgData::Line | MsgData::Hint(_) | MsgData::Captured(_) | MsgData::Syntax(_) | MsgData::AutoImplicitFailure { .. } => {}
        }
    }

    /// Call `f` on each captured message.
    pub fn for_each_captured(&self, f: &mut impl FnMut(&super::ErrMsg)) {
        match self {
            MsgData::Captured(msg) => f(msg),
            MsgData::Nest(_, m) | MsgData::Tagged(_, m) => m.for_each_captured(f),
            MsgData::Compose(ms) | MsgData::Note(ms) => ms.iter().for_each(|m| m.for_each_captured(f)),
            _ => {}
        }
    }

    pub(crate) fn has_lean_universe_context(&self) -> bool {
        match self {
            MsgData::UniverseConstraint { entry, .. } => matches!(
                entry.origin.as_ref(),
                super::PostponedOrigin::Lean { .. },
            ),
            MsgData::Nest(_, m) | MsgData::Tagged(_, m) => m.has_lean_universe_context(),
            MsgData::Compose(ms) | MsgData::Note(ms) => ms.iter().any(MsgData::has_lean_universe_context),
            _ => false,
        }
    }

    /// The engine's rendering, for its own error matching and debugging: terms shown by `show`.
    pub fn render(&self, show: &mut impl FnMut(Expr) -> String, st: &crate::env::Store, out: &mut String) {
        let names = &st.names;
        match self {
            MsgData::Text(s) => out.push_str(s),
            MsgData::Captured(msg) => out.push_str(msg.formatted().expect("a captured message is formatted before rendering (`Elab::msg`)")),
            MsgData::Expr(e) => out.push_str(&show(*e)),
            MsgData::Level(l) => out.push_str(&st.lv.display(names, *l)),
            MsgData::LevelList(ls) => {
                out.push('[');
                for (i, &l) in ls.iter().enumerate() {
                    if i != 0 {
                        out.push_str(", ");
                    }
                    out.push_str(&st.lv.display(names, l));
                }
                out.push(']');
            }
            MsgData::UniverseConstraint { entry, stuck, .. } => {
                let header = if *stuck { "stuck at solving" } else { "failed to solve" };
                let lhs = st.lv.display(names, entry.lhs);
                let rhs = st.lv.display(names, entry.rhs);
                out.push_str(&format!("{header} universe constraint\n  {lhs} =?= {rhs}"));
            }
            MsgData::InlineExpr(e) => {
                out.push_str(" `");
                out.push_str(&show(*e));
                out.push_str("` ");
            }
            MsgData::InlineExprTrailing(e) => {
                out.push_str(" `");
                out.push_str(&show(*e));
                out.push('`');
            }
            MsgData::Goal(g) => out.push_str(&format!("?{g}")),
            MsgData::ConstName(n) | MsgData::Name(n) => out.push_str(&names.display(*n)),
            MsgData::Line => out.push('\n'),
            MsgData::Nest(k, m) => {
                let mut inner = String::new();
                m.render(show, st, &mut inner);
                out.push_str(&inner.replace('\n', &format!("\n{}", " ".repeat(*k as usize))));
            }
            MsgData::Compose(ms) => ms.iter().for_each(|m| m.render(show, st, out)),
            MsgData::Indent(e) => {
                out.push_str("\n  ");
                out.push_str(&show(*e));
            }
            MsgData::HasTypeButIsExpected(a, b) => {
                out.push_str(&format!("has type\n  {}\nbut is expected to have type\n  {}", show(*a), show(*b)));
            }
            MsgData::ExprDiff { before, lhs, between, rhs, .. } => {
                out.push_str(before);
                out.push_str("\n  ");
                out.push_str(&show(*lhs));
                out.push_str(between);
                out.push_str("\n  ");
                out.push_str(&show(*rhs));
            }
            MsgData::Note(ms) => {
                out.push_str("\n\nNote: ");
                ms.iter().for_each(|m| m.render(show, st, out));
            }
            MsgData::Hint(s) => {
                out.push_str("\n\nHint: ");
                out.push_str(s);
            }
            MsgData::Tagged(_, m) => m.render(show, st, out),
            MsgData::ExprArray(es) => {
                out.push('#');
                render_array(es.iter().map(|&e| Some(e)), show, out);
            }
            MsgData::ExprList(es) => render_array(es.iter().copied().map(Some), show, out),
            MsgData::OptionalExprArray(es) => render_array(es.iter().copied(), show, out),
            MsgData::Syntax(stx) => out.push_str(&stx.text(names)),
            MsgData::AutoImplicitFailure { name, expected } => {
                out.push_str(&format!("\n\nHint: The auto-bound identifier `{}` cannot have type {expected}.", names.display(*name)));
            }
        }
    }
}

fn render_array(es: impl Iterator<Item = Option<Expr>>, show: &mut impl FnMut(Expr) -> String, out: &mut String) {
    out.push('[');
    for (i, e) in es.enumerate() {
        if i != 0 { out.push_str(", "); }
        match e {
            Some(e) => out.push_str(&show(e)),
            None => out.push_str("<not-available>"),
        }
    }
    out.push(']');
}
