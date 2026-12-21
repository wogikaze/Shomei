//! Source edits for missing structure instance fields (Lean.Elab.Term.StructInst.mkMissingFieldsHint).
use crate::core::Core;
use crate::expr::Expr;
use crate::meta::{ErrMsg, HintSuggestion, R};
use crate::name::Name;
use crate::pretty::format::Format;
use crate::syntax::{Info, Syntax};

use crate::elab::{Elab, lean_meta};

struct Layout {
    pos: u32,
    column: usize,
    indent: usize,
    comma_style: bool,
    before: Format,
    after: Format,
}

/// Line identity and LSP column. Syntax and edit positions stay in UTF-8 bytes.
fn location(source: &str, pos: u32) -> Option<(usize, usize)> {
    let prefix = source.get(..pos as usize)?;
    let line = prefix.rfind('\n').map_or(0, |i| i + 1);
    Some((line, prefix[line..].encode_utf16().count()))
}

fn comma_style(source: &str, raw: &[Syntax], comma: Option<Name>) -> bool {
    if raw.len() < 3 { return false; }
    let sep = (raw.len() - 1) / 2 * 2 - 1;
    if raw[sep].atom_val() != Some(",") && Some(raw[sep].kind()) != comma { return false; }
    let position = |s: &Syntax| location(source, s.head_pos()?);
    let (Some(prev), Some(last)) = (position(&raw[sep - 1]), position(&raw[sep + 1])) else { return false };
    raw[sep + 1].tail_end().is_some() && (prev.0 == last.0 || last.1 < prev.1)
}

/// An empty line immediately after the leader, with room to insert fields before the closing line.
fn blank_line_position(source: &str, tail: u32, closing_line: usize, indent: usize) -> Option<u32> {
    let tail = tail as usize;
    let between = source.get(tail..closing_line)?;
    let (first, rest) = between.split_once('\n')?;
    let (blank, _) = rest.split_once('\n')?;
    let whitespace = |c| matches!(c, ' ' | '\t' | '\r' | '\n');
    if !first.chars().chain(blank.chars()).all(whitespace) { return None; }
    // Whitespace in a Lean source file is ASCII, so byte and character offsets coincide here.
    Some((tail + first.len() + 1 + indent.min(blank.len())) as u32)
}

impl Layout {
    fn from_syntax(stx: &Syntax, source: &str, struct_inst: Name, comma: Option<Name>) -> Option<Self> {
        if stx.kind() != struct_inst || !matches!(stx.head_info(), Some(Info::Orig { .. })) { return None; }
        let opening = stx.arg(0);
        let with = stx.arg(1).arg(1);
        let has_with = !with.is_missing();
        let leader = if has_with { &with } else { &opening };
        let closing = stx.arg(5);
        let raw = stx.arg(2).arg(0);
        let fields = raw.args();
        let first = fields.first().and_then(Syntax::head_pos);
        let last = fields.iter().step_by(2).next_back().and_then(Syntax::tail_end);
        let (_, opening_col) = location(source, opening.head_pos()?)?;
        let (closing_line, closing_col) = location(source, closing.head_pos()?)?;
        let (leader_line, _) = location(source, leader.head_pos()?)?;
        let tail = leader.tail_end()?;
        let indent = match first {
            Some(p) => location(source, p)?.1,
            None => opening_col.min(closing_col) + 2,
        };
        let blank = blank_line_position(source, tail, closing_line, indent);
        let pos = last.or(blank).unwrap_or(tail);
        let (_, column) = location(source, pos)?;
        let separated = leader_line < closing_line;
        let comma_style = comma_style(source, fields, comma);
        let (before, after) = if comma_style {
            (Format::Nil, Format::Nil)
        } else if !fields.is_empty() || (has_with && !separated) {
            (Format::Line, Format::Nil)
        } else if !separated {
            (Format::text(" "), Format::text(" "))
        } else if let Some(p) = blank {
            let spaces = indent.saturating_sub(location(source, p)?.1);
            (Format::text(&" ".repeat(spaces)), Format::Nil)
        } else {
            (Format::Line, Format::Nil)
        };
        Some(Self { pos, column, indent, comma_style, before, after })
    }

    fn suggestion(self, fields: Vec<Format>, width: usize) -> HintSuggestion {
        let body = if self.comma_style {
            Format::fill(fields.into_iter().fold(Format::Nil, |acc, field|
                acc.append(Format::text(",")).append(Format::Line).append(field)))
        } else {
            Format::join_sep(fields, Format::Line)
        };
        let text = self.before.append(body).append(self.after).pretty(width, self.indent, self.column);
        HintSuggestion::text(text, self.pos..self.pos).with_title("Add missing fields")
    }
}

impl<C: Core> Elab<C> {
    pub(super) fn missing_fields_hint(&mut self, msg: ErrMsg, stx: &Syntax, fields: &[(String, Option<Expr>)]) -> R<ErrMsg> {
        let comma = self.m.st_ref().names.find_str(Name::ANON, ",");
        let layout = lean_meta::with_file_source::<C, _>(|source|
            Layout::from_syntax(stx, source, self.k.struct_inst, comma));
        let Some(layout) = layout else { return Ok(msg) };
        let mut suggestions = Vec::with_capacity(fields.len());
        for (name, value) in fields {
            let value = match value {
                Some(e) => self.pretty_hint_term(*e)?,
                None => "_".to_owned(),
            };
            suggestions.push(Format::text(&format!("{name} := {value}")));
        }
        let width = self.scope_option("format.inputWidth").and_then(|v| v.parse().ok()).unwrap_or(100);
        Ok(self.with_message_hint(msg, stx.clone(), "Add missing fields:".into(), vec![layout.suggestion(suggestions, width)]))
    }
}
