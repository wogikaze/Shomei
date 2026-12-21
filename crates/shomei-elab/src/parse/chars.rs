//! Lean's character classes for identifiers (`Init/Meta/Defs.lean`).

pub fn is_letter_like(c: char) -> bool {
    let v = c as u32;
    (0x3b1..=0x3c9).contains(&v) && v != 0x3bb // lower Greek, but lambda
        || (0x391..=0x3a9).contains(&v) && v != 0x3a0 && v != 0x3a3 // upper Greek, but Pi and Sigma
        || (0x3ca..=0x3fb).contains(&v) // Coptic
        || (0x1f00..=0x1ffe).contains(&v) // polytonic Greek
        || (0x2100..=0x214f).contains(&v) // letter-like block
        || (0x1d49c..=0x1d59f).contains(&v) // script, double-struck, Fraktur
        || (0xc0..=0xff).contains(&v) && v != 0xd7 && v != 0xf7 // Latin-1 letters, but × and ÷
        || (0x100..=0x17f).contains(&v) // Latin Extended-A
}

pub fn is_subscript_alnum(c: char) -> bool {
    let v = c as u32;
    (0x2080..=0x2089).contains(&v) || (0x2090..=0x209c).contains(&v) || (0x1d62..=0x1d6a).contains(&v) || v == 0x2c7c
}

pub fn is_id_first(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_' || is_letter_like(c)
}

pub fn is_id_rest(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '\'' || c == '!' || c == '?' || is_letter_like(c) || is_subscript_alnum(c)
}

pub const ID_BEGIN_ESCAPE: char = '«';
pub const ID_END_ESCAPE: char = '»';

/// Lean's `Char.isWhitespace`.
pub fn is_whitespace(c: char) -> bool {
    c == ' ' || c == '\t' || c == '\r' || c == '\n'
}
