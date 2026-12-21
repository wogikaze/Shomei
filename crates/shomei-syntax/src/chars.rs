//! Character classes of Lean's lexical grammar (`Init/Meta/Defs.lean`).

/// `Lean.isLetterLike`.
pub fn is_letter_like(c: char) -> bool {
    let v = c as u32;
    (0x3b1..=0x3c9).contains(&v) && v != 0x3bb                      // lower Greek, but lambda
        || (0x391..=0x3a9).contains(&v) && v != 0x3a0 && v != 0x3a3 // upper Greek, but Pi and Sigma
        || (0x3ca..=0x3fb).contains(&v)                             // Coptic letters
        || (0x1f00..=0x1ffe).contains(&v)                           // polytonic Greek
        || (0x2100..=0x214f).contains(&v)                           // letter-like block
        || (0x1d49c..=0x1d59f).contains(&v)                         // script, double-struck, Fraktur
        || (0x00c0..=0x00ff).contains(&v) && v != 0x00d7 && v != 0x00f7 // Latin-1 letters, but × and ÷
        || (0x0100..=0x017f).contains(&v) // Latin Extended-A
}

/// `Lean.isSubScriptAlnum`.
pub fn is_subscript_alnum(c: char) -> bool {
    let v = c as u32;
    (0x2080..=0x2089).contains(&v) || (0x2090..=0x209c).contains(&v) || (0x1d62..=0x1d6a).contains(&v) || v == 0x2c7c
}

/// `Lean.isIdFirst`: a character that can start an identifier component.
pub fn is_id_first(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_' || is_letter_like(c)
}

/// `Lean.isIdRest`: a character that can continue an identifier component.
pub fn is_id_rest(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '\'' || c == '!' || c == '?' || is_letter_like(c) || is_subscript_alnum(c)
}

pub const ID_BEGIN_ESCAPE: char = '«';
pub const ID_END_ESCAPE: char = '»';

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn identifier_characters() {
        for c in ['a', 'Z', '_', 'α', 'β', 'Γ', 'ℕ', 'ℝ', '𝓝', 'é'] {
            assert!(is_id_first(c), "{c}");
        }
        // Lambda, Pi and Sigma are symbols, as are arrows and operators.
        for c in ['λ', 'Π', 'Σ', '→', '∀', '×', '÷', '1', '\'', '«'] {
            assert!(!is_id_first(c), "{c}");
        }
        for c in ['1', '\'', '!', '?', '₁', 'ₐ', 'ᵢ'] {
            assert!(is_id_rest(c), "{c}");
        }
        assert!(!is_id_rest('.') && !is_id_rest('⁻') && !is_id_rest('¹'));
    }
}
