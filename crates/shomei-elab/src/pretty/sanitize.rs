//! Lean's name sanitizer (`Lean.Hygiene`): names with macro scopes shown as inaccessible names (`x✝`, `x✝¹`, ...),
//! for the syntax the pretty printer prints (`sanitizeSyntax`).
use crate::name::{Name, Names, Part};
use crate::parse::stx::{Info, Stx};
use rustc_hash::FxHashMap;

/// `NameSanitizerState`.
pub struct Sanitizer {
    /// `pp.unicode`.
    unicode: bool,
    /// The next index for each stem: `x` to 2 when `x✝` and `x✝¹` are taken.
    stem_idx: FxHashMap<Name, u64>,
    /// The sanitized name of each name with macro scopes.
    sanitized: FxHashMap<Name, Name>,
}

const SUPERSCRIPTS: [char; 10] = ['⁰', '¹', '²', '³', '⁴', '⁵', '⁶', '⁷', '⁸', '⁹'];

/// `Nat.toSuperscriptString`.
fn superscript(k: u64) -> String {
    k.to_string().chars().map(|c| SUPERSCRIPTS[c.to_digit(10).unwrap() as usize]).collect()
}

/// `Name.appendAfter`: `s` appended to the last string component.
fn append_after(names: &mut Names, n: Name, s: &str) -> Name {
    match (!n.is_anon()).then(|| names.part(n)) {
        Some(Part::Str(x)) => {
            let last = format!("{}{s}", names.sym_str(x));
            let p = names.prefix(n);
            names.str(p, &last)
        }
        _ => names.str(n, s),
    }
}

impl Sanitizer {
    pub fn new(unicode: bool) -> Sanitizer {
        Sanitizer { unicode, stem_idx: FxHashMap::default(), sanitized: FxHashMap::default() }
    }

    /// `mkInaccessibleUserNameAux`.
    fn inaccessible_aux(&self, names: &mut Names, n: Name, idx: u64) -> Name {
        if self.unicode {
            if idx == 0 { append_after(names, n, "✝") } else { append_after(names, n, &format!("✝{}", superscript(idx))) }
        } else {
            let i = names.str(Name::ANON, "_inaccessible");
            let i = names.num(i, idx);
            names.append(n, i)
        }
    }

    /// `mkInaccessibleUserName`.
    fn inaccessible(&self, names: &mut Names, n: Name) -> Name {
        if n.is_anon() {
            return n;
        }
        let Part::Num(idx) = names.part(n) else { return n };
        let p = names.prefix(n);
        if p.is_anon() {
            return self.inaccessible_aux(names, Name::ANON, idx);
        }
        match names.part(p) {
            Part::Str(_) => self.inaccessible_aux(names, p, idx),
            Part::Num(_) => {
                let q = self.inaccessible(names, p);
                if self.unicode { append_after(names, q, &format!("⁻{}", superscript(idx))) } else { names.num(q, idx) }
            }
        }
    }

    /// `mkFreshInaccessibleUserName`.
    fn fresh(&mut self, names: &mut Names, user: Name, mut idx: u64) -> Name {
        loop {
            let n = names.num(user, idx);
            let candidate = self.inaccessible(names, n);
            if self.stem_idx.contains_key(&candidate) {
                idx += 1;
                continue;
            }
            self.stem_idx.insert(user, idx + 1);
            return candidate;
        }
    }

    /// `sanitizeName`.
    pub fn sanitize_name(&mut self, names: &mut Names, user: Name) -> Name {
        let stem = names.erase_macro_scopes(user);
        let idx = self.stem_idx.get(&stem).copied().unwrap_or(0);
        let san = self.fresh(names, stem, idx);
        self.sanitized.insert(user, san);
        san
    }

    /// `sanitizeSyntax` (with `pp.sanitizeNames`): every identifier made again with `mkIdentFrom`, the ones with
    /// macro scopes sanitized.
    pub fn sanitize_syntax(&mut self, names: &mut Names, s: &Stx) -> Stx {
        match s {
            Stx::Ident(info, _, n, _) => {
                let n = match self.sanitized.get(n) {
                    Some(&m) => m,
                    None if names.has_macro_scopes(*n) => self.sanitize_name(names, *n),
                    None => *n,
                };
                // `SourceInfo.fromRef`: synthetic, not canonical, where the identifier has a position.
                let info = match *info {
                    Info::Orig { pos, end, .. } | Info::Synth { pos, end, .. } => Info::Synth { pos, end, canonical: false },
                    Info::None => Info::None,
                };
                Stx::Ident(info, (0, 0), n, Vec::new())
            }
            Stx::Node(i, k, a) => {
                let a: Vec<Stx> = a.iter().map(|x| self.sanitize_syntax(names, x)).collect();
                Stx::Node(*i, *k, a.into())
            }
            _ => s.clone(),
        }
    }
}
