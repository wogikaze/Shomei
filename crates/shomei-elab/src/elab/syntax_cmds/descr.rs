//! `Lean.Elab.Term.toParserDescr`: the `ParserDescr` term of a `syntax` command's parser, elaborated as stock
//! elaborates the term it builds, and the stack size and the trailing parser's left precedence.
use super::{Error, Host, Mk, R, arg, ident, nat_lit, str_lit};
use crate::expr::Expr;
use crate::name::Name;
use crate::parse::engine::Behavior;
use crate::parse::parsers::AliasInfo;
use crate::parse::stx::Stx;

#[derive(Clone, Copy)]
struct Ctx {
    cat: Name,
    first: bool,
    left_rec: bool,
    behavior: Behavior,
}

impl Ctx {
    fn nested(self) -> Ctx {
        Ctx { left_rec: false, first: false, ..self }
    }
}

/// The term, and the left precedence when the parser is trailing (left recursive in `cat`).
pub fn to_parser_descr<H: Host>(h: &mut H, stx: &Stx, cat: Name) -> R<(Expr, Option<u32>)> {
    let behavior = h.parser_scope().cats.get(&cat).map_or(Behavior::Default, |c| c.behavior);
    let mut d = Descr { h, lhs_prec: None };
    let (e, _) = d.process(stx, Ctx { cat, first: true, left_rec: true, behavior })?;
    Ok((e, d.lhs_prec))
}

struct Descr<'a, H: Host> {
    h: &'a mut H,
    lhs_prec: Option<u32>,
}

/// `evalPrec`/`evalPrio`: a numeral after expanding the category's macros.
pub fn eval_num<H: Host>(h: &mut H, stx: &Stx, what: &str) -> R<u32> {
    let mut stx = stx.clone();
    for _ in 0..512 {
        if let Some(k) = nat_lit(h, &stx) {
            return Ok(k as u32);
        }
        match h.expand_macro(&stx) {
            Some(r) => stx = r?,
            None => return Err(format!("unexpected {what}").into()),
        }
    }
    Err("maximum recursion depth has been reached".into())
}

/// `expandOptPrecedence`: the precedence of an optional `:prec`.
pub fn opt_prec<H: Host>(h: &mut H, stx: &Stx) -> R<Option<u32>> {
    if super::is_none(h, stx) {
        return Ok(None);
    }
    eval_num(h, &arg(&arg(stx, 0), 1), "precedence").map(Some)
}

/// `isValidAtom`.
fn is_valid_atom(s: &str) -> bool {
    use crate::parse::chars::{ID_BEGIN_ESCAPE, is_id_first};
    let t = s.trim_ascii();
    let mut cs = t.chars();
    let Some(front) = cs.next() else { return false };
    let second = cs.next();
    (front != '\'' || t.starts_with("''"))
        && front != '"'
        && front != ID_BEGIN_ESCAPE
        && !(front == '`' && (second.is_none() || second.is_some_and(|c| is_id_first(c) || c == ID_BEGIN_ESCAPE)))
        && !front.is_ascii_digit()
        && !t.chars().any(|c| matches!(c, ' ' | '\t' | '\r' | '\n'))
}

impl<H: Host> Descr<'_, H> {
    fn kind(&self, stx: &Stx) -> String {
        stx.node_kind().map(|k| self.h.st_ref().names.display(k)).unwrap_or_default()
    }
    fn erase(&self, n: Name) -> Name {
        self.h.st_ref().names.erase_macro_scopes(n)
    }
    fn mk(&mut self) -> Mk<'_, H> {
        Mk(self.h)
    }

    /// `process` under `withRef stx`.
    fn process(&mut self, stx: &Stx, ctx: Ctx) -> R<(Expr, u32)> {
        self.process_core(stx, ctx).map_err(|e| e.or_at(stx))
    }

    fn process_core(&mut self, stx: &Stx, ctx: Ctx) -> R<(Expr, u32)> {
        let kind = self.kind(stx);
        match kind.as_str() {
            "null" => self.seq(stx, ctx),
            "choice" => self.process(&arg(stx, 0), ctx),
            "Lean.Parser.Syntax.paren" => self.process(&arg(stx, 1), ctx),
            "Lean.Parser.Syntax.cat" => self.nullary_or_cat(stx, ctx),
            "Lean.Parser.Syntax.unary" => self.alias(&arg(stx, 0), &[arg(stx, 2)], ctx),
            "Lean.Parser.Syntax.binary" => self.alias(&arg(stx, 0), &[arg(stx, 2), arg(stx, 4)], ctx),
            "Lean.Parser.Syntax.sepBy" | "Lean.Parser.Syntax.sepBy1" => self.sep_by(stx, ctx, kind.ends_with('1')),
            "Lean.Parser.Syntax.atom" => {
                let atom = self.valid_atom(&arg(stx, 0))?;
                let a = self.mk().str(&atom);
                if ctx.behavior != Behavior::Default && ctx.first {
                    let f = self.mk().bool(false);
                    Ok((self.mk().app("Lean.ParserDescr.nonReservedSymbol", &[a, f]), 1))
                } else {
                    Ok((self.mk().app("Lean.ParserDescr.symbol", &[a]), 1))
                }
            }
            "Lean.Parser.Syntax.nonReserved" => {
                let atom = self.valid_atom(&arg(stx, 1))?;
                let a = self.mk().str(&atom);
                let f = self.mk().bool(false);
                Ok((self.mk().app("Lean.ParserDescr.nonReservedSymbol", &[a, f]), 1))
            }
            "Lean.Parser.Syntax.unicodeAtom" => {
                let atom = self.valid_atom(&arg(stx, 1))?;
                let ascii = self.valid_atom(&arg(stx, 3))?;
                let preserve = !super::is_none(self.h, &arg(stx, 4));
                let (a, b, p) = (self.mk().str(&atom), self.mk().str(&ascii), self.mk().bool(preserve));
                Ok((self.mk().app("Lean.ParserDescr.unicodeSymbol", &[a, b, p]), 1))
            }
            _ => match self.h.expand_macro(stx) {
                Some(new) => self.process(&new?, ctx),
                None => Err(format!("unexpected syntax kind of category `syntax`: {kind}").into()),
            },
        }
    }

    fn valid_atom(&self, stx: &Stx) -> R<String> {
        let atom = str_lit(self.h, stx).ok_or("unsupported syntax")?;
        if !is_valid_atom(&atom) {
            return Err(Error::at(stx, "invalid atom"));
        }
        Ok(atom)
    }

    /// `mkParserSeq`.
    fn mk_seq(&mut self, ds: Vec<(Expr, u32)>) -> R<(Expr, u32)> {
        let mut it = ds.into_iter();
        let Some((mut r, mut sum)) = it.next() else { return Err("unsupported syntax".into()) };
        for (d, sz) in it {
            let andthen = self.mk().name_str("andthen");
            r = self.mk().app("Lean.ParserDescr.binary", &[andthen, r, d]);
            sum += sz;
        }
        Ok((r, sum))
    }

    fn seq(&mut self, stx: &Stx, ctx: Ctx) -> R<(Expr, u32)> {
        let args = stx.args().to_vec();
        if self.check_left_rec(&arg(stx, 0), ctx)? {
            if args.len() == 1 {
                return Err(Error::at(stx, "invalid atomic left recursive syntax"));
            }
            let ds = args[1..].iter().map(|a| self.process(a, ctx.nested())).collect::<R<Vec<_>>>()?;
            self.mk_seq(ds)
        } else {
            let ds = args.iter().enumerate().map(|(i, a)| self.process(a, Ctx { first: ctx.first && i == 0, ..ctx })).collect::<R<Vec<_>>>()?;
            self.mk_seq(ds)
        }
    }

    /// `checkLeftRec`: whether the parser starts with its own category, which makes it trailing.
    fn check_left_rec(&mut self, stx: &Stx, ctx: Ctx) -> R<bool> {
        if !(ctx.first && self.kind(stx) == "Lean.Parser.Syntax.cat") {
            return Ok(false);
        }
        let cat = self.erase(ident(&arg(stx, 0)).unwrap_or(Name::ANON));
        if cat != ctx.cat {
            return Ok(false);
        }
        let prec = opt_prec(self.h, &arg(stx, 1))?;
        if !ctx.left_rec {
            return Err(Error::at(&arg(stx, 3), format!("invalid occurrence of `{}`, parser algorithm does not allow this form of left recursion", self.h.st_ref().names.display(cat))));
        }
        self.lhs_prec = Some(prec.unwrap_or(0));
        Ok(true)
    }

    fn ensure_no_prec(&self, stx: &Stx) -> R<()> {
        if super::is_none(self.h, &arg(stx, 1)) { Ok(()) } else { Err(Error::at(&arg(stx, 1), "unexpected precedence")) }
    }

    /// `ensureUnaryOutput`.
    fn unary_output(&mut self, (e, sz): (Expr, u32)) -> Expr {
        if sz != 1 {
            let group = self.mk().name_str("group");
            self.mk().app("Lean.ParserDescr.unary", &[group, e])
        } else {
            e
        }
    }

    fn alias(&mut self, id: &Stx, args: &[Stx], ctx: Ctx) -> R<(Expr, u32)> {
        let name = self.erase(ident(id).ok_or("unsupported syntax")?);
        let info = self.h.alias(name).unwrap_or(AliasInfo::DEFAULT);
        let mut ps = args.iter().map(|a| self.process(a, ctx.nested())).collect::<R<Vec<_>>>()?;
        if self.h.st_ref().names.display(name) == "orelse" {
            // `orelse` of a symbol: the symbol as a node with antiquotations of kind `token.sym`.
            for (a, p) in args.iter().zip(ps.iter_mut()) {
                let [only] = a.args() else { continue };
                // `&$sym` or `$sym:str`.
                let sym = match self.kind(only).as_str() {
                    "Lean.Parser.Syntax.nonReserved" => str_lit(self.h, &arg(only, 1)),
                    "Lean.Parser.Syntax.atom" => str_lit(self.h, &arg(only, 0)),
                    _ => None,
                };
                let Some(sym) = sym else { continue };
                let token = self.h.st().names.str(Name::ANON, "token");
                let k = self.h.st().names.str(token, &sym);
                let (s, k) = (self.mk().str(&sym), self.mk().name(k));
                *p = (self.mk().app("Lean.ParserDescr.nodeWithAntiquot", &[s, k, p.0]), 1);
            }
        }
        let (es, sz): (Vec<Expr>, u32) = match info.stack_sz {
            Some(sz) if !info.auto_group => (ps.iter().map(|p| p.0).collect(), sz),
            Some(sz) => (ps.into_iter().map(|p| self.unary_output(p)).collect(), sz),
            None => {
                let sum = ps.iter().map(|p| p.1).sum();
                (ps.into_iter().map(|p| p.0).collect(), sum)
            }
        };
        let arity = self.h.alias(name).map(|i| i.arity);
        let display = self.h.st_ref().names.display(name);
        // `ensureConstantParserAlias`, `ensureUnaryParserAlias`, `ensureBinaryParserAlias`.
        if arity != Some(es.len()) {
            return Err(match (arity, es.len()) {
                (None, _) => format!("parser `{display}` was not found"),
                (Some(1), 0) => format!("parser `{display}` is not a constant, it takes one argument"),
                (Some(_), 0) => format!("parser `{display}` is not a constant, it takes two arguments"),
                (Some(_), 1) => format!("parser `{display}` does not take one argument"),
                (Some(_), _) => format!("parser `{display}` does not take two arguments"),
            }
            .into());
        }
        let n = self.mk().name(name);
        let f = ["Lean.ParserDescr.const", "Lean.ParserDescr.unary", "Lean.ParserDescr.binary"][es.len()];
        let mut all = vec![n];
        all.extend(es);
        Ok((self.mk().app(f, &all), sz))
    }

    fn nullary_or_cat(&mut self, stx: &Stx, ctx: Ctx) -> R<(Expr, u32)> {
        let idn = ident(&arg(stx, 0)).ok_or("unsupported syntax")?;
        let id = self.erase(idn);
        let pre = match arg(stx, 0) {
            Stx::Ident(_, _, _, pre) => pre,
            _ => Vec::new(),
        };
        match self.resolve(idn, id, &pre)? {
            Res::Descr(c) => {
                self.ensure_no_prec(stx)?;
                Ok((self.h.st().cnst(c, &[]), 1))
            }
            Res::Parser(c) => {
                if self.h.alias(id).is_some_and(|i| i.decl == c) {
                    self.ensure_no_prec(stx)?;
                    return self.alias(&arg(stx, 0), &[], ctx);
                }
                self.ensure_no_prec(stx)?;
                let c = self.mk().name(c);
                Ok((self.mk().app("Lean.ParserDescr.parser", &[c]), 1))
            }
            Res::Category => {
                if ctx.first && id == ctx.cat {
                    return Err(Error::at(stx, "invalid atomic left recursive syntax"));
                }
                let prec = opt_prec(self.h, &arg(stx, 1))?.unwrap_or(0);
                let (c, p) = (self.mk().name(id), self.mk().nat(prec as u64));
                Ok((self.mk().app("Lean.ParserDescr.cat", &[c, p]), 1))
            }
            Res::Alias => {
                self.ensure_no_prec(stx)?;
                self.alias(&arg(stx, 0), &[], ctx)
            }
        }
    }

    /// Lean's `resolveParserNameCore` with `elabParserName`'s errors: the first of the quotation's preresolved
    /// declarations (`pre`) that is a parser, else a category, else the parser declarations the name resolves to in the
    /// scope, else an alias.
    /// `elabParserName?`: the resolution, the category or parser it names recorded as a dependency.
    fn resolve(&mut self, id: Name, erased: Name, pre: &[crate::syntax::Pre]) -> R<Res> {
        let r = self.resolve_core(id, erased, pre)?;
        match r {
            Res::Category => {
                let decl = self.h.parser_scope().cats.get(&erased).map(|c| c.decl);
                if let Some(decl) = decl {
                    self.h.record_extra_mod_use_from_decl(decl, true)?;
                }
            }
            Res::Parser(c) | Res::Descr(c) => self.h.record_extra_mod_use_from_decl(c, true)?,
            Res::Alias => {}
        }
        Ok(r)
    }

    fn resolve_core(&mut self, id: Name, erased: Name, pre: &[crate::syntax::Pre]) -> R<Res> {
        for p in pre {
            if let crate::syntax::Pre::Decl(n, fields) = p
                && fields.is_empty()
                && let Some(r) = self.parser_decl(*n)
            {
                return Ok(r);
            }
        }
        if self.h.parser_scope().cats.contains_key(&erased) {
            return Ok(Res::Category);
        }
        let candidates: Vec<Name> = self.h.resolve_parser_name(id).into_iter().filter(|(_, fields)| fields.is_empty()).map(|(c, _)| c).collect();
        let mut found: Vec<Res> = candidates.into_iter().filter_map(|c| self.parser_decl(c)).collect();
        match found.len() {
            1 => return Ok(found.pop().unwrap()),
            0 => {}
            _ => return Err(format!("ambiguous parser {}", self.h.st_ref().names.display(id)).into()),
        }
        if self.h.alias(erased).is_some_and(|alias| alias.resolves_name) {
            return Ok(Res::Alias);
        }
        Err(format!("unknown parser declaration/category/alias `{}`", self.h.st_ref().names.display(erased)).into())
    }

    /// Lean's `isParser`: the declaration `c` as a parser (`Parser`, `TrailingParser`) or a parser description
    /// (`ParserDescr`, `TrailingParserDescr`).
    fn parser_decl(&mut self, c: Name) -> Option<Res> {
        let k = self.h.find_parser(c)?;
        let crate::expr::E::Const(t, _) = self.h.st_ref().get(k.ty) else { return None };
        match self.h.st_ref().names.display(t).as_str() {
            "Lean.Parser.Parser" | "Lean.Parser.TrailingParser" => Some(Res::Parser(c)),
            "Lean.ParserDescr" | "Lean.TrailingParserDescr" => Some(Res::Descr(c)),
            _ => None,
        }
    }

    fn sep_by(&mut self, stx: &Stx, ctx: Ctx, one: bool) -> R<(Expr, u32)> {
        let p = self.process(&arg(stx, 1), ctx.nested())?;
        let p = self.unary_output(p);
        let sep = str_lit(self.h, &arg(stx, 3)).ok_or("unsupported syntax")?;
        let sep_e = self.mk().str(&sep);
        let psep = if super::is_none(self.h, &arg(stx, 4)) {
            self.mk().app("Lean.ParserDescr.symbol", &[sep_e])
        } else {
            let q = self.process(&arg(&arg(stx, 4), 1), ctx.nested())?;
            self.unary_output(q)
        };
        let trailing = !super::is_none(self.h, &arg(stx, 5));
        let t = self.mk().bool(trailing);
        let f = if one { "Lean.ParserDescr.sepBy1" } else { "Lean.ParserDescr.sepBy" };
        Ok((self.mk().app(f, &[p, sep_e, psep, t]), 1))
    }
}

/// `getQuotKind` of `` `(id| ...) ``: the parser's declaration, the category, or the alias's node kind.
pub fn quot_kind_of<H: Host>(h: &mut H, id: &Stx) -> R<Name> {
    Ok(match parser_resolution(h, id)? {
        Resolution::Category(c) | Resolution::Parser(c) => c,
        Resolution::Alias(k) => k.ok_or("parser alias without a node kind")?,
    })
}

/// `resolveParserName` of the identifier `id` (with its preresolution) as `elabParserName?` takes it: a category, a
/// parser declaration, or an alias with its node kind.
pub enum Resolution {
    Category(Name),
    Parser(Name),
    Alias(Option<Name>),
}

pub fn parser_resolution<H: Host>(h: &mut H, id: &Stx) -> R<Resolution> {
    let Stx::Ident(_, _, idn, pre) = id else { return Err("unsupported syntax".into()) };
    let erased = h.st_ref().names.erase_macro_scopes(*idn);
    let mut d = Descr { h, lhs_prec: None };
    Ok(match d.resolve(*idn, erased, pre)? {
        Res::Category => Resolution::Category(erased),
        Res::Parser(c) | Res::Descr(c) => Resolution::Parser(c),
        Res::Alias => Resolution::Alias(d.h.alias(erased).and_then(|a| a.kind)),
    })
}

enum Res {
    Category,
    Parser(Name),
    Descr(Name),
    Alias,
}

impl<H: Host> Mk<'_, H> {
    /// `toExpr` of a simple name.
    pub fn name_str(&mut self, s: &str) -> Expr {
        let n = self.0.st().names.str(Name::ANON, s);
        self.name(n)
    }
}

