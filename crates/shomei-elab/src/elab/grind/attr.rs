//! The kinds of the `grind` attributes that make E-matching theorems (`Extension.addEMatchAttr`,
//! `Extension.addEMatchAttrAndSuggest`): the theorems, as the records of the elaboration data write them.
#![forbid(unsafe_code)]
use super::pattern::Kind;
use super::run::{Modifier, Params};
use super::{Head, Origin, Thm};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::lean_meta::unsupported;
use crate::expr::{BI, E, Expr, KVal};
use crate::level::{LNode, Level};
use crate::meta::{R, err};
use crate::name::Name;
use crate::record::{Record, name_json};
use crate::syntax::Syntax;
use serde_json::{Value, json};

impl<C: Core> Elab<C> {
    /// The entries of the attribute `set` with the kind `modifier` (none for a bare attribute) on `decl`; `min` for the
    /// attribute with `!`.
    pub(in crate::elab) fn grind_attr_entries(&mut self, set: Name, decl: Name, modifier: Option<&Syntax>, min: bool, scope: Option<Name>) -> R<Vec<Record>> {
        let modifier = match modifier {
            Some(stx) => self.grind_modifier(stx)?,
            None => Modifier::Infer,
        };
        let mut out = Vec::new();
        match modifier {
            Modifier::Pattern(kind) => self.grind_attr_ematch(set, decl, Some(kind), min, scope, &mut out)?,
            Modifier::Both(gen_) => {
                self.grind_attr_ematch(set, decl, Some(Kind::EqLhs(gen_)), min, scope, &mut out)?;
                self.grind_attr_ematch(set, decl, Some(Kind::EqRhs(gen_)), min, scope, &mut out)?;
            }
            Modifier::Intro | Modifier::Infer => {
                let ctors = match self.m.const_kind(decl) {
                    Some(crate::env::Kind::Induct { ctors, .. }) => Some(ctors.to_vec()),
                    _ => None,
                };
                let Some(ctors) = ctors else {
                    if modifier == Modifier::Intro {
                        return err("invalid `[grind intro]`, the declaration is not an inductive predicate");
                    }
                    self.grind_attr_ematch(set, decl, None, min, scope, &mut out)?;
                    return Ok(out);
                };
                let predicate = self.is_inductive_predicate_name(decl)?;
                if modifier == Modifier::Infer {
                    out.push(Record::GrindCases { set, cases: decl, eager: false, scope });
                } else if !predicate {
                    return err("invalid `[grind intro]`, the declaration is not an inductive predicate");
                }
                if predicate {
                    for k in ctors {
                        self.grind_attr_ematch(set, k, Some(Kind::Default(false)), min, scope, &mut out)?;
                    }
                }
            }
            Modifier::User => return err("the modifier `usr` is only relevant in parameters for `grind only`"),
            Modifier::Inj | Modifier::Cases(_) | Modifier::FunCc | Modifier::Symbol(_) => return Err(unsupported("this kind of the `grind` attribute")),
        }
        Ok(out)
    }

    /// `addEMatchAttr`, and without a kind `addEMatchAttrAndSuggest`.
    fn grind_attr_ematch(&mut self, set: Name, decl: Name, kind: Option<Kind>, min: bool, scope: Option<Name>, out: &mut Vec<Record>) -> R<()> {
        use crate::env::Kind as K;
        let (thm, theorem_like) = match self.m.const_kind(decl) {
            Some(K::Thm { .. }) => (true, true),
            Some(K::Ctor { .. } | K::Axiom) => (false, true),
            Some(_) => (false, false),
            None => return err("unknown constant"),
        };
        let equation = matches!(kind, Some(Kind::EqLhs(_) | Kind::EqRhs(_)));
        if min && (equation || !theorem_like) {
            return err("redundant modifier `!` in `grind` attribute");
        }
        let mut g = self.grind_start(&Params::of_attr(set), 0)?;
        if if equation { thm } else { theorem_like } {
            let (kind, thm) = match kind {
                Some(kind) => {
                    let proof = self.gr_proof_for(decl)?;
                    let Some(thm) = self.gr_mk_thm_with_kind(&mut g, Origin::Decl(decl), &[], proof, kind, true, min)? else {
                        return err("the `grind` attribute failed to find patterns, consider using different options or the `grind_pattern` command");
                    };
                    (kind, thm)
                }
                None => self.gr_infer_thm(&mut g, decl, min, false)?,
            };
            out.push(self.grind_ematch_record(set, decl, kind, &thm, scope)?);
            return Ok(());
        }
        // A definition stands for its equations.
        let Some(eqns) = self.eqns_for(decl)? else {
            return err("the `grind` attribute can only be applied to equational theorems or function definitions");
        };
        if matches!(kind, Some(Kind::EqRhs(_))) {
            return err("a definition, you must only use the left-hand side for extracting patterns");
        }
        for e in eqns {
            let thm = self.gr_mk_eq_thm(&mut g, e, true)?;
            out.push(self.grind_ematch_record(set, e, Kind::EqLhs(false), &thm, scope)?);
        }
        Ok(())
    }

    fn grind_ematch_record(&mut self, set: Name, thm: Name, kind: Kind, t: &Thm, scope: Option<Name>) -> R<Record> {
        if !t.cnstrs.is_empty() {
            return Err(unsupported("a `grind` theorem with constraints"));
        }
        let patterns = t.patterns.iter().map(|&p| self.grind_term_json(p)).collect::<R<_>>()?;
        let symbols = t.symbols.iter().map(|&h| self.grind_head_json(h)).collect::<R<_>>()?;
        Ok(Record::GrindEmatch {
            set, thm, proof: thm, kind: kind.text().to_owned(), min_indexable: t.min_indexable, num_params: t.num_params, patterns, symbols,
            level_params: t.level_params.clone(), cnstrs: Vec::new(), scope,
        })
    }

    fn grind_head_json(&self, h: Head) -> R<Value> {
        let st = self.m.st_ref();
        Ok(match h {
            Head::Const(n) => json!({ "const": name_json(&st.names, n) }),
            Head::Proj(n, i) => match st.get(i) {
                E::Nat(i) => json!({ "proj": [name_json(&st.names, n), i] }),
                _ => return Err(unsupported("a `grind` pattern of this form")),
            },
            Head::Lit(l) => match st.get(l) {
                E::Nat(k) => json!({ "lit": k.to_string() }),
                E::BigNat(i) => json!({ "lit": st.ex.bignat(i).to_string() }),
                E::Str(s) => json!({ "lit": st.ex.str_lit(s) }),
                _ => return Err(unsupported("a `grind` pattern of this form")),
            },
            Head::Sort => json!("sort"),
            Head::Lam => json!("lam"),
            Head::Pi => json!("forallE"),
            Head::FVar(_) => json!("fvar"),
            Head::MVar(_) => json!("mvar"),
        })
    }

    fn grind_level_json(&self, l: Level) -> R<Value> {
        let st = self.m.st_ref();
        Ok(match st.lv.get(l) {
            LNode::Zero => json!("zero"),
            LNode::Succ(l) => json!({ "succ": self.grind_level_json(l)? }),
            LNode::Max(a, b) => json!({ "max": [self.grind_level_json(a)?, self.grind_level_json(b)?] }),
            LNode::IMax(a, b) => json!({ "imax": [self.grind_level_json(a)?, self.grind_level_json(b)?] }),
            LNode::Param(n) => json!({ "param": name_json(&st.names, n) }),
            LNode::MVar(_) => json!({ "mvar": null }),
        })
    }

    fn grind_term_json(&mut self, e: Expr) -> R<Value> {
        if let Some(e) = self.gr_ground_pattern(e) {
            let e = self.grind_term_json(e)?;
            return Ok(json!({ "data": [[["grind", "ground_pat"], { "bool": true }]], "mdata": e }));
        }
        let info = |bi: BI| match bi {
            BI::Default => "default",
            BI::Implicit => "implicit",
            BI::StrictImplicit => "strictImplicit",
            BI::Inst => "instImplicit",
        };
        Ok(match self.m.st_ref().get(e) {
            E::BVar(i) => json!({ "bvar": i }),
            E::Sort(l) => json!({ "sort": self.grind_level_json(l)? }),
            E::Const(n, us) => {
                let us = self.m.st_ref().lv.list_get(us).to_vec();
                let us = us.into_iter().map(|u| self.grind_level_json(u)).collect::<R<Vec<_>>>()?;
                json!({ "const": name_json(&self.m.st_ref().names, n), "us": us })
            }
            E::App(f, a) => json!({ "app": [self.grind_term_json(f)?, self.grind_term_json(a)?] }),
            E::Lam(_, bi, t, b) => json!({ "lam": [self.grind_term_json(t)?, self.grind_term_json(b)?, info(bi)] }),
            E::Pi(_, bi, t, b) => json!({ "forallE": [self.grind_term_json(t)?, self.grind_term_json(b)?, info(bi)] }),
            E::Let(_, t, v, b, _) => json!({ "letE": [self.grind_term_json(t)?, self.grind_term_json(v)?, self.grind_term_json(b)?] }),
            E::Nat(k) => json!({ "natVal": k.to_string() }),
            E::BigNat(i) => json!({ "natVal": self.m.st_ref().ex.bignat(i).to_string() }),
            E::Str(s) => json!({ "strVal": self.m.st_ref().ex.str_lit(s) }),
            E::Proj(s, i, x) => {
                let i = i.small().ok_or_else(|| unsupported("a `grind` pattern of this form"))?;
                json!({ "proj": [name_json(&self.m.st_ref().names, s), i, self.grind_term_json(x)?] })
            }
            E::MData(kv, x) => {
                let mut data = Vec::new();
                for (k, v) in self.m.st_ref().ex.kv_entries(kv) {
                    let names = &self.m.st_ref().names;
                    let v = match v {
                        KVal::Str(s) => json!({ "string": s }),
                        KVal::Bool(b) => json!({ "bool": b }),
                        KVal::Name(n) => json!({ "name": name_json(names, *n) }),
                        KVal::Nat(n) => json!({ "nat": n.to_string() }),
                        KVal::Int(n) => json!({ "int": n.to_string() }),
                        KVal::Syntax(_) => json!({ "syntax": null }),
                    };
                    data.push(json!([name_json(names, *k), v]));
                }
                json!({ "data": data, "mdata": self.grind_term_json(x)? })
            }
            E::FVar(_) | E::MVar(_) => return Err(unsupported("a `grind` pattern of this form")),
        })
    }
}
