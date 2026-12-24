//! The theorems `grind`'s attributes gave (Lean's `ExtensionStateArray`): found by their first symbol, read when
//! that symbol is met (`Grind/Theorems.lean`, `Extension.lean`).
#![forbid(unsafe_code)]
use super::{Cnstr, Exts, Grind, Head, InjThm, Origin, Thm};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::lean_meta::unsupported;
use crate::expr::{BI, Expr};
use crate::info::grind::{GrindWhat, Reader, tag};
use crate::level::{Level, LevelStore};
use crate::meta::R;
use crate::name::Name;
use rustc_hash::{FxHashMap, FxHashSet};
use std::hash::{Hash, Hasher};
use std::sync::Arc;

/// The theorems by their first symbol, in the order they are activated in, each by where its record is read.
#[derive(Clone, Debug, Default)]
pub(in crate::elab) struct ThmStore {
    ematch: FxHashMap<Name, Vec<(Name, u32)>>,
    inj: FxHashMap<Name, Vec<(Name, u32)>>,
    /// The declarations with an E-matching theorem in the first set.
    pub ematch_decls: FxHashSet<Name>,
    pub inj_decls: FxHashSet<Name>,
}

/// What a run starts from.
pub(in crate::elab) type Base = (Arc<Exts>, Arc<ThmStore>);

impl<C: Core> Elab<C> {
    /// The states here of the attributes `sets`: their theorems, and the `cases`, `ext` and `funCC` marks and the
    /// symbol priorities, those of `exts` alone.
    pub(super) fn grind_base(&mut self, sets: &[Name], exts: &[Name]) -> Base {
        let chosen: Vec<(usize, u8)> = {
            let info = self.m.info();
            let active = &self.scope.active;
            let mut global = Vec::new();
            let mut scoped = Vec::new();
            for (i, e) in info.grind.entries.iter().enumerate() {
                let place = match e.what {
                    GrindWhat::Prio(..) => 0,
                    GrindWhat::Ematch(..) | GrindWhat::Inj(..) => match sets.iter().position(|&s| s == e.set) {
                        Some(k) => k as u8,
                        None => continue,
                    },
                    _ if exts.contains(&e.set) => 0,
                    _ => continue,
                };
                if self.m.visible_module(e.module) {
                    match e.scope {
                        None => global.push((i, place)),
                        Some(ns) if active.contains(&ns) => scoped.push((i, place)),
                        Some(_) => {}
                    }
                }
            }
            info.entry_rank.sort(&mut global, |&(i, _)| info.grind.entries[i].module);
            global.append(&mut scoped);
            global
        };
        let mut hasher = rustc_hash::FxHasher::default();
        (sets, exts, &chosen).hash(&mut hasher);
        let key = hasher.finish();
        if let Some(base) = self.grind_bases.get(&key) {
            return base.clone();
        }
        let mut marks = Exts::default();
        let mut store = ThmStore::default();
        let entries = &self.m.info().grind.entries;
        for &(i, _) in &chosen {
            match entries[i].what {
                GrindWhat::Prio(n, p) => {
                    marks.prios.insert(n, p);
                }
                GrindWhat::Cases(n, eager) => {
                    marks.cases.insert(n);
                    if eager { marks.cases_eager.insert(n) } else { marks.cases_eager.remove(&n) };
                }
                GrindWhat::Ext(n) => {
                    marks.ext.insert(n);
                }
                GrindWhat::FunCC(n) => {
                    marks.fun_cc.insert(n);
                }
                _ => {}
            }
        }
        for k in 0..sets.len() as u8 {
            for &(i, _) in chosen.iter().rev().filter(|&&(_, place)| place == k) {
                match entries[i].what {
                    GrindWhat::Ematch(thm, first, at) => {
                        store.ematch.entry(first).or_default().push((thm, at));
                        if k == 0 {
                            store.ematch_decls.insert(thm);
                        }
                    }
                    GrindWhat::Inj(thm, first, at) => {
                        store.inj.entry(first).or_default().push((thm, at));
                        if k == 0 {
                            store.inj_decls.insert(thm);
                        }
                    }
                    _ => {}
                }
            }
        }
        let base = (Arc::new(marks), Arc::new(store));
        self.grind_bases.insert(key, base.clone());
        base
    }

    /// `Theorems.retrieve?`: the E-matching theorems that wait for `c`, which wait no more.
    pub(super) fn gr_take_thms(&mut self, g: &mut Grind, c: Name) -> R<Vec<Arc<Thm>>> {
        let map = &mut g.g.ematch.map;
        let mut out: Vec<Arc<Thm>> = map.extra.remove(&c).unwrap_or_default();
        out.reverse();
        if !map.base.ematch.contains_key(&c) || !map.taken.insert(c) {
            return Ok(out);
        }
        let base = map.base.clone();
        for &(thm, at) in &base.ematch[&c] {
            if !g.g.ematch.map.erased.contains(&thm) {
                out.push(Arc::new(self.recorded_ematch(thm, at)?));
            }
        }
        Ok(out)
    }

    pub(super) fn gr_take_inj_thms(&mut self, g: &mut Grind, c: Name) -> R<Vec<Arc<InjThm>>> {
        let map = &mut g.g.ematch.map;
        let mut out: Vec<Arc<InjThm>> = map.extra_inj.remove(&c).unwrap_or_default();
        out.reverse();
        if !map.base.inj.contains_key(&c) || !map.taken_inj.insert(c) {
            return Ok(out);
        }
        let base = map.base.clone();
        for &(thm, at) in &base.inj[&c] {
            if !g.g.ematch.map.erased.contains(&thm) {
                out.push(Arc::new(self.recorded_inj(thm, at)?));
            }
        }
        Ok(out)
    }

    /// `Theorems.insert`: `thm` waits for its first symbol. One whose first symbol is not a constant waits forever.
    pub(super) fn gr_wait_thm(&mut self, g: &mut Grind, mut thm: Thm) {
        if let Some(&Head::Const(first)) = thm.symbols.first() {
            thm.symbols.remove(0);
            g.g.ematch.map.extra.entry(first).or_default().push(Arc::new(thm));
        }
    }

    // Reading records.

    fn with_record<T>(&mut self, at: u32, f: impl FnOnce(&mut Self, &mut Reader<'_>) -> R<T>) -> R<T> {
        let log = self.m.info().grind.clone();
        f(self, &mut log.reader(at))
    }

    fn decl_with_params(&mut self, n: Name) -> Expr {
        let ps = self.m.find(n).map(|c| c.lparams.to_vec()).unwrap_or_default();
        let st = self.m.st();
        let us: Vec<Level> = ps.iter().map(|&p| st.lv.param(p)).collect();
        st.cnst(n, &us)
    }

    fn recorded_ematch(&mut self, thm: Name, at: u32) -> R<Thm> {
        self.with_record(at, |me, r| {
            let proof = me.decl_with_params(r.name());
            let kind = r.text();
            let min_indexable = r.num() != 0;
            let num_params = r.num();
            let patterns = (0..r.num()).map(|_| me.read_term(r)).collect::<R<_>>()?;
            let mut symbols: Vec<Head> = (0..r.num()).map(|_| me.read_head(r)).collect::<R<_>>()?;
            symbols.remove(0);
            let level_params = (0..r.num()).map(|_| r.name()).collect();
            let cnstrs = (0..r.num()).map(|_| me.read_cnstr(r)).collect::<R<_>>()?;
            Ok(Thm { level_params, proof, num_params, patterns, symbols, origin: Origin::Decl(thm), min_indexable, gen_kind: kind.ends_with(" gen"), cnstrs })
        })
    }

    fn recorded_inj(&mut self, thm: Name, at: u32) -> R<InjThm> {
        self.with_record(at, |me, r| {
            let proof = me.decl_with_params(r.name());
            let symbols: Vec<Head> = (0..r.num()).map(|_| me.read_head(r)).collect::<R<_>>()?;
            let symbols = symbols[1..].iter().filter_map(|h| if let Head::Const(c) = h { Some(*c) } else { None }).collect();
            let level_params = (0..r.num()).map(|_| r.name()).collect();
            Ok(InjThm { level_params, proof, symbols, origin: Origin::Decl(thm) })
        })
    }

    fn read_head(&mut self, r: &mut Reader<'_>) -> R<Head> {
        Ok(match r.num() {
            tag::H_CONST => Head::Const(r.name()),
            tag::H_PROJ => {
                let n = r.name();
                let i = self.m.st().nat_lit(u64::from(r.num()));
                Head::Proj(n, i)
            }
            tag::H_SORT => Head::Sort,
            tag::H_LAM => Head::Lam,
            tag::H_PI => Head::Pi,
            _ => return Err(unsupported("a theorem of `grind` that waits for a literal")),
        })
    }

    fn read_level(&mut self, r: &mut Reader<'_>) -> R<Level> {
        Ok(match r.num() {
            tag::L_ZERO => LevelStore::ZERO,
            tag::L_SUCC => {
                let l = self.read_level(r)?;
                self.m.st().lv.succ(l)
            }
            tag::L_MAX => {
                let (a, b) = (self.read_level(r)?, self.read_level(r)?);
                self.m.st().lv.max(a, b)
            }
            tag::L_IMAX => {
                let (a, b) = (self.read_level(r)?, self.read_level(r)?);
                self.m.st().lv.imax(a, b)
            }
            tag::L_PARAM => {
                let n = r.name();
                self.m.st().lv.param(n)
            }
            _ => return Err(unsupported("a theorem of `grind` with a universe metavariable")),
        })
    }

    fn read_term(&mut self, r: &mut Reader<'_>) -> R<Expr> {
        Ok(match r.num() {
            tag::BVAR => {
                let i = r.num();
                self.m.st().bvar(i)
            }
            tag::SORT => {
                let l = self.read_level(r)?;
                self.m.st().sort(l)
            }
            tag::CONST => {
                let n = r.name();
                let us = (0..r.num()).map(|_| self.read_level(r)).collect::<R<Vec<_>>>()?;
                self.m.st().cnst(n, &us)
            }
            tag::APP => {
                let (f, a) = (self.read_term(r)?, self.read_term(r)?);
                self.m.st().app(f, a)
            }
            k @ (tag::LAM | tag::PI) => {
                let bi = match r.text().as_str() {
                    "implicit" => BI::Implicit,
                    "strictImplicit" => BI::StrictImplicit,
                    "instImplicit" => BI::Inst,
                    _ => BI::Default,
                };
                let (d, b) = (self.read_term(r)?, self.read_term(r)?);
                let x = self.m.n("x");
                if k == tag::LAM { self.m.st().lam(x, bi, d, b) } else { self.m.st().pi(x, bi, d, b) }
            }
            tag::NAT => {
                let n = r.text().parse().map_err(|_| unsupported("a numeral in a record of `grind`"))?;
                self.m.mk_nat_big(n)
            }
            tag::STR => {
                let s = r.text();
                self.mk_str_lit(&s)
            }
            tag::GROUND => {
                let e = self.read_term(r)?;
                self.gr_mk_ground_pattern(e)
            }
            _ => return Err(unsupported("a pattern of `grind` with a `let`, a projection or an annotation")),
        })
    }

    fn read_cnstr(&mut self, r: &mut Reader<'_>) -> R<Cnstr> {
        Ok(match r.num() {
            k @ (tag::C_NOT_DEF_EQ | tag::C_DEF_EQ) => {
                let lhs = r.num();
                let names: Vec<Name> = (0..r.num()).map(|_| r.name()).collect();
                let us = {
                    let st = self.m.st();
                    let us: Vec<Level> = names.iter().map(|&n| st.lv.param(n)).collect();
                    st.lv.list(&us)
                };
                let mvars = r.num();
                let e = self.read_term(r)?;
                if k == tag::C_DEF_EQ { Cnstr::DefEq(lhs, us, mvars, e) } else { Cnstr::NotDefEq(lhs, us, mvars, e) }
            }
            tag::C_SIZE_LT => Cnstr::SizeLt(r.num(), r.num()),
            tag::C_DEPTH_LT => Cnstr::DepthLt(r.num(), r.num()),
            tag::C_GEN_LT => Cnstr::GenLt(r.num()),
            tag::C_IS_GROUND => Cnstr::IsGround(r.num()),
            tag::C_IS_VALUE => Cnstr::IsValue(r.num(), r.num() != 0),
            tag::C_NOT_VALUE => Cnstr::NotValue(r.num(), r.num() != 0),
            tag::C_MAX_INSTS => Cnstr::MaxInsts(r.num()),
            tag::C_GUARD => Cnstr::Guard(self.read_term(r)?),
            tag::C_CHECK => Cnstr::Check(self.read_term(r)?),
            _ => return Err(unsupported("a constraint of `grind_pattern`")),
        })
    }
}
