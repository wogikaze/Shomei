//! An [`Interface`] as bytes, for another reader of the same environment or
//! for a pack.
//!
//! A name is an index into the name table of one reader of an environment:
//! readers of the same pack that work side by side number the names they
//! make differently, and a pack is to be the same bytes whoever made it.
//! In the bytes a name is therefore spelled out, once, and referred to by
//! its place in the list of spellings.
//!
//! The constants of an interface (the parser descriptions of a file's
//! syntax) refer to terms, which are not spelled out: they travel only
//! between readers that share one store ([`Interface::to_bytes`] with
//! `consts`), and not into a pack, whose modules have their constants in
//! the pack's own tables.
use super::macros::MacroDef;
use super::Interface;
use crate::elab::syntax_cmds::native_macro::{IdentNode, NativeMacro, Pat, Tmpl};
use crate::env::{Block, Const, Hints, Kind};
use crate::expr::Expr;
use crate::name::{Name, Names, Part};
use crate::parse::parsers::AliasInfo;
use crate::parse::state::{Entry, Import};
use crate::syntax::Pre;
use rustc_hash::FxHashMap;

/// A component of a spelled name.
#[derive(serde::Serialize, serde::Deserialize)]
enum Spelled {
    Str(String),
    Num(u64),
}

/// A definition whose type and value are terms of a shared store.
#[derive(serde::Serialize, serde::Deserialize)]
struct WireConst {
    name: Name,
    ty: u32,
    value: u32,
    /// 0 opaque, 1 abbreviation, 2 regular with the height.
    hints: (u8, u32),
}

#[derive(serde::Serialize, serde::Deserialize)]
struct Wire {
    /// The names the rest refers to by index.
    names: Vec<Vec<Spelled>>,
    imports: Vec<Import>,
    entries: Vec<(Option<Name>, Entry)>,
    consts: Vec<WireConst>,
    macros: Vec<(Option<Name>, MacroDef)>,
    elabs: Vec<(Option<Name>, Name)>,
    aliases: Vec<(Name, AliasInfo)>,
    namespaces: Vec<Name>,
}

type Map<'a> = &'a mut dyn FnMut(Name) -> Name;

fn opt(n: &mut Option<Name>, f: Map) {
    if let Some(n) = n {
        *n = f(*n);
    }
}

fn each(ns: &mut [Name], f: Map) {
    for n in ns {
        *n = f(*n);
    }
}

fn pat(p: &mut Pat, f: Map) {
    match p {
        Pat::Any(x) | Pat::Many(x) | Pat::Sep(x) | Pat::Opt(x) => opt(x, f),
        Pat::Kinds(ks, x) => {
            each(ks, f);
            opt(x, f);
        }
        Pat::Node(k, ps) => {
            *k = f(*k);
            ps.iter_mut().for_each(|p| pat(p, f));
        }
        Pat::Null(ps) => ps.iter_mut().for_each(|p| pat(p, f)),
        Pat::Ident(n) | Pat::Lit(n, _) => *n = f(*n),
        Pat::OptScope(p, ids) => {
            pat(p, f);
            each(ids, f);
        }
        Pat::ManyScope { each: p, ids, .. } => {
            pat(p, f);
            each(ids, f);
        }
        Pat::Slice { prefix, slice, suffix } => {
            prefix.iter_mut().for_each(|p| pat(p, f));
            pat(slice, f);
            suffix.iter_mut().for_each(|p| pat(p, f));
        }
    }
}

fn template(t: &mut Tmpl, f: Map) {
    match t {
        Tmpl::Atom(_) => {}
        Tmpl::AtomAt(_, x) | Tmpl::Many(x) | Tmpl::Sep(x, _) | Tmpl::Opt(x) => *x = f(*x),
        Tmpl::Ident(n, pre, _) => {
            *n = f(*n);
            for p in pre {
                match p {
                    Pre::Namespace(ns) => *ns = f(*ns),
                    Pre::Decl(d, _) => *d = f(*d),
                }
            }
        }
        Tmpl::Node(k, ts) => {
            *k = f(*k);
            ts.iter_mut().for_each(|t| template(t, f));
        }
        Tmpl::Var(x, coe) => {
            *x = f(*x);
            if let Some(IdentNode { kind, null }) = coe {
                *kind = f(*kind);
                *null = f(*null);
            }
        }
        Tmpl::OptScope(ts, ids) => {
            ts.iter_mut().for_each(|t| template(t, f));
            each(ids, f);
        }
        Tmpl::ManyScope { each: t, ids, .. } => {
            template(t, f);
            each(ids, f);
        }
    }
}

fn entry(e: &mut Entry, f: Map) {
    match e {
        Entry::Token(_) => {}
        Entry::Kind(k) => *k = f(*k),
        Entry::Category { cat, decl, .. } | Entry::Parser { cat, decl, .. } => {
            *cat = f(*cat);
            *decl = f(*decl);
        }
    }
}

impl Wire {
    /// Apply `f` to every name.
    fn map_names(&mut self, f: Map) {
        for (scope, e) in &mut self.entries {
            opt(scope, f);
            entry(e, f);
        }
        for c in &mut self.consts {
            c.name = f(c.name);
        }
        for (scope, m) in &mut self.macros {
            opt(scope, f);
            m.kind = f(m.kind);
            m.decl = f(m.decl);
            if let Some(NativeMacro { decl, kind, alts }) = &mut m.native {
                *decl = f(*decl);
                *kind = f(*kind);
                for (p, t) in alts {
                    pat(p, f);
                    template(t, f);
                }
            }
        }
        for (scope, kind) in &mut self.elabs {
            opt(scope, f);
            *kind = f(*kind);
        }
        for (alias, info) in &mut self.aliases {
            *alias = f(*alias);
            info.decl = f(info.decl);
            opt(&mut info.kind, f);
        }
        each(&mut self.namespaces, f);
    }
}

impl Interface {
    /// The interface as bytes.  With `consts`, its constants go too, as
    /// terms of the store the reader works in: the bytes are then for a
    /// reader of that same store only.
    pub fn to_bytes(&self, names: &Names, consts: bool) -> Vec<u8> {
        let wire_consts = if consts {
            self.consts
                .iter()
                .filter_map(|c| match &c.kind {
                    // What the commands that extend syntax make: definitions on their own, without universes.
                    Kind::Def { value, hints, all: Block::Alone, partial: false } if c.lparams.is_empty() && !c.unsafe_ => {
                        let hints = match hints {
                            Hints::Opaque => (0, 0),
                            Hints::Abbrev => (1, 0),
                            Hints::Regular(h) => (2, *h),
                        };
                        Some(WireConst { name: c.name, ty: c.ty.0, value: value.0, hints })
                    }
                    _ => None,
                })
                .collect()
        } else {
            Vec::new()
        };
        let mut wire = Wire {
            names: Vec::new(),
            imports: self.imports.clone(),
            entries: self.entries.clone(),
            consts: wire_consts,
            macros: self.macros.clone(),
            elabs: self.elabs.clone(),
            aliases: self.aliases.clone(),
            namespaces: self.namespaces.clone(),
        };
        // Each name, the first time it is met, gets the next place.
        let mut places: FxHashMap<Name, u32> = FxHashMap::default();
        let mut spelled: Vec<Vec<Spelled>> = Vec::new();
        wire.map_names(&mut |n| {
            let next = places.len() as u32;
            let place = *places.entry(n).or_insert(next);
            if place == next {
                spelled.push(
                    names
                        .parts(n)
                        .into_iter()
                        .map(|p| match p {
                            Part::Str(s) => Spelled::Str(names.sym_str(s).to_string()),
                            Part::Num(k) => Spelled::Num(k),
                        })
                        .collect(),
                );
            }
            Name(place)
        });
        wire.names = spelled;
        bincode::serialize(&wire).expect("an interface serializes")
    }

    /// The interface of `bytes`, its names those of `names`.
    pub fn from_bytes(names: &Names, bytes: &[u8]) -> Result<Interface, String> {
        let mut wire: Wire = bincode::deserialize(bytes).map_err(|e| format!("an interface cannot be read: {e}"))?;
        let table: Vec<Name> = std::mem::take(&mut wire.names)
            .into_iter()
            .map(|parts| {
                parts.into_iter().fold(Name::ANON, |n, p| match p {
                    Spelled::Str(s) => names.str(n, &s),
                    Spelled::Num(k) => names.num(n, k),
                })
            })
            .collect();
        let mut missing = false;
        wire.map_names(&mut |n| {
            table.get(n.0 as usize).copied().unwrap_or_else(|| {
                missing = true;
                Name::ANON
            })
        });
        if missing {
            return Err("an interface refers to a name it does not spell".into());
        }
        let consts = wire
            .consts
            .into_iter()
            .map(|c| {
                let hints = match c.hints {
                    (0, _) => Hints::Opaque,
                    (1, _) => Hints::Abbrev,
                    (_, h) => Hints::Regular(h),
                };
                Const {
                    name: c.name,
                    lparams: Vec::new(),
                    ty: Expr(c.ty),
                    kind: Kind::Def { value: Expr(c.value), hints, all: Block::Alone, partial: false },
                    unsafe_: false,
                }
            })
            .collect();
        Ok(Interface {
            imports: wire.imports,
            entries: wire.entries,
            consts,
            macros: wire.macros,
            elabs: wire.elabs,
            aliases: wire.aliases,
            namespaces: wire.namespaces,
        })
    }
}
