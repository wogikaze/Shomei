//! Reading what the host tool writes into the term store's types.

use crate::{
    tool::DeclFiles,
    toolchain::{HostError, Result, err, io_err},
};
use num_bigint::BigUint;
use shomei_store::{
    BinderInfo, Decl, NameId, NatLit, Store,
    aux::{
        AuxInfo, ConstKind, Entry, Import, Instance, Key, ModuleInfo, Reducibility, Scope, SimpEntry, SimpOrigin,
        SimpTheorem, StructureField, StructureParent,
    },
    json::{self, Fields, JsonError},
    ndjson::{Reader, Record},
};
use std::{
    fs::File,
    io::{BufRead, BufReader},
    path::Path,
};

impl From<JsonError> for HostError {
    fn from(e: JsonError) -> Self {
        HostError(e.0)
    }
}

fn at(path: &Path, line: usize, e: impl std::fmt::Display) -> HostError {
    HostError(format!("{}:{line}: {e}", path.display()))
}

/// A name from a JSON array of its components.
fn name(store: &Store, raw: &str) -> Result<NameId> {
    let mut n = NameId::ANON;
    for part in json::array(raw)? {
        let part = part?;
        n = if part.starts_with('"') {
            store.names.str(n, &json::string(part)?)
        } else {
            store.names.num(n, json::number(part)?)
        };
    }
    Ok(n)
}

fn names(store: &Store, raw: &str) -> Result<Vec<NameId>> {
    json::array(raw)?.map(|item| name(store, item?)).collect()
}

fn nats(raw: &str) -> Result<Vec<u32>> {
    let mut all = Vec::new();
    json::numbers(raw, &mut all)?;
    all.into_iter().map(|n| u32::try_from(n).or_else(|_| err(format!("number out of range: {n}")))).collect()
}

fn opt_name(store: &Store, raw: &str) -> Result<Option<NameId>> {
    if raw == "null" { Ok(None) } else { name(store, raw).map(Some) }
}

fn imports(store: &Store, raw: &str) -> Result<Vec<Import>> {
    json::array(raw)?
        .map(|item| {
            let f = json::object(item?)?;
            Ok(Import {
                module: name(store, f.req("module")?)?,
                all: f.bool("all")?,
                exported: f.bool("exported")?,
                meta: f.bool("meta")?,
            })
        })
        .collect()
}

fn module_info(store: &Store, f: &Fields<'_>) -> Result<ModuleInfo> {
    Ok(ModuleInfo {
        name: name(store, f.req("module")?)?,
        is_module: f.bool("isModule")?,
        imports: imports(store, f.req("imports")?)?,
    })
}

/// A module of a declarations export.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleDecls {
    pub info: ModuleInfo,
    /// The number of constants the module declares.
    pub constants: u32,
    /// The number of declaration records the export holds for it.
    pub records: u32,
}

/// The modules of a declarations export, in import order.
pub fn read_modules(store: &Store, path: &Path) -> Result<Vec<ModuleDecls>> {
    let file = File::open(path).map_err(|e| io_err(path.display(), e))?;
    let mut out = Vec::new();
    for (number, line) in BufReader::new(file).lines().enumerate() {
        let line = line.map_err(|e| io_err(path.display(), e))?;
        let parse = || -> Result<ModuleDecls> {
            let f = json::object(&line)?;
            if f.u32("index")? as usize != out.len() {
                return err("modules are not numbered in order");
            }
            Ok(ModuleDecls {
                info: module_info(store, &f)?,
                constants: f.u32("constants")?,
                records: f.u32("records")?,
            })
        };
        out.push(parse().map_err(|e| at(path, number + 1, e))?);
    }
    Ok(out)
}

/// Read a declarations export, handing each declaration to `each` with the
/// index of the module it belongs to.  Returns the modules.
pub fn read_decls(
    store: &Store,
    files: &DeclFiles,
    mut each: impl FnMut(u32, Decl) -> Result<()>,
) -> Result<Vec<ModuleDecls>> {
    let modules = read_modules(store, &files.modules)?;
    let file = File::open(&files.decls).map_err(|e| io_err(files.decls.display(), e))?;
    let mut reader = Reader::new(store);
    // The module that the next declaration belongs to, and how many of its
    // records are still to come.
    let mut owners = modules.iter().enumerate().filter(|(_, m)| m.records > 0).map(|(i, m)| (i as u32, m.records));
    let mut current = owners.next();
    let targeted = modules.iter().all(|m| m.records == 0);
    for (number, line) in BufReader::new(file).lines().enumerate() {
        let line = line.map_err(|e| io_err(files.decls.display(), e))?;
        match reader.line(&line).map_err(|e| at(&files.decls, number + 1, e.message))? {
            Record::Table => {}
            Record::Decl(decl) => {
                let module = if targeted {
                    // An export of chosen constants does not say which module
                    // each belongs to.
                    u32::MAX
                } else {
                    let Some((module, left)) = current.as_mut() else {
                        return Err(at(&files.decls, number + 1, "more declarations than the modules account for"));
                    };
                    let module = *module;
                    *left -= 1;
                    if *left == 0 {
                        current = owners.next();
                    }
                    module
                };
                each(module, decl)?;
            }
        }
    }
    if !targeted && current.is_some() {
        return err(format!("{}: fewer declarations than the modules account for", files.decls.display()));
    }
    Ok(modules)
}

fn key(store: &Store, raw: &str) -> Result<Key> {
    match raw {
        "\"*\"" => return Ok(Key::Star),
        "\"other\"" => return Ok(Key::Other),
        "\"arrow\"" => return Ok(Key::Arrow),
        _ => {}
    }
    let parts: Vec<&str> = json::array(raw)?.collect::<std::result::Result<_, _>>()?;
    let num = |i: usize| -> Result<u32> {
        let n = json::number(parts.get(i).copied().unwrap_or(""))?;
        u32::try_from(n).or_else(|_| err(format!("number out of range: {n}")))
    };
    match (parts.first().copied(), parts.len()) {
        (Some("\"const\""), 3) => Ok(Key::Const(name(store, parts[1])?, num(2)?)),
        (Some("\"fvar\""), 3) => Ok(Key::FVar(name(store, parts[1])?, num(2)?)),
        (Some("\"nat\""), 2) => {
            let digits = json::string(parts[1])?;
            match BigUint::parse_bytes(digits.as_bytes(), 10) {
                Some(n) => Ok(Key::Nat(store.nat_lit(&n))),
                None => err(format!("bad number literal {digits}")),
            }
        }
        (Some("\"str\""), 2) => Ok(Key::Str(store.names.intern_str(&json::string(parts[1])?))),
        (Some("\"proj\""), 4) => Ok(Key::Proj(name(store, parts[1])?, num(2)?, num(3)?)),
        _ => err(format!("unknown discrimination tree key {raw}")),
    }
}

fn keys(store: &Store, raw: &str) -> Result<Vec<Key>> {
    json::array(raw)?.map(|item| key(store, item?)).collect()
}

fn scope(store: &Store, raw: &str) -> Result<Scope> {
    Ok(match opt_name(store, raw)? {
        None => Scope::Global,
        Some(ns) => Scope::Namespace(ns),
    })
}

fn binder_info(raw: &str) -> Result<BinderInfo> {
    match raw {
        "\"default\"" => Ok(BinderInfo::Default),
        "\"implicit\"" => Ok(BinderInfo::Implicit),
        "\"strictImplicit\"" => Ok(BinderInfo::StrictImplicit),
        "\"instImplicit\"" => Ok(BinderInfo::InstImplicit),
        _ => err(format!("unknown binder info {raw}")),
    }
}

fn entry(store: &Store, kind: &str, f: &Fields<'_>) -> Result<Entry> {
    Ok(match kind {
        "consts" => {
            let names = names(store, f.req("names")?)?;
            let codes = f.str("kinds")?;
            let kinds: Option<Vec<ConstKind>> = codes.bytes().map(ConstKind::from_code).collect();
            match kinds {
                Some(kinds) if kinds.len() == names.len() => Entry::Consts { names, kinds },
                _ => return err("the kinds of a module's constants do not match their names"),
            }
        }
        "meta" => Entry::Meta(names(store, f.req("names")?)?),
        "inst" => Entry::Instance(Instance {
            name: name(store, f.req("name")?)?,
            priority: f.u32("prio")?,
            keys: keys(store, f.req("keys")?)?,
            synth_order: nats(f.req("synthOrder")?)?,
            scope: scope(store, f.req("scope")?)?,
        }),
        "defaultInst" => Entry::DefaultInstance {
            class: name(store, f.req("class")?)?,
            instance: name(store, f.req("inst")?)?,
            priority: f.u32("prio")?,
        },
        "simp" => {
            let entry = match f.str("e")?.as_ref() {
                "thm" => {
                    let origin = match f.req("origin")? {
                        "null" => None,
                        raw => {
                            let o = json::object(raw)?;
                            Some(match o.get("decl") {
                                Some(decl) => SimpOrigin::Decl {
                                    name: name(store, decl)?,
                                    post: o.bool("post")?,
                                    inv: o.bool("inv")?,
                                },
                                None => SimpOrigin::Other(name(store, o.req("other")?)?),
                            })
                        }
                    };
                    SimpEntry::Thm(SimpTheorem {
                        keys: keys(store, f.req("keys")?)?,
                        lparams: names(store, f.req("lparams")?)?,
                        proof: opt_name(store, f.req("proof")?)?,
                        priority: f.u32("prio")?,
                        post: f.bool("post")?,
                        perm: f.bool("perm")?,
                        origin,
                        rfl: f.bool("rfl")?,
                        backward_rfl: f.bool("backwardRfl")?,
                    })
                }
                "unfold" => SimpEntry::ToUnfold(name(store, f.req("decl")?)?),
                "unfoldThms" => {
                    SimpEntry::ToUnfoldThms(name(store, f.req("decl")?)?, names(store, f.req("thms")?)?)
                }
                other => return err(format!("unknown simp entry {other}")),
            };
            Entry::Simp { set: name(store, f.req("set")?)?, scope: scope(store, f.req("scope")?)?, entry }
        }
        "class" => Entry::Class { name: name(store, f.req("name")?)?, out_params: nats(f.req("outParams")?)? },
        "protected" => Entry::Protected(name(store, f.req("name")?)?),
        "namespace" => Entry::Namespace(name(store, f.req("name")?)?),
        "alias" => Entry::Alias { alias: name(store, f.req("alias")?)?, target: name(store, f.req("target")?)? },
        "reducibility" => Entry::Reducibility {
            name: name(store, f.req("name")?)?,
            status: match f.req("status")? {
                "\"reducible\"" => Reducibility::Reducible,
                "\"semireducible\"" => Reducibility::Semireducible,
                "\"irreducible\"" => Reducibility::Irreducible,
                "\"implicitReducible\"" => Reducibility::ImplicitReducible,
                "\"instanceReducible\"" => Reducibility::InstanceReducible,
                other => return err(format!("unknown reducibility status {other}")),
            },
        },
        "structure" => Entry::Structure {
            name: name(store, f.req("name")?)?,
            field_names: names(store, f.req("fieldNames")?)?,
            fields: json::array(f.req("fields")?)?
                .map(|item| {
                    let o = json::object(item?)?;
                    Ok(StructureField {
                        name: name(store, o.req("name")?)?,
                        proj: name(store, o.req("proj")?)?,
                        subobject: opt_name(store, o.req("subobject")?)?,
                        binder_info: binder_info(o.req("binderInfo")?)?,
                    })
                })
                .collect::<Result<_>>()?,
            parents: json::array(f.req("parents")?)?
                .map(|item| {
                    let o = json::object(item?)?;
                    Ok(StructureParent {
                        structure: name(store, o.req("struct")?)?,
                        proj: name(store, o.req("proj")?)?,
                        subobject: o.bool("subobject")?,
                    })
                })
                .collect::<Result<_>>()?,
        },
        other => return err(format!("unknown kind of auxiliary information `{other}`")),
    })
}

/// Read an auxiliary information file.
pub fn read_aux(store: &Store, path: &Path) -> Result<AuxInfo> {
    let file = File::open(path).map_err(|e| io_err(path.display(), e))?;
    let mut info = AuxInfo::default();
    for (number, line) in BufReader::new(file).lines().enumerate() {
        let line = line.map_err(|e| io_err(path.display(), e))?;
        let mut parse = || -> Result<()> {
            let f = json::object(&line)?;
            let kind = f.str("k")?;
            if kind == "module" {
                if f.u32("index")? as usize != info.modules.len() {
                    return err("modules are not numbered in order");
                }
                info.modules.push(module_info(store, &f)?);
            } else {
                let module = f.u32("m")?;
                if module as usize >= info.modules.len() {
                    return err("an entry names a module that was not listed before it");
                }
                info.entries.push((module, entry(store, &kind, &f)?));
            }
            Ok(())
        };
        parse().map_err(|e| at(path, number + 1, e))?;
    }
    Ok(info)
}

/// Read the axioms file of a declarations export: for each constant that
/// depends on axioms, the module's index and an [`Entry::Axioms`].
pub fn read_axioms(store: &Store, path: &Path) -> Result<Vec<(u32, Entry)>> {
    let file = File::open(path).map_err(|e| io_err(path.display(), e))?;
    let mut out = Vec::new();
    for (number, line) in BufReader::new(file).lines().enumerate() {
        let line = line.map_err(|e| io_err(path.display(), e))?;
        let mut parse = || -> Result<()> {
            let f = json::object(&line)?;
            let module = f.u32("index")?;
            let axioms = names(store, f.req("axioms")?)?;
            for name in names(store, f.req("names")?)? {
                out.push((module, Entry::Axioms { name, axioms: axioms.clone() }));
            }
            Ok(())
        };
        parse().map_err(|e| at(path, number + 1, e))?;
    }
    Ok(out)
}

/// A natural number literal key, for tests.
pub fn nat_key(n: u64) -> Key {
    Key::Nat(NatLit::Small(n))
}

/// Derive the view importers have of the auxiliary information in
/// `private` (the view `import all` has), for a host that reads modules in
/// full only.
///
/// What is private stays behind: private constants, and every entry that
/// names one.  This is an approximation of what Lean writes for importers.
/// Lean also keeps the bodies of definitions that are not `@[expose]`d
/// from them, which is not known here: the kinds of the constants are left
/// as they are.
pub fn write_exported_view(private: &Path, out: &Path) -> Result<()> {
    use std::io::{BufRead, BufWriter, Write};
    const PRIVATE: &str = "[\"_private\",";
    let bad = |e: JsonError| HostError(format!("{}: {e}", private.display()));
    let reader = std::io::BufReader::new(std::fs::File::open(private).map_err(|e| io_err(private.display(), e))?);
    let mut writer = BufWriter::new(std::fs::File::create(out).map_err(|e| io_err(out.display(), e))?);
    let mut put = |line: &str| writer.write_all(line.as_bytes()).and_then(|()| writer.write_all(b"\n"));
    for line in reader.lines() {
        let line = line.map_err(|e| io_err(private.display(), e))?;
        let written = if !line.contains(PRIVATE) {
            put(&line)
        } else {
            let fields = json::object(&line).map_err(bad)?;
            let kind = fields.str("k").map_err(bad)?;
            if kind != "consts" && kind != "meta" {
                continue;
            }
            // The lists of a module's constants, without the private ones.
            let kept: Vec<(usize, &str)> = json::array(fields.req("names").map_err(bad)?)
                .map_err(bad)?
                .collect::<std::result::Result<Vec<&str>, _>>()
                .map_err(bad)?
                .into_iter()
                .enumerate()
                .filter(|(_, name)| !name.starts_with(PRIVATE))
                .collect();
            let names = kept.iter().map(|(_, name)| *name).collect::<Vec<_>>().join(",");
            let module = fields.req("m").map_err(bad)?;
            if kind == "meta" {
                if kept.is_empty() {
                    continue;
                }
                put(&format!("{{\"k\":\"meta\",\"m\":{module},\"names\":[{names}]}}"))
            } else {
                let codes = fields.str("kinds").map_err(bad)?;
                let codes: Vec<char> = codes.chars().collect();
                let kinds: String = kept.iter().filter_map(|(i, _)| codes.get(*i)).collect();
                put(&format!("{{\"k\":\"consts\",\"kinds\":\"{kinds}\",\"m\":{module},\"names\":[{names}]}}"))
            }
        };
        written.map_err(|e| io_err(out.display(), e))?;
    }
    writer.flush().map_err(|e| io_err(out.display(), e))
}

#[cfg(test)]
mod tests {
    use super::write_exported_view;

    #[test]
    fn the_exported_view_leaves_private_names_behind() {
        let dir = std::env::temp_dir().join(format!("shomei-exported-view-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let (private, exported) = (dir.join("private.ndjson"), dir.join("exported.ndjson"));
        let lines = [
            r#"{"k":"module","imports":[],"index":0,"isModule":true,"module":["A"]}"#,
            r#"{"k":"consts","kinds":"dtd","m":0,"names":[["A","f"],["_private","A",0,"A","g"],["A","h"]]}"#,
            r#"{"k":"meta","m":0,"names":[["_private","A",0,"A","m"]]}"#,
            r#"{"k":"protected","m":0,"name":["A","f"]}"#,
            r#"{"k":"protected","m":0,"name":["_private","A",0,"A","g"]}"#,
        ];
        std::fs::write(&private, lines.join("\n") + "\n").unwrap();
        write_exported_view(&private, &exported).unwrap();
        let expected = [
            lines[0],
            r#"{"k":"consts","kinds":"dd","m":0,"names":[["A","f"],["A","h"]]}"#,
            lines[3],
        ];
        assert_eq!(std::fs::read_to_string(&exported).unwrap(), expected.join("\n") + "\n");
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
