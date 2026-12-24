//! What declaring an inductive block makes besides the block itself: the flags of its types and their recursors.
//!
//! In Lean the kernel makes them (`add_inductive_fn` and `elim_nested_inductive_fn` of `inductive.cpp`), and the port
//! follows it, binder names included.  Here it is no part of the trust base: the bundled kernel makes the recursors
//! again from the types and constructors when it judges the block, and what is made here only has to be the same.  Of
//! the kernel's conditions on a block those are checked which decide the shape of a recursor or which the elaborator
//! has not looked at: the parameters, the universes of the fields, positivity.
use super::visible::alpha_eq;
use super::{Ctx, Meta, Transparency, R};
use crate::env::{Const, Kind, RecRule, Store};
use crate::expr::{Expr, BI, E};
use crate::level::{Level, LevelStore};
use crate::name::Name;
use rustc_hash::FxHashMap;

type Made<T> = Result<T, String>;

/// The binders taken off a term, outermost first; each domain is under those before it.
type Binders = Vec<(Name, BI, Expr)>;

struct Ctor {
    name: Name,
    ty: Expr,
    /// The constructor of the container, of which this one is the copy; the name itself in a type of the block.
    origin: Name,
}

/// A type of the block, or the copy of a container made for a nested occurrence.
struct Type {
    name: Name,
    ty: Expr,
    ctors: Vec<Ctor>,
}

/// A nested occurrence `I Ds`, over the parameters' variables, and the type which stands for it.
struct Nested {
    occurrence: Expr,
    name: Name,
}

/// An inductive type of the environment a constructor mentions, as a container.
struct Container {
    nparams: usize,
    all: Vec<Name>,
    lparams: Vec<Name>,
    ty: Expr,
    ctors: Vec<(Name, Expr)>,
}

/// A recursive field: the variables of its telescope, the type it ends in, and that type's indices.
struct RecField {
    field: Expr,
    xs: Vec<Expr>,
    target: usize,
    indices: Vec<Expr>,
}

struct Fields {
    fields: Vec<Expr>,
    recursive: Vec<RecField>,
    /// The indices of the constructor's own type.
    indices: Vec<Expr>,
}

struct Block {
    lparams: Vec<Name>,
    levels: Vec<Level>,
    params: Vec<Expr>,
    types: Vec<Type>,
    nindices: Vec<usize>,
    result: Level,
    unsafe_: bool,
}

fn text<T>(r: R<T>) -> Made<T> {
    r.map_err(|e| e.message().map_or_else(|| "(kernel) the elaborator could not decide a condition on the block".to_owned(), |m| m.native_text().to_owned()))
}

fn refuse<T>(message: impl std::fmt::Display) -> Made<T> {
    Err(format!("(kernel) {message}"))
}

/// Take `n` binders `∀` (or `fun`) off `e`.
fn strip(st: &Store, mut e: Expr, n: usize) -> Option<(Binders, Expr)> {
    let mut binders = Vec::with_capacity(n);
    for _ in 0..n {
        let (E::Pi(x, bi, d, b) | E::Lam(x, bi, d, b)) = st.get(e) else { return None };
        binders.push((x, bi, d));
        e = b;
    }
    Some((binders, e))
}

/// `e` with the parameters' variables abstracted, under the binders taken off for them.
fn wrap(st: &mut Store, lambda: bool, binders: &Binders, params: &[u32], e: Expr) -> Expr {
    let mut e = st.abstract_fvars(e, params);
    for &(x, bi, d) in binders.iter().rev() {
        e = if lambda { st.lam(x, bi, d, e) } else { st.pi(x, bi, d, e) };
    }
    e
}

fn mentions(st: &Store, e: Expr, names: &[Name]) -> bool {
    st.find_const(e, &mut |n| names.contains(&n)).is_some()
}

/// Lean's kernel `has_loose_bvars_in_domain b i (strict := true)`.
fn loose_in_domain(st: &Store, b: Expr, i: u32) -> bool {
    let E::Pi(_, bi, d, b) = st.get(b) else { return false };
    st.has_loose_bvar(d, i) && (bi.is_explicit() || loose_in_domain(st, b, 0)) || loose_in_domain(st, b, i + 1)
}

/// Lean's kernel `infer_implicit t (strict := true)` over all binders.
fn infer_implicit(st: &mut Store, t: Expr) -> Expr {
    let E::Pi(x, bi, d, b) = st.get(t) else { return t };
    let b = infer_implicit(st, b);
    let bi = if bi.is_explicit() && loose_in_domain(st, b, 0) { BI::Implicit } else { bi };
    st.pi(x, bi, d, b)
}

/// The elimination of nested occurrences (`elim_nested_inductive_fn`).
struct Unnest<'a> {
    containers: &'a FxHashMap<Name, Container>,
    levels: &'a [Level],
    params: &'a [Expr],
    ids: &'a [u32],
    types: Vec<Type>,
    nested: Vec<Nested>,
    error: Option<String>,
}

impl Unnest<'_> {
    /// `Iaux As is` for `e` a nested occurrence `I Ds is`; the copies of the containers of `I`'s block are added to
    /// the types when there are none for `Ds`.
    fn replace(&mut self, st: &mut Store, binders: &Binders, e: Expr) -> Option<Expr> {
        if self.error.is_some() || !matches!(st.get(e), E::App(..)) {
            return None;
        }
        let head = st.app_fn(e);
        let E::Const(container, levels) = st.get(head) else { return None };
        let info = self.containers.get(&container)?;
        let (_, args) = st.app_args(e);
        if info.nparams > args.len() {
            return None;
        }
        let (own, indices) = args.split_at(info.nparams);
        let names: Vec<Name> = self.types.iter().map(|t| t.name).collect();
        if !own.iter().any(|&a| mentions(st, a, &names)) {
            return None;
        }
        if own.iter().any(|&a| !st.ex.closed(a)) {
            self.error = Some(format!(
                "(kernel) invalid nested inductive datatype '{}', nested inductive datatypes parameters cannot contain local variables.",
                st.names.display(container)
            ));
            return None;
        }
        let occurrence = st.apps(head, own);
        let known = self.nested.iter().find(|n| alpha_eq(st, n.occurrence, occurrence, &mut Default::default())).map(|n| n.name);
        let name = match known {
            Some(name) => name,
            None => {
                let levels = st.lv.list_get(levels).to_vec();
                self.copy(st, binders, container, &levels, own)?
            }
        };
        let aux = st.cnst(name, self.levels);
        let aux = st.apps(aux, self.params);
        Some(st.apps(aux, indices))
    }

    fn copy(&mut self, st: &mut Store, binders: &Binders, container: Name, levels: &[Level], own: &[Expr]) -> Option<Name> {
        let containers = self.containers;
        let mut made = None;
        for &j in &containers[&container].all {
            let info = &containers[&j];
            let name = {
                let reserved = st.names.of("_nested");
                let name = st.names.append(reserved, j);
                st.names.append_after(name, &format!("_{}", self.nested.len() + 1))
            };
            let mut specialize = |st: &mut Store, ty: Expr| {
                let ty = st.instantiate_lparams(ty, &info.lparams, levels);
                let Some((_, body)) = strip(st, ty, own.len()) else {
                    self.error = Some("(kernel) invalid nested inductive datatype, ill-formed declaration".to_owned());
                    return None;
                };
                let body = st.instantiate_rev(body, own);
                Some(wrap(st, false, binders, self.ids, body))
            };
            let ty = specialize(st, info.ty)?;
            let mut ctors = Vec::with_capacity(info.ctors.len());
            for &(origin, ty) in &info.ctors {
                let ty = specialize(st, ty)?;
                let short = st.names.strip_prefix(j, origin).unwrap_or(origin);
                ctors.push(Ctor { name: st.names.append(name, short), ty, origin });
            }
            let head = st.cnst(j, levels);
            self.nested.push(Nested { occurrence: st.apps(head, own), name });
            self.types.push(Type { name, ty, ctors });
            if j == container {
                made = Some(name);
            }
        }
        made
    }
}

impl Meta {
    /// The constants of the inductive block `block` (its types and constructors, `Kind::Induct`'s flags
    /// placeholders) as Lean's kernel declares them: the types with their flags, the constructors, the recursors.
    pub(super) fn make_inductive(&mut self, block: &[Const]) -> Made<Vec<Const>> {
        let view = self.enter_view(false);
        let lctx = self.lctx;
        self.lctx = Ctx(0);
        let made = self.with_transparency(Transparency::All, |m| m.make_inductive_in(block));
        self.lctx = lctx;
        self.leave_view(view);
        made
    }

    fn make_inductive_in(&mut self, block: &[Const]) -> Made<Vec<Const>> {
        let Some(first) = block.iter().find(|c| matches!(c.kind, Kind::Induct { .. })) else {
            return refuse("invalid empty (mutual) inductive datatype declaration, it must contain at least one inductive type.");
        };
        let Kind::Induct { nparams, .. } = first.kind else { unreachable!() };
        let nparams = nparams as usize;
        let (lparams, unsafe_) = (first.lparams.clone(), first.unsafe_);
        for c in block {
            if self.st.ex.has_any_mvar(c.ty) {
                return refuse(format_args!("declaration has metavariables '{}'", self.st.names.display(c.name)));
            }
            if self.st.has_fvar(c.ty) {
                return refuse(format_args!("declaration has free variables '{}'", self.st.names.display(c.name)));
            }
        }
        let mut types = Vec::new();
        for c in block {
            let Kind::Induct { ctors, .. } = &c.kind else { continue };
            let mut own = Vec::with_capacity(ctors.len());
            for &k in ctors {
                let Some(ctor) = block.iter().find(|d| d.name == k && matches!(d.kind, Kind::Ctor { .. })) else {
                    return refuse(format_args!("unknown constant '{}'", self.st.names.display(k)));
                };
                own.push(Ctor { name: k, ty: ctor.ty, origin: k });
            }
            types.push(Type { name: c.name, ty: c.ty, ctors: own });
        }
        let all: Vec<Name> = types.iter().map(|t| t.name).collect();
        let levels: Vec<Level> = lparams.iter().map(|&n| self.st.lv.param(n)).collect();
        self.uniform_occurrences(&types, &all, &levels, nparams)?;

        let Some((binders, _)) = strip(&self.st, first.ty, nparams) else {
            return refuse("invalid inductive datatype declaration, incorrect number of parameters");
        };
        let mut params: Vec<Expr> = Vec::with_capacity(nparams);
        for (x, bi, d) in binders {
            let d = self.st.instantiate_rev(d, &params);
            params.push(self.inductive_local(x, bi, d));
        }
        let ids: Vec<u32> = params.iter().map(|&p| self.fvar_id(p)).collect();
        let (types, nested) = self.unnest(types, &levels, &params, &ids)?;

        let mut b = Block { lparams, levels, params, types, nindices: Vec::new(), result: LevelStore::ZERO, unsafe_ };
        self.type_formers(&mut b, all.len())?;
        let names: Vec<Name> = b.types.iter().map(|t| t.name).collect();
        let is_rec = b.types.iter().flat_map(|t| &t.ctors).any(|c| {
            let mut t = c.ty;
            while let E::Pi(_, _, d, rest) = self.st.get(t) {
                if mentions(&self.st, d, &names) {
                    return true;
                }
                t = rest;
            }
            false
        });
        // A field whose type is written as a function type.
        let reflexive = b.types.iter().flat_map(|t| &t.ctors).any(|c| {
            let mut t = c.ty;
            while let E::Pi(_, _, d, rest) = self.st.get(t) {
                if matches!(self.st.get(d), E::Pi(..)) && mentions(&self.st, d, &names) {
                    return true;
                }
                t = rest;
            }
            false
        });
        // The types and constructors, copies of containers included, while the recursors are made.
        let mut declared = Vec::new();
        for (t, &nindices) in b.types.iter().zip(&b.nindices) {
            declared.push(Const {
                name: t.name, lparams: b.lparams.clone(), ty: t.ty, unsafe_,
                kind: Kind::Induct {
                    nparams: nparams as u32, nindices: nindices as u32, all: names.clone(),
                    ctors: t.ctors.iter().map(|c| c.name).collect(), is_rec, reflexive, nnested: nested.len() as u32,
                },
            });
        }
        for t in &b.types {
            for (cidx, c) in t.ctors.iter().enumerate() {
                let mut arity = 0;
                let mut ty = c.ty;
                while let E::Pi(_, _, _, rest) = self.st.get(ty) {
                    arity += 1;
                    ty = rest;
                }
                if arity < nparams {
                    return refuse("invalid inductive datatype declaration, incorrect number of parameters");
                }
                declared.push(Const {
                    name: c.name, lparams: b.lparams.clone(), ty: c.ty, unsafe_,
                    kind: Kind::Ctor { induct: t.name, cidx: cidx as u32, nparams: nparams as u32, nfields: (arity - nparams) as u32 },
                });
            }
        }
        let recs = self.with_provisional_consts(&declared, |m| m.recursors(&b, &names))?;

        // The block itself, as it was given, with what was found about it.
        let mut made = Vec::with_capacity(block.len() + recs.len());
        for c in block {
            let found = declared.iter().find(|d| d.name == c.name).expect("a constant of the block");
            let mut c = Const { kind: found.kind.clone(), ..c.clone() };
            if let Kind::Induct { all: of, .. } = &mut c.kind {
                *of = all.clone();
            }
            made.push(c);
        }
        if nested.is_empty() {
            made.extend(recs);
            return Ok(made);
        }
        // `Main.rec_1`, … for the recursors of the copies.
        let mut renamed: FxHashMap<Name, Name> = FxHashMap::default();
        let main = self.st.names.str(all[0], "rec");
        for (i, t) in b.types[all.len()..].iter().enumerate() {
            let old = self.st.names.str(t.name, "rec");
            renamed.insert(old, self.st.names.append_after(main, &format!("_{}", i + 1)));
        }
        let origins: FxHashMap<Name, (Name, Name)> = b.types[all.len()..].iter()
            .flat_map(|t| t.ctors.iter().map(|c| (c.name, (t.name, c.origin)))).collect();
        for mut r in recs {
            r.name = renamed.get(&r.name).copied().unwrap_or(r.name);
            r.ty = self.restore_nested(r.ty, false, &b.params, &ids, &nested, &origins, &renamed)?;
            let Kind::Rec { all: of, rules, .. } = &mut r.kind else { unreachable!() };
            *of = all.clone();
            for rule in rules {
                rule.ctor = origins.get(&rule.ctor).map_or(rule.ctor, |&(_, origin)| origin);
                rule.rhs = self.restore_nested(rule.rhs, true, &b.params, &ids, &nested, &origins, &renamed)?;
            }
            made.push(r);
        }
        Ok(made)
    }

    /// The kernel's `mk_local_decl`: no local instance, its type without annotations.
    fn inductive_local(&mut self, x: Name, bi: BI, ty: Expr) -> Expr {
        let ty = self.consume_type_annotations(ty);
        self.push_local_raw(x, ty, None, bi)
    }

    /// `∀ xs, e` (or `fun xs => e`), the domains the variables' types as they are.
    fn inductive_bind(&mut self, lambda: bool, xs: &[Expr], e: Expr) -> Expr {
        let ids: Vec<u32> = xs.iter().map(|&x| self.fvar_id(x)).collect();
        let mut e = self.st.abstract_fvars(e, &ids);
        for i in (0..ids.len()).rev() {
            let (x, bi, ty) = {
                let d = self.fdecl(ids[i]);
                (d.name, d.bi, d.ty)
            };
            let ty = self.st.abstract_fvars(ty, &ids[..i]);
            e = if lambda { self.st.lam(x, bi, ty, e) } else { self.st.pi(x, bi, ty, e) };
        }
        e
    }

    /// `check_uniform_ind_occs`: in the constructors' types each type of the block is applied to the parameters and
    /// at the block's universe levels.
    fn uniform_occurrences(&mut self, types: &[Type], all: &[Name], levels: &[Level], nparams: usize) -> Made<()> {
        let levels = self.st.lv.list(levels);
        for c in types.iter().flat_map(|t| &t.ctors) {
            let mut bad = None;
            self.st.replace(c.ty, &mut |st, e, offset| {
                let E::Const(n, us) = st.get(st.app_fn(e)) else { return None };
                if bad.is_some() {
                    return Some(e);
                }
                if !all.contains(&n) {
                    return None;
                }
                let (_, args) = st.app_args(e);
                if args.len() > nparams {
                    return None;
                }
                let ok = args.len() == nparams && offset as usize >= nparams && st.lv.same_levels(us, levels)
                    && args.iter().enumerate().all(|(i, &a)| st.get(a) == E::BVar(offset - 1 - i as u32));
                if !ok {
                    bad = Some(n);
                }
                Some(e)
            });
            if let Some(n) = bad {
                return refuse(format_args!(
                    "invalid occurrence of datatype '{}' being declared: it must be applied to the parameters and universe levels of the mutual declaration",
                    self.st.names.display(n)
                ));
            }
        }
        Ok(())
    }

    fn unnest(&mut self, types: Vec<Type>, levels: &[Level], params: &[Expr], ids: &[u32]) -> Made<(Vec<Type>, Vec<Nested>)> {
        let mut containers = FxHashMap::default();
        let mut mentioned: Vec<Expr> = types.iter().flat_map(|t| t.ctors.iter().map(|c| c.ty)).collect();
        self.find_containers(&mut mentioned, &mut containers);
        let mut u = Unnest { containers: &containers, levels, params, ids, types, nested: Vec::new(), error: None };
        let mut done = 0;
        while done < u.types.len() {
            for i in 0..u.types[done].ctors.len() {
                let ty = u.types[done].ctors[i].ty;
                let Some((binders, body)) = strip(&self.st, ty, params.len()) else {
                    return refuse("invalid inductive datatype declaration, incorrect number of parameters");
                };
                let body = self.st.instantiate_rev(body, params);
                let nested = self.st.replace(body, &mut |st, e, _| u.replace(st, &binders, e));
                if let Some(e) = u.error {
                    return Err(e);
                }
                if nested != body {
                    u.types[done].ctors[i].ty = wrap(&mut self.st, false, &binders, ids, nested);
                }
            }
            done += 1;
        }
        Ok((u.types, u.nested))
    }

    /// The inductive types with parameters `terms` mention, and those the constructors of their blocks mention.
    fn find_containers(&self, terms: &mut Vec<Expr>, found: &mut FxHashMap<Name, Container>) {
        while let Some(e) = terms.pop() {
            let mut names = Vec::new();
            self.st.find_const(e, &mut |n| {
                names.push(n);
                false
            });
            while let Some(n) = names.pop() {
                if found.contains_key(&n) {
                    continue;
                }
                let Some(c) = self.find(n) else { continue };
                let Kind::Induct { nparams, all, ctors, .. } = &c.kind else { continue };
                if *nparams == 0 {
                    continue;
                }
                let ctors: Vec<(Name, Expr)> = ctors.iter().filter_map(|&k| self.find(k).map(|c| (k, c.ty))).collect();
                terms.extend(ctors.iter().map(|&(_, ty)| ty));
                names.extend(all.iter().copied());
                found.insert(n, Container { nparams: *nparams as usize, all: all.clone(), lparams: c.lparams.clone(), ty: c.ty, ctors });
            }
        }
    }

    /// `check_inductive_types`: the numbers of indices and the universe, the parameters the same in all types.  The
    /// types are not declared yet, so none mentions one; `own` of them are of the block itself.
    fn type_formers(&mut self, b: &mut Block, own: usize) -> Made<()> {
        let names: Vec<Name> = b.types.iter().map(|t| t.name).collect();
        for i in 0..b.types.len() {
            let mut ty = b.types[i].ty;
            if let Some(n) = self.st.find_const(ty, &mut |n| names.contains(&n)) {
                return refuse(format_args!("unknown constant '{}'", self.st.names.display(n)));
            }
            let mut seen = 0;
            loop {
                ty = text(self.whnf(ty))?;
                let E::Pi(x, bi, d, rest) = self.st.get(ty) else { break };
                let arg = if let Some(&param) = b.params.get(seen) {
                    if i > 0 && i < own {
                        let expected = self.fdecl(self.fvar_id(param)).ty;
                        if !text(self.is_def_eq(d, expected))? {
                            return refuse("parameters of all inductive datatypes must match");
                        }
                    }
                    param
                } else {
                    self.inductive_local(x, bi, d)
                };
                ty = self.st.instantiate1(rest, arg);
                seen += 1;
            }
            if seen < b.params.len() {
                return refuse("number of parameters mismatch in inductive datatype declaration");
            }
            b.nindices.push(seen - b.params.len());
            let E::Sort(level) = self.st.get(ty) else { return refuse("type expected") };
            if i == 0 {
                b.result = level;
            } else if !self.st.lv.is_equiv(&self.st.names, level, b.result) {
                return refuse("mutually inductive types must live in the same universe");
            }
        }
        Ok(())
    }

    /// `is_valid_ind_app`: which type `t` is an application of, to the parameters and to indices without the types.
    fn block_app(&self, b: &Block, names: &[Name], t: Expr) -> Option<(usize, Vec<Expr>)> {
        let E::Const(n, us) = self.st.get(self.st.app_fn(t)) else { return None };
        let i = names.iter().position(|&m| m == n)?;
        let (_, args) = self.st.app_args(t);
        let np = b.params.len();
        let ok = self.st.lv.list_get(us).len() == b.levels.len()
            && self.st.lv.list_get(us).iter().zip(&b.levels).all(|(&u, &v)| self.st.lv.same_level(u, v))
            && args.len() == np + b.nindices[i]
            && args[..np] == b.params[..]
            && !args[np..].iter().any(|&a| mentions(&self.st, a, names));
        ok.then(|| (i, args[np..].to_vec()))
    }

    /// `check_positivity` of the field `t`, the `arg`-th argument of `ctor`.
    fn positive(&mut self, b: &Block, names: &[Name], mut t: Expr, ctor: Name, arg: usize) -> Made<()> {
        loop {
            // Reduction makes no occurrence of a type being declared.
            if !mentions(&self.st, t, names) {
                return Ok(());
            }
            t = text(self.whnf(t))?;
            if !mentions(&self.st, t, names) {
                return Ok(());
            }
            let E::Pi(x, bi, d, rest) = self.st.get(t) else { break };
            if mentions(&self.st, d, names) {
                return refuse(format_args!("arg #{arg} of '{}' has a non positive occurrence of the datatypes being declared", self.st.names.display(ctor)));
            }
            let local = self.inductive_local(x, bi, d);
            t = self.st.instantiate1(rest, local);
        }
        if self.block_app(b, names, t).is_none() {
            return refuse(format_args!("arg #{arg} of '{}' contains a non valid occurrence of the datatypes being declared", self.st.names.display(ctor)));
        }
        Ok(())
    }

    /// The fields of a constructor of the `own`-th type, after the kernel's conditions on them (`check_constructors`).
    fn constructor_fields(&mut self, b: &Block, names: &[Name], own: usize, ctor: &Ctor) -> Made<Fields> {
        let mut t = ctor.ty;
        let mut fields = Vec::new();
        let mut recursive = Vec::new();
        let mut i = 0;
        let in_prop = self.st.lv.is_equiv(&self.st.names, b.result, LevelStore::ZERO);
        while let E::Pi(x, bi, d, rest) = self.st.get(t) {
            i += 1;
            if let Some(&param) = b.params.get(i - 1) {
                let expected = self.fdecl(self.fvar_id(param)).ty;
                if !text(self.is_def_eq(d, expected))? {
                    return refuse(format_args!("arg #{i} of '{}' does not match inductive datatypes parameters'", self.st.names.display(ctor.name)));
                }
                t = self.st.instantiate1(rest, param);
                continue;
            }
            if !in_prop {
                let level = text(self.get_level(d))?;
                if !self.st.lv.geq(&self.st.names, b.result, level) {
                    return refuse(format_args!(
                        "universe level of type_of(arg #{i}) of '{}' is too big for the corresponding inductive datatype",
                        self.st.names.display(ctor.name)
                    ));
                }
            }
            if !b.unsafe_ {
                self.positive(b, names, d, ctor.name, i)?;
            }
            let field = self.inductive_local(x, bi, d);
            fields.push(field);
            if mentions(&self.st, d, names) {
                let mut xs = Vec::new();
                let mut ty = text(self.whnf(d))?;
                while let E::Pi(x, bi, d, rest) = self.st.get(ty) {
                    let local = self.inductive_local(x, bi, d);
                    xs.push(local);
                    let rest = self.st.instantiate1(rest, local);
                    ty = text(self.whnf(rest))?;
                }
                if let Some((target, indices)) = self.block_app(b, names, ty) {
                    recursive.push(RecField { field, xs, target, indices });
                }
            }
            t = self.st.instantiate1(rest, field);
        }
        match self.block_app(b, names, t) {
            Some((j, indices)) if j == own => Ok(Fields { fields, recursive, indices }),
            _ => refuse(format_args!("invalid return type for '{}'", self.st.names.display(ctor.name))),
        }
    }

    /// `elim_only_at_universe_zero`: whether the recursors only make proofs.
    fn eliminates_to_prop(&mut self, b: &Block, fields: &[Vec<Fields>]) -> Made<bool> {
        if self.st.lv.is_never_zero(b.result) {
            return Ok(false);
        }
        if b.types.len() > 1 || fields[0].len() > 1 {
            return Ok(true);
        }
        let Some(ctor) = fields[0].first() else { return Ok(false) };
        // Each field is a proof or occurs in the constructor's type.
        for &x in &ctor.fields {
            let ty = self.fdecl(self.fvar_id(x)).ty;
            let level = text(self.get_level(ty))?;
            if !self.st.lv.is_equiv(&self.st.names, level, LevelStore::ZERO) && !ctor.indices.contains(&x) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The recursors of the types, the types and constructors declared.
    fn recursors(&mut self, b: &Block, names: &[Name]) -> Made<Vec<Const>> {
        let mut fields: Vec<Vec<Fields>> = Vec::with_capacity(b.types.len());
        for (i, t) in b.types.iter().enumerate() {
            fields.push(t.ctors.iter().map(|c| self.constructor_fields(b, names, i, c)).collect::<Made<_>>()?);
        }
        let mut lparams = b.lparams.clone();
        let mut levels = b.levels.clone();
        let elim = if self.eliminates_to_prop(b, &fields)? {
            LevelStore::ZERO
        } else {
            let mut u = self.st.names.of("u");
            let mut i = 1;
            while b.lparams.contains(&u) {
                u = self.st.names.of(&format!("u_{i}"));
                i += 1;
            }
            lparams.insert(0, u);
            let level = self.st.lv.param(u);
            levels.insert(0, level);
            level
        };
        // Like-K: a proposition with one constructor, which has no fields.
        let k = b.types.len() == 1 && fields[0].len() == 1 && fields[0][0].fields.is_empty()
            && self.st.lv.is_equiv(&self.st.names, b.result, LevelStore::ZERO);

        // Each type's motive, with its indices and major premise.
        let mut motives = Vec::with_capacity(b.types.len());
        let mut majors = Vec::with_capacity(b.types.len());
        for (i, t) in b.types.iter().enumerate() {
            let mut ty = t.ty;
            let mut xs = Vec::new();
            for n in 0.. {
                ty = text(self.whnf(ty))?;
                let E::Pi(x, bi, d, rest) = self.st.get(ty) else { break };
                let arg = match b.params.get(n) {
                    Some(&param) => param,
                    None => {
                        let index = self.inductive_local(x, bi, d);
                        xs.push(index);
                        index
                    }
                };
                ty = self.st.instantiate1(rest, arg);
            }
            let head = self.st.cnst(t.name, &b.levels);
            let head = self.st.apps(head, &b.params);
            let major_ty = self.st.apps(head, &xs);
            let x = self.st.names.of("t");
            xs.push(self.inductive_local(x, BI::Default, major_ty));
            let sort = self.st.sort(elim);
            let motive_ty = self.inductive_bind(false, &xs, sort);
            let motive = if b.types.len() > 1 { self.st.names.of(&format!("motive_{}", i + 1)) } else { self.st.names.of("motive") };
            motives.push(self.inductive_local(motive, BI::Default, motive_ty));
            majors.push(xs);
        }
        let mut minors = Vec::new();
        for (t, ctors) in b.types.iter().zip(&fields) {
            for (c, f) in t.ctors.iter().zip(ctors) {
                let ty = self.st.apps(motives[own_index(names, t.name)], &f.indices);
                let value = self.st.cnst(c.name, &b.levels);
                let value = self.st.apps(value, &b.params);
                let value = self.st.apps(value, &f.fields);
                let ty = self.st.app(ty, value);
                let mut xs = f.fields.clone();
                for r in &f.recursive {
                    let ih = self.st.apps(motives[r.target], &r.indices);
                    let at = self.st.apps(r.field, &r.xs);
                    let ih = self.st.app(ih, at);
                    let ih = self.inductive_bind(false, &r.xs, ih);
                    let x = self.fdecl(self.fvar_id(r.field)).name;
                    let x = self.st.names.append_after(x, "_ih");
                    xs.push(self.inductive_local(x, BI::Default, ih));
                }
                let ty = self.inductive_bind(false, &xs, ty);
                let x = self.st.names.strip_prefix(t.name, c.name).unwrap_or(c.name);
                minors.push(self.inductive_local(x, BI::Default, ty));
            }
        }

        let prefix: Vec<Expr> = b.params.iter().chain(&motives).chain(&minors).copied().collect();
        let mut made = Vec::with_capacity(b.types.len());
        let mut minor = 0;
        for (i, t) in b.types.iter().enumerate() {
            let xs: Vec<Expr> = prefix.iter().chain(&majors[i]).copied().collect();
            let ty = self.st.apps(motives[i], &majors[i]);
            let ty = self.inductive_bind(false, &xs, ty);
            let ty = infer_implicit(&mut self.st, ty);
            let mut rules = Vec::with_capacity(t.ctors.len());
            for (c, f) in t.ctors.iter().zip(&fields[i]) {
                let mut rhs = self.st.apps(minors[minor], &f.fields);
                minor += 1;
                for r in &f.recursive {
                    let rec = self.st.names.str(names[r.target], "rec");
                    let ih = self.st.cnst(rec, &levels);
                    let ih = self.st.apps(ih, &prefix);
                    let ih = self.st.apps(ih, &r.indices);
                    let at = self.st.apps(r.field, &r.xs);
                    let ih = self.st.app(ih, at);
                    let ih = self.inductive_bind(true, &r.xs, ih);
                    rhs = self.st.app(rhs, ih);
                }
                let xs: Vec<Expr> = prefix.iter().chain(&f.fields).copied().collect();
                rules.push(RecRule { ctor: c.name, nfields: f.fields.len() as u32, rhs: self.inductive_bind(true, &xs, rhs) });
            }
            made.push(Const {
                name: self.st.names.str(t.name, "rec"),
                lparams: lparams.clone(),
                ty,
                unsafe_: b.unsafe_,
                kind: Kind::Rec {
                    all: names.to_vec(), nparams: b.params.len() as u32, nindices: b.nindices[i] as u32, nmotives: motives.len() as u32,
                    nminors: minors.len() as u32, rules, k,
                },
            });
        }
        Ok(made)
    }

    /// `restore_nested`: `e`, a recursor's type or the right side of a rule, with the nested occurrences back in place
    /// of the copies made for them.
    #[allow(clippy::too_many_arguments)]
    fn restore_nested(
        &mut self, e: Expr, lambda: bool, params: &[Expr], ids: &[u32], nested: &[Nested], origins: &FxHashMap<Name, (Name, Name)>,
        renamed: &FxHashMap<Name, Name>,
    ) -> Made<Expr> {
        let (binders, body) = strip(&self.st, e, params.len()).expect("a recursor's parameters");
        let body = self.st.instantiate_rev(body, params);
        let body = self.st.replace(body, &mut |st, e, _| {
            if let E::Const(n, us) = st.get(e)
                && let Some(&new) = renamed.get(&n)
            {
                return Some(st.cnst_l(new, us));
            }
            let head = st.const_name(st.app_fn(e))?;
            if let Some(n) = nested.iter().find(|n| n.name == head) {
                let (_, args) = st.app_args(e);
                return Some(st.apps(n.occurrence, args.get(params.len()..)?));
            }
            let &(of, origin) = origins.get(&head)?;
            let n = nested.iter().find(|n| n.name == of)?;
            let (_, args) = st.app_args(e);
            let fields = args.get(params.len()..)?;
            let (container, own) = st.app_args(n.occurrence);
            let E::Const(_, us) = st.get(container) else { return None };
            let ctor = st.cnst_l(origin, us);
            let ctor = st.apps(ctor, &own);
            Some(st.apps(ctor, fields))
        });
        Ok(wrap(&mut self.st, lambda, &binders, ids, body))
    }
}

fn own_index(names: &[Name], name: Name) -> usize {
    names.iter().position(|&n| n == name).expect("a type of the block")
}
