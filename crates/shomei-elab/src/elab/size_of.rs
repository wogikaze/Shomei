//! Lean's `mkSizeOfInstances` (`Meta/SizeOf`): for an inductive block, the functions `T₁._sizeOf_1`, … over the
//! recursors (nested occurrences' auxiliary recursors included), each type's instance `T._sizeOf_inst` and each
//! constructor's `C.sizeOf_spec`, with their simp and `grind =` entries.
use super::Elab;
use crate::core::Core;
use crate::env::{Const, Hints, Block, Kind};
use crate::expr::{BI, E, Expr};
use crate::level::Level;
use crate::meta::{R, err, msg_data::MsgData};
use crate::modules::Exported;
use crate::name::Name;
use rustc_hash::FxHashMap;

/// A block's `_sizeOf_<i>` functions (`mkSizeOfFns`), with the recursor each is of, and whether the block is nested.
struct SizeOfFns {
    fns: Vec<Name>,
    rec_map: FxHashMap<Name, Name>,
    nested: bool,
}

/// `SizeOfSpecNested.Context`: the constructor whose spec theorem is proved, and the theorem's parameters and local
/// `SizeOf` instances.
struct NestedCx<'a> {
    ctor: Name,
    fns: &'a SizeOfFns,
    params: Vec<Expr>,
    insts: Vec<Expr>,
}

impl<C: Core> Elab<C> {
    /// `mkSizeOfInstances` for the block of `ty`, with the instances exposed even when a constructor is private, under
    /// its `prependError`.
    pub(super) fn add_size_of_instances(&mut self, ty: Name, functions_export: Exported, exported: Exported) -> R<()> {
        let prefix = crate::md!["failed to generate `SizeOf` instance for `", MsgData::ConstName(ty), "`:"];
        self.prepend_error(prefix, |me| me.add_size_of_instances_core(ty, functions_export, exported))
    }

    fn add_size_of_instances_core(&mut self, ty: Name, functions_export: Exported, exported: Exported) -> R<()> {
        let size_of = self.m.n("SizeOf");
        if !self.m.opts().gen_size_of || self.m.find(size_of).is_none() {
            return Ok(());
        }
        let Some(k) = self.m.find(ty).cloned() else { return err("unknown inductive type") };
        let Kind::Induct { all, nnested, .. } = &k.kind else { return Ok(()) };
        let (all, nnested) = (all.clone(), *nnested);
        // The command's constants so far: Lean enables realizations for them after `mkSizeOfInstances`.
        let block: std::sync::Arc<Vec<Name>> = std::sync::Arc::new(self.effects.consts.iter().map(|c| c.name).collect());
        if k.unsafe_ || self.is_inductive_predicate_name(ty)? || !self.is_large_eliminating(ty) {
            return Ok(());
        }
        // `mkSizeOfFns`, under `withExporting (isExporting := !isPrivateName typeName && !indInfo.ctors.any
        // isPrivateName)`: for a public type with public constructors, `ignoreField` reduces field types in the module's
        // exported view, where a definition whose body is not exposed does not unfold.
        let private = |me: &Self, n: Name| {
            let names = &me.m.st_ref().names;
            names.display(names.root(n)) == "_private"
        };
        let ctors = match &k.kind {
            Kind::Induct { ctors, .. } => ctors.clone(),
            _ => Vec::new(),
        };
        let exporting = !private(self, ty) && !ctors.iter().any(|&c| private(self, c));
        let base = self.m.st().names.str_scoped(all[0], "_sizeOf");
        let mut fns = Vec::new();
        let mut rec_map = FxHashMap::default();
        let mut recs: Vec<Name> = all.iter().map(|&t| self.m.st().names.str(t, "rec")).collect();
        for j in 1..=nnested {
            recs.push(self.m.st().names.str(all[0], &format!("rec_{j}")));
        }
        for (i, rec) in recs.into_iter().enumerate() {
            let name = self.append_index_after(base, i + 1);
            self.mk_size_of_fn(rec, name, functions_export, exporting)?;
            fns.push(name);
            rec_map.insert(rec, name);
        }
        for (&t, &f) in all.iter().zip(&fns) {
            self.mk_size_of_inst(t, f, exported)?;
        }
        if !self.m.opts().gen_size_of_spec {
            return Ok(());
        }
        let fns = SizeOfFns { fns, rec_map, nested: nnested > 0 };
        for &t in &all {
            let ctors = match self.m.find(t).map(|c| c.kind.clone()) {
                Some(Kind::Induct { ctors, .. }) => ctors,
                _ => Vec::new(),
            };
            for c in ctors {
                self.mk_size_of_spec(t, c, &fns, &block)?;
            }
        }
        Ok(())
    }

    /// `Name.appendIndexAfter`: `n_i`, in the name before a hygienic name's macro scopes (`modifyBase`).
    pub(super) fn append_index_after(&mut self, n: Name, i: usize) -> Name {
        self.m.st().names.append_after(n, &format!("_{i}"))
    }

    /// `isInductivePredicate`: a type family into `Prop`.
    pub(super) fn is_inductive_predicate_name(&mut self, t: Name) -> R<bool> {
        let Some(ty) = self.m.find(t).map(|c| c.ty) else { return Ok(false) };
        let saved = self.m.lctx();
        let (_, body) = self.m.forall_telescope_reducing(ty)?;
        let body = self.m.whnf(body)?;
        let r = matches!(self.m.st_ref().get(body), E::Sort(l) if l == crate::level::LevelStore::ZERO);
        self.m.set_lctx(saved);
        Ok(r)
    }

    /// `isLargeEliminating`: the recursor has a universe parameter more than the type.
    fn is_large_eliminating(&mut self, t: Name) -> bool {
        let rec = self.m.st().names.str(t, "rec");
        match (self.m.find(t), self.m.find(rec)) {
            (Some(i), Some(r)) => r.lparams.len() > i.lparams.len(),
            _ => false,
        }
    }

    /// `mkLocalInstances`: a `SizeOf` instance local for each parameter `SizeOf` applies to (under the parameter's own
    /// binders), the locals pushed.
    fn size_of_local_instances(&mut self, params: &[Expr]) -> R<Vec<Expr>> {
        let mut insts = Vec::new();
        for &p in params {
            let pt = self.m.infer(p)?;
            let saved = self.m.lctx();
            // Lean's `mkLocalInstances`: a parameter without a `SizeOf` instance type (`mkAppM` failing) has none.
            let ty = (|| -> R<Option<Expr>> {
                let (xs, _) = self.m.forall_telescope_reducing(pt)?;
                let t = self.m.st().apps(p, &xs);
                Ok(self.mk_app_m("SizeOf", &[t]).and_then(|s| self.m.mk_forall(&xs, s)).ok())
            })();
            self.m.set_lctx(saved);
            if let Some(ty) = ty? {
                let n = self.fresh_size_of_name("inst");
                insts.push(self.m.push_local(n, ty, None, BI::Inst, false));
            }
        }
        Ok(insts)
    }

    pub(super) fn fresh_size_of_name(&mut self, base: &str) -> Name {
        let n = self.m.n(base);
        self.inaccessible(n)
    }

    /// `e` with the instance-implicit binders among its first `n` made implicit (`withInstImplicitAsImplicit`).
    fn inst_as_implicit(&mut self, e: Expr, n: usize) -> Expr {
        if n == 0 {
            return e;
        }
        match self.m.st_ref().get(e) {
            E::Pi(x, bi, t, b) => {
                let b = self.inst_as_implicit(b, n - 1);
                let bi = if bi == BI::Inst { BI::Implicit } else { bi };
                self.m.st().pi(x, bi, t, b)
            }
            E::Lam(x, bi, t, b) => {
                let b = self.inst_as_implicit(b, n - 1);
                let bi = if bi == BI::Inst { BI::Implicit } else { bi };
                self.m.st().lam(x, bi, t, b)
            }
            _ => e,
        }
    }

    fn nat_lit_one(&mut self) -> Expr {
        let nat = self.mk_const_app("Nat", &[], &[]);
        let one = self.m.st().mk(E::Nat(1));
        let inst = self.mk_const_app("instOfNatNat", &[], &[one]);
        self.mk_const_app("OfNat.ofNat", &[crate::level::LevelStore::ZERO], &[nat, one, inst])
    }

    /// `mkAdd a b` on `Nat`.
    fn nat_add(&mut self, a: Expr, b: Expr) -> Expr {
        let z = crate::level::LevelStore::ZERO;
        let nat = self.mk_const_app("Nat", &[], &[]);
        let add = self.mk_const_app("instAddNat", &[], &[]);
        let inst = self.mk_const_app("instHAdd", &[z], &[nat, add]);
        self.mk_const_app("HAdd.hAdd", &[z, z, z], &[nat, nat, nat, inst, a, b])
    }

    /// `ignoreFieldType`: a function field (other than `Unit → …` chains) has no size.
    fn ignore_field_type(&mut self, t: Expr) -> R<bool> {
        let t = self.m.whnf(t)?;
        match self.m.st_ref().get(t) {
            E::Pi(_, _, d, b) => {
                let unit = self.m.n("Unit");
                if !self.m.st_ref().has_loose_bvar(b, 0) && self.m.st_ref().const_name(d) == Some(unit) && matches!(self.m.st_ref().get(d), E::Const(..)) {
                    self.ignore_field_type(b)
                } else {
                    Ok(true)
                }
            }
            _ => Ok(false),
        }
    }

    /// `isInductiveHypothesis?`: the argument `t` of `… → motive … t` when `x`'s type is that for one of `motives`.
    fn ih_target(&mut self, motives: &[Expr], x: Expr) -> R<Option<Expr>> {
        let t = self.m.infer(x)?;
        let saved = self.m.lctx();
        let (_, body) = self.m.forall_telescope_reducing(t)?;
        self.m.set_lctx(saved);
        let st = self.m.st_ref();
        let r = matches!(st.get(body), E::App(..)) && motives.contains(&st.app_fn(body));
        Ok(r.then(|| match st.get(body) {
            E::App(_, a) => a,
            _ => unreachable!(),
        }))
    }

    /// `mkSizeOfFn`: `name`, the size of the major premise of recursor `rec`, by the recursor with motives `Nat`.
    fn mk_size_of_fn(&mut self, rec: Name, name: Name, exported: Exported, exporting: bool) -> R<()> {
        let Some(r) = self.m.find(rec).cloned() else { return err("unknown recursor") };
        let Kind::Rec { nparams, nindices, nmotives, nminors, .. } = r.kind else { return err("not a recursor") };
        let (np, ni, nmo, nmi) = (nparams as usize, nindices as usize, nmotives as usize, nminors as usize);
        let saved = self.m.lctx();
        let res = (|| {
            let (xs, _) = self.m.forall_telescope_reducing(r.ty)?;
            let params = xs[..np].to_vec();
            let motive_fvars = xs[np..np + nmo].to_vec();
            let minor_fvars = xs[np + nmo..np + nmo + nmi].to_vec();
            let indices = xs[np + nmo + nmi..np + nmo + nmi + ni].to_vec();
            let major = xs[np + nmo + nmi + ni];
            let lparams = r.lparams[1..].to_vec();
            let insts = self.size_of_local_instances(&params)?;
            let nat = self.mk_const_app("Nat", &[], &[]);
            let mut motives = Vec::new();
            for &m in &motive_fvars {
                let mt = self.m.infer(m)?;
                let s = self.m.lctx();
                let (ys, _) = self.m.forall_telescope_reducing(mt)?;
                let v = self.m.mk_lambda(&ys, nat);
                self.m.set_lctx(s);
                motives.push(v?);
            }
            let mut us: Vec<Level> = vec![self.m.st().lv.succ(crate::level::LevelStore::ZERO)];
            us.extend(lparams.iter().map(|&p| self.m.st().lv.param(p)));
            let rec_fn = self.m.st().cnst(rec, &us);
            let mut val = self.m.st().apps(rec_fn, &params);
            val = self.m.st().apps(val, &motives);
            // The minor premises' types with the motives instantiated.
            let vt = self.m.infer(val)?;
            let mut minors_inst = Vec::new();
            let mut t = vt;
            for _ in 0..nmi {
                let tw = self.m.whnf(t)?;
                let E::Pi(x, bi, d, b) = self.m.st_ref().get(tw) else { return err("sizeOf: recursor type") };
                let v = self.m.push_local(x, d, None, bi, false);
                minors_inst.push(v);
                t = self.m.st().instantiate1(b, v);
            }
            let mut minors = Vec::new();
            for i in 0..nmi {
                let s = self.m.lctx();
                let mt = self.m.infer(minor_fvars[i])?;
                let (fs, _) = self.m.forall_telescope_reducing(mt)?;
                let mt2 = self.m.infer(minors_inst[i])?;
                let mut fs2 = Vec::new();
                let mut t2 = mt2;
                for _ in 0..fs.len() {
                    let tw = self.m.whnf(t2)?;
                    let E::Pi(x, bi, d, b) = self.m.st_ref().get(tw) else { break };
                    let v = self.m.push_local(x, d, None, bi, false);
                    fs2.push(v);
                    t2 = self.m.st().instantiate1(b, v);
                }
                let mut minor = self.nat_lit_one();
                for (j, (&x, &x2)) in fs.iter().zip(&fs2).enumerate() {
                    let _ = j;
                    if self.ih_target(&motive_fvars, x)?.is_some() {
                        continue;
                    }
                    let xt = self.m.infer(x)?;
                    let view = self.m.enter_view(exporting);
                    let ignored = self.ignore_field_type(xt);
                    self.m.leave_view(view);
                    if ignored? {
                        continue;
                    }
                    // `isRecField?`: the induction hypothesis about this field.
                    let mut rec_idx = None;
                    for (k, &y) in fs.iter().enumerate() {
                        if let Some(a) = self.ih_target(&motive_fvars, y)?
                            && self.m.st_ref().app_fn(a) == x
                        {
                            rec_idx = Some(k);
                            break;
                        }
                    }
                    let term = match rec_idx {
                        Some(k) => {
                            // `mkSizeOfRecFieldFormIH`.
                            let mut ih = fs2[k];
                            loop {
                                let ty = self.m.infer(ih)?;
                                let ty = self.m.whnf(ty)?;
                                if !matches!(self.m.st_ref().get(ty), E::Pi(..)) {
                                    break;
                                }
                                let u = self.mk_const_app("Unit.unit", &[], &[]);
                                ih = self.m.st().app(ih, u);
                            }
                            ih
                        }
                        None => self.mk_app_m("SizeOf.sizeOf", &[x2])?,
                    };
                    minor = self.nat_add(minor, term);
                }
                let v = self.m.mk_lambda(&fs2, minor);
                self.m.set_lctx(s);
                minors.push(v?);
            }
            let mut size_params = params.clone();
            size_params.extend(&insts);
            size_params.extend(&indices);
            size_params.push(major);
            let ty = self.m.mk_forall(&size_params, nat)?;
            let ty = self.inst_as_implicit(ty, np);
            val = self.m.st().apps(val, &minors);
            val = self.m.st().apps(val, &indices);
            val = self.m.st().app(val, major);
            let value = self.m.mk_lambda(&size_params, val)?;
            let value = self.inst_as_implicit(value, np);
            Ok(Const { name, lparams, ty, kind: Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: false }, unsafe_: false })
        })();
        self.m.set_lctx(saved);
        self.add_derived(res?, exported, &[])?;
        // `mkSizeOfFn`'s `enableRealizationsForConst`.
        self.enable_realizations(name);
        Ok(())
    }

    /// `T._sizeOf_inst : ∀ params indices insts, SizeOf (T params indices)`, `SizeOf.mk` of `fn`, an instance.
    fn mk_size_of_inst(&mut self, t: Name, f: Name, exported: Exported) -> R<()> {
        let Some(k) = self.m.find(t).cloned() else { return err("unknown inductive type") };
        let Kind::Induct { nparams, .. } = k.kind else { return err("not an inductive type") };
        let np = nparams as usize;
        let name = self.m.st().names.str_scoped(t, "_sizeOf_inst");
        let saved = self.m.lctx();
        let res = (|| {
            let (xs, _) = self.m.forall_telescope_reducing(k.ty)?;
            let params = xs[..np].to_vec();
            let indices = xs[np..].to_vec();
            let insts = self.size_of_local_instances(&params)?;
            let us: Vec<Level> = k.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let ind = self.m.st().cnst(t, &us);
            let ind_ty = self.m.st().apps(ind, &xs);
            let cls = self.mk_app_m("SizeOf", &[ind_ty])?;
            let mn = self.m.n("m");
            let m = self.m.push_local(mn, ind_ty, None, BI::Default, false);
            let fc = self.m.st().cnst(f, &us);
            let mut app = self.m.st().apps(fc, &params);
            app = self.m.st().apps(app, &insts);
            app = self.m.st().apps(app, &indices);
            app = self.m.st().app(app, m);
            let v = self.m.mk_lambda(&[m], app)?;
            let mk = self.mk_app_m("SizeOf.mk", &[v])?;
            let mut bs = xs.clone();
            bs.extend(&insts);
            let ty = self.m.mk_forall(&bs, cls)?;
            let ty = self.inst_as_implicit(ty, np);
            let value = self.m.mk_lambda(&bs, mk)?;
            let value = self.inst_as_implicit(value, np);
            Ok(Const { name, lparams: k.lparams.clone(), ty, kind: Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: false }, unsafe_: false })
        })();
        self.m.set_lctx(saved);
        // The instance is exposed, so that the spec theorems are definitional publicly.
        let exported = if exported == Exported::Absent { Exported::Absent } else { Exported::AsIs };
        self.add_derived(res?, exported, &[])?;
        // `registerInstance`, in force at once for the block's spec theorems.
        let red = crate::record::Record::Reducibility { name, status: "instanceReducible".into(), scope: None };
        self.m.add_entry(&red);
        self.effects.entries.push(red);
        let rec = self.instance_record(name, 1000.into())?;
        self.m.add_entry(&rec);
        self.effects.entries.push(rec);
        // `mkSizeOfInstances`' `enableRealizationsForConst`, after `registerInstance`.
        self.enable_realizations(name);
        Ok(())
    }

    /// `mkSizeOfSpecTheorem`: `C.sizeOf_spec : ∀ params insts fields, sizeOf (C params fields) = 1 + sizeOf f₁ + …`,
    /// by reflexivity (by `SizeOfSpecNested.main` for a nested type), with its simp entry and `grind =`, which Lean adds
    /// before it enables realizations for the `block`'s constants.
    fn mk_size_of_spec(&mut self, t: Name, c: Name, fns: &SizeOfFns, block: &std::sync::Arc<Vec<Name>>) -> R<()> {
        let Some(ci) = self.m.find(c).cloned() else { return err("unknown constructor") };
        let Kind::Ctor { nparams, .. } = ci.kind else { return err("not a constructor") };
        let Some(Kind::Induct { nparams: inp, .. }) = self.m.find(t).map(|k| k.kind.clone()) else { return err("not an inductive type") };
        let np = nparams as usize;
        let name = self.m.st().names.str_scoped(c, "sizeOf_spec");
        // Lean builds the theorem `withExporting (isExporting := !isPrivateName ctorName)`, its value `withoutExporting`:
        // a public constructor's field types are reduced (`ignoreField`) in the module's exported view, where a
        // definition whose body is not exposed does not unfold. A private constructor's are in the command's view, the
        // one its `SizeOf` functions were built in.
        let private_ctor = self.m.st_ref().names.display(self.m.st_ref().names.root(c)) == "_private";
        let saved = self.m.lctx();
        let view = if private_ctor { None } else { self.m.enter_view(true) };
        let res = self.size_of_spec_const(t, c, &ci, np, inp as usize, name, fns);
        self.m.leave_view(view);
        self.m.set_lctx(saved);
        let c = res?;
        let exported = if self.module_file { Exported::Axiom } else { Exported::AsIs };
        let private = self.m.st_ref().names.display(self.m.st_ref().names.root(name)) == "_private";
        let exported = if private && self.module_file { Exported::Absent } else { exported };
        self.add_derived(c, exported, &[])?;
        let simp = self.m.n("simp");
        self.add_simp_theorem(simp, name, true, false, 1000, super::instances::AttrKind::Global)?;
        // `grindAttr.add thmName (← `(attr| grind =)) .global`, once the theorem is in the environment.
        let inst = self.ds_grind_eq_attribute();
        self.queue_handler_command(super::command::HandlerCommand::Attribute { decl: name, inst });
        self.realizations_off.insert(name, block.clone());
        Ok(())
    }

    /// `mkSizeOfSpecTheorem`'s theorem `name` for constructor `c` (`ci`, with `np` parameters) of type `t` (with
    /// `inp` parameters).
    fn size_of_spec_const(&mut self, t: Name, c: Name, ci: &Const, np: usize, inp: usize, name: Name, fns: &SizeOfFns) -> R<Const> {
        let (xs, _) = self.m.forall_telescope_reducing(ci.ty)?;
        let params = xs[..np].to_vec();
        let fields = xs[np..].to_vec();
        let us: Vec<Level> = ci.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let cc = self.m.st().cnst(c, &us);
        let ctor_app = self.m.st().apps(cc, &xs);
        let insts = self.size_of_local_instances(&params)?;
        let app_ty = self.m.infer(ctor_app)?;
        let (_, targs) = self.m.st_ref().app_args(app_ty);
        let indices: Vec<Expr> = targs[inp..].to_vec();
        let inst_name = self.m.st().names.str_scoped(t, "_sizeOf_inst");
        let mut inst = self.m.st().cnst(inst_name, &us);
        inst = self.m.st().apps(inst, &params);
        inst = self.m.st().apps(inst, &indices);
        inst = self.m.st().apps(inst, &insts);
        let u = self.m.get_level(app_ty)?;
        let lhs = self.mk_const_app("SizeOf.sizeOf", &[u], &[app_ty, inst, ctor_app]);
        let mut rhs = self.nat_lit_one();
        for &f in &fields {
            let ft = self.m.infer(f)?;
            if self.ignore_field_type(ft)? {
                continue;
            }
            let s = self.mk_app_m("SizeOf.sizeOf", &[f])?;
            rhs = self.nat_add(rhs, s);
        }
        let target = self.mk_eq(lhs, rhs)?;
        let mut bs = params.clone();
        bs.extend(&insts);
        bs.extend(&fields);
        let ty = self.m.mk_forall(&bs, target)?;
        let view = self.m.enter_view(false);
        let value = (|| {
            let proof = if fns.nested {
                let cx = NestedCx { ctor: c, fns, params: params.clone(), insts: insts.clone() };
                self.size_of_nested_main(&cx, lhs, rhs)?
            } else {
                let nat = self.mk_const_app("Nat", &[], &[]);
                let one = self.m.st().lv.succ(crate::level::LevelStore::ZERO);
                self.mk_const_app("Eq.refl", &[one], &[nat, rhs])
            };
            let value = self.m.mk_lambda(&bs, proof)?;
            let vt = self.m.infer(value)?;
            if !self.m.is_def_eq(vt, ty)? {
                return err("type mismatch");
            }
            Ok(value)
        })();
        self.m.leave_view(view);
        let value = value?;
        Ok(Const { name, lparams: ci.lparams.clone(), ty, kind: Kind::Thm { value: value.into(), all: Block::Alone }, unsafe_: false })
    }

    /// `SizeOfSpecNested.main`: the proof of `lhs = rhs`, `sizeOf (C …) = 1 + sizeOf f₁ + …`, for a nested type, whose
    /// `_sizeOf_<i>` of a nested occurrence is not definitionally its `sizeOf`.
    fn size_of_nested_main(&mut self, cx: &NestedCx, lhs: Expr, rhs: Expr) -> R<Expr> {
        if self.m.is_def_eq(lhs, rhs)? {
            return self.mk_eq_refl(rhs);
        }
        let lhs = self.whnf_inst(lhs)?;
        let Some(lhs) = self.m.unfold_definition(lhs)? else { return self.size_of_failed(cx) };
        self.size_of_add_proof(cx, &[], lhs, rhs)
    }

    /// `main.loop` and `mkMinorProof`: `lhs = rhs` for sums `a₁ + b₁` and `a₂ + b₂`, summand by summand, the hypotheses
    /// `ys` (a minor premise's fields and induction hypotheses) at hand.
    fn size_of_add_proof(&mut self, cx: &NestedCx, ys: &[Expr], lhs: Expr, rhs: Expr) -> R<Expr> {
        if self.m.is_def_eq(lhs, rhs)? {
            return self.mk_eq_refl(rhs);
        }
        let l = self.whnf_inst(lhs)?;
        let r = self.whnf_inst(rhs)?;
        let (Some((a1, b1)), Some((a2, b2))) = (self.nat_add_parts(l), self.nat_add_parts(r)) else {
            return self.size_of_unexpected(cx, crate::md![
                "expected 'Nat.add' application, lhs is ", MsgData::indent_expr(lhs),
                "\nrhs is", MsgData::indent_expr(rhs),
            ]);
        };
        let p1 = self.size_of_add_proof(cx, ys, a1, a2)?;
        let p2 = self.size_of_step(cx, ys, b1, b2)?;
        let add = self.mk_const_app("Nat.add", &[], &[]);
        let h = self.mk_congr_arg(add, p1)?;
        self.mk_congr(h, p2)
    }

    fn whnf_inst(&mut self, e: Expr) -> R<Expr> {
        self.m.with_transparency(crate::meta::Transparency::Instances, |m| m.whnf(e))
    }

    /// `forallBoundedTelescope`'s locals: up to `n` binders of `t`, whnf-ing as needed.
    pub(super) fn forall_bounded_locals(&mut self, mut t: Expr, n: usize) -> R<Vec<Expr>> {
        let mut xs = Vec::new();
        while xs.len() < n {
            let tw = self.m.whnf(t)?;
            let E::Pi(x, bi, d, b) = self.m.st_ref().get(tw) else { break };
            let h = self.m.push_local(x, d, None, bi, false);
            xs.push(h);
            t = self.m.st().instantiate1(b, h);
        }
        Ok(xs)
    }

    /// `Expr.natAdd?`.
    fn nat_add_parts(&mut self, e: Expr) -> Option<(Expr, Expr)> {
        let (f, args) = self.m.st_ref().app_args(e);
        let add = self.m.n("Nat.add");
        (args.len() == 2 && matches!(self.m.st_ref().get(f), E::Const(n, _) if n == add)).then(|| (args[0], args[1]))
    }

    /// `mkMinorProofStep` (and `main.step`, without hypotheses): a summand `lhs = rhs` by reflexivity, a hypothesis
    /// among `ys`, or the auxiliary lemma of the `_sizeOf_<i>` its recursor application is.
    fn size_of_step(&mut self, cx: &NestedCx, ys: &[Expr], lhs: Expr, rhs: Expr) -> R<Expr> {
        if self.m.is_def_eq(lhs, rhs)? {
            return self.mk_eq_refl(rhs);
        }
        let lhs = self.rec_to_size_of(cx, lhs)?;
        let target = self.mk_eq(lhs, rhs)?;
        for &y in ys {
            let yt = self.m.infer(y)?;
            if self.m.is_def_eq(yt, target)? {
                return Ok(y);
            }
        }
        self.size_of_aux_lemma(cx, lhs)
    }

    fn size_of_failed<T>(&self, cx: &NestedCx) -> R<T> {
        err(format!("failed to generate sizeOf theorem for {}, (use `set_option genSizeOfSpec false` to disable theorem generation)", self.m.st_ref().names.display(cx.ctor)))
    }

    fn size_of_unexpected<T>(&mut self, cx: &NestedCx, message: MsgData) -> R<T> {
        let prefix = format!("failed to generate sizeOf theorem for {} (use `set_option genSizeOfSpec false` to disable theorem generation), ", self.m.st_ref().names.display(cx.ctor));
        self.throw_msg(crate::md![prefix, message])
    }

    /// `recToSizeOf`: a recursor application as the application of its `_sizeOf_<i>`.
    fn rec_to_size_of(&mut self, cx: &NestedCx, e: Expr) -> R<Expr> {
        let (f, args) = self.m.st_ref().app_args(e);
        let E::Const(rec, us) = self.m.st_ref().get(f) else { return self.size_of_failed(cx) };
        let Some(Kind::Rec { nparams, nmotives, nminors, nindices, .. }) = self.m.find(rec).map(|k| k.kind.clone()) else { return self.size_of_failed(cx) };
        let Some(&size_of) = cx.fns.rec_map.get(&rec) else {
            return self.size_of_unexpected(cx, crate::md!["expected recursor application ", MsgData::indent_expr(e)]);
        };
        let first = (nparams + nmotives + nminors) as usize;
        let ni = nindices as usize;
        if args.len() <= first + ni {
            return self.size_of_failed(cx);
        }
        let us = self.m.st_ref().lv.list_get(us)[1..].to_vec();
        let mut r = self.m.st().cnst(size_of, &us);
        r = self.m.st().apps(r, &cx.params);
        r = self.m.st().apps(r, &cx.insts);
        r = self.m.st().apps(r, &args[first..first + ni]);
        Ok(self.m.st().app(r, args[first + ni]))
    }

    /// `mkSizeOfAuxLemma`: the theorem `F_eq : ∀ …, F … x = sizeOf x` for the `_sizeOf_<i>` application `lhs`, by
    /// induction on `x`, declared on first use, applied to `lhs`'s arguments.
    fn size_of_aux_lemma(&mut self, cx: &NestedCx, lhs: Expr) -> R<Expr> {
        self.with_inc_rec_depth(|me| me.size_of_aux_lemma_at_depth(cx, lhs))
    }

    fn size_of_aux_lemma_at_depth(&mut self, cx: &NestedCx, lhs: Expr) -> R<Expr> {
        let (f, lhs_args) = self.m.st_ref().app_args(lhs);
        let E::Const(fname, us) = self.m.st_ref().get(f) else { return self.size_of_failed(cx) };
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        let mut lparams = Vec::new();
        for &u in &us {
            match self.m.st_ref().lv.get(u) {
                crate::level::LNode::Param(n) => lparams.push(n),
                _ => return self.size_of_failed(cx),
            }
        }
        let thm = self.m.st().names.append_after(fname, "_eq");
        if self.m.find(thm).is_none() {
            let saved = self.m.lctx();
            let r = self.size_of_aux_lemma_decl(cx, thm, lparams, lhs);
            self.m.set_lctx(saved);
            r?;
        }
        let c = self.m.st().cnst(thm, &us);
        Ok(self.m.st().apps(c, &lhs_args))
    }

    fn size_of_aux_lemma_decl(&mut self, cx: &NestedCx, thm: Name, lparams: Vec<Name>, lhs: Expr) -> R<()> {
        let (f, lhs_args) = self.m.st_ref().app_args(lhs);
        let x = *lhs_args.last().expect("a _sizeOf application");
        let xt = self.m.infer(x)?;
        let xt = self.m.whnf(xt)?;
        let (h, targs) = self.m.st_ref().app_args(xt);
        let E::Const(ind, _) = self.m.st_ref().get(h) else { return self.size_of_failed(cx) };
        let Some(Kind::Induct { nparams, .. }) = self.m.find(ind).map(|k| k.kind.clone()) else { return self.size_of_failed(cx) };
        let np = nparams as usize;
        let head = self.m.st().apps(h, &targs[..np]);
        let ht = self.m.infer(head)?;
        let (indices, _) = self.m.forall_telescope_reducing(ht)?;
        let major_ty = self.m.st().apps(head, &indices);
        let xn = self.m.n("x");
        let major = self.m.push_local(xn, major_ty, None, BI::Default, false);
        let mut params: Vec<Expr> = lhs_args[..lhs_args.len() - 1 - indices.len()].to_vec();
        params.extend(&indices);
        params.push(major);
        let lhs_new = self.m.st().apps(f, &params);
        let rhs_new = self.mk_app_m("SizeOf.sizeOf", &[major])?;
        let eq = self.mk_eq(lhs_new, rhs_new)?;
        let ty = self.m.mk_forall(&params, eq)?;
        let proof = self.size_of_aux_lemma_proof(cx, ind, lhs_new)?;
        let value = self.m.mk_lambda(&params, proof)?;
        // `addDecl` shows a theorem as an axiom whatever the context it is added in, and none with a private name.
        let exported = if self.module_file { Exported::Axiom } else { Exported::AsIs };
        self.add_derived(Const { name: thm, lparams, ty, kind: Kind::Thm { value: value.into(), all: Block::Alone }, unsafe_: false }, exported, &[])
    }

    /// `mkSizeOfAuxLemmaProof`: `lhs = sizeOf x` for the `_sizeOf_<i>` application `lhs` of `x : ind …`, by `ind`'s
    /// recursor, each minor premise by the constructor's spec theorem.
    fn size_of_aux_lemma_proof(&mut self, cx: &NestedCx, ind: Name, lhs: Expr) -> R<Expr> {
        let Some(Kind::Induct { nparams, nindices, .. }) = self.m.find(ind).map(|k| k.kind.clone()) else { return self.size_of_failed(cx) };
        let (f, lhs_args) = self.m.st_ref().app_args(lhs);
        let ni = nindices as usize;
        let base: Vec<Expr> = lhs_args[..lhs_args.len() - ni - 1].to_vec();
        let indices_major: Vec<Expr> = lhs_args[lhs_args.len() - ni - 1..].to_vec();
        let E::Const(_, size_of_us) = self.m.st_ref().get(f) else { return self.size_of_failed(cx) };
        let size_of_us = self.m.st_ref().lv.list_get(size_of_us).to_vec();
        let major = *lhs_args.last().expect("a _sizeOf application");
        let mt = self.m.infer(major)?;
        let mt = self.m.whnf(mt)?;
        let (mh, margs) = self.m.st_ref().app_args(mt);
        let E::Const(_, us) = self.m.st_ref().get(mh) else { return self.size_of_failed(cx) };
        let rec = self.m.st().names.str(ind, "rec");
        let Some(Kind::Rec { nmotives, nminors, .. }) = self.m.find(rec).map(|k| k.kind.clone()) else { return self.size_of_failed(cx) };
        let mut rus = vec![crate::level::LevelStore::ZERO];
        rus.extend(self.m.st_ref().lv.list_get(us).iter().copied());
        let rc = self.m.st().cnst(rec, &rus);
        let mut r = self.m.st().apps(rc, &margs[..nparams as usize]);
        let saved = self.m.lctx();
        let rt = self.m.infer(r)?;
        let motive_fvars = self.forall_bounded_locals(rt, nmotives as usize)?;
        for &mv in &motive_fvars {
            let mvt = self.m.infer(mv)?;
            let s = self.m.lctx();
            let (ys, _) = self.m.forall_telescope_reducing(mvt)?;
            let motive = (|| {
                let l = self.size_of_candidate(cx, &size_of_us, &base, &ys)?;
                let rr = self.mk_app_m("SizeOf.sizeOf", &[*ys.last().expect("a major premise")])?;
                let eq = self.mk_eq(l, rr)?;
                self.m.mk_lambda(&ys, eq)
            })();
            self.m.set_lctx(s);
            r = self.m.st().app(r, motive?);
        }
        let rt = self.m.infer(r)?;
        let minor_fvars = self.forall_bounded_locals(rt, nminors as usize)?;
        for &mv in &minor_fvars {
            let mvt = self.m.infer(mv)?;
            let s = self.m.lctx();
            let minor = (|| {
                let (ys, target) = self.m.forall_telescope_reducing(mvt)?;
                let target = self.m.whnf(target)?;
                let Some((l, rr)) = self.eq_type_sides(target) else { return self.size_of_failed(cx) };
                if self.m.is_def_eq(l, rr)? {
                    let p = self.mk_eq_refl(rr)?;
                    return self.m.mk_lambda(&ys, p);
                }
                let Some(l) = self.m.unfold_definition(l)? else { return self.size_of_failed(cx) };
                let ctor_app = match self.m.st_ref().get(rr) {
                    E::App(_, a) => a,
                    _ => return self.size_of_failed(cx),
                };
                let spec = self.size_of_spec_instance(ctor_app)?;
                let st = self.m.infer(spec)?;
                let st = self.m.whnf(st)?;
                let Some((_, expanded)) = self.eq_type_sides(st) else { return self.size_of_failed(cx) };
                let p = self.size_of_add_proof(cx, &ys, l, expanded)?;
                let q = self.mk_eq_symm(spec)?;
                let pq = self.mk_eq_trans(p, q)?;
                self.m.mk_lambda(&ys, pq)
            })();
            self.m.set_lctx(s);
            r = self.m.st().app(r, minor?);
        }
        self.m.set_lctx(saved);
        Ok(self.m.st().apps(r, &indices_major))
    }

    /// `mkSizeOfAuxLemmaProof.mkSizeOf`: the first of the block's `_sizeOf_<i>` that type-checks applied to `base` and
    /// `ys` (indices and major premise).
    fn size_of_candidate(&mut self, cx: &NestedCx, us: &[Level], base: &[Expr], ys: &[Expr]) -> R<Expr> {
        for &f in &cx.fns.fns {
            let c = self.m.st().cnst(f, us);
            let c = self.m.st().apps(c, base);
            let c = self.m.st().apps(c, ys);
            if self.m.is_type_correct(c) {
                return Ok(c);
            }
        }
        self.size_of_failed(cx)
    }

    /// The sides of an `Eq` application.
    fn eq_type_sides(&mut self, t: Expr) -> Option<(Expr, Expr)> {
        let (f, args) = self.m.st_ref().app_args(t);
        let eq = self.m.k().eq;
        (args.len() == 3 && self.m.st_ref().const_name(f) == Some(eq)).then(|| (args[1], args[2]))
    }

    /// `mkSizeOfSpecLemmaInstance`: the constructor application `ctor_app`'s spec theorem, its instances synthesized.
    fn size_of_spec_instance(&mut self, ctor_app: Expr) -> R<Expr> {
        let (f, args) = self.m.st_ref().app_args(ctor_app);
        let E::Const(c, _) = self.m.st_ref().get(f) else { return err("failed to apply 'sizeOf' spec, constructor expected") };
        let Some(Kind::Ctor { nparams, nfields, .. }) = self.m.find(c).map(|k| k.kind.clone()) else { return err("failed to apply 'sizeOf' spec, constructor expected") };
        let lemma = self.m.st().names.str_scoped(c, "sizeOf_spec");
        let Some(lt) = self.m.find(lemma).map(|k| k.ty) else { return err("unknown sizeOf spec theorem") };
        let s = self.m.lctx();
        let (xs, _) = self.m.forall_telescope_reducing(lt)?;
        self.m.set_lctx(s);
        let (np, nf) = (nparams as usize, nfields as usize);
        let mut mask: Vec<Option<Expr>> = args[..np].iter().map(|&a| Some(a)).collect();
        mask.extend(std::iter::repeat_n(None, xs.len() - np - nf));
        mask.extend(args[np..].iter().map(|&a| Some(a)));
        self.app_opt_m_of(lemma, &mask)
    }
}
