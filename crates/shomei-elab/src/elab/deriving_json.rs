//! Lean's deriving handler of `ToJson` (`Lean.Elab.Deriving.FromToJson`).
use super::Elab;
use super::deriving::{DerivCtx, Header, Induct};
use super::stx_tmpl::Bind::{Many, One};
use crate::core::Core;
use crate::expr::E;
use crate::meta::{Ex, R, err};
use crate::name::Name;
use crate::syntax::Syntax;

const CLASS: &str = "Lean.ToJson";

impl<C: Core> Elab<C> {
    /// `mkToJsonInstance`: `def instToJsonT.toJson … : Json` for each type of the block, in a `mutual` block, and the
    /// instance.
    pub(super) fn derive_to_json(&mut self, t: Name) -> R<bool> {
        let ctx = self.deriving_context(CLASS, "toJson", t, true)?;
        let mut defs = Vec::new();
        for (ind, &aux) in ctx.types.clone().iter().zip(&ctx.aux.clone()) {
            let h = self.header(CLASS, 1, ind)?;
            let body = match self.m.info().structures.contains_key(&ind.name) {
                true => self.to_json_struct(ind, &h)?,
                false => self.to_json_induct(&ctx, ind, &h)?,
            };
            let body = if ctx.partial { self.local_instance_lets(&ctx, CLASS, &h.args, body)? } else { body };
            let json = self.ds_q("Json", &["Lean.Json"]);
            defs.push(self.ds_def(false, ctx.partial, aux, h.binders, json, body, None));
        }
        let block = self.ds_mutual(defs);
        let ind = self.induct(t)?;
        let aux = ctx.aux_of(Some(t)).expect("the type in its block");
        let cmd = self.instance_cmd(CLASS, &ind, ctx.inst, aux, true)?;
        self.ds_command(block);
        self.ds_command(cmd);
        Ok(true)
    }

    fn ds_list(&mut self, xs: Vec<Syntax>) -> Syntax {
        let xs = super::deriving_stx::sep(xs, ",");
        self.stx(r#"(term[_] "[" (null $xs*) "]")"#, &[("xs", Many(xs))])
    }

    fn ds_pair(&mut self, a: Syntax, b: Syntax) -> Syntax {
        self.stx(
            r#"(Lean.Parser.Term.tuple (Lean.Parser.Term.hygienicLParen "(" (hygieneInfo `[anonymous])) (null $a "," (null $b)) ")")"#,
            &[("a", One(a)), ("b", One(b))],
        )
    }

    fn ds_mk_obj(&mut self, arg: Syntax) -> Syntax {
        let f = self.ds_q("mkObj", &["Lean.Json.mkObj"]);
        self.ds_app(f, vec![arg])
    }

    /// `mkToJsonBodyForStruct`.
    fn to_json_struct(&mut self, ind: &Induct, h: &Header) -> R<Syntax> {
        let fields = self.flat_fields(ind.name);
        let mut parts = Vec::new();
        for f in fields {
            // `mkJsonField`: the field's name without the `?`s it ends with.
            let names = &self.m.st_ref().names;
            let Some(s) = (names.prefix(f) == Name::ANON).then(|| names.last_str(f)).flatten().map(str::to_string) else {
                return err(format!("invalid json field name {}", names.display(f)));
            };
            let bare = s.trim_end_matches('?');
            let key = self.ds_str(bare);
            let target = h.targets[0].clone();
            let field = Syntax::ident(f);
            parts.push(if bare != s {
                let value = self.stx(r#"(Lean.Parser.Term.proj $x "." $f)"#, &[("x", One(target)), ("f", One(field))]);
                let opt = self.ds_q("opt", &["Lean.Json.opt"]);
                self.ds_app(opt, vec![key, value])
            } else {
                let target = self.ds_paren(target);
                let value = self.stx(r#"(Lean.Parser.Term.proj $x "." $f)"#, &[("x", One(target)), ("f", One(field))]);
                let to_json = self.ds_q("toJson", &["Lean.ToJson.toJson"]);
                let value = self.ds_app(to_json, vec![value]);
                let pair = self.ds_pair(key, value);
                self.ds_list(vec![pair])
            });
        }
        let list = self.ds_list(parts);
        let flatten = self.ds_q("List.flatten", &["List.flatten"]);
        let flat = self.ds_app(flatten, vec![list]);
        let f = self.ds_q("mkObj", &["Lean.Json.mkObj"]);
        Ok(self.ds_binop("term_<|_", "<|", f, flat))
    }

    /// `mkToJsonBodyForInduct`.
    fn to_json_induct(&mut self, ctx: &DerivCtx, ind: &Induct, h: &Header) -> R<Syntax> {
        let mut alts = Vec::new();
        for &ctor in &ind.ctors {
            let c = self.m.find(ctor).cloned().ok_or_else(|| Ex::error("unknown constructor"))?;
            let names = &self.m.st_ref().names;
            let Some(ctor_str) = names.last_str(names.erase_macro_scopes(ctor)).map(str::to_string) else { return err("a constructor's name is no string") };
            let lctx = self.m.lctx();
            let (xs, _) = self.m.forall_telescope_reducing(c.ty)?;
            let mut pats: Vec<Syntax> = (0..ind.nindices).map(|_| self.ds_hole()).collect();
            let mut args: Vec<Syntax> = (0..ind.nparams).map(|_| self.ds_hole()).collect();
            let (mut values, mut user_names) = (Vec::new(), Vec::new());
            for &x in &xs[ind.nparams..] {
                let E::FVar(i) = self.m.st_ref().get(x) else { unreachable!("a telescope's local") };
                let (user, ty) = { let d = self.m.fdecl(i); (d.name, d.ty) };
                let names = &self.m.st_ref().names;
                if !names.has_macro_scopes(user) {
                    user_names.push(names.last_str(user).map(str::to_string));
                }
                let a = self.ds_fresh("a");
                args.push(a.clone());
                // The first function of the block, whichever type of it this is (as Lean's handler has it).
                let ty = self.m.instantiate_mvars(ty);
                values.push(if self.m.st_ref().head_const(ty) == Some(ind.name) {
                    self.ds_app(Syntax::ident(ctx.aux[0]), vec![a])
                } else {
                    let to_json = self.ds_q("toJson", &["Lean.ToJson.toJson"]);
                    self.ds_app(to_json, vec![a])
                });
            }
            self.m.set_lctx(lctx);
            pats.push(self.ds_explicit_app(Syntax::ident(ctor), args));
            let key = self.ds_str(&ctor_str);
            let named = user_names.len() == values.len();
            let rhs = if values.is_empty() {
                let to_json = self.ds_q("toJson", &["Lean.ToJson.toJson"]);
                self.ds_app(to_json, vec![key])
            } else {
                let value = if named {
                    let mut pairs = Vec::new();
                    for (user, value) in user_names.into_iter().zip(values) {
                        let Some(user) = user else { return err("a field's name is no string") };
                        let key = self.ds_str(&user);
                        pairs.push(self.ds_pair(key, value));
                    }
                    let list = self.ds_list(pairs);
                    self.ds_mk_obj(list)
                } else if values.len() == 1 {
                    values.remove(0)
                } else {
                    let arr = self.ds_q("Json.arr", &["Lean.Json.arr"]);
                    let xs = super::deriving_stx::sep(values, ",");
                    let array = self.stx(r##"(term#[_,] "#[" (null $xs*) "]")"##, &[("xs", Many(xs))]);
                    self.ds_app(arr, vec![array])
                };
                let pair = self.ds_pair(key, value);
                let list = self.ds_list(vec![pair]);
                self.ds_mk_obj(list)
            };
            alts.push((pats, rhs));
        }
        let mut discrs: Vec<Syntax> = h.args[ind.nparams..].to_vec();
        discrs.push(h.targets[0].clone());
        Ok(self.ds_match(discrs, alts))
    }
}
