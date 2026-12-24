//! The configurations of tactics (`Lean.Parser.Tactic.optConfig`: `+flag`, `-flag`, `(field := value)`,
//! `(config := { … })`), read from their syntax.
//!
//! Lean elaborates a configuration as a structure instance and evaluates the term by running compiled code
//! (`declare_config_elab`).  Shomei runs no code (D6): it reads the items that are literals (booleans, numerals,
//! constructors by name, lists of these, structure instances of these) and takes every other configuration as
//! unsupported, as it does a field it has no setting for.  A configuration that Lean rejects (a field that is not
//! there, a value of another type) is unsupported here too: the host says what is wrong with it.
use super::Elab;
use super::lean_meta::unsupported;
use super::simp::SimpCfg;
use crate::core::Core;
use crate::meta::R;
use crate::syntax::Syntax as Stx;

/// A value of a configuration field, as far as it is read.
#[derive(Clone, Debug, PartialEq)]
pub(super) enum CfgVal {
    Bool(bool),
    Nat(u64),
    /// A constructor by the last part of its name (`.pos [1]`, `Lean.Meta.TransparencyMode.default`), applied.
    Ctor(String, Vec<CfgVal>),
    List(Vec<CfgVal>),
    Struct(Vec<(String, CfgVal)>),
}

/// The defaults of `norm_cast`'s configuration that are not `simp`'s (`Simp.NormCastConfig`).
fn norm_cast_defaults() -> SimpCfg {
    SimpCfg {
        zeta: false,
        beta: false,
        eta: false,
        iota: false,
        proj: false,
        decide: false,
        arith: false,
        auto_unfold: false,
        ground: false,
        zeta_delta: false,
        zeta_unused: false,
        let_to_have: false,
        ..SimpCfg::default()
    }
}

/// The fields of `DSimp.Config`: what a `dsimp` configuration may set.
const DSIMP_FIELDS: [&str; 16] =
    ["zeta", "beta", "eta", "etaStruct", "iota", "proj", "decide", "autoUnfold", "failIfUnchanged", "unfoldPartialApp", "zetaDelta", "index", "zetaUnused", "zetaHave", "locals", "instances"];

impl<C: Core> Elab<C> {
    /// The settings of the configuration `cfg` (an `optConfig`, or nothing), in the order they take effect: the
    /// field and its value.  `(config := { … })` stands for its fields after a reset (`None` first): the structure
    /// instance is a whole configuration, with the defaults for what it does not name.
    pub(super) fn config_items(&mut self, cfg: &Stx, of: &str) -> R<Vec<Option<(String, CfgVal)>>> {
        let refuse = || unsupported(format!("a configuration of `{of}` that is not a list of literal settings"));
        let items: Vec<Stx> = if cfg.is_missing() || (cfg.kind() == self.k.null && cfg.nargs() == 0) {
            Vec::new()
        } else if cfg.kind() == self.k.opt_config {
            cfg.arg(0).args().to_vec()
        } else {
            return Err(refuse());
        };
        let mut out = Vec::new();
        for item in items {
            // `configItem`: one of the three forms.
            let item = if item.kind() == self.k.pos_config_item || item.kind() == self.k.neg_config_item || item.kind() == self.k.val_config_item { item } else { item.arg(0) };
            let kind = item.kind();
            if kind == self.k.pos_config_item || kind == self.k.neg_config_item {
                let Some(field) = self.config_field(&item.arg(1)) else { return Err(refuse()) };
                out.push(Some((field, CfgVal::Bool(kind == self.k.pos_config_item))));
            } else if kind == self.k.val_config_item {
                // `(` field `:=` value `)`
                let Some(field) = self.config_field(&item.arg(1)) else { return Err(refuse()) };
                let Some(value) = self.config_value(&item.arg(3)) else { return Err(refuse()) };
                if field == "config" {
                    let CfgVal::Struct(fields) = value else { return Err(refuse()) };
                    out.push(None);
                    out.extend(fields.into_iter().map(Some));
                } else {
                    out.push(Some((field, value)));
                }
            } else {
                return Err(refuse());
            }
        }
        Ok(out)
    }

    /// The name of a field: an identifier (a path of fields is written with dots), or the word `config`.
    fn config_field(&self, stx: &Stx) -> Option<String> {
        if let Some(word) = stx.atom_val() {
            return Some(word.to_string());
        }
        let name = stx.ident_name()?;
        let names = &self.m.st_ref().names;
        Some(names.display(names.erase_macro_scopes(name)).to_string())
    }

    /// The value a term of a configuration stands for, when it is a literal.
    pub(super) fn config_value(&self, term: &Stx) -> Option<CfgVal> {
        let k = &self.k;
        let kind = term.kind();
        let names = &self.m.st_ref().names;
        if let Some(name) = term.ident_name() {
            let text = names.display(names.erase_macro_scopes(name)).to_string();
            return Some(match text.as_str() {
                "true" | "Bool.true" => CfgVal::Bool(true),
                "false" | "Bool.false" => CfgVal::Bool(false),
                _ => CfgVal::Ctor(text.rsplit('.').next()?.to_string(), Vec::new()),
            });
        }
        if kind == k.num {
            return super::syntax_cmds::decode_nat_lit(term.arg(0).atom_val()?).map(CfgVal::Nat);
        }
        if kind == k.dot_ident {
            // `.` name
            let name = term.arg(1).ident_name()?;
            return Some(CfgVal::Ctor(names.display(names.erase_macro_scopes(name)).to_string(), Vec::new()));
        }
        if kind == k.paren || kind == k.type_ascription {
            // `(` term `)`, `(` term `:` type `)`
            return self.config_value(&term.arg(1));
        }
        if kind == k.app {
            // function, arguments
            let CfgVal::Ctor(head, none) = self.config_value(&term.arg(0))? else { return None };
            if !none.is_empty() {
                return None;
            }
            let arguments: Option<Vec<CfgVal>> = term.arg(1).args().iter().map(|a| self.config_value(a)).collect();
            return Some(CfgVal::Ctor(head, arguments?));
        }
        if names.display(kind) == "term[_]" {
            // `[` terms separated by commas `]`
            let elements: Option<Vec<CfgVal>> = term.arg(1).args().iter().step_by(2).map(|a| self.config_value(a)).collect();
            return Some(CfgVal::List(elements?));
        }
        if kind == k.struct_inst {
            // `{` (sources `with`)? fields ellipsis? (`:` type)? `}`; only fields are read.
            if term.arg(1).nargs() != 0 || term.arg(3).arg(0).nargs() != 0 {
                return None;
            }
            let mut fields = Vec::new();
            for field in term.arg(2).arg(0).args().iter().step_by(2) {
                // lval (a single name), then binders, a type and `:= value`
                let (lval, rest) = (field.arg(0), field.arg(1));
                if lval.arg(1).nargs() != 0 || rest.arg(0).nargs() != 0 || rest.arg(1).nargs() != 0 || rest.arg(2).kind() != k.struct_inst_field_def {
                    return None;
                }
                let name = self.config_field(&lval.arg(0))?;
                fields.push((name, self.config_value(&rest.arg(2).arg(2))?));
            }
            return Some(CfgVal::Struct(fields));
        }
        None
    }

    /// One setting on a `simp` configuration.  `None`: a field or a value that is not read here.
    pub(super) fn set_simp_field(cfg: &mut SimpCfg, field: &str, value: &CfgVal) -> Option<()> {
        let flag = |value: &CfgVal| match value {
            CfgVal::Bool(b) => Some(*b),
            _ => None,
        };
        let number = |value: &CfgVal| match value {
            CfgVal::Nat(n) => u32::try_from(*n).ok(),
            _ => None,
        };
        match field {
            "maxSteps" => cfg.max_steps = number(value)?,
            "maxDischargeDepth" => cfg.max_discharge_depth = number(value)?,
            "contextual" => cfg.contextual = flag(value)?,
            "memoize" => cfg.memoize = flag(value)?,
            "singlePass" => cfg.single_pass = flag(value)?,
            "zeta" => cfg.zeta = flag(value)?,
            "beta" => cfg.beta = flag(value)?,
            "eta" => cfg.eta = flag(value)?,
            "etaStruct" => {
                cfg.eta_struct = match value {
                    CfgVal::Ctor(mode, arguments) if arguments.is_empty() => match mode.as_str() {
                        "all" => 0,
                        "notClasses" => 1,
                        "none" => 2,
                        _ => return None,
                    },
                    _ => return None,
                }
            }
            "iota" => cfg.iota = flag(value)?,
            "proj" => cfg.proj = flag(value)?,
            "decide" => cfg.decide = flag(value)?,
            "arith" => cfg.arith = flag(value)?,
            "autoUnfold" => cfg.auto_unfold = flag(value)?,
            "dsimp" => cfg.dsimp = flag(value)?,
            "failIfUnchanged" => cfg.fail_if_unchanged = flag(value)?,
            "ground" => cfg.ground = flag(value)?,
            "unfoldPartialApp" => cfg.unfold_partial_app = flag(value)?,
            "zetaDelta" => cfg.zeta_delta = flag(value)?,
            "index" => cfg.index = flag(value)?,
            "implicitDefEqProofs" => cfg.implicit_def_eq_proofs = flag(value)?,
            "zetaUnused" => cfg.zeta_unused = flag(value)?,
            "catchRuntime" => cfg.catch_runtime = flag(value)?,
            "zetaHave" => cfg.zeta_have = flag(value)?,
            "letToHave" => cfg.let_to_have = flag(value)?,
            "congrConsts" => cfg.congr_consts = flag(value)?,
            "bitVecOfNat" => cfg.bit_vec_of_nat = flag(value)?,
            "warnExponents" => cfg.warn_exponents = flag(value)?,
            "locals" => cfg.locals = flag(value)?,
            "instances" => cfg.instances = flag(value)?,
            // `suggestions`, `maxSuggestions` and the user options ask for what is not done here.
            _ => return None,
        }
        Some(())
    }

    /// The configuration of `simp`, `simp_all` or `dsimp` that the syntax `stx` gives (Lean's `elabSimpConfig`).
    pub(in crate::elab) fn native_simp_config(&mut self, stx: &Stx, kind: super::simp_args::SimpKind) -> R<SimpCfg> {
        use super::simp_args::SimpKind;
        let (of, initial) = match kind {
            SimpKind::Simp => ("simp", SimpCfg::default()),
            SimpKind::SimpAll => ("simp_all", SimpCfg { contextual: true, ..SimpCfg::default() }),
            SimpKind::DSimp => ("dsimp", SimpCfg::default()),
        };
        let refuse = || unsupported(format!("a setting of `{of}` that is not read here"));
        let mut cfg = initial.clone();
        for item in self.config_items(stx, of)? {
            match item {
                None => cfg = initial.clone(),
                Some((field, value)) => {
                    if kind == SimpKind::DSimp && !DSIMP_FIELDS.contains(&field.as_str()) {
                        return Err(refuse());
                    }
                    Self::set_simp_field(&mut cfg, &field, &value).ok_or_else(refuse)?;
                }
            }
        }
        Ok(cfg)
    }

    /// The configuration of `norm_cast` and its kin (Lean's `elabNormCastConfig`), as the configuration of the
    /// `simp` its passes run with.
    pub(in crate::elab) fn native_norm_cast_config(&mut self, stx: &Stx) -> R<SimpCfg> {
        let refuse = || unsupported("a setting of `norm_cast` that is not read here");
        let mut cfg = norm_cast_defaults();
        for item in self.config_items(stx, "norm_cast")? {
            match item {
                None => cfg = norm_cast_defaults(),
                Some((field, value)) => Self::set_simp_field(&mut cfg, &field, &value).ok_or_else(refuse)?,
            }
        }
        Ok(cfg)
    }

    /// The settings of a configuration all of whose fields are booleans: each field of `fields` with what the
    /// syntax gives it, else its default.
    pub(in crate::elab) fn native_flags<const N: usize>(&mut self, stx: &Stx, of: &str, fields: [(&str, bool); N]) -> R<[bool; N]> {
        let defaults = fields.map(|(_, default)| default);
        let mut flags = defaults;
        for item in self.config_items(stx, of)? {
            match item {
                None => flags = defaults,
                Some((field, CfgVal::Bool(value))) => match fields.iter().position(|(name, _)| *name == field) {
                    Some(i) => flags[i] = value,
                    None => return Err(unsupported(format!("a setting of `{of}` that is not read here"))),
                },
                Some(_) => return Err(unsupported(format!("a setting of `{of}` that is not read here"))),
            }
        }
        Ok(flags)
    }

    /// The configuration of `rw` and its kin (Lean's `elabRewriteConfig`).
    pub(in crate::elab) fn native_rw_config(&mut self, stx: &Stx) -> R<super::tactic::RewriteConfig> {
        let mut cfg = super::tactic::RewriteConfig::default();
        for item in self.config_items(stx, "rw")? {
            match item {
                Some((field, value)) => Self::rw_setting(&mut cfg, &field, &value)?,
                None => cfg = super::tactic::RewriteConfig::default(),
            }
        }
        Ok(cfg)
    }

    /// One setting of `Rewrite.Config`.
    pub(in crate::elab) fn rw_setting(cfg: &mut super::tactic::RewriteConfig, field: &str, value: &CfgVal) -> R<()> {
        use crate::meta::{Transparency as T, kabstract::Occurrences};
        let refuse = || unsupported("a setting of `rw` that is not read here");
        let indices = |values: &[CfgVal]| -> Option<Vec<u64>> {
            values
                .iter()
                .map(|v| match v {
                    CfgVal::Nat(n) => Some(*n),
                    _ => None,
                })
                .collect()
        };
        match (field, value) {
            ("offsetCnstrs", CfgVal::Bool(b)) => cfg.offset_constraints = *b,
            ("transparency", CfgVal::Ctor(mode, arguments)) if arguments.is_empty() => {
                cfg.transparency = match mode.as_str() {
                    "all" => T::All,
                    "default" => T::Default,
                    "reducible" => T::Reducible,
                    "instances" => T::Instances,
                    _ => return Err(refuse()),
                }
            }
            ("occs", CfgVal::Ctor(which, arguments)) => {
                cfg.occurrences = match (which.as_str(), arguments.as_slice()) {
                    ("all", []) => Occurrences::All,
                    ("pos", [CfgVal::List(list)]) => Occurrences::Pos(indices(list).ok_or_else(refuse)?),
                    ("neg", [CfgVal::List(list)]) => Occurrences::Neg(indices(list).ok_or_else(refuse)?),
                    _ => return Err(refuse()),
                }
            }
            // A list is the occurrences to rewrite (`Coe (List Nat) Occurrences`).
            ("occs", CfgVal::List(list)) => cfg.occurrences = Occurrences::Pos(indices(list).ok_or_else(refuse)?),
            // How the new goals are ordered is the default's, or not read here.
            ("newGoals", CfgVal::Ctor(order, arguments)) if arguments.is_empty() && order == "nonDependentFirst" => {}
            _ => return Err(refuse()),
        }
        Ok(())
    }
}
