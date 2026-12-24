//! The records of the elaboration data: what declarations add to the environment's extensions (simp sets,
//! instances, reducibility, structures, matchers, …), as the native elaborator makes them and as stock's metadata
//! (`TermElab.lean meta`) and a module's `M.jsonl` write them. A record's JSON form is an object whose first key
//! names its kind; names are arrays of components, discrimination keys strings (`const:Nat:0`, `*`).
use crate::json::J;
use crate::name::{Name, Names, Part};
use serde_json::{json, Map, Value};

/// Where a record's entry applies: everywhere, or in a namespace's scope (`scoped`).
pub type Scope = Option<Name>;

/// Lean's instance priorities are naturals, including priorities computed by metaprograms.
/// A single word stays inline. Longer values use most-significant word first so that
/// (length, words) orders entries identically in a live scope and in a mapped image.
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum InstancePriority {
    Small(u32),
    Wide(Box<[u32]>),
}

impl From<u32> for InstancePriority {
    fn from(n: u32) -> Self {
        Self::Small(n)
    }
}

impl From<num_bigint::BigUint> for InstancePriority {
    fn from(n: num_bigint::BigUint) -> Self {
        if let Some(word) = num_traits::ToPrimitive::to_u32(&n) {
            return Self::Small(word);
        }
        let mut words = n.to_u32_digits();
        words.reverse();
        Self::Wide(words.into_boxed_slice())
    }
}

impl InstancePriority {
    pub fn words(&self) -> &[u32] {
        match self {
            Self::Small(n) => std::slice::from_ref(n),
            Self::Wide(words) => words,
        }
    }

    pub fn nat(&self) -> num_bigint::BigUint {
        match self {
            Self::Small(n) => (*n).into(),
            Self::Wide(words) => num_bigint::BigUint::new(words.iter().rev().copied().collect()),
        }
    }

    fn from_json(n: &J) -> R<Self> {
        match n {
            J::Nat(v) if *v <= u32::MAX as u64 => Ok(Self::Small(*v as u32)),
            J::Nat(v) => Ok(num_bigint::BigUint::from(*v).into()),
            J::Num(s) => s.parse::<num_bigint::BigUint>().map(Self::from).map_err(|e| e.to_string()),
            J::Str(s) => s.parse::<num_bigint::BigUint>().map(Self::from).map_err(|e| e.to_string()),
            _ => Err(format!("invalid instance priority {n}")),
        }
    }

    fn to_json(&self) -> Value {
        match self.words() {
            &[n] => json!(n),
            &[hi, lo] => json!((u64::from(hi) << 32) | u64::from(lo)),
            // A serde_json number beyond u64 would round through f64 in branch snapshots.
            _ => Value::String(self.nat().to_string()),
        }
    }
}

/// The environment layer a record was taken in: the module's (`MODULE_LAYER`), or a Lean environment that native work
/// Lean code entered made (a callback's, a command Lean code elaborates natively). Such a layer is bound to the
/// constants epoch the Lean environment takes when the native work returns, and its records go when Lean code drops
/// that environment, as its constants do.
pub type RecordLayer = u32;
pub const MODULE_LAYER: RecordLayer = 0;

/// The layers hidden by the current environment. Saved native states share the mask.
#[derive(Clone, Default)]
pub(crate) struct RecordLayerMask(Option<std::sync::Arc<rustc_hash::FxHashSet<RecordLayer>>>);

impl RecordLayerMask {
    pub(crate) fn sees(&self, layer: RecordLayer) -> bool {
        self.0.as_ref().is_none_or(|layers| !layers.contains(&layer))
    }

    pub(crate) fn is_empty(&self) -> bool { self.0.is_none() }

    pub(crate) fn set(&mut self, layer: RecordLayer, visible: bool) {
        if visible {
            if let Some(hidden) = &mut self.0 {
                std::sync::Arc::make_mut(hidden).remove(&layer);
                if hidden.is_empty() { self.0 = None; }
            }
        } else {
            std::sync::Arc::make_mut(self.0.get_or_insert_default()).insert(layer);
        }
    }
}

/// The kinds whose record is a declaration's name alone.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tag {
    Protected,
    Defeq,
    BackwardDefeq,
    Namespace,
    AuxRecursor,
    Meta,
    Noncomputable,
    CtorElim,
    ElabAsElim,
    Recursive,
    WfRec,
    MatchPattern,
    MatcherLike,
    PartialFixpoint,
    CoeDecl,
    ElabWithoutExpectedType,
    CompletionBlackList,
}

const TAGS: [(Tag, &str); 17] = [
    (Tag::Protected, "protected"), (Tag::Defeq, "defeq"), (Tag::BackwardDefeq, "backwardDefeq"),
    (Tag::Namespace, "namespace"), (Tag::AuxRecursor, "auxRecursor"), (Tag::Meta, "meta"),
    (Tag::Noncomputable, "noncomputable"), (Tag::CtorElim, "ctorElim"), (Tag::ElabAsElim, "elabAsElim"),
    (Tag::Recursive, "recursive"), (Tag::WfRec, "wfRec"), (Tag::MatchPattern, "matchPattern"), (Tag::MatcherLike, "matcherLike"),
    (Tag::PartialFixpoint, "partialFixpoint"), (Tag::CoeDecl, "coeDecl"),
    (Tag::ElabWithoutExpectedType, "elabWithoutExpectedType"), (Tag::CompletionBlackList, "completionBlackList"),
];

impl Tag {
    pub fn key(self) -> &'static str {
        TAGS.iter().find(|(t, _)| *t == self).expect("a tag kind").1
    }
}

/// A matcher alternative (`Match.AltParamInfo`).
#[derive(Clone, Debug, PartialEq)]
pub struct AltInfo {
    pub has_unit_thunk: bool,
    pub num_fields: u32,
    pub num_overlaps: u32,
}

/// A structure field (`StructureFieldInfo`, with the defaults the structure command made).
#[derive(Clone, Debug, PartialEq)]
pub struct Field {
    pub auto_param: Option<Name>,
    pub binder_info: String,
    pub default: Option<Name>,
    pub inherited_default: Option<Name>,
    pub name: Name,
    pub proj_fn: Name,
    pub subobject: Option<Name>,
}

/// A structure parent (`StructureParentInfo`).
#[derive(Clone, Debug, PartialEq)]
pub struct Parent {
    pub proj_fn: Name,
    pub struct_name: Name,
    pub subobject: bool,
}

/// A `noConfusion` declaration: of a constructor (its fields) or of the type (the indices of the two sides).
#[derive(Clone, Debug, PartialEq)]
pub enum NoConfusionShape {
    Fields(u32),
    Sides { lhs: u32, rhs: u32 },
}

#[derive(Clone, Debug, PartialEq)]
pub enum Record {
    Tag(Tag, Name),
    Reducibility { name: Name, status: String, scope: Scope },
    SimpThm { set: Name, thm: Option<Name>, proof: Option<Name>, level_params: Vec<Name>, inv: bool, keys: Vec<String>, priority: u32, post: bool, perm: bool, rfl: bool, scope: Scope },
    SimpUnfold { set: Name, unfold: Name, scope: Scope },
    SimpUnfoldThms { set: Name, unfold: Name, thms: Vec<Name>, scope: Scope },
    Simproc { name: Name, set: Name, builtin: Option<bool>, post: bool, keys: Vec<String>, scope: Scope },
    /// An entry of an extension that a library declares for a tactic of its own (`set`: `gcongrExt`, `symmExt`, ...),
    /// about the declaration `name`: the names and numbers the entry records, in an order its reader knows.
    LibEntry { name: Name, set: Name, names: Vec<Name>, nums: Vec<u32>, keys: Vec<String>, scope: Scope },
    Instance { name: Name, class: Option<Name>, priority: InstancePriority, synth_order: Vec<u32>, scope: Scope, keys: Vec<String> },
    DefaultInstance { name: Name, class: Name, priority: u32 },
    Class { name: Name, out_params: Vec<u32>, out_level_params: Vec<u32> },
    Structure { name: Name, field_names: Vec<Name>, fields: Vec<Field>, parents: Vec<Parent>, resolution_order: Vec<Name> },
    AuxParentProjection { name: Name, nparams: u32, from_class: bool },
    Projection { name: Name, ctor: Name, nparams: u32, i: u32, from_class: bool },
    NoConfusion { name: Name, arity: u32, shape: NoConfusionShape },
    SparseCasesOn { name: Name, ind_name: Name, major_pos: u32, arity: u32, ctors: Vec<Name> },
    Matcher { name: Name, num_params: u32, num_discrs: u32, alt_num_params: Vec<u32>, alt_infos: Vec<AltInfo>, u_elim_pos: Option<u32>, discr_infos: Vec<Option<Name>>, overlaps: Vec<(u32, Vec<u32>)> },
    CongrKinds { name: Name, kinds: Vec<String> },
    Congr { name: Name, fun: Name, hyps: Vec<u32>, priority: u32, scope: Scope },
    FunIndInfo { name: Name, fun_name: Name, level_mask: Vec<bool>, params: Vec<String> },
    StructuralRec { name: Name, rec_arg_pos: u32 },
    /// A declaration's source ranges (`addDeclarationRanges`): the declaration's and its name's, each as line, column
    /// and UTF-16 column of its start and its end.
    DeclRanges { name: Name, range: [u32; 6], selection: [u32; 6] },
    Ext { name: Name, priority: u32, keys: Vec<String>, scope: Scope },
    Refl { name: Name, keys: Vec<String>, scope: Scope },
    PartialFixpointMonotone { name: Name, keys: Vec<String>, scope: Scope },
    NoIndex { name: Name, inv: bool, keys: Vec<Vec<String>> },
    Coe { name: Name, ty: String, num_args: u32, coercee: u32, scope: Scope },
    CustomEliminator { name: Name, induction: bool, type_names: Vec<Name>, scope: Scope },
    UnificationHint { name: Name, scope: Scope, keys: Vec<String> },
    Macro { name: Name, decl: Name, scope: Scope },
    TermElab { name: Name, decl: Name, scope: Scope },
    Alias { name: Name, target: Name },
    /// An additional import dependency of the module (Lean's `extraModUses`): the module, whether it must be imported
    /// publicly and whether as `meta`.
    ExtraModUse { module: Name, exported: bool, meta: bool },
    /// An attribute `kind` the module gave declaration `name` of another module (Lean's `indirectModUseExt`): a use of
    /// `name` also depends on the module.
    IndirectModUse { name: Name, kind: String },
    DeprecatedArg { name: Name, old_arg: Name, new_arg: Option<Name> },
    GrindSymbolPrio { name: Name, prio: u32, scope: Scope },
    GrindEmatch { set: Name, thm: Name, proof: Name, kind: String, min_indexable: bool, num_params: u32, patterns: Vec<Value>, symbols: Vec<Value>, level_params: Vec<Name>, cnstrs: Vec<Value>, scope: Scope },
    GrindExt { set: Name, ext: Name, scope: Scope },
    GrindCases { set: Name, cases: Name, eager: bool, scope: Scope },
    GrindInj { set: Name, inj: Name, proof: Name, symbols: Vec<Value>, level_params: Vec<Name>, scope: Scope },
    GrindFunCC { set: Name, fun_cc: Name, scope: Scope },
}

/// A name as the JSON array of its components.
pub fn name_json(names: &Names, n: Name) -> Value {
    let mut parts = Vec::new();
    let mut cur = n;
    while cur != Name::ANON {
        parts.push(match names.part(cur) {
            Part::Str(s) => Value::String(names.sym_str(s).to_string()),
            Part::Num(k) => json!(k),
        });
        cur = names.prefix(cur);
    }
    parts.reverse();
    Value::Array(parts)
}

fn opt_name_json(names: &Names, n: Option<Name>) -> Value {
    n.map_or(Value::Null, |n| name_json(names, n))
}

fn names_json(names: &Names, ns: &[Name]) -> Value {
    Value::Array(ns.iter().map(|&n| name_json(names, n)).collect())
}

/// Reading a record's JSON form: a field that is missing or of another shape is an error naming the record.
struct Reader<'a, 'b> {
    names: &'a mut Names,
    v: &'a J<'b>,
}

type R<T> = Result<T, String>;

impl<'a, 'b> Reader<'a, 'b> {
    fn field(&self, k: &str) -> R<&'a J<'b>> {
        self.v.get(k).ok_or_else(|| format!("record without `{k}`: {}", self.v))
    }
    fn name_of(&mut self, v: &J) -> R<Name> {
        let mut n = Name::ANON;
        for c in v.as_array().ok_or_else(|| format!("a name {v}"))? {
            n = match c {
                J::Str(s) => self.names.str(n, s),
                c => self.names.num(n, c.as_u64().ok_or_else(|| format!("a name component {c}"))?),
            };
        }
        Ok(n)
    }
    fn name(&mut self, k: &str) -> R<Name> {
        let v = self.field(k)?;
        self.name_of(v)
    }
    fn opt_name(&mut self, k: &str) -> R<Option<Name>> {
        let v = self.field(k)?;
        if v.is_null() { Ok(None) } else { self.name_of(v).map(Some) }
    }
    fn scope(&mut self) -> R<Scope> {
        self.opt_name("scope")
    }
    fn names(&mut self, k: &str) -> R<Vec<Name>> {
        let vs = self.field(k)?.as_array().ok_or_else(|| format!("`{k}` of {}", self.v))?;
        vs.iter().map(|v| self.name_of(v)).collect()
    }
    fn nat(&self, k: &str) -> R<u32> {
        let v = self.field(k)?;
        v.as_u64().map(|x| x as u32).ok_or_else(|| format!("`{k}` of {}", self.v))
    }
    fn opt_nat(&self, k: &str) -> R<Option<u32>> {
        let v = self.field(k)?;
        if v.is_null() { Ok(None) } else { v.as_u64().map(|x| Some(x as u32)).ok_or_else(|| format!("`{k}` of {}", self.v)) }
    }
    fn nats(&self, k: &str) -> R<Vec<u32>> {
        let vs = self.field(k)?.as_array().ok_or_else(|| format!("`{k}` of {}", self.v))?;
        vs.iter().map(|v| v.as_u64().map(|x| x as u32).ok_or_else(|| format!("`{k}` of {}", self.v))).collect()
    }
    fn bool(&self, k: &str) -> R<bool> {
        self.field(k)?.as_bool().ok_or_else(|| format!("`{k}` of {}", self.v))
    }
    fn string(&self, k: &str) -> R<String> {
        self.field(k)?.as_str().map(str::to_string).ok_or_else(|| format!("`{k}` of {}", self.v))
    }
    fn strings_of(&self, v: &J) -> R<Vec<String>> {
        let vs = v.as_array().ok_or_else(|| format!("strings {v}"))?;
        vs.iter().map(|s| s.as_str().map(str::to_string).ok_or_else(|| format!("a string {s}"))).collect()
    }
    fn strings(&self, k: &str) -> R<Vec<String>> {
        let v = self.field(k)?;
        self.strings_of(v)
    }
    fn values(&self, k: &str) -> R<Vec<Value>> {
        let vs = self.field(k)?.as_array().ok_or_else(|| format!("`{k}` of {}", self.v))?;
        Ok(vs.iter().map(J::to_value).collect())
    }
    fn has(&self, k: &str) -> bool {
        self.v.get(k).is_some()
    }
}

impl Record {
    /// The record whose JSON form is the `serde_json` value `v`.
    pub fn from_value(names: &mut Names, v: &Value) -> R<Record> {
        Record::from_json(names, &J::parse(&v.to_string()))
    }

    /// The record whose JSON form is `v`.
    pub fn from_json(names: &mut Names, v: &J) -> R<Record> {
        let kind = v.as_object().and_then(|o| o.first()).map(|(k, _)| *k).ok_or_else(|| format!("a record {v}"))?;
        let mut r = Reader { names, v };
        if let Some(&(tag, k)) = TAGS.iter().find(|(_, k)| *k == kind) {
            return Ok(Record::Tag(tag, r.name(k)?));
        }
        Ok(match kind {
            "reducibility" => Record::Reducibility { name: r.name("reducibility")?, status: r.string("status")?, scope: r.scope()? },
            "simp" => {
                let set = r.name("simp")?;
                if r.has("thm") {
                    Record::SimpThm { set, thm: r.opt_name("thm")?, proof: r.opt_name("proof")?, level_params: r.names("levelParams")?,
                        inv: r.bool("inv")?, keys: r.strings("keys")?, priority: r.nat("priority")?, post: r.bool("post")?,
                        perm: r.bool("perm")?, rfl: r.bool("rfl")?, scope: r.scope()? }
                } else if r.has("unfoldThms") {
                    Record::SimpUnfoldThms { set, unfold: r.name("unfoldThms")?, thms: r.names("thms")?, scope: r.scope()? }
                } else {
                    Record::SimpUnfold { set, unfold: r.name("unfold")?, scope: r.scope()? }
                }
            }
            "simproc" => Record::Simproc { name: r.name("simproc")?, set: r.name("set")?,
                builtin: if r.has("builtin") { Some(r.bool("builtin")?) } else { None }, post: r.bool("post")?, keys: r.strings("keys")?, scope: r.scope()? },
            "entry" => Record::LibEntry { name: r.name("entry")?, set: r.name("set")?, names: r.names("names")?, nums: r.nats("nums")?,
                keys: r.strings("keys")?, scope: r.scope()? },
            "instance" => Record::Instance { name: r.name("instance")?, class: r.opt_name("class")?, priority: InstancePriority::from_json(r.field("priority")?)?,
                synth_order: r.nats("synthOrder")?, scope: r.scope()?, keys: r.strings("keys")? },
            "defaultInstance" => Record::DefaultInstance { name: r.name("defaultInstance")?, class: r.name("class")?, priority: r.nat("priority")? },
            "class" => Record::Class { name: r.name("class")?, out_params: r.nats("outParams")?, out_level_params: r.nats("outLevelParams")? },
            "structure" => {
                let name = r.name("structure")?;
                let field_names = r.names("fieldNames")?;
                let fs = r.field("fields")?.as_array().ok_or("structure fields")?;
                let mut fields = Vec::with_capacity(fs.len());
                for f in fs {
                    let mut fr = Reader { names: r.names, v: f };
                    let inherited_default = if fr.has("inheritedDefault") { fr.opt_name("inheritedDefault")? } else { None };
                    fields.push(Field { auto_param: fr.opt_name("autoParam")?, binder_info: fr.string("binderInfo")?, default: fr.opt_name("default")?,
                        inherited_default, name: fr.name("name")?, proj_fn: fr.name("projFn")?, subobject: fr.opt_name("subobject")? });
                }
                let ps = r.field("parents")?.as_array().ok_or("structure parents")?;
                let mut parents = Vec::with_capacity(ps.len());
                for p in ps {
                    let mut pr = Reader { names: r.names, v: p };
                    parents.push(Parent { proj_fn: pr.name("projFn")?, struct_name: pr.name("structName")?, subobject: pr.bool("subobject")? });
                }
                Record::Structure { name, field_names, fields, parents, resolution_order: r.names("resolutionOrder")? }
            }
            "auxParentProjection" => Record::AuxParentProjection { name: r.name("auxParentProjection")?, nparams: r.nat("nparams")?, from_class: r.bool("fromClass")? },
            "projection" => Record::Projection { name: r.name("projection")?, ctor: r.name("ctor")?, nparams: r.nat("nparams")?, i: r.nat("i")?, from_class: r.bool("fromClass")? },
            "noConfusion" => {
                let (name, arity) = (r.name("noConfusion")?, r.nat("arity")?);
                let shape = if r.has("fields") { NoConfusionShape::Fields(r.nat("fields")?) } else { NoConfusionShape::Sides { lhs: r.nat("lhs")?, rhs: r.nat("rhs")? } };
                Record::NoConfusion { name, arity, shape }
            }
            "sparseCasesOn" => Record::SparseCasesOn { name: r.name("sparseCasesOn")?, ind_name: r.name("indName")?, major_pos: r.nat("majorPos")?, arity: r.nat("arity")?, ctors: r.names("ctors")? },
            "matcher" => {
                let name = r.name("matcher")?;
                let (num_params, num_discrs, alt_num_params) = (r.nat("numParams")?, r.nat("numDiscrs")?, r.nats("altNumParams")?);
                let alts = r.field("altInfos")?.as_array().ok_or("matcher altInfos")?;
                let mut alt_infos = Vec::with_capacity(alts.len());
                for a in alts {
                    let ar = Reader { names: r.names, v: a };
                    alt_infos.push(AltInfo { has_unit_thunk: ar.bool("hasUnitThunk")?, num_fields: ar.nat("numFields")?, num_overlaps: ar.nat("numOverlaps")? });
                }
                let u_elim_pos = r.opt_nat("uElimPos")?;
                let ds = r.field("discrInfos")?.as_array().ok_or("matcher discrInfos")?;
                let mut discr_infos = Vec::with_capacity(ds.len());
                for d in ds {
                    let mut dr = Reader { names: r.names, v: d };
                    discr_infos.push(dr.opt_name("hName")?);
                }
                let os = r.field("overlaps")?.as_array().ok_or("matcher overlaps")?;
                let mut overlaps = Vec::with_capacity(os.len());
                for o in os {
                    let alt = o[0].as_u64().ok_or_else(|| format!("a matcher overlap {o}"))? as u32;
                    let with = o[1].as_array().ok_or_else(|| format!("a matcher overlap {o}"))?
                        .iter().map(|x| x.as_u64().map(|x| x as u32).ok_or_else(|| format!("a matcher overlap {o}"))).collect::<R<Vec<_>>>()?;
                    overlaps.push((alt, with));
                }
                Record::Matcher { name, num_params, num_discrs, alt_num_params, alt_infos, u_elim_pos, discr_infos, overlaps }
            }
            "congrKinds" => Record::CongrKinds { name: r.name("congrKinds")?, kinds: r.strings("kinds")? },
            "congr" => Record::Congr { name: r.name("congr")?, fun: r.name("fun")?, hyps: r.nats("hyps")?, priority: r.nat("priority")?, scope: r.scope()? },
            "funIndInfo" => {
                let mask = r.field("levelMask")?.as_array().ok_or("funIndInfo levelMask")?.iter().map(|b| b.as_bool().ok_or("a levelMask entry")).collect::<Result<Vec<_>, _>>()?;
                Record::FunIndInfo { name: r.name("funIndInfo")?, fun_name: r.name("funName")?, level_mask: mask, params: r.strings("params")? }
            }
            "structuralRec" => Record::StructuralRec { name: r.name("structuralRec")?, rec_arg_pos: r.nat("recArgPos")? },
            "declRanges" => {
                let six = |k: &str, v: Vec<u32>| <[u32; 6]>::try_from(v).map_err(|_| format!("declRanges {k}: six numbers"));
                Record::DeclRanges { name: r.name("declRanges")?, range: six("range", r.nats("range")?)?, selection: six("selection", r.nats("selection")?)? }
            }
            "ext" => Record::Ext { name: r.name("ext")?, priority: r.nat("priority")?, keys: r.strings("keys")?, scope: r.scope()? },
            "refl" => Record::Refl { name: r.name("refl")?, keys: r.strings("keys")?, scope: r.scope()? },
            "partialFixpointMonotone" => Record::PartialFixpointMonotone { name: r.name("partialFixpointMonotone")?, keys: r.strings("keys")?, scope: r.scope()? },
            "noIndex" => {
                let ks = r.field("keys")?.as_array().ok_or("noIndex keys")?;
                let keys = ks.iter().map(|k| r.strings_of(k)).collect::<R<Vec<_>>>()?;
                Record::NoIndex { name: r.name("noIndex")?, inv: r.bool("inv")?, keys }
            }
            "coe" => Record::Coe { name: r.name("coe")?, ty: r.string("type")?, num_args: r.nat("numArgs")?, coercee: r.nat("coercee")?, scope: r.scope()? },
            "customEliminator" => Record::CustomEliminator { name: r.name("customEliminator")?, induction: r.bool("induction")?, type_names: r.names("typeNames")?, scope: r.scope()? },
            "unificationHint" => Record::UnificationHint { name: r.name("unificationHint")?, scope: r.scope()?, keys: r.strings("keys")? },
            "macro" => Record::Macro { name: r.name("macro")?, decl: r.name("decl")?, scope: r.scope()? },
            "termElab" => Record::TermElab { name: r.name("termElab")?, decl: r.name("decl")?, scope: r.scope()? },
            "alias" => Record::Alias { name: r.name("alias")?, target: r.name("target")? },
            "extraModUse" => Record::ExtraModUse { module: r.name("extraModUse")?, exported: r.bool("exported")?, meta: r.bool("meta")? },
            "indirectModUse" => Record::IndirectModUse { name: r.name("indirectModUse")?, kind: r.string("kind")? },
            "deprecatedArg" => Record::DeprecatedArg { name: r.name("deprecatedArg")?, old_arg: r.name("oldArg")?, new_arg: r.opt_name("newArg")? },
            "grindSymbolPrio" => Record::GrindSymbolPrio { name: r.name("grindSymbolPrio")?, prio: r.nat("prio")?, scope: r.scope()? },
            "grind" => {
                let set = r.name("grind")?;
                if r.has("ematch") {
                    Record::GrindEmatch { set, thm: r.name("ematch")?, proof: r.name("proof")?, kind: r.string("kind")?, min_indexable: r.bool("minIndexable")?,
                        num_params: r.nat("numParams")?, patterns: r.values("patterns")?, symbols: r.values("symbols")?, level_params: r.names("levelParams")?,
                        cnstrs: r.values("cnstrs")?, scope: r.scope()? }
                } else if r.has("ext") {
                    Record::GrindExt { set, ext: r.name("ext")?, scope: r.scope()? }
                } else if r.has("cases") {
                    Record::GrindCases { set, cases: r.name("cases")?, eager: r.bool("eager")?, scope: r.scope()? }
                } else if r.has("inj") {
                    Record::GrindInj { set, inj: r.name("inj")?, proof: r.name("proof")?, symbols: r.values("symbols")?, level_params: r.names("levelParams")?, scope: r.scope()? }
                } else if r.has("funCC") {
                    Record::GrindFunCC { set, fun_cc: r.name("funCC")?, scope: r.scope()? }
                } else {
                    return Err(format!("a grind record of an unknown kind: {v}"));
                }
            }
            k => return Err(format!("a record of an unknown kind `{k}`: {v}")),
        })
    }

    /// Whether one of the record's own fields (not a nested part) is the name `n`: a record of `n`'s.
    pub fn mentions(&self, names: &Names, n: Name) -> bool {
        let j = name_json(names, n);
        matches!(self.to_json(names), Value::Object(o) if o.values().any(|v| *v == j))
    }

    /// The record's JSON form, as stock writes it.
    pub fn to_json(&self, names: &Names) -> Value {
        let n = |x: Name| name_json(names, x);
        let on = |x: Option<Name>| opt_name_json(names, x);
        let ns = |xs: &[Name]| names_json(names, xs);
        let mut o = Map::new();
        let mut put = |k: &str, v: Value| { o.insert(k.to_string(), v); };
        match self {
            Record::Tag(t, x) => put(t.key(), n(*x)),
            Record::Reducibility { name, status, scope } => { put("reducibility", n(*name)); put("status", json!(status)); put("scope", on(*scope)); }
            Record::SimpThm { set, thm, proof, level_params, inv, keys, priority, post, perm, rfl, scope } => {
                put("simp", n(*set)); put("thm", on(*thm)); put("proof", on(*proof)); put("levelParams", ns(level_params)); put("inv", json!(inv));
                put("keys", json!(keys)); put("priority", json!(priority)); put("post", json!(post)); put("perm", json!(perm)); put("rfl", json!(rfl)); put("scope", on(*scope));
            }
            Record::SimpUnfold { set, unfold, scope } => { put("simp", n(*set)); put("unfold", n(*unfold)); put("scope", on(*scope)); }
            Record::SimpUnfoldThms { set, unfold, thms, scope } => { put("simp", n(*set)); put("unfoldThms", n(*unfold)); put("thms", ns(thms)); put("scope", on(*scope)); }
            Record::Simproc { name, set, builtin, post, keys, scope } => {
                put("simproc", n(*name)); put("set", n(*set));
                if let Some(b) = builtin { put("builtin", json!(b)); }
                put("post", json!(post)); put("keys", json!(keys)); put("scope", on(*scope));
            }
            Record::LibEntry { name, set, names, nums, keys, scope } => {
                put("entry", n(*name)); put("set", n(*set)); put("names", ns(names)); put("nums", json!(nums));
                put("keys", json!(keys)); put("scope", on(*scope));
            }
            Record::Instance { name, class, priority, synth_order, scope, keys } => {
                put("instance", n(*name)); put("class", on(*class)); put("priority", priority.to_json()); put("synthOrder", json!(synth_order));
                put("scope", on(*scope)); put("keys", json!(keys));
            }
            Record::DefaultInstance { name, class, priority } => { put("defaultInstance", n(*name)); put("class", n(*class)); put("priority", json!(priority)); }
            Record::Class { name, out_params, out_level_params } => { put("class", n(*name)); put("outParams", json!(out_params)); put("outLevelParams", json!(out_level_params)); }
            Record::Structure { name, field_names, fields, parents, resolution_order } => {
                put("structure", n(*name)); put("fieldNames", ns(field_names));
                put("fields", Value::Array(fields.iter().map(|f| json!({ "autoParam": on(f.auto_param), "binderInfo": f.binder_info, "default": on(f.default),
                    "inheritedDefault": on(f.inherited_default), "name": n(f.name), "projFn": n(f.proj_fn), "subobject": on(f.subobject) })).collect()));
                put("parents", Value::Array(parents.iter().map(|p| json!({ "projFn": n(p.proj_fn), "structName": n(p.struct_name), "subobject": p.subobject })).collect()));
                put("resolutionOrder", ns(resolution_order));
            }
            Record::AuxParentProjection { name, nparams, from_class } => {
                put("auxParentProjection", n(*name)); put("nparams", json!(nparams)); put("fromClass", json!(from_class));
            }
            Record::Projection { name, ctor, nparams, i, from_class } => {
                put("projection", n(*name)); put("ctor", n(*ctor)); put("nparams", json!(nparams)); put("i", json!(i)); put("fromClass", json!(from_class));
            }
            Record::NoConfusion { name, arity, shape } => {
                put("noConfusion", n(*name)); put("arity", json!(arity));
                match shape {
                    NoConfusionShape::Fields(f) => put("fields", json!(f)),
                    NoConfusionShape::Sides { lhs, rhs } => { put("lhs", json!(lhs)); put("rhs", json!(rhs)); }
                }
            }
            Record::SparseCasesOn { name, ind_name, major_pos, arity, ctors } => {
                put("sparseCasesOn", n(*name)); put("indName", n(*ind_name)); put("majorPos", json!(major_pos)); put("arity", json!(arity)); put("ctors", ns(ctors));
            }
            Record::Matcher { name, num_params, num_discrs, alt_num_params, alt_infos, u_elim_pos, discr_infos, overlaps } => {
                put("matcher", n(*name)); put("numParams", json!(num_params)); put("numDiscrs", json!(num_discrs)); put("altNumParams", json!(alt_num_params));
                put("altInfos", Value::Array(alt_infos.iter().map(|a| json!({ "hasUnitThunk": a.has_unit_thunk, "numFields": a.num_fields, "numOverlaps": a.num_overlaps })).collect()));
                put("uElimPos", json!(u_elim_pos));
                put("discrInfos", Value::Array(discr_infos.iter().map(|h| json!({ "hName": on(*h) })).collect()));
                put("overlaps", Value::Array(overlaps.iter().map(|(a, w)| json!([a, w])).collect()));
            }
            Record::CongrKinds { name, kinds } => { put("congrKinds", n(*name)); put("kinds", json!(kinds)); }
            Record::Congr { name, fun, hyps, priority, scope } => {
                put("congr", n(*name)); put("fun", n(*fun)); put("hyps", json!(hyps)); put("priority", json!(priority)); put("scope", on(*scope));
            }
            Record::FunIndInfo { name, fun_name, level_mask, params } => {
                put("funIndInfo", n(*name)); put("funName", n(*fun_name)); put("levelMask", json!(level_mask)); put("params", json!(params));
            }
            Record::StructuralRec { name, rec_arg_pos } => { put("structuralRec", n(*name)); put("recArgPos", json!(rec_arg_pos)); }
            Record::DeclRanges { name, range, selection } => { put("declRanges", n(*name)); put("range", json!(range)); put("selection", json!(selection)); }
            Record::Ext { name, priority, keys, scope } => { put("ext", n(*name)); put("priority", json!(priority)); put("keys", json!(keys)); put("scope", on(*scope)); }
            Record::Refl { name, keys, scope } => { put("refl", n(*name)); put("keys", json!(keys)); put("scope", on(*scope)); }
            Record::PartialFixpointMonotone { name, keys, scope } => { put("partialFixpointMonotone", n(*name)); put("keys", json!(keys)); put("scope", on(*scope)); }
            Record::NoIndex { name, inv, keys } => { put("noIndex", n(*name)); put("inv", json!(inv)); put("keys", json!(keys)); }
            Record::Coe { name, ty, num_args, coercee, scope } => {
                put("coe", n(*name)); put("type", json!(ty)); put("numArgs", json!(num_args)); put("coercee", json!(coercee)); put("scope", on(*scope));
            }
            Record::CustomEliminator { name, induction, type_names, scope } => {
                put("customEliminator", n(*name)); put("induction", json!(induction)); put("typeNames", ns(type_names)); put("scope", on(*scope));
            }
            Record::UnificationHint { name, scope, keys } => { put("unificationHint", n(*name)); put("scope", on(*scope)); put("keys", json!(keys)); }
            Record::Macro { name, decl, scope } => { put("macro", n(*name)); put("decl", n(*decl)); put("scope", on(*scope)); }
            Record::TermElab { name, decl, scope } => { put("termElab", n(*name)); put("decl", n(*decl)); put("scope", on(*scope)); }
            Record::Alias { name, target } => { put("alias", n(*name)); put("target", n(*target)); }
            Record::ExtraModUse { module, exported, meta } => { put("extraModUse", n(*module)); put("exported", json!(exported)); put("meta", json!(meta)); }
            Record::IndirectModUse { name, kind } => { put("indirectModUse", n(*name)); put("kind", json!(kind)); }
            Record::DeprecatedArg { name, old_arg, new_arg } => { put("deprecatedArg", n(*name)); put("oldArg", n(*old_arg)); put("newArg", on(*new_arg)); }
            Record::GrindSymbolPrio { name, prio, scope } => { put("grindSymbolPrio", n(*name)); put("prio", json!(prio)); put("scope", on(*scope)); }
            Record::GrindEmatch { set, thm, proof, kind, min_indexable, num_params, patterns, symbols, level_params, cnstrs, scope } => {
                put("grind", n(*set)); put("ematch", n(*thm)); put("proof", n(*proof)); put("kind", json!(kind)); put("minIndexable", json!(min_indexable));
                put("numParams", json!(num_params)); put("patterns", Value::Array(patterns.clone())); put("symbols", Value::Array(symbols.clone()));
                put("levelParams", ns(level_params)); put("cnstrs", Value::Array(cnstrs.clone())); put("scope", on(*scope));
            }
            Record::GrindExt { set, ext, scope } => { put("grind", n(*set)); put("ext", n(*ext)); put("scope", on(*scope)); }
            Record::GrindCases { set, cases, eager, scope } => { put("grind", n(*set)); put("cases", n(*cases)); put("eager", json!(eager)); put("scope", on(*scope)); }
            Record::GrindInj { set, inj, proof, symbols, level_params, scope } => {
                put("grind", n(*set)); put("inj", n(*inj)); put("proof", n(*proof)); put("symbols", Value::Array(symbols.clone()));
                put("levelParams", ns(level_params)); put("scope", on(*scope));
            }
            Record::GrindFunCC { set, fun_cc, scope } => { put("grind", n(*set)); put("funCC", n(*fun_cc)); put("scope", on(*scope)); }
        }
        Value::Object(o)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// One record of every kind and shape in stock's metadata, and every kind the native elaborator makes.
    const SAMPLES: &str = include_str!("record_samples.jsonl");

    #[test]
    fn every_record_reads_and_writes_back_its_json() {
        let mut names = Names::fresh();
        let mut kinds = std::collections::BTreeSet::new();
        for line in SAMPLES.lines().filter(|l| !l.is_empty()) {
            let j = J::parse(line);
            let r = Record::from_json(&mut names, &j).unwrap_or_else(|e| panic!("{e}"));
            let back = r.to_json(&names);
            let original: Value = serde_json::from_str(line).unwrap();
            assert_eq!(back, original, "round trip of {line}");
            assert_eq!(back.to_string(), original.to_string(), "key order of {line}");
            kinds.insert(line.split('"').nth(1).unwrap().to_string());
        }
        assert!(kinds.len() >= 44, "kinds covered: {kinds:?}");
    }
}
