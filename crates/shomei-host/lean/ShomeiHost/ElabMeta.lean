/-
The data of an environment that elaboration reads beyond kernel terms, for
Shomei's elaborator (`architecture/environment-import.md` of the
specification): one JSON object per line whose first key names the record
kind, one file per module of the import closure in import order
(`modules.txt` lists their names), `i.jsonl` for the `i`-th, and
`head.jsonl` for what Lean's own initialization registers.

A module's file has, in the order the module adds them, its entries of the
extensions (instances, default instances, classes, reducibility, coercions,
unification hints, custom eliminators, `ext`, `refl` and congruence lemmas,
simp sets and simprocs, the sets of `grind`, declaration ranges), then for
each of its constants what the environment records about it (structure,
projection and matcher data, attribute tags, how it recurses), then its
`export` aliases and the namespaces it registers.

Adapted from leap's `bench/term-elab/TermElab.lean` (Apache-2.0), whose
records leap-elab's loader reads; Shomei's elaborator is a port of it.
-/
import Lean

open Lean Elab Command

namespace ShomeiHost.ElabMeta

def nameToJson (n : Name) : Json :=
  Json.arr (go n []).toArray
where
  go : Name → List Json → List Json
    | .anonymous, acc => acc
    | .str p s, acc => go p (Json.str s :: acc)
    | .num p k, acc => go p ((k : Json) :: acc)

def keyToString : Meta.DiscrTree.Key → String
  | .const n a => s!"const:{n.toStringWithSep "." true}:{a}"
  | .fvar .. => "fvar"
  | .lit (.natVal v) => s!"lit:{v}"
  | .lit (.strVal v) => s!"lit:{v.quote}"
  | .star => "*"
  | .other => "other"
  | .arrow => "arrow"
  | .proj s i n => s!"proj:{s.toStringWithSep "." true}:{i}:{n}"

def optName : Option Name → Json
  | some n => nameToJson n
  | none => Json.null

def scopeOf {α} : ScopedEnvExtension.Entry α → Json × α
  | .global a => (Json.null, a)
  | .scoped ns a => (nameToJson ns, a)

def reducibilityToString : ReducibilityStatus → String
  | .reducible => "reducible"
  | .semireducible => "semireducible"
  | .irreducible => "irreducible"
  | .implicitReducible => "implicitReducible"
  | .instanceReducible => "instanceReducible"

def binderInfoToString : BinderInfo → String
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

def sortedNames (ns : Array Name) : Array Name :=
  ns.qsort Name.lt

/-- Writes one JSON object per line, keys in the given order, the first naming the record kind,
and counts records per kind. -/
structure MetaOut where
  h : IO.FS.Handle
  counts : IO.Ref (Std.HashMap String Nat)

def MetaOut.emit (o : MetaOut) (fields : List (String × Json)) : IO Unit := do
  let kind := fields.head!.1
  let body := ",".intercalate (fields.map fun (k, v) => s!"{(Json.str k).compress}:{v.compress}")
  o.h.putStrLn s!"\{{body}}"
  o.counts.modify (·.alter kind (some <| ·.getD 0 + 1))

/-- The reducibility status `n`'s own module gives it (`getReducibilityStatusCore` without the overrides of
later modules, which `emitModuleEntries` writes where they are made). -/
def declaredReducibilityStatus (env : Environment) (n : Name) : ReducibilityStatus :=
  match env.getModuleIdxFor? n with
  | some i =>
    match (reducibilityCoreExt.getModuleEntries env i).binSearch (n, .semireducible) (fun a b => Name.quickLt a.1 b.1) with
    | some (_, status) => status
    | none => .semireducible
  | none => (reducibilityCoreExt.getState (asyncDecl := n) env).find? n |>.getD .semireducible

def emitConstant (o : MetaOut) (n : Name) : CoreM Unit := do
  let env ← getEnv
  let j := nameToJson n
  let status := declaredReducibilityStatus env n
  if status != .semireducible then
    o.emit [("reducibility", j), ("status", reducibilityToString status), ("scope", Json.null)]
  if let some info := getStructureInfo? env n then
    let fields := info.fieldNames.filterMap fun f => getFieldInfo? env n f |>.map fun fi =>
      Json.mkObj [("name", nameToJson f), ("projFn", nameToJson fi.projFn),
        ("subobject", optName fi.subobject?), ("binderInfo", binderInfoToString fi.binderInfo),
        ("default", optName (getDefaultFnForField? env n f)),
        ("inheritedDefault", optName ((getEffectiveDefaultFnForField? env n f).filter
          (some · != getDefaultFnForField? env n f))),
        ("autoParam", optName (getAutoParamFnForField? env n f))]
    let parents := info.parentInfo.map fun p => Json.mkObj [("structName", nameToJson p.structName),
      ("subobject", p.subobject), ("projFn", nameToJson p.projFn)]
    let order ← getStructureResolutionOrder n
    o.emit [("structure", j), ("fieldNames", Json.arr (info.fieldNames.map nameToJson)),
      ("fields", Json.arr fields), ("parents", Json.arr parents),
      ("resolutionOrder", Json.arr (order.map nameToJson))]
  if let some p := env.getAuxParentProjectionInfo? n then
    o.emit [("auxParentProjection", j), ("nparams", p.numParams), ("fromClass", p.fromClass)]
  if let some p := env.getProjectionFnInfo? n then
    o.emit [("projection", j), ("ctor", nameToJson p.ctorName), ("nparams", p.numParams),
      ("i", p.i), ("fromClass", p.fromClass)]
  if let some m := Meta.getMatcherInfoCore? env n then
    let overlaps := (m.overlaps.map.toArray.qsort (·.1 < ·.1)).map fun (i, s) =>
      Json.arr #[i, Json.arr ((s.toArray.qsort (· < ·)).map toJson)]
    o.emit [("matcher", j), ("numParams", m.numParams), ("numDiscrs", m.numDiscrs),
      ("altNumParams", toJson m.altNumParams),
      ("altInfos", Json.arr (m.altInfos.map fun a => Json.mkObj [("numFields", a.numFields),
        ("numOverlaps", a.numOverlaps), ("hasUnitThunk", a.hasUnitThunk)])),
      ("uElimPos", toJson m.uElimPos?),
      ("discrInfos", Json.arr (m.discrInfos.map fun d => Json.mkObj [("hName", optName d.hName?)])),
      ("overlaps", Json.arr overlaps)]
  if let some s := Meta.getSparseCasesOnInfoCore env n then
    o.emit [("sparseCasesOn", j), ("indName", nameToJson s.indName), ("majorPos", s.majorPos),
      ("arity", s.arity), ("ctors", Json.arr (s.insterestingCtors.map nameToJson))]
  else if isSparseCasesOn env n then o.emit [("ctorElim", j)]
  if Elab.Term.elabAsElim.hasTag env n then o.emit [("elabAsElim", j)]
  if Elab.Term.elabWithoutExpectedTypeAttr.hasTag env n then o.emit [("elabWithoutExpectedType", j)]
  if Meta.coeDeclAttr.hasTag env n then o.emit [("coeDecl", j)]
  if isProtected env n then o.emit [("protected", j)]
  if defeqAttr.hasTag env n then o.emit [("defeq", j)]
  if backwardDefeqAttr.hasTag env n then o.emit [("backwardDefeq", j)]
  if isAuxRecursor env n then o.emit [("auxRecursor", j)]
  if Meta.isMatcherLikeCore env n then o.emit [("matcherLike", j)]
  if Meta.completionBlackListExt.isTagged env n then o.emit [("completionBlackList", j)]
  if isMarkedMeta env n then o.emit [("meta", j)]
  if isNoncomputable env n then o.emit [("noncomputable", j)]
  if hasMatchPatternAttribute env n then o.emit [("matchPattern", j)]
  if let some info := noConfusionExt.find? env n then
    o.emit <| ("noConfusion", j) :: match info with
      | .regular arity lhs rhs => [("arity", toJson arity), ("lhs", toJson lhs), ("rhs", toJson rhs)]
      | .perCtor arity fields => [("arity", toJson arity), ("fields", toJson fields)]
  if let some info := Elab.Structural.eqnInfoExt.find? env n then
    o.emit [("structuralRec", j), ("recArgPos", info.recArgPos)]
  if (Elab.WF.eqnInfoExt.find? env n).isSome then o.emit [("wfRec", j)]
  if (Elab.PartialFixpoint.eqnInfoExt.find? env n).isSome then o.emit [("partialFixpoint", j)]
  -- A theorem whose statement has `no_index` annotations, which the kernel export drops: the keys
  -- of the simp theorems `simp [n]` and `simp [← n]` make of it.
  if let some (.thmInfo t) := env.find? n then
    if (t.type.find? Meta.DiscrTree.hasNoindexAnnotation).isSome then
      for inv in [false, true] do
        let thms? ← try some <$> (Meta.mkSimpTheoremFromConst n (inv := inv)).run' catch _ => pure none
        if let some thms := thms? then
          o.emit [("noIndex", j), ("inv", toJson inv),
            ("keys", Json.arr (thms.map fun t => toJson (t.keys.map keyToString)))]

/-- Entries that a module adds to extensions, in the order the module adds them. -/
def emitModuleEntries (o : MetaOut) (env : Environment) (i : ModuleIdx) : IO Unit := do
  -- A declaration's source ranges (`addDeclarationRanges`): line, column and UTF-16 column of the start and the end.
  let rangeJson (r : DeclarationRange) : Json :=
    toJson [r.pos.line, r.pos.column, r.charUtf16, r.endPos.line, r.endPos.column, r.endCharUtf16]
  for (decl, r) in declRangeExt.toPersistentEnvExtension.getModuleEntries env i (level := .server) do
    o.emit [("declRanges", nameToJson decl), ("range", rangeJson r.range), ("selection", rangeJson r.selectionRange)]
  for e in Meta.instanceExtension.ext.getModuleEntries env i do
    let (scope, e) := scopeOf e
    let some n := e.globalName? | continue
    -- The class is the head of the instance's type after `forallMetaTelescopeReducing` and
    -- `whnfR`, which is the first discrimination tree key.
    let cls := match (e.keys[0]? : Option Meta.DiscrTree.Key) with | some (.const c _) => nameToJson c | _ => Json.null
    o.emit [("instance", nameToJson n), ("class", cls), ("priority", e.priority),
      ("synthOrder", toJson e.synthOrder), ("scope", scope),
      ("keys", toJson (e.keys.map keyToString))]
  for e in PersistentEnvExtension.getModuleEntries Meta.defaultInstanceExtension env i do
    o.emit [("defaultInstance", nameToJson e.instanceName), ("class", nameToJson e.className),
      ("priority", e.priority)]
  for e in PersistentEnvExtension.getModuleEntries classExtension env i do
    o.emit [("class", nameToJson e.name), ("outParams", toJson e.outParams),
      ("outLevelParams", toJson e.outLevelParams)]
  for e in reducibilityExtraExt.ext.getModuleEntries env i do
    let (scope, (n, status)) := scopeOf e
    o.emit [("reducibility", nameToJson n), ("status", reducibilityToString status), ("scope", scope)]
  for e in Meta.coeExt.ext.getModuleEntries env i do
    let (scope, (n, info)) := scopeOf e
    let type := match info.type with | .coe => "coe" | .coeFun => "coeFun" | .coeSort => "coeSort"
    o.emit [("coe", nameToJson n), ("type", type), ("numArgs", info.numArgs),
      ("coercee", info.coercee), ("scope", scope)]
  for e in Meta.unificationHintExtension.ext.getModuleEntries env i do
    let (scope, e) := scopeOf e
    o.emit [("unificationHint", nameToJson e.val), ("scope", scope),
      ("keys", toJson (e.keys.map keyToString))]
  for e in PersistentEnvExtension.getModuleEntries Elab.deprecatedArgExt env i do
    o.emit [("deprecatedArg", nameToJson e.declName), ("oldArg", nameToJson e.oldArg),
      ("newArg", optName e.newArg?)]
  for e in Meta.customEliminatorExt.ext.getModuleEntries env i do
    let (scope, e) := scopeOf e
    o.emit [("customEliminator", nameToJson e.elimName), ("induction", toJson e.induction),
      ("typeNames", Json.arr (e.typeNames.map nameToJson)), ("scope", scope)]
  for e in Meta.Ext.extExtension.ext.getModuleEntries env i do
    let (scope, e) := scopeOf e
    o.emit [("ext", nameToJson e.declName), ("priority", e.priority),
      ("keys", toJson (e.keys.map keyToString)), ("scope", scope)]
  for e in Meta.congrExtension.ext.getModuleEntries env i do
    let (scope, e) := scopeOf e
    o.emit [("congr", nameToJson e.theoremName), ("fun", nameToJson e.funName),
      ("hyps", toJson e.hypothesesPos), ("priority", e.priority), ("scope", scope)]
  for (n, kinds) in Meta.congrKindsExt.getModuleEntries env i do
    let kinds := kinds.map fun k => match k with
      | .fixed => "fixed"
      | .fixedNoParam => "fixedNoParam"
      | .eq => "eq"
      | .cast => "cast"
      | .heq => "heq"
      | .subsingletonInst => "subsingletonInst"
    o.emit [("congrKinds", nameToJson n), ("kinds", toJson kinds)]
  for n in Meta.recExt.getModuleEntries env i do
    o.emit [("recursive", nameToJson n)]
  for (n, info) in Meta.funIndInfoExt.getModuleEntries env i do
    let params := info.params.map fun k => match k with
      | .dropped => "dropped"
      | .param => "param"
      | .target => "target"
    o.emit [("funIndInfo", nameToJson n), ("funName", nameToJson info.funName),
      ("levelMask", toJson info.levelMask), ("params", toJson params)]
  for e in Meta.Rfl.reflExt.ext.getModuleEntries env i do
    let (scope, (decl, keys)) := scopeOf e
    o.emit [("refl", nameToJson decl), ("keys", toJson (keys.map keyToString)), ("scope", scope)]
  for e in Meta.Monotonicity.monotoneExt.ext.getModuleEntries env i do
    let (scope, (decl, keys)) := scopeOf e
    o.emit [("partialFixpointMonotone", nameToJson decl), ("keys", toJson (keys.map keyToString)), ("scope", scope)]
  let keyed := Elab.Term.termElabAttribute.ext.ext.getModuleEntries env i |>.map (("termElab", ·))
    |>.append (Elab.macroAttribute.ext.ext.getModuleEntries env i |>.map (("macro", ·)))
  for (kind, e) in keyed do
    let (scope, e) := scopeOf e
    o.emit [(kind, nameToJson e.key), ("decl", nameToJson e.declName), ("scope", scope)]

/-- An entry `t` of the simp set `set`. -/
def emitSimpTheorem (o : MetaOut) (set : Name) (scope : Json) (t : Meta.SimpTheorem) : IO Unit := do
  let (n, inv) := match t.origin with
    | .decl n _ inv => (nameToJson n, inv)
    | _ => (Json.null, false)
  -- The proof is the declaration itself, or the auxiliary lemma its preprocessing produced
  -- (an equation from a non-equation, `←`, a conjunct).
  let proof := match t.proof with
    | .const p _ => nameToJson p
    | _ => Json.null
  o.emit [("simp", nameToJson set), ("thm", n), ("proof", proof),
    ("levelParams", Json.arr (t.levelParams.map nameToJson)), ("inv", toJson inv),
    ("keys", toJson (t.keys.map keyToString)), ("priority", t.priority), ("post", toJson t.post),
    ("perm", toJson t.perm), ("rfl", toJson t.rfl), ("scope", scope)]

/-- A module's entries of every simp set and simproc set, sets in name order. -/
def emitSimpEntries (o : MetaOut) (env : Environment) (i : ModuleIdx) : IO Unit := do
  let sets := (← Meta.simpExtensionMapRef.get).toArray.qsort (fun a b => Name.lt a.1 b.1)
  -- `norm_cast`'s three simp sets, which are not simp attributes.
  let normCast := #[(`Lean.Meta.NormCast.normCastExt.up, Meta.NormCast.normCastExt.up),
    (`Lean.Meta.NormCast.normCastExt.down, Meta.NormCast.normCastExt.down),
    (`Lean.Meta.NormCast.normCastExt.squash, Meta.NormCast.normCastExt.squash)]
  -- `grind`'s normalizer (`@[grind norm]`, `@[grind unfold]`), which is not a simp attribute either.
  let grindNorm := #[(`Lean.Meta.Grind.normExt, Meta.Grind.normExt)]
  for (attr, ext) in sets ++ normCast ++ grindNorm do
    for e in ext.ext.getModuleEntries env i do
      let (scope, e) := scopeOf e
      match e with
      | .thm t => emitSimpTheorem o attr scope t
      | .toUnfold n => o.emit [("simp", nameToJson attr), ("unfold", nameToJson n), ("scope", scope)]
      | .toUnfoldThms n thms =>
        o.emit [("simp", nameToJson attr), ("unfoldThms", nameToJson n),
          ("thms", Json.arr (thms.map nameToJson)), ("scope", scope)]
  let procs := (← Meta.Simp.simprocExtensionMapRef.get).toArray.qsort (fun a b => Name.lt a.1 b.1)
  for (attr, ext) in procs do
    for e in ext.ext.getModuleEntries env i do
      let (scope, e) := scopeOf e
      o.emit [("simproc", nameToJson e.declName), ("set", nameToJson attr), ("post", toJson e.post),
        ("keys", toJson (e.keys.map keyToString)), ("scope", scope)]

/-- A universe level of a `grind` record. -/
partial def levelJson : Level → Json
  | .zero => "zero"
  | .succ l => Json.mkObj [("succ", levelJson l)]
  | .max a b => Json.mkObj [("max", Json.arr #[levelJson a, levelJson b])]
  | .imax a b => Json.mkObj [("imax", Json.arr #[levelJson a, levelJson b])]
  | .param n => Json.mkObj [("param", nameToJson n)]
  | .mvar _ => Json.mkObj [("mvar", Json.null)]

/-- A term of a `grind` record: bound variables as indices, no binder names, metadata keys and primitive value types retained. -/
partial def exprJson : Expr → Json
  | .bvar i => Json.mkObj [("bvar", i)]
  | .sort u => Json.mkObj [("sort", levelJson u)]
  | .const n us => Json.mkObj [("const", nameToJson n), ("us", Json.arr (us.toArray.map levelJson))]
  | .app f a => Json.mkObj [("app", Json.arr #[exprJson f, exprJson a])]
  | .lam _ t b bi => Json.mkObj [("lam", Json.arr #[exprJson t, exprJson b, binderInfoToString bi])]
  | .forallE _ t b bi => Json.mkObj [("forallE", Json.arr #[exprJson t, exprJson b, binderInfoToString bi])]
  | .letE _ t v b _ => Json.mkObj [("letE", Json.arr #[exprJson t, exprJson v, exprJson b])]
  | .lit (.natVal k) => Json.mkObj [("natVal", toString k)]
  | .lit (.strVal s) => Json.mkObj [("strVal", s)]
  | .mdata d e =>
    let data := d.entries.toArray.map fun (k, v) =>
      let v := match v with
        | .ofString s => Json.mkObj [("string", toJson s)]
        | .ofBool b => Json.mkObj [("bool", toJson b)]
        | .ofName n => Json.mkObj [("name", nameToJson n)]
        | .ofNat n => Json.mkObj [("nat", toJson (toString n))]
        | .ofInt n => Json.mkObj [("int", toJson (toString n))]
        | .ofSyntax _ => Json.mkObj [("syntax", Json.null)]
      Json.arr #[nameToJson k, v]
    Json.mkObj [("mdata", exprJson e), ("data", Json.arr data)]
  | .proj s i e => Json.mkObj [("proj", Json.arr #[nameToJson s, i, exprJson e])]
  | .fvar _ => Json.mkObj [("fvar", Json.null)]
  | .mvar _ => Json.mkObj [("mvar", Json.null)]

def headJson : HeadIndex → Json
  | .const n => Json.mkObj [("const", nameToJson n)]
  | .proj s i => Json.mkObj [("proj", Json.arr #[nameToJson s, i])]
  | .lit (.natVal k) => Json.mkObj [("lit", toString k)]
  | .lit (.strVal s) => Json.mkObj [("lit", s)]
  | .fvar _ => "fvar"
  | .mvar _ => "mvar"
  | .sort => "sort"
  | .lam => "lam"
  | .forallE => "forallE"

/-- The constant a theorem's proof is, as the simp records write it. -/
def proofConst : Expr → Json
  | .const p _ => nameToJson p
  | _ => Json.null

def originDecl : Meta.Grind.Origin → Json
  | .decl n => nameToJson n
  | _ => Json.null

def cnstrJson : Meta.Grind.EMatchTheoremConstraint → Json
  | .notDefEq lhs rhs => Json.mkObj [("notDefEq", Json.arr #[lhs, Json.mkObj [("levelNames", Json.arr (rhs.levelNames.map nameToJson)),
      ("numMVars", rhs.numMVars), ("expr", exprJson rhs.expr)]])]
  | .defEq lhs rhs => Json.mkObj [("defEq", Json.arr #[lhs, Json.mkObj [("levelNames", Json.arr (rhs.levelNames.map nameToJson)),
      ("numMVars", rhs.numMVars), ("expr", exprJson rhs.expr)]])]
  | .sizeLt lhs n => Json.mkObj [("sizeLt", Json.arr #[lhs, n])]
  | .depthLt lhs n => Json.mkObj [("depthLt", Json.arr #[lhs, n])]
  | .genLt n => Json.mkObj [("genLt", n)]
  | .isGround i => Json.mkObj [("isGround", i)]
  | .isValue i strict => Json.mkObj [("isValue", Json.arr #[i, toJson strict])]
  | .notValue i strict => Json.mkObj [("notValue", Json.arr #[i, toJson strict])]
  | .maxInsts n => Json.mkObj [("maxInsts", n)]
  | .guard e => Json.mkObj [("guard", exprJson e)]
  | .check e => Json.mkObj [("check", exprJson e)]

/-- The symbol priority entries of module `i` (`@[grind symbol]`), from the private `symbolPrioExt` found by name. -/
unsafe def grindSymbolPriosImpl (env : Environment) (i : ModuleIdx) : IO (Array (Json × Name × Nat)) := do
  let exts ← persistentEnvExtensionsRef.get
  -- `symbolPrioExt` is private to `Lean.Meta.Tactic.Grind.EMatchTheorem`.
  let name := Name.mkStr (Name.mkStr (Name.mkStr (Name.mkStr (Name.mkNum (Name.mkStr (Name.mkStr (Name.mkStr (Name.mkStr
    (Name.mkStr (Name.mkStr .anonymous "_private") "Lean") "Meta") "Tactic") "Grind") "EMatchTheorem") 0) "Lean") "Meta")
    "Grind") "symbolPrioExt"
  let some ext := exts.find? (·.name == name) | return #[]
  return (ext.getModuleEntries env i).map fun e =>
    let e : ScopedEnvExtension.Entry Meta.Grind.SymbolPriorityEntry := unsafeCast e
    let (scope, e) := scopeOf e
    (scope, e.declName, e.prio)

@[implemented_by grindSymbolPriosImpl]
opaque grindSymbolPrios (env : Environment) (i : ModuleIdx) : IO (Array (Json × Name × Nat))

/-- A module's entries of every `grind` attribute's extension (`grind`, `lia`, and those registered with
`register_grind_attr`), attributes in name order, and its `grind` symbol priorities. -/
def emitGrindEntries (o : MetaOut) (env : Environment) (i : ModuleIdx) : IO Unit := do
  let exts := (← Meta.Grind.extensionMapRef.get).toArray.qsort (fun a b => Name.lt a.1 b.1)
  for (attr, ext) in exts do
    for e in ext.ext.getModuleEntries env i do
      let (scope, e) := scopeOf e
      let a := nameToJson attr
      match e with
      | .cases n eager => o.emit [("grind", a), ("cases", nameToJson n), ("eager", toJson eager), ("scope", scope)]
      | .ext n => o.emit [("grind", a), ("ext", nameToJson n), ("scope", scope)]
      | .funCC n => o.emit [("grind", a), ("funCC", nameToJson n), ("scope", scope)]
      | .inj t => o.emit [("grind", a), ("inj", originDecl t.origin), ("proof", proofConst t.proof),
          ("symbols", Json.arr (t.symbols.toArray.map headJson)), ("levelParams", Json.arr (t.levelParams.map nameToJson)),
          ("scope", scope)]
      | .ematch t => o.emit [("grind", a), ("ematch", originDecl t.origin), ("proof", proofConst t.proof), ("kind", t.kind.toAttributeCore),
          ("minIndexable", toJson t.minIndexable), ("numParams", t.numParams),
          ("patterns", Json.arr (t.patterns.toArray.map exprJson)), ("symbols", Json.arr (t.symbols.toArray.map headJson)),
          ("levelParams", Json.arr (t.levelParams.map nameToJson)), ("cnstrs", Json.arr (t.cnstrs.toArray.map cnstrJson)),
          ("scope", scope)]
  for (scope, n, prio) in ← grindSymbolPrios env i do
    o.emit [("grindSymbolPrio", nameToJson n), ("prio", prio), ("scope", scope)]

/-- The simprocs built into Lean's default simp set. -/
def emitBuiltinSimprocs (o : MetaOut) : IO Unit := do
  let s ← Meta.Simp.builtinSimprocsRef.get
  for e in s.pre.values ++ s.post.values do
    o.emit [("simproc", nameToJson e.declName), ("set", nameToJson `simp), ("builtin", toJson true),
      ("post", toJson e.post), ("keys", toJson (e.keys.map keyToString)), ("scope", Json.null)]

/-- The name Lean's private `namespacesExt` registers its module entries under. -/
def namespacesExtName : Name := Name.mkStr (Name.mkStr (Name.mkNum `_private.Lean.Namespace 0) "Lean") "namespacesExt"

/-- The namespaces module `i` registers: its module entries of Lean's private `namespacesExt`, read by name. -/
unsafe def namespaceEntriesImpl (env : Environment) (i : Nat) : Array Name :=
  match env.header.moduleData[i]!.entries.find? (·.1 == namespacesExtName) with
  | some (_, es) => es.map unsafeCast
  | none => #[]

@[implemented_by namespaceEntriesImpl]
opaque namespaceEntries (env : Environment) (i : Nat) : Array Name

/-- What Mathlib's `norm_num` and `positivity` record of an extension: its patterns, and the declaration. -/
abbrev PatternEntry := Array (Array Meta.DiscrTree.Key) × Name

/-- The entries of `ext` in module `i`, read by name (this program does not import Mathlib) at the type `α` that
Mathlib gives them. -/
unsafe def entriesAtImpl (α : Type) (env : Environment) (i : Nat) (ext : Name) : Array α :=
  match env.header.moduleData[i]!.entries.find? (·.1 == ext) with
  | some (_, es) => es.map unsafeCast
  | none => #[]

@[implemented_by entriesAtImpl]
opaque entriesAt (α : Type) (env : Environment) (i : Nat) (ext : Name) : Array α

/-- The extensions module `i` declares for `norm_num` and `positivity`, one record for each pattern.  The former are
in a `ScopedEnvExtension`, the latter in a `PersistentEnvExtension`. -/
def emitPatternEntries (o : MetaOut) (env : Environment) (i : ModuleIdx) : IO Unit := do
  let emit (ext : Name) (scope : Json) : PatternEntry → IO Unit := fun (patterns, decl) => do
    for keys in patterns do
      o.emit [("simproc", nameToJson decl), ("set", nameToJson ext), ("post", toJson true),
        ("keys", toJson (keys.map keyToString)), ("scope", scope)]
  let normNum := `Mathlib.Meta.NormNum.normNumExt
  for e in entriesAt (ScopedEnvExtension.Entry PatternEntry) env i normNum do
    let (scope, e) := scopeOf e
    emit normNum scope e
  let positivity := `Mathlib.Meta.Positivity.positivityExt
  for e in entriesAt PatternEntry env i positivity do
    emit positivity Json.null e

/-! The entries of the extensions of Mathlib's tactics, declared here as Mathlib declares them. -/

/-- `Mathlib.Tactic.Push.Head`. -/
inductive PushHead where
| const (c : Name)
| lambda
| forall

/-- `Mathlib.Tactic.GCongr.GCongrKey`. -/
structure GCongrKey where
  relName : Name
  head : Name
  arity : Nat

/-- `Mathlib.Tactic.GCongr.GCongrHyp`. -/
structure GCongrHyp where
  lhsIdx : Nat
  rhsIdx : Nat
  hypIdx : Nat
  hypsPos : List (Option Nat)
  isContra : Bool

/-- `Mathlib.Tactic.GCongr.GCongrLemma`. -/
structure GCongrLemma where
  keys : List GCongrKey
  declName : Name
  mainSubgoals : Array GCongrHyp
  numHyps : Nat
  prio : Nat
  numVarying : Nat
  forGrw : Bool

/-- `Mathlib.Meta.FunProp.FunPropDecl`. -/
structure FunPropDecl where
  funPropName : Name
  path : Array Meta.DiscrTree.Key
  funArgId : Nat

/-- `Mathlib.Meta.FunProp.LambdaTheoremArgs`. -/
inductive LambdaTheoremArgs
  | id
  | const
  | apply
  | comp (fArgId gArgId : Nat)
  | pi

/-- `Mathlib.Meta.FunProp.LambdaTheorem`. -/
structure LambdaTheorem where
  funPropName : Name
  thmName : Name
  thmArgs : LambdaTheoremArgs

/-- `Mathlib.Meta.FunProp.Origin`. -/
inductive FunPropOrigin where
  | decl (name : Name)
  | fvar (fvarId : FVarId)

/-- `Mathlib.Meta.FunProp.TheoremForm`. -/
inductive TheoremForm where
  | uncurried | comp

/-- `Mathlib.Meta.FunProp.FunctionTheorem`. -/
structure FunctionTheorem where
  funPropName : Name
  thmOrigin : FunPropOrigin
  funOrigin : FunPropOrigin
  mainArgs : Array Nat
  appliedArgs : Nat
  priority : Nat
  form : TheoremForm

/-- `Mathlib.Meta.FunProp.GeneralTheorem`, whose keys (of a `RefinedDiscrTree`) are not read. -/
structure GeneralTheorem where
  funPropName : Name
  thmName : Name
  keys : List NonScalar
  priority : Nat

/-! `aesop`'s rules, declared here as Aesop declares them (`Aesop/RuleSet/Member.lean` and what it uses); a field that
is not read is a `NonScalar`. -/

namespace AesopRule

inductive Phase | norm | safe | «unsafe»
inductive ScopeName | global | «local»
inductive Builder | apply | cases | constructors | destruct | forward | simp | tactic | unfold

structure RuleName where
  name : Name
  builder : Builder
  phase : Phase
  scope : ScopeName
  hash : UInt64

inductive Indexing where
  | unindexed
  | target (keys : Array Meta.DiscrTree.Key)
  | hyps (keys : Array Meta.DiscrTree.Key)
  | or (imodes : Array Indexing)

inductive Term where
  | const (decl : Name)
  | term (term : Syntax)

inductive CasesTarget where
  | decl (decl : Name)
  | patterns (patterns : Array NonScalar)

inductive Tac where
  | apply (term : Term) (md : Meta.TransparencyMode)
  | constructors (names : Array Name) (md : Meta.TransparencyMode)
  | forward (term : Term) (immediate : Array Nat) (isDestruct : Bool)
  | cases (target : CasesTarget) (md : Meta.TransparencyMode) (isRecursiveType : Bool) (ctorNames : Array NonScalar)
  | tacticM (decl : Name)
  | ruleTac (decl : Name)
  | tacGen (decl : Name)
  | singleRuleTac (decl : Name)
  | tacticStx (stx : Syntax)
  | preprocess
  | forwardMatches (ms : Array NonScalar)

structure Rule (α : Type) where
  name : RuleName
  indexingMode : Indexing
  pattern? : Option NonScalar
  extra : α
  tac : Tac

structure NormInfo where
  penalty : Int

inductive Safety | safe | almostSafe

structure SafeInfo where
  penalty : Int
  safety : Safety

structure Percent where
  toFloat : Float

structure UnsafeInfo where
  successProbability : Percent

structure Unfold where
  decl : Name
  unfoldThm? : Option Name

inductive Member where
  | normRule (r : Rule NormInfo)
  | unsafeRule (r : Rule UnsafeInfo)
  | safeRule (r : Rule SafeInfo)
  | unfoldRule (r : Unfold)
  | normForwardRule (r₁ : NonScalar) (r₂ : Rule NormInfo)
  | unsafeForwardRule (r₁ : NonScalar) (r₂ : Rule UnsafeInfo)
  | safeForwardRule (r₁ : NonScalar) (r₂ : Rule SafeInfo)

/-- `Aesop.DeclaredRuleSets`, of which the names are read. -/
structure Declared where
  ruleSets : Std.HashMap Name NonScalar
  defaultRuleSets : Std.HashSet Name

/-- The rule sets declared where this program runs: what `Aesop.declaredRuleSetsRef` holds, if Aesop is imported. -/
unsafe def declaredImpl (env : Environment) : IO (Array Name) := do
  let ref := `Aesop.declaredRuleSetsRef
  unless env.contains ref do return #[]
  let r ← IO.ofExcept (env.evalConst (IO.Ref Declared) {} ref)
  return (← r.get).ruleSets.keysArray.qsort Name.lt

@[implemented_by declaredImpl]
opaque declared (env : Environment) : IO (Array Name)

partial def keysOf : Indexing → Array String
  | .unindexed => #["@unindexed"]
  | .target keys => #["@target"] ++ keys.map keyToString
  | .hyps keys => #["@hyp"] ++ keys.map keyToString
  | .or modes => modes.flatMap keysOf

/-- An integer as a natural number: the even ones are the non-negative ones. -/
def ofInt (i : Int) : Nat := if i ≥ 0 then 2 * i.toNat else 2 * (-i).toNat - 1

def transparency : Meta.TransparencyMode → Nat
  | .all => 0
  | .default => 1
  | .reducible => 2
  | .instances => 3
  | _ => 4

/-- The tactic of a rule: names and numbers, of which the first is its kind. -/
def ofTac : Tac → Array Name × Array Nat
  | .apply (.const n) md => (#[n], #[0, transparency md])
  | .constructors ns md => (ns, #[1, transparency md])
  | .forward (.const n) immediate destruct => (#[n], #[2, destruct.toNat] ++ immediate)
  | .cases (.decl n) md isRec _ => (#[n], #[3, transparency md, isRec.toNat])
  | .tacticM n => (#[n], #[4])
  | .ruleTac n => (#[n], #[5])
  | .tacGen n => (#[n], #[6])
  | .singleRuleTac n => (#[n], #[7])
  | .tacticStx stx => (#[.str .anonymous (stx.reprint.getD "").trimAscii.toString], #[8])
  | _ => (#[], #[9])

/-- What is recorded of a rule: the numbers are its phase, its builder, its priority, whether it is almost safe,
whether it has a pattern, and those of its tactic. -/
def ofRule {α : Type} (phase : Nat) (r : Rule α) (prio : Nat) (almost : Bool) :
    Name × Array Name × Array Nat × Array String :=
  let (names, nums) := ofTac r.tac
  let builder := match r.name.builder with
    | .apply => 0 | .cases => 1 | .constructors => 2 | .destruct => 3
    | .forward => 4 | .simp => 5 | .tactic => 6 | .unfold => 7
  (r.name.name, names, #[phase, builder, prio, almost.toNat, r.pattern?.isSome.toNat] ++ nums, keysOf r.indexingMode)

def ofMember : Member → Name × Array Name × Array Nat × Array String
  | .normRule r | .normForwardRule _ r => ofRule 0 r (ofInt r.extra.penalty) false
  | .safeRule r | .safeForwardRule _ r => ofRule 1 r (ofInt r.extra.penalty) (r.extra.safety matches .almostSafe)
  | .unsafeRule r | .unsafeForwardRule _ r =>
    ofRule 2 r (r.extra.successProbability.toFloat * 100).round.toUInt32.toNat false
  | .unfoldRule r => (r.decl, r.unfoldThm?.toArray, #[3], #[])

end AesopRule

/-- The entries module `i` adds to the extensions of `symm`, of Mathlib's `push`, `pull`, `gcongr` and `fun_prop`, and to
the rule sets of `aesop`.
What the names and numbers of a record are is written in `shomei-elab` where they are read. -/
def emitLibraryEntries (o : MetaOut) (env : Environment) (i : ModuleIdx) : IO Unit := do
  let emit (set decl : Name) (names : Array Name) (nums : Array Nat) (keys : Array Meta.DiscrTree.Key) (scope : Json) :=
    o.emit [("entry", nameToJson decl), ("set", nameToJson set), ("names", Json.arr (names.map nameToJson)),
      ("nums", toJson nums), ("keys", toJson (keys.map keyToString)), ("scope", scope)]
  for e in Meta.Symm.symmExt.ext.getModuleEntries env i do
    let (scope, (n, keys)) := scopeOf e
    emit `Lean.Meta.Symm.symmExt n #[] #[] keys scope
  let trans := `Batteries.Tactic.transExt
  for e in entriesAt (ScopedEnvExtension.Entry (Name × Array Meta.DiscrTree.Key)) env i trans do
    let (scope, (n, keys)) := scopeOf e
    emit trans n #[] #[] keys scope
  let push := `Mathlib.Tactic.Push.pushExt
  for e in entriesAt (ScopedEnvExtension.Entry Meta.SimpTheorem) env i push do
    let (scope, t) := scopeOf e
    emitSimpTheorem o push scope t
  let pull := `Mathlib.Tactic.Push.pullExt
  for e in entriesAt (ScopedEnvExtension.Entry (Meta.SimpTheorem × PushHead)) env i pull do
    let (scope, (t, _)) := scopeOf e
    emitSimpTheorem o pull scope t
  let gcongr := `Mathlib.Tactic.GCongr.gcongrExt
  for e in entriesAt (ScopedEnvExtension.Entry GCongrLemma) env i gcongr do
    let (scope, l) := scopeOf e
    let names := l.keys.toArray.flatMap fun k => #[k.relName, k.head]
    let hyps := l.mainSubgoals.flatMap fun h =>
      #[h.lhsIdx, h.rhsIdx, h.hypIdx, h.isContra.toNat, h.hypsPos.length] ++
        h.hypsPos.toArray.map fun p => match p with | some p => p + 1 | none => 0
    emit gcongr l.declName names
      (#[l.numHyps, l.prio, l.numVarying, l.forGrw.toNat, l.keys.length] ++ l.keys.toArray.map (·.arity) ++
        #[l.mainSubgoals.size] ++ hyps) #[] scope
  let forward := `Mathlib.Tactic.GCongr.forwardExt
  for n in entriesAt Name env i forward do
    emit forward n #[] #[] #[] Json.null
  let decls := `Mathlib.Meta.FunProp.funPropDeclsExt
  for e in entriesAt (ScopedEnvExtension.Entry FunPropDecl) env i decls do
    let (scope, d) := scopeOf e
    emit decls d.funPropName #[] #[d.funArgId] d.path scope
  let lambda := `Mathlib.Meta.FunProp.lambdaTheoremsExt
  for e in entriesAt (ScopedEnvExtension.Entry LambdaTheorem) env i lambda do
    let (scope, t) := scopeOf e
    let args := match t.thmArgs with
      | .id => #[0]
      | .const => #[1]
      | .apply => #[2]
      | .comp f g => #[3, f, g]
      | .pi => #[4]
    emit lambda t.thmName #[t.funPropName] args #[] scope
  let function := `Mathlib.Meta.FunProp.functionTheoremsExt
  for e in entriesAt (ScopedEnvExtension.Entry FunctionTheorem) env i function do
    let (scope, t) := scopeOf e
    let .decl thm := t.thmOrigin | continue
    let .decl f := t.funOrigin | continue
    let form := match t.form with | .uncurried => 0 | .comp => 1
    emit function thm #[t.funPropName, f] (#[t.appliedArgs, t.priority, form] ++ t.mainArgs) #[] scope
  for ext in [`Mathlib.Meta.FunProp.transitionTheoremsExt, `Mathlib.Meta.FunProp.morTheoremsExt] do
    for e in entriesAt (ScopedEnvExtension.Entry GeneralTheorem) env i ext do
      let (scope, t) := scopeOf e
      emit ext t.thmName #[t.funPropName] #[t.priority] #[] scope
  for set in ← AesopRule.declared env do
    for e in entriesAt (ScopedEnvExtension.Entry AesopRule.Member) env i set do
      let (scope, m) := scopeOf e
      let (n, names, nums, keys) := AesopRule.ofMember m
      o.emit [("entry", nameToJson n), ("set", nameToJson (`Aesop.ruleSet ++ set)), ("names", Json.arr (names.map nameToJson)),
        ("nums", toJson nums), ("keys", toJson keys), ("scope", scope)]

/--
Writes the elaboration data of the environment `env` to `dir`: `head.jsonl`,
`modules.txt`, and `i.jsonl` for the `i`-th module in import order; of the
modules `only?` names if given.
-/
def exportElabMeta (env : Environment) (dir : System.FilePath) (only? : Option NameSet) : IO Unit := do
  -- A module records entries only for extensions it has entries of; Init.Prelude has namespaces.
  unless env.header.moduleData.any (·.entries.any (·.1 == namespacesExtName)) do
    throw <| IO.userError s!"no module has entries of {namespacesExtName}: the extension was renamed"
  IO.FS.createDirAll dir
  let names := env.header.moduleNames
  IO.FS.writeFile (dir / "modules.txt") (String.join (names.toList.map (s!"{·}\n")))
  let counts ← IO.mkRef {}
  let file (f : String) : IO MetaOut := return { h := ← IO.FS.Handle.mk (dir / f) .write, counts }
  let o ← file "head.jsonl"
  emitBuiltinSimprocs o
  o.h.flush
  let act : CoreM Unit := do
    for i in [0:names.size] do
      if only?.any (!·.contains names[i]!) then continue
      let o ← file s!"{i}.jsonl"
      emitModuleEntries o env i
      emitSimpEntries o env i
      emitGrindEntries o env i
      emitPatternEntries o env i
      emitLibraryEntries o env i
      for n in env.header.moduleData[i]!.constNames do
        emitConstant o n
      for (a, t) in aliasExtension.getModuleEntries env i do
        o.emit [("alias", nameToJson a), ("target", nameToJson t)]
      for n in namespaceEntries env i do
        unless n.isAnonymous do
          o.emit [("namespace", nameToJson n)]
      o.h.flush
  discard <| act.toIO { fileName := "<shomei-host>", fileMap := default, options := {}, maxHeartbeats := 0 }
    { env }

end ShomeiHost.ElabMeta
