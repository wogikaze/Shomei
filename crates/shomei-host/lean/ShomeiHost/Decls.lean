/-
Declarations as lean4export 3.1 records, module by module.

The stream holds every constant of the import closure of the given modules,
in an order a kernel can check: modules in import order, and inside a module
each constant after the constants it mentions.  A second file lists the
modules with the number of declaration records each contributes, so that a
reader can tell which module a record belongs to.
-/
import ShomeiHost.Out

open Lean

namespace ShomeiHost

structure DeclState where
  visited : NameHashSet := {}
  /-- Declaration records written so far. -/
  records : Nat := 0

abbrev DeclM := ReaderT Environment (StateRefT DeclState TablesM)

def hintsJson : ReducibilityHints → String
  | .opaque => "\"opaque\""
  | .abbrev => "\"abbrev\""
  | .regular n => s!"\{\"regular\":{n.toNat}}"

def safetyJson : DefinitionSafety → String
  | .unsafe => "\"unsafe\""
  | .safe => "\"safe\""
  | .partial => "\"partial\""

def quotKindJson : QuotKind → String
  | .type => "\"type\""
  | .ctor => "\"ctor\""
  | .lift => "\"lift\""
  | .ind => "\"ind\""

private def record (line : String) : DeclM Unit := do
  emit line
  modify fun s => { s with records := s.records + 1 }

/-- `"levelParams":[..],"name":N` and the index of the type. -/
private def constVal (v : ConstantVal) : DeclM (String × Nat × Nat) := do
  let lparams ← dumpNames v.levelParams
  let name ← dumpName v.name
  let type ← dumpExpr v.type
  return (lparams, name, type)

/-- The recursors of the mutual block of `iv`: one per type, then the
auxiliary ones of nested occurrences. -/
private def blockRecursors (env : Environment) (iv : InductiveVal) : List Name := Id.run do
  let mut recs := iv.all.map mkRecName
  let main := mkRecName iv.all.head!
  for i in [1:iv.numNested + 1] do
    let aux := main.appendIndexAfter i
    if env.contains aux then
      recs := recs ++ [aux]
  return recs

mutual

partial def dumpDeps (e : Expr) : DeclM Unit := do
  for c in e.getUsedConstants do
    dumpConstant c

partial def dumpInductive (iv : InductiveVal) : DeclM Unit := do
  let env ← read
  let types ← iv.all.mapM fun n => match env.find? n with
    | some (.inductInfo v) => pure v
    | _ => throw <| IO.userError s!"{n} is not an inductive type"
  let ctors ← (types.flatMap (·.ctors)).mapM fun n => match env.find? n with
    | some (.ctorInfo v) => pure v
    | _ => throw <| IO.userError s!"{n} is not a constructor"
  let recs ← (blockRecursors env iv).mapM fun n => match env.find? n with
    | some (.recInfo v) => pure v
    | _ => throw <| IO.userError s!"{n} is not a recursor"
  -- The block refers to itself: mark it before following what it mentions.
  let own := types.map (·.name) ++ ctors.map (·.name) ++ recs.map (·.name)
  modify fun s => { s with visited := own.foldl (·.insert ·) s.visited }
  for t in types do dumpDeps t.type
  for c in ctors do dumpDeps c.type
  for r in recs do
    dumpDeps r.type
    for rule in r.rules do dumpDeps rule.rhs
  let ctorRecords ← ctors.toArray.mapM fun c => do
    let (lparams, name, type) ← constVal c.toConstantVal
    return s!"\{\"cidx\":{c.cidx},\"induct\":{← dumpName c.induct},\"isUnsafe\":{boolJson c.isUnsafe},\"levelParams\":{lparams},\"name\":{name},\"numFields\":{c.numFields},\"numParams\":{c.numParams},\"type\":{type}}"
  let recRecords ← recs.toArray.mapM fun r => do
    let (lparams, name, type) ← constVal r.toConstantVal
    let all ← dumpNames r.all
    let rules ← r.rules.toArray.mapM fun rule => do
      let ctor ← dumpName rule.ctor
      return s!"\{\"ctor\":{ctor},\"nfields\":{rule.nfields},\"rhs\":{← dumpExpr rule.rhs}}"
    return s!"\{\"all\":{all},\"isUnsafe\":{boolJson r.isUnsafe},\"k\":{boolJson r.k},\"levelParams\":{lparams},\"name\":{name},\"numIndices\":{r.numIndices},\"numMinors\":{r.numMinors},\"numMotives\":{r.numMotives},\"numParams\":{r.numParams},\"rules\":{arr rules},\"type\":{type}}"
  let typeRecords ← types.toArray.mapM fun t => do
    let (lparams, name, type) ← constVal t.toConstantVal
    let all ← dumpNames t.all
    let ctorNames ← dumpNames t.ctors
    return s!"\{\"all\":{all},\"ctors\":{ctorNames},\"isRec\":{boolJson t.isRec},\"isReflexive\":{boolJson t.isReflexive},\"isUnsafe\":{boolJson t.isUnsafe},\"levelParams\":{lparams},\"name\":{name},\"numIndices\":{t.numIndices},\"numNested\":{t.numNested},\"numParams\":{t.numParams},\"type\":{type}}"
  record s!"\{\"inductive\":\{\"ctors\":{arr ctorRecords},\"recs\":{arr recRecords},\"types\":{arr typeRecords}}}"

partial def dumpConstant (c : Name) : DeclM Unit := do
  if (← get).visited.contains c then
    return
  let some info := (← read).find? c
    | throw <| IO.userError s!"unknown constant {c}"
  match info with
  | .inductInfo v => dumpInductive v
  | .ctorInfo v =>
    match (← read).find? v.induct with
    | some (.inductInfo iv) => dumpInductive iv
    | _ => throw <| IO.userError s!"{v.induct} is not an inductive type"
  | .recInfo v =>
    match (← read).find? v.all.head! with
    | some (.inductInfo iv) => dumpInductive iv
    | _ => throw <| IO.userError s!"{v.all.head!} is not an inductive type"
  | .axiomInfo v =>
    modify fun s => { s with visited := s.visited.insert c }
    dumpDeps v.type
    let (lparams, name, type) ← constVal v.toConstantVal
    record s!"\{\"axiom\":\{\"isUnsafe\":{boolJson v.isUnsafe},\"levelParams\":{lparams},\"name\":{name},\"type\":{type}}}"
  | .defnInfo v =>
    modify fun s => { s with visited := s.visited.insert c }
    dumpDeps v.type
    dumpDeps v.value
    let (lparams, name, type) ← constVal v.toConstantVal
    let value ← dumpExpr v.value
    let all ← dumpNames v.all
    record s!"\{\"def\":\{\"all\":{all},\"hints\":{hintsJson v.hints},\"levelParams\":{lparams},\"name\":{name},\"safety\":{safetyJson v.safety},\"type\":{type},\"value\":{value}}}"
  | .thmInfo v =>
    modify fun s => { s with visited := s.visited.insert c }
    dumpDeps v.type
    dumpDeps v.value
    let (lparams, name, type) ← constVal v.toConstantVal
    let value ← dumpExpr v.value
    let all ← dumpNames v.all
    record s!"\{\"thm\":\{\"all\":{all},\"levelParams\":{lparams},\"name\":{name},\"type\":{type},\"value\":{value}}}"
  | .opaqueInfo v =>
    modify fun s => { s with visited := s.visited.insert c }
    dumpDeps v.type
    dumpDeps v.value
    let (lparams, name, type) ← constVal v.toConstantVal
    let value ← dumpExpr v.value
    let all ← dumpNames v.all
    record s!"\{\"opaque\":\{\"all\":{all},\"isUnsafe\":{boolJson v.isUnsafe},\"levelParams\":{lparams},\"name\":{name},\"type\":{type},\"value\":{value}}}"
  | .quotInfo v =>
    modify fun s => { s with visited := s.visited.insert c }
    dumpDeps v.type
    let (lparams, name, type) ← constVal v.toConstantVal
    record s!"\{\"quot\":\{\"kind\":{quotKindJson v.kind},\"levelParams\":{lparams},\"name\":{name},\"type\":{type}}}"

end

def header : String :=
  s!"\{\"meta\":\{\"exporter\":\{\"name\":\"shomei-host\",\"version\":\"0.1.0\"},\"format\":\{\"version\":\"3.1.0\"},\"lean\":\{\"githash\":{str Lean.githash},\"version\":{str Lean.versionString}}}}"

def importJson (i : Import) : String :=
  s!"\{\"all\":{boolJson i.importAll},\"exported\":{boolJson i.isExported},\"meta\":{boolJson i.isMeta},\"module\":{nameJson i.module}}"

/--
Write declarations of `env` to `declsPath`, and one line per module to
`modulesPath`.

Without `targets`, every constant is written.  With `only`, a module outside
of it contributes no records: its constants are taken as known to the
reader.  The modules file lists every module of the environment with the
number of records it contributes.

With `targets`, only those constants and the constants they depend on are
written (still leaving out the modules outside of `only`).
-/
def exportDecls (env : Environment) (declsPath modulesPath : System.FilePath)
    (only : Option NameSet) (targets : Option (Array Name)) : IO Unit := do
  let decls ← Sink.create declsPath
  let modules ← Sink.create modulesPath
  decls.put (header ++ "\n")
  let names := env.header.moduleNames
  let wanted (i : Nat) : Bool := only.all (·.contains names[i]!)
  let action : DeclM Unit := do
    -- Constants of the modules left out are known to the reader.
    for h : i in [0:names.size] do
      if !wanted i then
        let consts := env.header.moduleData[i]!.constNames
        modify fun s => { s with visited := consts.foldl (·.insert ·) s.visited }
    let mut perModule : Array Nat := Array.replicate names.size 0
    match targets with
    | none =>
      for h : i in [0:names.size] do
        if wanted i then
          let before := (← get).records
          for c in env.header.moduleData[i]!.constNames.qsort Name.lt do
            dumpConstant c
          perModule := perModule.set! i ((← get).records - before)
    | some targets =>
      for c in targets do
        unless env.contains c do
          throw <| IO.userError s!"unknown constant {c}"
        dumpConstant c
    for h : i in [0:names.size] do
      let data := env.header.moduleData[i]!
      modules.put s!"\{\"constants\":{data.constNames.size},\"imports\":{arr (data.imports.map importJson)},\"index\":{i},\"isModule\":{boolJson data.isModule},\"module\":{nameJson names[i]},\"records\":{perModule[i]!}}\n"
  ((action.run env).run' {}).run decls |>.run' {}
  decls.flush
  modules.flush

end ShomeiHost
