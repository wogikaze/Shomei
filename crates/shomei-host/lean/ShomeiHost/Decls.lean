/-
Declarations as lean4export 3.1 records, module by module.

The stream holds every safe constant of the import closure of the given
modules (unsafe and partial ones are left out, as lean4export does), in an
order a kernel can check: modules in import order, and inside a module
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
  /-- Write theorems without their proofs (`"value":null`): what an
  elaborator needs of an environment, a fraction of its size.  The result
  is not a lean4export stream a kernel can check. -/
  statements : Bool := false
  /-- For each constant written, the index of its set of axioms in `sets`:
  the axioms it depends on through everything it mentions, proofs included. -/
  axiomsOf : Std.HashMap Name Nat := {}
  sets : Array (Array Name) := #[#[]]
  setIds : Std.HashMap (Array Name) Nat := (Std.HashMap.emptyWithCapacity 64).insert #[] 0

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

/-- The index of a set of axioms (sorted, without repetition). -/
private def internSet (set : Array Name) : DeclM Nat := do
  if let some i := (← get).setIds[set]? then
    return i
  let i := (← get).sets.size
  modify fun s => { s with sets := s.sets.push set, setIds := s.setIds.insert set i }
  return i

/-- Record the axioms of the constants `names`, declared together: the
axioms of everything `terms` mention, and `names` themselves when they are
axioms. -/
private def recordAxioms (names : List Name) (own : List Name) (terms : List Expr) : DeclM Unit := do
  let st ← get
  let mut ids : Array Nat := #[]
  for e in terms do
    for c in e.getUsedConstants do
      if let some i := st.axiomsOf[c]? then
        unless i == 0 || ids.contains i do ids := ids.push i
  let mut set : Array Name := own.toArray
  for i in ids do
    for a in st.sets[i]! do
      unless set.contains a do set := set.push a
  let id ← if own.isEmpty && ids.size == 1 then pure ids[0]! else internSet (set.qsort Name.lt)
  modify fun s => { s with axiomsOf := names.foldl (·.insert · id) s.axiomsOf }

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
  recordAxioms own [] (types.map (·.type) ++ ctors.map (·.type) ++ recs.map (·.type) ++
    recs.flatMap fun r => r.rules.map (·.rhs))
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
  -- Like lean4export, leave out what the kernel does not vouch for: unsafe
  -- and partial constants.  No safe constant mentions one.
  if info.isUnsafe || info.isPartial then
    modify fun s => { s with visited := s.visited.insert c }
    return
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
    recordAxioms [c] [c] [v.type]
    let (lparams, name, type) ← constVal v.toConstantVal
    record s!"\{\"axiom\":\{\"isUnsafe\":{boolJson v.isUnsafe},\"levelParams\":{lparams},\"name\":{name},\"type\":{type}}}"
  | .defnInfo v =>
    modify fun s => { s with visited := s.visited.insert c }
    dumpDeps v.type
    dumpDeps v.value
    recordAxioms [c] [] [v.type, v.value]
    let (lparams, name, type) ← constVal v.toConstantVal
    let value ← dumpExpr v.value
    let all ← dumpNames v.all
    record s!"\{\"def\":\{\"all\":{all},\"hints\":{hintsJson v.hints},\"levelParams\":{lparams},\"name\":{name},\"safety\":{safetyJson v.safety},\"type\":{type},\"value\":{value}}}"
  | .thmInfo v =>
    modify fun s => { s with visited := s.visited.insert c }
    dumpDeps v.type
    let statements := (← get).statements
    unless statements do dumpDeps v.value
    recordAxioms [c] [] (if statements then [v.type] else [v.type, v.value])
    let (lparams, name, type) ← constVal v.toConstantVal
    let value ← if statements then pure "null" else toString <$> dumpExpr v.value
    let all ← dumpNames v.all
    record s!"\{\"thm\":\{\"all\":{all},\"levelParams\":{lparams},\"name\":{name},\"type\":{type},\"value\":{value}}}"
  | .opaqueInfo v =>
    modify fun s => { s with visited := s.visited.insert c }
    dumpDeps v.type
    dumpDeps v.value
    recordAxioms [c] [] [v.type, v.value]
    let (lparams, name, type) ← constVal v.toConstantVal
    let value ← dumpExpr v.value
    let all ← dumpNames v.all
    record s!"\{\"opaque\":\{\"all\":{all},\"isUnsafe\":{boolJson v.isUnsafe},\"levelParams\":{lparams},\"name\":{name},\"type\":{type},\"value\":{value}}}"
  | .quotInfo _ =>
    -- The four constants of the quotient are one declaration to the
    -- kernel: they are written together, in the order it adds them.
    let parts := [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind]
    let env ← read
    let infos ← parts.mapM fun n => match env.find? n with
      | some (.quotInfo v) => pure v
      | _ => throw <| IO.userError s!"{n} is not a quotient constant"
    modify fun s => { s with visited := parts.foldl (·.insert ·) s.visited }
    for v in infos do dumpDeps v.type
    recordAxioms parts [] (infos.map (·.type))
    for v in infos do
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

With `statements`, theorems are written without their proofs.

With `axiomsPath`, the axioms each constant depends on are written there,
one line per module and set of axioms.  The sets are complete only when
every module is written and proofs are followed (no `only`, no
`statements`).
-/
def exportDecls (env : Environment) (declsPath modulesPath : System.FilePath)
    (only : Option NameSet) (targets : Option (Array Name)) (statements : Bool := false)
    (axiomsPath : Option System.FilePath := none) : IO Unit := do
  let decls ← Sink.create declsPath
  let modules ← Sink.create modulesPath
  let axiomsSink ← axiomsPath.mapM Sink.create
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
      if let some axioms := axiomsSink then
        -- The constants of the module that depend on axioms, by set.
        let st ← get
        let mut bySet : Std.HashMap Nat (Array String) := {}
        for c in data.constNames.qsort Name.lt do
          if let some id := st.axiomsOf[c]? then
            if id != 0 then
              bySet := bySet.insert id ((bySet.getD id #[]).push (nameJson c))
        for (id, names) in bySet.toArray.qsort (fun a b => a.1 < b.1) do
          axioms.put s!"\{\"axioms\":{arr (st.sets[id]!.map nameJson)},\"index\":{i},\"names\":{arr names}}\n"
      modules.put s!"\{\"constants\":{data.constNames.size},\"imports\":{arr (data.imports.map importJson)},\"index\":{i},\"isModule\":{boolJson data.isModule},\"module\":{nameJson names[i]},\"records\":{perModule[i]!}}\n"
  ((action.run env).run' { statements }).run decls |>.run' {}
  decls.flush
  modules.flush
  if let some axioms := axiomsSink then axioms.flush

end ShomeiHost
