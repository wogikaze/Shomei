/-
What the elaborator needs beyond the declarations: which constants a module
shows to its importers, and the entries of the environment extensions
(instances, simp sets, reducibility, classes, structures, ...), each tagged
with the module that registered it.

Every line is a JSON object whose `k` field names its kind.  Names are JSON
arrays of components.
-/
import ShomeiHost.Out

open Lean Meta

namespace ShomeiHost

def keyJson : DiscrTree.Key → String
  | .star => "\"*\""
  | .other => "\"other\""
  | .arrow => "\"arrow\""
  | .const n arity => s!"[\"const\",{nameJson n},{arity}]"
  | .fvar id arity => s!"[\"fvar\",{nameJson id.name},{arity}]"
  | .lit (.natVal n) => s!"[\"nat\",\"{n}\"]"
  | .lit (.strVal s) => s!"[\"str\",{str s}]"
  | .proj s i arity => s!"[\"proj\",{nameJson s},{i},{arity}]"

def keysJson (keys : Array DiscrTree.Key) : String :=
  arr (keys.map keyJson)

def namesJson (ns : Array Name) : String :=
  arr (ns.map nameJson)

def natsJson (ns : Array Nat) : String :=
  arr (ns.map toString)

/-- `null` for a global entry, the namespace for a scoped one. -/
def scopeOf {α : Type} : ScopedEnvExtension.Entry α → String × α
  | .global a => ("null", a)
  | .scoped ns a => (nameJson ns, a)

def kindCode : ConstantInfo → String
  | .axiomInfo _ => "a"
  | .defnInfo _ => "d"
  | .thmInfo _ => "t"
  | .opaqueInfo _ => "o"
  | .quotInfo _ => "q"
  | .inductInfo _ => "i"
  | .ctorInfo _ => "c"
  | .recInfo _ => "r"

def reducibilityJson : ReducibilityStatus → String
  | .reducible => "\"reducible\""
  | .semireducible => "\"semireducible\""
  | .irreducible => "\"irreducible\""
  | .implicitReducible => "\"implicitReducible\""
  | .instanceReducible => "\"instanceReducible\""

def binderInfoCode : BinderInfo → String
  | .default => "\"default\""
  | .implicit => "\"implicit\""
  | .strictImplicit => "\"strictImplicit\""
  | .instImplicit => "\"instImplicit\""

/-- A term that is a constant applied to its own universe parameters is
written as the constant's name; other terms are not supported yet and are
written as `null`, which the reader treats as an entry it cannot use. -/
def constOrNull (e : Expr) : String :=
  match e with
  | .const n _ => nameJson n
  | _ => "null"

def simpEntryJson (set : Name) (m : Nat) (entry : ScopedEnvExtension.Entry SimpEntry) : String :=
  let (scope, e) := scopeOf entry
  let head := s!"\"k\":\"simp\",\"m\":{m},\"scope\":{scope},\"set\":{nameJson set}"
  match e with
  | .thm t =>
    let origin := match t.origin with
      | .decl n post inv => s!"\{\"decl\":{nameJson n},\"inv\":{boolJson inv},\"post\":{boolJson post}}"
      | .other n => s!"\{\"other\":{nameJson n}}"
      | .fvar _ | .stx .. => "null"
    s!"\{{head},\"e\":\"thm\",\"backwardRfl\":{boolJson t.backwardRfl},\"keys\":{keysJson t.keys},\"lparams\":{namesJson t.levelParams},\"origin\":{origin},\"perm\":{boolJson t.perm},\"post\":{boolJson t.post},\"prio\":{t.priority},\"proof\":{constOrNull t.proof},\"rfl\":{boolJson t.rfl}}"
  | .toUnfold n => s!"\{{head},\"e\":\"unfold\",\"decl\":{nameJson n}}"
  | .toUnfoldThms n thms => s!"\{{head},\"e\":\"unfoldThms\",\"decl\":{nameJson n},\"thms\":{namesJson thms}}"

private unsafe def rawEntriesImpl (data : ModuleData) (ext : Name) (α : Type) : Array α :=
  match data.entries.find? (·.1 == ext) with
  | some (_, entries) => entries.map unsafeCast
  | none => #[]

/-- The entries a module saved for the extension named `ext`, read as `α`.
For extensions whose handle is private to Lean; `α` must be the type of the
extension's exported entries. -/
@[implemented_by rawEntriesImpl]
def rawEntries (_data : ModuleData) (_ext : Name) (α : Type) : Array α := #[]

/-- The name under which Lean saves the entries of its namespace registry
(the extension is private to `Lean.Namespace`). -/
def namespacesExtName : Name :=
  (Name.mkNum (`_private ++ `Lean.Namespace) 0) ++ `Lean.namespacesExt

/--
Write the auxiliary information of the import closure of the loaded
environment.  The environment decides the view: loaded at the exported level
it holds what importers see, loaded at the private level what `import all`
sees.
-/
def exportAux (env : Environment) (path : System.FilePath) (only : Option NameSet) : CoreM Unit := do
  let out ← Sink.create path
  let names := env.header.moduleNames
  let simpSets := (← simpExtensionMapRef.get).toArray.qsort fun a b => a.1.lt b.1
  for h : i in [0:names.size] do
    let data := env.header.moduleData[i]!
    out.put s!"\{\"k\":\"module\",\"imports\":{arr (data.imports.map fun imp => s!"\{\"all\":{boolJson imp.importAll},\"exported\":{boolJson imp.isExported},\"meta\":{boolJson imp.isMeta},\"module\":{nameJson imp.module}}")},\"index\":{i},\"isModule\":{boolJson data.isModule},\"module\":{nameJson names[i]}}\n"
    if !only.all (·.contains names[i]) then
      continue
    let idx : ModuleIdx := i
    -- The constants in this view, with their kinds: a definition whose body
    -- is not exposed and a theorem appear as axioms to importers.
    let order := (Array.range data.constNames.size).qsort fun a b => data.constNames[a]!.lt data.constNames[b]!
    let consts := order.map fun j => nameJson data.constNames[j]!
    let kinds := String.join (order.map fun j => kindCode data.constants[j]!).toList
    out.put s!"\{\"k\":\"consts\",\"kinds\":{str kinds},\"m\":{i},\"names\":{arr consts}}\n"
    -- Constants that exist for metaprograms only (`meta def`, declarations
    -- of a `meta section`).
    let metas := order.filterMap fun j =>
      if isMarkedMeta env data.constNames[j]! then some (nameJson data.constNames[j]!) else none
    unless metas.isEmpty do
      out.put s!"\{\"k\":\"meta\",\"m\":{i},\"names\":{arr metas}}\n"
    for entry in instanceExtension.ext.getModuleEntries env idx do
      let (scope, e) := scopeOf entry
      let some name := e.globalName? | continue
      out.put s!"\{\"k\":\"inst\",\"keys\":{keysJson e.keys},\"m\":{i},\"name\":{nameJson name},\"prio\":{e.priority},\"scope\":{scope},\"synthOrder\":{natsJson e.synthOrder}}\n"
    for e in defaultInstanceExtension.getModuleEntries env idx do
      out.put s!"\{\"k\":\"defaultInst\",\"class\":{nameJson e.className},\"inst\":{nameJson e.instanceName},\"m\":{i},\"prio\":{e.priority}}\n"
    for (set, ext) in simpSets do
      for entry in ext.ext.getModuleEntries env idx do
        out.put (simpEntryJson set i entry ++ "\n")
    for e in classExtension.getModuleEntries env idx do
      out.put s!"\{\"k\":\"class\",\"m\":{i},\"name\":{nameJson e.name},\"outParams\":{natsJson e.outParams}}\n"
    for n in protectedExt.getModuleEntries env idx do
      out.put s!"\{\"k\":\"protected\",\"m\":{i},\"name\":{nameJson n}}\n"
    for n in rawEntries data namespacesExtName Name do
      out.put s!"\{\"k\":\"namespace\",\"m\":{i},\"name\":{nameJson n}}\n"
    for (short, target) in aliasExtension.getModuleEntries env idx do
      out.put s!"\{\"k\":\"alias\",\"alias\":{nameJson short},\"m\":{i},\"target\":{nameJson target}}\n"
    -- Per-constant information that is looked up by name.
    for j in order do
      let n := data.constNames[j]!
      let status := getReducibilityStatusCore env n
      if status != .semireducible then
        out.put s!"\{\"k\":\"reducibility\",\"m\":{i},\"name\":{nameJson n},\"status\":{reducibilityJson status}}\n"
      if let some info := getStructureInfo? env n then
        let fields := info.fieldInfo.map fun f =>
          s!"\{\"binderInfo\":{binderInfoCode f.binderInfo},\"name\":{nameJson f.fieldName},\"proj\":{nameJson f.projFn},\"subobject\":{match f.subobject? with | some s => nameJson s | none => "null"}}"
        let parents := info.parentInfo.map fun p =>
          s!"\{\"proj\":{nameJson p.projFn},\"struct\":{nameJson p.structName},\"subobject\":{boolJson p.subobject}}"
        out.put s!"\{\"k\":\"structure\",\"fieldNames\":{namesJson info.fieldNames},\"fields\":{arr fields},\"m\":{i},\"name\":{nameJson n},\"parents\":{arr parents}}\n"
  out.flush

end ShomeiHost
