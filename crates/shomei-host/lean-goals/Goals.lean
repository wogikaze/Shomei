/-
The goals after each tactic of a file, as closed terms (`quality/conformance.md`
of the specification, 証明状態の比較; premise V5).

    lean --run Goals.lean FILE MODULE OUT [name=value]...

The file is elaborated as the module `MODULE` with the options given, and for
each tactic that is written in the file the goals it leaves are written to
`OUT`: each goal with its hypotheses bound (`∀ hypotheses, target`, a `let`
for a hypothesis with a value), in the tables of a lean4export stream, then
one line for the tactic with the place of its syntax, its kind and the terms
of its goals.  A goal with something in it that is not determined yet is
written as `null`.

`LEAN_PATH` locates the modules the file imports, and `ShomeiHost.Out` of the
host tool.
-/
import Lean
import ShomeiHost.Out

open Lean Elab Meta ShomeiHost

/-- The goal with its hypotheses bound.  None when something in it is not
determined (a metavariable), or depends on a hypothesis that is not one. -/
def closedGoal (goal : MVarId) : MetaM (Option Expr) := goal.withContext do
  let mut hypotheses := #[]
  for decl in (← getLCtx) do
    unless decl.isImplementationDetail do
      hypotheses := hypotheses.push decl.toExpr
  let target ← instantiateMVars (← goal.getType)
  let closed ← instantiateMVars (← mkForallFVars hypotheses target (usedLetOnly := false))
  return if closed.hasMVar || closed.hasFVar then none else some closed

structure Step where
  start : Nat
  stop : Nat
  kind : Name
  goals : Array (Option Expr)

/-- The tactics of a tree, each after the tactics inside it: the order in
which they finish. -/
partial def steps (ctx? : Option ContextInfo) (tree : InfoTree) (acc : Array Step) : IO (Array Step) := do
  match tree with
  | .context c t => steps (c.mergeIntoOuter? ctx?) t acc
  | .hole _ => return acc
  | .node info children =>
    let inner := info.updateContext? ctx?
    let mut acc := acc
    for child in children do
      acc ← steps inner child acc
    match ctx?, info with
    | some ctx, .ofTacticInfo ti =>
      let (some start, some stop) := (ti.stx.getPos? true, ti.stx.getTailPos? true) | return acc
      let goals ←
        try
          let after : ContextInfo := { ctx with mctx := ti.mctxAfter }
          after.runMetaM {} (ti.goalsAfter.toArray.mapM closedGoal)
        catch _ =>
          pure (ti.goalsAfter.toArray.map fun _ => none)
      return acc.push { start := start.byteIdx, stop := stop.byteIdx, kind := ti.stx.getKind, goals }
    | _, _ => return acc

/-- An option given as `name=value`: `true`, `false`, a number, or a string. -/
def withOption (opts : Options) (text : String) : Options :=
  match text.splitOn "=" with
  | [name, value] =>
    let name := (if name.startsWith "weak." then (name.drop 5).toString else name).toName
    if value == "true" then opts.set name true
    else if value == "false" then opts.set name false
    else match value.toNat? with
      | some n => opts.set name n
      | none => opts.set name value
  | _ => opts

unsafe def main (args : List String) : IO UInt32 := do
  let file :: module :: out :: options := args
    | IO.eprintln "usage: lean --run Goals.lean FILE MODULE OUT [name=value]..."; return 64
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let opts := options.foldl withOption {}
  let input ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext input file
  let opts := Lean.internal.cmdlineSnapshots.setIfNotSet opts true
  let opts := Elab.async.setIfNotSet opts true
  let setup stx := do
    return .ok { imports := stx.imports, isModule := stx.isModule, mainModuleName := module.toName, opts, trustLevel := 0, plugins := #[] }
  let snap ← Language.Lean.process setup none { inputCtx with }
  let snaps := Language.toSnapshotTree snap
  let trees := snaps.getAll.flatMap (match ·.infoTree? with | some t => #[t] | _ => #[])
  let mut all := #[]
  for tree in trees do
    all ← steps none tree all
  let sink ← Sink.create out
  let write : TablesM Unit := do
    for step in all do
      let mut goals := #[]
      for goal in step.goals do
        match goal with
        | some e => goals := goals.push (toString (← dumpExpr e))
        | none => goals := goals.push "null"
      emit s!"\{\"step\":\{\"start\":{step.start},\"stop\":{step.stop},\"kind\":{nameJson step.kind},\"goals\":{arr goals}}}"
  (write.run sink).run' {}
  sink.flush
  return 0
