/-
The errors of a file, by place: which of its declarations the official Lean
turns down (`quality/conformance.md` of the specification, 証明破壊).

    lean --run Verdicts.lean FILE MODULE OUT [name=value]...

The file is elaborated as the module `MODULE` with the options given, and the
place of each error is written to `OUT`, one line `LINE COLUMN MESSAGE` (the line
from 1, the column in characters from 0, the message on one line) for each.  A file without errors gives an
empty `OUT`.

`LEAN_PATH` locates the modules the file imports.
-/
import Lean

open Lean Elab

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
    | IO.eprintln "usage: lean --run Verdicts.lean FILE MODULE OUT [name=value]..."; return 64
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
  let mut lines := #[]
  for s in snaps.getAll do
    for msg in s.diagnostics.msgLog.toList do
      if msg.severity matches .error then
        let text := ((← msg.data.toString).replace "\n" " ").take 400
        lines := lines.push s!"{msg.pos.line} {msg.pos.column} {text}"
  IO.FS.writeFile out (String.intercalate "\n" lines.toList ++ (if lines.isEmpty then "" else "\n"))
  return 0
