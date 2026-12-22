/-
The host tool of Shomei: a program that runs on the host's Lean and writes
what Shomei takes from it (`architecture/environment-import.md` of the
specification).

    shomei-host decls --out DECLS --modules MODULES [--statements] [--only M,M,...] [--names FILE] ROOT...
    shomei-host aux --out AUX [--level exported|private] [--only M,M,...] ROOT...
    shomei-host parser --out FILE ROOT...
    shomei-host elab-meta --out DIR [--only M,M,...] ROOT...

`ROOT...` are module names; the commands cover their import closure.
`--roots FILE` adds the modules listed in `FILE` (one JSON array of name
components per line) to the roots.
`--statements` writes theorems without their proofs.
`--axioms FILE` writes the axioms each constant depends on.
`--only` restricts what is written to the listed modules.
`--names FILE` restricts `decls` to the constants listed in `FILE` (one JSON
array of name components per line) and what they depend on.
`LEAN_PATH` locates the modules, as for `lean`.
-/
import ShomeiHost

open Lean ShomeiHost

structure Args where
  out : Option String := none
  modules : Option String := none
  level : String := "exported"
  only : Option NameSet := none
  names : Option String := none
  rootsFile : Option String := none
  statements : Bool := false
  axioms : Option String := none
  roots : Array Name := #[]

def parseArgs : List String → Args → Except String Args
  | [], a => pure a
  | "--out" :: v :: rest, a => parseArgs rest { a with out := some v }
  | "--modules" :: v :: rest, a => parseArgs rest { a with modules := some v }
  | "--level" :: v :: rest, a => parseArgs rest { a with level := v }
  | "--names" :: v :: rest, a => parseArgs rest { a with names := some v }
  | "--roots" :: v :: rest, a => parseArgs rest { a with rootsFile := some v }
  | "--statements" :: rest, a => parseArgs rest { a with statements := true }
  | "--axioms" :: v :: rest, a => parseArgs rest { a with axioms := some v }
  | "--only" :: v :: rest, a =>
    let names := (v.splitOn ",").filter (· ≠ "") |>.map String.toName
    parseArgs rest { a with only := some (names.foldl (·.insert ·) {}) }
  | arg :: rest, a =>
    if arg.startsWith "--" then .error s!"unknown option {arg}"
    else parseArgs rest { a with roots := a.roots.push arg.toName }

def usage : String :=
  "usage: shomei-host decls --out DECLS --modules MODULES [--statements] [--axioms FILE] [--only M,...] [--names FILE] [--roots FILE] ROOT...\n" ++
  "       shomei-host aux --out AUX [--level exported|private] [--only M,...] [--roots FILE] ROOT...\n" ++
  "       shomei-host parser --out FILE [--roots FILE] ROOT...\n" ++
  "       shomei-host elab-meta --out DIR [--only M,...] [--roots FILE] ROOT..."

unsafe def run (command : String) (args : Args) : IO UInt32 := do
  let args ← match args.rootsFile with
    | some file => pure { args with roots := args.roots ++ (← readNames file) }
    | none => pure args
  if args.roots.isEmpty then
    IO.eprintln usage
    return 64
  initSearchPath (← findSysroot)
  match command with
  | "decls" =>
    let (some out, some modules) := (args.out, args.modules)
      | IO.eprintln usage; return 64
    -- Every module in full: private declarations, bodies and proofs.
    let imports := args.roots.map fun m => { module := m, importAll := true : Import }
    let env ← importModules imports {} (loadExts := false)
    let targets ← args.names.mapM readNames
    exportDecls env out modules args.only targets args.statements (args.axioms.map System.FilePath.mk)
    return 0
  | "aux" =>
    let some out := args.out
      | IO.eprintln usage; return 64
    let level ← match args.level with
      | "exported" => pure OLeanLevel.exported
      | "private" => pure OLeanLevel.private
      | other => IO.eprintln s!"unknown level {other}"; return 64
    enableInitializersExecution
    let imports := args.roots.map fun m => { module := m, importAll := level == .private : Import }
    let env ← importModules imports {} (loadExts := true) (level := level)
    let ctx : Core.Context := { fileName := "<shomei-host>", fileMap := default }
    discard <| (exportAux env out args.only).toIO ctx { env }
    return 0
  | "parser" =>
    let some out := args.out
      | IO.eprintln usage; return 64
    -- The entries of the parser extension are read from the module data;
    -- no extension state is built.
    let imports := args.roots.map fun m => { module := m, importAll := true : Import }
    let env ← importModules imports {} (loadExts := false)
    exportParser env out
    return 0
  | "elab-meta" =>
    let some out := args.out
      | IO.eprintln usage; return 64
    -- Every module in full, with the states of its extensions.
    enableInitializersExecution
    let imports := args.roots.map fun m => { module := m, importAll := true : Import }
    let env ← importModules imports {} (loadExts := true)
    ElabMeta.exportElabMeta env out args.only
    return 0
  | _ =>
    IO.eprintln usage
    return 64

unsafe def main (argv : List String) : IO UInt32 := do
  match argv with
  | command :: rest =>
    match parseArgs rest {} with
    | .ok args =>
      try
        run command args
      catch e =>
        IO.eprintln s!"shomei-host: {e}"
        return 1
    | .error e =>
      IO.eprintln s!"shomei-host: {e}\n{usage}"
      return 64
  | [] =>
    IO.eprintln usage
    return 64
