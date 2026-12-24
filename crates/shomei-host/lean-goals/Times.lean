/-
The time the official Lean takes for each command of a file
(`quality/performance.md` of the specification, 自力率の時間の重み).

    lean --run Times.lean FILE MODULE OUT [name=value]...

The file is elaborated as the module `MODULE` with the options given, one
command after the other on one thread, theorems and their checks by the kernel
among it (`Elab.async` off), without linters: they are no part of what a proof
costs.  `OUT` gets one line for each command: where it begins and ends (bytes),
the processor time and the wall-clock time it took, in nanoseconds; and before
them one line `header` with the two times of the imports.

The system brings a thread's processor time up to date at its ticks, so that a
short command's time is right on the average only.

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

/-- The processor time and the wall-clock time now, in nanoseconds. -/
def now : IO (Nat × Nat) := do
  let line ← IO.FS.readFile "/proc/thread-self/schedstat"
  return ((line.splitOn " ").headD "" |>.toNat?.getD 0, ← IO.monoNanosNow)

partial def commands (sink : IO.FS.Handle) : Frontend.FrontendM Unit := do
  let start := (← Frontend.getParserState).pos
  let (cpu, wall) ← now
  let done ← Frontend.processCommand
  let (cpu', wall') ← now
  sink.putStrLn s!"{start.byteIdx} {(← Frontend.getParserState).pos.byteIdx} {cpu' - cpu} {wall' - wall}"
  unless done do commands sink

unsafe def main (args : List String) : IO UInt32 := do
  let file :: module :: out :: options := args
    | IO.eprintln "usage: lean --run Times.lean FILE MODULE OUT [name=value]..."; return 64
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let opts := Elab.async.set (options.foldl withOption {}) false
  let input ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext input file
  let sink ← IO.FS.Handle.mk out .write
  let (cpu, wall) ← now
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header opts messages inputCtx (mainModule := module.toName)
  let (cpu', wall') ← now
  sink.putStrLn s!"header {cpu' - cpu} {wall' - wall}"
  if messages.hasErrors then
    IO.eprintln "the imports of the file are not there"; return 1
  Command.lintersRef.set #[]
  let state := Command.mkState env messages opts
  let _ ← ((commands sink).run { inputCtx }).run { commandState := state, parserState, cmdPos := parserState.pos }
  sink.flush
  return 0
