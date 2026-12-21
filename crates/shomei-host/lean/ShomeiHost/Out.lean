/-
The output side of the host tool: buffered lines, names as JSON arrays, and
the tables (names, levels, terms) of a lean4export stream.
-/
import Lean

open Lean

namespace ShomeiHost

/-- A buffered text output. -/
structure Sink where
  handle : IO.FS.Handle
  buffer : IO.Ref String

def Sink.create (path : System.FilePath) : IO Sink := do
  return { handle := ← IO.FS.Handle.mk path .write, buffer := ← IO.mkRef "" }

def Sink.put (s : Sink) (text : String) : IO Unit := do
  let buffered ← s.buffer.modifyGet fun b => let b := b ++ text; (b, b)
  if buffered.utf8ByteSize > 1 <<< 16 then
    s.handle.putStr buffered
    s.buffer.set ""

def Sink.flush (s : Sink) : IO Unit := do
  s.handle.putStr (← s.buffer.modifyGet fun b => (b, ""))
  s.handle.flush

/-- A JSON string literal. -/
def str (s : String) : String :=
  (Json.str s).compress

/-- A name as a JSON array of its components: strings and numbers. -/
partial def nameJson (n : Name) : String :=
  "[" ++ ",".intercalate (go n []) ++ "]"
where
  go : Name → List String → List String
    | .anonymous, acc => acc
    | .str p s, acc => go p (str s :: acc)
    | .num p k, acc => go p (toString k :: acc)

def boolJson (b : Bool) : String :=
  if b then "true" else "false"

def arr (items : Array String) : String :=
  "[" ++ ",".intercalate items.toList ++ "]"

/-- The index tables of one lean4export stream. -/
structure Tables where
  names : Std.HashMap Name Nat := (Std.HashMap.emptyWithCapacity 4096).insert .anonymous 0
  levels : Std.HashMap Level Nat := (Std.HashMap.emptyWithCapacity 256).insert .zero 0
  /-- Terms up to structural equality: binder names and binder information
  are part of the key, unlike in lean4export, which merges terms that differ
  only in those. -/
  exprs : Std.HashMap ExprStructEq Nat := Std.HashMap.emptyWithCapacity 4096

abbrev TablesM := ReaderT Sink (StateRefT Tables IO)

def emit (line : String) : TablesM Unit := do
  (← read).put (line ++ "\n")

partial def dumpName (n : Name) : TablesM Nat := do
  if let some i := (← get).names[n]? then
    return i
  let record ← match n with
    | .anonymous => unreachable!
    | .str p s => pure s!"\"str\":\{\"pre\":{← dumpName p},\"str\":{str s}}"
    | .num p k => pure s!"\"num\":\{\"i\":{k},\"pre\":{← dumpName p}}"
  let i := (← get).names.size
  modify fun t => { t with names := t.names.insert n i }
  emit s!"\{\"in\":{i},{record}}"
  return i

def dumpNames (ns : List Name) : TablesM String := do
  return arr (← ns.toArray.mapM fun n => return toString (← dumpName n))

partial def dumpLevel (u : Level) : TablesM Nat := do
  if let some i := (← get).levels[u]? then
    return i
  let record ← match u with
    | .zero => unreachable!
    | .succ a => pure s!"\"succ\":{← dumpLevel a}"
    | .max a b => pure s!"\"max\":[{← dumpLevel a},{← dumpLevel b}]"
    | .imax a b => pure s!"\"imax\":[{← dumpLevel a},{← dumpLevel b}]"
    | .param n => pure s!"\"param\":{← dumpName n}"
    | .mvar _ => throw <| IO.userError "a level metavariable cannot be exported"
  let i := (← get).levels.size
  modify fun t => { t with levels := t.levels.insert u i }
  emit s!"\{\"il\":{i},{record}}"
  return i

def binderInfoJson : BinderInfo → String
  | .default => "\"default\""
  | .implicit => "\"implicit\""
  | .strictImplicit => "\"strictImplicit\""
  | .instImplicit => "\"instImplicit\""

/-- Write the records of a term and return its index.  Metadata nodes are
skipped, as lean4export does by default. -/
partial def dumpExpr (e : Expr) : TablesM Nat := do
  if let .mdata _ inner := e then
    return ← dumpExpr inner
  if let some i := (← get).exprs[ExprStructEq.mk e]? then
    return i
  -- Keys in alphabetical order, as lean4export writes them: the payload
  -- comes before `ie` for some kinds and after it for the others.
  let (before, payload) ← match e with
    | .bvar i => pure (true, s!"\"bvar\":{i}")
    | .sort u => pure (false, s!"\"sort\":{← dumpLevel u}")
    | .const n us =>
      let n ← dumpName n
      let us ← us.toArray.mapM fun u => return toString (← dumpLevel u)
      pure (true, s!"\"const\":\{\"name\":{n},\"us\":{arr us}}")
    | .app f a =>
      let f ← dumpExpr f
      let a ← dumpExpr a
      pure (true, s!"\"app\":\{\"arg\":{a},\"fn\":{f}}")
    | .lam n t b bi =>
      let t ← dumpExpr t
      let b ← dumpExpr b
      pure (false, s!"\"lam\":\{\"binderInfo\":{binderInfoJson bi},\"body\":{b},\"name\":{← dumpName n},\"type\":{t}}")
    | .forallE n t b bi =>
      let t ← dumpExpr t
      let b ← dumpExpr b
      pure (true, s!"\"forallE\":\{\"binderInfo\":{binderInfoJson bi},\"body\":{b},\"name\":{← dumpName n},\"type\":{t}}")
    | .letE n t v b nondep =>
      let t ← dumpExpr t
      let v ← dumpExpr v
      let b ← dumpExpr b
      pure (false, s!"\"letE\":\{\"body\":{b},\"name\":{← dumpName n},\"nondep\":{boolJson nondep},\"type\":{t},\"value\":{v}}")
    | .lit (.natVal n) => pure (false, s!"\"natVal\":\"{n}\"")
    | .lit (.strVal s) => pure (false, s!"\"strVal\":{str s}")
    | .proj s i x =>
      let x ← dumpExpr x
      pure (false, s!"\"proj\":\{\"idx\":{i},\"struct\":{x},\"typeName\":{← dumpName s}}")
    | .mdata .. => unreachable!
    | .fvar .. | .mvar .. => throw <| IO.userError "an open term cannot be exported"
  let i := (← get).exprs.size
  modify fun t => { t with exprs := t.exprs.insert (ExprStructEq.mk e) i }
  if before then
    emit s!"\{{payload},\"ie\":{i}}"
  else
    emit s!"\{\"ie\":{i},{payload}}"
  return i

/-- A name from a JSON array of its components. -/
def nameOfJson (line : String) : Except String Name := do
  let json ← Json.parse line
  let parts ← json.getArr?
  parts.foldlM (init := Name.anonymous) fun n part =>
    match part with
    | .str s => pure (Name.mkStr n s)
    | .num k => if k.exponent == 0 && k.mantissa ≥ 0 then pure (Name.mkNum n k.mantissa.toNat)
                else throw s!"bad name component {part}"
    | _ => throw s!"bad name component {part}"

def readNames (path : String) : IO (Array Name) := do
  let mut out := #[]
  for line in (← IO.FS.lines path) do
    if line.all Char.isWhitespace then continue
    match nameOfJson line with
    | .ok n => out := out.push n
    | .error e => throw <| IO.userError s!"{path}: {e}"
  return out

end ShomeiHost
