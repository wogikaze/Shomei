/-
The parser state of an environment, for Shomei's parser.

One JSON line with the builtin state (the tokens, node kinds and categories
Lean's own initialization registers, and the initializers that register
parsers, in initialization order), then one line per module of the import
closure with its direct imports and its parser-extension entries: tokens,
node kinds, categories with their declaration and leading-identifier
behavior, and parsers by declaration name with category and priority, each
global or scoped to a namespace.  The parsers themselves are the values of
those declarations, which the declaration export carries.

Adapted from leap's `bench/file-build/ParseExport.lean` (Apache-2.0).
-/
import Lean
import ShomeiHost.Out

open Lean Parser

namespace ShomeiHost

private def behaviorStr : LeadingIdentBehavior → String
  | .default => "default" | .symbol => "symbol" | .both => "both"

private def obj (fields : List (String × String)) : String :=
  "{" ++ ",".intercalate (fields.map fun (k, v) => s!"{str k}:{v}") ++ "}"

private def oleanFields : ParserExtension.OLeanEntry → List (String × String)
  | .token t => [("token", str t)]
  | .kind k => [("kind", nameJson k)]
  | .category c d b => [("category", nameJson c), ("decl", nameJson d), ("behavior", str (behaviorStr b))]
  | .parser c d p => [("parser", nameJson d), ("cat", nameJson c), ("prio", toString p)]

private def entryJson : ScopedEnvExtension.Entry ParserExtension.OLeanEntry → String
  | .global e => obj (oleanFields e)
  | .scoped ns e => obj (oleanFields e ++ [("scoped", nameJson ns)])

/-- A table entry: the category's kinds among the parser's kinds, and its
priority. -/
private def tableEntry (cat : ParserCategory) (pp : Parser × Nat) : String :=
  let ks := (pp.1.info.collectKinds {}).toList.filterMap fun (k, _) =>
    if cat.kinds.contains k then some (nameJson k) else none
  arr #[arr ks.toArray, toString pp.2]

/-- A category's parsing tables in their order: the leading and trailing
tables by token, then the parsers without a first token.  The order decides
ties in `longestMatch`. -/
private def tablesJson (cat : ParserCategory) : String :=
  let t := cat.tables
  let tbl (m : TokenMap (Parser × Nat)) : String :=
    arr <| m.toList.toArray.map fun (tk, ps) => arr #[nameJson tk, arr (ps.toArray.map (tableEntry cat))]
  obj [("leadingTable", tbl t.leadingTable), ("leadingParsers", arr (t.leadingParsers.toArray.map (tableEntry cat))),
    ("trailingTable", tbl t.trailingTable), ("trailingParsers", arr (t.trailingParsers.toArray.map (tableEntry cat)))]

/-- The parser-registering calls Lean's initialization makes. -/
private def registrations : List Name :=
  [``addBuiltinLeadingParser, ``addBuiltinTrailingParser, ``registerAlias, ``registerBuiltinParserAttribute,
    ``registerBuiltinNodeKind, ``registerBuiltinDynamicParserAttribute]

/-- The builtin initializers of `env`'s modules that register parsers, in
initialization order: the modules in import order, each module's
initializers in declaration order. -/
private def initsJson (env : Environment) : String := Id.run do
  let mut out : Array String := #[]
  for i in [0:env.header.moduleNames.size] do
    for (decl, initFn) in builtinInitAttr.ext.getModuleEntries env i do
      let d := if initFn.isAnonymous then decl else initFn
      if let some v := (env.find? d).bind (·.value?) then
        let used := v.getUsedConstants
        if registrations.any used.contains then
          out := out.push (nameJson d)
  return arr out

/-- The builtin state: what Lean's own initialization registers.  It is the
state of the parser extension in an environment that imports nothing. -/
private def builtinJson (empty lean : Environment) : String := Id.run do
  let s := parserExtension.getState empty
  let mut cats : Array String := #[]
  for (c, cat) in s.categories.toList do
    cats := cats.push <| obj [("cat", nameJson c), ("decl", nameJson cat.declName),
      ("behavior", str (behaviorStr cat.behavior)), ("tables", tablesJson cat)]
  return obj [("tokens", arr (s.tokens.values.map str)), ("kinds", arr (s.kinds.toList.toArray.map (nameJson ·.1))),
    ("categories", arr cats), ("inits", initsJson lean)]

/-- Write the parser state of `env` (the modules of its import closure) to
`path`. -/
def exportParser (env : Environment) (path : System.FilePath) : IO Unit := do
  let out ← Sink.create path
  out.put (obj [("builtin", builtinJson (← mkEmptyEnvironment) env)] ++ "\n")
  for i in [0:env.header.moduleNames.size] do
    let entries := parserExtension.ext.getModuleEntries env i
    let imports := env.header.moduleData[i]!.imports.map fun imp =>
      obj [("module", nameJson imp.module), ("exported", boolJson imp.isExported), ("all", boolJson imp.importAll),
        ("meta", boolJson imp.isMeta)]
    out.put (obj [("module", nameJson env.header.moduleNames[i]!), ("imports", arr imports),
      ("entries", arr (entries.map entryJson))] ++ "\n")
  out.flush

end ShomeiHost
