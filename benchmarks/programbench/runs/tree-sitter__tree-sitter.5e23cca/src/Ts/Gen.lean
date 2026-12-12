import Ts.Types
import Ts.Native
import Ts.Ver
import Ts.Emit
import Ts.LR
namespace Ts.Gen
open Ts.Types

def wrap (name : String) (j : J) : J := .obj [(name,j)]
def fail (c : Ctx) (msg : String) (j : J) : Out :=
  if c.has "json" || c.has "json-summary" then {code := 1, stderr := j.pretty ++ "\n"}
  else error ("Error when generating parser\n\nCaused by:\n    " ++ msg.replace "\n" "\n    ")

def panicMsg (source msg : String) : Out :=
  {code := 101, stderr := "\nthread 'main' (7) panicked at crates/" ++ source ++ ":\n" ++ msg ++
    "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"}

def ioMsg (path err : String) := wrap "IO" (.obj [("error",.str err),("path",.str path)])

def jsError (c : Ctx) (path : String) : Out :=
  let bad := fun m j => fail c ("Failed to load grammar.js -- " ++ m)
    (wrap "LoadGrammarFile" (wrap "LoadJSGrammarFile" j))
  let rt := c.get "js-runtime" (c.getenv "TREE_SITTER_JS_RUNTIME" "node")
  let base := ((rt.splitOn "/").getLast?).getD ""
  if !(c.exists path) then bad (enoent ++ " (" ++ path ++ ")") (ioMsg path enoent)
  else if base == "false" then bad ("`" ++ rt ++ "` process exited with status 1")
    (wrap "JSRuntimeExit" (.obj [("runtime",.str rt),("code",.num "1")]))
  else if ["echo","true"].contains base then
    let m := "EOF while parsing a value at line 1 column 0"
    bad ("Failed to serialze grammar JSON -- " ++ m) (wrap "Serialzation" (.str m))
  else if rt == "native" then
    let m := "Message: expecting ';'\nStack:     at grammar.js:1:1\n\nType: SyntaxError"
    bad ("QuickJS error: " ++ m) (wrap "QuickJS" (.str m))
  else bad ("Failed to run `" ++ rt ++ "` -- " ++ enoent)
    (wrap "JSRuntimeSpawn" (.obj [("runtime",.str rt),("error",.str enoent)]))

def typ (j : J) := j.string "type"
def nameOf (j : J) := j.string "name"
def content (j : J) := j.get "content"
def members (j : J) := (j.get "members").items

def walk : Nat → J → List J
  | 0, _ => []
  | n+1, j => j :: ((members j).flatMap (walk n) ++
      if j.has "content" then walk n (content j) else [])

def variants := ["ALIAS","BLANK","STRING","PATTERN","SYMBOL","CHOICE","FIELD","SEQ","REPEAT",
  "REPEAT1","PREC_DYNAMIC","PREC_LEFT","PREC_RIGHT","PREC","TOKEN","IMMEDIATE_TOKEN","RESERVED"]

def invalidType (j : J) : String := "invalid type: " ++ match j with
  | .str s => "string " ++ quote s
  | .num n => "integer `" ++ n ++ "`"
  | .bool b => "boolean `" ++ toString b ++ "`"
  | .arr _ => "sequence"
  | .obj _ => "map"
  | .null => "null"

def missing (s : String) := "missing field `" ++ s ++ "`"

def checkRule (j : J) : Option String := do
  let .obj _ := j | return invalidType j ++ ", expected internally tagged enum RuleJSON"
  let t := typ j
  if !j.has "type" then return missing "type"
  if !variants.contains t then
    return "unknown variant `" ++ t ++ "`, expected one of `" ++ String.intercalate "`, `" variants ++ "`"
  let req := match t with
    | "STRING" | "PATTERN" => ["value"]
    | "CHOICE" | "SEQ" => ["members"]
    | "SYMBOL" => ["name"]
    | "FIELD" => ["name","content"]
    | "ALIAS" => ["content","named","value"]
    | "BLANK" => []
    | t => if t.startsWith "PREC" then ["value","content"] else ["content"]
  let k ← req.find? (!j.has ·)
  return missing k

def location (s : String) :=
  let ls := s.splitOn "\n"
  " at line " ++ toString ls.length ++ " column " ++ toString (ls.getLast?.getD "").utf8ByteSize

def syntaxError (s : String) : String :=
  let xs := skipWS s.toList
  let loc := fun n => location (String.ofList (s.toList.take (s.length - xs.length + n)))
  match xs with
  | [] => "EOF while parsing a value" ++ location s
  | '{'::tail =>
    let ys := skipWS tail
    if ys != [] && ys.head? != some '"' then "key must be a string" ++ loc (2 + tail.length - ys.length)
    else if (trim s).endsWith ":" then "EOF while parsing a value" ++ location s
    else if (trim s).endsWith "}" && (trim (String.ofList (trim s).toList.dropLast)).endsWith "," then
      "trailing comma" ++ location (trim s)
    else "EOF while parsing an object" ++ location s
  | '['::_ => "EOF while parsing a list" ++ location s
  | ch::_ => if ['n','t','f'].contains ch then "expected ident" ++ loc 2 else "expected value" ++ loc 1

def schema (s : String) (j : J) : Option String := do
  let loc := location (trim s)
  if let .arr xs := j then
    return "invalid length " ++ toString xs.length ++ ", expected struct GrammarJSON with 10 elements" ++ loc
  let .obj _ := j | return invalidType j ++ ", expected struct GrammarJSON" ++ loc
  if !j.has "name" then return missing "name" ++ loc
  let .str _ := j.get "name" | return invalidType (j.get "name") ++ ", expected a string" ++ loc
  if !j.has "rules" then return missing "rules" ++ loc
  let .obj rules := j.get "rules" | return invalidType (j.get "rules") ++ ", expected a map" ++ loc
  let all := rules.map Prod.snd ++ (j.get "extras").items ++ (j.get "externals").items
  (all.flatMap (walk 256)).findSome? checkRule

abbrev Ref := String × Bool
structure Span where
  refs : List Ref := []
  multi : Bool := false
  req : Bool := false
  deriving Inhabited

def mergeSpan (choice : Bool) (a b : Span) : Span :=
  { refs := (a.refs ++ b.refs).eraseDups
    multi := a.multi || b.multi || (!choice && !a.refs.isEmpty && !b.refs.isEmpty)
    req := if choice then a.req && b.req else a.req || b.req }

def refJson (r : Ref) : J := .obj [("type",.str r.1),("named",.bool r.2)]
def sortedRefs (xs : List Ref) :=
  J.arr ((xs.eraseDups.mergeSort (fun a b => decide (a.1 ≤ b.1))).map refJson)
def spanJson (s : Span) : J := .obj
  [("multiple",.bool s.multi),("required",.bool s.req),("types", sortedRefs s.refs)]

def symbols (j : J) := ((walk 256 j).filter (typ · == "SYMBOL")).map nameOf
def names (g : J) (k : String) := (g.get k).items.map (·.asStr "")
def hidden (g : J) (k : String) :=
  (k.startsWith "_" || (names g "inline").contains k) && !(names g "supertypes").contains k

-- Measure one field (or unnamed children) through choices, sequences and hidden rules.
def measure (g : J) (wanted : String) : Nat → List String → String → J → Span
  | 0, _, _, _ => {}
  | n+1, seen, field, j =>
    let t := typ j
    let sub := measure g wanted n seen field
    let atom := fun (k : String) (named : Bool) =>
      if wanted == "*" || (field == wanted && (named || field != "")) then
        ({refs := [(k,named)], req := true} : Span) else {}
    match t with
    | "FIELD" => measure g wanted n seen (nameOf j) (content j)
    | "STRING" => atom (j.string "value") false
    | "ALIAS" => atom (j.string "value") ((j.get "named").pretty == "true")
    | "SYMBOL" =>
      let k := nameOf j
      if hidden g k then
        if seen.contains k then {}
        else measure g wanted n (k::seen) field ((g.get "rules").get k)
      else atom k true
    | "SEQ" | "CHOICE" =>
      match members j with
      | [] => {}
      | a::bs => (bs.map sub).foldl (mergeSpan (t == "CHOICE")) (sub a)
    | "REPEAT" | "REPEAT1" =>
      let s := sub (content j)
      {s with multi := !s.refs.isEmpty, req := t == "REPEAT1" && s.req}
    | "TOKEN" | "IMMEDIATE_TOKEN" =>
      if typ (content j) == "STRING" then sub (content j) else {}
    | _ => if j.has "content" then sub (content j) else {}

def reach (rules : J) : Nat → List String → List String
  | 0, ks => ks
  | n+1, ks =>
    let next := (ks ++ ks.flatMap fun k => symbols (rules.get k)).eraseDups
    if next.length == ks.length then ks else reach rules n next

def leaf (j : J) := ["STRING","PATTERN","TOKEN","IMMEDIATE_TOKEN"].contains (typ j)

def buildNode (g : J) (fields : List String) (k root : String) (extra : Bool) : J :=
  let j := (g.get "rules").get k
  let base := refJson (k,true)
  let base := if k == root then base.set "root" (.bool true) else base
  let base := if extra then base.set "extra" (.bool true) else base
  if (names g "supertypes").contains k then
    base.set "subtypes" (sortedRefs (measure g "*" 128 [] "" j).refs)
  else
    let vals := fields.filterMap fun key =>
      let s := measure g key 128 [] "" j
      if s.refs.isEmpty then none else some (key,spanJson s)
    let b := base.set "fields" (.obj vals)
    let s := measure g "" 128 [] "" j
    if s.refs.isEmpty then b else b.set "children" (spanJson s)

def nodeTypes (g : J) (root : String) (used extra : List String) : J := Id.run do
  let rules := g.get "rules"
  let all := used.flatMap fun k => walk 256 (rules.get k)
  let fs := (((all.filter (typ · == "FIELD")).map nameOf).eraseDups).mergeSort (· ≤ ·)
  let mut leaves : List Ref := []
  let mut nodes : List J := []
  let mut supers : List J := []
  for k in used.mergeSort (· ≤ ·) do
    let j := rules.get k
    let isLeaf := k != root && !(names g "supertypes").contains k && (leaf j || !rules.has k) &&
      !(typ j == "STRING" && (all.filter fun x => typ x == "STRING" && x.string "value" == j.string "value").length > 1)
    if !hidden g k then
      if isLeaf then leaves := (k,true) :: leaves
      else
        let node := buildNode g fs k root (extra.contains k)
        if node.has "subtypes" then supers := node :: supers else nodes := node :: nodes
    if !isLeaf || hidden g k then
      let refs := (measure g "*" 128 [] "" j).refs
      leaves := refs.filter (fun r => !r.2 || !used.contains r.1) ++ leaves
  let ls := (sortedRefs leaves).items.map fun r =>
    if extra.contains (typ r) then r.set "extra" (.bool true) else r
  return .arr (supers.reverse ++ nodes.reverse ++ ls)

def nullable : Nat → J → Bool
  | 0, _ => false
  | n+1, j =>
    match typ j with
    | "REPEAT" | "BLANK" => true
    | "CHOICE" => (members j).any (nullable n)
    | "SEQ" => (members j).all (nullable n)
    | _ => j.has "content" && nullable n (content j)

def checkPrepared (c : Ctx) (g : J) (root : String) (used : List String) : Option Out := do
  let rules := g.get "rules"
  let ext := (g.get "externals").items.map nameOf
  let bad := fun m k j => fail c m (wrap "Prepare" (wrap k j))
  if root.startsWith "_" then
    return bad "A grammar's start rule must be visible." "InternSymbols" (.str "HiddenStartRule")
  let refs := (rules.fields.map Prod.snd ++ (g.get "extras").items).flatMap symbols
  if let some k := refs.find? (fun k => !(rules.has k || ext.contains k)) then
    return bad ("Undefined symbol `" ++ k ++ "`") "InternSymbols" (wrap "Undefined" (.str k))
  let word := g.string "word"
  if word != "" && !rules.has word then
    return bad ("Undefined symbol `" ++ word ++ "` as grammar's word token") "InternSymbols"
      (wrap "UndefinedWordToken" (.str word))
  for k in used do
    let j := rules.get k
    let empty := fun x => "The rule `" ++ x ++ "` matches the empty string.\n"
    let explanation := "Tree-sitter does not support syntactic rules that match the empty string\nunless they are used only as the grammar's start rule.\n"
    if k != root && nullable 256 j then
      return bad (empty k ++ "\n" ++ explanation) "FlattenGrammar" (wrap "EmptyString" (.str k))
    if leaf j && (names g "inline").contains k then
      return bad ("Token `" ++ k ++ "` cannot be inlined") "ProcessInlines" (wrap "Token" (.str k))
    for a in walk 256 j do
      let value := a.string "value"
      let label := if k == root || !leaf j then k ++ "_token1" else k
      if typ a == "STRING" && value == "" then
        return bad (empty "" ++ explanation) "ExpandTokens" (wrap "EmptyString" (.str ""))
      if typ a == "PATTERN" && (value.startsWith "[" && !value.contains "]" || value == "(") then
        let m := "regex parse error:\n    " ++ value ++ "\n    ^\nerror: unclosed " ++
          (if value == "(" then "group" else "character class")
        return bad ("Error processing rule " ++ label ++ ": Grammar error: Unexpected rule Parse(" ++ quote m ++ ")\n")
          "ExpandTokens" (wrap "Processing" (.obj [("rule",.str label),("error",wrap "Parse" (.str m))]))
  none

def compileGrammar (c : Ctx) (src dir : String) (abi : Nat) : Out := Id.run do
  let serial := fun msg => fail c msg (wrap "ParseGrammar" (wrap "Serialization" (.str msg)))
  let some g := parseJson src | return serial (syntaxError src)
  if let some msg := schema src g then return serial msg
  let mut warn := ""
  if !c.has "no-parser" then
    if let some raw := c.read "tree-sitter.json" then
      if let .error why := Ver.findSlot raw "versionRoot" then
        let msg := "Failed to parse `" ++ c.abs "tree-sitter.json" ++ "` -- " ++ why
        return fail c msg (wrap "ParseVersion" (wrap "JSON" (.str msg)))
    if abi >= 15 && !c.exists "tree-sitter.json" then
      warn := warning ("No `tree-sitter.json` file found in your grammar, this file is required to generate with ABI " ++
        toString abi ++ ". Using ABI version 14 instead.\nThis file can be set up with `tree-sitter init`. For more information, see https://tree-sitter.github.io/tree-sitter/cli/init.")
    else if abi < 14 || abi > 15 then
      return fail c ("This version of Tree-sitter can only generate parsers with ABI version 14 - 15, not " ++ toString abi)
        (wrap "Render" (wrap "ABI" (.num (toString abi))))
  let withWarning := fun (o : Out) => {o with stderr := warn ++ o.stderr}
  let rules := g.get "rules"
  let some (root,_) := rules.fields.head? | return withWarning <| panicMsg "generate/src/prepare_grammar/intern_symbols.rs:30:49" "index out of bounds: the len is 0 but the index is 0"
  let extra := (g.get "extras").items.flatMap symbols
  let used := reach rules (rules.fields.length + 1) (root::extra)
  if let some out := checkPrepared c g root used then return withWarning out
  if !c.has "no-parser" then
    warn := warn ++ Emit.report c (Emit.analyze g root)
  let generated := if c.has "no-parser" then [] else LR.generate c g root dir (if c.exists "tree-sitter.json" then abi else 14)
  if c.has "build" then warn := warn ++ warning "--build is deprecated, use the `build` command"
  return {stderr := warn, writes := [(join dir "node-types.json", (nodeTypes g root used extra).pretty)] ++ generated}

def generate (c : Ctx) (abi : Nat) : Out := Id.run do
  let p := c.paths.headD (c.abs "grammar.js")
  if !c.exists p then
    if c.paths.isEmpty then return jsError c p
    return {jsError c (join p "grammar.js") with dirs := [p]}
  let file := (p.splitOn "/").getLast?.getD ""
  if c.isDir p || !(String.ofList (file.toList.drop 1)).contains "." then
    return fail c "Path to a grammar file with `.js` or `.json` extension is required"
      (wrap "LoadGrammarFile" (.str "InvalidPath"))
  let js := p.endsWith ".js"
  if js && c.get "js-runtime" (c.getenv "TREE_SITTER_JS_RUNTIME" "node") != "native" then return jsError c p
  if !js && !p.endsWith ".json" then
    return fail c ("Unknown grammar file extension: " ++ quote p)
      (wrap "LoadGrammarFile" (wrap "FileExtension" (.str p)))
  let dir := c.get "output" (c.abs "src")
  if (c.read dir).isSome then
    let m := "File exists (os error 17)"
    return fail c (m ++ " (" ++ dir ++ ")") (ioMsg dir m)
  let mut src := (c.read p).getD ""
  if js then
    match Native.convert c src with
    | .error e =>
      if c.has "json" || c.has "json-summary" then
        if let [_,message] := e.stderr.splitOn "QuickJS error: " then
          let m := ((message.dropEnd 1).toString).replace "\n    " "\n"
          return fail c "" (wrap "LoadGrammarFile" (wrap "LoadJSGrammarFile" (wrap "QuickJS" (.str m))))
      return e
    | .ok j => src := j
  let out := compileGrammar c src dir abi
  let copies := if file == "grammar.json" then [] else [(join dir "grammar.json",src)]
  return {out with writes := copies ++ out.writes, dirs := [dir]}

def run (c : Ctx) : Out := Id.run do
  let version := c.get "abi" (c.getenv "TREE_SITTER_ABI_VERSION" "15")
  let abi := if version == "latest" then some 15 else version.toNat?
  let some n := abi | return panicMsg "cli/src/main.rs:940:41" ("invalid abi version flag: ParseIntError { kind: " ++
    (if version == "" then "Empty" else "InvalidDigit") ++ " }")
  let out := generate c n
  return if c.has "json" then {out with stderr := warning "--json is deprecated, use --json-summary instead" ++ out.stderr}
  else out

end Ts.Gen
