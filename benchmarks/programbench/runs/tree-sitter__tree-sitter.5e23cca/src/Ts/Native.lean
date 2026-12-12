import Ts.Types
namespace Ts.Native
open Ts.Types

def failure (s : String) := error ("Error when generating parser\n\nCaused by:\n    " ++ s)

def jsErr (msg : String) (stack : List String) (kind := "Error") :=
  failure ("Failed to load grammar.js -- QuickJS error: Message: " ++ msg ++
    "\n    Stack:     at " ++ String.intercalate "\n        at " stack ++ "\n    \n    Type: " ++ kind)

structure Source where
  file : String
  chars : Chars
  start : Nat := 0

def Source.loc (c : Source) (i : Nat) (column : Option Nat := none) :=
  let before := c.chars.take i
  let col := column.getD (before.reverse.takeWhile (· != '\n')).length
  c.file ++ ":" ++ toString (1 + (before.filter (· == '\n')).length) ++ ":" ++ toString (max 1 col)

def Source.bad (c : Source) (i : Nat) (col : Nat) (msg : String) :=
  jsErr msg [c.loc i (some col)] "SyntaxError"

def Source.topFrame (c : Source) := "<anonymous> (" ++ c.loc c.start ++ ")"

def Source.failAt (c : Source) (where_ msg : String) (kind := "Error") (stack : List String := []) :=
  jsErr msg (stack ++ ["grammar (dsl:" ++ where_ ++ ")",c.topFrame]) kind

def node (tag : String) (fields : List (String × J) := []) : J :=
  .obj (("type", .str tag)::fields)

def pattern (re flags : String) : J :=
  let sorted := String.ofList ("dgimsuy".toList.filter fun f => flags.toList.contains f)
  node "PATTERN" ([("value",.str re)] ++ if sorted == "" then [] else [("flags", .str sorted)])

-- Each bracketed group becomes one token. Delimiters in comments and
-- character classes never reach the group stack.
inductive T where
  | mk (key : String) (pos : Nat) (value : J) (children : List T)
  deriving Inhabited

def T.s : T → String | .mk s _ _ _ => s
def T.i : T → Nat | .mk _ i _ _ => i
def T.val : T → J | .mk _ _ v _ => v
def T.body : T → List T | .mk _ _ _ b => b
def T.name (t : T) := t.val.asStr t.s
abbrev Tokens := List T

def readLiteral (q : Char) (acc : String) (cls : Bool) (width : Nat) :
    Chars → Option (String × Nat × Chars)
  | [] => none
  | '\\'::'u'::a::b::c::d::ys =>
    let n := [a,b,c,d].foldl (fun m h => m*16 + unhex h) 0
    if q == '/' then readLiteral q (acc ++ "\\u") cls (width+2) (a::b::c::d::ys)
    else readLiteral q (acc.push (Char.ofNat n)) cls (width+6) ys
  | '\\'::'x'::a::b::ys =>
    if q == '/' then readLiteral q (acc ++ "\\x") cls (width+2) (a::b::ys)
    else readLiteral q (acc.push (Char.ofNat (16*unhex a + unhex b))) cls (width+4) ys
  | '\\'::ch::xs =>
    if q == '/' then readLiteral q ((acc.push '\\').push ch) cls (width+2) xs
    else
      let v := match ch with
        | 'r' => '\r' | 'n' => '\n' | 't' => '\t' | 'b' => '\x08' | 'f' => '\x0c'
        | 'v' => '\x0b' | '0' => '\x00' | _ => ch
      readLiteral q (if ch == '\n' then acc else acc.push v) cls (width+2) xs
  | ch::xs =>
    if ch == q && !cls then some (acc,width+1,xs)
    else if ch == '\n' && q != '\x60' then none
    else readLiteral q (acc.push ch) (q == '/' && (ch == '[' || (cls && ch != ']'))) (width+1) xs

def blockComment (n : Nat) : Chars → Nat × Chars
  | [] => (n,[])
  | '*'::'/'::ys => (n+2,ys)
  | _::ys => blockComment (n+1) ys

def ident (c : Char) := c.isAlphanum || c == '_' || c == '$' || c.toNat > 127

def nextToken (c : Source) (i col : Nat) (ch : Char) (xs : Chars) :
    Except Out (T × Nat × Chars) := do
  let tok := fun s v => T.mk s i v []
  match ch,xs with
  | '/', '/'::ys =>
    let n := (ys.takeWhile (· != '\n')).length
    return (tok "" .null,n+2,ys.drop n)
  | '/', '*'::ys =>
    let (n,zs) := blockComment 2 ys
    return (tok "" .null,n,zs)
  | '=', '>'::ys => return (tok "=>" .null,2,ys)
  | '.', '.'::'.'::ys => return (tok "..." .null,3,ys)
  | _, _ =>
    if ch.isWhitespace then return (tok "" .null,1,xs)
    if ['"', '\'', '\x60','/'].contains ch then
      let some (v,n,ys) := readLiteral ch "" false 1 xs
        | throw (c.bad i col (if ch == '/' then "unexpected end of regexp" else "unexpected end of string"))
      if ch == '/' then
        let flags := ys.takeWhile Char.isAlpha
        return (tok "re" (pattern v (String.ofList flags)), n+flags.length, ys.drop flags.length)
      return (tok "str" (.str v),n,ys)
    let w := if ident ch then xs.takeWhile ident else []
    let s := String.ofList (ch::w)
    return (tok s (if ch.isDigit then .num s else .null),1+w.length,xs.drop w.length)

def lex (c : Source) : Nat → Nat → Nat → Tokens → List (T × Tokens) → Chars → Except Out Tokens
  | 0,_,_,_,_,_ => .error (failure "Invalid input")
  | _+1,i,col,acc,stack,[] =>
    if stack.isEmpty then .ok acc.reverse
    else
      let openKey := (stack.headD default).1.s
      let prev := (acc.headD default).s
      let msg := if openKey == "{" && (acc.isEmpty || prev == ",") then "invalid property name"
        else if prev == "=>" || prev == ":" || (openKey == "(" && (acc.isEmpty || prev == ","))
        then "unexpected token in expression: ''" else "Unexpected end of input"
      .error (c.bad i col msg)
  | n+1,i,col,acc,stack,ch::xs => do
    let (t,w,ys) ← nextToken c i col ch xs
    let prev := acc.headD default
    let col := if t.s == "(" && prev.s == "grammar" || t.s == "{" && prev.s == ":" then
        ((c.chars.take (if prev.s == ":" then (acc[1]?.getD prev).i else prev.i)).reverse.takeWhile (· != '\n')).length
      else col
    if let .str _ := prev.val then
      if let .str _ := t.val then throw (c.bad i col "Unexpected string")
      if !stack.isEmpty && (t.s.toList.head?.any ident) && t.s != "as" then
        throw (c.bad i col ("Unexpected identifier '" ++ t.s ++ "'"))
    if t.s == "" then lex c n (i+w) col acc stack ys
    else if ["(","[","{"].contains t.s then lex c n (i+w) col [] ((t,acc)::stack) ys
    else if [")","]","}"].contains t.s then
      if prev.s == "=>" || prev.s == ":" then
        throw (c.bad i col ("unexpected token in expression: '" ++ t.s ++ "'"))
      let (o,a)::rest := stack | throw (c.bad i col ("unexpected token in expression: '" ++ t.s ++ "'"))
      let endKey := if o.s == "(" then ")" else if o.s == "[" then "]" else "}"
      if o.s == "(" && t.s != endKey && (acc.isEmpty || prev.s == ",") then
        throw (c.bad i col ("unexpected token in expression: '" ++ t.s ++ "'"))
      if t.s != endKey then throw (c.bad i col ("expecting '" ++ endKey ++ "'"))
      lex c n (i+w) col ((T.mk o.s o.i .null acc.reverse)::a) rest ys
    else lex c n (i+w) col (t::acc) stack ys

def split (ts : Tokens) (sep := ",") : List Tokens :=
  let groups := ts.foldr (fun t (a : List Tokens) =>
    if t.s == sep then []::a else (t::a.headD []) :: a.drop 1) [[]]
  groups.filter (!·.isEmpty)

abbrev Env := List (String × Tokens)

def props (obj : T) : Env :=
  (split obj.body).foldl (fun (m : Env) xs =>
    let k := (xs.headD default).name
    let v := if (xs[1]?.getD default).s == ":" then xs.drop 2 else xs.drop 1
    if (m.lookup k).isSome then m.map fun (a,b) => (a, if a == k then v else b)
    else m ++ [(k,v)]) []

def bodyOf (ts : Tokens) : Option Tokens := do
  let rest := ts.dropWhile (·.s != "=>")
  if !rest.isEmpty && (rest[1]?.getD default).s != "{" then return rest.drop 1
  let some blk := ts.find? (·.s == "{") | none
  if rest.isEmpty && !(ts.any (·.s == "(")) then none else
    let b := (blk.body.dropWhile (·.s != "return")).drop 1
    return b.takeWhile (·.s != ";")

def normRule (x : J) : J :=
  match x with
  | .str _ => node "STRING" [("value", x)]
  | _ => x

def applyDsl (f : String) (args : List J) : Option J :=
  let a := args.headD .null
  let b := args[1]?.getD .null
  let one := fun s => node s [("content",normRule a)]
  let many := fun s xs => node s [("members",.arr xs)]
  match f with
  | "seq" | "choice" => some (many f.toUpper (args.map normRule))
  | "blank" => some (node "BLANK")
  | "repeat" | "repeat1" | "token" => some (one f.toUpper)
  | "token.immediate" => some (one "IMMEDIATE_TOKEN")
  | "optional" => some (many "CHOICE" [normRule a,node "BLANK"])
  | "field" => some (node "FIELD" [("name",a), ("content",normRule b)])
  | "reserved" => some (node "RESERVED" [("content",normRule b), ("context_name",a)])
  | "alias" =>
    let named := b.string "type" == "SYMBOL"
    some (node "ALIAS" [("content",normRule a),("named",.bool named),
      ("value",if named then b.get "name" else b)])
  | "prec" | "prec.left" | "prec.right" | "prec.dynamic" =>
    let unary := args.length == 1
    some (node (f.toUpper.replace "." "_") [("value",if unary then .num "0" else a),
      ("content",normRule (if unary then a else b))])
  | "RegExp" => some (pattern (a.asStr.replace "/" "\\/") b.asStr)
  | _ => none

structure Scope where
  src : Source
  names : List String
  env : Env
  fn : String := ""
  site : String := "326:32"
  col : Nat := 0
  loose : Bool := false

def Scope.refErr (s : Scope) (t : T) (name : String) (symbol := false) :=
  let msg := if symbol then "Undefined symbol '" ++ name ++ "'" else name ++ " is not defined"
  let trace := if symbol then ["get (dsl:238:27)"] else []
  let loc := s.src.loc t.i (some s.col)
  s.src.failAt s.site msg "ReferenceError" (trace ++ [s.fn ++ " (" ++ loc ++ ")", "call (native)"])

def colAt (c : Source) (i : Nat) :=
  ((c.chars.take i).reverse.takeWhile (· != '\n')).length

def expr : Nat → Scope → Tokens → Except Out J
  | 0,_,_ => .error (failure "Rule nesting too deep")
  | n+1,s,ts => do
    let t::tail := ts | return .null
    if t.s == "new" then return ← expr n s tail
    if t.s == "[" then return .arr (← (split t.body).mapM (expr n s))
    if t.s == "(" then return ← expr n s t.body
    if t.s == "-" then return .num ("-" ++ (tail.headD default).s)
    if t.s == "undefined" then throw (s.src.failAt "328:19" ("Rule '" ++ s.fn ++ "' returned undefined."))
    if t.s == "null" then return .null
    if let .str _ := t.val then return t.val
    if let .obj _ := t.val then return t.val
    if let .num _ := t.val then return t.val
    if let some args := ts.getLast? then
      if args.s == "(" then
        let f := String.join (ts.dropLast.map T.s)
        let pieces := split args.body
        if let some helper := s.env.lookup f then
          if let some code := bodyOf helper then
            let formals := match helper.find? (·.s == "(") with
              | some p => (split p.body).map fun (a : Tokens) => (a.headD default).s
              | none => [(helper.headD default).s]
            return ← expr n {s with env := formals.zip pieces ++ s.env} code
        let first := (args.body.headD default)
        let loc := if first.s == "$" then first.i else t.i
        let mut vs := []
        for part in pieces do
          let spread := (part.headD default).s == "..."
          let arg ← expr n {s with col := colAt s.src loc, loose := s.loose || (f == "alias" && !vs.isEmpty)} (if spread then part.drop 1 else part)
          vs := if spread then vs ++ arg.items else vs ++ [arg]
        if let some j := applyDsl f vs then return j
        throw (({s with col := colAt s.src t.i} : Scope).refErr t f)
    if let some v := s.env.lookup t.s then
      if tail.isEmpty then return ← expr n s v
      if let some code := (props (v.headD default)).lookup (tail[1]?.getD default).name then
        return ← expr n s code
    if !tail.isEmpty && [".","["].contains (tail.headD default).s then
      let k := if (tail.headD default).s == "." then (tail[1]?.getD default).name
        else ((tail.headD default).body.headD default).name
      if !s.loose && !s.names.contains k then throw (s.refErr t k true)
      return node "SYMBOL" [("name",.str k)]
    throw (s.refErr t t.s)

def property (s : Scope) (fields : Env) (k site : String) (fallback : J := .arr []) :
    Except Out J := do
  let some ts := fields.lookup k | return fallback
  let some body := bodyOf ts
    | throw (s.src.failAt "359:17" ("Grammar's '" ++ k ++ "' property must be a function."))
  expr 256 { s with fn := k, site := site } body

def asRules (j : J) := J.arr (j.items.map normRule)
def asNames (j : J) := J.arr (j.items.map (·.get "name"))

def build (c : Source) (env fields : Env) : Except Out J := do
  let some raw := fields.lookup "rules"
    | throw (c.failAt "284:33" "Cannot convert undefined or null to object" "TypeError" ["keys (native)"])
  let rules := props (((env.lookup (raw.headD default).s).getD raw).headD default)
  let s : Scope := { src := c, names := rules.map Prod.fst, env }
  let ext ← property {s with loose := true} fields "externals" "289:33"
  let s := { s with names := s.names ++ ext.items.map (·.string "name") }
  let name ← expr 64 s ((fields.lookup "name").getD [])
  let .str nm := name | throw (c.failAt "300:15" "Grammar's 'name' property must be a string.")
  if nm.isEmpty || (nm.toList.headD '0').isDigit || !nm.toList.all (fun h => h.isAlphanum || h == '_') then
    throw (c.failAt "304:15" "Grammar's 'name' property must not start with a digit and cannot contain non-word characters.")
  let mut compiled := []
  for (key,ts) in rules do
    let some body := bodyOf ts
      | throw (c.failAt "324:19" ("Grammar rules must all be functions. '" ++ key ++ "' rule is not."))
    if body.isEmpty then throw (c.failAt "328:19" ("Rule '" ++ key ++ "' returned undefined."))
    let j ← expr 256 { s with fn := key } body
    if let .null := j then
      throw (c.failAt "330:35" "cannot read property 'constructor' of null" "TypeError" ["normalize (dsl:197:15)"])
    if let .num v := j then
      throw (c.failAt "330:35" ("Invalid rule: " ++ v) "TypeError" ["normalize (dsl:225:19)"])
    compiled := (key,normRule j)::compiled
  let extras ← property s fields "extras" "363:13" (.arr [pattern "\\s" ""])
  let mut header := [("$schema",J.str "https://tree-sitter.github.io/tree-sitter/assets/schemas/grammar.schema.json"), ("name",name)]
  if (fields.lookup "word").isSome then
    let w ← property {s with loose := true} fields "word" "378:15"
    if !s.names.contains (w.string "name") then
      throw (c.failAt "380:17" "Grammar's 'word' property must be a valid rule name.")
    header := header ++ [("word",w.get "name")]
  let conflicts ← property s fields "conflicts" "391:50"
  let precs ← property s fields "precedences" "408:54"
  let inlineRules ← property s fields "inline" "424:38"
  let supers ← property s fields "supertypes" "440:50"
  let sets := props (((fields.lookup "reserved").getD []).headD default)
  let mut reserved := []
  for (key,_) in sets do
    let rs ← property s sets key "458:30"
    reserved := (key,asRules rs)::reserved
  if rules.isEmpty then throw (c.failAt "471:15" "Grammar must have at least one rule.")
  return .obj (header ++ [("rules",.obj compiled.reverse),("extras",asRules extras),
    ("conflicts",.arr (conflicts.items.map asNames)),("precedences",.arr (precs.items.map asRules)),
    ("externals",asRules ext),("inline",asNames inlineRules),("supertypes",asNames supers),
    ("reserved",.obj reserved.reverse)])

def definitions : Tokens → Env
  | a::b::ts =>
    if ["const","let","var"].contains a.s then
      (b.s, (ts.drop 1).takeWhile (·.s != ";")) :: definitions ts
    else if a.s == "function" then (b.s,ts.take 2) :: definitions ts
    else definitions (b::ts)
  | _ => []

def path (c : Ctx) := c.paths.headD (c.get "grammar-path" "grammar.js")

def emptyExport := (J.obj [("$schema",.str "https://tree-sitter.github.io/tree-sitter/assets/schemas/grammar.schema.json")]).pretty

def convert (c : Ctx) (source : String) : Except Out String := do
  let src : Source := {file := path c, chars := source.toList}
  let ts ← lex src (source.length+1) 0 1 [] [] src.chars
  let keys := ts.map T.s
  if keys.head? == some "throw" then
    let t := ts[2]?.getD default
    let msg := ((ts[3]?.getD default).body.headD default).name
    throw (jsErr msg ["<anonymous> (" ++ src.loc t.i ++ ")"] t.s)
  let exported := keys.contains "exports" || keys.contains "default"
  let g::args::_ := ts.dropWhile (·.s != "grammar")
    | if !exported && ts.length > 1 then throw (src.bad 0 1 "expecting ';'")
      else return emptyExport
  let env := definitions ts
  let obj := args.body.headD default
  let fields := props (((env.lookup obj.s).getD [obj]).headD default)
  let grammar ← build {src with start := g.i} env fields
  if !exported then return emptyExport
  return grammar.pretty

def run (c : Ctx) : Out :=
  match c.read (path c) with
  | none => failure enoent
  | some src =>
    match convert c src with
    | .error e => e
    | .ok json => { writes := [(join (c.get "output" "src") "grammar.json",json)] }

end Ts.Native
