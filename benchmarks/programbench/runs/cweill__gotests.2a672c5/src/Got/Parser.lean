import Std
import Got.Types
import Got.Lex
namespace Got.Parser
open Got.Types Got.Lex

structure Parsed where
  src : Source
  rest : String := ""
  deriving Inhabited, Repr

def validId (s : String) := ident s && !keywords.contains s

-- A lone type (including qualified and instantiated types) has no name.
def named (ts : Ts) : Bool :=
  match ts with
  | a :: b :: rest =>
    validId a.s && b.s != "." && (b.s != "[" || !(group "[" (b::rest)).2.isEmpty)
  | _ => false

def typeText (ts : Ts) : String := Id.run do
  if (first ts == "interface" || first ts == "struct") && first (ts.drop 1) == "{" then
    let (inside,_) := group "{" (ts.drop 1)
    let parts := (splitBy semi inside).map (fun xs =>
      if xs.getLast?.any (fun t => quoted t.s) then xs.dropLast else xs)
    if parts.isEmpty then return first ts ++ "{}"
    let only := joinTokens (parts.headD [])
    if parts.length == 1 && only.length ≤ 30 then
      return first ts ++ "{ " ++ only ++ " }"
    let lines := if first ts == "struct" && parts.all (fun part => named ((commas part).getLast?.getD [])) then
        align (parts.map fun part =>
          let pieces := commas part
          let keys := String.intercalate ", " (pieces.map first)
          (keys,joinTokens ((pieces.getLast?.getD []).drop 1)))
      else parts.map joinTokens
    return first ts ++ " {\n\t" ++ String.intercalate "\n\t" lines ++ "\n}"
  return joinTokens ts

def mkParam (name : String) (ts : Ts) : Param :=
  let variadic := first ts == "..."
  let ty := if variadic then "[]" ++ typeText (ts.drop 1) else typeText ts
  { name := if name == "_" then "" else name, ty, variadic }

def paramsOf (ts : Ts) : List Param := Id.run do
  let mut params := []
  let mut lastType := []
  for seg in (commas ts).reverse do
    if named seg then
      lastType := seg.drop 1
      params := mkParam (first seg) lastType :: params
    else if seg.length == 1 && !lastType.isEmpty then
      params := mkParam (first seg) lastType :: params
    else
      lastType := []
      params := mkParam "" seg :: params
  return params

def unptr (ty : String) := if ty.startsWith "*" then (ty.drop 1).toString else ty
def baseName (ty : String) := ((unptr ty).splitOn "[").headD ""
def fieldName (ty : String) := ((baseName ty).splitOn ".").getLast?.getD ""

def fieldsOf (ts : Ts) : List Param :=
  (splitBy semi ts).flatMap fun part =>
    let toks := if part.getLast?.any (fun t => quoted t.s) then part.dropLast else part
    (paramsOf toks).map fun p =>
      if p.name == "" then { p with name := fieldName p.ty } else p

def typeDecl (ts : Ts) : Decl :=
  let afterName := ts.drop 1
  let (gen,tail) := group "[" afterName
  let generic := (commas gen).any named
  let tail := if generic then tail else afterName
  let tail := if first tail == "=" then tail.drop 1 else tail
  let st := first tail == "struct"
  { name := first ts
    params := if generic then paramsOf gen else []
    isStruct := st
    fields := if st then fieldsOf (group "{" (tail.drop 1)).1 else []
    base := if st then "struct" else joinTokens tail }

def importDecl (ts : Ts) : String × String :=
  let name := if ts.length > 1 then first ts else ""
  let path := (ts.getLast?.getD {}).s
  (name, ((path.drop 1).dropEnd 1).toString)

def specs (ts : Ts) := if first ts == "(" then splitBy semi (group "(" ts).1 else [ts]

def badParams (ts : Ts) (eof : Tok) : Option String := Id.run do
  let mut depth := 0
  let mut prev := ""
  let mut more := false
  for t in ts do
    if depth == 0 then
      if t.s == ")" then return none
      if t.s == "\n" then return some (t.pos ++ "missing ',' before newline in parameter list")
      if t.s == "{" && prev != "interface" && prev != "struct" then
        let msg := if prev.isEmpty || prev == "," then missing "')'" t
          else t.pos ++ "missing ',' in parameter list"
        let moreErr := if eof.line > t.line then
          if ts.any (fun u => u.line > t.line && u.s == "return") && ts.any (fun u => u.line > t.line+1 && u.s == "}") then " (and 2 more errors)"
          else " (and 1 more errors)"
          else ""
        return some (msg ++ moreErr)
      if more && validId t.s then return some (t.pos ++ "missing ',' in parameter list")
      more := validId prev && validId t.s
      prev := t.s
    depth := bump depth t.s
  return some (missing "')'" eof)

def resultPart (ts : Ts) : Ts := Id.run do
  if first ts == "(" then return (group "(" ts).1
  let mut d := 0
  let mut prev := ""
  let mut res := []
  for t in ts do
    if d == 0 && t.s == "{" && prev != "interface" && prev != "struct" then break
    res := t::res
    prev := t.s
    d := bump d t.s
  return res.reverse

def dangling (op : String) :=
  [":=","=","+","-","*","/","==","!=","!","&&","||","<",">","<=",">=","if","("].contains op

def bodyDiagnostic (tail : Ts) (eof : Tok) : Option String := Id.run do
  let mut d := 0
  let mut last := ""
  let mut before := ""
  let mut body := false
  for t in tail do
    if d == 0 && body && !semi t.s then return some (missing "';'" t)
    if d == 0 && t.s == "{" && last != "struct" && last != "interface" then body := true
    if body then
      if t.s == "}" && dangling last then return some (missing "operand" t)
      if d == 1 && (before == "{" || semi before) && validId last && (validId t.s || t.s == "!") then
        let more := if tail.any (fun z => z.line > t.line && z.s == "}") then " (and 1 more errors)" else ""
        return some (missing "';'" t ++ more)
      if t.s.startsWith "\"" && (t.s.length < 2 || !t.s.endsWith "\"" || t.s.contains "\n") then
        let more := if last == "(" && eof.line > t.line then " (and 1 more errors)" else ""
        return some (t.pos ++ "string literal not terminated" ++ more)
    d := bump d t.s
    before := last
    last := t.s
  if body && dangling last then return some (missing "operand" eof)
  return none

def parseFunc (tokens : Ts) (s : String) (eof : Tok) : Except String Func := do
  let (recv,ts) := group "(" (tokens.drop 1)
  let name := first ts
  if !validId name then throw (missing "'IDENT'" (ts.headD eof))
  let (params,ts) := group "[" (ts.drop 1)
  if first ts != "(" then throw (missing "'('" (ts.headD eof))
  if let some e := badParams (ts.drop 1) eof then throw e
  let (args,ts) := group "(" ts
  let argList := paramsOf args
  if argList.any (·.name != "") && (commas args).getLast?.any (fun l => l.length == 1) then
    let closeTok := tokens.find? (fun t => t.s == ")" && t.i > (args.getLast?.getD {}).i)
    throw ((closeTok.getD eof).pos ++ "missing parameter type")
  if let some msg := bodyDiagnostic ts eof then throw msg
  let results := resultPart ts
  let last := tokens.getLast?.getD eof
  if tokens.foldl (fun n t => bump n t.s) 0 != 0 then throw (missing "'}'" eof)
  let body := between s (tokens.headD eof).i (last.i+last.s.length)
  return { name, recv := (paramsOf recv).head?, params := paramsOf params, args := argList,
           results := if results.length > 1 && first results == "func" then [mkParam "" results]
             else paramsOf results, body }

def parse (s : String) : Except String Parsed := do
  let (ts,endTok) := tokenize s
  let eof := if s.endsWith "\n" then (s.dropEnd 1).toString.toList.foldl advance {} else endTok
  let eof := if s.endsWith "\n" then { eof with col := eof.col+1 } else eof
  let pkgTok := ts.headD eof
  if pkgTok.s != "package" then throw (missing "'package'" pkgTok)
  let nameTok := (ts.drop 1).headD eof
  if !validId nameTok.s then throw (missing "'IDENT'" nameTok)
  let body := ts.drop 2
  if !body.isEmpty && !semi (first body) then throw (missing "';'" (body.headD eof))
  let mut src : Source := { pkg := nameTok.s, header := between s 0 pkgTok.i }
  let mut start := nameTok.i + nameTok.s.length
  for part in splitBy semi body do
    let t := part.headD eof
    match t.s with
    | "import" =>
      let last := part.getLast?.getD t
      if part.length < 2 then throw (missing "import path" eof)
      start := last.i + last.s.length
      src := {src with imports := src.imports ++ (specs (part.drop 1)).map importDecl}
    | "type" =>
      if part.foldl (fun n t => bump n t.s) 0 != 0 then throw (missing "'}'" eof)
      src := {src with decls := src.decls ++ (specs (part.drop 1)).map typeDecl}
    | "const" | "var" => pure ()
    | "func" =>
      let f ← parseFunc part s eof
      src := {src with funcs := f :: src.funcs}
    | _ => throw (missing "declaration" t)
  return {src := {src with funcs := src.funcs.reverse}, rest := trim (s.drop start).toString}

end Got.Parser
