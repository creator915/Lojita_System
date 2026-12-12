import Std
import Got.Types
import Got.Lex
import Got.Parser
import Got.Model
import Got.Render
import Got.Format
import Got.Json
namespace Got.Custom
open Got.Types Got.Parser Got.Model Got.Lex

abbrev Vars := List (String × String)
structure Piece where
  src : String
  raw : String
  line : Nat := 1
  col : Nat := 0
  action : Bool := false
  deriving Inhabited

def words (s : String) := (s.splitOn " ").filter (!·.isEmpty)
def unquote (s : String) :=
  if s.startsWith "\"" || s.startsWith "\x60" then ((s.drop 1).dropEnd 1).toString else s

def Piece.cmd (p : Piece) := if p.action then (words p.raw).headD "" else ""
def opening (cmd : String) := ["if","range","with","define","block"].contains cmd

def err (src : String) (line : Nat) (why : String) : String :=
  "output.Process: loading custom templates: tmpls.ParseFiles: template: " ++ src ++ ":" ++
    toString line ++ ": " ++ why

def tokenizeTemplate (src s : String) : Except String (List Piece) := do
  let parts := s.splitOn "{{"
  let mut prev := parts.headD ""
  let mut off := prev.length
  let mut line := 1
  let mut ps := []
  let mut depth := 0
  for part in parts.drop 1 do
    line := ((s.take off).toString.splitOn "\n").length
    let xs := part.splitOn "}}"
    let code := xs.headD ""
    let left := code.startsWith "- "
    let right := code.endsWith " -"
    let stmt := ((code.drop (if left then 2 else 0)).dropEnd (if right then 2 else 0)).toString
    let raw := trim stmt
    let loc := (((s.take off).toString.splitOn "\n").getLast?.getD "").length
    let col := loc + 2 + (if left then 2 else 0) + (stmt.length - stmt.trimAsciiStart.toString.length)
    let p : Piece := {src, raw, line, col, action := true}
    let text := if left then prev.trimAsciiEnd.toString else prev
    if !text.isEmpty then ps := {src, raw := text} :: ps
    let cmd := p.cmd
    for pipe in raw.splitOn "|" do
      let fn := (words (trim pipe)).headD ""
      if ident fn && !["and","or","eq","lt","gt","ne","le","ge","index","slice","not","len","printf",
          "print","println","html","js","urlquery","call","true","false","nil","if","range","with",
          "else","end","define","block","template","break","continue"].contains fn then
        throw (err src line ("function \"" ++ fn ++ "\" not defined"))
    if xs.length < 2 then throw (err src line "unclosed action")
    if raw.isEmpty then throw (err src line "missing value for command")
    if raw.startsWith "{" then throw (err src line "unexpected \"{\" in command")
    if opening cmd then depth := depth+1
    if cmd == "end" then
      if depth == 0 then throw (err src line "unexpected {{end}}")
      depth := depth-1
    if !raw.startsWith "/*" then ps := p :: ps
    let after := String.intercalate "}}" (xs.drop 1)
    prev := if right then after.trimAsciiStart.toString else after
    off := off + 2 + part.length
  if depth != 0 then throw (err src (s.splitOn "\n").length "unexpected EOF")
  if prev != "" then ps := {src,raw := prev} :: ps
  return ps.reverse

abbrev Defs := List (String × List Piece)

def definitions (files : Vars) : Except String Defs := do
  let mut defs := []
  for (src,s) in files do
    let pieces ← tokenizeTemplate src s
    let mut name := ""
    let mut current := []
    let mut depth := 0
    for p in pieces do
      if p.cmd == "define" then
        name := unquote ((words p.raw)[1]?.getD "")
        current := []
      else if name != "" then
        if p.cmd == "end" && depth == 0 then
          if current.any (fun (a : Piece) => trim a.raw != "") then defs := (name,current.reverse)::defs
          name := ""
        else
          if opening p.cmd then depth := depth+1
          if p.cmd == "end" then depth := depth-1
          current := p :: current
  return defs

structure Context where
  cfg : Config
  vars : Vars
  plan : TestPlan
  src : Source
  tag : String := "function"
  item : Option Param := none
  bindings : Vars := []
  defs : Defs := []

def fieldError (c : Context) (p : Piece) (name : String) : String :=
  let hdr := c.tag == "header"
  let kind := if hdr then "Header" else "TestFunction"
  let ty := if hdr then "*models.Header" else if c.item.isSome then "*models.Field" else
    "struct { *models.Function; PrintInputs bool; Subtests bool; Parallel bool; Named bool; UseGoCmp bool; TemplateParams map[string]interface {}; AIGeneratedCases []interface {} }"
  let key := (name.splitOn ".")[1]?.getD name
  let idx := (p.raw.splitOn name).headD ""
  let col := p.col + idx.length + name.length - ((name.splitOn ".").getLast?.getD "").length - 1
  "output.Process: render." ++ kind ++ ": template: " ++ p.src ++ ":" ++ toString p.line ++ ":" ++
    toString col ++ ": executing \"" ++ c.tag ++ "\" at <" ++ name ++ ">: can't evaluate field " ++ key ++ " in type " ++ ty

def collection (c : Context) (key : String) : List Param :=
  match key with
  | ".Results" => c.plan.fn.results.filter (·.ty != "error")
  | ".Parameters" => c.plan.fn.args
  | ".TypeParams" => c.plan.fn.params
  | ".Receiver.Fields" => c.plan.fields
  | ".Receiver" => c.plan.fn.recv.toList
  | ".TemplateParams" => c.vars.map (fun (k,v) => {name := k, ty := v})
  | _ => []

def value (c : Context) (p : Piece) (name : String) : Except String String := do
  let f := c.plan.fn
  let key := ((name.replace "$." ".").replace ".Function." ".")
  if key.startsWith ".TemplateParams." then return (c.vars.lookup (key.drop 16).toString).getD "<no value>"
  if key == ".TemplateParams" then
    return "map[" ++ String.intercalate " " (c.vars.map fun (k,v) => k ++ ":" ++ v) ++ "]"
  if c.tag == "header" && key.startsWith "." then
    if key == ".Package" then return c.src.pkg
    if key == ".Comments" then return c.src.header
    if key == ".Imports" then return ""
    throw (fieldError c p name)
  if let some v := c.bindings.lookup key then return v
  if let some a := c.item then
    if key == ".Name" then return a.name
    if key == ".Type" || key == ".Type.Value" || key == "." then return a.ty
    if key == ".IsVariadic" then return toString a.variadic
  match key with
  | ".Name" => return f.name
  | ".TestName" => return testName f
  | ".FullName" => return capitalize (recvBase f) ++ capitalize f.name
  | ".Receiver.Name" => return c.plan.recv.name
  | ".Receiver.Type" => return recvType f
  | ".Receiver.Type.Value" => return unptr (recvType f)
  | ".Receiver" => return if f.recv.isSome then recvType f else "<nil>"
  | ".PrintInputs" => return toString c.cfg.inputs
  | ".Subtests" => return toString (!c.cfg.nosub)
  | ".Parallel" => return toString c.cfg.par
  | ".Named" => return toString c.cfg.named
  | ".UseGoCmp" => return toString c.cfg.cmp
  | ".IsExported" => return toString (f.name.toList.head?.any upper)
  | ".IsNaked" => return toString (f.args.isEmpty && c.plan.outputs.isEmpty && f.recv.isNone)
  | ".ReturnsError" => return toString c.plan.hasError
  | ".Body" => return if f.body.contains "{" then "{" ++ String.intercalate "{" ((f.body.splitOn "{").drop 1) else ""
  | ".Parameters" | ".TypeParams" | ".Results" | ".AIGeneratedCases" | ".Receiver.Fields" =>
    return "[" ++ String.intercalate " " ((collection c key).map (·.ty)) ++ "]"
  | _ =>
    if name.startsWith "." then throw (fieldError c p name)
    return unquote name

def truth (v : String) := !["","false","0","<nil>","<no value>","[]","map[]"].contains v

def expr (c : Context) (p : Piece) (code : String) : Except String String := do
  let mut v := ""
  let mut pipe := false
  for term in code.splitOn "|" do
    let ws := words (trim term)
    let cmd := ws.headD ""
    let rest := ws.drop 1
    let arg := rest.headD ""
    let args ← rest.mapM (value c p)
    let args := if pipe then args ++ [v] else args
    let firstArg := args.headD ""
    let other := args[1]?.getD ""
    match cmd with
    | "len" =>
      let key := if pipe then trim ((code.splitOn "|").headD "") else arg
      v := toString (collection c key).length
    | "index" => v := (c.vars.lookup other).getD "<no value>"
    | "not" => v := toString (!truth firstArg)
    | "and" => v := toString (args.all truth)
    | "or" => v := toString (args.any truth)
    | "eq" => v := toString (firstArg == other)
    | "ne" => v := toString (firstArg != other)
    | "printf" => v := ((firstArg.replace "%s" other).replace "%v" other).replace "%q" (Got.Json.quote other)
    | "print" | "println" => v := String.join args ++ if cmd == "println" then "\n" else ""
    | _ => v ← value c p cmd
    pipe := true
  return v

def renderPieces : Nat → Context → List Piece → Except String String
  | 0, _, _ => .error "output.Process: render.TestFunction: template recursion limit"
  | fuel+1, c, ps => do
    let mut out := ""
    let mut depth := 0
    let mut starter : Piece := default
    let mut yes := []
    let mut no := []
    let mut alt := false
    for p in ps do
      if depth > 0 then
        if p.cmd == "else" && depth == 1 then
          alt := true
          continue
        if opening p.cmd then depth := depth+1
        if p.cmd == "end" then depth := depth-1
        if depth != 0 then
          if alt then no := p :: no else yes := p :: yes
        else
          let ws := (words starter.raw).drop 1
          let key := ws.getLast?.getD ""
          if starter.cmd == "range" then
            let xs := collection c key
            if xs.isEmpty then out := out ++ (← renderPieces fuel c no.reverse)
            for (a,i) in xs.zipIdx do
              let bindings := if ws.contains ":=" then [(ws.headD "",toString i)] ++ c.bindings else c.bindings
              out := out ++ (← renderPieces fuel {c with item := some a, bindings} yes.reverse)
          else
            let ok := truth (← expr c starter (String.intercalate " " ws))
            let sub := if starter.cmd == "with" then {c with item := (collection c key).head?} else c
            out := out ++ (← renderPieces fuel sub (if ok then yes.reverse else no.reverse))
      else if opening p.cmd then
        depth := 1
        starter := p
        yes := []
        no := []
        alt := false
      else if p.cmd == "template" then
        let name := unquote ((words p.raw)[1]?.getD "")
        if let some sub := c.defs.lookup name then out := out ++ (← renderPieces fuel {c with tag := name} sub)
      else if p.action then out := out ++ (← expr c p p.raw)
      else out := out ++ p.raw
    return out

def customFile (cfg : Config) (vars files : Vars) (src : Source)
    (existing : Option Parsed) (plans : List TestPlan) (normal : List String) : Except String String := do
  let defs ← definitions files
  let ctx : Context := {cfg,vars,plan := plans.headD default,src,defs}
  let mut source := src
  if let some header := defs.lookup "header" then
    let s ← renderPieces 40 {ctx with tag := "header"} header
    if let .ok parsed := parse s then source := parsed.src
  let mut generated := normal
  if let some body := defs.lookup "function" then
    let parts ← plans.mapM (fun plan => renderPieces 40 {ctx with plan} body)
    generated := [Got.Format.tidy (String.join parts)]
  return Got.Format.file source existing generated

end Got.Custom
