import Err.Types
import Err.Go
import Err.Lex
import Err.Expr
import Err.Cli
import Std.Data.HashMap
namespace Err.Check
open Err.Types Err.Go Err.Expr Err.Lex

def builtins := [
  "fmt.Print","fmt.Printf","fmt.Println",
  "math/rand.Read","(*math/rand.Rand).Read","(hash.Hash).Write",
  "(*bytes.Buffer).Write","(*bytes.Buffer).WriteByte","(*bytes.Buffer).WriteRune",
  "(*bytes.Buffer).WriteString","(*strings.Builder).Write","(*strings.Builder).WriteByte",
  "(*strings.Builder).WriteRune","(*strings.Builder).WriteString"] ++
  ["fmt.Fprint","fmt.Fprintf","fmt.Fprintln"].flatMap fun n =>
    ["os.Stderr","*bytes.Buffer","*strings.Builder"].map (fun t => n ++ "(" ++ t ++ ")")

structure Config where
  flags : Flags
  excludes : List String

def config (fl : Flags) (extra : List String) : Config :=
  ⟨fl, if fl.excludeonly then extra else extra ++ builtins⟩

def firstTypes (s : Source) (env : Env) (pos : Nat) : List String := Id.run do
  let (a,e)::_ := group s pos | return []
  let t := (primary s env a e).1.ty
  if a+3 == e && s.w (a+1) == "." && s.imports.lookup (s.w a) == some "os" &&
      ["Stdout","Stderr"].contains (s.w (a+2)) then return ["os." ++ s.w (a+2)]
  return [t]

def interfaceNames (db : Symbols) (methodName : String) : Nat → String → List String
  | 0,_ => []
  | n+1,t => if t.isEmpty then [] else
      ("(" ++ t ++ ")." ++ methodName) ::
        (db.embeds.getD t []).flatMap (interfaceNames db methodName n)

def ignored (cfg : Config) (s : Source) (env : Env) (c : Call) : Bool := Id.run do
  if c.name.isEmpty then return false
  if Err.Cli.ignored cfg.flags c.pkg c.name then return true
  if c.full.isEmpty then return false
  let names := c.full :: interfaceNames env.db c.name 12 c.via
  if names.any cfg.excludes.contains then return true
  if names.any (fun n => cfg.excludes.any (·.startsWith (n ++ "("))) then
    let types := firstTypes s env c.pos
    return names.any fun n => types.any fun t => cfg.excludes.contains (n ++ "(" ++ t ++ ")")
  return false

def issue (s : Source) (i : Nat) (fn := "") : Issue :=
  let t := s.t i
  let line := (s.lines[t.line-1]?.getD "").trimAscii.toString
  {file := s.file, line := t.line, col := t.col, source := line, fn}

def prevLhs (s : Source) (eq : Nat) : Nat := Id.run do
  let mut i := eq
  for _ in [0:eq] do
    if i == 0 then break
    let w := s.w (i-1)
    if [";","{",":","var","if","for","switch","case","("].contains w then break
    i := if ["]",")","}"].contains w then s.m (i-1) else i-1
  return i

def endRhs (s : Source) (a : Nat) :=
  seek s a s.ts.size [";",")","}",":"]

def bindVars (locals : Names) (s : Source) (ls : List Span) (tys : List String) : Names := Id.run do
  let mut vars := locals
  for (a,_) in ls, t in tys do
    let name := s.w a
    if name != "_" && !t.isEmpty && isIdent name then vars := (name,t) :: vars
  return vars

-- A single call may supply an entire tuple. With multiple expressions, each
-- RHS has just one result. A comma-ok assertion consumes the boolean separately.
def assign (cfg : Config) (s : Source) (env : Env) (i : Nat) :
    Names × List Issue × Nat := Id.run do
  let fl := cfg.flags
  let lo := prevLhs s i
  let lhs := parts s lo i
  let hi := endRhs s (i+1)
  let rhs := parts s (i+1) hi
  if s.w (i+1) == "range" && s.w i == ":=" then
    let t := (primary s env (i+2) hi).1.ty
    let tys := if t.startsWith "[]" then ["int",(t.drop 2).toString]
      else if t.startsWith "map[]" then ["",(t.drop 5).toString] else []
    return (bindVars env.locals s lhs tys,[],0)
  let vs := values s env rhs
  let mut issues := []
  let mut skipTo := 0
  if let [v] := vs then
    if let some c := v.call then
      if fl.blank && !ignored cfg s env c then
        for (a,_) in lhs, ty in c.results do
          if s.w a == "_" && isError env.db ty then issues := issue s a c.full :: issues
    else if fl.asserts && v.assertion.isSome && lhs.length == 2 then
      skipTo := hi
      let second := (lhs[1]?.getD (0,0)).1
      if fl.blank && s.w second == "_" then issues := issue s second :: issues
  else
    for (a,_) in lhs, v in vs do
      if let some c := v.call then
        if fl.blank && s.w a == "_" && c.results.any (isError env.db) && !ignored cfg s env c then
          issues := issue s a c.full :: issues
      else if fl.asserts && v.assertion.isSome then
        issues := issue s a :: issues
  let isVar := lo > 0 && s.w (lo-1) == "var"
  let infer := s.w i == ":=" || isVar && varTypePos s lo i == i
  let vars := if infer then bindVars env.locals s lhs (resultTypes vs) else env.locals
  return (vars,issues,skipTo)

def declarationsAt (s : Source) (env : Env) (i : Nat) : Names := Id.run do
  let mut vars := env.locals
  let j := seek s (i+1) s.ts.size [";","}"]
  for (a,e) in specs s (i+1) j do
    let k := varTypePos s a e
    let ls := parts s a k
    if s.w k == "=" then
      let vs := values s {env with locals := vars} (parts s (k+1) e)
      vars := bindVars vars s ls (resultTypes vs)
    else
      vars := bindVars vars s ls (List.replicate ls.length (typeAt s k))
  return vars

def paramsAt (s : Source) (i : Nat) : Option (Nat × Names) := do
  let decl := s.w (i+1) != "(" || (isIdent (s.w (s.next (i+1))) &&
    ["(","["].contains (s.w (s.next (i+1)+1)))
  let (p,pre) := funcParams s i decl
  guard (s.w p == "(")
  let j := bodyAt s p
  guard (s.w j == "{")
  let vars := pre ++ fieldsWith s (group s p) (typeAt s) ++ resultFields s (s.next p) (typeAt s)
  return (j, vars.filter fun x => !x.1.isEmpty && x.1 != "_")

def beforeDot (s : Source) (dot : Nat) : Nat := Id.run do
  let mut i := dot
  for _ in [0:dot] do
    if i == 0 then break
    let w := s.w (i-1)
    if [")","]","}"].contains w then
      i := s.m (i-1)
      if i > 0 then
        let prev := s.w (i-1)
        if prev == "." then
          i := i-1
          continue
        if (isIdent prev && !["return","case","if","for","switch","go","defer","range"].contains prev)
          || [")","]","}"].contains prev then continue
    else i := i-1
    if i == 0 || s.w (i-1) != "." then break
    i := i-1
  return i

def generated (s : Source) : Bool :=
  s.lines.any fun line =>
    let l := (line.dropSuffix "\r").toString
    (l.dropSuffix " DO NOT EDIT.").toString.contains "// Code generated " && l.endsWith " DO NOT EDIT."

-- Braces that delimit values (e.g. []error{f()}) do not introduce
-- expression statements. A function literal inside them opens a fresh body.
def dataBrace (s : Source) (env : Env) (i : Nat) : Bool :=
  let w := s.w (i-1)
  if w == "struct" || w == "interface" then true
  else if w == "}" then s.w (s.m (i-1)-1) == "struct"
  else if w == "]" then (identifier s env (s.w (s.m (i-1)-1))).isType
  else if i > 2 && s.w (i-2) == "." then
    (selector s env (identifier s env (s.w (i-3))) w).isType
  else (identifier s env w).isType

-- The scope of an initializer in an if, for or switch extends over its
-- whole statement (including any else branch), but not the next one.
def controlEnd (s : Source) (a : Nat) : Nat := Id.run do
  let mut i := a+1
  for _ in [a:s.ts.size] do
    if i >= s.ts.size then break
    if s.w i == "func" && s.w (i+1) == "(" then
      i := s.next (bodyAt s (i+1))
    else if s.w i == "{" then
      let e := s.next i
      if s.w e == "else" then i := e+1
      else if ["(", ")", ".", ",", "&&", "||"].contains (s.w e) then i := e
      else return e
    else i := s.next i
  return i

def nestedAssertion (s : Source) (i : Nat) : Bool := Id.run do
  let mut j := s.next (i+1)
  for _ in [j:s.ts.size] do
    if s.w j != ")" then break
    j := j+1
  return s.w j == "." && s.w (j+1) == "("

def checkFile (cfg : Config) (db : Symbols) (s : Source) : List Issue := Id.run do
  if cfg.flags.ignoregenerated && generated s then return []
  let mut locals : Names := []
  let mut stack : List (Names × Bool) := []
  let mut dataBlock := false
  let mut params : List (Nat × Names) := []
  let mut controls : List (Nat × Names) := []
  let mut skipTo := 0
  let mut issues := []
  for i in [0:s.ts.size] do
    let w := s.w i
    let prev := s.w (i-1)
    for _ in controls do
      let (upto,prior) :: rest := controls | break
      if i < upto then break
      locals := prior
      controls := rest
    if ["if","switch","for"].contains w then
      controls := (controlEnd s i, locals) :: controls
    let env : Env := {db, locals}
    if w == "func" then
      if let some row := paramsAt s i then params := row :: params
    if w == "{" then
      stack := (locals,dataBlock) :: stack
      if let some bindings := params.lookup i then
        dataBlock := false
        locals := bindings ++ locals
        params := params.filter (·.1 != i)
      else dataBlock := dataBlock || dataBrace s env i
    else if w == "}" then
      locals := (stack.headD ([],false)).1
      dataBlock := (stack.headD ([],false)).2
      stack := stack.drop 1
    else if w == "var" then locals := declarationsAt s env i
    else if w == "=" || w == ":=" then
      if prev != "type" then
        let (vars,found,stop) := assign cfg s env i
        locals := vars
        issues := found ++ issues
        skipTo := max skipTo stop
    else if w == "." && s.w (i+1) == "(" && s.w (i+2) != "type" &&
        cfg.flags.asserts && i >= skipTo && !nestedAssertion s i then
      issues := issue s (beforeDot s i) :: issues
    if !dataBlock && !stack.isEmpty && [";","{",":","defer","go","if","switch","for"].contains prev &&
        (isIdent w || w == "(") && !["if","for","switch","go","defer","var","type","return","case"].contains w then
      let (v,j) := primary s env i s.ts.size
      if let some c := v.call then
        if ([";","}"].contains (s.w j) || prev == ";" && s.w j == "{") &&
           c.results.any (isError db) && !ignored cfg s env c then
          issues := issue s c.pos c.full :: issues
  return issues

end Err.Check
