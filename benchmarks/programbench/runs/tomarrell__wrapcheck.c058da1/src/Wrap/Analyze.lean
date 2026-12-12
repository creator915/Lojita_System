import Std.Data.HashMap
import Wrap.Types
import Wrap.Syntax
import Wrap.Decl
import Wrap.Expr
namespace Wrap.Analyze
open Wrap.Syntax Wrap.Types Wrap.Decl Wrap.Expr

-- Go's line directives change reported file coordinates but not byte
-- offsets within the tokens used to build the analysis.
def adjustPosition (d : Diagnostic) : Diagnostic := Id.run do
  if !d.source.contains "//line " then return d
  let mut mapped := d
  let mut i := 0
  for line in (d.source.splitOn "\n").take (d.line-1) do
    i := i+1
    if !line.startsWith "//line " then continue
    let spec := ((line.drop 7).dropEndWhile (· == '\r')).toString
    let endNum :: rest := (spec.splitOn ":").reverse | continue
    let some n := endNum.toNat? | continue
    if rest.isEmpty || n == 0 then continue
    let coord := if rest.length > 1 then (rest.headD "").toNat? else none
    let file := String.intercalate ":" (if coord.isSome then rest.drop 1 else rest).reverse
    let dir := String.intercalate "/" (d.path.splitOn "/").dropLast
    let path := if file == "" then (if coord.isSome then mapped.path else "")
      else if file.startsWith "/" then file else dir ++ "/" ++ file
    let col := if coord.isNone then 0 else if d.line == i+1 then n+d.col-1 else d.col
    mapped := {d with path, line := coord.getD n + d.line-i-1, col, source := if path == d.path then d.source else ""}
  return mapped

def diagnostic (cfg : Settings) (idx : Index) (src : Source)
    (i : Nat) (o : Origin) : Option Diagnostic := Id.run do
  let f := o.f
  let sig := f.signature idx
  if cfg.ignoreSig sig then return none
  let category :=
    if o.iface != "" && !(cfg.ignore sig f.pkg o.iface) then
      "error returned from interface method should be wrapped"
    else if o.selector && f.pkg != src.pkg && !f.pkg.isEmpty && !(cfg.ignore sig f.pkg "") then
      "error returned from external package is unwrapped"
    else if cfg.reportInternalErrors then "package-internal error should be wrapped"
    else ""
  if category.isEmpty then return none
  let t := atTok src.ts i
  return some (adjustPosition {
    path := src.path, line := t.line,col := t.col,
    message := category ++ ": sig: " ++ sig, source := src.text})

def returns (cfg : Settings) (idx : Index) (src : Source) (env : Env)
    (l r : Nat) (closure : Bool) : List Diagnostic := Id.run do
  let mut acc := []
  let ts := src.ts
  let spans := parts ts l r
  for (a,b) in spans do
    if b == a+1 then
      if let binding :: _ := visible env (get ts a) a then
        let v := binding.value
        if resolveType idx v.ty == "error" then
          if let some o := v.origin then
            if let some d := diagnostic cfg idx src a o then acc := d :: acc
    else if get ts (b-1) == ")" && (atTok ts (b-1)).mate > a then
      let v := expression idx src env a b
      if let some o := v.origin then
        if !closure && o.f.results.any (fun p => resolveType idx p.ty == "error") then
          if let some d := diagnostic cfg idx src a o then acc := d :: acc
      break
  return acc.reverse

def conditionEnd (ts : Code) (i hi : Nat) : Nat := Id.run do
  let mut p := i
  for _ in [i:hi] do
    let b := findTop ts p hi ["{"]
    if b >= hi then return hi
    let e := after ts b
    if get ts e != "else" then return e
    p := e+1
  return hi

def lhsStart (ts : Code) (bound j : Nat) : Nat := Id.run do
  let mut a := j-1
  for _ in [bound:j] do
    if a < bound+2 || get ts (a-1) != "," || !isIdent (get ts (a-2)) then break
    a := a-2
  return a

def addParam (src : Source) (env : Env) (p : Param) (l r : Nat) : Env := Id.run do
  let mut v : Value := {ty := p.ty}
  if p.ty.startsWith "func(" then
    let tmp := {src with ts := lex p.ty}
    let f := formals tmp 1 (tmp.ts.size - 1) {kind := "var", name := p.name}
    v := {v with callable := some {f}}
  return bindVar env p.name l r v true

def inspectBody (cfg : Settings) (idx : Index) (src : Source) (globals : Env)
    (body : Body) : List Diagnostic × Env := Id.run do
  let ts := src.ts
  let mut env := globals
  for p in (body.f.recv :: body.f.params ++ body.f.results) do
    env := addParam src env p body.l body.r
  let mut rev := []
  let mut scopes := []
  let mut skipAssign := 0
  let mut closureEnd := 0
  let mut idx := idx
  for i in [body.l:body.r] do
    let s := get ts i
    scopes := scopes.dropWhile (· <= i)
    let stop := scopes.headD body.r
    if s == "if" || s == "for" || s == "switch" then
      scopes := conditionEnd ts (i+1) stop :: scopes
    else if s == "{" then
      scopes := (atTok ts i).mate :: scopes
    else if s == "func" && get ts (i+1) == "(" then
      let a := findTop ts (i+1) stop ["{",";"]
      if get ts a == "{" then
        let b := (atTok ts a).mate
        closureEnd := max closureEnd b
        let f := formals src (i+1) a {}
        for p in f.params ++ f.results do env := addParam src env p a b
    else if s == "type" then
      let r := findTop ts (i+1) stop [";","}"]
      idx := typeDecl src idx (i+1) r
      skipAssign := r
    else if s == "var" then
      if get ts (i+1) == "(" then
        skipAssign := after ts (i+1)
        for (a,b) in parts ts (i+2) (skipAssign-1) ";" do
          env := varSpec idx src env a b stop
      else
        let r := findTop ts (i+1) stop [";","}"]
        env := varSpec idx src env (i+1) r stop
        skipAssign := findTop ts (i+1) r ["="] + 1
    else if (s == ":=" || s == "=") && i >= skipAssign && isIdent (get ts (i-1)) then
      let a := lhsStart ts body.l i
      let names := (parts ts a i).map fun (n,_) =>
        { name := if n > 0 && get ts (n-1) == "." then "_" else get ts n : Param }
      let r := findTop ts (i+1) stop [";","}"]
      env := assign idx src env names (i+1) r stop (s == ":=")
    else if s == "return" then
      let e := findTop ts (i+1) stop [";","}"]
      let ds := returns cfg idx src env (i+1) e (i < closureEnd)
      rev := ds.reverse ++ rev
  return (rev.reverse,env)

structure UnitFile where
  src : Source
  bodies : List Body := []
  deriving Inhabited

def inspectFiles (cfg : Settings) (idx : Index) (fs : List UnitFile) : List Diagnostic := Id.run do
  let mut res := []
  for file in fs do
    let mut idx := idx
    let src := file.src
    let ts := src.ts
    for i in [:ts.size] do
      if get ts i == "interface" && get ts (i+1) == "{" &&
          (i < 2 || get ts (i-2) != "type") then
        idx := memberDecls src idx (typeStr src i (after ts (i+1))) (i+2) (after ts (i+1)-1) true
    let mut env := globalVars idx src {}
    for body in file.bodies do
      let (ds,nextEnv) := inspectBody cfg idx file.src env body
      env := nextEnv
      res := ds.reverse ++ res
  return res.reverse

end Wrap.Analyze
