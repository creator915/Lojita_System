import Tiny.Types
import Tiny.Lex
namespace Tiny.Macros
open Tiny.Types Tiny.Lex

structure Defn where
  params : Option Tokens := none
  variadic : Bool := false
  body : Tokens := []
  deriving Inhabited, Repr

abbrev Env := List (String × Defn)

def Defn.display (d : Defn) (name : String) : String :=
  let form := match d.params with
    | none => ""
    | some ps => "(" ++ String.intercalate "," ps ++ ")"
  "#define " ++ name ++ form ++ (if d.body.isEmpty then "" else " " ++ String.join d.body)

def parseDef (ts : Tokens) : Except String (String × Defn) := do
  let name := ts.headD "\n"
  if !isId (first name) then throw ("invalid macro name '" ++ name ++ "'")
  let mut body := ts.drop 1
  let mut d : Defn := {}
  if body.head? == some "(" then
    let args := (body.drop 1).takeWhile (· != ")")
    if body.length <= args.length+1 then throw "bad macro parameter list"
    body := body.drop (args.length + 2)
    let mut ps : Tokens := []
    let mut ell := false
    let mut want := true
    for a in nonspace args do
      if ell || (want && a == ",") || (!want && a != "," && a != "...") then throw "bad macro parameter list"
      want := a == ","
      if a == "," then continue
      if a == "..." then
        if ps.isEmpty || (nonspace args).reverse[1]? == some "," then ps := "__VA_ARGS__" :: ps
        ell := true
      else if !isId (first a) then throw "bad macro parameter list"
      else ps := a :: ps
    if want && !(nonspace args).isEmpty then throw "bad macro parameter list"
    d := {d with params := some ps.reverse, variadic := ell}
  body := norm body
  if body.head? == some "##" || body.getLast? == some "##" then throw "'##' cannot appear at either end of macro"
  return (name, {d with body})

def two (n : Nat) (pad := "0") := (if n < 10 then pad else "") ++ toString n

def dateTime (epoch : Nat) : String × String := Id.run do
  let time := two (epoch / 3600 % 24) ++ ":" ++ two (epoch / 60 % 60) ++ ":" ++ two (epoch % 60)
  let mut n := epoch / 86400
  let mut y := 1970
  let leap := fun (a : Nat) => a % 4 == 0 && (a % 100 != 0 || a % 400 == 0)
  for _ in [:10000] do
    let k := if leap y then 366 else 365
    if n < k then break
    n := n-k
    y := y+1
  let mut m := 0
  for k in [31,if leap y then 29 else 28,31,30,31,30,31,31,30,31,30,31] do
    if n < k then break
    m := m+1
    n := n-k
  let month := ["Jan","Feb","Mar","Apr","May","Jun","Jul","Aug","Sep","Oct","Nov","Dec"][m]?.getD ""
  return (quote (month ++ " " ++ two (n+1) " " ++ " " ++ toString y), quote time)

structure Context where
  loc : Loc
  env : Env
  dt : String × String
  deriving Inhabited

def predefined := ["__FILE__","__LINE__","__TIME__","__DATE__","__COUNTER__","__has_include","__has_include_next"]
def defined (env : Env) (n : String) := predefined.contains n || (env.lookup n).isSome

def collect (ts : Tokens) (fixed : Nat) (vararg : Bool) : Option (List Tokens × Tokens) := Id.run do
  let mut acc : List Tokens := []
  let mut arg : Tokens := []
  let mut depth := 0
  let mut rest := ts
  for t in ts do
    rest := rest.drop 1
    if t == ")" && depth == 0 then
      if !acc.isEmpty || fixed > 0 || vararg || !(strip arg).isEmpty then acc := norm arg.reverse :: acc
      return some (acc.reverse,rest)
    if t == "," && depth == 0 && (!vararg || acc.length < fixed) then
      acc := norm arg.reverse :: acc
      arg := []
    else
      if t == "(" then depth := depth+1
      if t == ")" then depth := depth-1
      arg := t :: arg
  return none

def replaceArgs (d : Defn) (raw exp : List (String × Tokens)) : Except String (Tokens × String) := do
  let mut dst : Tokens := []
  let mut pasting := false
  let mut hash := false
  let mut pasteSpace := false
  let mut warning := ""
  let mut rest := d.body
  for t in d.body do
    rest := rest.drop 1
    if t == "##" then
      dst := dst.dropWhile space
      pasting := true
      pasteSpace := space (rest.headD "")
      continue
    if t == "#" && d.params.isSome then
      hash := true
      continue
    if (hash || pasting) && space t then continue
    let unexpanded := pasting || hash || (rest.dropWhile space).head? == some "##"
    let arg := (if unexpanded then raw else exp).lookup t
    let mut vs := arg.getD [t]
    if hash then
      if arg.isNone then throw "macro parameter after '#' expected"
      vs := [quote (String.join vs)]
      hash := false
    if pasting then
      pasting := false
      let a := dst.headD ""
      let b := vs.headD ""
      if a == "," && d.variadic && (d.params.getD []).getLast? == some t then
        if vs.isEmpty then dst := dst.drop 1
        else if pasteSpace then dst := " " :: dst
      else if !a.isEmpty && !b.isEmpty then
        let ab := a ++ b
        if (lex ab).length == 1 then
          dst := ab :: dst.drop 1
          vs := vs.drop 1
        else
          warning := "pasting " ++ quote a ++ " and " ++ quote b ++ " does not give a valid preprocessing token"
          dst := " " :: dst
    dst := vs.reverse ++ dst
  return ((dst.reverse.filter (· != "")), warning)

structure Expanded where
  out : Tokens
  count : Nat
  warning : String := ""
  deriving Inhabited

-- An end marker re-enables each macro after its replacement has been rescanned.
def expand (depth : Nat) (ctx : Context) (ts : Tokens) (count : Nat) : Except String Expanded := do
  match depth with
  | 0 => throw "macro expansion too deep"
  | depth+1 =>
    let mut stack := ts
    let mut dst := []
    let mut hidden : Tokens := []
    let mut ctr := count
    let mut warning := ""
    for _ in [:ts.length + 100000] do
      let t :: rest := stack | return ⟨dst.reverse,ctr,warning⟩
      stack := rest
      if t == "" then
        hidden := hidden.drop 1
        continue
      if !isId (first t) || hidden.contains t then
        dst := t :: dst
        continue
      if predefined.contains t && !t.startsWith "__has_" then
        let value := match t with
          | "__FILE__" => quote ctx.loc.file
          | "__LINE__" => toString ctx.loc.line
          | "__DATE__" => ctx.dt.1
          | "__TIME__" => ctx.dt.2
          | _ => toString ctr
        dst := value :: dst
        if t == "__COUNTER__" then ctr := ctr+1
        continue
      let some d := ctx.env.lookup t | dst := t :: dst; continue
      let mut raw := []
      let mut exp := []
      if let some params := d.params then
        let skipped := rest.takeWhile fun q => space q || q == ""
        let "(" :: args := rest.drop skipped.length | dst := t :: dst; continue
        let fixed := params.length - (if d.variadic then 1 else 0)
        let some (actual,tail) := collect args fixed d.variadic
          | throw ("EOF in invocation of macro '" ++ t ++ "'")
        if actual.length < fixed then throw ("macro '" ++ t ++ "' used with too few args")
        if actual.length > params.length then throw ("macro '" ++ t ++ "' used with too many args")
        stack := (skipped.filter (· == "")) ++ tail
        raw := params.zip (actual ++ [[]])
        for (p,a) in raw do
          if a.isEmpty || !d.body.contains p then
            exp := (p,a) :: exp
          else
            let e ← expand depth ctx a ctr
            ctr := e.count
            if !e.warning.isEmpty then warning := e.warning
            exp := exp ++ [(p,e.out)]
      let (rep,w) ← replaceArgs d raw exp
      if !w.isEmpty then warning := w
      hidden := t :: hidden
      stack := rep ++ "" :: stack
    throw "macro expansion too deep"

def resolveDefined (env : Env) (ts : Tokens) : Tokens := Id.run do
  let mut acc := []
  let mut todo := ts
  for _ in [:ts.length] do
    let tok :: rest := todo | break
    todo := rest
    if tok == "defined" then
      let paren := rest.head? == some "("
      let n := if paren then rest[1]?.getD "" else rest.headD ""
      todo := rest.drop (if paren then 3 else 1)
      acc := (if defined env n then "1" else "0") :: acc
    else acc := tok :: acc
  return acc.reverse

end Tiny.Macros
