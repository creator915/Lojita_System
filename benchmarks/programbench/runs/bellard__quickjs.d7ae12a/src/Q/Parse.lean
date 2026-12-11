import Q.Core
import Q.Lex
namespace Q.Parse
open Q.Core Q.Lex

structure PS where
  ts : Array Tok
  i : Nat := 0
  moduleMode : Bool := false
  fn : Nat := 0
  noIn : Bool := false
  strict : Bool := false

abbrev P := EStateM (String × Loc) PS
abbrev RecP := Nat → P Node
def cur (off := 0) : P Tok := do
  let r ← get
  return r.ts[r.i+off]?.getD (r.ts.back?.getD {})
def sym (off := 0) : P String := do return (← cur off).op
def takeT : P Tok := do
  let t ← cur
  modify fun r => {r with i := r.i+1}
  return t
def eat (s : String) : P Bool := do
  if (← sym) != s then return false
  discard takeT
  return true
def err {α : Type} (s : String) : P α := do throw (s, (← cur).l)
def eatIf (b : Bool) (s : String) : P Bool := if b then eat s else pure false
def want (s : String) : P Unit := do
  unless ← eat s do err ("expecting '" ++ s ++ "'")
def count : P Nat := do return (← get).ts.size
def newLine : P Bool := do
  let r ← get
  return (r.ts[r.i-1]?.getD {}).l.line < (← cur).l.line
def semi : P Unit := do
  unless (← eat ";") || (← newLine) || ["}","#eof"].contains (← sym) do err "expecting ';'"

def prec (s : String) : Nat :=
  if s == "," then 1
  else if ["=","+=","-=","*=","/=","%=","**=","&=","|=","^=","<<=",">>=",">>>=","&&=","||=","??=","=>"].contains s then 2
  else if s == "?" then 3
  else if ["||","??"].contains s then 4
  else if s == "&&" then 5
  else if s == "|" then 6
  else if s == "^" then 7
  else if s == "&" then 8
  else if ["==","===","!=","!=="].contains s then 9
  else if ["<",">","<=",">=","in","instanceof"].contains s then 10
  else if ["<<",">>",">>>"].contains s then 11
  else if ["+","-"].contains s then 12
  else if ["*","/","%"].contains s then 13
  else if s == "**" then 14
  else if ["--","++"].contains s then 16
  else if s == "(" then 17
  else if [".","?.","["].contains s then 18 else 0

def many (p : RecP) (stop : String) : P (List Node) := do
  let mut xs := #[]
  for _ in [:(← count)] do
    if ← eat stop then break
    if stop == "]" && (← sym) == "," then xs := xs.push (.mk "hole" "" [] (← cur).l)
    else xs := xs.push (← p 2)
    if ← eat stop then break
    want ","
  return xs.toList

def block (p : RecP) : P Node := do
  let l := (← cur).l
  want "{"
  let mut xs := #[]
  for _ in [:(← count)] do
    if ← eat "}" then break
    if (← sym) == "#eof" then err "unexpected token in expression: ''"
    xs := xs.push (← p 0)
  return .mk "block" "" xs.toList l

def fnBody (p : RecP) (arrow := false) : P Node := do
  modify fun r => {r with fn := r.fn+1}
  let b ← if arrow && (← sym) != "{" then p 2 else block p
  modify fun r => {r with fn := r.fn-1}
  return b

def func (p : RecP) (name flags : String) (l : Loc) : P Node := do
  want "("
  let ps ← many p ")"
  let b ← fnBody p
  let ids := (ps.filter (·.tag == "id")).map Node.text
  if ids.eraseDups.length != ids.length && ((← get).strict || (b.atN 0).text == "use strict") then
    throw ("duplicate argument names not allowed in this context",(b.atN 0).loc)
  return .mk "fn" name [.mk "params" flags ps l,b,.mk "end" "" [] (← cur).l] l

def fnExpr (p : RecP) (l : Loc) (decl async : Bool) : P Node := do
  let gen ← eat "*"
  let mut name := ""
  if (← cur).k == "id" then name := (← takeT).s
  else if decl then err "function name expected"
  func p name ((if async then "async" else "") ++ if gen then "*" else "") l

def entries (p : RecP) (cls : Bool) : P (List Node) := do
  let mut xs := #[]
  for _ in [:(← count)] do
    if ← eat "}" then break
    if ← eatIf cls ";" then continue
    let l := (← cur).l
    if ← eat "..." then
      xs := xs.push (.mk "spread" "" [← p 2] l)
    else
      let mut flag := ""
      if cls && (← sym) == "static" && (← sym 1) != "(" then discard takeT; flag := "static"
      if ["get","set","async"].contains (← sym) && !["(",":",",","}","="].contains (← sym 1) then
        flag := flag ++ (← takeT).s
      if ← eat "*" then flag := flag ++ "*"
      let mut key := ""
      let mut k : Node := default
      if ← eat "[" then k ← p 1; want "]"
      else
        if ["op","eof"].contains (← cur).k then err "invalid property name"
        key := (← takeT).s
        k := .mk "str" key [] l
      let mut v : Node := .mk "id" key [] l
      if (← sym) == "(" then v ← func p key flag l
      else if ← eat ":" then v ← p 2
      else if ← eat "=" then
        let x ← p 2
        v := if cls then x else .mk "bin" "=" [v,x] l
      else if cls then v := default
      xs := xs.push (.mk "entry" flag [k,v] l)
    if !cls && (← sym) != "}" then want ","
  return xs.toList

def clsExpr (p : RecP) (l : Loc) : P Node := do
  let name ← if (← cur).k == "id" && (← sym) != "extends" then do pure (← takeT).s else pure ""
  let parent ← if ← eat "extends" then p 15 else pure default
  want "{"
  return .mk "class" name (parent :: (← entries p true)) l

def atom (p : RecP) : P Node := do
  let t ← takeT
  let l := t.l
  let s := t.op
  if t.k == "str" || t.k == "num" || t.k == "re" || t.k == "tail" then
    return .mk (if t.k == "tail" then "str" else t.k) t.s [] l
  if t.k == "bad" then throw ("unexpected end of string",l)
  if t.k == "comment" then throw ("unexpected end of comment",l)
  if s == "await" && !(← get).moduleMode && (← get).fn == 0 then return .mk "id" s [] l
  if s == "#tpl" then
    let mut xs : Array Node := #[.mk "str" t.s [] l]
    for _ in [:(← count)] do
      xs := xs.push (← p 1)
      let a ← takeT
      xs := xs.push (.mk "str" a.s [] a.l)
      if a.k != "tpl" then break
    return .mk "tpl" "" xs.toList l
  if s == "function" then return ← fnExpr p l false false
  if s == "class" then return ← clsExpr p l
  if s == "new" then
    if ← eat "." then discard takeT; return .mk "id" "new.target" [] l
    let x ← p 18
    let pos := (← cur).l
    let args ← if ← eat "(" then many p ")" else pure []
    return .mk "new" "" (x::args) pos
  if s == "import" then
    if !(← get).moduleMode && (← sym) != "(" then err "expecting '('"
  if s == "async" && (← sym) == "function" then discard takeT; return ← fnExpr p l false true
  if s == "(" || (s == "async" && (← sym) == "(") then
    if s == "async" then discard takeT
    let xs ← many p ")"
    if (← sym) == "=>" then return .mk "params" (if s == "async" then s else "") xs l
    if s == "async" then return .mk "call" "" (.mk "id" s [] l::xs) l
    if xs.length == 1 then return xs.headD default
    return .mk "seq" "" xs l
  if s == "async" && (← sym 1) == "=>" then
    return .mk "params" "async" [.mk "id" (← takeT).s [] l] l
  if s == "{" then return .mk "object" "" (← entries p false) l
  if s == "[" then return .mk "array" "" (← many p "]") l
  if s == "..." then return .mk "spread" "" [← p 2] l
  if s == "yield" then
    let g ← eat "*"
    let x ← if [";","}"].contains (← sym) then pure default else p 2
    return .mk "un" (if g then "yield*" else s) [x] l
  if ["+","-","~","!","typeof","delete","void","await","++","--"].contains s then
    return .mk "un" s [← p 15] l
  if t.k == "id" then return .mk "id" s [] l
  throw ("unexpected token in expression: '" ++ t.s ++ "'",l)

def expr (p : RecP) (minP : Nat) : P Node := do
  if minP > 2 && (← sym) == "(" && (← sym 1) == ")" && (← sym 2) == "=>" then
    throw ("unexpected token in expression: ')'",(← cur 1).l)
  let mut a ← atom p
  for _ in [:(← count)] do
    let t ← cur
    let s := t.op
    let n := prec s
    if n < minP || (s == "in" && (← get).noIn) then break
    if n == 16 && (← newLine) then break
    discard takeT
    let chain := if (a.tag == "get" || a.tag == "call") && a.text == "?." then "?." else s
    if s == "=>" then
      let ps := if a.tag == "params" then a else Node.mk "params" "" [a] a.loc
      let b ← fnBody p true
      a := .mk "fn" "" [.mk "params" (ps.text ++ "arrow") ps.args a.loc,b,.mk "end" "" [] (← cur).l] a.loc
    else if s == "(" || (← eatIf (s == "?.") "(") then
      a := .mk "call" chain (a :: (← many p ")")) t.l
    else if s == "[" || (← eatIf (s == "?.") "[") then
      a := .mk "get" chain [a,← p 1] t.l
      want "]"
    else if n == 18 then
      let k ← takeT
      a := .mk "get" chain [a,.mk "str" k.s [] k.l] t.l
    else if n == 16 then a := .mk "post" s [a] t.l
    else if n == 3 then
      let x ← p 2
      want ":"
      a := .mk "cond" "" [a,x,← p 2] t.l
    else
      let b ← p (if n == 2 || n == 14 then n else n+1)
      a := .mk "bin" s [a,b] (if n == 2 then a.loc else t.l)
  return a

def decl (p : RecP) (loopVar : Bool) : P Node := do
  let t ← takeT
  let mut xs := #[]
  for _ in [:(← count)] do
    let l := (← cur).l
    if (← cur).k != "id" && !["[","{"].contains (← sym) then err "variable name expected"
    let a ← p 18
    let init ← if ← eat "=" then p 2 else pure default
    if t.s == "const" && init.tag == "" && !loopVar then err "missing initializer for const variable"
    xs := xs.push (.mk "binding" t.s [a,init] l)
    unless ← eat "," do break
  if !loopVar then semi
  return .mk "decl" t.s xs.toList t.l

def parens (p : RecP) : P Node := do
  want "("
  let a ← p 1
  want ")"
  return a

def forLoop (p : RecP) (l : Loc) : P Node := do
  discard (eat "await")
  want "("
  modify fun r => {r with noIn := true}
  let a ← if ["let","var","const"].contains (← sym) then decl p true
    else if (← sym) == ";" then pure default else p 1
  modify fun r => {r with noIn := false}
  if ["in","of"].contains (← sym) then
    let k ← takeT
    let b ← p 1
    want ")"
    return .mk "each" k.s [a,b,← p 0] l
  want ";"
  let b ← if (← sym) == ";" then pure default else p 1
  want ";"
  let c ← if (← sym) == ")" then pure default else p 1
  want ")"
  return .mk "for" "" [a,b,c,← p 0] l

def aliases (imp : Bool) : P (List Node) := do
  let mut xs := #[]
  let l := (← cur).l
  if imp && (← cur).k == "id" then
    xs := xs.push (.mk "default" (← takeT).s [] l)
    discard (eat ",")
  if ← eat "*" then
    let a ← if ← eat "as" then do pure (← takeT).s else pure ""
    xs := xs.push (.mk "*" a [] l)
  else if ← eat "{" then
    for _ in [:(← count)] do
      if ← eat "}" then break
      let k ← takeT
      let a ← if ← eat "as" then do pure (← takeT).s else pure k.s
      xs := xs.push (.mk k.s a [] l)
      if (← sym) != "}" then want ","
  return xs.toList

def stmt (p : RecP) : P Node := do
  let t ← cur
  let s := t.op
  let l := t.l
  if ← eat ";" then return default
  if s == "{" then return ← block p
  if s == "var" || s == "const" || (s == "let" && (← sym 1) != "=") then return ← decl p false
  if s == "function" || (s == "async" && (← sym 1) == "function") then
    if s == "async" then discard takeT
    discard takeT
    let f ← fnExpr p l true (s == "async")
    return .mk "funDecl" f.text [f] l
  if ← eat "class" then
    let f ← clsExpr p l
    return .mk "classDecl" f.text [f] l
  if s == "with" then
    if (← get).strict then err "invalid keyword: with"
    discard takeT
    return .mk "with" "" [← parens p,← p 0] l
  if ← eat "if" then
    let a ← parens p
    let b ← p 0
    let c ← if ← eat "else" then p 0 else pure default
    return .mk "cond" "" [a,b,c] l
  if ← eat "for" then return ← forLoop p l
  if ← eat "while" then return .mk "for" "" [default,← parens p,default,← p 0] l
  if ← eat "do" then
    let b ← p 0
    want "while"
    let c ← parens p
    discard (eat ";")
    return .mk "for" "do" [default,c,default,b] l
  if ← eat "try" then
    let b ← block p
    let mut k := default
    let mut c := default
    if ← eat "catch" then
      if (← sym) == "(" then k ← parens p
      c ← block p
    let fin ← if ← eat "finally" then block p else pure default
    return .mk "try" "" [b,k,c,fin] l
  if ← eat "switch" then
    let a ← parens p
    want "{"
    let mut xs := #[]
    for _ in [:(← count)] do
      if ← eat "}" then break
      if ["case","default"].contains (← sym) then
        let k ← takeT
        let val ← if k.s == "case" then p 1 else pure default
        want ":"
        xs := xs.push (.mk "case" k.s [val] k.l)
      else xs := xs.push (← p 0)
    return .mk "switch" "" (a::xs.toList) l
  if ["return","throw","continue","break"].contains s then
    if s == "return" && (← get).fn == 0 then err "return not in a function"
    discard takeT
    let x ← if [";","}","#eof"].contains (← sym) || (← newLine) then pure default else p 1
    semi
    return .mk s "" [x] l
  if s == "import" && (← get).moduleMode && !["(","."].contains (← sym 1) then
    discard takeT
    let xs ← aliases true
    if !xs.isEmpty || (← sym) == "from" then want "from"
    let path ← takeT
    if ← eat "with" then discard (p 2)
    semi
    return .mk "import" path.s xs l
  if s == "export" then
    if !(← get).moduleMode then err "unsupported keyword: export"
    discard takeT
    if ← eat "default" then
      let v ← p 2
      discard (eat ";")
      return .mk "exportDefault" "" [v] l
    if ["{","*"].contains (← sym) then
      let xs ← aliases false
      let path ← if ← eat "from" then do pure (← takeT).s else pure ""
      semi
      return .mk "exportList" path xs l
    return .mk "export" "" [← p 0] l
  let x ← p 1
  semi
  return x

def read : Nat → RecP
  | 0, _ => err "stack overflow"
  | n+1, k => if k == 0 then stmt (read n) else expr (read n) k

def program : P Node := do
  let mut xs := #[]
  let mut bindings : List (String × String) := []
  for _ in [:(← count)] do
    if (← sym) == "#eof" then break
    let k ← sym
    if ["let","var","const"].contains k && (← cur 1).k == "id" then
      let name := (← cur 1).s
      if let some old := bindings.lookup name then
        if old != "var" || k != "var" then
          let which := if old == "var" || k == "var" then "global" else "lexical"
          throw ("invalid redefinition of " ++ which ++ " identifier",(← cur 2).l)
      bindings := (name,k)::bindings
    xs := xs.push (← read 400 0)
  return .mk "program" "" xs.toList {}

def parse (src : String) (mod : Bool) (strict := false) : Except (String × Loc) Node :=
  let ts := lex src
  let strictMode := strict || mod || (ts[0]?.getD default).s == "use strict"
  match program.run {ts, moduleMode := mod, strict := strictMode} with
  | .ok x _ => .ok x
  | .error e _ => .error e

end Q.Parse
