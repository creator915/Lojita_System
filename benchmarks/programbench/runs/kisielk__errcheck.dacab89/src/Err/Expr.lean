import Err.Types
import Err.Go
import Err.Lex
import Std.Data.HashMap
namespace Err.Expr
open Err.Types Err.Go Err.Lex

structure Call where
  pos : Nat
  results : List String
  name : String
  pkg : String
  full : String
  via : String
  deriving Repr, Inhabited

structure Value where
  ty : String := ""
  sig : Option Signature := none
  name : String := ""
  pkg : String := ""
  full : String := ""
  via : String := ""
  isType : Bool := false
  imported : String := ""
  call : Option Call := none
  assertion : Option Nat := none
  deriving Repr, Inhabited

structure Env where
  db : Symbols
  locals : Names := []
  deriving Inhabited

def ofSig (f : Signature) (qualified : Bool) (via := "") : Value :=
  {ty := funcTy f.results, sig := some f, name := f.name, pkg := f.pkg,
   full := if qualified then f.full else "", via}

def global (db : Symbols) (pkg name : String) (qualified : Bool) : Option Value := do
  let key := pkg ++ "." ++ name
  if let some f := db.funcs[key]? then return ofSig f qualified
  if let some t := db.vars[key]? then return {ty := t,pkg,name}
  if db.types.contains key then return {ty := key, isType := true,pkg,name}
  none

def identifier (s : Source) (env : Env) (w : String) : Value := Id.run do
  if let some t := env.locals.lookup w then return {ty := t,pkg := s.pkg,name := w}
  if let some p := s.imports.lookup w then return {imported := p}
  if let some v := global env.db s.pkg w false then return v
  for (k,p) in s.imports do
    if k == "." then
      if let some v := global env.db p w false then return v
  if w == "recover" then return ofSig {name := w, results := ["error"]} false
  if builtin w then return {ty := w, isType := true, name := w}
  if w.startsWith "\"" || w.startsWith "`" then return {ty := "string"}
  if w.toList.head?.any Char.isDigit then return {ty := "int"}
  return {name := w, pkg := s.pkg}

def selector (s : Source) (env : Env) (v : Value) (w : String) : Value := Id.run do
  if !v.imported.isEmpty then
    return (global env.db v.imported w true).getD {pkg := v.imported, name := w}
  let key := baseType v.ty
  if let some f := method env.db v.ty w then
    return ofSig f true (if env.db.types.getD key "" == "interface{}" then key else "")
  let t := env.db.vars.getD (key ++ "." ++ w) ""
  return {ty := t, name := w, pkg := s.pkg}

def fromFunc (db : Symbols) (ty : String) : List String :=
  let t := if ty.startsWith "@" then ty else db.types.getD ty ""
  if t.startsWith "@" then
    let raw := (t.drop 1).toString
    if raw.isEmpty then [] else raw.splitOn "\x1f"
  else []

def specialize (s : Source) (f : Signature) (explicitT : List String) (args : List Span)
    (infer : Nat → Nat → String) : List String := Id.run do
  if f.generics.isEmpty then return f.results
  let mut sub : Names := []
  for (param,constr) in f.generics, i in [0:f.generics.length] do
    let key := f.pkg ++ "." ++ param
    let mut t := explicitT[i]?.getD ""
    if t.isEmpty then
      for (_,pty) in f.params, (a,b) in args do
        if pty == key then t := infer a b
    if t.isEmpty then t := constr
    sub := (key,t) :: sub
  return f.results.map fun t => (sub.lookup t).getD t

def invoke (s : Source) (env : Env) (v : Value) (i : Nat) (gen : List String)
    (infer : Nat → Nat → String) : Value :=
  let res :=
    if v.isType then [v.ty]
    else if v.name == "new" && v.sig.isNone then ["*" ++ typeAt s (i+1)]
    else if v.name == "make" && v.sig.isNone then [typeAt s (i+1)]
    else match v.sig with
    | some f => if f.generics.isEmpty then f.results else specialize s f gen (group s i) infer
    | none => fromFunc env.db v.ty
  {ty := res.headD "", call := some ⟨i,res,v.name,v.pkg,v.full,v.via⟩}

-- Locate the parameter list of either a declared function or a literal,
-- also returning receiver and type-parameter bindings.
def funcParams (s : Source) (i : Nat) (declared : Bool) : Nat × Names := Id.run do
  let mut p := i+1
  let mut vars := []
  if declared then
    if s.w p == "(" then
      vars := fieldsWith s (group s p) (typeAt s)
      p := s.next p
    p := p+1
    if s.w p == "[" then
      vars := fieldsWith s (group s p) (typeAt s) ++ vars
      p := s.next p
  return (p,vars)

def bodyAt (s : Source) (params : Nat) : Nat := Id.run do
  let mut j := s.next params
  for _ in [j:s.ts.size] do
    if ["{",";","}",",",")","="].contains (s.w j) then break
    if ["struct","interface"].contains (s.w j) && s.w (j+1) == "{" then j := s.next (j+1)
    else j := s.next j
  return j

def literal (s : Source) (start : Nat) : Value × Nat :=
  let sig := getSig s "" "" (start+1)
  let body := bodyAt s (start+1)
  (ofSig sig false, if s.w body == "{" then s.next body else body)

def primaryAux (s : Source) (env : Env) : Nat → Nat → Nat → Value × Nat
  | 0,lo,_ => ({},lo)
  | n+1,lo,hi => Id.run do
    if lo >= hi then return ({},lo)
    let parse := primaryAux s env n
    let word := s.w lo
    if word == "&" || word == "*" then
      let (v,j) := parse (lo+1) hi
      return ({ty := if word == "&" then "*" ++ v.ty else if v.isType then "*" ++ v.ty else bare v.ty,
               isType := v.isType}, j)
    let (first,k) :=
      if word == "(" then
        let v := (parse (lo+1) (s.m lo)).1
        (({ty := v.ty,sig := v.sig,isType := v.isType} : Value), s.next lo)
      else if word == "func" then literal s lo
      else if word == "[" || word == "map" then
        let p := s.next (if word == "map" then lo+1 else lo)
        let e := if s.w (p+1) == "." then p+3 else p+1
        (({ty := typeAt s lo,isType := true} : Value), e)
      else (identifier s env word,lo+1)
    let mut v := first
    let mut i := k
    let mut gen := []
    for _ in [k:hi] do
      if i >= hi then break
      match s.w i with
      | "." =>
        if s.w (i+1) == "(" then
          v := {ty := typeAt s (i+2), assertion := some i}
          i := s.next (i+1)
        else
          v := selector s env v (s.w (i+1))
          i := i+2
      | "[" =>
        if v.sig.isSome || v.isType then
          gen := (group s i).map fun x => typeAt s x.1
          v := {v with name := "", full := "", via := "", ty := if v.isType then withArgs v.ty gen else v.ty}
        else
          let t := if v.ty.startsWith "map[]" then (v.ty.drop 5).toString
            else (v.ty.dropPrefix "[]").toString
          v := {ty := t}
        i := s.next i
      | "{" =>
        if !v.isType then break
        v := {ty := v.ty}
        i := s.next i
      | "(" =>
        if s.m i < i || s.m i >= hi then break
        v := invoke s env v i gen fun a b => (parse a b).1.ty
        i := s.next i
        gen := []
      | _ => break
    return (v,i)

def primary (s : Source) (env : Env) := primaryAux s env 48

def values (s : Source) (env : Env) (rs : List Span) : List Value :=
  rs.map fun (a,b) =>
    let (v,j) := primary s env a b
    if j == b then v else {ty := v.ty}

def resultTypes (vs : List Value) : List String :=
  match vs with
  | [v] => match v.call with
    | some c => c.results
    | none => [v.ty]
  | _ => vs.map (·.ty)

def inferGlobals (db : Symbols) (s : Source) : Symbols := Id.run do
  let mut sy := db
  for (i,j) in parts s 0 s.ts.size ";" do
    if s.w i != "var" then continue
    for (a,e) in specs s (i+1) j do
      let k := varTypePos s a e
      if s.w k == "=" then
        let ts := resultTypes (values s {db := sy} (parts s (k+1) e))
        for (p,_) in parts s a k, t in ts do
          if !t.isEmpty then sy := {sy with vars := sy.vars.insert (s.pkg ++ "." ++ s.w p) t}
  return sy

end Err.Expr
