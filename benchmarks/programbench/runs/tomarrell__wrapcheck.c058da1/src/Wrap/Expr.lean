import Std.Data.HashMap
import Wrap.Syntax
import Wrap.Decl
namespace Wrap.Expr
open Wrap.Syntax Wrap.Decl

structure Origin where
  f : Fn
  selector : Bool := false
  iface : String := ""
  deriving Inhabited, Repr

structure Value where
  ty : String := ""
  origin : Option Origin := none
  callable : Option Origin := none
  deriving Inhabited, Repr

structure Binding where
  value : Value
  stop : Nat
  deriving Inhabited

abbrev Env := Map (List Binding)

def visible (env : Env) (name : String) (i : Nat) :=
  (env[name]?.getD []).dropWhile (fun b => b.stop <= i)

def bindVar (env : Env) (name : String) (i stop : Nat) (v : Value) (decl : Bool) : Env := Id.run do
  if name == "" || name == "_" then return env
  let prev := visible env name i
  if let b :: bs := prev then
    if !decl || b.stop == stop then
      let ty := if b.value.ty.isEmpty then v.ty else b.value.ty
      return env.insert name ({value := {v with ty},stop := b.stop} :: bs)
  return env.insert name ({value := v,stop} :: prev)

def memberKey (idx : Index) (recv name : String) : String := Id.run do
  let ty := baseTy (resolveType idx recv false)
  let mut pending := [ty]
  let mut seen := []
  for _ in [:64] do
    let t :: rest := pending | break
    pending := rest
    if seen.contains t then continue
    seen := t :: seen
    let k := qualify t name
    if idx.funcs.contains k || idx.fields.contains k then return k
    let more := idx.embeds[t]?.getD []
    pending := pending ++ more.map fun e => baseTy (resolveType idx e false)
  return qualify ty name

def ifaceName (idx : Index) (ty : String) : String :=
  if ty.startsWith "interface{" then "interface" else
  let nm := (ty.splitOn ".").getLast?.getD ""
  let path := (ty.dropEnd (nm.length+1)).toString
  qualify (idx.names[path]?.getD ((path.splitOn "/").getLast?.getD path)) nm

def lookupTy (idx : Index) (key fallback : String) : String := Id.run do
  if let some ty := idx.fields[key]? then return ty
  if let some (name,n) := idx.inferred[key]? then
    if let some f := idx.funcs[name]? then
      if let some p := f.results[n]? then return p.ty
  return fallback

def substType (vars args : List String) (s : String) : String :=
  (vars.zip args).foldl (fun ty (v,a) => ty.replace v a) s

def specialize (idx : Index) (ty : String) (f : Fn) : Fn := Id.run do
  if !ty.endsWith "]" || f.recv.ty.isEmpty then return f
  let recv := baseTy ty
  let some vars := idx.typeVars[recv]? | return f
  if baseTy f.recv.ty != recv then return f
  let t := if ty.startsWith "*" then (ty.drop 1).toString else ty
  let args := (((t.drop (recv.length+1)).dropEnd 1).toString.splitOn ", ")
  let vars := if f.recv.ty.endsWith "]" then
      ((((f.recv.ty.splitOn "[").getLast?.getD "").dropEnd 1).toString.splitOn ", ") else vars
  let sub := fun (p : Param) => {p with ty := substType vars args p.ty}
  let rn := if f.recv.ty.startsWith "*" then "*" ++ t else t
  return {f with recv := {f.recv with ty := rn},params := f.params.map sub,results := f.results.map sub}

def select (idx : Index) (ty name : String) : Value :=
  let recv := baseTy (resolveType idx ty false)
  let key := memberKey idx recv name
  match idx.funcs[key]? with
  | some f =>
    let f := specialize idx ty f
    let iface := if idx.interfaces.contains recv then ifaceName idx recv else ""
    {callable := some {f,selector := true,iface}}
  | none => {ty := lookupTy idx key (qualify recv name)}

def ident (idx : Index) (src : Source) (env : Env) (i : Nat) : Value := Id.run do
  let name := get src.ts i
  if let b :: _ := visible env name i then return b.value
  if let some p := src.imports[name]? then return {ty := p}
  let key := qualify src.pkg name
  if let some f := idx.funcs[key]? then return {callable := some {f}}
  if idx.fields.contains key || idx.inferred.contains key then return {ty := lookupTy idx key ""}
  if name == "error" then
    return {callable := some {f := {name,kind := "cast",results := [{ty := "error"}]}}}
  if let some p := src.imports["."]? then
    if let some f := idx.funcs[qualify p name]? then return {callable := some {f}}
  return {ty := key}

def resultTy (f : Fn) (i : Nat) := ((f.results[i]?).getD {}).ty

-- Follow Go primary-expression chains, without descending into argument
-- lists. Only a call at the root contributes provenance to an assignment.
def expression (idx : Index) (src : Source) (env : Env) (l r : Nat) : Value := Id.run do
  let ts := src.ts
  if l >= r then return {}
  let mut v : Value := {}
  let mut j := l
  let mut init := true
  let mut direct := true
  for _ in [l:r] do
    if j >= r then break
    let s := get ts j
    if init then
      if s == "&" || s == "*" then
        j := j+1
        direct := false
        continue
      if s == "(" then
        if after ts j == r then return {}
        j := j+1
        direct := false
        continue
      if s == "func" then
        let body := findTop ts (j+1) r ["{"]
        let f := formals src (j+1) body {}
        if after ts body == r then return {callable := some {f}}
        return {}
      if s == "new" && get ts (j+1) == "(" then
        v := {ty := "*" ++ typeStr src (j+2) (after ts (j+1)-1)}
        j := after ts (j+1)
      else
        v := {ident idx src env j with origin := none}
        j := j+1
      init := false
    else if s == "." then
      if get ts (j+1) == "(" then
        v := {ty := typeStr src (j+2) (after ts (j+1)-1)}
        j := after ts (j+1)
      else
        v := select idx v.ty (get ts (j+1))
        j := j+2
      direct := true
    else if s == "(" then
      if let some o := v.callable then
        v := {ty := resultTy o.f 0, origin := if direct then some o else none}
      else v := {ty := v.ty}
      j := after ts j
    else if s == "{" || s == "[" then
      let ty := if s == "[" && idx.typeVars.contains v.ty then v.ty ++ typeStr src j (after ts j)
        else if s == "[" && v.ty.contains "]" then (v.ty.splitOn "]").getLast?.getD "" else v.ty
      v := {ty}
      j := after ts j
    else if s == ")" then
      v := {ty := v.ty}
      j := j+1
    else return {}
  return v

def assign (idx : Index) (src : Source) (env : Env) (names : List Param)
    (l r stop : Nat) (decl : Bool) : Env := Id.run do
  let spans := parts src.ts l r
  let vals := spans.map fun (a,b) => expression idx src env a b
  let first := (vals.headD ({} : Value)).origin
  let mut out := env
  let mut n := 0
  for param in names do
    let mut v := (vals[n]?).getD ({} : Value)
    if n > 0 && vals.length == 1 then
      if let some o := first then v := {ty := resultTy o.f n}
    if param.ty != "" then v := {v with ty := param.ty}
    if let some o := v.callable then
      v := {v with callable := some {f := {o.f with name := param.name, kind := "var", pkg := "",recv := {}}}}
    out := bindVar out param.name l stop {v with origin := first} decl
    n := n+1
  return out

def varSpec (idx : Index) (src : Source) (env : Env) (l r stop : Nat) : Env := Id.run do
  let ts := src.ts
  let j := findTop ts l r ["="]
  let ps := if j < r && (get ts (j-1) == "," || j == l+1 || get ts (j-2) == ",") then
      (parts ts l j).map fun (a,_) => {name := get ts a : Param}
    else params src l j
  return assign idx src env ps (j+1) r stop true

def globalVars (idx : Index) (src : Source) (env : Env) : Env := Id.run do
  let ts := src.ts
  let mut env := env
  for (l,r) in parts ts 0 ts.size ";" do
    if get ts l == "var" then
      let specs := if get ts (l+1) == "(" then parts ts (l+2) (r-1) ";" else [(l+1,r)]
      for (a,b) in specs do
        env := varSpec idx src env a b (ts.size+1)
  return env

end Wrap.Expr
