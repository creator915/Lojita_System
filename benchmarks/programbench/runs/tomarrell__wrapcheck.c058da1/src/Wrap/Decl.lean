import Std.Data.HashMap
import Wrap.Syntax
namespace Wrap.Decl
open Wrap.Syntax

structure Param where
  name : String := ""
  ty : String := ""
  deriving Inhabited, Repr

structure Fn where
  pkg : String := ""
  name : String := ""
  recv : Param := {}
  generics : List Param := []
  params : List Param := []
  results : List Param := []
  iface : Bool := false
  -- "var" and "field" are callables, but have a different type string
  kind : String := "func"
  deriving Inhabited, Repr

structure Body where
  f : Fn
  l : Nat
  r : Nat
  deriving Inhabited

structure Index where
  roots : Map Bool := {}
  names : Map String := {}
  typeVars : Map (List String) := {}
  inferred : Map (String × Nat) := {}
  funcs : Map Fn := {}
  aliases : Map String := {}
  fields : Map String := {}
  interfaces : Map Bool := {}
  embeds : Map (List String) := {}
  deriving Inhabited

def qualify (pkg name : String) : String :=
  if pkg.isEmpty then name else pkg ++ "." ++ name

def baseTy (s : String) : String :=
  if s.startsWith "interface{" then s else
  let s := if s.startsWith "*" then (s.drop 1).toString else s
  (s.splitOn "[").headD s

def Fn.key (f : Fn) : String :=
  qualify (if f.recv.ty.isEmpty then f.pkg else baseTy f.recv.ty) f.name

def resolveType (idx : Index) (t : String) (keepAliases : Bool := true) : String := Id.run do
  let mut s := t
  for _ in [:16] do
    let core := (s.splitOn "]").getLast?.getD s
    let core := (core.dropWhile fun c => c == '*' || c == '.').toString
    let some u := idx.aliases[core]? | break
    if core.isEmpty || u == core then break
    if keepAliases && idx.roots.contains (String.intercalate "." (core.splitOn ".").dropLast) then break
    s := (s.dropEnd core.length).toString ++ u
  return s

def fmtParam (idx : Index) (p : Param) : String :=
  (if p.name == "" then "" else p.name ++ " ") ++ resolveType idx p.ty

def fmtArgs (idx : Index) (ps : List Param) : String :=
  String.intercalate ", " (ps.map (fmtParam idx))

def Fn.suffixStr (f : Fn) (idx : Index) : String :=
  let typarams := if f.generics.isEmpty then "" else "[" ++ fmtArgs idx f.generics ++ "]"
  let out := match f.results with
    | [] => ""
    | [p] => if p.name == "" then " " ++ fmtParam idx p else " (" ++ fmtParam idx p ++ ")"
    | ps => " (" ++ fmtArgs idx ps ++ ")"
  typarams ++ "(" ++ fmtArgs idx f.params ++ ")" ++ out

def Fn.signature (f : Fn) (idx : Index) : String :=
  let receiver := if f.recv.ty.startsWith "interface{" then "interface" else f.recv.ty
  let nm := if receiver == "" then qualify f.pkg f.name else "(" ++ receiver ++ ")." ++ f.name
  if f.kind == "cast" then "type error interface{Error() string}"
  else if f.kind == "func" then "func " ++ nm ++ f.suffixStr idx
  else f.kind ++ " " ++ (if f.kind == "field" then f.name else nm) ++ " func" ++ f.suffixStr idx

def builtIn (s : String) : Bool :=
  ["any","comparable","error","string","bool","int","byte","rune","uint","uintptr",
   "int8","int16","int32","int64","uint8","uint16","uint32","uint64","float32","float64",
   "complex64","complex128","func","map","chan","interface","struct"].contains s

-- Render a type in go/types notation, expanding import aliases and keeping
-- generic variables unqualified. Labels inside a function type are not types.
def typeStr (src : Source) (l r : Nat) (vars : List String := []) : String := Id.run do
  let ts := src.ts
  if l >= r then return ""
  let mut s := ""
  let mut skip := l
  let mut prev := ""
  for i in [l:r] do
    if i < skip then continue
    let w := get ts i
    let nxt := get ts (i+1)
    if w == ";" && (nxt == "}" || i+1 == r) then continue
    let space := prev == "," || prev == ";" || (prev == "chan" && w != "<-") || (prev == "<-" && w != "chan") || prev == "|"
      || w == "|" || (prev == ")" && w != "," && w != ")")
      || (prev != "map" && isIdent prev && (isIdent w || w == "*" || w == "..."))
    if space then s := s.push ' '
    if isIdent w && nxt == "." && i+2 < r then
      s := s ++ qualify (src.imports[w]?.getD w) (get ts (i+2))
      skip := i+3
    else if isIdent w && !builtIn w && !vars.contains w &&
        !((isIdent nxt || nxt == "*" || nxt == "..." || (nxt == "[" && get ts (i+2) == "]")) && i+1 < r) && !(nxt == "(" && prev == "{") then
      s := s ++ qualify src.pkg w
    else s := s ++ w
    prev := w
  return s

def hasName (ts : Code) (a b : Nat) : Bool :=
  if !isIdent (get ts a) || a+1 >= b || ["chan","map","interface","func","struct"].contains (get ts a) then false
  else if get ts (a+1) == "[" then after ts (a+1) < b
  else get ts (a+1) != "."

def params (src : Source) (l r : Nat) (vars : List String := []) : List Param := Id.run do
  let spans := parts src.ts l r
  let named := spans.any fun (a,b) => hasName src.ts a b
  let mut acc := []
  let mut ty := ""
  for (a,b) in spans.reverse do
    if !named then ty := typeStr src a b vars
    else if b > a+1 then ty := typeStr src (a+1) b vars
    let p : Param := {name := if named then get src.ts a else "", ty}
    acc := p :: acc
  return acc

def formals (src : Source) (lo hi : Nat) (f : Fn) : Fn := Id.run do
  let ts := src.ts
  let mut j := lo
  let mut gens := []
  if get ts j == "[" then
    gens := params src (j+1) (after ts j-1)
    j := after ts j
  let vars := gens.map Param.name
  if get ts j != "(" then return f
  let a := after ts j
  let args := params src (j+1) (a-1) vars
  let results := if a >= hi then []
    else if get ts a == "(" then params src (a+1) (after ts a-1) vars
    else [{ty := typeStr src a hi vars : Param}]
  return {f with generics := gens, params := args, results}

def memberDecls (src : Source) (idx : Index) (ty : String) (l r : Nat) (iface : Bool) : Index := Id.run do
  let ts := src.ts
  let mut idx := idx
  if iface then idx := { idx with interfaces := idx.interfaces.insert ty true }
  for (a,b) in parts ts l r ";" do
    let first := get ts a
    if iface && get ts (a+1) == "(" then
      let f := formals src (a+1) b { pkg := src.pkg, name := first, recv := {ty}, iface := true }
      idx := {idx with funcs := idx.funcs.insert f.key f}
    else
      let b := if (get ts (b-1)).startsWith "`" || (get ts (b-1)).startsWith "\"" then b-1 else b
      let fields := params src a b
      for fld in fields do
        if fld.name == "" then
          let prev := idx.embeds[ty]?.getD []
          let nm := ((baseTy fld.ty).splitOn ".").getLast?.getD ""
          idx := {idx with embeds := idx.embeds.insert ty (fld.ty :: prev),
                           fields := idx.fields.insert (qualify ty nm) fld.ty}
        else
          let key := qualify ty fld.name
          idx := {idx with fields := idx.fields.insert key fld.ty}
          if get ts (a+1) == "func" then
            let f := formals src (a+2) b {name := fld.name, kind := "field", pkg := src.pkg}
            idx := {idx with funcs := idx.funcs.insert key f}
  return idx

def typeDecl (src : Source) (idx : Index) (a b : Nat) : Index := Id.run do
  let ts := src.ts
  let ty := qualify src.pkg (get ts a)
  let mut j := a+1
  let mut idx := idx
  if get ts j == "[" && hasName ts (j+1) (after ts j-1) then
    let vars := (params src (j+1) (after ts j-1)).map (fun p => qualify src.pkg p.name)
    idx := {idx with typeVars := idx.typeVars.insert ty vars}
    j := after ts j
  let k := get ts j
  if k == "=" then return {idx with aliases := idx.aliases.insert ty (typeStr src (j+1) b)}
  if (k == "struct" || k == "interface") && get ts (j+1) == "{" then
    return memberDecls src idx ty (j+2) (after ts (j+1)-1) (k == "interface")
  return idx

-- Record package initializers without retaining entire dependency syntax
-- trees. A factory can be declared in a lexically later file.
def initGlobal (src : Source) (idx : Index) (a eq b : Nat) : Index := Id.run do
  let ts := src.ts
  let mut i := eq+1
  if i >= b then return idx
  let addr := get ts i == "&"
  if addr then i := i+1
  let first := get ts i
  let mut name := qualify src.pkg first
  if get ts (i+1) == "." then
    name := qualify (src.imports[first]?.getD first) (get ts (i+2))
    i := i+2
  let kind := get ts (i+1)
  let mut idx := idx
  let mut n := 0
  for (start,_) in parts ts a eq do
    let key := qualify src.pkg (get ts start)
    if first == "new" && get ts (i+1) == "(" then
      idx := {idx with fields := idx.fields.insert key ("*" ++ typeStr src (i+2) (after ts (i+1)-1))}
    else if kind == "{" then
      idx := {idx with fields := idx.fields.insert key ((if addr then "*" else "") ++ name)}
    else if kind == "(" && first != "func" then
      idx := {idx with inferred := idx.inferred.insert key (name,n)}
    else if first == "func" then
      let e := findTop ts (i+1) b ["{"]
      let f := formals src (i+1) e {name := get ts start,kind := "var",pkg := src.pkg}
      idx := {idx with funcs := idx.funcs.insert key f}
    n := n+1
  return idx

def declarations (src : Source) (idx : Index) : Index × List Body := Id.run do
  let ts := src.ts
  let mut idx := idx
  let mut bodies := []
  for (l,r) in parts ts 0 ts.size ";" do
    let k := get ts l
    if k == "func" then
      let meth := get ts (l+1) == "("
      let j := if meth then after ts (l+1) else l+1
      let recv := if meth then (params src (l+2) (j-1)).headD {} else {}
      let mut e := findTop ts (j+1) r ["{"]
      if e < r && ["interface","struct"].contains (get ts (e-1)) then
        if get ts (e-1) == "interface" then
          idx := memberDecls src idx (typeStr src (e-1) (after ts e)) (e+1) (after ts e-1) true
        e := findTop ts (after ts e) r ["{"]
      let f := formals src (j+1) e {pkg := src.pkg,name := get ts j,recv}
      idx := {idx with funcs := idx.funcs.insert f.key f}
      if e < r then bodies := {f, l := e+1, r := after ts e - 1 : Body} :: bodies
    if k == "type" || k == "var" then
      let defs := if get ts (l+1) == "(" then parts ts (l+2) (r-1) ";" else [(l+1,r)]
      for (a,b) in defs do
        if k == "type" then idx := typeDecl src idx a b
        else
          let e := findTop ts a b ["="]
          if e == a+1 || get ts (e-2) == "," then idx := initGlobal src idx a e b
          if get ts (a+1) == "func" then
            let f := formals src (a+2) e {pkg := src.pkg,name := get ts a,kind := "var"}
            idx := {idx with funcs := idx.funcs.insert f.key f}
          for p in params src a e do
            if p.name != "" then
              idx := {idx with fields := idx.fields.insert (qualify src.pkg p.name) p.ty}
  return (idx,bodies.reverse)

end Wrap.Decl
