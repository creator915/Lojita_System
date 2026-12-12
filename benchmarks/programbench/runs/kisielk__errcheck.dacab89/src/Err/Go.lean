import Err.Types
import Err.Lex
import Std.Data.HashMap
namespace Err.Go
open Err.Types Err.Lex

abbrev Span := Nat × Nat
abbrev Names := List (String × String)

structure Source where
  file : String
  pkg : String
  lines : Array String
  ts : Tokens
  imports : Names := []
  deriving Inhabited

def Source.t (s : Source) (i : Nat) : Tok := s.ts[i]?.getD {}
def Source.w (s : Source) (i : Nat) := (s.t i).s
def Source.m (s : Source) (i : Nat) := (s.t i).mate
def Source.next (s : Source) (i : Nat) := (max i (s.m i)) + 1

-- All spans are half-open; advancing over balanced tokens preserves nested lists.
def seek (s : Source) (lo hi : Nat) (stops : List String) : Nat := Id.run do
  let mut i := lo
  for _ in [lo:hi] do
    if i >= hi || stops.contains (s.w i) then break
    i := s.next i
  return min i hi

def parts (s : Source) (lo hi : Nat) (sep := ",") : List Span := Id.run do
  let mut i := lo
  let mut acc := []
  for _ in [lo:hi] do
    if i >= hi then break
    let j := seek s i hi [sep]
    if i < j then acc := (i,j) :: acc
    i := j+1
  return acc.reverse

def group (s : Source) (i : Nat) : List Span := parts s (i+1) (s.m i)

def specs (s : Source) (i hi : Nat) : List Span :=
  if s.w i == "(" then parts s (i+1) (s.m i) ";" else [(i,hi)]

def unquote (str : String) : String := ((str.drop 1).dropEnd 1).toString

def source (names : Names) (pkg file text : String) : Source := Id.run do
  let s : Source := {pkg,file,ts := lex text,lines := (text.splitOn "\n").toArray}
  let mut imports := []
  for (i,j) in parts s 0 s.ts.size ";" do
    if s.w i == "import" then
      for (a,e) in specs s (i+1) j do
        let p := unquote (s.w (e-1))
        let alias := if e-a > 1 then s.w a else
          (names.lookup p).getD ((p.splitOn "/").getLast?.getD p)
        imports := (alias,p) :: imports
  return {s with imports}

def builtin (w : String) := ["int","bool","byte","string","uintptr","uint","uint8","uint16",
  "uint32","uint64","int8","int16","int32","int64","float32","float64","complex64",
  "complex128","error","any","rune","comparable"].contains w

def bare (t : String) := (t.dropPrefix "*").toString

def baseType (t : String) := ((bare t).splitOn "[").headD ""

def withArgs (t : String) (args : List String) :=
  if args.isEmpty then t else t ++ "[" ++ String.intercalate ", " args ++ "]"

def typeArgs (t : String) : List String :=
  if !t.endsWith "]" then [] else
    let rest := ((bare t).drop ((baseType t).length+1)).dropEnd 1
    rest.toString.splitOn ", "

def qual (s : Source) (i : Nat) : String :=
  let w := s.w i
  if s.w (i+1) == "." && isIdent (s.w (i+2)) then
    ((s.imports.lookup w).getD w) ++ "." ++ s.w (i+2)
  else if builtin w then w else s.pkg ++ "." ++ w

def funcTy (rets : List String) := "@" ++ String.intercalate "\x1f" rets

def namedField (s : Source) (a b : Nat) : Bool :=
  let h := s.w a
  b > a+1 && isIdent h && !["chan","func","struct","interface","map"].contains h &&
    s.w (a+1) != "." && (s.w (a+1) != "[" || s.next (a+1) < b)

-- In (a, b T), a and b share a type; in (A, B), both fields are unnamed.
def fieldsWith (s : Source) (items : List Span) (ty : Nat → String) : Names := Id.run do
  let mut shared := ""
  let mut rows := []
  for (a,b) in items.reverse do
    if namedField s a b then
      shared := ty (a+1)
      rows := (s.w a,shared) :: rows
    else if !shared.isEmpty && b == a+1 && isIdent (s.w a) then
      rows := (s.w a,shared) :: rows
    else
      shared := ""
      rows := ("",ty a) :: rows
  return rows

def resultFields (s : Source) (i : Nat) (ty : Nat → String) : Names :=
  match s.w i with
  | "(" => fieldsWith s (group s i) ty
  | ";" | "{" | "}" | ")" | "," | "" | "=" => []
  | _ => [("",ty i)]

def aggregate (s : Source) (i : Nat) :=
  if s.m (i+1) == i+2 then s.w i ++ "{}"
  else s.w i ++ "#" ++ s.file ++ ":" ++ toString i

def tyAux (s : Source) : Nat → Nat → String
  | 0,_ => ""
  | n+1,i =>
    let more := tyAux s n
    match s.w i with
    | "*" | "..." => "*" ++ more (i+1)
    | "(" => more (i+1)
    | "[" => "[]" ++ more (s.next i)
    | "map" => "map[]" ++ more (s.next (i+1))
    | "func" => funcTy ((resultFields s (s.next (i+1)) more).map Prod.snd)
    | "interface" | "struct" => aggregate s i
    | w =>
      if !isIdent w then "" else
      let after := if s.w (i+1) == "." then i+3 else i+1
      if s.w after == "[" then
        withArgs (qual s i) ((group s after).map fun p => more p.1)
      else qual s i

def typeAt (s : Source) := tyAux s 32

structure Signature where
  pkg : String := ""
  recv : String := ""
  name : String := ""
  results : List String := []
  params : Names := []
  generics : Names := []
  deriving Inhabited, Repr

def Signature.full (f : Signature) :=
  if f.recv.isEmpty then f.pkg ++ "." ++ f.name
  else if f.recv.startsWith "interface#" then "(interface)." ++ f.name
  else "(" ++ f.recv ++ ")." ++ f.name

def getSig (s : Source) (name recv : String) (i : Nat) : Signature :=
  let (params,gen) := if s.w i == "[" then
      (s.next i, fieldsWith s (group s i) (typeAt s))
    else (i,[])
  {pkg := s.pkg, name, recv, generics := gen,
   params := fieldsWith s (group s params) (typeAt s),
   results := (resultFields s (s.next params) (typeAt s)).map Prod.snd}

structure Symbols where
  funcs : Std.HashMap String Signature := {}
  vars : Std.HashMap String String := {}
  types : Std.HashMap String String := {}
  embeds : Std.HashMap String (List String) := {}
  aliases : Std.HashMap String String := {}
  deriving Inhabited

def addSig (sy : Symbols) (f : Signature) : Symbols :=
  let key := (if f.recv.isEmpty then f.pkg else baseType f.recv) ++ "." ++ f.name
  {sy with funcs := sy.funcs.insert key f}

def addMembers (s : Source) (sy : Symbols) (ty : String) (i : Nat) : Symbols := Id.run do
  let mut db := sy
  let intf := s.w i == "interface"
  if (intf || s.w i == "struct") && s.w (i+1) == "{" then
    let mut embeds := []
    for (lo,up) in parts s (i+2) (s.m (i+1)) ";" do
      let endWord := s.w (up-1)
      let e := if endWord.startsWith "`" || endWord.startsWith "\"" then up-1 else up
      if intf && s.w (lo+1) == "(" then db := addSig db (getSig s (s.w lo) ty (lo+1))
      else if !intf && namedField s lo e then
        for (field,ft) in fieldsWith s (parts s lo e) (typeAt s) do
          db := {db with vars := db.vars.insert (ty ++ "." ++ field) ft}
      else
        let ft := typeAt s lo
        if !ft.isEmpty then
          let field := ((bare ft).splitOn ".").getLast?.getD ""
          db := {db with vars := db.vars.insert (ty ++ "." ++ field) ft}
          embeds := ft :: embeds
    db := {db with embeds := db.embeds.insert ty embeds.reverse}
  return db

def addType (s : Source) (sy : Symbols) (a hi : Nat) : Symbols := Id.run do
  let ty := s.pkg ++ "." ++ s.w a
  let i := if s.w (a+1) == "[" && s.m (a+1) > a+2 && s.next (a+1) < hi then s.next (a+1) else a+1
  let isAlias := s.w i == "="
  let i := if isAlias then i+1 else i
  let under := if ["struct","interface"].contains (s.w i) then s.w i ++ "{}" else typeAt s i
  let mut db := {sy with types := sy.types.insert ty under}
  if isAlias then db := {db with aliases := db.aliases.insert ty under}
  return addMembers s db ty i

def varTypePos (s : Source) (a e : Nat) : Nat := Id.run do
  let mut i := a+1
  for _ in [a:e] do
    if i >= e || s.w i != "," then break
    i := i+2
  return i

def declarations (sy : Symbols) (s : Source) : Symbols := Id.run do
  let mut db := sy
  for i in [0:s.ts.size] do
    if ["struct","interface"].contains (s.w i) && s.m (i+1) > i+2 then
      db := addMembers s db (aggregate s i) i
  for (i,j) in parts s 0 s.ts.size ";" do
    match s.w i with
    | "func" =>
      let isMethod := s.w (i+1) == "("
      let pos := if isMethod then s.next (i+1) else i+1
      let recv := if isMethod then
          ((fieldsWith s (group s (i+1)) (typeAt s)).headD ("","")).2
        else ""
      db := addSig db (getSig s (s.w pos) recv (pos+1))
    | "type" =>
      for (a,e) in specs s (i+1) j do db := addType s db a e
    | "var" =>
      for (a,e) in specs s (i+1) j do
        let k := varTypePos s a e
        if k < e && s.w k != "=" then
          for (p,_) in parts s a k do
            db := {db with vars := db.vars.insert (s.pkg ++ "." ++ s.w p) (typeAt s k)}
    | _ => pure ()
  return db

def specializeRecv (recv : String) (f : Signature) : Signature :=
  let args := typeArgs recv
  if args.isEmpty then f else
    let sub := (typeArgs f.recv).zip args
    {f with recv := (if f.recv.startsWith "*" then "*" else "") ++ bare recv,
            results := f.results.map fun r => (sub.lookup r).getD r}

def methodAux (db : Symbols) (name : String) : Nat → String → Option Signature
  | 0,_ => none
  | n+1,recv => Id.run do
    let key := baseType recv
    if let some f := db.funcs[key ++ "." ++ name]? then return some (specializeRecv recv f)
    if let some redirect := db.aliases[key]? then return methodAux db name n redirect
    for parent in db.embeds.getD key [] do
      if let some f := methodAux db name n parent then return some f
    if let some parent := db.types[key]? then
      if db.types.getD parent "" == "interface{}" then return methodAux db name n parent
    return none

def method (db : Symbols) (recv name : String) := methodAux db name 24 recv

def errAux (db : Symbols) : Nat → String → Bool
  | 0,_ => false
  | n+1,t => Id.run do
    if t == "error" then return true
    if t.startsWith "interface#" || t.startsWith "struct#" then return false
    let key := baseType t
    if db.aliases.contains key || key == "error" then return false
    let under := db.types.getD key ""
    if t.startsWith "*" && under == "interface{}" then return false
    if let some f := db.funcs[key ++ ".Error"]? then
      return (t.startsWith "*" || !f.recv.startsWith "*") && f.results == ["string"] && f.params.isEmpty
    if under == "error" || db.types.getD under "" == "interface{}" then
      return !t.startsWith "*" && errAux db n under
    for p in db.embeds.getD key [] do
      if errAux db n p || (t.startsWith "*" && errAux db n ("*" ++ p)) then return true
    return false

def isError (db : Symbols) := errAux db 20

end Err.Go
