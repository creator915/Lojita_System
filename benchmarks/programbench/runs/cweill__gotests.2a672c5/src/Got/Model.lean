import Std
import Got.Types
import Got.Lex
import Got.Parser
namespace Got.Model
open Got.Types Got.Lex Got.Parser

def upper (c : Char) : Bool :=
  let n := c.toNat
  c.isUpper || (192 ≤ n && n ≤ 222 && n != 215) ||
  (256 ≤ n && n < 376 && n%2 == 0) ||
  (913 ≤ n && n ≤ 939) || (1024 ≤ n && n ≤ 1071)

def lower (c : Char) : Bool :=
  let n := c.toNat
  c.isLower || (223 ≤ n && n ≤ 255 && n != 247) ||
  (257 ≤ n && n < 376 && n%2 == 1) ||
  (945 ≤ n && n ≤ 971) || (1072 ≤ n && n ≤ 1119)

def capitalize (s : String) : String :=
  match s.toList with
  | [] => ""
  | x::xs =>
    let u := if x.isLower then x.toUpper else if lower x then Char.ofNat (x.toNat - (if x.toNat < 256 || x.toNat > 375 then 32 else 1)) else x
    String.ofList (u::xs)

def recvType (f : Func) := (f.recv.getD {}).ty
def recvBase (f : Func) := baseName (recvType f)

def testName (f : Func) : String :=
  let n := if f.recv.isSome then recvBase f ++ "_" ++ f.name else f.name
  if f.name.startsWith "Test" then f.name
  else if n.toList.head?.any lower then "Test_" ++ n else "Test" ++ n

def isInit (f : Func) := f.name == "init" && f.recv.isNone && f.args.isEmpty && f.results.isEmpty

def selected (c : Config) (incl excl : String → Bool) (f : Func) :=
  let alias := capitalize (recvBase f) ++ capitalize f.name
  !isInit f && (!c.exported || f.name.toList.head?.any upper) &&
    (c.onlyPat == "" || incl f.name || incl alias) &&
    (c.exclPat == "" || (!excl f.name && !excl alias))

def builtin (ty : String) : Bool :=
  ["bool","byte","complex64","complex128","float32","float64","int","int8","int16",
   "int32","int64","rune","string","uint","uint8","uint16","uint32","uint64","uintptr"].contains ty

def simpleAux (ds : List Decl) : Nat → String → Bool
  | 0, ty => builtin ty
  | n+1, ty => builtin ty || (ds.find? (·.name == ty)).any (fun d => simpleAux ds n d.base)

def concrete (constraint : String) :=
  let last := (constraint.splitOn ".").getLast?.getD ""
  if constraint == "any" || ["Integer","Signed","Unsigned","Float","Complex","Ordered"].contains last then "int"
  else if constraint.contains "|" then trim ((constraint.splitOn "|").headD "")
  else if constraint.startsWith "~" then (constraint.drop 1).toString
  else "string"

def replaceTypes (mapping : List (String × String)) (s : String) : String := Id.run do
  if mapping.isEmpty then return s
  let mut result := ""
  let mut w := ""
  for c in s.toList do
    if word c then w := w.push c
    else
      result := (result ++ (mapping.lookup w).getD w).push c
      w := ""
  return result ++ (mapping.lookup w).getD w

def inName (a : Param) (i : Nat) :=
  if a.name == "" then "in" ++ toString i else a.name

def outName (a : Param) (i : Nat) :=
  if a.name != "" then capitalize a.name else if i == 0 then "" else toString i

def recvName (a : Param) : String :=
  let n := if a.name == "" then ((baseName a.ty).take 1).toString.toLower else a.name
  if n == "t" then "tr" else n

structure Output where
  label : String
  ty : String
  simple : Bool
  writer : String := ""
  deriving Inhabited, Repr

structure TestPlan where
  fn : Func
  recv : Param
  makeRecv : Bool
  fields : List Param
  args : List Param
  inputs : List String
  outputs : List Output
  hasError : Bool
  call : String
  buffers : List String
  deriving Inhabited, Repr

def plan (c : Config) (ds : List Decl) (f : Func) : TestPlan := Id.run do
  let decl := (ds.find? (·.name == recvBase f)).getD {}
  let isGen := (recvType f).contains "["
  let fields := if isGen then [] else decl.fields
  let testify := c.tmpl == "testify"
  let params := if testify then [] else if isGen then decl.params else f.params
  let vals := params.map (fun p => concrete p.ty)
  let names := params.map (·.name)
  let substTy := fun ty => (names.zip vals).foldl (fun acc kv => replaceTypes [kv] acc) ty
  let generic := if vals.isEmpty || isGen then "" else "[" ++ String.intercalate ", " vals ++ "]"
  let r := f.recv.getD {}
  let recv : Param := { name := recvName r, ty := substTy r.ty }
  let obj := if f.recv.isNone then "" else (if decl.isStruct then "" else "tt.") ++ recv.name ++ "."
  let mut args := []
  let mut inputs := []
  let mut callArgs := []
  let mut outputs := []
  let mut buffers := []
  let mut hasErr := false
  for p in f.results do
    if p.ty == "error" then hasErr := true
    else
      let o : Output := { label := outName p outputs.length, ty := substTy p.ty,
                          simple := simpleAux ds ds.length (unptr p.ty) || f.params.any (fun a => a.name == unptr p.ty && builtin a.ty) }
      outputs := outputs ++ [o]
  for (a,i) in f.args.zipIdx do
    let name := inName a i
    let ref := "tt.args." ++ name
    inputs := inputs ++ [ref]
    if a.ty == "io.Writer" then
      buffers := buffers ++ [name]
      callArgs := callArgs ++ [name]
      outputs := outputs ++ [{ label := outName a outputs.length, ty := "string", simple := true,
                               writer := inName a outputs.length }]
    else
      args := args ++ [{ a with name, ty := substTy a.ty }]
      callArgs := callArgs ++ [ref ++ (if a.variadic then "..." else "")]
  let call := obj ++ f.name ++ generic ++ "(" ++ String.intercalate ", " callArgs ++ ")"
  return { fn := f, recv, makeRecv := decl.isStruct, fields, args, inputs, outputs, hasError := hasErr, call, buffers }

end Got.Model
