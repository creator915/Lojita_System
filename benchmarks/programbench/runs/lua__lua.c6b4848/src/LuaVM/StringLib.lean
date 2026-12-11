import LuaVM.Types
import LuaVM.StrBase
import LuaVM.StrMatch
import LuaVM.StrFormat
import LuaVM.StrPack
import LuaVM.Dump
import LuaVM.EvalOps
import LuaVM.BaseCore
import LuaVM.Utf8Lib
namespace LuaVM.StringLib
open LuaVM.Types LuaVM.StrBase

def charpattern : String := LuaVM.Utf8Lib.charpattern

def sub (name : String) (xs : List Val) : M (List Val) := do
  let s := buf (← strArg name xs 1)
  let i := start (← intArg name xs 2) s.size
  let j := finish (← optInt name xs 3 (-1)) s.size
  return [.str (slice s i j)]

def byteRange (name : String) (xs : List Val) : M (List Val) := do
  let s := buf (← strArg name xs 1)
  let pos ← optInt name xs 2 1
  let i := start pos s.size
  let j := finish (← optInt name xs 3 pos) s.size
  return ((s.extract i j).toList.map fun c => intV (c.toNat%256))

def chars (name : String) (xs : List Val) : M (List Val) := do
  let cs ← xs.zipIdx.mapM fun (v,i) => do
    let n ← match asInt? v with | some n => pure n | none => intArg name xs (i+1)
    if n < 0 || n ≥ 256 then bad name (i+1) "value out of range" else pure (fromByte n.toNat)
  return [.str (String.ofList cs)]

def rep (name : String) (xs : List Val) : M (List Val) := do
  let s ← strArg name xs 1
  let n := (← intArg name xs 2).toNat
  let sep ← if (arg xs 3).eqv .nil then pure "" else strArg name xs 3
  if n == 0 || (s.isEmpty && sep.isEmpty) then return [.str ""]
  checkedSize (s.length*n + sep.length*(n-1))
  if n == 1 then return [.str s]
  return [.str (s ++ repeatText (sep ++ s) (n-1))]

def strArith (invoke : Invoke) (key : String) (args : List Val) : M (List Val) := do
  let a := args[0]?.getD Val.nil
  let b := args[1]?.getD Val.nil
  if let some x := LuaVM.EvalOps.numeric? a then
    if key == "unm" then
      match x with
      | .int i => return [.int (wrapInt (-i))]
      | .nan u => return [.nan (u ^^^ 0x8000000000000000)]
      | .float f => return [.float (-f)]
      | _ => pure ()
    if let some y := LuaVM.EvalOps.numeric? b then
      if let some op := [("add","+"),("sub","-"),("mul","*"),("mod","%"),("pow","^"),("div","/"),("idiv","//")].lookup key then
        return [← LuaVM.EvalOps.numCalc op x y]
  if b.kind != "string" then
    let other ← LuaVM.BaseCore.metaField b ("__" ++ key)
    if !other.eqv .nil && !other.eqv (.native ("string.__" ++ key)) then return ← invoke other [a,b]
  failLua ("attempt to " ++ key ++ " a '" ++ a.kind ++ "' with a '" ++ b.kind ++ "'") ("in metamethod '" ++ key ++ "'")

def run (invoke : Invoke) (name : String) (args : List Val) : M (List Val) := do
  if name.startsWith "string.__" then return ← strArith invoke (name.drop 9).toString args
  match name with
  | "string.len" => return [intV (← strArg name args 1).length]
  | "string.byte" => byteRange name args
  | "string.char" => chars name args
  | "string.sub" => sub name args
  | "string.rep" => rep name args
  | "string.reverse" => return [.str (String.ofList (← strArg name args 1).toList.reverse)]
  | "string.lower" => return [.str (String.ofList ((← strArg name args 1).toList.map lower))]
  | "string.upper" => return [.str (String.ofList ((← strArg name args 1).toList.map upper))]
  | "string.find" | "string.match" => LuaVM.StrMatch.findMatch name args
  | "string.gmatch" => LuaVM.StrMatch.newIter name args
  | "string.gsub" => LuaVM.StrMatch.gsub invoke args
  | "string.format" => LuaVM.StrFormat.run invoke args
  | "string.pack" | "string.packsize" | "string.unpack" => LuaVM.StrPack.run name args
  | "string.dump" => LuaVM.Dump.run args
  | _ =>
    if name.startsWith LuaVM.StrMatch.iterPrefix then LuaVM.StrMatch.nextIter name
    else if name.startsWith "utf8." then LuaVM.Utf8Lib.run name args
    else failLua ("unknown string function '" ++ name ++ "'")

end LuaVM.StringLib
