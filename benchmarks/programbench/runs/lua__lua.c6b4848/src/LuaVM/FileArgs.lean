import LuaVM.Types
import LuaVM.Number
namespace LuaVM.FileArgs
open LuaVM.Types

def nativeError {α : Type} (name message : String) : M α :=
  failLua message ("in function '" ++ name ++ "'")

def badArg {α : Type} (name : String) (i : Nat) (message : String) : M α :=
  badLuaArg name i message (!name.startsWith "file.")

def missing : Option Val → Bool
  | none | some .nil => true
  | _ => false

def kindOf (v : Option Val) : String := (v.map Val.kind).getD "no value"

def text? : Val → Option String
  | .str s => some s
  | v@(.int _) | v@(.float _) | v@(.nan _) => some (LuaVM.Number.showVal v)
  | _ => none

def textArg (name : String) (i : Nat) (v : Option Val) : M String :=
  match v.bind text? with
  | some s => pure s
  | none => badArg name i ("string expected, got " ++ kindOf v)

def optText (name : String) (i : Nat) (v : Option Val) (dflt : String) : M String :=
  if missing v then pure dflt else textArg name i v

def number? : Val → Option Val
  | v@(.int _) | v@(.float _) | v@(.nan _) => some v
  | .str s => LuaVM.Number.parse s
  | _ => none

def integer? (v : Val) : Option Int :=
  match number? v with
  | some (.int n) => some n
  | some (.float f) => exactInt? f
  | _ => none

def intArg (name : String) (i : Nat) (v : Option Val) : M Int :=
  match v.bind integer? with
  | some n => pure n
  | none =>
    if (v.bind number?).isSome then badArg name i "number has no integer representation"
    else badArg name i ("number expected, got " ++ kindOf v)

def optInt (name : String) (i : Nat) (v : Option Val) (dflt : Int) : M Int :=
  if missing v then pure dflt else intArg name i v

-- Path, getenv and mode arguments ultimately name C strings, unlike file payloads.
def cName (s : String) : String := String.ofList (s.toList.takeWhile (· != '\x00'))

def osError (message : String) (code : Int) : List Val := [.nil, .str message, .int code]

def absent (p : String) : List Val := osError (p ++ ": No such file or directory") 2

def openError {α : Type} (name p : String) : M α :=
  nativeError name ("cannot open file '" ++ p ++ "' (No such file or directory)")

end LuaVM.FileArgs
