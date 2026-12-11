import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Zox.Types
open LojitaCtx.Posix

abbrev Sys := FreeSys CoreCaps
def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def bytes (s : String) : Bytes := s.toUTF8.data.toList
def string (b : Bytes) : String := (String.fromUTF8? b.toByteArray).getD ""

abbrev Pairs := List (String × String)
def lookup (xs : Pairs) (k : String) : Option String := (xs.find? (fun p => p.1 == k)).map Prod.snd

structure Context where
  env : Pairs := []
  cwd : String := "/"
  now : Nat := 0
  excluded : String → Bool := fun _ => false
  input : Bytes := []
  accountHome : Option String := none
  deriving Inhabited

def Context.var (ctx : Context) (key : String) (d : String := "") : String :=
  (lookup ctx.env key).getD d

def Context.home? (ctx : Context) : Option String :=
  match lookup ctx.env "HOME" with
  | some s => if s.isEmpty then ctx.accountHome else some s
  | none => ctx.accountHome

structure Call where
  cmd : String
  args : List String := []
  opts : Pairs := []
  deriving Repr, Inhabited

def Call.opt (c : Call) (key : String) : Option String := lookup c.opts key
def Call.has (c : Call) (key : String) : Bool := (c.opt key).isSome

structure Entry where
  path : String
  rank : Float
  time : Nat
  deriving Inhabited, Repr

abbrev Db := List Entry
structure Reply where
  out : String := ""
  err : String := ""
  code : UInt32 := 0
  save : Option Db := none
  deriving Inhabited, Repr

def fail (msg : String) : Reply := {err := "zoxide: " ++ msg ++ "\n", code := 1}

def statPath (p : String) (follow : Bool := true) : Sys (Ret StatObs) :=
  if p.contains (Char.ofNat 0) then pure (.err .EINVAL) else
    FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes p) follow))).toSys hFs

def isDir (p : String) : Sys Bool := do
  let .ok st ← statPath p | return false
  return st.kind == .directory

def appendPath (a b : String) : String :=
  if b.startsWith "/" || a.isEmpty then b else if a.endsWith "/" then a ++ b else a ++ "/" ++ b

def absolute (ctx : Context) (p : String) : String :=
  let path := appendPath ctx.cwd p
  let rev := (path.splitOn "/").foldl (fun (acc : List String) seg =>
    if seg == "" || seg == "." then acc else if seg == ".." then acc.drop 1 else seg :: acc) []
  "/" ++ String.intercalate "/" rev.reverse

private def natFloat (n : Nat) : Float := Float.ofScientific n false 0

private def unsignedFloat? (s : String) : Option Float := do
  let parts := (s.toLower).splitOn "e"
  let (m, e) ← match parts with
    | [m] => some (m,(0 : Int))
    | [m,e] => do
        let neg := e.startsWith "-"
        let mag := if neg || e.startsWith "+" then (e.drop 1).toString else e
        guard (!mag.isEmpty && mag.toList.all Char.isDigit)
        let n ← mag.toNat?
        pure (m,if neg then -(Int.ofNat n) else Int.ofNat n)
    | _ => none
  let (digits,k) ← match m.splitOn "." with
    | [a] => some (a,0)
    | [a,b] => some (a ++ b, b.length)
    | _ => none
  guard (!digits.isEmpty && digits.toList.all Char.isDigit)
  let n ← digits.toNat?
  let shift := e - Int.ofNat k
  if n == 0 then return 0
  if shift > 400 then return Float.ofBits 0x7FF0000000000000
  if shift < -(Int.ofNat (digits.length + 400)) then return 0
  if shift < 0 then return Float.ofScientific n true shift.natAbs
  return natFloat (n * 10 ^ shift.toNat)

def parseFloat? (s : String) : Option Float := do
  let neg := s.startsWith "-"
  let u := if neg || s.startsWith "+" then (s.drop 1).toString else s
  let x ← match u.toLower with
    | "nan" => some (Float.ofBits 0x7FF8000000000000)
    | "inf" | "infinity" => some (Float.ofBits 0x7FF0000000000000)
    | _ => unsignedFloat? u
  return if neg then -x else x

end Zox.Types
