import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LJ.Types
import LJ.Options
import LJ.Numeric
import LJ.Parse
import LJ.Foreign
import LJ.Strings
import LJ.Core
namespace LJ.Env
open LJ.Types LJ.Core LojitaCtx.Posix

def names : List String :=
  ["os.clock","os.date","os.difftime","os.execute","os.exit","os.getenv","os.remove",
   "os.rename","os.setlocale","os.time","os.tmpname","math.random","math.randomseed"]

-- Four little-endian words of the combined Tausworthe generator.
def advance (state : Nat) : Nat × Float := Id.run do
  let mut out := 0
  let mut r : UInt64 := 0
  for ((k,q,s),i) in ([(63,31,18),(58,19,28),(55,24,7),(47,21,8)] :
      List (UInt64 × UInt64 × UInt64)).zipIdx do
    let z := (state >>> (64*i)).toUInt64
    let t := (((z <<< q) ^^^ z) >>> (k-s)) ^^^ ((z &&& (~~~0 <<< (64-k))) <<< s)
    out := out + (t.toNat <<< (64*i))
    r := r ^^^ t
  return (out, Float.ofNat (r &&& 0xfffffffffffff).toNat / 4503599627370496)

def initSeed (x : Float) : Nat := Id.run do
  let mut d := x
  let mut n := 0
  for (k,i) in [1,6,9,17].zipIdx do
    d := d * 3.141592653589793 + 2.718281828459045
    let z := d.toBits.toNat
    n := n + ((if z < 2^k then z + 2^k else z) <<< (64*i))
  for _ in [:10] do n := (advance n).1
  return n

def wall : M Int := do
  let r : Ret Nat ← syscall (PolyOp.getAttr (.clock true)).toSys (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  let .ok t := r | err "clock unavailable"
  return Int.ofNat ((t : Nat) / 1000000000)

-- First day of Gregorian year in days from the Unix epoch.
def jan (year : Int) : Int :=
  let y := year-1
  365*y + y/4 - y/100 + y/400 - 719162

def months (y : Int) : List Int := [31, jan (y+1)-jan y-337,31,30,31,30,31,31,30,31,30,31]

def epoch (t : V) : M Vs := do
  if t == .nil then return [.int (← wall)]
  unless t.ty == "table" do err "bad argument #1 to 'time' (table expected)"
  let req := fun k => do
    let v ← field t k
    if (number v).isNone then err ("field '" ++ k ++ "' missing in date table")
    pure (intOf v)
  let m := (← req "month")-1
  let y := (← req "year") + m/12
  let d := jan y + ((months y).take (m%12).toNat).sum + (← req "day") - 1
  let h := intOf (← field t "hour") 12
  let v := d*86400 + h*3600 + intOf (← field t "min")*60 + intOf (← field t "sec")
  return [if v == -1 then .nil else .int v]

def pad (n : Int) (width := 2) (c := '0') : String :=
  let s := toString n
  String.ofList (List.replicate (width-s.length) c) ++ s

def date (fmt : String) (t : Int) : M Vs := do
  let f := if fmt.startsWith "!" then (fmt.drop 1).toString else fmt
  let days := t/86400
  let y₀ := 1970 + days*400/146097
  let y := if days < jan y₀ then y₀-1 else if days >= jan (y₀+1) then y₀+1 else y₀
  let j := days-jan y
  let w := (days+4)%7
  let mut d := j+1
  let mut m := 1
  for n in months y do
    if d <= n then break
    d := d-n
    m := m+1
  let h := t/3600%24
  let i := t/60%60
  let s := t%60
  if f == "*t" then
    let a ← newTable
    for (k,v) in [("year",y),("month",m),("day",d),("hour",h),("min",i),("sec",s),
        ("wday",w+1),("yday",j+1)] do storeField a k (.int v)
    storeField a "isdst" (.bool false)
    return [a]
  let A := #["Sunday","Monday","Tuesday","Wednesday","Thursday","Friday","Saturday"][w.toNat]!
  let B := #["January","February","March","April","May","June","July","August","September",
    "October","November","December"][m.toNat-1]!
  let a := (A.take 3).toString
  let b := (B.take 3).toString
  let T := pad h ++ ":" ++ pad i ++ ":" ++ pad s
  let D := pad m ++ "/" ++ pad d ++ "/" ++ pad (y%100)
  let mut pct := false
  let mut out := ""
  for c in f.toList do
    if pct then
      pct := false
      out := out ++ match c with
        | 'a' => a
        | 'A' => A
        | 'b' => b
        | 'h' => b
        | 'B' => B
        | 'c' => a ++ " " ++ b ++ " " ++ pad d 2 ' ' ++ " " ++ T ++ " " ++ toString y
        | 'd' => pad d
        | 'e' => pad d 2 ' '
        | 'D' => D
        | 'x' => D
        | 'F' => pad y 4 ++ "-" ++ pad m ++ "-" ++ pad d
        | 'H' => pad h
        | 'I' => pad ((h+11)%12+1)
        | 'j' => pad (j+1) 3
        | 'm' => pad m
        | 'M' => pad i
        | 'p' => if h < 12 then "AM" else "PM"
        | 'R' => pad h ++ ":" ++ pad i
        | 'S' => pad s
        | 'T' => T
        | 'X' => T
        | 'U' => pad ((j+7-w)/7)
        | 'W' => pad ((j+7-(w+6)%7)/7)
        | 'w' => toString w
        | 'u' => toString ((w+6)%7+1)
        | 'y' => pad (y%100)
        | 'Y' => pad y 4
        | 'z' => "+0000"
        | 'Z' => "UTC"
        | 's' => toString t
        | 'n' => "\n"
        | 't' => "\t"
        | '%' => "%"
        | _ => String.singleton '%' |>.push c
    else if c == '%' then pct := true
    else out := out.push c
  return [.str (if pct then out.push '%' else out)]

def fs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)

def result (p : String) : Ret Unit → Vs
  | .ok _ => [.bool true]
  | .wouldBlock _ => [.nil,.str "Resource temporarily unavailable",.nat 11]
  | .err e =>
    let msg := match e with
      | .ENOENT => "No such file or directory"
      | .EACCES => "Permission denied"
      | .EPERM => "Operation not permitted"
      | .ENOTEMPTY => "Directory not empty"
      | .ENOTDIR => "Not a directory"
      | .EISDIR => "Is a directory"
      | _ => "Error " ++ toString e.code
    [.nil,.str (p ++ ": " ++ msg),.nat e.code]

def lib (name : String) (args : Vs) : M Vs := do
  let a := arg args
  let b := arg args 1
  let bad := fun (i : Nat) (ty : String) =>
    "bad argument #" ++ toString (i+1) ++ " to '" ++ ((name.splitOn ".").getLast?.getD name) ++
    "' (" ++ ty ++ " expected, got " ++ (if i >= args.length then "no value" else (arg args i).ty) ++ ")"
  let num : Nat → M Float := fun i => do
    let some n := number (arg args i) | err (bad i "number") name
    return n
  let str : Nat → M String := fun i => do
    let v := arg args i
    unless v.ty == "string" || v.ty == "number" do err (bad i "string") name
    showV v
  match name with
  | "math.randomseed" =>
    let seed := initSeed (← num 0)
    modify fun s => {s with seed}
    return []
  | "math.random" =>
    let n := (← get).seed
    let (seed,r) := advance (if n == 1 then initSeed 0 else n)
    modify fun s => {s with seed}
    if args.isEmpty then return [.num r]
    let x ← num 0
    if args.length == 1 then return [.num ((r*x).floor+1)]
    return [.num ((r*((← num 1)-x+1)).floor+x)]
  | "os.getenv" =>
    let k ← str 0
    return [(((← get).environ.lookup k).map V.str).getD .nil]
  | "os.exit" =>
    let code := match a with
      | .bool false => 1
      | _ => ((intOf a)%4294967296).toNat
    throw (Fault.exit code.toUInt32)
  | "os.execute" => return [.nil]
  | "os.setlocale" =>
    if a == .nil then return [.str "C"]
    if ["","C","POSIX"].contains (← str 0) then return [.str "C"]
    return [.nil]
  | "os.clock" =>
    let .ok n ← syscall (PolyOp.getAttr (.clock false)).toSys (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      | return [.nil]
    return [.num (Float.ofNat n / 1000000000)]
  | "os.time" => epoch a
  | "os.difftime" =>
    let x ← num 0
    let y ← if b == .nil then pure 0 else num 1
    return [.num (x-y)]
  | "os.date" =>
    let fmt ← if a == .nil then pure "%c" else str 0
    let t ← if b == .nil then wall else do
      let _ ← num 1
      pure (intOf b)
    date fmt t
  | "os.remove" =>
    let p ← str 0
    let r ← syscall (PolyOp.mutate (.graph (.unlink none (bytes p) false))).toSys fs
    if let .err .EISDIR := r then return result p (← syscall (PolyOp.mutate (.graph (.unlink none (bytes p) true))).toSys fs)
    return result p r
  | "os.rename" =>
    let p ← str 0
    let q ← str 1
    return result p (← syscall (PolyOp.mutate (.graph (.rename none (bytes p) none (bytes q) false false))).toSys fs)
  | "os.tmpname" =>
    let p := "/tmp/lua_" ++ toString (← wall)
    for i in [:100] do
      let path := p ++ "_" ++ toString i
      let r ← syscall (PolyOp.acquire (.openFile none (bytes path) {create := true, excl := true} 384)).toSys fs
      if let .ok fd := r then
        let _ ← syscall (PolyOp.release (.fd fd)).toSys (.head _)
        return [.str path]
    err "unable to generate a unique filename"
  | _ => err ("unknown function " ++ name)

end LJ.Env
