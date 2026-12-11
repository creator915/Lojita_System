import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Pig.Platform
namespace Pig.Zone
open LojitaCtx.Posix Pig.Platform

structure Info where
  base : Int := 0
  jumps : Array (Int × Int) := #[]
  deriving Inhabited

private def be (b : ByteArray) (p n : Nat) : Nat := Id.run do
  let mut r := 0
  for i in [p:p+n] do r := 256*r + (b[i]?.getD 0).toNat
  return r
private def signed (raw bits : Nat) : Int :=
  if raw >= 2^(bits-1) then (raw : Int) - (2^bits : Nat) else (raw : Int)

private def parseSection (data : ByteArray) (p width : Nat) : Info := Id.run do
  let n := be data (p+32) 4
  let k := be data (p+36) 4
  let types := p+44+n*(width+1)
  if k == 0 || k > 256 || types+6*k > data.size then return {}
  let off := fun i => signed (be data (types+6*i) 4) 32
  let mut jumps := #[]
  for i in [:n] do
    let idx := be data (p+44+n*width+i) 1
    if idx >= k then return {}
    jumps := jumps.push (signed (be data (p+44+i*width) width) (8*width), off idx)
  return ⟨off 0, jumps⟩

def fromTZif (data : ByteArray) : Info :=
  if data.size < 44 || be data 0 4 != 0x545a6966 then {}
  else if data[4]! == 0 then parseSection data 0 4
  else
    let second := 44+be data 20 4+be data 24 4+8*be data 28 4+5*be data 32 4+6*be data 36 4+be data 40 4
    if second+44 <= data.size && be data second 4 == 0x545a6966 then parseSection data second 8
    else parseSection data 0 4

def offset (z : Info) (stamp : Nat) : Int := Id.run do
  let mut lo := 0
  let mut hi := z.jumps.size
  for _ in [:z.jumps.size.log2+1] do
    if lo >= hi then break
    let mid := (lo+hi)/2
    if z.jumps[mid]!.1 <= (stamp : Int) then lo := mid+1 else hi := mid
  return if lo == 0 then z.base else z.jumps[lo-1]!.2

def localStamp (z : Info) (stamp : Nat) : Nat := ((stamp : Int) + offset z stamp).toNat

def utcStamp (z : Info) (localSec : Nat) : Nat :=
  let approx := ((localSec : Int) - offset z localSec).toNat
  ((localSec : Int) - offset z approx).toNat

private def fixedOffset (s : String) : Int := Id.run do
  let chars := s.toList.dropWhile (fun c => c.isAlpha)
  let positive := chars.head? == some '-'
  let rest := match chars with | '+' :: l | '-' :: l => l | l => l
  let nums := String.ofList (rest.takeWhile (fun c => c.isDigit || c == ':'))
  let parts := (nums.splitOn ":").map (fun n => n.toNat?.getD 0)
  let t : Nat := 3600*(parts[0]?.getD 0)+60*(parts[1]?.getD 0)+(parts[2]?.getD 0)
  return if positive then (t : Int) else -(t : Int)

def current : Sys Info := do
  let env ← FreeSys.call (PolyOp.getAttr .environ).toSys envCap
  let tz := match env with
    | .ok es => ((es : List (Bytes × Bytes)).lookup (bytes "TZ")).map string
    | _ => none
  let tz := tz.map (fun name => if name.startsWith ":" then (name.drop 1).toString else name)
  let name := tz.getD ""
  if tz == some "" || name == "UTC" || name == "UTC0" || name == "GMT" then return {}
  let fallback : Info := {base := fixedOffset name}
  if (name.splitOn "/").contains ".." then return fallback
  let path := if tz.isNone then "/etc/localtime"
    else if name.startsWith "/usr/share/zoneinfo/" then name
    else if name.startsWith "/" then "" else "/usr/share/zoneinfo/" ++ name
  if path == "" then return fallback
  let .ok fd ← openRead path | return fallback
  let r ← readFd fd 262144
  let _ ← close fd
  match r with
  | .ok b => return fromTZif b
  | _ => return fallback
end Pig.Zone
