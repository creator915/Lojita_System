import Yj.Types
import Yj.BytesText
import Yj.Numeric
import Yj.Dates
namespace Yj.YamlScalar
open Yj.Types

def digit (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48
  else if c.toLower >= 'a' && c.toLower <= 'f' then c.toLower.toNat - 87
  else 16

def fromDigits (base : Nat) (ds : List Char) : Option Nat := do
  guard (!ds.isEmpty)
  ds.foldlM (fun n c => do
    let d := digit c
    guard (d < base)
    pure (n * base + d)) 0

def unsign (cs : List Char) : List Char :=
  match cs with | '+' :: xs | '-' :: xs => xs | xs => xs

def parseInteger (cs : List Char) : Option Val := do
  let neg := cs.head? == some '-'
  let (base,ds) := match unsign cs with
    | '0' :: 'x' :: t | '0' :: 'X' :: t => (16,t)
    | '0' :: 'b' :: t | '0' :: 'B' :: t => (2,t)
    | '0' :: 'o' :: t | '0' :: 'O' :: t => (8,t)
    | '0' :: t => (8,'0' :: t)
    | xs => (10,xs)
  let ds := ds.dropWhile (· == '0')
  if ds.isEmpty then
    guard ((unsign cs).getLast? == some '0')
    return .int "0"
  guard (ds.length <= 64)
  let n ← fromDigits base ds
  let lim := if neg then 0x8000000000000000 else
    if cs.head? == some '+' then 0x7fffffffffffffff else 0xffffffffffffffff
  guard (n <= lim)
  return .int ((if neg then "-" else "") ++ toString n)

def validDecimal (cs : List Char) : Bool := Id.run do
  let m := (unsign cs).takeWhile (fun c => c != 'e' && c != 'E')
  let t := (unsign cs).drop m.length
  if !t.isEmpty then
    let e := unsign (t.drop 1)
    if e.isEmpty || !e.all Char.isDigit then return false
  let a := m.takeWhile Char.isDigit
  match m.drop a.length with
  | [] => return !a.isEmpty
  | '.' :: b => return (!a.isEmpty || !b.isEmpty) && b.all Char.isDigit
  | _ => return false

def goFloat (s : String) : String :=
  if special s then s else
    let v := renderFloat s 'y'
    if v.endsWith ".0" then (v.dropEnd 2).toString else v

def parseDecimal (cs : List Char) : Option Val := do
  guard (validDecimal cs)
  let x ← Yj.Numeric.round64 (String.ofList cs)
  return .float x

def timeValue (s : String) : Option String :=
  (Yj.Dates.readStamp s false).map Yj.Dates.Stamp.canonical

def timeKey (s : String) : String :=
  let ts := (s.replace "T" " ")
  if ts.endsWith "Z" then (ts.dropEnd 1).toString ++ " +0000 UTC" else
    let off := ((ts.drop (ts.length-6)).toString).replace ":" ""
    (ts.dropEnd 6).toString ++ " " ++ off ++ " " ++ off

def b64Val (c : Char) : Option Nat :=
  if c >= 'A' && c <= 'Z' then some (c.toNat - 65)
  else if c >= 'a' && c <= 'z' then some (c.toNat - 71)
  else if c.isDigit then some (c.toNat + 4)
  else if c == '+' then some 62 else if c == '/' then some 63 else none

def b64bytes : List Char → List UInt8 → Option (List UInt8)
  | [], acc => some acc.reverse
  | a :: b :: c :: d :: xs, acc => do
    let a ← b64Val a
    let b ← b64Val b
    let acc := UInt8.ofNat (a*4 + b/16) :: acc
    if c == '=' then
      guard (d == '=' && xs.isEmpty)
      return acc.reverse
    let c ← b64Val c
    let acc := UInt8.ofNat (b*16 + c/4) :: acc
    if d == '=' then
      guard xs.isEmpty
      return acc.reverse
    let d ← b64Val d
    b64bytes xs (UInt8.ofNat (c*64+d) :: acc)
  | _, _ => none

def infer (s : String) : Val :=
  if ["","~","Null","null","NULL"].contains s then .null else
  if ["True","true","TRUE"].contains s then .bool true else
  if ["False","false","FALSE"].contains s then .bool false else
  if [".inf",".Inf",".INF","+.inf","+.Inf","+.INF"].contains s then .float "Infinity" else
  if ["-.inf","-.Inf","-.INF"].contains s then .float "-Infinity" else
  if [".nan",".NaN",".NAN"].contains s then .float "NaN" else Id.run do
    let c := s.toList.headD ' '
    if !(c.isDigit || c == '+' || c == '-' || c == '.') then return .str s
    if let some t := timeValue s then return .time t
    let cs := s.toList.filter (· != '_')
    if c == '.' && !(s.toList.zip (s.toList.drop 1)).all
         (fun (a,b) => (a != '_' || b.isDigit) && (b != '_' || a.isDigit)) then return .str s
    if let some v := parseInteger cs then return v
    if let some v := parseDecimal cs then return v
    return .str s

def shortTag (tag : String) : String :=
  let p := "tag:yaml.org,2002:"
  if tag.startsWith p then "!!" ++ (tag.drop p.length).toString else tag

def valTag : Val → String
  | .absent | .null => "!!null"
  | .int _ => "!!int"
  | .float _ => "!!float"
  | .bool _ => "!!bool"
  | .time _ => "!!timestamp"
  | .arr _ => "!!seq"
  | .obj _ => "!!map"
  | .str _ => "!!str"
  | .binary _ => "!!binary"

def scalar (s tag : String) (plain : Bool) : Except String Val := do
  let tag := shortTag tag
  if tag == "!!binary" then
    let some bytes := b64bytes (s.toList.filter (fun c => c != '\n' && c != '\r')) [] |
      throw "Error parsing YAML: scalar decode error: yaml: !!binary value contains invalid base64 data"
    match String.fromUTF8? bytes.toByteArray with
    | some s => return .str s
    | none => return .binary bytes
  let implicitTag := tag == "" || tag == "!"
  if implicitTag && !plain then return .str s
  if !implicitTag && !["!!null","!!bool","!!timestamp","!!int","!!float","!!merge"].contains tag then return .str s
  let v := infer s
  if implicitTag || tag == valTag v || (tag == "!!merge" && s == "<<") then return v
  if tag == "!!float" then
    if let .int i := v then
      if let some x := parseDecimal i.toList then return x
  let t := if s == "<<" then "!!merge" else valTag v
  throw ("Error parsing YAML: scalar decode error: yaml: cannot decode " ++ t ++ " `" ++ s ++ "` as a " ++ tag)

def keyString (opts : Opts) : Val → String
  | .absent | .null => "null"
  | .bool b => if b then "true" else "false"
  | .int i | .str i => i
  | .binary bs => Yj.BytesText.lossy bs
  | .float s => if opts.n && special s then renderFloat s 'j' else goFloat s
  | .time s => timeKey s
  | a@(.arr _) | a@(.obj _) => renderJson { opts with i := false } a

end Yj.YamlScalar
