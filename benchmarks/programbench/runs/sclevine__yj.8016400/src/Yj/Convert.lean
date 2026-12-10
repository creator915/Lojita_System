import Yj.Types
import Yj.Printable
import Yj.Numeric
import Yj.Cli
import Yj.Dates
namespace Yj.Convert
open Yj.Types Yj.Cli

def prepFloat (m : Mode) (s : String) : Val :=
  if special s then
    if m.dstFmt == 'c' then
      if !m.opts.n then .str s else if s == "NaN" then .null else .float (renderFloat s 'j')
    else .float s
  else Yj.Numeric.rounded s

def prepareAux (m : Mode) : Nat → Val → Val
  | 0, v => v
  | n+1, v =>
    let go := prepareAux m n
    match v with
    | .arr xs => .arr (xs.map go)
    | .obj xs => .obj (xs.map fun (k,x) => (k,go x))
    | .float s => prepFloat m s
    | .str s =>
      if !m.opts.n && (m.srcFmt == 'j' || m.srcFmt == 'c') &&
          (m.dstFmt == 'y' || m.dstFmt == 't') && special s then .float s else v
    | .time s =>
      if m.srcFmt == 't' then
        match Yj.Dates.readStamp s true with
        | some t => .time (if m.dstFmt == 't' then t.literal else t.canonical)
        | none => v
      else v
    | _ => v

def prepare (m : Mode) (v : Val) := prepareAux m (depthOf v) v

def badKey (s : String) : Option Char := s.toList.findSome? fun c =>
  if c.toNat == 7 then some 'a' else if c.toNat == 11 then some 'v'
  else if (c.toNat < 32 && ![8,9,10,12,13].contains c.toNat) || c.toNat == 127 then some 'x'
  else if c.toNat > 65535 && !Yj.Printable.isPrint c then some 'U'
  else none

def mapError (s : String) := "json: error calling MarshalJSON for type order.MapSlice: " ++ s
def jsonIssue : Nat → Val → Option String
  | 0, _ => none
  | n+1, v => match v with
    | .arr xs => xs.findSome? (jsonIssue n)
    | .obj xs =>
      ((xs.findSome? (fun (_,x) => jsonIssue n x)).map mapError).orElse fun _ =>
      (xs.findSome? (fun (k,_) => badKey k)).map fun c =>
        mapError ("invalid character '" ++ String.singleton c ++ "' in string escape code")
    | .time s =>
      let tail := String.ofList (s.toList.drop (s.length-6))
      if (tail.startsWith "+" || tail.startsWith "-") && ((tail.drop 1).take 2).toString.toNat?.getD 0 >= 24 then
        some "json: error calling MarshalJSON for type time.Time: Time.MarshalJSON: timezone hour outside of range [0,23]"
      else none
    | _ => none

def checkJsonOut (fmt : Char) (v : Val) : Except String Unit :=
  match jsonIssue (depthOf v) v with
  | some err => .error ("Error writing " ++ (if fmt == 'c' then "HCL: " else "JSON: ") ++ err)
  | none => .ok ()

end Yj.Convert
