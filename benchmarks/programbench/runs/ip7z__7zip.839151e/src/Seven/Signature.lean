import LojitaCtx.Posix.Types
import Seven.Types
import Seven.Cli
namespace Seven.Signature
open LojitaCtx.Posix Seven.Types Seven.Cli

def tags (o : Options) := (((o.val? "-t").getD "").toLower.splitOn ":").drop 1
def searchLimit (o : Options) :=
  ((tags o).findSome? fun s => if s.startsWith "s" then volSize? (s.drop 1).toString else none).getD (8*1024*1024)
def excluded (o : Options) (fmt : String) := o.switches.any (fun w => w.toLower == "-stx" ++ fmt)

def atBytes (a : Array UInt8) (p : Nat) (bs : List UInt8) : Bool :=
  p+bs.length ≤ a.size && bs.zipIdx.all fun (x,i) => a[p+i]? == some x
def tagAt (a : Array UInt8) (p : Nat) : Option String := Id.run do
  match a[p]?.getD 0 with
  | 55 => if atBytes a p [55,122,188,175,39,28] then return some "7z"
  | 80 => if [3,5,6].contains (a[p+2]?.getD 0) && a[p+1]? == some 75 then return some "zip"
  | 31 => if atBytes a p [31,139,8] then return some "gzip"
  | 66 => if atBytes a p [66,90,104] then return some "bzip2"
  | 77 => if atBytes a p [77,83,67,70] then return some "cab"
  | 253 => if atBytes a p [253,55,122,88,90,0] then return some "xz"
  | 40 => if atBytes a p [40,181,47,253] then return some "zstd"
  | _ => pure ()
  if a[p+257]? == some 117 && atBytes a (p+257) [117,115,116,97,114] then return some "tar"
  return none

def extra (ar : Archive) (offset total : Nat) : Archive := Id.run do
  let off := ((ar.props.lookup "Offset").bind String.toNat?).getD 0 + offset
  let tailSz := if ["7z","zip","tar","cab"].contains ar.format.toLower then total-off-ar.size else 0
  let ps := ar.props.filter fun t => !["Offset","Tail Size"].contains t.1
  return {ar with props := (if off > 0 then [("Offset",toString off)] else []) ++ (if tailSz>0 then [("Tail Size",toString tailSz)] else []) ++ ps}

abbrev Decode := String → String → Bytes → Options → Except String Archive

def find (decode : Decode) (name : String) (buf : Bytes) (fmt : String) (o : Options) : Except String Archive := do
  let a := buf.toArray
  let lim := min a.size (searchLimit o+1)
  let mut attempts := 0
  for pos in [1:lim] do
    if let some t := tagAt a pos then
      if (fmt.isEmpty || fmt == t) && !excluded o t then
        if attempts>=512 then break
        attempts := attempts+1
        match decode t name (a.extract pos a.size).toList o with
        | .ok ar => return extra ar pos a.size
        | .error msg => if msg.contains "password" then throw msg
  throw "Is not archive"

def piece (a : Array UInt8) (p n i : Nat) (kind : String) (sz : Option Nat) (list : Bool) : Entry :=
  let ext := match kind with | "gzip" => "gz" | "bzip2" => "bz2" | "zstd" => "zst" | s => s.toLower
  let name := toString i ++ (if ext == "" then "" else "." ++ ext)
  {name,size:=n,packed:=some n,data:=if list then [] else (a.extract p (p+n)).toList,
   props:=[("Type",kind),("Comment",""),("Offset",toString p),("Unpack Size",(sz.map toString).getD "")]}

def parsePieces (decode : Decode) (name : String) (buf : Bytes) (o : Options) : Except String Archive := do
  let a := buf.toArray
  let list := o.cmd == "l"
  let mut es := #[]
  let mut next := 0
  let mut pos := 0
  let mut tries := 0
  for _ in [:a.size] do
    if pos>=a.size then break
    let start := pos
    pos := pos+1
    let some fmt := tagAt a start | continue
    if excluded o fmt || tries>=1024 then continue
    tries := tries+1
    let .ok ar := decode fmt name (a.extract start a.size).toList {o with cmd:="l"} | continue
    if ar.size == 0 || start+ar.size>a.size || (start==0 && ar.size==a.size) then continue
    if start>next then es := es.push (piece a next (start-next) (es.size+1) "" none list)
    es := es.push (piece a start ar.size (es.size+1) ar.format (some (totalSize ar.entries)) list)
    next := start+ar.size
    pos := next
  if es.isEmpty then throw "Is not archive"
  if next<a.size then es := es.push (piece a next (a.size-next) (es.size+1) "" none list)
  return {format:="#",size:=a.size,entries:=es.toList}

end Seven.Signature
