import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import Seven.Types
import Seven.Match
import Seven.Cli
import Seven.Fs
import Seven.Display
import Seven.Hash
namespace Seven.Digests
open LojitaCtx.Posix Seven.Types Seven.Match Seven.Cli Seven.Fs

def hashText (m : Seven.Hash.Method) (bs : Bytes) :=
  m.hex (Seven.Hash.littleValue (m.digest bs.toArray))

def input (o : Options) : M Scan := do
  if let some label := o.val? "-si" then
    let buf ← stdin
    let ns ← clock
    return {es:=[{name:=label,data:=buf,size:=buf.length,mtimeNs:=ns}]}
  scan o

def run (o : Options) : M UInt32 := do
  let fd := defaultFd o
  let si := (o.val? "-si").isSome
  if !si && !o.has "-ba" then printTo fd "Scanning\n"
  let pf ← Seven.Display.progFd o
  if !si then Seven.Display.pulse pf "  0M Scan"
  let s ← input o
  let es := if si then s.es.map fun e => {e with name:="[Content]"} else s.es
  printTo (errFd o) (warningText s)
  if !si && !o.has "-ba" then printTo fd (tally es ++ "\n\n")
  let some ms := Seven.Hash.selectMethods (Seven.Hash.switches o) | printTo (errFd o) (sysError notImpl); return 2
  let ms := Seven.Hash.methods.filter (ms.contains ·)
  let mut table := Seven.Hash.table es ms (o.has "-ba")
  let initial := if si then "  0M" else "  0%"
  Seven.Display.pulse pf initial
  if pf == fd && pf != 0 then
    let lines := (table.splitOn "\n").toArray
    let head := if o.has "-ba" then 0 else 2
    let mut acc := String.intercalate "\n" (lines.extract 0 head).toList
    if head != 0 then acc := acc ++ "\n"
    let mut pos := 0
    for (e,j) in es.zipIdx do
      let name := if si then "" else " " ++ e.name
      if j==0 && head != 0 then acc := acc ++ Seven.Display.pulseStr (initial ++ name)
      let pct := Seven.Display.pad ' ' 3 (toString ((100*pos)/max 1 (totalSize es))) ++ "%"
      acc := acc ++ lines[j+head]! ++ "\n" ++ Seven.Display.pulseStr ((if si then initial else pct) ++ " " ++ toString (j+1) ++ name)
      pos := pos+e.size
    table := acc ++ String.intercalate "\n" (lines.extract (head+es.length) lines.size).toList
  if s.warn.isEmpty then printTo fd table; return 0
  printTo fd (if table.endsWith "Everything is Ok\n" then (table.dropEnd 17).toString else table)
  printTo (if fd == 0 then errFd o else fd) (summary s)
  return 1

def byName? (s : String) := Seven.Hash.methods.find? fun m => m.name.toLower == s.toLower
def manifestEncode (es : List Entry) (o : Options) : Except String Bytes := do
  let x := ext o.arc
  let typ := ((o.val? "-mm=").getD (if x == "" || byExt x != "hash" then "sha256" else x))
  let some m := byName? typ | throw notImpl
  return b (String.join ((es.filter (!·.isDir)).map fun e => hashText m e.data ++ "  " ++ e.name ++ "\n"))

def manifestDecode (p : String) (bs : Bytes) : Except String Archive := do
  let mut entries := []
  let mut widths := []
  for row in ((str bs).replace "\r\n" "\n").splitOn "\n" do
    if row == "" || row.startsWith ";" || row.startsWith "#" then continue
    let chars := row.toList.takeWhile fun c => c.isDigit || (c.toLower >= 'a' && c.toLower <= 'f')
    let h := String.ofList chars
    let n := chars.length
    if ![8,16,32,40,56,64,96,128].contains n then throw "Is not archive"
    let tail := (row.drop n).toString
    if !tail.startsWith " " then throw "Is not archive"
    let name := (tail.drop (if tail.startsWith "  " || tail.startsWith " *" then 2 else 1)).toString
    if !widths.contains n then widths := widths ++ [n]
    entries := entries ++ [{name, packed:=some (n/2), props:=[("Path",name),("Size",""),("Packed Size",toString (n/2)),("Method",""),("Checksum",h)]}]
  let some n := widths.head? | throw "Is not archive"
  let x := ext p
  let ch := toString (4*n) ++ "-bit" ++ (if x.isEmpty then "" else " filename_method:" ++ x)
  return {format:="Hash", size:=bs.length,entries,props:=[("Characteristics",ch)]}

def manifestTest (name : String) (es : List Entry) : M (List Entry) := es.mapM fun e => do
  let h := (e.props.lookup "Checksum").getD ""
  let typ := (byName? (ext name)).orElse fun _ => Seven.Hash.methods.find? (fun m => 2*m.width == h.length)
  let some m := typ | return {e with error:="Unsupported Method"}
  if !(safeParts e.name == components e.name) || e.name.startsWith "/" then return {e with error:="Data Error"}
  let .ok bs ← file (joinPath (parent name) e.name) | return {e with error:="Cannot find file"}
  return {e with data:=bs,size:=bs.length,error:=if (hashText m bs).toLower == h.toLower then "" else "CRC Failed"}

def extractSums (es : List Entry) (o : Options) := Id.run do
  if (o.val? "-scrc").isNone then return ""
  let some ms := Seven.Hash.selectMethods (Seven.Hash.switches o) | return ""
  let text := Seven.Hash.table es (Seven.Hash.methods.filter (ms.contains ·)) false
  let parts := text.splitOn "\n\n"
  return "\n" ++ String.intercalate "\n\n" (parts.drop 2 |>.dropLast) ++ "\n\n"

end Seven.Digests
