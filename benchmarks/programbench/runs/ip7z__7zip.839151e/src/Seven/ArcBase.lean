import LojitaCtx.Posix.Types
import Seven.Types
import Seven.Match
import Seven.Cli
namespace Seven.ArcBase
open LojitaCtx.Posix Seven.Types Seven.Match Seven.Cli
structure Codecs where
  pack : String → List Entry → Options → Bytes → Except String Bytes
  unpack : String → Bytes → Options → Except String Archive

def scanArchive := "Scanning the drive for archives:\n"
def chosenFmt (o : Options) (name : String) :=
  let t := forced o
  if t != "" && t != "*" && t != "#" then t else byExt (ext name)
def openErrorText (name msg : String) (o : Options) : String :=
  let t := if forced o == "#" then "#" else chosenFmt o name
  if msg == "Cannot open encrypted archive. Wrong password?" then msg ++ "\n\nERRORS:\nHeaders Error\n" else
  if t == "" || t == "#" || t == "*" then "Cannot open the file as archive\n\n" else
    name ++ "\nOpen ERROR: Cannot open the file as [" ++ t ++ "] archive\n\n\nERRORS:\n" ++ (if ["Headers Error","Unexpected end of archive","Unexpected end of data"].contains msg then msg else "Is not archive") ++ "\n"
def trailing (ar : Archive) := (ar.props.lookup "Tail Size").isSome
def tailWarning := "There are data after the end of archive"
def desc (ar : Archive) (name : String) : String :=
  let prop := fun (k : String) => ((ar.props.lookup k).map fun v => k ++ " = " ++ v ++ "\n").getD ""
  "--\nPath = " ++ name ++ "\nType = " ++ ar.format ++ "\n" ++ (if trailing ar then "WARNINGS:\n" ++ tailWarning ++ "\n" else "") ++ prop "Offset" ++
    (if ["#","gzip","bzip2","lzma","lzma86","zstd"].contains ar.format || ar.props.lookup "_noPhysical" == some "+" then "" else "Physical Size = " ++ toString ar.size ++ "\n") ++
    prop "Tail Size" ++ String.join ((ar.props.filter (fun x => !x.1.startsWith "_" && !["Offset","Tail Size"].contains x.1)).map fun (k,v) => k ++ " = " ++ v ++ "\n")
def sortNames (es : List Entry) := es.mergeSort (fun a b => a.name ≤ b.name)
def renamePath (p : String) : List String → String
  | old::dest::xs =>
    if p == old then dest else if p.startsWith (old ++ "/") then dest ++ (p.drop old.length).toString else renamePath p xs
  | _ => p
def volumeName (path : String) (i : Nat) :=
  path ++ "." ++ String.ofList (List.replicate (3-(toString i).length) '0') ++ toString i
end Seven.ArcBase
