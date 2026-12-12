import Quill.Types
import Quill.Cli
import Quill.Media
import Quill.Messages
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
namespace Quill.Driver
open Quill.Types Quill.Cli LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def bytes (s : String) : Bytes := s.toUTF8.data.toList
def decode (x : Bytes) : String := (String.fromUTF8? x.toByteArray).getD ""

def arguments : FreeSys CoreCaps (List String × String) := do
  let .ok args ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv | return ([],"")
  let .ok env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv | return (args.map decode,"")
  let dataHome := ((env.lookup (bytes "XDG_DATA_HOME")).map decode).getD ""
  return (args.map decode,dataHome)

def missing (f : String) := fail 1 ("executable: " ++ f ++ ": withBinaryFile: does not exist (No such file or directory)")
def fileError (k f : String) : Result :=
  match k with
  | "syntax-definition" => fail 1 ("executable: " ++ f ++ ": openBinaryFile: does not exist (No such file or directory)")
  | "input" | "abbreviations" | "defaults" => missing f
  | "template" => fail 97 ("Could not find data file templates/" ++ f)
  | "metadata-file" => fail 98 ("Could not find metadata file " ++ f)
  | "lua-filter" => fail 83 ("Error running filter " ++ f ++ ":\ncannot open " ++ f ++ ": No such file or directory")
  | _ => fail 99 ("File " ++ f ++ " not found in resource path")

def readFiles (fs : KV) : PosixMachine CoreCaps (KV × KV × Option (Fd × ReadProgress)) (Check KV) :=
  ⟨(fs,[],none), fun
    | ([],acc,_) => pure (.inr (.ok acc.reverse))
    | ((k,f)::tail,acc,state) => do
      match ← (FsLib.readFileAll hIo hFs (bytes f)).step state with
      | .inl s => return .inl ((k,f)::tail,acc,s)
      | .inr (.ok bs) =>
        let s := if k == "media-img" then Media.base64 bs else if k == "media-rtf" then Media.toHex bs else decode bs
        let s := if s.startsWith "\uFEFF" then drop 1 s else s
        return .inl (tail,(f,s)::acc,none)
      | _ => if k.startsWith "media-" then return .inl (tail,acc,none) else return .inr (.error (fileError k f))⟩

def writeFile (f s : String) :=
  (FsLib.mkdirP hFs (FsLib.parentAndName (bytes f)).1).andThen
    (FsLib.writeFileTrunc hIo hFs (bytes f) (bytes s))

def emit (r : Result) :=
  (writeAll hIo {fd := 1, remaining := bytes r.out}).andThen
    ((writeAll hIo {fd := 2, remaining := bytes r.err}).map (fun _ => r.code))

def send (o : Opt) (r : Result) :=
  let output := o.get "output" "-"
  (PosixMachine.doneOr (if !o.has "log" then .inl (.ok ()) else .inr (writeFile (o.get "log") r.logData))).bind fun _ =>
    (PosixMachine.doneOr (if output == "-" || r.code != 0 then .inl (.ok ()) else .inr (writeFile output r.out))).bind fun status =>
      match status with
      | .ok _ => emit (if output == "-" then r else { r with out := "" })
      | _ => emit (missing output)

def inputNames (o : Opt) := if o.files.isEmpty then ["-"] else o.files

def resourcesFor (o : Opt) : KV :=
  let aux := o.opts.filterMap fun (k,f) =>
    if k == "template" && suffixOf f == "" then some (k,f ++ "." ++ o.writer)
    else if o.flag "citeproc" && (k == "bibliography" || k == "csl") then some (k,f)
    else if ["metadata-file","abbreviations","syntax-definition","template","include-in-header","include-before-body","include-after-body","lua-filter"].contains k then some (k,f)
    else none
  (aux ++ (o.files.filter (· != "-")).map (fun f => ("input",f))).eraseDups

abbrev Converter := Opt → KV → Check Result

def process (convert : Converter) (o : Opt) (_w : String) (inputs : Check KV) (stdin : Bytes) : Result := Id.run do
  let res := do
    let files ← inputs
    convert o (("-", decode stdin)::files)
  let r := match res with | .ok r | .error r => r
  return r

def diagnostics (o : Opt) (w : String) (r : Result) : Result := Id.run do
  let err := w ++ (if o.flag "quiet" && r.code == 0 then "" else r.err)
  let all := w ++ r.err
  let logData := if o.has "log" then Messages.logJson all else "[]"
  let warned := (all.splitOn "\n").any fun l => l.startsWith "[WARNING]" && !l.startsWith "[WARNING] Deprecated:"
  if r.code == 0 && o.flag "fail-if-warnings" && warned then
    return { (fail 3 (err ++ "Failing because there were warnings.")) with logData }
  return { r with err, logData }

def dispatch (convert : Converter) (plan : Check (Opt × String)) :=
  let o := match plan with | .ok (o,_) => o | _ => {}
  (readFiles (resourcesFor o)).bind fun files =>
    (PosixMachine.doneOr (if plan.isOk && files.isOk && (inputNames o).contains "-" then
      .inr ((readAll hIo {fd := 0}).map fun (r,_) => match r with | .ok bs => bs | _ => [])
      else .inl [])).bind fun stdin =>
      let (r,w) := match plan with
        | .error result => (result,"")
        | .ok (_,ws) => (process convert o ws files stdin,ws)
      (readFiles (Media.sources o r)).bind fun media =>
        let result := Media.attach o r (media.toOption.getD [])
        send o (diagnostics o w result)

def run (defaults : Opt → KV → Check Opt) (convert : Converter) :=
  (PosixMachine.ofFree arguments).bind fun (args,home) =>
    let (raw,errors) := parse args
    let ds := (raw.vals "defaults").map fun f => ("defaults", if suffixOf f == "" then f ++ ".yaml" else f)
    (readFiles ds).bind fun config =>
      let plan := do prepare (← defaults raw (← config)) errors
      dispatch convert (plan.mapError fun r =>
        if raw.has "version" && home.startsWith "/" then
          {r with out := r.out.replace "/work/.local/share/pandoc" (home ++ "/pandoc")}
        else r)

end Quill.Driver
