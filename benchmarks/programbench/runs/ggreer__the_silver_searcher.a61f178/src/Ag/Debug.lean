import Ag.Types
import Ag.Runtime
import Ag.Trace
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Types
import LojitaCtx.Io.FsLib
namespace Ag.Debug
open Ag.Types Ag.Runtime LojitaCtx.Posix LojitaCtx.Io

private def peek (path : String) :=
  let acquire : FreeSys CoreCaps (Ret Fd) := do
    let r ← FreeSys.call (PolyOp.acquire (.openFile none (bs path) {nonblock := true, cloexec := true} 0)).toSys hFs
    match r with
    | .ok fd =>
      let st : Ret StatObs ← FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys hIo
      match st with
      | .ok s => if s.kind == .regular then return .ok fd
      | _ => pure ()
      let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
      return .err .EINVAL
    | .err e => return .err e
    | .wouldBlock w => return .wouldBlock w
  (FsLib.withFd hIo acquire readFD).map fun
    | .ok d => String.fromUTF8? d
    | _ => none

private def snapshots (paths : List String) :=
  let files := paths.map fun p => Candidate.mk p false false
  (readAllCandidates files ([] : List (String × Option String)) fun rs c =>
    (peek c.path).map fun v => (c.path,v) :: rs).map List.reverse

private def base (cwd path : String) : String :=
  let raw := if path.startsWith "/" then path else cwd ++ "/" ++ path
  let parts := (raw.splitOn "/").foldl (fun acc s =>
    if s == "" || s == "." then acc else if s == ".." then acc.drop 1 else s :: acc) []
  "/" ++ String.intercalate "/" parts.reverse

def startup (pl : Platform) (o : Options) (stream : Bool) :=
  let enabled := !(o.unrestricted || o.allTypes || o.allText)
  let homeIgnore := if pl.home.isEmpty || !enabled then [] else [pl.home ++ "/.agignore"]
  let git := if o.skipVcs then "" else pl.xdg ++ "/git/ignore"
  let files := homeIgnore ++ (if git.isEmpty then [] else [git])
  let header := seqM (snapshots files) fun reads =>
    let cli := String.join (o.ignore.map fun s => "DEBUG: added ignore pattern " ++ s ++ " to root ignores\n")
    let start := cli ++ Ag.Trace.header o pl.home git (Ag.Trace.numWorkers pl.args o) reads
    send 1 start.toUTF8
  let roots := if stream then [] else if o.paths.isEmpty then ["."] else o.paths
  let paths := readAllCandidates (roots.map fun p => Candidate.mk p false false) () fun _ c =>
    let dir := if c.path.endsWith "/" then c.path else c.path ++ "/"
    let names := if o.unrestricted then [] else if o.skipVcs then [".ignore"] else [".ignore",".gitignore",".git/info/exclude",".hgignore"]
    seqM (snapshots (names.map (dir ++ ·))) fun fs =>
      (send 1 (Ag.Trace.searchPath o c.path (base pl.cwd c.path) fs).toUTF8).map fun _ => ()
  header.andThen paths

def fileEvent (o : Options) (c : Candidate) : String :=
  if c.explicitFile then "" else
    let name := ((c.path.splitOn "/").getLast?).getD c.path
    Ag.Trace.notIgnored name ++ (if o.listNames then Ag.Trace.nameMatched c.path else Ag.Trace.queued c.path)

end Ag.Debug
