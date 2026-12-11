import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Fetch.Types
import Fetch.Manual
import Fetch.Cli
import Fetch.SystemIO
import Fetch.Image
import Fetch.Sources
import Fetch.Patterns
import Fetch.Repository
import Fetch.Document
import Fetch.Logos
import Fetch.Terminal
namespace Fetch.Main
open Fetch.SystemIO Fetch.Types LojitaCtx.Posix LojitaCtx.Oracle

abbrev Result := UInt32 × String

def normalize (cwd input : String) : String := Id.run do
  let parts := input.splitOn "/"
  if !parts.contains ".." then return input
  let mut absolute := input.startsWith "/"
  let mut rev : List String := []
  for part in parts do
    if part == "." || part.isEmpty then continue
    if part == ".." then
      if rev.isEmpty && !absolute then
        absolute := true
        rev := ((cwd.splitOn "/").filter (!·.isEmpty)).reverse
      rev := rev.drop 1
    else rev := part::rev
  if !absolute && rev.isEmpty then return "."
  let normalized := (if absolute then "/" else "") ++ String.intercalate "/" rev.reverse
  return if normalized == cwd then "." else normalized

def discover (cwd path : String) :=
  let dir := normalize cwd path
  let noRepo := "Error: Could not find a git repository in '" ++ dir ++ "' or in any of its parents\n"
  let invalid := "Error: Failed to access a directory, or path is not a directory: '" ++ dir ++ "'\n"
  (PosixMachine.ofFree (stat dir)).bind fun st =>
    PosixMachine.doneOr (A := Except String String) <| match st with
    | some {kind := .directory, ..} =>
      let parts := dir.splitOn "/"
      let search := if parts.contains ".git" then
          let parent := String.intercalate "/" (parts.takeWhile (· != ".git"))
          if parent.isEmpty then "." else parent
        else dir
      .inr <| (git search ["rev-parse","--show-toplevel"]).map fun out =>
        if out.isEmpty then .error noRepo else .ok (out.dropEnd 1).toString
    | _ => .inl (.error invalid)

def runRepo (ctx : Context) (o : Options) (root : String) :=
  advance (collect Repository.queries (fun q => git root q.2)) fun raw =>
    advance (collect ((Repository.names raw).filter (Sources.relevant o)) (source root)) fun files =>
      (Image.check ctx o).map fun picture =>
        match Repository.report o ctx.now raw files with
        | .error e => ((1, e) : Result)
        | .ok info => match picture with
        | .error err => (1,err)
        | .ok image => if o.format.isEmpty then
            let rgb := o.trueColor == "always" || (o.trueColor == "auto" &&
              ["truecolor","24bit"].contains ((ctx.env.lookup "COLORTERM").getD ""))
            (0, Terminal.render o info rgb image)
          else (0, Document.render o info)

def run (ctx : Context) :=
  let env := fun k => (ctx.env.lookup k).getD ""
  let color := (env "NO_COLOR").isEmpty &&
    (if !["","0"].contains (env "CLICOLOR_FORCE") then true else
      ctx.tty && env "TERM" != "dumb" && env "CLICOLOR" != "0")
  PosixMachine.doneOr (A := Result) <| match Cli.parse ctx.args with
  | .error (code,message) =>
    let desc := if color then String.intercalate "\n" ((message.splitOn "\n").map Manual.paintDiagnostic) else message
    .inl (code,desc)
  | .ok o =>
    if !o.special.isEmpty then .inl (0,Manual.output o.special ctx.width color) else
    .inr <| advance (discover ctx.cwd o.input) fun repo =>
      PosixMachine.doneOr <| match repo with
      | .error e => .inl (1,e)
      | .ok root => .inr (runRepo ctx o root)

def app := advance (advance (PosixMachine.ofFree start) run) fun (code, out) => send code out

end Fetch.Main
