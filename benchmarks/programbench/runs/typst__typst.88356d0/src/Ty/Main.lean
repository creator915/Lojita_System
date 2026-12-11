import Ty.Types
import Ty.Runtime
import Ty.Commands
import Ty.Document
import Ty.Cli
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.Types
import Ty.Project
import Ty.Render
import LojitaCtx.Posix.ExtTypes
namespace Ty.Main
open Ty.Types
open Ty.Runtime
open Ty.Commands
open Ty.Document

open LojitaCtx.Posix

def isDirectory (path : String) : FreeSys CoreCaps Bool := do
  if path == "-" || path.isEmpty then return false
  let .ok st ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b path) true))).toSys hFs | return false
  return st.kind == .directory

def inspection (c : Config) : FreeSys CoreCaps (Bool × Bool) := do
  if !isBuild c && !["query","eval"].contains c.cmd then return (true,false)
  let root ← if c.has "root" then do
      let st ← Ty.Project.dirStatus (c.get "root")
      pure st.isSome
    else pure true
  return (root,← isDirectory (inputName c))

def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

def now : FreeSys CoreCaps Nat := do
  let .ok ns ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock | return 0
  return ns

def datetime (c : Config) (ns : Nat) : Config :=
  if c.has "creation-timestamp" then c
  else {c with opts := ("creation-timestamp",toString (ns/1000000000)) :: c.opts}

def status (c : Config) (ns : Nat) (msg : String) : String :=
  let sec := ns / 1000000000
  let two := fun (x : Nat) => (toString (100+x)).drop 1 |>.toString
  let clock := two (sec/3600%24) ++ ":" ++ two (sec/60%60) ++ ":" ++ two (sec%60)
  "watching " ++ displayPath (inputName c) ++ "\nwriting to " ++ outputPath c ++ "\n\n[" ++ clock ++ "] " ++ msg ++ "\n\n"

def finish (c : Config) (a b : Nat) (o : Output) : Output := Id.run do
  let mut result := o
  if c.has "timings" then
    let name := c.get "timings"
    let path := if name.isEmpty then "record-0.json" else name
    let event := fun (phase ts : String) =>
      "{\"name\":\"compile once\",\"cat\":\"typst\",\"ph\":\"" ++ phase ++ "\",\"ts\":" ++ ts ++ ",\"pid\":1,\"tid\":1,\"args\":null}"
    let timing := "[" ++ event "B" "0.0" ++ "," ++ event "E" (Ty.Render.floatText (Float.ofNat (b-a)/1000)) ++ "]"
    result := {result with files := result.files ++ [(path,timing)]}
  if c.cmd == "watch" && (checkOptions c).isNone then
    let elapsed := Ty.Render.floatText ((Float.ofNat (b-a) / 10000).round / 100)
    let msg := if o.code != 0 then "compiled with errors" else
      (if o.err.isEmpty then "compiled successfully" else "compiled with warnings") ++ " in " ++ elapsed ++ " ms"
    let warning := if inputName c == "-" then basic c
      "cannot watch changes for stdin\n = hint: to recompile on changes, watch a regular file instead\n = hint: to compile once and exit, please use \x60typst compile\x60 instead" true else ""
    let begin := if o.err.startsWith "error: input file not found" then "" else status c a "compiling ..."
    result := {result with err := begin ++ status c b msg ++ o.err ++ warning}
  if color c && result.err.startsWith "error:" then
    return {result with err := "\x1b[0m\x1b[1m\x1b[38;5;9merror\x1b[0m" ++ (result.err.drop 5).toString}
  return result

def execute (c : Config) :=
  let path := inputName c
  let paths := if (isBuild c || ["query","eval"].contains c.cmd) && !path.isEmpty && (checkOptions c).isNone then [path] else []
  (PosixMachine.ofFree now).bind fun start =>
    (PosixMachine.ofFree (inspection c)).bind fun (rootOK,isDir) =>
      (loadFiles paths (dependencies c)).bind fun files =>
        let o := process (datetime c start) files rootOK isDir
        (PosixMachine.ofFree now).bind fun stop =>
          (emit (finish c start stop o)).map fun rc => (rc,files.map Prod.fst)

def watchStats (paths : List String) : FreeSys CoreCaps (List Nat) :=
  paths.mapM fun path => do
    let .ok st ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b path) true))).toSys hFs
      | return 0
    return st.mtimeNs

def waitChange (paths : List String) :=
  (PosixMachine.ofFree (watchStats paths)).bind fun orig =>
    loopM () fun _ =>
      PosixMachine.ofFree (A := Unit ⊕ Unit) do
        let _ ← FreeSys.call (PolyOp.await (.sleep 100000000)).toSys hClock
        let stats ← watchStats paths
        if stats != orig then return .inr ()
        return .inl ()

def driver (c : Config) :=
  loopM () fun _ =>
    (execute c).bind fun (code,paths) =>
      let done := c.cmd != "watch" || (checkOptions c).isSome
      let paths := if paths.isEmpty then [inputName c] else paths
      selectM done (pureM (.inr code)) ((waitChange paths).map (fun _ => .inl ()))

def app :=
  (PosixMachine.ofFree argsEnv).bind fun (args,env) =>
    let parsed := Ty.Cli.parse args env
    let c := parsed.toOption.getD {}
    let direct := match parsed with
      | .error o => o
      | .ok _ => ({} : Output)
    selectM parsed.isOk
      (selectM (c.cmd == "init") ((Ty.Project.initProject c).bind emit) (driver c))
      (emit direct)

end Ty.Main
