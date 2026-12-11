import Hush.CmdFS
import Hush.Async
import Hush.Colorize
import Hush.Cli
import Hush.Types
import Hush.Runtime
import Hush.Engine
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Hush.Driver
open Hush.Types Hush.Runtime Hush.Engine LojitaCtx.Posix

structure Language where
  lex : String → List Tok
  parse : List Tok → Node × List Diag
  ast : Node → String
  analyze : Node → String × List Diag

def bar := "--------------------------------------------------"
def sectionText (title file body : String) :=
  bar ++ "\n" ++ title ++ " for " ++ file ++ "\n" ++ body ++ "\n" ++ bar ++ "\n"

def listTokens (file : String) (ts : List Tok) :=
  bar ++ "\n" ++ String.join (ts.map fun t => (if t.kind == "err" then "Error: " ++ loc t.pos ++ " - " ++ t.text
    else file ++ " (" ++ loc t.pos ++ "):\t" ++ t.display) ++ "\n") ++ bar ++ "\n"

def listDiags (file kind : String) (ds : List Diag) :=
  String.join ((ds.take 20).map (fun d => diagnostic file d ++ "\n")) ++
  (if ds.length > 20 then "20 more supressed " ++ kind ++ " errors\n" else "")

structure Report where
  tree : Node := default
  out : String := ""
  err : String := ""
  semErr : String := ""
  code : UInt32 := 0
  deriving Inhabited

mutual
def malformed : Node → Bool
  | .mk tag value _ ns => ["bad","wordBad","redirBad"].contains tag || (tag == "id" && value == "***ill-formed***") || malformedList ns
def malformedList : List Node → Bool
  | [] => false
  | n::ns => malformed n || malformedList ns
end

def inspectSource (lang : Language) (fs : List String) (file source : String) : Report := Id.run do
  let ts := lang.lex source
  if let some t := ts.find? (fun t => t.kind == "fatal") then
    return {code := 101, err := "\nthread 'main' (7) panicked at " ++ t.text ++ "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"}
  let (tree,syn) := lang.parse ts
  let (prog,sem) := lang.analyze tree
  let err := listDiags file "syntax" syn
  let semErr := listDiags file "semantic" sem
  let mut out := ""
  if fs.contains "lex" then out := listTokens file ts
  if fs.contains "ast" then out := out ++ sectionText "AST" file (lang.ast tree)
  if fs.contains "program" && sem.isEmpty && !malformed tree then
    out := out ++ sectionText "Program" file prog
  return {tree,err,semErr,out,code := if err.isEmpty && semErr.isEmpty then 0 else 2}

def normalizedPath (path : String) : String :=
  "/" ++ String.intercalate "/" (((path.splitOn "/").foldl (fun prev s =>
    if s == "" || s == "." then prev else if s == ".." then prev.drop 1 else s::prev) ([] : List String)).reverse)

def modulePath (name file : String) : R String := do
  if name.startsWith "/" then return name
  let wd ← liftM (FreeSys.call (PolyOp.getAttr .cwd).toSys hFs : FreeSys CoreCaps (Ret Bytes))
  let cwd := match wd with | .ok bs => unb bs | _ => "."
  let current := if file.startsWith "/" then file else cwd ++ "/" ++ file
  let parent := String.intercalate "/" ((current.splitOn "/").dropLast)
  return parent ++ "/" ++ name

def tty (fd : Fd) : FreeSys CoreCaps Bool := do
  let r : Ret Bool ← FreeSys.call (PolyOp.getAttr (.isatty fd)).toSys (show Cap.ttyCap ∈ CoreCaps by decide)
  return match r with | .ok x => x | _ => false

def putErr (file msg : String) : FreeSys CoreCaps Unit := do
  unless msg.isEmpty do
    let colored ← tty 2
    Cli.directWrite 2 (if colored then Colorize.err file msg else msg)

def readModule (lang : Language) (name : String) (p : Pos) : R (String × Node) := do
  let s ← get
  if name.isEmpty then failAt p "No such file or directory (os error 2)"
  if name.contains '\x00' then failAt p "file name contained an unexpected NUL byte"
  let path ← modulePath name s.file
  let metadata ← liftM (CmdFS.statPath path)
  let st ← match metadata with
    | .ok st => pure st
    | .error e => failAt p (CmdFS.errorText e)
  if st.kind == .directory then failAt p "Is a directory (os error 21)"
  let fd ← match ← liftM (CmdFS.openFd path {cloexec := true}) with
    | .ok fd => pure fd
    | .error e => failAt p (CmdFS.errorText e)
  let link ← liftM (FreeSys.call (PolyOp.getAttr (.readlink none (b ("/proc/self/fd/" ++ toString fd)))).toSys hFs : FreeSys CoreCaps (Ret Bytes))
  let file := match link with | .ok v => unb v | _ => normalizedPath path
  if s.modules.lookup file |>.isSome then
    liftM (CmdFS.closeFd fd)
    return (file,default)
  let content ← liftM (CmdFS.readSpool fd)
  liftM (CmdFS.closeFd fd)
  let src ← match content with | .ok src => pure src | .error e => failAt p (CmdFS.errorText e)
  let result := inspectSource lang [] file src
  if result.code != 0 then
    liftM (putErr file (result.err ++ result.semErr) : FreeSys CoreCaps Unit)
    failAt p ("failed to import module (" ++ file ++ ")")
  else
    return (file,result.tree)

def run (lang : Language) (svc : Services) (c : Cli.Config) (file : String) (source : Bytes) :
    PosixMachine CoreCaps (Option MachineState) UInt32 :=
  let report := inspectSource lang c.enabled file (Cli.asString source)
  let prog := Engine.program svc report.tree file c.args
  ⟨none, fun
    | none => do
      putErr file report.err
      unless report.out.isEmpty do
        let colored ← tty 1
        Cli.directWrite 1 (if colored then Colorize.out file report.out else report.out)
      putErr file report.semErr
      if report.code != 0 || c.enabled.contains "check" then return .inr report.code
      return .inl (some prog.init)
    | some state => do
      match ← prog.step state with
      | .inl next => return .inl (some next)
      | .inr (r,s) =>
        Cli.directWrite 1 s.outBuf
        s.active.forM Async.abort
        match r with
        | .error (.panic err) => putErr s.file (err ++ "\n"); return .inr 127
        | .error (.quit code) => return .inr code
        | _ => return .inr 0⟩

end Hush.Driver
