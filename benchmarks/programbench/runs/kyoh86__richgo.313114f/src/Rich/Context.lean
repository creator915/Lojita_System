import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Rich.Types
import Rich.Text
namespace Rich.Context
open LojitaCtx.Posix LojitaCtx.Io Rich.Types

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def b (s : String) : Bytes := s.toUTF8.data.toList
def str (xs : Bytes) : String := (String.fromUTF8? xs.toByteArray).getD ""
def val {α : Type} (r : Ret α) (d : α) := match r with | .ok a => a | _ => d
abbrev Env := List (Bytes × Bytes)
def var (e : Env) (k : String) (d : String := "") : String :=
  let v := ((e.lookup (b k)).map str).getD ""
  if v == "" then d else v

def joinPath (l r : String) := if l.isEmpty then r else if l.endsWith "/" then l ++ r else l ++ "/" ++ r

def cleanPath (s : String) : String := Id.run do
  let absolute := s.startsWith "/"
  let mut rev : List String := []
  for entry in s.splitOn "/" do
    if entry == "." || entry == "" then continue
    if entry == ".." then
      match rev with
      | h :: t => rev := if h == ".." then entry :: rev else t
      | [] => if !absolute then rev := [".."]
    else rev := entry :: rev
  let joined := String.intercalate "/" rev.reverse
  return if absolute then "/" ++ joined else if joined == "" then "." else joined

def configPaths (cwd : String) (env : Env) : List String :=
  let home := var env "HOME"
  let gp := var env "GOPATH" (if home.isEmpty then "" else joinPath home "go")
  let gr := var env "GOROOT" "/usr/local/go"
  let dirs := if var env "RICHGO_LOCAL" == "1" then [cwd] else [cwd,gp,gr,home]
  dirs.filter (!·.isEmpty) |>.flatMap fun d =>
    [".richstyle",".richstyle.yaml",".richstyle.yml"].map fun f => cleanPath (joinPath d f)

/-- Resolve the tool on the process's PATH, without a shell. -/
def findGo : List String → FreeSys CoreCaps Bytes
  | [] => pure (b "go")
  | dir :: dirs => do
    let path := b (joinPath dir "go")
    match ← FreeSys.call (PolyOp.getAttr (.access none path 1 true)).toSys hFs with
    | .ok _ => return path
    | _ => findGo dirs

structure Invocation where
  args : List Bytes
  goTool : Bytes
  paths : List String
  colorOut : Bool
  colorErr : Bool

def invocation : FreeSys CoreCaps Invocation := do
  let args := val (← FreeSys.call (PolyOp.getAttr .args).toSys hEnv) []
  let env := val (← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv) []
  let cwd := str (val (← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs) (b "."))
  let forced := !(var env "RICHGO_FORCE_COLOR").isEmpty
  let output := val (← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty) false
  let error := val (← FreeSys.call (PolyOp.getAttr (.isatty 2)).toSys hTty) false
  let goTool ← findGo ((var env "PATH" "/usr/local/go/bin:/usr/bin:/bin").splitOn ":")
  return ⟨args,goTool,configPaths cwd env,forced || output,forced || error⟩

def pad2 (n : Nat) : String := if n < 10 then "0" ++ toString n else toString n

/-- Transform seconds since the Unix epoch to a Gregorian UTC log timestamp. -/
def timestamp (secs : Nat) : String :=
  let z := secs / 86400 + 719468
  let era := z / 146097
  let doe := z % 146097
  let yoe := (doe - doe/1460 + doe/36524 - doe/146096) / 365
  let doy := doe - (yoe*365 + yoe/4 - yoe/100)
  let mp := (5*doy+2)/153
  let day := doy - (153*mp+2)/5 + 1
  let m := if mp < 10 then mp+3 else mp-9
  let y := yoe + era*400 + (if m ≤ 2 then 1 else 0)
  toString y ++ "/" ++ pad2 m ++ "/" ++ pad2 day ++ " " ++ pad2 (secs / 3600 % 24)
    ++ ":" ++ pad2 (secs / 60 % 60) ++ ":" ++ pad2 (secs % 60)

def logMsg (s : String) : FreeSys CoreCaps Unit := do
  let t : Nat := val (α := Nat) (← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock) 0
  let msg := timestamp (t / 1000000000) ++ " " ++ s ++ "\n"
  let _ ← FreeSys.call (PolyOp.mutate (.stream 2 msg.toUTF8 none)).toSys hIo
  return ()

def readError (path : String) : Errno → Option String
  | .ENOENT => none
  | .ENOTDIR => some ("open " ++ path ++ ": not a directory")
  | .EISDIR => some ("read " ++ path ++ ": is a directory")
  | .EACCES => some ("open " ++ path ++ ": permission denied")
  | .ELOOP => some ("open " ++ path ++ ": too many levels of symbolic links")
  | _ => some ("read " ++ path ++ ": input/output error")

abbrev LoadState := List String × Config × Option (Fd × ReadProgress)

def loadConfig (paths : List String) (parse : Config → String → Except String Config) :
    PosixMachine CoreCaps LoadState Config :=
  ⟨(paths,{},none), fun
    | ([],c,_) => pure (.inr c)
    | (path :: rest,c,r) => do
      match ← (FsLib.readFileAll hIo hFs (b path)).step r with
      | .inl next => return .inl (path :: rest,c,next)
      | .inr res =>
        match res with
        | .ok bs =>
          match (Rich.Text.yaml bs).bind (parse c) with
          | .ok fresh => return .inl (rest,fresh,none)
          | .error msg =>
            logMsg ("error unmarshaling yaml from " ++ path ++ " :  " ++ msg)
            return .inl (rest,c,none)
        | .err e =>
          if let some msg := readError path e then
            logMsg ("error reading from " ++ path ++ " :  " ++ msg)
          return .inl (rest,c,none)
        | .wouldBlock _ => return .inl (rest,c,none)⟩

/-- Choice between two different coalgebraic state spaces. -/
def choose {A S T : Type} : (PosixMachine CoreCaps S A ⊕ PosixMachine CoreCaps T A) →
    PosixMachine CoreCaps (S ⊕ T) A
  | .inl m => ⟨.inl m.init,fun
    | .inl s => (m.step s).bind fun | .inl n => pure (.inl (.inl n)) | .inr a => pure (.inr a)
    | .inr _ => pure (.inl (.inl m.init))⟩
  | .inr m => ⟨.inr m.init,fun
    | .inr t => (m.step t).bind fun | .inl n => pure (.inl (.inr n)) | .inr a => pure (.inr a)
    | .inl _ => pure (.inl (.inr m.init))⟩

end Rich.Context
