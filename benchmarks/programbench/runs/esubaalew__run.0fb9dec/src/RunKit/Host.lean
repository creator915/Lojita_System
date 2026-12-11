import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import RunKit.Types
namespace RunKit.Host
open LojitaCtx.Posix LojitaCtx.Io RunKit.Types

abbrev Machine := PosixMachine CoreCaps
abbrev Round := FreeSys CoreCaps

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def asText (bs : Bytes) := (String.fromUTF8? bs.toByteArray).getD ""

def close (fd : Fd) : Round Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

def closeOpt (fd : Option Fd) : Round Unit :=
  match fd with | some i => close i | none => pure ()

def liftR {A : Type} (r : Round A) : Machine Unit A := PosixMachine.ofFree r

/-- Route independent state spaces without changing the result boundary. -/
def route {S T A : Type} : Machine S A ⊕ Machine T A → Machine (S ⊕ T) A
  | .inl m => ⟨.inl m.init, fun s => do
      let r ← m.step (match s with | .inl x => x | _ => m.init)
      return match r with | .inl n => .inl (.inl n) | .inr a => .inr a⟩
  | .inr m => ⟨.inr m.init, fun s => do
      let r ← m.step (match s with | .inr x => x | _ => m.init)
      return match r with | .inl n => .inl (.inr n) | .inr a => .inr a⟩

def message (status : UInt32) (out err : String) :=
  (writeAll hIo {fd := 1, remaining := bytes out}).andThen <|
    (writeAll hIo {fd := 2, remaining := bytes err}).map (fun _ => status)

def existsPath (p : String) : Round Bool := do
  let r ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes p) true))).toSys hFs
  return match r with | .ok _ => true | _ => false

def searchPath : Round (List String) := do
  let r : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let .ok entries := r | return ["/usr/bin","/bin"]
  let some (_, p) := entries.find? (fun kv => kv.1 == bytes "PATH") | return ["/usr/bin", "/bin"]
  return (asText p).splitOn ":"

def atDir (d name : String) : String :=
  if d.isEmpty then "./" ++ name else if d.endsWith "/" then d ++ name else d ++ "/" ++ name

def findProgram (dirs names : List String) : Round (Option String) :=
  let choices := names.flatMap fun n =>
    if n.contains '/' then [n] else dirs.map (fun d => atDir d n)
  choices.findM? fun p => do
    let s ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes p) true))).toSys hFs
    let .ok st := s | return false
    if st.kind != .regular then return false
    let r ← FreeSys.call (PolyOp.getAttr (.access none (bytes p) 1 false)).toSys hFs
    return match r with | .ok () => true | _ => false

def isTerminal : Round Bool := do
  let r ← FreeSys.call (PolyOp.getAttr (.isatty 0)).toSys hTty
  return match r with | .ok b => b | _ => false

def useColor (fd : Fd) : Round Bool := do
  let env : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  if let .ok vars := env then
    let get := fun k => ((vars.lookup (bytes k)).map asText).getD ""
    if get "NO_COLOR" != "" then return false
    let force := get "CLICOLOR_FORCE"
    if force != "" && force != "0" then return true
    if get "TERM" == "dumb" || get "CLICOLOR" == "0" then return false
  let r ← FreeSys.call (PolyOp.getAttr (.isatty fd)).toSys hTty
  return match r with | .ok b => b | _ => false

end RunKit.Host
