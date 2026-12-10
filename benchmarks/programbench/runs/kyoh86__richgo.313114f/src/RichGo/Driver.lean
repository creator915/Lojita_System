import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import RichGo.Types
import RichGo.Host
import RichGo.Stream
namespace RichGo.Driver
open LojitaCtx.Posix RichGo.Types RichGo.Host RichGo.Stream

def findGo (dirs : List String) : Action (Option String) := do
  match dirs with
  | [] => return none
  | d::ds =>
    let p := cleanPath ((if d.isEmpty then "." else d) ++ "/go")
    let st ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes p) true))).toSys hFs
    if let .ok v := st then
      if v.kind == FileKind.regular then
        let a ← FreeSys.call (PolyOp.getAttr (.access none (bytes p) 1 true)).toSys hFs
        if let .ok _ := a then return some p
    findGo ds

def panicText (msg : String) : Bytes :=
  bytes ("panic: " ++ msg ++ "\n\ngoroutine 1 [running]:\nmain.main()\n\tgithub.com/kyoh86/richgo/main.go:74 +0x465\n")

structure Run where
  streams : List Channel := []
  writes : List (Fd × Bytes) := []
  child : Option Fd := none
  fallback : UInt32 := 0
  after : List (Fd × Bytes) := []

def runMachine (r : Run) :=
  (pump r.streams r.writes).andThen <| (pump [] r.after).andThen <|
    (⟨(), fun _ => do
      let some fd := r.child | return .inr r.fallback
      let status ← FreeSys.call (PolyOp.observe (.childReap fd false)).toSys hProc
      match status with
      | .err .EINTR | .ok none => return .inl ()
      | _ =>
        closeFd fd
        match status with
        | .ok (some {status := .exited n, ..}) => return .inr (UInt32.ofNat n)
        | .ok (some {status := .signaled _, ..}) => return .inr (255 : UInt32)
        | _ => return .inr (1 : UInt32)⟩ : Machine Unit UInt32)

def stdEnds (out err : Render) : List (Fd × Bytes) :=
  [(1,(out .plain []).2),(2,(err .plain []).2)]

def badSpawn (msg : String) (writes : List (Fd × Bytes)) : Run :=
  {writes := writes ++ [(2,panicText msg)], fallback := 2}

def launchGo (path : String) (args : List Bytes) (fmt : Bool) (out err : Render) : Action Run := do
  let baseSpec : SpawnSpec :=
    { program := bytes path, argv := bytes "go" :: args, newProcessGroup := false }
  if !fmt then
    match ← FreeSys.call (PolyOp.acquire (.spawnChild baseSpec)).toSys hProc with
    | .ok ch => return {child := some ch}
    | .err e => return badSpawn ("fork/exec " ++ path ++ ": " ++ errText e) []
    | .wouldBlock _ => return badSpawn ("fork/exec " ++ path ++ ": resource temporarily unavailable") []
  let ends := stdEnds out err
  let .ok (r1,w1) ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo
    | return badSpawn "pipe: too many open files" ends
  let .ok (r2,w2) ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo
    | closeFd r1
      closeFd w1
      return badSpawn "pipe: too many open files" ends
  let child ← FreeSys.call (PolyOp.acquire (.spawnChild {baseSpec with fdMap := [(w1,1),(w2,2)]})).toSys hProc
  closeFd w1
  closeFd w2
  match child with
  | .ok fd => return { streams := [⟨r1,1,true,out,.plain,[]⟩,⟨r2,2,true,err,.plain,[]⟩], child := some fd }
  | v =>
    closeFd r1
    closeFd r2
    let why := match v with | .err e => errText e | _ => "resource temporarily unavailable"
    return badSpawn ("fork/exec " ++ path ++ ": " ++ why) ends

abbrev Renderer := Config → Except String Render

def dispatch (s : Setup) (cfg : Config) (make : Renderer) : Action Run := do
  let arg0 := s.args.head?.map str
  let filtered := arg0 == some "testfilter"
  let testCmd := arg0 == some "test"
  let styleOut := !(s.var "RICHGO_FORCE_COLOR").isEmpty || s.ttyOut
  let styleErr := !(s.var "RICHGO_FORCE_COLOR").isEmpty || s.ttyErr
  let result := if (filtered || testCmd) && (styleOut || styleErr) then make cfg else .ok echoLine
  let .ok render := result | return { writes := [(2,bytes (match result with | .error msg => msg | _ => ""))], fallback := 2 }
  let out := if styleOut then render else echoLine
  let err := if styleErr then render else echoLine
  if filtered then return { streams := [⟨0,1,false,out,.plain,[]⟩], after := [(2,(err .plain []).2)] }
  let path := s.var "PATH"
  let ends := if testCmd then stdEnds out err else []
  let some go ← findGo (if path.isEmpty then [] else path.splitOn ":") |
    return badSpawn "exec: \"go\": executable file not found in $PATH" ends
  if !go.startsWith "/" && !((s.var "GODEBUG").splitOn ",").contains "execerrdot=0" then
    return badSpawn "exec: \"go\": cannot run executable found relative to current directory" ends
  launchGo go s.args testCmd out err

def application (parse : Parser) (render : Renderer) :=
  follow (PosixMachine.ofFree setup) fun s =>
    follow (loadConfig parse (configPaths s)) fun cfg =>
      follow (PosixMachine.ofFree (dispatch s cfg render)) runMachine

end RichGo.Driver
