import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import RunKit.Types
import RunKit.Host
import RunKit.Process
import RunKit.Scratch
namespace RunKit.Capture
open LojitaCtx.Posix LojitaCtx.Io RunKit.Types RunKit.Host RunKit.Process

/-- Feedback over entire suspended machines. Do not reissue the first
    request of a child each time the outer machine is resumed. -/
def cycle {A R S : Type} (first : A) (body : A → Machine S (A ⊕ R)) :
    Machine (Machine S (A ⊕ R)) R :=
  ⟨body first, fun m => do
    match ← m.step m.init with
    | .inl s => return .inl {m with init := s}
    | .inr (.inl a) => return .inl (body a)
    | .inr (.inr r) => return .inr r⟩

def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

def clock : Round Nat := do
  match ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock with
  | .ok n => return n
  | _ => return 0

structure Output where
  rc : UInt32 := 0
  out : String := ""
  err : String := ""

abbrev Result := Except String Output

private def contents (fd? : Option Fd) :=
  route <| match fd? with
  | none => .inl (liftR (pure ""))
  | some fd =>
    .inr <| (liftR (FreeSys.call (PolyOp.setAttr (.seek fd 0 .set)).toSys hIo)).andThen <|
      (readAll hIo {fd}).bind fun (r, _) =>
        (liftR (close fd)).map fun _ => match r with
          | .ok data => asText data
          | _ => ""

private def finishCapture (ch : Started) :=
  (liftR (closeOpt ch.sendEnd)).andThen <|
    (waitCode ch.child).bind fun rc =>
      (contents ch.cout).bind fun out =>
        (contents ch.cerr).map fun err => (Except.ok {rc,out,err} : Result)

private def capture (dirs : List String) (dir : Fd) (c : Cmd) :=
  (liftR (start dirs dir true c)).bind fun result =>
    route <| match result with
      | .error msg => .inl (liftR (pure (.error msg)))
      | .ok child => .inr (finishCapture child)

/-- Compiler diagnostics are visible on failure, not on successful compilation. -/
private def stages (dirs : List String) (dir : Fd) (cmds : List Cmd) :=
  cycle (R := Result) cmds fun remaining =>
    route <| match remaining with
      | [] => .inl (liftR (pure (.inr (.ok {}))))
      | c :: rest => .inr <| (capture dirs dir c).map fun result =>
        match result with
        | .ok o => if o.rc == 0 && !rest.isEmpty then .inl rest else .inr result
        | .error _ => .inr result

/-- Session source files are replaced between invocations. Only unlink
    validated single components relative to the original directory fd. -/
private def clearSources (t : RunKit.Scratch.Temp) (p : Plan) : Round Unit := do
  for (name, _) in p.files do
    if !name.isEmpty && !name.contains '/' && !name.contains '\x00' &&
        name != "." && name != ".." then
      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink (some t.fd) (bytes name) false))).toSys hFs

def run (dirs : List String) (t : RunKit.Scratch.Temp) (p : Plan) :=
  route <| match p.error with
    | some msg => .inl (liftR (pure (.error msg)))
    | none => .inr <| (liftR (clearSources t p)).andThen <|
      (RunKit.Scratch.stage t p.files).bind fun ok =>
        route <| if ok then .inr (stages dirs t.fd p.cmds)
          else .inl (liftR (pure (.error "Error: could not stage source files\n")))

end RunKit.Capture
