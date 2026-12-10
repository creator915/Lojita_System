import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Errno
import Repeat.Command
import Repeat.Types
import Repeat.Host
namespace Repeat.Stage
open LojitaCtx.Posix Repeat.Command Repeat.Types Repeat.Host

-- A stage is another instance of this sealed program, not a shell or a
-- textual evaluator. Tagged, counted argv records preserve literal word
-- boundaries, redirections and nested commands across execve.
def workerName : String := "loop:command-stage"
private def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def listCode (xs : List String) := toString xs.length :: xs
private def redirCode (rs : List Redir) :=
  toString rs.length :: rs.flatMap (fun r => [toString r.fd,r.op,r.arg])

mutual
  private def enc : Cmd → List String
    | .skip => ["N"]
    | .simple a rs => "A" :: listCode a ++ redirCode rs
    | .seq a b => ";" :: enc a ++ enc b
    | .andThen a b => "&" :: enc a ++ enc b
    | .orElse a b => "|" :: enc a ++ enc b
    | .pipe a b => "P" :: enc a ++ enc b
    | .neg a => "!" :: enc a
    | .group a => "(" :: enc a
    | .background a => "B" :: enc a
    | .branch c a b => "I" :: enc c ++ enc a ++ enc b
    | .declareFn k a => "F" :: k :: enc a
    | .redirected rs a => "R" :: redirCode rs ++ enc a
    | .whileDo z c a => (if z then "U" else "W") :: enc c ++ enc a
    | .forIn k none a => "X" :: k :: enc a
    | .forIn k (some ws) a => "L" :: k :: listCode ws ++ enc a
    | .caseOf w cs => "C" :: w :: toString cs.length :: encCases cs
  termination_by c => sizeOf c

  private def encCases : List (List String × Cmd) → List String
    | [] => []
    | (ps,c) :: rest => listCode ps ++ enc c ++ encCases rest
  termination_by cs => sizeOf cs

end

abbrev Reader := StateT (List String) Option

private def word : Reader String := fun
  | [] => none
  | w :: ws => some (w,ws)

private def nat : Reader Nat := do
  let s ← word
  match s.toNat? with | some n => return n | none => failure

private def many {α : Type} (readOne : Reader α) : Nat → Reader (List α)
  | 0 => pure []
  | n+1 => do
    let x ← readOne
    return x :: (← many readOne n)

private def strings : Reader (List String) := do many word (← nat)
private def redirects : Reader (List Redir) := do
  many (do return ⟨← nat,← word,← word⟩) (← nat)

private def dec : Nat → Reader Cmd
  | 0 => failure
  | n+1 => do
    match ← word with
    | "N" => return .skip
    | "A" => return .simple (← strings) (← redirects)
    | ";" => return .seq (← dec n) (← dec n)
    | "&" => return .andThen (← dec n) (← dec n)
    | "|" => return .orElse (← dec n) (← dec n)
    | "P" => return .pipe (← dec n) (← dec n)
    | "I" => return .branch (← dec n) (← dec n) (← dec n)
    | "!" => return .neg (← dec n)
    | "(" => return .group (← dec n)
    | "B" => return .background (← dec n)
    | "F" => return .declareFn (← word) (← dec n)
    | "R" => return .redirected (← redirects) (← dec n)
    | "W" => return .whileDo false (← dec n) (← dec n)
    | "U" => return .whileDo true (← dec n) (← dec n)
    | "X" => return .forIn (← word) none (← dec n)
    | "L" => return .forIn (← word) (some (← strings)) (← dec n)
    | "C" =>
      let w ← word
      return .caseOf w (← many (do return (← strings,← dec n)) (← nat))
    | _ => failure

def package (f : Frame) (c : Cmd) : List String :=
  let locals := f.vars.filter fun kv => !f.exports.contains kv.1
  [f.name,toString f.procId,toString f.status,f.flags,toString f.guarded] ++ listCode f.args ++ listCode (f.files.more.map (fun kv => toString kv.1)) ++
    (toString locals.length :: locals.flatMap (fun (k,v) => [k,v])) ++
    (toString f.functions.length :: f.functions.flatMap (fun (k,b) => k :: enc b)) ++
    enc c

private def payload (f : Frame) (fuel : Nat) : Reader (Frame × Cmd) := do
  let zero ← word
  let keepPid ← nat
  let status ← nat
  let flags ← word
  let guarded ← nat
  let args ← strings
  let extra ← strings
  let f := {f with files := {f.files with more := extra.filterMap (fun (s : String) => s.toNat?.map fun n => (n,n))}}
  let locals ← many (do return (← word,← word)) (← nat)
  let fns ← many (do return (← word,← dec fuel)) (← nat)
  let f := {f with name := zero, procId := if keepPid == 0 then f.procId else keepPid,
                   status, flags, guarded, args, vars := locals ++ f.vars, functions := fns}
  return (f,← dec fuel)

def unpackage (f : Frame) (args : List String) : Option (Frame × Cmd) := do
  let (p,[]) ← payload f (args.length+1) args | none
  return p

def start (cmd : Cmd) (f : Frame) (files : Files) : Sys (Option Fd) := do
  let spec : SpawnSpec := { program := bytes "/proc/self/exe", argv := (workerName :: package f cmd).map bytes
                            cwd := some (bytes f.dir),newProcessGroup := false
                            envOverride := some (f.environment.map fun (k,v) => (bytes k,bytes v))
                            fdMap := [(files.fin,0),(files.fout,1),(files.ferr,2)] ++ files.more.map (fun (target,src) => (src,target)) }
  let .ok fd ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc | return none
  return some fd

private def reap : Nat → Fd → Sys Nat
  | 0, _ => pure 99
  | n+1, fd => do
    match ← FreeSys.call (PolyOp.observe (.childReap fd false)).toSys hProc with
    | .ok (some {status := .exited c,..}) => return c
    | .ok (some {status := .signaled _,..}) => return 99
    | .err .EINTR | .ok none => reap n fd
    | _ => return 99

def wait (fd : Fd) : Sys Nat := do
  let code ← reap 64 fd
  release fd
  return code

end Repeat.Stage
