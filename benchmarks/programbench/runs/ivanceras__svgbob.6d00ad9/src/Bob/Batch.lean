import Bob.Streams
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.FsLib
import LojitaCtx.Io.Buf
import LojitaCtx.Posix.ExtTypes
namespace Bob.Batch
open Bob.Streams LojitaCtx.Posix LojitaCtx.Io

def nameParts (name : String) : String × Option String :=
  match (name.splitOn ".").reverse with
  | ext :: (part :: more) =>
    let stem := String.intercalate "." (part :: more).reverse
    if stem.isEmpty then (name,none) else (stem,some ext)
  | _ => (name,none)

def splitParent (p : String) : String × String :=
  let parts := p.splitOn "/"
  let last := parts.getLastD ""
  let dir := (String.intercalate "/" parts.dropLast).dropEndWhile (· == '/')
  (if dir.isEmpty && p.startsWith "/" then "/" else dir.toString,last)

def joinPath (p n : String) : String :=
  if p.endsWith "/" || p.isEmpty then p ++ n else p ++ "/" ++ n

def kind (p : String) : FreeSys CoreCaps (Option FileKind) := do
  match ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes p) true))).toSys hFs with
  | .ok st => return some st.kind
  | _ => return none

def batchSpec (input outdir : String) : FreeSys CoreCaps (String × String × String) := do
  let normalized := input.splitOn "/" |>.reverse |>.dropWhile (fun s => s == "" || s == ".")
  let trimmed := String.intercalate "/" normalized.reverse
  let (p,n) := splitParent trimmed
  let isDir := (← kind input) == some .directory
  let dir := if isDir then input else p
  let ext := (nameParts n).2.getD "bob"
  return (dir,ext,if outdir == "" then dir else outdir)

-- Iterate an effectful machine while preserving each inner machine's private state.
def traverse {S A : Type} (xs : List A) (f : A → Machine S UInt32) :
    Machine (List A × Option S) UInt32 :=
  ⟨(xs,none), fun
  | ([],_) => pure (.inr 1)
  | (a :: rest,s) =>
    let m := f a
    (m.step (s.getD m.init)).bind fun
      | .inl t => pure (.inl (a :: rest,some t))
      | .inr code => if code == 101 then pure (.inr code) else pure (.inl (rest,none))⟩

def convertOne (draw : String → String) (dir dest : String) (name : String) :=
  let src := joinPath dir name
  let dst := joinPath dest ((nameParts name).1 ++ ".svg")
  (PosixMachine.ofFree (kind src)).bind fun k => pick <|
    if k != some .regular then .inl (pureM (0 : UInt32))
    else .inr <| (stdout 1 (src ++ " => " ++ dst ++ "\n")).andThen (convert (.ok ∘ draw) (some src) none (some dst) true)

def run (draw : String → String) (input outdir : String) :=
  (PosixMachine.ofFree (batchSpec input outdir)).bind fun (dir,ext,dest) =>
    (FsLib.readDir hIo hFs (bytes dir)).bind fun files => pick <| match files with
    | .ok es => .inr <| (PosixMachine.ofFree (kind dest)).bind fun k =>
      (FsLib.mkdirP hFs (bytes dest)).bind fun r => pick <| match r with
      | .ok _ =>
        let names := (es.map fun e => str e.name).filter fun n => ((nameParts n).2.getD "") == ext
        .inr (traverse names (convertOne draw dir dest))
      | .err e =>
        let err := if k.isSome && k != some .directory then Errno.EEXIST else e
        .inl (terminal {code := 1, out := message err ++ "\n"})
      | .wouldBlock _ => .inl (terminal {code := 1})
    | _ => .inl (terminal {code := 1,out := "[Error]: No such dir name is " ++ dir ++ " !\n"})

end Bob.Batch
