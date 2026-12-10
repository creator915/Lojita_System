import Sloth.Types
import Sloth.Frames
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Oracle.PosixFunctor
namespace Sloth.Driver
open Sloth.Types Sloth.Frames LojitaCtx.Posix LojitaCtx.Oracle

abbrev M (S A : Type) := PosixMachine CoreCaps S A
/-- The middle angle is the camera pitch, including its initial half turn. -/
abbrev Renderer := Mesh → Nat → Nat → Float → Float → Float → Except Panic (Array Pixel)
abbrev Painter := Nat → Nat → Vec → Except Panic String

private def hIo : .fdIoCap ∈ CoreCaps := .head _
private def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

/-- Save the constructed continuation, so advancing a write or read doesn't redo scene setup. -/
def next {S A T B : Type} (p : M S A) (f : A → M T B) : M (S ⊕ M T B) B :=
  ⟨.inl p.init, fun
    | .inl s => do
      match ← p.step s with
      | .inl t => return .inl (.inl t)
      | .inr a => return .inl (.inr (f a))
    | .inr q => do
      match ← q.step q.init with
      | .inl t => return .inl (.inr {q with init := t})
      | .inr b => return .inr b⟩

def iterate {X T A : Type} (x : X) (body : X → M T (X ⊕ A)) : M (M T (X ⊕ A)) A :=
  ⟨body x, fun p => do
    match ← p.step p.init with
    | .inl t => return .inl {p with init := t}
    | .inr (.inl y) => return .inl (body y)
    | .inr (.inr a) => return .inr a⟩

private def choose {S T A : Type} (p : M S A ⊕ M T A) : M (S ⊕ T) A :=
  match p with
  | .inl m => ⟨.inl m.init, fun
    | .inl s => (m.step s).bind fun k => .pure (Sum.map Sum.inl id k)
    | .inr _ => .pure (.inl (.inl m.init))⟩
  | .inr m => ⟨.inr m.init, fun
    | .inr t => (m.step t).bind fun k => .pure (Sum.map Sum.inr id k)
    | .inl _ => .pure (.inl (.inr m.init))⟩

def send (fd : Nat) (s : String) : M Nat Bool :=
  let bytes := s.toUTF8
  ⟨0, fun off => do
    if off >= bytes.size then return .inr true
    let chunk := if off == 0 && bytes.size ≤ 65536 then bytes
                 else bytes.extract off (min (off + 65536) bytes.size)
    let r : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream fd chunk none)).toSys hIo
    match r with
    | .ok n => if n > 0 && n ≤ chunk.size then return .inl (off+n) else return .inr false
    | .err .EINTR => return .inl off
    | _ => return .inr false⟩

def emit (o : Output) :=
  (send 1 o.out).andThen ((send 2 o.err).map (fun _ => o.code))

def models {S} (load : String → M S (Except Panic Mesh)) (names : List String) :=
  iterate (names, (#[] : Mesh)) fun (todo, acc) =>
    PosixMachine.doneOr (A := (List String × Mesh) ⊕ Except Panic Mesh) <|
      match todo with
      | [] => .inl (.inr (.ok acc))
      | f :: fs =>
        .inr <| (load f).map fun
          | .ok tris => .inl (fs,acc ++ tris)
          | .error p => .inr (.error p)

private def panicked (pid : Nat) (p : Panic) : Output :=
  if p.loc.isEmpty then { code := 134, err := p.msg ++ "\n" }
  else { code := 101, err := panicText pid p }

def frame (r : Renderer) (m : Mesh) (plain web : Bool) (w h : Nat) (ang : Vec) : Except Panic String := do
  let grid ← r m w h ang.x (ang.y.toFloat32 + (3.141592653589793 : Float32)).toFloat ang.z
  return format plain web grid

private def badWrite : Output := { code := 1, err := "Error: failed writing output\n" }

/-- Keep just a fixed-size formatted chunk live while draining a frame. -/
def writeFrame (plain web last : Bool) (grid : Array Pixel) :=
  iterate (0 : Nat) fun off =>
    let stop := min grid.size (off + 2048)
    let endOfFrame := stop == grid.size
    let head := if web && off == 0 then "`\n" else ""
    let data := Sloth.Frames.fragment plain web grid off stop
    let tail_ := if !endOfFrame then "" else
      (if plain then "\n" else "") ++ (if !web then "" else if last then "`];\n" else "`,\n")
    (send 1 (head ++ data ++ tail_)).map fun ok =>
      if ok && !endOfFrame then Sum.inl stop else Sum.inr ok

def images (r : Renderer) (m : Mesh) (o : Settings) (pid : Nat) :=
  let web := o.frames.isSome
  let frames := o.frames.getD 1
  let halfTurn : Float32 := 3.141592653589793
  let startAngle := o.angles.y.toFloat32 + halfTurn
  let turnStep := (halfTurn * 2) / (Float.ofInt frames).toFloat32
  let start := if web then "let frames = [\n" else ""
  next (send 1 start) fun ok =>
    PosixMachine.doneOr <| if !ok then .inl badWrite else .inr <|
      iterate ((0 : Nat), startAngle) fun (i, current) =>
        let after := current + turnStep
        let last := !web || (frames >= 0 && i+1 >= frames.toNat) || after > 9.42477
        let y := current.toFloat
        PosixMachine.doneOr (A := (Nat × Float32) ⊕ Output) <|
          match r m o.width o.height o.angles.x y o.angles.z with
          | .error p => .inl (.inr (panicked pid p))
          | .ok grid =>
            .inr <| (writeFrame o.plain web last grid).map fun written =>
              if !written then .inr badWrite else if last then .inr {} else .inl (i+1,after)

def arguments : FreeSys CoreCaps (List String × Nat) := do
  let r ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let sys ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv
  let args := match r with
    | .ok xs => xs.map (fun x => (String.fromUTF8? x.toByteArray).getD "")
    | _ => []
  return (args, match sys with | .ok s => s.pid | _ => 0)

def program {S T}
    (parse : List String → Except Output Options)
    (load : String → M S (Except Panic Mesh)) (r : Renderer) (terminal : Painter → Vec → M T Output) :=
  next ((next (PosixMachine.ofFree arguments) fun (args,pid) =>
    PosixMachine.doneOr <|
      match parse args with
      | .error o => .inl o
      | .ok opts => .inr <|
        next (models load ((opts.files.headD "").splitOn " ")) fun loaded =>
          PosixMachine.doneOr <|
            match loaded with
            | .error p => .inl (panicked pid p)
            | .ok m =>
              match configure opts with
              | .error o => .inl o
              | .ok settings =>
                if settings.image then .inr (choose (.inl (images r m settings pid)))
                else .inr (choose (.inr (terminal (frame r m settings.plain false) settings.angles))))) emit

end Sloth.Driver
