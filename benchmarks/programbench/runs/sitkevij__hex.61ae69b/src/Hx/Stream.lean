import Hx.Types
import Hx.Port
import Hx.Wave
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
namespace Hx.Stream
open Hx.Types Hx.Port LojitaCtx.Posix

-- The front end and renderers are pure. This layer owns file handles,
-- retry/short-write policy, and the carry from one input chunk to the next.
structure Formatters where
  parse : String → List String → Action × Option String
  row : Config → Bool → Nat → Bytes → String
  footer : Nat → String
  arrayStart : Config → Nat → String
  arrayBlock : Config → Nat → Nat → Bytes → String
  arrayEnd : Config → String

structure RowState where
  offset : Nat := 0
  count : Nat := 0
  reversed : Bytes := []

inductive Reader where
  | dump (row : RowState)
  | array (count : Nat) (revChunks : List ByteArray)

def Reader.seen : Reader → Nat
  | .dump row => row.offset + row.count
  | .array n _ => n

inductive Step where
  | start
  | reading (cfg : Config) (color : Bool) (src : Source) (r : Reader)
  | arrayOut (cfg : Config) (total offset : Nat) (chunks : List ByteArray)
  | waveOut (n places i : Nat)
  | writing (fd : Fd) (data : ByteArray) (pos : Nat) (next : Step)
  | finish (code : UInt32)

def emit (fd : Fd) (s : String) (next : Step) : Step :=
  if s.isEmpty then next else .writing fd s.toUTF8 0 next

def err (e : Errno) : Step := emit 2 (diagnostic e) (.finish 1)

def foldRows (row : Nat → Bytes → String) (cols : Nat) :
    List UInt8 → RowState → String → RowState × String
  | [], st, out => (st, out)
  | b :: bs, st, out =>
    let n := st.count + 1
    let rev := b :: st.reversed
    if n ≥ cols then
      foldRows row cols bs {offset := st.offset + n} (out ++ row st.offset rev.reverse)
    else foldRows row cols bs {st with count := n, reversed := rev} out

-- Advancing a row over a chunk accounts for precisely the bytes consumed.
theorem foldRows_count (row : Nat → Bytes → String) (cols : Nat) (bs : Bytes)
    (st : RowState) (out : String) :
    let st' := (foldRows row cols bs st out).1
    st'.offset + st'.count = st.offset + st.count + bs.length := by
  induction bs generalizing st out with
  | nil => simp [foldRows]
  | cons b bs ih =>
    simp only [foldRows, List.length_cons]
    split <;> rw [ih] <;> simp <;> omega

-- A read boundary does not change either the pending row or the emitted text.
theorem foldRows_append (row : Nat → Bytes → String) (cols : Nat) (xs ys : Bytes)
    (st : RowState) (out : String) :
    foldRows row cols (xs ++ ys) st out =
      let p := foldRows row cols xs st out
      foldRows row cols ys p.1 p.2 := by
  induction xs generalizing st out with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.cons_append, foldRows]
    split <;> apply ih

def consume (f : Formatters) (cfg : Config) (color : Bool) (src : Source)
    (r : Reader) (chunk : ByteArray) : Step :=
  match r with
  | .dump row =>
    let (next, out) := foldRows (f.row cfg color) cfg.cols chunk.data.toList row ""
    emit 1 out (.reading cfg color src (.dump next))
  | .array n rev =>
    .reading cfg color src (.array (n + chunk.size) (chunk :: rev))

def endStream (f : Formatters) (cfg : Config) (color : Bool) : Reader → Step
  | .dump row =>
    let last := f.row cfg color row.offset row.reversed.reverse
    emit 1 (last ++ f.footer (row.offset + row.count)) (.finish 0)
  | .array n rev => emit 1 (f.arrayStart cfg n) (.arrayOut cfg n 0 rev.reverse)

def inputError (src : Source) (e : Errno) : FreeSys CoreCaps (Step ⊕ UInt32) := do
  closeInput src
  return .inl (err e)

def readRound (f : Formatters) (cfg : Config) (color : Bool) (src : Source)
    (r : Reader) : FreeSys CoreCaps (Step ⊕ UInt32) := do
  let askSize := if cfg.len == 0 then 8192 else min 8192 (cfg.len - r.seen)
  if askSize == 0 then
    closeInput src
    return .inl (endStream f cfg color r)
  match ← readChunk src askSize with
  | .ok b =>
    if b.size > askSize then return ← inputError src .EIO
    if b.isEmpty then
      closeInput src
      return .inl (endStream f cfg color r)
    else return .inl (consume f cfg color src r b)
  | .err .EINTR => return .inl (.reading cfg color src r)
  | .err e => inputError src e
  | .wouldBlock _ => inputError src .EAGAIN

def dispatch (f : Formatters) (h : Host) : FreeSys CoreCaps Step := do
  match f.parse h.prog h.args with
  | (.exit code out msg, before) =>
    -- Opening the path precedes conversion of dump numeric parameters.
    if let some p := before then
      match ← openInput (some p) with
      | .ok src => closeInput src
      | .err e => return err e
      | .wouldBlock _ => return err .EAGAIN
    return emit 1 out (emit 2 msg (.finish code))
  | (.run cfg, _) =>
    match cfg.func with
    | some n =>
      if n != 0 && cfg.places > 65535 then
        let msg ← precisionError
        return emit 2 msg (.finish 101)
      return .waveOut n cfg.places 0
    | none =>
      match ← openInput cfg.input with
      | .ok src =>
        let r := if cfg.arrayFmt.isSome then Reader.array 0 [] else Reader.dump {}
        return .reading cfg (cfg.color.getD (h.colorTerminal && !h.noColor)) src r
      | .err e => return err e
      | .wouldBlock _ => return err .EAGAIN

private def cancel : Step → FreeSys CoreCaps Unit
  | .reading _ _ src _ => closeInput src
  | .writing _ _ _ next => cancel next
  | _ => pure ()

private def writeError (fd : Fd) (next : Step) (e : Errno) : FreeSys CoreCaps (Step ⊕ UInt32) := do
  cancel next
  if fd == 1 then return .inl (err e) else return .inr 1

def advance (f : Formatters) : Step → FreeSys CoreCaps (Step ⊕ UInt32)
  | .start => do
    let h ← launchInfo
    return .inl (← dispatch f h)
  | .reading cfg color src r => readRound f cfg color src r
  | .arrayOut cfg _ _ [] => pure (.inl (emit 1 (f.arrayEnd cfg) (.finish 0)))
  | .arrayOut cfg n off (c :: cs) =>
    pure (.inl (emit 1 (f.arrayBlock cfg n off c.data.toList) (.arrayOut cfg n (off + c.size) cs)))
  | .waveOut n places i =>
    if i ≥ n then pure (.inl (emit 1 "\n" (.finish 0)))
    else
      let count := min (n-i) (min 1024 (max 1 (16384 / (places + 3))))
      pure (.inl (emit 1 (Wave.block n i count places) (.waveOut n places (i + count))))
  | .writing fd buf pos next => do
    let stop := min buf.size (pos + 65536)
    let chunk := if pos == 0 && stop == buf.size then buf else buf.extract pos stop
    match ← writeChunk fd chunk with
    | .ok n =>
      if n == 0 || n > chunk.size then writeError fd next .EIO
      else if pos + n ≥ buf.size then return .inl next
      else return .inl (.writing fd buf (pos + n) next)
    | .err .EINTR => return .inl (.writing fd buf pos next)
    | .err e => writeError fd next e
    | .wouldBlock _ => writeError fd next .EAGAIN
  | .finish code => pure (.inr code)

def machine (f : Formatters) : PosixMachine CoreCaps Step UInt32 :=
  ⟨.start, advance f⟩

end Hx.Stream
