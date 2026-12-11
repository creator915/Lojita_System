import Ag.Types
import Ag.Runtime
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Ag.Stream
open Ag.Types Ag.Runtime LojitaCtx.Posix

private structure Batch where
  data : ByteArray
  pos : Nat
  ends : List Nat
  eof : Bool

private inductive Phase (S A : Type) where
  | read (tail : ByteArray) (n : Nat) (acc : A)
  | lines (batch : Batch) (n : Nat) (acc : A)
  | visit (next : Batch) (n : Nat) (resume : S → FreeSys CoreCaps (S ⊕ A)) (s : S)

-- Drain complete input lines without waiting for EOF; bytes after the last LF
-- in each chunk survive into the next read. A nonterminated suffix is emitted
-- once, and only once, at physical EOF.
def foldLines {A S : Type} (fd : Fd) (init : A) (emit : Nat → A → ByteArray → Machine S A) :
    Machine (Phase S A) A where
  init := .read ByteArray.empty 0 init
  step
    | .read tail n acc => do
      let r : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream fd 32768 none)).toSys hIo
      match r with
      | .ok d =>
        if d.size == 0 then
          if tail.size == 0 then return .inr acc
          else return .inl (.lines ⟨tail,0,[tail.size],true⟩ n acc)
        let ends := Id.run do
          let mut ends := []
          for i in [:d.size] do
            if d[i]! == 10 then ends := (tail.size+i+1) :: ends
          return ends.reverse
        let b := tail.append d
        if ends.isEmpty then return .inl (.read b n acc)
        else return .inl (.lines ⟨b,0,ends,false⟩ n acc)
      | .err .EINTR => return .inl (.read tail n acc)
      | .err .EAGAIN | .wouldBlock _ =>
        match ← FreeSys.call (PolyOp.await (.poll [{fd, events := 1}] none false)).toSys hIo with
        | .err .EINTR | .ok _ => return .inl (.read tail n acc)
        | _ => return .inr acc
      | _ => return .inr acc
    | .lines b n acc => match b.ends with
      | [] => if b.eof then pure (.inr acc)
              else pure (.inl (.read (b.data.extract b.pos b.data.size) n acc))
      | j::js =>
        let m := emit n acc (b.data.extract b.pos j)
        pure (.inl (.visit {b with pos := j, ends := js} (n+1) m.step m.init))
    | .visit b n step s => (step s).bind fun
      | .inl s' => pure (.inl (.visit b n step s'))
      | .inr acc => pure (.inl (.lines b n acc))

end Ag.Stream
