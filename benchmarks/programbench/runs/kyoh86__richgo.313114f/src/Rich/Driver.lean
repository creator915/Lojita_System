import LojitaCtx.Posix.Types
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import Rich.Types
import Rich.Lines
import Rich.Context
import Rich.Summary
import Rich.Spans
import Rich.Stream
namespace Rich.Driver
open LojitaCtx.Posix Rich.Types Rich.Context

/-- On non-UTF8 input give each non-ASCII octet a reversible private-use
    representation during formatting. Never reinterpret a valid UTF-8 line. -/
private def unpackRaw (bs : Bytes) := String.ofList (bs.map fun n =>
  if n < 128 then Char.ofNat n.toNat else Char.ofNat (0xe000+n.toNat))
private def packRaw (s : String) : Bytes := s.toList.flatMap fun ch =>
  if ch.toNat ≥ 0xe080 && ch.toNat ≤ 0xe0ff then [UInt8.ofNat (ch.toNat-0xe000)]
  else b (String.singleton ch)

def editor (ctx : Invocation) (config : Config) (erase : String → String) :
    Rich.Stream.Edit Kind := fun fd prev bs =>
  if (if fd == 1 then ctx.colorOut else ctx.colorErr) then
    let edit := Rich.Lines.transform Rich.Summary.summary Rich.Spans.highlight erase config prev
    match String.fromUTF8? bs.toByteArray with
    | some line => let (next,msg) := edit line; (next,b msg)
    | none => let (next,msg) := edit (unpackRaw bs); (next,packRaw msg)
  else (prev,bs ++ [10])

abbrev MkErase := List String → Except String (String → String)
abbrev Parse := Config → String → Except String Config

def start (ctx : Invocation) (config : Config) (mkErase : MkErase) :
    PosixMachine CoreCaps (Rich.Stream.Phase Kind) UInt32 := Id.run do
  let cmd := ctx.args.head?.getD []
  let filterTest := cmd == b "test"
  let filterPipe := cmd == b "testfilter"
  let masks ← if (filterTest || filterPipe) && (ctx.colorOut || ctx.colorErr) then pure (mkErase config.removals) else pure (.ok id)
  match masks with
  | .ok erase =>
    let edit := editor ctx config erase
    if filterPipe then return Rich.Stream.runFilter .plain edit
    return Rich.Stream.runGo ctx.goTool ctx.args filterTest .plain edit
  | .error msg =>
    return ⟨.done 2,fun _ => do
      let _ ← FreeSys.call (PolyOp.mutate (.stream 2 ((msg ++ "\n").toUTF8) none)).toSys hIo
      return .inr 2⟩

/-- Save the selected next machine along with its private current state, so
    regex compilation/config parsing occur once instead of once per I/O round. -/
def nextMachine {S T A B : Type} (m : PosixMachine CoreCaps S A) (f : A → PosixMachine CoreCaps T B) :
    PosixMachine CoreCaps (S ⊕ ((T → FreeSys CoreCaps (T ⊕ B)) × T)) B :=
  ⟨.inl m.init, fun
    | .inl s => do
      match ← m.step s with
      | .inl s' => return .inl (.inl s')
      | .inr a =>
        let n := f a
        return .inl (.inr (n.step,n.init))
    | .inr (step,s) => do
      match ← step s with
      | .inl s' => return .inl (.inr (step,s'))
      | .inr a => return .inr a⟩

def appWith (parse : Parse) (mkErase : MkErase) :=
  nextMachine (PosixMachine.ofFree invocation) fun ctx =>
    nextMachine (loadConfig ctx.paths parse) fun c => start ctx c mkErase

end Rich.Driver
