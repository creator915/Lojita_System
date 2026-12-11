import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
namespace Mill.Runtime
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def b (s : String) : Bytes := s.toUTF8.data.toList
def txt (bs : Bytes) : String :=
  match String.fromUTF8? bs.toByteArray with
  | some s => s
  | none => String.ofList (bs.map (fun v => Char.ofNat v.toNat))
def settings : FreeSys CoreCaps (List String × List (String × String)) := do
  let .ok args ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv | return ([],[])
  let .ok env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv | return (args.map txt,[])
  return (args.map txt,env.map fun (k,v) => (txt k,txt v))
def pureM {α : Type} (x : α) : PosixMachine CoreCaps Unit α := PosixMachine.ofFree (.pure x)
def chooseM {S T A : Type} (m : PosixMachine CoreCaps S A ⊕ PosixMachine CoreCaps T A) :
    PosixMachine CoreCaps (S ⊕ T) A :=
  match m with
  | .inl l => ⟨.inl l.init,fun
      | .inl s => (Sum.map Sum.inl id) <$> (l.step s)
      | .inr _ => .pure (.inl (.inl l.init))⟩
  | .inr r => ⟨.inr r.init,fun
      | .inr t => (Sum.map Sum.inr id) <$> (r.step t)
      | .inl _ => .pure (.inl (.inr r.init))⟩

def eachM {S A B : Type} (xs : List A) (f : A → PosixMachine CoreCaps S B) :
    PosixMachine CoreCaps (List A × Option S × List B) (List B) :=
  ⟨(xs,none,[]),fun
    | ([],_,ys) => .pure (.inr ys.reverse)
    | (x::rest,state,ys) =>
      let m := f x
      (m.step (state.getD m.init)).bind fun
        | .inl t => .pure (.inl (x::rest,some t,ys))
        | .inr y => .pure (.inl (rest,none,y::ys))⟩
def toText : Ret Bytes → Option String
  | .ok s => some (txt s)
  | _ => none
def readFiles (paths : List String) (binary : Bool := false) (compressed : List String := []) := eachM paths fun file =>
  (chooseM (if file == "" then .inl ((readAll hIo {fd := 0}).map Prod.fst)
    else .inr (FsLib.readFileAll hIo hFs (b file)))).map (fun x => (file,if binary || compressed.contains file then
      match x with
      | .ok bs => some (String.ofList (bs.map (fun u => Char.ofNat u.toNat)))
      | _ => none
    else toText x))
def writeFiles (files : List (String × String)) := eachM files fun (f,s) =>
  (FsLib.writeFileAtomic hIo hFs (b f) (b s)).map fun
    | .ok _ => ""
    | _ => "mlr: open " ++ f ++ ": no such file or directory\n"
def finish (files : List (String × String)) (out err : String) (code : Nat) (binary : Bool := false) :=
  (writeFiles files).bind fun errors =>
    let err2 := String.join errors
    (writeAll hIo {fd := 1, remaining := if binary then out.toList.map (fun x => x.toNat.toUInt8) else b out}).andThen <|
      (writeAll hIo {fd := 2, remaining := b (err ++ err2)}).map fun _ =>
        (if err2.isEmpty then code else 1).toUInt32

end Mill.Runtime
