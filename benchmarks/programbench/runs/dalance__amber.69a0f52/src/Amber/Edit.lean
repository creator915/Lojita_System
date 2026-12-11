import Amber.Types
import Amber.Platform
import Amber.Term
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Io.FsLib
namespace Amber.Edit
open Amber.Types Amber.Platform LojitaCtx.Posix LojitaCtx.Io

abbrev Matcher := Bytes → List Hit
abbrev Presenter := String → Bytes → Hit → Bool → Bytes

def render (original : Bytes) (chosen : List Hit) : Bytes := assemble chosen original 0 []
where
  assemble : List Hit → Bytes → Nat → List Bytes → Bytes
    | [], rest, _, parts => (rest :: parts).reverse.flatten
    | h::hs, rest, pos, parts =>
      let n := h.lo - pos
      assemble hs (rest.drop (h.hi - pos)) h.hi (h.replacement :: rest.take n :: parts)

theorem render_none (original : Bytes) : render original [] = original := by
  simp [render, render.assemble]

structure Batch where
  todo : List String
  allYes : Bool
  first : Bool := true
  issuesRev : List (Bool × String) := []
  measurements : List (Nat × Nat) := []

structure Review where
  path : String
  doc : Document
  left : List Hit
  yesRev : List Hit := []

inductive Outcome where
  | done (issues : List (Bool × String)) (measurements : List (Nat × Nat))
  | quit
  | failed
  deriving Inhabited

inductive Stage where
  | next (batch : Batch)
  | preview (batch : Batch) (review : Review) (retry : Bool)
  | save (batch : Batch) (path : String) (dest : Bytes) (doc : Document)
      (newBytes : Bytes) (state : FsLib.AtomicState)

def prompt : String := "Replace keyword? [Y]es/[n]o/[a]ll/[q]uit: "

private def queueWrite (batch : Batch) (path : String) (doc : Document) (chosen : List Hit) :
    F (Stage ⊕ Outcome) := do
  let dest ← resolveDest 40 (b path)
  let data := render doc.data chosen
  let writer := FsLib.writeFileAtomic hIo hFs dest data 0o600
  return .inl (.save batch path dest doc data writer.init)

private def advance (batch : Batch) (rv : Review) (remaining accepted : List Hit) :
    F (Stage ⊕ Outcome) := do
  if remaining.isEmpty then
    if accepted.isEmpty then return .inl (.next batch)
    queueWrite batch rv.path rv.doc accepted.reverse
  else
    return .inl (.preview batch {rv with left := remaining, yesRev := accepted} false)

private def problem (batch : Batch) (path msg : String) : Stage :=
  .next {batch with issuesRev := (true, "Error: " ++ msg ++ " @ " ++ path ++ "\n") :: batch.issuesRev}

def run (o : Opts) (t : Amber.Term.Info) (paths : List String) (matcher : Matcher) (showOne : Presenter) :
    Machine Stage Outcome :=
  ⟨.next {todo := paths, allYes := !o.interactive}, fun
    | .next batch => do
      match batch.todo with
      | [] => return .inr (.done batch.issuesRev.reverse batch.measurements.reverse)
      | path :: more =>
        let batch' := {batch with todo := more}
        let start ← if o.statistics then clockNs else pure 0
        match ← readDoc (b path) with
        | .ok doc =>
          let hits := matcher doc.data
          let batch' ← if o.statistics then do
            let last ← clockNs
            pure {batch' with measurements := (start, last) :: batch'.measurements}
            else pure batch'
          if hits.isEmpty then return .inl (.next batch')
          if batch.allYes then queueWrite batch' path doc hits
          else return .inl (.preview batch' {path := path, doc := doc, left := hits} false)
        | .err e => return .inl (problem batch' path (errnoText e))
        | .wouldBlock _ => return .inl (.next batch')
    | .preview batch rv retry => do
      if let h :: remaining := rv.left then
        if o.color && t.colors == 0 then return .inr .failed
        if retry then say 1 prompt else output 1 (showOne rv.path rv.doc.data h batch.first)
        let c ← readKey
        let some ch := c | return .inr .quit
        let echoText := if ch == 10 then "\n" else String.singleton (Char.ofNat ch.toNat) ++ "\n"
        say 1 echoText
        let nextBatch := {batch with first := false}
        if ch == 65 || ch == 97 then
          queueWrite {nextBatch with allYes := true} rv.path rv.doc (rv.yesRev.reverse ++ rv.left)
        else if ch == 89 || ch == 121 || ch == 10 || ch == 13 || ch == 32 then
          advance nextBatch rv remaining (h :: rv.yesRev)
        else if ch == 78 || ch == 110 then
          advance nextBatch rv remaining rv.yesRev
        else if ch == 81 || ch == 113 then return .inr .quit
        else return .inl (.preview nextBatch rv true)
      else return .inl (.next batch)
    | .save batch path dest doc data st => do
      let writer := FsLib.writeFileAtomic hIo hFs dest data 0o600
      match ← writer.step st with
      | .inl next => return .inl (.save batch path dest doc data next)
      | .inr (.ok ()) =>
        setMeta dest doc.attr o.preserveTime
        return .inl (.next batch)
      | .inr (.err e) => return .inl (problem batch path (errnoText e))
      | .inr (.wouldBlock _) => return .inl (.next batch)⟩

end Amber.Edit
