import Md.Types
import Md.SelectorModel
import Md.SelectorParse
namespace Md.Selector
open Md.Types Md.SelectorModel

/-- Validates one flag occurrence before combining repeated selector flags.
    The diagnostic starts with "invalid css selector: ", without CLI framing. -/
def validate (s : String) : Except String Unit := (Md.SelectorParse.parse s).map (fun _ => ())

/- First projection: children still attached to this parent.
    Second projection: independently selected subtrees, in original document order. -/
mutual
  def includeNode (p : Pred) (n : Node) (l r : List Node) (above : List Frame) :
      Option Node × List Node :=
    let f : Frame := ⟨n,l,r,none⟩
    let (n',picked) := match n with
      | .txt _ => (n,[])
      | .el t a ns =>
        let (remaining,found) := includeList p ns [] (f :: above)
        (.el t a remaining, found)
    if p ⟨f,above,true⟩ then (none,n' :: picked) else (some n',picked)
  termination_by sizeOf n
  def includeList (p : Pred) (ns l : List Node) (above : List Frame) : List Node × List Node :=
    match ns with
    | [] => ([],[])
    | n :: r =>
      let (v,here) := includeNode p n l r above
      let (tail,rest) := includeList p r (n::l) above
      (match v with | none => tail | some x => x :: tail, here ++ rest)
  termination_by sizeOf ns
end

/- Evaluate exclusions top-down, processing later siblings first. Nodes already
    removed on the right no longer affect :last-child / :nth-last-* etc. -/
mutual
  def excludeNode (p : Pred) (doc : Bool) (n : Node) (l r : List Node) (above : List Frame) :
      Option Node :=
    let f : Frame := ⟨n,l,r,none⟩
    if p ⟨f,above,doc⟩ then none else
      match n with
      | .txt _ => some n
      | .el t a ns => some (.el t a (excludeList p doc ns [] (f :: above)))
  termination_by sizeOf n
  def excludeList (p : Pred) (doc : Bool) (ns l : List Node) (above : List Frame) : List Node :=
    match ns with
    | [] => []
    | n :: r =>
      let tail := excludeList p doc r (n :: l) above
      match excludeNode p doc n l tail above with
      | none => tail
      | some v => v::tail
  termination_by sizeOf ns
end

/-- The input is the document's children (including the html/head/body wrappers).
    A nonempty include selector detaches all selected nodes into a fresh fragment. -/
def apply (opt : Options) (ns : List Node) : Except String (List Node) := do
  let ns ← if opt.includeSel.isEmpty then pure ns else do
    let p ← Md.SelectorParse.parse opt.includeSel
    pure (includeList p ns [] [docFrame ns]).2
  if opt.excludeSel.isEmpty then return ns
  let p ← Md.SelectorParse.parse opt.excludeSel
  return excludeList p opt.includeSel.isEmpty ns [] [docFrame ns]

end Md.Selector
