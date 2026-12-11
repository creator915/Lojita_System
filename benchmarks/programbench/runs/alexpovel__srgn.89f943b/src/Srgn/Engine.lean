import Srgn.Types
namespace Srgn.Engine
open Srgn.Types

abbrev Piece := Bool × String × String

structure Pipeline where
  scan : String → List Hit
  region : LangScope → String → Except String (List Span)
  action : Hit → String → Except String String
  render : String → Bool → List Piece → String

def searchMode (cfg : Config) : Bool :=
  cfg.has "dry-run" || (!cfg.langs.isEmpty && !cfg.active)

def merge (xs : List Span) (limit : Nat) : List Span := Id.run do
  let mut acc : List Span := []
  for x in xs.mergeSort (fun a b => a.start ≤ b.start) do
    let hi := min x.stop limit
    if x.start < hi then
      match acc with
      | a :: t =>
        if x.start ≤ a.stop then acc := { a with stop := max hi a.stop } :: t
        else acc := ⟨x.start,hi⟩ :: acc
      | [] => acc := [⟨x.start,hi⟩]
  return acc.reverse

def regions (p : Pipeline) (cfg : Config) (s : String) (cs : Array Char) :
    Except String (List Span) := do
  let whole := [Span.mk 0 cs.size]
  if cfg.langs.isEmpty then return whole
  if cfg.has "join-language-scopes" then
    let xs ← cfg.langs.mapM fun q => p.region q s
    return merge xs.flatten cs.size
  cfg.langs.foldlM (init := whole) fun rs q => do
    let chunks ← rs.mapM fun r => do
      let sub := if r.start == 0 && r.stop == cs.size then s else substr cs r.start r.stop
      let ys ← p.region q sub
      return (merge ys (r.stop - r.start)).map fun y => (⟨r.start+y.start,r.start+y.stop⟩ : Span)
    return chunks.flatten

def hitsIn (p : Pipeline) (s : String) (cs : Array Char) (rs : List Span) : List Hit :=
  rs.flatMap fun r =>
    let t := if r.start == 0 && r.stop == cs.size then s else substr cs r.start r.stop
    (p.scan t).filterMap fun h =>
      if h.start < h.stop && h.stop ≤ r.stop - r.start then
        some { h with start := r.start+h.start, stop := r.start+h.stop }
      else none

private def splitCrlf (cs : Array Char) : List Hit → Bool
  | [] => false
  | h :: hs =>
    (cs[h.stop - 1]? == some '\r' && cs[h.stop]? == some '\n' &&
      hs.head?.all (fun n => h.stop != n.start)) || splitCrlf cs hs

private def withoutCR (cs : Array Char) (h : Hit) : List Hit := Id.run do
  let mut acc := []
  let mut lo := h.start
  for i in [h.start:h.stop] do
    if cs[i]? == some '\r' then
      if lo < i then acc := ({start:=lo, stop:=i} : Hit) :: acc
      lo := i + 1
  if lo < h.stop then acc := ({start:=lo, stop:=h.stop} : Hit) :: acc
  return acc.reverse

def pieces (p : Pipeline) (cfg : Config) (cs : Array Char) (hs : List Hit) :
    Except String (List Piece) := do
  let mut acc : List Piece := []
  let mut pos := 0
  let mut prev := false
  for h in hs do
    if h.start ≥ pos then
      if pos < h.start then
        let gap := substr cs pos h.start
        acc := (false, gap, gap) :: acc
      if !(cfg.has "squeeze" && prev && h.start == pos) then
        let before := substr cs h.start h.stop
        let after ← p.action h before
        acc := (true, before, after) :: acc
      pos := h.stop
      prev := true
  if pos < cs.size then
    let gap := substr cs pos cs.size
    acc := (false, gap, gap) :: acc
  return acc.reverse

inductive Applied where
  | veto
  | noInput
  | value (matched : Bool) (text : String)
  deriving Inhabited, Repr

def applyTo (p : Pipeline) (cfg : Config) (file : String) (tty : Bool) (input : String) :
    Except String Applied := do
  let cs := input.toList.toArray
  let rs ← regions p cfg input cs
  let raw := hitsIn p input cs rs
  let hs := if splitCrlf cs raw then raw.flatMap (withoutCR cs) else raw
  if hs.isEmpty && (cfg.has "fail-none" || searchMode cfg) then return .noInput
  if !hs.isEmpty && cfg.has "fail-any" then return .veto
  let ps ← pieces p cfg cs hs
  return .value (!hs.isEmpty) (p.render file tty ps)

end Srgn.Engine
