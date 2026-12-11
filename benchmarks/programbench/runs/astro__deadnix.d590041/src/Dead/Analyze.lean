import Dead.Types
import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic
namespace Dead.Analyze

open Dead.Types

private abbrev Names := Std.HashSet String

private def addNames (a b : Names) : Names :=
  if a.size < b.size then a.fold (init := b) (fun s n => s.insert n)
  else b.fold (init := a) (fun s n => s.insert n)

private abbrev Spans := Array (Nat × Nat)

private def byte (b : ByteArray) (i : Nat) : UInt8 := b.data[i]?.getD 0

private def findLF (b : ByteArray) (i e : Nat) : Nat := Id.run do
  for k in [i:e] do
    if byte b k == 10 then return k
  return e

private def blockEnd (b : ByteArray) (i e : Nat) : Nat := Id.run do
  for k in [i:e] do
    if k+1 < e && byte b k == 42 && byte b (k+1) == 47 then return k+2
  return e

private def directive := "deadnix: skip".toUTF8

private def matchesAt (b : ByteArray) (i : Nat) : Bool := Id.run do
  for j in [:directive.size] do
    if byte b (i+j) != byte directive j then return false
  return true

private def hasDirective (b : ByteArray) (i e : Nat) : Bool := Id.run do
  for k in [i:e] do
    if byte b k == 100 && k + directive.size ≤ e && matchesAt b k then return true
  return false

/-- Pragma recognition only scans the trivia gaps, never token payloads. A
    qualifying comment protects subsequent names through the following line. -/
private def scanGap (b : ByteArray) (i e : Nat) (acc : Spans) : Spans := Id.run do
  let mut out := acc
  let mut cursor := i
  for k in [i:e] do
    if k < cursor then continue
    let u := byte b k
    if u != 35 && !(u == 47 && k+1 < e && byte b (k+1) == 42) then continue
    let stop := if u == 35 then findLF b k e else blockEnd b (k+2) e
    if hasDirective b k stop then
      let first := findLF b stop b.size
      let second := findLF b (first+1) b.size
      out := out.push (stop,second)
    cursor := stop
  return out

private def skipSpans (src : String) (ts : Array Tok) : Spans := Id.run do
  if !src.contains "deadnix: skip" then return #[]
  let b := src.toUTF8
  let mut pos := 0
  let mut spans := #[]
  for t in ts do
    if pos < t.start then
      spans := scanGap b pos (min t.start b.size) spans
    pos := max pos t.stop
  return scanGap b pos b.size spans

private def inSpans (ss : Spans) (p : Nat) : Bool :=
  ss.any fun r => r.1 ≤ p && p < r.2

private inductive Binder where | localLet | argument | field | alias
  deriving Inhabited, BEq

private def Binder.label : Binder → String
  | .localLet => "let binding"
  | .argument => "lambda argument"
  | .field | .alias => "lambda pattern"

private structure Decl where
  tok : Tok
  binder : Binder
  deps : Names := {}
  countSelf : Bool := false
  deriving Inhabited

private def hiddenDecl (opts : Dead.Types.Options) (ss : Spans) (d : Decl) : Bool :=
  let underscored := d.tok.val.startsWith "_"
  (opts.noUnderscore && underscored) ||
  (d.binder == .argument && (opts.noArg || underscored)) ||
  (d.binder == .field && opts.noPattern) || inSpans ss d.tok.start

private def warnMarked (opts : Dead.Types.Options) (d : Decl) : Bool :=
  opts.warnUsed && d.tok.val.startsWith "_"

private abbrev DefIndex := Std.HashMap String (List Nat)

private def nameIndex (defs : Array Decl) : DefIndex := Id.run do
  let mut dict : DefIndex := {}
  for i in [:defs.size] do
    let n := (defs[i]?.getD default).tok.val
    dict := dict.insert n (i :: (dict[n]?.getD []))
  return dict

/-- Dependencies target *occurrences*, not just names: several attrpaths can
    share their first identifier. Ordinary definitions discount just their
    own recursive occurrence, not all other occurrences with the same name. -/
private def edgesOf (dict : DefIndex) (i : Nat) (d : Decl) : List Nat := Id.run do
  let mut edges := []
  for n in d.deps do
    for j in dict[n]?.getD [] do
      if i != j || d.countSelf then edges := j :: edges
  if d.binder == .field then
    for j in dict[d.tok.val]?.getD [] do
      if i != j then edges := j :: edges
  return edges

/-- Remove a zero-support occurrence once. Every decrement schedules a new
    occurrence only on the unique 1 -> 0 transition, hence at most n pops. -/
private def trim (edges : Array (List Nat)) (pinned : Array Bool) :
    Nat → List Nat → Array Nat → Array Nat
  | k+1, i :: rest, votes =>
    let (votes',rest') := (edges[i]?.getD []).foldl (init := (votes,rest)) fun (v,q) j =>
      let old := v[j]?.getD 0
      let v' := v.setIfInBounds j (old-1)
      if old == 1 && !(pinned[j]?.getD true) then (v',j::q) else (v',q)
    trim edges pinned k rest' votes'
  | _, _, votes => votes

private def localFindings (opts : Dead.Types.Options) (ss : Spans)
    (ds : List Decl) (roots : Names) : List Finding := Id.run do
  if ds.isEmpty then return []
  let defs := ds.toArray
  let dict := nameIndex defs
  let excludedFields : Names := if opts.noPattern then
    defs.foldl (fun ns d => if d.binder == .field then ns.insert d.tok.val else ns) {}
    else {}
  let isHidden := fun (d : Decl) =>
    hiddenDecl opts ss d || (d.binder == .alias && excludedFields.contains d.tok.val)
  let mut edges := #[]
  let mut pinned := #[]
  let mut votes : Array Nat := Array.replicate defs.size 0
  for i in [:defs.size] do
    let d := defs[i]?.getD default
    let hidden := isHidden d
    pinned := pinned.push (hidden || roots.contains d.tok.val)
    -- A reported used-underscore is, like an unused definition, removed
    -- from the set that can support other definitions.
    let refs := if !hidden && warnMarked opts d then [] else edgesOf dict i d
    for j in refs do votes := votes.modify j (· + 1)
    edges := edges.push refs
  let mut zeros := []
  for i in [:defs.size] do
    if votes[i]?.getD 0 == 0 && !(pinned[i]?.getD true) then zeros := i :: zeros
  let remaining := trim edges pinned defs.size zeros votes
  let mut out := []
  for i in [:defs.size] do
    let d := defs[i]?.getD default
    if isHidden d then continue
    let used := roots.contains d.tok.val || remaining[i]?.getD 0 != 0
    if !used || warnMarked opts d then
      let pref := if used then "Used " else "Unused "
      let msg := pref ++ d.binder.label ++ ": " ++ d.tok.val
      out := ({start := d.tok.start, stop := d.tok.stop, msg} : Finding) :: out
  return out

/-- Bottom-up syntax summary. 'uses' escapes when this node is an
    expression. As the direct child of a recursive scope, 'always' supplies
    local root uses and 'outside' supplies reads which bypass this scope (an
    inherit operand is not an ordinary recursive assignment). -/
private structure Summary where
  tag : Tag
  tok : Tok
  uses : Names := {}
  decls : List Decl := []
  always : Names := {}
  outside : Names := {}
  notes : List Finding := []
  deriving Inhabited

private def collect (sel : Summary → Names) (xs : List Summary) : Names :=
  xs.foldl (fun acc x => addNames acc (sel x)) {}

private def inheritSummary (s : Summary) (cs : List Summary) : Summary :=
  let (source, names) : Option Summary × List Summary := match cs with
    | h::tl => if h.tag == .fromExpr then (some h,tl) else (none,cs)
    | [] => (none,[])
  let fromUses := source.elim {} (·.uses)
  let nameUses := names.foldl (init := ({} : Names)) fun ns c =>
    if c.tag == .attr then ns.insert c.tok.val else addNames ns c.uses
  let defs := names.filterMap fun c =>
    if c.tag == .attr then some ({ tok := c.tok, binder := .localLet, deps := fromUses, countSelf := true } : Decl)
    else none
  { s with
    uses := addNames nameUses fromUses
    decls := defs
    always := if names.any (fun c => c.tag != .attr) then fromUses else {}
    outside := if source.isSome then fromUses else nameUses }

/-- Every nested scope has its own diagnostic fixed point. Free names
    propagated up to the parent are syntactic reads, *not* just those of
    definitions surviving the local fixed point. -/
private def scopeSummary (opts : Dead.Types.Options) (ss : Spans)
    (s : Summary) (cs : List Summary) : Summary :=
  let (ds, bodyUses) : List Summary × Names :=
    if s.tag == .recAttrs then (cs, ({} : Names))
    else match cs.reverse with
      | [] => ([], {})
      | body :: revDs => (revDs.reverse, body.uses)
  let defs := ds.flatMap (·.decls)
  let roots := addNames bodyUses (collect (·.always) ds)
  let allReads := if s.tag == .recAttrs then collect (·.uses) ds
    else defs.foldl (fun acc d => addNames acc d.deps) roots
  let free := defs.foldl (fun acc d => acc.erase d.tok.val) allReads
  let ownNotes := if s.tag == .recAttrs then [] else localFindings opts ss defs roots
  { s with
    uses := addNames free (collect (·.outside) ds)
    notes := ownNotes ++ s.notes }

private def assemble (opts : Dead.Types.Options) (ss : Spans)
    (tag : Tag) (tok : Tok) (cs : List Summary) : Summary :=
  let s : Summary := { tag, tok, notes := cs.flatMap (·.notes) }
  match tag with
  | .var => { s with uses := ({} : Names).insert tok.val }
  | .attr => s
  | .letIn | .lambda | .recAttrs => scopeSummary opts ss s cs
  | .bind =>
    let uses := collect (·.uses) cs
    match cs with
    | key :: _ => if key.tag == .attr then
        { s with uses, decls := [{ tok := key.tok, binder := .localLet, deps := uses }] }
      else { s with uses, always := uses }
    | [] => s
  | .inheritB => inheritSummary s cs
  | .arg | .field | .alias =>
    let uses := collect (·.uses) cs
    let binder := if tag == .arg then Binder.argument
                  else if tag == .field then Binder.field else Binder.alias
    { s with uses, decls := [{ tok, binder, deps := uses }] }
  | .group | .fromExpr | .attrs => { s with uses := collect (·.uses) cs }

mutual
  private def examine (opts : Dead.Types.Options) (ss : Spans) : Node → Summary
    | .mk tag tok _ cs => assemble opts ss tag tok (children opts ss cs)

  private def children (opts : Dead.Types.Options) (ss : Spans) : List Node → List Summary
    | [] => []
    | c :: cs => examine opts ss c :: children opts ss cs
end

/-- Findings in source-byte order. Parse diagnostics belong to the caller;
    an erroneous syntax tree is never used to suggest edits. -/
def find (opts : Dead.Types.Options) (src : String) (p : Parsed) : List Finding :=
  if !p.errors.isEmpty then [] else
  let notes := (examine opts (skipSpans src p.toks) p.tree).notes
  notes.mergeSort (fun a b => if a.start == b.start then a.stop ≤ b.stop else a.start ≤ b.start)

end Dead.Analyze

