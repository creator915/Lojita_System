import Statix.Types
namespace Statix.BindLint
open Statix.Types

-- Scan the gap between two syntax nodes. In particular, spaces at the
-- end of a line comment belong to the comment, not the following trivia.
private inductive GapMode where
  | plain | line | block

private structure Gap where
  tokenEnd : Nat
  firstAtom : Option Nat := none
  hasComment : Bool := false

private def space (c : Char) : Bool :=
  let k := c.toNat
  (9 ≤ k && k ≤ 13) || k == 32 || k == 0x85 || k == 0xA0 || k == 0x1680 ||
    (0x2000 ≤ k && k ≤ 0x200A) || k == 0x2028 || k == 0x2029 ||
    k == 0x202F || k == 0x205F || k == 0x3000

private def scanAux (mode : GapMode) (i : Nat) (g : Gap) (cs : List Char) : Gap :=
  match mode, cs with
  | _, [] => g
  | .plain, '#' :: xs =>
    scanAux .line (i+1) {g with tokenEnd := i+1, hasComment := true} xs
  | .plain, '/' :: '*' :: xs =>
    scanAux .block (i+2) {g with tokenEnd := i+2, hasComment := true} xs
  | .plain, c :: xs =>
    let g' := if space c then g else {g with tokenEnd := i+1, firstAtom := some (g.firstAtom.getD i)}
    scanAux .plain (i+1) g' xs
  | .line, '\n' :: xs => scanAux .plain (i+1) g xs
  | .line, _ :: xs => scanAux .line (i+1) {g with tokenEnd := i+1} xs
  | .block, '*' :: '/' :: xs => scanAux .plain (i+2) {g with tokenEnd := i+2} xs
  | .block, _ :: xs => scanAux .block (i+1) {g with tokenEnd := i+1} xs

private def scan (s : String) (lo hi : Nat) : Gap :=
  scanAux .plain lo {tokenEnd := lo} (slice s ⟨lo,hi⟩).toList

-- W02 highlights the entire expression but offers no edit when removing
-- the keywords would also remove a comment owned by this let.
private def emptyLet (s : String) (n body : Node) : Report :=
  let gap := scan s (n.sp.lo + 3) body.sp.lo
  warn 2 "Useless let-in expression" "This let-in expression has no entries" n.sp
    (if gap.hasComment then none else some (body.txt s))

-- Only a direct let body matches. Trivia on the outside of the two
-- removed keywords is left alone (even when that leaves doubled spaces).
private def nestedLet (s : String) (n body : Node) (entries : List Node) : Report :=
  let start := (entries.getLast?.map (fun e => e.sp.hi)).getD (n.sp.lo+3)
  let gap := scan s start body.sp.lo
  let edits := (gap.firstAtom.map fun k => ([⟨⟨k,body.sp.lo+3⟩,""⟩] : List Edit)).getD []
  ⟨6, "These let-in expressions are collapsible",
   [⟨n.sp, "This `let in` expression contains a nested `let in` expression"⟩,
    ⟨body.sp, "This `let in` expression is nested"⟩], edits⟩

private def letReports (s : String) (n : Node) : List Report :=
  match n.kids.getLast? with
  | none => []
  | some body =>
    let entries := n.kids.dropLast
    (if entries.isEmpty && body.present then [emptyLet s n body] else []) ++
    (if body.tag == "let" then [nestedLet s n body entries] else [])

private def singleId? (path : Node) : Option String :=
  match path.kids with
  | [a] => if path.tag == "attrs" && a.tag == "id" then some a.val else none
  | _ => none

private def headId? (b : Node) : Option String :=
  let path := b.kid 0
  let a := path.kid 0
  if b.tag == "binding" && path.tag == "attrs" && a.tag == "id" then some a.val else none

private def manualInherit (s : String) (b : Node) : List Report :=
  match singleId? (b.kid 0) with
  | none => []
  | some name =>
    let rhs := b.kid 1
    let msg := "This assignment is better written with `inherit`"
    if rhs.tag == "id" && rhs.val == name then
      [warn 3 "Assignment instead of inherit" msg b.sp ("inherit " ++ name ++ ";")]
    else if rhs.tag == "select" && singleId? (rhs.kid 1) == some name then
      [warn 4 "Assignment instead of inherit from" msg b.sp
        ("inherit (" ++ (rhs.kid 0).txt s ++ ") " ++ name ++ ";")]
    else []

private def legacyLet (s : String) (n : Node) : List Report :=
  if !n.kids.any (fun e => headId? e == some "body") then []
  else
    -- The new set lists inherits, then all entries (including inherits).
    let entries := n.kids.filter (fun e => e.tag == "inherit") ++ n.kids
    let lines := entries.map fun e => "  " ++ e.txt s
    [warn 5 "Using undocumented `let` syntax" "Prefer `rec` over undocumented `let` syntax" n.sp
      ("(rec {\n" ++ String.intercalate "\n" lines ++ "\n}).body")]

private def patternReport (n : Node) : List Report :=
  if n.kids.any (fun f => f.tag == "formal") then []
  else if n.val.isEmpty then
    [warn 10 "Found empty pattern in function argument" "This pattern is empty, use `_` instead" n.sp "_"]
  else if n.kids.any (fun f => f.tag == "ellipsis") then
    [warn 11 "Found redundant pattern bind in function argument"
      ("This pattern bind is redundant, use `" ++ n.val ++ "` instead") n.sp n.val]
  else []

private def emptyInherit (s : String) (n parent : Node) : List Report :=
  if !n.kids.isEmpty then []
  else
    let prev := (parent.kids.takeWhile (fun e => e.sp.lo < n.sp.lo)).getLast?
    let start := (prev.map fun e => e.sp.hi).getD parent.sp.lo
    let lo := (scan s start n.sp.lo).tokenEnd
    [⟨14, "Found empty inherit statement", [⟨n.sp, "Remove this empty `inherit` statement"⟩],
      [⟨⟨lo,n.sp.hi⟩, ""⟩]⟩]

private def keyTail (s : String) (path : Node) : String :=
  String.intercalate "." (path.kids.tail.map fun a => a.txt s) ++ "=...;"

-- The first binding of a key determines whether the group is reportable.
-- Later plain assignments count even though their suggested key tail is empty.
private def repeatedKeys (s : String) (b parent : Node) : List Report :=
  if parent.tag != "set" || parent.val == "rec" || (b.kid 0).kids.length < 2 then []
  else
    match headId? b with
    | none => []
    | some key =>
      let same := fun (e : Node) => headId? e == some key
      if (parent.kids.find? same).map Node.sp != some b.sp then []
      else
        match (parent.kids.filter same).map (fun e => e.kid 0) with
        | a::p::q::rest =>
          let omitted := match rest.length with
            | 0 => ""
            | 1 => " (`1` occurrence omitted)"
            | k => " (`" ++ toString k ++ "` occurrences omitted)"
          let sample := String.intercalate " " ([a,p,q].map (keyTail s))
          [⟨20, "Avoid repeated keys in attribute sets",
            [⟨a.sp, "The key `" ++ key ++ "` is first assigned here ..."⟩,
             ⟨p.sp, "... repeated here ..."⟩,
             ⟨q.sp, "... and here" ++ omitted ++ ". Try `" ++ key ++ " = { " ++ sample ++ " }` instead."⟩],
            []⟩]
        | _ => []

/-- Lint this node only; the caller walks the tree in preorder. -/
def inspect (s : String) (n : Node) (anc : List Node) : List Report :=
  match n.tag with
  | "let"     => letReports s n
  | "legacy"  => legacyLet s n
  | "pattern" => if n.val.isEmpty && !(anc.head?.getD default |>.kid 1).present then [] else patternReport n
  | "inherit" => emptyInherit s n (anc.head?.getD default)
  | "binding" => manualInherit s n ++ repeatedKeys s n (anc.head?.getD default)
  | _ => []

end Statix.BindLint

