import Spin.Types
namespace Spin.Words
open Spin.Types

private def ident (c : Char) : Bool := c.isAlphanum || c == '_'
private def ws (c : Char) : Bool := c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)

private def keyAt (o : Options) : Matcher := fun s i => do
  guard ((i == 0 || ws (atC s (i-1))) && ident (atC s i))
  let j := span ident s i
  guard (atC s j == '=')
  return (j+1, [o.paint "key_value_pairs.key" "2" (sub s i j), o.paint "key_value_pairs.separator" "37" "="])

def keys (o : Options) (r : Run) : Run := pass (keyAt o) r

private def quoteSlice (o : Options) (q : Char) (line : String) : Run :=
  let s := line.toList.toArray
  let n := s.foldl (fun n c => if c == q then n+1 else n) 0
  if n == 0 || n % 2 != 0 then [.plain line]
  else scanAux (fun cs i => do
    guard (atC cs i == q)
    let j := span (· != q) cs (i+1)
    guard (j < cs.size)
    let v := sub cs i (j+1)
    let code := (o.styles.lookup "quotes.style").getD "33"
    return (j+1, [if code == "" then .plain (v ++ "\x1b[0m") else .atom code v])) s s.size 0 0 []

def quotes (o : Options) (r : Run) : Run :=
  let q := (((o.styles.lookup "quotes.quotes_token").getD "\"").toList.head?).getD '"'
  plainMap (quoteSlice o q) r

private def builtinCodes : List (String × String) :=
  [("2","TRACE"),("32","DEBUG"),("32","SUCCESS"),("37","INFO"),("33","WARN"),("31","ERROR"),
   ("3;31","true"),("3;31","false"),("3;31","null"),("42;30","GET"),("43;30","POST"),
   ("45;30","PATCH"),("45;30","PUT"),("41;30","DELETE")]

private def padded (code : String) :=
  (code.splitOn ";").any fun n =>
    let v := n.toNat?.getD 0
    (40 ≤ v && v ≤ 49) || (100 ≤ v && v ≤ 107)

private def builtinAt : Matcher := fun s i => do
  guard (ident (atC s i) && (i == 0 || !ident (atC s (i-1))))
  let j := span ident s i
  guard (j-i ≤ 7)
  let tok := sub s i j
  let (code,_) ← builtinCodes.find? (fun (_,w) => tok == w)
  return (j,[.atom code (if padded code then " " ++ tok ++ " " else tok)])

private def cliCodes : List (String × String) :=
  [("red","31"),("green","32"),("yellow","33"),("blue","34"),("magenta","35"),("cyan","36")]

private structure Group where
  code : String
  words : List (Array Char)
  rank : Nat

private def colorIndex (v base : Nat) :=
  if v == base + 9 then 1
  else if base ≤ v && v < base+8 then 2+v-base
  else if base+60 ≤ v && v < base+68 then 10+v-base-60
  else 0

private def rank (code : String) : Nat :=
  let ns := (code.splitOn ";").filterMap String.toNat?
  let fg := ns.foldl (fun n v => max n (colorIndex v 30)) 0
  let bg := ns.foldl (fun n v => max n (colorIndex v 40)) 0
  let style := ([1,2,3,4,5,7,8,9] : List Nat).foldl (fun n v => 2*n + if ns.contains v then 1 else 0) 0
  fg*65536 + bg*256 + style

private def insert (code w : String) : List Group → List Group
  | [] => [⟨code,[w.toList.toArray],rank code⟩]
  | g :: gs =>
    if g.code == code then {g with words := w.toList.toArray :: g.words} :: gs
    else g :: insert code w gs

private def groups (o : Options) : List Group :=
  let pairs := o.highlights.filterMap fun (k,w) => do
    let code ← if k.startsWith "ansi:" then some (k.drop 5).toString else cliCodes.lookup k
    return (code,w)
  let pairs := (if o.noBuiltin then [] else builtinCodes) ++ pairs
  (pairs.foldl (fun acc (c,w) => insert c w acc) []).mergeSort (fun a b => a.rank ≤ b.rank)

private def sameAt (s w : Chars) (i : Nat) : Bool := Id.run do
  for k in [:w.size] do
    if atC s (i+k) != atC w k then return false
  return true

-- Search by ending position. Within one style group the first match to
-- finish consumes input even if the surrounding-word check rejects it.
private def colorGroup (g : Group) (line : String) : Run := Id.run do
  let s := line.toList.toArray
  if s.isEmpty || g.code.isEmpty then return [.plain line]
  let mut searchFrom := 0
  let mut plainFrom := 0
  let mut acc := []
  let empty := g.words.any (·.isEmpty)
  let pad := padded g.code
  for j in [:s.size+1] do
    let mut found := empty
    let mut longest := 0
    if !empty then
      for w in g.words do
        if w.size ≤ j-searchFrom && longest < w.size && sameAt s w (j-w.size) then
          found := true
          longest := w.size
    if found then
      searchFrom := j
      let i := j - longest
      if (i == 0 || !ident (atC s (i-1))) && !ident (atC s j) then
        if plainFrom < i then acc := .plain (sub s plainFrom i) :: acc
        let txt := sub s i j
        acc := .atom g.code (if pad then " " ++ txt ++ " " else txt) :: acc
        plainFrom := j
  if plainFrom < s.size then acc := .plain (sub s plainFrom s.size) :: acc
  return acc.reverse

def keywords (o : Options) (r : Run) : Run :=
  if o.highlights.isEmpty then (if o.noBuiltin then r else pass builtinAt r)
  else (groups o).foldl (fun rr g => plainMap (colorGroup g) rr) r

end Spin.Words
