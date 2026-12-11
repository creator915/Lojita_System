import Dupl.Types
import Dupl.TieSort
import Std.Data.HashSet.Basic
namespace Dupl.Render

open Dupl.Types

private def htmlHeader : String :=
  "<!DOCTYPE html>\n<meta charset=\"utf-8\"/>\n<title>Duplicates</title>\n<style>\n\tpre {\n\t\tbackground-color: #FFD;\n\t\tborder: 1px solid #E2E2E2;\n\t\tpadding: 1ex;\n\t}\n</style>\n"

private structure Indexed where
  src : Source
  starts : Array Nat

private def lineStarts (data : ByteArray) : Array Nat := Id.run do
  let mut res := #[0]
  for i in [0:data.size] do
    if data[i]! == 10 then res := res.push (i + 1)
  return res

-- Upper bound in the table of byte offsets, hence a one-based line number.
private def lineAt (starts : Array Nat) (p : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, l, _ => l
    | k + 1, l, r =>
      if l >= r then l
      else
        let m := (l + r) / 2
        if starts[m]! <= p then go k (m + 1) r else go k l m
  go starts.size 0 starts.size

private structure Occ where
  src : Source
  lo : Nat
  hi : Nat
  first : Nat
  last : Nat
  bol : Nat
  deriving Inhabited

private def members (files : Array Indexed) (g : List Frag) : List Occ := Id.run do
  let mut seen : Std.HashSet (String × Nat × Nat) := {}
  let mut rev : List Occ := []
  for f in g do
    if let some ix := files[f.file]? then
      let lo := min f.lo ix.src.data.size
      let hi := min f.hi ix.src.data.size
      let key := (ix.src.path, lo, hi)
      if !seen.contains key then
        seen := seen.insert key
        let line := if lo > hi then 0 else lineAt ix.starts lo
        rev := ⟨ix.src, lo, hi, line, lineAt ix.starts hi,
            ix.starts[line - 1]!⟩ :: rev
  -- The displayed start line, not the column, is the secondary sort key.
  return Dupl.TieSort.sort (fun x y =>
    x.src.path < y.src.path || (x.src.path == y.src.path && x.first < y.first)) rev.reverse

-- Go offsets can occasionally bisect a multibyte character (e.g. raw literals
-- containing CR). Retain surrounding text if the String interface has to
-- substitute for invalid UTF-8 bytes at such a boundary.
private def decode (b : ByteArray) : String := Id.run do
  if let some s := String.fromUTF8? b then return s
  let mut s := ""
  let mut pos := 0
  for i in [0:b.size] do
    if i == pos then
      let v := b[i]!.toNat
      if v < 128 then
        s := s.push (Char.ofNat v)
        pos := i + 1
      else
        let n := if v < 192 then 1 else if v < 224 then 2 else if v < 240 then 3 else 4
        if let some ch := String.fromUTF8? (b.extract i (i + n)) then
          s := s ++ ch
          pos := i + n
        else
          s := s.push '�'
          pos := i + 1
  return s

-- Count tab indentation of lines whose first non-tab byte is non-whitespace.
-- Space-indented and blank lines do not participate in choosing this count.
private def minIndent (b : ByteArray) : Nat := Id.run do
  let mut lowest : Option Nat := none
  let mut tabs := 0
  let mut atStart := true
  for i in [0:b.size] do
    let c := b[i]!
    if c == 10 then
      tabs := 0
      atStart := true
    else if atStart then
      if c == 9 then
        tabs := tabs + 1
      else
        atStart := false
        if !(c == 32 || c == 13 || c == 12) then
          if tabs == 0 then return 0
          lowest := some (min tabs (lowest.getD tabs))
  return lowest.getD 0

-- Work on bytes after slicing. An AST endpoint inside a raw literal can land
-- in the middle of a multi-byte character after the Go scanner removes CR.
private def appendExcerpt (dst : ByteArray) (c : Occ) : ByteArray := Id.run do
  let pad := (decode (c.src.data.extract c.bol c.lo)).map fun ch =>
    if ch == '\t' then '\t' else ' '
  let raw := pad.toUTF8 ++ c.src.data.extract c.lo c.hi
  let n := minIndent raw
  let mut out := dst
  let mut skip := n
  for i in [n:raw.size] do
    if i < skip then continue
    let b := raw[i]!
    if b == 10 && n != 0 && i+1+n <= raw.size then
      let mut allTabs := true
      for j in [i+1:i+1+n] do
        if raw[j]! != 9 then allTabs := false; break
      if allTabs then skip := i+1+n
    match b.toNat with
    | 38 => out := out ++ "&amp;".toUTF8
    | 60 => out := out ++ "&lt;".toUTF8
    | 62 => out := out ++ "&gt;".toUTF8
    | 34 => out := out ++ "&#34;".toUTF8
    | 39 => out := out ++ "&#39;".toUTF8
    | _ => out := out.push b
  return out

private def loc (o : Occ) (sep : String) : String :=
  o.src.path ++ ":" ++ toString o.first ++ sep ++ toString o.last

private def plainGroup (os : List Occ) : String :=
  os.foldl (fun s o => s ++ "  " ++ loc o "," ++ "\n")
    ("found " ++ toString os.length ++ " clones:\n")

private def plumbingGroup : List Occ → String
  | [] => ""
  | x :: xs => Id.run do
    let mut prev := loc x "-"
    let first := prev
    let mut out := ""
    for o in xs do
      let curr := loc o "-"
      out := out ++ prev ++ ": duplicate of " ++ curr ++ "\n"
      prev := curr
    return out ++ prev ++ ": duplicate of " ++ first ++ "\n"

-- Group order is structural; member order compares path and physical line.
def format (files : Array (Source × Node)) (groups : Groups) (html plumbing : Bool) : Output := Id.run do
  let indexed := if groups.isEmpty then #[] else files.map fun (s, _) => Indexed.mk s (lineStarts s.data)
  let mut out := if html then htmlHeader.toUTF8 else ByteArray.empty
  let mut count := 0
  for g in groups do
    let os := members indexed g
    if os.length < 2 then continue
    count := count + 1
    if html then
      out := out ++ ("<h1>#" ++ toString count ++ " found " ++ toString os.length ++ " clones</h1>\n").toUTF8
      for o in os do
        if o.hi < o.lo then
          return ⟨out, "panic: runtime error: slice bounds out of range [" ++ toString o.lo ++ ":" ++ toString o.hi ++ "]\n", 2⟩
        out := out ++ ("<h2>" ++ o.src.path ++ ":" ++ toString o.first ++ "</h2>\n<pre>").toUTF8
        out := appendExcerpt out o ++ "</pre>\n".toUTF8
    else if plumbing then out := out ++ (plumbingGroup os).toUTF8
    else out := out ++ (plainGroup os).toUTF8
  if !plumbing && !html then
    out := out ++ ("\nFound total " ++ toString count ++ " clone groups.\n").toUTF8
  return { stdout := out }

end Dupl.Render
