import Dupl.Types
import Dupl.Posix
namespace Dupl.Directives
open Dupl.Types

-- The scanner's line directives affect diagnostics, but never the byte spans
-- or physical line numbers in a dupl clone report.
private structure Point where
  file : String
  line : Nat
  col : Nat

private structure Remap where
  atLine : Nat
  atCol : Nat
  toPos : Point

private def spelling (p : Point) : String :=
  (if p.file.isEmpty then "" else p.file ++ ":") ++ toString p.line ++
    (if p.col == 0 then "" else ":" ++ toString p.col)

private def shift (p : Point) (m : Remap) : Point :=
  {file := m.toPos.file, line := m.toPos.line + p.line - m.atLine,
   col := if m.toPos.col == 0 then 0 else if p.line == m.atLine then
     m.toPos.col + p.col - m.atCol else p.col}

private def readPoint (s : Source) (err : String) : Option (Point × String) := do
  if !err.startsWith (s.path ++ ":") then none else
    let xs := ((err.drop (s.path.length + 1)).toString).splitOn ":"
    let a::b::rest := xs | none
    let line ← a.toNat?
    let col ← b.toNat?
    return (⟨s.path,line,col⟩, String.intercalate ":" rest)

private def getPoint (s : Source) (off : Nat) : Point :=
  ⟨s.path, lineOf s off, colOf s off⟩

private def readText (s : Source) (l h : Nat) :=
  (String.fromUTF8? (s.data.extract l h)).getD ""

private def code (s : Source) (p : Nat) := (s.data[p]?.getD 0).toNat

private def commentEnd (s : Source) (i : Nat) (slash : Bool) : Nat := Id.run do
  let d := s.data
  for j in [i+2:d.size] do
    if slash && code s j == 10 then return j
    if !slash && code s j == 42 && code s (j+1) == 47 then return j
  return d.size

private def quotedEnd (s : Source) (i q : Nat) : Nat := Id.run do
  let mut escaped := false
  for j in [i+1:s.data.size] do
    let c := code s j
    if q != 96 && c == 10 then return j+1
    if escaped then escaped := false; continue
    if q != 96 && c == 92 then escaped := true; continue
    if c == q then return j+1
  return s.data.size

private def filename (s : Source) (path : String) : String :=
  if path.startsWith "/" then Dupl.Posix.cleanPath path
  else
    let dir := String.intercalate "/" (s.path.splitOn "/").dropLast
    Dupl.Posix.cleanPath ((if dir.isEmpty && !s.path.startsWith "/" then "" else dir ++ "/") ++ path)

private def lineDirective (s : Source) (i h : Nat) (prev : String) :
    Except (Nat × String) (Option Point) := do
  let body := readText s (i+7) h
  let last::more := (body.splitOn ":").reverse | return none
  if more.isEmpty then return none
  let atLast := h-last.utf8ByteSize
  let some n := last.toNat? | throw (atLast, "invalid line number: " ++ last)
  let prevTok := more.head!
  let hasCol := !more.tail.isEmpty && prevTok.toNat?.isSome
  let line := if hasCol then prevTok.toNat?.getD 0 else n
  if hasCol && (n == 0 || n > 1073741824) then
    throw (atLast, "invalid column number: " ++ last)
  if line == 0 || line > 1073741824 then
    if hasCol then throw (atLast-1-prevTok.utf8ByteSize, "invalid line number: " ++ prevTok)
    else throw (atLast, "invalid line number: " ++ last)
  let f := String.intercalate ":" (if hasCol then more.tail else more).reverse
  return some ⟨if f.isEmpty then (if hasCol then prev else "") else filename s f,
      line, if hasCol then n else 0⟩

private def marker (s : Source) (p : Nat) : Bool :=
  code s (p+2) == 108 && code s (p+3) == 105 && code s (p+4) == 110 &&
    code s (p+5) == 101 && code s (p+6) == 32

private def before (x y : Point) : Bool :=
  x.line < y.line || (x.line == y.line && x.col < y.col)

def applyMap {A : Type} (s : Source) (res : Except String A) : Except String A := Id.run do
  let d := s.data
  let original := match res with
    | .error e => readPoint s e
    | .ok _ => none
  let mut skip := 0
  let mut active : Option Remap := none
  for i in [0:d.size] do
    if i < skip then continue
    let c := code s i
    if c == 34 || c == 39 || c == 96 then skip := quotedEnd s i c; continue
    if c != 47 then continue
    let slash := code s (i+1) == 47
    if !slash && code s (i+1) != 42 then continue
    let h := commentEnd s i slash
    skip := min d.size (h + (if slash then 1 else 2))
    if !marker s i then continue
    if slash && i > 0 && code s (i-1) != 10 then continue
    let pos := getPoint s i
    if let some (endPt,_) := original then
      if before endPt pos then break
    let h' := if slash && code s (h-1) == 13 then h-1 else h
    if let .error (k,msg) := lineDirective s i h' ((active.map (·.toPos.file)).getD s.path) then
      let p := getPoint s k
      let p := active.elim p (shift p)
      return .error (spelling p ++ ": " ++ msg)
    if skip >= d.size then continue
    if let .ok (some pt) := lineDirective s i h' ((active.map (·.toPos.file)).getD s.path) then
      let base := getPoint s skip
      if let some (endPt,_) := original then
        if before endPt base then break
      active := some ⟨base.line,base.col,pt⟩
  if let some m := active then
    if let some (p,msg) := original then
      return .error (spelling (shift p m) ++ ":" ++ msg)
  return res

end Dupl.Directives
