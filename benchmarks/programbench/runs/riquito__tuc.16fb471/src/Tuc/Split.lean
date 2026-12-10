import Tuc.Types
import Tuc.RegexVM
namespace Tuc.Split
open Tuc.Types

abbrev Span := Nat × Nat

structure Table where
  data : ByteArray
  cells : Array Span
  deriving Inhabited

def Table.slice (t : Table) (l r : Nat) : B :=
  (t.data.extract l r).data.toList

def Table.range (t : Table) (a b : Nat) : B :=
  t.slice (t.cells[a]!.1) (t.cells[b]!.2)

private def scanLit (pat : B) (n : Nat) : B → Nat → Nat → List Span → List Span
  | [], _, _, acc => acc.reverse
  | x :: xs, i, skip, acc =>
    if skip != 0 then scanLit pat n xs (i+1) (skip-1) acc
    else if pat.isPrefixOf (x :: xs) then scanLit pat n xs (i+1) (n-1) ((i,i+n)::acc)
    else scanLit pat n xs (i+1) 0 acc

def literals (pat : B) : Matcher := fun bs =>
  if pat.isEmpty then (List.range (bs.length+1)).map fun i => (i,i)
  else scanLit pat pat.length bs 0 0 []

def merged (ms : List Span) : List Span :=
  (ms.foldl (fun acc (i,j) => match acc with
    | (l,r) :: more => if r == i then (l,j)::more else (i,j)::acc
    | [] => [(i,j)]) []).reverse

def fromMatches (data : ByteArray) (ms : List Span) : Table := Id.run do
  let mut last := 0
  let mut cells := #[]
  for (s,e) in ms do
    cells := cells.push (last,s)
    last := e
  return ⟨data,cells.push (last,data.size)⟩

private def contByte (b : UInt8) := b >= 128 && b < 192

-- Determine UTF-8 scalar boundaries without first converting the entire line to text.
def charWidth (a : ByteArray) (i : Nat) : Nat := Id.run do
  let b := a[i]!
  if b < 128 then return 1
  if b < 194 || b > 244 || i+1 >= a.size then return 0
  let need := if b < 224 then 2 else if b < 240 then 3 else 4
  let c := a[i+1]!
  if !contByte c || (b == 224 && c < 160) || (b == 237 && c >= 160) ||
     (b == 240 && c < 144) || (b == 244 && c >= 144) then return 0
  if need == 2 then return 2
  if i+2 >= a.size || !contByte a[i+2]! then return 0
  if need == 3 then return 3
  if i+3 >= a.size || !contByte a[i+3]! then return 0
  return 4

-- At malformed byte sequences Unicode boundary assertions are not exact
-- negations: a boundary may separate a valid word scalar from an invalid
-- byte, while the non-boundary assertion requires valid adjacent scalars.
private def charBreaks : Matcher :=
  match Tuc.RegexVM.compile (.alt (.guard (.boundary .change true)) (.guard (.boundary .same true))) with
  | .ok p => Tuc.RegexVM.matcher p
  | .error _ => fun _ => []

private def irregularChars (a : ByteArray) : Table :=
  let t := fromMatches a (charBreaks a.data.toList)
  {t with cells := t.cells.filter (fun (l,r) => l < r)}

def charTable (data : ByteArray) : Table := Id.run do
  let mut cells := #[]
  let mut next := 0
  for i in [0:data.size] do
    if i == next then
      let w := charWidth data i
      if w == 0 then return irregularChars data
      next := i + w
      cells := cells.push (i,next)
  return ⟨data,cells⟩

def subMatches (bs : B) (ms : List Span) (repl : B → B) : B := Id.run do
  if ms.isEmpty then return bs
  let a := bs.toByteArray
  let mut last := 0
  let mut rev := []
  for (s,e) in ms do
    let pre := (a.extract last s).data.toList
    let m := (a.extract s e).data.toList
    rev := (repl m) :: pre :: rev
    last := e
  return (((a.extract last a.size).data.toList :: rev).reverse).flatten

def replace (cfg : Config) (bs : B) (rep : B) : B :=
  match cfg.regexReplace, cfg.regex with
  | some sub, _ => sub bs rep
  | none, some m => subMatches bs (m bs) (fun _ => rep)
  | none, none => subMatches bs (literals cfg.delim bs) (fun _ => rep)

private def stripStart (pat : B) (xs : B) : B :=
  if pat.isEmpty then xs else loop xs.length xs
where
  loop : Nat → B → B
    | 0, xs => xs
    | n+1, xs => if pat.isPrefixOf xs then loop n (xs.drop pat.length) else xs

private def trimLiteral (c : Config) (bs : B) : B :=
  let bs := if c.trimL then stripStart c.delim bs else bs
  if c.trimR then (stripStart c.delim.reverse bs.reverse).reverse else bs

private def trimRegex (c : Config) (groups : Matcher) (bs : B) : B :=
  let ms := groups bs
  let l := if c.trimL then match ms.head? with
    | some (0,e) => e
    | _ => 0
    else 0
  let n := bs.length
  let r := if c.trimR then match (if c.trimL then ms.drop 1 else ms).getLast? with
    | some (s,e) => if e == n then s else n
    | _ => n
    else n
  (bs.drop l).take (r-l)

def table (cfg : Config) (line : B) : Table := Id.run do
  if cfg.mode == .chars then return charTable line.toByteArray
  let m := cfg.regex.getD (literals cfg.delim)
  let groups := cfg.greedyRegex.getD (fun bs => merged (m bs))
  let bs := if !cfg.trimL && !cfg.trimR then line else
    if cfg.regex.isSome then trimRegex cfg groups line else trimLiteral cfg line
  if cfg.compress then
    let pat := if cfg.regex.isSome then cfg.replaceDelim.getD [44] else cfg.delim
    let compressed := match cfg.regexCompress with
      | some sub => sub bs pat
      | none => subMatches bs (groups bs) (fun _ => pat)
    return fromMatches compressed.toByteArray (literals pat compressed)
  return fromMatches bs.toByteArray (if cfg.greedy then groups bs else m bs)

end Tuc.Split
