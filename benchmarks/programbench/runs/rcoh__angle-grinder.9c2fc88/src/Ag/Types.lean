import LojitaCtx.Posix.Types
import Ag.Decimals
namespace Ag.Types

def trim (s : String) := s.trimAscii.toString
def unicodeSpace (c : Char) : Bool :=
  let n := c.toNat
  c == ' ' || (9 ≤ n && n ≤ 13) || n == 0x85 || n == 0xa0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 || n == 0x2029 ||
    n == 0x202f || n == 0x205f || n == 0x3000
def trimRight (s : String) := (s.dropEndWhile unicodeSpace).toString
def trimU (s : String) := ((s.dropWhile unicodeSpace).dropEndWhile unicodeSpace).toString
def chars (s : String) := s.toList
def str (cs : List Char) := String.ofList cs

inductive V where
  | null
  | bool (b : Bool)
  | int (n : Int)
  | flt (f : Float)
  | str (s : String)
  | arr (xs : List V)
  | obj (xs : List (String × V))
  | date (iso : String)
  | dur (nanos : Int)
  deriving Inhabited

abbrev Fields := List (String × V)

structure Row where
  raw : String := ""
  fields : Fields := []
  samples : Array Nat := #[]
  clockBase : Nat := 0
  deriving Inhabited

def setKey (xs : Fields) (k : String) (v : V) : Fields :=
  (k, v) :: xs.filter (fun p => p.1 != k)

def Row.put (r : Row) (k : String) (v : V) : Row := {r with fields := setKey r.fields k v}
def Row.get? (r : Row) (k : String) : Option V := r.fields.lookup k

def floatInt (f : Float) : Int :=
  let bits := f.toBits.toNat
  let e := bits / 2^52 % 2048
  let m := bits % 2^52 + (if e == 0 then 0 else 2^52)
  let n : Nat := if e ≥ 1075 then m * 2^(e-1075) else m / 2^(1075-e)
  if bits / 2^63 == 0 then Int.ofNat n else -(Int.ofNat n)

def clampI64 (n : Int) : Int := max (-9223372036854775808) (min 9223372036854775807 n)

def V.num (f : Float) : V :=
  if f.isFinite && f-f.floor < 2.220446049250313e-16 then .int (clampI64 (floatInt f)) else .flt f

def natFloat (n : Nat) : Float := Float.ofScientific n false 0
def intFloat (i : Int) : Float := if i < 0 then -(natFloat i.natAbs) else natFloat i.natAbs

def parseFloat? (s : String) : Option Float := do
  let s := trim s
  let neg := s.startsWith "-"
  let a := if neg || s.startsWith "+" then (s.drop 1).toString else s
  if a.toLower == "inf" || a.toLower == "infinity" then
    return Float.ofBits (if neg then 0xFFF0000000000000 else 0x7FF0000000000000)
  if a.toLower == "nan" then return Float.ofBits 0x7FF8000000000000
  let ps := (a.replace "E" "e").splitOn "e"
  if ps.length > 2 then failure
  let ex := ps[1]?.getD "0"
  let e ← (if ex.startsWith "+" then (ex.drop 1).toString else ex).toInt?
  if e.natAbs > 4096 then failure
  let ds := (ps[0]?.getD "").splitOn "."
  if ds.length > 2 then failure
  let frac := ds[1]?.getD ""
  let n ← ((ds[0]?.getD "") ++ frac).toNat?
  let scale := (frac.length : Int) - e
  let f := Float.ofScientific n (scale ≥ 0) scale.natAbs
  return if neg then -f else f

def V.asFloat? : V → Option Float
  | .int n => some (intFloat n)
  | .flt f => some f
  | .str s => parseFloat? (String.ofList (s.toList.filter fun c => c.isDigit || c == '.'))
  | _ => none

def convert (s : String) : V :=
  let t := trimU s
  if t == "true" then .bool true else if t == "false" then .bool false
  else match t.toInt? with
    | some n => .int (clampI64 n)
    | none => match parseFloat? t with | some f => V.num f | none => .str t

def fixed2 := Ag.Decimals.fixed2

def durText (n : Int) : String :=
  let units : List (String × Nat) := [("w",604800000000000),("d",86400000000000),("h",3600000000000),
    ("m",60000000000),("s",1000000000),("ms",1000000),("us",1000)]
  let sign := if n < 0 then "-" else ""
  (units.foldl (fun (r,s) (unit,scale) => (r%scale,s ++
    (if r/scale == 0 then "" else sign ++ toString (r/scale) ++ unit))) (n.natAbs,"")).2

def displayN : Nat → V → String
  | 0, _ => "None"
  | _, .null => "None"
  | _, .bool b => toString b
  | _, .int n => toString n
  | _, .flt f => fixed2 f
  | _, .str s => s
  | _, .date s => ((s.replace "T" " ").replace "+00:00" " UTC").replace "Z" " UTC"
  | _, .dur n => durText n
  | n+1, .arr vs => "[" ++ String.intercalate ", " (vs.map (displayN n)) ++ "]"
  | n+1, .obj xs =>
    let xs := xs.mergeSort (fun a b => a.1 ≤ b.1)
    "{" ++ String.intercalate ", " (xs.map fun (k,v) => k ++ ":" ++ displayN n v) ++ "}"

def V.display := displayN 256

private def dbgVal : Nat → Bool → V → String
  | 0, _, _ => "None"
  | _+1, _, .null => "None"
  | _+1, wrap, .bool b => if wrap then "Bool(" ++ toString b ++ ")" else toString b
  | _+1, wrap, .int n => if wrap then "Int(" ++ toString n ++ ")" else toString n
  | _+1, wrap, .flt f => if wrap then "Float(" ++ Ag.Decimals.displayFloat f ++ ")" else Ag.Decimals.displayFloat f
  | _+1, wrap, .str s => if wrap then "Str(" ++ reprStr s ++ ")" else s
  | _+1, wrap, .date s =>
    let s := s.replace "+00:00" "Z"
    if wrap then "DateTime(" ++ s ++ ")" else s
  | _+1, wrap, .dur n =>
    let s := "TimeDelta { secs: " ++ toString (n/1000000000) ++ ", nanos: " ++ toString (n%1000000000) ++ " }"
    if wrap then "Duration(" ++ s ++ ")" else s
  | n+1, wrap, .arr vs =>
    let s := "[" ++ String.intercalate ", " (vs.map (dbgVal n true)) ++ "]"
    if wrap then "Array(" ++ s ++ ")" else s
  | n+1, wrap, .obj fs =>
    let s := "{" ++ String.intercalate ", " (fs.map fun (k,v) => reprStr k ++ ": " ++ dbgVal n true v) ++ "}"
    if wrap then "Obj(" ++ s ++ ")" else s

def V.rawString := dbgVal 256 false

structure Diag where
  msg : String
  frag : String := ""
  label : String := ""
  helps : List String := []
  last : String := "Failed to parse query"
  simple : Bool := false
  deriving Inhabited

def Diag.plain (s : String) : Diag := { msg := s, simple := true }
abbrev Eval := Row → Except String V
abbrev ExprCompiler := String → Except Diag Eval

structure Batch where
  rows : List Row
  errors : List String := []
  cols : Option (List String) := none

inductive Step where
  | row (f : Row → Except String (Option Row))
  | limit (n : Int)
  | tally (column : String)
  | batch (f : Option (List String) → List Row → Batch)
  | scan (init : V) (f : V → Row → V × Except String (Option Row))

/-- Count clock call sites, excluding text inside quoted literals. This
    bounds the environment observations needed for a single input record. -/
private def scanClocks : List Char → Option Char → Bool → Nat → Nat
  | [], _, _, n => n
  | c :: cs, some q, _, n =>
    if c == '\\' then match cs with
      | [] => n
      | _ :: rest => scanClocks rest (some q) false n
    else scanClocks cs (if c == q then none else some q) false n
  | 'n' :: 'o' :: 'w' :: cs, none, false, n =>
    scanClocks cs none true (if (cs.dropWhile Char.isWhitespace).head? == some '(' then n+1 else n)
  | c :: cs, none, _, n =>
    if c == '"' || c == '\'' then scanClocks cs (some c) false n
    else scanClocks cs none (c.isAlphanum || c == '_' || c == '@') n

def clockCalls (s : String) : Nat := if s.contains "now" then scanClocks s.toList none false 0 else 0

def splitTopAux (d : Char) : List Char → Option Char → Bool → Nat → List Char → List String → List String
  | [], _, _, _, acc, out => (trim (str acc.reverse) :: out).reverse
  | c::cs, q, esc, dep, acc, out =>
    match q with
    | some qc =>
      let q' := if c == qc && !esc then none else q
      splitTopAux d cs q' (!esc && c == '\\') dep (c::acc) out
    | none =>
      if c == '"' || c == '\'' then splitTopAux d cs (some c) false dep (c::acc) out
      else if c == '(' || c == '[' then splitTopAux d cs none false (dep+1) (c::acc) out
      else if c == ')' || c == ']' then splitTopAux d cs none false (dep-1) (c::acc) out
      else if c == d && dep == 0 then
        if d == '|' && cs.head? == some '|' then
          match cs with
          | _::rest => splitTopAux d rest none false dep (c::c::acc) out
          | [] => [trim (str acc.reverse)]
        else splitTopAux d cs none false dep [] (trim (str acc.reverse) :: out)
      else splitTopAux d cs none false dep (c::acc) out

def splitTop (s : String) (d : Char) := splitTopAux d s.toList none false 0 [] []

end Ag.Types
