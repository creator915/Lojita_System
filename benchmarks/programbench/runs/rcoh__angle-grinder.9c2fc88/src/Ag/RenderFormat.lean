import Ag.Types
import Ag.RenderValue
namespace Ag.RenderFormat

open Ag.Types Ag.RenderValue

inductive Align where | left | right | center
  deriving Inhabited

structure Spec where
  align : Align := .left
  fill : Char := ' '
  width : Nat := 0
  precision : Option Nat := none
  deriving Inhabited

inductive Piece where
  | literal (s : String)
  | field (k : String) (spec : Spec)
  deriving Inhabited

inductive Mode where
  | legacy
  | json
  | logfmt
  | custom (pieces : List Piece)
  deriving Inhabited

private def alignment : Char → Option Align
  | '<' => some .left
  | '>' => some .right
  | '^' => some .center
  | _ => none

private def alignPrefix : List Char → Char × Align × List Char
  | c::a::cs => match alignment a with
    | some d => (c, d, cs)
    | none => match alignment c with
      | some d => (' ', d, a::cs)
      | none => (' ', .left, c::a::cs)
  | [c] => match alignment c with
    | some d => (' ', d, [])
    | none => (' ', .left, [c])
  | [] => (' ', .left, [])

private def invalid (msg : String) : Except String α := .error ("Invalid(" ++ msg ++ ")")

private def typeErr (msg : String) : Except String α := .error ("TypeError(" ++ msg ++ ")")

private def parseSpec (s : List Char) : Except String Spec := do
  let (fill, align, tail) := alignPrefix s
  let (eqAlign, tail) := match s with
    | _ :: '=' :: rest => (true, rest)
    | '=' :: rest => if tail == s then (true, rest) else (false, tail)
    | _ => (false, tail)
  let explicitFill := match s with
    | _ :: c :: _ => (alignment c).isSome
    | _ => false
  let (sign, tail) := match tail with
    | c::cs => if ['+','-',' '].contains c then (true,cs) else (false,tail)
    | _ => (false,tail)
  let (alt, tail) := match tail with
    | '#'::cs => (true,cs)
    | _ => (false,tail)
  let (ws, tail) := tail.span (·.isDigit)
  let width := (String.ofList ws).toNat?.getD 0
  let (comma, tail) := match tail with
    | ','::cs => (true,cs)
    | _ => (false,tail)
  let (precision, tail) ← match tail with
    | '.'::cs => do
      let (p, t) := cs.span (·.isDigit)
      let some n := (String.ofList p).toNat? | invalid "Format specifier missing precision"
      pure (some n, t)
    | _ => pure (none, tail)
  match tail with
  | [] => pure ()
  | [c] => do
    if c.toNat > 127 then invalid "Invalid format specifier"
    if !("sbeEfFoxX%?".toList.contains c) then
      typeErr ("Invalid type specifier: '" ++ String.singleton c ++ "'")
    if comma && !("eEfF%".toList.contains c) then
      invalid ("Invalid comma type: " ++ String.singleton c)
    if c != 's' then
      typeErr ("Unknown format code Some('" ++ String.singleton c ++ "') for object of type 'str'")
  | _ => invalid "Invalid format specifier"
  if alt then typeErr "Alternate form (#) not allowed in string format specifier"
  if comma then typeErr "Cannot specify ',' with 's'"
  if sign then typeErr "Sign not allowed in string format specifier"
  if width > 0 && (eqAlign || (!explicitFill && ws.head? == some '0')) then
    invalid "sign aware zero padding and Align '=' not yet supported"
  return ⟨align, fill, width, precision⟩

private def makeField (cs : List Char) : Except String Piece := do
  let (key, tail) := cs.span (· != ':')
  if key.isEmpty then invalid "must specify identifier"
  let spec ← parseSpec (tail.drop 1)
  return .field (String.ofList key) spec

private def finishLit (lit : List Char) (pieces : List Piece) :=
  if lit.isEmpty then pieces else Piece.literal (String.ofList lit.reverse) :: pieces

/- In literal mode doubled braces quote a single brace; in a field one
   closing brace terminates it. The scanner consumes input in every arm. -/
private def scan : List Char → Option (List Char) → List Char → List Piece → Except String (List Piece)
  | [], none, lit, acc => .ok (finishLit lit acc).reverse
  | [], some _, _, _ => invalid "Expected '}' before end of string"
  | '{'::'{'::cs, none, lit, acc => scan cs none ('{'::lit) acc
  | '}'::'}'::cs, none, lit, acc => scan cs none ('}'::lit) acc
  | '}'::_, none, _, _ => invalid "Single '}' encountered in format string"
  | '{'::cs, none, lit, acc => scan cs (some []) [] (finishLit lit acc)
  | c::cs, none, lit, acc => scan cs none (c::lit) acc
  | '}'::cs, some buf, lit, acc => do
    let p ← makeField buf.reverse
    scan cs none lit (p::acc)
  | '{'::_, some _, _, _ => invalid "unexpected '{' in field name"
  | c::cs, some buf, lit, acc => scan cs (some (c::buf)) lit acc

def parse (fmt : String) : Except String Mode :=
  if fmt == "legacy" then .ok .legacy
  else if fmt == "json" then .ok .json
  else if fmt == "logfmt" then .ok .logfmt
  else if fmt == "format" then .error "InvalidFormatString"
  else if fmt.startsWith "format=" then
    (scan ((fmt.drop 7).toString.toList) none [] []).map Mode.custom
  else .error ("InvalidOutputMode { choice: " ++ jsonString ((fmt.takeWhile (· != '=')).toString) ++ ", choices: \"legacy, json, logfmt, format\" }")

def pad (c : Char) (n : Nat) : String := String.ofList (List.replicate n c)

def applySpec (spec : Spec) (s : String) : String :=
  let s := match spec.precision with
    | none => s
    | some n => (s.take n).toString
  let extra := spec.width - s.length
  match spec.align with
  | .left => s ++ pad spec.fill extra
  | .right => pad spec.fill extra ++ s
  | .center => pad spec.fill (extra/2) ++ s ++ pad spec.fill (extra-extra/2)

def line (pieces : List Piece) (r : Row) : String :=
  String.join (pieces.map fun
    | .literal s => s
    | .field k s => applySpec s (value .text ((r.get? k).getD .null)))

end Ag.RenderFormat
