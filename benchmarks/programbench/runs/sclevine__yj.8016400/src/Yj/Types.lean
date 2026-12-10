import LojitaCtx.Posix.Types
import Yj.Printable
import Yj.BytesText
namespace Yj.Types

inductive Val where
  | absent
  | null
  | bool (b : Bool)
  | int (s : String)
  | float (s : String)
  | binary (bs : List UInt8)
  | str (s : String)
  | time (s : String)
  | arr (xs : List Val)
  | obj (xs : List (String × Val))
  deriving Inhabited

structure Opts where
  n : Bool := false
  e : Bool := false
  i : Bool := false
  k : Bool := false
  deriving Inhabited

def repeatChar (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)
def spaces (n : Nat) : String := repeatChar n ' '
def hexDigit (n : Nat) : Char := Char.ofNat (if n % 16 < 10 then 48 + n % 16 else 87 + n % 16)
def hex4 (n : Nat) : String :=
  String.ofList [hexDigit (n/4096), hexDigit (n/256), hexDigit (n/16), hexDigit n]

def jsonEscChar (html : Bool) (c : Char) : String :=
  match c with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | _ =>
    if c.toNat == 8 then "\\b" else if c.toNat == 12 then "\\f"
    else if c.toNat < 32 || c.toNat == 0x2028 || c.toNat == 0x2029 ||
        (html && (c == '<' || c == '>' || c == '&')) then "\\u" ++ hex4 c.toNat
    else String.singleton c

def jsonQuote (s : String) (html : Bool := false) : String :=
  "\"" ++ String.join (s.toList.map (jsonEscChar html)) ++ "\""

-- Ordered-object keys are quoted as Go string literals by the map encoder.
-- Non-printable key escapes outside the JSON escape alphabet are diagnosed
-- separately, before any bytes are committed.
def keyEscape (html : Bool) (c : Char) : String :=
  if c.toNat < 128 || Yj.Printable.isPrint c then jsonEscChar html c
  else "\\u" ++ hex4 c.toNat

def binaryQuote (bs : List UInt8) (html := false) : String :=
  "\"" ++ String.join ((Yj.BytesText.unitsAux [] bs).map fun
    | some c => jsonEscChar html c
    | none => "\\ufffd") ++ "\""

def jsonKey (s : String) (html : Bool) : String :=
  "\"" ++ String.join (s.toList.map (keyEscape html)) ++ "\""

def special (s : String) : Bool := s == "NaN" || s == "Infinity" || s == "-Infinity"

-- Decimal significand (without trailing zeros) and base-ten exponent of first digit.
def decimalParts (s : String) : String × String × Int := Id.run do
  let cs := s.toLower.toList
  let neg := cs.head? == some '-'
  let us := if neg || cs.head? == some '+' then cs.drop 1 else cs
  let m := us.takeWhile (· != 'e')
  let ex := us.drop (m.length + 1)
  let ex := if ex.head? == some '+' then ex.drop 1 else ex
  let exp := (String.ofList ex).toInt?.getD 0
  let dp := (m.takeWhile (· != '.')).length
  let ds := m.filter Char.isDigit
  let z := (ds.takeWhile (· == '0')).length
  let ds := ((ds.drop z).reverse.dropWhile (· == '0')).reverse
  let sign := if neg then "-" else ""
  if ds.isEmpty then return (sign, "0", 0)
  return (sign, String.ofList ds, (dp : Int) - z - 1 + exp)

def renderFloat (s : String) (fmt : Char) : String := Id.run do
  if s == "NaN" then return if fmt == 't' then "nan" else if fmt == 'y' then ".nan" else "null"
  if s == "Infinity" then return if fmt == 't' then "+inf" else if fmt == 'y' then ".inf" else "1.7976931348623157e+308"
  if s == "-Infinity" then return if fmt == 't' then "-inf" else if fmt == 'y' then "-.inf" else "-1.7976931348623157e+308"
  let (sg,ds,exp) := decimalParts s
  let d := ds.toList
  let sci := if fmt == 'y' then exp < -4 || exp >= 6 else if fmt == 'j' then exp < -6 || exp >= 21 else false
  if sci then
    let frac := String.ofList (d.drop 1)
    let mant := String.ofList (d.take 1) ++ (if frac.isEmpty then "" else "." ++ frac)
    let en := toString exp.natAbs
    let pad := if fmt == 'y' && en.length < 2 then "0" else ""
    return sg ++ mant ++ "e" ++ (if exp < 0 then "-" else "+") ++ pad ++ en
  let pos := exp + 1
  if pos <= 0 then return sg ++ "0." ++ repeatChar (min 1024 pos.natAbs) '0' ++ ds
  let p := pos.toNat
  if p >= d.length then return sg ++ ds ++ repeatChar (min 1024 (p - d.length)) '0' ++ (if fmt == 'j' || (fmt == 'y' && sg == "-") then "" else ".0")
  return sg ++ String.ofList (d.take p) ++ "." ++ String.ofList (d.drop p)

def renderJsonAux (opts : Opts) (depth : Nat) : Nat → Val → String
  | 0, _ => "null"
  | f+1, v =>
    let go := renderJsonAux opts (depth+1) f
    let group := fun (l r : String) (xs : List String) =>
      if xs.isEmpty then l ++ r
      else if opts.i then
        let pre := "\n" ++ spaces ((depth+1)*2)
        l ++ pre ++ String.intercalate ("," ++ pre) xs ++ "\n" ++ spaces (depth*2) ++ r
      else l ++ String.intercalate "," xs ++ r
    match v with
    | .absent | .null => "null"
    | .bool b => if b then "true" else "false"
    | .int s => s
    | .binary bs => binaryQuote bs opts.e
    | .float s => if special s && !opts.n then jsonQuote s else renderFloat s 'j'
    | .str s | .time s => jsonQuote s opts.e
    | .arr xs => group "[" "]" (xs.map go)
    | .obj xs => group "{" "}" (xs.map fun (k,x) => jsonKey k opts.e ++ (if opts.i then ": " else ":") ++ go x)

mutual
  def depthOf : Val → Nat
    | .arr xs => 1 + depthItems xs
    | .obj xs => 1 + depthFields xs
    | _ => 1
  def depthItems : List Val → Nat
    | [] => 0
    | x :: xs => max (depthOf x) (depthItems xs)
  def depthFields : List (String × Val) → Nat
    | [] => 0
    | (_,v) :: xs => max (depthOf v) (depthFields xs)
end

def renderJson (opts : Opts) (v : Val) : String := renderJsonAux opts 0 (depthOf v) v

end Yj.Types
