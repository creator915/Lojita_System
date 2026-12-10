import Yj.Types
import Yj.TomlText
import Yj.Dates
import Yj.Numeric
namespace Yj.TomlScalar

open Yj.Types Yj.TomlText

def digitsNat (cs : List Char) : Nat := cs.foldl (fun n c => n*10 + digitVal c) 0

def dateShape : List Char → Bool
  | [a,b,c,d,'-',e,f,'-',g,h] => [a,b,c,d,e,f,g,h].all Char.isDigit
  | _ => false

def dateTime (cs : List Char) : Option Val := do
  let s := String.ofList cs
  let _ ← Yj.Dates.readStamp s true
  return .time s

def digitGroup (base : Nat) (cs : List Char) : Bool :=
  let rec go (need : Bool) : List Char → Bool
    | [] => !need
    | c :: r =>
      if c == '_' then !need && go true r else digitVal c < base && go false r
  go true cs

def noSign : List Char → List Char | '+' :: r | '-' :: r => r | r => r

def cleanDigits (cs : List Char) : List Char := cs.filter (· != '_')

def leadingZero (cs : List Char) : Bool :=
  match cleanDigits cs with | '0' :: _ :: _ => true | _ => false

def invalidNum (kind token reason : String) : String :=
  "Invalid " ++ kind ++ " " ++ jsonQuote token ++ ": " ++ reason

def parseInteger (s : String) (neg : Bool) (base : Nat) (digits : List Char) : Except String Val := do
  if !digitGroup base digits then
    throw (invalidNum "integer" s (if digits.contains '_' then "underscores must be surrounded by digits" else "invalid syntax"))
  if base == 10 && leadingZero digits then throw (invalidNum "integer" s "cannot have leading zeroes")
  let n := (cleanDigits digits).foldl (fun acc c => acc*base + digitVal c) 0
  if n > (if neg then 2^63 else 2^63-1) then
    throw (s ++ " is out of range for int64")
  return .int ((if neg && n != 0 then "-" else "") ++ toString n)

def mantExp (ds : List Char) : List Char × Option (List Char) :=
  let p := fun c => c != 'e' && c != 'E'
  let rest := ds.dropWhile p
  (ds.takeWhile p, rest.tail?)

def parseFloat (s : String) (ds : List Char) : Except String Val := do
  let (mant, exp) := mantExp ds
  let bef := mant.takeWhile (· != '.')
  let frac := (mant.dropWhile (· != '.')).tail?
  let valid := digitGroup 10 bef && (match frac with | some g => digitGroup 10 g | none => true) &&
    (match exp with | some g => digitGroup 10 (noSign g) | none => true)
  if frac == some [] then
    throw (invalidNum "float" s "'.' must be followed by one or more digits")
  if !valid then
    if ds.contains '_' then throw (invalidNum "float" s "underscores must be surrounded by digits")
    throw ("Invalid float value: " ++ jsonQuote s)
  if leadingZero bef then throw (invalidNum "float" s "cannot have leading zeroes")
  let clean := String.ofList (cleanDigits s.toList)
  let some num := Yj.Numeric.round64 clean | throw (s ++ " is out of range for float64")
  return .float num

def radixInfo : Char → Option (Nat × String)
  | 'x' => some (16, "a hexidecimal")
  | 'o' => some (8, "an octal")
  | 'b' => some (2, "a binary")
  | _ => none

def startsWithDot : String := "floats must start with a digit, not '.'"

def scalarOf (s : String) : Except String Val :=
  match s with
  | "true" => .ok (.bool true)
  | "false" => .ok (.bool false)
  | "nan" | "+nan" | "-nan" => .ok (.float "NaN")
  | "inf" | "+inf" => .ok (.float "Infinity")
  | "-inf" => .ok (.float "-Infinity")
  | _ =>
    let cs := s.toList
    if ((cs.take 4).all Char.isDigit && (cs.drop 4).head? == some '-') || cs.contains ':' then
      match dateTime cs with
      | some val => .ok val
      | none => .error ("Invalid TOML Datetime: " ++ jsonQuote s ++ ".")
    else do
      let unsigned := noSign cs
      if let '0' :: mark :: tail := unsigned then
        if let some (base, label) := radixInfo mark then
          if cs.head? != some '0' then
            throw ("cannot use sign with non-decimal numbers: '" ++ String.ofList (cs.take 3) ++ "'")
          if !tail.head?.any (fun c => digitVal c < base) then
            throw ("not " ++ label ++ " number: '" ++ String.ofList (unsigned.take 3) ++ "'")
          return ← parseInteger s false base tail
      if unsigned.head? == some '.' then throw startsWithDot
      if (unsigned.head?.map Char.isDigit).getD false then
        if unsigned.any (fun c => c == '.' || c == 'e' || c == 'E') then parseFloat s unsigned
        else parseInteger s (cs.head? == some '-') 10 unsigned
      else throw ("expected value but found " ++ jsonQuote s ++ " instead")

def tokenChar (c : Char) : Bool :=
  !(control c || hspace c || c == '\n' || c == '#' || c == ',' || c == ']' || c == '}')

def datePrefix (cs : List Char) : Bool :=
  ((cs.take 4).all Char.isDigit && (cs.drop 4).head? == some '-') ||
    (cs.dropWhile Char.isDigit).head? == some ':'

def readDateToken : P String := do
  let cs ← takeFlat tokenChar
  if dateShape cs then
    match (← get).cs with
    | ' ' :: c :: _ =>
      if c.isDigit then
        bump
        return String.ofList cs ++ " " ++ String.ofList (← takeFlat tokenChar)
    | _ => pure ()
  return String.ofList cs

def takeSign : P (List Char) := do
  match ← peek with
  | some '+' => bump; return ['+']
  | some '-' => bump; return ['-']
  | _ => return []

def digitOrSep (c : Char) : Bool := c.isDigit || c == '_'

-- Read only to the end of *this* literal. After a complete token, its
-- enclosing production owns any unexpected suffix and reports its context.
def scalarToken : P String := do
  let sign ← takeSign
  let some c ← peek | if sign.isEmpty then failEnd "unexpected EOF; expected value"
                      else return String.ofList sign
  if c == '.' then failHere startsWithDot
  if c.isAlpha then return String.ofList (sign ++ (← takeFlat Char.isAlpha))
  if !c.isDigit then failRead ("expected value but found " ++ showRune c ++ " instead")
  let cs := (← get).cs
  if let '0' :: mark :: _ := cs then
    if let some (base, _) := radixInfo mark then
      bump; bump
      let tag := sign ++ ['0', mark]
      if !sign.isEmpty then return String.ofList tag
      let some d ← peek | return String.ofList tag
      if digitVal d ≥ base then
        bump
        return String.ofList (tag ++ [d])
      return String.ofList (tag ++ (← takeFlat (fun d => d == '_' || digitVal d < base)))
  if sign.isEmpty && datePrefix cs then return ← readDateToken
  let mut ds := sign ++ (← takeFlat digitOrSep)
  if ← eat '.' then ds := ds ++ '.' :: (← takeFlat digitOrSep)
  if let some e := (← peek) then
    if e == 'e' || e == 'E' then
      bump
      let es ← takeSign
      ds := ds ++ e :: (es ++ (← takeFlat digitOrSep))
  return String.ofList ds

def readScalar : P Val := do
  let token ← scalarToken
  match scalarOf token with
  | .ok val =>
    let _ ← peek
    return val
  | .error msg => failHere msg

end Yj.TomlScalar
