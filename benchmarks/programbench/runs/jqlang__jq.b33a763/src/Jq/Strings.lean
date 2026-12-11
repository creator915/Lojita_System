import Jq.Types
namespace Jq.Strings
open Jq.Types

def asText (dump : J → String) : J → String
  | .str s => s
  | j => dump j

def describe (dump : J → String) (j : J) : String :=
  let s := dump j
  j.kind ++ " (" ++ (if s.utf8ByteSize > 14 then (s.take 11).toString ++ "..." else s) ++ ")"

def escaped (table : List (Char × String)) (s : String) : String :=
  s.foldl (fun out c => match table.lookup c with
    | some sub => out ++ sub
    | none => out.push c) ""

def html (s : String) : String :=
  escaped [('&',"&amp;"),('<',"&lt;"),('>',"&gt;"),('"',"&quot;"),('\'',"&apos;")] s

def field (dump : J → String) (style : String) (j : J) : Except String String :=
  match j with
  | .str s =>
    match style with
    | "sh" => .ok ("'" ++ s.replace "'" "'\\''" ++ "'")
    | "csv" => .ok ("\"" ++ s.replace "\"" "\"\"" ++ "\"")
    | _ => .ok (escaped [('\t',"\\t"),('\r',"\\r"),('\n',"\\n"),('\\',"\\\\")] s)
  | .null => .ok (if style == "sh" then "null" else "")
  | .num s => .ok (if style != "sh" && s.toLower == "nan" then "" else dump j)
  | .bool _ => .ok (dump j)
  | _ => .error (describe dump j ++ (if style == "sh" then " can not be escaped for shell"
        else " is not valid in a csv row"))

def row (dump : J → String) (style : String) (j : J) : Except String J := do
  let xs ← match j with
    | .arr xs => pure xs
    | _ => if style == "sh" then pure [j] else
      throw (describe dump j ++ " cannot be " ++ style ++ "-formatted, only array")
  let sep := if style == "sh" then " " else if style == "csv" then "," else "\t"
  return .str (String.intercalate sep (← xs.mapM (field dump style)))

def alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray

def encodeByte (acc : String × Nat × Nat) (b : UInt8) : String × Nat × Nat :=
  let (s,v,bits) := acc
  let k := bits + 2
  let n := v * 256 + b.toNat
  let d := 2 ^ k
  let s := s.push (alphabet[n / d]?.getD '=')
  if k == 6 then (s.push (alphabet[n % d]?.getD '='),0,0)
  else (s,n % d,k)

def base64 (s : String) : String :=
  let (out,n,bits) := s.toUTF8.data.foldl encodeByte ("",0,0)
  if bits == 0 then out else
    (out.push (alphabet[n * 2 ^ (6 - bits)]?.getD '=')) ++ (if bits == 2 then "==" else "=")

-- Decode valid UTF-8 directly; on malformed sequences consume complete
-- codepoints where possible and substitute a replacement for bad bytes.
def repair (out : String) : List UInt8 → String
  | [] => out
  | b :: bs =>
    let n := b.toNat
    let len := if n < 128 then 1 else if n < 224 then 2 else if n < 240 then 3 else 4
    match String.fromUTF8? ⟨((b :: bs).take len).toArray⟩ with
    | some t => repair (out ++ t) (bs.drop (len-1))
    | none => repair (out.push '�') bs
termination_by xs => xs.length
decreasing_by all_goals simp; all_goals omega

def decoded (a : ByteArray) : String :=
  match String.fromUTF8? a with
  | some t => t
  | none => repair "" a.data.toList

def base64d (desc s : String) : Except String J := do
  let mut a := ByteArray.empty
  let mut bits : Nat := 0
  let mut value : Nat := 0
  for c in s.toList do
    if c == '=' then break
    let n := alphabet.idxOf c
    if n >= 64 then throw (desc ++ " is not valid base64 data")
    value := value * 64 + n
    bits := bits + 6
    if bits >= 8 then
      bits := bits - 8
      let d := 2 ^ bits
      a := a.push (value / d).toUInt8
      value := value % d
  if bits == 6 then throw (desc ++ " trailing base64 byte found")
  return .str (decoded a)

def hexDigit (n : Nat) : Char := Char.ofNat (n + if n < 10 then 48 else 55)

def uri (s : String) : String :=
  s.toUTF8.data.foldl (fun out b =>
    let c := Char.ofNat b.toNat
    if c.isAlphanum || "-_.~".toList.contains c then out.push c
    else ((out.push '%').push (hexDigit (b.toNat / 16))).push (hexDigit (b.toNat % 16))) ""

def unhex (b : UInt8) : Nat :=
  let c := Char.ofNat b.toNat
  if c.isDigit then b.toNat - 48
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then c.toLower.toNat - 87
  else 16

def unescapeUri (out : ByteArray) : List UInt8 → ByteArray
  | [] => out
  | b :: rest =>
    match rest with
    | x :: y :: tail =>
      if b == 37 && unhex x < 16 && unhex y < 16 then
        unescapeUri (out.push (16 * unhex x + unhex y).toUInt8) tail
      else unescapeUri (out.push b) (x :: y :: tail)
    | _ => (out.push b) ++ ⟨rest.toArray⟩

def format (dump : J → String) (name : String) (input : J) : Except String J :=
  match name with
  | "text" => .ok (.str (asText dump input))
  | "json" => .ok (.str (dump input))
  | "csv" | "tsv" | "sh" => row dump name input
  | "html" => .ok (.str (html (asText dump input)))
  | "base64" => .ok (.str (base64 (asText dump input)))
  | "base64d" =>
    let s := asText dump input
    base64d (describe dump (.str s)) s
  | "uri" => .ok (.str (uri (asText dump input)))
  | "urid" =>
    let bytes := (asText dump input).toUTF8.data.toList
    .ok (.str (decoded (unescapeUri ByteArray.empty bytes)))
  | _ => .error (name ++ " is not a valid format")

-- Read decimal/exponent JSON numbers without a machine floating point
-- conversion. Keep a signed remainder for the seconds field of gmtime.
def decimal (s : String) : Int × Int × Int :=
  let parts := s.toLower.splitOn "e"
  let e := ((parts[1]?.getD "0").replace "+" "").toInt?.getD 0
  let mant := parts.headD "0"
  let places : Int := ((mant.splitOn ".")[1]?.getD "").length
  let coeff := (mant.replace "." "").toInt?.getD 0
  let shift := max (-400) (min 400 (e - places))
  let d : Int := 10 ^ (-shift).toNat
  let n := coeff * 10 ^ shift.toNat
  (n.tdiv d,n.tmod d,d)

def whole (s : String) : Int :=
  match s.toInt? with
  | some n => n
  | none => (decimal s).1

def white (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (8192 ≤ n && n ≤ 8202) ||
    [32,133,160,5760,8232,8233,8239,8287,12288].contains n

def strip (name s : String) : String :=
  let l := if name == "rtrim" then s.toList else s.toList.dropWhile white
  String.ofList (if name == "ltrim" then l else (l.reverse.dropWhile white).reverse)

def trimStr (name s pat : String) : String :=
  let l := if name != "rtrimstr" && s.startsWith pat then (s.drop pat.length).toString else s
  if name != "ltrimstr" && l.endsWith pat then (l.dropEnd pat.length).toString else l

def implode (input : J) : Except String J := do
  let .arr xs := input | throw "implode input must be an array"
  let mut out := ""
  for j in xs do
    let .num n := j | throw "implode input must be an array of numbers"
    let v := whole n
    let c := if v < 0 || v > 1114111 || (v >= 55296 && v <= 57343) then '�'
             else Char.ofNat v.toNat
    out := out.push c
  return .str out

def strUnary (dump : J → String) (name : String) (input : J) : Except String J := do
  match name with
  | "tostring" => return .str (asText dump input)
  | "tojson" => return .str (dump input)
  | "toboolean" =>
    match input with
    | .bool _ => return input
    | .str "true" => return .bool true
    | .str "false" => return .bool false
    | _ => throw (describe dump input ++ " cannot be parsed as a boolean")
  | "implode" => implode input
  | "utf8bytelength" =>
    let .str s := input | throw (describe dump input ++ " only strings have UTF-8 byte length")
    return jnat s.utf8ByteSize
  | "trim" | "ltrim" | "rtrim" =>
    let .str s := input | throw (name ++ " input must be a string")
    return .str (strip name s)
  | _ =>
    let .str s := input | throw "explode input must be a string"
    match name with
    | "ascii_downcase" => return .str s.toLower
    | "ascii_upcase" => return .str s.toUpper
    | _ => return .arr (s.toList.map fun c => jnat c.toNat)

def join (dump : J → String) (input sep : J) : Except String J := do
  unless input.isContainer do
    throw ("Cannot iterate over " ++ input.kind ++ " (" ++ dump input ++ ")")
  let mut seen := false
  let mut out := ""
  for x in input.items do
    if seen && !sep.isNull then
      let .str s := sep
        | throw (describe dump (.str out) ++ " and " ++ describe dump sep ++ " cannot be added")
      out := out ++ s
    if x.isContainer then
      throw (describe dump (.str out) ++ " and " ++ describe dump x ++ " cannot be added")
    if !x.isNull then out := out ++ asText dump x
    seen := true
  return .str out

def strBinary (dump : J → String) (name : String) (input arg : J) : Except String J := do
  match name with
  | "format" =>
    let .str s := arg | throw "format must be a string"
    format dump s input
  | "join" => join dump input arg
  | "split" =>
    let (.str s,.str sep) := (input,arg) | throw "split input and separator must be strings"
    let parts := if s.isEmpty then [] else
      if sep.isEmpty then s.toList.map String.singleton else s.splitOn sep
    return .arr (parts.map J.str)
  | "startswith" | "endswith" =>
    let (.str s,.str pat) := (input,arg) | throw (name ++ "() requires string inputs")
    return .bool (if name == "startswith" then s.startsWith pat else s.endsWith pat)
  | _ =>
    let (.str s,.str pat) := (input,arg) | return input
    return .str (trimStr name s pat)

-- Internally months and days start at one. jq arrays use zero-based
-- months, Sunday-based weekdays and zero-based day-of-year.
structure Date where
  y : Int := 1900
  m : Int := 1
  d : Int := 0
  hour : Int := 0
  minute : Int := 0
  sec : Int := 0
  wd : Int := 0
  yd : Int := 0
  deriving Inhabited

-- Shift to a March year so the leap day ends a 400-year era.
def days (y m d : Int) : Int :=
  let y := y + (m - 3) / 12
  let m := (m - 3) % 12
  y * 365 + y / 4 - y / 100 + y / 400 + (153*m + 2) / 5 + d - 719469

def Date.epoch (t : Date) : Int :=
  ((days t.y t.m t.d * 24 + t.hour) * 60 + t.minute) * 60 + t.sec

def fromEpoch (s : Int) : Date :=
  let z := s / 86400 + 719468
  let eraDay := z % 146097
  let yr := (eraDay - eraDay / 1460 + eraDay / 36524 - eraDay / 146096) / 365
  let doy := eraDay - (365*yr + yr / 4 - yr / 100)
  let mo := (5*doy + 2) / 153
  let y := yr + z / 146097 * 400 + (mo + 2) / 12
  { y, m := (mo + 2) % 12 + 1, d := doy - (153*mo+2) / 5 + 1,
    hour := s / 3600 % 24, minute := s / 60 % 60, sec := s % 60,
    wd := (s / 86400 + 4) % 7, yd := s / 86400 - days y 1 1 }

def pad (s : String) (width : Nat) (c : Char := '0') : String :=
  String.ofList (List.replicate (width - s.length) c) ++ s

def fractional (sec r d : Int) : J :=
  if r == 0 then jint sec else
    let n := sec * d + r
    let frac := pad (toString (n.natAbs % d.natAbs)) ((toString d).length - 1)
    let frac := String.ofList ((frac.toList.reverse.dropWhile (· == '0')).reverse)
    .num ((if n < 0 then "-" else "") ++ toString (n.natAbs / d.natAbs) ++ "." ++ frac)

def Date.array (t : Date) (r : Int := 0) (den : Int := 1) : J :=
  .arr [jint t.y,jint (t.m-1),jint t.d,jint t.hour,jint t.minute,
        fractional t.sec r den,jint t.wd,jint t.yd]

def parseArray (j : J) : Option Date := do
  let .arr xs := j | none
  let nums ← (xs.take 8).mapM fun x => match x with
    | .num n => some (whole n)
    | _ => none
  let y :: m :: d :: h :: mi :: s :: rest := nums | none
  return { y, m := m+1, d, hour := h, minute := mi, sec := s,
           wd := rest.headD 0, yd := rest[1]?.getD 0 }

def months := ["January","February","March","April","May","June","July","August",
               "September","October","November","December"]
def weekdays := ["Sunday","Monday","Tuesday","Wednesday","Thursday","Friday","Saturday"]
def isoFormat := "%Y-%m-%dT%H:%M:%SZ"

abbrev Token := Char ⊕ (List Char × Char)

def tokens : List Char → List Char → List Token
  | [], [] => []
  | [], '%' :: rest => tokens ['%'] rest
  | [], c :: rest => .inl c :: tokens [] rest
  | _, [] => [.inl '%']
  | fl, c :: rest =>
    if "-_0^#EO".toList.contains c then tokens (c :: fl) rest
    else .inr (fl,c) :: tokens [] rest

def composite : Char → String
  | 'F' => "%Y-%m-%d"
  | 'x' | 'D' => "%m/%d/%y"
  | 'T' | 'X' => "%H:%M:%S"
  | 'R' => "%H:%M"
  | 'r' => "%I:%M:%S %p"
  | 'c' => "%a %b %e %H:%M:%S %Y"
  | _ => ""

def pattern (fmt : String) : List Token :=
  (tokens [] fmt.toList).flatMap fun tok => match tok with
    | .inl _ => [tok]
    | .inr (_,c) => if (composite c).isEmpty then [tok] else tokens [] (composite c).toList

def isoWeek (t : Date) : Int × Int :=
  let th := days t.y 1 1 + t.yd + 3 - (t.wd + 6) % 7
  let yr := (fromEpoch (th * 86400)).y
  (yr, (th - days yr 1 1)/7 + 1)

def numField (fl : List Char) (v : Int) (len : Nat := 2) (sp : Bool := false) : String :=
  let ch := if fl.contains '_' || (sp && !fl.contains '0') then ' ' else '0'
  pad (toString v) (if fl.contains '-' then 0 else len) ch

def calendarField (t : Date) (fl : List Char) (c : Char) : String :=
  match c with
  | 'Y' => numField fl t.y 1
  | 'y' => numField fl (t.y % 100)
  | 'C' => numField fl (t.y / 100)
  | 'm' => numField fl t.m
  | 'd' | 'e' => numField fl t.d 2 (c == 'e')
  | 'j' => numField fl (t.yd+1) 3
  | 'u' => toString ((t.wd+6) % 7 + 1)
  | 'w' => toString t.wd
  | 'U' => numField fl ((t.yd + 7 - t.wd) / 7)
  | 'W' => numField fl ((t.yd + 7 - (t.wd+6) % 7) / 7)
  | 'G' => toString (isoWeek t).1
  | 'g' => numField fl ((isoWeek t).1 % 100)
  | 'V' => numField fl (isoWeek t).2
  | _ => String.singleton '%' |>.push c

def printField (t : Date) (fl : List Char) (c : Char) : String :=
  let s := match c with
    | 'a' | 'A' => weekdays[t.wd.toNat]?.getD "?"
    | 'b' | 'h' | 'B' => months[(t.m-1).toNat]?.getD "?"
    | 'H' | 'k' => numField fl t.hour 2 (c == 'k')
    | 'I' | 'l' => numField fl ((t.hour+11)%12+1) 2 (c == 'l')
    | 'M' => numField fl t.minute
    | 'S' => numField fl t.sec
    | 'p' | 'P' => if t.hour < 12 then "AM" else "PM"
    | 'Z' => "UTC"
    | 'z' => "+0000"
    | 's' => toString t.epoch
    | 'n' => "\n"
    | 't' => "\t"
    | '%' => "%"
    | _ => calendarField t fl c
  let s := if ['a','b','h'].contains c then (s.take 3).toString else s
  if fl.contains '^' then s.toUpper else if c == 'P' then s.toLower else s

def strftime (t : Date) (fmt : String) : String :=
  (pattern fmt).foldl (fun out tok => match tok with
    | .inl c => out.push c
    | .inr (fl,c) => out ++ printField t fl c) ""

structure ParseState where
  t : Date := {}
  rest : List Char
  pm : Bool := false
  clock12 : Bool := false
  calendar : Bool := false
  hasWD : Bool := false
  hasYD : Bool := false
  century : Option Int := none
  shortYear : Option Int := none
  week : Option (Int × Int) := none

def readName (names : List String) (xs : List Char) : Option (Int × List Char) := do
  let s := (String.ofList (xs.take 10)).toLower
  let mut i : Int := 0
  for name in names do
    if s.startsWith name.toLower then return (i,xs.drop name.length)
    let short := (name.toLower.take 3).toString
    if s.startsWith short then return (i,xs.drop short.length)
    i := i + 1
  none

def readZone (xs : List Char) : Option (List Char) := do
  let b :: rest := xs.dropWhile white | none
  if b == 'Z' then return rest
  guard (b == '+' || b == '-')
  let h :: k :: suffix := rest | none
  guard (h.isDigit && k.isDigit)
  let mm := if suffix.head? == some ':' then suffix.drop 1 else suffix
  match mm with
  | a :: c :: tail =>
    if a.isDigit && a < '6' && c.isDigit then return tail
    else if a.isDigit then none else return suffix
  | _ => return suffix

def setNumber (st : ParseState) (c : Char) (n : Int) : Option ParseState := do
  let t := st.t
  match c with
  | 'Y' => return {st with t := {t with y := n}, calendar := true}
  | 'y' => return {st with shortYear := some n, calendar := true}
  | 'C' => return {st with century := some n, calendar := true}
  | 'm' =>
    guard (1 ≤ n && n ≤ 12)
    return {st with t := {t with m := n}, calendar := true}
  | 'd' | 'e' =>
    guard (1 ≤ n && n ≤ 31)
    return {st with t := {t with d := n}, calendar := true}
  | 'j' =>
    guard (1 ≤ n && n ≤ 366)
    return {st with t := {t with yd := n-1}, hasYD := true}
  | 'u' | 'w' =>
    guard (if c == 'u' then 1 ≤ n && n ≤ 7 else n ≤ 6)
    return {st with t := {t with wd := n%7}, hasWD := true}
  | 'H' | 'k' =>
    guard (n < 24)
    return {st with t := {t with hour := n}, clock12 := false}
  | 'I' | 'l' =>
    guard (1 ≤ n && n ≤ 12)
    return {st with t := {t with hour := n%12}, clock12 := true}
  | 'M' =>
    guard (n < 60)
    return {st with t := {t with minute := n}}
  | 'S' =>
    guard (n ≤ 61)
    return {st with t := {t with sec := n}}
  | 's' => return {st with t := fromEpoch n, calendar := true}
  | _ => none

def literalChar (st : ParseState) (c : Char) : Option ParseState := do
  if white c then return {st with rest := st.rest.dropWhile white}
  let a :: rest := st.rest | none
  guard (a == c)
  return {st with rest}

def parseToken (st : ParseState) (tok : Token) : Option ParseState := do
  let .inr (_,c) := tok | literalChar st (tok.getLeft?.getD '%')
  let xs := st.rest
  match c with
  | '%' => literalChar st c
  | 't' | 'n' => literalChar st ' '
  | 'Z' => return {st with rest := (xs.dropWhile white).dropWhile (fun ch => !white ch)}
  | 'z' => return {st with rest := ← readZone xs}
  | 'b' | 'B' | 'h' =>
    let (i,rest) ← readName months xs
    setNumber {st with rest} 'm' (i+1)
  | 'a' | 'A' =>
    let (i,rest) ← readName weekdays xs
    setNumber {st with rest} 'w' i
  | 'p' =>
    let (i,rest) ← readName ["AM","PM"] xs
    return {st with rest, pm := i == 1}
  | _ =>
    let width := match c with
      | 'Y' => 4
      | 'j' => 3
      | 'w' | 'u' => 1
      | 's' => 20
      | _ => 2
    let xs := xs.dropWhile white
    let ds := (xs.take width).takeWhile Char.isDigit
    let n ← (String.ofList ds).toNat?
    let st := {st with rest := xs.drop ds.length}
    if c == 'U' || c == 'W' then
      guard (n ≤ 53)
      return {st with week := some (n,if c == 'W' then 1 else 0)}
    setNumber st c n

def finishParse (st : ParseState) : Date := Id.run do
  let mut t := st.t
  if let some cc := st.century then t := {t with y := cc * 100 + st.shortYear.getD 0}
  else if let some yy := st.shortYear then t := {t with y := yy + if yy < 69 then 2000 else 1900}
  if st.clock12 && st.pm then t := {t with hour := t.hour + 12}
  let jan := days t.y 1 1
  if let some (week,start) := st.week then
    if st.hasWD && !st.hasYD && t.d == 0 then
      let day := jan + (start - jan - 4)%7 + 7*(week-1) + (t.wd-start)%7
      let tmp := fromEpoch (day*86400)
      return {t with y := tmp.y, m := tmp.m, d := tmp.d, yd := tmp.yd}
  if st.hasYD && t.d == 0 then
    let tmp := fromEpoch ((jan + t.yd)*86400)
    t := {t with m := tmp.m, d := tmp.d}
  if st.calendar || st.hasYD then
    let z := days t.y t.m t.d
    if !st.hasWD then t := {t with wd := (z+4)%7}
    if !st.hasYD then t := {t with yd := z - jan}
  return t

def strptime (s fmt : String) : Except String J := do
  let err := "date \"" ++ s ++ "\" does not match format \"" ++ fmt ++ "\""
  let some st := (pattern fmt).foldlM parseToken {rest := s.toList} | throw err
  let result := (finishParse st).array
  if st.rest.isEmpty then return result
  unless white (st.rest.headD 'x') do throw err
  return .arr (result.items ++ [.str (String.ofList st.rest)])

def parseTime (input fmt : J) : Except String J := do
  let (.str s,.str f) := (input,fmt)
    | throw "strptime/1 requires string inputs and arguments"
  strptime s f

def renderTime (name : String) (input fmt : J) : Except String J := do
  let .str f := fmt | throw (name ++ "/1 requires a string format")
  let some t := (match input with
    | .num n => some (fromEpoch (whole n))
    | _ => parseArray input)
    | throw (name ++ "/1 requires parsed datetime inputs")
  return .str (strftime t (if name == "strftime" then f.replace "%Z" "GMT" else f))

def makeTime (input : J) : Except String J := do
  let some t := parseArray input | throw "mktime requires parsed datetime inputs"
  return jint t.epoch

def timeUnary (name : String) (input : J) : Except String J := do
  match name with
  | "mktime" => makeTime input
  | "fromdate" | "fromdateiso8601" => makeTime (← parseTime input (.str isoFormat))
  | "todate" | "todateiso8601" => renderTime "strftime" input (.str isoFormat)
  | _ =>
    let .num s := input | throw (name ++ "() requires numeric inputs")
    let (n,r,d) := decimal s
    return (fromEpoch n).array r d

def singleton (v : Except String J) : Option (Except String (List J)) :=
  some (v.map fun x => [x])

def builtin (dump : J → String) (name : String) (input : J) (args : List J) :
    Option (Except String (List J)) :=
  match args with
  | [] =>
    match name with
    | "tostring" | "tojson" | "toboolean" | "utf8bytelength" | "explode" | "implode"
    | "ascii_downcase" | "ascii_upcase" | "ltrim" | "rtrim" | "trim" =>
      singleton (strUnary dump name input)
    | "gmtime" | "localtime" | "mktime" | "fromdateiso8601" | "todateiso8601"
    | "fromdate" | "todate" => singleton (timeUnary name input)
    | _ => none
  | [arg] =>
    match name with
    | "format" | "join" | "split" | "startswith" | "endswith"
    | "ltrimstr" | "rtrimstr" | "trimstr" => singleton (strBinary dump name input arg)
    | "strptime" => singleton (parseTime input arg)
    | "strftime" | "strflocaltime" => singleton (renderTime name input arg)
    | _ => none
  | _ => none

end Jq.Strings
