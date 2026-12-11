import Ty.Types
namespace Ty.Extras
open Ty.Types

def integer : Val → Int
  | .int n => n
  | _ => 0

def field (v : Val) (k : String) := integer (v.get k)

def pretty (k : String) (pieces : List String) : String :=
  let short := String.intercalate ", " pieces
  k ++ "(" ++ (if short.utf8ByteSize ≤ 50 then short
    else "\n" ++ String.join (pieces.map fun p => "  " ++ p ++ ",\n")) ++ ")"

def prettyFields (k : String) (fs : Fields) :=
  pretty k (fs.map fun (s,v) => s ++ ": " ++ v.string)

def ordering (op : String) (o : Ordering) : Option Result :=
  let b := match op with
    | "==" => some (o == Ordering.eq)
    | "!=" => some (o != Ordering.eq)
    | ">" => some (o == Ordering.gt)
    | ">=" => some (o != Ordering.lt)
    | "<" => some (o == Ordering.lt)
    | "<=" => some (o != Ordering.gt)
    | _ => none
  b.map fun x => .ok (.bool x)

def version (args : List Val) : Result := do
  let xs := args.flatMap fun | .arr vs => vs | v => [v]
  for v in xs do
    if v.kind != "int" then throw ("expected integer, found " ++ v.kind)
    if integer v < 0 then throw "number must be at least zero"
    if integer v > 4294967295 then throw "number too large"
  let parts := xs.map Val.string
  return .obj "version" (pretty "version" parts)
    [("major",xs[0]?.getD (.int 0)), ("minor",xs[1]?.getD (.int 0)),
     ("patch",xs[2]?.getD (.int 0)), ("components",.arr xs),
     ("display", .str (String.intercalate "." parts))]

def component (v : Val) (i : Int) : Val :=
  let xs := (v.get "components").list
  let j := if i < 0 then i + xs.length else i
  if j < 0 then .int 0 else xs[j.toNat]?.getD (.int 0)

def versionKey (v : Val) :=
  ((((v.get "components").list.map integer).reverse).dropWhile (· == 0)).reverse

def units : List (String × Int) :=
  [("weeks",604800),("days",86400),("hours",3600),("minutes",60),("seconds",1)]

def billion : Int := 1000000000

def nanos (ns : Int) : Val := Id.run do
  let sec := ns.tdiv billion
  let mut rem := sec
  let mut fs : Fields := []
  for (k,t) in units do
    let n := rem.tdiv t
    rem := rem - n*t
    if n != 0 then fs := (k,.int n) :: fs
  return .obj "duration" (prettyFields "duration" fs.reverse) [("seconds",.int sec),("ns",.int ns)]

def duration (sec : Int) := nanos (sec*billion)

def makeDuration (fs : Fields) : Result := do
  let mut total := 0
  for (k,v) in fs do
    let some t := units.lookup k | throw ("unexpected argument: " ++ k)
    if v.kind != "int" then throw ("expected integer, found " ++ v.kind)
    total := total + integer v * t
  return duration total

-- Day zero is 1970-01-01. Euclidean division extends the calendar through year zero.
def jan (y : Int) : Int :=
  let a := y-1
  a*365 + a/4 - a/100 + a/400 - 719162

def months (y : Int) : List Int :=
  [31,jan (y+1) - jan y - 337,31,30,31,30,31,31,30,31,30,31]

def dayNo (y m d : Int) := jan y + ((months y).take (m-1).toNat).sum + d-1
def weekDay (day : Int) := (day+3)%7+1

def yearOf (day : Int) : Int :=
  let y := (day+719162)*400/146097 + 1
  if day < jan y then y-1 else if day ≥ jan (y+1) then y+1 else y

def datePart := ["year","month","day"]
def timePart := ["hour","minute","second"]

def ofSeconds (sec : Int) (date time : Bool) (fraction : Int := 0) : Result := do
  let day := sec / 86400
  let y := yearOf day
  let ord := day - jan y + 1
  let mut d := ord
  let mut m : Int := 1
  for len in months y do
    if d ≤ len then break
    d := d-len
    m := m+1
  if date && y.natAbs > 9999 then throw "date is invalid"
  let dateFs : Fields := if date then datePart.zip [.int y,.int m,.int d] else []
  let timeFs : Fields := if time then
      timePart.zip [.int (sec/3600%24),.int (sec/60%60),.int (sec%60)] else []
  let fs := dateFs ++ timeFs
  let more : Fields := if date then [("weekday",.int (weekDay day)),("ordinal",.int ord)] else []
  return .obj "datetime" (prettyFields "datetime" fs)
    (fs ++ more ++ [("stamp",.int (if date then sec else sec%86400)),("fraction",.int fraction)])

def datetime (fs : Fields) : Result := do
  let v := Val.dict fs
  for (k,x) in fs do
    if !(datePart ++ timePart).contains k then throw ("unexpected argument: " ++ k)
    if x.kind != "int" then throw ("expected integer, found " ++ x.kind)
  let has := fun k => (fs.lookup k).isSome
  let date := datePart.any has
  let time := timePart.any has
  let h := field v "hour"
  let min := field v "minute"
  let sec := field v "second"
  let y := field v "year"
  let m := field v "month"
  let d := field v "day"
  if has "month" && (m < 1 || m > 12) then throw "month is invalid"
  if time && !timePart.all has then throw "time is incomplete"
  if h < 0 || h > 23 || min < 0 || min > 59 || sec < 0 || sec > 59 then throw "time is invalid"
  if date && !datePart.all has then throw "date is incomplete"
  if date && (d < 1 || d > ((months y)[(m-1).toNat]?.getD 0)) then throw "date is invalid"
  if !time && !date then throw "at least one of date or time must be fully specified"
  let days := if date then dayNo y m d else 0
  ofSeconds (days*86400 + h*3600 + min*60 + sec) date time

def today (ctx : Context) (named : Fields) : Result := do
  let env := (ctx.cfg.env.lookup "SOURCE_DATE_EPOCH").getD ""
  let raw := ctx.cfg.get "creation-timestamp" (ctx.cfg.get "--creation-timestamp" env)
  let some ts := raw.toInt? | throw "unable to get the current date"
  let off := field (.dict named) "offset"
  ofSeconds ((ts + off*3600)/86400*86400) true false

def hasDate (v : Val) := (v.get "year").kind == "int"
def hasTime (v : Val) := (v.get "hour").kind == "int"

def instant (v : Val) := field v "stamp" * billion + field v "fraction"

def shiftNs (v : Val) (ns : Int) : Result :=
  if hasTime v then
    let x := instant v + ns
    ofSeconds (x/billion) (hasDate v) true (x%billion)
  else
    ofSeconds (field v "stamp" + ns.tdiv (86400*billion)*86400) true false

def monthNames := "January February March April May June July August September October November December".splitOn " "
def dayNames := "Monday Tuesday Wednesday Thursday Friday Saturday Sunday".splitOn " "

def pad (s : String) (n : Nat) (c : Char := '0') :=
  String.ofList (List.replicate (n - s.length) c) ++ s

def formatPart (v : Val) (desc : String) (idx : Nat) : Except String String := do
  let parts := (desc.splitOn " ").filter (!·.isEmpty)
  let some k := parts.head? | throw ("expected component name at index " ++ toString idx)
  unless (datePart ++ timePart ++ ["weekday","ordinal","period","week_number","subsecond"]).contains k do
    throw ("invalid component name '" ++ k ++ "' at index " ++ toString idx)
  let time := timePart.contains k || k == "period" || k == "subsecond"
  unless (if time then hasTime v else hasDate v) do
    throw "failed to format datetime (insufficient information)"
  let num := fun (x : Int) (width : Nat) =>
    let s := toString x
    if parts.contains "padding:none" then s
    else pad s width (if parts.contains "padding:space" then ' ' else '0')
  let label := fun (name : String) => if parts.contains "repr:short" then (name.take 3).toString else name
  let day := field v "stamp" / 86400
  let thu := day + 4 - weekDay day
  let h := field v "hour"
  let n := field v k
  match k with
  | "year" =>
    let y := if parts.contains "base:iso_week" || parts.contains "iso_week_based:true" then yearOf thu else n
    if parts.contains "repr:last_two" then return num (y.natAbs%100) 2
    let sign := if y < 0 then "-" else if parts.contains "sign:mandatory" then "+" else ""
    return sign ++ num y.natAbs 4
  | "month" =>
    if parts.contains "repr:long" || parts.contains "repr:short" then
      return label (monthNames[(n-1).toNat]?.getD "")
    return num n 2
  | "weekday" =>
    if parts.contains "repr:monday" || parts.contains "repr:sunday" then
      let i := if parts.contains "repr:sunday" then n%7 else n-1
      return toString (if parts.contains "one_indexed:false" then i else i+1)
    return label (dayNames[(n-1).toNat]?.getD "")
  | "week_number" =>
    if parts.contains "repr:sunday" || parts.contains "repr:monday" then
      let i := if parts.contains "repr:sunday" then weekDay day%7 else weekDay day-1
      return num ((field v "ordinal"+6-i)/7) 2
    return num ((thu-jan (yearOf thu))/7+1) 2
  | "ordinal" => return num n 3
  | "hour" => return num (if parts.contains "repr:12" then (h-1)%12+1 else h) 2
  | "period" =>
    let s := if h < 12 then "AM" else "PM"
    return if parts.contains "case:lower" then s.toLower else s
  | "subsecond" =>
    let digits := (parts.find? (·.startsWith "digits:")).getD ""
    let f := pad (toString (field v "fraction")) 9
    if let some count := (digits.drop 7).toString.toNat? then return (f.take count).toString
    let trimmed := String.ofList ((f.toList.reverse.dropWhile (· == '0')).reverse)
    return if trimmed.isEmpty then "0" else trimmed
  | _ => return num n 2

def display (v : Val) (args : List Val) : Result := do
  let fmt := match args with
    | [.str s] => s
    | _ => String.intercalate " " ((if hasDate v then ["[year]-[month]-[day]"] else []) ++
        (if hasTime v then ["[hour]:[minute]:[second]"] else []))
  let mut out := ""
  let mut desc := ""
  let mut start : Option Nat := none
  let mut esc := false
  let mut idx := 0
  for c in fmt.toList do
    if let some i := start then
      if c == ']' then
        out := out ++ (← formatPart v desc (i+1))
        start := none
        desc := ""
      else desc := desc.push c
    else if esc then
      out := out.push c
      esc := false
    else if c == '\\' then esc := true
    else if c == '[' then start := some idx
    else out := out.push c
    idx := idx + c.utf8Size
  if let some i := start then throw ("missing closing bracket for bracket at index " ++ toString i)
  return .str out

-- Reusable short filler, cycled for long layout samples.
def lorem (n : Nat) : String := Id.run do
  if n == 0 then return ""
  let words := ("Lorem ipsum dolor sit amet, consectetur adipiscing elit, sed do eiusmod tempor " ++
    "incididunt ut labore et dolore magnam aliquam quaerat voluptatem. " ++
    "Ut enim aeque doleamus animo, cum corpore dolemus, fieri tamen permagna accessio potest, " ++
    "si aliquod aeternum et infinitum impendere malum nobis opinemur. " ++
    "Quod idem licet transferre in voluptatem, ut postea variari voluptas distinguique possit, " ++
    "augeri amplificarique non possit.").splitOn " "
  let s := String.intercalate " " ((List.range n).map fun i => words[i%words.length]?.getD "")
  if s.endsWith "." then return s
  if s.endsWith "," then return (s.dropEnd 1).toString ++ "."
  return s ++ "."

def roman (n : Nat) : String := Id.run do
  if n == 0 then return "N"
  let mut x := n
  let mut s := ""
  for (v,sym) in [(1000000,"M̅"),(500000,"D̅"),(100000,"C̅"),(50000,"L̅"),(10000,"X̅"),
      (5000,"V̅"),(4000,"I̅V̅"),(1000,"M"),(900,"CM"),(500,"D"),(400,"CD"),(100,"C"),
      (90,"XC"),(50,"L"),(40,"XL"),(10,"X"),(9,"IX"),(5,"V"),(4,"IV"),(1,"I")] do
    s := s ++ String.join (List.replicate (x/v) sym)
    x := x%v
  return s

def alpha (letters : String) (n : Nat) : String := Id.run do
  if n == 0 then return "-"
  let mut x := n
  let mut s := []
  let chars := letters.toList
  for _ in [:n] do
    if x == 0 then break
    s := (chars[(x-1)%chars.length]?.getD '-') :: s
    x := (x-1)/chars.length
  return String.ofList s

def alphabets : List (Char × String) :=
  [('a',"abcdefghijklmnopqrstuvwxyz"),('A',"ABCDEFGHIJKLMNOPQRSTUVWXYZ"),
   ('あ',"あいうえおかきくけこさしすせそたちつてとなにぬねのはひふへほまみむめもやゆよらりるれろわをん"),
   ('い',"いろはにほへとちりぬるをわかよたれそつねならむうゐのおくやまけふこえてあさきゆめみしゑひもせす"),
   ('ㄱ',"ㄱㄴㄷㄹㅁㅂㅅㅇㅈㅊㅋㅌㅍㅎ"),('가',"가나다라마바사아자차카타파하"),
   ('ক',"কখগঘঙচছজঝঞটঠডঢণতথদধনপফবভমযরলশষসহ")]

def glyph (s : String) (i : Nat) := ((s.toList[i]?).map String.singleton).getD ""

def greek (n : Nat) (upper : Bool) : String := Id.run do
  if n == 0 then return "𐆊"
  let abc := if upper then "ΑΒΓΔΕϚΖΗΘΙΚΛΜΝΞΟΠϞΡΣΤΥΦΧΨΩϠ" else "αβγδεϛζηθικλμνξοπϟρστυφχψωϡ"
  let mut s := String.join (List.replicate (n/9000) ("͵" ++ glyph abc 8))
  if n%9000 ≥ 1000 then s := s ++ "͵" ++ glyph abc (n%9000/1000-1)
  for i in [2,1,0] do
    let d := n/10^i%10
    if d > 0 then s := s ++ glyph abc (9*i+d-1)
  return s

def chinese (n : Nat) (upper : Bool) : String := Id.run do
  if n == 0 then return "零"
  let digits := if upper then "零壹贰叁肆伍陆柒捌玖" else "零一二三四五六七八九"
  let mut s := ""
  let mut zero := false
  for i in (List.range (toString n).length).reverse do
    let d := n/10^i%10
    if d != 0 then
      if zero then s := s ++ "零"
      if !(d == 1 && i%4 == 1 && s.isEmpty && !upper) then s := s ++ glyph digits d
      if i%4 != 0 then s := s ++ glyph (if upper then "拾佰仟" else "十百千") (i%4-1)
    zero := d == 0
    if i%4 == 0 && i > 0 && n/10^i%10000 != 0 then s := s ++ glyph "万亿兆京" (i/4-1)
  return s

def numeral (c : Char) (n : Nat) : String := Id.run do
  if let some abc := alphabets.lookup c then return alpha abc n
  if c == 'ア' || c == 'イ' then
    let abc := (alphabets.lookup (if c == 'ア' then 'あ' else 'い')).getD ""
    return alpha (abc.map fun a => Char.ofNat (a.toNat+96)) n
  match c with
  | 'I' => return roman n
  | 'i' => return (roman n).toLower
  | 'α' | 'Α' => return greek n (c == 'Α')
  | '一' | '壹' => return chinese n (c == '壹')
  | '*' =>
    if n == 0 then return "-"
    return String.join (List.replicate ((n+5)/6) (glyph "*†‡§¶‖" ((n-1)%6)))
  | '①' =>
    if n == 0 then return "⓪"
    if n > 50 then return toString n
    let start := if n ≤ 20 then '①'.toNat-1 else if n ≤ 35 then '㉑'.toNat-21 else '㊱'.toNat-36
    return String.singleton (Char.ofNat (start+n))
  | '⓵' =>
    if n == 0 || n > 10 then return toString n
    return String.singleton (Char.ofNat ('⓵'.toNat+n-1))
  | _ => return (toString n).map fun a => Char.ofNat (c.toNat-1+(a.toNat-'0'.toNat))

def numbering (pat : String) (nums : List Val) : Result := do
  let mut pieces : List (String × Char) := []
  let mut lit := ""
  for c in pat.toList do
    if "1Ii*αΑ一壹アイ①⓵١۱१১".contains c || (alphabets.lookup c).isSome then
      pieces := (lit,c) :: pieces
      lit := ""
    else lit := lit.push c
  let (pre,last) :: _ := pieces | throw "invalid numbering pattern"
  let mut rest := pieces.reverse
  let mut out := ""
  for v in nums do
    let .int i := v | throw ("expected integer, found " ++ v.kind)
    if i < 0 then throw "number must be at least zero"
    let (p,c) := rest.headD ((if pre.isEmpty then lit else pre),last)
    if (c == '*' && i > 6000000) || (c == 'α' || c == 'Α') && i > 9000000000 ||
        (c == 'I' || c == 'i') && i > 1000000000000 then throw "number too large"
    out := out ++ p ++ numeral c i.toNat
    rest := rest.drop 1
  return .str (out ++ lit)

-- Fixed-point integer coefficient and explicit scale preserve trailing fractional zeros.
def decLimit : Nat := 79228162514264337593543950335

def makeDec (n : Int) (scale : Nat) : Result := do
  if scale > 28 || n.natAbs > decLimit then throw "decimal number too large"
  let digits := pad (toString n.natAbs) (scale+1)
  let body := if scale == 0 then digits
    else (digits.dropEnd scale).toString ++ "." ++ (digits.takeEnd scale).toString
  let s := (if n < 0 then "-" else "") ++ body
  return .obj "decimal" ("decimal(\"" ++ s ++ "\")")
    [("coefficient",.int n),("scale",.int scale),("display",.str s)]

def stripZeros (x : Int) (s : Nat) (floorScale : Nat := 0) : Result := Id.run do
  let mut n := x
  let mut k := s
  for _ in [:s-floorScale] do
    if n%10 != 0 then break
    n := n / 10
    k := k-1
  return makeDec n k

def parseDec (raw : String) : Result := do
    let neg := raw.startsWith "-"
    let s := if neg || raw.startsWith "+" then (raw.drop 1).toString else raw
    let parts := s.splitOn "."
    let digits := String.join parts
    if parts.length > 2 || digits.length > 100 then throw "invalid decimal number"
    let some n := digits.toNat? | throw "invalid decimal number"
    makeDec (if neg then -(Int.ofNat n) else n) (parts[1]?.getD "").length

def decimal (v : Val) : Result := do
  match v with
  | .obj "decimal" .. => return v
  | .int n => makeDec n 0
  | .bool b => makeDec (if b then 1 else 0) 0
  | .float f =>
    if !f.isFinite then throw "cannot convert non-finite float to decimal"
    let x ← parseDec (toString f)
    stripZeros (field x "coefficient") (field x "scale").toNat
  | .str raw => parseDec raw
  | _ => throw ("cannot convert " ++ v.kind ++ " to decimal")

def coefficient (v : Val) : Int :=
  if v.kind == "int" then integer v else field v "coefficient"

def scaleOf (v : Val) := (field v "scale").toNat

def decOp (op : String) (a b : Val) : Option Result := Id.run do
  let x := coefficient a
  let y := coefficient b
  let i := scaleOf a
  let j := scaleOf b
  let k := max i j
  let u := x*10^(k-i)
  let v := y*10^(k-j)
  match op with
  | "+" => return some (makeDec (u+v) k)
  | "-" => return some (makeDec (u-v) k)
  | "*" => return some (makeDec (x*y) (i+j))
  | "/" =>
    if v == 0 then return some (.error "cannot divide by zero")
    for l in (List.range 29).reverse do
      let m := u.natAbs*10^l
      let q := m/v.natAbs
      let r := m%v.natAbs*2
      let rounded := if r > v.natAbs || (r == v.natAbs && q%2 == 1) then q+1 else q
      if rounded ≤ decLimit then
        let z := if u*v < 0 then -(Int.ofNat rounded) else (rounded : Int)
        return some (stripZeros z l (i-j))
    return some (.error "decimal number too large")
  | _ => return ordering op (compare u v)

def builtin (ctx : Context) (name : String) (args : List Val) (named : Fields) : Option Result :=
  match name, args with
  | "version", _ => some (version args)
  | "sys.version", _ => some (version [.int 0,.int 14,.int 2])
  | "datetime", [] => some (datetime named)
  | "datetime.today", [] => some (today ctx named)
  | "duration", [] => some (makeDuration named)
  | "numbering", .str pat :: nums => some (numbering pat nums)
  | "lorem", [.int n] =>
    if n < 0 then some (.error "number must be at least zero")
    else if n > 1000000 then some (.error "number too large")
    else some (.ok (.str (lorem n.toNat)))
  | "decimal", [v] => some (decimal v)
  | "array", [v@(.obj "version" ..)] => some (.ok (v.get "components"))
  | "str", [v@(.obj "version" ..)] | "str", [v@(.obj "decimal" ..)] => some (.ok (v.get "display"))
  | "int", [v@(.obj "decimal" ..)] =>
    some (.ok (.int ((coefficient v).tdiv (10^scaleOf v))))
  | "float", [v@(.obj "decimal" ..)] =>
    some (.ok (.float (Float.ofInt (coefficient v) / Float.ofInt (10^scaleOf v))))
  | _, _ => none

def method (v : Val) (name : String) (args : List Val) (_named : Fields) : Option Result :=
  match v.kind, name, args with
  | "datetime", "display", _ => some (display v args)
  | "datetime", k, [] =>
    if (datePart ++ timePart ++ ["weekday","ordinal"]).contains k then some (.ok (v.get k)) else none
  | "duration", k, [] =>
    (units.lookup k).map fun t => .ok (.float (Float.ofInt (field v "ns") / Float.ofInt (t*billion)))
  | "version", "at", [.int i] => some (.ok (component v i))
  | _, _, _ => none

def scaledDuration (x : Float) : Result := do
  if !x.isFinite || x.abs ≥ 9.223372036854776e27 then throw "duration out of range"
  let sec := (x.abs / 1e9).floor
  let n := sec.toUInt64.toNat * 1000000000 + (x.abs - sec * 1e9 + 0.5).toUInt64.toNat
  return nanos (if x < 0 then -(Int.ofNat n) else n)

def binary (op : String) (a b : Val) : Option Result :=
  let t := field a "ns"
  let u := field b "ns"
  match a.kind, b.kind with
  | "version", "version" => ordering op (compare (versionKey a) (versionKey b))
  | "datetime", "datetime" =>
    let x := instant a
    let y := instant b
    if hasDate a != hasDate b || hasTime a != hasTime b then
      match op with
      | "==" | "!=" => some (.ok (.bool (op == "!=")))
      | "-" => some (.error "cannot subtract incompatible datetimes")
      | _ => none
    else if op == "-" then some (.ok (nanos (x-y)))
    else ordering op (compare x y)
  | "datetime", "duration" =>
    if op == "+" then some (shiftNs a u)
    else if op == "-" then some (shiftNs a (-u)) else none
  | "duration", "datetime" => if op == "+" then some (shiftNs b t) else none
  | "duration", "duration" =>
    match op with
    | "+" => some (.ok (nanos (t+u)))
    | "-" => some (.ok (nanos (t-u)))
    | "/" => some (.ok (.float (Float.ofInt t / Float.ofInt u)))
    | _ => ordering op (compare t u)
  | "float", "duration" => if op == "*" then some (scaledDuration (a.num * Float.ofInt u)) else none
  | "duration", "float" =>
    match op with
    | "*" => some (scaledDuration (Float.ofInt t * b.num))
    | "/" => some (scaledDuration (Float.ofInt t / b.num))
    | _ => none
  | "duration", "int" =>
    match op with
    | "*" => some (.ok (nanos (t*integer b)))
    | "/" => if integer b == 0 then some (.error "cannot divide by zero")
             else some (.ok (nanos (t.tdiv (integer b))))
    | _ => none
  | "int", "duration" => if op == "*" then some (.ok (nanos (integer a*u))) else none
  | "decimal", "decimal" | "decimal", "int" | "int", "decimal" => decOp op a b
  | _, _ => none

end Ty.Extras

