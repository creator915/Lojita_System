import Q.Core
import Q.Value
namespace Q.DateMath
open Q.Core Q.Value

private def nan : Float := 0 / 0
private def inf : Float := 1 / 0
private def tz (x : Float) := if x < 0 then x.ceil else x.floor
private def whole (x : Float) : Int :=
  let n := Int.ofNat x.abs.toUInt64.toNat
  if x < 0 then -n else n

def mathProps : List (String × Val) :=
  [("E", .num 2.718281828459045), ("PI", .num 3.141592653589793),
   ("LN2", .num 0.6931471805599453), ("LN10", .num 2.302585092994046),
   ("LOG2E", .num 1.4426950408889634), ("LOG10E", .num 0.4342944819032518),
   ("SQRT2", .num 1.4142135623730951), ("SQRT1_2", .num 0.7071067811865476)] ++
  ("min max abs floor ceil round trunc sign sqrt cbrt pow sin cos tan asin acos atan atan2 sinh cosh tanh asinh acosh atanh exp expm1 log log1p log10 log2 hypot fround imul clz32 random".splitOn " ").map
    (fun k => (k, .native ("Math." ++ k)))

private def word (x : Float) : Int :=
  if !x.isFinite || x.abs >= 19342813113834066795298816 then 0
  else whole (x - (x / 4294967296 |> tz) * 4294967296) % 4294967296

private def extreme (low : Bool) (a b : Float) :=
  if a.isNaN || b.isNaN then nan
  else if a == b then
    if a == 0 && ((1 / a < 0) == low) then a else b
  else if (a < b) == low then a else b

def mathCall (name : String) (args : List Val) : M Val := do
  if name == "random" then
    let s ← get
    let seed := match (s.heap[0]?.getD default).extra.head? with
      | some (.num x) => x.toUInt64.toNat
      | _ => s.now
    let n := (seed * 25214903917 + 11) % 281474976710656
    modify fun t => {t with heap := t.heap.modify 0 fun o => {o with extra := [natV n]}}
    return .num (Float.ofNat n / 281474976710656)
  if ["min","max","hypot"].contains name then
    let xs ← args.mapM num
    if name != "hypot" then
      return .num (xs.foldl (extreme (name == "min")) (if name == "min" then inf else -inf))
    if xs.any (·.isInf) then return .num inf
    let m := (xs.map Float.abs).foldl (extreme false) 0
    if m == 0 then return .num 0
    return .num (m * (xs.foldl (fun a v => a + (v/m)*(v/m)) (0 : Float)).sqrt)
  let x ← num (arg args)
  let y ← if ["atan2","pow","imul"].contains name then num (arg args 1) else pure 0
  let z : Float := match name with
    | "abs" => x.abs
    | "ceil" => x.ceil
    | "floor" => x.floor
    | "trunc" => tz x
    | "round" => if x.floor == x then x else if x.ceil - x <= 0.5 then x.ceil else x.floor
    | "sign" => if x < 0 then -1 else if x > 0 then 1 else x
    | "sqrt" => x.sqrt
    | "cbrt" => x.cbrt
    | "pow" => if y.isNaN || (x.abs == 1 && y.isInf) then nan else x.pow y
    | "atan2" => x.atan2 y
    | "sin" => x.sin
    | "cos" => x.cos
    | "tan" => x.tan
    | "asin" => x.asin
    | "acos" => x.acos
    | "atan" => x.atan
    | "sinh" => x.sinh
    | "cosh" => x.cosh
    | "tanh" => x.tanh
    | "asinh" => x.asinh
    | "acosh" => x.acosh
    | "atanh" => x.atanh
    | "exp" => x.exp
    | "log" => x.log
    | "log10" => x.log10
    | "log2" => x.log2
    | "expm1" => if x.abs < 0.5 then 2 * (x/2).exp * (x/2).sinh else x.exp - 1
    | "log1p" => if x.abs < 0.5 then 2 * (x/(2+x)).atanh else (1+x).log
    | "fround" => x.toFloat32.toFloat
    | "imul" => Float.ofInt ((word x * word y + 2147483648) % 4294967296 - 2147483648)
    | "clz32" => Float.ofNat (32 - (word x).toNat.log2.succ + (if word x == 0 then 1 else 0))
    | _ => nan
  return .num z

-- Calendar arithmetic in March-based 400 year eras (floor division).
private def clip (x : Float) : Float :=
  if x.abs <= 8640000000000000 then tz x + 0 else nan

private def compose (v : Array Int) : Float :=
  let m := v[1]! - 2
  let y := v[0]! + m / 12
  let d := 365*y + y/4 - y/100 + y/400 + (153*(m%12)+2)/5 + v[2]! - 719469
  clip (Float.ofInt ((((d*24 + v[3]!)*60 + v[4]!)*60 + v[5]!)*1000 + v[6]!))

private def parts (x : Float) : Array Int :=
  let t := whole x
  let d := t / 86400000 + 719468
  let r := d % 146097
  let a := (r - r/1460 + r/36524 - r/146096) / 365
  let b := r - (365*a + a/4 - a/100)
  let m := (5*b + 2)/153
  #[d/146097*400 + a + (m+2)/12, (m+2)%12, b - (153*m+2)/5 + 1,
    t/3600000%24, t/60000%60, t/1000%60, t%1000, (d-719464)%7]

private def pad (n : Int) (width := 2) :=
  let s := toString n.natAbs
  String.ofList (List.replicate (width - s.length) '0') ++ s

private def months := "Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec".splitOn " "
private def formatDate (name : String) (ms : Float) : String := Id.run do
  if !ms.isFinite then return "Invalid Date"
  let v := parts ms
  let y := v[0]!
  let yr := (if y < 0 then "-" else "") ++ pad y 4
  let mo := pad (v[1]! + 1)
  let day := pad v[2]!
  let sec := ":" ++ pad v[4]! ++ ":" ++ pad v[5]!
  let clock := pad v[3]! ++ sec
  if name == "toISOString" then
    let ext := if y < 0 then "-" ++ pad y 6 else if y > 9999 then "+" ++ pad y 6 else yr
    return ext ++ "-" ++ mo ++ "-" ++ day ++ "T" ++ clock ++ "." ++ pad v[6]! 3 ++ "Z"
  if name.startsWith "toLocale" then
    let datePart := mo ++ "/" ++ day ++ "/" ++ yr
    let timePart := pad ((v[3]!+11)%12+1) ++ sec ++ (if v[3]! < 12 then " AM" else " PM")
    return if name == "toLocaleDateString" then datePart else if name == "toLocaleTimeString" then timePart else datePart ++ ", " ++ timePart
  let week := #["Sun","Mon","Tue","Wed","Thu","Fri","Sat"][v[7]!.toNat]!
  let month := months[v[1]!.toNat]!
  if name == "toUTCString" || name == "toGMTString" then
    return week ++ ", " ++ day ++ " " ++ month ++ " " ++ yr ++ " " ++ clock ++ " GMT"
  let d := week ++ " " ++ month ++ " " ++ day ++ " " ++ yr
  let t := clock ++ " GMT+0000"
  return if name == "toDateString" then d else if name == "toTimeString" then t else d ++ " " ++ t

def iso (ms : Float) : String := formatDate "toISOString" ms

private def digits (s : String) : Option Int := do
  return Int.ofNat (← s.toNat?)

private def parseClock (raw : String) : Option (Array Int) := do
  let s := ((raw.replace "GMT" "").replace "UTC" "").trimAscii.toString
  let ps := (s.replace "-" "+").splitOn "+"
  guard (ps.length <= 2)
  let mut off : Int := 0
  if let some z := ps[1]? then
    let zs := z.replace ":" ""
    guard (zs.length == 4)
    let zh ← digits (zs.take 2).toString
    let zm ← digits (zs.drop 2).toString
    guard (zh < 24 && zm < 60)
    off := (zh * 60 + zm) * (if s.contains '-' then -1 else 1)
  let time := ps[0]!.trimAscii.toString
  if time == "" then return #[0,-off,0,0]
  let ts := time.splitOn ":"
  guard (ts.length == 2 || ts.length == 3)
  let h ← digits ts[0]!
  let m ← digits ts[1]!
  let ss := (ts[2]?.getD "0").splitOn "."
  let sec ← digits ss[0]!
  let frac := ss[1]?.getD "0"
  guard (ss.length <= 2 && !frac.isEmpty && frac.toList.all Char.isDigit)
  let ms ← digits ((frac ++ "00").take 3).toString
  guard (m < 60 && sec < 60 && (h < 24 || (h == 24 && m+sec+ms == 0)))
  return #[h,m-off,sec,ms]

private def parseDate (raw : String) : Option Float := do
  let s := raw.trimAscii.toString
  let s := if s.endsWith "Z" || s.endsWith "z" then (s.dropEnd 1).toString else s
  let mut fields := ((s.replace "," "").splitOn " ").filter (· != "")
  let mut y : Int := 0
  let mut m : Int := 1
  let mut d : Int := 1
  let mut time := ""
  if months.any (fun mon => fields.contains mon) then
    if ["Sun","Mon","Tue","Wed","Thu","Fri","Sat"].contains fields.head! then
      fields := fields.drop 1
    let a ← fields[0]?
    let b ← fields[1]?
    let first := months.contains a
    m := Int.ofNat (months.idxOf (if first then a else b)) + 1
    d ← digits (if first then b else a)
    y ← (← fields[2]?).toInt?
    time := String.intercalate " " (fields.drop 3)
  else
    let ps := (((s.replace "T" " ").replace "t" " ").splitOn " ")
    let datePart := ps[0]!
    let neg := datePart.startsWith "-"
    let signed := neg || datePart.startsWith "+"
    let ds := ((if signed then (datePart.drop 1).toString else datePart).replace "/" "-").splitOn "-"
    guard (ds.length <= 3 && (!signed || ds[0]!.length == 6))
    y ← digits ds[0]!
    if neg then
      guard (y != 0)
      y := -y
    m ← digits (ds[1]?.getD "1")
    d ← digits (ds[2]?.getD "1")
    if !signed && ds[0]!.length <= 2 then
      if y >= 1 && y <= 12 then
        let last := if ds.length < 3 then 2001 else d
        d := m
        m := y
        y := last
      else guard (y == 0 || y >= 32)
      if y < 100 then y := y + (if y < 50 then 2000 else 1900)
    time := String.intercalate " " (ps.drop 1)
    guard (ps.length == 1 || time != "")
  guard (m >= 1 && m <= 12 && d >= 1 && d <= 31)
  return compose (#[y,m-1,d] ++ (← parseClock time))

private def adjust (v : Array Int) :=
  if v[0]! >= 0 && v[0]! < 100 then v.set! 0 (v[0]!+1900) else v

private def update (base : Array Int) (start count : Nat) (args : List Val)
    (legacy : Bool) (valid := true) : M Float := do
  let mut v := base
  let mut ok := valid
  for j in [:min count (max 1 args.length)] do
    let n ← num (arg args j)
    if !n.isFinite || n.abs > 1.8e19 then ok := false
    else v := v.set! (start+j) (whole n)
  if !ok then return nan
  return compose (if legacy then adjust v else v)

private def utc (args : List Val) := update #[0,0,1,0,0,0,0] 0 7 args true

private def single (v : Val) : M Float := do
  let o ← obj v
  if o.kind == "Date" then
    if let .num n := o.data then return n
  if o.kind == "String" || o.kind == "Array" then return (parseDate (← str v)).getD nan
  return clip (← num v)

def date (args : List Val) (ctor : Bool) : M Val := do
  let now := Float.ofNat (← get).now
  if !ctor then return .str (formatDate "toString" now)
  let t ← match args with
    | [] => pure now
    | [.str s] => pure ((parseDate s).getD nan)
    | [v] => single v
    | _ => utc args
  alloc {kind := "Date", data := .num t}

private def units := ["FullYear","Month","Date","Hours","Minutes","Seconds","Milliseconds"]
def dateMethods : List String :=
  ["toString","toISOString","toUTCString","toGMTString","toJSON","toLocaleString",
   "toDateString","toTimeString","toLocaleDateString","toLocaleTimeString","valueOf",
   "getTime","setTime","getYear","setYear","getTimezoneOffset","getDay","getUTCDay"] ++
  ["get","getUTC","set","setUTC"].flatMap (fun p => units.map (p ++ ·))

def dateCall (name : String) (recv : Val) (args : List Val) : M Val := do
  if name == "now" then return natV (← get).now
  if name == "UTC" then return .num (← utc args)
  if name == "parse" then return .num ((parseDate (← str (arg args))).getD nan)
  let o ← obj recv
  if o.kind != "Date" then return ← typeErr "not a Date object"
  let .num t := o.data | return ← typeErr "not a Date object"
  if name == "getTime" || name == "valueOf" then return .num t
  if name == "toJSON" then return if t.isFinite then .str (iso t) else .null
  if name == "toISOString" && !t.isFinite then return ← rangeErr "invalid date"
  if name.startsWith "to" then return .str (formatDate name t)
  let v := parts (if t.isFinite then t else 0)
  let unit := ((name.drop 3).toString.replace "UTC" "")
  let i := if unit == "Year" then 0 else units.idxOf unit
  if name.startsWith "get" then
    if !t.isFinite then return .num nan
    if unit == "TimezoneOffset" then return .num 0
    if unit == "Year" then return intV (v[0]! - 1900)
    return intV v[i]!
  let x ← if name == "setTime" then do pure (clip (← num (arg args)))
    else update v i (if unit == "Year" then 1 else (if i < 3 then 3 else 7) - i) args (unit == "Year") (t.isFinite || i == 0)
  changeObj recv fun a => {a with data := .num x}
  return .num x
end Q.DateMath
