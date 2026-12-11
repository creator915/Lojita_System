import Std.Data.HashSet.Basic
import Yq.Types
import Yq.Expr
namespace Yq.Builtins
open Yq.Types Yq.Expr

private def emit (input : Item) (v : Val) : Results := .ok [{ input with v }]
private def emitMany (input : Item) (vs : List Val) : Results :=
  .ok (vs.map fun v => { input with v })

-- Decimal coefficients keep integer arithmetic exact (including integers beyond 2^53).
private structure Decimal where
  mant : Int
  scale : Nat
  deriving Inhabited

private def zeros (n : Nat) : String := String.ofList (List.replicate n '0')

private def digitOf (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if c.toLower >= 'a' && c.toLower <= 'f' then 10 + c.toLower.toNat - 'a'.toNat
  else 16

private def digitsRadix (radix : Nat) (ds : List Char) : Option Nat :=
  if ds.isEmpty then none else
    ds.foldlM (fun n c => if digitOf c < radix then some (radix*n + digitOf c) else none) 0

private def unsignedDigits (s : String) : Bool × List Char :=
  match s.toList with
  | '-'::rest => (true,rest)
  | '+'::rest => (false,rest)
  | cs => (false,cs)

private def basePrefix (cs : List Char) : Nat × String :=
  match cs with
  | '0'::c::_ =>
    match c.toLower with
    | 'x' => (16,String.ofList ['0',c])
    | 'o' => (8,String.ofList ['0',c])
    | 'b' => (2,String.ofList ['0',c])
    | _ => if cs.all (fun k => k == '_' || digitOf k < 8) then (8,"0") else (10,"")
  | _ => (10,"")

private def validDigits (radix : Nat) (start : Bool) : List Char → Bool
  | [] => true
  | '_'::cs => start && (cs.head?.any (fun c => digitOf c < radix)) && validDigits radix false cs
  | c::cs => digitOf c < radix && validDigits radix true cs

private def intValue? (s : String) : Option Int := do
  let (negative,cs) := unsignedDigits s
  let (radix,pre) := basePrefix cs
  let rest := cs.drop pre.length
  if !validDigits radix (!pre.isEmpty) rest then none else
    let n ← digitsRadix radix (rest.filter (· != '_'))
    return if negative then -Int.ofNat n else Int.ofNat n

private def baseIntText (like : String) (n : Int) : String := Id.run do
  let (_,cs) := unsignedDigits like
  let (radix,pre) := basePrefix cs
  if radix == 10 then return toString n
  let table := (if pre == "0X" then "0123456789ABCDEF" else "0123456789abcdef").toList.toArray
  let rec digits : Nat → Nat → List Char → List Char
    | 0, _, acc => acc
    | fuel+1, u, acc =>
      let ds := table[u%radix]?.getD '0' :: acc
      if u < radix then ds else digits fuel (u/radix) ds
  let sign := if n < 0 then "-" else ""
  return sign ++ (if n == 0 && pre == "0" then "" else pre) ++
    String.ofList (digits (n.natAbs.log2+1) n.natAbs [])

private def decimalSeparators (prevDigit : Bool) : List Char → Bool
  | [] => true
  | '_'::tl => prevDigit && (tl.head?.any Char.isDigit) && decimalSeparators false tl
  | c::tl => decimalSeparators c.isDigit tl

private def decimal? (s : String) : Option Decimal := do
  if s.contains '_' then
    let (_,digits) := unsignedDigits s
    let (base,pre) := basePrefix digits
    let ok := if pre.isEmpty then decimalSeparators false digits else validDigits base true (digits.drop pre.length)
    if !ok then failure
  let cs := s.toList.filter (· != '_')
  let (neg, cs) := match cs with
    | '-' :: t => (true,t)
    | '+' :: t => (false,t)
    | _ => (false,cs)
  let signed := fun (v : Nat) => if neg then -(Int.ofNat v) else (Int.ofNat v)
  let rad := match cs with
    | '0' :: c :: _ => if c.toLower == 'x' then 16 else if c.toLower == 'o' then 8
                       else if c.toLower == 'b' then 2 else 0
    | _ => 0
  if rad > 0 then
    return ⟨signed (← digitsRadix rad (cs.drop 2)), 0⟩
  let parts := (String.ofList cs).toLower.splitOn "e"
  let e ← match parts with
    | [_] => some (0 : Int)
    | [_, es] => (if es.startsWith "+" then (es.drop 1).toString else es).toInt?
    | _ => none
  if e.natAbs > 4096 then none else
    let (ds, scale) ← match (parts.headD "").splitOn "." with
      | [whole] => some (whole.toList, 0)
      | [whole, frac] => some (whole.toList ++ frac.toList, frac.length)
      | _ => none
    let coeff := signed (← digitsRadix 10 ds)
    let sc := (Int.ofNat scale) - e
    if sc < 0 then return ⟨coeff * 10^sc.natAbs, 0⟩
    else return ⟨coeff, sc.toNat⟩

private def normalizeDecimal (n : Int) : Nat → Decimal
  | 0 => ⟨n, 0⟩
  | k+1 => if n % 10 == 0 then normalizeDecimal (n / 10) k else ⟨n, k+1⟩

private def decimalText (d : Decimal) : String := Id.run do
  let ⟨n, sc⟩ := normalizeDecimal d.mant d.scale
  if sc == 0 then return toString n
  let mag := toString n.natAbs
  let padded := zeros (sc+1 - mag.length) ++ mag
  let p := padded.length-sc
  return (if n < 0 then "-" else "") ++ (padded.take p).toString ++ "." ++ (padded.drop p).toString

private def customTag (v : Val) := !v.ann.tag.isEmpty && !v.tag.startsWith "!!"

private def effectiveTag (v : Val) : String :=
  if !customTag v then v.tag else
  match v with
  | .scalar s _ => if s.isEmpty then "!!str" else (plain s).tag
  | .seq .. => "!!seq"
  | .obj .. => "!!map"

private def numeric (v : Val) := effectiveTag v == "!!int" || effectiveTag v == "!!float"
private def textVal (v : Val) := v.kind == "scalar" && effectiveTag v == "!!str"

-- Round a positive rational to an IEEE-754 binary64 significand. Decimal
-- input is decoded once, so 0.1 + 0.2 does not silently become decimal 0.3.
private def roundRatio (p q : Nat) : Nat :=
  let n := p / q
  let rem2 := 2 * (p % q)
  if rem2 > q || (rem2 == q && n % 2 == 1) then n+1 else n

private def radixScale (base : Nat) (p q : Nat) (e : Int) : Nat × Nat :=
  if e < 0 then (p, q * base^e.natAbs) else (p * base^e.toNat, q)

private def floatMagnitude (p q : Nat) : Nat := Id.run do
  if p == 0 then return 0
  let expGuess := Int.ofNat p.log2 - Int.ofNat q.log2
  let (u,v) := radixScale 2 p q (-expGuess)
  let e := if u < v then expGuess-1 else expGuess
  if e > 1023 then return 2047*2^52
  if e < -1022 then return roundRatio (p * 2^1074) q
  let (h,k) := radixScale 2 p q (52-e)
  let sig := roundRatio h k
  -- A carry out of the 53-bit significand increments the exponent here too.
  return ((e+1022).toNat * 2^52) + sig

private def floatFromDecimal (d : Decimal) (negZero : Bool) : Float :=
  let sign := if d.mant < 0 || (d.mant == 0 && negZero) then 2^63 else 0
  Float.ofBits (sign + floatMagnitude d.mant.natAbs (10^d.scale)).toUInt64

private def floatOfText? (s : String) : Option Float := do
  match s.toLower with
  | ".inf" | "inf" | "+.inf" | "+inf" | "infinity" | "+infinity" => return Float.ofBits (2047*2^52)
  | "-.inf" | "-inf" | "-infinity" => return Float.ofBits (2^63 + 2047*2^52)
  | ".nan" | "nan" => return Float.ofBits (2047*2^52 + 2^51)
  | _ => return floatFromDecimal (← decimal? s) (s.startsWith "-")

private def magnitudeRatio (mag : Nat) : Nat × Nat :=
  let exp := mag / 2^52
  let frac := mag % 2^52
  if exp == 0 then (frac, 2^1074)
  else radixScale 2 (2^52 + frac) 1 (Int.ofNat exp - 1075)

-- Search decimal precisions in ascending order. At each precision the nearest
-- coefficient, or its neighbour at an asymmetric rounding boundary, must work
-- if any coefficient works. Binary64 needs at most 17 significant digits.
private def shortDecimal (mag : Nat) : Nat × Int := Id.run do
  let (p,q) := magnitudeRatio mag
  let e := Int.ofNat (toString p).length - Int.ofNat (toString q).length
  let (u,v) := radixScale 10 p q (-e)
  let order := if u < v then e-1 else e
  for digits in List.range 17 do
    let shift := order - Int.ofNat digits
    let (top,bot) := radixScale 10 p q (-shift)
    let n := roundRatio top bot
    for coeff in [n,n-1,n+1] do
      let (x,y) := radixScale 10 coeff 1 shift
      if floatMagnitude x y == mag then return (coeff,shift)
  let shift := order - 16
  let (h,k) := radixScale 10 p q (-shift)
  return (roundRatio h k, shift)

private def floatText (f : Float) : String := Id.run do
  let bits := f.toBits.toNat
  let neg := bits >= 2^63
  let mag := bits % 2^63
  let sign := if neg then "-" else ""
  if mag == 0 then return sign ++ "0"
  if mag >= 2047*2^52 then
    return if mag > 2047*2^52 then "NaN" else if neg then "-Inf" else "+Inf"
  let (n,k) := shortDecimal mag
  if k < 0 then return sign ++ decimalText ⟨Int.ofNat n,k.natAbs⟩
  return sign ++ toString n ++ zeros k.toNat

private def floatValue? (v : Val) : Option Float := do
  if effectiveTag v == "!!int" then
    return floatFromDecimal ⟨← intValue? v.text,0⟩ (v.text.startsWith "-")
  else floatOfText? v.text

private def arithmetic (op : String) (a b : Val) : Except String Val := do
  let mk := fun (s tag : String) => Val.scalar s {a.ann with tag := if customTag a then a.tag else tag}
  if effectiveTag a == "!!int" && effectiveTag b == "!!int" && op != "/" then
    let some x := intValue? a.text | throw ("invalid integer " ++ a.text)
    let some y := intValue? b.text | throw ("invalid integer " ++ b.text)
    let z : Int ← match op with
      | "+" => pure (x+y)
      | "-" => pure (x-y)
      | "*" => pure (x*y)
      | "%" => if y == 0 then throw "cannot modulo by 0" else pure (Int.tmod x y)
      | _ => throw ("unknown arithmetic operation: " ++ op)
    return mk (baseIntText a.text z) "!!int"
  let some x := floatValue? a | throw ("invalid number " ++ a.text)
  let some y := floatValue? b | throw ("invalid number " ++ b.text)
  let z : Float ← match op with
    | "+" => pure (x + y)
    | "-" => pure (x - y)
    | "*" => pure (x * y)
    | "/" => pure (x / y)
    | "%" =>
      if y == 0 then throw "cannot modulo by 0"
      let q := x / y
      pure (x - (if q < 0 then q.ceil else q.floor) * y)
    | _ => throw ("unknown arithmetic operation: " ++ op)
  return mk (floatText z) "!!float"

private def numCmp? (a b : Val) : Option Ordering := do
  if !numeric a || !numeric b then none
  else if effectiveTag a == "!!int" && effectiveTag b == "!!int" then
    return compare (← intValue? a.text) (← intValue? b.text)
  else
    let x ← floatValue? a
    let y ← floatValue? b
    if x.isNaN || y.isNaN then none
    else return if x < y then .lt else if x > y then .gt else .eq

private def rank (v : Val) : Nat :=
  match effectiveTag v with
  | "!!null" => 0
  | "!!bool" => if truth v then 2 else 1
  | "!!int" | "!!float" => 3
  | _ => match v with
         | .scalar .. => 4
         | .seq .. => 5
         | .obj .. => 6

private def lexOrder {α : Type} (cmp : α → α → Ordering) : List α → List α → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | x::xs, y::ys => match cmp x y with
                     | .eq => lexOrder cmp xs ys
                     | r => r

private def valOrderAux : Nat → Val → Val → Ordering
  | 0, _, _ => .eq
  | n+1, a, b =>
    if rank a != rank b then compare (rank a) (rank b) else
    match a, b with
    | .seq xs _, .seq ys _ => lexOrder (valOrderAux n) xs ys
    | .obj xs _, .obj ys _ =>
      let leK := fun (x y : Val × Val) => valOrderAux n x.1 y.1 != .gt
      let xx := xs.mergeSort leK
      let yy := ys.mergeSort leK
      match lexOrder (valOrderAux n) (xx.map Prod.fst) (yy.map Prod.fst) with
      | .eq => lexOrder (valOrderAux n) (xx.map Prod.snd) (yy.map Prod.snd)
      | o => o
    | _, _ => if rank a < 3 then .eq else (numCmp? a b).getD (compare a.text b.text)

private def valOrder := valOrderAux 512

-- Compare keys as values; update in place to retain the order of the left mapping.
private def upsertKey (xs : List (Val × Val)) (k v : Val)
    (both : Val → Val → Val) (allowNew : Bool) : List (Val × Val) :=
  match xs with
  | [] => if allowNew then [(k,v)] else []
  | (a,b)::rest => if valEq k a then (a, both b v) :: rest else (a,b) :: upsertKey rest k v both allowNew

private def mergeVal (flags : String) : Nat → Val → Val → Val
  | 0, a, b => if flags.contains 'n' then a else b
  | n+1, a, b =>
    match a, b with
    | .obj xs m, .obj ys m' =>
      let zs := ys.foldl (fun acc (k,v) =>
        if acc.any (fun p => valEq p.1 k) then upsertKey acc k v (mergeVal flags n) true
        else if flags.contains '?' then acc else
          let newV := match v with
            | .obj (_ :: _) a => mergeVal flags n (.obj [] {a with style := "", line := ""}) v
            | _ => v
          acc ++ [(k,newV)]) xs
      let style := if xs.isEmpty && !ys.isEmpty then "" else if m.style.isEmpty then m'.style else m.style
      let m := {m with style}
      .obj zs (if flags.contains 'c' then {m with tag := m'.tag} else m)
    | .seq xs m, .seq ys m' =>
      let style := if xs.isEmpty && (flags.contains 'd' || flags.contains '+') then "" else if m.style.isEmpty then m'.style else m.style
      let a' := {m with style, tag := if flags.contains 'c' then m'.tag else m.tag}
      if flags.contains '+' then .seq (xs ++ ys) a' else
      if flags.contains 'd' then
        let common := (xs.zip ys).map fun (i,j) => mergeVal flags n i j
        .seq (common ++ xs.drop ys.length ++ (if flags.contains '?' then [] else ys.drop xs.length)) a'
      else if flags.contains 'n' then a else .seq ys a'
    | .scalar _ m, .scalar t m' =>
      if flags.contains 'n' then a else .scalar t {m' with
        tag := if customTag a && !flags.contains 'c' then m.tag else m'.tag
        style := if m.style.isEmpty then m'.style else m.style}
    | _, _ => if flags.contains 'n' then a else b

private def eqMatch (a b : Val) : Bool :=
  if a.tag == "!!null" || b.tag == "!!null" then a.tag == b.tag
  else a.kind == "scalar" && b.kind == "scalar" && globText b.text a.text

private def badBinary (op : String) (a b : Val) (pa pb : String) : Except String Val :=
  let left := a.tag ++ " (" ++ pa ++ ")"
  let right := b.tag ++ " (" ++ pb ++ ")"
  if op.startsWith "*" then .error ("cannot multiply " ++ a.tag ++ " with " ++ b.tag)
  else if op == "-" then
    if a.kind == "map" then .error "maps not yet supported for subtraction"
    else if a.kind != "scalar" || b.kind != "scalar" then .error (right ++ " cannot be subtracted from " ++ a.tag)
    else if textVal a then .error "strings cannot be subtracted"
    else .error (a.tag ++ " cannot be added to " ++ b.tag)
  else if op == "+" then
    if a.kind != "scalar" || b.kind != "scalar" then .error (right ++ " cannot be added to a " ++ left)
    else .error (a.tag ++ " cannot be added to " ++ b.tag)
  else
    let why := if op == "%" then " cannot modulo by " else " cannot be divided by "
    if a.kind == "scalar" && a.tag != "!!null" && b.kind == "scalar" then .error (a.tag ++ why ++ b.tag)
    else .error (left ++ why ++ right)

-- Civil time routines are pure: a timestamp records its instant and its
-- numeric UTC offset. Arithmetic uses nanoseconds and Gregorian day numbers.
private def billion : Int := 1000000000

private structure Stamp where
  nanos : Int
  utcOffset : Int := 0
  dateOnly : Bool := false

private def leap (y : Int) := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

private def monthLen (y : Int) (m : Nat) : Nat :=
  if m == 2 then (if leap y then 29 else 28)
  else if [4,6,9,11].contains m then 30 else 31

private def civilDay (y : Int) (m d : Nat) : Int :=
  let yr := if m <= 2 then y-1 else y
  let era := yr / 400
  let yoe := yr % 400
  let mp := if m > 2 then m-3 else m+9
  let doy := (153*mp + 2)/5 + d - 1
  era*146097 + yoe*365 + yoe/4 - yoe/100 + Int.ofNat doy - 719468

private def dayCivil (days : Int) : Int × Nat × Nat :=
  let z := days + 719468
  let era := z / 146097
  let doe := z % 146097
  let yoe := (doe - doe/1460 + doe/36524 - doe/146096)/365
  let doy := doe - (365*yoe + yoe/4 - yoe/100)
  let mp := (5*doy+2)/153
  let day := doy - (153*mp+2)/5 + 1
  let m := if mp < 10 then mp+3 else mp-9
  (era*400 + yoe + (if m <= 2 then 1 else 0), m.toNat, day.toNat)

private def offset? (s : String) : Option Int := do
  if ["","Z","z","UTC","GMT"].contains s then return 0
  let sign::cs := s.toList | none
  if sign != '-' && sign != '+' then none else
    let off := String.ofList cs
    let (h,m,sec) ← match off.splitOn ":" with
      | [h,m,sec] => pure (← h.toNat?, ← m.toNat?, ← sec.toNat?)
      | [h,m] => pure (← h.toNat?, ← m.toNat?, 0)
      | [one] =>
        if one.length <= 2 then pure (← one.toNat?,0,0)
        else if one.length == 4 then pure (← (one.take 2).toString.toNat?, ← (one.drop 2).toString.toNat?,0)
        else if one.length == 6 then
          pure (← (one.take 2).toString.toNat?, ← ((one.drop 2).take 2).toString.toNat?, ← (one.drop 4).toString.toNat?)
        else none
      | _ => none
    if h > 23 || m >= 60 || sec >= 60 then none else
      let v := Int.ofNat (3600*h+60*m+sec)
      return if sign == '-' then -v else v

private def stamp? (s : String) : Option Stamp := do
  let cs := s.trimAscii.toString.toList
  let ds := cs.takeWhile (fun c => c.isDigit || c == '-')
  let [ys,ms,dd] := (String.ofList ds).splitOn "-" | none
  if ys.length != 4 then none else
    let y ← ys.toNat?
    let m ← ms.toNat?
    let d ← dd.toNat?
    if m == 0 || m > 12 || d == 0 || d > monthLen y m then none else
      let base := civilDay y m d * 86400
      let rest := cs.drop ds.length
      if rest.isEmpty then return {nanos := base*billion, dateOnly := true}
      if ![' ','T','t'].contains (rest.headD ' ') then none else
        let ts := (rest.drop 1).dropWhile Char.isWhitespace
        let digits := ts.takeWhile fun c => c.isDigit || [':','.',','].contains c
        let zone := (String.ofList (ts.drop digits.length)).trimAscii.toString
        let off ← offset? zone
        let (clock,frac) ← match ((String.ofList digits).replace "," ".").splitOn "." with
          | [p] => pure (p,"")
          | [p,q] => if q.isEmpty then none else pure (p,q)
          | _ => none
        let (hh,mm,ss) ← match clock.splitOn ":" with
          | [h,k] => pure (← h.toNat?, ← k.toNat?, 0)
          | [h,k,sec] => pure (← h.toNat?, ← k.toNat?, ← sec.toNat?)
          | _ => none
        if hh >= 24 || mm >= 60 || ss >= 60 then none else
          let ns ← ((frac ++ zeros 9).take 9).toString.toNat?
          return {nanos := (base + Int.ofNat (hh*3600 + mm*60 + ss) - off)*billion + Int.ofNat ns, utcOffset := off}

private def padded (v width : Nat) (fill : Char := '0') :=
  let s := toString v
  String.ofList (List.replicate (width-s.length) fill) ++ s

private def trimFrac (s : String) := String.ofList ((s.toList.reverse.dropWhile (· == '0')).reverse)

private def zoneText (off : Int) (colons secs zulu justHour : Bool) : String :=
  if off == 0 && zulu then "Z" else
  let sign := if off < 0 then "-" else "+"
  let n := off.natAbs
  let sep := if colons then ":" else ""
  sign ++ padded (n/3600) 2 ++ (if justHour then "" else sep ++ padded (n/60%60) 2) ++
    (if secs then sep ++ padded (n%60) 2 else "")

private def layoutTime (stamp : Stamp) (layout : String) : String := Id.run do
  let localNs := stamp.nanos + stamp.utcOffset*billion
  let whole := localNs/billion
  let days := whole/86400
  let secInDay := (whole%86400).toNat
  let hh := secInDay/3600
  let mm := secInDay/60%60
  let ss := secInDay%60
  let fraction := padded (localNs%billion).toNat 9
  let (y,m,d) := dayCivil days
  let dayName := (["Sunday","Monday","Tuesday","Wednesday","Thursday","Friday","Saturday"][(days+4).emod 7 |>.toNat]?).getD ""
  let monthName := (["January","February","March","April","May","June","July","August",
    "September","October","November","December"][m-1]?).getD ""
  let year := (if y < 0 then "-" else "") ++ padded y.natAbs 4
  let ordinal := (days-civilDay y 1 1+1).toNat
  let off := stamp.utcOffset
  let h12 := if hh%12 == 0 then 12 else hh%12
  let tokens : List (String × String) := [
    ("2006",year),("January",monthName),("Monday",dayName),("Jan",(monthName.take 3).toString),
    ("Mon",(dayName.take 3).toString),("__2",padded ordinal 3 ' '),("002",padded ordinal 3),
    ("_2",padded d 2 ' '),("06",padded (y%100).toNat 2),("01",padded m 2),("02",padded d 2),
    ("15",padded hh 2),("03",padded h12 2),("04",padded mm 2),("05",padded ss 2),
    ("1",toString m),("2",toString d),("3",toString h12),("4",toString mm),("5",toString ss),
    ("PM",if hh < 12 then "AM" else "PM"),("pm",if hh < 12 then "am" else "pm"),
    ("MST",if off == 0 then "UTC" else zoneText off false false false false),
    ("Z07:00:00",zoneText off true true true false),("-07:00:00",zoneText off true true false false),
    ("Z070000",zoneText off false true true false),("-070000",zoneText off false true false false),
    ("Z07:00",zoneText off true false true false),("-07:00",zoneText off true false false false),
    ("Z0700",zoneText off false false true false),("-0700",zoneText off false false false false),
    ("Z07",zoneText off false false true true),("-07",zoneText off false false false true)]
  let rec useLayout : Nat → List Char → String → String
    | 0, _, acc | _, [], acc => acc
    | n+1, c::tl, acc =>
      let frac := tl.headD 'x'
      if (c == '.' || c == ',') && (frac == '9' || frac == '0') then
        let count := (tl.takeWhile (· == frac)).length
        let raw := (fraction.take count).toString
        let part := if frac == '9' then trimFrac raw else raw
        useLayout n (tl.drop count) (if part.isEmpty then acc else (acc.push c) ++ part)
      else
        match tokens.find? (fun (key,_) => key.toList.isPrefixOf (c::tl)) with
        | some (key,subst) => useLayout n ((c::tl).drop key.length) (acc ++ subst)
        | none => useLayout n tl (acc.push c)
  return useLayout (layout.length+1) layout.toList ""

private def stampText (s : Stamp) : String :=
  layoutTime s (if s.dateOnly then "2006-01-02" else "2006-01-02T15:04:05.999999999Z07:00")

private def duration? (s : String) : Option Int := do
  let (neg,cs) := match s.toList with
    | '-'::rest => (true,rest) | '+'::rest => (false,rest) | rest => (false,rest)
  if cs == ['0'] then return 0
  if cs.isEmpty then none else
    let units : List (String × Int) := [("ns",1),("us",1000),("µs",1000),("μs",1000),("ms",1000000),
      ("s",billion),("m",60*billion),("h",3600*billion)]
    let rec scan : Nat → List Char → Int → Option Int
      | _, [], total => some total
      | 0, _, _ => none
      | n+1, ds, total => do
        let amount := ds.takeWhile fun c => c.isDigit || c == '.'
        let x ← decimal? (String.ofList amount)
        let tail' := ds.drop amount.length
        let (unit,ns) ← units.find? (fun (unit,_) => unit.toList.isPrefixOf tail')
        scan n (tail'.drop unit.length) (total + x.mant*ns/(10^x.scale))
    let val ← scan (cs.length+1) cs 0
    return if neg then -val else val

private def durationText (ns : Int) : String := Id.run do
  if ns == 0 then return "0s"
  let sign := if ns < 0 then "-" else ""
  let n := ns.natAbs
  if n < 1000 then return sign ++ toString n ++ "ns"
  if n < 1000000 then return sign ++ decimalText ⟨Int.ofNat n,3⟩ ++ "µs"
  if n < 1000000000 then return sign ++ decimalText ⟨Int.ofNat n,6⟩ ++ "ms"
  let h := n/3600000000000
  let m := n/60000000000%60
  return sign ++ (if h == 0 then "" else toString h ++ "h") ++
    (if h == 0 && m == 0 then "" else toString m ++ "m") ++ decimalText ⟨Int.ofNat (n%60000000000),9⟩ ++ "s"

private def dateBinary? (op : String) (a b : Val) : Option (Except String Val) :=
  if a.tag != "!!timestamp" || (op != "+" && op != "-") || b.tag == "!!null" then none else some (do
    let some lhs := stamp? a.text | throw ("cannot parse timestamp " ++ a.text)
    if op == "-" && b.tag == "!!timestamp" then
      let some rhs := stamp? b.text | throw ("cannot parse timestamp " ++ b.text)
      return str (durationText (lhs.nanos-rhs.nanos))
    let some dur := duration? b.text | throw ("time: invalid duration \"" ++ b.text ++ "\"")
    return .scalar (stampText {lhs with nanos := lhs.nanos + (if op == "+" then dur else -dur)}) a.ann)

/-- Apply a binary operator to two YAML values (not to the surrounding result stream). -/
def binaryPaths (op : String) (a b : Val) (pa pb : String) : Except String Val :=
  if let some result := dateBinary? op a b then result else
  match op with
  | "==" => .ok (boolV (eqMatch a b))
  | "!=" => .ok (boolV (!eqMatch a b))
  | "<" | ">" | "<=" | ">=" =>
    if a.kind == "map" then .error "maps not yet supported for comparison" else
    if a.kind == "seq" then .error "arrays not yet supported for comparison" else
    if b.kind != "scalar" then .error (b.tag ++ " (" ++ pb ++ ") cannot be subtracted from " ++ a.tag) else
    if a.tag == "!!null" || b.tag == "!!null" then .ok (boolV (a.tag == b.tag && op.endsWith "=")) else do
    let ord ← if numeric a && numeric b then pure (numCmp? a b)
      else if a.tag == "!!str" && b.tag == "!!str" then pure (some (compare a.text b.text))
      else if a.tag == "!!timestamp" then do
        let some x := stamp? a.text | throw ("cannot parse timestamp " ++ a.text)
        let some y := stamp? b.text | throw ("parsing time \"" ++ b.text ++ "\" as \"2006-01-02\": cannot parse \"" ++ b.text ++ "\" as \"2006\"")
        pure (some (compare x.nanos y.nanos))
      else throw (a.tag ++ " not yet supported for comparison")
    return boolV (ord.any fun c => match op with
      | "<" => c == .lt | ">" => c == .gt | "<=" => c != .gt | _ => c != .lt)
  | "and" | "&&" => .ok (boolV (truth a && truth b))
  | "or" | "||" => .ok (boolV (truth a || truth b))
  | "xor" => .ok (boolV (truth a != truth b))
  | "//" => .ok (if truth a then a else b)
  | "+" =>
    if a.tag == "!!null" then .ok b else if b.tag == "!!null" && (textVal a || a.kind == "seq") then .ok a else
    match a,b with
    | .seq xs m, .seq ys _ => .ok (.seq (xs ++ ys) (if xs.isEmpty then {m with style := ""} else m))
    | .seq xs m, w => .ok (.seq (xs ++ [w]) (if xs.isEmpty then {m with style := ""} else m))
    | .obj xs m, .obj ys _ => .ok (.obj (ys.foldl (fun acc (k,v) => upsertKey acc k v (fun _ w => w) true) xs) (if xs.isEmpty then {m with style := ""} else m))
    | _, _ => if numeric a && numeric b then arithmetic op a b
              else if a.kind == "scalar" && b.kind == "scalar" && (textVal a || textVal b) then
                .ok (.scalar (a.text ++ b.text) {a.ann with tag := if textVal a then a.ann.tag else "!!str"})
              else badBinary op a b pa pb
  | "-" =>
    if a.tag == "!!null" then .ok b else match a,b with
    | .seq xs m, .seq ys _ => .ok (.seq (xs.filter fun x => !(ys.any fun y => valEq x y)) m)
    | _, _ => if numeric a && numeric b then arithmetic op a b else badBinary op a b pa pb
  | "/" | "%" =>
    if op == "/" && textVal a && textVal b then .ok (arr ((if b.text.isEmpty then a.text.toList.map String.singleton else a.text.splitOn b.text).map str)) else
    if numeric a && numeric b then arithmetic op a b else badBinary op a b pa pb
  | _ =>
    if op.startsWith "*" && (op.drop 1).toString.toList.all ("+d?nc".toList.contains ·) then
      match a,b with
      | .obj .., .obj .. | .seq .., .seq .. => .ok (mergeVal op 512 a b)
      | _, _ => if a.tag == "!!null" && b.kind != "scalar" then .ok b else if b.tag == "!!null" then .ok a
                else if numeric a && numeric b then arithmetic "*" a b
                else if textVal a && b.tag == "!!int" then
                  match b.text.toNat? with
                  | none => .error ("cannot repeat string by a negative number (" ++ b.text ++ ")")
                  | some n => .ok (.scalar (String.join (List.replicate n a.text)) a.ann)
                else badBinary op a b pa pb
    else .error ("unsupported binary operator " ++ op)

def binary (op : String) (a b : Val) : Except String Val := binaryPaths op a b "" ""


private def need (op desc : String) : Except String α :=
  .error (op ++ " requires " ++ desc)

private def seqOnly (op : String) (v : Val) : Except String (List Val) :=
  match v with
  | .seq xs _ => pure xs
  | _ => need op "an array"

private def firstArg (op : String) (args : List (List Item)) : Except String (List Item) :=
  match args with
  | xs::_ => pure xs
  | _ => need op "an argument"

private def argMap (op : String) (input : Item) (args : List (List Item))
    (f : Val → Except String Val) : Results := do
  let items ← firstArg op args
  let vs ← items.mapM fun i => f i.v
  emitMany input vs

private def sizeV (v : Val) : Nat := match v with
  | .seq vs _ => vs.length
  | .obj xs _ => xs.length
  | .scalar s _ => if v.tag == "!!null" then 0 else s.length

private def keys (v : Val) : Except String (List Val) := match v with
  | .seq xs _ => pure ((List.range xs.length).map fun (i : Nat) => num i)
  | .obj xs _ => pure (xs.map Prod.fst)
  | _ => .error ("cannot get keys of " ++ v.tag ++ ", keys only works for maps and arrays")

private def fields (v : Val) : Except String (List (Val × Val)) :=
  match v with
  | .seq xs _ => pure (xs.zipIdx.map fun (x,i) => (num i,x))
  | .obj xs _ => pure xs
  | _ => if v.tag == "!!null" then pure [] else need "to_entries" "a map or array"

private def entryArray (v : Val) : Except String Val := do
  let xs ← fields v
  return arr (xs.map fun (k,w) => obj [("key", k), ("value", w)])

private def findField (v : Val) (ks : List String) : Option Val :=
  ks.findSome? fun k => lookup? v (str k)

private def fromEntries (v : Val) : Except String Val := do
  let xs ← seqOnly "from_entries" v
  let kvs ← xs.foldlM (fun acc x => do
    let some k := findField x ["key","Key","name","Name"] | throw "entry is missing a key"
    let w := (findField x ["value","Value"]).getD nullV
    return upsertKey acc k w (fun _ t => t) true) []
  return .obj kvs {}

private def hasKey (v k : Val) :=
  match v with
  | .obj kvs _ => kvs.any fun (l,_) => valEq k l
  | .seq vs _ => k.tag == "!!int" && (k.text.toNat?.any (· < vs.length))
  | _ => false

private def containsAux : Nat → Val → Val → Bool
  | 0, _, _ => false
  | n+1, a, b =>
    match a, b with
    | .seq xx _, .seq yy _ => yy.all fun y => xx.any fun x => containsAux n x y
    | .obj xx _, .obj yy _ => yy.all fun (k,y) => xx.any fun (l,x) => valEq l k && containsAux n x y
    | .scalar x _, .scalar y _ => if textVal a && textVal b then x.contains y else valEq a b
    | _, _ => false

private def sublistIndices {α : Type} (eq : α → α → Bool) (xs pat : List α) : List Nat :=
  (List.range xs.length).filter fun i =>
    let suffix := (xs.drop i).take pat.length
    suffix.length == pat.length && (suffix.zip pat).all fun (x,y) => eq x y

private def indices (v w : Val) : Except String (List Nat) :=
  match v,w with
  | .seq xs _, .seq ys _ => pure (sublistIndices valEq xs ys)
  | .seq xs _, y => pure (sublistIndices valEq xs [y])
  | .scalar s _, .scalar t _ =>
    if textVal v && textVal w then pure (sublistIndices (· == ·) s.toList t.toList)
    else need "indices" "a string or array"
  | _, _ => need "indices" "a string or array"

private def flattenVals : Nat → List Val → List Val
  | 0, vs => vs
  | n+1, vs => vs.flatMap fun v => match v with
               | .seq ws _ => flattenVals n ws
               | _ => [v]

private def pickOmit (pick : Bool) (v sel : Val) : Except String Val := do
  let ks ← seqOnly (if pick then "pick" else "omit") sel
  match v with
  | .obj kvs m =>
    let keep := if pick then ks.filterMap fun k => kvs.find? fun (a,_) => valEq a k
                else kvs.filter fun (a,_) => !(ks.any fun k => valEq a k)
    return .obj keep m
  | .seq xs m =>
    if pick then return .seq (ks.filterMap (lookup? v ·)) m
    let is := ks.filterMap fun k => idx? k.text xs.length
    return .seq ((xs.zipIdx.filter fun (_,i) => !(is.contains i)).map Prod.fst) m
  | _ => need (if pick then "pick" else "omit") "a map or array"

private def uniqueVals (vs : List Val) : List Val :=
  (vs.foldl (fun acc v => if acc.any (valEq v) then acc else v::acc) []).reverse

private def extremum (takeMax : Bool) (vs : List Val) :=
  match vs with
  | [] => nullV
  | x::xs => xs.foldl (fun acc v => if valOrder v acc == (if takeMax then Ordering.gt else Ordering.lt) then v else acc) x

private def pathList (i : Item) : String := "[" ++ String.intercalate " " (i.path.map Val.text) ++ "]"

private def nicePath (i : Item) : String :=
  i.path.foldl (fun acc k =>
    if k.tag == "!!int" then acc ++ "[" ++ k.text ++ "]"
    else (if acc.isEmpty then "" else acc ++ ".") ++ k.text) ""

private def wrongNode (i : Item) (wanted : String) : Except String α :=
  .error ("node at path " ++ pathList i ++ " is not " ++ wanted ++ " (it's a " ++ i.v.tag ++ ")")

private def arrayBasic (op : String) (input : Item) (args : List (List Item)) : Option Results :=
  let v := input.v
  match op with
  | "length" => some (emit input (num (sizeV v)))
  | "keys" | "keys_unsorted" => some (do emit input (arr (← keys v)))
  | "has" => some (argMap op input args (fun k => pure (boolV (hasKey v k))))
  | "contains" => some (argMap op input args (fun w => pure (boolV (containsAux 512 v w))))
  | "inside" => some (argMap op input args (fun w => pure (boolV (containsAux 512 w v))))
  | "to_entries" => some (do emit input (← entryArray v))
  | "from_entries" => some (do emit input (← fromEntries v))
  | "pick" | "omit" => some (argMap op input args (pickOmit (op == "pick") v))
  | "sort" => some (match v with
      | .seq xs m => emit input (.seq (xs.mergeSort fun x y => valOrder x y != .gt) m)
      | .obj xs m => emit input (.obj (xs.mergeSort fun x y => valOrder x.2 y.2 != .gt) m)
      | _ => wrongNode input "an array or map")
  | "unique" | "reverse" => some (match v with
      | .seq xs m => emit input (.seq (if op == "unique" then uniqueVals xs else xs.reverse) m)
      | _ => wrongNode input "an array")
  | "min" | "max" => some (do emit input (extremum (op == "max") (← seqOnly op v)))
  | "flatten" => some (do
      let xs ← seqOnly op v
      if args.isEmpty then emit input (.seq (flattenVals 512 xs) v.ann)
      else argMap op input args (fun depth => do
        let some d := depth.text.toNat? | need op "a non-negative depth"
        return .seq (flattenVals d xs) v.ann))
  | "indices" | "index" | "rindex" => some (argMap op input args (fun w => do
      let is ← indices v w
      if op == "indices" then return arr (is.map fun (i : Nat) => num i)
      else return ((if op == "index" then is.head? else is.getLast?).map fun (i : Nat) => num i).getD nullV))
  | "all" | "any" => some (do
      let xs ← seqOnly op v
      emit input (boolV (if op == "all" then xs.all truth else xs.any truth)))
  | "add" => some (do
      let vs ← match v with | .obj kvs _ => pure (kvs.map Prod.snd) | _ => seqOnly op v
      emit input (← vs.foldlM (binary "+") nullV))
  | "getpath" => some (do
      let sels ← firstArg op args
      sels.mapM fun it => do
        let ks ← seqOnly op it.v
        let w := ks.foldl (fun acc k => (lookup? acc k).getD nullV) v
        return {input with v := w, path := input.path ++ ks})
  | _ => none

private def stringBasic (op : String) (input : Item) (args : List (List Item)) : Option Results :=
  let v := input.v
  let s := v.text
  let stringOp := ["split","upcase","ascii_upcase","downcase","ascii_downcase","trim",
    "startswith","endswith","ltrimstr","rtrimstr"].contains op
  if stringOp && !textVal v then some (need op "a string") else
  match op with
  | "join" => some (argMap op input args (fun sep => do
      let xs ← seqOnly op v
      let ts ← xs.mapM (fun w => if w.kind != "scalar" then need op "scalar array elements"
                                 else pure (if w.tag == "!!null" then "" else w.text))
      return str (String.intercalate sep.text ts)))
  | "split" => some (argMap op input args (fun sep => do
      if !textVal v then need op "a string" else
        let ts := if sep.text == "" then s.toList.map String.singleton else s.splitOn sep.text
        return arr (ts.map str)))
  | "upcase" | "ascii_upcase" => some (emit input (str s.toUpper))
  | "downcase" | "ascii_downcase" => some (emit input (str s.toLower))
  | "trim" => some (emit input (str s.trimAscii.toString))
  | "startswith" | "endswith" => some (argMap op input args (fun w =>
      pure (boolV (if op == "startswith" then s.startsWith w.text else s.endsWith w.text))))
  | "ltrimstr" | "rtrimstr" => some (argMap op input args (fun w =>
      pure (str (if op == "ltrimstr" && s.startsWith w.text then (s.drop w.text.length).toString
                 else if op == "rtrimstr" && s.endsWith w.text then (s.dropEnd w.text.length).toString
                 else s))))
  | "tonumber" | "to_number" => some (do
      if numeric v then emit input v
      else if let some i := intValue? s then emit input (num i)
      else if let some x := floatOfText? s then emit input (.scalar (floatText x) {tag := "!!float"})
      else throw ("cannot convert node value [" ++ s ++ "] at path " ++ nicePath input ++ " of tag " ++ v.tag ++ " to number"))
  | "toboolean" | "to_boolean" => some (
      if s.toLower == "true" || s.toLower == "false" then emit input (boolV (s.toLower == "true"))
      else .error ("cannot parse " ++ s ++ " as a boolean"))
  | _ => none

private def metaBasic (op : String) (input : Item) : Option Results :=
  let v := input.v
  let m := v.ann
  let out := emit input
  match op with
  | "tag" | "type" => some (out (str v.tag))
  | "kind" => some (out (str (if m.alias.isEmpty then v.kind else "alias")))
  | "style" => some (out (str m.style))
  | "anchor" => some (out (str m.anchor))
  | "alias" => some (out (str m.alias))
  | "line" => some (out (num m.row))
  | "column" => some (out (num m.col))
  | "head_comment" | "headcomment" | "hc" => some (out (str m.head))
  | "line_comment" | "linecomment" | "lc" => some (out (str m.line))
  | "foot_comment" | "footcomment" | "fc" => some (out (str m.foot))
  | "filename" => some (out (str input.file))
  | "fileindex" | "fi" => some (out (num input.fi))
  | "documentindex" | "di" => some (out (num input.di))
  | "path" => some (out (arr input.path))
  | "key" => some (out (input.path.getLastD nullV))
  | _ => none

private def rangeVals (lo hi step : Int) : Except String (List Val) :=
  if step == 0 then .error "range step cannot be zero" else
  let dist := if step > 0 then hi-lo else lo-hi
  let n := (dist.toNat + step.natAbs - 1) / step.natAbs
  return (List.range n).map (fun i => num (lo + Int.ofNat i * step))

private def rangeCall (input : Item) (args : List (List Item)) : Results := do
  let (los,his,steps) ← match args with
    | [his] => pure ([num 0], his.map Item.v, [num 1])
    | [los,his] => pure (los.map Item.v, his.map Item.v, [num 1])
    | [los,his,steps] => pure (los.map Item.v, his.map Item.v, steps.map Item.v)
    | _ => need "range" "one to three numeric arguments"
  let mut vs := #[]
  for lo in los do
    for hi in his do
      for step in steps do
        let some a := lo.text.toInt? | need "range" "integer arguments"
        let some b := hi.text.toInt? | need "range" "integer arguments"
        let some c := step.text.toInt? | need "range" "integer arguments"
        vs := vs ++ (← rangeVals a b c).toArray
  emitMany input vs.toList

private def streamBasic (op : String) (input : Item) (args : List (List Item)) : Option Results :=
  let v := input.v
  match op with
  | "not" => some (emit input (boolV (!truth v)))
  | "empty" => some (.ok [])
  | "error" => some (.error (((args.headD []).head?.map (fun i => i.v.text)).getD v.text))
  | "select" => some (do
      let sels ← firstArg op args
      return (sels.filter fun i => truth i.v).map (fun _ => input))
  | "range" => some (rangeCall input args)
  | "first" | "last" => some (do
      match args with
      | xs::_ => return (if op == "first" then xs.head? else xs.getLast?).toList
      | _ => let xs ← seqOnly op v
             let ix := if op == "first" then 0 else xs.length - 1
             return [{input with v := xs[ix]?.getD nullV, path := input.path ++ [num ix]}])
  | "limit" => some (do
      let [ns,xs] := args | need op "a count and a stream"
      return ns.flatMap fun i => xs.take (i.v.text.toNat?.getD 0))
  | "values" | "scalars" | "arrays" | "objects" | "iterables" | "numbers" | "normals" |
    "strings" | "booleans" | "nulls" =>
    let p := match op with
      | "values" => v.tag != "!!null"
      | "scalars" => v.kind == "scalar"
      | "arrays" => v.kind == "seq"
      | "objects" => v.kind == "map"
      | "iterables" => v.kind != "scalar"
      | "numbers" | "normals" => numeric v
      | "strings" => textVal v
      | "booleans" => v.tag == "!!bool"
      | _ => v.tag == "!!null"
    some (.ok (if p then [input] else []))
  | _ => none


private def identHead (c : Char) := c.isAlpha || c == '_'
private def identBody (c : Char) := c.isAlphanum || c == '_'

-- Split an inline YAML collection outside nested delimiters and quoted scalars.
private def splitFlow (sep : Char) (s : String) : List String := Id.run do
  let mut q := none
  let mut esc := false
  let mut depth := 0
  let mut part := ""
  let mut parts := []
  for c in s.toList do
    if let some qc := q then
      if c == qc && !esc then q := none
      esc := qc == '"' && c == '\\' && !esc
      part := part.push c
    else if c == '"' || c == '\'' then
      q := some c
      part := part.push c
    else if c == '[' || c == '{' then
      depth := depth+1
      part := part.push c
    else if c == ']' || c == '}' then
      depth := depth-1
      part := part.push c
    else if c == sep && depth == 0 then
      parts := part::parts
      part := ""
    else part := part.push c
  return (part::parts).reverse

private def unescapeDQ : List Char → List Char
  | '\\' :: c :: cs =>
    let h := match c with
      | 'n' => '\n' | 'r' => '\r' | 't' => '\t' | 'b' => Char.ofNat 8
      | 'f' => Char.ofNat 12 | '0' => Char.ofNat 0 | _ => c
    h :: unescapeDQ cs
  | c :: cs => c :: unescapeDQ cs
  | [] => []

private def inlineVal : Nat → String → Except String Val
  | 0, _ => .error "environment value is nested too deeply"
  | n+1, src => do
    let s := src.trimAscii.toString
    if s.startsWith "\"" && s.endsWith "\"" && s.length >= 2 then
      return .scalar (String.ofList (unescapeDQ ((s.drop 1).dropEnd 1).toString.toList)) {style := "double"}
    if s.startsWith "'" && s.endsWith "'" && s.length >= 2 then
      return .scalar (((s.drop 1).dropEnd 1).toString.replace "''" "'") {style := "single"}
    if s.startsWith "[" then
      if !s.endsWith "]" then throw "invalid array in environment value"
      let body := ((s.drop 1).dropEnd 1).toString
      let vs ← ((splitFlow ',' body).filter fun p => !p.trimAscii.isEmpty).mapM (inlineVal n)
      return .seq vs {style := "flow"}
    if s.startsWith "{" then
      if !s.endsWith "}" then throw "invalid map in environment value"
      let body := ((s.drop 1).dropEnd 1).toString
      let entries := (splitFlow ',' body).filter (fun p => !p.trimAscii.isEmpty)
      let kvs ← entries.mapM fun line => do
        match splitFlow ':' line with
        | k::h::tl => return (← inlineVal n k, ← inlineVal n (String.intercalate ":" (h::tl)))
        | _ => throw "invalid mapping entry in environment value"
      return .obj kvs {style := "flow"}
    return plain s


private def trimComment (s : String) : String :=
  let chunks := splitFlow '#' s
  let rec go (acc : String) : List String → String
    | [] => acc
    | x::xs => if acc.isEmpty || acc.endsWith " " || acc.endsWith "\t" then acc
               else go (acc ++ "#" ++ x) xs
  (go (chunks.headD "") (chunks.drop 1)).trimAsciiEnd.toString

private def kvLine? (s : String) : Option (String × String) :=
  let chunks := splitFlow ':' s
  let rec go (key : String) : List String → Option (String × String)
    | [] => none
    | x::xs =>
      if x.startsWith " " || x.startsWith "\t" || (x.isEmpty && xs.isEmpty) then
        some (key.trimAscii.toString, (String.intercalate ":" (x::xs)).trimAscii.toString)
      else go (key ++ ":" ++ x) xs
  go (chunks.headD "") (chunks.drop 1)

private abbrev EnvLine := Nat × String

private def dashLine (s : String) := s == "-" || s.startsWith "- "

private def envGroups (base : Nat) (mapping : Bool) (ls : List EnvLine) :
    List (EnvLine × List EnvLine) := Id.run do
  let mut groups := []
  for l in ls do
    match groups with
    | [] => groups := [(l, [])]
    | (head,body)::tl =>
      let indentlessSeq := mapping && dashLine l.2 && (kvLine? head.2).any (fun (_,s) => s.isEmpty)
      if l.1 > base || indentlessSeq then groups := (head,l::body)::tl
      else groups := (l,[])::groups
  return groups.reverse.map fun (h,bs) => (h,bs.reverse)

private def envBlock : Nat → List EnvLine → Except String Val
  | 0, _ => .error "environment value is nested too deeply"
  | n+1, ls => do
    let some (base,s) := ls.head? | return nullV
    if s.startsWith "[" || s.startsWith "{" then
      return ← inlineVal (n+1) (String.intercalate "\n" (ls.map Prod.snd))
    let seq := dashLine s
    let mapping := !seq && (kvLine? s).isSome
    if !seq && !mapping then return ← inlineVal (n+1) (String.intercalate " " (ls.map Prod.snd))
    let groups := envGroups base mapping ls
    if seq then
      let vs ← groups.mapM fun ((i,line),tail') => do
        if !dashLine line then throw "expected an array item in environment value"
        let body := (line.drop 1).toString.trimAscii.toString
        if body.isEmpty then envBlock n tail' else envBlock n ((i+2,body)::tail')
      return arr vs
    let kvs ← groups.mapM fun ((_,line),tail') => do
      let some (k,body) := kvLine? line | throw "expected a mapping entry in environment value"
      let w ← if body.isEmpty then envBlock n tail'
        else if ["|","|-","|+",">",">-",">+"].contains body then
          let sep := if body.startsWith "|" then "\n" else " "
          pure (str (String.intercalate sep (tail'.map Prod.snd) ++ (if body.endsWith "-" then "" else "\n")))
        else inlineVal n (String.intercalate " " (body :: tail'.map Prod.snd))
      return (← inlineVal n k,w)
    return .obj kvs {}

private def envValue (s : String) : Except String Val :=
  let ls := ((s.replace "\r\n" "\n").splitOn "\n").filterMap fun line =>
    let indent := (line.toList.takeWhile (· == ' ')).length
    let stripped := trimComment (line.drop indent).toString
    if stripped.isEmpty || stripped == "---" || stripped == "..." then none else some (indent,stripped)
  envBlock 512 ls

-- The expression grammar stores each argument as its result stream. Keep option
-- flags separate from the variable table; missing and present-but-empty differ.
private def braceBody : List Char → Nat → List Char → Option (List Char × List Char)
  | [], _, _ => none
  | '}'::cs, 0, acc => some (acc.reverse, cs)
  | '}'::cs, n+1, acc => braceBody cs n ('}'::acc)
  | '{'::cs, n, acc => braceBody cs (n+1) ('{'::acc)
  | c::cs, n, acc => braceBody cs n (c::acc)

private def envExpand (env : Settings) (nu ne ff : Bool) (src : String) : Except String String := do
  let rec expand (fuel : Nat) (cs : List Char) (acc : String) (errors : List String) : Except String String := do
    let finish := fun (es : List String) => if es.isEmpty then .ok acc else .error (String.intercalate "; " es.reverse)
    match fuel, cs with
    | _, [] => finish errors
    | 0, _ => throw "environment expansion exceeded its input bound"
    | fuel+1, '$' :: '$' :: tl => expand fuel tl (acc.push '$') errors
    | fuel+1, '$' :: tl =>
      let (body, rest) ← match tl with
        | '{'::cs' =>
          match braceBody cs' 0 [] with
          | none => throw "unclosed environment variable"
          | some pair => pure pair
        | c::_ =>
          if identHead c then pure (tl.takeWhile identBody, tl.dropWhile identBody)
          else pure ([],tl)
        | [] => pure ([],[])
      if body.isEmpty then expand fuel rest (acc.push '$') errors
      else
        let key := String.ofList (body.takeWhile identBody)
        let modif := String.ofList (body.dropWhile identBody)
        let val := (env.find? (fun p => p.1 == key)).map Prod.snd
        let unset := val.isNone
        let s := val.getD ""
        let useEmpty := modif.startsWith ":"
        let expr := if useEmpty then (modif.drop 1).toString else modif
        let unfilled := unset || (useEmpty && s.isEmpty)
        let word := (expr.drop 1).toString
        if expr.startsWith "-" || expr.startsWith "+" then
          let substitute := if expr.startsWith "-" then unfilled else !unfilled
          let fill := if substitute then word else if expr.startsWith "+" then "" else s
          if substitute && word.contains '$' then
            let resolved ← expand fuel word.toList "" []
            expand fuel rest (acc ++ resolved) errors
          else expand fuel rest (acc ++ fill) errors
        else
          let err := if expr.startsWith "?" && unfilled then
                       some (if word.isEmpty then "variable " ++ key ++ " not set" else word)
                     else if nu && unset then some ("variable " ++ key ++ " not set")
                     else if ne && !unset && s.isEmpty then some ("variable " ++ key ++ " set but empty")
                     else if expr != "" && !expr.startsWith "?" then some ("invalid substitution for " ++ key)
                     else none
          match err with
          | some e => if ff then throw e else expand fuel rest acc (e::errors)
          | none => expand fuel rest (acc ++ s) errors
    | fuel+1, c::tl => expand fuel tl (acc.push c) errors
  expand (src.length+1) src.toList "" []

private def envBasic (cfg env : Settings) (op : String) (input : Item)
    (args : List (List Item)) : Option Results :=
  if !(["env", "strenv", "envsubst"].contains op) then none else
  if flag cfg "security-disable-env-ops" || flag cfg "disable-env-ops" then some (.error "environment operations are disabled") else
  if op == "envsubst" then some (do
    if !textVal input.v then need op "a string" else
      let opts := (args.flatten.map (fun i => i.v.text)).flatMap fun s => (s.splitOn ",").map (·.trimAscii.toString)
      emit input (str (← envExpand env (opts.contains "nu") (opts.contains "ne") (opts.contains "ff") input.v.text)))
  else some (argMap op input args (fun k =>
    match env.find? (fun (key,_) => key == k.text) with
    | some (_,s) =>
      if op == "strenv" then pure (str s) else if s.isEmpty then
        .error ("value for env variable '" ++ k.text ++ "' not provided in env()")
      else envValue s
    | none => if op == "strenv" then pure (str "") else .error ("value for env variable '" ++ k.text ++ "' not provided in env()")))

private def b64Alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray
private def b64Char (n : Nat) := b64Alphabet[n%64]?.getD 'A'

private def b64Enc : List UInt8 → List Char
  | a::b::c::cs =>
    b64Char (a.toNat / 4) :: b64Char ((a.toNat % 4)*16 + b.toNat/16) ::
      b64Char ((b.toNat%16)*4 + c.toNat/64) :: b64Char c.toNat :: b64Enc cs
  | [a,b] => [b64Char (a.toNat / 4), b64Char ((a.toNat%4)*16 + b.toNat/16), b64Char ((b.toNat%16)*4), '=']
  | [a] => [b64Char (a.toNat/4), b64Char ((a.toNat%4)*16), '=', '=']
  | [] => []

private def b64Num (c : Char) : Option Nat :=
  if c >= 'A' && c <= 'Z' then some (c.toNat - 65)
  else if c >= 'a' && c <= 'z' then some (c.toNat - 97 + 26)
  else if c.isDigit then some (c.toNat - 48 + 52)
  else if c == '+' then some 62 else if c == '/' then some 63 else none

private def b64Dec : List Char → Option (List UInt8)
  | [a,b,'=','='] => do return [(4*(← b64Num a) + (← b64Num b)/16).toUInt8]
  | [a,b,c,'='] => do
    let x ← b64Num a
    let y ← b64Num b
    let z ← b64Num c
    return [(4*x+y/16).toUInt8, (16*y+z/4).toUInt8]
  | a::b::c::d::rest => do
    let x ← b64Num a
    let y ← b64Num b
    let z ← b64Num c
    let w ← b64Num d
    return (4*x+y/16).toUInt8 :: (16*y+z/4).toUInt8 :: (64*z+w).toUInt8 :: (← b64Dec rest)
  | [] => some []
  | _ => none

private def percentEncode (s : String) : String := Id.run do
  let digits := "0123456789ABCDEF".toList.toArray
  let mut out := ""
  for byte in s.toUTF8.data do
    let c := Char.ofNat byte.toNat
    if (byte.toNat < 128 && c.isAlphanum) || "-._~".toList.contains c then out := out.push c
    else out := ((out.push '%').push (digits[byte.toNat/16]?.getD '0')).push (digits[byte.toNat%16]?.getD '0')
  return out

private def percentDecode : List Char → Option (List UInt8)
  | '%'::a::b::rest => do
    if digitOf a < 16 && digitOf b < 16 then return (digitOf a * 16 + digitOf b).toUInt8 :: (← percentDecode rest)
    else none
  | '%'::_ => none
  | c::rest => do return (String.singleton c).toUTF8.data.toList ++ (← percentDecode rest)
  | [] => some []

private def fromBytes (bs : Option (List UInt8)) (op : String) : Except String Val := do
  let some data := bs | throw ("invalid input to " ++ op)
  let some s := String.fromUTF8? data.toByteArray | throw ("invalid UTF-8 after " ++ op)
  return str s

private def encodeBasic (op : String) (input : Item) : Option Results :=
  let s := input.v.text
  match op with
  | "@base64" | "to_base64" | "@base64d" | "from_base64" | "@uri" | "to_uri" | "@urid" | "from_uri" =>
    some (do
      if !textVal input.v then need op "a string" else
        let v ← match op with
          | "@base64" | "to_base64" => pure (str (String.ofList (b64Enc s.toUTF8.data.toList)))
          | "@base64d" | "from_base64" => fromBytes (b64Dec (s.toList.filter fun c => c != '\r' && c != '\n')) op
          | "@uri" | "to_uri" => pure (str (percentEncode s))
          | _ => fromBytes (percentDecode s.toList) op
        emit input v)
  | _ => none


-- Regular expressions are parsed into a closed syntax tree. The matcher keeps
-- one preferred capture history per possible end position, rather than
-- enumerating all paths through ambiguous concatenations.
private inductive Rx where
  | eps
  | atom (accept : Char → Bool)
  | anchor (kind : Char) (multiline : Bool)
  | cat (a b : Rx)
  | alt (a b : Rx)
  | rep (r : Rx) (lo : Nat) (hi : Option Nat) (greedy : Bool)
  | group (i : Nat) (r : Rx)

private structure RxFlags where
  icase : Bool := false
  multi : Bool := false
  dotAll : Bool := false
  ungreedy : Bool := false

private def setRxFlags (base : RxFlags) (letters : List Char) : Except String RxFlags := do
  let mut f := base
  let mut enabled := true
  for c in letters do
    match c with
    | '-' => enabled := false
    | 'i' => f := {f with icase := enabled}
    | 'm' => f := {f with multi := enabled}
    | 's' => f := {f with dotAll := enabled}
    | 'U' => f := {f with ungreedy := enabled}
    | 'g' => pure ()
    | _ => throw ("unrecognized regular expression flag: " ++ String.singleton c)
  return f

private structure RxFrame where
  flags : RxFlags
  index : Option Nat := none
  mayQuantify : Bool := false
  pieces : List Rx := []
  branches : List Rx := []

private structure RxProgram where
  body : Rx
  names : List String

private def addPiece (f : RxFrame) (r : Rx) := {f with pieces := r :: f.pieces, mayQuantify := true}

private def rxFold (op : Rx → Rx → Rx) : List Rx → Rx
  | [] => .eps
  | r::rs => rs.foldl (fun b a => op a b) r

private def finishRx (f : RxFrame) :=
  rxFold Rx.alt (rxFold Rx.cat f.pieces :: f.branches)

private inductive RxChar where
  | lit (c : Char)
  | pred (ok : Char → Bool)

private def rxSpace (c : Char) := " \t\n\r".toList.contains c || c.toNat == 12

private def posixPred (s : String) : Option (Char → Bool) :=
  match s with
  | "alpha" => some Char.isAlpha
  | "alnum" => some Char.isAlphanum
  | "ascii" => some (fun c => c.toNat < 128)
  | "blank" => some (fun c => c == ' ' || c == '\t')
  | "cntrl" => some (fun c => c.toNat < 32 || c.toNat == 127)
  | "digit" => some Char.isDigit
  | "graph" => some (fun c => 32 < c.toNat && c.toNat < 127)
  | "lower" => some (fun c => 'a' <= c && c <= 'z')
  | "print" => some (fun c => 32 <= c.toNat && c.toNat < 127)
  | "punct" => some (fun c => 32 < c.toNat && c.toNat < 127 && !c.isAlphanum)
  | "space" => some (fun c => rxSpace c || c.toNat == 11)
  | "upper" => some (fun c => 'A' <= c && c <= 'Z')
  | "word" => some identBody
  | "xdigit" => some (fun c => digitOf c < 16)
  | _ => none

private def rxAccept (f : RxFlags) (a : RxChar) (c : Char) : Bool :=
  match a with
  | .lit k => k == c || (f.icase && k.toLower == c.toLower)
  | .pred p => p c

private def rxEscape (cs : List Char) : Except String (RxChar × List Char) := do
  let c::tl := cs | throw "trailing backslash in regular expression"
  match c with
  | 'd' | 'D' | 'w' | 'W' | 's' | 'S' =>
    let p := match c.toLower with | 'd' => Char.isDigit | 'w' => identBody | _ => rxSpace
    return (.pred (fun ch => (c != c.toLower) != p ch), tl)
  | 'n' => return (.lit '\n',tl)
  | 't' => return (.lit '\t',tl)
  | 'r' => return (.lit '\r',tl)
  | 'a' => return (.lit (Char.ofNat 7),tl)
  | 'b' => return (.lit (Char.ofNat 8),tl)
  | 'f' => return (.lit (Char.ofNat 12),tl)
  | 'v' => return (.lit (Char.ofNat 11),tl)
  | 'x' | 'u' =>
    let (hs,remain) ← match tl with
      | '{'::rest =>
        let ds := rest.takeWhile (· != '}')
        match rest.drop ds.length with
        | '}'::tail => pure (ds,tail)
        | _ => throw "unterminated hexadecimal escape"
      | _ =>
        let size := if c == 'x' then 2 else 4
        if tl.length < size then throw "short hexadecimal escape" else pure (tl.take size,tl.drop size)
    let some n := digitsRadix 16 hs | throw "invalid hexadecimal escape"
    return (.lit (Char.ofNat n),remain)
  | _ =>
    if c.isAlphanum then throw ("unsupported regular expression escape: \\" ++ String.singleton c)
    return (.lit c, tl)

private def classChar (cs : List Char) : Except String (RxChar × List Char) := do
  match cs with
  | '[' :: ':' :: rest =>
    let nm := rest.takeWhile (· != ':')
    let ':'::']'::tl := rest.drop nm.length | throw "unterminated POSIX character class"
    let neg := nm.head? == some '^'
    let some p := posixPred (String.ofList (if neg then nm.drop 1 else nm)) | throw "unknown POSIX character class"
    return (.pred (fun c => neg != p c), tl)
  | '\\'::rest => rxEscape rest
  | c::tl => return (.lit c,tl)
  | [] => throw "unterminated character class"

private def readClass (f : RxFlags) (neg : Bool) : Nat → List Char → List (Char → Bool) →
    Except String (Rx × List Char)
  | 0, _, _ => .error "unterminated character class"
  | n+1, cs, acc => do
    if cs.head? == some ']' && !acc.isEmpty then
      return (.atom (fun c => neg != acc.any (fun test => test c)), cs.drop 1)
    let (a,tl) ← classChar cs
    match tl with
    | '-'::next::rest =>
      if next != ']' then
        let (b,tail') ← classChar (next::rest)
        let .lit l := a | throw "invalid start of character range"
        let .lit h := b | throw "invalid end of character range"
        if h < l then throw "reversed character range"
        let inRange := fun c => l <= c && c <= h
        let pred := fun (c : Char) => inRange c || (f.icase && (inRange c.toLower || inRange c.toUpper))
        readClass f neg n tail' (pred::acc)
      else readClass f neg n tl (rxAccept f a::acc)
    | _ => readClass f neg n tl (rxAccept f a::acc)

private def quantify (f : RxFrame) (lo : Nat) (hi : Option Nat) (tl : List Char) :
    Except String (RxFrame × List Char) := do
  if !f.mayQuantify then throw "invalid repetition in regular expression"
  let r::rs := f.pieces | throw "repetition has no preceding expression"
  let lazyQ := tl.head? == some '?'
  return ({f with pieces := .rep r lo hi (!(f.flags.ungreedy != lazyQ)) :: rs, mayQuantify := false}, if lazyQ then tl.drop 1 else tl)

private def repBounds (cs : List Char) : Option (Nat × Option Nat × List Char) := do
  let ds := cs.takeWhile Char.isDigit
  let lo ← digitsRadix 10 ds
  match cs.drop ds.length with
  | '}'::tl => return (lo, some lo, tl)
  | ','::rest =>
    let hs := rest.takeWhile Char.isDigit
    let '}'::tl := rest.drop hs.length | none
    return (lo, digitsRadix 10 hs, tl)
  | _ => none

private def parseRxLoop : Nat → List Char → RxFrame → List RxFrame → List String → Except String RxProgram
  | 0, _, _, _, _ => .error "regular expression parser reached its input bound"
  | n+1, cs, f, stack, names => do
    match cs with
    | [] =>
      if stack.isEmpty then return ⟨finishRx f, names.reverse⟩
      else throw "missing closing parenthesis in regular expression"
    | ')'::tl =>
      let outer::rest := stack | throw "unexpected closing parenthesis"
      let r := finishRx f
      let grouped := match f.index with | some i => Rx.group i r | none => r
      parseRxLoop n tl (addPiece outer grouped) rest names
    | '('::'?'::'P'::'<'::tail' | '('::'?'::'<'::tail' =>
      let nm := tail'.takeWhile identBody
      let '>'::tl := tail'.drop nm.length | throw "invalid group name"
      if nm.isEmpty then throw "empty group name"
      parseRxLoop n tl {flags := f.flags, index := some (names.length+1)} (f::stack) (String.ofList nm :: names)
    | '('::'?'::tail' =>
      let letters := tail'.takeWhile (fun c => c.isAlpha || c == '-')
      let flags ← setRxFlags f.flags letters
      match tail'.drop letters.length with
      | ':'::tl => parseRxLoop n tl {flags} (f::stack) names
      | ')'::tl =>
        if letters.isEmpty then throw "empty inline flag declaration"
        parseRxLoop n tl {f with flags} stack names
      | _ => throw "unsupported regular expression group"
    | '('::tl => parseRxLoop n tl {flags := f.flags, index := some (names.length+1)} (f::stack) (""::names)
    | '|'::tl => parseRxLoop n tl {f with pieces := [], mayQuantify := false, branches := rxFold Rx.cat f.pieces :: f.branches} stack names
    | '*'::tl | '+'::tl | '?'::tl =>
      let lo := if cs.head? == some '+' then 1 else 0
      let hi := if cs.head? == some '?' then some 1 else none
      let (f',tl') ← quantify f lo hi tl
      parseRxLoop n tl' f' stack names
    | '{'::tl =>
      if let some (lo,hi,rest) := repBounds tl then
        if lo > 1000 || hi.any (fun x => x < lo || x > 1000) then throw "invalid repetition count"
        let (f',tl') ← quantify f lo hi rest
        parseRxLoop n tl' f' stack names
      else parseRxLoop n tl (addPiece f (.atom (· == '{'))) stack names
    | '['::tl =>
      let neg := tl.head? == some '^'
      let (r,tl') ← readClass f.flags neg (tl.length+1) (if neg then tl.drop 1 else tl) []
      parseRxLoop n tl' (addPiece f r) stack names
    | '.'::tl => parseRxLoop n tl (addPiece f (.atom (fun c => f.flags.dotAll || c != '\n'))) stack names
    | '^'::tl | '$'::tl => parseRxLoop n tl (addPiece f (.anchor (cs.headD '^') f.flags.multi)) stack names
    | '\\'::c::tl =>
      if "AzbB".toList.contains c then parseRxLoop n tl (addPiece f (.anchor c false)) stack names
      else
        let (a,tl') ← rxEscape (c::tl)
        parseRxLoop n tl' (addPiece f (.atom (rxAccept f.flags a))) stack names
    | '\\'::[] => throw "trailing backslash in regular expression"
    | c::tl => parseRxLoop n tl (addPiece f (.atom (rxAccept f.flags (.lit c)))) stack names

private def parseRx (s flags : String) : Except String RxProgram := do
  let f ← setRxFlags {} flags.toList
  parseRxLoop (s.length+1) s.toList {flags := f} [] []

private structure RxPos where
  pos : Nat
  caps : List (Nat × Nat × Nat) := []


private def distinctEnds (xs : List RxPos) : List RxPos := Id.run do
  let mut positions : Std.HashSet Nat := {}
  let mut kept := []
  for x in xs do
    if !positions.contains x.pos then
      positions := positions.insert x.pos
      kept := x :: kept
  return kept.reverse

private inductive RepeatWork where
  | visit (count : Nat) (p : RxPos)
  | accept (p : RxPos)

-- Follow branch priorities depth first (e.g. (.+|.)+ first captures the
-- whole string). Future matches depend on the input offset and repeat count,
-- never the capture history: revisiting a state cannot improve its priority.
private def repeatRx (step : RxPos → List RxPos) (lo : Nat) (hi : Option Nat)
    (greedy : Bool) (p : RxPos) (avail : Nat) : List RxPos := Id.run do
  let maxCount := min (avail+lo+1) (hi.getD (avail+lo+1))
  let countKey := if hi.isSome then maxCount else lo
  let rec walk : Nat → List RepeatWork → Std.HashSet (Nat × Nat) → Std.HashSet Nat → List RxPos → List RxPos
    | 0, _, _, _, acc | _, [], _, _, acc => acc.reverse
    | n+1, .accept cur::todo, visited, ends, acc =>
      if ends.contains cur.pos then walk n todo visited ends acc
      else walk n todo visited (ends.insert cur.pos) (cur::acc)
    | n+1, .visit count cur::todo, visited, ends, acc =>
      let key := (cur.pos, min count countKey)
      if visited.contains key then walk n todo visited ends acc else
      let stop := if count >= lo then [RepeatWork.accept cur] else []
      let cont := if count >= maxCount then [] else
        (step cur).filterMap fun x =>
          if x.pos != cur.pos || count < lo then some (.visit (count+1) x)
          else if count == 0 then some (.accept x) else none
      let more := if greedy then cont ++ (stop ++ todo) else stop ++ (cont ++ todo)
      walk n more (visited.insert key) ends acc
  -- Each distinct visit expands at most avail+1 offsets plus its stop choice.
  let states := (avail+1) * (countKey+1)
  return walk (1 + states*(avail+2)) [.visit 0 p] {} {} []

private def runRx (cs : Array Char) : Rx → RxPos → List RxPos
  | .eps, p => [p]
  | .atom f, p => if cs[p.pos]?.any f then [{p with pos := p.pos+1}] else []
  | .anchor kind multi, p =>
    let before := if p.pos == 0 then none else cs[p.pos-1]?
    let after := cs[p.pos]?
    let atWord := before.any identBody != after.any identBody
    let ok := match kind with
      | 'A' => p.pos == 0
      | 'z' => p.pos == cs.size
      | '^' => p.pos == 0 || (multi && before == some '\n')
      | '$' => p.pos == cs.size || (multi && after == some '\n')
      | 'b' => atWord
      | _ => !atWord
    if ok then [p] else []
  | .alt a b, p => distinctEnds (runRx cs a p ++ runRx cs b p)
  | .cat a b, p => distinctEnds ((runRx cs a p).flatMap (runRx cs b))
  | .rep r lo hi greedy, p =>
    repeatRx (runRx cs r) lo hi greedy p (cs.size-p.pos)
  | .group i r, p =>
    (runRx cs r p).map fun q => {q with caps := (i,p.pos,q.pos)::q.caps.filter (fun (j,_) => j != i)}

private structure RxHit where
  start : Nat
  stop : Nat
  caps : List (Nat × Nat × Nat)

private def rxFind (r : Rx) (cs : Array Char) (atPos : Nat) : Option RxHit :=
  let rec seek : Nat → Nat → Option RxHit
    | 0, _ => none
    | n+1, i => match (runRx cs r {pos := i}).head? with
                | some p => some ⟨i,p.pos,p.caps⟩
                | none => seek n (i+1)
  seek (cs.size+1-atPos) atPos

private def rxFindAll (r : Rx) (cs : Array Char) (global : Bool) :
    Nat → Nat → Option Nat → List RxHit
  | 0, _, _ => []
  | n+1, atPos, prev =>
    match rxFind r cs atPos with
    | none => []
    | some h =>
      if !global then [h] else
      let empty := h.stop == h.start
      let rest := rxFindAll r cs global n (if empty then h.stop+1 else h.stop) (some h.stop)
      if empty && prev == some h.start then rest else h::rest

private def rxSlice (cs : Array Char) (i j : Nat) := String.ofList ((cs.extract i j).toList)

private def capPair (hit : RxHit) (i : Nat) : Option (Nat × Nat) :=
  if i == 0 then some (hit.start,hit.stop) else (hit.caps.find? (fun (j,_) => j == i)).map Prod.snd

private def capText (cs : Array Char) (hit : RxHit) (i : Nat) : Option String := do
  let (a,b) ← capPair hit i
  return rxSlice cs a b

private def matchValue (prog : RxProgram) (cs : Array Char) (hit : RxHit) : Val := Id.run do
  let info := fun (i : Nat) => match capPair hit i with
    | some (a,b) =>
      let s := rxSlice cs a b
      [("string",str s),("offset",num (rxSlice cs 0 a).utf8ByteSize),("length",num s.utf8ByteSize)]
    | none => [("string",nullV),("offset",num (-1)),("length",num 0)]
  let groups := prog.names.zipIdx.map fun (name,i) =>
    obj (info (i+1) ++ [("name",if name.isEmpty then nullV else str name)])
  return obj (info 0 ++ [("captures",arr groups)])

private def captureValue (prog : RxProgram) (cs : Array Char) (h : RxHit) : Val :=
  obj (prog.names.zipIdx.filterMap fun (nm,i) =>
    if nm.isEmpty then none else some (nm,((capText cs h (i+1)).map str).getD nullV))

private def groupId (prog : RxProgram) (name : String) : Option Nat :=
  name.toNat? <|> ((prog.names.zipIdx.find? fun (s,_) => s == name).map (fun (_,i) => i+1))

private def replaceTemplate (prog : RxProgram) (cs : Array Char) (h : RxHit) (repl : String) : String := Id.run do
  let rec go : Nat → List Char → String → String
    | 0, _, out | _, [], out => out
    | n+1, '$'::'$'::tl, out => go n tl (out.push '$')
    | n+1, '$'::tl, out =>
      let braces := tl.head? == some '{'
      let rest := if braces then tl.drop 1 else tl
      let chars := rest.takeWhile identBody
      let tail' := rest.drop chars.length
      if chars.isEmpty || (braces && tail'.head? != some '}') then go n tl (out.push '$') else
      let replacement := ((groupId prog (String.ofList chars)).bind (capText cs h)).getD ""
      go n (if braces then tail'.drop 1 else tail') (out ++ replacement)
    | n+1, c::tl, out => go n tl (out.push c)
  return go (repl.length+1) repl.toList ""

private def rxResults (op : String) (v : Val) (pat flags repl : String) : Except String (List Val) := do
  if !textVal v then need op "a string" else
    let prog ← parseRx pat flags
    let cs := v.text.toList.toArray
    let hits := rxFindAll prog.body cs (op == "sub" || op == "gsub" || op == "scan" || flags.contains 'g') (cs.size + 2) 0 none
    match op with
    | "test" => return [boolV (!hits.isEmpty)]
    | "match" => return hits.map (matchValue prog cs)
    | "capture" => return hits.map (captureValue prog cs)
    | "scan" => return hits.map fun h =>
        if prog.names.isEmpty then str (rxSlice cs h.start h.stop)
        else arr (prog.names.zipIdx.map fun (_,i) => ((capText cs h (i+1)).map str).getD nullV)
    | _ =>
      let mut out := ""
      let mut last := 0
      for h in hits do
        out := out ++ rxSlice cs last h.start ++ replaceTemplate prog cs h repl
        last := h.stop
      return [str (out ++ rxSlice cs last cs.size)]

private def regexBasic (op : String) (input : Item) (args : List (List Item)) : Option Results :=
  if !(["test","match","capture","sub","gsub","scan"].contains op) then none else some (do
    let isSub := op == "sub" || op == "gsub"
    let emptyArg : List Item := [{v := str ""}]
    let (pats,fs,rs) ← match isSub,args with
      | false,[ps] => pure (ps,emptyArg,emptyArg)
      | false,[ps,flags] => pure (ps,flags,emptyArg)
      | true,[[p,r]] => pure ([p],emptyArg,[r])
      | true,[ps,repls] => pure (ps,emptyArg,repls)
      | true,[ps,repls,flags] => pure (ps,flags,repls)
      | _,_ => need op (if isSub then "a pattern and a replacement" else "a pattern and optional flags")
    let mut results := #[]
    for p in pats do
      for f in fs do
        for r in rs do
          let xs ← rxResults op input.v p.v.text f.v.text r.v.text
          results := results ++ xs.toArray
    emitMany input results.toList)


private def pathSuffix (base path : List Val) : Option (List Val) :=
  match base,path with
  | [],p => some p
  | k::ks,j::js => if valEq k j then pathSuffix ks js else none
  | _,[] => none

-- Apply an operation at the evaluated paths, visiting children before parents.
private def atPaths (f : Val → Val) : Nat → List (List Val) → Val → Val
  | 0, _, v => v
  | n+1, ps, v => Id.run do
    if ps.isEmpty then return v
    let child := fun (k : Val) => ps.filterMap (pathSuffix [k])
    let v' := match v with
      | .seq xs m => .seq (xs.zipIdx.map fun (w,i) => atPaths f n (child (num i)) w) m
      | .obj kvs m => .obj (kvs.map fun (k,w) => (k,atPaths f n (child k) w)) m
      | _ => v
    return if ps.any List.isEmpty then f v' else v'

private def orderedKeys : Val → Val
  | .obj xs m => .obj (xs.mergeSort fun x y => valOrder x.1 y.1 != .gt) m
  | v => v

private def anchorsIn : Nat → Val → List (String × Val)
  | 0, _ => []
  | n+1, v =>
    let others := match v with
      | .scalar .. => []
      | .seq xs _ => xs.flatMap (anchorsIn n)
      | .obj kvs _ => kvs.flatMap fun (k,w) => anchorsIn n k ++ anchorsIn n w
    if v.ann.anchor.isEmpty then others else (v.ann.anchor,v) :: others

private def mapFields : Val → List (Val × Val)
  | .obj xs _ => xs
  | _ => []

private def expandAliases (table : List (String × Val)) : Nat → List String → Val → Val
  | 0, _, v => v
  | n+1, seen, v =>
    let ref := v.ann.alias
    let m := {v.ann with anchor := "", alias := ""}
    if !ref.isEmpty then
      if seen.contains ref then nullV else
        match table.find? (fun e => e.1 == ref) with
        | some (_,w) => expandAliases table n (ref::seen) w
        | none => v
    else match v with
      | .scalar s _ => .scalar s m
      | .seq xs _ => .seq (xs.map (expandAliases table n seen)) m
      | .obj kvs _ => Id.run do
        let mut merged := []
        let mut localPairs := []
        for (k,w) in kvs do
          let w' := expandAliases table n seen w
          if k.tag == "!!merge" || (k.text == "<<" && k.ann.style.isEmpty) then
            let entries := match w' with | .seq xs _ => xs.flatMap mapFields | _ => mapFields w'
            for (l,x) in entries do
              merged := upsertKey merged l x (fun old _ => old) true
          else localPairs := (expandAliases table n seen k,w')::localPairs
        return .obj (localPairs.reverse.foldl (fun acc (k,w) => upsertKey acc k w (fun _ x => x) true) merged) m

private def setPathV : List Val → Val → Val → Except String Val
  | [], _, newVal => pure newVal
  | k::ks, v, newVal => do
    let child := (lookup? v k).getD nullV
    let w ← setPathV ks child newVal
    match v with
    | .obj kvs m => return .obj (upsertKey kvs k w (fun _ x => x) true) m
    | .seq xs m =>
      let some i := idx? k.text xs.length | throw "invalid sequence index in path"
      let xs' := if i < xs.length then xs.set i w else xs ++ List.replicate (i-xs.length) nullV ++ [w]
      return .seq xs' m
    | _ =>
      if v.tag != "!!null" then throw ("cannot index " ++ v.tag ++ " in setpath") else
      if k.tag == "!!int" then
        let some i := k.text.toNat? | throw "invalid sequence index in path"
        return arr (List.replicate i nullV ++ [w])
      else return .obj [(k,w)] {}

private def delPathsV : Nat → List (List Val) → Val → Option Val
  | 0, _, v => some v
  | n+1, ps, v => do
    if ps.any List.isEmpty then none
    else if ps.isEmpty then return v
    else match v with
      | .seq xs m =>
        return .seq (xs.zipIdx.filterMap fun (w,i) => delPathsV n (ps.filterMap fun p => do
          let k::ks := p | none
          if idx? k.text xs.length == some i then return ks else none) w) m
      | .obj kvs m => return .obj (kvs.filterMap fun (k,w) => (delPathsV n (ps.filterMap (pathSuffix [k])) w).map (k,·)) m
      | _ => return v

private def pathBasic (op : String) (input : Item) (args : List (List Item)) : Option Results :=
  match op with
  | "sort_keys" | "sortkeys" | "explode" =>
    let f := if op == "explode" then expandAliases (anchorsIn 512 input.v) 512 [] else orderedKeys
    let targets := if args.isEmpty then [[]] else args.flatten.filterMap (fun i => pathSuffix input.path i.path)
    some (emit input (atPaths f 512 targets input.v))
  | "setpath" => some (do
      let [paths,vals] := args | need op "an array path and value"
      let mut items := #[]
      for i in paths do
        let p ← seqOnly op i.v
        for x in vals do items := items.push {input with v := ← setPathV p input.v x.v}
      return items.toList)
  | "delpaths" => some (argMap op input args (fun a => do
      let paths ← seqOnly op a
      let ps ← paths.mapM (seqOnly op)
      return (delPathsV 512 ps input.v).getD nullV))
  | _ => none

private def numericBasic (op : String) (input : Item) : Option Results :=
  if !(["abs","floor","ceil","round"].contains op) then none else some (do
    if !numeric input.v then need op "a number" else
      let some d := decimal? input.v.text | need op "a finite number"
      if op == "abs" then
        emit input (.scalar (decimalText {d with mant := Int.ofNat d.mant.natAbs}) input.v.ann)
      else
        let base := (10 : Int)^d.scale
        let z := match op with
          | "floor" => d.mant / base
          | "ceil" => - ((-d.mant)/base)
          | _ => if d.mant < 0 then - ((-d.mant + base/2) / base) else (d.mant + base/2)/base
        emit input (num z))

private def unixStamp? (v : Val) (seconds : Bool) : Option Stamp := do
  let d ← decimal? v.text
  return {nanos := Int.tdiv (d.mant * (if seconds then billion else 1)) (10^d.scale)}

private def stampV (s : Stamp) := Val.scalar (stampText s) {tag := "!!timestamp"}

private def dateBasic (cfg : Settings) (op : String) (input : Item) (args : List (List Item)) : Option Results :=
  let v := input.v
  match op with
  | "now" =>
    (unixStamp? (str (opt cfg "now-seconds")) true).map (fun s => emit input (stampV s))
  | "to_unix" | "to_unix_ns" | "format_datetime" => some (do
      let some s := stamp? v.text | throw ("cannot parse datetime: " ++ v.text)
      if op == "format_datetime" then argMap op input args (fun layout => pure (str (layoutTime s layout.text)))
      else emit input (num (if op == "to_unix" then s.nanos / billion else s.nanos)))
  | "from_unix" | "from_unix_ns" => some (do
      let some s := unixStamp? v (op == "from_unix") | throw ("cannot parse unix time: " ++ v.text)
      emit input (stampV s))
  | _ => none

/-- Dispatch a built-in on one input. Unknown operators are left to the surrounding evaluator. -/
def basic (cfg env : Settings) (op : String) (input : Item)
    (args : List (List Item)) : Option Results :=
  let name := op.toLower
  metaBasic name input <|> arrayBasic name input args <|> stringBasic name input args <|>
    pathBasic name input args <|> dateBasic cfg name input args <|> numericBasic name input <|>
    envBasic cfg env name input args <|> regexBasic name input args <|> encodeBasic name input <|> streamBasic name input args


/-- The complete value/stream operator interface expected by the evaluator. -/
def hooks (cfg env : Settings) : Hooks := ⟨basic cfg env, binary, none⟩

end Yq.Builtins

