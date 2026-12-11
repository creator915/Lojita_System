import Mill.Types
import Mill.Regex
import Std.Data.HashMap.Basic
namespace Mill.More
open Mill.Types

private def allOpts (c : Cmd) (k : String) : List String :=
  (c.opts.filter (·.1 == k)).map Prod.snd

private def lastSwitch (c : Cmd) (flags : List String) (d : String) : String :=
  ((c.opts.reverse.find? fun p => flags.contains p.1).map Prod.fst).getD d

private def values (rs : Rows) (f : String → V → V) : Rows :=
  rs.map fun r => {r with fs := r.fs.map fun (k,v) => (k, f k v)}

private def uniqueFields (fs : Fields) : Fields :=
  fs.foldl (fun xs p => set xs p.1 p.2) []

private def altPairs : Fields → Fields
  | (_,k)::(_,v)::xs => (k.s,v)::altPairs xs
  | [(_,k)] => [(k.s, emptyV)]
  | [] => []

private def altkv (rs : Rows) : Rows :=
  rs.map fun r => {r with fs := uniqueFields (altPairs r.fs)}

private def white (c : Char) : Bool :=
  let i := c.toNat
  (9 <= i && i <= 13) || i == 32 || i == 133 || i == 160 || i == 5760 ||
    (8192 <= i && i <= 8202) || i == 8232 || i == 8233 || i == 8239 || i == 8287 || i == 12288

private def clean (s : String) : String := Id.run do
  let mut out := ""
  let mut gap := false
  for c in s.toList do
    if white c then gap := !out.isEmpty
    else
      if gap then out := out.push ' '
      out := out.push c
      gap := false
  return out

-- Extend Lean's ASCII case operations for common single-codepoint mappings.
private def letter (upper : Bool) (c : Char) : Char := Id.run do
  let n := c.toNat
  if n < 128 then return if upper then c.toUpper else c.toLower
  if upper then
    if c == 'ÿ' then return 'Ÿ'
    if c == 'ı' then return 'I'
    if c == 'ς' then return 'Σ'
    if c == 'ſ' then return 'S'
  else
    if c == 'Ÿ' then return 'ÿ'
    if c == 'İ' then return 'i'
    if c == 'ẞ' then return 'ß'
  for (a,b,d) in [(192,214,32),(216,222,32),(913,929,32),(931,939,32),
                  (1040,1071,32),(1024,1039,80),(1329,1366,48),(65313,65338,32)] do
    if upper && a+d <= n && n <= b+d then return Char.ofNat (n-d)
    if !upper && a <= n && n <= b then return Char.ofNat (n+d)
  for (a,b) in [(256,303),(306,311),(313,328),(330,375),(377,382),
                (460,477),(478,495),(504,543),(1120,1153),(7680,7829),(7840,7935)] do
    if a <= n && n <= b then
      return Char.ofNat (n - ((n-a)%2) + if upper then 0 else 1)
  return c

private def changeCase (mode s : String) : String := Id.run do
  if mode == "-u" || mode == "-l" then return s.map (letter (mode == "-u"))
  let mut initial := true
  let mut out := ""
  for c in s.toList do
    out := out.push (if initial then letter true c else c)
    initial := mode == "-t" && (white c || (c.toNat < 128 && !c.isAlphanum && c != '_'))
  return out

private def transformStrings (c : Cmd) (rs : Rows) : Rows :=
  let ks := (allOpts c "-f").flatMap csvList
  let mode := lastSwitch c ["-u","-l","-s","-t"] "-u"
  let f := match c.name with
    | "unspace" => fun (s : String) => s.replace " " (c.opt "-f" "_")
    | "clean-whitespace" => clean
    | _ => changeCase mode
  let onKeys := !(c.has "-v" || c.has "--values-only")
  let onValues := !(c.has "-k" || c.has "--keys-only")
  rs.map fun r =>
    let fs := r.fs.map fun (k,v) =>
      if c.name == "case" && !ks.isEmpty && !ks.contains k then (k,v)
      else
        (if onKeys then f k else k,
         if onValues && v.k == "string" then str (f v.s) else v)
    {r with fs := if onKeys then uniqueFields fs else fs}

private def literalSub (a b s : String) : String :=
  if a.isEmpty then b ++ s else
    match s.splitOn a with
    | x::y::ys => x ++ b ++ String.intercalate a (y::ys)
    | _ => s

private def substitutions (c : Cmd) (rs : Rows) : Rows :=
  let ks := (allOpts c "-f").flatMap csvList
  let pats := allOpts c "-r"
  let a := c.args.headD ""
  let b := c.args[1]?.getD ""
  values rs fun k v =>
    if (v.k == "string" || v.k == "empty") &&
       (c.has "-a" || ks.contains k || pats.any (fun p => Mill.Regex.matches p k)) then
      str (if c.name == "ssub" then literalSub a b v.s
        else Mill.Regex.replace a b v.s (c.name == "gsub"))
    else v

-- Stable grouping, without concatenating group keys with a data-dependent delimiter.
-- Rows lacking the requested fields pass through before the buffered output.
private def grouped (rs : Rows) (key : Row → Option Fields)
    (finish : Row → Rows → Row) : Rows := Id.run do
  let mut groups : Std.HashMap (List (String × String)) Rows := {}
  let mut order := []
  let mut pass := []
  for r in rs do
    match key r with
    | none => pass := r :: pass
    | some fs =>
      let sig := fs.map fun (k,v) => (k,v.s)
      let prev := groups.getD sig []
      if prev.isEmpty then order := sig :: order
      groups := groups.insert sig (r::prev)
  let mut out := []
  for sig in order do
    let rows := (groups.getD sig []).reverse
    if let r::_ := rows then
      out := finish r rows :: out
  return pass.reverse ++ out

private def wide (rs : Rows) (label data : String) : Rows :=
  let other := fun (r : Row) => erase (erase r.fs label) data
  grouped rs (fun r =>
    if (r.get label).missing || (r.get data).missing then none else some (other r))
    fun first group =>
      let fs := group.foldl (fun fs r => set fs (r.get label).s (r.get data)) (other first)
      {first with fs}

private def reshape (c : Cmd) (rs : Rows) : Rows := Id.run do
  if let [label,data] := c.list "-s" then return wide rs label data
  let [label,data] := c.list "-o" | return rs
  let ks := (allOpts c "-i").flatMap csvList
  let pats := allOpts c "-r"
  return rs.flatMap fun r =>
    let take := if pats.isEmpty then select r.fs ks else
      r.fs.filter fun (k,_) => pats.any (fun p => Mill.Regex.matches p k)
    let rest := r.fs.filter fun (k,_) => !(take.any (·.1 == k))
    if take.isEmpty then [r] else
      take.map fun (k,v) => {r with fs := set (set rest label (str k)) data v}

private def separator (s : String) : String :=
  match s with
  | "space" => " "
  | "tab" | "\\t" => "\t"
  | "comma" => ","
  | "semicolon" => ";"
  | "colon" => ":"
  | "pipe" => "|"
  | "equals" => "="
  | "newline" | "lf" | "\\n" => "\n"
  | "cr" | "\\r" => "\r"
  | "crlf" | "\\r\\n" => "\r\n"
  | "us" | "unit-separator" => "\x1f"
  | "rs" | "record-separator" => "\x1e"
  | _ => s

private structure NestOpts where
  explode : Bool := false
  pairs : Bool := false
  records : Bool := false
  fs : String := ";"
  ps : String := ":"

private def parseNest (c : Cmd) : NestOpts :=
  c.opts.foldl (fun o (k,s) =>
    match k with
    | "--explode" => {o with explode := true}
    | "--implode" => {o with explode := false}
    | "--values" => {o with pairs := false}
    | "--pairs" => {o with pairs := true}
    | "--across-records" => {o with records := true}
    | "--across-fields" => {o with records := false}
    | "--nested-fs" => {o with fs := separator s}
    | "--nested-ps" => {o with ps := separator s}
    | "--evar" | "--ivar" =>
      {o with explode := k == "--evar", pairs := false, records := true, fs := separator s}
    | _ => o) ({} : NestOpts)

private def separate (s sep : String) : List String :=
  if sep.isEmpty then s.toList.map String.singleton else s.splitOn sep

private def parts (o : NestOpts) (k : String) (v : V) : Fields :=
  (separate v.s o.fs).zipIdx.map fun (s,i) =>
    let name := if o.records then k else k ++ "_" ++ toString (i+1)
    if !o.pairs then (name,infer s)
    else match separate s o.ps with
      | a::b::bs => (a,infer (String.intercalate o.ps (b::bs)))
      | _ => (name,infer s)

private def explodeRow (o : NestOpts) (want : String → Bool) (r : Row) : Rows := Id.run do
  let mut rows : List Fields := [[]]
  for (k,v) in r.fs do
    if want k then
      let xs := parts o k v
      if o.records then
        rows := rows.flatMap fun fs => xs.map fun (a,b) => set fs a b
      else
        rows := rows.map fun fs => xs.foldl (fun acc p => set acc p.1 p.2) fs
    else
      rows := rows.map fun fs => set fs k v
  return rows.map fun fs => {r with fs}

private def indexedName (k : String) : Option String := do
  let digits::rev := (k.splitOn "_").reverse | none
  if digits.toNat?.isSome && !rev.isEmpty then return String.intercalate "_" rev.reverse
  else none

private def implodeFields (o : NestOpts) (want : String → Bool) (r : Row) : Row := Id.run do
  let mut fs : Fields := []
  let mut seen := []
  for (k,v) in r.fs do
    match indexedName k with
    | some base =>
      if want base || want k then
        let s := if seen.contains base then (get fs base).s ++ o.fs ++ v.s else v.s
        fs := set fs base (str s)
        seen := base :: seen
      else fs := set fs k v
    | none => fs := set fs k v
  return {r with fs}

private def nest (c : Cmd) (rs : Rows) : Rows :=
  let o := parseNest c
  let want := fun k => if c.has "-r" then Mill.Regex.matches (c.opt "-r") k else c.opt "-f" == k
  if o.explode then rs.flatMap (explodeRow o want)
  else if !o.records then rs.map (implodeFields o want)
  else grouped rs (fun r =>
      if r.keys.any want then some (r.fs.filter fun (k,_) => !want k) else none)
    fun r group =>
      let fs := r.fs.map fun (k,v) =>
        if want k then
          (k,str (String.intercalate o.fs (group.map fun row => (row.get k).s)))
        else (k,v)
      {r with fs}

-- Use March as the first month: the leap day then ends the year.
private def civilDate (days : Int) : String :=
  let z := days + 719468
  let era := z / 146097
  let doe := z % 146097
  let yoe := (doe - doe/1460 + doe/36524 - doe/146096) / 365
  let doy := doe - (365*yoe + yoe/4 - yoe/100)
  let mp := (5*doy + 2)/153
  let day := doy - (153*mp + 2)/5 + 1
  let month := if mp < 10 then mp+3 else mp-9
  let yr := era*400 + yoe + if month <= 2 then 1 else 0
  (if yr < 0 then "-" else "") ++ pad0 (toString yr.natAbs) 4 ++ "-" ++
    pad0 (toString month) 2 ++ "-" ++ pad0 (toString day) 2

def epochNanos (v : V) (scale : Nat) : Int :=
  if v.k == "int" then v.i * Int.ofNat (1000000000 / scale)
  else
    let x := v.f / nf scale
    let t := x.toInt64.toInt
    t * 1000000000 + ((x - iFloat t) * 1000000000).toInt64.toInt

def timestamp (n : Int) (p : Nat) (dateOnly : Bool) : String := Id.run do
  let t := n / 1000000000
  let date := civilDate (t / 86400)
  if dateOnly then return date
  let two := fun (x : Int) => pad0 (toString (x % 60)) 2
  let frac := if p == 0 then "" else
    "." ++ ((pad0 (toString (n % 1000000000)) 9).take p).toString
  return date ++ "T" ++ pad0 (toString (t / 3600 % 24)) 2 ++ ":" ++
    two (t / 60) ++ ":" ++ two t ++ frac ++ "Z"

private def utc (c : Cmd) (rs : Rows) : Rows :=
  let ks := c.args.flatMap csvList
  let scale := match lastSwitch c ["--millis","--micros","--nanos"] "" with
    | "--millis" => 1000
    | "--micros" => 1000000
    | "--nanos" => 1000000000
    | _ => 1
  let p := c.opts.foldl (fun n (k,_) =>
    if k.length == 2 && k.startsWith "-" then (noSign k).toNat?.getD n else n) 0
  values rs fun k v =>
    if ks.contains k && v.numeric then str (timestamp (epochNanos v scale) p (c.name == "sec2gmtdate"))
    else v

private def bars (c : Cmd) (rs : Rows) : Rows :=
  let ks := (allOpts c "-f").flatMap csvList
  let auto := c.has "--auto"
  let bounds := ks.map fun k =>
    if !auto then (k,((readFloat (c.opt "--lo")).getD 0,(readFloat (c.opt "--hi")).getD 100))
    else
      let nums := rs.filterMap fun r =>
        let v := r.get k
        if v.numeric then some v.f else none
      let first := nums.headD 0
      (k,nums.foldl (fun b x => (min b.1 x,max b.2 x)) (first,first))
  let w := min (c.num "-w" 40) 1000000
  let repeatStr := fun n s => String.join (List.replicate n s)
  let fill := c.opt "-c" "*"
  let blank := c.opt "-b" "."
  let mark := c.opt "-x" "#"
  values rs fun k v => Id.run do
    let some (lo,hi) := bounds.lookup k | return v
    if !v.numeric then return v
    let x := v.f
    let n := if hi == lo then 0 else min w ((x-lo)/(hi-lo)*nf w).toUInt64.toNat
    let s :=
      if w == 0 then ""
      else if x < lo then mark ++ repeatStr (w-1) blank
      else if x > hi then repeatStr (w-1) fill ++ mark
      else repeatStr n fill ++ repeatStr (w-n) blank
    return str (if auto then "[" ++ floatStr lo ++ "]" ++ s ++ "[" ++ floatStr hi ++ "]" else s)

-- In the String layer, raw Latin-1 bytes can be expanded from a UTF-8
-- byte string, but a non-UTF-8 result must remain in Latin-1 code points.
private def recodeString (toUTF8 : Bool) (s : String) : String :=
  if toUTF8 then
    String.ofList (s.toUTF8.data.toList.map fun b => Char.ofNat b.toNat)
  else
    let bs := s.toList.map fun c => (if c.toNat <= 255 then c.toNat else 63).toUInt8
    (String.fromUTF8? bs.toByteArray).getD (String.ofList (bs.map fun b => Char.ofNat b.toNat))

private def recode (toUTF8 : Bool) : V → V
  | .atom k s => if k == "string" then str (recodeString toUTF8 s) else .atom k s
  | .arr xs => .arr (xs.map (fun v => recode toUTF8 v))
  | .obj fs => .obj (fs.map (fun p => (p.1,recode toUTF8 p.2)))
termination_by v => sizeOf v
decreasing_by
  all_goals
    rename_i h
    have t := List.sizeOf_lt_of_mem h
    first | (simp; omega) | (cases p; simp at *; omega)

private def baseString (n base : Nat) (upper : Bool) : String := Id.run do
  let mut digits := []
  let mut x := n
  for _ in [:n.log2+1] do
    let d := x % base
    let code := if d < 10 then 48+d else (if upper then 55 else 87)+d
    digits := Char.ofNat code :: digits
    x := x/base
    if x == 0 then break
  return String.ofList digits

private def trimFraction (s : String) : String :=
  if s.contains '.' then
    let t := String.ofList ((s.toList.reverse.dropWhile (· == '0')).reverse)
    if t.endsWith "." then (t.dropEnd 1).toString else t
  else s

-- Round to significant digits before selecting fixed vs exponential notation.
private def decimal (x : Float) (conv : Char) (prec : Option Nat) (alt : Bool) : String := Id.run do
  let kind := conv.toLower
  let p := prec.getD 6
  if kind == 'f' then return fixed x p ++ if p == 0 && alt then "." else ""
  let general := kind == 'g'
  let sig := if general then max 1 p else p+1
  let (m,u,d) := fracBits x
  let a := m*u
  let mut e := if a == 0 then (0 : Int) else
    Int.ofNat (toString a).length - Int.ofNat (toString d).length
  if a != 0 && a*10^(-e).toNat < d*10^e.toNat then e := e-1
  let k := (Int.ofNat sig)-1-e
  let mut q := qrRound (a*10^k.toNat) (d*10^(-k).toNat)
  if q >= 10^sig then
    e := e+1
    q := q/10
  let sci := !general || e < -4 || e >= Int.ofNat sig
  let pos := (if sci then 0 else e) - Int.ofNat (sig-1)
  let mant := fmtDecimal q pos
  let t := if general && !alt then trimFraction mant
    else if alt && !mant.contains '.' then mant ++ "." else mant
  if !sci then return t
  return t ++ (if conv == kind then "e" else "E") ++
    (if e < 0 then "-" else "+") ++ pad0 (toString e.natAbs) 2

private def takeNumber (xs : List Char) : Option Nat × List Char :=
  let ds := xs.takeWhile Char.isDigit
  ((String.ofList ds).toNat?.map (min 100000),xs.drop ds.length)

def render (fmt : String) (v : V) (asFloat : Bool) : String := Id.run do
  let fmt := fmt.replace "%%" "\x01"
  let pre := fmt.toList.takeWhile (· != '%')
  let xs := fmt.toList.drop (pre.length+1)
  let flags := xs.takeWhile fun x => "-+ #0".contains x
  let (width,xs) := takeNumber (xs.drop flags.length)
  let (prec,xs) := if xs.head? == some '.' then
      let (n,rest) := takeNumber xs.tail
      (some (n.getD 0),rest)
    else (none,xs)
  let conv::post := xs.dropWhile (· == 'l') | return fmt.replace "\x01" "%"
  let left := flags.contains '-'
  let alt := flags.contains '#'
  let mut zero := flags.contains '0' && !left
  let mut sign := if flags.contains '+' then "+" else if flags.contains ' ' then " " else ""
  let mut body := v.s
  if asFloat then
    if v.f < 0 then sign := "-"
    body := decimal v.f.abs conv prec alt
  else if v.k == "int" then
    let base := match conv with
      | 'x' | 'X' => 16
      | 'o' | 'O' => 8
      | 'b' => 2
      | _ => 10
    let n := v.i
    if n < 0 then sign := "-"
    if alt && base != 10 then
      sign := sign ++ (if base == 16 then (if conv == 'x' then "0x" else "0X")
                       else if base == 2 then "0b" else "0")
    body := baseString n.natAbs base (conv == 'X')
    if let some p := prec then
      zero := false
      body := if p == 0 && n == 0 then "" else pad0 body p
  else
    sign := ""
    if let some p := prec then body := (body.take p).toString
    if conv == 'q' then body := "\"" ++ body.replace "\"" "\\\"" ++ "\""
  let n := width.getD 0 - (sign.length + body.length)
  let result := if zero then sign ++ rep n '0' ++ body
    else if left then sign ++ body ++ rep n ' '
    else rep n ' ' ++ sign ++ body
  return (String.ofList pre ++ result ++ String.ofList post).replace "\x01" "%"

private def formatValues (c : Cmd) (rs : Rows) : Rows :=
  let fi := c.opt "-i" "%d"
  let ff := c.opt "-f" "%f"
  let fs := c.opt "-s" "%s"
  values rs fun _ v =>
    if v.k == "float" || (v.k == "int" && c.has "-n") then str (render ff v true)
    else if v.k == "int" then str (render fi v false)
    else if v.k == "string" || v.k == "empty" then str (render fs v false)
    else v

def run (c : Cmd) (rs : Rows) : Result := ok <|
  match c.name with
  | "altkv" => altkv rs
  | "bar" => bars c rs
  | "case" | "clean-whitespace" | "unspace" => transformStrings c rs
  | "format-values" => formatValues c rs
  | "sub" | "ssub" | "gsub" => substitutions c rs
  | "reshape" => reshape c rs
  | "nest" => nest c rs
  | "sec2gmt" | "sec2gmtdate" => utc c rs
  | "latin1-to-utf8" | "utf8-to-latin1" => values rs fun _ => recode (c.name == "latin1-to-utf8")
  | _ => rs

end Mill.More

