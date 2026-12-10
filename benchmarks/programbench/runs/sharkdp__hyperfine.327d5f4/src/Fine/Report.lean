import Fine.Types
namespace Fine.Report

open Fine.Types

private def blanks (n : Nat) := String.ofList (List.replicate n ' ')
private def zeros (n : Nat) := String.ofList (List.replicate n '0')
private def pad (n : Nat) (s : String) := blanks (n - s.length) ++ s

-- Midpoint ties round to the even numeral.
private def nearest (a b : Nat) : Nat :=
  let q := a / b
  let twice := (a % b) * 2
  if twice > b || (twice == b && q % 2 == 1) then q + 1 else q

-- For finite nonnegative x, lo/d and hi/d are its rounding boundaries.
private structure Bin where
  x : Nat
  lo : Nat
  hi : Nat
  d : Nat
  even : Bool

private def bin (f : Float) : Bin :=
  let bits := f.toBits.toNat
  let exp := (bits / 2^52) % 2048
  let frac := bits % 2^52
  let m := frac + (if exp == 0 then 0 else 2^52)
  let e := max exp 1
  let a := 2^(e - 1075)
  let d := 4 * 2^(1075 - e)
  let c := 4 * m
  ⟨c*a, (c - (if exp > 1 && frac == 0 then 1 else 2))*a, (c+2)*a, d, m%2 == 0⟩

private def fixed (places : Nat) (f : Float) : String :=
  if f.isNaN then "NaN" else if f.isInf then "inf" else
  let b := bin f
  let k := 10^places
  let q := nearest (b.x*k) b.d
  let whole := toString (q/k)
  let tail := toString (q%k)
  if places == 0 then whole else whole ++ "." ++ zeros (places - tail.length) ++ tail

private def pow10 (e : Int) := 10^e.toNat

private def order10 (a b : Nat) : Int :=
  let e := Int.ofNat (toString a).length - Int.ofNat (toString b).length
  if a * pow10 (-e) < b * pow10 e then e-1 else e

-- Scan decimal grids from coarse to fine; stop at the first grid meeting
-- the binary rounding interval. At most 17 significant digits are needed.
private def digits (b : Bin) (e : Int) : Nat → Nat × Int
  | 0 => (nearest (b.x * pow10 (-e)) (b.d * pow10 e), e)
  | n+1 =>
    let scale := pow10 (-e)
    let d := b.d * pow10 e
    let q := nearest (b.x*scale) d
    let ok := fun i =>
      let v := i*d
      let l := b.lo*scale
      let h := b.hi*scale
      (l < v && v < h) || (b.even && (v == l || v == h))
    if ok q then (q, e) else if ok (q+1) then (q+1, e)
    else if ok (q-1) then (q-1, e) else digits b (e-1) n

private def dec (json : Bool) (x : Float) : String :=
  if x.isNaN || x.isInf then (if json then "null" else if x.isNaN then "NaN" else "inf")
  else if x == 0 then (if json then "0.0" else "0")
  else
    let b := bin x
    let (q,e) := digits b (order10 b.x b.d) 17
    let (q,e) := if q % 10 == 0 then (q/10, e+1) else (q,e)
    let ds := toString q
    let point := Int.ofNat ds.length + e
    if json && (point ≤ -5 || point > 16) then
      let t := (ds.drop 1).toString
      (ds.take 1).toString ++ (if t.isEmpty then "" else "." ++ t) ++ "e" ++ toString (point-1)
    else if point ≤ 0 then "0." ++ zeros (-point).toNat ++ ds
    else if e ≥ 0 then ds ++ zeros e.toNat ++ (if json then ".0" else "")
    else (ds.take point.toNat).toString ++ "." ++ (ds.drop point.toNat).toString

private def wall (ns : Nat) : Float :=
  (ns / 1000000000).toFloat + (ns % 1000000000).toFloat * 1.0e-9

private def cpu (ns : Nat) : Float :=
  if ns % 1000 != 0 then wall ns
  else (ns / 1000000000).toFloat + (ns % 1000000000 / 1000).toFloat * 1.0e-6

private def avg (xs : List Float) : Float :=
  xs.foldl (· + ·) 0 / (max 1 xs.length).toFloat

private structure Row where
  res : Result
  idx : Nat
  times : List Float
  mean : Float
  dev : Option Float
  med : Float
  user : Float
  sys : Float
  lo : Float
  hi : Float

private def row (r : Result) (idx : Nat := 0) : Row := Id.run do
  let xs := r.samples.map fun s => wall s.realNs
  let n := xs.length
  let sorted := (xs.mergeSort (· ≤ ·)).toArray
  let mu := avg xs
  let dev := if n < 2 then none else some <| Float.sqrt <|
    (xs.foldl (fun acc x => acc + (x-mu)*(x-mu)) 0) / (n-1).toFloat
  let med := if n % 2 == 1 then sorted[n/2]?.getD 0 else
    (sorted[n/2-1]?.getD 0 + sorted[n/2]?.getD 0) / 2
  return ⟨r, idx, xs, mu, dev, med, avg (r.samples.map (fun s => cpu s.userNs)),
    avg (r.samples.map (fun s => cpu s.sysNs)), sorted[0]?.getD 0, sorted[n-1]?.getD 0⟩

private def rows (rs : List Result) : List Row :=
  rs.zipIdx.map fun (r,i) => row r i

private def byTime (rs : List Row) := rs.mergeSort fun a b => a.mean ≤ b.mean

private structure Scale where
  label : String
  factor : Float
  places : Nat

private def scaleFor (unit : String) (t : Float) : Scale :=
  let sec : Scale := ⟨"s",1,3⟩
  let ms : Scale := ⟨"ms",1000,1⟩
  let us : Scale := ⟨"µs",1000000,1⟩
  match unit with
  | "second" | "s" => sec
  | "millisecond" | "ms" => ms
  | "microsecond" | "µs" | "us" => us
  | _ => if t < 0.001 then us else if t < 1 then ms else sec

private def Scale.num (u : Scale) (t : Float) := fixed u.places (t * u.factor)
private def Scale.time (u : Scale) (t : Float) := u.num t ++ " " ++ u.label

private def paint (p : Plan) (code s : String) : String :=
  if p.style == "color" || p.style == "full" then
    "\x1b[" ++ code ++ "m" ++ s ++ "\x1b[0m"
  else s

-- The caller supplies the one-based benchmark number.
def header (p : Plan) (n : Nat) (b : Bench) : String :=
  if p.style == "none" then "" else
    paint p "1" "Benchmark " ++ paint p "1" (toString n) ++ ": " ++ b.name ++ "\n"

def timing (p : Plan) (r : Result) : String := Id.run do
  if p.style == "none" || r.samples.isEmpty then return ""
  let a := row r
  let u := scaleFor p.timeUnit a.mean
  let c := paint p
  let val := fun col t => c col (pad 8 (u.time t))
  let usage := "[User: " ++ c "34" (u.time a.user) ++ ", System: " ++ c "34" (u.time a.sys) ++ "]\n"
  match a.dev with
  | none =>
    return "  Time (" ++ c "1;32" "abs" ++ " ≡):        " ++
      val "1;32" a.mean ++ "               " ++ usage ++ " \n"
  | some d =>
    return "  Time (" ++ c "1;32" "mean" ++ " ± " ++ c "32" "σ" ++ "):     " ++
      val "1;32" a.mean ++ " ± " ++ val "32" d ++ "    " ++ usage ++
      "  Range (" ++ c "36" "min" ++ " … " ++ c "35" "max" ++ "):   " ++
      val "36" a.lo ++ " … " ++ val "35" a.hi ++ "    " ++
      c "2" (toString r.samples.length ++ " runs") ++ "\n \n"

private def shortWarning :=
  "Command took less than 5 ms to complete. Note that the results might be inaccurate because hyperfine can not calibrate the shell startup time much more precise than this limit. You can try to use the `-N`/`--shell=none` option to disable the shell completely."

private def outlierWarning (p : Plan) (a : Row) : List String := Id.run do
  if a.times.length < 3 then return []
  let deviations := ((a.times.map fun x => Float.abs (x - a.med)).mergeSort (· ≤ ·)).toArray
  let n := deviations.size
  let mad := (deviations[(n-1)/2]?.getD 0 + deviations[n/2]?.getD 0) / 2
  let bound := 3.5 * mad / 0.6745
  let first := a.times.head?.getD 0
  if first > a.med + bound then
    let tm := (scaleFor "auto" first).time first
    return ["The first benchmarking run for this command was significantly slower than the rest (" ++
      tm ++ "). This could be caused by (filesystem) caches that were not filled until after the first run. " ++
       (if p.warmup > 0 then "You are already using the '--warmup' option which helps to fill these caches before the actual benchmark. You can either try to increase the warmup count further or re-run this benchmark on a quiet system in case it was a random outlier. Alternatively, consider using the '--prepare' option to clear the caches before each timing run."
       else "You should consider using the '--warmup' option to fill those caches before the actual benchmark. Alternatively, use the '--prepare' option to clear the caches before each timing run.")]
  if a.times.any (fun x => Float.abs (x - a.med) > bound) then
    return ["Statistical outliers were detected. Consider re-running this benchmark on a quiet system without any interferences from other programs. It might help to use the '--warmup' or '--prepare' options."]
  return []

def warnings (p : Plan) (r : Result) : String := Id.run do
  if r.samples.isEmpty then return ""
  let a := row r
  let ws := (if p.shell != "none" && a.lo < 0.005 then [shortWarning] else []) ++
    (if r.samples.any (fun s => s.exitCode != 0) then ["Ignoring non-zero exit code."] else []) ++
    outlierWarning p a
  if ws.isEmpty then return ""
  return " \n" ++ String.join (ws.map fun w => "  " ++ paint p "33" "Warning" ++ ": " ++ w ++ "\n")

private def zeroNote :=
  "Note: The benchmark comparison could not be computed as some benchmark times are zero. This could be caused by background interference during the initial calibration phase of hyperfine, in combination with very fast commands (faster than a few milliseconds). Try to re-run the benchmark on a quiet system. If you did not do so already, try the --shell=none/-N option. If it does not help either, you command is most likely too fast to be accurately benchmarked by hyperfine.\n"

-- Ratio of two independent measurements, with propagated sample deviations.
private def relative (a b : Row) : Float × Option Float :=
  let k := a.mean / b.mean
  (k, do
    let d ← a.dev
    let f ← b.dev
    let x := d / a.mean
    let y := f / b.mean
    return k * Float.sqrt (x*x + y*y))

private def compareLine (p : Plan) (base other : Row) : String :=
  let slower := base.mean > other.mean
  let (k, d) := if slower then relative base other else relative other base
  paint p "1;32" (pad 8 (fixed 2 k)) ++
    (d.map (fun s => " ± " ++ paint p "32" (fixed 2 s))).getD "" ++
    (if slower then " times slower than " else " times faster than ") ++
    paint p "35" other.res.bench.name ++ "\n"

-- stdout and stderr respectively.
def summary (p : Plan) (results : List Result) : String × String := Id.run do
  if p.style == "none" || results.length < 2 then return ("","")
  let rs := rows results
  if rs.any (fun a => a.mean == 0) then return ("",zeroNote)
  let sorted := byTime rs
  let some best := sorted.head? | return ("","")
  let base := (rs.find? fun a => a.res.bench.isRef).getD best
  if p.sort == "command" then
    let lines := rs.map fun a =>
      let (ratio, dev) := if a.idx == base.idx then (1, none)
        else if a.mean < base.mean then relative base a else relative a base
      let sd := match dev with
        | none => blanks 8
        | some d => " ± " ++ paint p "32" (pad 5 (fixed 2 d))
      "  " ++ paint p "1;32" (pad 10 (fixed 2 ratio)) ++ sd ++ "  " ++ a.res.bench.name ++ "\n"
    return (paint p "1" "Relative speed comparison" ++ "\n" ++ String.join lines, "")
  let ordered := sorted
  let tailLines := (ordered.filter (·.idx != base.idx)).map (compareLine p base)
  return (paint p "1" "Summary" ++ "\n  " ++ paint p "36" base.res.bench.name ++ " ran\n" ++
    String.join tailLines, "")

private def machineName (b : Bench) : String := b.exportName.getD b.name

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then n + 48 else n - 10 + 97)

private def jsonStr (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c => match c with
    | '"' => "\\\""
    | '\\' => "\\\\"
    | '\n' => "\\n"
    | '\r' => "\\r"
    | '\t' => "\\t"
    | _ =>
      let k := c.toNat
      if k == 8 then "\\b" else if k == 12 then "\\f"
      else if k < 32 then "\\u00" ++ String.ofList [hexDigit (k / 16), hexDigit (k % 16)]
      else String.singleton c) ++ "\""

private def group (n : Nat) (lhs rhs : String) (xs : List String) : String :=
  if xs.isEmpty then lhs ++ rhs else
    let sep := "\n" ++ blanks (n+2)
    lhs ++ sep ++ String.intercalate ("," ++ sep) xs ++ "\n" ++ blanks n ++ rhs

private def field (k val : String) := jsonStr k ++ ": " ++ val

private def jsonRow (a : Row) : String := Id.run do
  let b := a.res.bench
  let ss := a.res.samples
  let f := dec true
  let params := b.params.mergeSort (fun a b => a.1 ≤ b.1)
  let arr := group 6 "[" "]"
  let columns := [
    field "command" (jsonStr (machineName b)),
    field "mean" (f a.mean),
    field "stddev" ((a.dev.map f).getD "null"),
    field "median" (f a.med),
    field "user" (f a.user),
    field "system" (f a.sys),
    field "min" (f a.lo),
    field "max" (f a.hi),
    field "times" (arr (a.times.map f)),
    field "memory_usage_byte" (arr (ss.map fun s => toString s.memoryBytes)),
    field "exit_codes" (arr (ss.map fun s => toString s.exitCode))]
  let more := if params.isEmpty then [] else
    [field "parameters" (group 6 "{" "}" (params.map fun (k,v) => field k (jsonStr v)))]
  return group 4 "{" "}" (columns ++ more)

private def csvStr (s : String) : String :=
  if s.toList.any (fun c => c == ',' || c == '"' || c == '\r' || c == '\n') then
    "\"" ++ s.replace "\"" "\"\"" ++ "\""
  else s

private def csv (rs : List Row) : String := Id.run do
  let keys := ((rs.flatMap fun a => a.res.bench.params.map Prod.fst).eraseDups).mergeSort (· ≤ ·)
  let title := ["command","mean","stddev","median","user","system","min","max"] ++
    keys.map ("parameter_" ++ ·)
  let line := fun (xs : List String) => String.intercalate "," (xs.map csvStr) ++ "\n"
  return line title ++ String.join (rs.map fun a =>
    let b := a.res.bench
    let nums := [a.mean, a.dev.getD 0, a.med, a.user, a.sys, a.lo, a.hi]
    line ([machineName b] ++ nums.map (dec false) ++ keys.map fun k =>
      ((b.params.find? (fun p => p.1 == k)).map Prod.snd).getD ""))

private def cells (fmt : String) (u : Scale) (best a : Row) : List String :=
  let mark := if fmt == "orgmode" then "=" else "`"
  let rel := if best.idx == a.idx then "1.00" else
    let (k,d) := relative a best
    fixed 2 k ++ (d.map (fun v => " ± " ++ fixed 2 v)).getD ""
  [mark ++ a.res.bench.name.replace "|" "\\|" ++ mark,
   u.num a.mean ++ (a.dev.map (fun d => " ± " ++ u.num d)).getD "",
   u.num a.lo, u.num a.hi, rel]

private def table (p : Plan) (rs : List Row) (fmt : String) : String := Id.run do
  let best := (byTime rs).head?
  let u := scaleFor p.timeUnit ((rs.head?.map (·.mean)).getD 0)
  let suffix := " [" ++ u.label ++ "]"
  let title := ["Command", "Mean" ++ suffix, "Min" ++ suffix, "Max" ++ suffix, "Relative"]
  let dataRows := match best with
    | none => []
    | some base => (if p.sort == "mean-time" then byTime rs else rs).map (cells fmt u base)
  match fmt with
  | "orgmode" =>
    let line := fun (xs : List String) => "| " ++ xs.head?.getD "" ++ "  |  " ++
      String.intercalate " |  " xs.tail ++ " |\n"
    return line title ++ "|--+--+--+--+--|\n" ++ String.join (dataRows.map line)
  | "asciidoc" =>
    let line := fun (xs : List String) => String.join (xs.map fun s => "| " ++ s ++ " \n")
    return "[cols=\"<,>,>,>,>\"]\n|===\n" ++ String.intercalate "\n" ((title :: dataRows).map line) ++ "|===\n"
  | _ =>
    let line := fun (xs : List String) => "| " ++ String.intercalate " | " xs ++ " |\n"
    return line title ++ "|:---|---:|---:|---:|---:|\n" ++ String.join (dataRows.map line)

def exportData (p : Plan) (results : List Result) (fmt : String) : String :=
  let rs := rows results
  let ordered := rs
  match fmt with
  | "json" => group 0 "{" "}" [field "results" (group 2 "[" "]" (ordered.map jsonRow))] ++ "\n"
  | "csv" => csv ordered
  | "markdown" | "orgmode" | "asciidoc" => table p ordered fmt
  | _ => ""

end Fine.Report
