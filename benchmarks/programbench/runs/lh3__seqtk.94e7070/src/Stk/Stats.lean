import Stk.Types
namespace Stk.Stats
open Stk.Types

private def tabLine (fields : List String) : String :=
  "\t".intercalate fields ++ "\n"

-- The count reports use fixed precision, including exact ties-to-even.
private def showScaled (n prec : Nat) : String :=
  let unit := 10 ^ prec
  let digits := toString (n % unit)
  toString (n / unit) ++ "." ++ String.ofList (List.replicate (prec - digits.length) '0') ++ digits

private def ratio (num den prec : Nat) : String :=
  if den == 0 then "-nan"
  else
    let x := num * 10 ^ prec
    let z := x / den
    let r := 2 * (x % den)
    showScaled (if r > den || (r == den && z % 2 == 1) then z + 1 else z) prec

private def octets (s : String) : Array UInt8 := (s.toList.map (fun c => c.toNat.toUInt8)).toArray

private def charAt (data : Array UInt8) (i : Nat) : Char :=
  Char.ofNat (data[i]?.getD 0).toNat

-- 0..3: unambiguous A/C/G/T; 4,5,6: respectively 2,3,4 choices.
private def compBin : Nat → Nat
  | 1 => 0 | 2 => 1 | 4 => 2 | 8 => 3
  | 3 | 5 | 6 | 9 | 10 | 12 => 4
  | 7 | 11 | 13 | 14 => 5
  | _ => 6

private def cLike (m : Nat) := m == 2 || m == 10
private def gLike (m : Nat) := m == 4 || m == 5

-- Count membership per *base*. Its neighbor can lie outside the requested
-- BED interval and can be lowercase even when this base must be uppercase.
private def compCounts (data : Array UInt8) (lo hi : Nat) (upper : Bool) : List Nat := Id.run do
  let mut bins : Array Nat := Array.replicate 11 0
  for i in [lo:min hi data.size] do
    let ch := charAt data i
    if !upper || ch.isUpper then
      let m := ntMask ch
      let b := compBin m
      bins := bins.modify b (· + 1)
      let cpg := (cLike m && gLike (ntMask (charAt data (i + 1)))) ||
                 (gLike m && i > 0 && cLike (ntMask (charAt data (i - 1))))
      if cpg then bins := bins.modify 7 (· + 1)
      if b == 4 then
        if m == 5 || m == 10 then
          bins := bins.modify 9 (· + 1)
          if cpg then bins := bins.modify 10 (· + 1)
        else bins := bins.modify 8 (· + 1)
  if !upper then bins := bins.modify 6 (· + (hi - max lo data.size))
  return bins.toList

private structure Region where
  name : String
  bounds : Option (Int × Int)

private def numberToken (s : String) : Bool :=
  let cs := s.toList
  let ds := if cs.head? == some '-' || cs.head? == some '+' then cs.drop 1 else cs
  (ds.head?.map Char.isDigit).getD false

private def parseRegion (line : String) : Option Region :=
  match wordsOf line with
  | [] => none
  | name :: cols =>
    let bounds := do
      let s ← cols[0]?
      if !numberToken s then none
      else
        let b := atoi s
        match cols[1]? with
        | some e => if numberToken e then some (b, atoi e)
                    else some (if b > 0 then (b-1,b) else (0,-1))
        | none => some (if b > 0 then (b-1,b) else (0,-1))
    some ⟨name, bounds⟩

private def comp (o : Opts) (fs : Inputs) : Result := Id.run do
  if o.pos.isEmpty && fs.tty then
    let r := usageFail "comp"
    return {r with err := if r.err.endsWith "\n" then r.err else r.err ++ "\n"}
  let some file := fs.get o.path | return openFail "comp"
  let bed := if o.has 'r' then fs.get (o.val 'r') else none
  if bed.isSome && o.val 'r' == "-" && o.path == "-" then return {}
  let regions := bed.map fun s => (linesOf s).filterMap parseRegion
  let mut acc := []
  for r in records file do
    let data := octets r.seq
    match regions with
    | none =>
      let counts := compCounts data 0 data.size (o.has 'u')
      acc := tabLine (r.name :: toString data.size :: counts.map toString) :: acc
    | some regs =>
      for rg in regs do
        if rg.name == r.name then
          let some (b,e) := rg.bounds | return {code := 139}
          let counts := compCounts data b.toNat e.toNat (o.has 'u')
          acc := tabLine (r.name :: toString b :: toString e :: counts.map toString) :: acc
  return {out := String.join acc.reverse}

private def hetObs (masked : Bool) (c : Char) : Nat × Nat :=
  if masked && c.isLower then (0,0)
  else match compBin (ntMask c) with
    | 0 | 1 | 2 | 3 => (1,0)
    | 4 => (1,1)
    | _ => (0,0)

-- Sliding counts for the preceding window; the final row is instead for
-- its previously unreported suffix (still clipped to at most one window).
private def hetLines (r : Rec) (w step : Nat) (masked : Bool) : String := Id.run do
  let data := octets r.seq
  let mut acc := []
  let mut valid := 0
  let mut het := 0
  let mut last := 0
  let mut sufV := 0
  let mut sufH := 0
  for i in [:data.size] do
    let (v,h) := hetObs masked (charAt data i)
    valid := valid + v
    het := het + h
    sufV := sufV + v
    sufH := sufH + h
    if i >= w then
      let (dv,dh) := hetObs masked (charAt data (i-w))
      valid := valid - dv
      het := het - dh
      if i-w >= last then
        sufV := sufV - dv
        sufH := sufH - dh
    let e := i+1
    let finalRow := e == data.size
    if finalRow || (e >= w && e % step == 0) then
      let n := if finalRow then sufV else valid
      let nh := if finalRow then sufH else het
      if n > 0 then
        acc := tabLine [r.name, toString last, toString e, ratio (w * nh) n 2,
                        toString n, toString nh] :: acc
      last := e
      sufV := 0
      sufH := 0
  return String.join acc.reverse

private def hety (o : Opts) (fs : Inputs) : Result :=
  if o.pos.isEmpty then
    if o.flags.isEmpty && o.err.isEmpty then usageFail "hety" else {code := 139}
  else
    match fs.get o.path with
    | none => openFail "hety"
    | some file =>
      let w := o.num 'w' 50000
      let t := o.num 't' 5
      let step := w / t
      let rs := records file
      if t == 0 || (step == 0 && rs.any (fun r => !r.seq.isEmpty)) then {code := 136}
      else {out := String.join (rs.map fun r => hetLines r w step (o.has 'm'))}

-- Sparse quality histograms avoid allocating 94 counters per base position
-- on long reads with few distinct quality values.
private structure Column where
  n : Nat := 0
  bases : Array Nat := #[0,0,0,0,0]
  qualities : List (Nat × Nat) := []

private def addQual (q byN : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(q,byN)]
  | (k,v)::rest => if q == k then (k,v+byN)::rest
                    else (k,v)::addQual q byN rest

private def addObs (b q : Nat) (col : Column) : Column :=
  {n := col.n+1, bases := col.bases.modify b (· + 1),
   qualities := addQual q 1 col.qualities}

private def plusCol (a b : Column) : Column :=
  {n := a.n+b.n,
   bases := (List.zipWith (· + ·) a.bases.toList b.bases.toList).toArray,
   qualities := b.qualities.foldl (fun hist (q,v) => addQual q v hist) a.qualities}

private def errProb (q : Nat) : Float :=
  if q <= 3 then 0.5
  else Float.pow 10.0 (-(q.toUInt64.toFloat) / 10.0)

private def qualRow (label : String) (c : Column) (threshold : Nat) (used : List Nat) : String :=
  let qsum := c.qualities.foldl (fun s (q,n) => s + q*n) 0
  let errors := c.qualities.foldl (fun s (q,n) => s + errProb q * n.toUInt64.toFloat) 0.0
  let errQ := if c.n == 0 then "-0.0"
              else showScaled ((-43.43 * Float.log ((errors + 0.000001) / (c.n.toUInt64.toFloat + 0.000001)) + 0.5).floor.toUInt64.toNat) 1
  let pct := fun n digits => ratio (100 * n) c.n digits
  let last := if threshold == 0 then used.map fun q => pct ((c.qualities.lookup q).getD 0) 2
              else
                let low := c.qualities.foldl (fun s (q,v) => if q < threshold then s+v else s) 0
                [pct low 1, pct (c.n-low) 1]
  tabLine ([label,toString c.n] ++ c.bases.toList.map (fun b => pct b 1) ++
           [ratio qsum c.n 1,errQ] ++ last)

private def qualityTable (rs : List Rec) (threshold : Nat) : String := Id.run do
  let mut cols : Array Column := #[]
  let mut nReads := 0
  let mut minLen := 9223372036854775807
  for r in rs do
    let qbytes := octets r.qual
    if !qbytes.isEmpty then
      let data := octets r.seq
      if qbytes.size != data.size then break
      nReads := nReads + 1
      minLen := min minLen data.size
      for i in [:data.size] do
        let base := min 4 (compBin (ntMask (charAt data i)))
        let q := min 93 ((qbytes[i]?.getD 33).toNat - 33)
        if i < cols.size then cols := cols.modify i (addObs base q)
        else cols := cols.push (addObs base q {})
  let all := cols.foldl plusCol {}
  let used := (List.range 94).filter (fun q => (all.qualities.lookup q).isSome)
  let lead := "min_len: " ++ toString minLen ++ "; max_len: " ++ toString cols.size ++
    "; avg_len: " ++ ratio all.n nReads 2 ++ "; " ++ toString used.length ++ " distinct quality values\n"
  let qLabels := if threshold == 0 then used.map (fun q => "%Q" ++ toString q) else ["%low","%high"]
  let hdr := tabLine (["POS","#bases","%A","%C","%G","%T","%N","avgQ","errQ"] ++ qLabels)
  let mut rows := [qualRow "ALL" all threshold used, hdr, lead]
  for i in [:cols.size] do
    if let some col := cols[i]? then
      rows := qualRow (toString (i+1)) col threshold used :: rows
  return String.join rows.reverse

private def fqchk (o : Opts) (fs : Inputs) : Result :=
  let q := atoi (o.val 'q' "20")
  if o.pos.isEmpty then
    failure ("Usage: seqtk fqchk [-q " ++ toString q ++ "] <in.fq>\nNote: use -q0 to get the distribution of all quality values\n")
  else
    match fs.get o.path with
    | none => openFail "fqchk"
    | some s => {out := qualityTable (records s) q.toNat}

def run (cmd : String) (o : Opts) (fs : Inputs) : Result :=
  match cmd with
  | "comp" => comp o fs
  | "hety" => hety o fs
  | "fqchk" => fqchk o fs
  | _ => usageFail cmd

end Stk.Stats
