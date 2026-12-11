import Mill.Types
import Mill.Regex
namespace Mill.Stats
open Mill.Types

-- Retain encounter order independently of hash iteration order.
abbrev Indexed := List (Nat × Row)
abbrev Group := Fields × Indexed

def groups (choose : Row → List String) (rs : Rows) : List Group := Id.run do
  let mut order := []
  let mut buckets : Std.HashMap (List String) Indexed := {}
  for (r,i) in rs.zipIdx do
    let ks := choose r
    let fs := select r.fs ks
    if fs.length != ks.length then continue
    let key := fs.map (·.2.s)
    if !buckets.contains key then order := (key,fs) :: order
    buckets := buckets.insert key ((i,r)::buckets.getD key [])
  return order.reverse.map fun (k,fs) => (fs,(buckets.getD k []).reverse)

def byGroup (c : Cmd) (rs : Rows) := groups (fun _ => c.list "-g") rs

def restore (rs : Indexed) : Rows :=
  (rs.mergeSort (fun a b => a.1 <= b.1)).map Prod.snd

def put (r : Row) (xs : Fields) := xs.foldl (fun s p => s.set p.1 p.2) r

def nilVal (x : V) := x.blank || x.k == "null"
def errV := V.atom "error" "(error)"
def before (a b : V) : Bool :=
  if a.numeric && b.numeric then
    if a.k == "int" && b.k == "int" then a.i < b.i else a.f < b.f
  else if a.numeric != b.numeric then a.numeric
  else if (a.k == "bool") != (b.k == "bool") then a.k == "bool"
  else a.s < b.s

def arith (op : String) (x y : V) : V := Id.run do
  if !(x.numeric && y.numeric) then return errV
  if x.k == "int" && y.k == "int" then
    let a := x.i
    let b := y.i
    if op == "/" then
      if b != 0 && a % b == 0 then return intV (a / b)
    else
      let n := if op == "+" then a+b else if op == "-" then a-b else a*b
      if n.natAbs < 2^63 then return intV n
  return floatV (match op with
    | "+" => x.f + y.f
    | "-" => x.f - y.f
    | "*" => x.f * y.f
    | _ => x.f / y.f)

def pValue (a : String) : Option Float :=
  if a == "median" then some 50
  else if a.startsWith "p" then readFloat (a.drop 1).toString
  else none

def percentile (xs : Array V) (p : Float) (interp : Bool) : V := Id.run do
  if xs.isEmpty then return emptyV
  let x := p * nf (if interp then xs.size - 1 else xs.size) / 100
  let i := min x.toUInt64.toNat (xs.size - 1)
  let lo := xs[i]?.getD emptyV
  if !interp || i+1 >= xs.size then return lo
  let hi := xs[i+1]?.getD emptyV
  if !(lo.numeric && hi.numeric) then return errV
  return floatV (lo.f + (x - nf i) * (hi.f - lo.f))

structure Acc where
  n : Nat := 0
  numbers : Nat := 0
  nulls : Nat := 0
  types : List String := []
  hits : Std.HashMap String Nat := {}
  unique : List V := []
  vals : List V := []
  small : V := absent
  big : V := absent
  shortest : Nat := 0
  longest : Nat := 0
  total : V := intV 0
  s2 : Float := 0
  s3 : Float := 0
  s4 : Float := 0
  deriving Inhabited

def Acc.add (s : Acc) (v : V) : Acc := Id.run do
  if v.missing then return s
  let types := if s.types.contains v.k then s.types else v.k :: s.types
  if nilVal v then return {s with types, nulls := s.nulls+1}
  let h := s.hits.getD v.s 0
  let x := if v.numeric then v.f else 0
  return {
    n := s.n+1, numbers := s.numbers + (if v.numeric then 1 else 0), types, nulls := s.nulls
    hits := s.hits.insert v.s (h+1)
    unique := if h == 0 then v::s.unique else s.unique
    vals := v::s.vals
    small := if s.n == 0 || before v s.small then v else s.small
    big := if s.n == 0 || before s.big v then v else s.big
    shortest := if s.n == 0 then v.s.length else min s.shortest v.s.length
    longest := max s.longest v.s.length
    total := if v.numeric then arith "+" s.total v else s.total
    s2 := s.s2 + x*x, s3 := s.s3 + x*x*x, s4 := s.s4 + x*x*x*x }

def Acc.mode (s : Acc) (least : Bool) : V :=
  s.unique.foldl (fun best x =>
    let a := s.hits.getD x.s 0
    let b := s.hits.getD best.s 0
    if best.missing || (if least then a <= b else a >= b) then x else best) absent

def Acc.emit (s : Acc) (xs : Array V) (interp summaryMode : Bool) (a : String) : V := Id.run do
  match a with
  | "field_type" => return str (String.intercalate "-" s.types.reverse)
  | "count" => return natV (if summaryMode then s.n+s.nulls else s.n)
  | "null_count" => return natV s.nulls
  | "distinct_count" => return natV (s.hits.size + if summaryMode && s.nulls > 0 then 1 else 0)
  | "sum" => return s.total
  | _ => pure ()
  if summaryMode && s.n == 0 && ["minlen","maxlen"].contains a then return natV 0
  if s.n == 0 then return emptyV
  match a with
  | "mode" | "antimode" => return s.mode (a == "antimode")
  | "min" => return s.small
  | "max" => return if summaryMode && s.nulls != 0 then emptyV else s.big
  | "minlen" => return natV (if summaryMode && s.nulls != 0 then 0 else s.shortest)
  | "maxlen" => return natV s.longest
  | "iqr" | "lof" | "lif" | "uif" | "uof" =>
    let q := percentile xs 25 interp
    let t := percentile xs 75 interp
    let d := arith "-" t q
    if a == "iqr" then return d
    let z := arith "*" (floatV (if a.contains "o" then 3 else 1.5)) d
    return if a.startsWith "l" then arith "-" q z else arith "+" t z
  | _ => pure ()
  if let some p := pValue a then return percentile xs p interp
  if s.numbers == 0 then return emptyV
  let n := nf s.numbers
  let mu := s.total.f / n
  if a == "mean" then return floatV mu
  if a == "mad" then
    return floatV (((s.vals.filter V.numeric).reverse.foldl (fun u v => u + (v.f - mu).abs) 0) / n)
  if s.numbers < 2 then return emptyV
  let v := max 0 ((s.s2 - mu*s.total.f) / (n-1))
  let m2 := mu*mu
  match a with
  | "var" => return floatV v
  | "stddev" => return floatV v.sqrt
  | "meaneb" => return floatV (v/n).sqrt
  | "skewness" =>
    let m3 := (s.s3 - 3*mu*s.s2 + 2*n*m2*mu) / n
    return floatV (m3 / (v*v.sqrt))
  | "kurtosis" =>
    let m4 := (s.s4 - 4*mu*s.s3 + 6*m2*s.s2 - 3*n*m2*m2) / n
    let population := (s.s2 - mu*s.total.f) / n
    return floatV (m4 / (population*population) - 3)
  | _ => return emptyV

def metrics (s : Acc) (as : List String) (pre : String)
    (interp : Bool := false) (summaryMode : Bool := false) : Fields :=
  let xs := if as.any (fun a => (pValue a).isSome ||
      ["iqr","lof","lif","uif","uof"].contains a) then
    (s.vals.reverse.mergeSort (fun a b => !before b a)).toArray ++ Array.replicate (if summaryMode then s.nulls else 0) emptyV else #[]
  as.map fun a =>
    let v := s.emit xs interp summaryMode a
    (pre ++ a, if summaryMode && v.k == "error" then emptyV else v)

def fieldNames (c : Cmd) (g : Bool) (r : Row) : List String :=
  let incl := if g then "--gr" else "--fr"
  let excl := if g then "--gx" else "--fx"
  if c.has "--grfx" then r.keys.filter fun k => Mill.Regex.matches (c.opt "--grfx") k == g
  else if c.has incl then r.keys.filter (Mill.Regex.matches (c.opt incl))
  else if c.has excl then r.keys.filter fun k => !Mill.Regex.matches (c.opt excl) k
  else c.list (if g then "-g" else "-f")

abbrev Columns := List (String × Acc)
def addVal (cs : Columns) (k : String) (v : V) : Columns :=
  let s := ((cs.lookup k).getD {}).add v
  if cs.any (·.1 == k) then cs.map fun (j,t) => (j,if j == k then s else t)
  else cs ++ [(k,s)]

def emitCols (cs : Columns) (c : Cmd) : Fields :=
  cs.flatMap fun (k,s) => metrics s (c.list "-a") (k ++ "_") (c.has "-i")

def stats1 (c : Cmd) (rs : Rows) : Rows := Id.run do
  let mut out := []
  let stream := c.has "-s"
  for (fs,grp) in groups (fieldNames c true) rs do
    let mut cs : Columns := []
    for (i,r) in grp do
      for k in fieldNames c false r do
        let v := r.get k
        if !v.missing then cs := addVal cs k v
      if stream then out := (i,put r (emitCols cs c)) :: out
    if !stream then out := (0,put {fs} (emitCols cs c)) :: out
  return if stream then restore out else out.reverse.map Prod.snd

def mergeFields (c : Cmd) (r : Row) : Row := Id.run do
  let mut cs : Columns := []
  let mut res := r
  let names := if c.has "-f" then c.list "-f" else r.keys
  for k in names do
    let v := r.get k
    if v.missing then continue
    if c.has "-r" && !(c.list "-r").any (fun pat => Mill.Regex.matches pat k) then continue
    let mut dst := c.opt "-o"
    if c.has "-c" then
      dst := (c.list "-c").foldl (fun z p => Mill.Regex.replace p "" z) k
      if dst == k then continue
    cs := addVal cs dst v
    if !c.has "-k" then res := {res with fs := erase res.fs k}
  return put res (emitCols cs c)

def summary (c : Cmd) (rs : Rows) : Rows := Id.run do
  let all := csvList "field_type,count,null_count,distinct_count,mode,sum,mean,stddev,var,skewness,minlen,maxlen,min,p25,median,p75,max,iqr,lof,lif,uif,uof"
  let as := if c.has "-a" then all.filter (c.list "-a" |>.contains ·)
    else if c.has "--all" || c.has "-x" then all.filter fun k => !(c.list "-x").contains k
    else csvList "field_type,count,null_count,distinct_count,mean,min,max"
  let mut cs : Columns := []
  for r in rs do
    for (k,v) in r.fs do cs := addVal cs k v
  let data := cs.map fun (k,s) => (k,metrics s as "" false true)
  if c.has "--transpose" then
    return as.map fun a => {fs := ("field_name",str a) :: data.map (fun (k,fs) => (k,get fs a))}
  return data.map fun (k,fs) => {fs := ("field_name",str k) :: fs}

def windowAvg (arr : Array Row) (k : String) (j back ahead : Nat) : V := Id.run do
  let mut n := 0
  let mut t := intV 0
  for i in [j-back:min arr.size (j+ahead+1)] do
    let v := (arr[i]?.getD {}).get k
    if !nilVal v then
      t := arith "+" t v
      n := n+1
  return if n == 0 then emptyV else arith "/" t (natV n)

def stepColumn (grp : Indexed) (k : String) (c : Cmd) : Indexed := Id.run do
  let as := c.list "-a"
  let ds := c.list "-d"
  let weights := ds.zip (if c.has "-o" then c.list "-o" else ds)
  let arr := (grp.map Prod.snd).toArray
  let mut first := absent
  let mut n := 0
  let mut sum := intV 0
  let mut prod := intV 1
  let mut smooth : Fields := []
  let mut out := []
  for ((idx,r),j) in grp.zipIdx do
    let x := r.get k
    if x.missing then
      out := (idx,r)::out
      continue
    let prev := if j == 0 then absent else (arr[j-1]?.getD {}).get k
    let next := (arr[j+1]?.getD {}).get k
    let mut row := r
    if !nilVal x then
      if first.missing then first := x
      n := n+1
      if as.contains "rsum" then sum := arith "+" sum x
      if as.contains "rprod" then prod := arith "*" prod x
    for a in as do
      let dst := k ++ "_" ++ a.replace "-" "_"
      if a == "ewma" then
        for (d,suffix) in weights do
          let name := dst ++ "_" ++ suffix
          let alpha := (readFloat d).getD 0.5
          let old := get smooth name
          let val := if nilVal x then emptyV else if old.missing then x
            else if old.numeric && x.numeric then floatV (alpha*x.f + (1-alpha)*old.f)
            else errV
          if !nilVal x then smooth := set smooth name val
          row := row.set name val
      else
        let v := if nilVal x && ["delta","ratio","rsum","counter","rprod"].contains a then emptyV else match a with
          | "shift" | "shift_lag" => if prev.missing then emptyV else prev
          | "shift_lead" => if next.missing then emptyV else next
          | "counter" => natV n
          | "rsum" => sum
          | "rprod" => prod
          | "from-first" => if nilVal x then arith "-" (natV 0) first else if n <= 1 then intV 0 else arith "-" x first
          | "delta" => if prev.missing then intV 0 else if prev.blank then x else arith "-" x prev
          | "ratio" => if prev.missing then intV 1 else if prev.blank then emptyV else arith "/" x prev
          | _ => match a.splitOn "_" with
            | ["slwin",b,f] => windowAvg arr k j (b.toNat?.getD 0) (f.toNat?.getD 0)
            | _ => emptyV
        row := row.set dst v
    out := (idx,row)::out
  return out.reverse

def fractionGroup (c : Cmd) (grp : Indexed) : Indexed := Id.run do
  let cum := c.has "-c"
  let pct := c.has "-p"
  let ending := (if cum then "_cumulative" else "") ++ if pct then "_percent" else "_fraction"
  let mut result := grp
  for k in c.list "-f" do
    let t := grp.foldl (fun s p =>
      let v := p.2.get k
      if nilVal v then s else arith "+" s v) (intV 0)
    let mut out := []
    let mut runSum := intV 0
    for (idx,r) in result do
      let x := r.get k
      if x.missing then
        out := (idx,r)::out
      else
        if !nilVal x then runSum := arith "+" runSum x
        let v := if cum then runSum else x
        let f := arith "/" v t
        out := (idx,r.set (k ++ ending) (if pct then arith "*" (intV 100) f else f))::out
    result := out.reverse
  return result

def across (c : Cmd) (rs : Rows) : Rows :=
  let gs := c.list "-g"
  let skipped := rs.zipIdx.filterMap fun (r,i) =>
    if gs.any (fun k => (r.get k).missing) then some (i,r) else none
  restore (skipped ++ (byGroup c rs).flatMap (fun (_,grp) =>
    if c.name == "fraction" then fractionGroup c grp
    else (c.list "-f").foldl (fun rows k => stepColumn rows k c) grp))

def frequent (c : Cmd) (rs : Rows) : Rows :=
  let freq := (groups (fun _ => c.list "-f") rs).map fun (fs,g) => (fs,g.length)
  let ordered := freq.mergeSort fun a b =>
    if c.name == "most-frequent" then a.2 >= b.2 else a.2 <= b.2
  (ordered.take (c.num "-n" 10)).map fun (fs,n) =>
    {fs := if c.has "-b" then fs else set fs (c.opt "-o" "count") (natV n)}

def top (c : Cmd) (rs : Rows) : Rows := Id.run do
  let n := c.num "-n" 1
  let mut out := []
  for (fs,grp) in byGroup c rs do
    let mut ranks : List (String × Array Row) := []
    for k in c.list "-f" do
      let xs := (grp.map Prod.snd).filter (fun r => !(r.get k).missing)
      let sorted := xs.reverse.mergeSort fun a b =>
        if c.has "--min" then !before (b.get k) (a.get k)
        else !before (a.get k) (b.get k)
      ranks := (k,(sorted.take n).toArray)::ranks
    for i in [:n] do
      if c.has "-a" then
        if let some row := (ranks.headD ("",#[])).2[i]? then out := row :: out
      else
        let mut row := Row.set {fs} (c.opt "-o" "top_idx") (natV (i+1))
        for (k,arr) in ranks.reverse do
          let v := (arr[i]?.map (fun r => r.get k)).getD emptyV
          row := row.set (k ++ "_top") (if c.has "-F" && v.numeric then floatV v.f else v)
        out := row :: out
  return out.reverse

def histogram (c : Cmd) (rs : Rows) : Rows := Id.run do
  let n := c.num "--nbins" 20
  if n == 0 then return []
  let ks := c.list "-f"
  let pre := c.opt "-o"
  let mut lo := (readFloat (c.opt "--lo")).getD 0
  let mut hi := (readFloat (c.opt "--hi")).getD 1
  if c.has "--auto" then
    let mut seen := false
    for r in rs do
      for k in ks do
        let x := r.get k
        if !x.numeric then continue
        if !seen || x.f < lo then lo := x.f
        if !seen || x.f > hi then hi := x.f
        seen := true
  let mut hist := []
  for k in ks do
    let mut bins := Array.replicate n 0
    for r in rs do
      let v := r.get k
      if !v.numeric then continue
      let x := v.f
      if x < lo || x > hi then continue
      let j := if x == hi then n-1 else min (n-1) (((x-lo)*nf n/(hi-lo)).toUInt64.toNat)
      bins := bins.modify j (·+1)
    hist := (pre ++ k ++ "_count",bins)::hist
  let edge := fun i => floatV (lo + (hi-lo)*nf i / nf n)
  return (List.range n).map fun i =>
    {fs := (pre ++ "bin_lo",edge i)::(pre ++ "bin_hi",edge (i+1))::
       hist.reverse.map fun (k,b) => (k,natV (b[i]?.getD 0))}

structure PairAcc where
  x : String
  y : String
  n : Nat := 0
  sx : Float := 0
  sy : Float := 0
  xx : Float := 0
  yy : Float := 0
  xy : Float := 0
  pts : List (Float × Float) := []

def PairAcc.add (s : PairAcc) (r : Row) : PairAcc := Id.run do
  let a := r.get s.x
  let b := r.get s.y
  if !(a.numeric && b.numeric) then return s
  let x := a.f
  let y := b.f
  return {s with
    n := s.n+1, sx := s.sx+x, sy := s.sy+y,
    xx := s.xx+x*x, yy := s.yy+y*y, xy := s.xy+x*y, pts := (x,y)::s.pts}

def pairs : List String → List PairAcc
  | x::y::xs => {x,y}::pairs xs
  | _ => []

def sigmoid (z : Float) := 1 / (1 + (-z).exp)

-- Newton updates on the two normal equations for a logit model.
def logistic (s : PairAcc) : Float × Float := Id.run do
  let pts := s.pts.reverse
  let mut m := 0.0
  let mut b := 0.0
  for _ in [:50] do
    let mut w := 0.0
    let mut u := 0.0
    let mut v := 0.0
    let mut l := 0.0
    let mut t := 0.0
    for (x,y) in pts do
      let p := sigmoid (m*x+b)
      let q := p*(1-p)
      w := w+q
      u := u+q*x
      v := v+q*x*x
      l := l+(y-p)
      t := t+(y-p)*x
    let det := w*v-u*u
    if det == 0 then break
    let dm := (w*t-u*l)/det
    let db := (v*l-u*t)/det
    m := m+dm
    b := b+db
    if dm.abs + db.abs < 0.00000001 then break
  return (m,b)

def PairAcc.metrics2 (s : PairAcc) (c : Cmd) : Fields := Id.run do
  let root := s.x ++ "_" ++ s.y ++ "_"
  let n := nf s.n
  let x := n*s.xx - s.sx*s.sx
  let y := n*s.yy - s.sy*s.sy
  let z := n*s.xy - s.sx*s.sy
  let vx := (s.xx-s.sx/n*s.sx)/(n-1)
  let vy := (s.yy-s.sy/n*s.sy)/(n-1)
  let cov := (s.xy-s.sx/n*s.sy)/(n-1)
  let f := fun (v : Float) => if s.n < 2 then emptyV else floatV v
  let mut fs : Fields := []
  for a in c.list "-a" do
    match a with
    | "cov" => fs := set fs (root ++ a) (f cov)
    | "corr" => fs := set fs (root ++ a) (f (cov/vx.sqrt/vy.sqrt))
    | "r2" => fs := set fs (root ++ a) (f (z*z/(x*y)))
    | "covx" =>
      for (k,j,v) in [(s.x,s.x,vx),(s.x,s.y,cov),(s.y,s.x,cov),(s.y,s.y,vy)] do
        fs := set fs (k ++ "_" ++ j ++ "_covx") (f v)
    | "linreg-ols" | "linreg-pca" | "logireg" =>
      let tag := if a == "logireg" then a else (a.drop 7).toString
      let pre := root ++ tag ++ "_"
      let rad := ((vx-vy)*(vx-vy)+4*cov*cov).sqrt
      let hi := (vx+vy+rad)/2
      let lo := (vx+vy-rad)/2
      let m := if tag == "pca" then (hi-vx)/cov else z/x
      let (slope,b) := if tag == "logireg" then logistic s
        else (m, if tag == "ols" then (s.xx*s.sy-s.sx*s.xy)/x else (s.sy-m*s.sx)/n)
      fs := set fs (pre ++ "m") (f slope)
      fs := set fs (pre ++ "b") (f b)
      fs := set fs (pre ++ "n") (natV s.n)
      if tag == "pca" then
        fs := set fs (pre ++ "quality") (f (1-lo/hi))
        if c.has "-v" then
          let u := 1/(1+m*m).sqrt
          for (k,v) in [("eival1",hi),("eival2",lo),("eivec11",u),("eivec12",u*m),
                         ("eivec21",-m*u),("eivec22",u)] do
            fs := set fs (pre ++ k) (f v)
    | _ => pure ()
  return fs

def fitRow (ps : List (PairAcc × Fields)) (r : Row) : Row := Id.run do
  let mut out := r
  for (s,fs) in ps do
    let x := r.get s.x
    if !x.numeric then continue
    for tag in ["ols","pca","logireg"] do
      let pre := s.x ++ "_" ++ s.y ++ "_" ++ tag ++ "_"
      let m := get fs (pre ++ "m")
      if m.missing then continue
      let y := m.f*x.f + (get fs (pre ++ "b")).f
      let v := if m.blank then emptyV else floatV (if tag == "logireg" then sigmoid y else y)
      out := out.set (pre ++ "fit") v
  return out

def stats2 (c : Cmd) (rs : Rows) : Rows := Id.run do
  let mut out := []
  for (fs,grp) in byGroup c rs do
    let mut ps := pairs (c.list "-f")
    for (i,r) in grp do
      ps := ps.map (·.add r)
      if c.has "-s" then out := (i,put r (ps.flatMap (·.metrics2 c)))::out
    if c.has "--fit" then
      let fitted := ps.map fun p => (p,p.metrics2 c)
      for (i,r) in grp do out := (i,fitRow fitted r)::out
    else if !c.has "-s" then out := (0,put {fs} (ps.flatMap (·.metrics2 c)))::out
  return if c.has "-s" || c.has "--fit" then restore out else out.reverse.map Prod.snd

def run (c : Cmd) (rs : Rows) : Result := Id.run do
  if c.name == "stats2" then
    for r in rs do
      for k in c.list "-f" do
        let v := r.get k
        if !nilVal v && !v.numeric then return failMsg ("couldn't parse \"" ++ v.s ++ "\" as number.")
  return ok (match c.name with
    | "stats1" => stats1 c rs
    | "step" | "fraction" => across c rs
    | "summary" => summary c rs
    | "merge-fields" => rs.map (mergeFields c)
    | "top" => top c rs
    | "least-frequent" | "most-frequent" => frequent c rs
    | "histogram" => histogram c rs
    | "stats2" => stats2 c rs
    | _ => rs)

end Mill.Stats

