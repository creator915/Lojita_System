import Mill.Types
import Mill.Regex
import Std.Data.HashMap.Basic
namespace Mill.Basic
open Mill.Types

private def names (c : Cmd) := csvList (c.args.headD "")

private def prepend (r : Row) (k : String) (v : V) : Row :=
  {r with fs := (k,v) :: erase r.fs k}

private def fieldsMap (rs : Rows) (f : Fields → Fields) : Rows :=
  rs.map fun r => {r with fs := f r.fs}

-- The key list controls emission order; no output depends on hash iteration.
private abbrev Key := List String

private def groupRows (rs : Rows) (key : Row → Option Key) : List Rows := Id.run do
  let mut groups : Std.HashMap Key Rows := {}
  let mut order : List Key := []
  for r in rs do
    let some k := key r | continue
    let prev := groups.getD k []
    if prev.isEmpty then order := k :: order
    groups := groups.insert k (r :: prev)
  return order.reverse.map fun k => (groups.getD k []).reverse

-- V.s abbreviates all compound values. Encode their structure instead,
-- including boundaries for arbitrary field names and string contents.
private def frame (s : String) := toString s.utf8ByteSize ++ ":" ++ s

private def nestedKey : V → String
  | .atom k v => "s" ++ frame k ++ frame v
  | .obj fs => "m" ++ frame (String.join (fs.map fun p => frame p.1 ++ nestedKey p.2))
  | .arr vs => "a" ++ frame (String.join (vs.map nestedKey))
termination_by v => sizeOf v
decreasing_by
  · rename_i h
    have h' := List.sizeOf_lt_of_mem h
    cases p
    simp_all only [Prod.mk.sizeOf_spec, V.obj.sizeOf_spec]
    omega
  · simp only [V.arr.sizeOf_spec]
    rename_i v h
    have h' := List.sizeOf_lt_of_mem h
    omega

private def groupValue : V → String
  | .atom _ v => "s" ++ v
  | v => nestedKey v

private def values (ks : List String) (r : Row) : Option Key := do
  ks.mapM fun k => do return groupValue (← r.fs.lookup k)

-- Counters advance on the current stream, not the original file's NR.
private def enumerateRows (c : Cmd) (rs : Rows) : Rows := Id.run do
  let byKeys := c.list "-g"
  let counter := c.has "-n" || c.has "-N"
  let field := c.opts.foldl (fun k (opt,v) =>
    if opt == "-N" then v else if opt == "-n" then "n" else k) "n"
  let step := c.num "-n" 10
  let first := c.opts.foldl (fun b (opt,_) =>
    if opt == "-b" then true else if opt == "-e" then false else b) false
  let mut counts : Std.HashMap Key Nat := {}
  let mut out := #[]
  for r in rs do
    let g := values byKeys r
    let key := g.getD []
    let n := counts.getD key 0 + 1
    if g.isSome then counts := counts.insert key n
    if c.name == "cat" then
      let mut t := r
      if counter && g.isSome then t := prepend t field (natV n)
      if c.has "--filename" then t := prepend t "filename" (str r.file)
      if c.has "--filenum" then t := prepend t "filenum" (natV r.filenum)
      out := out.push t
    else if g.isSome then
      let keep := if c.name == "head" then n <= step
        else step > 0 && (if first then n-1 else n) % step == 0
      if keep then out := out.push r
  return out.toList

private def gaps (c : Cmd) (rs : Rows) : Rows := Id.run do
  let ks := c.list "-g"
  let n := c.num "-n"
  let mut prev : Option Key := none
  let mut out := #[]
  for r in rs, i in [:rs.length] do
    let cur := values ks r
    let gap := if c.has "-g" then cur != prev else n > 0 && i % n == 0
    if i > 0 && gap then out := out.push {r with fs := []}
    out := out.push r
    prev := cur
  return out.toList

private def oneCount (field : String) (n : Nat) : Rows :=
  [{fs := [(field, natV n)]}]

private def countRows (c : Cmd) (rs : Rows) : Rows :=
  let ks := c.list "-g"
  let field := c.opt "-o" "count"
  if ks.isEmpty && c.name == "count" then oneCount field rs.length
  else
    let groups := groupRows rs (values ks)
    if c.has "-n" then oneCount field groups.length
    else groups.flatMap fun group =>
      let v := natV group.length
      if c.name == "count-similar" then group.map (·.set field v)
      else [{fs := set (select (group.headD {}).fs ks) field v}]

private def unlashed (rs : Rows) (ks : List String) : Rows :=
  ks.flatMap fun k =>
    (groupRows rs (values [k])).map fun group =>
      {fs := [("field", str k), ("value", (group.headD {}).get k),
              ("count", natV group.length)]}

private def unionKeys (rs : Rows) : List String := Id.run do
  let mut seen : Std.HashMap String Unit := {}
  let mut ks := #[]
  for r in rs do
    for (k,_) in r.fs do
      if !seen.contains k then
        seen := seen.insert k ()
        ks := ks.push k
  return ks.toList

-- For whole records, include both the names and their order in the key.
private def recordKey (r : Row) : Key :=
  r.fs.flatMap fun (k,v) => [k, nestedKey v]

private def unique (c : Cmd) (rs : Rows) : Rows :=
  let ks := (if c.has "-f" then c.list "-f" else c.list "-g").eraseDups
  let exclude := c.list "-x"
  let field := c.opt "-o" "count"
  let counts := c.has "-c" || c.name == "count-distinct"
  let others := fun (fs : Fields) => fs.filter fun (k,_) => !exclude.contains k
  if c.has "-u" then
    unlashed rs (if c.has "-x" then (unionKeys rs).filter (!exclude.contains ·) else ks)
  else
    let groups :=
      if c.has "-a" then groupRows rs (some ∘ recordKey)
      else if c.has "-x" then groupRows (fieldsMap rs others) (some ∘ recordKey)
      else groupRows (fieldsMap rs (select · ks)) (values ks)
    if c.has "-n" then oneCount field groups.length
    else groups.map fun g =>
      let r := g.headD {}
      if !counts then r
      else if c.has "-a" then prepend r field (natV g.length)
      else r.set field (natV g.length)

private def fieldTest (patterns : List String) (regex : Bool) (k : String) :=
  if regex then patterns.any (fun p => Mill.Regex.matches p k)
  else patterns.contains k

private def cut (c : Cmd) (rs : Rows) : Rows :=
  let ks := (c.list "-f").eraseDups
  let inv := c.has "-x" || c.has "--complement"
  let regex := c.has "-r"
  if c.has "-o" && !inv && !regex then fieldsMap rs (select · ks)
  else fieldsMap rs fun fs => fs.filter fun (k,_) => fieldTest ks regex k != inv

private def having (c : Cmd) (r : Row) : Bool :=
  let (flag, arg) := c.opts.getLast?.getD ("","")
  let ks := csvList arg
  let fields := r.keys
  match flag with
  | "--at-least" => ks.all fields.contains
  | "--at-most" => fields.all ks.contains
  | "--which-are" => ks.all fields.contains && fields.all ks.contains
  | "--all-matching" => fields.all (Mill.Regex.matches arg)
  | "--any-matching" => fields.any (Mill.Regex.matches arg)
  | "--none-matching" => !fields.any (Mill.Regex.matches arg)
  | _ => false

private def grep (c : Cmd) (rs : Rows) : Rows :=
  let p := c.args.headD ""
  let pat := if c.has "-i" then "(?i)" ++ p else p
  let only := c.has "-a"
  rs.filter fun r =>
    let s := String.intercalate "," (r.fs.map fun (k,v) =>
      if only then v.s else k ++ "=" ++ v.s)
    Mill.Regex.matches pat s != c.has "-v"

private def label (ks : List String) (fs : Fields) : Fields :=
  (fs.zipIdx).foldl (fun acc ((k,v),i) => set acc (ks[i]?.getD k) v) []

private def renameOne (fs : Fields) (old new : String) : Fields :=
  if old == new then fs
  else match fs.lookup old with
    | none => fs
    | some v =>
      if (fs.lookup new).isSome then set (erase fs old) new v
      else fs.map fun (k,x) => (if k == old then new else k, x)

private def rename (regex global : Bool) (fs : Fields) : List String → Fields
  | pat :: repl :: more =>
    let changed := if !regex then renameOne fs pat repl
      else (keys fs).foldl (fun acc k =>
        if Mill.Regex.matches pat k then
          renameOne acc k (Mill.Regex.replace pat repl k global)
        else acc) fs
    rename regex global changed more
  | _ => fs

private def reorder (c : Cmd) (rs : Rows) : Rows :=
  let regex := c.has "-r"
  let ks := (if c.has "-f" then c.list "-f" else if c.args.isEmpty then c.list "-r"
             else names c).eraseDups
  let moves := fieldTest ks regex
  let anchor := c.opts.reverse.find? fun (k,_) => k == "-a" || k == "-b"
  fieldsMap rs fun fs =>
    let rest := fs.filter fun (k,_) => !moves k
    let moved := if regex then fs.filter (moves ·.1) else select fs ks
    match anchor with
    | none => if c.has "-e" then rest ++ moved else moved ++ rest
    | some (flag, target) =>
      let i := rest.findIdx (·.1 == target)
      if i == rest.length then fs
      else
        let j := if flag == "-a" then i+1 else i
        rest.take j ++ moved ++ rest.drop j

private def sortFields (fs : Fields) : Fields := fs.mergeSort fun a b => a.1 <= b.1

private def sortNested : V → V
  | .atom k v => .atom k v
  | .obj fs => .obj (sortFields (fs.map fun p => (p.1,sortNested p.2)))
  | .arr vs => .arr (vs.map sortNested)
termination_by v => sizeOf v
decreasing_by
  · rename_i h
    have h' := List.sizeOf_lt_of_mem h
    cases p
    simp_all only [Prod.mk.sizeOf_spec, V.obj.sizeOf_spec]
    omega
  · simp only [V.arr.sizeOf_spec]
    rename_i v h
    have h' := List.sizeOf_lt_of_mem h
    omega

-- Align permutations of the same schema to the first layout encountered.
private def regularize (rs : Rows) : Rows := Id.run do
  let mut layouts : Std.HashMap Key Key := {}
  let mut out := #[]
  for r in rs do
    let ks := r.keys
    let schema := ks.mergeSort
    if let some prev := layouts[schema]? then
      out := out.push {r with fs := select r.fs prev}
    else
      layouts := layouts.insert schema ks
      out := out.push r
  return out.toList

-- Compare digit runs as integers and other characters lexically.
private def chunks (s : String) : List String := Id.run do
  let mut parts := []
  let mut digits := ""
  for ch in s.toList do
    if ch.isDigit then digits := digits.push ch
    else
      if !digits.isEmpty then parts := digits :: parts
      digits := ""
      parts := String.singleton ch :: parts
  if !digits.isEmpty then parts := digits :: parts
  return parts.reverse

private def naturalCmp : List String → List String → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | a::as', b::bs =>
    let ord := match a.toNat?, b.toNat? with
      | some x, some y => compare x y
      | _, _ => compare a b
    if ord == .eq then naturalCmp as' bs else ord

private def typeRank (x : V) : Nat :=
  if x.numeric then 0 else match x.k with
  | "bool" => 1
  | "string" | "empty" => 2
  | "null" => 4
  | _ => 5

private def numberCmp (a b : V) : Ordering :=
  let t := compare (typeRank a) (typeRank b)
  if t != .eq then t
  else if a.k == "int" && b.k == "int" then compare a.i b.i
  else if a.numeric then
    if a.f < b.f then .lt else if a.f > b.f then .gt else .eq
  else a.cmp b

private def valueCmp (opt : String) (a b : V) : Ordering :=
  let result := match opt with
    | "-n" | "-nf" | "-nr" => numberCmp a b
    | "-c" | "-cr" => compare a.s.toLower b.s.toLower
    | "-t" | "-tr" | "-rt" => naturalCmp (chunks a.s) (chunks b.s)
    | _ => a.cmp b
  if opt.contains 'r' then result.swap else result

private def rowLE (spec : Opts) (a b : Row) : Bool := Id.run do
  for (opt,k) in spec do
    let cmp := valueCmp opt (a.get k) (b.get k)
    if cmp != .eq then return cmp == .lt
  return true

private def sortRows (c : Cmd) (rs : Rows) : Rows :=
  let spec := c.opts.flatMap fun (opt,n) =>
    if opt == "-b" then [] else (csvList n).map (opt, ·)
  let ks := (spec.map Prod.snd).eraseDups
  let (full, incomplete) := rs.partition fun r => ks.all fun k => !(r.get k).missing
  let ordered := full.mergeSort (rowLE spec) ++ incomplete
  if !c.has "-b" then ordered
  else fieldsMap ordered fun fs =>
    select fs ks ++ fs.filter (fun (k,_) => !ks.contains k)

private def fillDown (c : Cmd) (rs : Rows) : Rows := Id.run do
  let onlyAbsent := c.has "-a" || c.has "--only-if-absent"
  let all := c.has "--all"
  let ks := c.list "-f"
  let mut last : Fields := []
  let mut out := #[]
  for r in rs do
    let mut t := r
    let targets := if all then ((keys last) ++ r.keys).eraseDups else ks
    for k in targets do
      let v := r.get k
      if v.missing || (!onlyAbsent && v.blank) then
        if let some old := last.lookup k then t := t.set k old
      else last := set last k v
    out := out.push t
  return out.toList

private def fillEmpty (c : Cmd) (rs : Rows) : Rows :=
  let text := c.opt "-v" "N/A"
  let value := if c.has "-S" then str text else infer text
  fieldsMap rs fun fs => fs.map fun (k,v) => (k, if v.blank then value else v)

private def unsparsify (c : Cmd) (rs : Rows) : Rows :=
  let fill := str (c.opt "--fill-with")
  if c.has "-f" then
    let ks := (c.list "-f").eraseDups
    fieldsMap rs fun fs =>
      fs ++ ks.filterMap fun k =>
        if (fs.lookup k).isSome then none else some (k,fill)
  else
    let ks := unionKeys rs
    fieldsMap rs fun fs => ks.map fun k => (k,(fs.lookup k).getD fill)

private def sparsify (c : Cmd) (rs : Rows) : Rows :=
  let limit := c.has "-f"
  let ks := c.list "-f"
  let text := c.opt "-s"
  fieldsMap rs fun fs => fs.filter fun (k,v) =>
    (limit && !ks.contains k) || v.s != text

private def removeEmpty (rs : Rows) : Rows :=
  let keep := unionKeys (fieldsMap rs (fun fs => fs.filter fun (_,v) => !v.blank))
  fieldsMap rs fun fs => fs.filter (keep.contains ·.1)

private def repeatRows (c : Cmd) (rs : Rows) : Rows :=
  let key := c.opt "-f"
  let fixedCount := c.num "-n"
  rs.flatMap fun r =>
    let n := if c.has "-f" then (r.get key).i.toNat else fixedCount
    List.replicate n r

private def seqRow (key : String) (i : Nat) (value : V) : Row :=
  {fs := [(key,value)], file := "seqgen", nr := i+1, fnr := i+1}

-- Decimal scaling gives a finite iteration bound without converting a
-- potentially large or negative endpoint to a machine integer.
private def scaled (s : String) : Int × Int :=
  if let some n := readInt s then (n,0)
  else
    let (n,e) := (decimalParts s).getD (0,0)
    (if s.startsWith "-" then -(Int.ofNat n) else Int.ofNat n,e)

private def floatSeqBound (a z d : String) : Nat :=
  let (x,p) := scaled a
  let (y,q) := scaled z
  let (step,s) := scaled d
  let base := min p (min q s)
  let span := y*10^(q-base).toNat - x*10^(p-base).toNat
  span.natAbs / (step.natAbs * 10^(s-base).toNat) + 2

private def seqgen (c : Cmd) : Result := Id.run do
  let key := c.opt "-f" "i"
  let a := c.opt "--start" "1"
  let z := c.opt "--stop" "100"
  let d := c.opt "--step" "1"
  let zeroErr : Result := {err := "mlr seqgen: step must not be zero unless start == stop\n",code := 1}
  match readInt a, readInt z, readInt d with
  | some x, some y, some step =>
    if x == y then return ok [seqRow key 0 (intV x)]
    if step == 0 then return zeroErr
    if (step > 0) != (y > x) then return ok []
    let n := (y-x).natAbs / step.natAbs + 1
    let mut out := #[]
    for i in [:n] do
      out := out.push (seqRow key i (intV (x + (Int.ofNat i)*step)))
    return ok out.toList
  | _, _, _ =>
    let some x := readFloat a | return {err := "mlr seqgen: start value should be number; got \"" ++ a ++ "\"\n",code := 1}
    let some y := readFloat z | return {err := "mlr seqgen: stop value should be number; got \"" ++ z ++ "\"\n",code := 1}
    let some step := readFloat d | return {err := "mlr seqgen: step value should be number; got \"" ++ d ++ "\"\n",code := 1}
    if x == y then return ok [seqRow key 0 (floatV x)]
    if step == 0 then return zeroErr
    let mut value := x
    let mut out := #[]
    for i in [:floatSeqBound a z d] do
      if (if step > 0 then value > y else value < y) then break
      out := out.push (seqRow key i (floatV value))
      let next := value + step
      if next == value then break
      value := next
    return ok out.toList

private def tailRows (c : Cmd) (rs : Rows) : Rows :=
  let n := c.num "-n" 10
  let back := fun (xs : Rows) => xs.drop (xs.length - n)
  let ks := c.list "-g"
  if ks.isEmpty then back rs else (groupRows rs (values ks)).flatMap back

def run (c : Cmd) (rs : Rows) : Result :=
  match c.name with
  | "cat" =>
    if c.opts.isEmpty then ok rs else ok (enumerateRows c rs)
  | "count" | "count-similar" => ok (countRows c rs)
  | "count-distinct" | "uniq" => ok (unique c rs)
  | "cut" => ok (cut c rs)
  | "head" =>
    if c.has "-g" then ok (enumerateRows c rs) else ok (rs.take (c.num "-n" 10))
  | "tail" => ok (tailRows c rs)
  | "decimate" => ok (enumerateRows c rs)
  | "gap" => ok (gaps c rs)
  | "group-by" => ok (groupRows rs (values (names c))).flatten
  | "group-like" => ok (groupRows rs (some ∘ Row.keys)).flatten
  | "having-fields" => ok (rs.filter (having c))
  | "grep" => ok (grep c rs)
  | "label" => ok (fieldsMap rs (label (names c)))
  | "nothing" => ok []
  | "regularize" => ok (regularize rs)
  | "rename" =>
    let ks := names c
    if ks.length % 2 != 0 then failMsg "rename: expected an even number of field names."
    else
      let global := c.has "-g"
      ok (fieldsMap rs fun fs => rename (c.has "-r" || global) global fs ks)
  | "reorder" => ok (reorder c rs)
  | "repeat" => ok (repeatRows c rs)
  | "seqgen" => seqgen c
  | "sort" => ok (sortRows c rs)
  | "sort-within-records" =>
    if !c.has "-r" then ok (fieldsMap rs sortFields)
    else ok (fieldsMap rs fun fs =>
      sortFields (fs.map fun (k,v) => (k,sortNested v)))
  | "tac" => ok rs.reverse
  | "unsparsify" => ok (unsparsify c rs)
  | "sparsify" => ok (sparsify c rs)
  | "fill-down" => ok (fillDown c rs)
  | "fill-empty" => ok (fillEmpty c rs)
  | "remove-empty-columns" => ok (removeEmpty rs)
  | "skip-trivial-records" => ok (rs.filter fun r => r.fs.any fun (_,v) => !v.blank)
  | _ => failMsg ("unrecognized verb " ++ c.name ++ ".")

end Mill.Basic

