import Mill.Types
import Mill.Regex
import Mill.Json
import Mill.More
import Mill.Dates
import Mill.Manual
namespace Mill.Dsl
open Mill.Types

inductive E where
  | node (name : String) (args : List E)
  deriving Inhabited

def E.t : E → String | .node t _ => t
def E.xs : E → List E | .node _ xs => xs
def leaf (t : String) := E.node t []
def hd (xs : List E) := xs.headD (leaf "")
def tag (xs : List E) := (hd xs).t
def tl (s : String) := (s.drop 1).toString
def cut (s : String) := (s.dropEnd 1).toString

def longOps := ["!=~",">>>=","**=","//=","||=","&&=","<<=",">>=","???",">>>",
  "==","!=","=~","!=~","!~","<=",">=","+=","-=","*=","/=","%=",".=","|=","&=","^=",
  "||","^^","&&","??","<<",">>","**","//",".+",".-",".*",".//","./","%%"]

def lex (src : String) : List E := Id.run do
  let mut cs := src.toList
  let mut stack : List (String × List E) := []
  let mut ts : List E := []
  for _ in [:cs.length] do
    let c::rest := cs | break
    cs := rest
    if c.isWhitespace then continue
    if c == '#' then
      cs := cs.dropWhile (· != '\n')
      continue
    let mut w := String.singleton c
    if c == '"' || c == '\'' then
      w := "\""
      let mut esc := false
      for d in rest do
        cs := cs.drop 1
        if esc then
          w := w ++ (match d with
            | 'n' => "\n" | 'r' => "\r" | 't' => "\t" | '\\' => "\\" | '"' => "\""
            | _ => "\\" ++ String.singleton d)
          esc := false
        else if d == c then break
        else if d == '\\' then esc := true
        else w := w.push d
      if cs.head? == some 'i' then
        w := "\"(?i)" ++ tl w
        cs := cs.drop 1
    else if ['$', '@'].contains c && rest.head? == some '{' then
      let nm := (rest.drop 1).takeWhile (· != '}')
      cs := rest.drop (nm.length + 2)
      w := w ++ String.ofList nm
    else if c == '.' && rest.head?.any Char.isDigit && (ts.isEmpty || ["=","+","-","*","/",">","<",",",":","?"].contains (tag ts)) then
      let ds := rest.takeWhile Char.isDigit
      w := "0." ++ String.ofList ds
      cs := rest.drop ds.length
    else if c.isAlphanum || ['_', '$', '@'].contains c then
      if (c == '$' || c == '@') && rest.head? == some '*' then
        w := w.push '*'
        cs := rest.drop 1
      else
        for d in rest do
          unless d.isAlphanum || d == '_' ||
            (c.isDigit && ((d == '.' && cs[1]?.any Char.isDigit) ||
              ((d == '+' || d == '-') && w.toLower.endsWith "e"))) do break
          w := w.push d
          cs := cs.drop 1
    else if ['(','[','{'].contains c then
      stack := (w,ts)::stack
      ts := []
      continue
    else if [')',']','}'].contains c then
      let (op,prev)::stk := stack | return [leaf "#bad"]
      ts := .node op ts.reverse :: prev
      stack := stk
      continue
    else
      let p := String.ofList (c::rest.take 3)
      if let some op := longOps.find? (p.startsWith ·) then
        w := op
        cs := rest.drop (w.length-1)
    ts := leaf w :: ts
  return if stack.isEmpty then ts.reverse else [leaf "#bad"]

def groups (ts : List E) (sep : String) : List (List E) := Id.run do
  let mut out := []
  let mut cur := []
  for e in ts do
    if e.t == sep then
      out := cur.reverse :: out
      cur := []
    else cur := e::cur
  return (cur.reverse::out).reverse

def prec (op : String) : Nat :=
  let levels := [["=","+=","-=","*=","/=","//=","**=","%=",".=","||=","&&=","|=","^=","&=","<<=",">>="],
    ["?"],["??","???"],["||"],["^^"],["&&"],["==","!=","=~","!=~","!~"],
    ["<",">","<=",">="],["|"],["^"],["&"],["<<",">>",">>>"],["+","-",".",".+",".-"],
    ["*","/","//","%",".*","./",".//"],[],["**"]]
  levels.findIdx (·.contains op) + 1

def statements (ts : List E) : List (List E) := Id.run do
  let mut cur : List E := []
  let mut out := []
  let mut rest := ts
  for e in ts do
    rest := rest.drop 1
    if e.t != ";" then cur := cur ++ [e]
    if e.t == ";" || (e.t == "{" && tag rest != "else" && tag rest != "elif" &&
        (["begin","end","if","while","for","func","subr","do"].contains (tag cur) ||
          (cur.length > 1 && !(cur.any fun x => prec x.t == 1) &&
            !["emit","emitp","dump","print"].contains (tag cur)))) then
      if !cur.isEmpty then out := cur::out
      cur := []
  return (if cur.isEmpty then out else cur::out).reverse

def decls := ["var","int","num","float","str","string","bool","map","arr","array","any"]
def actions := ["filter","print","printn","eprint","eprintn","dump","edump","emit","emitf","emitp",
  "emit1","unset","return","call","break","continue","tee"]

def parse : Nat → List E → String → E
  | 0, _, _ => leaf "#bad"
  | n+1, ts, mode => Id.run do
    let p := fun ys => parse n ys ""
    let cmd := fun ys => parse n ys "cmd"
    let args := fun ys => ((groups ys ",").filter (!·.isEmpty)).map p
    let h := hd ts
    let t := h.t
    let r := ts.drop 1
    let a := hd r
    let b := hd (r.drop 1)
    let body := fun (x : E) => parse n x.xs "block"
    if mode == "block" then return .node "#seq" ((statements ts).map cmd)
    if mode == "cmd" then
      if decls.contains t && a.t != "(" then return cmd r
      if t == "begin" || t == "end" then return .node ("#"++t) [body a]
      if t == "func" || t == "subr" then
        return .node "#def" [a, .node "#params" ((groups b.xs ",").map fun ys => ys.getLast?.getD default),
          body (ts.getLast?.getD default)]
      if t == "if" || t == "elif" || t == "while" then
        let more := ts.drop 3
        let alt := if tag more == "else" then more.drop 1 else more
        return .node (if t == "while" then "#while" else "#if") [p a.xs,body b,
          if tag alt == "{" then body (hd alt) else cmd alt]
      if t == "for" then
        if a.xs.any (·.t == ";") then
          let gs := groups a.xs ";"
          return .node "#loop" [cmd (gs[0]?.getD []),p (gs[1]?.getD []),cmd (gs[2]?.getD []),body b]
        let gs := groups a.xs "in"
        return .node "#for" [.node "#vars" (args (gs.headD [])), p (gs[1]?.getD []), body b]
      if actions.contains t then return .node ("#"++t) (args r)
      if ts.length > 1 && (ts.getLast?.getD default).t == "{" && !(ts.any fun x => prec x.t == 1) then
        return .node "#if" [p ts.dropLast,body (ts.getLast?.getD default)]
      let z := p ts
      return if ts.isEmpty || z.t == "#set" then z else .node "#bare" [z]
    if ts.isEmpty then return leaf ""
    let mut best := 17
    let mut idx := 0
    let mut unary := true
    let mut l := 0
    for e in ts do
      let k := prec e.t
      if !unary && k < 17 && (k < best || (k == best && ![1,2,16].contains k)) then
        best := k
        idx := l
      unary := k < 17 || ["!","~",":"].contains e.t
      l := l+1
    if best < 17 && !(best == 16 && ["-","+","~","!"].contains t) then
      let op := hd (ts.drop idx)
      let lhs := p (ts.take idx)
      let rhs := ts.drop (idx+1)
      if best == 1 then return .node "#set" [lhs,p rhs,op]
      if best == 2 then
        let mut depth := 0
        let mut j := 0
        for e in rhs do
          if e.t == ":" then
            if depth == 0 then break
            depth := depth-1
          if e.t == "?" then depth := depth+1
          j := j+1
        return .node "#if" [lhs,p (rhs.take j),p (rhs.drop (j+1))]
      return .node "#op" [op,lhs,p rhs]
    if ["-","+","!","~"].contains t then return .node "#un" [h,p r]
    if t == "func" && a.t == "(" then return .node "#lambda" [.node "#params" (args a.xs),body b]
    let mut z := h
    let mut rest := r
    if t == "(" then
      z := if h.xs.any (·.t == ",") then .node "#tuple" (args h.xs) else p h.xs
    else if t == "[" then z := .node "#arr" (args h.xs)
    else if t == "{" then
      z := .node "#map" (((groups h.xs ",").filter (!·.isEmpty)).flatMap fun kv =>
        let i := kv.findIdx (·.t == ":")
        [p (kv.take i),p (kv.drop (i+1))])
    else if a.t == "(" then
      z := .node "#fn" (h::args a.xs)
      rest := r.drop 1
    else if (t == "$" || t == "@") && a.t == "[" then
      if tag a.xs == "[" && t == "$" then
        let inner := hd a.xs
        z := .node (if tag inner.xs == "[" then "#pos" else "#name")
          [p (if tag inner.xs == "[" then (hd inner.xs).xs else inner.xs)]
      else z := .node "#idx" [leaf (t++"*"),p a.xs]
      rest := r.drop 1
    for x in rest do
      if x.t != "[" then return leaf "#bad"
      if x.xs.any (·.t == ":") then
        z := .node "#slice" (z::(groups x.xs ":").map p)
      else z := .node "#idx" [z,p x.xs]
    return z

def errV := V.atom "error" "(error)"
def yes (v : V) := v.k == "bool" && v.s == "true"
def integer (v : V) : Int :=
  if v.k == "float" then v.f.toInt64.toInt else v.i
def pos (n : Nat) (i : Int) := if i < 0 then (n : Int)+i+1 else i
def pairs : V → Fields
  | .obj xs => xs
  | .arr xs => xs.zipIdx.map fun (v,i) => (toString (i+1),v)
  | _ => []
def atKey (v : V) (k : String) : V :=
  match v with
  | .arr xs =>
    let i := pos xs.length ((readInt k).getD 0)
    if i <= 0 then absent else xs[i.toNat-1]?.getD absent
  | .obj fs => get fs k
  | _ => absent
def patch (v : V) (ks : List String) (val : V) : V :=
  match ks with
  | [] => val
  | k::rest =>
    let u := patch (atKey v k) rest val
    match v with
    | .arr xs =>
      let i := (pos xs.length ((readInt k).getD 0)).toNat
      if i == 0 || i > 1000000 then v else
      .arr ((xs ++ List.replicate (i-xs.length) emptyV).set (i-1) u)
    | _ => .obj (if u.missing then erase (pairs v) k else set (pairs v) k u)
def cmpV (a b : V) : Ordering :=
  if a.numeric && b.numeric then (if a.f < b.f then .lt else if a.f > b.f then .gt else .eq)
  else if a.k == "null" && b.k != "null" then .lt
  else if b.k == "null" && a.k != "null" then .gt
  else compare a.s b.s

def binary (op : String) (a b : V) : V := Id.run do
  if (a.missing || b.missing) && ["==","!=","<",">","<=",">="].contains op then return absent
  match op with
  | "==" => return boolV (cmpV a b == .eq)
  | "!=" => return boolV (cmpV a b != .eq)
  | "<" => return boolV (cmpV a b == .lt)
  | "<=" => return boolV (cmpV a b != .gt)
  | ">" => return boolV (cmpV a b == .gt)
  | ">=" => return boolV (cmpV a b != .lt)
  | "." => return str (a.s ++ b.s)
  | "||" => return boolV (yes a || yes b)
  | "&&" => return boolV (yes a && yes b)
  | "^^" => return boolV (yes a != yes b)
  | "??" => return if a.missing then b else a
  | "???" => return if a.blank then b else a
  | _ => pure ()
  if a.k == "error" || b.k == "error" then return errV
  if a.blank && b.blank then return if a.missing || b.missing then absent else emptyV
  if a.missing && op != "/" then return b
  if b.missing then return a
  if a.k == "empty" || b.k == "empty" || a.k == "null" || b.k == "null" then
    let v := if a.numeric then a else b
    if !v.numeric then return errV
    if op == "-" && !a.numeric then return if b.k == "int" then intV (-b.i) else floatV (-b.f)
    if ["+","-","*"].contains op then return v
    return emptyV
  if !(a.missing || a.numeric) || !b.numeric then return errV
  let i := a.i
  let j := b.i
  let x := a.f
  let y := b.f
  let ints := a.k != "float" && b.k != "float"
  let num := fun (k : Int) (z : Float) => if ints && k.natAbs < 2^63 then intV k else floatV z
  match op with
  | "+" | ".+" => return num (i+j) (x+y)
  | "-" | ".-" => return num (i-j) (x-y)
  | "*" | ".*" => return num (i*j) (x*y)
  | "/" | "./" =>
    if ints && j != 0 && i%j == 0 then return intV (i/j)
    return floatV (x/y)
  | "//" | ".//" => return if ints && j != 0 then intV (i.fdiv j) else floatV (x/y).floor
  | "%" => return if ints && j != 0 then intV (i - i.fdiv j*j) else floatV (x-y*(x/y).floor)
  | "**" => return if ints && j >= 0 && j <= 63 then num (i^j.toNat) (x.pow y) else floatV (x.pow y)
  | "&" => return intV (i.toInt64 &&& j.toInt64).toInt
  | "|" => return intV (i.toInt64 ||| j.toInt64).toInt
  | "^" => return intV (i.toInt64 ^^^ j.toInt64).toInt
  | "<<" => return intV (i.toInt64 <<< j.toInt64).toInt
  | ">>" => return intV (i.toInt64 >>> j.toInt64).toInt
  | ">>>" => return natV (i.toInt64.toUInt64 >>> j.toInt64.toUInt64).toNat
  | _ => return errV

def slice {α : Type} (xs : List α) (a b : V) :=
  let lo := (pos xs.length a.i).toNat - 1
  let hi := if b.missing then xs.length else (pos xs.length b.i).toNat
  (xs.take hi).drop lo

def quoteS (s : String) := "\"" ++ (((s.replace "\\" "\\\\").replace "\"" "\\\"").replace "\n" "\\n").replace "\t" "\\t" ++ "\""

def json : Nat → V → String
  | 0,_ => ""
  | n+1,.obj fs => "{" ++ String.intercalate ", " (fs.map fun (k,v) => quoteS k ++ ": " ++ json n v) ++ "}"
  | n+1,.arr vs => "[" ++ String.intercalate ", " (vs.map (json n)) ++ "]"
  | _,v => if v.k == "string" || v.k == "empty" then quoteS v.s else v.s

def fmt (v : V) (f : String) : String := Id.run do
  let fmtParts := (tl (cut f)).splitOn "."
  let w := ((fmtParts.headD "").toNat?).getD 0
  let d := (fmtParts[1]?.bind String.toNat?).getD 6
  let mut s := if f.endsWith "f" then fixed v.f (min d 100)
    else if f.endsWith "d" then toString (integer v) else v.s
  s := rep (min w 10000-s.length) (if f.startsWith "%0" then '0' else ' ') ++ s
  return s

-- Reduce x to 2^k (1+u), with 1+u in [1/√2,√2]. Then t=u/(u+2)
-- has magnitude < 0.172, so the odd series for 2 atanh t converges
-- rapidly. Keep the leading u-u²/2 and the two parts of k log 2
-- separate until the last additions to limit cancellation.
def logarithm (x : Float) : Float := Id.run do
  if x <= 0 || x.isInf || x.isNaN then return x.log
  let bits := x.toBits.toNat
  let exp := bits / 2^52
  if exp == 0 then return x.log
  let sig := Float.ofBits ((1023 * 2^52 + bits%2^52).toUInt64)
  let scale := sig >= 1.4142135623730951
  let k := nf exp - (if scale then 1022 else 1023)
  let u := (if scale then sig/2 else sig) - 1
  let t := u/(2+u)
  let z := t*t
  let mut tail : Float := 0
  for i in [:14] do
    tail := z*(2/nf (29-2*i) + tail)
  let h := u*u/2
  let correction := t*(h+tail) + k*0.00000000019082149292705877
  return k*0.6931471803691238 - ((h-correction)-u)

def funV (name : String) (vs : List V) : V := Id.run do
  let a := vs.headD absent
  let b := vs[1]?.getD absent
  let c := vs[2]?.getD absent
  let s := a.s
  let t := b.s
  let x := a.f
  let y := b.f
  let fs := pairs a
  let vals := fs.map Prod.snd
  let many := if a.k == "array" || a.k == "map" then vals else vs
  match name with
  | "os" => return str "linux"
  | "version" => return str "6.16.0"
  | "sec2gmt" | "sec2gmtdate" | "sec2localtime" | "sec2localdate" | "gmt2sec" | "gmt2nsec"
  | "nsec2gmt" | "nsec2gmtdate" | "nsec2localtime" | "nsec2localdate" | "localtime2sec" | "localtime2nsec"
  | "strftime" | "strfntime" | "strftime_local" | "strfntime_local" | "strptime" | "strpntime"
  | "strptime_local" | "strpntime_local" | "sec2hms" | "fsec2hms" | "sec2dhms" | "fsec2dhms"
  | "hms2sec" | "hms2fsec" | "dhms2sec" | "dhms2fsec" => return Mill.Dates.call name a b
  | "typeof" => return str a.k
  | "is_empty_map" => return boolV (a.k == "map" && fs.isEmpty)
  | "is_nonempty_map" => return boolV (a.k == "map" && !fs.isEmpty)
  | "is_not_array" => return boolV (a.k != "array")
  | "count" => return natV vals.length
  | "null_count" => return natV (vals.filter V.blank).length
  | "distinct_count" => return natV (vals.map V.s).eraseDups.length
  | "json_parse" => return (Mill.Json.parseValue s).toOption.getD errV
  | "depth" => return natV (Mill.Json.foldV (fun _ _ => 0)
      (fun xs => xs.foldl max 0 + 1) (fun xs => (xs.map Prod.snd).foldl max 0 + 1) a)
  | "leafcount" => return natV (Mill.Json.foldV (fun _ _ => 1)
      (fun xs => xs.sum) (fun xs => (xs.map Prod.snd).sum) a)
  | "format" =>
    let mut parts := s.splitOn "{}"
    let mut text := parts.headD ""
    for x in vs.drop 1 do
      parts := parts.drop 1
      if parts.isEmpty then break
      text := text ++ x.s ++ parts.headD ""
    return str text
  | "is_present" => return boolV (!a.missing)
  | "is_absent" => return boolV a.missing
  | "is_null" => return boolV (a.blank || a.k == "null")
  | "is_not_null" => return boolV (!a.blank && a.k != "null")
  | "is_empty" => return boolV (a.k == "empty")
  | "is_not_empty" => return boolV (!a.blank)
  | "is_numeric" => return boolV a.numeric
  | "is_string" => return boolV (a.k == "empty" || a.k == "string")
  | "is_boolean" | "is_bool" => return boolV (a.k == "bool")
  | "is_not_error" => return boolV (a.k != "error")
  | "is_scalar" => return boolV (a.k != "array" && a.k != "map")
  | "is_not_map" => return boolV (a.k != "map")
  | "is_nan" => return boolV (s == "NaN")
  | "is_json_null" => return boolV (a.k == "null")
  | "haskey" => return boolV (!(atKey a t).missing)
  | "length" => return natV (if a.k == "array" || a.k == "map" then fs.length else if a.missing then 0 else 1)
  | _ => pure ()
  match name with
  | "min" | "max" =>
    return many.foldl (fun r v => if r.blank || (!v.blank && cmpV v r == (if name == "min" then .lt else .gt)) then v else r) absent
  | "sum" | "mean" =>
    let sum := many.foldl (binary "+") (natV 0)
    return if name == "sum" then sum else floatV (sum.f / nf many.length)
  | "mapexcept" => return .obj ((vs.drop 1).foldl (fun m k => erase m k.s) fs)
  | "mapselect" => return .obj (fs.filter fun kv => (vs.drop 1).any (·.s == kv.1))
  | "mapsum" => return .obj (vs.foldl (fun m v => (pairs v).foldl (fun z kv => set z kv.1 kv.2) m) [])
  | "get_keys" => return .arr (if a.k == "array" then (keys fs).map infer else (keys fs).map str)
  | "get_values" => return .arr vals
  | "joink" => return str (String.intercalate t (keys fs))
  | "joinv" => return str (String.intercalate t (vals.map V.s))
  | "joinkv" => return str (String.intercalate c.s (fs.map fun (k,v) => k ++ t ++ v.s))
  | "splitax" | "splita" | "splitnv" | "splitnvx" | "splitkv" | "splitkvx" =>
    let conv := if name.endsWith "x" then str else infer
    if name.startsWith "splitkv" then
      return .obj ((s.splitOn c.s).zipIdx.map fun (q,i) =>
        match q.splitOn t with
        | k::v::rest => (k,conv (String.intercalate t (v::rest)))
        | _ => (toString (i+1),conv q))
    let arr := V.arr ((s.splitOn t).map conv)
    return if name.startsWith "splita" then arr else .obj (pairs arr)
  | "append" => return .arr (vals ++ [b])
  | "concat" => return .arr (vs.flatMap fun v => if let .arr arr := v then arr else [v])
  | "sort" | "sort_array" =>
    let xs := vals.mergeSort fun u v => if t.contains "f" then decide (u.s ≤ v.s) else cmpV u v != .gt
    return .arr (if t.contains "r" then xs.reverse else xs)
  | "json_stringify" => return str (Mill.Json.render a (yes b))
  | _ => pure ()
  if name.startsWith "is_" then return boolV (a.k == (name.drop 3).toString)
  if a.missing then return absent
  match name with
  | "int" => return if (readFloat s).isSome then intV (if (readInt s).isSome then a.i else x.toInt64.toInt) else if a.k == "bool" then natV (if yes a then 1 else 0) else if a.blank then a else errV
  | "float" => return if (readFloat s).isSome then floatV x else if a.blank then a else errV
  | "boolean" | "bool" => return if ["true","false","0","1"].contains s then boolV (s == "true" || s == "1") else errV
  | "string" => return str s
  | "fmtnum" | "fmtifnum" =>
    if !a.numeric then return if name == "fmtifnum" then a else errV
    let isFloat := "fFeEgG".toList.any fun d => t.endsWith (String.singleton d)
    return .atom (if isFloat then "float" else "int") (Mill.More.render t a isFloat)
  | "strlen" => return natV s.length
  | "toupper" => return str s.toUpper
  | "tolower" => return str s.toLower
  | "capitalize" => return str s.capitalize
  | "strip" => return str s.trimAscii.toString
  | "lstrip" => return str s.trimAsciiStart.toString
  | "rstrip" => return str s.trimAsciiEnd.toString
  | "collapse_whitespace" | "clean_whitespace" =>
    return str (String.intercalate " " (((s.map fun z => if z.isWhitespace then ' ' else z).splitOn " ").filter (· != "")))
  | "startswith" => return boolV (s.startsWith t)
  | "endswith" => return boolV (s.endsWith t)
  | "contains" => return boolV (s.contains t)
  | "index" => return if s.contains t then natV (((s.splitOn t).headD "").length + 1) else intV (-1)
  | "substr1" => return str (String.ofList (slice s.toList b c))
  | "substr" | "substr0" =>
    let shift := fun (v : V) => if v.i < 0 then v else intV (v.i+1)
    return str (String.ofList (slice s.toList (shift b) (shift c)))
  | "truncate" => return str (s.take b.i.toNat).toString
  | "leftpad" => return str (String.join (List.replicate (min b.i.toNat 100000-s.length) c.s) ++ s)
  | "rightpad" => return str (s ++ String.join (List.replicate (min b.i.toNat 100000-s.length) c.s))
  | "gssub" => return str (s.replace t c.s)
  | "ssub" => match s.splitOn t with
    | q::u::rest => return str (q ++ c.s ++ String.intercalate t (u::rest))
    | _ => return a
  | "sub" | "gsub" => return str (Mill.Regex.replace t c.s s (name == "gsub"))
  | "regextract" | "regextract_or_else" =>
    return if let some q := (Mill.Regex.captures t s).head? then str q else c
  | "abs" => return if a.k == "int" then natV a.i.natAbs else floatV x.abs
  | "pow" => return binary "**" a b
  | "roundm" => return floatV ((x/y).round*y)
  | "sgn" => return intV (if x < 0 then -1 else if x > 0 then 1 else 0)
  | _ => pure ()
  if !a.numeric then return if a.blank then a else errV
  if a.k == "int" && ["floor","ceil","round"].contains name then return a
  if !["sqrt","exp","log","log10","floor","ceil","round","sin","cos","tan","asin","acos","atan","atan2","logifit"].contains name then return errV
  return floatV (match name with
    | "sqrt" => x.sqrt | "exp" => x.exp | "log" => logarithm x | "log10" => logarithm x * 0.4342944819032518
    | "floor" => x.floor | "ceil" => x.ceil | "round" => x.round
    | "sin" => x.sin | "cos" => x.cos | "tan" => x.tan
    | "asin" => x.asin | "acos" => x.acos | "atan" => x.atan | "atan2" => x.atan2 y
    | "logifit" => 1/(1+(-(y*x+c.f)).exp)
    | _ => x)

structure Env where
  r : Row := {}
  g : Fields := []
  l : Fields := []
  caps : List String := []
  out : Rows := []
  err : String := ""
  keep : Bool := true
  flow : String := ""
  defs : List (String × E) := []
  ctx : Opts := []
  filtering : Bool := false
  fatal : Bool := false

def atom (s : Env) (t : String) : V := Id.run do
  if t.startsWith "\"" then
    let mut text := tl t
    for (cap,i) in s.caps.zipIdx do
      text := text.replace ("\\" ++ toString i) cap
    return str text
  match t with
  | "$*" => return .obj s.r.fs
  | "@*" => return .obj s.g
  | "true" => return boolV true
  | "false" => return boolV false
  | "null" => return nullV
  | "NR" => return natV s.r.nr
  | "FNR" => return natV s.r.fnr
  | "NF" => return natV s.r.fs.length
  | "IFS" | "IPS" | "IRS" | "OFS" | "OPS" | "ORS" | "FLATSEP" =>
    return str ((s.ctx.lookup ("--" ++ t.toLower)).getD
      (if t.endsWith "RS" then "\n" else if t.endsWith "PS" then "=" else if t == "FLATSEP" then "." else ","))
  | "FILENAME" => return str s.r.file
  | "FILENUM" => return natV s.r.filenum
  | "M_PI" => return floatV 3.141592653589793
  | "M_E" => return floatV 2.718281828459045
  | _ =>
    if t.startsWith "$" then return s.r.get (tl t)
    if t.startsWith "@" then return get s.g (tl t)
    if t.toList.head?.any Char.isDigit then return infer t
    return get s.l t

def assign (s : Env) (name : String) (path : List String) (v : V) : Env :=
  let root := patch (atom s name) path v
  let put := fun (fs : Fields) (key : String) => if root.missing then erase fs key else set fs key root
  if name == "$*" then {s with r := {s.r with fs := pairs root}}
  else if name == "@*" then {s with g := pairs root}
  else if name.startsWith "$" then {s with r := {s.r with fs := put s.r.fs (tl name)}}
  else if name.startsWith "@" then {s with g := put s.g (tl name)}
  else {s with l := put s.l name}

def push (s : Env) (fs : Fields) := {s with out := {s.r with fs := fs} :: s.out}

def emitRows : Nat → Fields → List V → Fields → Env → Env
  | 0,_,_,_,s => s
  | n+1,fs,labels,base,s =>
    match labels with
    | k::ks =>
      let names := (fs.flatMap fun kv => keys (pairs kv.2)).eraseDups
      names.foldl (fun m key =>
        emitRows n (fs.map fun (f,v) => (f,atKey v key)) ks (set base k.s (infer key)) m) s
    | [] =>
      let fields := fs.foldl (fun acc (k,v) =>
        if v.missing then acc else if v.k == "map" then acc ++ pairs v else set acc k v) base
      if fields.isEmpty then s else push s fields

def pathOf : Nat → E → String × List E
  | 0,_ => ("",[])
  | n+1,e =>
    if e.t == "#idx" then
      let (root,ks) := pathOf n (hd e.xs)
      (root,ks ++ e.xs.drop 1)
    else (e.t,[])

def label (e : E) : String :=
  let k := (pathOf 64 e).1
  if k.startsWith "@" || k.startsWith "$" then tl k else k

def ev : Nat → Env → E → V × Env
  | 0,s,_ => (absent,s)
  | n+1,s,e => Id.run do
    let t := e.t
    let xs := e.xs
    let a := hd xs
    let b := hd (xs.drop 1)
    let c := hd (xs.drop 2)
    let go := ev n
    let val := fun x => (go s x).1
    let done := fun v => (v,s)
    let skip := fun u => (absent,u)
    match t with
    | "#seq" =>
      let mut m := s
      let mut res := absent
      for x in xs do
        let (v,u) := go m x
        res := v
        m := u
        if m.flow != "" then break
      return (res,m)
    | "#begin" | "#end" | "#call" => return go s a
    | "#break" | "#continue" | "#return" => return (val a,{s with flow := t})
    | "#if" =>
      let (v,m) := go s a
      return go m (if yes v then b else c)
    | "#while" | "#loop" =>
      let w := t == "#while"
      let mut m := if w then s else (go s a).2
      for _ in [:100000] do
        if !yes (go m (if w then a else b)).1 then break
        let (z,u) := go m (if w then b else hd (xs.drop 3))
        if u.flow == "#return" then return (z,u)
        m := {u with flow := ""}
        if u.flow == "#break" then break
        unless w do m := (go m c).2
      return skip m
    | "#for" =>
      let coll := val b
      let mut m := s
      let x := hd a.xs
      for (k,v) in pairs coll do
        let key := if coll.k == "array" then infer k else str k
        m := assign m x.t [] (if a.xs.length == 1 && coll.k == "array" then v else key)
        if let some y := a.xs[1]? then m := assign m y.t [] v
        let (z,u) := go m c
        if u.flow == "#return" then return (z,u)
        m := {u with flow := ""}
        if u.flow == "#break" then break
      return skip m
    | "#set" | "#unset" =>
      let mut m := s
      let (rhs,u) := go m b
      if t == "#set" then m := u
      for dest in (if t == "#unset" then xs else [a]) do
        let (name,ks) := pathOf 64 dest
        let path := ks.map fun x => (go m x).1.s
        let old := (go m dest).1
        let v := if t == "#unset" then absent else if c.t == "=" then rhs else binary (cut c.t) old rhs
        if v.k == "error" && (m.ctx.lookup "exit-on-error").isSome && name.startsWith "$" then
          let op := tag b.xs
          let operands := (b.xs.drop 1).map val
          let types := String.intercalate ", " (operands.map V.k)
          let values := String.intercalate ", " (operands.map fun x => Mill.Json.render x)
          let reason := if operands.length == 1 then "unacceptable value " ++ values ++ " with type " ++ types
            else "unacceptable types " ++ types ++ " with values " ++ values
          let header := "mlr: data error at NR=" ++ toString m.r.nr ++ " FNR=" ++ toString m.r.fnr ++ " FILENAME=" ++ m.r.file ++ "\n"
          let msg := header ++ "mlr: field " ++ tl name ++ ": " ++ op ++ ": " ++ reason ++ "\nmlr: exiting due to data error\n"
          return skip {m with fatal := true,err := msg,flow := "#error"}
        if v.missing && t != "#unset" then continue
        if name == "#pos" || name == "#name" then
          let i := (pos m.r.fs.length (val (hd dest.xs)).i).toNat
          if i > 0 then
            if let some (key,z) := m.r.fs[i-1]? then
              if name == "#pos" then m := assign m ("$"++key) [] v
              else m := {m with r := {m.r with fs := m.r.fs.set (i-1) (v.s,z)}}
        else m := assign m name path v
      return skip m
    | "#bare" | "#filter" =>
      let (v,m) := go s a
      if t == "#bare" && !m.filtering then return (v,m)
      if v.k != "bool" && !v.missing then
        return (v,{m with fatal := true,err := "Filter expression did not evaluate to boolean: got " ++ v.s ++ " value " ++ v.k})
      return (v,{m with keep := yes v})
    | "#emit1" => return skip (push s (pairs (val a)))
    | "#emit" | "#emitf" | "#emitp" =>
      let vars := if a.t == "#tuple" then a.xs else [a]
      let fs := if a.t == "@*" then s.g else if a.t == "$*" then s.r.fs else
        (if t == "#emitf" then xs else vars).map fun x => (label x,val x)
      if t == "#emitf" then return skip (push s fs)
      if a.t == "$*" || a.t == "@*" then
        return skip (fs.foldl (fun m p => emitRows 64 [p] ((xs.drop 1).map val) [] m) s)
      return skip (emitRows 64 fs ((xs.drop 1).map val) [] s)
    | "#print" | "#printn" | "#eprint" | "#eprintn" | "#dump" | "#edump" =>
      let dump := t.endsWith "dump"
      let vs := if xs.isEmpty && dump then [V.obj s.g] else xs.map val
      let line := String.intercalate " " (vs.map fun v =>
        if dump || v.k == "map" || v.k == "array" then Mill.Json.render v true else v.s) ++
        if t.endsWith "n" then "" else "\n"
      if t.startsWith "#e" then return skip {s with err := s.err ++ line}
      return skip (push s [("",.atom "raw" line)])
    | "#un" =>
      let v := val b
      return done (match a.t with
        | "!" => boolV (!yes v)
        | "-" => binary "-" (natV 0) v
        | "~" => intV (-v.i-1)
        | _ => v)
    | "#op" =>
      let op := a.t
      let (l,u) := go s b
      if (op == "&&" && !yes l) || (op == "||" && yes l) ||
        (op == "??" && !l.missing) || (op == "???" && !l.blank) then return (l,u)
      let (r,m) := go u c
      if ["=~","!=~","!~"].contains op then
        let caps := Mill.Regex.captures r.s l.s
        return (boolV (caps.isEmpty != (op == "=~")),{m with caps := caps})
      return (binary op l r,m)
    | "#pos" | "#name" =>
      let i := (pos s.r.fs.length (val a).i).toNat
      if i > 0 then
        if let some (k,v) := s.r.fs[i-1]? then return done (if t == "#pos" then v else str k)
      return done absent
    | "#idx" =>
      if a.t == "ENV" then return done (str ((s.ctx.lookup ("ENV:" ++ (val b).s)).getD ""))
      return done (atKey (val a) (val b).s)
    | "#slice" =>
      let v := val a
      if let .arr arr := v then return done (.arr (slice arr (val b) (val c)))
      return done (str (String.ofList (slice v.s.toList (val b) (val c))))
    | "#arr" => return done (.arr (xs.map val))
    | "#map" =>
      let mut fs := []
      for i in [:xs.length/2] do
        fs := set fs (val (hd (xs.drop (2*i)))).s (val (hd (xs.drop (2*i+1))))
      return done (.obj fs)
    | "#fn" =>
      let args := xs.drop 1
      let vs := args.map val
      if let some f := s.defs.lookup a.t then
        let locals := ((hd (f.xs.drop 1)).xs.map E.t).zip vs
        let (v,m) := go {s with l := locals} (hd (f.xs.drop 2))
        return (v,{m with l := s.l,flow := ""})
      if c.t == "#lambda" then
        let params := (hd c.xs).xs.map E.t
        let body := hd (c.xs.drop 1)
        let coll := val b
        let mut res := []
        for (k,v) in pairs coll do
          let locals := params.zip (if params.length == 1 then [v] else [infer k,v])
          let y := (go {s with l := locals ++ s.l} body).1
          if a.t == "any" && yes y then return done (boolV true)
          if a.t == "every" && !yes y then return done (boolV false)
          if a.t != "filter" || yes y then res := (k,if a.t == "map" then y else v)::res
        if a.t == "any" || a.t == "every" then return done (boolV (a.t == "every"))
        return done (if coll.k == "array" then .arr (res.reverse.map Prod.snd) else .obj res.reverse)
      return done (funV a.t vs)
    | _ => return done (atom s t)

def malformed : Nat → E → Bool
  | 0, _ => false
  | n+1,e => e.t == "#bad" || (["#set","#op"].contains e.t && tag (e.xs.drop 1) == "") ||
    (e.t == "#op" && tag (e.xs.drop 2) == "") || e.xs.any (malformed n)

def functions (fuel : Nat) (e : E) : List String :=
  match fuel with
  | 0 => []
  | n+1 => (if e.t == "#fn" then [tag e.xs] else []) ++ e.xs.flatMap (functions n)

def run (c : Cmd) (rs : Rows) : Result := Id.run do
  let src := String.intercalate "\n" ((c.opts.filter (·.1 == "-e")).map Prod.snd ++ c.args)
  let ts := lex src
  let prog := (parse (ts.length+128) ts "block").xs
  if prog.any (malformed 128) then
    let line := toString ((src.splitOn "\n").length+1)
    let whereAt := if src.trimAscii.toString.endsWith ";" then
      "\";\" at line 1 column " ++ toString src.trimAsciiEnd.toString.length
      else "\"\" at line " ++ line ++ " column 1"
    return {code := 1,err := "mlr: cannot parse DSL expression.\nmlr: Parse error on token " ++ whereAt ++ ".\nExpected one of:\n" ++ "  { ( field_name $[ braced_field_name $[[ $[[[ full_srec oosvar_name @[ braced_oosvar_name\n  full_oosvar all non_sigil_name float int + - .+ .- ! ~ string_literal regex_case_insensitive\n  int_literal float_literal boolean_literal null_literal inf_literal nan_literal\n  const_M_PI const_M_E panic [ ctx_IPS ctx_IFS ctx_IRS ctx_OPS ctx_OFS ctx_ORS\n  ctx_FLATSEP ctx_NF ctx_NR ctx_FNR ctx_FILENAME ctx_FILENUM env func\n\n"}
  if c.has "-X" then return {}
  let mut s : Env := {ctx := c.opts.reverse,filtering := c.name == "filter"}
  for (flag,param) in c.opts do
    if flag == "-s" then
      let parts := param.splitOn "="
      s := {s with g := set s.g (parts.headD "") (infer (String.intercalate "=" (parts.drop 1)))}
  for d in prog do
    if d.t == "#def" then s := {s with defs := (tag d.xs,d)::s.defs}
  let builtin := ((Mill.Manual.pages.lookup "-f").getD "").splitOn "\n"
  for fn in prog.flatMap (functions 128) do
    if !builtin.contains fn && (s.defs.lookup fn).isNone && !["func","panic"].contains fn then return failMsg ("function name not found: " ++ fn)
  let exec := fun (u : Env) (p : List E) => (ev 512 u (.node "#seq" p)).2
  s := exec s (prog.filter (·.t == "#begin"))
  let main := prog.filter fun x => !["#begin","#end","#def"].contains x.t
  if c.name == "filter" && !rs.isEmpty && main.getLast?.any (·.t == "#set") then
    return {code := 1,err := "Filter expression did not evaluate to boolean: got null value null"}
  for row in rs do
    s := exec {s with r := row, l := [],keep := c.name != "filter",caps := [],flow := ""} main
    if s.fatal then return {code := 1,err := s.err,rows := s.out.reverse}
    if !c.has "-q" && s.keep != c.has "-x" then s := push s s.r.fs
  s := exec {s with r := {s.r with fs := []},l := [],flow := ""} (prog.filter (·.t == "#end"))
  return {rows := s.out.reverse, err := s.err}

end Mill.Dsl

