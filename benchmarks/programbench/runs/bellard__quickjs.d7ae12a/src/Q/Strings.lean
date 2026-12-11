import Q.Core
import Q.Value
import Q.Regex
namespace Q.Strings
open Q.Core Q.Value

def methods : List String :=
  ["toString","valueOf","at","charAt","charCodeAt","codePointAt","concat","endsWith",
   "includes","indexOf","lastIndexOf","localeCompare","match","matchAll","normalize",
   "padEnd","padStart","repeat","replace","replaceAll","search","slice","split",
   "startsWith","substr","substring","toLocaleLowerCase","toLocaleUpperCase",
   "toLowerCase","toUpperCase","trim","trimEnd","trimStart","trimLeft","trimRight",
   "isWellFormed","toWellFormed"]

-- JS indices count UTF-16 code units. Reserve private scalars for isolated halves.
def units (s : String) : Array Nat := Id.run do
  let mut a := #[]
  for c in s.toList do
    let n := c.toNat
    if 0xf0000 ≤ n && n < 0xf0800 then
      a := a.push (0xd800 + (n - 0xf0000))
    else if n < 65536 then a := a.push n
    else a := (a.push (0xd800 + (n - 65536) / 1024)).push (0xdc00 + n % 1024)
  return a

def point (a : Array Nat) (i : Nat) : Nat :=
  let n := a[i]?.getD 0
  let m := a[i+1]?.getD 0
  if 0xd800 ≤ n && n < 0xdc00 && 0xdc00 ≤ m && m < 0xe000 then
    65536 + (n - 0xd800) * 1024 + (m - 0xdc00)
  else n

def sub (a : Array Nat) (i j : Nat) (repair := false) : String := Id.run do
  let mut s := ""
  let mut next := i
  for k in [i:min a.size j] do
    if k < next then continue
    let n := if k + 1 < j then point a k else a[k]!
    if n > 65535 then next := k+2
    let v := if 0xd800 ≤ n && n < 0xe000 then
               if repair then 0xfffd else 0xf0000 + (n - 0xd800)
             else n
    s := s.push (Char.ofNat v)
  return s

def clampPos (n : Nat) (i : Int) (relative := false) : Nat :=
  min n (if relative && i < 0 then (n : Int) + i else i).toNat

def integer (v : Val) : M Int := do
  let f ← num v
  if f.isNaN then return 0
  if f > 4294967296 then return 4294967296
  if f < -4294967296 then return -4294967296
  return truncInt f

def hasAt (s t : Array Nat) (i : Nat) : Bool := Id.run do
  if i + t.size > s.size then return false
  for j in [:t.size] do
    if s[i+j]! != t[j]! then return false
  return true

abbrev Hit := Nat × List (Option String)
abbrev Names := List (String × Nat)
def full (h : Hit) : String := (h.2.head?.join).getD ""
def capture (s : Option String) : Val := (s.map Val.str).getD .undef

def literal (s : Array Nat) (pattern : String) (many : Bool) : List Hit := Id.run do
  let t := units pattern
  let mut hits := #[]
  let mut next := 0
  for i in [:s.size+1] do
    if i ≥ next && hasAt s t i then
      hits := hits.push (i,[some pattern])
      if !many then break
      next := i + t.size
  return hits.toList

def groups (ns : Names) (vs : List Val) : M Val := do
  if ns.isEmpty then return .undef
  alloc {proto := .null, props := ns.map fun (k,i) => (k,arg vs i)}

def matchArray (s : String) (ns : Names) (h : Hit) (indices : Bool) : M Val := do
  let vs := h.2.map capture
  let v ← arrayV vs
  put v "index" (natV h.1)
  put v "input" (.str s)
  put v "groups" (← groups ns vs)
  if indices then
    let mut spans := #[]
    for c in h.2 do
      if let some t := c then
        let off := ((full h).splitOn t).head?.getD ""
        let i := h.1 + (if t.isEmpty then 0 else (units off).size)
        spans := spans.push (← arrayV [natV i,natV (i+(units t).size)])
      else spans := spans.push .undef
    let d ← arrayV spans.toList
    put d "groups" (← groups ns spans.toList)
    put v "indices" d
  return v

def splitHits (a : Array Nat) (hs : List Hit) (lim : Nat) : M Val := do
  if lim == 0 || (a.isEmpty && !hs.isEmpty) then return ← arrayV []
  let mut out := #[]
  let mut pos := 0
  for h in hs do
    if out.size ≥ lim then break
    let stop := h.1 + (units (full h)).size
    if stop ≤ pos || h.1 ≥ a.size then continue
    out := out.push (.str (sub a pos h.1))
    for c in h.2.drop 1 do
      if out.size ≥ lim then break
      out := out.push (capture c)
    pos := stop
  if out.size < lim then out := out.push (.str (sub a pos a.size))
  arrayV out.toList

def expand (fmt : String) (a : Array Nat) (h : Hit) (ns : Names) : String := Id.run do
  let cs := fmt.toList.toArray
  let caps := h.2.toArray
  let mut out := ""
  let mut next := 0
  for i in [:cs.size] do
    if i < next then continue
    if cs[i]! != '$' || i+1 ≥ cs.size then
      out := out.push cs[i]!
      continue
    next := i+2
    let c := cs[i+1]!
    if c == '$' then out := out.push '$'
    else if c == '&' then out := out ++ full h
    else if c.toNat == 96 then out := out ++ sub a 0 h.1
    else if c.toNat == 39 then out := out ++ sub a (h.1+(units (full h)).size) a.size
    else if c == '<' && !ns.isEmpty && (cs.extract next cs.size).contains '>' then
      let key := String.ofList (((cs.extract next cs.size).toList).takeWhile (· != '>'))
      next := next + key.length + 1
      if let some k := ns.lookup key then out := out ++ (caps[k]?.join).getD ""
    else if c.isDigit then
      let mut k := c.toNat - 48
      let d := cs[next]?.getD ' '
      let m := k*10 + (d.toNat - 48)
      if d.isDigit && m > 0 && m < caps.size then
        k := m
        next := next + 1
      if k > 0 && k < caps.size then out := out ++ caps[k]!.getD ""
      else
        out := out.push '$'
        next := i+1
    else
      out := out.push '$'
      next := i+1
  return out

def replaceHits (call : Call) (s : String) (a : Array Nat) (hs : List Hit)
    (ns : Names) (r : Val) : M Val := do
  let cb ← callable r
  let fmt ← if cb then pure "" else str r
  let mut pos := 0
  let mut out := ""
  for h in hs do
    out := out ++ sub a pos h.1
    if cb then
      let vs := h.2.map capture
      let g ← groups ns vs
      let args := vs ++ [natV h.1,.str s] ++ (if g.isU then [] else [g])
      out := out ++ (← str (← call r .undef args false))
    else out := out ++ expand fmt a h ns
    pos := h.1 + (units (full h)).size
  return .str (out ++ sub a pos a.size)

def iterator (vs : List Val) : M Val := alloc {kind := "Iterator", elems := vs.toArray}

-- Regex engine offsets are character indices; translate at the JS boundary.
def regexRun (call : Call) (name : String) (s : String) (rx r : Val) : M Val := do
  let o ← obj rx
  let re := o.kind == "RegExp"
  let lit := !re && ["replace","replaceAll","split"].contains name
  let pat ← if re then str (property o "source") else if !lit && rx.isU then pure "" else str rx
  let flags ← if re then str (property o "flags") else pure (if name == "matchAll" then "g" else "")
  let g := flags.contains 'g'
  let sticky := flags.contains 'y'
  if re && !g && (name == "matchAll" || name == "replaceAll") then
    return ← typeErr "RegExp must have global flag"
  let single := name == "test" || name == "exec"
  if single && !re then return ← typeErr "not a RegExp"
  let many := !single && name != "search" && (g || name == "split" || name == "replaceAll")
  let stateful := re && (g || sticky) && name != "split" && name != "search"
  let a := units s
  let start ← if stateful && (!many || name == "matchAll") then
                do pure (← integer (property o "lastIndex")).toNat
              else pure 0
  let ns := if lit then [] else Q.Regex.groupNames pat
  let f := if name == "split" then flags.replace "y" "" else flags
  let wide := s.length != a.size
  let hs := if lit then literal a pat many else if start > a.size then [] else
    let raw := Q.Regex.matches pat f s (if wide then (sub a 0 start).length else start) many
    if wide then raw.map (fun h => ((units (s.take h.1).toString).size, h.2)) else raw
  if stateful && name != "matchAll" then
    let idx := match hs.head? with
      | some h => if many then 0 else h.1 + (units (full h)).size
      | none => 0
    put rx "lastIndex" (natV idx)
  let d := flags.contains 'd'
  match name with
  | "test" => return .bool (!hs.isEmpty)
  | "search" => return (hs.head?.map fun h => natV h.1).getD (intV (-1))
  | "matchAll" => iterator (← hs.mapM (fun h => matchArray s ns h d))
  | "replace" | "replaceAll" => replaceHits call s a hs ns r
  | "split" =>
    let lim ← if r.isU then pure 4294967295 else do pure ((← int r) % 4294967296).toNat
    if rx.isU then arrayV (if lim == 0 then [] else [.str s])
    else splitHits a hs lim
  | _ =>
    let some h := hs.head? | return .null
    if many then arrayV (hs.map fun x => .str (full x))
    else matchArray s ns h d

def space (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (8192 ≤ n && n ≤ 8202) ||
    [32,160,5760,8232,8233,8239,8287,12288,65279].contains n

def changeCase (s : String) (upper : Bool) : String := Id.run do
  let mut out := ""
  for c in s.toList do
    let n := c.toNat
    let k := if upper then n-32 else n
    if upper && c == 'ß' then out := out ++ "SS"
    else if !upper && c == 'İ' then out := out ++ "i̇"
    else if upper && c == 'ς' then out := out.push 'Σ'
    else if (192 ≤ k && k ≤ 222 && k != 215) || (913 ≤ k && k ≤ 939 && k != 930) ||
        (1040 ≤ k && k ≤ 1071) then
      out := out.push (Char.ofNat (if upper then k else n+32))
    else out := out.push (if upper then c.toUpper else c.toLower)
  return out

def construct (cp : Bool) (args : List Val) : M Val := do
  let mut a := #[]
  for x in args do
    if cp then
      let f ← num x
      let i := truncInt f
      if i < 0 || i > 0x10ffff || f != Float.ofInt i then return ← rangeErr "invalid code point"
      let n := i.toNat
      if n < 65536 then a := a.push n
      else a := (a.push (0xd800+(n-65536)/1024)).push (0xdc00+n%1024)
    else a := a.push ((← int x) % 65536).toNat
  return .str (sub a 0 a.size)

def searchLiteral (name : String) (a : Array Nat) (x y : Val) : M Val := do
  if name != "indexOf" && name != "lastIndexOf" && (← obj x).kind == "RegExp" then
    return ← typeErr "first argument must not be a RegExp"
  let t := units (← str x)
  let n := a.size
  let last := name == "lastIndexOf"
  let k ← integer y
  let f ← num y
  let i := if (name == "endsWith" && y.isU) || (last && f.isNaN) then n else clampPos n k
  if name == "startsWith" then return .bool (hasAt a t i)
  if name == "endsWith" then return .bool (i ≥ t.size && hasAt a t (i-t.size))
  for j in [:(if last then i+1 else n+1-i)] do
    let k := if last then i-j else i+j
    if hasAt a t k then
      if name == "includes" then return .bool true
      return natV k
  if name == "includes" then return .bool false
  return intV (-1)

def run (call : Call) (name : String) (recv : Val) (args : List Val) : M Val := do
  let x := arg args
  let y := arg args 1
  if name == "fromCodePoint" || name == "fromCharCode" then
    return ← construct (name == "fromCodePoint") args
  if recv.nil then return ← typeErr "cannot convert to object"
  if name == "test" || name == "exec" then
    return ← regexRun call name (← str x) recv .undef
  if name == "valueOf" || name == "toString" then
    if let .str _ := recv then return recv
    let o ← obj recv
    if name == "toString" && o.kind == "RegExp" then return .str (← str recv)
    if let .str s := o.data then return .str s
    return ← typeErr "not a string"
  let s ← str recv
  let a := units s
  let n := a.size
  match name with
  | "match" | "search" | "replace" | "replaceAll" | "matchAll" | "split" =>
    regexRun call name s x y
  | "startsWith" | "endsWith" | "indexOf" | "lastIndexOf" | "includes" =>
    searchLiteral name a x y
  | "at" | "charAt" | "charCodeAt" | "codePointAt" =>
    let k ← integer x
    let j := if name == "at" && k < 0 then k+n else k
    let i := j.toNat
    if j < 0 || i ≥ n then
      if name == "charAt" then return .str ""
      if name == "charCodeAt" then return .num (0/0)
      return .undef
    if name == "charCodeAt" then return natV a[i]!
    if name == "codePointAt" then return natV (point a i)
    return .str (sub a i (i+1))
  | "slice" | "substring" | "substr" =>
    let rel := name != "substring"
    let i := clampPos n (← integer x) rel
    let k ← if y.isU then pure (Int.ofNat n) else integer y
    let j := if name == "substr" then i+k.toNat else clampPos n k rel
    if !rel && j < i then return .str (sub a j i)
    return .str (sub a i j)
  | "trim" | "trimLeft" | "trimStart" | "trimRight" | "trimEnd" =>
    let cs := if name == "trimEnd" || name == "trimRight" then s.toList else s.toList.dropWhile space
    let cs := if name == "trimStart" || name == "trimLeft" then cs else (cs.reverse.dropWhile space).reverse
    return .str (String.ofList cs)
  | "toUpperCase" | "toLocaleUpperCase" => return .str (changeCase s true)
  | "toLowerCase" | "toLocaleLowerCase" => return .str (changeCase s false)
  | "repeat" =>
    let k ← integer x
    if k < 0 || k > 2147483647 || k.toNat*n > 16777216 then return ← rangeErr "invalid count value"
    if n == 0 then return .str ""
    let mut out := ""
    for _ in [:k.toNat] do out := out ++ s
    return .str out
  | "padStart" | "padEnd" =>
    let k := (← integer x).toNat - n
    if k == 0 then return .str s
    let pad := units (← if y.isU then pure " " else str y)
    if pad.isEmpty then return .str s
    if k > 16777216 then return ← rangeErr "invalid string length"
    let mut fill := #[]
    for i in [:k] do fill := fill.push pad[i%pad.size]!
    let b := if name == "padStart" then fill ++ a else a ++ fill
    return .str (sub b 0 b.size)
  | "concat" =>
    let mut out := s
    for v in args do out := out ++ (← str v)
    return .str out
  | "localeCompare" =>
    let b := units (← str x)
    for i in [:min n b.size] do
      if a[i]! != b[i]! then return intV (if a[i]! < b[i]! then -1 else 1)
    return intV (if n == b.size then 0 else if n < b.size then -1 else 1)
  | "normalize" =>
    let form ← if x.isU then pure "NFC" else str x
    if !["NFC","NFD","NFKC","NFKD"].contains form then return ← rangeErr "bad normalization form"
    let mut out := s
    for (p,q) in [("é","é"),("É","É"),("ü","ü"),("ñ","ñ"),("Å","Å"),("ä","ä"),("ö","ö"),("ç","ç")] do
      out := if form.endsWith "D" then out.replace p q else out.replace q p
    return .str out
  | "isWellFormed" => return .bool (sub a 0 n true == s)
  | "toWellFormed" => return .str (sub a 0 n true)
  | "iterator" | "[Symbol.iterator]" | "Symbol.iterator" =>
    iterator (s.toList.map fun c => .str (String.singleton c))
  | _ => return .undef

end Q.Strings
