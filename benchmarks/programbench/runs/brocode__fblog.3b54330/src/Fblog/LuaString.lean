import Fblog.LuaVM
import Fblog.LuaNum
import Fblog.LuaPat
namespace Fblog.LuaString
open Fblog.LuaVM
open Fblog.LuaNum (N)
open Fblog.LuaPat (Bytes Hit bytes asString)
abbrev Invoke := Site → V → List V → M (List V)

structure Args where
  site : Site
  full : String
  vs : List V
def Args.arg (a : Args) (i : Nat) : V := a.vs[i-1]?.getD .nil
def Args.tyAt (a : Args) (i : Nat) := (a.vs[i-1]?.map V.ty).getD "no value"
def Args.err {α : Type} (a : Args) (s : String) : M α :=
  failL a.site.l s ["[C]: in ?", "[C]: in function '" ++ a.full ++ "'"]
def Args.bad {α : Type} (a : Args) (i : Nat) (why : String) : M α := do
  let nm := if a.site.name != "?" then a.site.name else (a.full.splitOn ".").getLastD "?"
  let isMeth := a.site.kind == "method"
  if isMeth && i == 1 then return ← a.err ("calling '" ++ nm ++ "' on bad self (" ++ why ++ ")")
  let n := if isMeth then i-1 else i
  a.err ("bad argument #" ++ toString n ++ " to '" ++ nm ++ "' (" ++ why ++ ")")
def Args.typeErr {α : Type} (a : Args) (i : Nat) (wanted : String) : M α :=
  a.bad i (wanted ++ " expected, got " ++ a.tyAt i)
def Args.str (a : Args) (i : Nat) : M Bytes := do
  if let some s := (a.arg i).asBytes then return s
  a.typeErr i "string"
def Args.num (a : Args) (i : Nat) : M N := do
  if let some n := (a.arg i).asNum then return n
  a.typeErr i "number"
def Args.int (a : Args) (i : Nat) : M Int := do
  let n ← a.num i
  if let some z := Fblog.LuaNum.integer? n then return z
  a.bad i "number has no integer representation"
def Args.optInt (a : Args) (i : Nat) (dflt : Int) := if (a.arg i).isNil then pure dflt else a.int i
def Args.optStr (a : Args) (i : Nat) (dflt : Bytes) := if (a.arg i).isNil then pure dflt else a.str i
def Args.tab (a : Args) (i : Nat) : M Nat := do
  if let .tbl id := a.arg i then return id
  a.typeErr i "table"
def Args.anyVal (a : Args) (i : Nat) : M V := do
  if a.vs.length < i then return ← a.bad i "value expected"
  return a.arg i
def Args.liftR {α : Type} (a : Args) : Except String α → M α
  | .ok x => pure x | .error s => a.err s

def relative (n : Nat) (i : Int) : Int := if i < 0 then (n : Int)+1+i else i
def start0 (n : Nat) (i : Int) := ((relative n i)-1).toNat
def stop0 (n : Nat) (j : Int) := min n (relative n j).toNat
def hitText (s : Bytes) (h : Hit) := V.str (s.extract h.start h.stop)
def capsOf (s : Bytes) (h : Hit) := h.caps.map fun
  | .span i j => V.str (s.extract i j)
  | .pos i => vi i
  | .opened _ => V.nil
def matchValues (s : Bytes) (h : Hit) : List V :=
  if h.caps.isEmpty then [hitText s h] else capsOf s h

def findStr (a : Args) (wantPos : Bool) : M (List V) := do
  let s ← a.str 1
  let p ← a.str 2
  let i ← a.optInt 3 1
  let plain := wantPos && (a.arg 4).truth
  let m ← a.liftR (Fblog.LuaPat.find s p (start0 s.size i) plain wantPos)
  let some h := m | return [.nil]
  if wantPos then return [vi (h.start+1 : Nat), vi h.stop] ++ capsOf s h
  return matchValues s h

def expandRepl (a : Args) (s repl : Bytes) (h : Hit) : M Bytes :=
  let rec loop : Nat → Nat → Bytes → M Bytes
    | 0, _, acc => pure acc
    | k+1, i, acc => do
      if i ≥ repl.size then return acc
      let c := Fblog.LuaPat.atByte repl i
      if c != 37 then return ← loop k (i+1) (acc.push (UInt8.ofNat c))
      let d := Fblog.LuaPat.atChar repl (i+1)
      if d == '%' then return ← loop k (i+2) (acc.push 37)
      if !d.isDigit then return ← a.err "invalid use of '%' in replacement string"
      let n := d.toNat-48
      if n == 0 || (n == 1 && h.caps.isEmpty) then return ← loop k (i+2) (acc ++ s.extract h.start h.stop)
      let some v := (capsOf s h)[n-1]? | a.err ("invalid capture index %" ++ String.singleton d)
      loop k (i+2) (acc ++ v.asBytes.getD #[])
  loop (repl.size+1) 0 #[]

def replacement (invoke : Invoke) (a : Args) (s : Bytes) (h : Hit) (repl : V) : M Bytes := do
  if let some text := repl.asBytes then return ← expandRepl a s text h
  let vals := matchValues s h
  let v ← match repl with
    | .tbl id => getKey id (vals.headD .nil)
    | _ => do pure ((← invoke {l := a.site.l} repl vals).headD .nil)
  if !v.truth then return s.extract h.start h.stop
  let some bs := v.asBytes | a.err ("invalid replacement value (a " ++ v.ty ++ ")")
  return bs

def gsub (invoke : Invoke) (a : Args) : M (List V) := do
  let s ← a.str 1
  let p ← a.str 2
  let repl := a.arg 3
  if repl.asBytes.isNone && !["table","function"].contains repl.ty then
    return ← a.bad 3 "string/function/table expected"
  let mx ← a.optInt 4 (s.size+1 : Nat)
  let anchor := Fblog.LuaPat.atChar p 0 == '^'
  let rec loop : Nat → Nat → Nat → Option Nat → Bytes → M (List V)
    | fuel, i, n, lastEnd, acc => do
      if i > s.size || n ≥ mx.toNat then return [.str (acc ++ s.extract i s.size),vi n]
      match fuel with
      | 0 => return [.str (acc ++ s.extract i s.size),vi n]
      | k+1 =>
        let h? ← a.liftR (Fblog.LuaPat.matchHere s p i (p.size+3) i (if anchor then 1 else 0) [])
        if let some h := h? then
          if some h.stop != lastEnd then
            let v ← replacement invoke a s h repl
            let acc' := acc ++ v
            if anchor then return [.str (acc' ++ s.extract h.stop s.size),vi (n+1 : Nat)]
            return ← loop k h.stop (n+1) (some h.stop) acc'
        if anchor || i == s.size then return [.str (acc ++ s.extract i s.size),vi n]
        loop k (i+1) n lastEnd (acc.push (s[i]?.getD 0))
  loop (s.size*2+3) 0 0 none #[]

def iterMatch (site : Site) (id : Nat) : M (List V) := do
  let a : Args := ⟨site,"string.gmatch",[]⟩
  let some it := (← get).iters[id]? | return []
  let s := it.s
  let p := it.pat
  let h? ← a.liftR (Fblog.LuaPat.firstHit (fun i => do
    let m ← Fblog.LuaPat.matchHere s p i (p.size+3) i 0 []
    return m.filter (fun h => some h.stop != it.lastEnd)) (s.size+1-it.init) it.init)
  let some h := h? | return []
  modify fun st => {st with iters := st.iters.setIfInBounds id {it with init := h.stop, lastEnd := some h.stop}}
  return matchValues s h

def uintDigits (n base : Nat) (upperCase : Bool) : String :=
  let rec go : Nat → Nat → List Char → List Char
    | 0, _, acc => acc
    | k+1, v, acc =>
      let d := v%base
      let c := Char.ofNat (if d < 10 then 48+d else (if upperCase then 55 else 87)+d)
      if v < base then c::acc else go k (v/base) (c::acc)
  String.ofList (go 66 n [])

def fixed (x : Float) (prec : Nat) : String := Id.run do
  let (neg,e,m) := Fblog.LuaNum.parts x
  if e == 2047 then return Fblog.LuaNum.formatF x
  let (a,b) := Fblog.LuaNum.magnitude e m
  let w := a * 10^prec
  let q := w/b
  let r := (w%b)*2
  let q := if r > b || (r == b && q%2 == 1) then q+1 else q
  let cs := toString q
  let sg := if neg then "-" else ""
  if prec == 0 then return sg ++ cs
  let ds := (Fblog.LuaNum.zeros (prec+1-cs.length) ++ cs).toList
  return sg ++ String.ofList (ds.take (ds.length-prec)) ++ "." ++ String.ofList (ds.drop (ds.length-prec))

def pad (c : Char) (n : Nat) := String.ofList (List.replicate n c)

def format (a : Args) : M (List V) := do
  let fmt ← a.str 1
  let rec go : Nat → List Char → Nat → String → M String
    | 0, _, _, acc | _, [], _, acc => pure acc
    | k+1, c::rest, n, acc => do
      if c != '%' then return ← go k rest n (acc ++ String.singleton c)
      if rest.head? == some '%' then return ← go k (rest.drop 1) n (acc ++ "%")
      let flags := rest.takeWhile (fun d => "-+ #0".toList.contains d)
      let rs := rest.drop flags.length
      let widthCs := rs.takeWhile Char.isDigit
      let width := (String.ofList widthCs).toNat?.getD 0
      let rs := rs.drop widthCs.length
      let hasDot := rs.head? == some '.'
      let rs := if hasDot then rs.drop 1 else rs
      let preCs := rs.takeWhile Char.isDigit
      let prec := (String.ofList preCs).toNat?.getD 0
      if widthCs.length > 2 || preCs.length > 2 then return ← a.err "invalid format (width or precision too long)"
      let d::tail := rs.drop preCs.length | a.err "invalid conversion specification: '%'"
      let v ← a.anyVal n
      let val ← match d with
        | 's' => do
          let t := showV v
          pure (if hasDot then String.ofList (t.toList.take prec) else t)
        | 'q' => do
          if let .str b := v then pure (reprStr (asString b)) else pure (showV v)
        | 'i' | 'd' => do pure (toString (← a.int n))
        | 'u' | 'x' | 'X' | 'o' => do
          let z ← a.int n
          let b := if d == 'u' then 10 else if d == 'o' then 8 else 16
          pure (uintDigits (bits z).toNat b (d == 'X'))
        | 'f' | 'F' => do pure (fixed (← a.num n).toF (if hasDot then prec else 6))
        | 'g' | 'G' => do
          let t := Fblog.LuaNum.formatF (← a.num n).toF
          pure (if t.endsWith ".0" then (t.dropEnd 2).toString else t)
        | 'c' => do pure (String.singleton (Char.ofNat ((bits (← a.int n)).toNat % 256)))
        | _ => a.err ("invalid conversion '%" ++ String.singleton d ++ "' to 'format'")
      let numeric := "idfgFG".toList.contains d
      let val := if flags.contains '+' && numeric && !val.startsWith "-" then "+" ++ val else val
      let pc := if flags.contains '0' && !flags.contains '-' then '0' else ' '
      let ps := pad pc (width-val.length)
      let val := if flags.contains '-' then val ++ ps
                 else if pc == '0' && (val.startsWith "-" || val.startsWith "+") then
                   String.ofList (val.toList.take 1) ++ ps ++ String.ofList (val.toList.drop 1)
                 else ps ++ val
      go k tail (n+1) (acc ++ val)
  let chars := (asString fmt).toList
  return [vs (← go (chars.length+1) chars 2 "")]

def callString (invoke : Invoke) (a : Args) : M (List V) := do
  match a.full with
  | "string.find" => findStr a true
  | "string.match" => findStr a false
  | "string.gsub" => gsub invoke a
  | "string.gmatch" =>
    let s ← a.str 1
    let p ← a.str 2
    let pos ← a.optInt 3 1
    let st ← get
    set {st with iters := st.iters.push ⟨s,p,start0 s.size pos,none⟩}
    return [.iterator st.iters.size]
  | "string.format" => format a
  | "string.len" => return [vi (← a.str 1).size]
  | "string.lower" | "string.upper" =>
    let s ← a.str 1
    return [.str (s.map fun b => if a.full == "string.lower" && b ≥ 65 && b ≤ 90 then b+32
                         else if a.full == "string.upper" && b ≥ 97 && b ≤ 122 then b-32 else b)]
  | "string.reverse" => return [.str (← a.str 1).reverse]
  | "string.sub" =>
    let s ← a.str 1
    let i ← a.int 2
    let j ← a.optInt 3 (-1)
    return [.str (s.extract (start0 s.size i) (stop0 s.size j))]
  | "string.byte" =>
    let s ← a.str 1
    let i ← a.optInt 2 1
    let j ← a.optInt 3 (max 1 (relative s.size i))
    return (s.extract (start0 s.size i) (stop0 s.size j)).toList.map fun b => vi b.toNat
  | "string.char" =>
    let bs ← (List.range a.vs.length).mapM fun i => do
      let z ← a.int (i+1)
      if z < 0 || z > 255 then return ← a.bad (i+1) "value out of range"
      pure (UInt8.ofNat z.toNat)
    return [.str bs.toArray]
  | "string.rep" =>
    let s ← a.str 1
    let n := (← a.int 2).toNat
    let sep ← a.optStr 3 #[]
    if n == 0 || s.size + sep.size == 0 then return [.str #[]]
    if n*s.size + (n-1)*sep.size > 16777216 then return ← a.err "resulting string too large"
    return [.str ((List.range n).foldl (fun acc i => (if i == 0 then acc else acc ++ sep) ++ s) #[])]
  | _ => callFail a.site .nil

end Fblog.LuaString
