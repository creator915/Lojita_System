import Q.Core
import Q.Value
import Q.Scope
import Q.Typed
namespace Q.Json
open Q.Core Q.Value

private def bad {α : Type} (msg : String) : M α := failJS "SyntaxError" msg

structure Reader where
  cs : Array Char
  ext : Bool

def Reader.ch (r : Reader) (i : Nat) : Char := r.cs[i]?.getD '\x00'
def Reader.sub (r : Reader) (i j : Nat) := String.ofList (r.cs.extract i j).toList

def Reader.scan (r : Reader) (start : Nat) (p : Char → Bool) : Nat := Id.run do
  for i in [start:r.cs.size] do
    if !p (r.ch i) then return i
  return r.cs.size

def Reader.skip (r : Reader) (start : Nat) : M Nat := do
  let mut i := start
  for _ in [start:r.cs.size] do
    if i >= r.cs.size then break
    let c := r.ch i
    if [' ', '\t', '\n', '\r'].contains c ||
        (r.ext && [11,12,160,65279,8232,8233].contains c.toNat) then
      i := i+1
    else if r.ext && c == '/' && r.ch (i+1) == '/' then
      i := r.scan (i+2) fun d => d != '\n' && d != '\r'
    else if r.ext && c == '/' && r.ch (i+1) == '*' then
      i := i+2
      for j in [i:r.cs.size] do
        if r.ch j == '*' && r.ch (j+1) == '/' then break
        i := i+1
      if i >= r.cs.size then return ← bad "unexpected end of comment"
      i := i+2
    else break
  return i

private def digit (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then c.toLower.toNat - 87 else 16

def Reader.hex (r : Reader) (i n : Nat) : M Nat := do
  let mut x := 0
  for j in [i:i+n] do
    let d := digit (r.ch j)
    if d == 16 then return ← bad "malformed escape sequence in string literal"
    x := 16*x+d
  return x

def Reader.isQuote (r : Reader) (i : Nat) :=
  r.ch i == '"' || (r.ext && r.ch i == '\'')

def Reader.stringLit (r : Reader) (start : Nat) : M (String × Nat) := do
  let mut i := start+1
  let mut s := ""
  for _ in [start+1:r.cs.size] do
    if i >= r.cs.size then break
    let c := r.ch i
    i := i+1
    if c == r.ch start then return (s,i)
    if c.toNat < 32 then return ← bad "invalid character in string literal"
    if c != '\\' then
      s := s.push c
      continue
    if i >= r.cs.size then break
    let e := r.ch i
    i := i+1
    match e with
    | '"' | '\\' | '/' => s := s.push e
    | 'b' => s := s.push '\x08'
    | 'f' => s := s.push '\x0c'
    | 'n' => s := s.push '\n'
    | 'r' => s := s.push '\r'
    | 't' => s := s.push '\t'
    | 'u' =>
      let mut x ← r.hex i 4
      i := i+4
      if x >= 0xd800 && x < 0xdc00 && r.ch i == '\\' && r.ch (i+1) == 'u' then
        let y ← r.hex (i+2) 4
        if y >= 0xdc00 && y < 0xe000 then
          i := i+6
          x := 65536+(x-0xd800)*1024+(y-0xdc00)
      s := s.push (Char.ofNat (if 0xd800 ≤ x && x < 0xe000 then 65533 else x))
    | _ =>
      if !r.ext then return ← bad "malformed escape sequence in string literal"
      match e with
      | 'x' => s := s.push (Char.ofNat (← r.hex i 2)); i := i+2
      | 'v' => s := s.push '\x0b'
      | '0' => s := s.push '\x00'
      | '\n' => pure ()
      | '\r' => if r.ch i == '\n' then i := i+1
      | _ => s := s.push e
  bad "unexpected end of string"

def idStart (c : Char) := c.isAlpha || c == '$' || c == '_' || c.toNat >= 128
def idChar (c : Char) := idStart c || c.isDigit

def Reader.number (r : Reader) (start : Nat) : M (Val × Nat) := do
  let neg := r.ch start == '-'
  let i := if neg || r.ch start == '+' then start+1 else start
  let sign := fun (x : Float) => if neg then -x else x
  if r.ext && idStart (r.ch i) then
    let j := r.scan i idChar
    match r.sub i j with
    | "Infinity" => return (.num (sign (1/0)),j)
    | "NaN" => return (.num (0/0),j)
    | _ => return ← bad "invalid number"
  if r.ext && r.ch i == '0' then
    let b := match (r.ch (i+1)).toLower with
      | 'x' => 16 | 'b' => 2 | 'o' => 8 | _ => 0
    if b > 0 then
      let j := r.scan (i+2) (fun c => digit c < b)
      if j == i+2 || idChar (r.ch j) then return ← bad "invalid number"
      let mut n := 0
      for k in [i+2:j] do n := n*b + digit (r.ch k)
      return (.num (sign (Float.ofNat n)),j)
  let whole := r.scan i Char.isDigit
  if !r.ext && whole > i+1 && r.ch i == '0' then return ← bad "invalid number"
  let mut j := whole
  if r.ch whole == '.' then
    j := r.scan (whole+1) Char.isDigit
    if j == whole+1 && (!r.ext || whole == i) then return ← bad "invalid number"
  if whole == i && (!r.ext || j == i) then return ← bad "invalid number"
  if (r.ch j).toLower == 'e' then
    let k := if ['-','+'].contains (r.ch (j+1)) then j+2 else j+1
    j := r.scan k Char.isDigit
    if j == k then return ← bad "invalid number"
  if idChar (r.ch j) then return ← bad "invalid number"
  return (.num (sign (parseNum (r.sub i j))),j)

def Reader.failAt {α : Type} (r : Reader) (i : Nat) (msg : String) : M α := do
  let s ← get
  let x ← Q.Scope.newError "SyntaxError" msg
  let lines := (r.sub 0 i).splitOn "\n"
  let whereAt := "    at <input>:" ++ toString lines.length ++ ":" ++ toString ((lines.getLast?.getD "").length+1) ++ "\n"
  let name := if r.ext then "parseExtJSON" else "parse"
  put x "stack" (.str (whereAt ++ "    at " ++ name ++ " (native)\n" ++ stackStr (s.frame::s.stack) s.opts.strip))
  throw (.exc x [])

def Reader.read (r : Reader) (depth start : Nat) : M (Val × Nat) := do
  match depth with
  | 0 => rangeErr "Maximum call stack size exceeded"
  | d+1 =>
    let i ← r.skip start
    if i >= r.cs.size then return ← r.failAt i "Unexpected end of JSON input"
    let c := r.ch i
    if r.isQuote i then
      let (s,j) ← r.stringLit i
      return (.str s,j)
    if c == '[' || c == '{' then
      let arr := c == '['
      let close := if arr then ']' else '}'
      let mut j ← r.skip (i+1)
      let mut ps := []
      let mut vs := #[]
      if r.ch j != close then
        for _ in [i:r.cs.size] do
          let mut k := ""
          if !arr then
            if r.isQuote j then
              let (key,next) ← r.stringLit j
              k := key
              j := next
            else if r.ext && idStart (r.ch j) then
              let next := r.scan j idChar
              k := r.sub j next
              j := next
            else return ← r.failAt j "expecting property name"
            j ← r.skip j
            if r.ch j != ':' then return ← r.failAt j "expecting ':'"
            j := j+1
          let (v,next) ← r.read d j
          if arr then vs := vs.push v else ps := putPair ps k v
          j ← r.skip next
          if r.ch j != ',' then break
          j ← r.skip (j+1)
          if r.ext && r.ch j == close then break
      if r.ch j != close then return ← r.failAt j s!"expecting '{close}'"
      let v ← if arr then alloc {kind := "Array", elems := vs} else objectV ps
      return (v,j+1)
    let j := if idStart c then r.scan i idChar else i+1
    let word := r.sub i j
    match word with
    | "true" => return (.bool true,j)
    | "false" => return (.bool false,j)
    | "null" => return (.null,j)
    | _ =>
      if c.isDigit || c == '-' || (r.ext && (c == '+' || c == '.' ||
          word == "Infinity" || word == "NaN")) then return ← r.number i
      r.failAt i ("unexpected token: '" ++ word ++ "'")

def parseText (s : String) (ext : Bool) : M Val := do
  let r : Reader := ⟨s.toList.toArray,ext⟩
  let (v,j) ← r.read 1024 0
  if (← r.skip j) != r.cs.size then return ← r.failAt j "unexpected data at the end"
  return v

private def readKey (holder : Val) (k : String) : M Val := do
  let o ← obj holder
  if Q.Typed.types.contains o.kind then return ← Q.Typed.getProp holder k
  if o.kind == "Array" then
    if let some i := k.toNat? then
      if let some v := o.elems[i]? then
        if let .native "#hole" := v then return .undef
        return v
  field holder k

private def updateKey (holder : Val) (k : String) (v : Val) : M Unit := do
  if (← obj holder).kind == "Array" then
    if let some i := k.toNat? then
      let x := if v.isU then Val.native "#hole" else v
      if i < (← obj holder).elems.size then
        return ← changeObj holder fun o => {o with elems := o.elems.setIfInBounds i x}
      unless v.isU do setField holder k v
      return
  if v.isU then
    changeObj holder fun o => {o with props := o.props.filter (·.1 != k)}
  else put holder k v

private def walk (call : Call) (fn : Val) (depth : Nat) (holder : Val) (k : String) : M Val := do
  match depth with
  | 0 => rangeErr "Maximum call stack size exceeded"
  | d+1 =>
    let v ← readKey holder k
    if v.isRef then
      let o ← obj v
      let ks ← if o.kind == "Array" then pure ((List.range o.elems.size).map toString)
               else keys v
      for p in ks do
        updateKey v p (← walk call fn d v p)
    call fn holder [.str k,v] false

private def unbox (v : Val) : M Val := do
  if v.isRef then
    let o ← obj v
    if ["Number","String","Boolean","BigInt"].contains o.kind then return o.data
  return v

private def gapString (v : Val) : M String := do
  match ← unbox v with
  | .str s => return String.ofList (s.toList.take 10)
  | .num n =>
    let count := if n >= 10 then 10 else if n > 0 then (truncInt n).toNat else 0
    return String.ofList (List.replicate count ' ')
  | _ => return ""

private def whitelist (v : Val) : M (Option (List String)) := do
  if !v.isRef then return none
  let o ← obj v
  if o.kind != "Array" then return none
  let mut ks : List String := []
  for x in o.elems do
    let k ← match ← unbox x with
      | .str s => pure (some s)
      | .num n => pure (some (showNum n))
      | _ => pure none
    if let some s := k then
      if !ks.contains s then ks := s :: ks
  return some ks.reverse

structure Config where
  gap : String
  replacer : Val
  names : Option (List String)

private def prepare (call : Call) (cfg : Config) (holder : Val) (k : String) : M Val := do
  let mut v ← readKey holder k
  if v.isRef then
    let f ← field v "toJSON"
    if let .native "Date.toJSON" := f then
      v ← call (.native "Date.toJSON") v [] false
    else if f.isU && (← obj v).kind == "Date" then
      v ← call (.native "Date.toJSON") v [] false
    else if ← callable f then
      v ← call f v [.str k] false
  unless cfg.replacer.isU do
    v ← call cfg.replacer holder [.str k,v] false
  unbox v

private def encode (call : Call) (cfg : Config) (depth : Nat) (parents : List Nat)
    (indent : String) (holder : Val) (k : String) : M (Option String) := do
  match depth with
  | 0 => rangeErr "Maximum call stack size exceeded"
  | d+1 =>
    let v ← prepare call cfg holder k
    match v with
    | .undef | .native _ | .sym _ => return none
    | .null => return some "null"
    | .bool b => return some (toString b)
    | .str s => return some (quote s)
    | .num n => return some (if n.isFinite then showNum n else "null")
    | .big _ => typeErr "Do not know how to serialize a BigInt"
    | .ref id =>
      if ← callable v then return none
      if parents.contains id then return ← typeErr "circular reference"
      let o ← obj v
      let arr := o.kind == "Array"
      let next := indent ++ cfg.gap
      let pretty := !cfg.gap.isEmpty
      let ks ← if arr then pure ((List.range o.elems.size).map toString)
        else match cfg.names with
          | some ns => pure ns
          | none => do
            if Q.Typed.types.contains o.kind then pure ((List.range (← nat (arg o.extra 1))).map toString)
            else keys v
      let mut parts := []
      for p in ks do
        let s ← encode call cfg d (id :: parents) next v p
        if arr then
          parts := s.getD "null" :: parts
        else if let some x := s then
          parts := (quote p ++ (if pretty then ": " else ":") ++ x) :: parts
      let (l,h) := if arr then ("[","]") else ("{","}")
      if parts.isEmpty then return some (l ++ h)
      let nl := if pretty then "\n" ++ next else ""
      let body := String.intercalate ("," ++ nl) parts.reverse
      return some (l ++ nl ++ body ++ (if pretty then "\n" ++ indent else "") ++ h)

def run (call : Call) (name : String) (args : List Val) : M Val := do
  let v := arg args
  let f := arg args 1
  if name == "stringify" then
    let fn := if ← callable f then f else .undef
    let names ← whitelist f
    let gap ← gapString (arg args 2)
    let root ← objectV [("",v)]
    match ← encode call ⟨gap,fn,names⟩ 1024 [] "" root "" with
    | some s => return .str s
    | none => return .undef
  let s ← match v with
    | .str t => pure t
    | .sym _ => typeErr "cannot convert symbol to string"
    | _ => str v
  let x ← parseText s (name == "parseExtJSON")
  if name == "parse" && (← callable f) then
    return ← walk call f 1024 (← objectV [("",x)]) ""
  return x

end Q.Json
