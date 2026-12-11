import Mill.Types
import Mill.Color
namespace Mill.Json
open Mill.Types

-- Fold a nested value without imposing a limit on the number of levels.
def foldV {α : Type} (scalar : String → String → α) (array : List α → α)
    (object : List (String × α) → α) : V → α
  | .atom k s => scalar k s
  | .arr xs => array (xs.map fun x => foldV scalar array object x)
  | .obj fs => object (fs.map fun kv => (kv.1, foldV scalar array object kv.2))
decreasing_by
  · have := List.sizeOf_lt_of_mem (by assumption)
    simp only [V.arr.sizeOf_spec]
    omega
  · rename_i h
    have hx := List.sizeOf_lt_of_mem h
    cases kv
    simp only [V.obj.sizeOf_spec, Prod.mk.sizeOf_spec] at *
    omega

def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48+n else 87+n)

def quote (s : String) : String := Id.run do
  let mut t := "\""
  for c in s.toList do
    match c with
    | '"'  => t := t ++ "\\\""
    | '\\' => t := t ++ "\\\\"
    | '\n' => t := t ++ "\\n"
    | '\t' => t := t ++ "\\t"
    | '\r' => t := t ++ "\\r"
    | _ =>
      if c.toNat == 8 then t := t ++ "\\b"
      else if c.toNat == 12 then t := t ++ "\\f"
      else if c.toNat < 32 then
        t := ((t ++ "\\u00").push (hexDigit (c.toNat / 16))).push (hexDigit (c.toNat % 16))
      else t := t.push c
  return t.push '"'

-- Keep JSON decimal spelling; also handle non-JSON numeric forms from other formats.
def renderAtom (k s : String) : String :=
  match k with
  | "int" =>
    let t := noSign s
    if s.startsWith "+" || (t.length > 1 && t.startsWith "0") then
      toString (V.atom k s).i
    else s
  | "float" => s
  | "bool" => s
  | "null" | "absent" => "null"
  | "error" => "(error)"
  | _ => quote s

def bracket (left right : String) (stack : Bool) (n : Nat) (items : List String) : String :=
  if stack && !items.isEmpty then
    let gap := "\n" ++ rep (n+2) ' '
    left ++ gap ++ String.intercalate ("," ++ gap) items ++ "\n" ++ rep n ' ' ++ right
  else left ++ String.intercalate ", " items ++ right

def render (v : V) (pretty : Bool := false) (c : Cmd := {}) : String :=
  let doc := foldV (α := Bool × (Nat → String))
    (fun k s => (false, fun _ => Mill.Color.paint c false (renderAtom k s)))
    (fun xs => (true, fun n =>
      bracket "[" "]" (pretty && xs.any Prod.fst) n (xs.map (fun x => x.2 (n+2)))))
    (fun fs => (true, fun n =>
      bracket "{" "}" pretty n (fs.map fun (k,x) => Mill.Color.paint c true (quote k) ++ ": " ++ x.2 (n+2)))) v
  doc.2 0

abbrev Chars := List Char

def ws (cs : Chars) : Chars :=
  cs.dropWhile (fun c => c == ' ' || c == '\n' || c == '\t' || c == '\r')

def invalid (c : Char) (context : String) : String :=
  let s := match c with
    | '\n' => "\\n"
    | '\t' => "\\t"
    | '\r' => "\\r"
    | '\'' => "\\'"
    | '\\' => "\\\\"
    | _ => String.singleton c
  "invalid character '" ++ s ++ "' " ++ context

def hex4 (a b c d : Char) : Except String Nat := do
  let mut v := 0
  for x in [a,b,c,d] do
    let n := x.toLower.toNat
    if x.isDigit then v := v*16 + (n-48)
    else if n >= 97 && n <= 102 then v := v*16 + (n-87)
    else throw (invalid x "in \\u hexadecimal character escape")
  return v

def escaped : Char → Option Char
  | '\\' => some '\\'
  | '"' => some '"'
  | '/' => some '/'
  | 'n' => some '\n'
  | 'r' => some '\r'
  | 't' => some '\t'
  | 'b' => some (Char.ofNat 8)
  | 'f' => some (Char.ofNat 12)
  | _ => none

-- Decode a quoted string after consuming its opening quote. JSON's \u
-- escapes are UTF-16 code units, unlike the scalar values in Lean strings.
def readString (cs : Chars) (s : String := "") : Except String (String × Chars) :=
  match cs with
  | [] => .error "unexpected EOF"
  | '"'::rest => .ok (s,rest)
  | '\\'::'u'::a::b::c::d::rest => do
    let n ← hex4 a b c d
    if n >= 0xd800 && n <= 0xdbff then
      if let '\\'::'u'::e::f::g::h::tail := rest then
        let lo ← hex4 e f g h
        if lo >= 0xdc00 && lo <= 0xdfff then
          let cp := 0x10000 + (n - 0xd800)*1024 + (lo - 0xdc00)
          return ← readString tail (s.push (Char.ofNat cp))
    let cp := if n >= 0xd800 && n <= 0xdfff then 0xfffd else n
    readString rest (s.push (Char.ofNat cp))
  | '\\'::'u'::_ => .error "unexpected EOF"
  | '\\'::c::rest =>
    match escaped c with
    | some x => readString rest (s.push x)
    | none => .error (invalid c "in string escape code")
  | ['\\'] => .error "unexpected EOF"
  | c::rest =>
    if c.toNat < 32 then .error (invalid c "in string literal")
    else readString rest (s.push c)

def literal (word : String) (v : V) (cs : Chars) : Except String (V × Chars) := do
  let mut rest := cs
  for ch in word.toList do
    match rest with
    | [] => throw "unexpected EOF"
    | c::xs =>
      if c != ch then throw (invalid c ("in literal " ++ word ++ " (expecting '" ++ String.singleton ch ++ "')"))
      rest := xs
  return (v,rest)

def takeDigits (cs : Chars) (s : String) : String × Chars :=
  match cs with
  | [] => (s,[])
  | c::rest => if c.isDigit then takeDigits rest (s.push c) else (s,cs)

def digits (cs : Chars) (s context : String) : Except String (String × Chars) :=
  match cs with
  | [] => .error "unexpected EOF"
  | c::_ => if c.isDigit then .ok (takeDigits cs s) else .error (invalid c context)

def readNum (cs : Chars) : Except String (V × Chars) := do
  let (sign,cs) := match cs with
    | '-'::rest => ("-",rest)
    | _ => ("",cs)
  let (s,cs) ← match cs with
    | '0'::rest => pure (sign ++ "0",rest)
    | _ => digits cs sign "in numeric literal"
  let (s,cs,frac) ← match cs with
    | '.'::rest => do
      let (t,xs) ← digits rest (s.push '.') "after decimal point in numeric literal"
      pure (t,xs,true)
    | _ => pure (s,cs,false)
  if let e::xs := cs then
    if e == 'e' || e == 'E' then
      let (t,xs) := match xs with
        | '+'::rest => (s.push e ++ "+",rest)
        | '-'::rest => (s.push e ++ "-",rest)
        | _ => (s.push e,xs)
      let (t,ys) ← digits xs t "in exponent of numeric literal"
      return (.atom "float" t,ys)
  return (.atom (if frac then "float" else "int") s,cs)

def atom (cs : Chars) : Except String (V × Chars) :=
  match cs with
  | [] => .error "unexpected EOF"
  | '"'::rest => (readString rest).map (fun (s,xs) => (str s,xs))
  | 't'::_ => literal "true" (boolV true) cs
  | 'f'::_ => literal "false" (boolV false) cs
  | 'n'::_ => literal "null" nullV cs
  | c::_ =>
    if c.isDigit || c == '-' then readNum cs
    else .error (invalid c "looking for beginning of value")

def readKey (cs : Chars) : Except String (String × Chars) := do
  match cs with
  | [] => throw "unexpected EOF"
  | '"'::rest =>
    let (k,tail) ← readString rest
    match ws tail with
    | ':'::ys => return (k,ws ys)
    | [] => throw "unexpected EOF"
    | c::_ => throw (invalid c "after object key")
  | c::_ => throw (invalid c "looking for beginning of object key string")

inductive Frame where
  | array (rev : List V)
  | object (fs : Fields) (key : String)

-- A decoder step consumes input or delivers one completed value; each
-- delivery corresponds to a previously consumed scalar or opening bracket.
def decode (one : Bool) : Nat → Chars → List Frame → Option V → List V → Except String (List V)
  | 0, _, _, _, _ => .error "unexpected EOF"
  | n+1, cs, stack, none, acc => do
    match cs with
    | [] =>
      if stack.isEmpty && !one then return acc.reverse
      throw "unexpected EOF"
    | '['::xs =>
      match ws xs with
      | ']'::ys => decode one n (ws ys) stack (some (.arr [])) acc
      | ys => decode one n ys (.array [] :: stack) none acc
    | '{'::xs =>
      match ws xs with
      | '}'::ys => decode one n (ws ys) stack (some (.obj [])) acc
      | ys =>
        let (k,rest) ← readKey ys
        decode one n rest (.object [] k :: stack) none acc
    | _ =>
      let (v,rest) ← atom cs
      decode one n (ws rest) stack (some v) acc
  | n+1, cs, [], some v, acc =>
    if one then .ok [v] else decode one n cs [] none (v::acc)
  | n+1, cs, .array vs :: stack, some v, acc =>
    match cs with
    | ']'::xs => decode one n (ws xs) stack (some (.arr (v::vs).reverse)) acc
    | ','::xs => decode one n (ws xs) (.array (v::vs) :: stack) none acc
    | [] => .error "unexpected EOF"
    | c::_ => .error (invalid c "after array element")
  | n+1, cs, .object fs k :: stack, some v, acc => do
    let fs := set fs k v
    match cs with
    | '}'::xs => decode one n (ws xs) stack (some (.obj fs)) acc
    | ','::xs =>
      let (key,rest) ← readKey (ws xs)
      decode one n rest (.object fs key :: stack) none acc
    | [] => throw "unexpected EOF"
    | c::_ => throw (invalid c "after object key:value pair")

def readValues (s : String) (one : Bool) : Except String (List V) :=
  decode one (2*s.length+1) (ws s.toList) [] none []

def parseValue (s : String) : Except String V := do
  let vs ← readValues s true
  match vs with
  | [v] => return v
  | _ => throw "unexpected EOF"

def records (vs : List V) : Except String (List Fields) := do
  let mut acc := []
  for v in vs do
    match v with
    | .obj fs => acc := fs :: acc
    | .arr xs =>
      for x in xs do
        match x with
        | .obj fs => acc := fs :: acc
        | _ => throw ("valid but unmillerable JSON. Expected map (JSON object); got " ++ x.k)
    | _ => throw ("valid but unmillerable JSON. Expected map (JSON object); got " ++ v.k)
  return acc.reverse

def parse (s : String) : Except String (List Fields) :=
  match (readValues s false).bind records with
  | .ok rs => .ok rs
  | .error msg => .error ("mlr: " ++ (if msg == "unexpected EOF" then "JSON parser: unexpected premature EOF" else msg.replace " looking for beginning of object key string" "") ++ "\n")

-- Paths in arrays have one-based components. Preserve the position of the
-- first occurrence of a key and overwrite its value on a later collision.
def flatField (sep name : String) (v : V) : Fields :=
  foldV (α := String → Fields)
    (fun k s p => [(p,.atom k s)])
    (fun xs p =>
      if xs.isEmpty then [(p,str "[]")]
      else xs.zipIdx.flatMap (fun (f,i) => f (p ++ sep ++ toString (i+1))))
    (fun fs p =>
      if fs.isEmpty then [(p,str "{}")]
      else fs.flatMap (fun (k,f) => f (p ++ sep ++ k))) v name

def flattenWhere (fs : Fields) (sep : String) (use : String → Bool) : Fields :=
  if fs.all (fun (k,v) => !use k || (v.k != "array" && v.k != "map")) then fs
  else
    let flat := fs.flatMap fun (k,v) => if use k then flatField sep k v else [(k,v)]
    flat.foldl (fun out (k,v) => set out k v) []

def flatten (fs : Fields) (sep : String) : Fields :=
  flattenWhere fs sep (fun _ => true)

def restoreEmpty : V → V
  | .atom "string" "[]" => .arr []
  | .atom "string" "{}" => .obj []
  | v => v

def putPath (fs : Fields) (k : String) (rest : List String) (v : V) : Fields :=
  match rest with
  | [] => set fs k v
  | next::tail =>
    let inner := match get fs k with
      | .obj xs => xs
      | _ => []
    set fs k (.obj (putPath inner next tail v))

-- Only contiguous 1..n keys in order denote an array. Delay this decision
-- until all paths in the record have been merged.
def arrayify (v : V) : V :=
  foldV V.atom V.arr (fun fs =>
    if !fs.isEmpty && fs.zipIdx.all (fun (kv,i) => kv.1 == toString (i+1)) then
      V.arr (fs.map Prod.snd)
    else V.obj fs) v

def unflattenWhere (fs : Fields) (sep : String) (use : String → Bool) : Fields := Id.run do
  let mut out : Fields := []
  let mut roots : List String := []
  for (k,v) in fs do
    let path := if sep == "" then k.toList.map String.singleton else k.splitOn sep
    let head := path.headD k
    if !use head then
      out := set out k v
    else if path.tail.isEmpty then
      out := set out k (restoreEmpty v)
    else
      out := putPath out head path.tail (restoreEmpty v)
      if !roots.contains head then roots := head :: roots
  return out.map fun (k,v) => (k,if roots.contains k then arrayify v else v)

def unflatten (fs : Fields) (sep : String) : Fields :=
  unflattenWhere fs sep (fun _ => true)

def parseCell (keep : Bool) (v : V) : V :=
  if v.k != "string" && v.k != "empty" then v
  else
    match parseValue v.s with
    | .ok parsed => parsed
    | .error _ => if keep then v else .atom "error" "(error)"

def run (c : Cmd) (rs : Rows) : Result :=
  let sep := c.opt "-s" (c.opt "--flatsep" ".")
  let names := c.list "-f"
  let use := fun k => !c.has "-f" || names.contains k
  let pretty := c.opts.foldl (fun p (flag,_) =>
    if flag == "--jvstack" then true else if flag == "--no-jvstack" then false else p) false
  let mapCells := fun (f : V → V) (fs : Fields) =>
    fs.map fun (k,v) => (k,if use k then f v else v)
  let transform : Fields → Fields := match c.name with
    | "flatten" => fun fs => flattenWhere fs sep use
    | "unflatten" => fun fs => unflattenWhere fs sep use
    | "json-parse" => mapCells (parseCell (c.has "-k"))
    | "json-stringify" => mapCells (fun v => str (render v pretty))
    | _ => id
  ok (rs.map (fun r => {r with fs := transform r.fs}))

end Mill.Json

