import JsV.Types
namespace JsV.Parse
open JsV.Types

-- Column counts bytes since the last LF. At EOF we report the position
-- already reached; for a bad lookahead we report its position instead.
private structure Pos where
  line : Nat := 1
  col : Nat := 0

private def Pos.step (p : Pos) (b : UInt8) : Pos :=
  if b == 10 then ⟨p.line + 1, 0⟩ else ⟨p.line, p.col + 1⟩

private def Pos.err (p : Pos) (msg : String) : String :=
  msg ++ " at line " ++ toString p.line ++ " column " ++ toString p.col

private structure Cur where
  pos : Pos
  bytes : List UInt8

private def Cur.code (p : Cur) : Nat :=
  match p.bytes with
  | b :: _ => b.toNat
  | [] => 256

private def Cur.next (p : Cur) : Cur :=
  match p.bytes with
  | [] => p
  | b :: bs => ⟨p.pos.step b, bs⟩

private def Cur.bad (p : Cur) (msg : String) : String := p.next.pos.err msg

private def skipAux (q : Pos) : List UInt8 → Cur
  | [] => ⟨q, []⟩
  | b :: bs =>
    if b == 32 || b == 10 || b == 13 || b == 9 then skipAux (q.step b) bs
    else ⟨q, b :: bs⟩

private def spaces (p : Cur) := skipAux p.pos p.bytes
private abbrev ReadResult (α : Type) := Except String (α × Cur)

private def eofVal := "EOF while parsing a value"
private def eofStr := "EOF while parsing a string"
private def eofArr := "EOF while parsing a list"
private def eofObj := "EOF while parsing an object"

private def literal : List UInt8 → Cur → Except String Cur
  | [], p => .ok p
  | b :: bs, p =>
    if p.code == 256 then .error (p.pos.err eofVal)
    else if p.code == b.toNat then literal bs p.next
    else .error (p.bad "expected ident")

private inductive StrMode where
  | plain | esc
  | hex (high : Option Nat)
  | slash (high : Nat)
  | letterU (high : Nat)

private def nibble (b : UInt8) : Option Nat :=
  let n := b.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 65 ≤ n && n ≤ 70 then some (n - 55)
  else if 97 ≤ n && n ≤ 102 then some (n - 87)
  else none

private def hex4 (a b c d : UInt8) : Option Nat := do
  let i ← nibble a
  let j ← nibble b
  let k ← nibble c
  let l ← nibble d
  return ((i * 16 + j) * 16 + k) * 16 + l

private def emitScalar (n : Nat) (rev : List UInt8) : List UInt8 :=
  (String.singleton (Char.ofNat n)).toUTF8.data.foldl (fun acc b => b :: acc) rev

private def stringBytes (mode : StrMode) (rev : List UInt8) (p : Pos) :
    List UInt8 → ReadResult String
  | [] => .error (p.err eofStr)
  | b :: bs =>
    let q := p.step b
    match mode with
    | .plain =>
      if b == 34 then
        match String.fromUTF8? ⟨rev.reverse.toArray⟩ with
        | some s => .ok (s, ⟨q, bs⟩)
        | none => .error (q.err "invalid unicode code point")
      else if b == 92 then stringBytes .esc rev q bs
      else if b < 32 then .error (q.err "control character (\\u0000-\\u001F) found while parsing a string")
      else stringBytes .plain (b :: rev) q bs
    | .esc =>
      match b.toNat with
      | 34 | 92 | 47 => stringBytes .plain (b :: rev) q bs
      | 98 => stringBytes .plain (8 :: rev) q bs
      | 102 => stringBytes .plain (12 :: rev) q bs
      | 110 => stringBytes .plain (10 :: rev) q bs
      | 114 => stringBytes .plain (13 :: rev) q bs
      | 116 => stringBytes .plain (9 :: rev) q bs
      | 117 => stringBytes (.hex none) rev q bs
      | _ => .error (q.err "invalid escape")
    | .slash h =>
      if b == 92 then stringBytes (.letterU h) rev q bs
      else .error (q.err "unexpected end of hex escape")
    | .letterU h =>
      if b == 117 then stringBytes (.hex (some h)) rev q bs
      else .error (q.err "unexpected end of hex escape")
    | .hex h =>
      match bs with
      | b1 :: b2 :: b3 :: rest =>
        let t := ((q.step b1).step b2).step b3
        match hex4 b b1 b2 b3 with
        | none => .error (t.err "invalid escape")
        | some n =>
          match h with
          | none =>
            if n ≥ 0xD800 && n ≤ 0xDBFF then stringBytes (.slash n) rev t rest
            else if n ≥ 0xDC00 && n ≤ 0xDFFF then .error (t.err "lone leading surrogate in hex escape")
            else stringBytes .plain (emitScalar n rev) t rest
          | some lead =>
            if n ≥ 0xDC00 && n ≤ 0xDFFF then
              let scalar := 0x10000 + (lead - 0xD800) * 1024 + (n - 0xDC00)
              stringBytes .plain (emitScalar scalar rev) t rest
            else .error (t.err "lone leading surrogate in hex escape")
      | _ => .error ((bs.foldl Pos.step q).err eofStr)

private def quoted (p : Cur) : ReadResult String :=
  let q := p.next
  stringBytes .plain [] q.pos q.bytes

private def digit (n : Nat) : Bool := 48 ≤ n && n ≤ 57

private def requireDigit (p : Cur) : Except String Unit :=
  if digit p.code then .ok ()
  else if p.code == 256 then .error (p.pos.err eofVal)
  else .error (p.bad "invalid number")

private def digits (p : Cur) : String × Cur :=
  let (ds,rest) := p.bytes.span (fun x => digit x.toNat)
  (String.ofList (ds.map fun b => Char.ofNat b.toNat), ⟨ds.foldl Pos.step p.pos,rest⟩)

-- The arbitrary-precision representation stores the decimal lexeme, canonicalizing only
-- signed integer zero and the exponent marker/sign.
private def number (input : Cur) : Except String (J × Cur) := do
  let neg := input.code == 45
  let p := if neg then input.next else input
  requireDigit p
  if p.code == 48 && digit p.next.code then throw (p.next.bad "invalid number")
  let (w,p) := digits p
  let (f,p) ←
    if p.code == 46 then do
      requireDigit p.next
      let (frac,p) := digits p.next
      pure ("." ++ frac,p)
    else pure ("",p)
  let (e,p) ←
    if p.code == 101 || p.code == 69 then do
      let q := p.next
      let signed := q.code == 45 || q.code == 43
      let q' := if signed then q.next else q
      requireDigit q'
      let (ds,rest) := digits q'
      pure ("e" ++ (if q.code == 45 then "-" else "+") ++ ds, rest)
    else pure ("",p)
  let sign := if neg && !(w == "0" && f.isEmpty && e.isEmpty) then "-" else ""
  return (.num (sign ++ w ++ f ++ e),p)

-- We collect fields in reverse arrival order. The stable key sort then
-- puts the last value first in each run of equal (decoded) keys.
private def objectOfRev (rev : List (String × J)) : J :=
  let (_, out) := (sortPairs rev).foldl (fun (st : Option String × List (String × J)) kv =>
    if st.1 == some kv.1 then st else (some kv.1, kv :: st.2)) (none, [])
  .obj out.reverse

-- Width is bounded by the input byte length: another successful iteration
-- requires at least one more value. Nesting has a separate, serde-style limit.
private def arrayEntries (value : Cur → ReadResult J) :
    Nat → List J → Cur → Except String (J × Cur)
  | 0, _, p => .error (p.pos.err eofArr)
  | n+1, acc, p => do
    let (v, rest) ← value p
    let acc := v :: acc
    let q := spaces rest
    match q.code with
    | 93 => return (.arr acc.reverse, q.next)
    | 44 =>
      let t := spaces q.next
      if t.code == 93 then throw (t.bad "trailing comma")
      else arrayEntries value n acc t
    | 256 => throw (q.pos.err eofArr)
    | _ => throw (q.bad "expected `,` or `]`")

private def array (value : Cur → ReadResult J) (fuel : Nat) (p : Cur) : Except String (J × Cur) :=
  let q := spaces p
  match q.code with
  | 93 => .ok (.arr [], q.next)
  | 256 => .error (q.pos.err eofArr)
  | _ => arrayEntries value fuel [] q

private def fields (value : Cur → ReadResult J) :
    Nat → List (String × J) → Cur → Except String (J × Cur)
  | 0, _, p => .error (p.pos.err eofObj)
  | n+1, acc, p => do
    if p.code != 34 then throw (p.bad "key must be a string")
    let (k, pk) ← quoted p
    let colon := spaces pk
    if colon.code == 256 then throw (colon.pos.err eofObj)
    if colon.code != 58 then throw (colon.bad "expected `:`")
    let (v, pv) ← value colon.next
    let acc := (k, v) :: acc
    let q := spaces pv
    match q.code with
    | 125 => return (objectOfRev acc, q.next)
    | 44 =>
      let t := spaces q.next
      if t.code == 125 then throw (t.bad "trailing comma")
      else if t.code == 256 then throw (t.pos.err eofVal)
      else fields value n acc t
    | 256 => throw (q.pos.err eofObj)
    | _ => throw (q.bad "expected `,` or `}`")

private def object (value : Cur → ReadResult J) (fuel : Nat) (p : Cur) : Except String (J × Cur) :=
  let q := spaces p
  match q.code with
  | 125 => .ok (.obj [], q.next)
  | 256 => .error (q.pos.err eofObj)
  | _ => fields value fuel [] q

private def valueAt (width room : Nat) (input : Cur) : Except String (J × Cur) :=
  let p := spaces input
  match p.code with
  | 256 => .error (p.pos.err eofVal)
  | 110 => do return (.nul, ← literal [110,117,108,108] p)
  | 116 => do return (.bool true, ← literal [116,114,117,101] p)
  | 102 => do return (.bool false, ← literal [102,97,108,115,101] p)
  | 34 => do let (s, q) ← quoted p; return (.str s, q)
  | 91 | 123 =>
    match room with
    | 0 => .error (p.bad "recursion limit exceeded")
    | d+1 =>
      if p.code == 91 then array (valueAt width d) width p.next
      else object (valueAt width d) width p.next
  | c => if digit c || c == 45 then number p else .error (p.bad "expected value")
termination_by structural room

def parse (s : String) : Except String J := do
  let buf := s.toUTF8
  let (v, rest) ← valueAt (buf.size + 1) 127 ⟨{}, buf.data.toList⟩
  let q := spaces rest
  if q.code != 256 then throw (q.bad "trailing characters")
  return v

def parseBytes (bs : List UInt8) : Except String J := do
  let (v, rest) ← valueAt (bs.length + 1) 127 ⟨{}, bs⟩
  let q := spaces rest
  if q.code != 256 then throw (q.bad "trailing characters")
  return v

end JsV.Parse
