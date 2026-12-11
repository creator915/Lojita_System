import Std.Data.HashMap.Basic
import Melody.Unicode
namespace Melody.Matcher

private abbrev Source := Array Char

private def atN (s : Source) (i : Nat) : Nat := ((s[i]?).map Char.toNat).getD 0x110000
private def atC (s : Source) (i : Nat) (c : Char) : Bool := s[i]? == some c
private def decDigit (n : Nat) : Bool := 48 <= n && n <= 57
private def letter (n : Nat) : Bool := (65 <= n && n <= 90) || (97 <= n && n <= 122)
private def wordChar (n : Nat) : Bool := decDigit n || letter n || n == 95
private def hexVal (n : Nat) : Option Nat :=
  if decDigit n then some (n-48)
  else if 65 <= n && n <= 70 then some (n-55)
  else if 97 <= n && n <= 102 then some (n-87)
  else none

private def lineTerm (n : Nat) : Bool :=
  n == 10 || n == 13 || n == 0x2028 || n == 0x2029

private def white (n : Nat) : Bool :=
  (9 <= n && n <= 13) || n == 32 || n == 0xa0 || n == 0x1680 ||
  (0x2000 <= n && n <= 0x200a) || n == 0x2028 || n == 0x2029 || n == 0x202f ||
  n == 0x205f || n == 0x3000 || n == 0xfeff

private inductive Kind where
  | digit | space | word

private def Kind.accept : Kind → Nat → Bool
  | .digit => decDigit
  | .space => white
  | .word => wordChar

private inductive Item where
  | ch (n : Nat)
  | range (lo hi : Nat)
  | kind (k : Kind) (neg : Bool)

private def Item.accept (v : Nat) : Item → Bool
  | .ch n => v == n
  | .range lo hi => lo <= v && v <= hi
  | .kind k neg => k.accept v != neg

private inductive Sym where
  | item (a : Item)
  | cls (neg : Bool) (items : List Item)
  | dot

private def Sym.accept (a : Sym) (v : Nat) : Bool :=
  match a with
  | .item x => x.accept v
  | .cls neg xs => xs.any (Item.accept v) != neg
  | .dot => !lineTerm v

private inductive Assertion where
  | bos | eos | wb (neg : Bool)

private inductive Rx where
  | eps
  | sym (a : Sym)
  | assertPos (a : Assertion)
  | refNum (n : Nat)
  | refName (s : String)
  | seq (x y : Rx)
  | alt (x y : Rx)
  | cap (n : Nat) (x : Rx)
  | look (behind neg : Bool) (x : Rx)
  | rep (minN : Nat) (maxN : Option Nat) (lazyQ : Bool) (first past : Nat) (x : Rx)

private def invalidAtom := "invalid atom character"
private def invalidQuant := "invalid quantifier"
private def invalidName := "invalid token at named capture group identifier"
private def unbalancedParen := "unbalanced parenthesis"
private def unbalancedBracket := "unbalanced bracket"
private def reversedRange := "range values reversed, start char code is greater than end char code."

private def hexN (s : Source) (i len : Nat) : Option Nat := do
  if i+len > s.size then none else
    let mut v := 0
    for j in [i:i+len] do
      let d ← hexVal (atN s j)
      v := v*16+d
    return v

private def decimal (s : Source) (i : Nat) : Nat × Nat := Id.run do
  let mut v := 0
  let mut j := i
  for _ in [i:s.size] do
    let d := atN s j
    if !decDigit d then break
    v := v*10+d-48
    j := j+1
  return (v,j)

private def braceBounds (s : Source) (i : Nat) : Option (Nat × Option Nat × Nat) := do
  if !decDigit (atN s (i+1)) then none else
    let (lo, j) := decimal s (i+1)
    if atC s j '}' then some (lo, some lo, j+1)
    else if atC s j ',' then
      if atC s (j+1) '}' then some (lo, none, j+2)
      else if decDigit (atN s (j+1)) then
        let (hi, k) := decimal s (j+1)
        if atC s k '}' then some (lo, some hi, k+1) else none
      else none
    else none

-- Opening parentheses are numbered by their source position, including ones
-- in assertions and alternatives that may never execute. Count first so that
-- forward references are distinguished from legacy octal escapes.
private structure Layout where
  count : Nat := 0
  named : Bool := false

private def layout (s : Source) : Layout := Id.run do
  let mut esc := false
  let mut inSet := false
  let mut l : Layout := {}
  for i in [:s.size] do
    if esc then esc := false
    else if atC s i '\\' then esc := true
    else if inSet then
      if atC s i ']' then inSet := false
    else if atC s i '[' then inSet := true
    else if atC s i '(' then
      if !atC s (i+1) '?' then l := { l with count := l.count+1 }
      else if atC s (i+2) '<' && !atC s (i+3) '=' && !atC s (i+3) '!' then
        l := { count := l.count+1, named := true }
  return l

private def kindEscape : Char → Option Item
  | 'w' => some (.kind .word false)
  | 'W' => some (.kind .word true)
  | 'd' => some (.kind .digit false)
  | 'D' => some (.kind .digit true)
  | 's' => some (.kind .space false)
  | 'S' => some (.kind .space true)
  | _ => none

private def controlEscape : Char → Option Nat
  | 'f' => some 12
  | 'n' => some 10
  | 'r' => some 13
  | 't' => some 9
  | 'v' => some 11
  | _ => none

private def pairSurrogate (s : Source) (hi next : Nat) : Nat × Nat := Id.run do
  if 0xd800 <= hi && hi <= 0xdbff && atC s next '\\' && atC s (next+1) 'u' then
    if let some lo := hexN s (next+2) 4 then
      if 0xdc00 <= lo && lo <= 0xdfff then
        return (0x10000 + (hi-0xd800)*0x400 + (lo-0xdc00), next+6)
  return (hi,next)

-- i points to the character following the backslash. Decimal backreferences
-- and zero-width escapes are handled by the enclosing atom parser.
private def escapeItem (s : Source) (i : Nat) (inSet : Bool) : Except String (Item × Nat) := do
  let some c := s[i]? | throw "incomplete escape"
  if let some k := kindEscape c then return (k,i+1)
  if let some n := controlEscape c then return (.ch n,i+1)
  if c == 'b' && inSet then return (.ch 8,i+1)
  if c == 'c' then
    let n := atN s (i+1)
    if letter n || (inSet && (decDigit n || n == 95)) then return (.ch (n%32),i+2)
    if !inSet then return (.ch 92,i)
  if c == 'x' then
    if let some v := hexN s (i+1) 2 then return (.ch v,i+3)
  if c == 'u' then
    if let some v := hexN s (i+1) 4 then
      let (n,j) := pairSurrogate s v (i+5)
      return (.ch n,j)
  let n := c.toNat
  if 48 <= n && n <= 55 then
    let mut v := n-48
    let mut j := i+1
    let limit := if n <= 51 then 2 else 1
    for _ in [:limit] do
      let d := atN s j
      if d < 48 || d > 55 then break
      v := v*8+d-48
      j := j+1
    return (.ch v, j)
  return (.ch n,i+1)

private def classItem (s : Source) (i : Nat) : Except String (Item × Nat) :=
  if atC s i '\\' then escapeItem s (i+1) true
  else .ok (.ch (atN s i),i+1)

private def parseSet (s : Source) (i : Nat) : Except String (Sym × Nat) := do
  let neg := atC s (i+1) '^'
  let mut j := if neg then i+2 else i+1
  let mut xs : List Item := []
  for _ in [i:s.size] do
    if atC s j ']' then return (.cls neg xs,j+1)
    if j >= s.size then break
    let (x,k) ← classItem s j
    if atC s k '-' && k+1 < s.size && !atC s (k+1) ']' then
      let (y,m) ← classItem s (k+1)
      match x,y with
      | .ch lo, .ch hi =>
        if lo > hi then throw reversedRange
        xs := .range lo hi :: xs
      | _, _ => xs := x :: .ch 45 :: y :: xs
      j := m
    else
      xs := x :: xs
      j := k
  throw unbalancedBracket

-- Bounded hexadecimal read used in escaped identifiers.
private def braceScalar (s : Source) (i : Nat) : Option (Nat × Nat) := Id.run do
  let mut j := i
  let mut n := 0
  for _ in [i:s.size] do
    if atC s j '}' && j > i then return some (n,j+1)
    let some v := hexVal (atN s j) | return none
    n := n*16+v
    if n > 0x10ffff then return none
    j := j+1
  return none

private def idFirst := Melody.Unicode.idStart
private def idRest := Melody.Unicode.idContinue

private def identifier (s : Source) (i : Nat) : Except String (String × Nat) := do
  let mut j := i
  let mut rev : List Char := []
  for _ in [i:s.size] do
    if j >= s.size then break
    if atC s j '>' && j != i then return (String.ofList rev.reverse,j+1)
    let mut n := atN s j
    let mut next := j+1
    if atC s j '\\' && atC s (j+1) 'u' then
      if atC s (j+2) '{' then
        let some (v,k) := braceScalar s (j+3) | throw invalidName
        n := v
        next := k
      else
        let some v := hexN s (j+2) 4 | throw invalidName
        let (v,k) := pairSurrogate s v (j+6)
        n := v
        next := k
    if !(if j == i then idFirst n else idRest n) then throw invalidName
    rev := Char.ofNat n :: rev
    j := next
  throw invalidName

private def escaped (s : Source) (l : Layout) (i : Nat) : Except String (Rx × Nat × Bool) := do
  if atC s i 'b' || atC s i 'B' then return (.assertPos (.wb (atC s i 'B')),i+1,true)
  if decDigit (atN s i) && !atC s i '0' then
    let (n,j) := decimal s i
    if n <= l.count then return (.refNum n,j,true)
  if atC s i 'k' && l.named then
    if !atC s (i+1) '<' then throw invalidName
    let (key,j) ← identifier s (i+2)
    return (.refName key,j,true)
  let (a,j) ← escapeItem s i false
  return (.sym (.item a),j,true)

private def singleAtom (s : Source) (l : Layout) (i : Nat) : Except String (Rx × Nat × Bool) := do
  if atC s i '*' || atC s i '+' || atC s i '?' then throw invalidAtom
  if atC s i '{' && (braceBounds s i).isSome then throw "invalid braced quantifier"
  if atC s i '^' then return (.assertPos .bos,i+1,false)
  if atC s i '$' then return (.assertPos .eos,i+1,false)
  if atC s i '.' then return (.sym .dot,i+1,true)
  if atC s i '[' then
    let (a,j) ← parseSet s i
    return (.sym a,j,true)
  if atC s i '\\' then return ← escaped s l (i+1)
  return (.sym (.item (.ch (atN s i))),i+1,true)

private def quantify (s : Source) (i first past : Nat) (x : Rx) (canQ : Bool) :
    Except String (Rx × Nat) := do
  let q : Option (Nat × Option Nat × Nat) :=
    if atC s i '*' then some (0,none,i+1)
    else if atC s i '+' then some (1,none,i+1)
    else if atC s i '?' then some (0,some 1,i+1)
    else if atC s i '{' then braceBounds s i
    else none
  let some (lo, hi, j) := q | return (x,i)
  if !canQ then throw "quantifier not allowed here"
  if let some n := hi then
    if n < lo then throw invalidQuant
  let lazyQ := atC s j '?'
  return (.rep lo hi lazyQ first past x,if lazyQ then j+1 else j)

private inductive Group where
  | plain | capture (n : Nat) | look (behind neg : Bool)

private def groupHeader (s : Source) (i slot : Nat) :
    Except String (Group × Option String × Nat) := do
  if !atC s (i+1) '?' then return (.capture slot,none,i+1)
  if atC s (i+2) ':' then return (.plain,none,i+3)
  if atC s (i+2) '=' || atC s (i+2) '!' then
    return (.look false (atC s (i+2) '!'),none,i+3)
  if atC s (i+2) '<' then
    if atC s (i+3) '=' || atC s (i+3) '!' then
      return (.look true (atC s (i+3) '!'),none,i+4)
    let (name,j) ← identifier s (i+3)
    return (.capture slot,some name,j)
  throw invalidName

-- Blocks of equal height are joined in pairs: one long branch does not
-- become a deeply left-nested syntax tree.
private abbrev Blocks := List (Nat × Rx)

private def pushBlock (f : Rx → Rx → Rx) (height : Nat) (x : Rx) : Blocks → Blocks
  | [] => [(height,x)]
  | (h,y) :: ys =>
    if h == height then pushBlock f (height+1) (f y x) ys
    else (height,x) :: (h,y) :: ys

private def joinBlocks (f : Rx → Rx → Rx) : Blocks → Rx
  | [] => .eps
  | (_,x) :: ys => ys.foldl (fun r p => f p.2 r) x

private structure Branches where
  seqs : Blocks := []
  alts : Blocks := []

private def Branches.push (b : Branches) (x : Rx) : Branches :=
  { b with seqs := pushBlock .seq 0 x b.seqs }

private def Branches.bar (b : Branches) : Branches :=
  { alts := pushBlock .alt 0 (joinBlocks .seq b.seqs) b.alts }

private def Branches.finish (b : Branches) : Rx := joinBlocks .alt b.bar.alts

private structure Frame where
  outer : Branches
  grp : Group
  first : Nat

private abbrev Names := Std.HashMap String Nat

private structure Pattern where
  expr : Rx
  names : Names
  count : Nat

private def parse (s : Source) : Except String Pattern := do
  let l := layout s
  let mut b : Branches := {}
  let mut stack : List Frame := []
  let mut names : Names := {}
  let mut refs : List String := []
  let mut past := 1
  let mut i := 0
  for _ in [:s.size] do
    if i >= s.size then break
    if atC s i '|' then
      b := b.bar
      i := i+1
    else if atC s i '(' then
      let (g,key,j) ← groupHeader s i past
      if let some name := key then
        if names.contains name then throw "duplicate capture group name"
        names := names.insert name past
      stack := ⟨b,g,past⟩ :: stack
      if let .capture _ := g then past := past+1
      b := {}
      i := j
    else if atC s i ')' then
      let f :: rest := stack | throw unbalancedParen
      let x := b.finish
      let (y,canQ) := match f.grp with
        | .plain => (x,true)
        | .capture n => (.cap n x,true)
        | .look behind neg => (.look behind neg x,!behind)
      let (z,j) ← quantify s (i+1) f.first past y canQ
      b := f.outer.push z
      stack := rest
      i := j
    else
      let (x,j,canQ) ← singleAtom s l i
      if let .refName key := x then refs := key :: refs
      let (y,k) ← quantify s j past past x canQ
      b := b.push y
      i := k
  if !stack.isEmpty then throw unbalancedParen
  for key in refs do
    if !names.contains key then throw "invalid named capture referenced"
  return ⟨b.finish,names,past-1⟩

-- Positions and captures are code-point indices. The absent span is distinct
-- from a captured empty span; both read as an empty backreference.
private structure St where
  pos : Nat
  caps : Array (Option (Nat × Nat))

private abbrev Cont := St → Option St
private abbrev Code := St → Cont → Option St

private structure Plan where
  run : Code
  minLen : Nat := 0
  one : Option Sym := none
  det : Bool := true
  zeroOnly : Bool := false

private def room (s : Source) (back : Bool) (pos : Nat) : Nat :=
  if back then pos else s.size-pos

private def move (back : Bool) (pos len : Nat) : Nat :=
  if back then pos-len else pos+len

private def reads (s : Source) (a : Sym) (back : Bool) (pos : Nat) : Bool :=
  if back then pos != 0 && a.accept (atN s (pos-1))
  else pos < s.size && a.accept (atN s pos)

private def asserts (s : Source) (pos : Nat) : Assertion → Bool
  | .bos => pos == 0
  | .eos => pos == s.size
  | .wb neg =>
    let left := pos != 0 && wordChar (atN s (pos-1))
    let right := wordChar (atN s pos)
    (left != right) != neg

private def equalSlices (s : Source) (a b len : Nat) : Bool := Id.run do
  if a == b then return true
  for i in [:len] do
    if atN s (a+i) != atN s (b+i) then return false
  return true

private def useRef (s : Source) (back : Bool) (n : Nat) : Code := fun st k =>
  match st.caps[n]? with
  | some (some (lo,hi)) =>
    let len := hi-lo
    let p := if back then st.pos-len else st.pos
    if room s back st.pos >= len && equalSlices s lo p len then
      k { st with pos := move back st.pos len }
    else none
  | _ => k st

private def clearSlots (st : St) (first past : Nat) : St := Id.run do
  if past <= first then return st
  let mut caps := st.caps
  for i in [first:past] do caps := caps.setIfInBounds i none
  return { st with caps }

-- A run of single-code-point atoms can enumerate its end positions without
-- storing all intermediate states. Lazy runs do not read past an accepted end.
private def symRep (s : Source) (back : Bool) (a : Sym) (lo : Nat) (hi : Option Nat)
    (lazyQ : Bool) : Code := fun st k => Id.run do
  let avail := room s back st.pos
  let limit := min avail (hi.getD avail)
  if limit < lo then return none
  let mut pos := st.pos
  for _ in [:lo] do
    if !reads s a back pos then return none
    pos := move back pos 1
  if lazyQ then
    if let some r := k { st with pos } then return some r
    for _ in [lo:limit] do
      if !reads s a back pos then break
      pos := move back pos 1
      if let some r := k { st with pos } then return some r
  else
    let mut count := lo
    for _ in [lo:limit] do
      if !reads s a back pos then break
      pos := move back pos 1
      count := count+1
    for _ in [lo:count+1] do
      if let some r := k { st with pos } then return some r
      pos := move (!back) pos 1
  return none

-- If the body has at most one observable result at each position, we can
-- iterate it with a loop. A stationary mandatory step can be replayed: its
-- only capture writes are those that the next iteration clears.
private def detRep (s : Source) (back : Bool) (p : Plan) (lo : Nat) (extra : Option Nat)
    (lazyQ : Bool) (first past : Nat) : Code := fun st k => Id.run do
  if room s back st.pos < lo*p.minLen then return none
  let mut cur := st
  for _ in [:lo] do
    let some next := p.run (clearSlots cur first past) some | return none
    let same := cur.pos == next.pos
    cur := next
    if same then break
  let avail := room s back cur.pos
  let limit := min avail (extra.getD avail)
  let mut saved : List St := []
  for _ in [:limit] do
    if lazyQ then
      if let some r := k cur then return some r
    let some next := p.run (clearSlots cur first past) some
      | if lazyQ then return none else break
    if next.pos == cur.pos then
      if lazyQ then return none else break
    if !lazyQ then saved := cur :: saved
    cur := next
  if let some r := k cur then return some r
  for prev in saved do
    if let some r := k prev then return some r
  return none

-- Optional iterations must consume input. Thus 'rem' here is bounded by the
-- remaining input, even for unbounded quantifiers on nullable expressions.
private def more (g : Code) (lazyQ : Bool) (first past : Nat) (k : Cont) : Nat → Cont
  | 0 => k
  | rem+1 => fun st =>
    let next := fun _ : Unit => g (clearSlots st first past) fun en =>
      if en.pos == st.pos then none else more g lazyQ first past k rem en
    if lazyQ then (k st).orElse next
    else (next ()).orElse fun _ => k st

private def required (g : Code) (first past : Nat) (k : Cont) : Nat → Cont
  | 0 => k
  | n+1 => fun st => g (clearSlots st first past) (required g first past k n)

private def repPlan (s : Source) (back : Bool) (p : Plan) (lo : Nat) (hi : Option Nat)
    (lazyQ : Bool) (first past : Nat) : Plan :=
  let extra := hi.map (fun n => n-lo)
  let run : Code :=
    if p.zeroOnly then
      if lo == 0 then fun st k => k st
      else fun st k => p.run (clearSlots st first past) k
    else if let some a := p.one then symRep s back a lo hi lazyQ
    else if p.det then detRep s back p lo extra lazyQ first past
    else fun st k =>
      let avail := room s back st.pos
      if avail < lo*p.minLen then none
      else
        let rest := fun en =>
          let r := room s back en.pos
          more p.run lazyQ first past k (min r (extra.getD r)) en
        -- Beyond avail+1 mandatory steps the first successful result is
        -- stable. Any consuming branch has strictly less room. Every empty
        -- branch calls the same next mandatory matcher after the capture
        -- reset. Once the consuming branches stabilize, applying this
        -- ordered choice twice gives the same first success as applying once.
        required p.run first past rest (min lo (avail+1)) st
  { run, minLen := lo*p.minLen, det := (p.det && hi == some lo) || hi == some 0,
    zeroOnly := p.zeroOnly || hi == some 0 }

private def thenPlan (s : Source) (back : Bool) (a b : Plan) : Plan :=
  let n := a.minLen + b.minLen
  { run := fun st k =>
      if room s back st.pos < n then none
      else a.run st fun u => b.run u k
    minLen := n
    det := a.det && b.det
    zeroOnly := a.zeroOnly && b.zeroOnly }

private def compile (s : Source) (names : Names) (back : Bool) (x : Rx) : Plan :=
  match x with
  | .eps => { run := fun st k => k st, zeroOnly := true }
  | .sym a =>
    { run := fun st k => if reads s a back st.pos then k { st with pos := move back st.pos 1 } else none
      minLen := 1, one := some a }
  | .assertPos a =>
    { run := fun st k => if asserts s st.pos a then k st else none, zeroOnly := true }
  | .refNum n => { run := useRef s back n }
  | .refName name => { run := useRef s back ((names.get? name).getD 0) }
  | .seq a b =>
    let p := compile s names back a
    let q := compile s names back b
    if back then thenPlan s back q p else thenPlan s back p q
  | .alt a b =>
    let p := compile s names back a
    let q := compile s names back b
    { run := fun st k => (p.run st k).orElse fun _ => q.run st k
      minLen := min p.minLen q.minLen, det := false, zeroOnly := p.zeroOnly && q.zeroOnly }
  | .cap n body =>
    let p := compile s names back body
    { run := fun st k => p.run st fun en =>
        let cap := if back then (en.pos,st.pos) else (st.pos,en.pos)
        k { en with caps := en.caps.setIfInBounds n (some cap) }
      minLen := p.minLen, det := p.det, zeroOnly := p.zeroOnly }
  | .look behind neg body =>
    let p := compile s names behind body
    { run := fun st k =>
        match p.run st some with
        | none => if neg then k st else none
        | some en => if neg then none else k { en with pos := st.pos }
      zeroOnly := true }
  | .rep lo hi lazyQ first past body =>
    repPlan s back (compile s names back body) lo hi lazyQ first past
termination_by structural x

private def searchOrdered (p : Pattern) (s : Source) : Bool := Id.run do
  let prog := compile s p.names false p.expr
  if prog.minLen > s.size then return false
  let caps := Array.replicate (p.count+1) none
  for pos in [:s.size+1-prog.minLen] do
    if (prog.run ⟨pos,caps⟩ some).isSome then return true
  return false

-- For patterns with no backreferences or look groups, captures and path
-- priority cannot affect the Boolean answer. Compile this fragment to a
-- Thompson machine so duplicate paths coalesce, including nullable cycles.
private inductive Inst where
  | accept
  | take (a : Sym) (to_ : Nat)
  | checkPos (a : Assertion) (to_ : Nat)
  | fork (p q : Nat)

private abbrev Tape := Array Inst

-- Bound only the size of the *optimization* (including copies needed for
-- finite quantifiers). Large patterns still use the exact ordered matcher.
private def tapeCost : Rx → Option Nat
  | .eps | .sym _ | .assertPos _ => some 1
  | .refNum _ | .refName _ | .look .. => none
  | .cap _ a => tapeCost a
  | .seq a b | .alt a b => do
    let ca ← tapeCost a
    let cb ← tapeCost b
    return ca+cb+1
  | .rep lo hi _ _ _ a => do
    let cost ← tapeCost a
    return (cost+1)*(hi.getD (lo+1))+1

private def emit (x : Rx) (out : Nat) (code : Tape) : Option (Nat × Tape) := do
  match x with
  | .eps => return (out,code)
  | .sym a => return (code.size,code.push (.take a out))
  | .assertPos a => return (code.size,code.push (.checkPos a out))
  | .cap _ a => emit a out code
  | .seq a b =>
    let (tail,code) ← emit b out code
    emit a tail code
  | .alt a b =>
    let (pc,code) ← emit a out code
    let (qc,code) ← emit b out code
    return (code.size,code.push (.fork pc qc))
  | .refNum _ | .refName _ | .look .. => none
  | .rep lo hi _ _ _ a =>
    let mut ops := code
    let mut pc := out
    match hi with
    | some n =>
      for _ in [lo:n] do
        let (head,ns) ← emit a pc ops
        ops := ns.push (.fork head pc)
        pc := ns.size
    | none =>
      let fork := ops.size
      let (head,ns) ← emit a fork (ops.push (.fork out out))
      ops := ns.setIfInBounds fork (.fork head out)
      pc := fork
    for _ in [:lo] do
      let (head,ns) ← emit a pc ops
      pc := head
      ops := ns
    return (pc,ops)
termination_by structural x

private def runTape (s : Source) (start : Nat) (ops : Tape) : Bool := Id.run do
  let mut seen := Array.replicate ops.size 0
  let mut ready : List Nat := []
  for pos in [:s.size+1] do
    -- Inject a start at every boundary: this is an unanchored search.
    let mut todo := start :: ready
    ready := []
    let stamp := pos+1
    let char := atN s pos
    -- At most two same-position successors per instruction visited.
    for _ in [:todo.length + 2*ops.size] do
      let pc :: rest := todo | break
      todo := rest
      if seen[pc]? == some stamp then continue
      seen := seen.setIfInBounds pc stamp
      match ops[pc]? with
      | some .accept => return true
      | some (.take a dest) =>
        if char != 0x110000 && a.accept char then ready := dest :: ready
      | some (.checkPos a dest) =>
        if asserts s pos a then todo := dest :: todo
      | some (.fork p q) => todo := p :: q :: todo
      | none => continue
  return false

private def search (p : Pattern) (s : Source) : Bool := Id.run do
  if let some cost := tapeCost p.expr then
    if cost <= 4096 then
      if let some (start,ops) := emit p.expr 0 #[.accept] then
        return runTape s start ops
  return searchOrdered p s

/-- Test an unflagged pattern against a Unicode string, searching from every
    code-point boundary (including end of input). Error text excludes the
    CLI's outer prefix and trailing newline. -/
def test (regex input : String) : Except String Bool :=
  match parse regex.toList.toArray with
  | .error reason => .error ("could not compile regex\nCause: " ++ reason ++ "\nRegex: " ++ regex)
  | .ok p => .ok (search p input.toList.toArray)

end Melody.Matcher
