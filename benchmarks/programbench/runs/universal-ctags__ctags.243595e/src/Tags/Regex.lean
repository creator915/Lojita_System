import Tags.Types
namespace Tags.Regex
open Tags.Types

-- Compile fragments backwards: each receives the address of its continuation.
inductive Inst where
  | eat (test : Char → Bool) (dst : Nat)
  | checkAt (test : Option Char → Option Char → Bool) (dst : Nat)
  | save (slot dst : Nat)
  | fork (first second : Nat)
  | accept
  deriving Inhabited

abbrev Code := Array Inst
abbrev Frag := Nat → Code → Option (Nat × Code)

def emit (op : Nat → Inst) : Frag := fun dst code =>
  if code.size > 16384 then none else some (code.size, code.push (op dst))

def eps : Frag := fun dst code => some (dst, code)

def seqF (a b : Frag) : Frag := fun dst code => do
  let (mid, code) ← b dst code
  a mid code

def altF (a b : Frag) : Frag := fun dst code => do
  let (i, code) ← a dst code
  let (j, code) ← b dst code
  emit (.fork i) j code

def starF (a : Frag) : Frag := fun dst code => do
  let loop := code.size
  let (i, code) ← a loop (code.push .accept)
  return (loop, code.set! loop (.fork i dst))

def plusF (a : Frag) : Frag := fun dst code => do
  let loop := code.size
  let (i, code) ← a loop (code.push .accept)
  return (i, code.set! loop (.fork i dst))

def repeatF (a : Frag) (lo : Nat) (hi : Option Nat) : Frag := fun dst code => do
  let mut c := (dst, code)
  if let some n := hi then
    for _ in [lo:n] do
      let (i, ops) ← a c.1 c.2
      c ← emit (.fork i) dst ops
  else
    c ← starF a dst code
  for _ in [:lo] do
    let old := c.2.size
    c ← a c.1 c.2
    if c.2.size == old then break
  return c

def capF (n : Nat) (a : Frag) : Frag :=
  seqF (emit (.save (2*n))) (seqF a (emit (.save (2*n+1))))

def isWord (c : Char) : Bool := c == '_' || c.isAlphanum

def charClass (s : String) (c : Char) : Bool :=
  match s with
  | "word" => isWord c
  | "alnum" => c.isAlphanum
  | "alpha" => c.isAlpha
  | "blank" => c == ' ' || c == '\t'
  | "space" => c == ' ' || (9 <= c.toNat && c.toNat <= 13)
  | "cntrl" => c.toNat < 32 || c.toNat == 127
  | "digit" => c.isDigit
  | "xdigit" => c.isDigit || ('a' <= c.toLower && c.toLower <= 'f')
  | "upper" => c.isUpper
  | "lower" => c.isLower
  | "print" => 32 <= c.toNat && c.toNat <= 126
  | "graph" => 32 < c.toNat && c.toNat <= 126
  | "punct" => 32 < c.toNat && c.toNat <= 126 && !c.isAlphanum
  | _ => false

def unesc : Char → Char
  | 't' => '\t'
  | 'n' => '\n'
  | 'r' => '\r'
  | 'v' => Char.ofNat 11
  | 'f' => Char.ofNat 12
  | c => c

abbrev Chars := List Char
abbrev PredC := Char → Bool

def slashPred (c : Char) : PredC :=
  match c.toLower with
  | 's' => fun x => charClass "space" x != c.isUpper
  | 'w' => fun x => isWord x != c.isUpper
  | 'd' => fun x => x.isDigit != c.isUpper
  | _ => fun x => x == unesc c

def folded (ic : Bool) (p : PredC) : PredC :=
  if ic then fun x => p x.toLower || p x.toUpper else p

def bracketItem : Chars → PredC × Option Char × Chars
  | '[' :: ':' :: cs =>
    let name := cs.takeWhile (· != ':')
    match cs.drop name.length with
    | ':' :: ']' :: rest => (charClass (String.ofList name), none, rest)
    | _ => ((· == '['), some '[', ':' :: cs)
  | '\\' :: c :: cs =>
    (slashPred c, if "dsw".toList.contains c.toLower then none else some (unesc c), cs)
  | c :: cs => ((· == c), some c, cs)
  | [] => ((fun _ => false), none, [])

def bracket (cs : Chars) (ic : Bool) : Option (Frag × Chars) := do
  let neg := cs.head? == some '^'
  let mut rest := if neg then cs.drop 1 else cs
  let mut ps : List PredC := []
  for _ in [:cs.length] do
    if rest.head? == some ']' && !ps.isEmpty then
      let test := folded ic (fun x => ps.any (· x))
      return (emit (.eat (fun x => test x != neg)), rest.drop 1)
    let (p, ch, more) := bracketItem rest
    if let (some a, '-' :: b :: bs) := (ch, more) then
      if b != ']' then
        let (_, some z, tail) := bracketItem (b :: bs) | failure
        ps := (fun x => a <= x && x <= z) :: ps
        rest := tail
        continue
    ps := p :: ps
    rest := more
  failure

def bound (cs : Chars) : Option (Nat × Option Nat × Chars) := do
  let digits := cs.takeWhile Char.isDigit
  let lo ← (String.ofList digits).toNat?
  guard (lo <= 1000)
  match cs.drop digits.length with
  | '}' :: tail => return (lo, some lo, tail)
  | ',' :: '}' :: tail => return (lo, none, tail)
  | ',' :: xs =>
    let ds := xs.takeWhile Char.isDigit
    let hi ← (String.ofList ds).toNat?
    guard (lo <= hi && hi <= 1000)
    let '}' :: tail := xs.drop ds.length | failure
    return (lo, some hi, tail)
  | _ => failure

structure Frame where
  alts : Option Frag := none
  seqn : Option Frag := none
  atom : Option Frag := none

def merge (a b : Option Frag) (f : Frag → Frag → Frag) : Option Frag :=
  match a, b with
  | some x, some y => some (f x y)
  | none, y => y
  | x, none => x

def Frame.finish (f : Frame) : Frag :=
  let a := (merge f.seqn f.atom seqF).getD eps
  (merge f.alts (some a) altF).getD eps

structure Program where
  code : Code
  start : Nat
  slots : Nat

def wordTest (c : Char) (l r : Option Char) : Bool :=
  let a := l.any isWord
  let b := r.any isWord
  match c with
  | '<' => !a && b
  | '>' => a && !b
  | 'b' => a != b
  | _ => a == b

def compile (pat : String) (ic := false) (basic := false) (multi := false) :
    Option Program := do
  let mut stack : List (Frame × Nat) := []
  let mut f : Frame := {}
  let mut next := 1
  let mut rest := pat.toList
  for _ in [:rest.length] do
    let c :: cs := rest | break
    let escaped := c == '\\'
    if escaped && cs.isEmpty then failure
    let ch := if escaped then cs.headD c else c
    rest := if escaped then cs.drop 1 else cs
    let literal := if basic && "()+?|{}".toList.contains ch then !escaped else escaped
    let mut a := eps
    if literal then
      if escaped && "bB<>".toList.contains ch then
        a := emit (.checkAt (wordTest ch))
      else
        a := emit (.eat (folded ic (slashPred ch)))
    else
      match ch with
      | '(' =>
        if let '?' :: ':' :: tail := rest then
          rest := tail
          stack := (f, 0) :: stack
        else
          stack := (f, next) :: stack
          next := next + 1
        f := {}
        continue
      | ')' =>
        let (outer, n) :: tail := stack | failure
        stack := tail
        a := if n == 0 then f.finish else capF n f.finish
        f := outer
      | '|' =>
        f := { alts := some f.finish }
        continue
      | '*' | '+' | '?' =>
        let some x := f.atom | failure
        let rep := match ch with
          | '*' => starF x
          | '+' => plusF x
          | _ => altF x eps
        f := { f with atom := some rep }
        continue
      | '{' =>
        if let some (lo, hi, tail) := bound rest then
          let some x := f.atom | failure
          rest := tail
          f := { f with atom := some (repeatF x lo hi) }
          continue
        a := emit (.eat (· == ch))
      | '[' =>
        let (p, tail) ← bracket rest ic
        rest := tail
        a := p
      | '.' => a := emit (.eat (fun _ => true))
      | '^' => a := emit (.checkAt (fun l _ => l.isNone || (multi && l == some '\n')))
      | '$' => a := emit (.checkAt (fun _ r => r.isNone || (multi && r == some '\n')))
      | _ => a := emit (.eat (folded ic (· == ch)))
    f := { f with seqn := merge f.seqn f.atom seqF, atom := some a }
  guard stack.isEmpty
  let (start, code) ← capF 0 f.finish 0 #[.accept]
  return { start, code, slots := next * 2 }

abbrev Caps := Array (Option Nat)
abbrev Input := Array Char

-- Ordered Thompson simulation. Threads are visited in start-position order;
-- the first visit to a PC dominates later visits at the same input offset.
def search (p : Program) (xs : Input) (offset : Nat) : Option Caps := Id.run do
  let empty : Caps := Array.replicate p.slots none
  let mut seen := Array.replicate p.code.size 0
  let mut live : List (Nat × Caps) := []
  let mut best : Option Caps := none
  for i in [offset:xs.size+1] do
    let mut todo := if best.isNone then (p.start, empty) :: live else live
    todo := todo.reverse
    live := []
    let cur := xs[i]?
    let prev := if i == 0 then none else xs[i-1]?
    -- At most one incoming consuming thread per PC, two epsilon edges per PC.
    for _ in [:3*p.code.size+1] do
      let (pc, caps) :: tail := todo | break
      todo := tail
      if seen[pc]! == i+1 then continue
      seen := seen.set! pc (i+1)
      match p.code[pc]! with
      | .eat test dst =>
        if let some b := best then
          if caps[0]!.getD i > b[0]!.getD i then continue
        if cur.any test then live := (dst, caps) :: live
      | .checkAt test dst =>
        if test prev cur then todo := (dst, caps) :: todo
      | .save k dst =>
        todo := (dst, caps.set! k (some i)) :: todo
      | .fork l r => todo := (l, caps) :: (r, caps) :: todo
      | .accept =>
        if let some b := best then
          if caps[0]!.getD i > b[0]!.getD i then continue
        best := some caps
    if live.isEmpty && best.isSome then break
  return best

def «matches» (pattern str : String) : Bool :=
  match compile pattern with
  | none => false
  | some p => (search p str.toList.toArray 0).isSome

def atCap (cs : Caps) (k : Nat) (d := 0) : Nat :=
  (cs[k]?.join).getD d

def expand (xs : Input) (cs : Caps) (s : String) : String := Id.run do
  let mut out := ""
  let mut esc := false
  for c in s.toList do
    if esc then
      if c.isDigit then
        let k := 2 * (c.toNat - 48)
        out := out ++ String.ofList (xs.extract (atCap cs k) (atCap cs (k+1))).toList
      else out := out.push (unesc c)
      esc := false
    else if c == '\\' then esc := true
    else out := out.push c
  return out

abbrev Flags := List (String × String)

def flags (s : String) : Flags := Id.run do
  let mut out := []
  let mut buf := ""
  let mut long := false
  for c in s.toList do
    if long then
      if c == '}' then
        out := (left buf "=", right buf "=") :: out
        long := false
      else buf := buf.push c
    else if c == '{' then
      long := true
      buf := ""
    else
      out := (String.singleton c, "") :: out
  return out.reverse

structure Rule where
  prog : Program
  name : String
  k : String
  kind : String
  excl : Bool
  opts : Flags

-- Split only the first three fields; flag payloads can include the delimiter.
def splitRule (s : String) : List String := Id.run do
  let sep :: cs := s.toList | return []
  let mut done := []
  let mut buf := ""
  let mut esc := false
  for c in cs do
    if done.length >= 3 then buf := buf.push c
    else if esc then
      if c != sep then buf := buf.push '\\'
      buf := buf.push c
      esc := false
    else if c == sep then
      done := buf :: done
      buf := ""
    else if c == '\\' then esc := true
    else buf := buf.push c
  return (buf :: done).reverse

def rule (s : String) (multi : Bool) : Option Rule := do
  let pat :: name :: tail := splitRule s | failure
  let (kindSpec, fs) := match tail with
    | [ks, f] => (ks, f)
    | [f] => ("", f)
    | _ => ("", "")
  let opts := flags fs
  let has := fun k => (opts.lookup k).isSome
  let ic := has "i" || has "icase" || has "ignorecase"
  let basic := has "b" || has "basic"
  let prog ← compile pat ic basic multi
  let letter := left kindSpec ","
  let k := if letter.length == 1 then letter else "r"
  let kind := if kindSpec == "" then "regex"
    else if letter.length > 1 then letter
    else left (right kindSpec ",") ","
  return { prog, name, k, kind, excl := has "x" || has "exclusive", opts }

def rules (s : Src) (multi : Bool) : Array Rule := Id.run do
  let key := (if multi then "mline-regex-" else "regex-") ++ s.lang.toLower
  let mut rs := #[]
  for (k, v) in s.opts do
    if k.toLower == key then
      if v == "" then rs := #[]
      else if let some r := rule v multi then
        let key := ("kinddef-" ++ s.lang).toLower
        let defs := s.opts.find? (fun (a,b) => a.toLower == key && left b "," == r.k)
        let kind := if r.kind != "" then r.kind else match defs with
          | some (_,spec) => left (right spec ",") ","
          | none => ((rs.find? (fun (a : Rule) => a.k == r.k)).map Rule.kind).getD "regex"
        rs := rs.push { r with kind }
  return rs

structure Parent where
  path : String
  kind : String
  index : Option Nat

structure State where
  tags : Array Tag := #[]
  scopes : List Parent := []
  serial : Nat := 0

def closeScopes (st : State) (line : Nat) (all : Bool) : State := Id.run do
  let mut tags := st.tags
  let mut scopes := st.scopes
  for p in st.scopes do
    scopes := scopes.drop 1
    if let some idx := p.index then
      tags := tags.modify idx fun t => { t with endLine := line }
    if !all then break
  return { st with tags, scopes }

def fire (st : State) (r : Rule) (xs : Input) (cs : Caps) (line : Nat) : State := Id.run do
  let val := fun key => expand xs cs ((r.opts.lookup key).getD "")
  let mut state := st
  let mut push := false
  let mut parent := none
  let mut fields := []
  for (key, v) in r.opts do
    if key == "scope" then
      if v == "clear" || v == "set" then
        state := closeScopes state line true
      if v == "pop" || v == "replace" then
        state := closeScopes state line false
      if v == "push" || v == "set" || v == "replace" then push := true
      if v == "ref" || push then
        parent := state.scopes.head?
    if key == "field" || key == "_field" then
      fields := (left v ":", expand xs cs (right v ":")) :: fields
  let mut name := trim (expand xs cs r.name)
  if name == "" && (r.opts.lookup "anonymous").isSome then
    name := val "anonymous" ++ toString state.serial
    state := { state with serial := state.serial + 1 }
  let scope := (parent.map Parent.path).getD ""
  let scopeKind := (parent.map Parent.kind).getD ""
  let visible := name != "" && (r.opts.lookup "placeholder").isNone
  if push then
    let prev := state.scopes.head?
    let p : Parent := if visible then
        { path := joinScope scope name, kind := r.kind, index := some state.tags.size }
      else
        { path := (prev.map Parent.path).getD "", kind := (prev.map Parent.kind).getD "",
          index := none }
    state := { state with scopes := p :: state.scopes }
  if !visible then return state
  let get := fun key => (fields.lookup key).getD (val key)
  let t : Tag := {
    name, line, k := r.k, kind := r.kind, scope, scopeKind,
    extra := val "extra" ++ val "_extra", role := val "role" ++ val "_role", file := (r.opts.lookup "file").isSome,
    signature := get "signature", typeref := get "typeref", access := get "access",
    inherits := get "inherits", impl := get "implementation", fields := fields.reverse }
  return { state with tags := state.tags.push t }

def scanLines (s : Src) (rs : Array Rule) : List Tag := Id.run do
  if rs.isEmpty then return []
  let mut st : State := {}
  for i in [:s.lines.size] do
    let xs := s.lines[i]!.toList.toArray
    for r in rs do
      if let some cs := search r.prog xs 0 then
        st := fire st r xs cs (i+1)
        if r.excl then break
  return (closeScopes st s.lines.size true).tags.toList

def scanMulti (s : Src) (rs : Array Rule) : List Tag := Id.run do
  if rs.isEmpty then return []
  let xs := (s.content.replace "\r\n" "\n").toList.toArray
  let mut lines := #[1]
  let mut line := 1
  for c in xs do
    if c == '\n' then line := line + 1
    lines := lines.push line
  let mut st : State := {}
  for r in rs do
    let group := ((r.opts.lookup "mgroup").getD "").toNat?.getD 0
    let adv := (r.opts.lookup "advanceTo").getD "0end"
    let g := (String.ofList (adv.toList.takeWhile Char.isDigit)).toNat?.getD 0
    let slot := 2*g + (if adv.endsWith "start" then 0 else 1)
    let mut off := 0
    for _ in [:xs.size+1] do
      if off > xs.size then break
      let some cs := search r.prog xs off | break
      let start := atCap cs 0
      let pos := atCap cs (2*group) start
      st := fire st r xs cs lines[pos]!
      off := max (start+1) (atCap cs slot (atCap cs 1))
  return (closeScopes st s.lines.size true).tags.toList

def parse (s : Src) : List Tag :=
  scanLines s (rules s false) ++ scanMulti s (rules s true)

end Tags.Regex
