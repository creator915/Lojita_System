import Std.Data.HashSet.Basic
import Rich.UnicodeSets
namespace Rich.Removal

private abbrev E := Except String
private def err {α : Type} (s : String) : E α := .error ("error parsing regexp: " ++ s)

private def annotate (msg : String) (frag : List Char) : String :=
  msg ++ ": `" ++ String.ofList frag ++ "`"
private def errAt {α : Type} (msg : String) (frag : List Char) : E α := err (annotate msg frag)
private def consumed (beg tail : List Char) := beg.take (beg.length - tail.length)

private def inRange (x a b : Nat) : Bool := a ≤ x && x ≤ b
private def isDigit (x : Nat) := inRange x 48 57
private def isUpper (x : Nat) := inRange x 65 90
private def isLower (x : Nat) := inRange x 97 122
private def isAlpha (x : Nat) := isUpper x || isLower x
private def isWord (x : Nat) := isAlpha x || isDigit x || x == 95

private abbrev foldStep := Rich.UnicodeSets.foldStep

private def foldAny (test : Nat → Bool) (ic : Bool) (x : Nat) : Bool := Id.run do
  if test x then return true
  if !ic then return false
  let y := foldStep x
  if y == x then return false
  if test y then return true
  let z := foldStep y
  if z == x then return false
  if test z then return true
  let w := foldStep z
  return w != x && test w

private inductive AsciiClass where
  | alnum | alpha | ascii | blank | cntrl | digit | graph | lower | print
  | punct | space | upper | word | xdigit | perlSpace

private def AsciiClass.has : AsciiClass → Nat → Bool
  | .alnum, x => isAlpha x || isDigit x
  | .alpha, x => isAlpha x
  | .ascii, x => x < 128
  | .blank, x => x == 9 || x == 32
  | .cntrl, x => x < 32 || x == 127
  | .digit, x => isDigit x
  | .graph, x => inRange x 33 126
  | .lower, x => isLower x
  | .print, x => inRange x 32 126
  | .punct, x => inRange x 33 126 && !(isAlpha x || isDigit x)
  | .space, x => inRange x 9 13 || x == 32
  | .upper, x => isUpper x
  | .word, x => isWord x
  | .xdigit, x => isDigit x || inRange x 65 70 || inRange x 97 102
  | .perlSpace, x => x == 9 || x == 10 || x == 12 || x == 13 || x == 32

private abbrev Ranges := Array (Nat × Nat)
private def hasRange (n : Nat) (rs : Ranges) : Bool :=
  search (rs.size.log2+1) 0 rs.size
where
  search : Nat → Nat → Nat → Bool
    | 0, _, _ => false
    | f+1, l, h =>
      if h ≤ l then false else
      let m := (l+h)/2
      match rs[m]? with
      | some (a,b) => if n < a then search f l m else if n ≤ b then true else search f (m+1) h
      | none => false

private def unicodeSet (name : String) : Option Ranges :=
  (Rich.UnicodeSets.ranges name).map List.toArray

private inductive Piece where
  | range (lo hi : Nat)
  | named (kind : AsciiClass) (neg : Bool)
  | table (rs : Ranges) (neg : Bool)

private def Piece.has (ic : Bool) (x : Nat) : Piece → Bool
  | .range lo hi => foldAny (fun n => inRange n lo hi) ic x
  | .named kind neg => foldAny kind.has ic x != neg
  | .table rs neg => foldAny (fun n => hasRange n rs) ic x != neg

private inductive Pred where
  | lit (n : Nat) (ic : Bool)
  | dot (nl : Bool)
  | cls (xs : List Piece) (neg ic : Bool)

private def Pred.has (c : Char) : Pred → Bool
  | .lit n ic => foldAny (· == n) ic c.toNat
  | .dot nl => nl || c != '\n'
  | .cls xs neg ic => xs.any (Piece.has ic c.toNat) != neg

private inductive Anchor where
  | start (line : Bool)
  | stop (line : Bool)
  | wordEdge (positive : Bool)

private def Anchor.holds (prev curr : Option Char) : Anchor → Bool
  | .start line => prev.isNone || (line && prev == some '\n')
  | .stop line => curr.isNone || (line && curr == some '\n')
  | .wordEdge pos =>
    (prev.any (fun c => isWord c.toNat) != curr.any (fun c => isWord c.toNat)) == pos

private inductive Rx where
  | eps
  | eat (p : Pred)
  | test (a : Anchor)
  | seq (l r : Rx)
  | alt (l r : Rx)
  | rep (r : Rx) (lo : Nat) (hi : Option Nat) (lazyQ : Bool)

private def shortClass : Char → Option Piece
  | 'd' => some (.named .digit false) | 'D' => some (.named .digit true)
  | 's' => some (.named .perlSpace false) | 'S' => some (.named .perlSpace true)
  | 'w' => some (.named .word false) | 'W' => some (.named .word true)
  | _ => none

private def readGroup (c : Char) (cs : List Char) : E (Option (Piece × List Char)) := do
  if c != 'p' && c != 'P' then return (shortClass c).map (fun p => (p, cs))
  let (name, tail) ← (match cs with
    | '{' :: t => do
      let ns := t.takeWhile (· != '}')
      let '}' :: rest := t.drop ns.length | err "invalid character class range"
      pure (ns, rest)
    | d :: rest => pure ([d], rest)
    | [] => err "invalid character class range" : E (List Char × List Char))
  let (ns, neg) := match name with
    | '^' :: t => (t, c == 'p')
    | _ => (name, c == 'P')
  let some rs := unicodeSet (String.ofList ns)
    | errAt "invalid character class range" (consumed ('\\' :: c :: cs) tail)
  return some (.table rs neg, tail)

private def posixClass : String → Option AsciiClass
  | "alnum" => some .alnum | "alpha" => some .alpha | "ascii" => some .ascii
  | "blank" => some .blank | "cntrl" => some .cntrl | "digit" => some .digit
  | "graph" => some .graph | "lower" => some .lower | "print" => some .print
  | "punct" => some .punct | "space" => some .space | "upper" => some .upper
  | "word" => some .word | "xdigit" => some .xdigit | _ => none

private def hexDigit (c : Char) : Nat :=
  let n := c.toNat
  if isDigit n then n-48 else if inRange n 65 70 then n-55
  else if inRange n 97 102 then n-87 else 16

-- Saturate numeric escapes/counts rather than constructing unbounded bignums.
private def digits (base cap : Nat) : List Char → Nat → Nat × List Char
  | [], v => (v, [])
  | c :: cs, v =>
    let d := hexDigit c
    if d < base then digits base cap cs (min cap (base*v + d)) else (v, c :: cs)

private def escErr {α : Type} (c : Char) : E α := errAt "invalid escape sequence" ['\\', c]

private def escRune : List Char → E (Nat × List Char)
  | [] => err "trailing backslash at end of expression: ``"
  | c :: cs => do
    match c with
    | 'a' => return (7, cs) | 'f' => return (12, cs) | 't' => return (9, cs)
    | 'n' => return (10, cs) | 'r' => return (13, cs) | 'v' => return (11, cs)
    | 'x' =>
      match cs with
      | '{' :: d :: ds =>
        let (n, rest) := digits 16 0x110000 ds (hexDigit d)
        if hexDigit d < 16 && n < 0x110000 then
          if let '}' :: tail := rest then return (n, tail)
        escErr c
      | h :: l :: tail =>
        if hexDigit h < 16 && hexDigit l < 16 then return (16*hexDigit h + hexDigit l, tail)
        escErr c
      | _ => escErr c
    | _ =>
      if hexDigit c < 8 then
        let ds := (cs.take 2).takeWhile (fun d => hexDigit d < 8)
        if c != '0' && ds.isEmpty then escErr c
        else return (ds.foldl (fun v d => 8*v + hexDigit d) (hexDigit c), cs.drop ds.length)
      else if c.toNat < 128 && !(isDigit c.toNat || isAlpha c.toNat) then return (c.toNat, cs)
      else escErr c

private def classChar : List Char → E (Nat × List Char)
  | [] => err "missing closing ]"
  | '\\' :: cs => escRune cs
  | c :: cs => .ok (c.toNat, cs)

private def posixEnd : List Char → List Char → Option (List Char × List Char)
  | ':' :: ']' :: tail, rev => some (rev.reverse, tail)
  | c :: cs, rev => posixEnd cs (c :: rev)
  | [], _ => none

private def classPiece (xs : List Char) : E (Piece × List Char) := do
  if let '\\' :: c :: cs := xs then
    if let some pr ← readGroup c cs then return pr
  if let '[' :: ':' :: cs := xs then
    let (neg, ns) := match cs with | '^' :: t => (true, t) | _ => (false, cs)
    if let some (name, tail) := posixEnd ns [] then
      let some k := posixClass (String.ofList name)
        | errAt "invalid character class range" (consumed xs tail)
      return (.named k neg, tail)
  let (c, rest) ← classChar xs
  return (.range c c, rest)

private def readClass : Nat → List Char → List Piece → E (List Piece × List Char)
  | 0, _, _ => err "missing closing ]"
  | fuel+1, xs, acc => do
    if let ']' :: tail := xs then
      if !acc.isEmpty then return (acc.reverse, tail)
    let (p, rest) ← classPiece xs
    if let .range lo _ := p then
      if let '-' :: d :: ds := rest then
        if d != ']' then
          let (hi, tail) ← classChar (d :: ds)
          if hi < lo then errAt "invalid character class range" (consumed xs tail)
          else return ← readClass fuel tail (.range lo hi :: acc)
    readClass fuel rest (p :: acc)

private structure Flags where
  ic : Bool := false
  ml : Bool := false
  dotNL : Bool := false
  ungreedy : Bool := false

private structure Acc where
  terms : List Rx := []
  alts : List Rx := []
  repeatFrom : Option (List Char) := none

private def Acc.add (a : Acc) (r : Rx) : Acc := { a with terms := r :: a.terms, repeatFrom := none }
private def combine (op : Rx → Rx → Rx) : List Rx → Rx
  | [] => .eps
  | x :: xs => xs.foldl (fun r l => op l r) x

private def Acc.branch (a : Acc) : Acc := { alts := combine .seq a.terms :: a.alts }
private def Acc.finish (a : Acc) : Rx := combine .alt (combine .seq a.terms :: a.alts)

-- The Boolean distinguishes a scoped group opener from a flags-only update.
private def modes (beg : List Char) : List Char → Flags → Bool → Bool → E (Bool × Flags × List Char)
  | [], _, _, _ => errAt "invalid or unsupported Perl syntax" beg
  | c :: cs, f, on, saw =>
    match c with
    | 'i' => modes beg cs { f with ic := on } on true
    | 'm' => modes beg cs { f with ml := on } on true
    | 's' => modes beg cs { f with dotNL := on } on true
    | 'U' => modes beg cs { f with ungreedy := on } on true
    | '-' => if on then modes beg cs f false false else errAt "invalid or unsupported Perl syntax" (consumed beg cs)
    | ':' | ')' =>
      if on || saw then .ok (c == ':', f, cs) else errAt "invalid or unsupported Perl syntax" (consumed beg cs)
    | _ => errAt "invalid or unsupported Perl syntax" (consumed beg cs)

private def groupHead (cs : List Char) (f : Flags) : E (Bool × Flags × List Char) :=
  match cs with
  | '?' :: 'P' :: '<' :: ns | '?' :: '<' :: ns => do
    let name := ns.takeWhile (· != '>')
    if let '>' :: tail := ns.drop name.length then
      if !name.isEmpty && name.all (fun c => isWord c.toNat) then return (true, f, tail)
      else errAt "invalid named capture" (consumed ('(' :: cs) tail)
    else errAt "invalid named capture" ('(' :: cs)
  | '?' :: rest => modes ('(' :: cs) rest f true false
  | _ => .ok (true, f, cs)

private def decimal : List Char → Option (Nat × List Char)
  | [] => none
  | c :: cs =>
    if isDigit c.toNat && !(c == '0' && cs.head?.any (fun d => isDigit d.toNat)) then
      some (digits 10 1001 cs (hexDigit c))
    else none

-- A malformed brace expression is literal text, not a counted quantifier.
private def countSpec (xs : List Char) : Option (Nat × Option Nat × List Char) := do
  let (lo, rest) ← decimal xs
  match rest with
  | '}' :: tail => return (lo, some lo, tail)
  | ',' :: '}' :: tail => return (lo, none, tail)
  | ',' :: ns =>
    let (hi, '}' :: tail) ← decimal ns | none
    return (lo, some hi, tail)
  | _ => none

private def quant (a : Acc) (f : Flags) (lo : Nat) (hi : Option Nat) (beg rest : List Char) :
    E (Acc × List Char) := do
  if lo > 1000 || hi.any (fun n => n > 1000 || n < lo) then
    errAt "invalid repeat count" (consumed beg rest)
  else
    let (q, tail) := match rest with
      | '?' :: t => (!f.ungreedy, t)
      | _ => (f.ungreedy, rest)
    if let some prev := a.repeatFrom then
      errAt "invalid nested repetition operator" (consumed prev tail)
    else
      let r :: rs := a.terms | errAt "missing argument to repetition operator" (consumed beg tail)
      return ({ a with terms := .rep r lo hi q :: rs, repeatFrom := some beg }, tail)

private def quoteLits (ic : Bool) : List Char → Acc → Acc × List Char
  | [], a => (a, [])
  | '\\' :: 'E' :: rest, a => (a, rest)
  | c :: cs, a => quoteLits ic cs (a.add (.eat (.lit c.toNat ic)))

private structure Parser where
  rest : List Char
  flags : Flags := {}
  acc : Acc := {}
  parents : List (Acc × Flags) := []

private def token (fuel : Nat) (s : Parser) (c : Char) (cs : List Char) : E Parser := do
  let f := s.flags
  let push := fun r t => { s with rest := t, acc := s.acc.add r }
  let rep : Nat → Option Nat → List Char → E Parser := fun lo hi t => do
    let (a, tail) ← quant s.acc f lo hi s.rest t
    return { s with rest := tail, acc := a }
  match c with
  | '(' =>
    let (group, flags, tail) ← groupHead cs f
    if group then return { rest := tail, flags, parents := (s.acc, f) :: s.parents }
    else return { s with rest := tail, flags, acc := { s.acc with repeatFrom := none } }
  | ')' =>
    let (a, flags) :: ps := s.parents | err "unexpected )"
    return { rest := cs, flags, parents := ps, acc := a.add s.acc.finish }
  | '|' => return { s with rest := cs, acc := s.acc.branch }
  | '?' => rep 0 (some 1) cs
  | '*' => rep 0 none cs
  | '+' => rep 1 none cs
  | '{' =>
    if let some (lo, hi, t) := countSpec cs then rep lo hi t
    else return push (.eat (.lit c.toNat f.ic)) cs
  | '[' =>
    let (neg, t) := match cs with | '^' :: tail => (true, tail) | _ => (false, cs)
    let (pieces, rest) ← (readClass fuel t []).mapError fun msg =>
      if msg == "error parsing regexp: missing closing ]" then annotate msg s.rest else msg
    return push (.eat (.cls pieces neg f.ic)) rest
  | '.' => return push (.eat (.dot f.dotNL)) cs
  | '^' => return push (.test (.start f.ml)) cs
  | '$' => return push (.test (.stop f.ml)) cs
  | '\\' =>
    match cs with
    | 'A' :: t => return push (.test (.start false)) t
    | 'z' :: t => return push (.test (.stop false)) t
    | 'b' :: t => return push (.test (.wordEdge true)) t
    | 'B' :: t => return push (.test (.wordEdge false)) t
    | 'Q' :: t =>
      let (acc, tail) := quoteLits f.ic t {s.acc with repeatFrom := none}
      return { s with rest := tail, acc }
    | _ =>
      if let d :: t := cs then
        if let some (kind, tail) ← readGroup d t then return push (.eat (.cls [kind] false f.ic)) tail
      let (n, tail) ← escRune cs
      return push (.eat (.lit n f.ic)) tail
  | _ => return push (.eat (.lit c.toNat f.ic)) cs

private def parse : Nat → Parser → E Rx
  | 0, _ => err "expression too large"
  | fuel+1, s => do
    match s.rest with
    | [] => if s.parents.isEmpty then return s.acc.finish else err "missing closing )"
    | c :: cs => parse fuel (← token fuel s c cs)

-- Thompson program. A split's first successor has priority over its second.
private inductive Inst where
  | accept
  | eat (p : Pred) (next : Nat)
  | check (a : Anchor) (next : Nat)
  | split (first second : Nat)

/-- A compiled removal expression; reusable across input lines. -/
structure Pattern where
  private entry : Nat
  private code : Array Inst

private def cost : Rx → Nat × Nat
  | .eps => (1, 0)
  | .eat _ | .test _ => (1, 1)
  | .seq l r | .alt l r =>
    let a := cost l
    let b := cost r
    (max a.1 b.1, min 1000001 (a.2 + b.2 + 1))
  | .rep r lo hi _ =>
    let (factor, size) := cost r
    let n := max 1 (hi.getD lo)
    (min 1001 (n * factor), min 1000001 (n * size + (hi.map (· - lo)).getD 2))

private abbrev Build := StateM (Array Inst)
private def emit (op : Inst) : Build Nat := fun code => (code.size, code.push op)
private def choice (q : Bool) (body donePc : Nat) : Inst :=
  if q then .split donePc body else .split body donePc

private def copies (f : Nat → Build Nat) : Nat → Nat → Build Nat
  | 0, k => pure k
  | n+1, k => do copies f n (← f k)

private def assemble : Rx → Nat → Build Nat
  | .eps, k => pure k
  | .eat p, k => emit (.eat p k)
  | .test a, k => emit (.check a k)
  | .seq a b, k => do assemble a (← assemble b k)
  | .alt a b, k => do
    let l ← assemble a k
    let r ← assemble b k
    emit (.split l r)
  | .rep r lo hi q, k => do
    match hi with
    | some n =>
      let opt ← copies (fun j => do emit (choice q (← assemble r j) k)) (n-lo) k
      copies (assemble r) lo opt
    | none =>
      let loopPc ← emit .accept
      let body ← assemble r loopPc
      modify (fun code => code.setIfInBounds loopPc (choice q body k))
      -- Use (r+)? for r*. If r is nullable its own preferred empty
      -- branch must reach the exit before lower-priority consuming branches.
      if lo == 0 then emit (choice q body k) else copies (assemble r) (lo-1) body

/-- Compile an ordered, capture-insensitive RE2-style pattern. Shorthands and
    POSIX classes are ASCII; named Unicode scripts/categories and simple folds
    are resolved in code point space. No backreferences or
    lookaround. Repetition counts and compiled program size are bounded. -/
def compile (pat : String) : Except String Pattern := do
  let cs := pat.toList
  let r ← (parse (cs.length + 1) { rest := cs }).mapError fun msg =>
    if msg == "error parsing regexp: missing closing )" || msg == "error parsing regexp: unexpected )"
    then annotate msg cs else msg
  let (factor, size) := cost r
  if factor > 1000 then err "invalid repeat count"
  else if size > 1000000 then err "expression too large"
  else
    let (entry, code) := (assemble r 0).run #[.accept]
    return ⟨entry, code⟩

-- A thread is (instruction, start offset in scalars). At a given input
-- boundary, the first thread to reach an instruction dominates all later
-- ones: captures are immaterial to removal and the remaining text is equal.
private abbrev Threads := List (Nat × Nat)
private abbrev Hit := Option (Nat × Nat)

private def advance (code : Array Inst) (pos : Nat) (prev curr : Option Char) :
    Nat → Threads → Std.HashSet Nat → Threads → Hit → Threads × Hit
  | 0, _, _, next, best | _, [], _, next, best => (next, best)
  | fuel+1, (pc, start) :: rest, seen, next, best =>
    let go := advance code pos prev curr fuel
    if seen.contains pc then go rest seen next best
    else
      let seen := seen.insert pc
      match code[pc]? with
      | some .accept => (next, some (start, pos))
      | some (.split l r) => go ((l, start) :: (r, start) :: rest) seen next best
      | some (.check a j) =>
        go (if a.holds prev curr then (j, start) :: rest else rest) seen next best
      | some (.eat p j) =>
        go rest seen (if curr.any (fun c => p.has c) then (j, start) :: next else next) best
      | none => go rest seen next best

private def find (p : Pattern) (cs : Array Char) : Nat → Nat → Threads → Hit → Hit
  | 0, _, _, best => best
  | fuel+1, pos, rev, best =>
    let curr := cs[pos]?
    let prev := if pos == 0 then none else cs[pos-1]?
    let roots := rev.reverseAux (if best.isSome then [] else [(p.entry, pos)])
    -- At most size + 1 roots, and at most two pushes per distinct PC.
    let (next, hit) := advance p.code pos prev curr (3*p.code.size+1) roots {} [] best
    if curr.isNone || (next.isEmpty && hit.isSome) then hit
    else find p cs fuel (pos+1) next hit

private def keepSpan (cs : Array Char) (a b : Nat) (s : String) : String :=
  cs.foldl String.push s a b

private def eraseLoop (p : Pattern) (cs : Array Char) (line : String) :
    Nat → Nat → Nat → String → String
  | fuel, pos, copied, out =>
    let finish := fun () => if copied == 0 then line else keepSpan cs copied cs.size out
    match fuel with
    | 0 => finish ()
    | n+1 =>
      match find p cs (cs.size+1-pos) pos [] none with
      | none => finish ()
      | some (i,j) =>
        if i == j then eraseLoop p cs line n (j+1) copied out
        else eraseLoop p cs line n j j (keepSpan cs copied i out)

/-- Delete successive leftmost-first, nonoverlapping matches. An empty match
    consumes no text and restarts the search one Unicode scalar later. -/
def erase (p : Pattern) (line : String) : String :=
  let cs := line.toList.toArray
  eraseLoop p cs line (cs.size+1) 0 0 ""

end Rich.Removal
