import Chrom.Types
import Chrom.Markup
namespace Chrom.Regex

def word (c : Char) := c.isAlphanum || c == '_' || c.toNat ≥ 128

inductive Pattern where
  | empty
  | charP (keep : Char → Bool)
  | assertion (which : Char)
  | cat (lhs rhs : Pattern)
  | alt (lhs rhs : Pattern)
  | rep (sub : Pattern) (lo : Nat) (hi : Option Nat) (lazyMode : Bool)
  | group (id : Nat) (sub : Pattern)
  | look (negative : Bool) (sub : Pattern)
  deriving Inhabited

structure Flags where
  insensitive : Bool := false
  dotAll : Bool := false
  multiline : Bool := true
  deriving Inhabited

def same (flags : Flags) (a b : Char) := a == b || (flags.insensitive && a.toLower == b.toLower)
def literal (flags : Flags) (c : Char) : Pattern := .charP (same flags c)

def escaped : Char → Char
  | 'r' => '\r' | 'n' => '\n' | 't' => '\t' | 'f' => Char.ofNat 12
  | 'a' => Char.ofNat 7 | 'v' => Char.ofNat 11 | c => c

def predicate (flags : Flags) (c : Char) : Char → Bool := match c with
  | 'd' => Char.isDigit | 'D' => fun v => !v.isDigit
  | 's' => Char.isWhitespace | 'S' => fun v => !v.isWhitespace
  | 'w' => word | 'W' => fun v => !word v
  | _ => same flags (escaped c)

def between (a b c : Char) := a ≤ c && c ≤ b

def classItems (flags : Flags) : List Char → List (Char → Bool)
  | '\\'::a::tl => predicate flags a :: classItems flags tl
  | a::'-'::b::tl =>
    (fun c => between a b c || (flags.insensitive && between a.toLower b.toLower c.toLower)) :: classItems flags tl
  | a::tl => same flags a :: classItems flags tl
  | [] => []

def classEnd : List Char → List Char × List Char
  | '\\'::a::tl => let (v,r) := classEnd tl; ('\\'::a::v,r)
  | ']'::tl => ([],']'::tl)
  | a::tl => let (v,r) := classEnd tl; (a::v,r)
  | [] => ([],[])

structure Branch where
  «sequence» : Option Pattern := none
  alternatives : Option Pattern := none
  last : Option Pattern := none
  label : Nat := 0
  groupMode : Char := ' '
  flags : Flags := {}

def appendOpt (a b : Option Pattern) : Option Pattern :=
  match a,b with | some x,some y => some (.cat x y) | _,none => a | none,_ => b

def Branch.push (b : Branch) (p : Pattern) := {b with «sequence» := appendOpt b.sequence b.last, last:=some p}
def Branch.complete (b : Branch) : Pattern :=
  let term := (appendOpt b.sequence b.last).getD .empty
  match b.alternatives with | some a => .alt a term | none => term

def parseAux (n : Nat) (cs : List Char) (b : Branch) (stack : List Branch) (groups : Nat) : Except String (Pattern × Nat) := do
  if cs.isEmpty then
    unless stack.isEmpty do throw "missing closing )"
    return (b.complete,groups)
  let n+1 := n | throw "invalid expression"
  match cs with
  | [] => return (b.complete,groups)
  | '('::'?'::'i'::')'::xs => parseAux n xs {b with flags := {b.flags with insensitive:=true}} stack groups
  | '('::'?'::'s'::')'::xs => parseAux n xs {b with flags := {b.flags with dotAll:=true}} stack groups
  | '('::'?'::k::xs =>
    let child : Branch := {groupMode:=k, flags:=b.flags}
    parseAux n xs child (b::stack) groups
  | '('::xs => parseAux n xs {label:=groups+1,groupMode:='g',flags:=b.flags} (b::stack) (groups+1)
  | ')'::xs =>
    let up::rest := stack | throw "unexpected )"
    let p := match b.groupMode with
      | 'g' => Pattern.group b.label b.complete | '!' => .look true b.complete
      | '=' => .look false b.complete | _ => b.complete
    parseAux n xs (up.push p) rest groups
  | '|'::xs => parseAux n xs {b with alternatives := some b.complete, last := none, «sequence» := none} stack groups
  | c::xs =>
    let isBound := c == '{' && (xs.head?.map Char.isDigit).getD false && xs.contains '}'
    if c == '?' || c == '*' || c == '+' || isBound then
      let some p := b.last | throw "quantifier following nothing"
      let (lo,hi,tail) := if isBound then
          let bounds := (String.ofList (xs.takeWhile (· != '}'))).splitOn ","
          let low := (bounds.head?.bind String.toNat?).getD 0
          (low, if bounds.length > 1 then bounds[1]?.bind String.toNat? else some low,(xs.dropWhile (· != '}')).drop 1)
        else (if c == '+' then 1 else 0,if c == '?' then some 1 else none,xs)
      let lazyMode := tail.head? == some '?'
      parseAux n (if lazyMode then tail.drop 1 else tail) {b with last := some (.rep p lo hi lazyMode)} stack groups
    else if c == '[' then
      let neg := xs.head? == some '^'
      let cl := if neg then xs.drop 1 else xs
      let (set,tail) := if cl.head? == some ']' then
          let (v,r) := classEnd (cl.drop 1); (']'::v,r)
        else classEnd cl
      if tail.isEmpty then throw "unterminated [] set"
      let fs := classItems b.flags set
      parseAux n (tail.drop 1) (b.push (.charP fun v => (fs.any (· v)) != neg)) stack groups
    else if c == '\\' then
      let d::tl := xs | throw "illegal \\ at end of pattern"
      if "bBAZzG".toList.contains d then parseAux n tl (b.push (.assertion d)) stack groups
      else if d == 'x' || d == 'u' then
        let len := if d == 'x' then 2 else 4
        let v := (Chrom.Markup.hexNat (tl.take len)).getD 0
        parseAux n (tl.drop len) (b.push (literal b.flags (Char.ofNat v))) stack groups
      else parseAux n tl (b.push (.charP (predicate b.flags d))) stack groups
    else if c == '.' then parseAux n xs (b.push (.charP fun v => b.flags.dotAll || v != '\n')) stack groups
    else if c == '$' || c == '^' then parseAux n xs (b.push (.assertion (if !b.flags.multiline then (if c == '^' then 'A' else 'z') else c))) stack groups
    else parseAux n xs (b.push (literal b.flags c)) stack groups

def parse (s : String) (flags : Flags := {}) := parseAux (s.length+1) s.toList {flags} [] 0

structure Mark where
  pos : Nat
  captures : List (Nat × (Nat × Nat)) := []
  deriving Inhabited

def repeating (f : Mark → List Mark) (hi lo : Nat) (short : Bool) (v : Mark) : List Mark := Id.run do
  let mut layer := [v]
  let mut answers := if lo == 0 then [[v]] else []
  for k in [:hi] do
    let next := (layer.flatMap fun m => (f m).filter (fun t => t.pos > m.pos)).take 256
    if next.isEmpty then break
    if k+1 ≥ lo then answers := next::answers
    layer := next
  return (if short then answers.reverse else answers).flatten

def matchRE (src : Array Char) : Pattern → Mark → List Mark
  | .empty, m => [m]
  | .charP f, m => if let some c := src[m.pos]? then (if f c then [{m with pos:=m.pos+1}] else []) else []
  | .assertion c, m =>
    let prv := if m.pos > 0 then src[m.pos-1]? else none
    let nxt := src[m.pos]?
    let edge := (prv.map word).getD false != (nxt.map word).getD false
    let ok := match c with
      | '^' => m.pos == 0 || prv == some '\n' | '$' => m.pos == src.size || nxt == some '\n'
      | 'A' => m.pos == 0 | 'b' => edge | 'B' => !edge | 'G' => true | _ => m.pos == src.size
    if ok then [m] else []
  | .cat p q, m => (matchRE src p m).flatMap (matchRE src q)
  | .alt p q, m => matchRE src p m ++ matchRE src q m
  | .rep p l h short, m => repeating (matchRE src p) (min (src.size-m.pos) (h.getD src.size)) l short m
  | .group id p, m => (matchRE src p m).map fun out => {out with captures:=(id,m.pos,out.pos)::out.captures}
  | .look neg p, m => if (matchRE src p m).isEmpty == neg then [m] else []

end Chrom.Regex
