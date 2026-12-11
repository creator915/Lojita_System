import Mill.Types
namespace Mill.Regex

abbrev CS := List Char
structure Cursor where
  pos : Nat := 0
  groups : List (Nat × String) := []
  deriving Inhabited
abbrev Input := Array Char
abbrev Pattern := Input → Cursor → List Cursor
def pass : Pattern := fun _ c => [c]
def seqP (f g : Pattern) : Pattern := fun s c => (f s c).flatMap (g s)
def grab (s : Input) (a b : Nat) := String.ofList (s.extract a b).toList
def group (p : Pattern) (n : Nat) : Pattern := fun s c =>
  (p s c).map fun d => {d with groups := (n,grab s c.pos d.pos)::d.groups}
def many (p : Pattern) (lo hi : Nat) (lazyQ : Bool) : Pattern := fun s c => Id.run do
  let mut front := [c]
  let mut out := if lo == 0 then [c] else []
  for i in [1:min (s.size+2) (hi+1)] do
    front := ((front.flatMap (p s)).filter (·.pos > c.pos)).eraseDupsBy (fun a b => a.pos == b.pos)
    if front.isEmpty then break
    if i >= lo then out := if lazyQ then out ++ front else front ++ out
  return out

def word (c : Char) := c.isAlphanum || c == '_'
def esc (e c : Char) : Bool :=
  match e with
  | 'd' => c.isDigit
  | 'D' => !c.isDigit
  | 'w' => word c
  | 'W' => !word c
  | 's' => c.isWhitespace
  | 'S' => !c.isWhitespace
  | 'n' => c == '\n'
  | 't' => c == '\t'
  | 'r' => c == '\r'
  | _ => e == c

def cls (ic : Bool) (cs : CS) (c : Char) : Bool :=
  match cs with
  | [] => false
  | '\\'::e::rest => esc e c || cls ic rest c
  | a::'-'::b::rest =>
    let hit := fun (x : Char) => a <= x && x <= b
    hit c || (ic && (hit c.toLower || hit c.toUpper)) || cls ic rest c
  | e::rest => c == e || (ic && c.toLower == e.toLower) || cls ic rest c

def one (pred : Char → Bool) : Pattern := fun s c =>
  if s[c.pos]?.any pred then [{c with pos := c.pos+1}] else []
def anchor (pred : Input → Nat → Bool) : Pattern := fun s c => if pred s c.pos then [c] else []
def border (s : Input) (i : Nat) :=
  (i != 0 && s[i-1]?.any word) != s[i]?.any word

def factor (ic : Bool) : CS → Pattern × CS
  | [] => (pass,[])
  | '^'::cs => (anchor (fun _ i => i == 0),cs)
  | '$'::cs => (anchor (fun s i => i == s.size),cs)
  | '.'::cs => (one (· != '\n'),cs)
  | '\\'::e::cs =>
    let p := match e with
      | 'b' => anchor border
      | 'B' => anchor fun s i => !border s i
      | _ => one (esc e)
    (p,cs)
  | '['::cs =>
    let neg := cs.head? == some '^'
    let inner := (if neg then cs.drop 1 else cs).takeWhile (· != ']')
    (one (fun c => cls ic inner c != neg), (cs.dropWhile (· != ']')).drop 1)
  | e::cs => (one (fun c => c == e || (ic && c.toLower == e.toLower)),cs)
def quant (p : Pattern) (cs : CS) : Pattern × CS := Id.run do
  let big := 1000000000
  let (lo,hi,rest) ← match cs with
    | '?'::r => pure (0,1,r)
    | '*'::r => pure (0,big,r)
    | '+'::r => pure (1,big,r)
    | '{'::r => do
      let nums := (String.ofList (r.takeWhile (· != '}'))).splitOn ","
      let some n := (nums.headD "").toNat? | return (p,cs)
      pure (n,((nums[1]?).getD (toString n)).toNat?.getD big,(r.dropWhile (· != '}')).drop 1)
    | _ => return (p,cs)
  if rest.head? == some '?' then return (many p lo hi true, rest.drop 1)
  return (many p lo hi false, rest)

def compileSeq (fuel : Nat) (ic : Bool) (cs : CS) (idx : Nat) : Pattern × CS × Nat :=
  match fuel with
  | 0 => (pass,[],idx)
  | n+1 => Id.run do
    let mut rest := cs
    let mut index := idx
    let mut acc := pass
    let mut bars : List Pattern := []
    for _ in [:cs.length] do
      match rest with
      | [] => break
      | ')'::r => rest := r; break
      | '|'::r =>
        bars := acc::bars
        acc := pass
        rest := r
      | _ =>
        let (p,r,j) := match rest with
          | '('::'?'::':'::r => compileSeq n ic r index
          | '('::r =>
            let (q,t,j) := compileSeq n ic r (index+1)
            (group q index,t,j)
          | _ =>
            let (q,t) := factor ic rest
            (q,t,index)
        index := j
        let (q,t) := quant p r
        rest := t
        acc := seqP acc q
    let alts := (acc::bars).reverse
    return ((fun s c => alts.flatMap fun q => q s c),rest,index)

def compile (pat : String) : Pattern :=
  let qi := pat.startsWith "\"" && pat.endsWith "\"i"
  let t := if qi then ((pat.drop 1).dropEnd 2).toString
    else if pat.length > 1 && pat.startsWith "\"" && pat.endsWith "\"" then ((pat.drop 1).dropEnd 1).toString else pat
  let t := t.replace "[[:digit:]]" "\\d" |>.replace "[[:space:]]" "\\s" |>.replace "[[:alpha:]]" "[A-Za-z]" |>.replace "[[:alnum:]]" "[A-Za-z0-9]"
  let ic := t.contains "(?i)" || qi
  (compileSeq (t.length+1) ic (t.replace "(?i)" "").toList 1).1
def search (p : Pattern) (s : Input) (start : Nat) : Option (Nat × Cursor) := Id.run do
  for i in [start:s.size+1] do
    if let some r := (p s {pos := i}).head? then return some (i,r)
  return none
def «matches» (pat s : String) : Bool := (search (compile pat) s.toList.toArray 0).isSome
def cap (s : Input) (i : Nat) (r : Cursor) : List String :=
  grab s i r.pos :: (List.range 9).map fun j => (r.groups.lookup (j+1)).getD ""
def captures (pat str : String) : List String :=
  let s := str.toList.toArray
  match search (compile pat) s 0 with
  | none => []
  | some (i,r) => cap s i r
def interpolate (repl : String) (caps : List String) : String := Id.run do
  let mut out := ""
  let mut bs := false
  for c in repl.toList do
    if bs then
      bs := false
      out := if c.isDigit then out ++ caps[c.toNat-48]?.getD "" else (out.push '\\').push c
    else if c == '\\' then bs := true
    else out := out.push c
  return if bs then out.push '\\' else out
def replace (pat repl str : String) (all : Bool := true) : String := Id.run do
  let s := str.toList.toArray
  let p := compile pat
  let mut out := ""
  let mut prev := 0
  let mut start := 0
  for _ in [:s.size+1] do
    let some (i,r) := search p s start | break
    start := max (i+1) r.pos
    if prev == i && prev == r.pos && i > 0 then continue
    out := out ++ grab s prev i ++ interpolate repl (cap s i r)
    prev := r.pos
    if !all then break
  return out ++ grab s prev s.size
def split (pat str : String) : List String := (replace pat "\x01" str).splitOn "\x01"

end Mill.Regex
