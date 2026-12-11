import Cheat.Types
namespace Cheat.ConfigFlow
open Cheat.Types

/-- Source lines are retained on both values and keys for decoder diagnostics. -/
inductive YVal where
  | atom (line : Nat) (value : String) (quoted : Bool)
  | arr (line : Nat) (items : List YVal)
  | obj (line : Nat) (fields : List (Nat × String × YVal))
  | anchor (line : Nat) (name : String) (value : YVal)
  | alias (line : Nat) (name : String)
  deriving Inhabited

def YVal.line : YVal → Nat
  | .atom n .. | .arr n .. | .obj n .. | .anchor n .. | .alias n .. => n

def atLine (n : Nat) (msg : String) : String :=
  "yaml: " ++ (if n == 0 then "" else "line " ++ toString n ++ ": ") ++ msg

def countNL (s : String) := (s.toList.filter (· == '\n')).length
def trimLine (n : Nat) (s : String) : Nat × String :=
  (n + ((s.toList.takeWhile Char.isWhitespace).filter (· == '\n')).length, trim s)

/-- Find a delimiter outside nested collections and quoted strings. -/
def cutRaw (matchDelim : Char → List Char → List Char → Bool) (nested : Bool)
    (lvl : Nat) (q : Option Char) (esc : Bool) (rev : List Char) :
    List Char → String × Option String
  | [] => (String.ofList rev.reverse, none)
  | c :: cs =>
    match q with
    | some qc =>
      let doubled := qc == '\'' && c == qc && !esc && cs.head? == some qc
      let newQ := if !esc && !doubled && qc == c then none else q
      cutRaw matchDelim nested lvl newQ (doubled || (qc == '"' && !esc && c == '\\')) (c :: rev) cs
    | none =>
      if lvl == 0 && matchDelim c rev cs then (String.ofList rev.reverse, some (String.ofList cs))
      else
        let enterQuote := (c == '\'' || c == '"') && (rev.head?.all fun p =>
          p.isWhitespace || ['[','{',',',':'].contains p)
        let lvl' := if nested && (c == '[' || c == '{') then lvl+1
          else if nested && (c == ']' || c == '}') then lvl-1 else lvl
        cutRaw matchDelim nested lvl' (if enterQuote then some c else none) false (c :: rev) cs

def splitKey (s : String) (inFlow : Bool) : String × Option String :=
  cutRaw (fun c prev next => c == ':' && (next.head?.all fun t =>
    t.isWhitespace || (inFlow && [',','[',']','{','}'].contains t)) ||
    (c == ':' && inFlow && (prev.head? == some '"' || prev.head? == some '\'')))
    true 0 none false [] s.toList

def stripComment (s : String) : String :=
  (cutRaw (fun c prev _ => c == '#' && prev.head?.all Char.isWhitespace)
    false 0 none false [] s.toList).1

def commaPieces : Nat → Nat → String → List (Nat × String)
  | 0, _, _ => []
  | fuel+1, n, s =>
    let (piece, rest) := cutRaw (fun c _ _ => c == ',') true 0 none false [] s.toList
    let x := trimLine n piece
    match rest with
    | none => if x.2.isEmpty then [] else [x]
    | some tail => x :: commaPieces fuel (n + countNL piece) tail

def hexDigit (c : Char) : Option Nat :=
  if c >= '0' && c <= '9' then some (c.toNat - 48)
  else if c >= 'A' && c <= 'F' then some (c.toNat - 55)
  else if c >= 'a' && c <= 'f' then some (c.toNat - 87)
  else none

def hexChars (cs : List Char) : Option Nat :=
  cs.foldlM (fun acc c => do let n ← hexDigit c; pure (acc*16+n)) 0

def unescape : Nat → Char → List Char → List Char → Except String String
  | 0, _, _, _ => .error "found unexpected end of stream"
  | _+1, _, [], _ => .error "found unexpected end of stream"
  | k+1, q, c :: cs, acc => do
    if q == '\'' && c == '\'' && cs.head? == some '\'' then
      return ← unescape k q (cs.drop 1) ('\'' :: acc)
    if c == q then
      if !(trim (String.ofList cs)).isEmpty then throw "did not find expected key"
      return String.ofList acc.reverse
    if q == '"' && c == '\\' then
      let some e := cs.head? | throw "found unexpected end of stream"
      let rem := cs.drop 1
      let width := if e == 'x' then 2 else if e == 'u' then 4 else if e == 'U' then 8 else 0
      if width > 0 then
        let digits := rem.take width
        let some val := hexChars digits | throw "did not find expected hexadecimal number"
        if digits.length != width then throw "did not find expected hexadecimal number"
        return ← unescape k q (rem.drop width) (Char.ofNat val :: acc)
      let escs : List (Char × Char) :=
        [('n','\n'),('r','\r'),('t','\t'),('0',Char.ofNat 0),('a',Char.ofNat 7),
         ('b',Char.ofNat 8),('v',Char.ofNat 11),('f',Char.ofNat 12),('e',Char.ofNat 27),
         (' ',' '),('"','"'),('\\','\\'),('/','/'),('_',Char.ofNat 160),
         ('N',Char.ofNat 133),('L',Char.ofNat 8232),('P',Char.ofNat 8233)]
      let some (_, escaped) := escs.find? (fun p => p.1 == e) | throw "found unknown escape character"
      return ← unescape k q rem (escaped :: acc)
    return ← unescape k q cs ((if c == '\n' then ' ' else c) :: acc)

def quoteValue (s : String) (line : Nat) : Except String (String × Bool) := do
  match s.toList with
  | q :: cs =>
    if q == '"' || q == '\'' then
      match unescape (cs.length+1) q cs [] with
      | .ok v => return (v, true)
      | .error msg => throw (atLine (if line == 1 then 0 else line) msg)
    else return (s, false)
  | [] => return ("", false)

def startsAnchor (s : String) : Option (String × String) := do
  if !s.startsWith "&" then none else
    let cs := s.toList.drop 1
    let name := cs.takeWhile (!·.isWhitespace)
    if name.isEmpty then none else some (String.ofList name, trim (String.ofList (cs.drop name.length)))

/-- Identify the innermost unfinished value in a truncated flow collection. -/
def unfinished (stack : List Char) (q : Option Char) (esc : Bool)
    (prev : Option Char) : List Char → List Char
  | [] => stack
  | c :: cs =>
    match q with
    | some ch =>
      let doubled := ch == '\'' && c == ch && !esc && cs.head? == some ch
      let q' := if !esc && !doubled && c == ch then none else q
      unfinished stack q' (doubled || (ch == '"' && !esc && c == '\\')) (some c) cs
    | none =>
      let quoteHere := (c == '"' || c == '\'') && prev.all (fun p => p.isWhitespace || ['[','{',',',':'].contains p)
      let stack' := if c == '[' then ']' :: stack else if c == '{' then '}' :: stack
                    else if stack.head? == some c then stack.drop 1 else stack
      unfinished stack' (if quoteHere then some c else none) false (some c) cs

def scanCollection (line : Nat) (close : Char) (body : List Char) : Except String String := do
  let (s, rest) := cutRaw (fun c _ _ => c == close) true 0 none false [] body
  let some r := rest | do
    let last := (trim s).toList.getLast?
    let emptyNode := last.all fun c => [',','[','{',':'].contains c
    let want := ((unfinished [close] none false none body).head?).getD close
    let msg := if emptyNode then "did not find expected node content"
      else "did not find expected ',' or '" ++ String.singleton want ++ "'"
    throw (atLine (if emptyNode then line+countNL s else max 1 (line-1)) msg)
  if !(trim r).isEmpty then throw (atLine (line-1) "did not find expected key")
  return s

def flow : Nat → Nat → String → Except String YVal
  | 0, n, _ => .error (atLine n "exceeded maximum nesting depth")
  | fuel+1, n, src => do
    let (n,s) := trimLine n src
    let cs := s.toList
    match cs with
    | '[' :: body =>
      let inside ← scanCollection n ']' body
      let pieces := commaPieces (inside.length+1) n inside
      let items ← pieces.mapM fun (ln,v) => do
        if v.isEmpty then throw (atLine (ln-1) "did not find expected node content")
        let (key, rest) := splitKey v true
        if let some tail := rest then
          let (name, _) ← quoteValue (trim key) ln
          let y ← flow fuel (ln+countNL key) tail
          return YVal.obj ln [(ln, name, y)]
        flow fuel ln v
      return .arr n items
    | '{' :: body =>
      let inside ← scanCollection n '}' body
      let fields ← (commaPieces (inside.length+1) n inside).mapM fun (ln,v) => do
        if v.isEmpty then throw (atLine (ln-1) "did not find expected node content")
        let (key,rest) := splitKey v true
        let (name,_) ← quoteValue (trim key) ln
        let y ← flow fuel (ln + countNL key) (rest.getD "")
        return (ln,name,y)
      return .obj n fields
    | ']' :: _ | '}' :: _ | ',' :: _ =>
      throw (atLine (n-1) "did not find expected node content")
    | '*' :: rest => return .alias n (String.ofList rest)
    | '@' :: _ | '\u0060' :: _ =>
      throw (atLine (n-1) "found character that cannot start any token")
    | _ =>
      if let some (a,rest) := startsAnchor s then return .anchor n a (← flow fuel n rest)
      if s.startsWith "!!str " then
        let (v,_) ← quoteValue (trim (String.ofList (cs.drop 5))) n
        return .atom n v true
      let (v,quoted) ← quoteValue s n
      return .atom n (if quoted then v else v.replace "\n" " ") quoted

end Cheat.ConfigFlow
