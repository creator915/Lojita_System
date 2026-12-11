import Std
namespace Ag.OtherYaml

-- A small data model for the block and flow collections used by project, rule,
-- test and snapshot files. Keep unquoted numbers as text (including byte offsets).
inductive Val where
  | atom (s : String)
  | arr (xs : List Val)
  | obj (kv : List (String × Val))
  | nil
  deriving Inhabited

def Val.pairs : Val → List (String × Val)
  | .obj kv => kv
  | _ => []

def Val.items : Val → List Val
  | .arr xs => xs
  | _ => []

def Val.field? (v : Val) (k : String) : Option Val := (v.pairs.lookup k)
def Val.field (v : Val) (k : String) : Val := (v.field? k).getD .nil
def Val.str (v : Val) (d := "") : String := match v with | .atom s => s | _ => d
def Val.get (v : Val) (k : String) (d := "") : String := (v.field k).str d
def Val.has (v : Val) (k : String) : Bool := (v.field? k).isSome
def Val.strings (v : Val) : List String := v.items.map (fun x => x.str)

def trim (s : String) := s.trimAscii.toString
def left (s : String) := s.trimAsciiStart.toString
def right (s : String) := s.trimAsciiEnd.toString
def spaces (n : Nat) := String.ofList (List.replicate n ' ')
def indent (s : String) := (s.toList.takeWhile (· == ' ')).length

def hexNat? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if c.toLower >= 'a' && c.toLower <= 'f' then some (c.toLower.toNat - 87)
  else none

def unescape : List Char → List Char
  | '\\' :: 'u' :: a :: b :: c :: d :: xs =>
    let n := do return (((← hexNat? a) * 16 + (← hexNat? b)) * 16 + (← hexNat? c)) * 16 + (← hexNat? d)
    (n.map Char.ofNat).getD '?' :: unescape xs
  | '\\' :: c :: xs =>
    (match c with | 'n' => '\n' | 'r' => '\r' | 't' => '\t' | 'b' => Char.ofNat 8
                  | 'f' => Char.ofNat 12 | '0' => Char.ofNat 0 | a => a) :: unescape xs
  | c :: xs => c :: unescape xs
  | [] => []

def quoted (s : String) : String :=
  if s.startsWith "\"" && s.endsWith "\"" && s.length ≥ 2 then
    String.ofList (unescape ((s.drop 1).dropEnd 1).toString.toList)
  else if s.startsWith "'" && s.endsWith "'" && s.length ≥ 2 then
    ((s.drop 1).dropEnd 1).toString.replace "''" "'"
  else s

def escape (s : String) : String :=
  let b := s.replace "\\" "\\\\"
  "\"" ++ ((((b.replace "\"" "\\\"").replace "\n" "\\n").replace "\r" "\\r").replace "\t" "\\t") ++ "\""

-- The scanner splits at delimiters only outside quotes and nested flow nodes.
def splitOnTop (c : Char) (cs : List Char) (depth : Nat) (q : Char) (esc : Bool)
    (buf : List Char) (out : List String) : List String := match cs with
  | [] => (String.ofList buf.reverse :: out).reverse
  | x :: xs =>
    if esc then splitOnTop c xs depth q false (x::buf) out
    else if q != '\x00' then
      splitOnTop c xs depth (if x == q then '\x00' else q) (q == '"' && x == '\\') (x::buf) out
    else if x == c && depth == 0 then splitOnTop c xs depth q false [] (String.ofList buf.reverse :: out)
    else
      let d := if x == '[' || x == '{' then depth + 1 else if x == ']' || x == '}' then depth - 1 else depth
      let q' := if x == '\'' || x == '"' then x else q
      splitOnTop c xs d q' false (x::buf) out

def pieces (c : Char) (s : String) := splitOnTop c s.toList 0 '\x00' false [] []

def noComment (s : String) : String :=
  -- A YAML comment requires whitespace before the '#'.
  let ps := pieces '#' s
  let start := ps.headD ""
  if ps.length ≤ 1 then s else
    ((ps.drop 1).foldl (fun (acc : String × Bool) p =>
      if acc.2 || acc.1.isEmpty || acc.1.endsWith " " || acc.1.endsWith "\t"
      then (acc.1, true) else (acc.1 ++ "#" ++ p, false)) (start,false)).1

def flow : Nat → String → Val
  | 0, s => .atom s
  | n+1, src =>
    let s := trim src
    if s.startsWith "{" && s.endsWith "}" then
      let inner := ((s.drop 1).dropEnd 1).toString
      .obj (((pieces ',' inner).filter (fun x => trim x != "")).map fun fld =>
        let vs := pieces ':' fld
        (quoted (trim (vs.headD "")), flow n (String.intercalate ":" (vs.drop 1))))
    else if s.startsWith "[" && s.endsWith "]" then
      let inner := ((s.drop 1).dropEnd 1).toString
      .arr (((pieces ',' inner).filter (fun x => trim x != "")).map (flow n))
    else if s == "" || s == "~" || s == "null" then .nil
    else .atom (quoted s)

def lines (s : String) : List String :=
  let ls := (s.replace "\r\n" "\n").splitOn "\n"
  if s.endsWith "\n" then ls.dropLast else ls

def docParts (s : String) : List String := Id.run do
  let mut parts : List String := []
  let mut buf : List String := []
  for l in lines s do
    if l == "---" || l == "..." then
      if !buf.isEmpty then parts := (String.intercalate "\n" buf.reverse ++ "\n") :: parts
      buf := []
    else buf := l :: buf
  if !buf.isEmpty || parts.isEmpty then parts := (String.intercalate "\n" buf.reverse ++ "\n") :: parts
  return parts.reverse

def isDash (s : String) := s == "-" || s.startsWith "- "
def blank (s : String) := trim s == "" || (left s).startsWith "#"

-- Group direct subnodes, keeping blank lines inside block scalars.
def groups (ls : List String) (starts : String → Bool) : List (List String) :=
  let result := ls.foldl (fun (p : List String × List (List String)) line =>
    if starts line && !p.1.isEmpty then ([line], p.1.reverse :: p.2)
    else (line :: p.1,p.2)) ([],[])
  ((if result.1.isEmpty then result.2 else result.1.reverse :: result.2)).reverse

def splitKey? (s : String) : Option (String × String) := do
  let ps := pieces ':' s
  let rec pick (buf : String) : List String → Option (String × String)
    | [] => none
    | x :: xs =>
      if x.isEmpty || x.startsWith " " || x.startsWith "\t" then
        some (quoted (trim buf), trim (String.intercalate ":" (x::xs)))
      else pick (buf ++ ":" ++ x) xs
  pick (← ps.head?) (ps.drop 1)

def blockValue (kind : String) (ls : List String) : String :=
  let nonempty := ls.filter (fun l => trim l != "")
  let base := (nonempty.map indent).min?.getD 0
  let ls := ls.map (fun l => (l.drop base).toString)
  let ls' := if kind.endsWith "+" then ls else (ls.reverse.dropWhile (· == "")).reverse
  let sep := if kind.startsWith ">" then " " else "\n"
  String.intercalate sep ls' ++ (if kind.endsWith "-" || ls'.isEmpty then "" else "\n")

def isBlock (s : String) := ["|","|-","|+",">",">-",">+"].contains s

def block : Nat → List String → Val
  | 0, _ => .nil
  | n+1, raw =>
    let ls := raw.dropWhile blank
    let ln := ls.headD ""
    let d := indent ln
    let s := trim (noComment ln)
    if ls.isEmpty then .nil
    else if isDash s then
      let gs := groups ls (fun l => indent l == d && isDash (trim l))
      .arr (gs.map fun g =>
        let first := trim (((left (g.headD "")).drop 1).toString)
        let more := g.drop 1
        if isBlock first then .atom (blockValue first more)
        else if first.isEmpty then block n more
        else block n ((spaces (d+2) ++ first) :: more))
    else if isBlock s then .atom (blockValue s (ls.drop 1))
    else if s.startsWith "{" || s.startsWith "[" then flow 80 (String.intercalate " " (ls.map noComment))
    else if (splitKey? s).isSome || s.startsWith "? " then
      let gs := groups ls (fun l => indent l == d && !blank l && !isDash (trim l) && !(trim l).startsWith ": ")
      .obj (gs.filterMap fun g => Id.run do
        let line := trim (noComment (g.headD ""))
        if line.startsWith "? " then
          let more := g.drop 1
          let keyLines := more.takeWhile (fun l => !(indent l == d && (left l).startsWith ": "))
          let ks := (line.drop 2).toString
          let k := if isBlock ks then blockValue ks keyLines else quoted ks
          let rest := more.drop keyLines.length
          let first := trim (((left (rest.headD "")).drop 1).toString)
          return some (k,block n ((spaces (d+2) ++ first)::rest.drop 1))
        else
          let some (k, v) := splitKey? line | return none
          let more := g.drop 1
          if isBlock v then return some (k,.atom (blockValue v more))
          if v == "" then return some (k,block n more)
          if v.startsWith "[" || v.startsWith "{" then return some (k,flow 80 (String.intercalate " " (v :: more.map noComment)))
          return some (k,flow 80 v))
    else flow 80 s

def parse (s : String) := block 100 (lines s)

end Ag.OtherYaml
