import Yq.Types
namespace Yq.Yaml

open Yq.Types

private abbrev Chars := List Char

private def chars (s : String) := s.toList
private def str (s : Chars) := String.ofList s
private def wsp (c : Char) : Bool := c == ' ' || c == '\t'
private def space (n : Nat) := str (List.replicate n ' ')
private def lf (n : Nat) := str (List.replicate n '\n')
private def trimL (s : String) := str ((chars s).dropWhile wsp)
private def trimR (s : String) := str ((chars s).reverse.dropWhile wsp).reverse
private def trim (s : String) := trimL (trimR s)
private def dropLF (s : String) := str ((chars s).reverse.dropWhile (· == '\n')).reverse

private structure Row where
  raw : String
  num : Nat
  brk : Bool := true
  ending : String := "\n"
  offset : Nat := 0
  deriving Inhabited

private def Row.ind (r : Row) := ((chars r.raw).takeWhile (· == ' ')).length
private def Row.body (r : Row) := str ((chars r.raw).dropWhile (· == ' '))
private def Row.blank (r : Row) := (chars r.raw).all wsp
private def Row.note (r : Row) := (trimL r.raw).startsWith "#"
private def Row.skippable (r : Row) := r.blank || r.note

private def rowsAux : Chars → Nat → Chars → List Row → List Row
  | [], n, line, rs =>
    if line.isEmpty then rs.reverse else (⟨str line.reverse,n,false,"",0⟩ :: rs).reverse
  | '\r' :: '\n' :: cs, n, line, rs => rowsAux cs (n+1) [] (⟨str line.reverse,n,true,"\r\n",0⟩ :: rs)
  | '\r' :: cs, n, line, rs => rowsAux cs (n+1) [] (⟨str line.reverse,n,true,"\r",0⟩ :: rs)
  | '\n' :: cs, n, line, rs => rowsAux cs (n+1) [] (⟨str line.reverse,n,true,"\n",0⟩ :: rs)
  | c :: cs, n, line, rs => rowsAux cs n (c::line) rs

private def rows (input : String) :=
  let cs := chars input
  rowsAux (if cs.head? == some '\uFEFF' then cs.drop 1 else cs) 1 [] []

private def uncomment (s : String) : String :=
  let cs := (chars s).dropWhile wsp
  -- The comment operator strips exactly "# ", not a bare hash.
  match cs with
  | '#' :: ' ' :: tail => str tail
  | _ => str cs

private def comments (rs : List Row) : String :=
  let part := (((rs.dropWhile Row.blank).reverse).dropWhile Row.blank).reverse
  String.intercalate "\n" (part.map fun r => if r.blank then "" else uncomment r.raw)

private def plusComment (a b : String) : String :=
  if a == "" then b else if b == "" then a else a ++ "\n" ++ b

private def marker (word : String) (r : Row) : Bool :=
  r.raw.startsWith word && (match (chars r.raw).drop 3 with
    | [] => true
    | c :: _ => wsp c)

private def hyphen : Chars → Bool
  | '-' :: cs => cs.isEmpty || cs.head?.any wsp
  | _ => false

private def indicatorEnd : Chars → Bool
  | [] => true
  | c :: _ => wsp c

-- Locate a top-level delimiter without treating punctuation embedded in a plain word
-- (e.g. the quote in O'Brien or the hash in an URL) as syntax.
private inductive ScanMode | comment | colon
private def scanDelim (mode : ScanMode) : Chars → Nat → Option Char → Bool → Bool → Nat → Option Nat
  | [], _, _, _, _, _ => none
  | '\'' :: '\'' :: tail, depth, some '\'', _, _, i =>
      scanDelim mode tail depth (some '\'') false false (i+2)
  | '\\' :: _ :: tail, depth, some '"', _, _, i =>
      scanDelim mode tail depth (some '"') false false (i+2)
  | c :: cs, depth, some '&', _, _, i =>
    if wsp c then scanDelim mode cs depth none true true (i+1)
    else if depth > 0 && (c == ',' || c == ']' || c == '}') then
      scanDelim mode cs (if c == ',' then depth else depth-1) none (c == ',') false (i+1)
    else scanDelim mode cs depth (some '&') false false (i+1)
  | c :: cs, depth, some q, _, _, i =>
      scanDelim mode cs depth (if c == q then none else some q) false false (i+1)
  | c :: cs, depth, none, start, sep, i =>
    if c == '#' && sep then
      match mode with | .comment => some i | .colon => none
    else if depth == 0 && c == ':' && indicatorEnd cs then
      match mode with
      | .colon => some i
      | .comment => scanDelim mode cs depth none true false (i+1)
    else
      let boundary := start || (depth > 0 && sep)
      let q := if boundary && (c == '\'' || c == '"') then some c
        else if boundary && (c == '!' || c == '&') then some '&' else none
      let opens := boundary && (c == '[' || c == '{')
      let closes := depth > 0 && (c == ']' || c == '}')
      let newDepth := if opens then depth+1 else if closes then depth-1 else depth
      let newStart := opens || (newDepth > 0 && (c == ',' || c == ':')) ||
        (start && wsp c) || (start && (c == '-' || c == '?') && indicatorEnd cs)
      scanDelim mode cs newDepth q newStart (wsp c) (i+1)

private def splitComment (s : String) : String × String :=
  let cs := chars s
  match scanDelim .comment cs 0 none true true 0 with
  | none => (trimR s, "")
  | some i => (trimR (str (cs.take i)), uncomment (str (cs.drop i)))

private def colonAt (s : String) := scanDelim .colon (chars s) 0 none true true 0

private def shortTag (s : String) :=
  if s.startsWith "!<tag:yaml.org,2002:" && s.endsWith ">" then
    "!!" ++ str (((chars s).drop 20).dropLast)
  else if s.startsWith "!<" && s.endsWith ">" then str (((chars s).drop 2).dropLast)
  else s

private structure Props where
  tag : String := ""
  anchor : String := ""
  deriving Inhabited

private def delimFlow (c : Char) := c == ',' || c == '[' || c == ']' || c == '{' || c == '}'
private def wordChar (c : Char) := !c.isWhitespace && !delimFlow c

private def propsAux : Nat → Chars → Props → Props × Chars
  | 0, cs, p => (p, cs)
  | n+1, cs, p =>
    match cs with
    | c :: tail =>
      if c == '!' || c == '&' then
        let len := match c, tail with
          | '!', '<' :: rest => 2 + (rest.takeWhile (· != '>')).length
          | _, _ => (tail.takeWhile wordChar).length
        let word := str (tail.take len)
        let next := (tail.drop len).dropWhile Char.isWhitespace
        let p' := if c == '!' then { p with tag := shortTag ("!" ++ word) } else { p with anchor := word }
        propsAux n next p'
      else (p, cs)
    | [] => (p, [])
private def readProps (cs : Chars) : Props × Chars :=
  if cs.head?.any (fun c => c == '!' || c == '&') then propsAux (cs.length+1) cs {} else ({},cs)

private def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat) else
  if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else
  if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10) else none
private def hexNum (xs : Chars) : Option Nat := xs.foldlM (fun n c => do
  let d ← hexDigit c
  pure (n*16+d)) 0

private def escapeChar : Char → Option Char
  | '0' => some (Char.ofNat 0)
  | 'a' => some (Char.ofNat 7)
  | 'b' => some (Char.ofNat 8)
  | 't' | '\t' => some '\t'
  | 'n' => some '\n'
  | 'v' => some (Char.ofNat 11)
  | 'f' => some (Char.ofNat 12)
  | 'r' => some '\r'
  | 'e' => some (Char.ofNat 27)
  | ' ' => some ' '
  | '"' => some '"'
  | '/' => some '/'
  | '\\' => some '\\'
  | 'N' => some (Char.ofNat 133)
  | '_' => some (Char.ofNat 160)
  | 'L' => some (Char.ofNat 8232)
  | 'P' => some (Char.ofNat 8233)
  | _ => none

private def foldWhite (cs : Chars) : Chars × Chars :=
  let white := cs.takeWhile Char.isWhitespace
  let nl := (white.filter (· == '\n')).length
  (if nl == 0 then white else if nl == 1 then [' '] else List.replicate (nl-1) '\n',
   cs.drop white.length)

-- Retain the failing suffix for scanner diagnostics, not just the reason.
private def quoted (q : Char) : Nat → Chars → Chars → Except (Chars × String) (String × Chars)
  | 0, cs, _ => .error (cs,"found unexpected end of stream")
  | _, [], _ => .error ([],"found unexpected end of stream")
  | n+1, c :: cs, acc => do
    if c == q then
      if q == '\'' && cs.head? == some '\'' then quoted q n (cs.drop 1) ('\'' :: acc)
      else pure (str acc.reverse, cs)
    else if q == '"' && c == '\\' then
      match cs with
      | [] => throw ([],"found unexpected end of stream")
      | e :: tail =>
        if e == '\n' then
          let white := tail.takeWhile Char.isWhitespace
          let more := white.filter (· == '\n')
          quoted q n (tail.drop white.length) (more ++ acc)
        else if e == 'x' || e == 'u' || e == 'U' then
          let w := if e == 'x' then 2 else if e == 'u' then 4 else 8
          let some code := hexNum (tail.take w) |
            throw (tail.dropWhile (fun k => (hexDigit k).isSome),"did not find expected hexdecimal number")
          if tail.length < w then throw ([],"did not find expected hexdecimal number")
          if code > 0x10ffff || (code >= 0xd800 && code <= 0xdfff) then
            throw (tail,"found invalid Unicode character escape code")
          quoted q n (tail.drop w) (Char.ofNat code :: acc)
        else
          let some v := escapeChar e | throw (cs,"found unknown escape character")
          quoted q n tail (v :: acc)
    else if c.isWhitespace then
      let (pfx, rest) := foldWhite (c :: cs)
      quoted q n rest (pfx.reverse ++ acc)
    else quoted q n cs (c :: acc)


-- Resolve scalar tags while retaining the spelling used in the input.
private def digits (ok : Char → Bool) (cs : Chars) := !cs.isEmpty && cs.all ok
private def decimal (s : String) := digits Char.isDigit (chars s)
private def floatWord (cs : Chars) : Bool := Id.run do
  let s := (str cs).toLower
  if s == ".inf" || s == ".nan" then return true
  let (m, expOK) := match s.splitOn "e" with
    | [v] => (v, true)
    | [v, e] => (v, decimal (if e.startsWith "+" || e.startsWith "-" then str ((chars e).drop 1) else e))
    | _ => ("", false)
  if !expOK then return false
  match m.splitOn "." with
  | [v] => return s.contains 'e' && decimal v
  | [a,b] => return (a != "" || b != "") && (chars a).all Char.isDigit && (chars b).all Char.isDigit
  | _ => return false

private def oneTwo (s : String) (bound : Nat) :=
  decimal s && s.length <= 2 && s.toNat?.any (· <= bound)

private def clockWord (s : String) : Bool := Id.run do
  let cs := chars s
  let base := cs.takeWhile (fun c => !['Z','+','-'].contains c)
  let zone := str (cs.drop base.length)
  if zone != "" && zone != "Z" then
    let [h,m] := (str ((chars zone).drop 1)).splitOn ":" | return false
    if h.length != 2 || !oneTwo h 23 || m.length != 2 || !oneTwo m 59 then return false
  let [h,m,ss] := (str base).splitOn ":" | return false
  if !oneTwo h 23 || !oneTwo m 59 then return false
  match ss.splitOn "." with
  | [sec] => return oneTwo sec 59
  | [sec,frac] => return oneTwo sec 59 && decimal frac
  | _ => return false

private def dateWord (s : String) : Bool := Id.run do
  let cs := chars s
  let d := cs.takeWhile fun c => c != 'T' && c != 't' && c != ' '
  let [y,m,n] := (str d).splitOn "-" | return false
  if y.length != 4 || !oneTwo m 12 || !oneTwo n 31 then return false
  let some yr := y.toNat? | return false
  let mo := m.toNat?.getD 0
  let day := n.toNat?.getD 0
  let maxDay := if mo == 2 then
      if yr % 4 == 0 && (yr % 100 != 0 || yr % 400 == 0) then 29 else 28
    else if [4,6,9,11].contains mo then 30 else 31
  if mo == 0 || day == 0 || day > maxDay then return false
  match cs.drop d.length with
  | [] => return true
  | _ :: t => return clockWord (str t)

private def scalarTag (s : String) : String :=
  if ["", "~", "null", "Null", "NULL"].contains s then "!!null"
  else if ["true","True","TRUE","false","False","FALSE"].contains s then "!!bool"
  else if s == "<<" then "!!merge"
  else if dateWord s then "!!timestamp"
  else
    let raw := chars s
    let unsigned := if raw.head? == some '+' || raw.head? == some '-' then raw.drop 1 else raw
    let cs := unsigned.filter (· != '_')
    let ss := str cs
    if !unsigned.head?.any (fun c => c.isDigit || c == '.') then "!!str"
    else if digits Char.isDigit cs ||
       (ss.startsWith "0x" && digits (fun c => (hexDigit c).isSome) (cs.drop 2)) ||
       (ss.startsWith "0o" && digits (fun c => c >= '0' && c <= '7') (cs.drop 2)) ||
       (ss.startsWith "0b" && digits (fun c => c == '0' || c == '1') (cs.drop 2)) then "!!int"
    else if floatWord cs then "!!float" else "!!str"

private def applyProps (p : Props) (v : Val) (row col : Nat) :=
  v.withAnn {v.ann with
    row := row, col := col
    tag := if p.tag == "" || p.tag == "!" then v.ann.tag else p.tag
    style := if p.tag != "" && p.tag != "!" && v.ann.style == "" then "tagged" else v.ann.style
    anchor := if p.anchor == "" then v.ann.anchor else p.anchor}

private def withHead (v : Val) (note : String) :=
  v.withAnn {v.ann with head := plusComment note v.ann.head}
private def withLine (v : Val) (note : String) :=
  v.withAnn {v.ann with line := plusComment v.ann.line note}
private def withFoot (v : Val) (note : String) :=
  v.withAnn {v.ann with foot := plusComment v.ann.foot note}

private structure Cur where
  cs : Chars
  row : Nat
  col : Nat

private def Cur.drop (b : Cur) (n : Nat) : Cur :=
  let p := (b.cs.take n).foldl (fun (pos : Nat × Nat) c =>
      if c == '\n' then (pos.1+1, 1) else (pos.1, pos.2+1)) (b.row,b.col)
  ⟨b.cs.drop n,p.1,p.2⟩

private def Cur.resume (b : Cur) (cs : Chars) := b.drop (b.cs.length - cs.length)
private def Cur.ws (b : Cur) := b.drop (b.cs.takeWhile Char.isWhitespace).length
private def Cur.begins (b : Cur) (c : Char) := b.cs.head? == some c

private def skipNotes : Nat → Cur → String → Cur × String
  | 0, b, note => (b.ws,note)
  | n+1, b, note =>
    let a := b.ws
    if a.begins '#' then
      let line := a.cs.takeWhile (· != '\n')
      skipNotes n (a.drop line.length) (plusComment note (uncomment (str line)))
    else (a,note)

private def flowGap (b : Cur) :=
  let a := b.ws
  if a.begins '#' then skipNotes (a.cs.length+1) a "" else (a,"")

private def flowColon (cs : Chars) : Bool :=
  match cs with
  | [] => true
  | c :: _ => c.isWhitespace || delimFlow c

private def plainLen (flow : Bool) : Chars → Bool → Nat
  | [], _ => 0
  | c :: cs, sep =>
    if (c == '#' && sep) || (flow && (delimFlow c || (c == ':' && flowColon cs))) ||
       (!flow && c == '\n') then 0
    else plainLen flow cs c.isWhitespace + 1

private def foldFlow : Nat → Chars → Chars
  | 0, _ | _, [] => []
  | n+1, c :: cs =>
    if c.isWhitespace then
      let (pre, rest) := foldWhite (c :: cs)
      if rest.isEmpty then [] else pre ++ foldFlow n rest
    else c :: foldFlow n cs

private def position (row col : Nat) :=
  "line " ++ toString row ++ (if col <= 1 then "" else ", column " ++ toString col)

private def sourceError (row col : Nat) (msg : String) :=
  "yaml: " ++ position row col ++ ": " ++ msg

private def badToken (row col : Nat) :=
  "yaml: while scanning for the next token at " ++ position row col ++
    ": found character that cannot start any token"

-- The decoder prints parser-event problem marks differently from scanner
-- marks. At a stream-end token the problem mark is at the next line start.
private def parseProblem (ctx : String) (row col : Nat) (msg : String) :=
  "yaml: while parsing " ++ ctx ++ " at <unknown position>: " ++
    position (max 1 (row-1)) col ++ ": " ++ msg

private def flowProblem (map : Bool) (b : Cur) (msg : String) :=
  let ctx := if map then "a flow mapping" else "a flow sequence"
  let eof := b.cs.isEmpty
  parseProblem ctx (if eof && b.col != 1 then b.row+1 else b.row) (if eof then 1 else b.col) msg

private abbrev FRes := Except String (Val × Cur)
private abbrev FParse := Cur → FRes

private def readAtom (flow : Bool) (b : Cur) : FRes := do
  match b.cs with
  | [] => pure (emptyV,b)
  | c :: tail =>
    if c == '\'' || c == '"' then
      match quoted c (tail.length+1) tail [] with
      | .ok (s,rest) =>
        pure (.scalar s {style := if c == '"' then "double" else "single"}, b.resume rest)
      | .error (suffix,reason) =>
        let problem := b.resume suffix
        throw ("yaml: while scanning a quoted scalar at " ++ position b.row b.col ++ ": " ++
          position problem.row problem.col ++ ": " ++ reason)
    else if c == '*' then
      let name := tail.takeWhile wordChar
      if name.isEmpty then throw "did not find expected alphabetic or numeric character"
      pure (.scalar (str name) {alias := str name}, b.drop (name.length+1))
    else
      let n := plainLen flow b.cs true
      if n == 0 || ",]}@%\u0060".toList.contains c || c == '\t' then
        throw (badToken b.row b.col)
      let s := str (foldFlow (n+1) (b.cs.take n))
      let tag := scalarTag s
      pure (.scalar s {tag := if tag == "!!str" then "" else tag}, b.drop n)

private def flowPair (sub : FParse) (b : Cur) : Except String (Val × Option Val × Cur) := do
  let a := if b.begins '?' && indicatorEnd (b.cs.drop 1) then (b.drop 1).ws else b
  let (k, e) ← if a.begins ':' && flowColon (a.cs.drop 1) then pure (emptyV,a) else sub a
  let (c, knote) := flowGap e
  if c.begins ':' then
    let (d, hn) := flowGap (c.drop 1)
    if d.cs.isEmpty || d.begins '}' || d.begins ']' || d.begins ',' then
      pure (withLine k knote, some (withHead (applyProps {} emptyV d.row d.col) hn), d)
    else
      let (v, t) ← sub d
      pure (withLine k knote, some (withHead v hn), t)
  else pure (withLine k knote, none, c)

private def afterComma (b : Cur) : Cur × String :=
  let a := b.drop (b.cs.takeWhile wsp).length
  if a.begins '#' then
    let cs := a.cs.takeWhile (· != '\n')
    (a.drop cs.length, uncomment (str cs))
  else (b,"")

private def flowItems (sub : FParse) (map : Bool) :
    Nat → Cur → List Val → List (Val × Val) → Except String (Val × Cur)
  | 0, _, _, _ => .error "found unexpected end of stream"
  | n+1, b, vs, kvs => do
    let (a, hn) := flowGap b
    let close := if map then '}' else ']'
    if a.begins close then
      let m : Ann := {style := "flow"}
      let val := if map then
        match kvs with
        | [] => Val.obj [] {m with foot := hn}
        | (k,w)::ps => Val.obj (((withFoot k hn,w)::ps).reverse) m
        else match vs with
        | [] => Val.seq [] {m with foot := hn}
        | w::ws => Val.seq ((withFoot w hn::ws).reverse) m
      pure (val, a.drop 1)
    else
      if a.cs.isEmpty then throw (flowProblem map a "did not find expected node content")
      let (k,v?,d) ← flowPair sub a
      let (e, fnote) := flowGap d
      let implicitPair := v?.isSome || a.begins '?' && indicatorEnd (a.cs.drop 1)
      let v := v?.getD (applyProps {} emptyV d.row d.col)
      let it := if implicitPair then Val.obj [(k,v)] {style := "flow",row := a.row,col := a.col} else k
      let (z,cnote) := if e.begins ',' then afterComma (e.drop 1) else (e,"")
      let note := plusComment fnote cnote
      let vs' := if map then vs else withLine (withHead it hn) note :: vs
      let kvs' := if map then (withHead k hn, withLine v note) :: kvs else kvs
      if e.begins ',' then flowItems sub map n z vs' kvs'
      else if e.begins close then
        pure (if map then .obj kvs'.reverse {style := "flow"} else .seq vs'.reverse {style := "flow"},e.drop 1)
      else throw (flowProblem map e ("did not find expected ',' or '" ++ String.singleton close ++ "'"))

private def readFlow (flow : Bool) : Nat → Cur → FRes
  | 0, _ => .error "found unexpected end of stream"
  | n+1, b => do
    let (p,a) := if b.begins '!' || b.begins '&' then
      let (props,rest) := readProps b.cs
      (props,b.resume rest)
      else (({} : Props),b)
    let (v,e) ←
      if a.begins '[' || a.begins '{' then
        flowItems (readFlow true n) (a.begins '{') (a.cs.length+1) (a.drop 1) [] []
      else readAtom flow a
    pure (applyProps p v b.row b.col, e)



private abbrev BRes := Except String (Val × List Row)
private abbrev BParse := List Row → BRes

private def errorAt (n : Nat) (msg : String) :=
  "yaml: line " ++ toString n ++ ": " ++ msg

private def atRow {α : Type} (n : Nat) : Except String α → Except String α
  | .ok x => .ok x
  | .error s => .error (if s.startsWith "yaml:" then s else errorAt n s)

private def foldedBreak (line : String) (next : List (String × Bool)) : String := Id.run do
  if line == "" || line.toList.head?.any wsp then return "\n"
  let some (s,_) := next.head? | return "\n"
  if s != "" then return if s.toList.head?.any wsp then "\n" else " "
  let some (t,_) := next.find? (fun kv => kv.1 != "") | return "\n"
  return if t.toList.head?.any wsp then "\n" else ""

private def blockValue (folded : Bool) : List (String × Bool) → String
  | [] => ""
  | (s,brk) :: rs =>
    let sep := if !brk then "" else if folded then foldedBreak s rs else "\n"
    s ++ sep ++ blockValue folded rs

private def readLiteral (p : Props) (token note : String) (parent row col : Nat) (rs : List Row) : BRes := do
  let opts := (chars token).drop 1
  let ds := opts.filter Char.isDigit
  let ch := opts.filter fun c => c == '-' || c == '+'
  if ds.length + ch.length != opts.length || ds.length > 1 || ch.length > 1 || ds.contains '0' then
    throw (errorAt row "did not find expected comment or line break")
  let width := match ds with
    | c::_ => parent + c.toNat - '0'.toNat
    | [] => max (parent+1) ((rs.find? (!·.blank)).map Row.ind |>.getD (parent+1))
  let data := rs.takeWhile (fun r => r.blank || r.ind >= width)
  let fold := token.startsWith ">"
  let body := blockValue fold (data.map fun r => (str ((chars r.raw).drop width),r.brk))
  let clip := dropLF body
  let value := if ch.contains '+' then body else if ch.contains '-' then clip
    else clip ++ (if clip != "" && body.endsWith "\n" then "\n" else "")
  let m : Ann := {style := if fold then "folded" else "literal", line := note}
  pure (applyProps p (.scalar value m) row col, rs.drop data.length)

-- Parse the common single-line case first; only join subsequent rows when a
-- quoted or flow collection actually needs continuation.
private def inlineNode (r : Row) (col : Nat) (s : String) (rs : List Row) : BRes := do
  let run := fun (t : String) => readFlow false (t.length+2) ⟨chars t,r.num,col⟩
  let result := match run s with
    | .ok x => .ok x
    | .error msg =>
      if rs.isEmpty && !r.brk then .error msg else
        let more := String.join (rs.map fun z => z.raw ++ (if z.brk then "\n" else ""))
        run (s ++ (if r.brk then "\n" else "") ++ more)
  let (v,b) ← atRow r.num result
  let trailing := trimL (str (b.cs.takeWhile (· != '\n')))
  let note ← if trailing.startsWith "#" then pure (uncomment trailing)
             else if trailing == "" then pure ""
             else throw (errorAt b.row "did not find expected key")
  pure (withLine v note, rs.drop (b.row - r.num))

private def deeper (parent : Option Nat) (r : Row) := parent.all (fun i => r.ind > i)

private def plainMore (parent : Option Nat) :
    Nat → List Row → Except String (List Row × List Row)
  | 0, rs => .ok ([],rs)
  | n+1, rs => do
    let blanks := rs.takeWhile Row.blank
    match rs.drop blanks.length with
    | [] => pure ([], rs)
    | r::tail =>
      if r.note || !deeper parent r then pure ([],rs) else
        let (s,note) := splitComment r.body
        if let some i := colonAt s then
          throw (sourceError r.num (r.offset+r.ind+i+1) "mapping values are not allowed in this context")
        let r' := {r with raw := trim s}
        if note != "" then pure (blanks ++ [{r with raw := r.body}], tail)
        else
          let (ls,rest) ← plainMore parent n tail
          pure (blanks ++ r' :: ls,rest)

private def foldPlainRows (s : String) (rs : List Row) : String × String :=
  let (v,_,note) := rs.foldl (fun (st : String × Nat × String) r =>
    if r.blank then (st.1, st.2.1+1, st.2.2)
    else
      let (t,c) := splitComment r.body
      (st.1 ++ (if st.2.1 == 0 then " " else lf st.2.1) ++ trim t,0,c)) (s,0,"")
  (v,note)

private def explicitKey (s : String) := s.startsWith "?" && indicatorEnd ((chars s).drop 1)
private def mapStart (s : String) := (colonAt s).isSome || explicitKey s

private def synth (r : Row) (col0 : Nat) (s : String) : Row := {r with raw := space col0 ++ s}

private def docHead (v : Val) (note : String) : Val :=
  if note == "" then v else
    match v with
    | .obj ((k,w)::kvs) m =>
      if m.style == "flow" then withHead v note else .obj ((withHead k note,w)::kvs) m
    | .seq (w::ws) m =>
      if m.style == "flow" then withHead v note else .seq (withHead w note::ws) m
    | _ => withHead v note

private def readSlot (sub : BParse) (parent : Option Nat) (indentless compact : Bool)
    (r : Row) (col0 : Nat) (full : String) (rs : List Row) : BRes := do
  let (token,note) := splitComment full
  let (p,cs) := readProps (chars token)
  let bare := str cs
  let col := r.offset+col0+1
  if compact && (hyphen (chars token) || mapStart token) then
    sub (synth r col0 full :: rs)
  else if cs.isEmpty then
    let pending := rs.takeWhile Row.skippable
    let tail := rs.drop pending.length
    if tail.head?.any (fun t => deeper parent t ||
        (indentless && parent == some t.ind && hyphen (chars t.body))) then
      let (val,rest) ← sub tail
      let loc := if p.tag == "" && p.anchor == "" then (val.ann.row,val.ann.col) else (r.num,col)
      pure (docHead (withLine (applyProps p val loc.1 loc.2) note) (comments pending),rest)
    else pure (withLine (applyProps p emptyV r.num col) note, rs)
  else if bare.startsWith "|" || bare.startsWith ">" then
    readLiteral p bare note (parent.getD 0) r.num col rs
  else if cs.head?.any (fun c => ['[','{','\'','"','*'].contains c) then
    inlineNode r col full rs
  else
    let tokenCol := col + (token.length - bare.length)
    if mapStart bare then
      throw (sourceError r.num (tokenCol+(colonAt bare).getD 0) "mapping values are not allowed in this context")
    if cs.head?.any (fun c => ",]}@%\u0060\t".toList.contains c) then
      throw (badToken r.num tokenCol)
    let cont := (rs.dropWhile Row.blank).head?.any (fun t => deeper parent t && !t.note)
    let (lines,rest) ← if note == "" && cont then plainMore parent (rs.length+1) rs else pure ([],rs)
    let (word,lastNote) := foldPlainRows bare lines
    let tag := scalarTag word
    let a : Ann := {tag := if tag == "!!str" then "" else tag, line := plusComment note lastNote}
    pure (applyProps p (.scalar word a) r.num col,rest)

-- Runs of comments at this indentation stay with the next key/item.
-- On dedent, leave less-indented trivia available to the enclosing block.
private def trailing (lev : Nat) (rs : List Row) : String × List Row :=
  let outer := (rs.dropWhile Row.skippable).head?.any (fun r => r.ind == lev)
  let part := rs.takeWhile fun r => r.blank || (r.note && (r.ind > lev || !outer && r.ind == lev))
  (comments part,rs.drop part.length)

-- A blank row between comment groups separates the previous entry's foot
-- comment from the next entry's head comment.
private def commentGap (hasPrev : Bool) (rs : List Row) : String × String :=
  if !hasPrev || !rs.any Row.blank then ("",comments rs) else
    let hs := (rs.reverse.takeWhile (!·.blank)).reverse
    (comments (rs.take (rs.length - hs.length)), comments hs)

private def finishSeq (lev : Nat) (rs : List Row) (acc : List Val) : Val × List Row :=
  let (f,rest) := trailing lev rs
  let xs := match acc with | [] => [] | v::vs => withFoot v f :: vs
  (.seq xs.reverse {},rest)

private def finishMap (lev : Nat) (rs : List Row) (acc : List (Val × Val)) : Val × List Row :=
  let (f,rest) := trailing lev rs
  let xs := match acc with | [] => [] | (k,v)::vs => (withFoot k f,v) :: vs
  (.obj xs.reverse {},rest)

private def seqRows (sub : BParse) (lev : Nat) :
    Nat → List Row → List Val → BRes
  | 0, rs, acc => .ok (finishSeq lev rs acc)
  | n+1, rs, acc => do
    let notes := rs.takeWhile Row.skippable
    match rs.drop notes.length with
    | [] => pure (finishSeq lev rs acc)
    | r :: tail =>
      if r.ind != lev || !hyphen (chars r.body) then pure (finishSeq lev rs acc) else
        let cs := (chars r.body).drop 1
        let val := cs.dropWhile wsp
        let col0 := lev + 1 + (cs.length-val.length)
        let (v,rest) ← readSlot sub (some lev) false true r col0 (str val) tail
        let (foot,head) := commentGap (!acc.isEmpty) notes
        let prev := match acc with | [] => [] | w::ws => withFoot w foot :: ws
        seqRows sub lev n rest (withHead v head :: prev)

private def keyNode (s : String) (r : Row) (lev : Nat) : Except String Val := do
  let (v,_) ← inlineNode r (r.offset+lev+1) (trimR s) []
  pure v

private def mapValue (sub : BParse) (r : Row) (afterColon : Nat) (rs : List Row)
    (key : Val) : Except String ((Val × Val) × List Row) := do
  let cs := (chars r.raw).drop afterColon
  let val := cs.dropWhile wsp
  let (v,rest) ← readSlot sub (some r.ind) true false r
    (afterColon + (cs.length - val.length)) (str val) rs
  let (tok,comm) := splitComment (str val)
  if comm != "" && (readProps (chars tok)).2.isEmpty && v.kind != "scalar" then
    let suffix := "\n" ++ comm
    let own := if v.ann.line == comm then "" else if v.ann.line.endsWith suffix then
      str ((chars v.ann.line).take (v.ann.line.length - suffix.length))
      else v.ann.line
    pure ((withLine key comm,v.withAnn {v.ann with line := own}),rest)
  else pure ((key,v), rest)

private def mapEntry (sub : BParse) (r : Row) (rs : List Row) :
    Except String ((Val × Val) × List Row) := do
  let cs := chars r.body
  if explicitKey r.body then
    let val := (cs.drop 1).dropWhile wsp
    let (k,tail) ← readSlot sub (some r.ind) false true r (r.ind + (cs.length-val.length)) (str val) rs
    let skip := tail.takeWhile Row.skippable
    match tail.drop skip.length with
    | z::zs =>
      if z.ind == r.ind && (colonAt z.body) == some 0 then
        mapValue sub z (z.ind+1) zs (withFoot k (comments skip))
      else pure ((k,emptyV),tail)
    | [] => pure ((k,emptyV),tail)
  else
    let some i := colonAt r.body | throw (errorAt r.num "could not find expected ':'")
    let k ← keyNode (str (cs.take i)) r r.ind
    mapValue sub r (r.ind+i+1) rs k

private def mapRows (sub : BParse) (lev : Nat) :
    Nat → List Row → List (Val × Val) → BRes
  | 0, rs, acc => .ok (finishMap lev rs acc)
  | n+1, rs, acc => do
    let notes := rs.takeWhile Row.skippable
    match rs.drop notes.length with
    | [] => pure (finishMap lev rs acc)
    | r :: tail =>
      if r.ind != lev || hyphen (chars r.body) || !mapStart r.body then pure (finishMap lev rs acc) else
        let ((k,v),rest) ← mapEntry sub r tail
        let (foot,head) := commentGap (!acc.isEmpty) notes
        let prev := match acc with | [] => [] | (l,w)::ps => (withFoot l foot,w)::ps
        mapRows sub lev n rest ((withHead k head,v) :: prev)

private def locate (r : Row) (result : BRes) : BRes := do
  let (v,rs) ← result
  pure (v.withAnn {v.ann with row := r.num, col := r.offset+r.ind+1},rs)

private def readBlock : Nat → BParse
  | 0, _ => .error "yaml: nesting exceeds input size"
  | _+1, [] => .ok (emptyV,[])
  | n+1, r::rs =>
    if hyphen (chars r.body) then locate r (seqRows (readBlock n) r.ind (n+2) (r::rs) [])
    else if mapStart r.body then locate r (mapRows (readBlock n) r.ind (n+2) (r::rs) [])
    else readSlot (readBlock n) (if r.ind == 0 then none else some (r.ind-1)) false false r r.ind r.body rs


private def anchorsOK : Nat → Val → List String → Except String (List String)
  | 0, _, known => .ok known
  | n+1, v, known => do
    let m := v.ann
    let names := if m.anchor == "" then known else m.anchor :: known
    if m.alias != "" && !names.contains m.alias then
      throw (sourceError m.row (m.col+1) ("unknown anchor '" ++ m.alias ++ "' referenced"))
    match v with
    | .scalar .. => pure names
    | .seq vs _ => vs.foldlM (fun ks w => anchorsOK n w ks) names
    | .obj kvs _ => kvs.foldlM (fun ks (k,w) => do
                       let ks' ← anchorsOK n k ks
                       anchorsOK n w ks') names

private def directive (r : Row) :=
  r.raw.startsWith "%YAML " || r.raw.startsWith "%TAG " ||
    r.raw.startsWith "%YAML\t" || r.raw.startsWith "%TAG\t"

private def tagHandles (rs : List Row) : Except String (List (String × String)) :=
  (rs.filter directive).foldlM (fun defs r => do
    let toks := ((splitComment r.raw).1.replace "\t" " " |>.splitOn " ").filter (· != "")
    match toks with
    | ["%YAML","1.1"] => pure defs
    | ["%TAG",h,p] =>
      if !h.startsWith "!" || !h.endsWith "!" || defs.any (fun hp => hp.1 == h) then
        throw (errorAt r.num "did not find expected tag handle")
      pure ((h,p)::defs)
    | _ => throw (errorAt r.num "found incompatible YAML directive")) []

private def expandTag (defs : List (String × String)) (tag : String) :=
  let h := if tag.startsWith "!!" then "!!" else
    let part := (chars tag).drop 1
    match part.idxOf '!' with
    | n => if n < part.length then str ((chars tag).take (n+2)) else "!"
  if !tag.startsWith "!" then tag else
    match defs.find? (fun kv => kv.1 == h) with
    | some (_,p) => shortTag ("!<" ++ p ++ str ((chars tag).drop h.length) ++ ">")
    | none => tag

private def resolveHandles (defs : List (String × String)) : Nat → Val → Val
  | 0, v => v
  | n+1, v =>
    let tag := v.ann.tag
    let a := if v.ann.style == "" && tag.startsWith "!!" then v.ann else
      {v.ann with tag := expandTag defs tag}
    match v with
    | .scalar s _ => .scalar s a
    | .seq xs _ => .seq (xs.map (resolveHandles defs n)) a
    | .obj ps _ => .obj (ps.map fun (k,w) => (resolveHandles defs n k,resolveHandles defs n w)) a

private def parseDoc (source : List Row) : Except String Val := do
  let handles ← tagHandles source
  let rs := source.filter (!directive ·)
  let notes := rs.takeWhile Row.skippable
  let doc := rs.drop notes.length
  if doc.isEmpty then pure (withHead emptyV (comments notes)) else
    let size := rs.foldl (fun n r => n+1+r.raw.length) 2
    let (v,rest) ← readBlock size doc
    let skip := rest.takeWhile Row.skippable
    if let r :: _ := rest.drop skip.length then
      let col := r.offset+r.ind+1
      if r.body.startsWith "\t" then throw (badToken r.num col)
      else if v.kind == "map" then throw (parseProblem "a block mapping" r.num col "did not find expected key")
      else if v.kind == "seq" then throw (parseProblem "a block collection" r.num col "did not find expected '-' indicator")
      else throw (sourceError r.num col "did not find expected <document start>")
    let _ ← anchorsOK size v []
    let root := withFoot (docHead v (comments notes)) (comments skip)
    pure (if handles.isEmpty then root else resolveHandles handles size root)

private def hasData (rs : List Row) := rs.any fun r => !r.skippable && !directive r
private def markerTail (r : Row) := trimL (str ((chars r.raw).drop 3))

private def headerRow (r : Row) :=
  r.skippable || (marker "---" r && (markerTail r == "" || (markerTail r).startsWith "#"))

private structure StreamOut where
  itemsRev : List Item := []
  index : Nat := 0
  header : String := ""

private abbrev PrefixResult := List Item × Option String

private def flushDoc (file : String) (active : Bool) (revDoc : List Row) (out : StreamOut) :
    Except String StreamOut := do
  if !active then pure out else
    let v ← parseDoc revDoc.reverse
    let item : Item := {v := v, di := out.index, file := file, header := out.header}
    pure {itemsRev := item :: out.itemsRev, index := out.index+1}

private def finish (out : StreamOut) (err : Option String := none) : PrefixResult :=
  (out.itemsRev.reverse, err)

-- Commit each completed document before examining the next. All failure paths
-- carry the same ordered prefix, including errors in inter-document syntax.
private def decodeRows (file : String) : List Row → List Row → Bool → Bool → StreamOut → PrefixResult
  | [], acc, explicit, _, out =>
    let headerOnly := out.itemsRev.isEmpty && (out.header != "" || acc.any Row.note)
    match flushDoc file (explicit || hasData acc || headerOnly) acc out with
    | .error err => finish out (some err)
    | .ok done => finish done
  | r::rs, acc, explicit, ended, out =>
    if marker "---" r then
      let active := explicit || hasData acc
      match flushDoc file active acc out with
      | .error err => finish out (some err)
      | .ok next =>
        let carry := if active || ended then [] else acc
        let body := markerTail r
        let newAcc := if body == "" then carry else {r with raw := body, offset := r.raw.length-body.length} :: carry
        decodeRows file rs newAcc true false next
    else if marker "..." r then
      if markerTail r != "" && !(markerTail r).startsWith "#" then
        finish out (some (errorAt r.num "did not find expected comment or line break"))
      else
        match flushDoc file (explicit || hasData acc) acc out with
        | .error err => finish out (some err)
        | .ok next => decodeRows file rs [] false true next
    else if directive r then
      if explicit || hasData acc then finish out (some (errorAt r.num "did not find expected <document start>"))
      else decodeRows file rs (r::acc) false false out
    else if ended && !r.skippable then finish out (some (errorAt r.num "did not find expected <document start>"))
    else decodeRows file rs (r::acc) explicit ended out

/-- Return every completed document, plus the first decoder error, if any.
    Decoder coordinates start on the first row *after* header preprocessing. -/
def parseStream (cfg : Settings) (file input : String) : List Item × Option String :=
  let rs := rows input
  let useHeader := flag cfg "header-preprocess" (flag cfg "headerPreprocess" true)
  let pre := if useHeader then rs.takeWhile headerRow else []
  let n := pre.length
  let hdr := String.join (pre.map fun r => r.raw ++ r.ending)
  let body := if n == 0 then rs else (rs.drop n).map fun r => {r with num := r.num-n}
  let (xs,err) := decodeRows file body [] false false {header := hdr}
  (xs,err.map fun msg => "bad file '" ++ file ++ "': " ++ msg)

/-- All-or-error view of the same ordered stream. -/
def parse (cfg : Settings) (file input : String) : Except String (List Item) :=
  match parseStream cfg file input with
  | (xs,none) => .ok xs
  | (_,some err) => .error err

-- Compute the structural depth, so printing needs neither an arbitrary nesting
-- limit nor a fallback for valid large trees.
mutual
  private def height : Val → Nat
    | .scalar .. => 1
    | .seq xs _ => listHeight xs + 1
    | .obj kvs _ => mapHeight kvs + 1
  termination_by v => sizeOf v
  decreasing_by all_goals simp_wf <;> omega
  private def listHeight : List Val → Nat
    | [] => 0
    | v :: vs => max (height v) (listHeight vs)
  termination_by vs => sizeOf vs
  decreasing_by all_goals simp_wf <;> omega
  private def mapHeight : List (Val × Val) → Nat
    | [] => 0
    | (k,v) :: ps => max (max (height k) (height v)) (mapHeight ps)
  termination_by ps => sizeOf ps
  decreasing_by all_goals simp_wf <;> omega
end


private def joinWord (pre s : String) :=
  if pre == "" then s else if s == "" then pre else pre ++ " " ++ s

private def tagToken (tag : String) :=
  if tag == "" || tag.startsWith "!" then tag else "!<" ++ tag ++ ">"

private def ornaments (v : Val) (showTag : Bool) : String :=
  let a := if v.ann.anchor == "" then "" else "&" ++ v.ann.anchor
  joinWord a (if showTag then tagToken v.tag else "")

private def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat+n) else Char.ofNat ('A'.toNat+(n-10))

private def yamlControl (c : Char) :=
  c.toNat < 32 || (c.toNat >= 127 && c.toNat <= 159) || c.toNat == 0xfeff ||
    c.toNat == 0xfffe || c.toNat == 0xffff

private def escapeOne (c : Char) : String :=
  match c.toNat with
  | 0 => "\\0" | 7 => "\\a" | 8 => "\\b" | 9 => "\\t" | 10 => "\\n"
  | 11 => "\\v" | 12 => "\\f" | 13 => "\\r" | 27 => "\\e" | 34 => "\\\""
  | 92 => "\\\\" | 133 => "\\N" | 160 => "\\_" | 8232 => "\\L" | 8233 => "\\P"
  | n =>
    if !yamlControl c then String.singleton c
    else if n <= 255 then "\\x" ++ str [hexChar (n/16), hexChar (n%16)]
    else "\\u" ++ str [hexChar (n/4096%16),hexChar (n/256%16),hexChar (n/16%16),hexChar (n%16)]

private def doubleQ (s : String) := "\"" ++ String.join ((chars s).map escapeOne) ++ "\""
private def singleQ (s : String) := "'" ++ s.replace "'" "''" ++ "'"

private def plainTailOK (flow : Bool) : Chars → Bool → Bool
  | [], _ => true
  | c::cs, wasSpace =>
    !(c == '#' && wasSpace) && !(c == ':' && (indicatorEnd cs || flow && flowColon cs)) &&
    !(flow && delimFlow c) && !yamlControl c && c != '\u2028' && c != '\u2029' &&
    plainTailOK flow cs (wsp c)

private def canPlain (flow : Bool) (s : String) : Bool := Id.run do
  let cs := chars s
  let c::tail := cs | return false
  if c.isWhitespace || (cs.getLast?).any Char.isWhitespace ||
     ",[]{}#&*!|>'\"%@\u0060".toList.contains c then return false
  if s.startsWith "---" || s.startsWith "..." then return false
  if ['-',':','?'].contains c && (indicatorEnd tail || flow && flowColon tail) then return false
  return plainTailOK flow cs false

private def prefixLines (n : Nat) (ls : List String) :=
  let p := space n
  ls.map fun s => if s == "" then "" else p ++ s

private def noteLines (s : String) : List String :=
  if s == "" then [] else (s.splitOn "\n").map fun l => if l == "" then "#" else if l.startsWith "#" then l else "# " ++ l

private def addLine (s note : String) : List String :=
  match noteLines note with
  | [] => [s]
  | c::cs => joinWord s c :: cs

private inductive Form where
  | atom (intro : String) (more : List String := []) (commentAtEnd : Bool := false)
  | group (props : String) (items : List String)

private def Form.lines : Form → List String
  | .atom s tail _ => s::tail
  | .group "" ls => ls
  | .group p ls => p::ls

private def nonIndented (s : String) := s != "" && !(chars s).head?.any wsp

-- In > style, a physical blank line between ordinary nonempty lines encodes
-- one logical newline. Do not insert an extra break next to indented text.
private def expandFolds : List String → List String
  | [] => []
  | s::ls =>
    let more := if nonIndented s && (ls.find? (· != "")).any nonIndented then [""] else []
    s :: more ++ expandFolds ls

private def literalForm (step : Nat) (v : Val) (style : String) (showTag : Bool) : Form :=
  let s := v.text
  let ls := if s == "" then [] else if s.endsWith "\n" then (s.splitOn "\n").dropLast else s.splitOn "\n"
  let indicator := if style == "folded" then ">" else "|"
  let digit := if (chars s).head?.any (fun c => wsp c || c == '\n') then toString step else ""
  let chomp := if s.endsWith "\n\n" || s == "\n" then "+" else if !s.endsWith "\n" then "-" else ""
  .atom (joinWord (ornaments v showTag) (indicator ++ digit ++ chomp))
    (prefixLines step (if style == "folded" then expandFolds ls else ls))

private def extraLF : Chars → Bool → Chars
  | [], _ => []
  | c::cs, prevLF =>
    if c == '\n' then (if prevLF then ['\n'] else ['\n','\n']) ++ extraLF cs true
    else c::extraLF cs false

private def scalarForm (step : Nat) (flow : Bool) (v : Val) (style : String) : Form := Id.run do
  if v.ann.alias != "" then return .atom ("*" ++ v.ann.alias)
  let s := v.text
  let t := v.tag
  let special := (chars s).any fun c => yamlControl c && c != '\n' && c != '\t'
  let explicit := style == "tagged" || (!t.startsWith "!!") || t == "!!merge"
  let blockStyle := style == "literal" || style == "folded" || (s.contains '\n' && style != "double" && style != "single")
  if !flow && !special && blockStyle then
    return literalForm step v style (explicit || t != "!!str" || v.ann.tag == "!!str")
  if style == "single" && s.contains '\n' && !special && !s.contains "\n " && !s.contains " \n" && !s.contains '\t' then
    let qs := str (extraLF (chars (singleQ s)) false)
    let ls := qs.splitOn "\n"
    return .atom (joinWord (ornaments v (explicit || t != "!!str" || v.ann.tag == "!!str")) (ls.headD "''"))
      (prefixLines step (ls.drop 1)) true
  let ambiguous := t == "!!str" && scalarTag s != "!!str" && !explicit
  let dquote := style == "double" || special || s.contains '\n' || s.contains '\t' ||
    (style != "single" && ambiguous)
  let squote := !dquote && (style == "single" || (s != "" && !canPlain flow s))
  let showTag := explicit || (t != "!!str" &&
    (dquote || squote || scalarTag s != t)) || (style != "" && v.ann.tag == "!!str")
  let word := if dquote then doubleQ s else if squote then singleQ s
    else if s == "" && flow && t == "!!null" then "null" else s
  return .atom (joinWord (ornaments v showTag) word)

private structure Options where
  step : Nat
  pretty : Bool
  indentless : Bool

private def opts (cfg : Settings) : Options :=
  let i := ind cfg
  {step := if i == 0 then 4 else if i >= 2 && i <= 9 then i else 2
   pretty := flag cfg "prettyPrint" (flag cfg "pretty-print" (flag cfg "pretty"))
   indentless := flag cfg "indentless-sequences" (flag cfg "yaml-compact-seq-indent")}

private def atomLines (atEnd : Bool) (pre top note : String) (tail : List String) :=
  let line := joinWord pre top
  if note != "" && !tail.isEmpty && atEnd then
    -- A comment follows the closing quote/bracket, never the opening delimiter.
    line :: tail.dropLast ++ addLine (tail.getLastD "") note
  else addLine line note ++ tail

private def chainLines : List (List String × Bool) → List String
  | [] => []
  | (ls,foot)::rest => ls ++ (if foot && !rest.isEmpty then [""] else []) ++ chainLines rest

private def seqLines (v : Val) (f : Form) : List String := Id.run do
  let m := v.ann
  let lines := match f with
    | .atom top tail atEnd => atomLines atEnd "-" top m.line tail
    | .group props ls =>
      match ls with
      | first::rest =>
        if props == "" && m.line == "" && !first.startsWith "#" then
          ("- " ++ first) :: prefixLines 2 rest
        else addLine (joinWord "-" props) m.line ++ prefixLines 2 ls
      | [] => addLine (joinWord "-" props) m.line
  return noteLines m.head ++ lines ++ noteLines m.foot

private def keyColon (k : Val) (f : Form) : List String × String :=
  match f with
  | .atom t [] _ =>
    if (k.kind == "scalar" || k.ann.alias != "") && t.length <= 1024 then ([],t ++ (if k.ann.alias == "" then ":" else " :"))
    else (["? " ++ t],":")
  | _ =>
    match f.lines with
    | [] => ([],":")
    | a::ls => (("? " ++ a) :: ls, ":")

private def pairLines (o : Options) (k v : Val) (fk fv : Form) : List String := Id.run do
  let (intro,key) := keyColon k fk
  let note := plusComment k.ann.line v.ann.line
  let lines := match fv with
    | .atom top tail atEnd =>
      if k.ann.line != "" && (v.ann.line != "" || v.ann.head != "") then
        intro ++ addLine key k.ann.line ++
          prefixLines o.step (noteLines v.ann.head ++ atomLines atEnd "" top v.ann.line tail)
      else noteLines v.ann.head ++ intro ++ atomLines atEnd key top note tail
    | .group p ls =>
      let indent := if o.indentless && v.kind == "seq" then o.step - 2 else o.step
      intro ++ addLine (joinWord key p) note ++ prefixLines indent (noteLines v.ann.head ++ ls)
  return noteLines k.ann.head ++ lines ++ noteLines v.ann.foot ++ noteLines k.ann.foot

private structure FlowEntry where
  body : String
  head : String
  line : String
  foot : String

private def flowFormat (step : Nat) (l r props : String) (es : List FlowEntry) : Form :=
  if !es.any (fun e => e.head != "" || e.line != "" || e.foot != "" || e.body.contains '\n') then
    .atom (joinWord props (l ++ String.intercalate ", " (es.map FlowEntry.body) ++ r))
  else
    let ls := es.flatMap fun e =>
      noteLines e.head ++ (addLine (e.body ++ ",") e.line).flatMap (·.splitOn "\n") ++ noteLines e.foot
    .atom (joinWord props l) (prefixLines step ls ++ [r]) true

private def flowText (f : Form) := String.intercalate "\n" f.lines

private def makeForm (o : Options) : Nat → Bool → Val → Form
  | 0, _, _ => .atom "null"
  | n+1, forceFlow, v =>
    let style := if o.pretty then "" else v.ann.style
    let p := ornaments v (style == "tagged" || v.ann.tag != "" && (!o.pretty || !v.tag.startsWith "!!"))
    let flow := forceFlow || style == "flow"
    if v.ann.alias != "" then .atom ("*" ++ v.ann.alias) else match v with
    | .scalar .. => scalarForm o.step forceFlow v style
    | .seq [] _ => .atom (joinWord p "[]")
    | .obj [] _ => .atom (joinWord p "{}")
    | .seq vs _ =>
      if flow then flowFormat o.step "[" "]" p (vs.map fun w =>
        {body := flowText (makeForm o n true w), head := w.ann.head, line := w.ann.line, foot := w.ann.foot})
      else .group p (chainLines (vs.map fun w => (seqLines w (makeForm o n false w), w.ann.foot != "")))
    | .obj kvs _ =>
      if flow then flowFormat o.step "{" "}" p (kvs.map fun (k,w) =>
        {body := flowText (makeForm o n true k) ++ ": " ++ flowText (makeForm o n true w)
         head := plusComment k.ann.head w.ann.head
         line := plusComment k.ann.line w.ann.line
         foot := plusComment w.ann.foot k.ann.foot})
      else .group p (chainLines (kvs.map fun (k,w) =>
        (pairLines o k w (makeForm o n (k.kind != "scalar") k) (makeForm o n false w),
         k.ann.foot != "" || w.ann.foot != "")))

private def rootLines (v : Val) (f : Form) :=
  let ls := match f with
    | .atom t rest atEnd => atomLines atEnd "" t v.ann.line rest
    | .group p rest =>
      if p == "" && v.ann.line == "" then rest else addLine p v.ann.line ++ rest
  noteLines v.ann.head ++ ls ++ noteLines v.ann.foot

/-- Encode a single node including the terminating newline, but no document separator or header. -/
def render (cfg : Settings) (v : Val) : String :=
  if v.kind == "scalar" && v.ann.alias == "" &&
      flag cfg "unwrapScalar" (flag cfg "unwrap-scalar" (flag cfg "unwrap" true)) then
    v.text ++ "\n"
  else String.intercalate "\n" (rootLines v (makeForm (opts cfg) (height v) false v)) ++ "\n"

end Yq.Yaml
