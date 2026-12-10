import Tmd.Types
import Tmd.Unicode
import Std
namespace Tmd.Blocks

open Tmd.Types

private abbrev Cs := List Char
private abbrev Refs := List (String × String)

private def hspace (c : Char) : Bool := c == ' ' || c == '\t'
private def white (c : Char) : Bool :=
  c.isWhitespace || c == '\u00a0' || (c.toNat >= 0x2000 && c.toNat <= 0x200a) ||
    c == '\u202f' || c == '\u3000'
private def punct (c : Char) : Bool :=
  let n := c.toNat
  (n >= 33 && n <= 47) || (n >= 58 && n <= 64) || (n >= 91 && n <= 96) ||
    (n >= 123 && n <= 126)
private def flankPunct (c : Char) : Bool :=
  punct c || (c.toNat >= 0x2010 && c.toNat <= 0x206f) || (c.toNat >= 0x3001 && c.toNat <= 0x303f)

private def trimL (s : String) : String := String.ofList (s.toList.dropWhile hspace)
private def trimR (s : String) : String := String.ofList ((s.toList.reverse.dropWhile hspace).reverse)

private def namedEntity : String → Option String
  | "amp" | "AMP" => some "&"
  | "lt" | "LT" => some "<"
  | "gt" | "GT" => some ">"
  | "quot" | "QUOT" => some "\""
  | "apos" => some "'"
  | "nbsp" => some "\u00a0"
  | "copy" | "COPY" => some "©"
  | "reg" | "REG" => some "®"
  | "trade" | "TRADE" => some "™"
  | "ndash" => some "–" | "mdash" => some "—" | "hellip" => some "…"
  | "lsquo" => some "‘" | "rsquo" => some "’" | "ldquo" => some "“" | "rdquo" => some "”"
  | "middot" => some "·" | "bull" => some "•" | "times" => some "×" | "divide" => some "÷"
  | "plusmn" => some "±" | "euro" => some "€" | "pound" => some "£" | "yen" => some "¥"
  | "cent" => some "¢" | "sect" => some "§" | "deg" => some "°"
  | "laquo" => some "«" | "raquo" => some "»" | "eacute" => some "é" | "Eacute" => some "É"
  | "uuml" => some "ü" | "ouml" => some "ö" | "auml" => some "ä" | "ntilde" => some "ñ"
  | "rarr" => some "→" | "larr" => some "←" | "ne" => some "≠" | "infin" => some "∞"
  | "Tab" => some "\t" | "NewLine" => some "\n"
  | _ => none

private def digit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if c.toLower >= 'a' && c.toLower <= 'f' then c.toLower.toNat - 'a'.toNat + 10
  else 16

private def numEntity (base : Nat) (xs : Cs) : Option String := do
  if xs.isEmpty || xs.length > (if base == 16 then 6 else 7) || !(xs.all (fun c => digit c < base)) then none else
    let n := xs.foldl (fun a c => a * base + digit c) 0
    return String.singleton (Char.ofNat (if n == 0 || n > 0x10ffff || (n >= 0xd800 && n <= 0xdfff) then 0xfffd else n))

private def entity (afterAmp : Cs) : Option (String × Cs) := do
  let name := afterAmp.takeWhile (fun c => c.isAlpha || c.isDigit || c == '#')
  let ';' :: rest := afterAmp.drop name.length | none
  let val ← match name with
    | '#' :: 'x' :: ds | '#' :: 'X' :: ds => numEntity 16 ds
    | '#' :: ds => numEntity 10 ds
    | _ => namedEntity (String.ofList name)
  return (val, rest)

private def decodeAux : Nat → Cs → Cs → Cs
  | 0, xs, acc => acc.reverse ++ xs
  | _, [], acc => acc.reverse
  | n+1, '\\' :: c :: xs, acc =>
    if punct c then decodeAux n xs (c :: acc) else decodeAux n (c :: xs) ('\\' :: acc)
  | n+1, '&' :: xs, acc => match entity xs with
    | some (e, rest) => decodeAux n rest (e.toList.reverse ++ acc)
    | none => decodeAux n xs ('&' :: acc)
  | n+1, c :: xs, acc => decodeAux n xs (c :: acc)

private def decodeLit (xs : Cs) := String.ofList (decodeAux (xs.length+1) xs [])

-- Balanced label and destination readers keep the unconsumed input, rather than
-- searching globally for a closing bracket or parenthesis.
private def endLabel : Cs → Nat → Cs → Option (Cs × Cs)
  | [], _, _ => none
  | '\\' :: c :: rest, d, a => endLabel rest d (c :: '\\' :: a)
  | ']' :: rest, 0, a => some (a.reverse, rest)
  | ']' :: rest, n+1, a => endLabel rest n (']' :: a)
  | '[' :: rest, n, a => endLabel rest (n+1) ('[' :: a)
  | c :: rest, n, a => endLabel rest n (c :: a)

private def untilClose (marker : Char) : Cs → Cs → Option (Cs × Cs)
  | [], _ => none
  | '\\' :: c :: rest, acc => untilClose marker rest (c :: '\\' :: acc)
  | c :: rest, acc =>
    if c == marker then some (acc.reverse, rest) else untilClose marker rest (c :: acc)

private def bareDest : Cs → Nat → Cs → Option (Cs × Cs)
  | [], n, acc => if n == 0 then some (acc.reverse, []) else none
  | '\\' :: c :: rest, n, acc => bareDest rest n (c :: '\\' :: acc)
  | '(' :: rest, n, acc => bareDest rest (n+1) ('(' :: acc)
  | ')' :: rest, 0, acc => some (acc.reverse, ')' :: rest)
  | ')' :: rest, n+1, acc => bareDest rest n (')' :: acc)
  | c :: rest, n, acc =>
    if white c then (if n == 0 then some (acc.reverse, c :: rest) else none)
    else bareDest rest n (c :: acc)

private def readDest : Cs → Option (Cs × Cs)
  | '<' :: xs => do
    let (dest, tail) ← untilClose '>' xs []
    if dest.contains '\n' || dest.contains '<' then none else return (dest, tail)
  | xs => bareDest xs 0 []

private def readTitle : Cs → Option (Cs × Cs)
  | '"' :: xs => untilClose '"' xs []
  | '\'' :: xs => untilClose '\'' xs []
  | '(' :: xs => untilClose ')' xs []
  | _ => none

private def withTitle (url : String) (title : Cs) : String :=
  if title.isEmpty then url else url ++ " \"" ++ decodeLit title ++ "\""

private def parenDest (xs : Cs) : Option (String × Cs) := do
  let (d, tail) ← readDest (xs.dropWhile white)
  let u := decodeLit d
  match tail.dropWhile white with
  | ')' :: rest => return (u, rest)
  | other =>
    if !(tail.head?.any white) then none else
      let (t, remn) ← readTitle other
      let ')' :: rest := remn.dropWhile white | none
      return (withTitle u t, rest)

private def keyOf (xs : Cs) : String :=
  let s := String.ofList (xs.map fun c => if white c then ' ' else c)
  String.intercalate " " (((Unicode.lower s).splitOn " ").filter fun t => !t.isEmpty)

private def tickEnd (len : Nat) : Nat → Cs → Cs → Option (Cs × Cs)
  | 0, _, _ | _, [], _ => none
  | n+1, '`' :: xs, a =>
    let k := (xs.takeWhile (· == '`')).length
    if k+1 == len then some (a.reverse, xs.drop k) else
      tickEnd len n (xs.drop k) (List.replicate (k+1) '`' ++ a)
  | n+1, c :: xs, a => tickEnd len n xs (c :: a)

private def linkLabel : Nat → Cs → Nat → Cs → Option (Cs × Cs)
  | 0, _, _, _ | _, [], _, _ => none
  | n+1, '\\' :: c :: rest, d, a => linkLabel n rest d (c :: '\\' :: a)
  | _, ']' :: rest, 0, a => some (a.reverse, rest)
  | n+1, ']' :: rest, d+1, a => linkLabel n rest d (']' :: a)
  | n+1, '[' :: rest, d, a => linkLabel n rest (d+1) ('[' :: a)
  | n+1, '`' :: xs, d, a =>
    let k := (xs.takeWhile (· == '`')).length
    let marks := List.replicate (k+1) '`'
    let tail := xs.drop k
    match tickEnd (k+1) n tail [] with
    | some (v,rest) => linkLabel n rest d (marks ++ v.reverse ++ marks ++ a)
    | none => linkLabel n tail d (marks ++ a)
  | n+1, c :: xs, d, a => linkLabel n xs d (c :: a)

private def getLink (refs : Refs) (budget : Nat) (xs : Cs) : Option (String × String × Cs) := do
  let (lab, remn) ← linkLabel budget xs 0 []
  let label := String.ofList lab
  if let '(' :: dest := remn then
    if let some (url, after) := parenDest dest then return (label, url, after)
  let (key, after) ← match remn with
    | '[' :: tail => (endLabel tail 0 []).map (fun (l,r) => (keyOf (if l.isEmpty then lab else l), r))
    | _ => some (keyOf lab, remn)
  let (_, url) ← refs.find? (fun p => p.1 == key)
  return (label, url, after)

private def codeVal (xs : Cs) : String :=
  let t := xs.map (fun c => if c == '\n' then ' ' else c)
  if t.head? == some ' ' && t.getLast? == some ' ' && t.any (· != ' ') then
    String.ofList (t.dropLast.drop 1)
  else String.ofList t

private def tagChar (c : Char) := c.isAlpha || c.isDigit || c == '-'
private def tagName (cs : Cs) : Option String := do
  let xs := if cs.head? == some '/' then cs.drop 1 else cs
  let c :: _ := xs | none
  if !c.isAlpha then none else
    let nm := xs.takeWhile tagChar
    let tail := xs.drop nm.length
    if tail.isEmpty || tail.head?.any (fun t => white t || t == '/' || t == '>') then
      return (String.ofList nm).toLower
    else none

private def isUri (xs : Cs) : Bool := Id.run do
  let c :: _ := xs | return false
  if !c.isAlpha then return false
  let sch := xs.takeWhile (fun t => t.isAlpha || t.isDigit || t == '+' || t == '.' || t == '-')
  if sch.length < 2 || sch.length > 32 then return false
  let ':' :: rest := xs.drop sch.length | return false
  return rest.all fun t => t.toNat > 32 && t != '<' && t != '>'

private def isMail (s : String) : Bool :=
  match s.splitOn "@" with
  | [l,r] => !l.isEmpty && !r.isEmpty &&
      l.toList.all (fun c => c.isAlpha || c.isDigit || ".!#$%&'*+/=?^_`{|}~-".toList.contains c) &&
      (r.splitOn ".").all (fun seg => !seg.isEmpty && !(seg.startsWith "-") && !(seg.endsWith "-") &&
        seg.toList.all (fun c => c.isAlpha || c.isDigit || c == '-'))
  | _ => false

private inductive Tok where
  | txt (s : String)
  | brk (s : String)
  | code (s : String)
  | link (img auto : Bool) (label url : String)
  | delim (c : Char) (count : Nat) (opens closes : Bool)
  | group (style : String) (kids : List Tok)
  deriving Inhabited

private def putTxt (a : Cs) (out : List Tok) : List Tok :=
  if a.isEmpty then out else .txt (String.ofList a.reverse) :: out

private def afterSeq (mark : Cs) : Cs → Option Cs
  | [] => none
  | c :: xs => if mark.isPrefixOf (c :: xs) then some ((c :: xs).drop mark.length) else afterSeq mark xs

private def tagTail : Cs → Option Char → Option Cs
  | [], _ => none
  | c :: xs, some q => tagTail xs (if c == q then none else some q)
  | c :: xs, none =>
    if c == '>' then some xs else if c == '<' then none else
      tagTail xs (if c == '"' || c == '\'' then some c else none)

private def angle (xs : Cs) : Option (Option Tok × Cs) := do
  if "!--".toList.isPrefixOf xs then return (none, ← afterSeq "-->".toList (xs.drop 3))
  if "![CDATA[".toList.isPrefixOf xs then return (none, ← afterSeq "]]>".toList (xs.drop 8))
  if xs.head? == some '?' then return (none, ← afterSeq "?>".toList (xs.drop 1))
  if let '!' :: c :: _ := xs then
    if c.isAlpha then return (none, ← afterSeq ['>'] xs)
  let b := xs.takeWhile (· != '>')
  let '>' :: rest := xs.drop b.length | none
  let s := String.ofList b
  if isUri b || isMail s then return (some (.link false true s s), rest)
  let _ ← tagName xs
  return (none, ← tagTail xs none)

private def flanks (p c q : Char) : Bool × Bool :=
  let pw := white p
  let qw := white q
  let pp := flankPunct p
  let qp := flankPunct q
  let l := !qw && (!qp || pw || pp)
  let r := !pw && (!pp || qw || qp)
  if c == '_' then (l && (!r || pp), r && (!l || qp)) else (l,r)

-- Lex text in source runs. An entity or a line break is its own event; a
-- backslash escape starts a new contiguous run at the escaped character.
private def lex (refs : Refs) : Nat → Cs → Char → Cs → List Tok → List Tok
  | 0, xs, _, a, out => (putTxt (xs.reverse ++ a) out).reverse
  | _, [], _, a, out => (putTxt a out).reverse
  | n+1, c :: xs, prev, a, out =>
    if c == '\n' then
      let pad := a.takeWhile hspace
      let h := (pad.takeWhile (· == ' ')).length >= 2
      lex refs n xs '\n' [] (.brk (if h then "\n" else " ") :: putTxt (a.drop pad.length) out)
    else if c == '\\' then
      match xs with
      | '\n' :: rest => lex refs n rest '\n' [] (.brk "\n" :: putTxt a out)
      | t :: rest =>
        if punct t then lex refs n rest t [t] (putTxt a out) else lex refs n xs c (c :: a) out
      | [] => (putTxt (c :: a) out).reverse
    else if c == '&' then
      match entity xs with
      | some (s, rest) => lex refs n rest ';' [] (.txt s :: putTxt a out)
      | none => lex refs n xs c (c :: a) out
    else if c == '`' then
      let m := (xs.takeWhile (· == c)).length
      let tail := xs.drop m
      match tickEnd (m+1) n tail [] with
      | some (b,rest) => lex refs n rest c [] (.code (codeVal b) :: putTxt a out)
      | none => lex refs n tail c [] (.txt (rep (m+1) c) :: putTxt a out)
    else if c == '[' || (c == '!' && xs.head? == some '[') then
      let img := c == '!'
      let tail := if img then xs.drop 1 else xs
      match getLink refs (n+1) tail with
      | some (lab,u,rest) => lex refs n rest ')' [] (.link img false lab u :: putTxt a out)
      | none => lex refs n tail '[' [] (.txt (if img then "![" else "[") :: putTxt a out)
    else if c == ']' then lex refs n xs c [] (.txt "]" :: putTxt a out)
    else if c == '<' then
      match angle xs with
      | some (k, rest) =>
        let pre := putTxt a out
        lex refs n rest '>' [] (match k with | some t => t :: pre | none => pre)
      | none => lex refs n xs c (c :: a) out
    else if c == '*' || c == '_' || c == '~' then
      let m := (xs.takeWhile (· == c)).length
      let tail := xs.drop m
      let (l,r) := flanks prev c (tail.headD '\n')
      if (!l && !r) || (c == '~' && m >= 2) then lex refs n tail c (List.replicate (m+1) c ++ a) out
      else lex refs n tail c [] (.delim c (m+1) l r :: putTxt a out)
    else lex refs n xs c (c :: a) out

private def opener (c : Char) (len : Nat) (dual : Bool) : List Tok → List Tok →
    Option (Nat × Bool × List Tok × List Tok)
  | [], _ => none
  | t :: rest, inside => match t with
    | .delim d m true r =>
      let legal := if c == '~' then m == len else
        !((r || dual) && (m+len) % 3 == 0 && (m % 3 != 0 || len % 3 != 0))
      if c == d && legal then some (m, r, inside, rest)
      else opener c len dual rest (t :: inside)
    | _ => opener c len dual rest (t :: inside)

private def closeDelim (c : Char) (l : Bool) : Nat → Nat → List Tok → List Tok
  | _, 0, a => a
  | 0, len, a => .delim c len l true :: a
  | n+1, len, a =>
    match opener c len l a [] with
    | none => .delim c len l true :: a
    | some (m, r, inside, rest) =>
      let k := if c == '~' then len else if m >= 2 && len >= 2 then 2 else 1
      let style := if c == '~' then "strikethrough" else if k == 2 then "strong" else "emphasis"
      let pre := if m > k then .delim c (m-k) true r :: rest else rest
      closeDelim c l n (len-k) (.group style inside :: pre)

private def tokens (refs : Refs) (s : String) : List Tok :=
  let cs := s.toList
  let ts := lex refs (cs.length+1) cs '\n' [] []
  (ts.foldl (fun (a : List Tok) t => match t with
    | .delim c n l true => closeDelim c l (n+1) n a
    | _ => t :: a) []).reverse

private inductive Piece where
  | clear
  | val (kind value : String)
  | brk (value : String)
  | link (img : Bool) (label url : String) (children : List Piece)
  deriving Inhabited

private def Piece.visible : Piece → String
  | .clear => ""
  | .val _ v | .brk v => v
  | .link _ label _ _ => label

private def Piece.content : Piece → String
  | .link img label url _ => (if img then "![" else "[") ++ label ++ "](" ++ url ++ ")"
  | p => p.visible

private def Piece.json : Piece → J
  | .clear => .null
  | .brk v => .obj [("type",.str "text"), ("value",.str v)]
  | .val k v => .obj [("type",.str k), ("value",.str v)]
  | .link true label url trailing =>
    let title := String.join (trailing.map Piece.content)
    .obj [("type",.str "image"),("alt",.str label),("src",.str url),("title",if title.isEmpty then .null else .str title)]
  | .link false label url _ => .obj [("type",.str "link"),("text",.str label),("url",.str url),("title",.null)]

private def combineStyle (s t : String) : String :=
  if s == "strong" || t == "strong" then "strong" else
  if s == "emphasis" || t == "emphasis" then "emphasis" else t

private def piecesAux : Nat → Refs → String → List Tok → List Piece
  | 0, _, _, _ => []
  | n+1, refs, style, ts => ts.flatMap fun
    | .txt s => [.val style s]
    | .brk s => [.brk s]
    | .code s => [.val "code" s]
    | .delim c m _ _ => [.val style (rep m c)]
    | .link img auto lab u =>
      let children := if auto then [Piece.val style lab] else piecesAux n refs style (tokens refs lab)
      [.link img (String.join (children.map Piece.visible)) u children]
    | .group k kids => piecesAux n refs (combineStyle style k) kids

private def pieces (refs : Refs) (s : String) : List Piece :=
  piecesAux (s.length+2) refs "text" (tokens refs s)

private def rendered (ps : List Piece) := String.join (ps.map Piece.content)

def inlines (s : String) : List J := (pieces [] s).map Piece.json

-- Scan indentation in columns; dropping part of a tab leaves the columns on
-- the right of a list/quote/code margin.
private def nextCol (col : Nat) (c : Char) := if c == '\t' then col + (4 - col % 4) else col+1
private def leadCol : Cs → Nat → Nat
  | [], col => col
  | c :: cs, col => if hspace c then leadCol cs (nextCol col c) else col
private def indent (s : String) := leadCol s.toList 0
private def dropCols (goal : Nat) : Cs → Nat → Cs
  | [], _ => []
  | c :: cs, col =>
    if col >= goal || !hspace c then c :: cs else
      let k := nextCol col c
      if k > goal then List.replicate (k-goal) ' ' ++ cs else dropCols goal cs k

private def deindent (s : String) (k : Nat) := String.ofList (dropCols k s.toList 0)
private def blank (s : String) := s.toList.all hspace

private structure Fence where
  ch : Char
  len : Nat
  col : Nat
  info : String

private def fenceStart (s : String) : Option Fence := do
  let col := indent s
  if col >= 4 then none else
    let c :: cs := (trimL s).toList | none
    if c != '`' && c != '~' then none else
      let n := (cs.takeWhile (· == c)).length
      let info := cs.drop n
      if n < 2 || (c == '`' && info.contains c) then none else
        return ⟨c,n+1,col,decodeLit (strip (String.ofList info)).toList⟩

private def fenceCloses (s : String) (f : Fence) : Bool :=
  if indent s >= 4 then false else
    let cs := (trimL s).toList
    let n := (cs.takeWhile (· == f.ch)).length
    n >= f.len && (cs.drop n).all hspace

private def readFence (f : Fence) : List String → List String → List String × List String
  | [], acc => (acc.reverse, [])
  | s :: rest, acc =>
    if fenceCloses s f then (acc.reverse, rest)
    else readFence f rest (deindent s f.col :: acc)

private def noAttrs (s : String) : String := Id.run do
  let '}' :: rev := s.toList.reverse | return s
  let att := rev.takeWhile (· != '{')
  let '{' :: earlier := rev.drop att.length | return s
  let a := String.ofList att.reverse
  if (earlier.isEmpty || earlier.head?.any hspace) &&
      (a.startsWith "." || a.startsWith "#" || (a.toList.contains '=')) then
    return trimR (String.ofList earlier.reverse)
  return s

private def atx (s : String) : Option (Nat × String) := do
  if indent s >= 4 then none else
    let cs := (trimL s).toList
    let n := (cs.takeWhile (· == '#')).length
    if n == 0 || n > 6 then none else
      let tail := cs.drop n
      if !tail.isEmpty && !(tail.head?.any hspace) then none else
        let ts := (trimR (String.ofList tail)).toList.reverse
        let before := ts.dropWhile (· == '#')
        let cleaned := if before.head?.any hspace then before.reverse else ts.reverse
        return (n, noAttrs (strip (String.ofList cleaned)))

private def setext (s : String) : Option Nat := do
  if indent s >= 4 then none else
    let c :: cs := (strip s).toList | none
    if (c == '=' || c == '-') && cs.all (· == c) then return (if c == '=' then 1 else 2)
    none

private def rule (s : String) : Bool := Id.run do
  if indent s >= 4 then return false
  let c :: cs := ((trimL s).toList.filter (fun c => !hspace c)) | return false
  return (c == '*' || c == '-' || c == '_') && cs.length >= 2 && cs.all (· == c)

private def quoted (s : String) : Option String := do
  let col := indent s
  if col >= 4 then none else
    let '>' :: rest := (trimL s).toList | none
    return String.ofList (dropCols (col+2) rest (col+1))

private structure Mark where
  key : Char
  ordered : Bool
  num : Nat
  pad : Nat
  body : String

private def marker (s : String) : Option Mark := do
  let col := indent s
  if col >= 4 then none else
    let cs := (trimL s).toList
    let digits := cs.takeWhile Char.isDigit
    if digits.length > 9 then none else
      let c :: after := cs.drop digits.length | none
      let ord := !digits.isEmpty
      if (if ord then c != '.' && c != ')' else c != '-' && c != '+' && c != '*') then none else
        if !after.isEmpty && !(after.head?.any hspace) then none else
          let endCol := col+digits.length+1
          let diff := leadCol after endCol - endCol
          let pad := endCol + (if diff == 0 || diff > 4 || after.all hspace then 1 else diff)
          let num := ((String.ofList digits).toNat?).getD 0
          return ⟨c,ord,num,pad,String.ofList (dropCols pad after endCol)⟩

private def checkTask (s : String) : Option Bool × String :=
  match s.toList with
  | '[' :: c :: ']' :: tail =>
    if (c == ' ' || c == 'x' || c == 'X') && (tail.isEmpty || tail.head?.any hspace) then
      (some (c != ' '), String.ofList (tail.dropWhile hspace))
    else (none,s)
  | _ => (none,s)

private def cellsGo : Cs → Cs → List String → List String
  | [], a, cols => (strip (String.ofList a.reverse) :: cols).reverse
  | '\\' :: '|' :: rest, a, cols => cellsGo rest ('|' :: a) cols
  | '\\' :: '\\' :: rest, a, cols => cellsGo rest ('\\' :: '\\' :: a) cols
  | ['|'], a, cols => (strip (String.ofList a.reverse) :: cols).reverse
  | '|' :: rest, a, cols => cellsGo rest [] (strip (String.ofList a.reverse) :: cols)
  | c :: rest, a, cols => cellsGo rest (c :: a) cols

private def cells (s : String) : List String :=
  let xs := (strip s).toList
  cellsGo (if xs.head? == some '|' then xs.drop 1 else xs) [] []

private def alignment (s : String) : Option String := do
  let xs := s.toList
  let l := xs.head? == some ':'
  let r := xs.getLast? == some ':'
  let mid := (if l then xs.drop 1 else xs)
  let mid := if r then mid.dropLast else mid
  if mid.isEmpty || !(mid.all (· == '-')) then none else
    return (if l && r then "center" else if l then "left" else if r then "right" else "none")

private def tableHead (s : String) (tail : List String) : Option (List String × List String) := do
  let d :: _ := tail | none
  if indent s >= 4 || indent d >= 4 || !(s.toList.contains '|' || d.toList.contains '|') then none else
    let hs := cells s
    let ds := cells d
    if hs.length != ds.length then none else
      let aligns ← ds.mapM alignment
      return (hs, aligns)

private inductive Html where
  | endAt (mark : String)
  | toBlank (interrupts : Bool)

private def htmlTags : List String := [
  "address","article","aside","base","basefont","blockquote","body","caption","center",
  "col","colgroup","dd","details","dialog","dir","div","dl","dt","fieldset","figcaption",
  "figure","footer","form","frame","frameset","h1","h2","h3","h4","h5","h6","head",
  "header","hgroup","hr","html","iframe","legend","li","link","main","menu","menuitem",
  "nav","noframes","ol","optgroup","option","p","param","search","section","summary",
  "table","tbody","td","tfoot","th","thead","title","tr","track","ul"]

private def html (s : String) : Option Html := do
  if indent s >= 4 then none else
    let '<' :: xs := (trimL s).toList | none
    let body := String.ofList xs
    if body.startsWith "!--" then return .endAt "-->"
    if body.startsWith "![CDATA[" then return .endAt "]]>"
    if body.startsWith "?" then return .endAt "?>"
    if let '!' :: c :: _ := xs then
      if c.isAlpha then return .endAt ">"
    let name ← tagName xs
    if ["script","pre","style","textarea"].contains name && xs.head? != some '/' then
      return .endAt ("</" ++ name ++ ">")
    if htmlTags.contains name then return .toBlank true
    let trail ← tagTail xs none
    if trail.all hspace then return .toBlank false
    none

private def hasSub (s needle : String) : Bool := (s.splitOn needle).length > 1

private def skipHtml (mode : Html) (s : String) (rest : List String) : List String :=
  match mode with
  | .toBlank _ => rest.dropWhile (fun l => !blank l)
  | .endAt mark =>
    if hasSub s.toLower mark.toLower then rest else
      (rest.dropWhile fun l => !hasSub l.toLower mark.toLower).drop 1

private def interrupts (s : String) : Bool := Id.run do
  if (atx s).isSome || (fenceStart s).isSome || (quoted s).isSome || rule s then return true
  if let some m := marker s then
    if !blank m.body && (!m.ordered || m.num == 1) then return true
  return match html s with | some (.toBlank flag) => flag | some _ => true | none => false

private def fullTitle (xs : Cs) : Option Cs := do
  let (ttl, tail) ← readTitle (xs.dropWhile hspace)
  if !tail.all hspace then none else return ttl

private def refAt (s : String) (rest : List String) : Option ((String × String) × List String) := do
  if indent s >= 4 then none else
    let '[' :: xs := (trimL s).toList | none
    let (lab, ':' :: tail) ← endLabel xs 0 [] | none
    if lab.isEmpty || lab.length > 999 || lab.contains '[' then none else
      let rhs := tail.dropWhile hspace
      let (src, after) := if rhs.isEmpty then ((trimL (rest.headD "")).toList, rest.drop 1) else (rhs,rest)
      if src.isEmpty then none else
        let (d, remain) ← readDest src
        if d.isEmpty && src.head? != some '<' then none else
          let u := decodeLit d
          let k := keyOf lab
          if remain.all hspace then
            if let t :: ls := after then
              if (fullTitle t.toList).isSome then return ((k,u),ls)
            return ((k,u),after)
          if !remain.head?.any hspace then none else
            let _ ← fullTitle remain
            return ((k,u),after)

private def paraSource : List String → String
  | [] => ""
  | last :: previous => String.intercalate "\n" ((trimR last :: previous).reverse)

private def readPara : List String → List String → (Option Nat × String × List String)
  | [], rev => (none, paraSource rev, [])
  | line :: rest, rev =>
    if let some lev := setext line then (some lev, noAttrs (paraSource rev), rest)
    else if blank line || interrupts line || (tableHead line rest).isSome then
      (none, paraSource rev, line :: rest)
    else readPara rest (trimL line :: rev)

private def readIndented : List String → List String → List String × List String
  | [], a => ((a.dropWhile blank).reverse, [])
  | s :: rest, a =>
    if blank s || indent s >= 4 then readIndented rest (deindent s 4 :: a)
    else ((a.dropWhile blank).reverse, s :: rest)

private def canLazy (s : String) : Bool :=
  !blank s && !(atx s).isSome && !(fenceStart s).isSome && !rule s && indent s < 4

private def quoteBody : List String → List String → Bool → List String × List String
  | [], a, _ => (a.reverse, [])
  | s :: rest, a, lazyOk =>
    if let some t := quoted s then quoteBody rest (t :: a) (canLazy t)
    else if lazyOk && !blank s && !interrupts s && (setext s).isNone then
      quoteBody rest (s :: a) true
    else (a.reverse, s :: rest)

private def itemBody (pad : Nat) : List String → List String → Bool → List String × List String
  | [], a, _ => (a.reverse, [])
  | s :: rest, a, lazyOk =>
    if blank s then itemBody pad rest ("" :: a) false
    else if indent s >= pad then
      let t := deindent s pad
      itemBody pad rest (t :: a) (canLazy t)
    else if lazyOk && !interrupts s && (marker s).isNone && (setext s).isNone then
      itemBody pad rest (s :: a) true
    else (a.reverse, s :: rest)

private abbrev RawItem := Option Bool × List String

private def readItems (key : Char) : Nat → List String → List RawItem → List RawItem × List String
  | 0, lines, its => (its.reverse, lines)
  | _, [], its => (its.reverse, [])
  | n+1, s :: rest, its =>
    match marker s with
    | none => (its.reverse, s :: rest)
    | some m =>
      if m.key != key || rule s then (its.reverse, s :: rest) else
        let (check,first) := checkTask m.body
        let (ls,after) := itemBody m.pad rest [first] (canLazy first)
        readItems key n after ((check,ls) :: its)

private def looseItems : List RawItem → Bool
  | [] => false
  | (_,ls) :: rest => (!rest.isEmpty && ls.getLast?.any blank) || looseItems rest

private def rowWidth (cols : List String) (n : Nat) :=
  (cols.take n) ++ List.replicate (n-cols.length) ""

private def readRows (n : Nat) : List String → List (List String) → List (List String) × List String
  | [], a => (a.reverse, [])
  | s :: rest, a =>
    if blank s || interrupts s then (a.reverse, s :: rest)
    else readRows n rest (rowWidth (cells s) n :: a)

private inductive Node (P : Type) where
  | gap
  | para (body : P)
  | header (level : Nat) (body : P)
  | definition (key url : String)
  | code (lang : String) (body : String)
  | hr
  | quote (kids : List (Node P))
  | items (ordered loose : Bool) (its : List (Option Bool × List (Node P)))
  | table (hs : List P) (aligns : List String) (rows : List (List P))
  deriving Inhabited

private abbrev SourceNode := Node String
private abbrev RichNode := Node (List Piece)

private def isGap : SourceNode → Bool | .gap => true | _ => false

private def separated (xs : List SourceNode) : Bool :=
  ((xs.dropWhile isGap).reverse.dropWhile isGap).any isGap

private def codeBody (ls : List String) : String :=
  String.ofList (((String.intercalate "\n" ls).toList.reverse.dropWhile white).reverse)

-- First scan block syntax, including link definitions in nested containers.
-- Resolve inline text only after all forward and backward references are known.
private def readNodes : Nat → List String → List SourceNode
  | 0, _ | _, [] => []
  | n+1, s :: tail =>
    if blank s then .gap :: readNodes n tail
    else if indent s >= 4 then
      let (ls,rest) := readIndented tail [deindent s 4]
      .code "" (codeBody ls) :: readNodes n rest
    else if let some f := fenceStart s then
      let (ls,rest) := readFence f tail []
      if ls.isEmpty then readNodes n rest else .code f.info (codeBody ls) :: readNodes n rest
    else if let some (k,title) := atx s then .header k title :: readNodes n tail
    else if let some first := quoted s then
      let (ls,rest) := quoteBody tail [first] (canLazy first)
      .quote (readNodes n ls) :: readNodes n rest
    else if rule s then .hr :: readNodes n tail
    else if let some m := marker s then
      let (its,rest) := readItems m.key (n+1) (s :: tail) []
      let kids := its.map fun (k,ls) => (k,readNodes n ls)
      let sep := if its.getLast?.any (fun (_,ls) => ls.getLast?.any blank) then [.gap] else []
      .items m.ordered (looseItems its || kids.any (fun (_,xs) => separated xs)) kids :: (sep ++ readNodes n rest)
    else if let some h := html s then readNodes n (skipHtml h s tail)
    else if let some ((key,url),rest) := refAt s tail then .definition key url :: readNodes n rest
    else if let some (hs,al) := tableHead s tail then
      let (rs,rest) := readRows hs.length (tail.drop 1) []
      .table hs al rs :: readNodes n rest
    else
      let (lev,t,rest) := readPara tail [trimL s]
      (match lev with | some k => .header k t | none => .para t) :: readNodes n rest

private def references : Nat → List SourceNode → Refs
  | 0, _ => []
  | n+1, blocks => blocks.flatMap fun
    | .definition k u => [(k,u)]
    | .quote kids => references n kids
    | .items _ _ its => its.flatMap fun (_,kids) => references n kids
    | _ => []

private def resolve : Nat → Refs → List SourceNode → List RichNode
  | 0, _, _ => []
  | n+1, refs, blocks => blocks.filterMap fun
    | .gap | .definition .. => none
    | .para s => some (.para (pieces refs s))
    | .header k s => some (.header k (pieces refs s))
    | .hr => some .hr
    | .code l s => some (.code l s)
    | .quote kids => some (.quote (resolve n refs kids))
    | .items ord loose its => some (.items ord loose (its.map fun (k,ls) => (k,resolve n refs ls)))
    | .table hs al rows =>
      let vals := fun (row : List String) => row.map (pieces refs)
      some (.table (vals hs) al (rows.map vals))

-- Inline code and breaks inside link text are dispatched to the enclosing
-- block before the closing link. An embedded image resets the text channel.
private def labelStream (ps : List Piece) : List Piece := ps.flatMap fun p => match p with
  | .link img orig url children =>
    if children.isEmpty then [p] else Id.run do
      let mut t := ""
      let mut u := url
      let mut events : Array Piece := if img then #[.clear] else #[]
      for q in children do
        match q with
        | .val "code" _ | .brk _ => events := events.push q
        | .val _ v => t := t ++ v
        | .link true label _ _ => t := label; events := events.push .clear
        | .link false label target _ =>
          events := events.push (.link false label target [])
          t := ""
          u := ""
        | .clear => events := events.push .clear
      return events.toList ++ [.link img t u (if img then events.toList else [])]
  | p => [p]

private def Piece.isImg : Piece → Bool | .link true .. => true | _ => false

private def Piece.jsonAt (p : Piece) (off : Option Nat) : J :=
  match p, off, p.json with
  | .link .., some n, .obj xs => .obj (xs ++ [("line_offset",J.nat n)])
  | _, _, j => j

-- Paragraph text and the inline vector are two different accumulators:
-- an image replaces the accumulated text, but leaves prior inline nodes intact.
private structure PBuf where
  body : String := ""
  rev : List J := []
  deriving Inhabited

private def PBuf.put (b : PBuf) (p : Piece) (off : Option Nat := none) : PBuf :=
  match p with
  | .clear => {b with body := ""}
  | _ => ⟨(if p.isImg then "" else b.body) ++ p.content, p.jsonAt off :: b.rev⟩

private def PBuf.paragraph (b : PBuf) : J :=
  .obj [("type",.str "paragraph"),("content",.str b.body),("inline",.arr b.rev.reverse)]

private def paraJson (ps : List Piece) : J :=
  (ps.foldl (fun b p => PBuf.put b p) {}).paragraph

-- In a heading/quotation, label text belongs to the container. A link or
-- image still closes in the outer stream, with an empty label there.
private def channels : Nat → List Piece → List (Bool × Piece)
  | 0, _ => []
  | n+1, ps => ps.flatMap fun p => match p with
    | .link img _ url inner => channels n inner ++ [(false, .link img "" url [])]
    | .val "code" _ | .brk _ => [(false,p)]
    | _ => [(true,p)]

private def part (localText : Bool) (ps : List (Bool × Piece)) : List Piece :=
  ps.filterMap fun (localPart,p) => if localPart == localText then some p else none

private abbrev anchor := Unicode.slug

private structure Stream where
  para : PBuf := {}
  rev : List J := []
  deriving Inhabited

private def Stream.emit (st : Stream) (j : J) : Stream := { st with rev := j :: st.rev }

private def Stream.endPara (st : Stream) (ps : List Piece) : Stream :=
  let b := ps.foldl (fun b p => PBuf.put b p) st.para
  if b.rev.isEmpty && b.body.isEmpty then st else { para := {}, rev := b.paragraph :: st.rev }

private def Stream.heading (st : Stream) (depth k : Nat) (ps : List Piece) : Stream :=
  let routed := channels depth (ps.filter fun | .brk _ => false | _ => true)
  let hs := part true routed
  let t := rendered hs
  let after := (part false routed).foldl (fun (acc : Stream) p =>
    if p.isImg then { rev := p.json :: acc.rev, para := {acc.para with body := ""} }
    else { acc with para := acc.para.put p }) st
  if t.isEmpty then after else
    after.emit (.obj [("type",.str "heading"),("level",J.nat k),("content",.str t),
                      ("inline",.arr (hs.map Piece.json)),("anchor",.str (anchor t))])

private def plainPieces (s : String) : List Piece :=
  if s.isEmpty then [] else [.val "text" s]

private def quoteJson (body : String) : J :=
  let text := strip body
  let inner := if text.isEmpty then [] else [paraJson (plainPieces text)]
  .obj [("type",.str "blockquote"),("content",.str body),("blocks",.arr inner)]

-- Quotation text has priority over list/item text. Project the same subtree
-- onto the quote's text channel and its remaining block/inline events. This
-- keeps lists (including empty item shells), soft breaks and links in order.
private def quotedNodes : Nat → List RichNode → String × List RichNode
  | 0, _ => ("",[])
  | n+1, xs =>
    let fs : List (String × List RichNode) := xs.map fun node => match node with
      | .para ps =>
        let ch := channels n ps
        (rendered (part true ch), [.para (part false ch)])
      | .header k ps =>
        let ch := channels n ps
        (rendered (part true ch), [.header k (part false ch)])
      | .items ord loose its =>
        let parts := its.map fun (k,kids) =>
          let (s,rest) := quotedNodes n kids
          (s,(k,rest))
        (String.join (parts.map Prod.fst), [.items ord loose (parts.map Prod.snd)])
      | .quote kids => quotedNodes n kids
      | .table hs al rs =>
        let chs := (hs :: rs).map (fun row => row.map (channels n))
        let body := String.join (chs.flatten.map fun ch => rendered (part true ch))
        let remn := chs.map fun row => row.map (part false)
        (body,[.table (remn.headD []) al (remn.drop 1)])
      | .code _ s => (s,[])
      | .hr => ("",[.hr])
      | .gap | .definition .. => ("",[])
    (String.join (fs.map Prod.fst), fs.flatMap Prod.snd)

private def strVec (ls : List String) := J.arr (ls.map J.str)

private def emitTable (st : Stream) (hs : List (List Piece)) (al : List String)
    (rs : List (List (List Piece))) : Stream :=
  let hs := hs.map labelStream
  let rs := rs.map (·.map labelStream)
  let vals := fun (row : List (List Piece)) => strVec (row.map fun cell =>
    rendered (cell.filter fun p => !p.isImg))
  let st := (hs :: rs).foldl (fun acc row => row.foldl (fun acc cell =>
    cell.foldl (fun (st : Stream) p =>
      if p.isImg then { rev := p.json :: st.rev, para := {st.para with body := ""} } else st) acc) acc) st
  st.emit (.obj [("type",.str "table"),("headers",vals hs),("alignments",strVec al),
                 ("rows",.arr (rs.map vals))])

private def codeJson (baseLine : Nat) (lang body : String) : J :=
  .obj [("type",.str "code"),("language",if lang.isEmpty then .null else .str lang),
        ("content",.str body),("start_line",J.nat baseLine),("end_line",J.nat baseLine)]

private def ruleJson := J.obj [("type",.str "horizontalrule")]

-- Tight lists have no paragraph start/end events. They share a buffer across
-- nested items. Loose paragraphs instead flush that same buffer into blocks.
private structure ItemView where
  buf : PBuf := {}
  blocksRev : List J := []
  beforeRev : List J := []
  offset : Nat := 0
  task : String := ""
  deriving Inhabited

private def ItemView.flush (v : ItemView) : ItemView :=
  if v.buf.rev.isEmpty && v.buf.body.isEmpty then v else
  {v with buf := {}, blocksRev := v.buf.paragraph :: v.blocksRev}

private def ItemView.addPiece (v : ItemView) (depth : Nat) (loose : Bool) (p : Piece) : ItemView :=
  match p with
  | .clear => {v with buf := {v.buf with body := ""}}
  | .brk _ => if loose then {v with buf := v.buf.put p} else v
  | .link true .. =>
    if loose then {v with buf := v.buf.put p (some v.offset)} else
      {v with buf := {v.buf with body := ""}, beforeRev := p.json :: v.beforeRev}
  | .val "code" _ => {v with buf := v.buf.put p}
  | _ =>
    let newline := depth > 0 && !v.buf.body.isEmpty
    let off := v.offset + (if newline then (match p with | .link .. => 1 | _ => 0) else 0)
    let lead := (if newline then "\n" else "") ++ rep (depth*2) ' ' ++ v.task
    let buf := v.buf.put p (some off)
    {v with task := "", offset := off, buf := {buf with body := v.buf.body ++ lead ++ p.content}}

private def itemWalk : Nat → Nat → Nat → Bool → List RichNode → ItemView → ItemView
  | 0, _, _, _, _, v => v
  | n+1, baseLine, depth, loose, kids, init => kids.foldl (fun v node => match node with
    | .para ps =>
      let next := (labelStream ps).foldl (fun acc p => ItemView.addPiece acc depth loose p) v
      if loose then next.flush else next
    | .header k ps =>
      let ch := channels n (ps.filter fun | .brk _ => false | _ => true)
      let hd := (Stream.heading {} n k (part true ch)).rev
      let next := (part false ch).foldl (fun acc p => ItemView.addPiece acc depth false p) v
      {next with beforeRev := hd ++ next.beforeRev}
    | .items _ childLoose its =>
      its.foldl (fun (acc : ItemView) (k,ls) =>
        let mark := match k with | some true => "[x] " | some false => "[ ] " | _ => ""
        let next := itemWalk n baseLine (depth+1) childLoose ls {acc with task := mark}
        {next with task := ""}) v
    | .quote ls =>
      let (txt,rest) := quotedNodes n ls
      let next := itemWalk n baseLine depth true rest v
      if txt.isEmpty then next else {next with beforeRev := quoteJson txt :: next.beforeRev}
    | .code lang body => {v with blocksRev := codeJson baseLine lang body :: v.blocksRev}
    | .table hs al rs =>
      let st := emitTable {rev := v.beforeRev} hs al rs
      {v with beforeRev := st.rev}
    | .hr => {v with beforeRev := ruleJson :: v.beforeRev}
    | .gap | .definition .. => v) init

private def ItemView.json (v : ItemView) (k : Option Bool) : J :=
  let bs := v.blocksRev.reverse
  let inlineBlocks := bs.flatMap fun b => (b.field "inline").asArr
  let leftovers := !v.buf.body.isEmpty
  let (body, rest) := match bs with
    | b :: tail => if !leftovers && (b.field "type").asStr == "paragraph" then ((b.field "content").asStr,tail)
      else (v.buf.body,bs)
    | [] => (v.buf.body,[])
  let fields := [("checked",(k.map J.bool).getD .null),("content",J.str body),
    ("inline",J.arr ((if leftovers then v.buf.rev.reverse else []) ++ inlineBlocks))]
  .obj (if rest.isEmpty then fields else fields ++ [("blocks",.arr rest)])

private def emitNode : Nat → Nat → Stream → RichNode → Stream
  | 0, _, st, _ => st
  | n+1, baseLine, st, node => match node with
    | .para ps => st.endPara (labelStream ps)
    | .header k ps => st.heading (n+1) k ps
    | .hr => st.emit ruleJson
    | .gap | .definition .. => st
    | .code lang body => st.emit (codeJson baseLine lang body)
    | .table hs al rs => emitTable st hs al rs
    | .quote kids =>
      let (body,remn) := quotedNodes (n+1) kids
      let next := remn.foldl (emitNode n baseLine) st
       if body.isEmpty then next else next.emit (quoteJson body)
    | .items ord loose its =>
      let items := its.map fun (k,kids) =>
        let v := itemWalk (n+1) baseLine 0 loose kids {}
        (v,v.json k)
      let before := items.foldl (fun (acc : List J) it => it.1.beforeRev ++ acc) st.rev
      let b : J := .obj [("type",.str "list"),("ordered",.bool ord),("items",.arr (items.map Prod.snd))]
      { st with rev := b :: before }

-- baseLine is the section content's reported line, not a cursor advanced by
-- the block scanner. Both line fields on code blocks use this section value.
def parse (s : String) (baseLine : Nat) : List J :=
  let s := (s.replace "\r\n" "\n").replace "\r" "\n"
  let s := if s.startsWith "\uFEFF" then String.ofList (s.toList.drop 1) else s
  let ls := s.splitOn "\n"
  let ls := if s.endsWith "\n" then ls.dropLast else ls
  let budget := s.length+ls.length+2
  let source := readNodes budget ls
  let rich := resolve budget (references budget source) source
  (rich.foldl (emitNode budget baseLine) {}).rev.reverse

end Tmd.Blocks





