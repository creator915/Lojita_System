import Argc.Types
import Argc.Actions
import LojitaCtx.Posix.Types
namespace Argc.Words

open Argc.Types Argc.Actions

structure Loc where
  lineNo : Nat
  src : String
  original : Option String := none
  stdinHere : Option (String × Bool) := none
  deriving Inhabited, Repr
abbrev Body := List Loc

structure TextScript where
  top : Body := []
  defs : List (String × Body) := []
  deriving Inhabited

private def parseDef (s : String) : Option (String × String) := do
  let s := s.trimAscii.toString
  let (head,tailText) ← match s.splitOn "{" with
    | h :: t@(_ :: _) => some (h.trimAscii.toString, String.intercalate "{" t)
    | _ => none
  let explicitName := head.startsWith "function "
  if !explicitName && !head.endsWith ")" then none else
    let hdr := if explicitName then (head.drop 9).toString.trimAscii.toString else head
    let name := (hdr.splitOn "(").head!.trimAscii.toString
    if name.isEmpty || !name.toList.all (fun c => c.isAlphanum || "_-:.".toList.contains c) then none
    else some (name,tailText)

private def finish (txt : TextScript) (name : String) (bodyRev : Body) : TextScript :=
  {txt with defs := (name,bodyRev.reverse) :: txt.defs}

def readText (src : String) : TextScript := Id.run do
  let mut prog : TextScript := {}
  let mut active : Option String := none
  let mut bodyRev : Body := []
  for (line,idx) in (src.splitOn "\n").zipIdx do
    let trimmed := line.trimAscii.toString
    if let some name := active then
      if trimmed == "}" || trimmed.startsWith "} " || trimmed.startsWith "};" then
        prog := finish prog name bodyRev
        active := none
        bodyRev := []
      else bodyRev := {lineNo := idx+1,src := line} :: bodyRev
    else if let some (name,tailText) := parseDef trimmed then
      let body := tailText.trimAscii.toString
      if body.endsWith "}" then prog := finish prog name [{lineNo := idx+1,src := (body.dropEnd 1).toString}]
      else
        active := some name
        bodyRev := if body.isEmpty then [] else [{lineNo := idx+1,src := body}]
    else prog := {prog with top := {lineNo := idx+1,src := line} :: prog.top}
  return {prog with top := prog.top.reverse}

structure ShState where
  path : String
  argv : List String
  cwd : String
  vals : List (String × List String)
  exports : List String := []
  arrayVars : List String := []
  locals : List String := []
  fnStack : List String := []
  inputData : Option LojitaCtx.Posix.Bytes := none
  status : UInt32 := 0
  quit : Bool := false
  ret : Bool := false
  errexit : Bool := false
  deriving Inhabited

def ShState.assign (s : ShState) (name : String) (xs : List String) : ShState :=
  {s with vals := (name,xs) :: s.vals.filter (fun p => p.1 != name)}

def ShState.get (s : ShState) (name : String) : List String :=
  if name == "@" || name == "*" then s.argv else
  if name == "?" then [toString s.status] else
  if name == "#" then [toString s.argv.length] else
  if name == "PWD" then [s.cwd] else
  if name == "BASH_SOURCE" then [s.path] else
  if name == "FUNCNAME" then s.fnStack else
  if let some n := name.toNat? then
    if n == 0 then [s.path] else (s.argv[n-1]?).toList
  else ((s.vals.find? fun kv => kv.1 == name).map Prod.snd).getD []

private def arrayLookup (s : ShState) (name : String) : List String :=
  let parts := name.splitOn "["
  let vals := s.get (parts.head?.getD "")
  match parts[1]? with
  | none => if name == "@" || name == "*" then vals else vals.take 1
  | some ix =>
    let ix := (ix.dropSuffix "]").toString
    if ix == "@" || ix == "*" then vals else (vals[ix.toNat?.getD 0]?).toList

def varValue (s : ShState) (key : String) : String :=
  if key == "#" then toString s.argv.length
  else if key.startsWith "#" then
    let name := (key.drop 1).toString
    let vals := arrayLookup s name
    toString (if name.endsWith "[@]" || name.endsWith "[*]" || name == "@" then vals.length else (vals.head?.getD "").length)
  else
    let parts := key.splitOn ":-"
    let vals := arrayLookup s (parts.head?.getD "")
    let str := String.intercalate " " vals
    if str.isEmpty && parts.length > 1 then String.intercalate ":-" (parts.drop 1) else str

def decodeEscape : Char → Char
  | 'n' => '\n' | 't' => '\t' | 'r' => '\r' | 'b' => Char.ofNat 8 | c => c

def unescape : List Char → List Char
  | '\\' :: c :: rest => decodeEscape c :: unescape rest
  | c :: rest => c :: unescape rest
  | [] => []

private def simpleSub (s : ShState) (v : String) :=
  let t := v.trimAscii.toString
  if t == "pwd" then s.cwd
  else if t.startsWith "basename " then
    let n := baseName s.path
    if t.endsWith ".sh" then (n.dropSuffix ".sh").toString else n
  else if t.startsWith "dirname " then dirName s.path
  else if t.startsWith "echo " then ((t.drop 5).toString.trimAscii.toString)
  else ""

private def readDollar (s : ShState) : List Char → String × List Char
  | '{' :: cs => (varValue s (String.ofList (cs.takeWhile (· != '}'))),(cs.dropWhile (· != '}')).drop 1)
  | '(' :: cs => (simpleSub s (String.ofList (cs.takeWhile (· != ')'))),(cs.dropWhile (· != ')')).drop 1)
  | c :: cs =>
    if c.isDigit || ['@','*','?','#'].contains c then (varValue s (String.singleton c),cs)
    else if c.isAlpha || c == '_' then
      let idChar := fun (k : Char) => k.isAlphanum || k == '_'
      (varValue s (String.ofList (c :: cs.takeWhile idChar)),cs.dropWhile idChar)
    else ("$",c :: cs)
  | [] => ("$",[])

private def expandLoop (s : ShState) : Nat → List Char → Option Char → String → String
  | 0, _, _, acc => acc
  | _+1, [], _, acc => acc
  | n+1, c :: rest, quoted, acc =>
    if quoted == some c then expandLoop s n rest none acc
    else if quoted.isNone && (c == '\'' || c == '"') then expandLoop s n rest (some c) acc
    else if quoted != some '\'' && c == '\\' then
      match rest with
      | [] => acc.push c
      | d :: ds =>
        if quoted.isSome && !['\\','"','$','\x60'].contains d then expandLoop s n ds quoted ((acc.push c).push d)
        else expandLoop s n ds quoted (acc.push d)
    else if quoted != some '\'' && c == '$' then
      let (v,left) := readDollar s rest
      expandLoop s n left quoted (acc ++ v)
    else expandLoop s n rest quoted (acc.push c)

def expandOne (s : ShState) (raw : String) :=
  expandLoop s (raw.length+1) raw.toList none ""

def expandWord (s : ShState) (raw : String) : List String :=
  let bare := if raw.startsWith "\"" && raw.endsWith "\"" then ((raw.drop 1).dropEnd 1).toString else raw
  if bare.startsWith "${!" && (bare.endsWith "_*}" || bare.endsWith "_@}") then
    let start := ((bare.drop 3).dropEnd 2).toString
    ((s.vals.map Prod.fst).filter (·.startsWith start)).mergeSort (· ≤ ·)
  else if bare == "$@" || bare == "${@}" then s.argv
  else if bare.startsWith "${" && bare.endsWith "[@]}" then arrayLookup s ((bare.drop 2).dropEnd 1).toString
  else let x := expandOne s raw
       if x.isEmpty && !raw.contains '"' && !raw.contains '\'' then [] else [x]

private def lexLoop (wordsMode : Bool) : List Char → Option Char → Bool → Nat → Bool → String → List String → List String
  | [], _, _, _, _, acc, out => (if acc.isEmpty then out else acc :: out).reverse
  | '>' :: '&' :: '2' :: cs, none, false, 0, _, acc, out =>
    if wordsMode then
      lexLoop true cs none false 0 true "" (">&2" :: (if acc.isEmpty || acc == "1" then out else acc :: out))
    else lexLoop false cs none false 0 false (acc ++ ">&2") out
  | '>' :: '>' :: cs, none, false, 0, _, acc, out =>
    if wordsMode && acc != "2" then
      lexLoop true cs none false 0 true "" (">>" :: (if acc.isEmpty || acc == "1" then out else acc :: out))
    else lexLoop wordsMode cs none false 0 false (acc ++ ">>") out
  | '>' :: cs, none, false, 0, _, acc, out =>
    if wordsMode && acc != "2" then
      lexLoop true cs none false 0 true "" (">" :: (if acc.isEmpty || acc == "1" then out else acc :: out))
    else lexLoop wordsMode cs none false 0 false (acc.push '>') out
  | '&' :: '&' :: cs, none, false, 0, _, acc, out =>
    if wordsMode then lexLoop true cs none false 0 true "" ("&&" :: (if acc.isEmpty then out else acc :: out))
    else lexLoop false cs none false 0 false (acc ++ "&&") out
  | '|' :: '|' :: cs, none, false, 0, _, acc, out =>
    if wordsMode then lexLoop true cs none false 0 true "" ("||" :: (if acc.isEmpty then out else acc :: out))
    else lexLoop false cs none false 0 false (acc ++ "||") out
  | '|' :: cs, none, false, 0, _, acc, out =>
    if wordsMode then lexLoop true cs none false 0 true "" ("|" :: (if acc.isEmpty then out else acc :: out))
    else lexLoop false cs none false 0 false (acc.push '|') out
  | ';' :: ';' :: cs, none, false, 0, _, acc, out =>
    if wordsMode then lexLoop true cs none false 0 false (acc ++ ";;") out
    else lexLoop false cs none false 0 true "" (";;" :: (if acc.isEmpty then out else acc :: out))
  | c :: cs, quo, esc, nest, wasSpace, acc, out =>
    if esc then lexLoop wordsMode cs quo false nest false (acc.push c) out
    else if c == '\\' && quo != some '\'' then lexLoop wordsMode cs quo true nest false (acc.push c) out
    else if quo == some c then lexLoop wordsMode cs none false nest false (acc.push c) out
    else if quo.isSome then lexLoop wordsMode cs quo false nest false (acc.push c) out
    else if c == '"' || c == '\'' then lexLoop wordsMode cs (some c) false nest false (acc.push c) out
    else if c == '(' then lexLoop wordsMode cs none false (nest+1) false (acc.push c) out
    else if c == ')' then lexLoop wordsMode cs none false (nest-1) false (acc.push c) out
    else if nest == 0 && wasSpace && c == '#' then (if acc.isEmpty then out else acc :: out).reverse
    else if nest == 0 && (if wordsMode then c.isWhitespace else c == ';') then
      lexLoop wordsMode cs none false 0 true "" (if acc.isEmpty then out else acc :: out)
    else lexLoop wordsMode cs none false nest c.isWhitespace (acc.push c) out

def rawWords (s : String) := lexLoop true s.toList none false 0 true "" []
def words (s : ShState) (raw : String) := (rawWords raw).flatMap (expandWord s)
private def splitCmd (b : Loc) : Body :=
  (lexLoop false b.src.toList none false 0 true "" []).filterMap fun src =>
    let src := src.trimAscii.toString
    if src.isEmpty then none else some {b with src,original := b.original.orElse (fun _ => some b.src)}

private structure Here where
  cmd : Loc
  stripTabs : Bool
  term : String
  subst : Bool
  rev : List String := []

private def openHere (b : Loc) : Option Here := do
  let ws := rawWords b.src
  let n := ws.findIdx (fun w => w.startsWith "<<" && !w.startsWith "<<<")
  let tok ← ws[n]?
  let strip := tok.startsWith "<<-"
  let afterOp := (tok.drop (if strip then 3 else 2)).toString
  let label ← if afterOp.isEmpty then ws[n+1]? else some afterOp
  let quoted := label.contains '"' || label.contains '\'' || label.contains '\\'
  let term := String.ofList (label.toList.filter fun c => c != '"' && c != '\'' && c != '\\')
  if term.isEmpty then none else
    return {cmd := {b with src := String.intercalate " " (ws.take n ++ ws.drop (n+(if afterOp.isEmpty then 2 else 1)))},term,stripTabs := strip,subst := !quoted}

def commands (body : Body) : Body := Id.run do
  let mut rev := []
  let mut here : Option Here := none
  for b in body do
    if let some h := here then
      let ln := if h.stripTabs then (b.src.dropWhile (· == '\t')).toString else b.src
      if ln == h.term then
        let cmd := {h.cmd with stdinHere := some (String.join h.rev.reverse,h.subst)}
        rev := (splitCmd cmd).reverse ++ rev
        here := none
      else here := some {h with rev := (ln ++ "\n") :: h.rev}
    else if let some h := openHere b then here := some h
    else rev := (splitCmd b).reverse ++ rev
  if let some h := here then
    rev := (splitCmd {h.cmd with stdinHere := some (String.join h.rev.reverse,h.subst)}).reverse ++ rev
  return rev.reverse

private def hereLoop (s : ShState) : Nat → List Char → String → String
  | 0, _, out | _+1, [], out => out
  | n+1, '$' :: cs, out =>
    let (v,rest) := readDollar s cs
    hereLoop s n rest (out ++ v)
  | n+1, '\\' :: c :: cs, out =>
    if c == '\n' then hereLoop s n cs out else if ['$', '\\','`'].contains c then hereLoop s n cs (out.push c)
    else hereLoop s n cs ((out.push '\\').push c)
  | n+1, c :: cs, out => hereLoop s n cs (out.push c)

def hereValue (s : ShState) (raw : String) := hereLoop s (raw.length+1) raw.toList ""

-- Logical-list separators have their original spelling, so a quoted "&&"
-- or a '|' argument cannot become syntax after parameter expansion.
def andOrRows (ts : List String) : List (String × List String) := Id.run do
  let mut rows := []
  let mut rev := []
  let mut op := ""
  let mut within := false
  for t in ts do
    if !within && (t == "&&" || t == "||") then
      rows := (op,rev.reverse) :: rows
      rev := []
      op := t
    else
      rev := t :: rev
      if t == "[[" then within := true
      if t == "]]" then within := false
  return ((op,rev.reverse) :: rows).reverse

-- In a case selector, advance one row of the wildcard matching table
-- per pattern character. The row is indexed by prefix length of the word.
def caseMatch (s : ShState) (value pat : String) : Bool := Id.run do
  let pat := pat.trimAscii.toString
  let p := expandOne s pat
  if pat.startsWith "\"" || pat.startsWith "'" then return p == value
  let chars := value.toList
  let mut row := true :: List.replicate chars.length false
  for c in p.toList do
    if c == '*' then
      let mut acc := false
      let mut rev := []
      for hit in row do
        acc := acc || hit
        rev := acc :: rev
      row := rev.reverse
    else row := false :: (chars.zip row).map fun (x,ok) => ok && (c == '?' || c == x)
  return row.getLast?.getD false

inductive Part where
  | lit (value : String)
  | sub (expr : String)

-- Locate the closing paren at its own quote/escape depth. Text produced
-- by a substitution is kept as a value; it is never lexed as program text.
private def subText : List Char → Nat → Option Char → Bool → List Char → Option (String × List Char)
  | [], _, _, _, _ => none
  | c :: cs, depth, quote, esc, rev =>
    if esc then subText cs depth quote false (c :: rev)
    else if c == '\\' && quote != some '\'' then subText cs depth quote true (c :: rev)
    else if quote == some c then subText cs depth none false (c :: rev)
    else if quote.isSome then subText cs depth quote false (c :: rev)
    else if c == '\'' || c == '"' then subText cs depth (some c) false (c :: rev)
    else if c == '(' then subText cs (depth+1) none false (c :: rev)
    else if c == ')' then
      if depth == 0 then some (String.ofList rev.reverse,cs)
      else subText cs (depth-1) none false (c :: rev)
    else subText cs depth none false (c :: rev)

private def subParts : Nat → List Char → Option Char → String → List Part
  | 0, cs, _, buf => [.lit (buf ++ String.ofList cs)]
  | _+1, [], _, buf => [.lit buf]
  | n+1, '\\' :: c :: cs, q, buf =>
    if q != some '\'' then subParts n cs q ((buf.push '\\').push c)
    else subParts n (c :: cs) q (buf.push '\\')
  | n+1, '$' :: '(' :: cs, q, buf =>
    if q == some '\'' then subParts n cs q (buf ++ "$(")
    else match subText cs 0 none false [] with
      | none => [.lit (buf ++ "$(" ++ String.ofList cs)]
      | some (code,rest) => .lit buf :: .sub code :: subParts n rest q ""
  | n+1, c :: cs, q, buf =>
    let q' := if q == some c then none else if q.isNone && (c == '\'' || c == '"') then some c else q
    subParts n cs q' (buf.push c)

def substParts (src : String) : List Part :=
  subParts (src.length+1) src.toList none ""

private def wordParen : Nat → List Char → Option Char → Option Char
  | 0, _, _ | _+1, [], _ => none
  | n+1, '\\' :: c :: cs, q =>
    if q == some '\'' then wordParen n (c :: cs) q else wordParen n cs q
  | n+1, '$' :: '(' :: cs, q =>
    if q == some '\'' then wordParen n cs q else
    match subText cs 0 none false [] with
    | some (_,rest) => wordParen n rest q
    | none => none
  | n+1, c :: cs, q =>
    if q == some c then wordParen n cs none
    else if q.isSome then wordParen n cs q
    else if c == '\'' || c == '"' then wordParen n cs (some c)
    else if c == '(' || c == ')' then some c
    else wordParen n cs none

-- Unquoted parentheses are reserved operators, not ordinary word characters.
-- Array assignments and expansions use their own parenthesized grammar.
def unexpectedWordParen (w : String) : Option Char :=
  if w.contains "=(" || w.contains "<(" || w.contains ">(" || w.contains "${" then none
  else wordParen (w.length+1) w.toList none

private def format1 : List Char → List String → String × List String
  | [], vs => ("",vs)
  | '%' :: '%' :: cs, vs =>
    let (s,t) := format1 cs vs
    ("%" ++ s,t)
  | '%' :: c :: cs, vs =>
    let x := vs.head?.getD ""
    let (s,t) := format1 cs (vs.drop 1)
    let v := match c with
      | 'd' | 'i' | 'u' => toString (x.toInt?.getD 0)
      | 'b' => String.ofList (unescape x.toList)
      | 'c' => (x.take 1).toString
      | _ => x
    (v ++ s,t)
  | '\\' :: c :: cs, vs =>
    let (s,t) := format1 cs vs
    (String.singleton (decodeEscape c) ++ s,t)
  | c :: cs, vs =>
    let (s,t) := format1 cs vs
    (String.singleton c ++ s,t)

def formatPrintf (fmt : String) (values : List String) : String := Id.run do
  let mut result := ""
  let mut pending := values
  for _ in List.range (values.length+1) do
    let (next,left) := format1 fmt.toList pending
    result := result ++ next
    if left.isEmpty || left.length == pending.length then break
    pending := left
  return result

end Argc.Words
