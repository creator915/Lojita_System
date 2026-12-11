import Chrom.Types
namespace Chrom.Template

open Chrom.Types

private abbrev Cs := List Char
private abbrev Move := List Tok × Cs

private inductive Dialect | goT | django | twig | hbs deriving BEq

private def atStr (s : String) (xs : Cs) := s.toList.isPrefixOf xs
private def word (c : Char) := c.isAlphanum || c == '_' || c.toNat ≥ 128
private def ws (c : Char) := c.isWhitespace || c == '\x0b' || c == '\x0c'
private def nWhile (p : Char → Bool) (xs : Cs) := (xs.takeWhile p).length
private def seek (stop : Cs → Bool) : Cs → Nat → Nat
  | [], n => n
  | c :: cs, n => if stop (c :: cs) then n else seek stop cs (n+1)

private def cut (k : String) (n : Nat) (xs : Cs) : Move :=
  (if n == 0 then [] else [⟨k, String.ofList (xs.take n)⟩], xs.drop n)

private def chain (m : Move) (f : Cs → Move) : Move :=
  let (ts, rest) := f m.2
  (m.1 ++ ts, rest)

private def quoted (q : Char) (esc : Bool) : Cs → Nat → Option Nat
  | [], _ => none
  | c :: cs, n =>
    if c == q then some (n+1)
    else if esc && c == '\\' then
      match cs with
      | [] => none
      | _ :: tail => quoted q esc tail (n+2)
    else quoted q esc cs (n+1)

private def decimalN (xs : Cs) : Nat :=
  let n := nWhile Char.isDigit xs
  let tail := xs.drop n
  if atStr "." tail then n+1+nWhile Char.isDigit (tail.drop 1) else n

private def goKeywords := "if else end range with template define block break continue and or not call html index slice js len print printf println urlquery eq ne lt le gt ge true false nil".splitOn " "

private def goNum (xs : Cs) : Move := Id.run do
  let ds := xs.drop 1
  for (key, k, pred) in ([("0x", "LiteralNumberHex", fun c => c.isDigit || "abcdef".toList.contains c.toLower),
                          ("0b", "LiteralNumberBin", fun c => c == '0' || c == '1')] :
                          List (String × String × (Char → Bool))) do
    let n := nWhile pred (ds.drop 2)
    if String.ofList ((ds.take 2).map Char.toLower) == key && n > 0 then return cut k (3+n) xs
  let a := decimalN ds
  let r := ds.drop a
  let e := if atStr "e" r || atStr "E" r then
    let sign := if atStr "+" (r.drop 1) || atStr "-" (r.drop 1) then 1 else 0
    let d := nWhile Char.isDigit (r.drop (1+sign))
    if d > 0 then 1+sign+d else 0
    else 0
  if atStr "i" (ds.drop (a+e)) then return cut "LiteralNumber" (2+a+e) xs
  if e > 0 || (ds.take a).contains '.' then return cut "LiteralNumberFloat" (1+a+e) xs
  let oct := nWhile (fun c => c.isDigit && c ≤ '7') ds
  if atStr "0" ds && oct > 1 then return cut "LiteralNumberOct" (1+oct) xs
  return cut "LiteralNumberInteger" (1+a) xs

private def goExpr : Cs → Move
  | [] => ([], [])
  | c :: cs => Id.run do
    let xs := c :: cs
    if ws c then return cut "TextWhitespace" (nWhile ws xs) xs
    if c == '"' || c == '\'' || c == '\x60' then
      if let some n := quoted c (c != '\x60') cs 1 then
        if c != '\'' || n == 3 || atStr "\\" cs then
          return cut (if c == '\'' then "LiteralStringChar" else "LiteralString") n xs
    if word c then
      let n := nWhile word xs
      return cut (if goKeywords.contains (String.ofList (xs.take n)) then "Keyword" else "NameOther") n xs
    if c == '$' && (cs.head?.any word) then return cut "NameOther" (1+nWhile word cs) xs
    if c == '$' || c == '.' then return cut "NameAttribute" (1+nWhile (fun x => word x || x == '.') cs) xs
    if c == '-' && (cs.head?.any Char.isDigit || (atStr "." cs && (cs.drop 1).head?.any Char.isDigit)) then
      return goNum xs
    if atStr ":=" xs then return cut "Operator" 2 xs
    return cut (if "|,()=".toList.contains c then "Operator" else "Error") 1 xs

private def parentsN : Cs → Nat
  | '.' :: '.' :: '/' :: xs => 3 + parentsN xs
  | '.' :: '/' :: xs => 2 + parentsN xs
  | _ => 0

private def nameN (hb : Bool) (xs : Cs) : Nat :=
  let pre := if hb then parentsN xs else 0
  let ys := xs.drop pre
  let nameChar := fun c => word c || c == '-'
  let n := if ys.head?.any (fun c => if hb then c.isAlpha else word c && !c.isDigit) then nWhile nameChar ys else 0
  let tail := ys.drop n
  let ext := if atStr "." tail then seek (fun
    | '.' :: c :: _ => !word c
    | c :: _ => !(word c || (hb && c == '-'))
    | [] => true) tail 0 else 0
  if n+ext == 0 then 0 else pre+n+ext

private def hbsKeywords := ["each", "if", "else", "unless", "with", "in", "log"]

private def hbsExpr : Cs → Move
  | [] => ([], [])
  | c :: cs => Id.run do
    let xs := c :: cs
    if ws c then return cut "Text" (nWhile ws xs) xs
    if c == '"' || c == '\'' then
      if let some n := quoted c true cs 1 then
        return cut (if c == '"' then "LiteralStringDouble" else "LiteralStringSingle") n xs
    let keyN := nWhile (fun x => word x || x == '-') xs
    if keyN > 0 && atStr "=" (xs.drop keyN) then
      return chain (cut "NameAttribute" keyN xs) (cut "Operator" 1)
    let mark := c == '#' || c == '/'
    let body := if mark then cs else xs
    if let some k := hbsKeywords.find? (fun k => atStr k body) then
      return cut "Keyword" (k.length + (if mark then 1 else 0)) xs
    if mark then
      let n := nWhile (fun x => word x || x == '-') cs
      if n > 0 then return cut "NameFunction" (1+n) xs
    if c.isDigit then return cut "LiteralNumber" (decimalN xs) xs
    let n := nameN true xs
    if n > 0 then return cut "NameVariable" n xs
    return cut "Error" 1 xs

private def tagHead (xs : Cs) : Option (String × Move) := do
  if !atStr "{%" xs then none else
  let openTag := cut "CommentPreproc" 2 xs
  let dash := if atStr "-" openTag.2 then 1 else 0
  let space := cut "Text" (dash+nWhile ws (openTag.2.drop dash)) openTag.2
  if !(space.2.head?.any (fun c => word c && !c.isDigit)) then none else
  let name := String.ofList (space.2.takeWhile word)
  let tag := cut "Keyword" name.length space.2
  some (name, openTag.1 ++ space.1 ++ tag.1, tag.2)

private def tagTail (xs : Cs) : Option Move :=
  let n := nWhile ws xs
  let i := if atStr "-%}" (xs.drop n) then n+1 else n
  if atStr "%}" (xs.drop i) then some (chain (cut "Text" i xs) (cut "CommentPreproc" 2)) else none

private def fullTag (name : String) (xs : Cs) : Option Move := do
  let (k, headT) ← tagHead xs
  if name != k then none else
  let m ← tagTail headT.2
  some (headT.1 ++ m.1, m.2)

private def fnTail (xs : Cs) : Option Move := do
  let gap := cut "Text" (nWhile ws xs) xs
  if !gap.2.head?.any (fun c => word c && !c.isDigit) then none else
  some (chain gap (fun rest => cut "NameFunction" (nWhile word rest) rest))

private def djKeywords := "in is not and or if else as with import recursive reversed".splitOn " "
private def twigKeywords := "in is not and or else elseif defined b-and b-or b-xor".splitOn " "

private def djExpr (twig tag : Bool) : Cs → Move
  | [] => ([], [])
  | c :: cs => Id.run do
    let xs := c :: cs
    if ws c then return cut "Text" (nWhile ws xs) xs
    let ys := if c == ':' then cs else xs
    if let q :: rest := ys then
      if q == '"' || q == '\'' then
        if let some n := quoted q true rest (if c == ':' then 2 else 1) then
          return cut (if q == '"' then "LiteralStringDouble" else "LiteralStringSingle") n xs
    if c == '|' then
      if let some m := fnTail cs then return (⟨"Operator","|"⟩ :: m.1, m.2)
    if c.isDigit then return cut "LiteralNumber" (decimalN xs) xs
    let w := String.ofList (xs.takeWhile word)
    if !w.isEmpty then
      let tail := xs.drop w.length
      let gap := nWhile ws tail
      let second := String.ofList ((tail.drop gap).takeWhile word)
      if gap > 0 && (if twig then ["starts with","ends with"] else ["with context","without context","ignore missing"]).contains (w ++ " " ++ second) then
        return cut "Keyword" (w.length+gap+second.length) xs
      if w == "is" && gap > 0 then
        let neg := second == "not" && (tail.drop (gap+3)).head?.any ws
        let more := if neg then chain (cut "Text" gap tail) (cut "Keyword" 3) else ([],tail)
        if let some fn := fnTail more.2 then
          return (⟨"Keyword",w⟩ :: more.1 ++ fn.1, fn.2)
      let kw := if twig then twigKeywords else djKeywords
      if twig && w == "b" then
        let op := String.ofList (xs.takeWhile (fun x => word x || x == '-'))
        if kw.contains op then return cut "Keyword" op.length xs
      if kw.contains w then return cut "Keyword" w.length xs
      if (if twig then ["parent","block","loop"] else ["loop","forloop","block","super"]).contains w then
        return cut "NameBuiltin" w.length xs
      if (if twig then ["true","false","none","null"].contains w.toLower else
        ["True","False","None","true","false","none","_"].contains w) then return cut "KeywordPseudo" w.length xs
    let n := nameN false xs
    if n > 0 then return cut "NameVariable" n xs
    if "[](){},<>=*/+-:~".toList.contains c then return cut "Operator" 1 xs
    return cut (if tag then "Punctuation" else "Error") 1 xs

private def goComment (xs : Cs) : Option Move := do
  if !(atStr "{{/*" xs || atStr "{{- /*" xs) then none else
  let n := seek (fun ys => atStr "*/}}" ys || atStr "*/ -}}" ys) xs 0
  let rest := xs.drop n
  if rest.isEmpty then none else some (cut "CommentMultiline" (n + (if atStr "*/}}" rest then 4 else 6)) xs)

private def blockBody (d : Dialect) (name : String) (tag : Move) : Option Move := do
  let special := if d == .twig then ["raw","verbatim"] else ["raw","comment"]
  if !special.contains name then none else
  let opening ← tagTail tag.2
  let closeTag := fullTag ("end" ++ name)
  let n := seek (fun ys => atStr "{%" ys && (closeTag ys).isSome) opening.2 0
  let body := cut (if d == .twig then "Other" else if name == "comment" then "Comment" else "Text") n opening.2
  let closing ← closeTag body.2
  some (tag.1 ++ opening.1 ++ body.1 ++ closing.1, closing.2)

private def outer (lit : String → List Tok) (d : Dialect) (xs : Cs) : String × Move := Id.run do
  let dj := d == .django || d == .twig
  if dj && atStr "{#" xs then
    let n := seek (atStr "#}") (xs.drop 2) 0
    if atStr "#}" (xs.drop (2+n)) then return ("", cut "Comment" (4+n) xs)
  if dj then
    if let some (name, tag) := tagHead xs then
      if let some m := blockBody d name tag then return ("", m)
      return ("%}", tag)
  if atStr "{{" xs then
    if d == .goT then
      if let some m := goComment xs then return ("", m)
      return ("}}", cut "CommentPreproc" (if atStr "{{-" xs then 3 else 2) xs)
    if d == .hbs then
      if atStr "{{!" xs then
        let revLine := (xs.takeWhile (· != '\n')).reverse
        let back := seek (atStr "}}") revLine 0
        if back < revLine.length then return ("", cut "Comment" (revLine.length-back) xs)
      if atStr "{{{" xs then return ("}}}", cut "CommentSpecial" 3 xs)
      if atStr "{{>" xs || atStr "{{#>" xs then
        return ("}}", chain (cut "CommentPreproc" 2 xs) (cut "Keyword" (if atStr "{{>" xs then 1 else 2)))
    return ("}}", cut "CommentPreproc" 2 xs)
  let n := 1 + seek (fun ys => atStr "{{" ys || (dj && (atStr "{%" ys || atStr "{#" ys))) (xs.drop 1) 0
  return ("", lit (String.ofList (xs.take n)), xs.drop n)

private def inner (d : Dialect) (closing : String) (xs : Cs) : String × Move :=
  if atStr closing xs then
    ("", cut (if closing == "}}}" then "CommentSpecial" else "CommentPreproc") closing.length xs)
  else if d == .goT then
    if atStr "-}}" xs then ("", cut "CommentPreproc" 3 xs) else (closing, goExpr xs)
  else if d == .hbs then (closing, hbsExpr xs)
  else
    let n := nWhile ws xs
    if atStr ("-" ++ closing) (xs.drop n) then
      ("", chain (cut "Text" (n+1) xs) (cut "CommentPreproc" closing.length))
    else (closing, djExpr (d == .twig) (closing == "%}") xs)

private def scan (lit : String → List Tok) (d : Dialect) : Nat → String → Cs → List Tok → List Tok
  | 0, _, _, acc | _, _, [], acc => acc.reverse
  | fuel+1, closing, c :: cs, acc =>
    let (next, ts, rest) := if closing.isEmpty then outer lit d (c :: cs) else inner d closing (c :: cs)
    scan lit d fuel next rest (ts.reverse ++ acc)

def lex (html : String → List Tok) (lang src : String) : Option (List Tok) := do
  let (d, useHtml) ← match lang.toLower with
    | "go template" | "go-template" | "go text template" | "go-text-template" => some (Dialect.goT, false)
    | "go html template" | "go-html-template" => some (.goT, true)
    | "django" | "jinja" | "django/jinja" => some (.django, false)
    | "twig" => some (.twig, false)
    | "handlebars" | "hbs" => some (.hbs, false)
    | _ => none
  let xs := src.toList
  some (scan (if useHtml then html else fun s => [⟨"Other",s⟩]) d xs.length "" xs [])

end Chrom.Template

