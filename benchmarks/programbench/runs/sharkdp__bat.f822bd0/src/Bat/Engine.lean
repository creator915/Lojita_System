import LojitaCtx.Posix.Types
import Bat.Types
import Bat.Cli
import Bat.Catalog
import Bat.Select
import Bat.Content
import Bat.Layout
import Bat.Palette
namespace Bat.Engine
open LojitaCtx.Posix Bat.Types Bat.Cli Bat.Select

def parseRegistry (data : String) : List (String × List String) :=
  (data.splitOn "\n").filterMap fun s =>
    match s.splitOn ":" with
    | [n,es] => some (n,((es.replace "container,volume,network,kube,image,build,pod,artifact" "container;volume;network;kube;image;build;pod;artifact").splitOn ",").map (fun e => e.replace ";" ","))
    | _ => none

def registry := parseRegistry Bat.Catalog.languages

def registryFor (os : Options) :=
  if has os "syntax-data" then parseRegistry (getOpt os "syntax-data") else registry

def lookupIn (rows : List (String × List String)) (s : String) : Option String :=
  let name := s.toLower
  ((rows.find? (fun row => row.1.toLower == name)).orElse fun _ =>
    rows.find? (fun row => row.2.any (fun ext => ext.toLower == name))).map Prod.fst

def lookup := lookupIn registry

def detectLine (first : String) : Option String := Id.run do
  if first.startsWith "#!" then
    for (tag,name) in [("python","Python"),("perl","Perl"),("node","JavaScript (Babel)"),
        ("ruby","Ruby"),("fish","Fish"),("sh","Bourne Again Shell (bash)"),("php","PHP")] do
      if first.contains tag then return some name
  if first.startsWith "diff --git " || first.startsWith "--- " then return some "Diff"
  if first.startsWith "<?xml" then return some "XML"
  if first.toLower.startsWith "<!doctype html" || first.toLower.startsWith "<html" then return some "HTML"
  if first.startsWith "<?php" then return some "PHP"
  return none

-- Wildcards consume Unicode scalars. For '*' the suffix matches at any later offset.
def classMatches (pat : List Char) (ch : Char) : Bool :=
  match pat with
  | a :: '-' :: b :: rest => (a <= ch && ch <= b) || classMatches rest ch
  | a :: rest => a == ch || classMatches rest ch
  | [] => false

def globSimple (pat s : String) : Bool := Id.run do
  if !pat.contains '*' && !pat.contains '?' && !pat.contains '[' then return pat == s
  let mut row := true :: List.replicate s.length false
  let mut xs := pat.toList
  for _ in [:xs.length] do
    let ch :: rest := xs | break
    xs := rest
    if ch == '*' then
      let k := (row.takeWhile (!·)).length
      row := List.replicate k false ++ List.replicate (row.length-k) true
    else if ch == '[' then
      let cls := xs.takeWhile (· != ']')
      xs := xs.drop (cls.length+1)
      let inv := cls.head? == some '!' || cls.head? == some '^'
      let items := if inv then cls.drop 1 else cls
      row := false :: List.zipWith (fun b t => b && (classMatches items t != inv)) row s.toList
    else
      row := false :: List.zipWith (fun b t => b && (ch == '?' || ch == t)) row s.toList
  return row.getLast?.getD false

def glob (pat s : String) : Bool :=
  match pat.splitOn "{" with
  | [left,right] =>
    match right.splitOn "}" with
    | [choices,tail] => (choices.splitOn ",").any fun g => globSimple (left ++ g ++ tail) s
    | _ => false
  | _ => globSimple pat s

def mapping (s : String) : Result (String × String) := do
  let [g,lang] := s.splitOn ":" | throw (batError "Invalid syntax mapping. The format of the -m/--map-syntax option is '<glob-pattern>:<syntax-name>'. For example: '*.cpp:C++'.")
  let err := fun (s : String) => batError ("error parsing glob '" ++ g ++ "': " ++ s)
  if g.contains '[' && !g.contains ']' then throw (err "unclosed character class; missing ']'")
  if g.contains '{' && !g.contains '}' then throw (err "unclosed alternate group; missing '}' (maybe escape '{' with '[{]'?)")
  if g.contains '}' && !g.contains '{' then throw (err "unopened alternate group; missing '{' (maybe escape '}' with '[}]'?)")
  for part in (g.splitOn "[").drop 1 do
    if let x :: '-' :: y :: _ := part.toList then
      if x > y && y != ']' then throw (err ("invalid range; '" ++ String.singleton x ++ "' > '" ++ String.singleton y ++ "'"))
  return (g,lang)

def resolve (rows : List (String × List String)) (s : String) : Result String :=
  match lookupIn rows s with
  | some lang => .ok lang
  | none => .error (batError ("unknown syntax: '" ++ s ++ "'"))

def language (c : Config) (path first : String) : Result String := do
  if c.showAll || (!c.color && getOpt c.opts "strip-ansi" != "auto") then return "Plain Text"
  let rows := registryFor c.opts
  if has c.opts "language" then return ← resolve rows (getOpt c.opts "language")
  let suffixes := vals c.opts "ignored-suffix" ++ [".bak",".old",".orig","~",".swp",".save",".dpkg-old",".dpkg-new",".rpmnew",".rpmsave"]
  let name := (path.splitOn "/").getLast?.getD path
  let name := match suffixes.find? (fun suf => name.endsWith suf) with
    | some suffix => (name.dropEnd suffix.length).toString
    | none => name
  for m in (vals c.opts "map-syntax").reverse do
    let (g,syntaxName) ← mapping m
    if glob g path || glob g name then return ← resolve rows syntaxName
  let lower := name.toLower
  if let some (lang,_) := rows.find? (fun row => row.2.any (fun ext => ext.toLower == lower)) then return lang
  for (lang,exts) in rows do
    if exts.any (fun e => (e.startsWith "*." && lower.endsWith (e.drop 1).toString) ||
        lower.endsWith ("." ++ e.toLower)) then return lang
  if let some syntaxName := detectLine first then return syntaxName
  if has c.opts "fallback-syntax" then return ← resolve rows (getOpt c.opts "fallback-syntax")
  return "Plain Text"

structure Output where
  raw : Bytes := []
  err : String := ""
  code : UInt32 := 0
  deriving Inhabited

def toOutput (r : Reply) : Output := ⟨bytes r.out,r.err,r.code⟩

def splitLines (bs : Bytes) : List Bytes := Id.run do
  let mut current := []
  let mut lines := []
  for b in bs do
    current := b :: current
    if b == 10 then
      lines := current.reverse :: lines
      current := []
  if !current.isEmpty then lines := current.reverse :: lines
  return lines.reverse

structure SyntaxState where
  terminal : Bat.Content.Sgr := #[]
  inList : Bool := false
  fence : Option String := none
  deriving Inhabited

def spansOf (cfg : Config) (pal : List Span) (lang : String) (line : Bytes) (state : SyntaxState) (underline : Bool) : List Span × String × SyntaxState :=
  let (spans,eol) := Bat.Content.process cfg lang line
  if cfg.showAll then (spans,eol,state) else
  let md := cfg.color && lang == "Markdown"
  let raw := if md then (spans.headD ("","")).1.trimAsciiStart.toString else ""
  let fenceLine := md && raw.startsWith "\u0060\u0060\u0060"
  let current := if fenceLine then lang else state.fence.getD lang
  let fence := if !fenceLine then state.fence else if state.fence.isSome then none
    else some ((lookup (raw.drop 3).toString.trimAscii.toString).getD "Plain Text")
  let listItem := md && ["- ","+ ","* "].any (fun k => raw.startsWith k)
  let painted := if cfg.color then spans.flatMap (fun s => Bat.Palette.paint cfg pal current s.1 state.inList) else spans
  let painted := if !underline then painted else
    let t := (spans.headD ("","")).1
    let endToken := current == "Python" && !t.contains '#' ||
      t.toList.getLast?.any (fun ch => ")]};\"'".contains ch || ch.isDigit)
    if painted.isEmpty || (!eol.isEmpty && cfg.color && current != "Plain Text" && endToken)
      then painted ++ [("","")] else painted
  let (styled,terminal) := Bat.Content.ansiSpans painted state.terminal underline
  (styled,eol,{terminal, fence, inList := listItem})

def printInput (st : Settings) (sel : Selection) (info0 : Info) (marks : Marks)
    (bs : Bytes) : Result Output := do
  let cfg := st.cfg
  if !st.pretty && !cfg.showAll && !sel.diff && sel.ranges.isEmpty && sel.limit.isNone then
    return { raw := bs }
  let (binary,body) := if st.pretty then Bat.Content.decode cfg bs else (false,bs)
  let info := { info0 with empty := bs.isEmpty, binary }
  let lang ← if st.pretty then language cfg info.name (str ((body.take 1024).takeWhile (· != 10))) else pure ""
  if bs.isEmpty && has cfg.opts "quiet-empty" then return {}
  let hidden := binary && !cfg.showAll && getOpt cfg.opts "binary" != "as-text"
  let lines := if hidden then [] else splitLines body
  let total := lines.length
  let mut raw : List Bytes := []
  let mut filtered : List Line := []
  let pal := if cfg.color && !cfg.showAll && lang != "Plain Text" then Bat.Palette.styles cfg else []
  let mut state := ({} : SyntaxState)
  let mut blanks := 0
  let mut gap := false
  for line in lines, n in [1:total+1] do
    if !selected sel marks total n then
      gap := !filtered.isEmpty
      continue
    if sel.limit.isSome then
      blanks := if line == [10] || line == [13,10] then blanks+1 else 0
      if blanks > sel.limit.getD 1 then continue
    if !st.pretty then
      if cfg.showAll then
        let (parts,eol) := Bat.Content.process cfg lang line
        raw := bytes (String.join (parts.map Prod.fst) ++ eol) :: raw
      else raw := line :: raw
    else
      let highlighted := sel.highlights.any (inside 0 n)
      let (spans,eol,next) := spansOf cfg pal lang line state (highlighted && cfg.theme == "ansi")
      state := next
      filtered := { number := n, spans, eol, snip := gap, highlighted,
                    change := (marks.lookup n).getD "" } :: filtered
    gap := false
  if !st.pretty then return { raw := raw.reverse.flatten }
  return { raw := bytes (Bat.Layout.render cfg info filtered.reverse) }

def run (st : Settings) (sel : Selection) (info : Info) (marks : Marks) (bs : Bytes) :=
  match printInput st sel info marks bs with
  | .ok out => out
  | .error e => toOutput e

end Bat.Engine
