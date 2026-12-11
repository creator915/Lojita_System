import Delta.Types
import Delta.Style
import Delta.Config
import Delta.Body
import Delta.Edits
import Delta.Header
import Delta.Metadata
namespace Delta.Render
open Delta.Types Delta.Style Delta.Body Delta.Header Delta.Config

structure Conflict where
  ours : String
  phase : Nat := 0
  ancestor : List String := []
  a : List String := []
  b : List String := []

structure State where
  conflict : Option Conflict := none
  trailingTitle : String := ""
  file : Option FileInfo := none
  git : Bool := false
  inHunk : Bool := false
  combined : Bool := false
  waitHeader : Option Hunk := none
  loc : Pos := {}
  minus : List String := []
  plus : List String := []
  out : Array String := #[]

def add (st : State) (s : String) : State :=
  if s.isEmpty then st else {st with out := st.out.push s}

def flush (c : Cfg) (st : State) : State :=
  if st.minus == [] && st.plus == [] then st else
    let s := changes c st.loc st.minus.reverse st.plus.reverse
    let loc := {st.loc with m := st.loc.m+st.minus.length, p := st.loc.p+st.plus.length}
    add {st with loc, minus := [], plus := []} s

def finishFile (c : Cfg) (st : State) (eof : Bool) : State :=
  match st.file with
  | none => st
  | some f =>
    let showFile := f.haveNew || (eof && !f.haveOld)
    let st := {st with file := none, loc := {st.loc with path := pathOf f}}
    if showFile then add st (fileHeading c f) else st

def fileRaw (c : Cfg) := c.flag "color-only" || ((words (styleSpec c "file-style")).contains "raw" && (border c "file").none)

def isCommit (c : Cfg) (s : String) :=
  let pat := c.get "commit-regex" "^commit "
  if pat == "^commit " then s.startsWith "commit " else Edits.regexTest pat s

def expand (c : Cfg) (s : String) := if c.tabs == 0 || !s.contains '\t' then s else s.replace "\t" (spaces (min 10000 c.tabs))

def truncateLine (c : Cfg) (s : String) : String :=
  let n := c.num "max-line-length" 3000
  if n == 0 || n >= s.utf8ByteSize || s.startsWith "@@" || columns s <= n then s
  else take (strip s) (n-1) ++ esc ++ "7m→" ++ reset

def remap (c : Cfg) (p : Paint) : Paint := Id.run do
  for rule in (c.get "map-styles").splitOn "," do
    if let [a,b] := rule.splitOn "=>" then
      if parseStyle c (trim a) == p then return parseStyle c (trim b)
  return p

def customRaw (c : Cfg) (pos : Pos) (raw kind : String) : Option String := do
  guard (raw.startsWith "\x1b[" && c.get "inspect-raw-lines" != "false" && !c.side)
  let (ink,x) :: rest := scanAnsi raw | none
  guard (ink.lit && ink != parseStyle c (if kind == "plus" then "green" else "red"))
  let head := numbers c pos kind true false ++ numbers c pos kind false false
  let mark := if c.keep then [(paint c (kind ++ "-style"),take x 1)] else []
  let runs := ((ink,drop x 1)::rest).map fun (p,s) => (remap c p,expand c s)
  let fill := if c.variableWidth || !hasFill (remap c ink) then "" else (remap c ink).wrap (esc ++ "0K")
  return printRuns (head ++ mark ++ runs) ++ fill ++ "\n"

def conflictTitle (c : Cfg) (ours base : Bool) (name : String) : String :=
  let key := "merge-conflict-" ++ (if ours then "ours" else "theirs") ++ "-diff-header"
  let d := border c key
  let s := if base then "ancestor " ++ c.get "right-arrow" "⟶  " ++ " " ++ name ++ (if d.box then " " else "") else name
  if (words (styleSpec c (key ++ "-style"))).contains "omit" then "" else
    decorate c d ((paint c (key ++ "-style")).wrap s)

def conflictStep (c : Cfg) (st : State) (cf : Conflict) (s : String) : State :=
  if s.startsWith "|||||||" then {st with conflict := some {cf with phase := 1}}
  else if s.startsWith "=======" then {st with conflict := some {cf with phase := 2}}
  else if s.startsWith ">>>>>>>" then
    let repeatSym := fun sym => String.join (List.replicate (min 100000 c.width) sym) ++ "\n"
    let lhs := conflictTitle c true (!cf.ancestor.isEmpty) cf.ours
    let rhs := conflictTitle c false (!cf.ancestor.isEmpty) (trim (drop s 7))
    let v := cf.ancestor.reverse
    let loc := {st.loc with m := st.loc.m+v.length,p := st.loc.p+cf.a.length}
    let next := {loc with m := loc.m+v.length,p := loc.p+cf.b.length}
    let txt := repeatSym (c.get "merge-conflict-begin-symbol" "▼") ++ lhs ++ changes c st.loc v cf.a.reverse ++
      rhs ++ changes c loc v cf.b.reverse ++ repeatSym (c.get "merge-conflict-end-symbol" "▲")
    add {st with conflict := none, loc := next} txt
  else
    let cf := match cf.phase with
      | 0 => {cf with a := s :: cf.a}
      | 1 => {cf with ancestor := s :: cf.ancestor}
      | _ => {cf with b := s :: cf.b}
    {st with conflict := some cf}

def combinedLine (c : Cfg) (st : State) (sign val : String) : State :=
  if let some cf := st.conflict then conflictStep c st cf val
  else if val.startsWith "<<<<<<<" && !(c.flag "raw" || c.flag "color-only") then
    {st with conflict := some {ours := trim (drop val 7)}}
  else
    let kind := if sign.contains '-' then "minus" else if sign.contains '+' then "plus" else "zero"
    let (run,p) := code {c with keep := false} st.loc.path kind {line := val}
    let gutter := numbers c st.loc kind true false ++ numbers c st.loc kind false false
    let fill := if !c.variableWidth && hasFill p then p.wrap (esc ++ "0K") else ""
    let loc := {st.loc with m := st.loc.m + (if kind == "plus" then 0 else 1), p := st.loc.p + (if kind == "minus" then 0 else 1)}
    add {st with loc} (printRuns (gutter ++ (p,sign) :: run) ++ fill ++ "\n")

def bodyLine (c : Cfg) (st : State) (s raw : String) : State := Id.run do
  let n := if st.combined then 2 else 1
  let sign := take s n
  let val := expand c (drop s n)
  if st.combined then return combinedLine c st sign val
  if sign.contains '-' || sign.contains '+' then
    let minus := sign.contains '-'
    let mut st := st
    if (minus && !st.plus.isEmpty) || max st.minus.length st.plus.length > c.num "line-buffer-size" 32 then st := flush c st
    if let some x := customRaw c st.loc raw (if minus then "minus" else "plus") then
      st := flush c st
      let loc := if minus then {st.loc with m := st.loc.m+1} else {st.loc with p := st.loc.p+1}
      return add {st with loc} x
    return if minus then {st with minus := val::st.minus} else {st with plus := val::st.plus}
  let st := flush c st
  if s.startsWith " " then
    let loc := {st.loc with m := st.loc.m+1,p := st.loc.p+1}
    return add {st with loc} (contextLine c st.loc val)
  return add st (raw ++ "\n")

def step (c : Cfg) (st : State) (input : String) : State := Id.run do
  let raw := truncateLine c input
  let s := strip raw
  let mut st := st
  if let some h := st.waitHeader then st := add {st with waitHeader := none} (hunkHeading c h)
  if s.startsWith "diff " then
    st := finishFile c (flush c st) true
    let f := startFile s
    st := {st with file := some f, git := f.git, inHunk := false, trailingTitle := "", conflict := none}
    return if fileRaw c then add st (raw ++ "\n") else st
  if isCommit c s then
    st := finishFile c (flush c st) true
    return add {st with git := true, inHunk := false} (simple c "commit" raw)
  if s.startsWith "@@" then
    if let some h := parseHunk ((st.file.map pathOf).getD st.loc.path) raw then
      if let some f := st.file then
        if !f.git && fileRaw c && !(c.flag "color-only") then
          st := {st with trailingTitle := "\n" ++ transform c f.src ++ " " ++ c.get "right-arrow" "⟶  " ++ " " ++ transform c f.dst ++ "\n"}
      st := finishFile c (flush c st) false
      return {st with inHunk := true, combined := h.combined, waitHeader := some h, loc := h.loc, file := none}
  if !st.git && s.startsWith "--- " then
    st := finishFile c (flush c st) false
    st := {st with inHunk := false, file := some {git := false}}
  if s.startsWith "Only in " then
    st := finishFile c (flush c st) true
    return add {st with inHunk := false} (if fileRaw c then raw ++ "\n" else "\n" ++ simple c "file" raw)
  if let some file := st.file then
    st := {st with file := some (note file s)}
    if fileRaw c then
      if !(c.flag "color-only") && s.startsWith "Binary files " then return st
      if c.flag "color-only" && (s.startsWith "+++ " || s.startsWith "--- ") && !(words (styleSpec c "file-style")).contains "omit" then
        return add st (simple c "file" raw)
      return add st (raw ++ "\n")
    return st
  if st.inHunk then return bodyLine c st s raw
  return add st (raw ++ "\n")

def render (c : Cfg) (input : String) : String := Id.run do
  let xs := (lines input).map fun s => if s.endsWith "\r" then take s (s.length-1) else s
  if c.flag "parse-ansi" then return String.join (xs.map explain)
  if let some s := Metadata.renderMeta c (fun spec => (parseStyle c spec).wrap) (fun path s => highlighted c path s) xs then return s
  let st := xs.foldl (step c) {}
  let st := add st st.trailingTitle
  return String.join (finishFile c (flush c st) true).out.toList
end Delta.Render
