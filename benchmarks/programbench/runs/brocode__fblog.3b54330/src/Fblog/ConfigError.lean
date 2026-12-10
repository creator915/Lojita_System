import Fblog.Types
namespace Fblog.ConfigError
open Fblog.Types

private def rep (n : Nat) (c : Char) := String.ofList (List.replicate n c)

structure Issue where
  offset : Nat
  width : Nat
  message : String

def format (line : String) (nr : Nat) (d : Issue) : String :=
  let label := toString nr
  let margin := rep label.length ' ' ++ " |"
  "Could not parse config file: TOML parse error at line " ++ label ++ ", column " ++ toString (d.offset + 1) ++
    "\n" ++ margin ++ "\n" ++ label ++ " | " ++ line ++ "\n" ++ margin ++ " " ++ rep d.offset ' ' ++ rep (max d.width 1) '^' ++
    "\n" ++ d.message ++ "\n\n"

private def seqKey (s : String) := ["time_keys","message_keys","level_keys","dump_all_exclude","always_print_fields"].contains s
private def stringKey (s : String) := s == "main_line_format" || s == "additional_value_format" || s.startsWith "level_map."
private def bareKey (c : Char) := c.isAlphanum || c == '_' || c == '-' || c == '.'
private def trimQ (s : String) := (s.dropWhile (fun c => c == '"' || c == '\'') |>.dropEndWhile (fun c => c == '"' || c == '\'')).toString

private def typeName (s : String) :=
  if s == "true" || s == "false" then "boolean `" ++ s ++ "`"
  else if s.startsWith "[" then "sequence"
  else if s.startsWith "{" then "map"
  else if s.startsWith "\"" || s.startsWith "'" then "string " ++ quote (trimQ s)
  else if s.contains "." then "floating point `" ++ s ++ "`"
  else "integer `" ++ s ++ "`"

private def atomErr (s : String) :=
  if s.startsWith "n" then "invalid float, expected `nan`" else if s.startsWith "i" then "invalid float, expected `inf`"
  else if s.startsWith "t" || s.startsWith "f" then "invalid boolean, expected `true` or `false`"
  else "string values must be quoted, expected literal string"

private def scalarIssue (s expected : String) (pos : Nat) : Option Issue :=
  let s := s.trimAscii.toString
  let token := String.ofList (s.toList.takeWhile fun c => !(c.isWhitespace || c == ',' || c == ']' || c == '}' || c == '#'))
  let q := s.toList.headD ' '
  let v := if q == '"' || q == '\'' then
             let body := (s.toList.drop 1).takeWhile (· != q)
             String.ofList (q :: body ++ [q])
           else token
  if s.isEmpty then some ⟨pos,1,"string values must be quoted, expected literal string"⟩
  else if (q == '"' || q == '\'') && !(s.toList.drop 1).contains q then
    some ⟨pos+s.length,1,if q == '"' then "invalid basic string, expected `\"`" else "invalid literal string, expected `'`"⟩
  else if q.isAlpha && !(["false","true","nan","inf"].contains token) then some ⟨pos,token.length,atomErr token⟩
  else if expected.isEmpty || expected == "a string" && (q == '"' || q == '\'') then none
  else some ⟨pos,max v.length 1,"invalid type: " ++ typeName v ++ ", expected " ++ expected⟩

private def arrayIssue (cs : List Char) (pos : Nat) : Option Issue :=
  let parts := (String.ofList cs).splitOn ","
  let (_,bad) := parts.foldl (fun (st : Nat × Option Issue) part =>
    let v := part.trimAscii.toString
    let loc := st.1 + (part.toList.takeWhile Char.isWhitespace).length
    (st.1+part.length+1, st.2.or (if v.isEmpty then none else scalarIssue v "a string" loc))) (pos,none)
  bad

private def lineIssue (line sect : String) (seen : List String) (last : Bool) : Option Issue := Id.run do
  let c := line.trimAscii.toString
  let leading := (line.toList.takeWhile Char.isWhitespace).length
  if c.isEmpty || c.startsWith "#" then return none
  if c.startsWith "[" then
    if !c.contains "]" then return some ⟨line.length,1,"unclosed table, expected `]`"⟩
    let header := (c.dropWhile (· == '[') |>.takeWhile (· != ']')).trimAscii.toString
    let array := c.startsWith "[["
    if !array && seen.contains ("[" ++ header) then return some ⟨leading+1,header.length,"duplicate key"⟩
    let expected := if stringKey header then "a string" else if seqKey header then (if array then "a string" else "a sequence") else if header == "level_map" && array then "a map" else ""
    if !expected.isEmpty then
      let typ := if array && !seqKey header then "sequence" else "map"
      return some ⟨leading,c.length,"invalid type: " ++ typ ++ ", expected " ++ expected⟩
    return none
  if c.startsWith "{" || c.startsWith "}" then return some ⟨leading,1,"invalid key-value pair, expected key"⟩
  let segs := c.splitOn "="
  let k := (segs.headD "").trimAscii.toString
  let eqPos := leading + (segs.headD "").length
  let key := trimQ k
  if k.isEmpty then return some ⟨leading,1,"unquoted keys cannot be empty, expected letters, numbers, `-`, `_`"⟩
  if segs.length < 2 then
    let first := c.toList.takeWhile (fun ch => !ch.isWhitespace)
    return some ⟨leading+first.length+((c.toList.drop first.length).takeWhile Char.isWhitespace).length,1,"key with no value, expected `=`"⟩
  if !k.startsWith "\"" && !k.startsWith "'" then
    let accepted := k.toList.takeWhile bareKey
    if accepted.length < k.length then
      let tail := k.toList.drop accepted.length
      if tail.headD ' ' |>.isWhitespace then return some ⟨leading+accepted.length+(tail.takeWhile Char.isWhitespace).length,1,"key with no value, expected `=`"⟩
      return some ⟨leading+accepted.length,1,"invalid unquoted key, expected letters, numbers, `-`, `_`"⟩
  if seen.contains (sect ++ "." ++ key) then return some ⟨leading,k.length,"duplicate key"⟩
  let raw := (line.drop (eqPos+1)).toString
  let v := raw.trimAscii.toString
  let pos := eqPos+1+(raw.toList.takeWhile Char.isWhitespace).length
  let expected := if sect == "level_map" || stringKey key then "a string" else if seqKey key then "a sequence" else if key == "level_map" then "a map" else ""
  if v.startsWith "[" then
    if !v.contains "]" then return (if last then some ⟨line.length,1,"unclosed array, expected `]`"⟩ else none)
    if expected == "a sequence" then return arrayIssue ((v.toList.drop 1).takeWhile (· != ']')) (pos+1)
    if !expected.isEmpty then return some ⟨pos,v.length,"invalid type: sequence, expected " ++ expected⟩
  else if v.startsWith "{" then
    if v.startsWith "{{" then return some ⟨pos+1,1,"missing key for inline table element, expected key"⟩
    if last && !v.contains "}" then return some ⟨line.length,1,"unclosed inline table, expected `}`"⟩
    if expected == "a map" then
      let fields := (v.drop 1 |>.takeWhile (· != '}')).toString.splitOn ","
      let mut start := pos+1
      for part in fields do
        let (keyPart,tail) := part.toList.span (· != '=')
        if !tail.isEmpty then
          let cs := tail.drop 1
          let x := (String.ofList cs).trimAscii.toString
          let xPos := start + keyPart.length + 1 + (cs.takeWhile Char.isWhitespace).length
          if x.startsWith "[" then return some ⟨xPos,x.length,"invalid type: sequence, expected a string"⟩
          if let some d := scalarIssue x "a string" xPos then return some d
        start := start+part.length+1
    if !expected.isEmpty && expected != "a map" then return some ⟨pos,v.length,"invalid type: map, expected " ++ expected⟩
  else return scalarIssue v expected pos
  return none

def diagnose (src : String) : String := Id.run do
  let arr := ((src.replace "\r\n" "\n").splitOn "\n").toArray
  let mut seen : List String := []
  let mut sect := ""
  for i in [:arr.size] do
    let ln := arr[i]?.getD ""
    let trailingLf := i+2 == arr.size && arr[i+1]? == some ""
    if let some d := lineIssue ln sect seen (i+1 == arr.size || trailingLf) then
      let d := if trailingLf && (d.message.startsWith "unclosed array" || d.message.startsWith "unclosed inline") then {d with offset := ln.length+1} else d
      return format ln (i+1) d
    let s := ln.trimAscii.toString
    if s.startsWith "[" then
      sect := (s.dropWhile (· == '[') |>.takeWhile (· != ']')).trimAscii.toString
      seen := ("[" ++ sect) :: seen
    else if s.contains "=" then seen := (sect ++ "." ++ trimQ ((s.splitOn "=").headD "").trimAscii.toString) :: seen
  return format (arr[0]?.getD "") 1 ⟨0,1,"invalid key-value pair, expected key"⟩

end Fblog.ConfigError
