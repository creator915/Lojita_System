import Argc.Types
namespace Argc.Man

open Argc.Types

-- A roff text span and an entire text line have different escaping rules.
private def inlineText (s : String) : String :=
  (s.replace "\\" "\\\\").replace "-" "\\-"

private def textLine (s : String) : String :=
  (if s.startsWith "." || s.startsWith "'" then "\\&" else "") ++ inlineText s

private def controlArg (s : String) : String :=
  if s.contains ' ' then "\"" ++ s ++ "\"" else s

private def bold (s : String) := "\\fB" ++ inlineText s ++ "\\fR"
private def italic (s : String) := "\\fI" ++ inlineText s ++ "\\fR"

private def breaks (s : String) : List String :=
  (s.splitOn "\n").flatMap fun l => [".br", inlineText l]

private def sectionLines (title : String) (ls : List String) : List String :=
  (".SH " ++ controlArg title) :: ls

private def withPrefix (pre s : String) : String :=
  if s.isEmpty || s.startsWith "-" || s.startsWith "+" then s else pre ++ s

private def primarySwitch (p : Param) : String :=
  if !p.longName.isEmpty then withPrefix "--" p.longName
  else if !p.shortName.isEmpty then withPrefix "-" p.shortName
  else withPrefix "--" p.id

private def switches (p : Param) : List String :=
  let long := primarySwitch p
  let short := withPrefix "-" p.shortName
  if short.isEmpty || short == long then [long] else [short, long]

private def bareName (s : String) : String :=
  if s.startsWith "--" then (s.drop 2).toString
  else if s.startsWith "-" || s.startsWith "+" then (s.drop 1).toString
  else s

-- Value notations use upper case, with "_" and lower-to-upper boundaries
-- rendered as hyphens. Switch spellings and environment names stay literal.
private def upperNotation (s : String) : String := Id.run do
  let mut prevLower := false
  let mut out := ""
  for c in s.toList do
    if prevLower && c.isUpper then out := out.push '-'
    out := out.push (if c == '_' then '-' else c.toUpper)
    prevLower := c.isLower
  return out

private def valueToken (n : String) : String :=
  upperNotation (if n.startsWith "<" && n.endsWith ">" then ((n.drop 1).dropEnd 1).toString else n)

private def optionNames (p : Param) : List String :=
  let ns := match p.notations with
    | [] => [upperNotation (bareName (primarySwitch p))]
    | xs => xs.map valueToken
  if !p.terminated then ns else
    let last := ns.getLast?.getD ""
    ns.dropLast ++ [if last.endsWith "~" then last else last ++ "~"]

private def wrapped (p : Param) (positional many : Bool) (v : String) : String :=
  let main := if p.required then "<" ++ v ++ ">"
              else if positional || many then "[" ++ v ++ "]" else v
  main ++ (if many then "..." else "")

private def argValue (p : Param) (styled : Bool) : String :=
  let n := valueToken (p.notations.headD p.id)
  wrapped p true (p.multi || p.terminated || !p.delim.isEmpty) (if styled then italic n else inlineText n)

private def optionValue (p : Param) : String :=
  match optionNames p with
  | [n] => "=" ++ wrapped p false (!p.terminated && (p.multi || !p.delim.isEmpty)) (italic n)
  | ns => " " ++ String.intercalate " " (ns.map italic)

private def defaultText (p : Param) : String :=
  match p.defaultVal with
  | none => ""
  | some v =>
    if v.startsWith "`" && v.endsWith "`" then ""
    else " [default: " ++ inlineText v ++ "]"

private def label (p : Param) : String :=
  let main := match p.kind with
    | .flag => String.intercalate ", " ((switches p).map bold)
    | .option => String.intercalate ", " ((switches p).map bold) ++ optionValue p
    | .arg => argValue p true
    | .env => italic p.id ++ (if p.required then "*" else "")
  main ++ defaultText p

private def paramLines (p : Param) : List String :=
  let d := p.desc.trimAscii.toString
  let desc := if d.isEmpty then [""] else breaks d
  let choices :=
    if p.choices.isEmpty then []
    else (if d.isEmpty then [] else [".br", ""]) ++
      [".br", "[" ++ italic "possible values: " ++ inlineText (String.intercalate ", " p.choices) ++ "]"]
  ".TP" :: label p :: (desc ++ choices)

private def implicitFlags (localOpts : List Param) (hasVersion : Bool) : List Param :=
  let used := localOpts.flatMap switches
  let singleDash := localOpts.any fun p => !(primarySwitch p).startsWith "--"
  let pre := if singleDash then "-" else "--"
  let describe := localOpts.any fun p => !p.desc.trimAscii.isEmpty
  let flag (id short desc : String) : List Param :=
    if used.contains ("--" ++ id) || used.contains ("-" ++ id) then []
    else [{ kind := Kind.flag, id := id, longName := pre ++ id,
            shortName := if used.contains short then "" else short,
            desc := if describe then desc else "" }]
  flag "help" "-h" "Print help" ++ (if hasVersion then flag "version" "-V" "Print version" else [])

-- Inheritance preserves the parent's declaration order and prepends those
-- entries to the child's own list. Recompute this order even when a parser
-- has already materialized some inherited entries in the child.
private def inheritParams (parent parsed : List Param) : List Param :=
  let own := parsed.filter fun p => !p.inherited
  let extra := parsed.filter fun p => p.inherited && !(parent.any (fun q => p.id == q.id))
  let inherited := (parent ++ extra).filterMap fun p =>
    if own.any (fun q => p.id == q.id) then none else some {p with inherited := true}
  inherited ++ own

private def stem (s : Script) (c : Cmd) :=
  String.intercalate "-" (s.name :: c.path)

private def manSection (s : Script) : String :=
  let v := (s.root.getMeta "man-section").getD "1"
  if v.contains '/' || v.contains '\n' || v.contains '\r' || v.contains '\x00' then "1" else v

private def page (s : Script) (c : Cmd) (children : List Cmd) (opts envs : List Param) : String × String :=
  let name := stem s c
  let sec := manSection s
  let version := c.getMeta "version"
  let args := c.args
  let desc := c.desc.trimAscii.toString
  let summary := (desc.splitOn "\n").headD ""
  let nameLine := if summary.isEmpty then name else name ++ " - " ++ summary
  let title := ".TH " ++ controlArg name.toUpper ++ " " ++ controlArg sec ++ "  " ++
    controlArg (name ++ " " ++ version.getD "0.0.0") ++ " "
  let synopsis := [bold (s.fullName c)] ++ (if opts.isEmpty then [] else ["[OPTIONS]"]) ++
    (if children.isEmpty then args.map (fun p => argValue p false) else ["<COMMAND>"])
  let description := if desc.contains '\n' then sectionLines "DESCRIPTION" (breaks desc) else []
  let localOpts := opts.filter fun p => !p.inherited
  let flags := implicitFlags localOpts (c.path.isEmpty || version.isSome)
  let options := if opts.isEmpty && args.isEmpty then [] else
    sectionLines "OPTIONS" ((opts ++ flags ++ args).flatMap paramLines)
  let subs := if children.isEmpty then [] else
    sectionLines "SUBCOMMANDS" (children.flatMap fun k =>
      let d := k.desc.trimAscii.toString
      [".TP", textLine (stem s k ++ "(" ++ sec ++ ")")] ++ (if d.isEmpty then [] else (d.splitOn "\n").map textLine))
  let envSection := if envs.isEmpty then [] else sectionLines "ENVIRONMENT VARIABLES:" (envs.flatMap paramLines)
  let versionSection := match version with
    | none => []
    | some v => sectionLines "VERSION" ((v.splitOn "\n").map textLine)
  let ls := [title] ++ sectionLines "NAME" [textLine nameLine] ++
    sectionLines "SYNOPSIS" [String.intercalate " " synopsis] ++
    description ++ options ++ subs ++ envSection ++ versionSection
  (name ++ "." ++ sec, String.intercalate "\n" ls ++ "\n")

-- A child consumes one path component. The total number of commands is
-- an upper bound on the height of a connected root-to-leaf path.
private def collect (s : Script) (depth : Nat) (c : Cmd) (parentOpts parentEnvs : List Param) : List (String × String) :=
  let kids := (s.children c).filter fun k => !k.path.isEmpty
  let opts := if (s.root.getMeta "inherit-flag-options").isSome then inheritParams parentOpts c.opts else c.opts
  let envs := inheritParams parentEnvs c.envs
  let here := page s c kids opts envs
  match depth with
  | 0 => [here]
  | n + 1 => here :: kids.flatMap (fun k => collect s n k opts envs)

def pages (s : Script) : List (String × String) :=
  collect s s.cmds.length s.root [] []

end Argc.Man
