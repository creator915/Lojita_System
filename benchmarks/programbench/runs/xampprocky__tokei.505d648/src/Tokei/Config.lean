import Tokei.Types
import Tokei.Issues
import Tokei.Diagnostics
import Tokei.Catalog
import Tokei.Platform
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Tokei.Config
open Tokei.Types Tokei.Platform

def trim (s : String) : String := s.trimAscii.toString

structure RowScan where
  completed : List String := []
  cur : String := ""
  quote : Char := '\x00'
  escape : Bool := false
  comment : Bool := false
  depth : Nat := 0

def advance (s : RowScan) (c : Char) : RowScan :=
  if s.escape then { s with escape := false, cur := s.cur.push c }
  else if s.quote != '\x00' then
    { s with cur := s.cur.push c, escape := c == '\\' && s.quote == '"',
             quote := if c == s.quote then '\x00' else s.quote }
  else if c == '\n' then
    if s.depth > 0 then { s with cur := s.cur.push ' ', comment := false }
    else { completed := (trim s.cur) :: s.completed }
  else if s.comment || c == '#' then { s with comment := true }
  else if c == '\'' || c == '"' then { s with cur := s.cur.push c, quote := c }
  else { s with cur := s.cur.push c, depth := if c == '[' then s.depth+1 else if c == ']' then s.depth-1 else s.depth }

def unquote (s : String) : Option String :=
  if s.length ≥ 2 && ((s.startsWith "\"" && s.endsWith "\"") || (s.startsWith "'" && s.endsWith "'")) then
    some ((s.drop 1).dropEnd 1).toString
  else none


def langArray (s : String) : Option (List String) := do
  if !s.startsWith "[" || !s.endsWith "]" then none
  else
    let vals := ((s.drop 1).dropEnd 1).toString.splitOn ","
    (vals.map trim |>.filter (· != "")).mapM fun piece => do
      let n ← unquote piece
      Tokei.Catalog.serializedName n

abbrev Change := Options → Options

def flag (s : String) : Option Bool :=
  if s == "true" then some true else if s == "false" then some false else none

def field (k v : String) : Option Change := do
  match k with
  | "hidden" => let b ← flag v; return fun o => { o with hidden := b }
  | "no_ignore" => let b ← flag v; return fun o => { o with noIgnore := b }
  | "no_ignore_dot" => let b ← flag v; return fun o => { o with noIgnoreDot := b }
  | "no_ignore_parent" => let b ← flag v; return fun o => { o with noIgnoreParent := b }
  | "no_ignore_vcs" => let b ← flag v; return fun o => { o with noIgnoreVcs := b }
  | "treat_doc_strings_as_comments" => let b ← flag v; return fun o => { o with docStrings := b }
  | "columns" =>
    let n ← (v.replace "_" "").toNat?
    return fun o => { o with columns := n }
  | "sort" =>
    let key := (← unquote v).toLower
    if ["code","files","comments","blanks","lines"].contains key then
      return fun o => { o with sort := key }
    else none
  | "types" =>
    let xs ← langArray v
    return fun o => { o with types := xs, typeFilter := true }
  | _ => return id

def assignments (seen : List String) (o : Options) : List String → Option Options
  | [] => some o
  | line :: rest => do
    if line.isEmpty then assignments seen o rest
    else if line.startsWith "[" && line.endsWith "]" then return o
    else
      match line.splitOn "=" with
      | k :: val :: vs =>
        let key := trim k
        if seen.contains key || key == "" then none
        else
          let set ← field key (trim (String.intercalate "=" (val :: vs)))
          assignments (key :: seen) (set o) rest
      | _ => none

def applyFile (s : String) (o : Options) : Options :=
  let src := if s.startsWith "\uFEFF" then (s.drop 1).toString else s
  let st := src.toList.foldl advance {}
  if st.depth != 0 || st.quote != '\x00' then o else
    (assignments [] o ((trim st.cur :: st.completed).reverse)).getD o

def loadDir (p : String) (o : Options) : Call Options := do
  match ← metadata (joinPath p "tokei.toml") with
  | some data => return applyFile data o
  | none =>
    match ← metadata (joinPath p ".tokeirc") with
    | some data => return applyFile data o
    | none => return o

def load (ctx : Startup) (args : Options) : Call Options := do
  let home := (envGet ctx.env "HOME").getD ""
  let xdg := (envGet ctx.env "XDG_CONFIG_HOME").getD (joinPath home ".config")
  let base ← loadDir xdg {}
  let base ← if home.isEmpty then pure base else loadDir home base
  let cfg ← loadDir "." base
  let columns := if args.columns != 0 || Tokei.Issues.argPresent 'c' "columns" ctx.args then args.columns else if cfg.columns != 0 then cfg.columns
    else if args.files && ctx.tty then ctx.cols else 0
  let noColor := (envGet ctx.env "NO_COLOR").isSome
  let forceColor := (envGet ctx.env "CLICOLOR_FORCE").any (· != "0")
  return { args with
    hidden := args.hidden || cfg.hidden
    noIgnore := args.noIgnore || cfg.noIgnore
    noIgnoreDot := args.noIgnoreDot || cfg.noIgnoreDot
    noIgnoreParent := args.noIgnoreParent || cfg.noIgnoreParent
    noIgnoreVcs := args.noIgnoreVcs || cfg.noIgnoreVcs
    types := if args.typeFilter then args.types else cfg.types
    typeFilter := args.typeFilter || cfg.typeFilter
    sort := if args.sort.isEmpty then cfg.sort else args.sort
    docStrings := cfg.docStrings
    columns := columns
    logColor := Tokei.Diagnostics.colorEnabled ctx
    color := forceColor || (ctx.tty && !noColor && envGet ctx.env "CLICOLOR" != some "0") }

end Tokei.Config
