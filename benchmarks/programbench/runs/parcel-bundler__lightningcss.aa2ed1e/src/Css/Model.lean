import Css.Types
import Css.Syntax
namespace Css.Model
open Css.Types Css.Syntax

-- The simplified tree distinguishes declaration runs so nested rules can be
-- lowered without moving declarations across a cascade boundary.
inductive Kind where
  | style | group | step | descriptor | statement | props | literal
  deriving Inhabited, BEq

structure Info where
  kind : Kind
  loc : Site
  header : String := ""
  sels : List String := []
  ds : Decls := []
  raw : Decls := []
  compositions : List (String × Site) := []
  deriving Inhabited

inductive Rule where
  | node (info : Info) (children : List Rule)
  deriving Inhabited

def info : Rule → Info | .node i _ => i
def kids : Rule → List Rule | .node _ c => c

structure Context where
  opts : Css.Types.Options
  sources : List Source
  customs : Decls := []
  deriving Inhabited

structure Diags where
  warnings : String := ""
  err : Option Response := none
  deriving Inhabited

abbrev Build := StateM Diags

def warn (o : Css.Types.Options) (l : Site) (msg : String) : Build Unit :=
  if !o.recover then pure ()
  else modify fun d => { d with warnings := d.warnings ++ msg ++ " at " ++ l.file ++ ":" ++ toString l.line ++ ":" ++ toString l.col ++ "\n" }

def fail (kind : String) (l : Site) (point : String) : Build Unit :=
  modify fun d => { d with err := d.err.or (some (failAt point kind (some l))) }

def issue (o : Css.Types.Options) (l : Site) (kind msg : String) : Build Unit :=
  if o.recover then warn o l msg
  else if o.bundle then fail ("ParserError(" ++ kind ++ ")") l "180:46"
  else fail kind l "187:45"

def endIssue (o : Css.Types.Options) (l : Site) :=
  issue o l "EndOfInput" "Unexpected end of input"

def tokenIssue (o : Css.Types.Options) (l : Site) (t : String) :=
  issue o l ("UnexpectedToken(" ++ t ++ ")") ("Unexpected token " ++ t)

def token (s : String) : String := Id.run do
  let c := s.toList.headD ' '
  if c == '#' then return "IDHash(" ++ json (nameOf (s.drop 1).toString) ++ ")"
  if c.isDigit then
    let n := String.ofList (s.toList.takeWhile Char.isDigit)
    let unit := nameOf (s.drop n.length).toString
    let body := " { has_sign: false, value: " ++ n ++ ".0, int_value: Some(" ++ n ++ ")"
    return if unit.isEmpty then "Number" ++ body ++ " }" else "Dimension" ++ body ++ ", unit: " ++ json unit ++ " }"
  if ident c then
    let name := nameOf s
    return (if (s.drop name.length).startsWith "(" then "Function(" else "Ident(") ++ json name ++ ")"
  if c == ';' then return "Semicolon"
  if c == ',' then return "Comma"
  return "Delim('" ++ String.singleton c ++ "')"

def startsKnown (p : String) :=
  ["color","background","padding","margin","border","width","height","max-","min-","box-","animation","transition",
   "font","grid","flex","display","list-","position","transform","opacity","content","text","line-","white-",
   "gap","direction","align-","outline","overflow","cursor","visibility","user-","-webkit-","-moz-","-ms-","z-index",
   "float","top","bottom","left","right","inset","filter","container","justify-","place-","object-"].any (fun x => p.startsWith x)

def pseudoWarnings (o : Css.Types.Options) (h : Head) : Build Unit := do
  if !o.recover then return
  let mut pre := ""
  for part in h.text.splitOn ":" do
    if pre != "" then
      let p := nameOf part
      let element := pre.endsWith "::"
      if !p.isEmpty && !p.startsWith "-" &&
        !("root hover active any-link link visited focus focus-visible focus-within target disabled checked enabled required optional empty not is matches where has scope first-child last-child nth-child nth-last-child first-of-type only-child only-of-type last-of-type nth-of-type nth-last-of-type lang dir before after first-line first-letter placeholder selection marker file-selector-button backdrop part slotted host host-context invalid valid in-range out-of-range read-only read-write default indeterminate placeholder-shown fullscreen open defined autofill global local".splitOn " ").contains p.toLower then
        let here := shifted h.loc (if (part.drop p.length).startsWith "(" then pre ++ p ++ "(" else if element then (pre.dropEnd 1).toString else pre)
        let a := if element then "element" else "class"
        let b := if element then "class" else "element"
        warn o here ("'" ++ p ++ "' is not recognized as a valid pseudo-" ++ a ++ ". Did you mean '" ++
          (if element then ":" else "::") ++ p ++ "' (pseudo-" ++ b ++ ") or is this a typo?")
    pre := pre ++ part ++ ":"

def checkDecl (o : Css.Types.Options) (h : Head) : Build (Option (String × String)) := do
  let name := nameOf h.text
  let tail := trim (h.text.drop name.length).toString
  if name.isEmpty || (name.toList.headD ' ').isDigit then
    if h.semi then tokenIssue o h.stop "Semicolon" else endIssue o h.stop
    return none
  if tail.isEmpty then
    endIssue o h.stop
    return none
  if !tail.startsWith ":" then
    tokenIssue o (shifted h.loc name) (token tail)
    return none
  let prop := if startsKnown name.toLower then name.toLower else name
  let v := trim (tail.drop 1).toString
  let v := if v.isEmpty && h.stop.pos > h.loc.pos + h.text.length && (o.mini || startsKnown prop) && prop != "background" then " " else v
  if v.endsWith "}" && !v.contains "{" && !v.contains "\"" && !v.contains "'" then
    tokenIssue o (shifted h.loc (h.text.dropEnd 1).toString) "CloseCurlyBracket"
    return none
  let pieces := v.splitOn "!"
  if pieces.length > 1 && !v.contains "\"" && !v.contains "'" && !v.contains "url(" then
    if (trim (pieces.getLast?.getD "")).toLower == "important" then
      return some (prop, trim (String.intercalate "!" pieces.dropLast) ++ "!important")
    let before := (h.text.splitOn "!").headD ""
    if before.startsWith (name ++ ":") then pseudoWarnings o {h with text := before}
    let bang := (h.text.drop before.length).toString
    if bang.toLower.startsWith "!important " then
      tokenIssue o (shifted h.loc (before ++ "!important")) (token (trim (bang.drop 10).toString))
    else tokenIssue o (shifted h.loc before) "Delim('!')"
    return none
  return some (prop, v)

def validSelector (o : Css.Types.Options) (h : Head) : Build Bool := do
  let t := h.text
  if t.isEmpty || t.startsWith "," || t.endsWith "," || (t.replace " " "").contains ",," then
    let whereAt := if t.isEmpty || t.endsWith "," then h.stop else if t.startsWith "," then h.loc
       else shifted h.loc ((t.splitOn ",").headD "" ++ ",")
    issue o whereAt "SelectorError(EmptySelector)" "Invalid empty selector"
    return false
  if t.contains ":not()" then
    issue o (shifted h.loc (((t.splitOn ":not()").headD "") ++ ":not(")) "SelectorError(EmptySelector)" "Invalid empty selector"
    return false
  if t.contains " !" then
    let atBang := (t.splitOn "!").headD ""
    issue o (shifted h.loc atBang) "SelectorError(DanglingCombinator)" "Invalid dangling combinator in selector"
    return false
  if [">","+","~"].any (t.endsWith ·) then
    issue o h.stop "SelectorError(DanglingCombinator)" "Invalid dangling combinator in selector"
    return false
  if t == "." || t.endsWith " ." then
    issue o (shifted h.loc t) "SelectorError(ClassNeedsIdent(WhiteSpace(\" \")))" "Invalid class selector"
    return false
  if o.modules then
    for cls in ["global","local"] do
      if t.contains (":" ++ cls ++ " ") || t.endsWith (":" ++ cls) then
        issue o (shifted h.loc (((t.splitOn (":" ++ cls)).headD "") ++ ":"))
          ("SelectorError(AmbiguousCssModuleClass(" ++ json cls ++ "))") ("Ambiguous CSS module class '" ++ cls ++ "'")
        return false
  pseudoWarnings o h
  return true

def knownAt (atRule : String) : Bool :=
  ["@charset","@import","@layer","@namespace","@keyframes","@-webkit-keyframes","@-moz-keyframes",
   "@-o-keyframes","@font-face","@font-palette-values","@font-feature-values","@supports","@media","@container",
   "@counter-style","@property","@page","@scope","@starting-style","@view-transition","@nest","@document",
   "@-moz-document","@viewport","@color-profile","@position-try"].contains atRule

def atWarning (o : Css.Types.Options) (h : Head) : Build Unit := do
  let n := atName h.text
  if n == "@media" && (h.text.replace " " "").contains ":)" then
    let left := (h.text.splitOn ":").headD ""
    issue o (shifted h.loc left) "InvalidMediaQuery" "Invalid media query"
  if n == "@nest" then warn o (shifted h.loc n) "The @nest rule is deprecated"
  else if !knownAt n && !(o.custom && n == "@custom-media") then
    warn o (shifted h.loc n) ("Unknown at rule: " ++ n)

end Css.Model
