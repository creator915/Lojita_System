import Rum.Types
import Rum.Catalog
import Rum.Args
import Rum.Config
import Rum.Paths
import Rum.Space
import Rum.Headings
import Rum.Blocks
import Rum.Links
import Rum.Extras
namespace Rum.Engine
open Rum.Types Rum.Args Rum.Catalog

def codes (s : String) := (csv s).map resolve

def active (c : Cli) (cfg : Config.Data) (path : String) : List Rule := Id.run do
  let opts := c.opts ++ cfg.options
  let exact := codes (get opts "enable")
  let extra := codes (get opts "extend-enable")
  let dis := codes (get c.opts "disable" (if has c.opts "enable" then "" else get cfg.options "disable"))
  let mut block := dis ++ codes (get opts "extend-disable")
  for (k,v) in cfg.options do
    if k.startsWith "per-file-ignores." && Paths.pathMatches path (cut k 17) then
      block := codes v ++ block
  return rules.filter fun r =>
    (exact.isEmpty || exact.contains r.code || extra.contains r.code) && !block.contains r.code

def warnings (c : Cli) (cfg : Config.Data) : String := Id.run do
  let mut msg := cfg.warnings ++ Config.validate cfg
  for opt in ["enable","disable","extend-enable","extend-disable"] do
    for key in csv (get (c.opts ++ cfg.options) opt) do
      if key.toLower == "all" || rules.any (fun r => r.code == resolve key) then continue
      let suffixStr := key ++ Config.suggest key
      msg := msg ++ if has c.opts opt then
        "\x1b[33m[cli warning]\x1b[0m Unknown rule in --" ++ opt ++ ": " ++ suffixStr ++ "\n"
        else Config.warning ("Unknown rule in global." ++ opt ++ ": " ++ suffixStr)
  return msg

def inlineMask (d : Doc) : Array (List String) := Id.run do
  if d.stdin || !(d.src.contains "<!--") then return #[]
  let mut rows := #[[]]
  let mut file := []
  let mut state := []
  let mut next := []
  for l in d.lines do
    let mut curr := next
    next := []
    if l.kind != "code" && l.text.contains "<!--" then
      let s := strip (((((l.text.splitOn "<!--")[1]?).getD "").splitOn "-->").headD "")
      let words := csv ((s.replace "markdownlint-" "rumdl-").replace " " ",")
      let ids := if words.length < 2 then rules.map (·.code) else words.tail.map resolve
      match words.headD "" with
      | "prettier-ignore" | "rumdl-disable-next-line" => next := ids
      | "rumdl-disable-line" => curr := ids ++ curr
      | "rumdl-disable-file" => file := ids ++ file
      | "rumdl-enable-file" => file := file.filter (!ids.contains ·)
      | "rumdl-disable" => state := ids ++ state
      | "rumdl-enable" => state := state.filter (!ids.contains ·)
      | _ => pure ()
    rows := rows.push (curr ++ state)
  return if file.isEmpty then rows else rows.map (file ++ ·)

def issueLE (a b : Issue) :=
  a.line < b.line || (a.line == b.line && (a.col < b.col || (a.col == b.col && a.rule <= b.rule)))

def check (d : Doc) (enabled : List Rule) : List Issue := Id.run do
  let mut out := #[]
  let mask := inlineMask d
  let ids := enabled.map (·.code)
  let issues := Space.check d ++ Headings.check d ++ Blocks.check d ++ Links.check d ++ Extras.check d
  for x in issues do
    let code := md x.rule
    if !ids.contains code || (mask[x.line]?.getD []).contains code then continue
    if [60,63,72,73].contains x.rule && get d.opts (code ++ ".enabled") != "true" && !has d.opts (code ++ ".style") then continue
    let sev := get d.opts (code ++ ".severity") (get d.opts "default-severity" x.severity)
    out := out.push {x with severity := sev}
  return out.toList.mergeSort issueLE

def fixLE (a b : Fix) :=
  a.start < b.start || (a.start == b.start && a.stop <= b.stop)

-- A pass works in coordinates of the original UTF-8 buffer. Overlapping
-- changes are deferred until a subsequent parse of the new document.
def apply (d : Doc) (issues : List Issue) : String := Id.run do
  let input := d.src.toUTF8
  let mut out := ByteArray.empty
  let mut last := 0
  let mut prev : Option Fix := none
  let edits := issues.filterMap fun x => x.fix.map fun f =>
    if x.rule == 46 && x.msg == "Use fenced code blocks" then
      let body := if issues.any (fun t => t.line == x.line && t.rule == 10) then
        f.replacement.replace "\t" (repeatStr " " (Space.num d "MD010.spaces-per-tab" 4))
        else f.replacement
      {f with stop := (d.line x.line).stop, replacement := body ++ "\n```"}
    else if x.rule == 46 && x.msg.contains "never closed" && d.src.endsWith "\n" then
      { f with replacement := cut f.replacement 1 ++ "\n" }
    else if x.rule == 35 then { f with stop := (d.line x.line).stop }
    else if x.rule == 31 && f.start == (d.line x.line).stop then
      { f with start := f.start+1, stop := f.start+1 }
    else f
  -- A trailing-space cleanup pass also strips hard breaks from ATX
  -- headings. A hard break in paragraph text is preserved.
  let edits := if issues.any (·.rule == 9) then
      edits ++ d.lines.toList.filterMap fun l =>
        if !l.skip && (lstrip l.text).startsWith "#" && l.text.endsWith "  " then
          edit l (rstrip l.text).length l.text.length ""
        else none
    else edits
  for f in edits.mergeSort fixLE do
    if f.start < last || f.stop > input.size || f.start > f.stop || prev == some f then continue
    if (input.extract f.start f.stop) == f.replacement.toUTF8 then continue
    out := out ++ input.extract last f.start ++ f.replacement.toUTF8
    last := f.stop
    prev := some f
  return (String.fromUTF8? (out ++ input.extract last input.size)).getD d.src

structure Report where
  doc : Doc
  issues : List Issue
  finalDoc : Doc
  remaining : List Issue
  changed : Bool
  fixed : Nat
  target : String

def analyze (c : Cli) (cfg : Config.Data) (files : List String) (cwd path src : String) (format : Bool) : Report := Id.run do
  let norm := src.replace "\r\n" "\n"
  let name := if !c.stdin && has c.opts "show-full-path" then cwd ++ "/" ++ path else path
  let opts := c.opts ++ cfg.options
  let d : Doc := ⟨Space.scan norm,norm,path,opts,c.stdin,files⟩
  let enabled := active c cfg path
  let issues := check d enabled
  let mut current := d
  let mut left := issues
  let allow := codes (get opts "fixable")
  let deny := codes (get opts "unfixable")
  let eligible := fun (x : Issue) => x.fix.isSome && !(deny.contains (md x.rule)) &&
    (allow.isEmpty || allow.contains (md x.rule))
  let fixed := (issues.filter fun x => eligible x && (x.rule != 64 ||
      !issues.any (fun y => y.rule != 64 && y.fix == x.fix))).length
  -- A single terminal blank line goes away as part of rewriting
  -- heading spacing unless there is a separate blank-line cleanup.
  let absorbed := norm.endsWith "\n\n" && !norm.endsWith "\n\n\n" &&
    issues.any (fun x => x.rule == 22 && eligible x) &&
    (issues.filter (·.rule == 12)).length == 1 &&
    issues.any (fun x => x.rule == 12 && x.line == d.lines.size && eligible x)
  let fixed := if absorbed then fixed - 1 else fixed
  let initialSpaces := issues.any (·.rule == 64)
  let mut previous := ""
  if format then
    for _ in [:10] do
      if !left.any (·.fix.isSome) then break
      let text := apply current (left.filter eligible)
      if text == current.src || (text == previous && previous != "") then break
      previous := current.src
      current := {current with src := text, lines := Space.scan text}
      left := (check current enabled).filter fun x => x.rule != 64 || initialSpaces
    if (strip norm).isEmpty then
      let result := if norm.endsWith "\n" then "\n" else ""
      if issues.any eligible then
        current := {current with src := result, lines := Space.scan result}
        left := check current enabled
    left := left.mergeSort (fun a b => a.rule <= b.rule)
  let result := if src.contains "\r\n" then current.src.replace "\n" "\r\n" else current.src
  return ⟨{d with path := name},issues,{current with path := name,src := result},left,result != src,fixed,path⟩

end Rum.Engine
