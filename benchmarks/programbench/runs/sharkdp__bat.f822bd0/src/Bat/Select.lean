import Bat.Types
import Bat.Catalog
import Bat.Cli
namespace Bat.Select
open Bat.Types Bat.Cli

def styleSet (tty : Bool) : String → List String
  | "default" => defaultStyles
  | "full" => allStyles
  | "plain" => []
  | "auto" => if tty then defaultStyles else []
  | "header" => ["header-filename"]
  | name => [name]

def applyStyles (tty : Bool) (prior : List String) (s : String) :=
  let parts := s.splitOn ","
  let init := if parts.all (fun v => withoutSign v != v) then prior else []
  parts.foldl (fun acc part =>
    let ns := styleSet tty (withoutSign part)
    if part.startsWith "-" then acc.filter (fun x => !ns.contains x)
    else (acc ++ ns).eraseDups) init

def themeName (opts : Options) :=
  match getOpt opts "theme" "auto" with
  | "auto" | "dark" | "auto:system" | "auto:always" => getOpt opts "theme-dark" "Monokai Extended"
  | "default" => "Monokai Extended"
  | "light" => getOpt opts "theme-light" "Monokai Extended Light"
  | s => s

def adjustWidth (width : Nat) (s : String) :=
  let n := (withoutSign s).toNat?.getD width
  min 1000000 (if s.startsWith "+" then width+n else if s.startsWith "-" then
    (if n >= width then width else width-n) else max n 1)

structure Settings where
  cfg : Config
  pretty : Bool
  warnings : String

def settings (os cli env : Options) (terminal : Option Nat) : Settings :=
  let tty := terminal.isSome
  let force := has os "force-colorization"
  let colorWhen := getOpt os "color" "auto"
  let color := force || colorWhen == "always" || (colorWhen == "auto" && tty && !has env "NO_COLOR")
  let decoWhen := getOpt os "decorations" "auto"
  let num := has cli "number"
  let deco := force || decoWhen == "always" || (decoWhen != "never" && (tty || color || num))
  let pretty := deco || color || num
  let ss := vals os "style"
  let styles := if !deco || has os "plain" && !num then [] else if has os "number" then ["numbers"]
      else if ss.isEmpty then defaultStyles else ss.foldl (applyStyles tty) (styleSet tty "auto")
  let styles := if has os "unbuffered" then styles.erase "numbers" else styles
  let useRule := ss.any fun s => (s.splitOn ",").any (fun i => withoutSign i == "rule")
  let w1 := if useRule && (ss.foldl (applyStyles tty) []).contains "grid" &&
      (ss.foldl (applyStyles tty) []).contains "rule" then
    warn "Style 'rule' is a subset of style 'grid', 'rule' will not be visible." else ""
  let width := adjustWidth (terminal.getD 80) (getOpt os "terminal-width")
  let wrap := getOpt os "wrap" "auto"
  let mode := if !pretty || has os "chop-long-lines" then "never" else
    if wrap == "auto" then (if tty || has os "terminal-width" then "character" else "never") else wrap
  let theme := themeName os
  let known := ((getOpt os "theme-data" Bat.Catalog.themes).splitOn "\n").contains theme
  let w2 := if getOpt os "theme" == "auto:system" then warn "Theme 'auto:system' is only supported on macOS, using default."
    else if pretty && !known then warn ("Unknown theme '" ++ theme ++ "', using default.") else ""
  let showAll := has os "show-all"
  let tabs := min 1000000 ((unsigned? (getOpt os "tabs")).getD (if styles.isEmpty && !showAll then 0 else 4))
  let cfg : Config := {
    opts := os, color, decorated := deco, styles, width, wrapMode := mode, showAll, tabs
    caret := getOpt os "nonprintable-notation" == "caret"
    italic := getOpt os "italic-text" == "always"
    theme := if known then theme else "Monokai Extended"
    truecolor := ["truecolor","24bit"].contains (getOpt env "COLORTERM") }
  ⟨cfg,pretty,w1 ++ w2⟩

inductive Interval where
  | between (start stop : Nat)
  | fromLine (start : Nat)
  | tail (count : Nat)
  | omitLast (count : Nat)
  deriving Inhabited

def invalid := "invalid digit found in string"

def num (s : String) (msg := "") : Result Nat :=
  match unsigned? s with
  | some n => .ok n
  | none => .error (batError (if msg != "" then msg
      else if s.isEmpty then "cannot parse integer from empty string"
      else if s.toNat?.isSome then "number too large to fit in target type" else invalid))

def parseInterval (s : String) : Result Interval := do
  if s.isEmpty then throw (batError "Empty line range")
  match s.splitOn ":" with
  | [x] => let n ← num x; return .between n n
  | ["",y] =>
    if y.startsWith "-" then return .omitLast (← num (withoutSign y))
    return .between 1 (← num y)
  | [x,""] =>
    if x.startsWith "-" then return .tail (← num (withoutSign x))
    return .fromLine (← num x)
  | [x,y] =>
    let n ← num x
    if y.startsWith "+" then return .between n (n + (← num (withoutSign y) "Invalid character after +"))
    if y.startsWith "-" then return .between (n - (← num (withoutSign y) "Invalid character after -")) n
    return .between n (← num y)
  | [x,y,z] =>
    if x.isEmpty || z.isEmpty then throw (batError invalid)
    if y.isEmpty then
      let n ← num x "Invalid line number in N::C format"
      let k ← num z "Invalid context number in N::C format"
      return .between (n-k) (n+k)
    let n ← num x "Invalid start line number in N:M:C format"
    let m ← num y "Invalid end line number in N:M:C format"
    let k ← num z "Invalid context number in N:M:C format"
    return .between (n-k) (m+k)
  | _ => throw (batError "Line range contained too many ':' characters. Expected format: 'N', 'N:M', 'N::C', or 'N:M:C'")

def inside (total n : Nat) : Interval → Bool
  | .between i j => i <= n && n <= j
  | .fromLine i => i <= n
  | .tail i => total == 0 || i == 0 || n+i > total
  | .omitLast i => total == 0 || n+i <= total

structure Selection where
  ranges : List Interval := []
  highlights : List Interval := []
  limit : Option Nat := none
  diff : Bool := false
  context : Nat := 0
  deriving Inhabited

def selection (os : Options) : Result Selection := do
  let ranges ← (vals os "line-range").mapM parseInterval
  let highlights ← (vals os "highlight-line").mapM parseInterval
  let limit := if has os "squeeze-blank" then some ((unsigned? (getOpt os "squeeze-limit")).getD 1) else none
  return { ranges, highlights, limit, diff := has os "diff", context := (unsigned? (getOpt os "diff-context")).getD 2 }

abbrev Marks := List (Nat × String)

def selected (sel : Selection) (marks : Marks) (total n : Nat) :=
  if sel.diff then marks.any (fun m => m.1 <= n+sel.context && n <= m.1+sel.context)
  else sel.ranges.isEmpty || sel.ranges.any (inside total n)

end Bat.Select
