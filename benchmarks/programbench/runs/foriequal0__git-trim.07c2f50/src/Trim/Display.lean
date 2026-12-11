import Trim.Types
import Trim.Flow
namespace Trim.Display
open Trim.Types Trim.Flow

def paint (sgr line : String) := "\x1b[" ++ sgr ++ "m" ++ line ++ "\x1b[0m"
def bold := paint "1"
def title := paint "1m\x1b[4"
def yellow := paint "33"
def green := paint "32"

def colorWord (w : String) : String :=
  if !w.startsWith "-" then w
  else if w.endsWith "," then bold (w.dropEnd 1).toString ++ ","
  else bold w

def colorLine (s : String) : String := Id.run do
  if s.startsWith "Usage: " then
    let words := ((s.splitOn " ").drop 2).map colorWord
    return title "Usage:" ++ " " ++ bold "executable" ++ " " ++ String.intercalate " " words
  if s == "Options:" then return title s
  if s.startsWith "  -" || s.startsWith "      -" then
    return String.intercalate " " ((s.splitOn " ").map colorWord)
  if s.startsWith "error:" then
    let msg := paint "1m\x1b[31" "error:" ++ (s.drop 6).toString
    match msg.splitOn "'" with
    | [a,b,c,d,e] => return a ++ "'" ++ yellow b ++ "'" ++ c ++ "'" ++ bold d ++ "'" ++ e
    | [a,b,c] => return a ++ "'" ++ yellow b ++ "'" ++ c
    | _ => return msg
  if s.startsWith "  tip:" then
    match s.splitOn "'" with
    | [a,b,c] => return a.replace "tip:" (green "tip:") ++ "'" ++ green b ++ "'" ++ c
    | _ => return s
  if s.startsWith "For more information" then return s.replace "--help" (bold "--help")
  return s

def color (s : String) := String.intercalate "\n" ((s.splitOn "\n").map colorLine)

def cliExit (r : Result) : Script UInt32 :=
  letI := scriptMonad
  do
    if (← request .color).code == 0 then
      return ← finish { r with out := color r.out, err := color r.err }
    finish r

-- Wrap advice by minimizing raggedness (squared unused width), with
-- breakpoints between words and also after slashes or interior hyphens.
def fragments (text : String) (limit : Nat) : List String := Id.run do
  let mut parts := []
  let mut token := ""
  for c in text.toList do
    let split := c == ' ' || c == '/' || (c == '-' && (token.toList.getLast?).any Char.isAlphanum)
    token := token.push c
    if split || token.length >= limit then
      parts := token :: parts
      token := ""
  if !token.isEmpty then parts := token :: parts
  return parts.reverse

def wrap (width : Nat) (indent msg : String) : String := Id.run do
  let limit := max 40 width - 4
  let words := fragments msg limit
  -- Each cached entry gives the optimal layout for a prefix ending
  -- immediately before its fragment. Look back at most one line.
  let mut cache : List (String × Nat × List String) := []
  let mut cost := 0
  let mut rows := []
  for w in words do
    cache := (w,cost,rows) :: cache
    let last := cache.length == words.length
    let mut current := ""
    let mut best := none
    for (part, earlier, done) in cache do
      current := part ++ current
      let line := current.trimAsciiEnd.toString
      if line.length > limit then break
      let gap := limit - line.length
      let orphan := !line.contains ' ' && line.length * 4 < limit
      let penalty := if last then (if orphan then 25 else 0) else gap * gap
      let score := earlier + 1000 + penalty + (if line.endsWith "-" then 25 else 0)
      if score ≤ best.getD (score+1) then
        best := some score
        cost := score
        rows := line :: done
  return indent ++ String.intercalate "\n   " rows.reverse ++ "\n"

def manual (width : Nat) : String :=
  wrap width " * " "`git config trim.bases develop,master` for a repository." ++
  wrap width " * " "`git config --global trim.bases develop,master` to set globally." ++
  wrap width " * " "`git trim --bases develop,master` to set temporarily." ++
  "Error: No base branch is found!\n"

def noBases (remotes : List String) (configured : Bool) : Script Result :=
  letI := scriptMonad
  do
    let width := (← request .terminal).out.toNat?.getD 80
    if configured then
      return {code := 1, err := "I found that `git config trim.bases` is empty! Try any following commands to set valid bases:\n" ++ manual width}
    let single := remotes.length == 1
    let r := if single then remotes.headD "" else "<remote>"
    let msg := "I can't detect base branch! Try following any resolution:\n" ++
      wrap width " * " ("`git remote set-head " ++ r ++ " --auto` will help `git-trim` to automatically detect the base branch.")
    let how := if single then
        wrap width "   " ("If you see `" ++ r ++ "/HEAD set to <base branch>` in the output of the previous command, then `git branch --set-upstream " ++ r ++ "/<base branch> <base branch>` to set an upstream branch for <base branch> if exists.")
      else
        wrap width "   " "Following command will sync all remotes for you:" ++
        wrap width "   " "`for REMOTE in $(git remote); do git remote set-head \"$REMOTE\" --auto; done`" ++
        wrap width "   " "Pick an appropriate one in mind if you see multiple `<remote>/HEAD set to <base branch>` in the output of the previous command." ++
        wrap width "   " "Then `git branch --set-upstream <remote>/<base branch> <base branch>` to set an upstream branch for <base branch> if exists."
    emit 2 (msg ++ how)
    return {code := 1, out := "You also can set bases manually with any of following commands:\n", err := manual width}

end Trim.Display
