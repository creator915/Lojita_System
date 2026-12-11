import FdFind.Types
import FdFind.CharSets
import FdFind.RxMachine
import FdFind.PatternInput
import FdFind.Regex
import FdFind.Glob
namespace FdFind.Pattern
open FdFind.Types FdFind.CharSets FdFind.RxMachine

private def hiddenError := "[fd error]: The pattern(s) seems to only match files with a leading dot, but hidden files are filtered by default. Consider adding -H/--hidden to search hidden files as well or adjust your search pattern(s).\n"

private def tooLarge := "[fd error]: Compiled regex exceeds size limit of 10485760 bytes.\n\n" ++
  FdFind.PatternInput.regexNote

private def matcher (e : Expr) (whole : Bool) : Except String (String → Bool) := do
  let some m := machine? e | throw tooLarge
  return fun s => m.matches s whole

def compileGlob (pat : String) (caseSensitive : Bool := true) : Except String (String → Bool) := do
  matcher (← FdFind.Glob.parse pat caseSensitive) true

def globTest (pat s : String) (caseSensitive : Bool := true) : Bool :=
  match compileGlob pat caseSensitive with
  | .ok test => test s
  | .error _ => false

private def compileOne (cfg : Config) (sensitive : Bool) (p : String) :
    Except String (String → Bool) := do
  if p.isEmpty then return fun _ => true
  if cfg.glob then compileGlob p sensitive
  else if cfg.fixed then matcher (textExpr sensitive p) false
  else matcher (← FdFind.Regex.parse p sensitive) false

private def topAlt : List Char → Nat → Bool → Bool
  | [], _, _ => false
  | '\\' :: _ :: tail, d, bracket => topAlt tail d bracket
  | c :: tail, d, bracket =>
    if bracket then topAlt tail d (c != ']')
    else if c == '[' then topAlt tail d true
    else if c == '(' then topAlt tail (d+1) false
    else if c == ')' then topAlt tail (d-1) false
    else if c == '|' && d == 0 then true else topAlt tail d false

private def hasCapital : List Char → Bool
  | [] => false
  | '\\' :: _ :: cs => hasCapital cs
  | c :: cs => capital c || hasCapital cs

private def leadingDot (cfg : Config) (p : String) : Bool :=
  if cfg.glob then [".","[.]","\\."].any (fun s => p.startsWith s) else Id.run do
    if cfg.fixed || topAlt p.toList 0 false then return false
    let p := if p.startsWith "(?" && (p.toList[2]?).any (fun c => "imsuxUR-".toList.contains c) then
        String.intercalate ")" ((p.splitOn ")").drop 1)
      else p
    let tail := if p.startsWith "^" then (p.drop 1).toString else if p.startsWith "\\A" then (p.drop 2).toString else ""
    let some lit := ["\\.","[.]","\\x2e","\\x2E","\\u002e","\\u002E","(?:\\.)","\\x{2E}","\\x{2e}"].find? (fun s => tail.startsWith s) | return false
    let next := (tail.drop lit.length).toString
    if next.startsWith "{1}" then return true
    return !next.toList.head?.any (fun c => "?+*{".toList.contains c)

-- The caller selects the subject (basename or absolute path). Pattern compilation
-- and validation take place once, before any filesystem traversal.
def compile (cfg : Config) : Except String (String → Bool) := do
  let pats := cfg.pattern :: cfg.andPats
  let sensitive := cfg.sensitive.getD (pats.any (fun p => if cfg.fixed then p.toList.any capital else hasCapital p.toList))
  let tests ← pats.mapM (compileOne cfg sensitive)
  if !cfg.hidden && pats.any (leadingDot cfg) then throw hiddenError
  return fun s => tests.all (fun test => test s)

end FdFind.Pattern
