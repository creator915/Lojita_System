import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.Errno
import Reviser.Platform
namespace Reviser.Paths
open LojitaCtx.Posix Reviser.Platform

def clean (path : String) : String := Id.run do
  let abs := path.startsWith "/"
  let mut st : List String := []
  for c in path.splitOn "/" do
    if c == "" || c == "." then continue
    if c == ".." then
      if !st.isEmpty && st.head? != some ".." then st := st.drop 1
      else if !abs then st := c :: st
    else st := c :: st
  let s := String.intercalate "/" st.reverse
  return if abs then "/" ++ s else if s.isEmpty then "." else s

def join (p q : String) : String :=
  if p == "." then q else if p == "/" then "/" ++ q else p ++ "/" ++ q

def full (base path : String) : String :=
  clean (if path.startsWith "/" then path else join base path)

def parent (path : String) : String :=
  let s := String.intercalate "/" ((path.splitOn "/").dropLast)
  if s.isEmpty then (if path.startsWith "/" then "/" else ".") else s

def describe : Errno → String
  | .EACCES => "permission denied"
  | .EROFS => "read-only file system"
  | .ENOTDIR => "not a directory"
  | .EISDIR => "is a directory"
  | .ELOOP => "too many levels of symbolic links"
  | .ENAMETOOLONG => "file name too long"
  | .EPERM => "operation not permitted"
  | .ENOENT => "no such file or directory"
  | .ENOSPC => "no space left on device"
  | .EINVAL => "invalid argument"
  | _ => "input/output error"

def isDir (p : String) (follow := true) : Sys Bool := do
  match ← stat p follow with
  | .ok info => return decide (info.kind = .directory)
  | _ => return false

private def validNumber (s : String) : Bool :=
  s.toNat?.isSome && (s == "0" || !s.startsWith "0")

def validVersion (s : String) : Bool :=
  let core := (s.takeWhile (fun c => c.isDigit || c == '.')).toString
  let rest := (s.drop core.length).toString
  let nums := core.splitOn "."
  let letters := (rest.takeWhile Char.isLower).toString
  let ending := (rest.drop letters.length).toString
  (nums.length == 2 || nums.length == 3) && validNumber (nums.headD "") &&
    (nums.headD "") != "0" && (nums.drop 1).all validNumber &&
    (rest.isEmpty || (!letters.isEmpty && ending.toNat?.isSome))

private def dependencyError (kind path version : String) : Option String := Id.run do
  let intro := kind ++ " " ++ path ++ ": version " ++ reprStr version ++ " invalid: "
  let last := (path.splitOn "/").getLast?.getD ""
  let old := path.startsWith "gopkg.in/"
  let suffix := if old then (last.splitOn ".").getLast?.getD "" else last
  let pathVer := if suffix.startsWith "v" then (suffix.drop 1).toString.toNat? else none
  if pathVer.isSome && !old && pathVer.getD 0 < 2 then return some "invalid module path"
  let major := (((version.splitOn ".").headD "").drop 1).toString
  if !version.startsWith "v" || !validNumber major then
    return some (intro ++ "must be of the form v1.2.3")
  let n := major.toNat?.getD 0
  if let some x := pathVer then
    if n != x && !(old && version.startsWith "v0.0.0-") then
      return some (intro ++ "should be v" ++ toString x ++ ", not v" ++ major)
  else if n > 1 && !version.endsWith "+incompatible" then
    return some (intro ++ "should be v0 or v1, not v" ++ major)
  return none

def moduleLine (kind : String) (args : List String) : Option String :=
  match kind with
  | "module" =>
    if args.length != 1 then some "usage: module module/path"
    else if (args.headD "").contains "`" then some "invalid quoted string: unquoted string cannot contain quote"
    else none
  | "go" =>
    if args.length != 1 then some "go directive expects exactly one argument"
    else if !validVersion (args.headD "") then
      some ("invalid go version '" ++ args.headD "" ++ "': must match format 1.23.0")
    else none
  | "exclude" | "require" =>
    if args.length != 2 then some ("usage: " ++ kind ++ " module/path v1.2.3")
    else dependencyError kind (args.headD "") (args.getLast?.getD "")
  | "replace" =>
    if !args.contains "=>" then some "usage: replace module/path [v1.2.3] => other/module v1.4\n\t or replace module/path [v1.2.3] => ../local/directory"
    else if args.reverse[1]? == some "=>" && !(args.getLast?.getD "").startsWith "." && !(args.getLast?.getD "").startsWith "/" then
      some "replacement module without version must be directory path (rooted or starting with . or ..)"
    else none
  | "toolchain" | "retract" | "tool" | "godebug" | "ignore" => none
  | s => some ("unknown directive: " ++ s)

def parseMod (path content : String) : Except String String := Id.run do
  let mut project := ""
  let mut block := ""
  let mut start := ""
  let mut moduleSeen := false
  let mut goSeen := false
  let mut errs : List String := []
  let mut lineNo := 0
  for line in content.splitOn "\n" do
    lineNo := lineNo+1
    let w := ((line.splitOn "//").headD "").trimAscii.toString
    if w.isEmpty then continue
    let ws := (line.takeWhile Char.isWhitespace).length
    let location := path ++ ":" ++ toString lineNo
    let label := location ++ (if ws > 0 then ":" ++ toString (ws+1) else "") ++ ": "
    if w.startsWith (String.singleton (Char.ofNat 65279)) then
      return .error (label ++ "unexpected input character '\\ufeff'")
    if w.startsWith "/*" then
      return .error (label ++ "mod files must use // comments (not /* */ comments)")
    if (w.toList.filter (· == '"')).length % 2 != 0 then
      return .error (location ++ ":" ++ toString (line.length+1) ++ ": unexpected newline in string")
    let toks := ((w.replace "\t" " ").splitOn " ").filter (fun t => !t.isEmpty)
    let toks := if toks.head? == some "module" && (toks[1]?.getD "").startsWith "\"" &&
                   (toks.getLast?.getD "").endsWith "\"" then
                  ["module", String.intercalate " " (toks.drop 1)] else toks
    if w == ")" && !block.isEmpty then
      block := ""
      continue
    if toks.getLast? == some "(" then
      block := toks.headD ""
      start := location ++ ":" ++ toString (ws+1)
      if !["require","replace","exclude","retract","tool","godebug","ignore","module"].contains block then
        return .error (label ++ "unknown block type: " ++ block)
      continue
    let kind := if block.isEmpty then toks.headD "" else block
    let args := if block.isEmpty then toks.drop 1 else toks
    if let some err := moduleLine kind args then
      errs := (label ++ err) :: errs
    else if kind == "go" then
      if goSeen then errs := (label ++ "repeated go statement") :: errs
      goSeen := true
    else if kind == "module" then
      if moduleSeen then errs := (label ++ "repeated module statement") :: errs
      moduleSeen := true
      let raw := args.headD ""
      project := if raw.startsWith "\"" && raw.endsWith "\"" then ((raw.drop 1).dropEnd 1).toString else raw
  if !block.isEmpty then
    errs := (path ++ ":" ++ toString lineNo ++ ": syntax error (unterminated block started at " ++ start ++ ")") :: errs
  if !errs.isEmpty then return .error (String.intercalate "\n" errs.reverse)
  if !moduleSeen then return .error "module is undefined"
  return .ok project

/-- Search from the target directory towards its ancestors. Keep the relative
    spelling for diagnostics so independent targets can use different modules. -/
def discover (dir : String) : Sys (Except String String) := do
  let mut d := dir
  for _ in [: (dir.splitOn "/").length + 2] do
    let path := join d "go.mod"
    match ← read path with
    | .ok bytes => return parseMod path (str bytes)
    | .err .EISDIR => return .error ("read " ++ path ++ ": is a directory")
    | .err .EACCES =>
      if let .ok _ ← stat path then return .error ("open " ++ path ++ ": permission denied")
    | _ => pure ()
    if d == "." then break
    d := if d == "/" then "." else parent d
  return .error "open go.mod: no such file or directory"

private def inClass (c : Char) : List Char → Bool
  | a :: '-' :: b :: rest => (a <= c && c <= b) || inClass c rest
  | a :: rest => a == c || inClass c rest
  | [] => false

/-- A row of the glob DP records which prefixes of the path matched the
    preceding tokens. Like filepath.Match, '*' cannot cross '/'. -/
def glob (pattern path : String) : Bool := Id.run do
  if !pattern.toList.any (fun c => "*?[\\".toList.contains c) then return path == pattern
  let chars := path.toList.toArray
  let mut row := (Array.replicate (chars.size+1) false).setIfInBounds 0 true
  let mut skip := 0
  let pat := pattern.toList.toArray
  for i in [:pat.size] do
    if i < skip then continue
    let p := pat[i]?.getD ' '
    let mut check : Char → Bool := (· == p)
    if p == '\\' then
      let some q := pat[i+1]? | return false
      check := (· == q)
      skip := i+2
    if p == '?' then check := (· != '/')
    if p == '[' then
      let cls := (pat.toList.drop (i+1)).takeWhile (· != ']')
      if cls.isEmpty || i+cls.length+1 >= pat.size then return false
      let neg := cls.head? == some '^'
      let set := if neg then cls.drop 1 else cls
      check := fun c => inClass c set != neg
      skip := i+cls.length+2
    let mut next := #[p == '*' && row[0]?.getD false]
    for j in [:chars.size] do
      let c := chars[j]?.getD ' '
      if p == '*' then
        next := next.push (row[j+1]?.getD false || (c != '/' && next[j]?.getD false))
      else next := next.push (row[j]?.getD false && check c)
    row := next
  return row[chars.size]?.getD false

def excludePatterns (s : String) : List String :=
  [".git", ".idea", ".vscode"] ++ ((s.splitOn ",").filterMap fun p =>
    let q := p.trimAscii.toString
    if q == "" then none else some (clean q))

end Reviser.Paths
