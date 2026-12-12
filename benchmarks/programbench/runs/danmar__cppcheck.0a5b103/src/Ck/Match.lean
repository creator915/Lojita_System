import Ck.Base
import Ck.World
import Ck.Markup
namespace Ck.Match
open Ck.Base Ck.World Ck.Markup

-- Dynamic programming over the prefixes of the pattern and candidate.
def glob (pat s : String) : Bool := Id.run do
  if !pat.contains '*' && !pat.contains '?' then return pat == s
  let chars := s.toList
  let mut row := (Array.replicate (chars.length + 1) false).setIfInBounds 0 true
  for c in pat.toList do
    let mut next := #[c == '*' && row[0]?.getD false]
    for x in chars do
      let j := next.size
      let ok := if c == '*' then row[j]?.getD false || next.back?.getD false
        else (c == '?' || c == x) && row[j-1]?.getD false
      next := next.push ok
    row := next
  return row.back?.getD false

def pathMatch (pattern p : String) : Bool :=
  let mask := normalize pattern
  let path := normalize p
  glob mask path || glob mask ((path.splitOn "/").getLast?.getD "") ||
    glob ("*/" ++ mask) path

def ignored (o : Opts) (p : String) : Bool :=
  (o.values "i").any fun m =>
    pathMatch m p || (normalize p).startsWith (normalize m ++ "/") || glob ("*/" ++ normalize m ++ "/*") p

def sourceFile (path : String) : Bool :=
  [".cpp",".cxx",".cc",".c++",".c",".ipp",".ixx",".tpp",".txx"].any (path.toLower.endsWith ·)

def withoutComment (s : String) : String :=
  if s.contains "//" || s.contains "#" then ((before (before s "//") "#").trimAsciiEnd).toString
  else s

def leadingInt (v : String) : Int :=
  let s := v.trimAsciiStart.toString
  let neg := s.startsWith "-"
  let x := if neg || s.startsWith "+" then skip s 1 else s
  let n := (String.ofList (x.toList.takeWhile Char.isDigit)).toNat?.getD 0
  if neg then -Int.ofNat n else Int.ofNat n

def splitSupp (s : String) : String × String × Option Int :=
  let fields := s.splitOn ":"
  let k := fields.headD ""
  let rest := fields.tail
  let numbered := rest.length ≥ 2 && !((rest.getLast?.getD "").startsWith "/") &&
    !((rest.getLast?.getD "").startsWith "\\")
  (k,normalize (String.intercalate ":" (if numbered then rest.dropLast else rest)),
    if numbered then some (leadingInt (rest.getLast?.getD "")) else none)

def suppresses (s : String) (d : Diag) : Bool :=
  let (k,p,n) := splitSupp s
  glob k d.id && (p == "" || pathMatch p d.file) &&
    (n.isNone || n.getD 0 < 0 || n == some (Int.ofNat d.line))

def addSupp (raw : String) (key : String := "suppress") : Run Unit := do
  let (k,p,n) := splitSupp (withoutComment raw)
  let why := "Failed to add suppression. "
  if k == "" then fail (why ++ "No id.")
  if (k.toList.headD ' ').isDigit ||
     k.toList.any (fun c => !(c.isAlphanum || ['_', '-', '.', '*'].contains c)) then
    fail (why ++ "Invalid id \"" ++ k ++ "\"")
  if p.contains "***" || p.contains "*?" then
    fail (why ++ "Invalid glob pattern '" ++ p ++ "'.")
  let canon := k ++ (if p == "" && n.isNone then "" else ":" ++ p) ++
    (match n with | none => "" | some i => ":" ++ toString i)
  if ((← options).values key).contains canon then fail ("suppression '" ++ canon ++ "' already exists")
  add key canon

def addXml (file : String) : Run Unit := do
  let err := fun code => "failed to load suppressions XML '" ++ file ++ "' (XML_ERROR_" ++ code ++ ")."
  let some src ← content file | fail (err "FILE_NOT_FOUND")
  let tags ← match elements src with
    | .ok es => pure es
    | .error e => fail (err e.kind)
  let mut rest := tags.tail
  for e in tags.tail do
    rest := rest.tail
    if e.depth != 1 then continue
    if e.name != "suppress" then
      fail ("invalid suppression xml file '" ++ file ++ "', expected 'suppress' element but got a '" ++ e.name ++ "'.")
    let fields := rest.takeWhile (·.depth > 1)
    for field in fields do
      if !["id","fileName","lineNumber","symbolName","hash"].contains field.name then
        fail ("unknown element '" ++ field.name ++ "' in suppressions XML '" ++ file ++ "', expected id/fileName/lineNumber/symbolName/hash.")
      if ["lineNumber","hash"].contains field.name && field.body.toInt?.isNone then
        runtimeError ("converting '" ++ field.body ++ "' to integer failed - not an integer")
    let part := fun k => ((fields.reverse.find? (·.name == k)).map Element.body).getD ""
    let name := part "fileName"
    let ln := part "lineNumber"
    if part "id" == "" && (part "hash").toNat?.getD 0 > 0 then continue
    addSupp (part "id" ++ (if name != "" || ln != "" then ":" ++ name else "") ++
      (if ln != "" then ":" ++ ln else ""))

end Ck.Match
