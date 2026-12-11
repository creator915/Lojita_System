import Dutree.Types
import LojitaCtx.Posix.Types
namespace Dutree.Colors
open Dutree.Types LojitaCtx.Posix

abbrev Rules := List (String × String)

/-- Last setting for a key wins. The environment can specify an explicitly
    empty SGR string; this is distinct from omitting the key. -/
def readRules (s : String) : Rules :=
  (s.splitOn ":").foldl (fun acc chunk =>
    match chunk.splitOn "=" with
    | key :: value :: _ => (key, value) :: acc
    | _ => acc) []

def malformed (s : String) : Bool :=
  (s.splitOn ":").any fun chunk => !chunk.isEmpty && !chunk.contains '='

def extension? (name : String) : Option String :=
  match (name.splitOn ".").reverse with
  | ext :: more@(_ :: _) => if more == [""] then none else some ext
  | _ => none

private def classStyle (rules : Rules) (e : Entry) : Option String := Id.run do
  if rules.isEmpty || e.path.isEmpty then return none
  let key (k : String) := rules.lookup k
  if let some present := e.linkTargetExists then
    if present then
      if let some c := key "ln" then return some c
    if let some c := key "or" then return some c
  if e.kind == .directory then
    if (e.mode &&& 0o002) != 0 then
      if let some c := key "ow" then return some c
    if let some c := key "di" then return some c
  if e.kind == .block || e.kind == .tty then
    if let some c := key "bd" then return some c
  if e.kind == .socket then
    if let some c := key "so" then return some c
  if (e.mode &&& 0o111) != 0 then
    if let some c := key "ex" then return some c
  return none

def style (rules : Rules) (e : Entry) : Option String := Id.run do
  if rules.isEmpty || e.path.isEmpty then return none
  if let some v := classStyle rules e then return some v
  let key (k : String) := rules.lookup k
  if let some x := extension? e.name then
    if let some c := key ("*." ++ x) then return some c
  if e.kind == .regular then return key "fi"
  return none

def paint (attr : Option String) (s : String) : String :=
  match attr with
  | some v => "\x1b[" ++ v ++ "m" ++ s ++ "\x1b[0m"
  | none => s

private def splitError (k : String) : Option String := Id.run do
  if k.utf8ByteSize < 2 then return some ("byte index 2 is out of bounds of `" ++ k ++ "`")
  for (c, pos) in k.toList.zipIdx.take 2 do
    let start := if pos == 0 then 0 else (k.toList.headD ' ').utf8Size
    if start < 2 && start + c.utf8Size > 2 then
      return some ("byte index 2 is not a char boundary; it is inside '" ++ String.singleton c ++
                   "' (bytes " ++ toString start ++ ".." ++ toString (start + c.utf8Size) ++ ") of `" ++ k ++ "`")
  return none

private def checksExtensions (rules : Rules) (e : Entry) : Bool := Id.run do
  let some x := extension? e.name | return false
  return (classStyle rules e).isNone && (rules.lookup ("*." ++ x)).isNone

mutual
  private def needsLookup (rules : Rules) : Tree → Bool
    | .node e children => checksExtensions rules e || anyLookup rules children
  private def anyLookup (rules : Rules) : List Tree → Bool
    | [] => false
    | x :: xs => needsLookup rules x || anyLookup rules xs
end

/-- Ordinary two-byte type keys and *.suffix keys can be processed directly.
    Test malformed byte boundaries explicitly rather than slicing a short key. -/
def keyDiagnostic? (ascii : Bool) (s : String) (roots : List Tree) (pid : Nat) : Option Output := do
  if ascii then none else
    let rules := readRules s
    let why ← rules.findSome? (fun (k, _) => splitError k)
    if anyLookup rules roots then
      return { code := 101, err := "\nthread 'main' (" ++ toString pid ++ ") panicked at src/lib.rs:530:20:\n" ++
                                  why ++ "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n" }
    else none

end Dutree.Colors

