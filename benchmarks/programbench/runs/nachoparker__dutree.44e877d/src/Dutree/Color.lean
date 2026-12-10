import LojitaCtx.Posix.Types
namespace Dutree.Color
open LojitaCtx.Posix

abbrev Rules := List (String × String)

def rules (s : String) : Rules :=
  let parts := (s.splitOn ":").takeWhile (fun t => !t.isEmpty)
  parts.foldl (fun acc t =>
    match t.splitOn "=" with
    | key :: val :: _ => (key, val) :: acc
    | _ => acc) []

def badSyntax (s : String) : Bool :=
  ((s.splitOn ":").takeWhile (fun t => !t.isEmpty)).any fun t => !(t.contains '=')

def hasKey (rs : Rules) (key : String) : Bool :=
  rs.any (fun p => p.1 == key)

def extension (name : String) : Option String :=
  match (name.splitOn ".").reverse with
  | _ :: [""] => none
  | ext :: _ :: _ => some ext
  | _ => none

def colorKey (rs : Rules) (name : String) (st : StatObs)
    (followKind : Option FileKind) (linkValid : Bool) : String := Id.run do
  if rs.isEmpty then return ""
  let dir := followKind == some .directory
  let reg := followKind == some .regular
  let mode := st.mode
  let sticky := mode &&& 0o1000 != 0
  let ow := mode &&& 0o002 != 0
  let applies (p : Bool) (k : String) := p && hasKey rs k
  if st.kind == .symlink then
    if applies linkValid "ln" then return "ln"
    if hasKey rs "or" then return "or"
  if applies (dir && sticky && ow) "tw" then return "tw"
  if applies (dir && ow) "ow" then return "ow"
  if applies (dir && sticky) "st" then return "st"
  if applies dir "di" then return "di"
  if applies (mode &&& 0o4000 != 0) "su" then return "su"
  if applies (mode &&& 0o2000 != 0) "sg" then return "sg"
  if applies (mode &&& 0o111 != 0) "ex" then return "ex"
  if let some ext := extension name then
    let key := "*." ++ ext
    if hasKey rs key then return key
  if applies reg "fi" then return "fi"
  if applies (followKind == some .socket) "so" then return "so"
  if applies (followKind == some .fifo) "pi" then return "pi"
  if applies (followKind == some .tty) "cd" then return "cd"
  if applies (!reg) "bd" then return "bd"
  return ""

end Dutree.Color
