import Seven.Types
namespace Seven.Match
open Seven.Types

def components (p : String) := (p.splitOn "/").filter fun s => !s.isEmpty && s != "."
def joinPath (p s : String) := if p.isEmpty || p == "." then s else if p.endsWith "/" then p ++ s else p ++ "/" ++ s
def fileName (p : String) := (components p).getLast?.getD ""
def parent (p : String) := (String.intercalate "/" (p.splitOn "/").dropLast)
def normalize (p : String) :=
  (if p.startsWith "/" then "/" else "") ++ String.intercalate "/" (components p)

def wildcard (p : String) := p.contains '*' || p.contains '?'

/-- Each DP row records the matched prefixes after one more pattern character. -/
def segment (p s : String) (glob sensitive : Bool) : Bool := Id.run do
  let p := if sensitive then p else p.toLower
  let s := if sensitive then s else s.toLower
  if !glob || !wildcard p then return p == s
  let chars := s.toList.toArray
  let mut row := (Array.replicate (chars.size+1) false).set! 0 true
  for c in p.toList do
    let mut row2 := #[c == '*' && row[0]!]
    for j in [:chars.size] do
      row2 := row2.push (if c == '*' then row2[j]! || row[j+1]! else (c == '?' || c == chars[j]!) && row[j]!)
    row := row2
  return row.back!

structure Rule where
  pat : String
  recurse : Bool := false
  wild : Bool := true
  deriving Inhabited

def mkRule (o : Options) (pat : String) (sw : String := "") : Rule :=
  let r := if sw == "" || !sw.startsWith "r" then o.has "-r" || (o.has "-r0" && wildcard pat)
    else if sw.startsWith "r-" then false else if sw.startsWith "r0" then wildcard pat else true
  ⟨pat,r,!o.has "-spd" && !sw.contains "w-"⟩

def switchRules (o : Options) (key : String) : List Rule :=
  o.switches.filterMap fun s => Id.run do
    if !s.toLower.startsWith key || !s.contains '!' then return none
    let bits := ((s.drop key.length).toString.splitOn "!")
    let pat := String.intercalate "!" bits.tail!
    return some (mkRule o pat bits.head!.toLower)

def wanted (o : Options) := o.names.map (mkRule o ·) ++ switchRules o "-i"
def blocked (o : Options) := switchRules o "-x"

def pathStarts (glob sens : Bool) : List String → List String → Bool
  | [], _ => true
  | _::_, [] => false
  | p::ps, x::xs => segment p x glob sens && pathStarts glob sens ps xs

def pathAtAny (glob sens : Bool) (ps : List String) : List String → Bool
  | [] => ps.isEmpty
  | x::xs => pathStarts glob sens ps (x::xs) || pathAtAny glob sens ps xs

def accepts (r : Rule) (o : Options) (path : String) : Bool :=
  let ps := components r.pat
  let xs := components path
  if r.recurse then pathAtAny r.wild (!o.has "-ssc-") ps xs else pathStarts r.wild (!o.has "-ssc-") ps xs

def selected (o : Options) (path : String) :=
  ((wanted o).isEmpty || (wanted o).any (fun r => accepts r o path)) && !((blocked o).any fun r => accepts r o path)

def safeParts (p : String) : List String :=
  ((components (p.replace "\\" "/")).filter fun s => s != ".." && !s.contains (Char.ofNat 0))

end Seven.Match
