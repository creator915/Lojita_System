import Pls.Types
import LojitaCtx.Posix.Types
namespace Pls.Detail

open Pls.Types LojitaCtx.Posix

private inductive Field where
  | dev | ino | nlink | typ | perm | oct | user | uid | group | gid
  | size | blocks | btime | ctime | mtime | atime | git
  deriving BEq, Inhabited

private def standard : List Field :=
  [.nlink, .typ, .perm, .user, .group, .size, .mtime]

private def every : List Field :=
  [.dev, .ino, .nlink, .typ, .perm, .oct, .user, .uid, .group, .gid,
   .size, .blocks, .btime, .ctime, .mtime, .atime, .git]

private def fieldsFor : String → List Field
  | "std" => standard
  | "all" => every
  | "dev" => [.dev]
  | "ino" => [.ino]
  | "nlink" => [.nlink]
  | "typ" => [.typ]
  | "perm" => [.perm]
  | "oct" => [.oct]
  | "user" => [.user]
  | "uid" => [.uid]
  | "group" => [.group]
  | "gid" => [.gid]
  | "size" => [.size]
  | "blocks" => [.blocks]
  | "btime" => [.btime]
  | "ctime" => [.ctime]
  | "mtime" => [.mtime]
  | "atime" => [.atime]
  | "git" => [.git]
  | _ => []

-- Reintroducing a field moves it to the right; "none" clears the entire sequence.
private def selected (raw : List String) : List Field :=
  raw.foldl (fun cols arg =>
    if arg == "none" then [] else
    (fieldsFor arg).foldl (fun cs f => cs.filter (fun c => c != f) ++ [f]) cols) []

def active (o : Opts) : Bool := !(selected o.det).isEmpty

private def Field.label : Field → String
  | .dev => "Device"
  | .ino => "inode"
  | .nlink => "Link#"
  | .typ => "T"
  | .perm => "Permissions"
  | .oct => "SUGO"
  | .user => "User"
  | .uid => "UID"
  | .group => "Group"
  | .gid => "GID"
  | .size => "Size"
  | .blocks => "Blocks"
  | .btime => "Created"
  | .ctime => "Changed"
  | .mtime => "Modified"
  | .atime => "Accessed"
  | .git => "Git"

private def Field.rightAligned : Field → Bool
  | .dev | .ino | .nlink | .oct | .uid | .gid | .size | .blocks => true
  | _ => false

-- Track visible length at construction, before inserting terminal control codes.
private structure Cell where
  body : String
  width : Nat
  deriving Inhabited

private def spaces (n : Nat) : String := String.ofList (List.replicate n ' ')

private def paint (color : Bool) (sgr s : String) : String :=
  if color then "\x1b[" ++ sgr ++ "m" ++ s ++ "\x1b[0m" else s

private def plain (s : String) : Cell := ⟨s, s.length⟩

private def ink (color : Bool) (sgr s : String) : Cell :=
  ⟨paint color sgr s, s.length⟩

private def Cell.join (a b : Cell) : Cell := ⟨a.body ++ b.body, a.width + b.width⟩

private def typeCell (c : Bool) : FileKind → Cell
  | .regular => ink c "2" "f"
  | .directory => ink c "34" "d"
  | .symlink => plain "l"
  | .fifo => plain "p"
  | .socket => plain "s"
  | .tty => plain "c"
  | .block => plain "b"

private def modeTriplet (color : Bool) (bits : Nat) (special sticky : Bool) : Cell :=
  let off := ink color "2" "-"
  let r := if bits / 4 % 2 == 1 then ink color "33" "r" else off
  let w := if bits / 2 % 2 == 1 then ink color "31" "w" else off
  let exec := bits % 2 == 1
  let x := if special then
             let ch := if sticky then (if exec then "t" else "T") else (if exec then "s" else "S")
             ink color "35" ch
           else if exec then ink color "32" "x" else off
  (r.join w).join x

private def permissions (color : Bool) (mode : Nat) : Cell :=
  let u := modeTriplet color (mode / 64) (mode / 2048 % 2 == 1) false
  let g := modeTriplet color (mode / 8) (mode / 1024 % 2 == 1) false
  let o := modeTriplet color mode (mode / 512 % 2 == 1) true
  ⟨u.body ++ " " ++ g.body ++ " " ++ o.body, 11⟩

private def octal (color : Bool) (mode : Nat) : Cell :=
  let s := mode / 512 % 8
  let special := if s == 0 then " " else paint color "35" (toString s)
  ⟨special ++ paint color "34" (toString (mode / 64 % 8)) ++
    paint color "2;34" (toString (mode / 8 % 8)) ++ paint color "2" (toString (mode % 8)), 4⟩

private def twoDigits (n : Nat) : String :=
  (if n < 10 then "0" else "") ++ toString n

private def monthName (m : Nat) : String :=
  ["Jan", "Feb", "Mar", "Apr", "May", "Jun",
   "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"][m - 1]?.getD "Jan"

-- March-based Gregorian decomposition of a count of days since 1970-01-01.
private def date (days : Int) : String :=
  let z := (days + 719468).toNat
  let era := z / 146097
  let doe := z % 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let y := era * 400 + yoe + (if m ≤ 2 then 1 else 0)
  toString y ++ "-" ++ monthName m ++ "-" ++ twoDigits d

private def timestamp (shift : Int) (color : Bool) (sgr : String) (ns : Nat) : Cell :=
  let secs := Int.ofNat (ns / 1000000000) + shift
  let dd := date (secs / 86400)
  let h := (secs / 3600 % 24).toNat
  let mm := (secs / 60 % 60).toNat
  let hh := if h % 12 == 0 then 12 else h % 12
  let clock := " " ++ twoDigits hh ++ ":" ++ twoDigits mm ++ (if h < 12 then "am" else "pm")
  (ink color sgr dd).join (plain clock)

private def roundEven (a b : Nat) : Nat :=
  let q := a / b
  let r₂ := 2 * (a % b)
  if r₂ > b || (r₂ == b && q % 2 == 1) then q + 1 else q

-- The displayed tenth is rounded from binary64, not directly from the
-- ideal rational (e.g. 1050 decimal bytes => 1.1 kB, 1150 => 1.1 kB).
private def tenths (bytes factor : Nat) : Nat :=
  let inputStep := 2 ^ (bytes.log2 - 52)
  let n := roundEven bytes inputStep * inputStep
  let denom := 2 ^ (52 - (n / factor).log2)
  roundEven (10 * roundEven (n * denom) factor) denom

private def chooseScale (n step factor : Nat) (current : String) :
    List String → Nat × String
  | [] => (factor, current)
  | p :: ps =>
    if n < factor * step then (factor, current)
    else chooseScale n step (factor * step) p ps

private def fileSize (color : Bool) (unit : String) (n : Nat) : Cell :=
  let (value, pfx) := if unit == "none" then (toString n, "")
    else
      let decimal := unit == "decimal"
      let (scale, pfx) := if decimal then
          chooseScale n 1000 1 " " ["k", "M", "G", "T", "P", "E", "Z", "Y"]
        else chooseScale n 1024 1 "  " ["Ki", "Mi", "Gi", "Ti", "Pi", "Ei", "Zi", "Yi"]
      let q := tenths n scale
      (toString (q / 10) ++ "." ++ toString (q % 10), pfx)
  ⟨paint color "1" value ++ " " ++ pfx ++ paint color "2" "B", value.length + pfx.length + 2⟩

private def fieldCell (o : Opts) (n : Node) : Field → Cell
  | .dev => plain (toString n.st.dev)
  | .ino => plain (toString n.st.ino)
  | .nlink => plain (toString n.st.nlink)
  | .typ => typeCell o.color n.st.kind
  | .perm => permissions o.color n.st.mode
  | .oct => octal o.color n.st.mode
  | .user => ink o.color (if n.st.uid == 0 then "1;34" else "2") n.user
  | .uid => ink o.color (if n.st.uid == 0 then "1;34" else "2") (toString n.st.uid)
  | .group => ink o.color "2" n.group
  | .gid => ink o.color "2" (toString n.st.gid)
  | .size => if n.st.kind == .directory then plain "" else fileSize o.color o.unit n.st.size
  | .blocks => if n.st.kind == .directory then plain "" else plain (toString n.st.blocks)
  | .btime => if n.btimeNs == 0 then plain "" else timestamp o.tzShift o.color "1;32" n.btimeNs
  | .ctime => timestamp o.tzShift o.color "1;33" n.st.ctimeNs
  | .mtime => timestamp o.tzShift o.color "1;33" n.st.mtimeNs
  | .atime => timestamp o.tzShift o.color "1;34" n.st.atimeNs
  | .git => plain n.git

private def padded (f : Field) (width : Nat) (cell : Cell) : String :=
  let pad := spaces (width - cell.width)
  if f.rightAligned then pad ++ cell.body else cell.body ++ pad

def render (o : Opts) (rows : List (Node × String)) : String := Id.run do
  let fields := selected o.det
  if fields.isEmpty then
    return String.join (rows.map (fun (_, name) => name ++ "\n"))
  let table := rows.map fun (n, name) => (fields.map (fieldCell o n), name)
  let initial := fields.map fun f => if o.header then f.label.length else 0
  let widths := table.foldl (fun ws (cs, _) =>
    List.zipWith (fun w (c : Cell) => max w c.width) ws cs) initial
  let layout := List.zip fields widths
  let header := if o.header then
      String.join (layout.map fun (f, w) =>
        paint o.color "1;4;3" (padded f w (plain f.label) ++ " ")) ++
        paint o.color "1;4;3" "Name" ++ "\n"
    else ""
  return table.foldl (fun acc (cells, name) =>
    let parts := List.zipWith (fun (f, w) c => padded f w c ++ " ") layout cells
    acc ++ String.join parts ++ name ++ "\n") header

end Pls.Detail
