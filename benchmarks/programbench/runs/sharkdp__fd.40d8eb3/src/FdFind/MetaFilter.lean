import FdFind.Types
import FdFind.CharSets
import LojitaCtx.Posix.Types
namespace FdFind.MetaFilter
open FdFind.Types LojitaCtx.Posix

def invalidValue (value arg reason : String) : String :=
  "error: invalid value '" ++ value ++ "' for '" ++ arg ++ "': " ++ reason ++
    "\n\nFor more information, try '--help'.\n"

inductive SizeRel where
  | equal | atLeast | atMost
  deriving Repr, Inhabited

structure SizeTest where
  rel : SizeRel
  amount : Nat
  deriving Repr, Inhabited

def SizeTest.matches (s : SizeTest) (actual : Nat) : Bool :=
  match s.rel with
  | .equal   => actual == s.amount
  | .atLeast => actual >= s.amount
  | .atMost  => actual <= s.amount

private def scale? (unit : String) : Option Nat :=
  match unit.toLower with
  | "b"          => some 1
  | "k" | "kb"   => some (1000^1)
  | "m" | "mb"   => some (1000^2)
  | "g" | "gb"   => some (1000^3)
  | "t" | "tb"   => some (1000^4)
  | "ki" | "kib" => some (1024^1)
  | "mi" | "mib" => some (1024^2)
  | "gi" | "gib" => some (1024^3)
  | "ti" | "tib" => some (1024^4)
  | _            => none

def parseSize? (s : String) : Option SizeTest := do
  let (rel, cs) : SizeRel × List Char := match s.toList with
    | '+' :: rest => (.atLeast, rest)
    | '-' :: rest => (.atMost, rest)
    | rest => (.equal, rest)
  let n ← (String.ofList (cs.takeWhile Char.isDigit)).toNat?
  let unitScale ← scale? (String.ofList (cs.dropWhile Char.isDigit))
  let n := n * unitScale
  guard (n < 2^64)
  return ⟨rel, n⟩

def parseSize (s : String) : Except String SizeTest :=
  match parseSize? s with
  | some t => .ok t
  | none   => .error (invalidValue s "--size <size>"
                ("'" ++ s ++ "' is not a valid size constraint. See 'fd --help'."))

/-- A single size constraint, even at zero, restricts the domain to regular files. -/
def matchSizes (tests : List SizeTest) (st : StatObs) : Bool :=
  tests.isEmpty || (st.kind == .regular && tests.all (·.matches st.size))

structure KindTest where
  active : Bool
  files : Bool
  dirs : Bool
  links : Bool
  exec : Bool
  empty : Bool
  blocks : Bool
  chars : Bool
  pipes : Bool
  sockets : Bool
  deriving Repr, Inhabited

def parseKinds (ts : List String) : KindTest :=
  let f := ts.contains "f"
  let d := ts.contains "d"
  let x := ts.contains "x"
  let e := ts.contains "e"
  let defaultEmpty := e && !f && !d && !x
  { active := !ts.isEmpty, files := f || defaultEmpty, dirs := d || defaultEmpty
    exec := x, empty := e, links := ts.contains "l", blocks := ts.contains "b"
    chars := ts.contains "c", pipes := ts.contains "p", sockets := ts.contains "s" }

def KindTest.matches (t : KindTest) (st : StatObs) (emptyDir : Bool) : Bool :=
  !t.active || match st.kind with
  | .regular   => ((t.files || t.exec) && (!t.exec || (st.mode &&& 0o111) != 0)) &&
                    (!t.empty || st.size == 0)
  | .directory => t.dirs && (!t.empty || emptyDir)
  | .symlink   => t.links && !t.empty
  | .fifo      => t.pipes && !t.empty
  | .socket    => t.sockets && !t.empty
  | .tty       => t.chars && !t.empty
  | .block     => t.blocks && !t.empty

/-- Compile once; keep the delimiter so e.g. `notxt` doesn't match `txt`. -/
def extSuffix (ext : String) : String :=
  "." ++ String.ofList ((ext.toList.dropWhile (· == '.')).map FdFind.CharSets.foldChar)

def matchExts (suffixes : List String) (e : Entry) : Bool :=
  if suffixes.isEmpty then true else
    let name := String.ofList (e.name.toList.map FdFind.CharSets.foldChar)
    suffixes.any fun suf =>
      if !name.endsWith suf then false else
        let pre := (name.dropEnd suf.length).toString
        !pre.isEmpty && !pre.endsWith "\n"

def effectiveStat (follow : Bool) (e : Entry) : StatObs :=
  if follow && e.stat.kind == .symlink then e.target.getD e.stat else e.stat

end FdFind.MetaFilter
