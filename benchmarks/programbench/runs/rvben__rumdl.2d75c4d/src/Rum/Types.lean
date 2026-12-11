import Std
namespace Rum.Types

abbrev Options := List (String × String)

def get (opts : Options) (key : String) (fallback : String := "") : String :=
  (opts.lookup key).getD fallback

def has (opts : Options) (key : String) : Bool :=
  (opts.lookup key).isSome

def strip (s : String) := s.trimAscii.toString
def lstrip (s : String) := s.trimAsciiStart.toString
def rstrip (s : String) := s.trimAsciiEnd.toString
def cut (s : String) (n : Nat) := (s.drop n).toString
def firstN (s : String) (n : Nat) := (s.take n).toString
def repeatStr (s : String) (n : Nat) := String.join (List.replicate n s)
def csv (s : String) := ((s.splitOn ",").map strip).filter (!·.isEmpty)
def md (n : Nat) := "MD" ++ repeatStr "0" (3 - (toString n).length) ++ toString n

structure Line where
  no : Nat
  text : String
  offset : Nat
  kind : String := ""
  deriving Inhabited, Repr

def Line.blank (l : Line) : Bool := (strip l.text).isEmpty
def Line.indent (l : Line) : Nat := l.text.length - (lstrip l.text).length
def Line.stop (l : Line) : Nat := l.offset + l.text.utf8ByteSize
def Line.skip (l : Line) : Bool := l.kind != ""

structure Doc where
  lines : Array Line
  src : String
  path : String
  opts : Options
  stdin : Bool
  files : List String := []
  deriving Inhabited

def Doc.line (d : Doc) (no : Nat) : Line :=
  if no == 0 then default else d.lines[no-1]?.getD default

structure Fix where
  start : Nat
  stop : Nat
  replacement : String
  deriving Inhabited, Repr, BEq

structure Issue where
  rule : Nat
  line : Nat
  col : Nat
  msg : String
  fix : Option Fix := none
  severity : String := "warning"
  deriving Inhabited, Repr

def warn (n : Nat) (l : Line) (col : Nat) (msg : String)
    (fix : Option Fix := none) (severity : String := "warning") : Issue :=
  ⟨n, l.no, col, msg, fix, severity⟩

def edit (l : Line) (start len : Nat) (s : String) : Option Fix :=
  some ⟨l.offset + (firstN l.text start).utf8ByteSize,
        l.offset + (firstN l.text (start + len)).utf8ByteSize, s⟩

def whole (l : Line) (s : String) : Option Fix := some ⟨l.offset, l.stop, s⟩

structure Result where
  out : String := ""
  err : String := ""
  code : UInt32 := 0
  writes : List (String × String) := []
  deriving Inhabited

end Rum.Types
