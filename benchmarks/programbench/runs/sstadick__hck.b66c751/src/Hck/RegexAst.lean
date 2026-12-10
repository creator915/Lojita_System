import LojitaCtx.Posix.Types
import Hck.Unicode
namespace Hck.RegexAst

structure Flags where
  icase : Bool := false
  multi : Bool := false
  dotAll : Bool := false
  crlf : Bool := false
  ungreedy : Bool := false
  unicode : Bool := true
  extended : Bool := false
  deriving Inhabited

inductive PropKind where
  | digit | space | word | letter | lower | upper
  | ascii | all | hex | control | punct | graph | print | blank | alnum
  deriving Inhabited, BEq

inductive Chars where
  | range (lo hi : Nat)
  | table (bounds : Array Nat)
  | prop (kind : PropKind) (uni : Bool)
  | union (a b : Chars)
  | inter (a b : Chars)
  | diff (a b : Chars)
  | xorSet (a b : Chars)
  | neg (a : Chars)
  | empty
  deriving Inhabited

inductive WordTest where
  | boundary | nonBoundary | startWord | endWord | leftHalf | rightHalf
  deriving Inhabited

inductive Guard where
  | startText | endText | startLine (crlf : Bool) | endLine (crlf : Bool)
  | word (kind : WordTest) (uni : Bool)
  deriving Inhabited

structure Atom where
  chars : Chars
  uni : Bool
  icase : Bool
  deriving Inhabited

inductive Expr where
  | eps
  | atom (a : Atom)
  | guard (g : Guard)
  | cat (a b : Expr)
  | alt (a b : Expr)
  | rep (a : Expr) (lo : Nat) (hi : Option Nat) (greedy : Bool)
  deriving Inhabited

def between (n lo hi : Nat) : Bool := lo ≤ n && n ≤ hi

def white (n : Nat) : Bool :=
  between n 9 13 || n == 32 || n == 0x85 || n == 0xA0 || n == 0x1680 ||
  between n 0x2000 0x200A || n == 0x2028 || n == 0x2029 || n == 0x202F ||
  n == 0x205F || n == 0x3000

def asciiDigit (n : Nat) : Bool := between n 48 57
def asciiLetter (n : Nat) : Bool := between n 65 90 || between n 97 122
def asciiHex (n : Nat) : Bool := asciiDigit n || between n 65 70 || between n 97 102

private def digits := (Hck.Unicode.lookup "nd").getD #[]
private def letters := (Hck.Unicode.lookup "l").getD #[]

def uniDigit (n : Nat) : Bool := asciiDigit n || (n >= 128 && Hck.Unicode.mem digits n)
def isLetter (n : Nat) : Bool := asciiLetter n || (n >= 128 && Hck.Unicode.mem letters n)

def wordChar (u : Bool) (n : Nat) : Bool :=
  if n < 128 then asciiLetter n || asciiDigit n || n == 95 else u && Hck.Unicode.mem Hck.Unicode.wordSet n

def propMem (u : Bool) (n : Nat) : PropKind → Bool
  | .digit => if u then uniDigit n else asciiDigit n
  | .space => if u then white n else between n 9 13 || n == 32
  | .word => wordChar u n
  | .letter => asciiLetter n
  | .alnum => asciiLetter n || asciiDigit n
  | .lower => between n 97 122
  | .upper => between n 65 90
  | .ascii => n < 128
  | .all => true
  | .hex => asciiHex n
  | .control => n < 32 || n == 127
  | .punct => between n 33 47 || between n 58 64 || between n 91 96 || between n 123 126
  | .graph => between n 33 126
  | .print => between n 32 126
  | .blank => n == 9 || n == 32

def folded (p : Nat → Bool) (ci u : Bool) (n : Nat) : Bool :=
  if !ci then p n else if u then Hck.Unicode.folded p n
  else p n || (if between n 65 90 then p (n+32) else between n 97 122 && p (n-32))

def Chars.mem (ci u : Bool) (n : Nat) : Chars → Bool
  | .table bs => folded (fun k => Hck.Unicode.mem bs k) ci u n
  | .range a b => folded (fun k => between k a b) ci u n
  | .prop k uni => folded (fun c => propMem uni c k) ci u n
  | .union a b => a.mem ci u n || b.mem ci u n
  | .inter a b => a.mem ci u n && b.mem ci u n
  | .diff a b => a.mem ci u n && !b.mem ci u n
  | .xorSet a b => a.mem ci u n != b.mem ci u n
  | .neg a => !a.mem ci u n
  | .empty => false

end Hck.RegexAst
