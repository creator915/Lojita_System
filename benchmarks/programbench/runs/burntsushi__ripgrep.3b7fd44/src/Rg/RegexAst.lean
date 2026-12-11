import Rg.RegexChar
namespace Rg.RegexAst
open Rg.RegexChar

structure Flags where
  unicode : Bool := true
  icase : Bool := false
  multi : Bool := true
  dotAll : Bool := false
  swap : Bool := false
  verbose : Bool := false
  crlf : Bool := false
  delim : Nat := 10
  deriving Inhabited

inductive WordTest where
  | boundary | nonboundary | start | stop | leftHalf | rightHalf
  deriving Inhabited

inductive Guard where
  | first | last
  | bol (crlf : Bool) (delim : Nat)
  | eol (crlf : Bool) (delim : Nat)
  | wordAt (uc : Bool) (t : WordTest)
  deriving Inhabited

inductive Rx where
  | empty
  | lit (unicode ci : Bool) (n : Nat)
  | cls (unicode : Bool) (test : Nat → Bool)
  | anchor (test : Guard)
  | cat (a b : Rx)
  | alt (a b : Rx)
  | rep (r : Rx) (lo : Nat) (hi : Option Nat) (greedy : Bool)
  | cap (group : Nat) (r : Rx)
  deriving Inhabited

-- Balanced concatenations and alternatives keep long flat patterns off the call stack.
def combine (op : Rx → Rx → Rx) (xs : Array Rx) : Rx :=
  build (xs.size.log2 + 2) 0 xs.size
where
  build : Nat → Nat → Nat → Rx
    | 0, _, _ => .empty
    | k+1, i, n =>
      if n == 0 then .empty
      else if n == 1 then xs[i]?.getD .empty
      else let h := n/2; op (build k i h) (build k (i+h) (n-h))

def literal (f : Flags) (n : Nat) (byteEsc : Bool := false) : Rx :=
  if f.unicode || byteEsc || n < 128 then .lit f.unicode f.icase n
  else combine .cat ((String.utf8EncodeChar (Char.ofNat n)).toArray.map (fun b => .lit false false b.toNat))

structure Parsed where
  rx : Rx
  groups : List (Nat × String) := []
  upper : Bool := false
  sawLiteral : Bool := false
  hasLF : Bool := false
  hasNul : Bool := false
  raw : Bool := false

def newlineError : String :=
  "rg: the literal \"\\n\" is not allowed in a regex\n\nConsider enabling multiline mode with the --multiline flag (or -U for short).\nWhen multiline mode is enabled, new line characters can be matched.\n"

def nulError : String :=
  "rg: pattern contains \"\\0\" but it is impossible to match\n\nConsider enabling text mode with the --text flag (or -a for short). Otherwise,\nbinary detection is enabled and matching a NUL byte is impossible.\n"

end Rg.RegexAst
