import LojitaCtx.Posix.Types
namespace Surgeon.Types

structure Detector where
  flag : String
  label : String
  scan : String → List String

abbrev Chars := Array Char
abbrev MatchLen := Chars → Nat → Nat

def spanLoop (a : Chars) (ok : Char → Bool) (start : Nat) : Nat → Nat → Nat
  | 0, n => n - start
  | fuel+1, n => if h : n < a.size then
      if ok a[n] then spanLoop a ok start fuel (n+1) else n-start
    else n-start

def spanLen (a : Chars) (i : Nat) (ok : Char → Bool) : Nat :=
  spanLoop a ok i (a.size - i) i

def slice (a : Chars) (i len : Nat) : String :=
  String.ofList (a.extract i (i+len)).toList

def scanLoop (a : Chars) (len : MatchLen) : Nat → Nat → List String → List String
  | 0, _, acc => acc.reverse
  | fuel+1, i, acc =>
    if i ≥ a.size then acc.reverse
    else
      let n := len a i
      if n == 0 then scanLoop a len fuel (i+1) acc
      else scanLoop a len fuel (i+n) (slice a i n :: acc)

def scanMatches (len : MatchLen) (s : String) : List String :=
  let a := s.toList.toArray
  scanLoop a len a.size 0 []

structure Config where
  flags : List String := []
  file : String := ""
  directory : String := ""
  output : String := ""
  drop : String := ""
  filter : String := ""
  add : String := ""
  update : String := ""
  remove : String := ""
  deriving Inhabited

def Config.on (c : Config) (short : String) : Bool := c.flags.contains short

structure Answer where
  stdout : String := ""
  stderr : String := ""
  status : UInt32 := 0
  deriving Inhabited

end Surgeon.Types
