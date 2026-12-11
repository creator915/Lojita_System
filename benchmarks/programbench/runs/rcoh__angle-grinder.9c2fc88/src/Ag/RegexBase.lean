import LojitaCtx.Posix.Types
namespace Ag.RegexBase

structure Flags where
  insensitive : Bool := false
  multi : Bool := false
  dotNL : Bool := false
  swapGreed : Bool := false
  extended : Bool := false
  unicode : Bool := true
  crlf : Bool := false
  deriving Inhabited

def setFlag (f : Flags) (flag : Char) (v : Bool) : Option Flags :=
  match flag with
  | 'i' => some { f with insensitive := v }
  | 'm' => some { f with multi := v }
  | 's' => some { f with dotNL := v }
  | 'U' => some { f with swapGreed := v }
  | 'x' => some { f with extended := v }
  | 'u' => some { f with unicode := v }
  | 'R' => some { f with crlf := v }
  | _ => none

def within (n a b : Nat) : Bool := a ≤ n && n ≤ b

def spaceCode (n : Nat) (u : Bool) : Bool :=
  within n 9 13 || n == 32 ||
  (u && (n == 0x85 || n == 0xA0 || n == 0x1680 || within n 0x2000 0x200A ||
    within n 0x2028 0x2029 || n == 0x202F || n == 0x205F || n == 0x3000))

def digitCode (n : Nat) (u : Bool) : Bool :=
  within n 48 57 || (u && n ≥ 128 && (
    within n 0x1D7CE 0x1D7FF ||
    [0x660,0x6F0,0x7C0,0x966,0x9E6,0xA66,0xAE6,0xB66,0xBE6,0xC66,
     0xCE6,0xD66,0xDE6,0xE50,0xED0,0xF20,0x1040,0x1090,0x17E0,0x1810,
     0x1946,0x19D0,0x1A80,0x1A90,0x1B50,0x1BB0,0x1C40,0x1C50,0xA620,
     0xA8D0,0xA900,0xA9D0,0xA9F0,0xAA50,0xABF0,0xFF10,0x104A0,
     0x10D30,0x11066,0x110F0,0x11136,0x111D0,0x112F0,0x11450,0x114D0,
     0x11650,0x116C0,0x11730,0x118E0,0x11950,0x11C50,0x11D50,0x11DA0,
     0x16A60,0x16AC0,0x16B50,0x1E140,0x1E2F0,0x1E950,0x1FBF0].any
       (fun z => within n z (z+9))))

def letterCode (n : Nat) (u : Bool) : Bool :=
  within n 65 90 || within n 97 122 || (u && (
    n == 0xAA || n == 0xBA || n == 0xB5 || within n 0xC0 0xD6 ||
    within n 0xD8 0xF6 || within n 0xF8 0x2C1 || within n 0x370 0x373 ||
    within n 0x376 0x377 || within n 0x37B 0x37D || n == 0x37F ||
    n == 0x386 || within n 0x388 0x38A || n == 0x38C ||
    within n 0x38E 0x3A1 || within n 0x3A3 0x481 ||
    within n 0x48A 0x52F || within n 0x531 0x556 || within n 0x560 0x588 ||
    within n 0x5D0 0x5EA || within n 0x5EF 0x5F2 || within n 0x620 0x64A ||
    within n 0x66E 0x66F || within n 0x671 0x6D3 || n == 0x6D5 ||
    within n 0x6FA 0x6FC || within n 0x904 0x939 || within n 0x958 0x961 ||
    within n 0xE01 0xE30 || within n 0x10A0 0x10FF ||
    within n 0x1E00 0x1FFF || n == 0x212A || n == 0x212B ||
    within n 0x3041 0x3096 || within n 0x30A1 0x30FA ||
    within n 0x3105 0x312F || within n 0x3400 0x4DBF ||
    within n 0x4E00 0x9FFF || within n 0xA960 0xA97C ||
    within n 0xAC00 0xD7A3 || within n 0xF900 0xFAFF ||
    within n 0xFF21 0xFF3A || within n 0xFF41 0xFF5A ||
    within n 0x20000 0x2FA1F))

def markCode (n : Nat) : Bool :=
  within n 0x300 0x36F || within n 0x483 0x489 || within n 0x591 0x5BD ||
  n == 0x5BF || within n 0x64B 0x65F || within n 0x900 0x903 ||
  within n 0x93A 0x94F || within n 0x1AB0 0x1AFF || within n 0x1DC0 0x1DFF ||
  within n 0x20D0 0x20FF || within n 0xFE00 0xFE0F || within n 0xFE20 0xFE2F

def wordCode (n : Nat) (u : Bool) : Bool :=
  n == 95 || letterCode n u || digitCode n u || (u && (markCode n ||
    within n 0x200C 0x200D || within n 0x203F 0x2040 || n == 0x2054 ||
    within n 0xFE33 0xFE34 || within n 0xFE4D 0xFE4F || n == 0xFF3F))

def lowerCode (n : Nat) (u : Bool) : Nat :=
  if within n 65 90 || (u && (within n 0xC0 0xD6 || within n 0xD8 0xDE ||
    within n 0x391 0x3A1 || within n 0x3A3 0x3AB || within n 0x410 0x42F ||
    within n 0xFF21 0xFF3A)) then n + 32
  else if !u then n else if within n 0x400 0x40F then n + 80
  else if n == 0x178 then 0xFF else if n == 0x212A then 107
  else if n == 0x212B then 0xE5 else if n == 0x17F then 115
  else if n == 0x3C2 then 0x3C3 else n

def upperCode (n : Nat) (u : Bool) : Nat :=
  if within n 97 122 || (u && (within n 0xE0 0xF6 || within n 0xF8 0xFE ||
    within n 0x3B1 0x3C1 || within n 0x3C3 0x3CB || within n 0x430 0x44F ||
    within n 0xFF41 0xFF5A)) then n - 32
  else if !u then n else if within n 0x450 0x45F then n - 80
  else if n == 0xFF then 0x178 else n

inductive Family where
  | digit | word | space | alpha | lower | upper | alnum | ascii | blank | cntrl
  | graph | print | punct | xdigit | mark
  deriving Inhabited

def Family.test (p : Family) (n : Nat) (u : Bool) : Bool :=
  match p with
  | .digit => digitCode n u
  | .space => spaceCode n u
  | .word => wordCode n u
  | .alpha => letterCode n u
  | .lower => upperCode n u != n
  | .upper => lowerCode n u != n
  | .alnum => letterCode n u || digitCode n u
  | .ascii => n < 128
  | .blank => n == 32 || n == 9
  | .cntrl => n < 32 || n == 127
  | .graph => within n 33 126
  | .print => within n 32 126
  | .punct => within n 33 126 && !letterCode n false && !digitCode n false
  | .xdigit => within n 48 57 || within n 65 70 || within n 97 102
  | .mark => markCode n

inductive CSet where
  | empty
  | range (lo hi : Nat)
  | prop (fam : Family) (useUnicode : Bool)
  | union (l r : CSet)
  | inter (l r : CSet)
  | sub (l r : CSet)
  | xor (l r : CSet)
  | neg (s : CSet)
  deriving Inhabited

def CSet.one (c : Char) := CSet.range c.toNat c.toNat

def dotSet (f : Flags) : CSet :=
  .neg (if f.dotNL then .empty else if f.crlf then .union (.one '\r') (.one '\n')
    else .one '\n')

def foldTest (p : Nat → Bool) (c : Nat) (f : Flags) : Bool :=
  p c || (f.insensitive && (let lo := lowerCode c f.unicode
    p lo || p (upperCode lo f.unicode) || (f.unicode && (
      (lo == 107 && p 0x212A) || (lo == 115 && p 0x17F) ||
      (lo == 0x3C3 && p 0x3C2) || (lo == 0xE5 && p 0x212B)))))

def CSet.test (f : Flags) (c : Nat) : CSet → Bool
  | .empty => false
  | .range lo hi => foldTest (fun x => within x lo hi) c f
  | .prop fam u => foldTest (fun x => fam.test x u) c f
  | .union l r => l.test f c || r.test f c
  | .inter l r => l.test f c && r.test f c
  | .sub l r => l.test f c && !r.test f c
  | .xor l r => l.test f c != r.test f c
  | .neg s => !s.test f c

inductive Anchor where
  | startText | endText | startLine | endLine
  | wordBoundary | nonBoundary | wordStart | wordEnd | startHalf | endHalf
  deriving Inhabited

def Anchor.test (a : Anchor) (f : Flags) (prev next : Option Char) : Bool :=
  let wasWord := prev.any fun c => wordCode c.toNat f.unicode
  let nowWord := next.any fun c => wordCode c.toNat f.unicode
  match a with
  | .startText => prev.isNone
  | .endText => next.isNone
  | .startLine => prev.isNone || (f.multi && (prev == some '\n' ||
      (f.crlf && prev == some '\r' && next != some '\n')))
  | .endLine => next.isNone || (f.multi && (if f.crlf then next == some '\r' ||
      (next == some '\n' && prev != some '\r') else next == some '\n'))
  | .wordBoundary => wasWord != nowWord
  | .nonBoundary => wasWord == nowWord
  | .wordStart => !wasWord && nowWord
  | .wordEnd => wasWord && !nowWord
  | .startHalf => !wasWord
  | .endHalf => !nowWord

inductive Rx where
  | eps
  | charSet (f : Flags) (s : CSet)
  | guard (f : Flags) (a : Anchor)
  | cat (l r : Rx)
  | alt (l r : Rx)
  | capture (id : Nat) (body : Rx)
  | rep (lo : Nat) (hi : Option Nat) (greedy : Bool) (body : Rx)
  deriving Inhabited

structure Parsed where
  tree : Rx
  names : Array String
  unnamed : Nat

structure Issue where
  atPos : Nat
  width : Nat
  msg : String
  first : Option (Nat × Nat) := none
  deriving Inhabited

end Ag.RegexBase
