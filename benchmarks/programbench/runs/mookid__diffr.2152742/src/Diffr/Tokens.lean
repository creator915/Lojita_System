import LojitaCtx.Posix.Types
import Diffr.Unicode
namespace Diffr.Tokens
open LojitaCtx.Posix

def asciiWhite (x : UInt8) : Bool :=
  x == 32 || x == 9 || x == 10 || x == 12 || x == 13

private def asciiClass (x : UInt8) : Nat :=
  if (x >= 65 && x <= 90) || (x >= 97 && x <= 122) || (x >= 48 && x <= 57) || x == 95 then 1
  else if x == 32 || x == 9 then 2 else 0

private structure Group where
  kind : Nat := 0
  revBytes : Bytes := []
  revTokens : List Bytes := []

private def Group.close (g : Group) : List Bytes :=
  if g.revBytes.isEmpty then g.revTokens else g.revBytes.reverse :: g.revTokens

private def Group.add (g : Group) (kind : Nat) (s : Bytes) : Group :=
  if kind == 0 then ⟨0, [], s :: g.close⟩
  else if kind == g.kind then {g with revBytes := s.reverse ++ g.revBytes}
  else ⟨kind, s.reverse, g.close⟩

private def asciiTokens (g : Group) : Bytes → List Bytes
  | [] => g.close.reverse
  | 13 :: 10 :: tl => asciiTokens (g.add 0 [13, 10]) tl
  | x :: tl => asciiTokens (g.add (asciiClass x) [x]) tl

-- Group extending characters with their base so a changed grapheme does not
-- leave part of a combining sequence or an emoji in the neighboring span.
private def regional (c : Nat) := 0x1f1e6 ≤ c && c ≤ 0x1f1ff
private def prependChar (c : Nat) : Bool :=
  (0x600 ≤ c && c ≤ 0x605) || c == 0x6dd || c == 0x70f ||
  (0x890 ≤ c && c ≤ 0x891) || c == 0x8e2 || c == 0xd4e || c == 0x110bd ||
  c == 0x110cd || (0x111c2 ≤ c && c ≤ 0x111c3) || c == 0x1193f ||
  c == 0x11941 || c == 0x11a3a || (0x11a84 ≤ c && c ≤ 0x11a89) || c == 0x11d46 || c == 0x11f02

private def isCtrl (c : Nat) : Bool :=
  Unicode.control c && c != 0x200d && !Unicode.extend c && !prependChar c

private def hangul (c : Nat) : Nat :=
  if (0x1100 ≤ c && c ≤ 0x115f) || (0xa960 ≤ c && c ≤ 0xa97c) then 1
  else if (0x1160 ≤ c && c ≤ 0x11a7) || (0xd7b0 ≤ c && c ≤ 0xd7c6) then 2
  else if (0x11a8 ≤ c && c ≤ 0x11ff) || (0xd7cb ≤ c && c ≤ 0xd7fb) then 3
  else if 0xac00 ≤ c && c ≤ 0xd7a3 then if (c - 0xac00) % 28 == 0 then 4 else 5
  else 0

private def followsEmoji (rev : List Char) : Bool :=
  match rev with
  | x :: xs => x.toNat == 0x200d && ((xs.dropWhile fun z => Unicode.extend z.toNat).head?.any fun z => Unicode.pictographic z.toNat)
  | [] => false

private def attached (c : Nat) : List Char → Bool
  | [] => false
  | p :: tl =>
    let n := p.toNat
    if n == 13 && c == 10 then true
    else if isCtrl n || isCtrl c then false
    else if Unicode.extend c || c == 0x200d || Unicode.spacingMark c || prependChar n then true
    else if regional n && regional c then !(tl.head?.any fun z => regional z.toNat)
    else if n == 0x200d && Unicode.pictographic c then followsEmoji (p :: tl)
    else
      let hp := hangul n
      let hc := hangul c
      (hp == 1 && (hc == 1 || hc == 2 || hc == 4 || hc == 5)) ||
      ((hp == 2 || hp == 4) && (hc == 2 || hc == 3)) ||
      ((hp == 3 || hp == 5) && hc == 3)

private def addCluster (g : Group) (rev : List Char) : Group :=
  match rev.reverse with
  | [] => g
  | c :: tl =>
    let k := if c.toNat < 128 then asciiClass c.toNat.toUInt8 else if Unicode.alphaNum c.toNat then 1 else 0
    g.add k (String.ofList (c :: tl)).toUTF8.data.toList

private def utfTokens (g : Group) (rev : List Char) : List Char → List Bytes
  | [] => (addCluster g rev).close.reverse
  | c :: tl =>
    if attached c.toNat rev then utfTokens g (c :: rev) tl
    else utfTokens (addCluster g rev) [c] tl

private def utfWidth (x : UInt8) : Nat :=
  if x < 128 then 1
  else if 0xc2 ≤ x && x ≤ 0xdf then 2
  else if 0xe0 ≤ x && x ≤ 0xef then 3
  else if 0xf0 ≤ x && x ≤ 0xf4 then 4 else 0

private def validRun (rev : Bytes) : List Bytes :=
  let xs := rev.reverse
  if xs.all (· < 128) then asciiTokens {} xs
  else match String.fromUTF8? xs.toByteArray with
    | some s => utfTokens {} [] s.toList
    | none => asciiTokens {} xs

-- Keep malformed byte subsequences as opaque tokens. A bad byte on a line
-- must not cause SGR boundaries inside unrelated, valid UTF-8 on the line.
private def mixed : Nat → Bytes → Bytes → List Bytes → List Bytes
  | 0, xs, rev, out => out.reverse ++ validRun rev ++ asciiTokens {} xs
  | _+1, [], rev, out => out.reverse ++ validRun rev
  | k+1, x :: xs, rev, out =>
    if x < 128 then mixed k xs (x :: rev) out
    else
      let width := utfWidth x
      let lo : UInt8 := if x == 0xe0 then 0xa0 else if x == 0xf0 then 0x90 else 0x80
      let hi : UInt8 := if x == 0xed then 0x9f else if x == 0xf4 then 0x8f else 0xbf
      let cont := if width ≤ 1 || !(xs.head?.any fun c => lo ≤ c && c ≤ hi) then []
                  else (xs.take (width-1)).takeWhile fun c => 0x80 ≤ c && c ≤ 0xbf
      let seq := x :: cont
      let rest := xs.drop cont.length
      if width == seq.length then mixed k rest (seq.reverse ++ rev) out
      else mixed k rest [] (seq :: ((validRun rev).reverse ++ out))

def tokenize (bs : Bytes) : List Bytes :=
  if bs.all (· < 128) then asciiTokens {} bs
  else
    match String.fromUTF8? bs.toByteArray with
    | some s => utfTokens {} [] s.toList
    | none => mixed bs.length bs [] []

structure Line where
  indent : Bytes
  words : List Bytes
  blank : Option Bytes
  deriving Inhabited

def line (bs : Bytes) : Line :=
  let rest := bs.dropWhile asciiWhite
  if rest.isEmpty then ⟨[], [], some bs⟩
  else ⟨bs.takeWhile asciiWhite, tokenize rest, none⟩

end Diffr.Tokens
