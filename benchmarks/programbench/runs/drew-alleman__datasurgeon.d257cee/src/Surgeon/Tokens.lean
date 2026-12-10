import Surgeon.Types
import Surgeon.RegexChar
namespace Surgeon.Tokens
open Surgeon.Types

private def ch (a : Chars) (i : Nat) : Char := a[i]?.getD (Char.ofNat 0)

private abbrev decimal := Surgeon.RegexChar.decimal
private abbrev word := Surgeon.RegexChar.word true

private def leftFree (a : Chars) (i : Nat) : Bool := i == 0 || !word (ch a (i-1))
private def rightFree (a : Chars) (stop : Nat) : Bool := !word (ch a stop)

private def runOf (ok : Char → Bool) (a : Chars) : Nat → Nat → Bool
  | 0, _ => true
  | k+1, i => ok (ch a i) && runOf ok a k (i+1)

private def dashed (a : Chars) (i first second last : Nat) : Nat :=
  let j := i + first
  let k := j + 1 + second
  let e := k + 1 + last
  if leftFree a i && runOf decimal a first i && ch a j == '-' &&
     runOf decimal a second (j+1) && ch a k == '-' &&
     runOf decimal a last (k+1) && rightFree a e then e-i else 0

private def phoneLen (a : Chars) (i : Nat) : Nat :=
  let c := ch a i
  if '2' ≤ c && c ≤ '9' then dashed a i 3 3 4 else 0

private def ssnLen (a : Chars) (i : Nat) : Nat := dashed a i 3 2 4

private def cardLen (a : Chars) (i : Nat) : Nat :=
  if leftFree a i then groups 4 i else 0
where
  groups : Nat → Nat → Nat
    | 0, e => if rightFree a e then e-i else 0
    | k+1, j =>
      if runOf decimal a 4 j then
        let e := j+4
        let c := ch a e
        groups k (if k != 0 && (c == '-' || c == ' ') then e+1 else e)
      else 0

private def base58 (c : Char) : Bool :=
  c.isAlphanum && c != '0' && c != 'O' && c != 'I' && c != 'l'

private def walletLen (a : Chars) (i : Nat) : Nat :=
  let c := ch a i
  if (c == '1' || c == '3') && leftFree a i then
    let n := spanLen a i base58
    if 26 ≤ n && n ≤ 35 && rightFree a (i+n) then n else 0
  else 0

private def hexChar (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

private def hashLen (a : Chars) (i : Nat) : Nat :=
  if hexChar (ch a i) && leftFree a i then
    let n := spanLen a i hexChar
    if [16, 32, 40, 56, 64, 96, 128].contains n && rightFree a (i+n) then n else 0
  else 0

-- The literal must be lower-case when foldCase is set.
private def literalAt (a : Chars) (i : Nat) (s : String) (foldCase : Bool := false) : Bool :=
  go s.toList i
where
  go : List Char → Nat → Bool
    | [], _ => true
    | c::cs, j =>
      let d := ch a j
      (if foldCase then d.toLower else d) == c && go cs (j+1)

private def blank (c : Char) : Bool :=
  c == ' ' || c == '\t' || c.toNat == 0xA0 || c.toNat == 0x1680 ||
  (0x2000 ≤ c.toNat && c.toNat ≤ 0x200A) || c.toNat == 0x202F ||
  c.toNat == 0x205F || c.toNat == 0x3000

private def white (c : Char) : Bool :=
  blank c || (10 ≤ c.toNat && c.toNat ≤ 13) || c.toNat == 0x85 ||
  c.toNat == 0x2028 || c.toNat == 0x2029

private def skipGap (a : Chars) (i : Nat) (ok : Char → Bool) : Nat := i + spanLen a i ok

private def googleLen (a : Chars) (i : Nat) : Nat :=
  let field := "\"private_key_id\":"
  if ch a i == '"' && literalAt a i field then
    let q := skipGap a (i + field.length) blank
    if ch a q == '"' && runOf word a 40 (q+1) && ch a (q+41) == '"'
    then q+42-i else 0
  else 0

private def wordBoundary (a : Chars) (i : Nat) : Bool :=
  (i != 0 && word (ch a (i-1))) != word (ch a i)

private def keyEnd (a : Chars) (v : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let e := v+n+1
    if n+1 < 20 then 0 else
      let z := skipGap a e white
      if wordBoundary a z then z
      else if wordBoundary a e then e
      else keyEnd a v n

private def awsIdLen (a : Chars) (i : Nat) : Nat :=
  if ch a i != 'a' || !leftFree a i then 0 else
  let idName := "aws_access_key_id"
  let secretName := "aws_secret_access_key"
  let isId := literalAt a i idName
  if !isId && !literalAt a i secretName then 0 else
    let e := skipGap a (i + (if isId then idName else secretName).length) white
    if ch a e != '=' then 0 else
      let v := skipGap a (e+1) white
      if isId then
        let n := min 40 (spanLen a v fun c => c.isAlphanum || c == '/' || c == '+')
        keyEnd a v n - i
      else if literalAt a v "[REDACTED]" then v + 10 - i else 0

-- Secret fields are scrubbed in place in the text, never exposed as a detector.
private def secretNameLen (a : Chars) (i : Nat) : Nat :=
  let c := (ch a i).toLower
  if (c == 'a' || c == 's') && leftFree a i then
    let names := if c == 'a' then ["aws_secret_access_key", "awssecretaccesskey"]
                 else ["secretaccesskey", "secret_access_key"]
    match names.find? (fun s => literalAt a i s true) with
    | some s => s.length
    | none => 0
  else 0

private def isQuote (c : Char) : Bool := c == '"' || c == '\''

private def secretRange (a : Chars) (i : Nat) : Option (Nat × Nat) :=
  let n := secretNameLen a i
  if n == 0 then none else
    let j := i+n
    let p := skipGap a (if isQuote (ch a j) then j+1 else j) white
    let sep := ch a p
    if sep != '=' && sep != ':' then none else
      let v := skipGap a (p+1) (if sep == ':' then white else blank)
      let q := ch a v
      let quoted := isQuote q
      let b := if quoted then v+1 else v
      let ok := if quoted then fun c => c != q && c != '\r' && c != '\n'
                else fun c => c.isAlphanum || c == '/' || c == '+' || c == '=' || c == '_' || c == '-'
      let m := spanLen a b ok
      if m == 0 then none else some (b,b+m)

/-- Replace values of labeled AWS secret-key assignments with [REDACTED].
    Keep labels, quotes and separators. This is not a classifier of unlabeled strings. -/
def maskSecret (s : String) : String :=
  if !s.contains '=' && !s.contains ':' then s else
    let a := s.toList.toArray
    scrub a a.size 0 0 []
where
  finish (a : Chars) (keep : Nat) (out : List String) : String :=
    if out.isEmpty then s else String.join ((slice a keep (a.size-keep) :: out).reverse)
  scrub (a : Chars) : Nat → Nat → Nat → List String → String
    | 0, _, keep, out => finish a keep out
    | k+1, i, keep, out =>
      if i ≥ a.size then finish a keep out else
        match secretRange a i with
        | some (b, e) => scrub a k e e ("[REDACTED]" :: slice a keep (b-keep) :: out)
        | none => scrub a k (i+1) keep out

def detectors : List Detector := [
  ⟨"p", "phone_number", scanMatches phoneLen⟩,
  ⟨"c", "credit_card", scanMatches cardLen⟩,
  ⟨"s", "social_security", scanMatches ssnLen⟩,
  ⟨"b", "bitcoin_wallet", scanMatches walletLen⟩,
  ⟨"H", "hashes", scanMatches hashLen⟩,
  ⟨"g", "google", scanMatches googleLen⟩,
  ⟨"a", "aws_keys", scanMatches awsIdLen⟩]

end Surgeon.Tokens
