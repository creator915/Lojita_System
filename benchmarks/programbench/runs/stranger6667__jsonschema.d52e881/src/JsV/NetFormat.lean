import JsV.RegexSyntax
import JsV.Unicode
namespace JsV.NetFormat

open JsV.RegexSyntax (dec hex letter number)

def inRange (n a b : Nat) := a ≤ n && n ≤ b

def octet (s : String) : Bool :=
  match s.toList with
  | [] => false
  | '0' :: t => t.isEmpty
  | c :: t => dec c && t.length ≤ 2 && t.all dec && number (c::t) ≤ 255

def ipv4 (s : String) : Bool :=
  let ps := s.splitOn "."
  ps.length == 4 && ps.all octet

def hextet (s : String) : Bool :=
  let cs := s.toList
  !cs.isEmpty && cs.length ≤ 4 && cs.all hex

def side (s : String) := if s.isEmpty then [] else s.splitOn ":"
def units (tailV4 : Bool) : List String → Option Nat
  | [] => some 0
  | [s] => if hextet s then some 1 else if tailV4 && ipv4 s then some 2 else none
  | s :: t => if hextet s then (units tailV4 t).map Nat.succ else none

def ipv6 (s : String) : Bool :=
  match s.splitOn "::" with
  | [whole] => units true (side whole) == some 8
  | [a,b] =>
    match units false (side a), units true (side b) with
    | some l, some r => l+r < 8
    | _, _ => false
  | _ => false

def ldh (c : Char) := letter c || dec c || c == '-'
def edgeHyphen (cs : List Char) := cs.head? == some '-' || cs.getLast? == some '-'

-- Punycode (base 36, tmin 1, tmax 26, initial bias 72).
def threshold (k bias : Nat) := min 26 (max 1 (k-bias))
def biasLoop : Nat → Nat → Nat → Nat
  | 0, d, k => k + 36*d/(d+38)
  | n+1, d, k => if d > 455 then biasLoop n (d/35) (k+36) else k + 36*d/(d+38)

def adapt (delta points : Nat) (first : Bool) :=
  let d := delta / (if first then 700 else 2)
  let e := d + d/points
  biasLoop (e.log2+1) e 0

def punyVal (c : Char) : Option Nat :=
  if letter c then some (c.toLower.toNat-97)
  else if dec c then some (c.toNat-48+26) else none

def punyInt (bias : Nat) : List Char → Nat → Nat → Nat → Option (Nat × List Char)
  | [], _, _, _ => none
  | c :: cs, k, w, v => do
    let d ← punyVal c
    let i := v + d*w
    let t := threshold k bias
    if d < t then some (i, cs) else punyInt bias cs (k+36) (w*(36-t)) i

def decodeLoop : Nat → List Char → List Char → Nat → Nat → Nat → Option (List Char)
  | _, [], out, _, _, _ => some out
  | 0, _ :: _, _, _, _, _ => none
  | k+1, cs, out, n, i, bias => do
    let (v, rest) ← punyInt bias cs 36 1 i
    let len := out.length+1
    let m := n + v/len
    if m > 0x10ffff || inRange m 0xd800 0xdfff then none else
      let j := v%len
      let out' := out.take j ++ Char.ofNat m :: out.drop j
      decodeLoop k rest out' m (j+1) (adapt (v-i) len (i == 0))

def punyDecode (cs : List Char) : Option (List Char) :=
  let rev := cs.reverse
  let suf := (rev.takeWhile (· != '-')).reverse
  match rev.dropWhile (· != '-') with
  | [] => decodeLoop cs.length cs [] 128 0 72
  | _ :: basic =>
    if basic.isEmpty || suf.isEmpty || !basic.all ldh then none else
      decodeLoop suf.length suf basic.reverse 128 0 72

def digitsNeeded (bias : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | n+1, q, k =>
    let t := threshold k bias
    if q < t then 1 else 1 + digitsNeeded bias n ((q-t)/(36-t)) (k+36)

-- Compute the actual A-label size, not the UTF-8 size of its U-label.
def lengthLoop (cs : List Nat) (basic : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, len => len
  | fuel+1, h, n, delta, bias, len =>
    if h == cs.length then len else
      let m := cs.foldl (fun v c => if n ≤ c then min v c else v) 0x110000
      let d := delta + (m-n)*(h+1)
      let (v,h',b,l) := cs.foldl (fun (z,j,b,len') c =>
        if c < m then (z+1,j,b,len') else if c == m then
          (0,j+1,adapt z (j+1) (j == basic),len' + digitsNeeded b (z.log2+2) z 36)
        else (z,j,b,len')) (d,h,bias,len)
      lengthLoop cs basic fuel h' (m+1) (v+1) b l

def wireLen (cs : List Char) : Nat :=
  let b := (cs.filter (·.toNat < 128)).length
  if b == cs.length then b else
    4 + lengthLoop (cs.map Char.toNat) b cs.length b 128 0 72 (b + (if b == 0 then 0 else 1))

def combining (c : Char) :=
  let n := c.toNat
  inRange n 0x0300 0x036f || inRange n 0x1ab0 0x1aff || inRange n 0x1dc0 0x1dff ||
  inRange n 0x20d0 0x20ff || inRange n 0xfe20 0xfe2f || n == 0x3099 || n == 0x309a ||
  inRange n 0x064b 0x065f || inRange n 0x0591 0x05bd || n == 0x094d

def kanaHan (n : Nat) :=
  inRange n 0x3041 0x3096 || inRange n 0x30a1 0x30fa ||
  inRange n 0x3400 0x4dbf || inRange n 0x4e00 0x9fff || inRange n 0x20000 0x3134a

def rtl (n : Nat) := inRange n 0x590 0x8ff || inRange n 0xfb1d 0xfdff || inRange n 0xfe70 0xfefc
def virama (n : Nat) :=
  [0x94d,0x9cd,0xa4d,0xacd,0xb4d,0xbcd,0xc4d,0xccd,0xd4d,0xdca,0xe3a,
   0xf84,0x1039,0x1714,0x1734,0x17d2,0x1a60,0x1b44,0x1baa,0xa806,0xa8c4].contains n

def uOrdinary (c : Char) : Bool :=
  let n := c.toNat
  if n < 128 then ldh c else
    ((JsV.Unicode.category c).startsWith "S" && n != 0xfffd) || n == 0x2022 ||
    (inRange n 0xc0 0x2ff && n != 0xd7 && n != 0xf7) || combining c ||
    (inRange n 0x370 0x52f && ![0x37e,0x387,0x482].contains n) ||
    inRange n 0x531 0x556 || inRange n 0x561 0x587 || inRange n 0x5d0 0x5ea ||
    inRange n 0x620 0x63f || inRange n 0x641 0x669 || inRange n 0x66e 0x6d3 ||
    inRange n 0x6d5 0x6dc || inRange n 0x6df 0x6e8 || inRange n 0x6ea 0x6fc ||
    (inRange n 0x900 0x1fff && n != 0xf0b) ||
    inRange n 0x2c00 0x2dff || kanaHan n || inRange n 0xac00 0xd7a3 ||
    inRange n 0xa000 0xa48c || inRange n 0x3105 0x312f || n == 0x3007

def contextOK (hasKana : Bool) : Option Char → List Char → Bool
  | _, [] => true
  | prev, c :: rest =>
    let n := c.toNat
    let p := (prev.map Char.toNat).getD 0
    let q := (rest.head?.map Char.toNat).getD 0
    let here := match n with
      | 0xb7 => p == 0x6c && q == 0x6c
      | 0x375 => inRange q 0x370 0x3ff || inRange q 0x1f00 0x1fff
      | 0x5f3 | 0x5f4 => inRange p 0x590 0x5ff
      | 0x30fb => hasKana
      | 0x200d => virama p
      | 0x200c => virama p || (inRange p 0x628 0x6d3 && inRange q 0x622 0x6d3)
      | _ => uOrdinary c
    here && contextOK hasKana (some c) rest

def arabicDigit (n : Nat) := inRange n 0x660 0x669
def extDigit (n : Nat) := inRange n 0x6f0 0x6f9

def uLabel (cs : List Char) : Bool :=
  let ns := cs.map Char.toNat
  let first := ns.head?.getD 0
  !cs.isEmpty && !edgeHyphen cs && !cs.head?.any combining &&
  (cs.drop 2).take 2 != ['-','-'] &&
  contextOK (ns.any kanaHan) none cs && !(ns.any arabicDigit && ns.any extDigit) &&
  (!ns.any rtl || (rtl first && !arabicDigit first && !extDigit first &&
    cs.all (fun c => rtl c.toNat || c == '-' || dec c || combining c ||
      c.toNat == 0x200d || c.toNat == 0x200c) &&
    !(ns.any arabicDigit && cs.any dec)))

def labelSize (idn : Bool) (s : String) : Option Nat :=
  let cs := s.toList
  if cs.isEmpty || cs.length > 63 || edgeHyphen cs then none else
    if !idn then (if cs.all ldh && ((cs.drop 2).take 2 != ['-','-'] || s.startsWith "xn--") then some cs.length else none) else
    if cs.all ldh then
      match cs.map Char.toLower with
      | 'x' :: 'n' :: '-' :: '-' :: payload => do
        let us ← punyDecode payload
        if us.any (·.toNat ≥ 128) && uLabel us then some cs.length else none
      | _ => if idn && (cs.drop 2).take 2 == ['-','-'] then none else some cs.length
    else if idn && uLabel cs then
      let n := wireLen cs
      if n ≤ 63 then some n else none
    else none

def domain (s : String) (idn : Bool) (finalDot : Bool := false) : Bool := Id.run do
  let s := if !idn then s else String.ofList (s.toList.filterMap fun c =>
    if [0x200b,0x00ad,0xfeff].contains c.toNat then none
    else if inRange c.toNat 0xff01 0xff5e then some (Char.ofNat (c.toNat-0xfee0))
    else some c)
  let text := if idn then ((s.replace "。" ".").replace "．" ".").replace "｡" "." else s
  let ps := text.splitOn "."
  let labels := if finalDot && ps.getLast? == some "" then ps.dropLast else ps
  let some lens := labels.mapM (labelSize idn) | return false
  return !lens.isEmpty && lens.sum + lens.length ≤ 254

def unicodeAlnum (c : Char) : Bool :=
  let cat := JsV.Unicode.category c
  cat.startsWith "L" || cat.startsWith "N" || cat == "Mc"

def atext (idn : Bool) (c : Char) := letter c || dec c ||
  "!#$%&'*+-/=?^_\x60{|}~".toList.contains c || (idn && c.toNat ≥ 0xa0 && unicodeAlnum c)

def quoted (idn : Bool) : List Char → Bool
  | ['"'] => true
  | '\\' :: c :: cs => inRange c.toNat 32 126 && quoted idn cs
  | c :: cs =>
    c != '"' && c != '\\' && (inRange c.toNat 32 126 || c.toNat == 9 || (idn && c.toNat ≥ 0xa0 && unicodeAlnum c)) && quoted idn cs
  | [] => false

def mailboxLocal (s : String) (idn : Bool) : Bool :=
  !s.isEmpty && s.utf8ByteSize ≤ 64 && match s.toList with
  | '"' :: t => t.length > 1 && quoted idn t
  | _ => (s.splitOn ".").all fun atom => !atom.isEmpty && atom.toList.all (atext idn)

def mailDomain (s : String) (idn : Bool) : Bool :=
  match s.toList with
  | '[' :: t =>
    t.getLast? == some ']' &&
    (let v := String.ofList t.dropLast
     if v.toLower.startsWith "ipv6:" then ipv6 (String.ofList (t.dropLast.drop 5)) else ipv4 v)
  | _ => s.toList.all (fun c => c.toNat < 128 || unicodeAlnum c) && domain s idn false

def email (s : String) (idn : Bool) : Bool :=
  let s := if s.endsWith ">" && s.contains " <" then
    (((s.splitOn " <").getLastD "").dropEnd 1).toString else s
  let rev := s.toList.reverse
  let dom := rev.takeWhile (· != '@')
  match rev.dropWhile (· != '@') with
  | '@' :: loc => s.utf8ByteSize ≤ 254 && mailboxLocal (String.ofList loc.reverse) true &&
    mailDomain (String.ofList dom.reverse) idn
  | _ => false

end JsV.NetFormat
