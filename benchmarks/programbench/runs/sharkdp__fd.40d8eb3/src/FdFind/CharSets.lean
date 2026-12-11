import LojitaCtx.CharClass
import FdFind.Unicode
namespace FdFind.CharSets

abbrev Pred := Char → Bool

def between (n a b : Nat) : Bool := a ≤ n && n ≤ b

def upper (c : Char) : Char := if c == 'ß' then 'ẞ' else FdFind.Unicode.upper c
def lower (c : Char) : Char := FdFind.Unicode.lower c

def foldChar (c : Char) : Char :=
  match c.toNat with
  | 0xB5 => 'μ' | 0x17F => 's' | 0x3C2 => 'σ' | 0x3D0 => 'β'
  | 0x3D1 => 'θ' | 0x3D5 => 'φ' | 0x3D6 => 'π' | 0x3F0 => 'κ'
  | 0x3F1 => 'ρ' | 0x3F5 => 'ε' | 0x345 => 'ι' | 0x1E9B => 'ṡ'
  | 0x1C5 => 'ǆ' | 0x1C8 => 'ǉ' | 0x1CB => 'ǌ' | 0x1F2 => 'ǳ'
  | _ => lower c

def capital (c : Char) : Bool := if c.toNat < 128 then c.isUpper else FdFind.Unicode.flag 1 c

def literal (sensitive : Bool) (c : Char) : Pred :=
  if sensitive then (· == c) else
    let k := foldChar c
    fun x => foldChar x == k

def folded (sensitive : Bool) (p : Pred) : Pred :=
  if sensitive then p else fun x =>
    let c := foldChar x
    p x || p c || p (upper c) || match c with
      | 's' => p 'ſ' | 'k' => p 'K' | 'σ' => p 'ς' | 'μ' => p 'µ'
      | 'å' => p 'Å' | 'ω' => p 'Ω' | 'θ' => p 'ϑ' || p 'ϴ'
      | 'ι' => p 'ͅ' | 'π' => p 'ϖ' | 'β' => p 'ϐ' | 'ε' => p 'ϵ'
      | 'φ' => p 'ϕ' | 'κ' => p 'ϰ' | 'ρ' => p 'ϱ'
      | _ => false

def range (sensitive : Bool) (a b : Char) : Pred :=
  folded sensitive (fun c => a ≤ c && c ≤ b)

def hexValue (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48) else
  let n := c.toLower.toNat
  if between n 97 102 then some (n - 87) else none

def asciiWord (c : Char) : Bool := c == '_' || c.isAlphanum

def posix? : String → Option Pred
  | "alpha" => some Char.isAlpha
  | "alnum" => some Char.isAlphanum
  | "blank" => some (fun c => c == ' ' || c == '\t')
  | "digit" => some Char.isDigit
  | "cntrl" => some (fun c => c.toNat < 32 || c.toNat == 127)
  | "lower" => some Char.isLower
  | "upper" => some Char.isUpper
  | "ascii" => some (fun c => c.toNat < 128)
  | "graph" => some (fun c => between c.toNat 33 126)
  | "print" => some (fun c => between c.toNat 32 126)
  | "word" => some asciiWord
  | "space" => some (fun c => c == ' ' || between c.toNat 9 13)
  | "punct" => some (fun c => between c.toNat 33 126 && !c.isAlphanum)
  | "xdigit" => some (fun c => (hexValue c).isSome)
  | _ => none

def decimal (c : Char) : Bool := if c.toNat < 128 then c.isDigit else FdFind.Unicode.category c == 8

def whitespace (c : Char) : Bool := FdFind.Unicode.flag 3 c

private def intervals (rs : List (Nat × Nat)) : Pred :=
  fun c => rs.any (fun (a,b) => between c.toNat a b)

def mark (c : Char) : Bool := between (FdFind.Unicode.category c) 5 7
def connector (c : Char) : Bool := FdFind.Unicode.category c == 11

def word (c : Char) : Bool :=
  if c.toNat < 128 then asciiWord c else
    FdFind.Unicode.flag 0 c || decimal c || mark c || connector c ||
    c.toNat == 0x200C || c.toNat == 0x200D

def perl? (unicode : Bool) (k : Char) : Option Pred := do
  let p ← match k.toLower with
    | 'w' => some (if unicode then word else asciiWord)
    | 'd' => some (if unicode then decimal else Char.isDigit)
    | 's' => if unicode then some whitespace else posix? "space"
    | _ => none
  return if k.isUpper then (fun c => !p c) else p

private def lettersIn (rs : List (Nat × Nat)) : Pred :=
  fun c => LojitaCtx.CharClass.alpha c && intervals rs c

private def han : Pred := intervals [(0x3400,0x4DBF),(0x4E00,0x9FFF),(0xF900,0xFAFF),
  (0x20000,0x2FA1F),(0x30000,0x323AF),(0x3005,0x3005),(0x3007,0x3007)]

private def propertyKey (s : String) : String := Id.run do
  let s := String.ofList (s.toList.map Char.toLower |>.filter
    (fun c => c != ' ' && c != '_' && c != '-'))
  for p in ["generalcategory=","generalcategory:","gc=","gc:","script=","script:",
            "sc=","sc:","scriptextensions=","scx=","is"] do
    if s.startsWith p then return (s.drop p.length).toString
  return s

def property? (s : String) : Option Pred :=
  (FdFind.Unicode.property? (propertyKey s)).orElse fun _ =>
  match propertyKey s with
  | "l" | "letter" | "alphabetic" | "alpha" => some LojitaCtx.CharClass.alpha
  | "lu" | "uppercaseletter" | "uppercase" | "upper" => some capital
  | "ll" | "lowercaseletter" | "lowercase" | "lower" => some (fun c => c != upper c || c == 'ı')
  | "nd" | "decimalnumber" | "digit" | "decimaldigitnumber" => some decimal
  | "n" | "number" | "numeric" => some (fun c => decimal c || intervals
      [(0xB2,0xB3),(0xB9,0xB9),(0xBC,0xBE),(0x2150,0x2182),(0x2460,0x249B)] c)
  | "m" | "mark" | "combiningmark" | "mn" | "nonspacingmark" => some mark
  | "whitespace" | "space" => some whitespace
  | "z" | "separator" => some (fun c => whitespace c && c.toNat ≥ 32 && c.toNat != 0x85)
  | "zs" | "spaceseparator" => some (fun c => LojitaCtx.CharClass.space c && c.toNat ≥ 32)
  | "word" => some word
  | "ascii" => some (fun c => c.toNat < 128)
  | "any" => some (fun _ => true)
  | "cc" | "control" => some (fun c => c.toNat < 32 || between c.toNat 127 159)
  | "pc" | "connectorpunctuation" => some connector
  | "greek" | "grek" => some (lettersIn [(0x370,0x3FF),(0x1F00,0x1FFF)])
  | "latin" | "latn" => some (lettersIn [(65,122),(0xC0,0x2AF),(0x1D00,0x1DBF),
      (0x1E00,0x1EFF),(0x2C60,0x2C7F),(0xA720,0xA7FF),(0xAB30,0xAB6F),(0xFF21,0xFF5A)])
  | "cyrillic" | "cyrl" => some (intervals [(0x400,0x52F),(0x1C80,0x1C8F),(0xA640,0xA69F)])
  | "han" | "hani" | "ideographic" => some han
  | "hiragana" | "hira" => some (intervals [(0x3041,0x3096),(0x309D,0x309F)])
  | "katakana" | "kana" => some (intervals [(0x30A1,0x30FA),(0x30FD,0x30FF),(0x31F0,0x31FF),(0xFF66,0xFF9D)])
  | "hangul" | "hang" => some (intervals [(0x1100,0x11FF),(0x3131,0x318E),(0xAC00,0xD7A3)])
  | "arabic" | "arab" => some (intervals [(0x620,0x6FF),(0x750,0x77F),(0x8A0,0x8FF)])
  | "hebrew" | "hebr" => some (intervals [(0x591,0x5F4),(0xFB1D,0xFB4F)])
  | "devanagari" | "deva" => some (intervals [(0x900,0x97F),(0xA8E0,0xA8FF)])
  | "thai" => some (intervals [(0xE01,0xE5B)])
  | "armenian" | "armn" => some (intervals [(0x531,0x58A)])
  | "emoji" | "extendedpictographic" => some (intervals [(0x1F300,0x1FAFF),(0x2600,0x27BF)])
  | _ => none

end FdFind.CharSets
