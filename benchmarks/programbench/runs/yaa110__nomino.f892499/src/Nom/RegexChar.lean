import LojitaCtx.Posix.Types
import Nom.Unicode
import Nom.UcdExtra
namespace Nom.RegexChar

structure Flags where
  insensitive : Bool := false
  multiline   : Bool := false
  dotAll      : Bool := false
  swapGreed   : Bool := false
  unicode     : Bool := true
  extended    : Bool := false
  crlf        : Bool := false
  deriving Inhabited

def between (x a b : Nat) : Bool := a ≤ x && x ≤ b

def asciiDigit (c : Char) : Bool := between c.toNat 48 57
def asciiUpper (c : Char) : Bool := between c.toNat 65 90
def asciiLower (c : Char) : Bool := between c.toNat 97 122
def asciiLetter (c : Char) : Bool := asciiUpper c || asciiLower c
def asciiSpace (c : Char) : Bool := between c.toNat 9 13 || c == ' '

def decDigit (c : Char) : Bool :=
  if c.toNat < 128 then asciiDigit c else Nom.Unicode.member "nd" c

def space (c : Char) : Bool :=
  let n := c.toNat
  asciiSpace c || n == 0x85 || n == 0xA0 || n == 0x1680 ||
  between n 0x2000 0x200A || n == 0x2028 || n == 0x2029 || n == 0x202F ||
  n == 0x205F || n == 0x3000

def letter (c : Char) : Bool :=
  if c.toNat < 128 then asciiLetter c else Nom.Unicode.member "alpha" c

def word (unicode : Bool) (c : Char) : Bool :=
  if !unicode || c.toNat < 128 then asciiLetter c || asciiDigit c || c == '_'
  else Nom.Unicode.member "@word" c

def foldedTest (fold uni : Bool) (p : Char → Bool) (c : Char) : Bool :=
  p c || (fold && (if uni then Nom.Unicode.otherForms p c else p c.toLower || p c.toUpper))

def posixNames : List String :=
  ["alnum","alpha","ascii","blank","cntrl","digit","graph","lower",
   "print","punct","space","upper","word","xdigit"]

def posixTest (s : String) (c : Char) : Bool :=
  let n := c.toNat
  match s with
  | "alnum" => asciiLetter c || asciiDigit c
  | "alpha" => asciiLetter c
  | "ascii" => n < 128
  | "blank" => c == ' ' || c == '\t'
  | "cntrl" => n < 32 || n == 127
  | "digit" => asciiDigit c
  | "graph" => between n 33 126
  | "lower" => asciiLower c
  | "print" => between n 32 126
  | "punct" => between n 33 126 && !asciiLetter c && !asciiDigit c
  | "space" => asciiSpace c
  | "upper" => asciiUpper c
  | "word" => word false c
  | "xdigit" => asciiDigit c || between n 65 70 || between n 97 102
  | _ => false

def normKey (s : String) : String :=
  String.ofList ((s.toList.filter (fun c => !space c && c != '_' && c != '-')).map Char.toLower)

private def loose (s : String) : String :=
  if s.startsWith "is" && s != "isc" then (s.drop 2).toString else s

def propKey (s : String) : String :=
  let t := (normKey s).replace "!=" "="
  match (t.replace ":" "=").splitOn "=" with
  | [n, v] =>
    let k := loose n
    let v := loose v
    if k == "generalcategory" || k == "gc" then "gc=" ++ v
    else if k == "script" || k == "sc" then "sc=" ++ v
    else if k == "scriptextensions" || k == "scx" then "scx=" ++ v
    else if k == "wordbreak" then "wb=" ++ v
    else if k == "graphemeclusterbreak" then "gcb=" ++ v
    else if k == "sentencebreak" then "sb=" ++ v
    else k ++ "=" ++ v
  | _ => loose t

def propKnown (s : String) := !s.startsWith "@" && (Nom.Unicode.has s || Nom.UcdExtra.has s)

def propProblem (s : String) : String :=
  let knownProperty := ["gc","sc","scx","age","block","blk","name","na","wordbreak","wb","gcb","sb",
    "sentencebreak","graphemeclusterbreak","unknown","zzzz","katakanaorhiragana","hrkt"]
  if knownProperty.contains ((s.splitOn "=").head?.getD "") then "Unicode property value not found"
  else "Unicode property not found"

def propTest (s : String) (c : Char) :=
  if s.startsWith "age=" || s.startsWith "gcb=" || s.startsWith "wb=" || s.startsWith "sb="
  then Nom.UcdExtra.member s c else Nom.Unicode.member s c

inductive Prim where
  | span (lo hi : Char)
  | perl (kind : Char) (uni : Bool)
  | posix (key : String)
  | unicodeProp (key : String)
  deriving Inhabited

def Prim.test : Prim → Char → Bool
  | .span a b, c => between c.toNat a.toNat b.toNat
  | .perl k u, c =>
    if k == 'w' then word u c else if k == 's' then (if u then space c else asciiSpace c)
    else if u then decDigit c else asciiDigit c
  | .posix s, c => posixTest s c
  | .unicodeProp s, c => propTest s c

inductive CSet where
  | empty
  | leaf (p : Prim) (fold uni : Bool)
  | join (a b : CSet)
  | meet (a b : CSet)
  | diff (a b : CSet)
  | xorSet (a b : CSet)
  | neg (a : CSet)
  deriving Inhabited

def CSet.test : CSet → Char → Bool
  | .empty, _ => false
  | .leaf p f u, c => foldedTest f u p.test c
  | .join a b, c => a.test c || b.test c
  | .meet a b, c => a.test c && b.test c
  | .diff a b, c => a.test c && !b.test c
  | .xorSet a b, c => a.test c != b.test c
  | .neg a, c => !a.test c

def leaf (f : Flags) (p : Prim) : CSet := .leaf p f.insensitive f.unicode

inductive Check where
  | textStart | textEnd | lineStart | lineEnd
  | wb | nwb | wordStart | wordEnd | wordStartHalf | wordEndHalf
  deriving Inhabited

def Check.test (kind : Check) (f : Flags) (prev curr : Option Char) : Bool :=
  let l := (prev.map (word f.unicode)).getD false
  let r := (curr.map (word f.unicode)).getD false
  match kind with
  | .textStart => prev.isNone
  | .textEnd => curr.isNone
  | .lineStart => prev.isNone || (f.multiline &&
      (prev == some '\n' || (f.crlf && prev == some '\r' && curr != some '\n')))
  | .lineEnd => curr.isNone || (f.multiline &&
      (if f.crlf then curr == some '\r' || (curr == some '\n' && prev != some '\r')
       else curr == some '\n'))
  | .wb => l != r
  | .nwb => l == r
  | .wordStart => !l && r
  | .wordEnd => l && !r
  | .wordStartHalf => !l
  | .wordEndHalf => !r

inductive Rx where
  | eps
  | charSet (s : CSet)
  | look (check : Check) (flags : Flags)
  | cat (a b : Rx)
  | alt (a b : Rx)
  | rep (min : Nat) (max : Option Nat) (greedy : Bool) (a : Rx)
  | cap (idx : Nat) (a : Rx)
  deriving Inhabited

end Nom.RegexChar
