import Surgeon.RegexTables
namespace Surgeon.RegexChar

abbrev Pred := Char → Bool
abbrev Guard := Option Char → Option Char → Bool

structure Flags where
  icase : Bool := false
  multi : Bool := false
  dotNL : Bool := false
  swapGreed : Bool := false
  verbose : Bool := false
  crlf : Bool := false
  unicode : Bool := true
  deriving Inhabited

def asciiDigit (c : Char) := '0' <= c && c <= '9'
def asciiUpper (c : Char) := 'A' <= c && c <= 'Z'
def asciiLower (c : Char) := 'a' <= c && c <= 'z'
def asciiAlpha (c : Char) := asciiUpper c || asciiLower c
def asciiWord (c : Char) := asciiAlpha c || asciiDigit c || c == '_'
def asciiSpace (c : Char) := (9 <= c.toNat && c.toNat <= 13) || c == ' '
def asciiHex (c : Char) := asciiDigit c || ('a' <= c.toLower && c.toLower <= 'f')

def gc (c : Char) := (Surgeon.RegexTables.properties c) % 32

def bit (c : Char) (mask : Nat) := (Surgeon.RegexTables.properties c) / mask % 2 == 1

def unicodeSpace (c : Char) := if c.toNat < 128 then asciiSpace c else bit c 64

def decimal (c : Char) := if c.toNat < 128 then c.isDigit else gc c == 9

def word (unicode : Bool) (c : Char) : Bool :=
  if !unicode || c.toNat < 128 then asciiWord c else
    let v := Surgeon.RegexTables.properties c
    let g := v % 32
    v / 32 % 2 == 1 || (6 <= g && g <= 9) || g == 12 || c.toNat == 0x200C || c.toNat == 0x200D

def perl (unicode : Bool) (key : Char) : Option Pred := do
  let p : Pred ← match key.toLower with
    | 'w' => some (word unicode)
    | 'd' => some (if unicode then decimal else asciiDigit)
    | 's' => some (if unicode then unicodeSpace else asciiSpace)
    | _ => none
  return if asciiUpper key then (fun c => !(p c)) else p

def posix : String → Option Pred
  | "alpha" => some asciiAlpha
  | "alnum" => some (fun c => asciiDigit c || asciiAlpha c)
  | "ascii" => some (fun c => c.toNat < 128)
  | "blank" => some (fun c => c == ' ' || c == '\t')
  | "cntrl" => some (fun c => c.toNat < 32 || c.toNat == 127)
  | "digit" => some asciiDigit
  | "graph" => some (fun c => 33 <= c.toNat && c.toNat <= 126)
  | "lower" => some asciiLower
  | "print" => some (fun c => 32 <= c.toNat && c.toNat <= 126)
  | "punct" => some (fun c => 33 <= c.toNat && c.toNat <= 126 && !asciiAlpha c && !asciiDigit c)
  | "space" => some asciiSpace
  | "upper" => some asciiUpper
  | "word" => some asciiWord
  | "xdigit" => some asciiHex
  | _ => none

private def nameId (name : String) : List (String × String) → Nat → Option Nat
  | [], _ => none
  | (a, b) :: xs, i => if name == a || name == b then some i else nameId name xs (i+1)

private def category : String → Option Pred
  | "digit" => some (fun c => gc c == 9)
  | "cntrl" => some (fun c => gc c == 26)
  | "l" | "letter" => some (fun c => 1 <= gc c && gc c <= 5)
  | "lc" | "casedletter" => some (fun c => 1 <= gc c && gc c <= 3)
  | "m" | "mark" | "combiningmark" => some (fun c => 6 <= gc c && gc c <= 8)
  | "n" | "number" => some (fun c => 9 <= gc c && gc c <= 11)
  | "p" | "punctuation" | "punct" => some (fun c => 12 <= gc c && gc c <= 18)
  | "s" | "symbol" => some (fun c => 19 <= gc c && gc c <= 22)
  | "z" | "separator" => some (fun c => 23 <= gc c && gc c <= 25)
  | "c" | "other" => some (fun c => gc c == 0 || gc c >= 26)
  | n => (nameId n
      [("cn", "unassigned"),
       ("lu", "uppercaseletter"),
       ("ll", "lowercaseletter"),
       ("lt", "titlecaseletter"),
       ("lm", "modifierletter"),
       ("lo", "otherletter"),
       ("mn", "nonspacingmark"),
       ("mc", "spacingmark"),
       ("me", "enclosingmark"),
       ("nd", "decimalnumber"),
       ("nl", "letternumber"),
       ("no", "othernumber"),
       ("pc", "connectorpunctuation"),
       ("pd", "dashpunctuation"),
       ("ps", "openpunctuation"),
       ("pe", "closepunctuation"),
       ("pi", "initialpunctuation"),
       ("pf", "finalpunctuation"),
       ("po", "otherpunctuation"),
       ("sm", "mathsymbol"),
       ("sc", "currencysymbol"),
       ("sk", "modifiersymbol"),
       ("so", "othersymbol"),
       ("zs", "spaceseparator"),
       ("zl", "lineseparator"),
       ("zp", "paragraphseparator"),
       ("cc", "control"),
       ("cf", "format"),
       ("co", "privateuse"),
       ("cs", "surrogate")] 0).map (fun i c => gc c == i)

private def scriptId (name : String) := nameId name
  [("common", "zyyy"),
   ("latin", "latn"),
   ("greek", "grek"),
   ("cyrillic", "cyrl"),
   ("hebrew", "hebr"),
   ("arabic", "arab"),
   ("han", "hani"),
   ("hiragana", "hira"),
   ("katakana", "kana"),
   ("hangul", "hang"),
   ("devanagari", "deva"),
   ("inherited", "zinh"),
   ("thai", "thai"),
   ("armenian", "armn"),
   ("georgian", "geor"),
   ("bengali", "beng"),
   ("tamil", "taml"),
   ("telugu", "telu"),
   ("malayalam", "mlym"),
   ("kannada", "knda"),
   ("gujarati", "gujr"),
   ("gurmukhi", "guru"),
   ("oriya", "orya"),
   ("sinhala", "sinh"),
   ("lao", "laoo"),
   ("myanmar", "mymr"),
   ("tibetan", "tibt"),
   ("ethiopic", "ethi"),
   ("cherokee", "cher"),
   ("bopomofo", "bopo"),
   ("braille", "brai"),
   ("runic", "runr"),
   ("syriac", "syrc"),
   ("mongolian", "mong")] 1

private def scriptPred (name : String) : Option Pred :=
  (scriptId name).map (fun i c => Surgeon.RegexTables.script c == i)

private def binaryProp : String → Option Pred
  | "alphabetic" | "alpha" => some (fun c => bit c 32)
  | "whitespace" | "space" | "wspace" => some unicodeSpace
  | "lowercase" | "lower" => some (fun c => bit c 128)
  | "uppercase" | "upper" => some (fun c => bit c 256)
  | "emoji" => some (fun c => bit c 512)
  | "joincontrol" | "joinc" => some (fun c => c.toNat == 0x200C || c.toNat == 0x200D)
  | "ascii" => some (fun c => c.toNat < 128)
  | "asciihexdigit" | "ahex" => some asciiHex
  | "assigned" => some (fun c => gc c != 0)
  | "any" => some (fun _ => true)
  | _ => none

def property (raw : String) : Option Pred :=
  let s := String.ofList ((raw.toList.filter fun c => c != '_' && c != '-' && !asciiSpace c).map
    fun c => if c == ':' then '=' else c.toLower)
  match s.splitOn "=" with
  | [n] => category n <|> binaryProp n <|> scriptPred n
  | ["gc", n] | ["generalcategory", n] => category n
  | ["sc", n] | ["script", n] => scriptPred n
  | _ => none

-- Close each class atom under simple case folding *before* class negation
-- or subtraction. The scalar-count fuel is an upper bound; each orbit in
-- the table actually has at most four members.
def folded (f : Flags) (p : Pred) : Pred :=
  if !f.icase then p
  else if !f.unicode then fun c => p c || p c.toLower || p c.toUpper
  else fun c =>
    let rec visit : Nat → Char → Bool
      | 0, _ => false
      | n+1, d =>
        let e := Surgeon.RegexTables.caseNext d
        if e == c then false else p e || visit n e
    p c || visit 0x110000 c

def dot (f : Flags) : Pred :=
  if f.dotNL then fun _ => true else
    fun c => c != '\n' && (!f.crlf || c != '\r')

def lineStart (f : Flags) : Guard := fun a b =>
  a.isNone || (f.multi && (a == some '\n' || (f.crlf && a == some '\r' && b != some '\n')))

def lineEnd (f : Flags) : Guard := fun a b =>
  b.isNone || (f.multi && (if f.crlf then b == some '\r' || (b == some '\n' && a != some '\r')
    else b == some '\n'))

inductive Edge | boundary | nonBoundary | startWord | endWord | startHalf | endHalf

def wordTest (k : Edge) (f : Flags) : Guard := fun a b =>
  let l := a.any (word f.unicode)
  let r := b.any (word f.unicode)
  match k with
  | .boundary => l != r
  | .nonBoundary => l == r
  | .startWord => !l && r
  | .endWord => l && !r
  | .startHalf => !l
  | .endHalf => !r

end Surgeon.RegexChar
