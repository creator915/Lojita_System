import Std.Data.HashMap.Basic
import Sd.UcdData
namespace Sd.Unicode

private def chunk (c : Char) : Nat :=
  let n := c.toNat
  if n >= 97 then n-97+26 else if n >= 65 && n <= 90 then n-65
  else if n >= 48 && n <= 57 then n-48+52 else if c == '-' then 62 else 63

private def decode (s : String) (delta : Bool) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  let mut value := 0
  let mut power := 1
  let mut previous := 0
  for c in s.toList do
    let d := chunk c
    value := value + (d % 32) * power
    if d >= 32 then power := power*32
    else
      previous := if delta then previous+value else value
      out := out.push previous
      value := 0
      power := 1
  return out

private def propertyMap : Std.HashMap String (Array Nat) := Id.run do
  let mut m : Std.HashMap String (Array Nat) := {}
  for row in Sd.UcdData.propertyRows.splitOn "\n" do
    match row.splitOn ":" with
    | [names,data] =>
      let points := decode data true
      for name in names.splitOn "|" do
        m := m.insert name points
    | _ => pure ()
  return m

private def foldMap : Std.HashMap Nat (List Char) := Id.run do
  let mut m : Std.HashMap Nat (List Char) := {}
  for row in Sd.UcdData.foldRows.splitOn "." do
    let vs := decode row false
    let cs := vs.toList.map Char.ofNat
    for v in vs do m := m.insert v cs
  return m

def variants (c : Char) : List Char := (foldMap.get? c.toNat).getD [c]

def fold (c : Char) : Char :=
  if c.toNat < 128 then
    if 'a' <= c && c <= 'z' then Char.ofNat (c.toNat-32) else c
  else ((foldMap.get? c.toNat).bind List.head?).getD c

private def upperBound (a : Array Nat) (n : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | k+1, lo, hi =>
    if hi <= lo then lo else
      let mid := (lo+hi)/2
      if a[mid]! <= n then upperBound a n k (mid+1) hi else upperBound a n k lo mid

private def member (a : Array Nat) (n : Nat) : Bool :=
  (upperBound a n (a.size+1) 0 a.size) % 2 == 1

private def noIs (s : String) : String :=
  if s.startsWith "is" && s != "isc" then (s.drop 2).toString else s

private def norm (s : String) : String :=
  let k := String.ofList (s.toList.filterMap fun c =>
    if c == '_' || c == '-' || c.isWhitespace then none else some c.toLower)
  match ((k.replace "!=" "=").replace ":" "=").splitOn "=" with
  | [p,v] =>
    (match noIs p with
      | "generalcategory" => "gc"
      | "script" => "sc"
      | "scriptextensions" => "scx"
      | "graphemeclusterbreak" => "gcb"
      | "wordbreak" => "wb"
      | "sentencebreak" => "sb"
      | x => x) ++ "=" ++ noIs v
  | _ => noIs k

def known (rawName : String) : Bool :=
  let k := norm rawName
  k != "l&" && k != "@word" && propertyMap.contains k

private def keyedNames := "|age|bidiclass|bc|bidimirroringglyph|bmg|bidipairedbracket|bpb|bidipairedbrackettype|bpt|block|blk|canonicalcombiningclass|ccc|casefolding|cf|compositionexclusion|ce|decompositionmapping|dm|decompositiontype|dt|eastasianwidth|ea|fcnfkcclosure|fcnfkc|fullcompositionexclusion|compex|generalcategory|gc|graphemeclusterbreak|gcb|hangulsyllabletype|hst|indicconjunctbreak|incb|indicpositionalcategory|inpc|indicsyllabiccategory|insc|isocomment|isc|jamoshortname|jsn|joininggroup|jg|joiningtype|jt|linebreak|lb|lowercasemapping|lc|name|na|namealias|nfcquickcheck|nfcqc|nfdquickcheck|nfdqc|nfkccasefold|nfkccf|nfkcquickcheck|nfkcqc|nfkdquickcheck|nfkdqc|numerictype|nt|numericvalue|nv|script|sc|scriptextensions|scx|sentencebreak|sb|simplecasefolding|scf|simplelowercasemapping|slc|simpletitlecasemapping|stc|simpleuppercasemapping|suc|titlecasemapping|tc|unicode1name|na1|uppercasemapping|uc|verticalorientation|vo|wordbreak|wb|asciihexdigit|ahex|alphabetic|alpha|bidicontrol|bidic|bidimirrored|bidim|caseignorable|ci|cased|changeswhencasefolded|cwcf|changeswhencasemapped|cwcm|changeswhenlowercased|cwl|changeswhennfkccasefolded|cwkcf|changeswhentitlecased|cwt|changeswhenuppercased|cwu|dash|defaultignorablecodepoint|di|deprecated|dep|diacritic|dia|emoji|emojicomponent|ecomp|emojimodifier|emod|emojimodifierbase|ebase|emojipresentation|epres|extendedpictographic|extpict|extender|ext|graphemebase|grbase|graphemeextend|grext|hexdigit|hex|idsbinaryoperator|idsb|idstrinaryoperator|idst|idcontinue|idc|idstart|ids|ideographic|ideo|joincontrol|joinc|logicalorderexception|loe|lowercase|lower|math|noncharactercodepoint|nchar|patternsyntax|patsyn|patternwhitespace|patws|quotationmark|qmark|radical|regionalindicator|ri|sentenceterminal|sterm|softdotted|sd|terminalpunctuation|term|unifiedideograph|uideo|uppercase|upper|variationselector|vs|whitespace|space|wspace|xidcontinue|xidc|xidstart|xids|idsunaryoperator|idsu|idcompatmathcontinue|idcompatmathstart|prependedconcatenationmark|pcm|hyphen|otheralphabetic|oalpha|otherdefaultignorablecodepoint|odi|othergraphemeextend|ogrext|otheridcontinue|oidc|otheridstart|oids|otherlowercase|olower|othermath|omath|otheruppercase|oupper|graphemelink|grlink|modifiercombiningmark|mcm|"
private def absentValues := "|hrkt|katakanaorhiragana|surrogate|cs|unknown|zzzz|"

def badProperty (name : String) : String :=
  let k := norm name
  let unknownValue := match k.splitOn "=" with
    | [p,_] => !p.isEmpty && keyedNames.contains ("|" ++ p ++ "|")
    | [_] => !k.isEmpty && absentValues.contains ("|" ++ k ++ "|")
    | _ => false
  if unknownValue then "Unicode property value not found" else "Unicode property not found"

private def digits : Array Nat := (propertyMap.get? "nd").getD #[]
private def spaces : Array Nat := (propertyMap.get? "space").getD #[]
private def words : Array Nat := (propertyMap.get? "@word").getD #[]

private def asciiProperty (name : String) (n : Nat) : Bool :=
  let alpha := (n >= 65 && n <= 90) || (n >= 97 && n <= 122)
  let digit := n >= 48 && n <= 57
  match name with
  | "alnum" => alpha || digit
  | "alpha" => alpha
  | "ascii" => n < 128
  | "blank" => n == 9 || n == 32
  | "cntrl" => n < 32 || n == 127
  | "digit" => digit
  | "graph" => n >= 33 && n <= 126
  | "lower" => n >= 97 && n <= 122
  | "print" => n >= 32 && n <= 126
  | "punct" => n >= 33 && n <= 126 && !alpha && !digit
  | "space" => (n >= 9 && n <= 13) || n == 32
  | "upper" => n >= 65 && n <= 90
  | "word" => alpha || digit || n == 95
  | "xdigit" => digit || (n >= 65 && n <= 70) || (n >= 97 && n <= 102)
  | _ => false

def prop (name : String) (unicode : Bool) (c : Char) : Bool :=
  let n := c.toNat
  match name with
  | "w" => if n < 128 then asciiProperty "word" n else unicode && member words n
  | "d" => if n < 128 then ('0' <= c && c <= '9') else unicode && member digits n
  | "s" => if n < 128 then asciiProperty "space" n else unicode && member spaces n
  | p =>
    if p.startsWith "posix:" then asciiProperty (p.drop 6).toString n
    else if p.startsWith "p:" then
      match propertyMap.get? (norm (p.drop 2).toString) with
      | some tab => member tab n
      | none => false
    else false

-- A named set on a compiled instruction resolves its aliases and run table
-- once rather than doing string processing for each character in the file.
def predicate (name : String) (unicode : Bool) : Char → Bool :=
  if name.startsWith "p:" then
    match propertyMap.get? (norm (name.drop 2).toString) with
    | some a => fun c => member a c.toNat
    | none => fun _ => false
  else if name.startsWith "posix:" then
    let p := (name.drop 6).toString
    fun c => asciiProperty p c.toNat
  else prop name unicode

@[inline] private def byte (a : ByteArray) (i : Nat) : Nat :=
  if h : i < a.size then a[i].toNat else 256

@[inline] private def cont (b : Nat) : Bool := b >= 128 && b < 192

def runeAt (input : ByteArray) (i : Nat) : Option (Char × Nat) :=
  let x := byte input i
  if x < 128 then some (Char.ofNat x, 1)
  else if x < 194 || x > 244 then none
  else
    let y := byte input (i+1)
    if !cont y then none
    else if x < 224 then some (Char.ofNat ((x-192)*64+y-128), 2)
    else
      let z := byte input (i+2)
      if !cont z then none
      else if x < 240 then
        if (x == 224 && y < 160) || (x == 237 && y >= 160) then none
        else some (Char.ofNat (((x-224)*64+(y-128))*64+(z-128)), 3)
      else
        let w := byte input (i+3)
        if !cont w || (x == 240 && y < 144) || (x == 244 && y >= 144) then none
        else some (Char.ofNat ((((x-240)*64+(y-128))*64+(z-128))*64+(w-128)), 4)

def runeBefore (input : ByteArray) (i : Nat) : Option Char := Id.run do
  if i == 0 then return none
  let b := byte input (i-1)
  if b < 128 then return some (Char.ofNat b)
  if !cont b then return none
  for k in [2:5] do
    if i >= k then
      if let some (c,len) := runeAt input (i-k) then
        if len == k then return some c
  return none

end Sd.Unicode
