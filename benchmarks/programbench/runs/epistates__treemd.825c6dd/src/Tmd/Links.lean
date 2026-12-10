import Tmd.Types
namespace Tmd.Links

open Tmd.Types

-- Inline cursors index Unicode characters. Each character keeps its original UTF-8
-- offset, including when a paragraph is assembled from noncontiguous source lines.
private structure G where
  c : Char
  pos : Nat
  deriving Inhabited

private abbrev Buf := Array G

private def ch (a : Buf) (i : Nat) : Char := (a[i]?.map G.c).getD '\x00'
private def slice (a : Buf) (i j : Nat) : String :=
  String.ofList ((a.extract i j).toList.map G.c)

private structure Row where
  a : Buf
  lf : Nat
  deriving Inhabited

private def rows (s : String) : Array Row := Id.run do
  let mut rs := #[]
  let mut a := #[]
  let mut n := 0
  let mut cr := false
  for c in s.toList do
    if c == '\r' || (c == '\n' && !cr) then
      rs := rs.push ⟨a, n⟩
      a := #[]
    else if c != '\n' then
      a := a.push ⟨if c == '\x00' then '�' else c, n⟩
    cr := c == '\r'
    n := n + c.utf8Size
  if !a.isEmpty then rs := rs.push ⟨a, n⟩
  return rs

private def joinRows (rs : Array Row) : Buf := Id.run do
  let mut out := #[]
  for r in rs do
    out := (out ++ r.a).push ⟨'\n', r.lf⟩
  return out.pop

private def hsp (c : Char) : Bool := c == ' ' || c == '\t'
private def white (c : Char) : Bool :=
  let n := c.toNat
  c == ' ' || (9 ≤ n && n ≤ 13) || n == 0x85 || n == 0xa0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 || n == 0x2029 || n == 0x202f ||
    n == 0x205f || n == 0x3000

private def punct (c : Char) : Bool :=
  let n := c.toNat
  (33 ≤ n && n ≤ 47) || (58 ≤ n && n ≤ 64) || (91 ≤ n && n ≤ 96) || (123 ≤ n && n ≤ 126)

private def skip (a : Buf) (i : Nat) (p : Char → Bool) : Nat := Id.run do
  for j in [i:a.size] do
    if !p (ch a j) then return j
  return a.size

private def count (a : Buf) (i : Nat) (c : Char) := skip a i (· == c) - i

private def hasAt (a : Buf) (i : Nat) (s : String) (foldAscii := false) : Bool := Id.run do
  let mut j := i
  for c in s.toList do
    let x := ch a j
    if (if foldAscii then x.toLower else x) != c then return false
    j := j+1
  return true

private def through (a : Buf) (i : Nat) (s : String) : Option Nat := Id.run do
  for j in [i:a.size] do
    if hasAt a j s then return some (j+s.length)
  return none

private def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else
    let k := c.toLower.toNat
    if 97 ≤ k && k ≤ 102 then k-87 else 16

private def namedPairs (keys vals : String) : List (String × String) :=
  (keys.splitOn " ").zip (vals.splitOn " ")


private def entityNames : Std.HashMap String String := Std.HashMap.ofList (
  namedPairs "nbsp iexcl cent pound curren yen brvbar sect uml copy ordf laquo not shy reg macr deg plusmn sup2 sup3 acute micro para middot cedil sup1 ordm raquo frac14 frac12 frac34 iquest Agrave Aacute Acirc Atilde Auml Aring AElig Ccedil Egrave Eacute Ecirc Euml Igrave Iacute Icirc Iuml ETH Ntilde Ograve Oacute Ocirc Otilde Ouml times Oslash Ugrave Uacute Ucirc Uuml Yacute THORN szlig agrave aacute acirc atilde auml aring aelig ccedil egrave eacute ecirc euml igrave iacute icirc iuml eth ntilde ograve oacute ocirc otilde ouml divide oslash ugrave uacute ucirc uuml yacute thorn yuml"
    "  ¡ ¢ £ ¤ ¥ ¦ § ¨ © ª « ¬ ­ ® ¯ ° ± ² ³ ´ µ ¶ · ¸ ¹ º » ¼ ½ ¾ ¿ À Á Â Ã Ä Å Æ Ç È É Ê Ë Ì Í Î Ï Ð Ñ Ò Ó Ô Õ Ö × Ø Ù Ú Û Ü Ý Þ ß à á â ã ä å æ ç è é ê ë ì í î ï ð ñ ò ó ô õ ö ÷ ø ù ú û ü ý þ ÿ" ++
  namedPairs "quot QUOT amp AMP apos lt LT gt GT COPY REG Tab NewLine exclam num dollar percnt lpar rpar ast plus comma period sol colon semi equals quest commat lsqb lbrack bsol rsqb rbrack Hat lowbar grave lcub lbrace vert verbar rcub rbrace"
    "\" \" & & ' < < > > © ® \t \n ! # $ % ( ) * + , . / : ; = ? @ [ [ \\ ] ] ^ _ ` { { | | } }" ++
  namedPairs "Alpha Beta Gamma Delta Epsilon Zeta Eta Theta Iota Kappa Lambda Mu Nu Xi Omicron Pi Rho Sigma Tau Upsilon Phi Chi Psi Omega"
    "Α Β Γ Δ Ε Ζ Η Θ Ι Κ Λ Μ Ν Ξ Ο Π Ρ Σ Τ Υ Φ Χ Ψ Ω" ++
  namedPairs "alpha beta gamma delta epsilon zeta eta theta iota kappa lambda mu nu xi omicron pi rho sigmaf sigma tau upsilon phi chi psi omega"
    "α β γ δ ε ζ η θ ι κ λ μ ν ξ ο π ρ ς σ τ υ φ χ ψ ω" ++
  namedPairs "thetasym upsih piv OElig oelig Scaron scaron Yuml fnof circ tilde ensp emsp thinsp zwnj zwj lrm rlm ndash mdash lsquo rsquo sbquo ldquo rdquo bdquo dagger Dagger bull hellip permil prime Prime lsaquo rsaquo oline frasl euro trade TRADE image weierp real alefsym"
    "ϑ ϒ ϖ Œ œ Š š Ÿ ƒ ˆ ˜       ‌ ‍ ‎ ‏ – — ‘ ’ ‚ “ ” „ † ‡ • … ‰ ′ ″ ‹ › ‾ ⁄ € ™ ™ ℑ ℘ ℜ ℵ" ++
  namedPairs "larr uarr rarr darr harr crarr lArr uArr rArr dArr hArr forall part exist empty nabla isin notin ni prod sum minus lowast radic prop infin ang and or cap cup int there4 sim cong asymp ne equiv le ge sub sup nsub sube supe oplus otimes perp sdot lceil rceil lfloor rfloor lang rang loz spades clubs hearts diams"
    "← ↑ → ↓ ↔ ↵ ⇐ ⇑ ⇒ ⇓ ⇔ ∀ ∂ ∃ ∅ ∇ ∈ ∉ ∋ ∏ ∑ − ∗ √ ∝ ∞ ∠ ∧ ∨ ∩ ∪ ∫ ∴ ∼ ≅ ≈ ≠ ≡ ≤ ≥ ⊂ ⊃ ⊄ ⊆ ⊇ ⊕ ⊗ ⊥ ⋅ ⌈ ⌉ ⌊ ⌋ ⟨ ⟩ ◊ ♠ ♣ ♥ ♦" ++
  namedPairs "Amacr amacr Abreve abreve Aogon aogon Cacute cacute Ccirc ccirc Cdot cdot Ccaron ccaron Dcaron dcaron Dstrok dstrok Emacr emacr Edot edot Eogon eogon Ecaron ecaron Gcirc gcirc Gbreve gbreve Gdot gdot Gcedil Hcirc hcirc Hstrok hstrok Itilde itilde Imacr imacr Iogon iogon Idot imath IJlig ijlig Jcirc jcirc Kcedil kcedil kgreen Lacute lacute Lcedil lcedil Lcaron lcaron Lmidot lmidot Lstrok lstrok Nacute nacute Ncedil ncedil Ncaron ncaron napos ENG eng Omacr omacr Odblac odblac Racute racute Rcedil rcedil Rcaron rcaron Sacute sacute Scirc scirc Scedil scedil Tcedil tcedil Tcaron tcaron Tstrok tstrok Utilde utilde Umacr umacr Ubreve ubreve Uring uring Udblac udblac Uogon uogon Wcirc wcirc Ycirc ycirc Zacute zacute Zdot zdot Zcaron zcaron"
    "Ā ā Ă ă Ą ą Ć ć Ĉ ĉ Ċ ċ Č č Ď ď Đ đ Ē ē Ė ė Ę ę Ě ě Ĝ ĝ Ğ ğ Ġ ġ Ģ Ĥ ĥ Ħ ħ Ĩ ĩ Ī ī Į į İ ı Ĳ ĳ Ĵ ĵ Ķ ķ ĸ Ĺ ĺ Ļ ļ Ľ ľ Ŀ ŀ Ł ł Ń ń Ņ ņ Ň ň ŉ Ŋ ŋ Ō ō Ő ő Ŕ ŕ Ŗ ŗ Ř ř Ś ś Ŝ ŝ Ş ş Ţ ţ Ť ť Ŧ ŧ Ũ ũ Ū ū Ŭ ŭ Ů ů Ű ű Ų ų Ŵ ŵ Ŷ ŷ Ź ź Ż ż Ž ž" ++
  namedPairs "NonBreakingSpace NoBreak ThickSpace ThinSpace ZeroWidthSpace HilbertSpace DifferentialD ClockwiseContourIntegral ngE NotEqualTilde fjlig check checkmark cross starf star sharp flat natural LeftArrow RightArrow hellip mldr numero ohm rx copysr"
    "  ⁠      ​ ℋ ⅆ ∲ ≧̸ ≂̸ fj ✓ ✓ ✗ ★ ☆ ♯ ♭ ♮ ← → … … № Ω ℞ ℗")


private def entity (a : Buf) (i : Nat) : Option (String × Nat) := do
  let j := i+1
  if ch a j == '#' then
    let hex := (ch a (j+1)).toLower == 'x'
    let base := if hex then 16 else 10
    let k := j + (if hex then 2 else 1)
    let lim := if hex then 6 else 7
    let mut n := 0
    for d in [:lim+1] do
      let c := ch a (k+d)
      if c == ';' && d > 0 then
        let u := if n == 0 || n > 0x10ffff || (0xd800 ≤ n && n ≤ 0xdfff) then 0xfffd else n
        return (String.singleton (Char.ofNat u), k+d+1)
      let v := hexVal c
      guard (v < base)
      n := n*base+v
    none
  else
    let mut k := j
    for _ in [:32] do
      if !(ch a k).isAlphanum then break
      k := k+1
    guard (ch a k == ';')
    let val ← entityNames[(slice a j k)]?
    return (val,k+1)

-- Markdown unescaping is applied to destinations and ordinary inline text, but
-- not to autolinks or the spelling of a reference label.
private def decodeRange (a : Buf) (lo hi : Nat) : String := Id.run do
  let mut s := ""
  let mut i := lo
  for _ in [lo:hi] do
    if i ≥ hi then break
    let c := ch a i
    if c == '\\' && i+1 < hi && punct (ch a (i+1)) then
      s := s.push (ch a (i+1))
      i := i+2
    else if c == '&' then
      match entity a i with
      | some (t,j) => s := s ++ t; i := j
      | none => s := s.push c; i := i+1
    else
      s := s.push c
      i := i+1
  return s

private abbrev Refs := Std.HashMap String String

private def foldChar (c : Char) : String :=
  let n := c.toNat
  if c == 'ß' || c == 'ẞ' then "ss"
  else if c == 'ς' then "σ"
  else if c == 'K' then "k"
  else if (0xC0 ≤ n && n ≤ 0xD6) || (0xD8 ≤ n && n ≤ 0xDE) ||
          (0x391 ≤ n && n ≤ 0x3ab) || (0x410 ≤ n && n ≤ 0x42f) then
    String.singleton (Char.ofNat (n+32))
  else String.singleton c.toLower

private def refKey (a : Buf) (lo hi : Nat) : String := Id.run do
  let mut s := ""
  let mut space := false
  for j in [lo:hi] do
    if white (ch a j) then space := true
    else
      if space && !s.isEmpty then s := s.push ' '
      s := s ++ foldChar (ch a j)
      space := false
  return s

-- i points just after '['. Return the (possibly empty) normalized label and
-- the cursor after ']'; unescaped brackets cannot occur in a reference label.
private def refLabel (a : Buf) (i : Nat) : Option (String × Nat) := Id.run do
  let mut j := i
  for _ in [:min (a.size-i) 1000] do
    let c := ch a j
    if c == ']' && j-i ≤ 999 then return some (refKey a i j, j+1)
    if c == '[' || j-i ≥ 999 then return none
    j := j + (if c == '\\' && punct (ch a (j+1)) then 2 else 1)
  return none

-- Shared destination grammar for link definitions and inline links. Bare
-- destinations balance parentheses; angle destinations permit spaces.
private def destination (a : Buf) (i : Nat) : Option (String × Nat) := Id.run do
  let angle := ch a i == '<'
  let lo := if angle then i+1 else i
  let mut j := lo
  let mut depth := 0
  for _ in [lo:a.size] do
    if j ≥ a.size then break
    let c := ch a j
    if c == '\\' && punct (ch a (j+1)) then
      j := j+2
    else if angle then
      if c == '>' then return some (decodeRange a lo j,j+1)
      if c == '<' || c == '\n' then return none
      j := j+1
    else
      if c.toNat ≤ 32 || c.toNat == 127 then break
      if c == ')' && depth == 0 then break
      if c == '(' then depth := depth+1
      else if c == ')' then depth := depth-1
      j := j+1
  if angle || depth != 0 || lo == j then return none
  return some (decodeRange a lo j,j)

private def titleEnd (a : Buf) (i : Nat) : Option Nat := Id.run do
  let c := ch a i
  if c != '"' && c != '\'' && c != '(' then return none
  let close := if c == '(' then ')' else c
  let mut j := i+1
  for _ in [j:a.size] do
    if j ≥ a.size then break
    let x := ch a j
    if x == close then return some (j+1)
    if c == '(' && x == '(' then return none
    j := j + (if x == '\\' && punct (ch a (j+1)) then 2 else 1)
  return none

private def gap (a : Buf) (i : Nat) : Nat := skip a i fun c => hsp c || c == '\n'

private def inlineTarget (a : Buf) (i : Nat) : Option (String × Nat) := do
  guard (ch a i == '(')
  let k := gap a (i+1)
  if ch a k == ')' then return ("",k+1)
  let (url,j) ← destination a k
  let t := gap a j
  if ch a t == ')' then return (url,t+1)
  guard (t > j)
  let z ← titleEnd a t
  let e := gap a z
  guard (ch a e == ')')
  return (url,e+1)

private def target (refs : Refs) (a : Buf) (op cl : Nat) : Option (String × Nat) := do
  if let some u := inlineTarget a (cl+1) then return u
  let mut e := cl+1
  if ch a e == '[' then
    if let some (k,j) := refLabel a (e+1) then
      if j != e+2 then
        return (← refs[k]?,j)
      e := j
  if cl-op > 1000 then none else
    let (k,j) ← refLabel a (op+1)
    guard (j == cl+1)
    return (← refs[k]?,e)

private def atEol (a : Buf) (i : Nat) : Option Nat := do
  let j := skip a i hsp
  if j == a.size then return j
  guard (ch a j == '\n')
  return j+1

private def definition (a : Buf) (i : Nat) : Option (String × String × Nat) := do
  guard (ch a i == '[')
  let (key,j) ← refLabel a (i+1)
  guard (!key.isEmpty && ch a j == ':')
  let (url,k) ← destination a (gap a (j+1))
  let t := gap a k
  if t > k then
    if let some z := titleEnd a t then
      if let some e := atEol a z then return (key,url,e)
  return (key,url,← atEol a k)


private def schemeChar (c : Char) : Bool := c.isAlphanum || c == '+' || c == '.' || c == '-'

private def email (a : Buf) (lo hi : Nat) : Bool := Id.run do
  let atSign := skip a lo fun c =>
    c.isAlphanum || ".!#$%&'*+/=?^_`{|}~-".contains c
  if atSign == lo || ch a atSign != '@' then return false
  let mut first := atSign+1
  for j in [first:hi+1] do
    let c := ch a j
    if j == hi || c == '.' then
      if j == first || j-first > 63 || ch a first == '-' || ch a (j-1) == '-' then return false
      first := j+1
    else if !c.isAlphanum && c != '-' then return false
  return true

private def autoEnd (a : Buf) (i : Nat) : Option Nat := do
  let lo := i+1
  guard ((ch a lo).isAlphanum || ".!#$%&'*+/=?^_`{|}~-".contains (ch a lo))
  let hi := skip a lo fun c => c != '>' && c != '<' && c.toNat > 32 && c.toNat != 127
  guard (ch a hi == '>')
  let j := skip a lo schemeChar
  if (ch a lo).isAlpha && j-lo ≥ 2 && j-lo ≤ 32 && ch a j == ':' then return hi+1
  guard (email a lo hi)
  return hi+1

private def tagTail (c : Char) := c.isAlphanum || c == '-'
private def attrFirst (c : Char) := c.isAlpha || c == '_' || c == ':'
private def attrTail (c : Char) := attrFirst c || c.isDigit || c == '.' || c == '-'

-- Scan an actual tag, not an arbitrary <...> span; quoted attributes can
-- themselves contain '>' or Markdown-looking delimiters.
private def tagEnd (a : Buf) (i : Nat) : Option Nat := do
  let closing := ch a (i+1) == '/'
  let lo := i + (if closing then 2 else 1)
  guard ((ch a lo).isAlpha)
  let mut j := skip a (lo+1) tagTail
  for _ in [j:a.size] do
    let k := gap a j
    if ch a k == '>' then return k+1
    guard (!closing)
    if hasAt a k "/>" then return k+2
    guard (k > j && attrFirst (ch a k))
    j := skip a (k+1) attrTail
    let eq := gap a j
    if ch a eq == '=' then
      let v := gap a (eq+1)
      let q := ch a v
      if q == '"' || q == '\'' then
        let z := skip a (v+1) (· != q)
        guard (z < a.size)
        j := z+1
      else
        j := skip a v fun c => !hsp c && c != '\n' && c != '\r' && c != '\x0c' && !"'\"=<>`".contains c
        guard (j > v)
  none

private def htmlEnd (a : Buf) (i : Nat) : Option Nat := do
  if hasAt a i "<!--" then
    if hasAt a (i+4) ">" then return i+5
    if hasAt a (i+4) "->" then return i+6
    through a (i+4) "-->"
  else if hasAt a i "<?" then through a (i+2) "?>"
  else if hasAt a i "<![CDATA[" then through a (i+9) "]]>"
  else if hasAt a i "<!" && (ch a (i+2)).isAlpha then through a (i+3) ">"
  else tagEnd a i

private def blockTags := ("address article aside base basefont blockquote body caption center col " ++
  "colgroup dd details dialog dir div dl dt fieldset figcaption figure footer form frame frameset " ++
  "h1 h2 h3 h4 h5 h6 head header hr html iframe legend li link main menu menuitem nav noframes " ++
  "ol optgroup option p param search section summary table tbody td tfoot th thead title tr track ul").splitOn " "

private def htmlBlock (a : Buf) (i : Nat) (fresh : Bool) : Option String := do
  guard (ch a i == '<')
  if hasAt a i "<!--" then return "-->"
  if hasAt a i "<?" then return "?>"
  if hasAt a i "<![CDATA[" then return "]]>"
  if hasAt a i "<!" && (ch a (i+2)).isAlpha then return ">"
  let closing := ch a (i+1) == '/'
  let lo := i + (if closing then 2 else 1)
  guard ((ch a lo).isAlpha)
  let j := skip a lo tagTail
  let name := (slice a lo j).toLower
  let term := j == a.size || hsp (ch a j) || ch a j == '>'
  if term && !closing && ["script","pre","style","textarea"].contains name then
    return "</" ++ name ++ ">"
  if (term || hasAt a j "/>") && blockTags.contains name then return ""
  guard fresh
  let k ← tagEnd a i
  guard (skip a k hsp == a.size)
  return ""


private inductive Container where
  | quote
  | item (width : Nat) (marker : Char)
  deriving Inhabited

private def indentation (a : Buf) (i : Nat) (need := a.size*4+4) : Nat × Nat := Id.run do
  let mut j := i
  let mut w := 0
  for _ in [i:a.size] do
    if w ≥ need || !hsp (ch a j) then break
    w := w + (if ch a j == '\t' then 4 - ((i+w)%4) else 1)
    j := j+1
  return (j,w)

private def thematic (a : Buf) (i : Nat) : Bool := Id.run do
  let c := ch a i
  if c != '-' && c != '*' && c != '_' then return false
  let mut n := 0
  for j in [i:a.size] do
    if ch a j == c then n := n+1 else if !hsp (ch a j) then return false
  return n ≥ 3

private def container (a : Buf) (i w : Nat) (fresh : Bool) : Option (Container × Nat) := do
  guard (w < 4)
  let c := ch a i
  if c == '>' then return (.quote,i + (if hsp (ch a (i+1)) then 2 else 1))
  let ordered := c.isDigit
  let j := if ordered then skip a i Char.isDigit else i
  let m := ch a j
  if ordered then
    guard (j-i ≤ 9 && (m == '.' || m == ')') && (fresh || (slice a i j).toNat? == some 1))
  else guard ((m == '-' || m == '+' || m == '*') && !thematic a i)
  guard (j+1 == a.size || hsp (ch a (j+1)))
  let (k,n) := indentation a (j+1)
  guard (fresh || k < a.size)
  let small := 0 < n && n ≤ 4 && k < a.size
  return (.item (w+j+1-i+(if small then n else 1)) m, if small then k else min (j+2) a.size)

-- Replay open container prefixes before recognizing new blocks. In particular,
-- four spaces in a list are not necessarily four spaces of code indentation.
private def follow (cs : Array Container) (a : Buf) : Nat × Nat := Id.run do
  let mut i := 0
  for h : k in [:cs.size] do
    match cs[k] with
    | .quote =>
      let (j,w) := indentation a i
      if w ≥ 4 || ch a j != '>' then return (k,i)
      i := j + (if hsp (ch a (j+1)) then 2 else 1)
    | .item n _ =>
      let (j,w) := indentation a i n
      if w < n && j < a.size then return (k,i)
      i := j
  return (cs.size,i)

private def fence (a : Buf) (i : Nat) : Option (Char × Nat) := do
  let c := ch a i
  guard (c == '`' || c == '~')
  let n := count a i c
  guard (n ≥ 3 && (c != '`' || skip a (i+n) (· != c) == a.size))
  return (c,n)

private def heading (a : Buf) (i : Nat) : Bool :=
  let n := count a i '#'
  0 < n && n ≤ 6 && (i+n == a.size || hsp (ch a (i+n)))

private def interrupts (a : Buf) (i w : Nat) : Bool :=
  w < 4 && ((container a i w false).isSome || heading a i || thematic a i ||
    (fence a i).isSome || (htmlBlock a i false).isSome)

private def trimEndH (a : Buf) (i j : Nat) : Nat := Id.run do
  let mut e := j
  for _ in [i:j] do
    if !hsp (ch a (e-1)) then break
    e := e-1
  return e

private def cells (a : Buf) : Array Buf := Id.run do
  let b := skip a 0 hsp
  let e := trimEndH a b a.size
  let mut parts := #[]
  let mut lo := b + (if ch a b == '|' then 1 else 0)
  let mut escp := false
  for j in [lo:e] do
    let c := ch a j
    if c == '|' && !escp then
      parts := parts.push (a.extract lo j)
      lo := j+1
    escp := !escp && c == '\\'
  if lo < e then parts := parts.push (a.extract lo e)
  return parts

private def alignmentCell (a : Buf) : Bool :=
  let lo := skip a 0 hsp
  let i := lo + (if ch a lo == ':' then 1 else 0)
  let j := skip a i (· == '-')
  j > i && skip a (j + (if ch a j == ':' then 1 else 0)) hsp == a.size

private inductive Mode where
  | normal
  | fenced (c : Char) (len : Nat)
  | html (untilText : String)
  | table (cols : Nat)
  deriving Inhabited

private structure Blocks where
  parts : Array Buf := #[]
  refs : Refs := {}
  para : Array Row := #[]

private def flush (s : Blocks) : Blocks := Id.run do
  if s.para.isEmpty then return s
  let a := joinRows s.para
  let mut refs := s.refs
  let mut i := 0
  for _ in [:a.size] do
    let some (k,d,j) := definition a i | break
    if !refs.contains k then refs := refs.insert k d
    i := j
  let parts := if i == a.size then s.parts else s.parts.push (if i == 0 then a else a.extract i a.size)
  return { refs, parts, para := #[] }

private def htmlCloses (a : Buf) (i : Nat) (term : String) : Bool :=
  let s := slice a i a.size
  if term.startsWith "</" then s.toLower.contains term else !term.isEmpty && s.contains term

private def blockPass (src : String) : Blocks := Id.run do
  let mut s : Blocks := {}
  let mut mode := Mode.normal
  let mut cs : Array Container := #[]
  for r in rows src do
    let a := r.a
    let (m,base) := follow cs a
    let (startCol,spaces) := indentation a base
    if m < cs.size then
      let sibling := match cs[m]?, container a startCol spaces true with
        | some (.item _ c), some (.item _ d,_) => c == d
        | _, _ => false
      if !s.para.isEmpty && startCol < a.size && !sibling && !interrupts a startCol spaces then
        s := {s with para := s.para.push ⟨a.extract startCol a.size,r.lf⟩}
        continue
      cs := cs.extract 0 m
      s := flush s
      mode := .normal
    match mode with
    | .fenced c len =>
      if spaces < 4 && count a startCol c ≥ len &&
          skip a (skip a startCol (· == c)) hsp == a.size then mode := .normal
      continue
    | .html t =>
      if htmlCloses a base t || (t.isEmpty && startCol == a.size) then mode := .normal
      continue
    | .table cols =>
      if startCol < a.size && !interrupts a startCol spaces then
        s := {s with parts := s.parts ++ (cells (a.extract base a.size)).extract 0 cols}
        continue
      mode := .normal
    | .normal => pure ()
    let mut i := startCol
    let mut w := spaces
    let mut item := false
    for _ in [:a.size] do
      let some (p,k) := container a i w s.para.isEmpty | break
      cs := cs.push p
      s := flush s
      (i,w) := indentation a k
      item := match p with | .item .. => true | _ => false
    if i == a.size then
      s := flush s
      continue
    if w < 4 then
      if let some (c,n) := fence a i then
        s := flush s
        mode := .fenced c n
        continue
      if let some t := htmlBlock a i s.para.isEmpty then
        s := flush s
        if !htmlCloses a i t then mode := .html t
        continue
      if heading a i then
        s := flush s
        s := {s with parts := s.parts.push (a.extract (skip a i (· == '#')) a.size)}
        continue
      if s.para.size == 1 && (a.any (fun g => g.c == '|') || s.para[0]!.a.any (fun g => g.c == '|')) then
        let aligns := cells (a.extract i a.size)
        if !aligns.isEmpty && aligns.all alignmentCell then
          let hdr := cells s.para[0]!.a
          if hdr.size == aligns.size then
            s := {s with parts := s.parts ++ hdr, para := #[]}
            mode := .table hdr.size
            continue
      let setext := ch a i == '=' || ch a i == '-'
      if thematic a i || (!s.para.isEmpty && setext && skip a (skip a i (· == ch a i)) hsp == a.size) then
        s := flush s
        continue
    else if s.para.isEmpty then continue
    if item && ch a i == '[' && ch a (i+2) == ']' && ((ch a (i+1)).toLower == 'x' || ch a (i+1) == ' ') &&
        (i+3 == a.size || hsp (ch a (i+3))) then i := skip a (i+3) hsp
    s := {s with para := s.para.push ⟨a.extract i a.size,r.lf⟩}
  return flush s


private structure Delim where
  c : Char
  n : Nat
  left : Bool
  right : Bool
  deriving Inhabited

private inductive Piece where
  | txt (s : String)
  | mark (d : Delim)
  deriving Inhabited

private def flankPunct (c : Char) : Bool :=
  let n := c.toNat
  punct c || (0x200b ≤ n && n ≤ 0x206f) || (0x2190 ≤ n && n ≤ 0x2bff) ||
    (0x3001 ≤ n && n ≤ 0x3030) || (0x1f300 ≤ n && n ≤ 0x1faff)

private def delimiter (a : Buf) (i n : Nat) : Delim :=
  let c := ch a i
  let p := if i == 0 then '\n' else ch a (i-1)
  let q := if i+n == a.size then '\n' else ch a (i+n)
  let l := !white q && (!flankPunct q || white p || flankPunct p)
  let r := !white p && (!flankPunct p || white q || flankPunct q)
  ⟨c,n,l && (c != '_' || !r || flankPunct p), r && (c != '_' || !l || flankPunct q)⟩

private abbrev Marks := List (Nat × Delim)

private def opener (d : Delim) : Marks → Option (Nat × Delim × Marks)
  | [] => none
  | (i,p)::ps =>
    if p.c == d.c && (if p.c == '~' then p.n == d.n && p.n ≤ 2 else
        !((p.right || d.left) && (p.n+d.n)%3 == 0 && (p.n%3 != 0 || d.n%3 != 0))) then
      some (i,p,ps)
    else opener d ps

-- Only matched emphasis delimiters disappear. Keep unmatched, escaped, and
-- intraword punctuation, even when other delimiters in the label match.
private def labelText (xs : Array Piece) : String := Id.run do
  let mut marks : Marks := []
  let mut ys := xs
  for i in [:xs.size] do
    let .mark d := xs[i]! | continue
    let mut n := d.n
    if d.right then
      for _ in [:d.n] do
        if n == 0 then break
        let some (j,p,tailMarks) := opener {d with n} marks | break
        let used := min 2 (min p.n n)
        let p := {p with n := p.n-used}
        ys := ys.set! j (.mark p)
        marks := if p.n == 0 then tailMarks else (j,p)::tailMarks
        n := n-used
    let d := {d with n}
    ys := ys.set! i (.mark d)
    if n > 0 && d.left then marks := (i,d)::marks
  let mut s := ""
  for y in ys do
    match y with
    | .txt t => s := s ++ t
    | .mark d => s := s ++ rep d.n d.c
  return s

private def codeEnd (a : Buf) (i n : Nat) : Option Nat := Id.run do
  let mut j := i+n
  for _ in [j:a.size] do
    j := skip a j (· != '`')
    if j == a.size then break
    let k := skip a j (· == '`')
    if k-j == n then return some k
    j := k
  return none

private def value (a : Buf) (i e : Nat) (text url : String) : V :=
  let t := strip text
  let md := "[" ++ t ++ "](" ++ url ++ ")"
  let kind := if url.startsWith "http://" || url.startsWith "https://" || url.startsWith "mailto:" then "external"
    else if url.startsWith "#" then "anchor" else "relative"
  let j := J.obj [("type",.str "link"),("text",.str t),("url",.str url),("link_type",.str kind)]
  .atom j t md md t a[i]!.pos (a[e-1]!.pos+1)

private structure Bracket where
  op : Nat
  image : Bool
  cut : Nat

private def special (c : Char) := hsp c || c == '\n' || "\\`&<![]*_~".contains c

private def inlinePass (refs : Refs) (a : Buf) (acc : Array V) : Array V := Id.run do
  let mut out := acc
  let mut bs : List Bracket := []
  let mut xs : Array Piece := #[]
  let mut activeFrom := 0
  let mut i := 0
  for _ in [:a.size] do
    if i ≥ a.size then break
    let c := ch a i
    let keep := !bs.isEmpty
    let img := c == '!' && ch a (i+1) == '['
    if img || c == '[' then
      let j := i + (if img then 1 else 0)
      bs := ⟨j,img,xs.size⟩ :: bs
      xs := xs.push (.txt (if img then "![" else "["))
      i := j+1
    else if c == ']' then
      let f :: rest := bs | i := i+1; continue
      bs := rest
      let u := if f.image || f.op ≥ activeFrom then target refs a f.op i else none
      match u with
      | some (url,e) =>
        let t := if !f.image || !rest.isEmpty then labelText (xs.extract (f.cut+1) xs.size) else ""
        if !f.image then
          activeFrom := e
          out := out.push (value a f.op e t url)
        xs := if rest.isEmpty then #[] else (xs.shrink f.cut).push (.txt t)
        i := e
      | none =>
        xs := if rest.isEmpty then #[] else xs.push (.txt "]")
        i := i+1
    else if c == '`' then
      let n := count a i c
      if let some e := codeEnd a i n then i := e
      else
        if keep then xs := xs.push (.txt (rep n c))
        i := i+n
    else if c == '<' then
      if let some e := autoEnd a i then
        let u := slice a (i+1) (e-1)
        out := out.push (value a i e u u)
        if keep then xs := xs.push (.txt u)
        activeFrom := e
        i := e
      else if let some e := htmlEnd a i then i := e
      else
        if keep then xs := xs.push (.txt "<")
        i := i+1
    else if c == '\\' && (punct (ch a (i+1)) || ch a (i+1) == '\n') then
      if keep && ch a (i+1) != '\n' then xs := xs.push (.txt (String.singleton (ch a (i+1))))
      i := i+2
    else if c == '&' then
      if let some (v,j) := entity a i then
        if keep then xs := xs.push (.txt v)
        i := j
      else
        if keep then xs := xs.push (.txt "&")
        i := i+1
    else if hsp c then
      let j := skip a (i+1) hsp
      if keep && ch a j != '\n' then xs := xs.push (.txt (slice a i j))
      i := j
    else if c == '*' || c == '_' || c == '~' then
      let n := count a i c
      if keep then xs := xs.push (.mark (delimiter a i n))
      i := i+n
    else
      let j := skip a (i+1) (!special ·)
      if keep then
        let lo := i + (if c == '\n' then 1 else 0)
        xs := xs.push (.txt (slice a lo j))
      i := j
  return out

def links (src : String) : List V := Id.run do
  let doc := blockPass src
  let mut acc := #[]
  for a in doc.parts do
    acc := inlinePass doc.refs a acc
  return acc.toList

end Tmd.Links

