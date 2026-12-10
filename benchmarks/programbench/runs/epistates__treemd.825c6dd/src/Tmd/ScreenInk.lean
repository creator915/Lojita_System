import Std
namespace Tmd.ScreenInk

def rgbParam (fg : Bool) (rgb : Nat) (trueColor : Bool) : String :=
  let r := rgb/65536%256
  let g := rgb/256%256
  let b := rgb%256
  let p := if fg then "38;" else "48;"
  if trueColor then p ++ "2;" ++ toString r ++ ";" ++ toString g ++ ";" ++ toString b
  else
    let cube := fun n => (n*5+127)/255
    p ++ "5;" ++ toString (16 + 36*cube r + 6*cube g + cube b)

def themeAccent (theme : String) : Nat := match theme.toLower with
  | "nord" => 0x81a1c1 | "dracula" => 0xbd93f9 | "solarized" => 0x2aa198
  | "monokai" => 0xa6e22e | "gruvbox" => 0xfabd2f | "tokyonight" => 0x7aa2f7
  | "catppuccinmocha" => 0xcba6f7 | _ => 0x72b8c7

private def sgr (code : String) := "\x1b[" ++ code ++ "m"

private def nameCh (c : Char) := c.isAlphanum || c == '_'

private def keyword (s : String) : Bool :=
  ["as","assert","async","await","break","case","catch","class","const","continue","crate",
   "def","define","deriving","do","else","end","enum","except","export","extern","false","fi",
   "fn","for","from","fun","func","function","go","if","impl","import","in","interface","lambda",
   "let","match","mod","mut","namespace","new","nil","none","null","package","pass","private",
   "public","pub","raise","return","select","static","struct","switch","then","throw","trait",
   "true","try","type","use","var","where","while","with","yield"].contains s

private def quoted (q : Char) : List Char → List Char → List Char × List Char
  | [], acc => (acc.reverse,[])
  | '\\' :: c :: rest, acc => quoted q rest (c :: '\\' :: acc)
  | c :: rest, acc =>
    if c == q then ((c::acc).reverse,rest) else quoted q rest (c::acc)

-- Input is the clipped, printable cell text; the lexer never copies escape
-- sequences from a source file. Only SGR sequences produced here reach the tty.
private def lex (ac base : String) (rgb : Bool) : Nat → List Char → String → String
  | 0, _, acc | _, [], acc => acc
  | fuel+1, c :: cs, acc => Id.run do
    let token := fun (ink txt : String) => sgr ink ++ txt ++ (if base.isEmpty then sgr "0" else sgr ("0;"++base))
    if c == '#' || (c == '/' && cs.head? == some '/') || (c == '-' && cs.head? == some '-') then
      return acc ++ token ("2;"++rgbParam true 0x82919b rgb) (String.ofList (c::cs))
    if c == '"' || c.toNat == 39 || c.toNat == 96 then
      let (t,rest) := quoted c cs [c]
      return lex ac base rgb fuel rest (acc ++ token (rgbParam true 0x98c379 rgb) (String.ofList t))
    if nameCh c then
      let xs := cs.takeWhile nameCh
      let t := String.ofList (c :: xs)
      let ink := if c.isDigit then rgbParam true 0xd19a66 rgb else if keyword t then "1;" ++ ac else ""
      return lex ac base rgb fuel (cs.drop xs.length) (acc ++ (if ink.isEmpty then t else token ink t))
    return lex ac base rgb fuel cs (acc.push c)

def codeLine (theme : String) (rgb : Bool) (s : String) : String :=
  lex (rgbParam true (themeAccent theme) rgb) "" rgb (s.length+1) s.toList ""

private def matchChars (needle : List Char) (cs : List Char) : Bool :=
  match needle, cs with
  | [], _ => true
  | n :: ns, x :: xs => n.toLower == x.toLower && matchChars ns xs
  | _, _ => false

private def mark (needle : List Char) (n : Nat) (resume : String) : Nat → List Char → String → String
  | 0, _, acc | _, [], acc => acc
  | fuel+1, c :: cs, acc =>
    if matchChars needle (c::cs) then
      mark needle n resume fuel ((c::cs).drop n)
        (acc ++ sgr "1;30;103" ++ String.ofList ((c::cs).take n) ++ sgr ("0" ++ resume))
    else mark needle n resume fuel cs (acc.push c)

def highlight (s needle base : String) : String :=
  if needle.isEmpty then s else mark needle.toList needle.length
    (if base.isEmpty then "" else ";"++base) (s.length+1) s.toList ""

abbrev Thumb := Array (Array (Nat × Nat))

def pixelLine (cells : Array (Nat × Nat)) (width : Nat) (rgb : Bool) : String := Id.run do
  let mut last : Option (Nat × Nat) := none
  let mut s := ""
  let count := min cells.size width
  for i in [:count] do
    let cl := cells[i]!
    if some cl != last then
      s := s ++ sgr (rgbParam true cl.1 rgb ++ ";" ++ rgbParam false cl.2 rgb)
      last := some cl
    s := s.push '▀'
  return s ++ sgr "0" ++ String.ofList (List.replicate (width-count) ' ')

end Tmd.ScreenInk
