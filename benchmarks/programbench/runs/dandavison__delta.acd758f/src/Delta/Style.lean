import Delta.Types
namespace Delta.Style
open Delta.Types

def catalog := "Blue cadetblue#5f9ea0 steelblue#4682b4 lightsteelblue#b0c4de lightblue#add8e6 powderblue#b0e0e6 lightskyblue#87cefa skyblue#87ceeb cornflowerblue#6495ed deepskyblue#00bfff dodgerblue#1e90ff royalblue#4169e1 blue#0000ff mediumblue#0000cd darkblue#00008b navy#000080 midnightblue#191970 Brown cornsilk#fff8dc blanchedalmond#ffebcd bisque#ffe4c4 navajowhite#ffdead wheat#f5deb3 burlywood#deb887 tan#d2b48c rosybrown#bc8f8f sandybrown#f4a460 goldenrod#daa520 darkgoldenrod#b8860b peru#cd853f chocolate#d2691e olive#808000 saddlebrown#8b4513 sienna#a0522d brown#a52a2a maroon#800000 Cyan aqua#00ffff cyan#00ffff lightcyan#e0ffff paleturquoise#afeeee aquamarine#7fffd4 turquoise#40e0d0 mediumturquoise#48d1cc darkturquoise#00ced1 Green greenyellow#adff2f chartreuse#7fff00 lawngreen#7cfc00 lime#00ff00 limegreen#32cd32 palegreen#98fb98 lightgreen#90ee90 mediumspringgreen#00fa9a springgreen#00ff7f mediumseagreen#3cb371 seagreen#2e8b57 forestgreen#228b22 green#008000 darkgreen#006400 yellowgreen#9acd32 olivedrab#6b8e23 darkolivegreen#556b2f mediumaquamarine#66cdaa darkseagreen#8fbc8f lightseagreen#20b2aa darkcyan#008b8b teal#008080 Grey gainsboro#dcdcdc lightgray#d3d3d3 silver#c0c0c0 darkgray#a9a9a9 dimgray#696969 gray#808080 lightslategray#778899 slategray#708090 darkslategray#2f4f4f black#000000 Orange orange#ffa500 darkorange#ff8c00 coral#ff7f50 tomato#ff6347 orangered#ff4500 Pink pink#ffc0cb lightpink#ffb6c1 hotpink#ff69b4 deeppink#ff1493 palevioletred#db7093 mediumvioletred#c71585 Purple lavender#e6e6fa thistle#d8bfd8 plum#dda0dd orchid#da70d6 violet#ee82ee fuchsia#ff00ff magenta#ff00ff mediumorchid#ba55d3 darkorchid#9932cc darkviolet#9400d3 blueviolet#8a2be2 darkmagenta#8b008b purple#800080 mediumpurple#9370db mediumslateblue#7b68ee slateblue#6a5acd darkslateblue#483d8b rebeccapurple#663399 indigo#4b0082 Red lightsalmon#ffa07a salmon#fa8072 darksalmon#e9967a lightcoral#f08080 indianred#cd5c5c crimson#dc143c red#ff0000 firebrick#b22222 darkred#8b0000 White white#ffffff snow#fffafa honeydew#f0fff0 mintcream#f5fffa azure#f0ffff aliceblue#f0f8ff ghostwhite#f8f8ff whitesmoke#f5f5f5 seashell#fff5ee beige#f5f5dc oldlace#fdf5e6 floralwhite#fffaf0 ivory#fffff0 antiquewhite#faebd7 linen#faf0e6 lavenderblush#fff0f5 mistyrose#ffe4e1 Yellow gold#ffd700 yellow#ffff00 lightyellow#ffffe0 lemonchiffon#fffacd lightgoldenrodyellow#fafad2 papayawhip#ffefd5 moccasin#ffe4b5 peachpuff#ffdab9 palegoldenrod#eee8aa khaki#f0e68c darkkhaki#bdb76b"
def xtermSwatches := "x73 x67 x152 x152 x152 x117 x117 x69 x39 x33 x62 44 x20 x18 x18 x17 x230 x230 x224 x223 x223 x180 x180 x138 x215 x178 x136 x173 x166 x100 x94 x131 x131 x88 x51 46 x195 x159 x122 x80 x80 x44 x155 x118 x118 x46 x77 x120 x120 x48 x48 x71 x65 x28 42 x22 x113 x65 x59 x79 x108 x37 x30 x30 x253 x252 x250 x248 x242 x244 x102 x66 x238 40 x214 x208 x209 x203 x202 x218 x217 x205 x198 x168 x162 x254 x182 x182 x170 x213 x201 45 x134 x98 x92 x98 x90 45 x98 x99 x62 x60 x60 x54 x216 x209 x174 x210 x167 x161 41 x124 x88 47 x231 x231 x231 x231 x231 x231 x255 x231 x230 x230 x231 x231 x255 x255 x255 x224 x220 43 x230 x230 x230 x230 x223 x223 x223 x222 x143"

def cssTable : Options :=
  (((words catalog).filter (·.contains '#')).zip (words xtermSwatches)).filterMap fun (s,k) =>
    match s.splitOn "#" with
    | [name,_] => some (name,k)
    | _ => none

def classic := ["black","red","green","yellow","blue","purple","cyan","white"]
def colorNames := classic ++ classic.map ("bright-" ++ ·)
def attributes : Options := [("1","bold"),("2","dim"),("3","italic"),("4","ul"),("5","blink"),("7","reverse"),("8","hidden"),("9","strike")]

structure Paint where
  attrs : List String := []
  fg : String := ""
  bg : String := ""
  deriving Inhabited, BEq

def Paint.lit (p : Paint) := !p.attrs.isEmpty || p.bg != "" || p.fg != ""
def Paint.back (p : Paint) : Paint := {bg := p.bg}
def Paint.sgr (p : Paint) :=
  let xs := p.attrs ++ [p.bg,p.fg].filter (· != "")
  if xs == [] then "" else esc ++ String.intercalate ";" xs ++ "m"

def Paint.wrap (p : Paint) (s : String) :=
  if p.lit then p.sgr ++ s ++ reset else s

def move (a b : Paint) : String :=
  if a == b then ""
  else if (a.fg != "" && b.fg == "") || (a.bg != "" && b.bg == "") || a.attrs.any (!b.attrs.contains ·) then
    reset ++ b.sgr
  else Paint.sgr {attrs := b.attrs.filter (!a.attrs.contains ·), fg := if a.fg == b.fg then "" else b.fg, bg := if a.bg == b.bg then "" else b.bg}

def printRuns (rs : List (Paint × String)) : String := Id.run do
  let mut s := ""
  let mut prev : Paint := {}
  for (p,x) in rs do
    s := s ++ move prev p ++ x
    prev := p
  return if prev.lit then s ++ reset else s

def toHex2 (n : Nat) :=
  let keys := "0123456789abcdef".toList
  String.ofList [keys[n/16%16]!,keys[n%16]!]

def colorLabel (s : String) : String :=
  if s == "" then "normal"
  else match s.splitOn ";" with
  | [_, "2", r,g,b] => "\"#" ++ String.join ([r,g,b].map fun t => toHex2 (t.toNat?.getD 0)) ++ "\""
  | [_, "5", n] => colorNames[(n.toNat?.getD 16)]?.getD n
  | _ => classic[((s.toNat?.getD 0)%10)]?.getD "normal"

def describe (p : Paint) (syn := false) (omitted := false) :=
  let attrs := (["5","1","2","3","7","9","4"].filter p.attrs.contains).map (fun a => (lookup attributes a).getD "")
  let cols := [if syn then "syntax" else colorLabel p.fg] ++ if p.bg == "" then [] else [colorLabel p.bg]
  String.intercalate " " ((if omitted then ["omit"] else []) ++ attrs ++ cols)

def nearest (r g b : Nat) : Nat := Id.run do
  let idx := fun (n : Nat) => if n < 48 then 0 else if n < 115 then 1 else (n-35)/40
  let val := fun i : Nat => if i == 0 then 0 else i*40+55
  let diff := fun a b : Nat => ((a-b)+(b-a))^2
  let lum := (r*3+g*6+b+5)/10
  let j := min 23 ((lum-3)/10)
  let x := 8+j*10
  let cube := 16 + 36*idx r + 6*idx g + idx b
  let dist := fun u v w => 3*diff r u + 6*diff g v + 2*diff b w
  if dist x x x < dist (val (idx r)) (val (idx g)) (val (idx b)) then return 232+j
  return cube

def hexNat (s : String) : Option Nat := do
  let mut n := 0
  if s.isEmpty then return ← none
  for c in s.toList do
    if c.isDigit then n := n*16 + (c.toNat-48)
    else if c >= 'a' && c <= 'f' then n := n*16 + (c.toNat-87)
    else return ← none
  return n

def color (rgb bg : Bool) (s : String) : Option String := do
  if ["normal","none","syntax","auto",""].contains s then return ""
  let name := (s.replace "magenta" "purple").replace "bright-" "bright"
  let i := colorNames.findIdx (fun x => x.replace "-" "" == name)
  let start := if bg then 40 else 30
  let code := toString (start+8) ++ ";"
  if let some n := (if i < 16 then some i else s.toNat?) then
    if n >= 256 then return ← none
    return if n < 8 then toString (start+n) else code ++ "5;" ++ toString n
  let x := s.replace "grey" "gray"
  if !rgb && !s.startsWith "#" then
    if let some col := lookup cssTable x then
      if col.startsWith "x" then return code ++ "5;" ++ drop col 1
  let hex ← if s.startsWith "#" then some (drop s 1) else
    ((words catalog).find? (·.startsWith (x ++ "#"))).map fun y => drop y (x.length+1)
  let n ← hexNat hex
  let r := n/65536%256
  let g := n/256%256
  let b := n%256
  return if rgb then code ++ "2;" ++ String.intercalate ";" ([r,g,b].map toString)
    else code ++ "5;" ++ toString (nearest r g b)

def splitStyle (s : String) := words (((s.toLower.replace "\"" "").replace "'" "").replace "\t" " ")
def attrCodes (ws : List String) := (attributes.filter (fun a => ws.contains a.2)).map Prod.fst
def keywords := ["omit","raw","box","ol","overline","underline","file","line-number"]
def cols (ws : List String) := ws.filter fun w => !(keywords.contains w || attributes.any (·.2 == w))

def checkStyle (c : Cfg) (name spec : String) : Option String := Id.run do
  let ws := splitStyle spec
  if name.endsWith "decoration-style" && ws.contains "raw" then return some "'raw' may not be used in a decoration style."
  if !name.endsWith "decoration-style" && !["file-style","commit-style","hunk-header-style"].contains name then
    for x in ws do
      if ["none","box","ol","overline"].contains x then return some ("Invalid color or style attribute: " ++ x)
  if name.endsWith "decoration-style" && ws.contains "syntax" then return some "'syntax' may not be used in a decoration style."
  let cs := cols ws
  if cs[1]? == some "syntax" then return some "You have used the special color 'syntax' as a background color (second color in a style string). It may only be used as a foreground color (first color in a style string)."
  for x in cs do
    if (color c.rgb false x).isNone then return some ("Invalid color or style attribute: " ++ x)
  if cs.length > 2 then return some ("Invalid style string: " ++ spec ++ ". See the STYLES section of delta --help.")
  return none

def parseStyle (c : Cfg) (spec : String) : Paint :=
  let ws := splitStyle spec
  let cs := cols ws
  { attrs := attrCodes ws, fg := (color c.rgb false (cs.headD "")).getD "", bg := (color c.rgb true (cs[1]?.getD "")).getD "" }

def sgrStyle (s : String) : Paint := Id.run do
  let xs := ((s.splitOn ";").map (fun x => x.toNat?.getD 0)).toArray
  let mut p : Paint := {}
  let mut next := 0
  for i in [:xs.size] do
    if i < next then continue
    let n := xs[i]!
    if n == 0 then p := {}
    else if n <= 9 then p := {p with attrs := p.attrs ++ [toString n]}
    else if n == 38 || n == 48 then
      let len := if xs[i+1]? == some 5 then 3 else 5
      next := i+len
      let a := String.intercalate ";" ((xs.extract i next).toList.map toString)
      p := if n == 38 then {p with fg := a} else {p with bg := a}
    else if 30 <= n && n <= 37 then p := {p with fg := toString n}
    else if 40 <= n && n <= 47 then p := {p with bg := toString n}
    else if 90 <= n && n <= 97 then p := {p with fg := "38;5;" ++ toString (n-82)}
    else if 100 <= n && n <= 107 then p := {p with bg := "48;5;" ++ toString (n-92)}
  return {p with attrs := ((attributes.map Prod.fst).filter p.attrs.contains)}

-- Parse each CSI independently; OSC hyperlinks have no display width.
def scanAnsi (s : String) : List (Paint × String) := Id.run do
  if !s.contains '\x1b' then return [({},s)]
  let mut state := 0
  let mut buf := ""
  let mut p : Paint := {}
  let mut output := []
  for c in s.toList do
    if state == 0 then
      if c == '\x1b' then
        if buf != "" then output := (p,buf) :: output
        buf := ""
        state := 1
      else buf := buf.push c
    else if state == 1 then state := if c == '[' then 2 else if c == ']' then 3 else 0
    else if state == 2 then
      if c >= '@' && c <= '~' then
        if c == 'm' then p := sgrStyle buf
        state := 0
        buf := ""
      else buf := buf.push c
    else if c == '\x07' || (state == 4 && c == '\\') then state := 0
    else if c == '\x1b' then state := 4
  if buf != "" && state == 0 then output := (p,buf) :: output
  return output.reverse

def strip (s : String) := if !s.contains '\x1b' then s else String.join ((scanAnsi s).map Prod.snd)

def explain (s : String) :=
  String.join ((scanAnsi s).map fun (p,x) =>
    if x == "" then "" else "(" ++ p.wrap (describe p) ++ ")" ++ p.wrap x) ++ "\n"
end Delta.Style
