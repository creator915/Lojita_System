import Css.Types
namespace Css.Value
open Css.Types

def has (s x : String) := (s.splitOn " ").contains x
def join (xs : List String) := String.intercalate " " (xs.filter (· != ""))
def first (xs : List String) := xs.headD ""
def ws (s : String) := s.front.isWhitespace

-- Protected strings, escapes and balanced functions form single tokens.
def lex (s : String) : List String := Id.run do
  let mut out := []
  let mut t := ""
  let mut depth := 0
  let mut q := ' '
  let mut esc := false
  for c in s.toList do
    if depth == 0 && q == ' ' && !esc && !t.isEmpty && !c.isWhitespace && (ws t || t.endsWith ")" || t.endsWith "\"" || t.endsWith "'") then
      out := t :: out
      t := ""
    if esc then
      esc := false
    else if c == '\\' then esc := true
    else if q != ' ' then
      if c == q then q := ' '
    else if c == '"' || c == '\'' then q := c
    else if c == '(' then depth := depth + 1
    else if c == ')' then depth := depth - 1
    else if depth == 0 then
      let sep := ",/*[]".toList.contains c
      if !t.isEmpty && (sep || c.isWhitespace != ws t || t.endsWith ")" || t.endsWith "\"" || t.endsWith "'") then
        out := t :: out
        t := ""
      if sep then
        out := String.singleton c :: out
        continue
    t := t.push c
  return (if t == "" then out else t :: out).reverse

def toks (s : String) := (lex s).filter (!ws ·)
def groups (xs : List String) := xs.splitOn ","

-- Signed millionths, with six significant decimal places on output.
abbrev k : Int := 1000000
abbrev Num := Int × String

def parse (s : String) : Option Num := do
  let l := s.toLower.toList
  let a := if l.head? == some '-' || l.head? == some '+' then l.drop 1 else l
  let whole := a.takeWhile Char.isDigit
  let rem := a.drop whole.length
  let dot := rem.head? == some '.'
  let frac := if dot then (rem.drop 1).takeWhile Char.isDigit else []
  if whole.isEmpty && frac.isEmpty then none
  else
    let n ← (String.ofList (whole ++ ((frac ++ List.replicate 6 '0').take 6))).toNat?
    let suffix := rem.drop (frac.length + (if dot then 1 else 0))
    let value := if s.startsWith "-" then -Int.ofNat n else Int.ofNat n
    if suffix.head? == some 'e' then
      let neg := suffix[1]? == some '-'
      let tail := suffix.drop (if neg || suffix[1]? == some '+' then 2 else 1)
      let exp := tail.takeWhile Char.isDigit
      if let some m := (String.ofList exp).toNat? then
        let factor : Int := 10 ^ min 30 m
        return (if neg then value/factor else value*factor, String.ofList (tail.drop exp.length))
    return (value,String.ofList suffix)

def fmt (n : Int) : String := Id.run do
  if n == 0 then return "0"
  let x := n.natAbs
  let d := 10 ^ min 6 ((toString x).length - 6)
  let v := (x + d / 2) / d * d
  let a := toString (v / 1000000)
  let b := ((toString (v % 1000000 + 1000000)).drop 1).toString.dropEndWhile (· == '0')
  return (if n < 0 then "-" else "") ++ (if a == "0" then "" else a) ++
    (if b.isEmpty then "" else "." ++ b.toString)

def len (u : String) := has "px rem em ch ex cap ic lh rlh cm mm in pt pc q vw vh vmin vmax svw svh lvw lvh dvw dvh vb vi cqw cqh cqi cqb cqmin cqmax" u
def number (raw : Bool) (p : String) (x : Num) : String :=
  let (n,u) := x
  if u == "ms" || u == "s" then
    let ms := if u == "s" then n * 1000 else n
    if ms == 0 || ms >= 100*k then fmt (ms / 1000) ++ "s" else fmt ms ++ "ms"
  else if !raw && n == 0 && (len u || has "deg turn grad rad" u) then "0"
  else if !raw && p.endsWith "opacity" && u == "%" then fmt (n / 100)
  else fmt n ++ u

def palette : List (String × String) := (
  "aliceblue:f0f8ff antiquewhite:faebd7 aqua:0ff aquamarine:7fffd4 azure:f0ffff beige:f5f5dc bisque:ffe4c4 black:000 blanchedalmond:ffebcd blue:00f blueviolet:8a2be2 brown:a52a2a burlywood:deb887 cadetblue:5f9ea0 chartreuse:7fff00 chocolate:d2691e coral:ff7f50 cornflowerblue:6495ed cornsilk:fff8dc crimson:dc143c cyan:0ff darkblue:00008b darkcyan:008b8b darkgoldenrod:b8860b darkgray:a9a9a9 darkgreen:006400 darkkhaki:bdb76b darkmagenta:8b008b darkolivegreen:556b2f darkorange:ff8c00 darkorchid:9932cc darkred:8b0000 darksalmon:e9967a darkseagreen:8fbc8f darkslateblue:483d8b darkslategray:2f4f4f darkturquoise:00ced1 darkviolet:9400d3 deeppink:ff1493 deepskyblue:00bfff dimgray:696969 dodgerblue:1e90ff firebrick:b22222 floralwhite:fffaf0 forestgreen:228b22 fuchsia:f0f gainsboro:dcdcdc ghostwhite:f8f8ff gold:ffd700 goldenrod:daa520 gray:808080 green:008000 greenyellow:adff2f honeydew:f0fff0 hotpink:ff69b4 indianred:cd5c5c indigo:4b0082 ivory:fffff0 khaki:f0e68c lavender:e6e6fa lavenderblush:fff0f5 lawngreen:7cfc00 lemonchiffon:fffacd lightblue:add8e6 lightcoral:f08080 lightcyan:e0ffff lightgoldenrodyellow:fafad2 lightgray:d3d3d3 lightgreen:90ee90 lightpink:ffb6c1 lightsalmon:ffa07a lightseagreen:20b2aa lightskyblue:87cefa lightslategray:789 lightsteelblue:b0c4de lightyellow:ffffe0 lime:0f0 limegreen:32cd32 linen:faf0e6 magenta:f0f maroon:800000 mediumaquamarine:66cdaa mediumblue:0000cd mediumorchid:ba55d3 mediumpurple:9370db mediumseagreen:3cb371 mediumslateblue:7b68ee mediumspringgreen:00fa9a mediumturquoise:48d1cc mediumvioletred:c71585 midnightblue:191970 mintcream:f5fffa mistyrose:ffe4e1 moccasin:ffe4b5 navajowhite:ffdead navy:000080 oldlace:fdf5e6 olive:808000 olivedrab:6b8e23 orange:ffa500 orangered:ff4500 orchid:da70d6 palegoldenrod:eee8aa palegreen:98fb98 paleturquoise:afeeee palevioletred:db7093 papayawhip:ffefd5 peachpuff:ffdab9 peru:cd853f pink:ffc0cb plum:dda0dd powderblue:b0e0e6 purple:800080 rebeccapurple:639 red:f00 rosybrown:bc8f8f royalblue:4169e1 saddlebrown:8b4513 salmon:fa8072 sandybrown:f4a460 seagreen:2e8b57 seashell:fff5ee sienna:a0522d silver:c0c0c0 skyblue:87ceeb slateblue:6a5acd slategray:708090 snow:fffafa springgreen:00ff7f steelblue:4682b4 tan:d2b48c teal:008080 thistle:d8bfd8 tomato:ff6347 transparent:0000 turquoise:40e0d0 violet:ee82ee wheat:f5deb3 white:fff whitesmoke:f5f5f5 yellow:ff0 yellowgreen:9acd32".splitOn " ").map fun s =>
    let a := s.splitOn ":"
    (first a, first a.tail)

def hex := "0123456789abcdef".toList
def rgb? (x : String) : Option (List Int) := do
  let h ← if x.startsWith "#" then some (x.drop 1).toString else palette.lookup (x.replace "grey" "gray")
  if ![3,4,6,8].contains h.length || !h.toList.all hex.contains then return ← none
  let l := h.toList.map (fun c => Int.ofNat (hex.idxOf c))
  let a := if h.length < 6 then l.map (· * 17) else
    (List.range (h.length/2)).map fun i => l[2*i]?.getD 0 * 16 + l[2*i+1]?.getD 0
  return if a.length == 3 then a ++ [255] else a

def oldHex (o : Options) := o.query == "defaults" || o.targets.any fun (b,v) =>
  v < match b with
    | "chrome" | "android" => 62
    | "firefox" => 49
    | "safari" | "ios_saf" => 10
    | "edge" => 79
    | "opera" => 49
    | "ie" => 99
    | _ => 0

def byte (n : Int) := max 0 (min 255 ((n + k/2)/k))
def paint (o : Options) (rgba : List Int) : String := Id.run do
  let a := rgba[3]?.getD 255
  let l := if a == 255 then rgba.take 3 else rgba
  if a != 255 && oldHex o then
    if o.mini && l == [0,0,0,0] then return "transparent"
    let m := (a*100 + 127)/255*10000
    let al := if byte (m*255) == a then m else (a*1000 + 127)/255*1000
    return "rgba(" ++ String.intercalate (comma o) (((l.take 3).map toString) ++ [fmt al]) ++ ")"
  let short := l.all (· % 17 == 0)
  let h := String.ofList (l.flatMap fun i =>
    let c := hex[i.toNat%16]?.getD '0'
    if short then [c] else [hex[i.toNat/16]?.getD '0', c])
  if let some (name,_) := palette.find? (fun (n,y) => h == y && n.length <= h.length) then return name
  return "#" ++ h

def pct (x : Num) := if x.2 == "%" then x.1 / 100 else x.1
def channels (fn : String) (xs : List String) : Option (List Int) := do
  let ns ← (xs.filter fun s => s != "," && s != "/").mapM parse
  let x :: y :: z :: more := ns | none
  let a := byte (255 * pct (more.headD (k,"")))
  if fn.startsWith "rgb" then
    return ([x,y,z].map fun i => byte (if i.2 == "%" then 255 * pct i else i.1)) ++ [a]
  let h := match x.2 with
    | "turn" => x.1 * 360
    | "grad" => x.1 * 9 / 10
    | "rad" => x.1 * 180000000 / 3141593
    | _ => x.1
  let s := min k (max 0 (pct y))
  let l := min k (max 0 (pct z))
  let cs := [0,8,4].map fun i =>
    let r := (h + i*30*k) % (360*k)
    let t := max (-30*k) (min (30*k) (min (r-90*k) (270*k-r)))
    let v := if fn == "hwb" then
        if s+l >= k then s*k/(s+l) else s + (k-s-l)*(30*k-t)/(60*k)
      else l - s * min l (k-l) * t / (30*k*k)
    byte (v*255)
  return cs ++ [a]

def render (o : Options) (xs : List String) :=
  let s := join xs
  let s := (s.replace "[ " "[").replace " ]" "]"
  if o.mini then ((s.replace " / " "/").replace " * " "*").replace "] [" "][" else s

def slash (o : Options) := sp o ++ "/" ++ sp o
def call (o : Options) (fn : String) (xs : List String) :=
  fn ++ "(" ++ String.intercalate (comma o) xs ++ ")"

-- Collect like terms and distribute scalar products over linear expressions.
def combine (l : List Num) (op : String) (r : List Num) : Option (List Num) :=
  if op == "-" || op == "+" then
    some (r.foldl (fun acc (n,u) =>
      let v := if op == "-" then -n else n
      if acc.any (·.2 == u) then acc.map fun (m,w) => (if w == u then m+v else m,w)
      else acc ++ [(v,u)]) l)
  else match l,r with
  | _, [(a,"")] => if op == "/" && a == 0 then none else
      some (l.map fun (n,u) => (if op == "/" then n*k/a else n*a/k, u))
  | [(a,"")], _ => if op == "*" then some (r.map fun (n,u) => (n*a/k,u)) else none
  | _,_ => none

def linear (fuel : Nat) (xs : List String) : Option (List Num) := do
  match fuel with
  | 0 => none
  | n+1 =>
    if let [x] := xs then
      if (x.startsWith "(" || x.startsWith "calc(") && x.endsWith ")" then
        let t := ((x.drop (if x.startsWith "(" then 1 else 5)).dropEnd 1).toString
        linear n (toks t)
      else return [← parse x]
    else
      for ops in ["+ -", "* /"] do
        if let some op := xs.reverse.find? (has ops) then
          let i := xs.length - xs.reverse.idxOf op - 1
          return ← combine (← linear n (xs.take i)) op (← linear n (xs.drop (i+1)))
      none

def mathFn (o : Options) (p f : String) (args : List (List String)) : Option String := do
  let mut ls := []
  for xs in args do
    let mut l ← linear 20 xs
    if l.length > 1 && l.all (fun i => has "px in pc pt" i.2) then
      l := [(l.foldl (fun a (v,u) => a + match u with
        | "in" => v*96 | "pt" => v*4/3 | "pc" => v*16 | _ => v) 0,"px")]
    let nz := l.filter (·.1 != 0)
    ls := ls ++ [if nz == [] then l.take 1 else nz]
  let showN := number false p
  let a := ls.headD []
  if f == "calc" then
    if let [i] := a then return showN i
    let b := if (a.headD (0,"")).1 < 0 then a.reverse else a
    return call o f [String.join (b.zipIdx.map fun ((v,u),i) =>
      if i == 0 then showN (v,u) else (if v < 0 then " - " else " + ") ++ showN (v.natAbs,u))]
  if !ls.all (·.length == 1) then return ← none
  let ns := ls.flatten
  if f == "clamp" then
    let [x,y,z] := ns | none
    if x.2 == y.2 && x.2 == z.2 then return showN (max x.1 (min y.1 z.1),x.2)
    if isOld o "ie" 20 || isOld o "safari" 14 || isOld o "chrome" 79 || isOld o "firefox" 75 then
      return call o "max" [showN x,call o "min" [showN y,showN z]]
    return ← none
  let l := ns.foldl (fun (acc : List Num) i =>
    if acc.any (·.2 == i.2) then acc.map fun j =>
      if i.2 == j.2 && (if f == "max" then i.1 > j.1 else i.1 < j.1) then i else j
    else acc ++ [i]) []
  if let [i] := l then return showN i
  return call o f (l.map showN)

def isColor (s : String) := s.startsWith "#" || s == "currentColor" || (rgb? s).isSome ||
  ["rgb","hsl","okl","lab(","lch(","color(","light-dark("].any (s.startsWith ·)

def position (o : Options) (l : List String) : String :=
  let conv := fun (x : String) => match x with
    | "left" | "top" => "0"
    | "right" | "bottom" => "100%"
    | "center" => if o.mini then "50%" else x
    | _ => x
  let a := first l
  let b := first l.tail
  if l.length > 2 then join l
  else if b == "" then if has "top bottom" a then a else conv a
  else
    let (x,y) := if has "top bottom" a || has "left right" b then (b,a) else (a,b)
    if has "center 50%" y then conv x
    else if has "center 50%" x && has "top bottom" y then y
    else join [if x == "center" then "50%" else conv x,conv y]

def mix (o : Options) (args : List (List String)) : Option String := do
  let [["in","srgb"],x,y] := args | none
  let a ← rgb? (first x)
  let b ← rgb? (first y)
  let wt := fun l => (parse (first (List.tail l))).map pct
  let u := (wt x).getD (k - (wt y).getD (k/2))
  let v := (wt y).getD (k-u)
  let al := a[3]?.getD 255 * u
  let bl := b[3]?.getD 255 * v
  let cs := List.zipWith (fun i j => (i*al + j*bl + (al+bl)/2)/(al+bl)) a b
  return paint o (cs.take 3 ++ [byte ((al+bl)*k/max k (u+v))])

def gradient (o : Options) (f : String) (args : List (List String)) : String := Id.run do
  let mut a := args.headD []
  let mut b := args.tail
  if f.endsWith "linear-gradient" then
    if a == ["to","bottom"] || a == ["180deg"] then a := []
    if o.mini then
      if a == ["to","right"] then a := ["90deg"]
      if a == ["to","left"] then a := ["270deg"]
      if a == ["to","top"] || a == ["0"] then
        if b.all (fun x => x.length == 1 || (x.length == 2 && (first x.tail).endsWith "%")) then
          a := []
          b := b.reverse.map fun l =>
            match parse (first l.tail) with
            | some (n,_) => [first l,fmt (100*k-n) ++ "%"]
            | none => l
        else a := ["0deg"]
  else
    if a.take 2 == ["from","0"] then a := a.drop 2
    if a.contains "at" && (a.drop (a.idxOf "at" + 1)).all (has "center 50%") then
      a := a.take (a.idxOf "at")
  let doubleStop := !(isOld o "ie" 20 || isOld o "safari" 13 || isOld o "ios_saf" 13 || isOld o "chrome" 72 || isOld o "firefox" 64)
  let mut out := []
  for l in (if a.isEmpty then b else a::b) do
    let prev := out.headD []
    if prev.length == 2 && l.length == 2 && first prev == first l && isColor (first l) && doubleStop then
      out := (prev ++ l.tail) :: out.tail
    else if !doubleStop && l.length == 3 && isColor (first l) then
      out := [first l,l[2]?.getD ""] :: l.take 2 :: out
    else out := l :: out
  return call o f (out.reverse.map join)

def shadow (l : List String) :=
  let ns := l.filter (fun s => s != "inset" && !isColor s)
  let rest := ((ns.drop 2).reverse.dropWhile (· == "0")).reverse
  join ((l.filter (· == "inset")) ++ ns.take 2 ++ rest ++ l.filter (fun s => isColor s && s != "currentColor"))

def fnResult (o : Options) (p f : String) (args : List (List String)) : String := Id.run do
  if f == "light-dark" && o.targets.any (fun (b,v) => v < match b with
      | "chrome" | "edge" => 123
      | "safari" | "ios_saf" => 18
      | "firefox" => 120
      | _ => 999) then
    if let [a,b] := args then
      return call o "var" ["--lightningcss-light",join a] ++ sp o ++ call o "var" ["--lightningcss-dark",join b]
  if has "circle ellipse" f then
    let l := args.headD []
    if l.contains "at" && (l.drop (l.idxOf "at" + 1)).all (has "center 50%") then
      return call o f [join (l.take (l.idxOf "at"))]
  if has "oklab oklch lab lch" f then
    let l := args.headD []
    if let a :: b :: c :: more := l then
      if let some (n,u) := parse a then
        let lum := fmt (if f.startsWith "ok" && u != "%" then 100*n else n) ++ "%"
        let ang := if c.endsWith "deg" then (c.dropEnd 3).toString else c
        let al := if more == ["/","1"] || more == ["/","100%"] then "" else
          if let ["/",val] := more then slash o ++ fmt (pct ((parse val).getD (k,""))) else ""
        return call o f [join [lum,b,ang] ++ al]
  if f == "color-mix" then
    if let some c := mix o args then return c
  if f.endsWith "gradient" then return gradient o f args
  if has "calc min max clamp" f then
    if let some s := mathFn o p f args then return s
  if f == "drop-shadow" then return call o f [shadow (args.headD [])]
  let l := args.map (render o)
  let x := first l
  let y := first l.tail
  let z := l[2]?.getD ""
  let short := o.mini
  if has "blur hue-rotate" f && x == "0" || has "opacity brightness grayscale invert sepia contrast saturate" f && has "1 100%" x then
    return call o f []
  if f == "translate" || (short && f == "translate3d" && z == "0") then
    if f == "translate" && y == "0" then return call o f [x]
    if short && x == "0" && y != "" && y != "0" then return call o "translateY" [y]
    return call o "translate" (l.take 2)
  if short && f == "translate3d" && x == "0" && y == "0" then return call o "translateZ" [z]
  if f == "scale" || (short && f == "scale3d" && z == "1") then
    if y == x then return call o "scale" [x]
    if short && x == "1" && y != "" then return call o "scaleY" [y]
    if short && y == "1" then return call o "scaleX" [x]
    return call o "scale" (l.take 2)
  if short && f == "rotate3d" && l.take 3 == ["0","0","1"] then return call o "rotate" (l.drop 3)
  if f == "cubic-bezier" then
    if l == [".25",".1",".25","1"] then return "ease"
    if l == [".42","0","1","1"] then return "ease-in"
    if l == ["0","0",".58","1"] then return "ease-out"
    if l == [".42","0",".58","1"] then return "ease-in-out"
  let name := if !short then f else match f with
    | "translateX" => "translate"
    | "rotateZ" => "rotate"
    | "skewX" => "skew"
    | _ => f
  return call o name l

def quoted (s : String) := s.startsWith "\"" || s.startsWith "'"
def quote (s : String) := "\"" ++ (s.replace "\\\"" "\"").replace "\"" "\\\"" ++ "\""

def fontName (s : String) :=
  let reserved := "serif sans-serif cursive fantasy monospace system-ui ui-serif ui-sans-serif ui-rounded ui-monospace emoji math fangsong inherit initial unset revert default"
  if !has reserved s.toLower && (s.splitOn " ").all (fun w =>
      w.toList.head?.any (!·.isDigit) && w.toList.all (fun c => c.isAlphanum || c == '-' || c == '_' || c.toNat >= 128))
    then s else quote s

def colorProp (p : String) :=
  p.endsWith "color" || p.endsWith "shadow" || p.startsWith "border" ||
  has "background background-image mask mask-image fill stroke filter backdrop-filter outline text-decoration text-emphasis column-rule list-style-image caret" p

def literal (o : Options) (p s : String) (raw : Bool) : String := Id.run do
  if quoted s then
    let t := (unquote s).replace "\\'" "'"
    if !raw then
      if has "font-family font" p then return fontName t
      if has "animation animation-name" p && !has "none initial inherit unset" t then return t
    return quote t
  if let some n := parse s then return number raw p n
  let x := s.toLower
  if x.startsWith "#" || (!raw && colorProp p) then
    if x == "currentcolor" then return "currentColor"
    if let some c := rgb? x then return paint o c
  if raw then return s
  if o.mini && has "font font-weight" p && x == "bold" then return "700"
  if o.mini && p == "font-weight" && x == "normal" then return "400"
  if has "font font-family animation animation-name transition transition-property will-change list-style counter-reset counter-increment" p || p.startsWith "grid" || p.startsWith "container" then return s
  return x

def atom (o : Options) (p : String) (raw : Bool) (fuel : Nat) (s : String) : String := Id.run do
  match fuel with
  | 0 => return s
  | n+1 =>
    if quoted s || !s.endsWith ")" || !s.contains '(' then return literal o p s raw
    let f := (s.takeWhile (· != '(')).toString
    let a := trim ((s.drop (f.length+1)).dropEnd 1).toString
    let name := f.toLower
    if name == "url" then
      let t := unquote a
      let u := if o.mini && !t.toList.any (fun c => c.isWhitespace || "()\"'".toList.contains c) then t else quote t
      return "url(" ++ u ++ ")"
    if has "rgb rgba hsl hsla hwb" name then
      if let some l := channels name (toks a) then return paint o l
      if a.endsWith "," then return call o f [a]
    if raw && !has "lab lch oklch oklab color color-mix light-dark" name then
      let l := lex a
      let fmtRaw := fun xs => trim (String.join (List.map (fun t =>
        if ws t then (if o.mini then " " else t) else atom o p true n t) xs))
      if has "var env" name && l.contains "," then
        let i := l.idxOf ","
        return call o f [fmtRaw (l.take i),fmtRaw (l.drop (i+1))]
      return call o f [fmtRaw l]
    let args := (groups (toks a)).map (fun l => l.map (atom o p false n))
    return fnResult o p f args

def repeatMode (xs : List String) :=
  match xs with
  | ["repeat","no-repeat"] => "repeat-x"
  | ["no-repeat","repeat"] => "repeat-y"
  | [x,y] => if x == y then x else join xs
  | _ => join xs

def sizeMode (xs : List String) := if xs.tail == ["auto"] then first xs else join xs

def background (o : Options) (p : String) (xs : List String) := Id.run do
  let mut col := ""
  let mut img := ""
  let mut attach := ""
  let mut boxes := []
  let mut rp := []
  let mut pos := []
  let mut sz := []
  let mut after := false
  for x in xs do
    if x == "/" then after := true
    else if x == "none" || x == "scroll" then continue
    else if isColor x then col := x
    else if has "fixed local" x then attach := x
    else if has "repeat repeat-x repeat-y no-repeat space round" x then rp := rp ++ [x]
    else if x.endsWith "-box" || x == "text" then boxes := boxes ++ [x]
    else if x.endsWith ")" && !x.startsWith "calc(" then img := x
    else if after then sz := sz ++ [x]
    else pos := pos ++ [x]
  if col == "transparent" || col == "#0000" || col.startsWith "rgba(0, 0, 0, 0)" || col == "rgba(0,0,0,0)" then col := ""
  let size := sizeMode sz
  let hasSize := size != "" && size != "auto"
  let defPos := pos.isEmpty || (pos.length == 2 && pos.all (has "0 0%"))
  let xy := if defPos then (if hasSize then "0 0" else "") else position o pos
  let mode := repeatMode rp
  if boxes == ["padding-box","border-box"] then boxes := []
  if boxes.length == 2 && first boxes == first boxes.tail then boxes := boxes.take 1
  let l := join [col,img,xy ++ (if hasSize then slash o ++ size else ""),
    if mode == "repeat" then "" else mode,attach,join boxes]
  return if l == "" then (if o.mini && p == "background" then "0 0" else "none") else l

def timing (trans : Bool) (xs : List String) : String := Id.run do
  let mut ts := []
  let mut curve := ""
  let mut iter := ""
  let mut dir := ""
  let mut fill := ""
  let mut play := ""
  let mut name := ""
  for x in xs do
    if (parse x).any (fun i => i.2 == "s" || i.2 == "ms") then ts := ts ++ [x]
    else if has "linear ease ease-in ease-out ease-in-out step-start step-end" x || x.endsWith ")" then curve := x
    else if trans then name := x
    else if has "normal reverse alternate alternate-reverse" x then dir := x
    else if has "forwards backwards both" x then fill := x
    else if has "running paused" x then play := x
    else if x == "infinite" || (parse x).isSome then iter := x
    else if x != "none" then name := x
  if name == "" && !trans then return "none"
  let delay := first ts.tail
  let delay := if delay == "0s" then "" else delay
  let dur := first ts
  return join [if trans then (if name == "" then "all" else name) else "",
    if dur == "0s" && delay == "" then "" else dur, if curve == "ease" then "" else curve,
    delay, if iter == "1" then "" else iter,if dir == "normal" then "" else dir,fill,
    if play == "running" then "" else play,if trans then "" else name]

def borderLike (p : String) := has "border border-top border-bottom border-left border-right border-inline border-block border-inline-start border-inline-end border-block-start border-block-end outline column-rule text-decoration" p

def border (p : String) (xs : List String) :=
  let dec := p == "text-decoration"
  let line := has "underline overline line-through blink"
  let style := has "hidden dotted dashed solid double groove ridge inset outset wavy auto"
  let l := xs.filter fun x => x != "medium" && x != "none" && x != "currentColor" && !(dec && x == "solid")
  let a := join (l.filter line ++ l.filter (fun x => !line x && !style x && !isColor x) ++ l.filter style ++ l.filter isColor)
  if a == "" then "none" else a

def flex (xs : List String) :=
  match xs with
  | ["0","0","auto"] => "none"
  | ["1","1","auto"] => "auto"
  | ["1","1",z] => if z == "0%" then "1" else if z == "0" then "1 1 0" else z
  | [x,"1",z] => if z == "0%" then x else if z == "0" then join xs else join [x,z]
  | [x,y,"0%"] => join [x,y]
  | [x,"1"] => x
  | _ => join xs

def part (o : Options) (p : String) (l : List String) : String := Id.run do
  let s := render o l
  if has "inherit initial unset revert revert-layer" s then return s
  if borderLike p || has "border-block-start border-block-end" p then return border p l
  match p with
  | "animation" | "transition" => return timing (p == "transition") l
  | "transform" => return String.join l
  | "filter" | "backdrop-filter" => return String.intercalate (sp o) l
  | "box-shadow" | "text-shadow" => return shadow l
  | "background" | "mask" => return background o p l
  | "background-size" | "mask-size" => return sizeMode l
  | "background-repeat" | "mask-repeat" => return repeatMode l
  | "background-position" | "mask-position" | "transform-origin" | "perspective-origin" => return position o l
  | "font" =>
    let l := l.filter (· != "normal")
    let l := if has "italic oblique small-caps" (first l.tail) && !has "italic oblique" (first l) then (l.take 2).reverse ++ l.drop 2 else l
    return render o (l.filter (fun x => x != "/" || !(s.contains "/normal" || s.contains "/ normal")))
  | "display" =>
    return match s with
    | "inline flex" => "inline-flex"
    | "inline grid" => "inline-grid"
    | "inline flow-root" => "inline-block"
    | "inline flow" => "inline"
    | "block flow" => "block"
    | "block grid" => "grid"
    | "block flex" => "flex"
    | _ => s
  | "flex" => return flex l
  | "flex-flow" => return if l.tail == ["nowrap"] then first l else if s == "row wrap" then "wrap" else s
  | "grid-row" | "grid-column" => return if l.drop (l.length-2) == ["/","auto"] then join (l.dropLast.dropLast) else s
  | "grid-template-columns" | "grid-template-rows" =>
    let t := s.replace " [" "["
    return if o.mini then t.replace "] " "]" else t
  | "translate" => return join (first l :: (l.tail.reverse.dropWhile (· == "0")).reverse)
  | "scale" => return if l.tail == [first l] then first l else s
  | "rotate" => return if first l == "z" then join l.tail else s
  | "list-style" => return if s == "none outside none" then "none" else s
  | _ => return s

def unparsed (p s : String) :=
  let base := first (p.splitOn "-")
  p == "will-change" || p.startsWith "--" || s.contains "var(" || s.contains "env(" ||
  !(has "color width height min max margin padding top left bottom right inset font line letter word text box background border outline overflow gap display opacity animation transform translate rotate scale transition flex grid list filter backdrop clip mask aspect object cursor position vertical user justify place align float clear order z white visibility contain container counter column columns fill stroke stop flood offset accent caret appearance touch scroll perspective pointer image resize isolation mix break page backface writing direction table will align hyphens shape print" base || p.startsWith "-")

def value (o : Options) (prop raw : String) : String :=
  let p := (((prop.replace "-webkit-" "").replace "-moz-" "").replace "-ms-" "").replace "-o-" ""
  if unparsed p raw then String.join ((lex raw).map fun x =>
    if ws x then (if o.mini then " " else x) else atom o p true 32 x)
  else
    let xs := (toks raw).map (atom o p false 32)
    String.intercalate (comma o) ((groups xs).map (part o p))

end Css.Value
