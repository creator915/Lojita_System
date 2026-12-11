import LojitaCtx.Posix.Types
import Bat.Types
namespace Bat.Content
open Bat.Types
open LojitaCtx.Posix

def utf16 (le : Bool) (xs : Bytes) : Bytes := Id.run do
  let mut out := ""
  let mut first : Option Nat := none
  let mut high : Option Nat := none
  for b in xs do
    if let some a := first then
      first := none
      let n := if le then b.toNat * 256 + a else a * 256 + b.toNat
      if let some h := high then
        high := none
        if n >= 0xdc00 && n <= 0xdfff then
          out := out.push (Char.ofNat (65536 + (h-0xd800)*1024 + (n-0xdc00)))
          continue
        out := out.push '�'
      if n >= 0xd800 && n < 0xdc00 then high := some n
      else if n >= 0xdc00 && n <= 0xdfff then out := out.push '�'
      else out := out.push (Char.ofNat n)
    else first := some b.toNat
  if high.isSome then out := out.push '�'
  if first.isSome then out := out.push '�'
  return bytes out

-- Only the first buffered line participates in content detection.
def decode (c : Config) (bs : Bytes) : Bool × Bytes :=
  let sample := (bs.take 1024).takeWhile (· != 10)
  let bom32 := sample.take 4 == [255,254,0,0] || sample.take 4 == [0,0,254,255]
  let le := sample.take 2 == [255,254]
  let be := sample.take 2 == [254,255]
  let bom := sample.take 3 == [239,187,191]
  let binary := !(bom || bom32 || le || be) &&
    (sample.contains 0 || sample.take 4 == [137,80,78,71] ||
      sample.take 4 == bytes "%PDF" || sample.take 4 == [80,75,3,4] ||
      sample.take 4 == [80,75,5,6] || sample.take 4 == [80,75,7,8])
  if c.showAll || bom32 then (binary,bs)
  else if bom then (false,bs.drop 3)
  else if le || be then (false,utf16 le (bs.drop 2))
  else (binary,bs)

def hex (n : Nat) : String := Id.run do
  let mut a := n
  let mut s := ""
  for _ in [:6] do
    let x := a % 16
    s := String.singleton (Char.ofNat (if x < 10 then x+48 else x+87)) ++ s
    a := a / 16
    if a == 0 then break
  return s

def tabMarker (n : Nat) : String :=
  if n <= 1 then "↹" else "├" ++ repeatChar (n-2) '─' ++ "┤"

def showChar (ch : Char) (caret : Bool) (tab : Nat) : String :=
  let n := ch.toNat
  if n == 9 then tabMarker tab
  else if n == 32 then "·"
  else if n < 32 || n == 127 then
    if caret then "^".push (Char.ofNat (if n == 127 then 63 else n+64))
    else String.singleton (Char.ofNat (if n == 127 then 0x2421 else n+0x2400))
  else if n >= 128 then "\\u{" ++ hex n ++ "}"
  else String.singleton ch

-- Decode one scalar. For malformed UTF-8, return the maximal ill-formed subpart.
def scalar (a : UInt8) (xs : Bytes) : (Char ⊕ Bytes) × Bytes := Id.run do
  if a < 128 then return (.inl (Char.ofNat a.toNat),xs)
  if a < 194 || a > 244 then return (.inr [a],xs)
  let len := if a < 224 then 1 else if a < 240 then 2 else 3
  let mut n := a.toNat % (64 / (2^len))
  let mut seen := [a]
  let mut rest := xs
  for i in [:len] do
    let b :: bs := rest | return (.inr seen.reverse,rest)
    if b < 128 || b >= 192 ||
        (i == 0 && ((a == 224 && b < 160) || (a == 237 && b >= 160) ||
          (a == 240 && b < 144) || (a == 244 && b >= 144))) then
      return (.inr seen.reverse,rest)
    seen := b :: seen
    rest := bs
    n := n * 64 + b.toNat % 64
  return (.inl (Char.ofNat n),rest)

def renderBytes (c : Config) (bs : Bytes) : String := Id.run do
  if !c.showAll then
    if let some s := String.fromUTF8? bs.toByteArray then return s
  let tabs := if c.tabs == 0 then 4 else c.tabs
  let mut col := 0
  let mut out := ""
  let mut rest := bs
  for _ in [:bs.length] do
    let b :: xs := rest | break
    let (v, tail) := scalar b xs
    rest := tail
    match v with
    | .inl ch =>
      if c.showAll then
        let w := tabs - col % tabs
        out := out ++ showChar ch c.caret w
        col := col + if ch == '\t' then w else 1
      else out := out.push ch
    | .inr invalid =>
      if c.showAll then
        for i in invalid do out := out ++ "\\x" ++ (hex i.toNat).toUpper
      else out := out.push '�'
  return out

-- Nonprintable syntax palette: text, space, tab, control, escape, CR, LF.
def palette (c : Config) : Array String :=
  if !c.color then #[]
  else match c.theme with
  | "1337" => if c.truecolor then #["38;2;248;248;242","38;2;102;153;204","38;2;253;176;130","38;2;151;216;234","38;2;109;109;109","38;2;251;227;191","38;2;255;94;94"] else #["38;5;231","38;5;68","38;5;216","38;5;116","38;5;242","38;5;223","38;5;203"]
  | "Catppuccin Frappe" => if c.truecolor then #["38;2;198;208;245","38;2;140;170;238","38;2;244;184;228","38;2;229;200;144","38;2;148;156;187","38;2;166;209;137","38;2;129;200;190"] else #["38;5;189","38;5;111","38;5;218","38;5;186","38;5;109","38;5;150","38;5;115"]
  | "Catppuccin Latte" => if c.truecolor then #["38;2;76;79;105","38;2;30;102;245","38;2;234;118;203","38;2;223;142;29","38;2;124;127;147","38;2;64;160;43","38;2;23;146;153"] else #["38;5;239","38;5;27","38;5;176","38;5;172","38;5;102","38;5;71","38;5;30"]
  | "Catppuccin Macchiato" => if c.truecolor then #["38;2;202;211;245","38;2;138;173;244","38;2;245;189;230","38;2;238;212;159","38;2;147;154;183","38;2;166;218;149","38;2;139;213;202"] else #["38;5;189","38;5;111","38;5;218","38;5;223","38;5;247","38;5;150","38;5;116"]
  | "Catppuccin Mocha" => if c.truecolor then #["38;2;205;214;244","38;2;137;180;250","38;2;245;194;231","38;2;249;226;175","38;2;147;153;178","38;2;166;227;161","38;2;148;226;213"] else #["38;5;189","38;5;111","38;5;218","38;5;223","38;5;247","38;5;151","38;5;116"]
  | "Coldark-Cold" => if c.truecolor then #["38;2;17;27;39","38;2;175;0;175","38;2;175;0;175","38;2;117;95;0","38;2;60;82;109","38;2;17;107;0","38;2;160;73;0"] else #["38;5;234","38;5;127","38;5;127","38;5;94","38;5;239","38;5;22","38;5;130"]
  | "Coldark-Dark" => if c.truecolor then #["38;2;227;234;242","38;2;244;173;244","38;2;244;173;244","38;2;230;211;122","38;2;141;161;185","38;2;145;208;118","38;2;233;174;126"] else #["38;5;255","38;5;219","38;5;219","38;5;186","38;5;109","38;5;114","38;5;180"]
  | "DarkNeon" => if c.truecolor then #["38;2;255;255;255","38;2;218;208;133","38;2;153;204;153","38;2;170;170;170","38;2;124;124;124","38;2;204;255;102","38;2;170;170;170"] else #["38;5;231","38;5;186","38;5;114","38;5;248","38;5;244","38;5;191","38;5;248"]
  | "Dracula" => if c.truecolor then #["38;2;248;248;242","38;2;139;233;253","38;2;255;121;198","38;2;80;250;123","38;2;98;114;164","38;2;241;250;140","38;2;255;121;198"] else #["38;5;231","38;5;117","38;5;212","38;5;84","38;5;61","38;5;228","38;5;212"]
  | "GitHub" => if c.truecolor then #["38;2;51;51;51","38;2;0;134;179","38;2;24;54;145","38;2;121;93;163","38;2;150;152;150","38;2;24;54;145","38;2;167;29;93"] else #["38;5;236","38;5;31","38;5;24","38;5;97","38;5;246","38;5;24","38;5;125"]
  | "Monokai Extended Bright" => if c.truecolor then #["38;2;248;248;242","38;2;102;217;239","38;2;174;129;255","38;2;166;226;46","38;2;117;113;94","38;2;230;219;116","38;2;249;38;114"] else #["38;5;231","38;5;81","38;5;141","38;5;149","38;5;242","38;5;186","38;5;203"]
  | "Monokai Extended Light" => if c.truecolor then #["38;2;73;72;62","38;2;0;137;179","38;2;104;77;153","38;2;103;156;0","38;2;117;113;94","38;2;153;143;47","38;2;249;0;90"] else #["38;5;238","38;5;31","38;5;60","38;5;70","38;5;242","38;5;101","38;5;197"]
  | "Monokai Extended Origin" => if c.truecolor then #["38;2;248;248;242","38;2;102;217;239","38;2;174;129;255","38;2;166;226;46","38;2;117;113;94","38;2;230;219;116","38;2;249;38;114"] else #["38;5;231","38;5;81","38;5;141","38;5;149","38;5;242","38;5;186","38;5;203"]
  | "Nord" => if c.truecolor then #["38;2;216;222;233","38;2;136;192;208","38;2;235;203;139","38;2;143;188;187","38;2;97;110;136","38;2;216;222;233","38;2;129;161;193"] else #["38;5;253","38;5;110","38;5;222","38;5;109","38;5;60","38;5;253","38;5;109"]
  | "OneHalfDark" => if c.truecolor then #["38;2;220;223;228","38;2;97;175;239","38;2;86;182;194","38;2;229;192;123","38;2;92;99;112","38;2;152;195;121","38;2;198;120;221"] else #["38;5;254","38;5;75","38;5;73","38;5;180","38;5;241","38;5;114","38;5;176"]
  | "OneHalfLight" => if c.truecolor then #["38;2;56;58;66","38;2;1;132;188","38;2;9;151;179","38;2;193;132;1","38;2;160;161;167","38;2;80;161;79","38;2;166;38;164"] else #["38;5;237","38;5;31","38;5;31","38;5;136","38;5;247","38;5;71","38;5;133"]
  | "Solarized (dark)" => if c.truecolor then #["38;2;131;148;150","38;2;133;153;0","38;2;220;50;47","38;2;181;137;0","38;2;88;110;117","38;2;42;161;152","38;2;133;153;0"] else #["38;5;246","38;5;100","38;5;167","38;5;136","38;5;242","38;5;72","38;5;100"]
  | "Solarized (light)" => if c.truecolor then #["38;2;101;123;131","38;2;133;153;0","38;2;220;50;47","38;2;181;137;0","38;2;147;161;161","38;2;42;161;152","38;2;133;153;0"] else #["38;5;66","38;5;100","38;5;167","38;5;136","38;5;247","38;5;72","38;5;100"]
  | "Sublime Snazzy" => if c.truecolor then #["38;2;248;248;242","38;2;243;249;157","38;2;90;247;142","38;2;154;237;254","38;2;104;104;104","38;2;243;249;157","38;2;255;92;87"] else #["38;5;231","38;5;229","38;5;84","38;5;123","38;5;242","38;5;229","38;5;203"]
  | "TwoDark" => if c.truecolor then #["38;2;171;178;191","38;2;86;182;194","38;2;86;182;194","38;2;209;154;102","38;2;92;99;112","38;2;152;195;121","38;2;171;178;191"] else #["38;5;249","38;5;73","38;5;73","38;5;179","38;5;241","38;5;114","38;5;249"]
  | "Visual Studio Dark+" => if c.truecolor then #["38;2;220;220;220","38;2;220;220;220","38;2;227;187;171","38;2;146;202;244","38;2;96;139;78","38;2;214;157;133","38;2;197;134;192"] else #["38;5;253","38;5;253","38;5;181","38;5;117","38;5;65","38;5;180","38;5;175"]
  | "ansi" => #["","36","36","33","32","32","35"]
  | "base16" => #["37","36","36","38;5;9","38;5;8","32","37"]
  | "base16-256" => #["37","36","36","38;5;16","38;5;8","32","37"]
  | "gruvbox-dark" => if c.truecolor then #["38;2;235;219;178","38;2;142;192;124","38;2;251;73;52","38;2;250;189;47","38;2;146;131;116","38;2;184;187;38","38;2;142;192;124"] else #["38;5;223","38;5;108","38;5;203","38;5;215","38;5;102","38;5;143","38;5;108"]
  | "gruvbox-light" => if c.truecolor then #["38;2;60;56;54","38;2;66;123;88","38;2;157;0;6","38;2;181;118;20","38;2;146;131;116","38;2;121;116;14","38;2;66;123;88"] else #["38;5;237","38;5;65","38;5;124","38;5;136","38;5;102","38;5;100","38;5;65"]
  | "zenburn" => if c.truecolor then #["38;2;222;222;222","38;2;255;253;135","1;38;2;213;134;132","38;2;254;214;175","38;2;135;174;134","38;2;214;134;134","38;2;236;236;236"] else #["38;5;253","38;5;228","1;38;5;174","38;5;223","38;5;108","38;5;174","38;5;255"]
  | _ => if c.truecolor then #["38;2;248;248;242","38;2;102;217;239","38;2;190;132;255","38;2;166;226;46","38;2;117;113;94","38;2;230;219;116","38;2;249;38;114"] else #["38;5;231","38;5;81","38;5;141","38;5;149","38;5;242","38;5;186","38;5;203"]

def marker (a : Char) (xs : List Char) : Nat × Nat :=
  match a,xs with
  | '·',_ => (1,1)
  | '↹',_ => (2,1)
  | '├',_ => (2,(xs.takeWhile (· == '─')).length + 2)
  | '␀',_ | '␇',_ | '␈',_ | '␛',_ => (3,1)
  | '␍',_ => (5,1)
  | '␊',_ => (6,1)
  | '\\','x'::b::d::_ =>
    let f := fun (ch : Char) => ch.isDigit || ('A' <= ch && ch <= 'F')
    if f b && f d then (4,4) else (0,1)
  | '\\','u'::'{'::ys =>
    let h := ys.takeWhile (fun ch => ch.isDigit || ('a' <= ch && ch <= 'f'))
    if !h.isEmpty && (ys.drop h.length).head? == some '}' then (4,h.length+4) else (0,1)
  | _,_ => (0,1)

def markSpans (c : Config) (s : String) : List Span := Id.run do
  if !c.color then return [(s,"")]
  let pal := palette c
  let mut ordinary := ""
  let mut rest := s.toList
  let mut out : List Span := []
  for _ in [:s.length] do
    let a :: xs := rest | break
    let (kind,n) := marker a xs
    if kind == 0 then
      rest := xs
      ordinary := ordinary.push a
    else
      if !ordinary.isEmpty then
        out := (ordinary,pal[0]?.getD "") :: out
        ordinary := ""
      out := (String.ofList (rest.take n),pal[kind]?.getD "") :: out
      rest := rest.drop n
  if !ordinary.isEmpty then out := (ordinary,pal[0]?.getD "") :: out
  return out.reverse

def escLen : List Char → Nat
  | '[' :: tail =>
    (tail.takeWhile (fun ch => ch < '@' || ch > '~')).length + 3
  | ']' :: tail => Id.run do
    let mut n := 2
    let mut esc := false
    for a in tail do
      n := n+1
      if a == '\x07' || (esc && a == '\\') then break
      esc := a == '\x1b'
    return n
  | '(' :: _ | ')' :: _ => 3
  | _ => 1

-- Alternate text and terminal control packets; only text advances tab stops.
def chunks (s : String) : List (Bool × String) := Id.run do
  if !s.contains '\x1b' then return [(false,s)]
  let mut rest := s.toList
  let mut acc := []
  let mut run := ""
  for _ in [:s.length] do
    let a :: xs := rest | break
    if a == '\x1b' then
      if !run.isEmpty then acc := (false,run) :: acc
      run := ""
      let n := escLen xs
      acc := (true,String.ofList (rest.take n)) :: acc
      rest := rest.drop n
    else
      run := run.push a
      rest := xs
  if !run.isEmpty then acc := (false,run) :: acc
  return acc.reverse

def plain (s : String) (tabs : Nat) (strip : Bool) : String := Id.run do
  if !strip && (tabs == 0 || !s.contains '\t') then return s
  let mut col := 0
  let mut out := ""
  for (isEsc,part) in chunks s do
    if isEsc then
      if !strip then out := out ++ part
    else if tabs == 0 then out := out ++ part
    else
      for ch in part.toList do
        if ch == '\t' then
          let n := tabs - col % tabs
          out := out ++ repeatChar n ' '
          col := col + n
        else
          col := col + ch.utf8Size
          out := out.push ch
  return out

def process (c : Config) (lang : String) (bs : Bytes) : List Span × String :=
  let s := renderBytes c bs
  if c.showAll then
    (markSpans c s, if bs.getLast? == some 10 then "\n" else "")
  else
    let mode := getOpt c.opts "strip-ansi" "never"
    let strip := mode == "always" || (mode == "auto" && lang != "Plain Text")
    let txt := plain s c.tabs strip
    let eol := String.ofList ((txt.toList.reverse.takeWhile (fun ch => ch == '\n' || ch == '\r')).reverse)
    ([(String.ofList (txt.toList.take (txt.length-eol.length)), "")],eol)

abbrev Sgr := Array String

def update (s : Sgr) (pkt : String) : Sgr := Id.run do
  if !(pkt.startsWith "\x1b[" && pkt.endsWith "m") then return s
  let args := (String.ofList ((pkt.toList.drop 2).dropLast)).splitOn ";"
  let mut state := s
  let mut rest := args
  for _ in [:args.length] do
    let a :: xs := rest | break
    rest := xs
    let n := a.toNat?.getD 0
    let flag := "\x1b[" ++ toString n ++ "m"
    if n == 0 then state := Array.replicate 6 ""
    else if n == 38 || n == 48 then
      let len := if xs.head? == some "2" then 4 else 2
      let part := String.intercalate ";" (a :: xs.take len)
      state := state.setIfInBounds (if n == 38 then 0 else 1) ("\x1b[" ++ part ++ "m")
      rest := xs.drop len
    else if (30 <= n && n <= 39) || (90 <= n && n <= 97) then
      state := state.setIfInBounds 0 (if n == 39 then "" else flag)
    else if (40 <= n && n <= 49) || (100 <= n && n <= 107) then
      state := state.setIfInBounds 1 (if n == 49 then "" else flag)
    else if n == 22 then
      state := (state.setIfInBounds 2 "").setIfInBounds 3 ""
    else if n == 23 || n == 24 then
      state := state.setIfInBounds (if n == 23 then 5 else 4) ""
    else if n <= 4 then
      state := state.setIfInBounds (if n <= 2 then n+1 else 8-n) flag
  return state

-- Reapply active attributes inside each syntax-highlighted segment.
def ansiSpans (spans : List Span) (initial : Sgr) (under : Bool := false) : List Span × Sgr := Id.run do
  if !under && initial.isEmpty && !(spans.any (fun sp => sp.1.contains '\x1b')) then return (spans,initial)
  let mut state : Sgr := if initial.isEmpty then Array.replicate 6 "" else initial
  let mut out : List Span := []
  for (s,style) in spans do
    let mut pre := if under then "\x1b[4m" else ""
    for (isEsc,part) in chunks s do
      if isEsc then
        state := update state part
        out := (part,"escape") :: out
      else
        out := (String.join state.toList ++ pre ++ part,style) :: out
        pre := ""
  return (out.reverse, if state.all String.isEmpty then #[] else state)

end Bat.Content
