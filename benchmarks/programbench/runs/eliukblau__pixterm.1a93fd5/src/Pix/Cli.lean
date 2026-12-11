import Pix.Types
namespace Pix.Cli
open Pix.Types

def banner : String :=
  "   ___  _____  ____\n" ++
  "  / _ \\/  _/ |/_/ /____ ______ _      Made with love by Eliuk Blau\n" ++
  " / ___// /_>  </ __/ -_) __/  ' \\ https://github.com/eliukblau/pixterm\n" ++
  "/_/  /___/_/|_|\\__/\\__/_/ /_/_/_/                1.3.2\n" ++
  "\n"

def usage : String :=
  banner ++
  "USAGE:\n" ++
  "\n" ++
  "  executable [options] image/url\n" ++
  "\n" ++
  "  Supported image formats: JPEG, PNG, GIF, BMP, TIFF, WebP.\n" ++
  "  Supported URL protocols: HTTP, HTTPS.\n" ++
  "\n" ++
  "OPTIONS:\n" ++
  "\n" ++
  "  -credits\n" ++
  "    \tshow some love to contributors <3\n" ++
  "  -d mode\n" ++
  "    \tdithering mode:\n" ++
  "    \t   0 - no dithering (default)\n" ++
  "    \t   1 - with blocks\n" ++
  "    \t   2 - with chars\n" ++
  "  -go\n" ++
  "    \toutput Go code to 'fmt.Print()' the image\n" ++
  "  -m color\n" ++
  "    \tmatte color for transparency or background\n" ++
  "    \t(optional, hex format, default: 000000)\n" ++
  "  -nobg\n" ++
  "    \tdisable background color\n" ++
  "    \t(optional, only in dithering mode, ignores matte color)\n" ++
  "  -s method\n" ++
  "    \tscale method:\n" ++
  "    \t   0 - resize (default)\n" ++
  "    \t   1 - fill\n" ++
  "    \t   2 - fit\n" ++
  "  -tc columns\n" ++
  "    \tterminal columns (optional, >=2; when piping, default: 80)\n" ++
  "  -tr rows\n" ++
  "    \tterminal rows (optional, >=2; when piping, default: 24)\n" ++
  "  -version\n" ++
  "    \tshow PIXterm version\n" ++
  "  -help\n" ++
  "\tprints this message :D LOL\n" ++
  "\n"

def contributors : String :=
  banner ++
  "CONTRIBUTORS:\n" ++
  "\n" ++
  "  > @disq - https://github.com/disq\n" ++
  "      + Original code for image transparency support.\n" ++
  "\n" ++
  "  > @timob - https://github.com/timob\n" ++
  "      + Fix for ANSIpixel type: use 8bit color component for output.\n" ++
  "\n" ++
  "  > @HongjiangHuang - https://github.com/HongjiangHuang\n" ++
  "      + Original code for image download support.\n" ++
  "\n" ++
  "  > @brutestack - https://github.com/brutestack\n" ++
  "      + Color support for Windows (Command Prompt & PowerShell).\n" ++
  "      + Original code for disable background color in dithering mode.\n" ++
  "      + Original code for output Go code to 'fmt.Print()' the image.\n" ++
  "\n" ++
  "  > @diamondburned - https://github.com/diamondburned\n" ++
  "      + NewFromImage() & NewScaledFromImage() for ANSImage API.\n" ++
  "\n" ++
  "  > @MichaelMure - https://github.com/MichaelMure\n" ++
  "      + More conventional 'go.mod' file at repository.\n" ++
  "\n" ++
  "  > @Calinou - https://github.com/Calinou\n" ++
  "      + Use HTTPS URLs everywhere.\n" ++
  "      + Other awesome contributions.\n" ++
  "\n" ++
  "  > @danirod - https://github.com/danirod\n" ++
  "  > @Xpktro - https://github.com/Xpktro\n" ++
  "      + Moral support.\n" ++
  "\n"

inductive Action where
  | print (status : UInt32) (message : String)
  | fail (status : UInt32) (message : String)
  | render (config : Config) (path : String)
  deriving Repr

structure Flags where
  cfg : Config := {}
  color : String := ""
  version : Bool := false
  credits : Bool := false

def digit (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48
  else if c.toLower ≥ 'a' && c.toLower ≤ 'f' then c.toLower.toNat - 87
  else 16

-- Unsigned flag values use base detection, with separators between digits.
def parseUint (s : String) : Option Nat := do
  let (base, cs, allowSep) : Nat × List Char × Bool :=
    match s.toList with
    | '0' :: c :: tail =>
      match c.toLower with
      | 'x' => (16, tail, true)
      | 'b' => (2, tail, true)
      | 'o' => (8, tail, true)
      | _ => (8, c :: tail, true)
    | xs => (10, xs, false)
  if cs.isEmpty then return ← none
  let mut n := 0
  let mut sep := allowSep
  for c in cs do
    if c == '_' && sep then
      sep := false
    else
      let d := digit c
      if d ≥ base then return ← none
      n := n * base + d
      if n > 18446744073709551615 then return ← none
      sep := true
  if !sep then return ← none
  return n

def parseBool : String → Option Bool
  | "1" | "t" | "T" | "TRUE" | "True" | "true" => some true
  | "0" | "f" | "F" | "FALSE" | "False" | "false" => some false
  | _ => none

def component (cs : List Char) : Option (Nat × List Char) := do
  let c :: rest := cs.dropWhile Char.isWhitespace | none
  let n := digit c
  if n ≥ 16 then none else
    match rest with
    | d :: more => if digit d < 16 then some (16*n + digit d, more) else some (n, rest)
    | [] => some (n, rest)

def matte (s : String) : Option Pixel := do
  if s == "" then return rgb 0 0 0
  if s.utf8ByteSize == 3 then
    let [r,g,b] := s.toList.map digit | none
    if max r (max g b) ≥ 16 then return ← none
    return rgb (17*r) (17*g) (17*b)
  let (r,cs) ← component s.toList
  let (g,cs) ← component cs
  let (b,_) ← component cs
  return rgb r g b

def bad : Action := .print 2 usage

def finish (f : Flags) (args : List String) : Action := Id.run do
  if f.version then return .print 0 "1.3.2\n"
  if f.credits then return .print 0 contributors
  let path := args.headD ""
  let c := f.cfg
  if path.isEmpty || c.cols == 1 || c.rows == 1 || c.d > 2 || c.s > 2 then return bad
  let some m := matte f.color
    | return .fail 2 ("matte color : " ++ f.color ++ " is not a hex-color")
  return .render { c with matte := m } path

def setValue (f : Flags) (k v : String) : Option Flags := do
  if k == "m" then return { f with color := v }
  let n ← parseUint v
  let c := f.cfg
  match k with
  | "d" => return { f with cfg := { c with d := n } }
  | "s" => return { f with cfg := { c with s := n } }
  | "tc" => return { f with cfg := { c with cols := n } }
  | "tr" => return { f with cfg := { c with rows := n } }
  | _ => none

def parse (args : List String) (f : Flags := {}) : Action :=
  match args with
  | [] => finish f []
  | a :: rest =>
    if a == "--" then finish f rest
    else if !a.startsWith "-" || a == "-" then finish f args
    else
      let name := (a.drop (if a.startsWith "--" then 2 else 1)).toString
      let words := name.splitOn "="
      let k := words.headD ""
      let v := String.intercalate "=" words.tail
      let assigned := name.contains '='
      if k == "help" || k == "h" then .print 0 usage
      else if ["version","credits","go","nobg"].contains k then
        match (if assigned then parseBool v else some true) with
        | none => bad
        | some b =>
          let f' := match k with
          | "version" => { f with version := b }
          | "credits" => { f with credits := b }
          | "go" => { f with cfg := { f.cfg with go := b } }
          | _ => { f with cfg := { f.cfg with nobg := b } }
          parse rest f'
      else if assigned then
        match setValue f k v with
        | some g => parse rest g
        | none => bad
      else
        match rest with
        | [] => bad
        | value :: tail =>
          match setValue f k value with
          | some g => parse tail g
          | none => bad

end Pix.Cli
