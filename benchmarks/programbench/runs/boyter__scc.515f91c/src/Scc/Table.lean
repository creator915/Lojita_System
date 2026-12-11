import Scc.Types
import Scc.NumFmt
import Scc.Cost
namespace Scc.Table

open Scc.Types Scc.NumFmt

private structure Layout where
  wide : Bool
  complexity : Bool
  width : Nat
  ends : List Nat
  header : String
  hborder : List String

private def layout (cfg : Config) : Layout :=
  let wide := cfg.flag "wide" || (cfg.get "format").toLower == "wide"
  let comp := wide || cfg.flag "locomo" || cfg.flag "cost-comparison" || !(cfg.flag "no-complexity")
  let width := if wide then 109 else 79
  let ends := if wide then [43,53,62,72,81,92,109]
      else if comp then [25,37,47,57,68,79] else [33,45,56,68,79]
  let header := if wide then
        "Language                              Files     Lines   Blanks  Comments     Code Complexity Complexity/Lines"
      else if comp then
        "Language            Files       Lines    Blanks  Comments       Code Complexity"
      else "Language                    Files       Lines     Blanks    Comments       Code"
  let hborder := if cfg.flag "no-hborder" then []
    else [repeatChar (if cfg.flag "ci" then '-' else '─') width]
  ⟨wide,comp,width,ends,header,hborder⟩

-- Column widths of UTF-8 paths (the locale-neutral table uses terminal cells).
private def cellWidth (c : Char) : Nat :=
  let n := c.toNat
  if n < 32 || (127 ≤ n && n < 160) || (0x300 ≤ n && n ≤ 0x36f)
      || (0x1ab0 ≤ n && n ≤ 0x1aff) || (0x1dc0 ≤ n && n ≤ 0x1dff)
      || (0x200b ≤ n && n ≤ 0x200f) || (0x20d0 ≤ n && n ≤ 0x20ff)
      || (0xfe20 ≤ n && n ≤ 0xfe2f) then 0
  else if (0x1100 ≤ n && n ≤ 0x115f) || n == 0x2329 || n == 0x232a ||
      (0x2e80 ≤ n && n ≤ 0xa4cf && n != 0x303f) || (0xac00 ≤ n && n ≤ 0xd7a3) ||
      (0xf900 ≤ n && n ≤ 0xfaff) || (0xfe10 ≤ n && n ≤ 0xfe19) ||
      (0xfe30 ≤ n && n ≤ 0xfe6f) || (0xff01 ≤ n && n ≤ 0xff60) ||
      (0xffe0 ≤ n && n ≤ 0xffe6) || (0x1f300 ≤ n && n ≤ 0x1faff) ||
      (0x20000 ≤ n && n ≤ 0x3fffd) || (0x2648 ≤ n && n ≤ 0x2653) ||
      (0x1f200 ≤ n && n ≤ 0x1f251) || (0x231a ≤ n && n ≤ 0x231b) ||
      (0x23e9 ≤ n && n ≤ 0x23ec) || (0x26aa ≤ n && n ≤ 0x26ab) ||
      [0x23f0,0x23f3,0x2614,0x2615,0x267f,0x2693,0x26a1,0x26bd,0x26be,0x26c4,0x26c5,
       0x26ce,0x26d4,0x26ea,0x26f2,0x26f3,0x26f5,0x26fa,0x26fd,0x2705,0x270a,0x270b,
       0x2728,0x274c,0x274e,0x2757,0x27b0,0x27bf,0x1f004,0x1f0cf].contains n then 2
  else 1

-- Keep combining marks, regional-indicator pairs and joined emoji together when
-- clipping a path. Its field width counts glyph cells, not UTF-8 bytes.
private def extending (n : Nat) : Bool :=
  (0x300 ≤ n && n ≤ 0x36f) || (0x591 ≤ n && n ≤ 0x5bd) || n == 0x5bf ||
    (0x610 ≤ n && n ≤ 0x61a) || (0x64b ≤ n && n ≤ 0x65f) ||
    (0x93a ≤ n && n ≤ 0x94f) || (0x1ab0 ≤ n && n ≤ 0x1aff) ||
    (0x1dc0 ≤ n && n ≤ 0x1dff) || (0x20d0 ≤ n && n ≤ 0x20ff) ||
    (0xfe00 ≤ n && n ≤ 0xfe0f) || (0xfe20 ≤ n && n ≤ 0xfe2f) ||
    (0x1f3fb ≤ n && n ≤ 0x1f3ff) || (0xe0020 ≤ n && n ≤ 0xe007f) ||
    (0xe0100 ≤ n && n ≤ 0xe01ef)

private def pict (n : Nat) : Bool :=
  (0x1f000 ≤ n && n ≤ 0x1faff) || (0x2300 ≤ n && n ≤ 0x27ff)

private structure Glyph where
  rev : List Char
  width : Nat
  last : Nat
  emoji : Bool
  pairRegional : Bool

private def addGlyph (xs : List Glyph) (c : Char) : List Glyph :=
  let n := c.toNat
  let regional := 0x1f1e6 ≤ n && n ≤ 0x1f1ff
  let single := {rev := [c], width := cellWidth c, last := n, emoji := pict n, pairRegional := regional : Glyph}
  match xs with
  | [] => [single]
  | g :: tail =>
    let jamo := (0x1100 ≤ g.last && g.last < 0x11a8 && 0x1160 ≤ n && n < 0x11a8)
      || (0x1160 ≤ g.last && g.last ≤ 0x11ff && 0x11a8 ≤ n && n ≤ 0x11ff)
    let mark := extending n || n == 0x200d
    if mark || (g.last == 0x200d && g.emoji && pict n) || (g.pairRegional && regional) || jamo then
      {rev := c :: g.rev, width := if g.width != 0 then g.width else cellWidth c, last := n,
        emoji := if mark then g.emoji else pict n, pairRegional := false} :: tail
    else single :: xs

private def glyphs (s : String) : List Glyph := s.toList.foldl addGlyph []

private def simplePath (s : String) : Bool :=
  s.toList.all (fun c => 32 ≤ c.toNat && c.toNat < 127)

private def cells (s : String) : Nat :=
  if simplePath s then s.length else (glyphs s).foldl (fun n g => n + g.width) 0

private def takeCells (room : Nat) : List Glyph → List Char
  | [] => []
  | g :: rest => if g.width > room then [] else g.rev ++ takeCells (room - g.width) rest

private def pathLabel (w : Layout) (s : String) : String :=
  let n := if w.wide then 42 else 26
  if s.length ≤ n then s
  else if simplePath s then "~" ++ (s.takeEnd n).toString
  else "~" ++ String.ofList ((takeCells n (glyphs s)).reverse)

private def langLabel (w : Layout) (s : String) : String :=
  let n := if w.wide then 22 else 15
  if s.length ≤ n then s else (s.take (n-1)).toString ++ "…"

/-- Right endpoints of fields are fixed. Over-wide fields push their successors. -/
private def addFields (prev : Nat) : List Nat → List String → String
  | e :: es, f :: fs =>
    " " ++ padLeft (e - prev - 1) ' ' f ++ addFields e es fs
  | _, _ => ""

private def row (name : String) (labelWidth : Nat) (es : List Nat) (fs : List String) : String :=
  name ++ repeatChar ' ' (labelWidth - cells name) ++ addFields labelWidth es fs

private def countFields (w : Layout) (s : Counts) : List String :=
  ([s.lines, s.blank, s.comment, s.code] ++ (if w.complexity then [s.complexity] else [])).map
    (count (!w.wide))

private def ratioPct (f : FileStat) : Float :=
  if f.code == 0 then 0 else fl f.complexity / fl f.code * 100

private def weightSum (fs : List FileStat) : Float :=
  fs.foldl (fun s f => s + ratioPct f) 0

private def counterRow (w : Layout) (name : String) (n : Nat) (s : Counts) (ratioSum : Float) : String :=
  let rs := if w.wide then [fixed ratioSum 2 false] else []
  row name (if w.wide then 22 else 15) w.ends
    ([count (!w.wide) n] ++ countFields w s ++ rs)

private def percentRow (w : Layout) (g : Group) (n : Nat) (total : Counts) : String :=
  let pct := fun a b => fixed (fl a / fl b * 100) 1 (!w.wide) ++ "%"
  let base := [pct g.files.length n, pct g.lines total.lines, pct g.blank total.blank,
    pct g.comment total.comment, pct g.code total.code]
  row "Percentage" 15 w.ends (base ++ (if w.complexity then [pct g.complexity total.complexity] else []))

private def charRow (w : Layout) (g : Group) : String :=
  let lens := g.files.flatMap (·.lengths)
  let mx := lens.foldl max 0
  let mean := lens.foldl (· + ·) 0 / lens.length
  row "MaxLine / MeanLine" 18 w.ends [count (!w.wide) mx, count (!w.wide) mean]

private def sortKey (cfg : Config) : String :=
  match (cfg.get "sort" "files").toLower with
  | "language" | "languages" | "lang" | "langs" => "name"
  | key => key

private def sortFiles (cfg : Config) (fs : List FileStat) : List FileStat :=
  let key := sortKey cfg
  let key := if key == "bytes" || key == "byte" then "lines" else key
  if key == "name" || key == "names" then fs.mergeSort (fun a b => a.location <= b.location)
  else fs.mergeSort fun a b =>
    weight key a.toCounts a.lines >= weight key b.toCounts b.lines

private def fileRow (w : Layout) (f : FileStat) : String :=
  let rs := if w.wide then [fixed (ratioPct f) 2 false] else []
  row (pathLabel w f.location) (if w.wide then 43 else if w.complexity then 27 else 34)
    w.ends.tail (countFields w f.toCounts ++ rs)

private def groupRows (cfg : Config) (w : Layout) (n : Nat) (total : Counts) (g : Group) : List String :=
  let groupRow := counterRow w (langLabel w g.name) g.files.length g.toCounts
    (if w.wide then weightSum g.files else 0)
  let pct := if cfg.flag "percent" then [percentRow w g n total] else []
  let chr := if cfg.flag "character" then [charRow w g] else []
  let uloc := if cfg.flag "uloc" || cfg.flag "dryness" then
      [row "(ULOC)" 6 w.ends.tail [count (!w.wide) g.uloc]]
    else []
  let paths := if cfg.flag "by-file" then w.hborder ++ (sortFiles cfg g.files).map (fileRow w)
               else []
  [groupRow] ++ pct ++ chr ++ (if w.wide then uloc ++ paths else paths ++ uloc)

private def sizeLines (cfg : Config) (n : Nat) : List String :=
  let unit := (cfg.get "size-unit" "si").toLower
  let (label,div) : String × Float := match unit with
    | "binary" => ("BINARY", 1048576)
    | "mixed" => ("MIXED", 1024000)
    | "xkcd-kelly" => ("XKCD-KELLY", 1012*1012)
    | "xkcd-intel" => ("XKCD-INTEL", 1023.9375*1023.9375)
    | "xkcd-drive" => ("XKCD-DRIVE", 856*856)
    | "xkcd-bakers" => ("XKCD-BAKERS", 1152*1152)
    | "xkcd-kb" => ("XKCD-KB", 1)
    | "xkcd-imaginary" => ("XKCD-IMAGINARY", 1)
    | _ => ("SI", 1000000)
  let note := match unit with
    | "xkcd-kb" => ["1000 bytes during leap years, 1024 otherwise"]
    | "xkcd-kelly" => ["compromise between 1000 and 1024 bytes"]
    | "xkcd-imaginary" => ["used in quantum computing"]
    | "xkcd-intel" => ["calculated on pentium F.P.U."]
    | "xkcd-drive" => ["shrinks by 4 bytes every year for marketing reasons"]
    | "xkcd-bakers" => ["9 bits to the byte since you're such a good customer"]
    | _ => []
  let qty := if unit == "xkcd-imaginary" then "¯\\_(ツ)_/¯"
      else if unit == "xkcd-kb" then "0.000" else fixed (fl n / div) 3 false
  note ++ ["Processed " ++ toString n ++ " bytes, " ++ qty ++ " megabytes (" ++ label ++ ")"]

def render (cfg : Config) (files : List FileStat) : String :=
  let w := layout cfg
  let key := sortKey cfg
  -- Both byte sort keys use alphabetical group order in the text formats.
  let key := if key == "bytes" || key == "byte" then "name" else key
  let gs := groups {cfg with opts := ("sort", key) :: cfg.opts} files
  let total := gs.foldl (fun (s : Counts) g => s.plus g.toCounts) {}
  let n := files.length
  let uloc := cfg.flag "uloc" || cfg.flag "dryness"
  let sep := if cfg.flag "by-file" then w.hborder
    else if uloc || cfg.flag "percent" || (!w.wide && cfg.flag "character") then [repeatChar '-' w.width]
    else []
  let rows := gs.map (groupRows cfg w n total)
  let body := if w.wide && !uloc && cfg.flag "percent" && cfg.flag "character" && !cfg.flag "by-file" then
      rows.zipIdx.flatMap fun (parts,i) =>
        if i+1 == rows.length then parts else parts.take 2 ++ sep ++ parts.drop 2
    else List.intercalate sep rows
  let sumRatio := if w.wide then gs.foldl (fun s g => s + weightSum g.files) 0 else 0
  let summary := [counterRow w "Total" n total sumRatio]
  let unique := if uloc then
      let u := distinctCount (files.flatMap (·.uniqueLines))
      let e := [if w.wide then 53 else 37]
      [row "Unique Lines of Code (ULOC)" 27 e [count (!w.wide) u]] ++
        (if cfg.flag "dryness" then [row "DRYness %" 9 e [fixed (fl u / fl total.lines) 2 (!w.wide)]] else [])
        ++ w.hborder
    else []
  let costBorder := if w.wide then [] else w.hborder
  let co := if cfg.flag "cost-comparison" || !(cfg.flag "no-cocomo")
    then Scc.Cost.cocomoLines cfg total.code ++ costBorder else []
  let llm := if cfg.flag "cost-comparison" || cfg.flag "locomo"
    then Scc.Cost.locomoLines cfg total ++ costBorder else []
  let size := if cfg.flag "no-size" then [] else sizeLines cfg total.bytes ++ w.hborder
  let beforeSummary := if gs.isEmpty && cfg.flag "by-file" then [] else w.hborder
  String.intercalate "\n" (w.hborder ++ [w.header] ++ w.hborder ++ body ++
    beforeSummary ++ summary ++ w.hborder ++ unique ++ co ++ llm ++ size) ++ "\n"

end Scc.Table

