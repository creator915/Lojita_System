import Ty.Types
namespace Ty.Paper
open Ty.Types

private def padDigits (width n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (width - s.length) '0') ++ s

private def number (x : Float) : String :=
  let n := (x.abs * 10000 + 0.5).toUInt64.toNat
  let sign := if x < 0 && n != 0 then "-" else ""
  sign ++ toString (n / 10000) ++
    (if n % 10000 == 0 then "" else "." ++ padDigits 4 (n % 10000))

private def nibble (c : Char) : Nat :=
  if c >= '0' && c <= '9' then c.toNat - 48
  else if c.toLower >= 'a' && c.toLower <= 'f' then c.toLower.toNat - 87
  else 0

private def channel (a b : Char) : String :=
  number (Float.ofNat (16 * nibble a + nibble b) / 255)

private def rgb (s : String) : String :=
  match s.toList with
  | ['#',a,b,c,d,e,f] => String.intercalate " " [channel a b, channel c d, channel e f]
  | ['#',a,b,c] => String.intercalate " " [channel a a, channel b b, channel c c]
  | _ => "0 0 0"

private def rect (height x y w h : Float) (color : String) : String :=
  if color == "none" then "" else
    rgb color ++ " rg\n" ++ String.intercalate " " [number x, number (height - y - h),
      number w, number h] ++ " re f\n"

-- Map printable characters to Helvetica's WinAnsiEncoding.
private def winAnsi (c : Char) : Nat :=
  let n := c.toNat
  if (32 <= n && n <= 126) || (160 <= n && n <= 255) then n
  else if n < 32 then 32
  else
    let i := "€?‚ƒ„…†‡ˆ‰Š‹Œ?Ž??‘’“”•–—˜™š›œ?žŸ".toList.idxOf c
    if i < 32 then 128 + i else 63

private def literal (n : Nat) : String :=
  if n >= 127 then
    "\\" ++ toString (n / 64) ++ toString (n / 8 % 8) ++ toString (n % 8)
  else
    (if n == 40 || n == 41 || n == 92 then "\\" else "") |>.push (Char.ofNat n)

-- Typical Helvetica advances in thousandths of an em for ASCII 32..126.
private def widths : Array Nat := #[
  278,278,355,556,556,889,667,191,333,333,389,584,278,333,278,278,
  556,556,556,556,556,556,556,556,556,556,278,278,584,584,584,556,
  1015,667,667,722,722,667,611,778,722,278,500,667,556,833,722,778,
  667,778,722,667,611,722,667,944,667,667,611,278,278,278,469,556,
  333,556,556,500,556,556,278,556,556,222,222,500,222,833,556,556,
  556,556,333,500,278,556,500,722,500,500,500,334,260,334,584]

private def advance (n : Nat) : Nat := widths[n - 32]?.getD 556

private def showLine (s : String) := "(" ++ s ++ ") Tj\nT*\n"

private def wrap (limit : Nat) (line : String) : String := Id.run do
  let mut output := ""
  let mut row := ""
  let mut used := 0
  let mut first := true
  for word in (line.replace "\t" "    ").splitOn " " do
    let bytes := word.toList.map winAnsi
    let span := bytes.foldl (fun w n => w + advance n) 0
    if !first then
      if used + 278 + span > limit then
        output := output ++ showLine row
        row := ""
        used := 0
      else
        row := row.push ' '
        used := used + 278
    first := false
    for n in bytes do
      let w := advance n
      if used > 0 && used + w > limit then
        output := output ++ showLine row
        row := ""
        used := 0
      row := row ++ literal n
      used := used + w
  return output ++ showLine row

private abbrev PageData := List String × List (Float × Float × Float × Float × String)

private def draw (width height margin size : Float) (bg : String) (page : PageData) : String := Id.run do
  let mut stream := rect height 0 0 width height bg
  for (x,y,w,h,c) in page.2 do
    stream := stream ++ rect height x y w h c
  let limit := ((width - 2 * margin) * 1000 / size).toUInt64.toNat
  stream := stream ++ "0 0 0 rg\nBT\n/F1 " ++ number size ++ " Tf\n" ++
    number (size * 1.2) ++ " TL\n" ++ number margin ++ " " ++
    number (height - margin - size) ++ " Td\n"
  for para in page.1 do
    for line in (para.replace "\r\n" "\n").splitOn "\n" do
      stream := stream ++ wrap limit line
  return stream ++ "ET\n"

-- Archival requests select a base version only, not a conformance declaration.
private def version (standard : String) : String :=
  match standard.toLower with
  | "1.0" | "1.1" | "1.2" | "1.3" | "1.4" | "1.5" | "1.6" | "2.0" => standard
  | "a-1b" | "a-1a" => "1.4"
  | "a-4" | "a-4f" | "a-4e" => "2.0"
  | _ => "1.7"

private def refObj (n : Nat) := toString n ++ " 0 R"

-- Objects 1..3 are catalog, page tree, shared font. Each page then
-- occupies two consecutive object numbers (dictionary and contents).
def pdf (width height margin size : Float) (bg : String)
    (pages : List (List String × List (Float × Float × Float × Float × String)))
    (standard : String) : String := Id.run do
  let pages := if pages.isEmpty then [([], [])] else pages
  let count := pages.length
  let kids := (List.range count).map fun i => refObj (4 + i * 2)
  let media := "/MediaBox [0 0 " ++ number width ++ " " ++ number height ++ "]"
  let mut objects := #[
    "<< /Type /Catalog /Pages 2 0 R >>",
    "<< /Type /Pages /Count " ++ toString count ++ " /Kids [" ++ String.intercalate " " kids ++ "] >>",
    "<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica /Encoding /WinAnsiEncoding >>"]
  for page in pages do
    let stream := draw width height margin (if size > 0 then size else 12) bg page
    objects := objects.push ("<< /Type /Page /Parent 2 0 R " ++ media ++
      " /Resources << /Font << /F1 3 0 R >> >> /Contents " ++ refObj (objects.size + 2) ++ " >>")
    objects := objects.push ("<< /Length " ++ toString stream.utf8ByteSize ++
      " >>\nstream\n" ++ stream ++ "\nendstream")
  let total := toString (objects.size + 1)
  let mut doc := "%PDF-" ++ version standard ++ "\n"
  let mut table := "xref\n0 " ++ total ++ "\n0000000000 65535 f \n"
  let mut index := 1
  for body in objects do
    table := table ++ padDigits 10 doc.utf8ByteSize ++ " 00000 n \n"
    doc := doc ++ toString index ++ " 0 obj\n" ++ body ++ "\nendobj\n"
    index := index + 1
  let start := doc.utf8ByteSize
  return doc ++ table ++ "trailer\n<< /Root 1 0 R /Size " ++ total ++
    " >>\nstartxref\n" ++ toString start ++ "\n%%EOF\n"

end Ty.Paper

