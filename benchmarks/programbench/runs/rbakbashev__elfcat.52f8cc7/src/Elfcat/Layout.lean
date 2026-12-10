import Elfcat.Types
namespace Elfcat.Layout
open Elfcat.Types

private def attr (key val : String) := " " ++ key ++ "=\"" ++ escapeHtml val ++ "\""

private def pct (n total : Nat) : String :=
  let scaled := n * 10000000 / max 1 total
  let remn := toString (scaled % 100000)
  toString (scaled / 100000) ++ "." ++ String.ofList (List.replicate (5 - remn.length) '0') ++ remn ++ "%"

private def region (total start count : Nat) (label jump kind : String) : String :=
  let sz := min count (total - start)
  if sz == 0 then "" else
  "<a" ++ attr "class" ("region " ++ kind) ++ attr "href" ("#byte-" ++ toString start) ++
    attr "data-start" (toString start) ++ attr "data-size" (toString sz) ++
    attr "data-label" label ++ attr "data-target" jump ++
    attr "title" (label ++ " · " ++ hex0x start ++ " · " ++ toString sz ++ " bytes") ++
    attr "aria-label" (label ++ " at " ++ hex0x start) ++ attr "style"
      ("left:" ++ pct start total ++ ";width:" ++ pct sz total) ++ "></a>"

private def band (title : String) (s : String) : String :=
  "<div class=\"band\"><span>" ++ title ++ "</span><div class=\"band-track\">" ++ s ++ "</div></div>\n"

private def segName (p : Nat) : String :=
  match p with
  | 0 => "NULL" | 1 => "LOAD" | 2 => "DYNAMIC" | 3 => "INTERP" | 4 => "NOTE"
  | 5 => "SHLIB" | 6 => "PHDR" | 7 => "TLS" | 0x6474e550 => "GNU_EH_FRAME"
  | 0x6474e551 => "GNU_STACK" | 0x6474e552 => "GNU_RELRO" | 0x6474e553 => "GNU_PROPERTY"
  | _ => hex0x p

def render (f : ElfFile) : String := Id.run do
  let n := f.data.size
  let h := f.header
  let mut ph := ""
  for isLoad in [true, false] do
    for p in f.segments do
      if (p.pType == 1) == isLoad then
        ph := ph ++ region n p.offset p.filesz
          ("Segment " ++ toString p.index ++ " · " ++ segName p.pType)
          ("phdr-" ++ toString p.index) ("seg shade" ++ toString (p.index % 5))
  let mut sh := ""
  for s in f.sections do
    if s.shType != 8 && s.shType != 0 then
      sh := sh ++ region n s.offset s.size
        ("Section " ++ toString s.index ++ (if s.name.isEmpty then "" else " · " ++ s.name))
        ("shdr-" ++ toString s.index)
        ((if s.shType == 3 && !s.flags.testBit 11 then "sect strtab shade" else "sect shade") ++ toString (s.index % 5))
  let eh := region n 0 h.ehsize "ELF header" "elf-header" "ehdr" ++
    region n h.phoff (h.phentsize * f.segments.size) "Program header table" "program-headers" "phdr" ++
    region n h.shoff (h.shentsize * f.sections.size) "Section header table" "section-headers" "shdr"
  let attrs := attr "data-size" (toString n) ++ attr "data-bits" (if h.cls == 2 then "64" else "32") ++
    attr "data-phoff" (toString h.phoff) ++ attr "data-phent" (toString h.phentsize) ++
    attr "data-phnum" (toString f.segments.size) ++ attr "data-shoff" (toString h.shoff) ++
    attr "data-shent" (toString h.shentsize) ++ attr "data-shnum" (toString f.sections.size)
  return "<section class=\"panel\" id=\"file-map\"" ++ attrs ++ "><h2>File layout</h2>" ++
    "<p>Each bar shows a range in the file. Select a range to view its bytes.</p>" ++
    band "Headers" eh ++ band "Segments" ph ++ band "Sections" sh ++
    "<div class=\"map-axis\"><span>0x0</span><span>" ++ hex0x n ++ "</span></div></section>\n"

end Elfcat.Layout
