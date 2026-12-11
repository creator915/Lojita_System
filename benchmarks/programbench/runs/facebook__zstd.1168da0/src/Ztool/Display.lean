import Ztool.Types
namespace Ztool.Display
open Ztool.Types

def spaces (n : Nat) := String.ofList (List.replicate n ' ')
def width (s : String) (n : Nat) := spaces (n-s.utf8ByteSize) ++ s
def nameWidth (s : String) (n : Nat) := s ++ spaces (n-s.utf8ByteSize)

def fixedRatio (a b digits : Nat) : String := Id.run do
  if b == 0 then return "0"
  let k := 10^digits
  let num := a*k
  let quot := num/b
  let rem := num%b
  let t := quot + (if rem*2>b || (rem*2==b && quot%2==1) then 1 else 0)
  let tailStr := toString (t%k)
  return toString (t/k) ++ (if digits == 0 then "" else "." ++ String.ofList (List.replicate (digits-tailStr.length) '0') ++ tailStr)

def unitPair (n : Nat) : Nat × String :=
  if n < 1024 then (1,"B") else if n < 1048576 then (1024,"KiB")
  else if n < 1073741824 then (1048576,"MiB")
  else if n < 1099511627776 then (1073741824,"GiB") else (1099511627776,"TiB")

def sizeText (n : Nat) (align := false) : String := Id.run do
  let (d,unit) := unitPair n
  let digs := if d == 1 || n >= 100*d then 0 else if n >= 10*d then 1 else if n > d then 2 else 3
  return width (fixedRatio n d digs) 6 ++ " " ++ (if align then width unit 3 else unit)

def srcName (s : String) := if s == "-" then "/*stdin*\\" else s
def dstName (s : String) := if s == "-" then "/*stdout*\\" else s

def cSummary (src dst : String) (before after : Nat) : String :=
  let percent := if before == 0 then "" else width (fixedRatio (after*100) before 2) 6 ++ "% "
  nameWidth (srcName src) 20 ++ " :" ++ percent ++ "  (" ++ sizeText before ++ " => " ++ sizeText after ++ ", " ++ dstName dst ++ ") \n"

def dSummary (src : String) (after : Nat) : String :=
  nameWidth (srcName src) 20 ++ ": " ++ toString after ++ " bytes \n"

def manySummary (comp : Bool) (count before after : Nat) : String :=
  if comp then
    let pct := if before == 0 then "" else fixedRatio (after*100) before 2 ++ "% "
    width (toString count) 3 ++ " files compressed : " ++ pct ++ "(" ++ sizeText before true ++ " => " ++ sizeText after true ++ ")\n"
  else toString count ++ " files decompressed : " ++ width (toString after) 6 ++ " bytes total \n"

def suffix (o : Options) : String :=
  match o.format with
  | "gzip" => ".gz" | "xz" => ".xz" | "lzma" => ".lzma" | _ => ".zst"

def stripped (src : String) : Option String := Id.run do
  for (ext,tailStr) in [(".zst",""),(".zstd",""),(".tzst",".tar"),(".gz",""),(".tgz",".tar"),(".xz",""),(".lzma",""),(".txz",".tar")] do
    if src.endsWith ext && src.length > ext.length then return some ((src.dropEnd ext.length).toString ++ tailStr)
  return none

def compressedName (s : String) := ([".7z",".aac",".ace",".alac",".apk",".arj",".asf",".avi",".avif",".br",".bz2",".cab",".chm",".cr2",".dmg",".docx",".epub",".flac",".flv",".gif",".gifv",".gz",".iso",".jar",".jpeg",".jpg",".jxl",".lz",".lz4",".lzh",".lzma",".m4a",".m4v",".mkv",".mov",".mp2",".mp3",".mp4",".mpeg",".mpg",".msi",".odp",".ods",".odt",".ogg",".ogv",".png",".pptx",".qt",".rar",".s7z",".svgz",".swf",".tbz2",".tgz",".tlz",".txz",".vob",".war",".webm",".webp",".wma",".wmv",".woff",".woff2",".xlsx",".xpi",".xz",".zip",".zipx",".zoo",".zst",".tzst"] : List String).any fun e => s.endsWith e

def outputName (o : Options) (src : String) : Except String String := do
  if o.mode == "test" then return "/dev/null"
  if o.stdout then return "-"
  if let some dest := o.output then return dest
  if src == "-" then return "-"
  let name ← if o.mode == "decompress" then
    match stripped src with
    | some v => pure v
    | none => throw ("zstd: " ++ src ++ ": unknown suffix (.zst/.tzst/.gz/.tgz/.lzma/.xz/.txz expected). Can't derive the output file name. Specify it with -o dstFileName. Ignoring.\n")
    else pure (src ++ suffix o)
  let some dir := o.outDir | return name
  let base := if dir.endsWith "/" then dir else dir ++ "/"
  let parts := name.splitOn "/"
  if !o.mirror then return base ++ (parts.getLast?.getD "")
  if parts.contains ".." then throw ("zstd: --output-dir-mirror cannot compress '" ++ src ++ "' into '" ++ dir ++ "' \n")
  return base ++ String.intercalate "/" (parts.filter fun p => !p.isEmpty && p != ".")

def optArg (args : List String) (key : String) : Option String := Id.run do
  let mut take := false
  let mut ans := none
  for a in args do
    if a == "--" then break
    if take then ans := some a; take := false
    else if a == key then take := true
    else if a.startsWith (key ++ "=") then ans := some (a.drop (key.length+1)).toString
  return ans

end Ztool.Display
