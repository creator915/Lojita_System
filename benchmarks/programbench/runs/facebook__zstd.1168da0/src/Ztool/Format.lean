import Ztool.Types
import Ztool.Display
import Ztool.Decode
import Ztool.Gzip
import Ztool.Lzma
namespace Ztool.Format
open Ztool.Types Ztool.Display

structure Transformed where
  bytes : Data := #[]
  code : UInt32 := 0
  err : String := ""
  passed : Bool := false

abbrev Encoder := Options → Data → Data → Bool → Data

def formatOf (src : Data) (p : Nat) :=
  let magic := getLE src p 4
  if src.size-p < 4 then "" else
  if magic == 0xfd2fb528 || magic/16 == 0x184d2a5 then "zstd"
  else if magic%65536 == 0x8b1f then "gzip"
  else if magic == 0x587a37fd then "xz"
  else if magic%65536 == 0x005d then "lzma"
  else if magic == 0x184d2204 then "lz4" else ""

structure FrameInfo where
  lastPos : Nat
  window : Nat
  headerEnd : Nat
  skipped : Bool := false

def frameInfo (d : Data) (p : Nat) : FrameInfo := Id.run do
  if getLE d p 4 / 16 == 0x184d2a5 then return ⟨p+8+getLE d (p+4) 4,0,p+8,true⟩
  let flag := getLE d (p+4) 1
  let one := flag &&& 32 != 0
  let w := getLE d (p+5) 1
  let sc := flag / 64
  let sn := if sc == 0 then (if one then 1 else 0) else 2^sc
  let i := p+5 + (if one then 0 else 1) + ((#[0,1,2,4] : Array Nat)[flag%4]?.getD 0)
  let base := 2^(10+w/8)
  let window := if one then getLE d i sn + (if sn == 2 then 256 else 0) else base*(8+w%8)/8
  let mut pos := i+sn
  for _ in [:(d.size-pos)/3+1] do
    let h := getLE d pos 3
    pos := pos+3 + (if h/2%4==1 then 1 else h/8)
    if h%2==1 then
      return ⟨pos+(if flag &&& 4 != 0 then 4 else 0),window,i+sn,false⟩
    if pos>=d.size then break
  return ⟨max pos (d.size+1),window,i+sn,false⟩

def rawPartial (d : Data) (head : Nat) : Data := Id.run do
  let mut pos := head
  let mut out := #[]
  for _ in [:(d.size-head)/3] do
    if pos+3 > d.size then break
    let h := getLE d pos 3
    if h/2%4 != 0 || h/8 > 131072 then break
    out := out ++ d.extract (pos+3) (pos+3+h/8)
    pos := pos+3+h/8
    if h%2==1 then break
  return out

def errLine (src msg : String) := "zstd: " ++ srcName src ++ ": " ++ msg ++ " \n"
def decLine (src msg : String) := srcName src ++ " : Decoding error (36) : " ++ msg ++ " \n"

def process (enc : Encoder) (o : Options) (data dict : Data) (src dest : String) (known : Bool) : Transformed := Id.run do
  if o.mode == "compress" then
    if src == "-" && (o.streamSize.getD 0) > 0 && o.streamSize != some data.size && o.format == "zstd" && !data.isEmpty then
      return {code := 11, err := "zstd: error 11 : Src size is incorrect \n"}
    if o.format == "gzip" && o.level < -1 then return {code := 71, err := "zstd: error 71 : " ++ errLine src "deflateInit2 error -2" ++ " \n"}
    let out := if o.format == "gzip" then Ztool.Gzip.encode (if o.level == -1 then {o with level := 6} else o) data
      else if o.format == "xz" || o.format == "lzma" then Ztool.Lzma.encode {o with check := true} data
      else enc (if o.level == 0 then {o with level := 3} else o) data dict (known || data.isEmpty || (o.streamSize.getD 0)>0)
    return {bytes := out}
  if data.size == 0 then return {code := 1, err := errLine src "unexpected end of file"}
  let mut pos := 0
  let mut out := #[]
  for _ in [:data.size/4+1] do
    if pos == data.size then break
    let fmt := formatOf data pos
    if fmt == "" then
      if o.passThrough.getD (o.force && dest == "-") then return {bytes := out ++ data.extract pos data.size, passed := true}
      return {bytes := out,code := 1, err := errLine src (if data.size-pos < 4 then "unknown header" else "unsupported format")}
    if fmt == "lz4" then return {bytes := out,code := 1,err := errLine src "lz4 file cannot be uncompressed (zstd compiled without HAVE_LZ4) -- ignored"}
    if fmt == "zstd" then
      let f := frameInfo data pos
      if f.lastPos <= pos then return {code := 1, err := decLine src "Data corruption detected"}
      let frame := data.extract pos (min data.size f.lastPos)
      match Ztool.Decode.decode o frame dict with
      | .ok b => out := out ++ b; pos := min data.size f.lastPos
      | .error e =>
        if e == "premature" || e == "read" then
          if !f.skipped then out := out ++ rawPartial data f.headerEnd
          return {bytes := out, code := 1, err := srcName src ++ " : Read error (39) : premature end \n"}
        let mut err := decLine src e
        let limit := if o.memLimit > 0 then o.memLimit else 1 <<< (min 42 (o.longLog.getD 27))
        if e == "Frame requires too much memory for decoding" && f.window > limit then
          err := err ++ srcName src ++ " : Window size larger than maximum : " ++ toString f.window ++ " > " ++ toString limit ++ " \n" ++ srcName src ++ " : Use --long=" ++ toString ((f.window-1).log2+1) ++ " or --memory=" ++ toString ((f.window+1048575)/1048576) ++ "MB \n"
        return {bytes := out, code := 1, err := err}
    else
      let chunk := data.extract pos data.size
      let r := if fmt == "gzip" then Ztool.Gzip.decodeMember data pos else Ztool.Lzma.decodeMember fmt data pos
      match r with
      | .ok (b, next) =>
        if next <= pos || next > data.size then return {bytes := out, code := 1, err := errLine src "unexpected end of file"}
        out := out ++ b
        pos := next
      | .error e =>
        let early := !(fmt == "gzip" && chunk[2]? != some 8) && ((e.toLower.contains "trunc") || (e.contains "end") || (fmt == "gzip" && chunk.size<10 && chunk[2]? == some 8) || (fmt != "gzip" && chunk.size<12))
        let msg := if fmt == "gzip" then (if early then "premature gz end" else "inflate error -3") else (if early then "premature lzma end" else "lzma error 9")
        return {bytes := out, code := 1, err := errLine src msg}
  return {bytes := out}

end Ztool.Format
