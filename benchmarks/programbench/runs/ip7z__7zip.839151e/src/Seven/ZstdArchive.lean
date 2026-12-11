import LojitaCtx.Posix.Types
import Seven.Types
import Seven.Zstd
namespace Seven.ZstdArchive
open LojitaCtx.Posix Seven.Types Seven.Zstd

def winLabel (n : Nat) : String := Id.run do
  for (d,u) in [(2^30,"GiB"),(2^20,"MiB"),(1024,"KiB")] do
    if n%d==0 then return toString (n/d) ++ u
  return toString n

def decode (name : String) (bs : Bytes) (o : Options) : Except String Archive := do
  let a := bs.toArray
  let stdin := (o.val? "-si").isSome
  let mut p := 0
  let mut skips := 0
  let mut skipLen := 0
  for _ in [:a.size/8+1] do
    if getLE a p 4 >>> 4 != 0x184d2a5 then break
    let n := getLE a (p+4) 4
    skips := skips+1
    skipLen := skipLen+n
    p := p+8+n
  let hasFrame := getLE a p 4 == 0xfd2fb528
  if !stdin && !hasFrame && skips==0 then throw "Is not archive"
  let d := getLE a (p+4) 1
  if !stdin && hasFrame && d &&& 8 != 0 then throw "Is not archive"
  let single := d &&& 32 != 0
  let di := p+5+(if single then 0 else 1)
  let w := if d%4 == 3 then 4 else d%4
  let did := getLE a di w
  let ha := if did == 0 || di+w>a.size then a else (List.range w).foldl (fun arr i => arr.set! (di+i) 0) a
  let hdr := if hasFrame then (frameHeader ha (p+4)).toOption else none
  let skipInfo := if skips==0 then "" else " skip-frames:" ++ toString skips ++ " skip-frames-size-total:" ++ toString skipLen
  let details := if stdin then " data-frames:0" else if let some h := hdr then
    (if did != 0 then " dictionary-ID:" ++ toString did else "") ++
    (if h.hasChecksum then " XXH64" else " NO-XXH64") ++
    (if single then " single-segments" else
      let wd := getLE a (p+5) 1
      " wnd-desc-log-MAX:" ++ toString (10+wd/8) ++ (if wd%8==0 then "" else "." ++ toString (wd%8))) ++
    " wnd-MAX:" ++ winLabel h.window ++ skipInfo ++
    (match h.contentSize with
     | some n => " content-size-frame-max:" ++ toString n ++ " content-size-total:" ++ toString n
     | none => " unknown-content-size")
    else if !hasFrame then " data-frames:0" ++ skipInfo else ""
  let parsed := !stdin && skips>0 && hdr.isSome
  let mut blocks := 0
  let mut q := hdr.map (·.next) |>.getD a.size
  for _ in [:a.size/3+1] do
    if q+3>a.size then break
    let bh := getLE a q 3
    blocks := blocks+1
    q := q+3+(if bh/2%4 == 1 then 1 else bh/8)
    if bh%2 == 1 then break
  let short := p>a.size || (hasFrame && hdr.isNone) || q>a.size || (hasFrame && blocks==0)
  let res := if o.cmd == "l" then (.ok ByteArray.empty : Except String ByteArray) else unpack a (2^26)
  let err := match res with
    | .ok _ => ""
    | .error s => if did != 0 then "Unsupported Method" else if short then "Unexpected end of data" else s
  let data := res.toOption.getD ByteArray.empty
  let hsize := hdr.bind (·.contentSize)
  let ep := if parsed then [] else [("Size",""),("Packed Size","")]
  let e : Entry := {name:=if stdin && name.isEmpty then "[Content]" else memberName name, size:=if parsed && o.cmd=="l" then hsize.getD 0 else data.size, data:=data.data.toList, packed:=if parsed then some a.size else none, props:=ep,error:=err}
  let props := (if parsed then [("Physical Size",toString a.size),("Streams","1"),("Blocks",toString blocks)] else []) ++
    [("Method",(if parsed then "parsed:" else "header-open-only:") ++ details)]
  return {format:="zstd",size:=a.size,props,entries:=[e]}

end Seven.ZstdArchive
