import Ztool.Types
import Ztool.LzRange
import Ztool.LzPayload
import Ztool.LzCheck
import Ztool.LzFilters
namespace Ztool.Lzma

open Ztool.Types Ztool.LzRange Ztool.LzPayload

private def preset (o : Options) : Nat := min 9 o.level.toNat
private def dictLog (level : Nat) : Nat := (#[18,20,21,22,22,23,23,24,25,26] : Array Nat)[level]?.getD 22
private def dictOfProp (b : Nat) := if b = 40 then 0xffffffff else (2 + b%2) <<< (11+b/2)
private def octet (s : Data) (i : Nat) := (s[i]?.getD 0).toNat
private def bePair (n : Nat) : Data := #[UInt8.ofNat (n >>> 8), UInt8.ofNat n]
private def readPair (src : Data) (i : Nat) := (octet src i <<< 8) + octet src (i+1)
private def xzMagic : Data := #[0xfd,0x37,0x7a,0x58,0x5a,0]
private def pad4 (a : Data) : Data := a ++ Array.replicate ((4-a.size%4)%4) 0
private def withCrc (a : Data) : Data := a ++ leBytes (Ztool.LzCheck.crc32 a) 4

private def vli (n : Nat) : Data := Id.run do
  let mut v := n
  let mut out := #[]
  for _ in [:9] do
    if v < 128 then return out.push (UInt8.ofNat v)
    out := out.push (UInt8.ofNat (128 + v%128))
    v := v >>> 7
  return out

private def getVli (src : Data) (pos stop : Nat) : Except String (Nat × Nat) := do
  let mut v := 0
  for j in [:9] do
    let i := pos + j
    if i ≥ stop then throw "truncated XZ header integer"
    let b := octet src i
    v := v + ((b%128) <<< (7*j))
    if b < 128 then
      if j > 0 && b = 0 then throw "noncanonical XZ header integer"
      return (v, i+1)
  throw "oversized XZ header integer"

private def supportedCheck (id : Nat) : Bool := id == 0 || id == 1 || id == 4 || id == 10

private def checkBytes (id : Nat) (src : Data) : Data :=
  match id with
  | 1 => leBytes (Ztool.LzCheck.crc32 src) 4
  | 4 => leBytes (Ztool.LzCheck.crc64 src) 8
  | 10 => Ztool.LzCheck.sha256 src
  | _ => #[]

private def mkIndex (count : Nat) (sizes : Data) : Data :=
  withCrc (pad4 (#[0] ++ vli count ++ sizes))

private def mkFooter (flags : Data) (indexSize : Nat) : Data :=
  let body := leBytes (indexSize/4 - 1) 4 ++ flags
  leBytes (Ztool.LzCheck.crc32 body) 4 ++ body ++ #[0x59,0x5a]

private def encodeLzma2 (src : Data) (level dict : Nat) : Data := Id.run do
  let links := matchLinks src
  let mut out := #[]
  let mut pos := 0
  for _ in [:src.size] do
    if pos ≥ src.size then break
    let (pack, next) := encodePiece src links pos (min src.size (pos+0x200000)) level dict false
    let size := next-pos
    if pack.size+2 < size && pack.size ≤ 65536 then
      out := out.push (UInt8.ofNat (0xe0 + ((size-1) >>> 16)))
      out := out ++ bePair (size-1) ++ bePair (pack.size-1) ++ #[0x5d] ++ pack
    else
      let mut q := pos
      for _ in [:(size+65535)/65536] do
        let lim := min next (q+65536)
        out := out.push (if q = 0 then 1 else 2)
        out := out ++ bePair (lim-q-1) ++ src.extract q lim
        q := lim
    pos := next
  return out.push 0

def encode (o : Options) (src : Data) : Data := Id.run do
  let level := preset o
  let logD := dictLog level
  let dict := 1 <<< logD
  if o.format == "lzma" then
    let (pack, _) := encodePiece src (matchLinks src) 0 src.size level dict true
    return #[0x5d] ++ leBytes dict 4 ++ Array.replicate 8 255 ++ pack
  let id := if o.check then 4 else 0
  let flags : Data := #[0,UInt8.ofNat id]
  let mut out := xzMagic ++ withCrc flags
  let mut records := #[]
  if src.size > 0 then
    let header := withCrc #[2,0,33,1,UInt8.ofNat (2*(logD-12)),0,0,0]
    let body := encodeLzma2 src level dict
    let check := checkBytes id src
    records := vli (header.size+body.size+check.size) ++ vli src.size
    out := out ++ header ++ pad4 body ++ check
  let idx := mkIndex (if src.size = 0 then 0 else 1) records
  return out ++ idx ++ mkFooter flags idx.size

private def decodeAlone (src : Data) : Except String Data := do
  if src.size < 18 then throw "truncated LZMA-Alone stream"
  let some p := parseProps (octet src 0) | throw "invalid LZMA properties"
  let dict := max 4096 (getLE src 1 4)
  let size := getLE src 5 8
  let target := if size = 0xffffffffffffffff then none else some size
  let reader ← initReader src 13 src.size (initModels p)
  let (out, _, _) ← decodePiece p dict 0 target true #[] {} reader
  return out

private def decodeLzma2 (src : Data) (start stop dict : Nat) : Except String (Data × Nat) := do
  let mut pos := start
  let mut out := #[]
  let mut origin := 0
  let mut ready := false
  let mut props : Option Props := none
  let mut models : Models := #[]
  let mut hist : History := {}
  for _ in [start:stop] do
    if pos ≥ stop then break
    let ctrl := octet src pos
    pos := pos+1
    if ctrl = 0 then return (out, pos)
    if ctrl = 1 || ctrl ≥ 224 then
      ready := true
      origin := out.size
      props := none
    if !ready then throw "missing LZMA2 dictionary reset"
    if pos+2 > stop then throw "truncated LZMA2 chunk"
    let lo := readPair src pos
    pos := pos+2
    if ctrl < 128 then
      if ctrl > 2 then throw "reserved LZMA2 control byte"
      let endPos := pos + lo + 1
      if endPos > stop then throw "truncated LZMA2 stored chunk"
      out := out ++ src.extract pos endPos
      pos := endPos
    else
      if pos+2 > stop then throw "truncated LZMA2 compressed length"
      let size := ((ctrl%32) <<< 16) + lo + 1
      let packed := readPair src pos + 1
      pos := pos+2
      if ctrl ≥ 192 then
        if pos ≥ stop then throw "truncated LZMA2 properties"
        props := parseProps (octet src pos)
        pos := pos+1
      let some p := props | throw "missing or invalid LZMA2 properties"
      if p.lc+p.lp > 4 then throw "invalid LZMA2 literal context"
      if ctrl ≥ 160 then
        models := initModels p
        hist := {}
      let endPos := pos+packed
      if endPos > stop then throw "truncated LZMA2 compressed data"
      let rd ← initReader src pos endPos models
      let (data,h,r) ← decodePiece p dict origin (some (out.size+size)) false out hist rd
      out := data
      hist := h
      models := r.model
      pos := endPos
  throw "missing LZMA2 end byte"

private def decodeBlock (src : Data) (start checkID : Nat) : Except String (Data × Nat × Nat) := do
  let hdrSize := 4*(octet src start+1)
  let hdrEnd := start + hdrSize
  let stop := hdrEnd - 4
  if hdrSize < 8 || hdrEnd > src.size then throw "invalid XZ block header size"
  if getLE src stop 4 != Ztool.LzCheck.crc32 (src.extract start stop) then
    throw "invalid XZ block header CRC"
  let flags := octet src (start+1)
  if flags &&& 60 != 0 then throw "reserved XZ block flags"
  let mut pos := start+2
  let mut cSize : Option Nat := none
  let mut uSize : Option Nat := none
  if flags &&& 64 != 0 then
    let (n, next) ← getVli src pos stop
    if n = 0 || hdrEnd+n > src.size then throw "invalid XZ compressed size"
    cSize := some n
    pos := next
  if flags &&& 128 != 0 then
    let (n, next) ← getVli src pos stop
    uSize := some n
    pos := next
  let mut chain : List Ztool.LzFilters.Filter := []
  let mut dict := 0
  let preCount := flags%4
  for i in [:preCount+1] do
    let (id, next) ← getVli src pos stop
    let (len, body) ← getVli src next stop
    if body+len > stop then throw "truncated XZ filter properties"
    let v := octet src body
    if i = preCount then
      if id != 33 || len != 1 || v > 40 then throw "unsupported XZ compression filter"
      dict := dictOfProp v
    else
      let filter ← Ztool.LzFilters.parse id (src.extract body (body+len))
      chain := filter :: chain
    pos := body+len
  for j in [pos:stop] do
    if octet src j != 0 then throw "invalid XZ block header padding"
  let lim := cSize.map (hdrEnd+·) |>.getD src.size
  let (raw,next) ← decodeLzma2 src hdrEnd lim dict
  if cSize.any (· != next-hdrEnd) || uSize.any (· != raw.size) then
    throw "XZ block size mismatch"
  let plain := chain.foldl Ztool.LzFilters.inverse raw
  let pad := (4-(next-hdrEnd)%4)%4
  for j in [next:next+pad] do
    if octet src j != 0 then throw "invalid XZ block padding"
  let chk := checkBytes checkID plain
  let checkStart := next+pad
  let fin := checkStart+chk.size
  if fin > src.size || src.extract checkStart fin != chk then throw "invalid XZ data check"
  return (plain, fin, next-start+chk.size)

private def decodeStream (src : Data) (start : Nat) : Except String (Data × Nat) := do
  if start+12 > src.size || src.extract start (start+6) != xzMagic then throw "invalid XZ header"
  let flags := src.extract (start+6) (start+8)
  let checkID := octet flags 1
  if flags[0]! != 0 || !supportedCheck checkID then throw "unsupported XZ flags or check"
  if getLE src (start+8) 4 != Ztool.LzCheck.crc32 flags then throw "invalid XZ header CRC"
  let mut pos := start+12
  let mut out := #[]
  let mut recs := #[]
  let mut count := 0
  for _ in [:src.size-start] do
    if pos ≥ src.size then break
    if octet src pos = 0 then
      -- The canonical encoding is unique: reconstruct the Index from
      -- observed block sizes, checking its VLIs, padding and CRC together.
      let idx := mkIndex count recs
      let footer := mkFooter flags idx.size
      let foot := pos+idx.size
      if src.extract pos foot != idx then throw "XZ index does not describe the blocks"
      if src.extract foot (foot+12) != footer then throw "invalid XZ footer"
      return (out, foot+12)
    let (data,next,unpadded) ← decodeBlock src pos checkID
    out := out ++ data
    recs := recs ++ vli unpadded ++ vli data.size
    count := count+1
    pos := next
  throw "truncated XZ stream"

private def decodeXz (src : Data) : Except String Data := do
  let mut pos := 0
  let mut out := #[]
  for _ in [:src.size/4+1] do
    let (data,next) ← decodeStream src pos
    out := out ++ data
    pos := next
    for i in [next:src.size] do
      if octet src i != 0 then break
      pos := i+1
    if (pos-next)%4 != 0 then throw "invalid XZ stream padding"
    if pos = src.size then return out
  throw "invalid XZ stream sequence"

def decode (format : String) (src : Data) : Except String Data :=
  if format == "xz" then decodeXz src
  else if format == "lzma" then decodeAlone src
  else if format == "auto" then
    if src.extract 0 6 == xzMagic then decodeXz src else decodeAlone src
  else .error "unknown LZMA container"


def decodeMember (format : String) (src : Data) (pos : Nat) : Except String (Data × Nat) := do
  if format == "xz" then return ← decodeStream src pos
  if pos+18 > src.size then throw "truncated LZMA-Alone stream"
  let some p := parseProps (octet src pos) | throw "invalid LZMA properties"
  let dict := max 4096 (getLE src (pos+1) 4)
  let sz := getLE src (pos+5) 8
  let target := if sz == 0xffffffffffffffff then none else some sz
  let reader ← initReader src (pos+13) src.size (initModels p)
  let (out, _, rd) ← decodePiece p dict 0 target true #[] {} reader
  return (out,rd.pos)

end Ztool.Lzma
