import LojitaCtx.Posix.Types
import Seven.Types
import Seven.Lz
import Seven.Filters
import Seven.Stream
namespace Seven.Xz
open LojitaCtx.Posix Seven.Types

private def part (a : Array UInt8) (p n : Nat) := (a.extract p (p+n)).toList
private def round4 (n : Nat) := (n+3)/4*4
private def byte (a : Array UInt8) (p : Nat) := (a[p]?.getD (0 : UInt8)).toNat
private def crcOK (a : Array UInt8) (p n : Nat) :=
  p+n+4 ≤ a.size && crc32 (part a p n) == getLE a (p+n) 4

private def integritySize (id : Nat) := if id == 0 then 0 else 4 <<< ((id-1)/3)
private def integrityName (id : Nat) := match id with
  | 0 => "NoCheck" | 1 => "CRC32" | 4 => "CRC64" | 10 => "SHA256" | x => "Check-" ++ toString x

private structure Filter where
  id : Nat
  props : Bytes
  deriving Inhabited

private def filterText (f : Filter) : String :=
  match f.id with
  | 3 => "Delta:" ++ toString ((f.props.headD 0).toNat+1)
  | 4 => "x86" | 5 => "PPC" | 6 => "IA64" | 7 => "ARM" | 8 => "ARMT" | 9 => "SPARC"
  | 10 => "ARM64" | 11 => "RISCV"
  | 33 => "LZMA2:" ++ Seven.Stream.dictText (Seven.Stream.dictSize (f.props.headD 0).toNat)
  | x => "Filter-" ++ toString x

private def wantedFilter (o : Options) : Option Filter := do
  let text ← o.val? "-mf="
  match text.toLower.splitOn ":" with
  | ["x86"] | ["bcj"] => return ⟨4,[]⟩
  | ["arm"] => return ⟨7,[]⟩
  | ["delta"] => return ⟨3,[0]⟩
  | ["delta",d] =>
    let dist ← d.toNat?
    if dist < 1 || dist > 256 then none else return ⟨3,[(dist-1).toUInt8]⟩
  | _ => none

private def levelOptions (o : Options) : Options :=
  match o.val? "-mx" with
  | some v => if v.startsWith "=" then {o with switches := o.switches ++ ["-mx" ++ (v.drop 1).toString]} else o
  | none => o

/-- Keep the original unfiltered writer; only construct a different block header
    when the requested prefilter was actually applied. Checks cover original bytes. -/
def encode (e : Entry) (o : Options) : Bytes := Id.run do
  let o := levelOptions o
  let some f := wantedFilter o | return Seven.Stream.xzEncode e o
  let .ok filtered := Seven.Filters.convert f.id f.props e.data true | return Seven.Stream.xzEncode e o
  let id := if o.has "-mcrc=64" then 4 else if o.has "-mcrc=sha256" then 10 else if o.has "-mcrc=0" then 0 else 1
  let flags := [0,id.toUInt8]
  let pre := Seven.Stream.xzSig ++ Seven.Stream.plusCrc flags
  let packed := Seven.Lz.encode filtered true
  let si := (o.val? "-si").isSome
  let level := ((o.val? "-mx").bind String.toNat?).getD 5
  let u := e.data.length
  let prop := if si then (if level >= 9 then 30 else if level <= 3 then 20 else 26) else
    (List.range 41 |>.find? (fun p => Seven.Stream.dictSize p >= u)).getD 40
  let mid := [if si then 193 else 1] ++ (if si then Seven.Stream.vli packed.length ++ Seven.Stream.vli u else []) ++
    Seven.Stream.vli f.id ++ Seven.Stream.vli f.props.length ++ f.props ++ [33,1,prop.toUInt8]
  let hdr := Seven.Stream.plusCrc (Seven.Stream.pad4 ([UInt8.ofNat ((mid.length+4)/4)] ++ mid))
  let check := Seven.Stream.xzCheck id e.data
  let idx := Seven.Stream.plusCrc (Seven.Stream.pad4 ([0,1] ++ Seven.Stream.vli (hdr.length+packed.length+check.length) ++ Seven.Stream.vli u))
  let footer := le 4 (idx.length/4-1) ++ flags
  return pre ++ hdr ++ Seven.Stream.pad4 packed ++ check ++ idx ++ le 4 (crc32 footer) ++ footer ++ [89,90]

-- VLIs may use at most nine bytes, no redundant high zero group, and may
-- not borrow bytes from the next field area (not even a following CRC).
private def number (a : Array UInt8) (p stop : Nat) (short := "Headers Error") : Except String (Nat × Nat) := do
  if p ≥ stop then throw short
  let (x,q) ← Seven.Stream.readVli a p
  if q > stop then throw short
  if q > p+1 && byte a (q-1) == 0 then throw "Headers Error"
  return (x,q)

private structure Header where
  len : Nat
  comp : Option Nat
  uncomp : Option Nat
  filters : List Filter

private def blockHeader (a : Array UInt8) (pos stop : Nat) (short := "Headers Error") : Except String Header := do
  let h := 4*(byte a pos+1)
  if pos+h > stop then throw short
  if h < 8 || !crcOK a pos (h-4) then throw "Headers Error"
  let lim := pos+h-4
  let flags := byte a (pos+1)
  if flags &&& 60 != 0 then throw "Headers Error"
  let mut q := pos+2
  let mut c := none
  let mut u := none
  if flags.testBit 6 then
    let (v,r) ← number a q lim
    if v == 0 then throw "Headers Error"
    c := some v
    q := r
  if flags.testBit 7 then
    let (v,r) ← number a q lim
    u := some v
    q := r
  let mut fs := #[]
  for _ in [:flags%4+1] do
    let (id,r) ← number a q lim
    let (sz,r') ← number a r lim
    if r'+sz > lim then throw "Headers Error"
    let pr := part a r' sz
    if id == 33 && (sz != 1 || (pr.headD 0) > 40) then throw "Headers Error"
    if id == 3 && sz != 1 then throw "Headers Error"
    if id ≥ 4 && id ≤ 11 && sz != 0 && sz != 4 then throw "Headers Error"
    fs := fs.push (Filter.mk id pr)
    q := r'+sz
  if !(a.extract q lim).all (· == 0) then throw "Headers Error"
  return ⟨h,c,u,fs.toList⟩

private structure Block where
  filters : List Filter
  dataPos : Nat
  packed : Nat
  size : Nat

private structure Info where
  start : Nat
  checkId : Nat
  blocks : Array Block

private def streamHeader (a : Array UInt8) (pos : Nat) : Except String Nat := do
  if pos+12 > a.size then throw "Unexpected end of data"
  let id := byte a (pos+7)
  if part a pos 6 != Seven.Stream.xzSig || byte a (pos+6) != 0 || id > 15 || !crcOK a (pos+6) 2 then
    throw "Headers Error"
  return id

-- Work backwards from a footer. The index gives the exact extent of each
-- block even when the header omits sizes, or a decompressor is unavailable.
private def streamEnding (a : Array UInt8) (edge : Nat) : Except String Info := do
  if edge < 32 || edge > a.size || edge%4 != 0 || part a (edge-2) 2 != [89,90] then throw "Headers Error"
  let foot := edge-12
  let flags := foot+8
  let id := byte a (flags+1)
  if getLE a foot 4 != crc32 (part a (foot+4) 6) || id > 15 || byte a flags != 0 then throw "Headers Error"
  let idxSize := (getLE a (foot+4) 4+1)*4
  if idxSize < 8 || idxSize+12 > foot then throw "Headers Error"
  let idx := foot-idxSize
  let lim := foot-4
  if byte a idx != 0 || !crcOK a idx (idxSize-4) then throw "Headers Error"
  let (count,r) ← number a (idx+1) lim
  if count > (lim-r)/2 then throw "Headers Error"
  let mut q := r
  let mut recs := #[]
  let mut blocksLen := 0
  for _ in [:count] do
    let (unp,r₂) ← number a q lim
    let (u,r₃) ← number a r₂ lim
    if unp < 9 then throw "Headers Error"
    blocksLen := blocksLen+round4 unp
    if blocksLen+12 > idx then throw "Headers Error"
    recs := recs.push (unp,u)
    q := r₃
  if lim-q > 3 || !(a.extract q lim).all (· == 0) then throw "Headers Error"
  let start := idx-blocksLen-12
  if (← streamHeader a start) != id then throw "Headers Error"
  let ckLen := integritySize id
  let mut pos := start+12
  let mut blocks := #[]
  for (unp,u) in recs do
    let h ← blockHeader a pos (pos+unp)
    if h.len+ckLen ≥ unp then throw "Headers Error"
    let plen := unp-h.len-ckLen
    let dataPos := pos+h.len
    if h.comp.any (· != plen) || h.uncomp.any (· != u) then throw "Headers Error"
    if !(a.extract (dataPos+plen) (dataPos+round4 plen)).all (· == 0) then throw "Headers Error"
    blocks := blocks.push (Block.mk h.filters dataPos plen u)
    pos := pos+round4 unp
  return ⟨start,id,blocks⟩

private def trimZeros (a : Array UInt8) (stop : Nat) : Nat := Id.run do
  let mut endPos := stop
  for _ in [:stop] do
    if byte a (endPos-1) != 0 then break
    endPos := endPos-1
  return endPos

private def gather (a : Array UInt8) : Nat → Nat → List Info → Except String (List Info)
  | _, 0, acc => pure acc
  | 0, _, _ => throw "Headers Error"
  | fuel+1, sz, acc => do
    let edge := trimZeros a sz
    if (sz-edge)%4 != 0 then throw "Headers Error"
    let s ← streamEnding a edge
    gather a fuel s.start (s :: acc)

-- Measure LZMA2 chunks (no range decoding). The terminator must coincide
-- with the indexed compressed extent and the sum of chunk sizes must match.
private def measure (a : Array UInt8) (lim : Nat) : Nat → Nat → Nat → Except String (Nat × Nat)
  | 0, _, _ => throw "Data Error"
  | fuel+1, p, u => do
    if p ≥ lim then throw "Unexpected end of data"
    let ctl := byte a p
    if ctl == 0 then return (p+1,u)
    if ctl > 2 && ctl < 128 then throw "Data Error"
    let h := if ctl < 128 then 3 else if ctl < 192 then 5 else 6
    if p+h > lim then throw "Unexpected end of data"
    let n := 256*byte a (p+1)+byte a (p+2)+1
    let (pk,raw) := if ctl < 128 then (n,n) else
      (256*byte a (p+3)+byte a (p+4)+1, (ctl%32)*65536+n)
    if p+h+pk > lim then throw "Unexpected end of data"
    measure a lim fuel (p+h+pk) (u+raw)

private def inflate (a : Array UInt8) (b : Block) : Except String Bytes := do
  let final :: earlier := b.filters.reverse | throw "Unsupported Method"
  if final.id != 33 then throw "Unsupported Method"
  let .ok (endPos,n) := measure a (b.dataPos+b.packed) (b.packed+1) b.dataPos 0 | throw "Data Error"
  if endPos != b.dataPos+b.packed || n != b.size then throw "Data Error"
  let .ok raw := Seven.Lz.decode (part a b.dataPos b.packed) final.props b.size true | throw "Data Error"
  if raw.length != b.size then throw "Data Error"
  let mut out := raw
  for f in earlier do
    let .ok x := Seven.Filters.convert f.id f.props out false | throw "Unsupported Method"
    out := x
  if out.length != b.size then throw "Data Error"
  return out

private def itemName (s : String) : String :=
  let base := (s.splitOn "/").getLast?.getD s
  if base.toLower.endsWith ".txz" then (base.dropEnd 4).toString ++ ".tar"
  else match (base.splitOn ".").reverse with
  | _ :: h :: t => String.intercalate "." (h :: t).reverse
  | _ => base ++ "~"

private def unique (xs : List String) (s : String) := if xs.contains s then xs else xs ++ [s]
private def chainText (fs : List Filter) := String.intercalate " " (fs.map filterText)

private def archive (name : String) (o : Options) (a : Array UInt8) (ss : List Info) : Archive := Id.run do
  let mut data := #[]
  let mut methods := []
  let mut checks := []
  let mut count := 0
  let mut size := 0
  let mut cluster := 0
  let mut err := ""
  for s in ss do
    checks := unique checks (integrityName s.checkId)
    for b in s.blocks do
      methods := unique methods (chainText b.filters)
      count := count+1
      size := size+b.size
      cluster := max cluster b.size
      if o.cmd != "l" && err == "" then
        if size > 2^28 then err := "Data Error"
        else if !([0,1,4,10].contains s.checkId) then err := "Unsupported Method"
        else match inflate a b with
          | .error why => err := why
          | .ok raw =>
            data := data ++ raw.toArray
            let check := part a (b.dataPos+round4 b.packed) (integritySize s.checkId)
            if Seven.Stream.xzCheck s.checkId raw != check then err := "CRC Failed"
  let meth := String.intercalate " " (methods ++ (if count == 0 then [] else checks))
  let si := (o.val? "-si").isSome
  let props := if si then [] else
    [("Method",meth),("Streams",toString ss.length),("Blocks",toString count)] ++
      (if count > 1 then [("Cluster Size",toString cluster)] else [])
  let ep := if si then [("Size",""),("Packed Size",""),("Method","")] else [("Method",meth)]
  let e : Entry := {name := itemName name, data := data.toList, size, packed := some a.size, method := meth, props := ep, error := err}
  return {format := "xz", size := a.size, props, entries := [e]}

-- Only used when there is no closing YZ. Distinguish an actual short
-- stream from wrong footer magic, garbage after a stream, or bad padding.
private def prefixFooter (a : Array UInt8) (ckLen : Nat) : Nat → Nat → Except String Nat
  | 0, _ => throw "Headers Error"
  | fuel+1, pos => do
    if pos ≥ a.size then throw "Unexpected end of data"
    if byte a pos == 0 then
      let (count,r) ← number a (pos+1) a.size "Unexpected end of data"
      let mut q := r
      for _ in [:count] do
        let (_,r₂) ← number a q a.size "Unexpected end of data"
        let (_,r₃) ← number a r₂ a.size "Unexpected end of data"
        q := r₃
      let endIdx := pos+round4 (q-pos)+4
      if endIdx > a.size then throw "Unexpected end of data"
      if !(a.extract q (endIdx-4)).all (· == 0) || !crcOK a pos (endIdx-pos-4) then throw "Headers Error"
      if endIdx+12 > a.size then throw "Unexpected end of data"
      return endIdx+12
    let h ← blockHeader a pos a.size "Unexpected end of data"
    let p := pos+h.len
    let n ← match h.comp with
      | some v => pure v
      | none => do
        if h.filters.getLast?.map (·.id) != some 33 then throw "Unsupported Method"
        let (q,_) ← measure a a.size (a.size-p+1) p 0
        pure (q-p)
    if p+round4 n+ckLen > a.size then throw "Unexpected end of data"
    if !(a.extract (p+n) (p+round4 n)).all (· == 0) then throw "Headers Error"
    prefixFooter a ckLen fuel (p+round4 n+ckLen)

private def shortArchive (name meth : String) (sz : Nat) (o : Options) : Archive :=
  let e : Entry := {name := itemName name, props := [("Size",""),("Packed Size",""),("Method",if (o.val? "-si").isSome then "" else meth)],
                     error := if o.cmd == "l" then "" else "Unexpected end of data"}
  let noPhys := [("_noPhysical","+")]
  {format := "xz", size := sz, entries := [e], props := (if (o.val? "-si").isSome then [] else [("Method",meth)]) ++ noPhys}

private def shortStream (a : Array UInt8) (name : String) (o : Options) : Nat → Nat → Except String Archive
  | 0, _ => throw "Headers Error"
  | fuel+1, p => do
    let id ← streamHeader a p
    let pos := p+12
    let meth ← if pos < a.size && byte a pos != 0 then
        pure (chainText (← blockHeader a pos a.size "Unexpected end of data").filters)
      else pure ""
    match prefixFooter a (integritySize id) (a.size/4+1) pos with
    | .error "Unexpected end of data" => return shortArchive name meth a.size o
    | .error why => throw why
    | .ok edge =>
      let s ← streamEnding a edge
      if s.start != p then throw "Headers Error"
      let mut q := edge
      for _ in [:a.size-edge] do
        if byte a q != 0 then break
        q := q+1
      if (q-edge)%4 != 0 || part a q 6 != Seven.Stream.xzSig then throw "Headers Error"
      shortStream a name o fuel q

def decode (name : String) (bs : Bytes) (o : Options) : Except String Archive := do
  if bs.take 6 != Seven.Stream.xzSig then throw "Is not archive"
  let a := bs.toArray
  let _ ← streamHeader a 0
  let edge := trimZeros a a.size
  if edge ≥ 2 && part a (edge-2) 2 == [89,90] then
    let ss ← gather a (a.size/24+1) a.size []
    return archive name o a ss
  shortStream a name o (a.size/24+1) 0

end Seven.Xz
