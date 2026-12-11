import LojitaCtx.Posix.Types
import Seven.Types
import Seven.Match
import Seven.Cli
import Seven.HashCore
import Seven.Filters
import Seven.Lz
import Seven.Inflate
namespace Seven.Stream
open LojitaCtx.Posix Seven.Types Seven.Match

def bytesAt (a : Array UInt8) (i n : Nat) := (a.extract i (i+n)).toList
def defaultName (name : String) : String :=
  let file := fileName name
  let stem := String.intercalate "." (file.splitOn ".").dropLast
  if stem.isEmpty then if file.isEmpty then "[Content]" else file ++ "~"
  else if ["tgz","tbz","tbz2","txz","tpz"].contains (Seven.Cli.ext file) then stem ++ ".tar" else stem

def zeroTerm (a : Array UInt8) (p : Nat) : Bytes := ((a.extract p a.size).toList.takeWhile (· != 0))

def gzipEncode (deflate : Bytes → Nat → Bytes) (e : Entry) (o : Options) : Bytes := Id.run do
  let nm := if (o.val? "-si").isSome then (o.val? "-si").getD "" else fileName e.name
  let flags := if nm == "" || o.has "-mname=off" then 0 else 8
  let level := ((o.val? "-mx").bind (fun s => (s.replace "=" "").toNat?)).getD 5
  let body := deflate e.data (max 1 level)
  return [31,139,8,flags] ++ le 4 (e.mtimeNs / 1000000000) ++ [if level >= 7 then 2 else 4,3] ++
    (if flags == 0 then [] else b nm ++ [0]) ++ body ++ le 4 (crc32 e.data) ++ le 4 e.size

private def gzipHdr (a : Array UInt8) (off : Nat) : Except String (Nat × String × Nat × String) := do
  if off+10 > a.size || bytesAt a off 3 != [31,139,8] then throw "Is not archive"
  let flags := a[off+3]!.toNat
  if flags >= 32 then throw "Is not archive"
  let os := (["FAT","Amiga","VMS","Unix","VM/CMS","Atari","HPFS","Macintosh","Z-System","CP/M","TOPS-20","NTFS","QDOS","Acorn"][a[off+9]!.toNat]?).getD "Unknown"
  let mut p := off+10
  if flags &&& 4 != 0 then p := p+2+getLE a p 2
  let nm := if flags &&& 8 != 0 then zeroTerm a p else []
  if flags &&& 8 != 0 then p := p+nm.length+1
  if flags &&& 16 != 0 then p := p+(zeroTerm a p).length+1
  if flags &&& 2 != 0 then p := p+2
  if p > a.size then throw "Unexpected end of data"
  return (p,str nm,getLE a (off+4) 4,os)

def gzipBlocks (a : Array UInt8) : Nat → Nat → Array UInt8 → (Bytes × String)
  | 0,_,acc => (acc.toList,"Data Error")
  | n+1,off,acc => Id.run do
    if bytesAt a off 2 != [31,139] then return (acc.toList, "")
    let .ok (p,_,_,_) := gzipHdr a off | return (acc.toList,"Headers Error")
    match Seven.Inflate.runArray (a.extract p a.size) (some (2^28 - acc.size)) with
    | .error _ => return (acc.toList,"Data Error")
    | .ok (bs,k) =>
      let pos := p+k
      let all := acc ++ bs.toArray
      if pos+8 > a.size then return (all.toList,"Unexpected end of data")
      if getLE a pos 4 != crc32 bs then return (all.toList,"CRC Failed")
      if getLE a (pos+4) 4 != bs.length%2^32 then return (all.toList,"Data Error")
      return gzipBlocks a n (pos+8) all

def gzipDecode (name : String) (bs : Bytes) (o : Options) : Except String Archive := do
  let a := bs.toArray
  let (p,nm,tm,os) ← gzipHdr a 0
  let fromStdin := (o.val? "-si").isSome
  let (data,err) := if o.cmd == "l" then ([],"") else gzipBlocks a (a.size/10+1) 0 #[]
  let n := if o.cmd == "l" then getLE a (a.size-4) 4 else data.length
  let name := if nm.isEmpty then defaultName name else nm
  let props := [("Host OS",os)] ++ (if fromStdin then [("Size",""),("Packed Size",""),("CRC","")] else [])
  let e : Entry := { name, data, size:=n, error:=err, mtimeNs:= tm * 1000000000, packed:=some bs.length, crc:= some (getLE a (a.size-8) 4), props }
  return {format:="gzip", size:=bs.length, props:=[("Headers Size",toString p)], entries:=[e]}

def pad4 (xs : Bytes) := xs ++ List.replicate ((4-xs.length%4)%4) 0
def vli (n : Nat) : Bytes := Id.run do
  let mut out := #[]
  let mut n := n
  for _ in [:10] do
    if n < 128 then return (out.push n.toUInt8).toList
    out := out.push ((n%128 + 128).toUInt8)
    n := n/128
  return out.toList
def readVli (a : Array UInt8) (p : Nat) : Except String (Nat × Nat) := do
  let mut n := 0
  for i in [:9] do
    let some q := a[p+i]? | throw "Unexpected end of data"
    n := n ||| ((q.toNat % 128) <<< (i*7))
    if q<128 then return (n,p+i+1)
  throw "Headers Error"

def dictSize (p : Nat) := if p >= 40 then 2^32-1 else (2 + p%2) <<< (p/2+11)
def dictText (n : Nat) := if n.isPowerOfTwo then toString n.log2 else if n % (2^20) == 0 then toString (n/2^20) ++ "m" else toString (n/1024) ++ "k"
def xzSig : Bytes := [253,55,122,88,90,0]
def plusCrc (xs : Bytes) := xs ++ le 4 (crc32 xs)
def xzCheck (id : Nat) (bs : Bytes) :=
  if id == 1 then le 4 (crc32 bs) else if id == 4 then le 8 (Seven.HashCore.crc64Word bs.toArray).toNat
  else if id == 10 then Seven.HashCore.sha256 bs.toArray else []
def xzEncode (e : Entry) (o : Options) : Bytes := Id.run do
  let id := if o.has "-mcrc=64" then 4 else if o.has "-mcrc=0" then 0 else if o.has "-mcrc=SHA256" then 10 else 1
  let flags := [0,id.toUInt8]
  let pre := xzSig ++ plusCrc flags
  let packed := Seven.Lz.encode e.data true
  let si := (o.val? "-si").isSome
  let level := ((o.val? "-mx").bind String.toNat?).getD 5
  let prop := if si then (if level >= 9 then 30 else if level <= 3 then 20 else 26) else
    (List.range 41 |>.find? (fun p => dictSize p >= e.size)).getD 40
  let mid := [if si then 192 else 0] ++ (if si then vli packed.length ++ vli e.size else []) ++ [33,1,prop.toUInt8]
  let hLen := ((mid.length+4)/4)*4
  let hdr := plusCrc (pad4 ([UInt8.ofNat (hLen/4)] ++ mid))
  let check := xzCheck id e.data
  let idx := plusCrc (pad4 ([0,1] ++ vli (hdr.length+packed.length+check.length) ++ vli e.size))
  let footer := le 4 (idx.length/4-1) ++ flags
  return pre ++ hdr ++ pad4 packed ++ check ++ idx ++ le 4 (crc32 footer) ++ footer ++ [89,90]

def xzDecode (name : String) (bs : Bytes) (o : Options) : Except String Archive := do
  let a := bs.toArray
  if a.size < 24 || bs.take 6 != xzSig then throw "Is not archive"
  let sz := a.size
  if bytesAt a (sz-2) 2 != [89,90] then throw "Unexpected end of data"
  let id := a[7]!.toNat
  let checkLength := if id == 0 then 0 else 4 <<< ((id-1)/3)
  let ckName := ([(0,"NoCheck"),(1,"CRC32"),(4,"CRC64"),(10,"SHA256")].lookup id).getD ("Check-" ++ toString id)
  let idx := sz-12-((getLE a (sz-8) 4 + 1)*4)
  let (count,q) ← readVli a (idx+1)
  if idx < 12 || a[idx]! != 0 || count > a.size/4 then throw "Headers Error"
  let mut pos := 12
  let mut q := q
  let mut data := #[]
  let mut size := 0
  let mut meth := ""
  let mut err := ""
  for _ in [:count] do
    let (unp,q2) ← readVli a q
    let (uncomp,q3) ← readVli a q2
    q := q3
    if pos+unp > idx then throw "Headers Error"
    let hLen := ((getLE a pos 1)+1)*4
    let flags := getLE a (pos+1) 1
    let mut k := pos+2
    if flags &&& 64 != 0 then k := (← readVli a k).2
    if flags &&& 128 != 0 then k := (← readVli a k).2
    let mut prop := 0
    let mut filters := []
    for _ in [:(flags%4+1)] do
      let (f,r) ← readVli a k
      let (l,r') ← readVli a r
      if r'+l > pos+hLen then throw "Headers Error"
      filters := filters ++ [f]
      if f == 33 then prop := getLE a r' 1
      k := r'+l
    let plen := unp - hLen - checkLength
    meth := "LZMA2:" ++ dictText (dictSize prop) ++ " " ++ ckName
    if o.cmd != "l" && err == "" then
      if filters != [33] then err := "Unsupported Method"
      else if uncomp + data.size > 2^28 then err := "Data Error"
      else match Seven.Lz.decode (bytesAt a (pos+hLen) plen) [prop.toUInt8] uncomp true with
      | .ok out =>
        data := data ++ out.toArray
        if xzCheck id out != bytesAt a (pos+hLen+((plen+3)/4)*4) checkLength then err := "CRC Failed"
      | .error _ => err := "Data Error"
    pos := pos + (unp+3)/4*4
    size := size + uncomp
  let si := (o.val? "-si").isSome
  let props := if si then [] else [("Method",meth),("Streams","1"),("Blocks",toString count)]
  let ep := if si then [("Size",""),("Packed Size",""),("Method","")] else [("Method",meth)]
  let e : Entry := {name:=defaultName name, data:=data.toList, size, packed:=some sz, method:=meth, props:=ep, error:=err}
  return {format:="xz",size:=sz,props,entries:=[e]}

def lzmaDecode (name : String) (src : Bytes) (o : Options) (x86 := false) : Except String Archive := do
  let flag := if x86 then (src.headD 2).toNat else 0
  if flag > 1 then throw "Is not archive"
  let bs := if x86 then src.drop 1 else src
  let a := bs.toArray
  let n := getLE a 5 8
  if a.size < 13 || getLE a 0 1 >= 225 || (getLE a 1 4) == 0 then throw "Is not archive"
  let res := if o.cmd == "l" then .ok [] else Seven.Lz.decode (bs.drop 13) (bs.take 5) n false
  let res := if flag==1 then res.bind (fun xs => Seven.Filters.convert 4 [] xs false) else res
  let err := if res.isOk then "" else "Data Error"
  let data := res.toOption.getD []
  let method := (if flag==1 then "BCJ " else "") ++ "LZMA:" ++ dictText (getLE a 1 4)
  let size := if n == 2^64-1 then data.length else n
  let ep := (if n == 2^64-1 then [("Size","")] else []) ++ [("Packed Size",""),("Method",method)]
  return {format:=if x86 then "lzma86" else "lzma",size:=src.length,props:=[("Method",method)],entries:=[{name:=defaultName name,data,size,method,props:=ep,error:=err}]}

end Seven.Stream
