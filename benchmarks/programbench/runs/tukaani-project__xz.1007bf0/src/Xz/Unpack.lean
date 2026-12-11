import Xz.Types
import Xz.Frame
namespace Xz.Unpack
open Xz.Types Xz.Frame

structure Result where
  data : Data := ByteArray.empty
  consumed : Nat := 0
  error : String := ""
  warnings : List String := []
  deriving Inhabited

def lzmaMagic (d : Data) : Bool :=
  let p := atN d 0
  let dict := readLE d 1 4
  let size := readLE d 5 8
  d.size >= 13 && p/45 <= 4 && p % 9 + (p/9)%5 <= 4
    && (dict == 0xffffffff || (List.range 32).any (fun n => dict == (1 <<< n) || dict == (3 <<< n)))
    && (size < 274877906944 || size == 0xffffffffffffffff)
def detect (c : Config) (d : Data) : String :=
  if c.format == "raw" then "raw"
  else if (c.format == "xz" || c.format == "auto") && d.extract 0 6 == magic then "xz"
  else if (c.format == "lzip" || c.format == "auto") && d.extract 0 4 == bytes "LZIP" then "lzip"
  else if (c.format == "lzma" || c.format == "auto") && lzmaMagic d then "lzma"
  else ""
def memText (n : Nat) : String :=
  if n < 1024 then s!"{n} B" else if n < 1048576 then s!"{n} B" else s!"{(n+1048575)/1048576} MiB"
def memMessage (c : Config) (need : Nat) :=
  "Memory usage limit reached\n/workspace/executable: " ++ s!"{(need+1048575)/1048576} MiB of memory is required. The limit is {memText c.memDec}."

def getField (d : Data) (pos len : Nat) : Except String Data :=
  if pos+len > d.size then .error eofMsg else .ok (d.extract pos (pos+len))
def eqField (d : Data) (pos : Nat) (target : Data) : Except String Unit :=
  if d.extract pos (pos+target.size) != target.extract 0 (d.size-pos) then .error failure
  else if pos+target.size > d.size then .error eofMsg else .ok ()
def checked (cc : Codec) (d : Data) (pos len : Nat) : Except String Data := do
  let b ← getField d pos len
  let v ← getField d (pos+len) 4
  if v != cc.check 1 b then throw failure
  return b
def checkLen (id : Nat) := if id == 0 then 0 else 4 <<< ((id-1)/3)

structure Hdr where
  size : Nat
  compressed : Option Nat
  plain : Option Nat
  fs : List Filter
  dict : Nat
def parseBlock (cc : Codec) (d : Data) (p : Nat) : Except String Hdr := do
  let size := (atN d p + 1)*4
  let h ← checked cc d p (size-4)
  let fl := atN h 1
  if fl &&& 0x3c != 0 then throw optionsMsg
  let nf := fl%4+1
  let (cs, j) ← if fl &&& 0x40 == 0 then pure (none,2) else do
    let (n,j) ← vget h 2 h.size
    if n == 0 then throw failure
    pure (some n,j)
  let (us, start) ← if fl &&& 0x80 == 0 then pure (none,j) else do
    let (n,j) ← vget h j h.size
    pure (some n,j)
  let mut q := start
  let mut fs := []
  let mut dict := 0
  for i in [:nf] do
    let (id,j) ← vget h q h.size
    let (n,b) ← vget h j h.size
    if b+n > h.size then throw failure
    let v := atN h b
    if i+1 == nf then
      if id != 33 || n != 1 || v > 40 then throw optionsMsg
      dict := dictForProp v
    else
      let some (name,_) := ids.find? (fun x => x.2 == id) | throw optionsMsg
      if id == 33 then throw optionsMsg
      if id == 3 then
        if n != 1 then throw optionsMsg
        fs := ⟨name,s!"dist={v+1}"⟩ :: fs
      else
        if n != 0 && n != 4 then throw optionsMsg
        fs := ⟨name,if n == 0 then "" else s!"start={readLE h b 4}"⟩ :: fs
    q := b+n
  if fs.any misaligned || !allZero (h.extract q h.size) then throw optionsMsg
  return ⟨size,cs,us,fs,dict⟩

def supported (id : Nat) := id == 0 || id == 1 || id == 4 || id == 10
def inflateBlocks (cc : Codec) (c : Config) (d : Data) (check : Nat) :
    Nat → Nat → Data → Nat → Data → Result
  | 0, p, _, _, out => ⟨out,p,eofMsg,[]⟩
  | fuel+1, p, recs, num, out => Id.run do
    if p >= d.size then return ⟨out,d.size,eofMsg,[]⟩
    if atN d p == 0 then
      let idx := withCRC cc (pad ((ByteArray.mk #[0]) ++ vl num ++ recs))
      let tail := little (idx.size/4-1) 4 ++ (ByteArray.mk #[0,asByte check])
      let foot := cc.check 1 tail ++ tail ++ (ByteArray.mk #[0x59,0x5a])
      let rest := idx ++ foot
      match eqField d p rest with
      | .error e => return ⟨out,min d.size (p+rest.size),e,[]⟩
      | .ok () => return ⟨out,p+rest.size,"",[]⟩
    match parseBlock cc d p with
    | .error e => return ⟨out,min d.size (p+(atN d p+1)*4),e,[]⟩
    | .ok h =>
      let start := p+h.size
      if c.memDec != 0 && c.memDec < h.dict+65592 then
        return ⟨out,start,memMessage c 1,[]⟩
      -- A single-threaded .xz block often omits its compressed size.
      -- Decode those blocks in-place; slicing the entire remaining file at
      -- every such header would copy a quadratic number of bytes.
      let (src,off) := match h.compressed with
        | none => (d,start)
        | some n => (d.extract start (start+n),0)
      match cc.dec2 {c with dictSize := h.dict} src off with
      | .error (e,raw) => return ⟨out ++ h.fs.foldl cc.inversePrefix raw, min d.size (start+src.size-off),
          if e == eofMsg && h.compressed == some src.size then failure else e,[]⟩
      | .ok (plain,used) =>
        let block := h.fs.foldl (fun a f => cc.transform false f a) plain
        let acc := out ++ block
        let stop := start+used
        if h.plain.any (· != block.size) || h.compressed.any (· != used) then return ⟨acc,stop,failure,[]⟩
        let pcheck := align4 stop
        if !allZero (d.extract stop pcheck) then return ⟨acc,stop,failure,[]⟩
        let next := pcheck+checkLen check
        if next > d.size then return ⟨acc,d.size,eofMsg,[]⟩
        if supported check && !c.ignoreCheck && d.extract pcheck next != cc.check check block then
          return ⟨acc,next,failure,[]⟩
        return inflateBlocks cc c d check fuel next (recs ++ vl (h.size+used+checkLen check) ++ vl block.size) (num+1) acc

def skipZero (d : Data) (p : Nat) : Nat := Id.run do
  for i in [p:d.size] do
    if atN d i != 0 then return i
  return d.size

def xzStreams (cc : Codec) (c : Config) (d : Data) : Nat → Nat → Data → List String → Result
  | 0,p,out,w => ⟨out,p,eofMsg,w⟩
  | k+1,p,out,w => Id.run do
    if d.size < p+12 then return ⟨out,d.size,eofMsg,w⟩
    if d.extract p (p+6) != magic then return ⟨out,p+12,failure,w⟩
    match checked cc d (p+6) 2 with
    | .error e => return ⟨out,p+12,e,w⟩
    | .ok flags =>
      let id := atN flags 1
      if atN flags 0 != 0 || id > 15 then return ⟨out,p+12,optionsMsg,w⟩
      let warns := if !supported id && !c.ignoreCheck then w ++ ["Unsupported type of integrity check; not verifying file integrity"] else w
      let r := inflateBlocks cc c d id (d.size/4+1) (p+12) ByteArray.empty 0 out
      if r.error != "" || c.singleStream then return {r with warnings := warns}
      let next := skipZero d r.consumed
      if (next-r.consumed)%4 != 0 then return ⟨r.data,next,failure,warns⟩
      if next == d.size then return ⟨r.data,next,"",warns⟩
      return xzStreams cc c d k next r.data warns

def lzipStreams (cc : Codec) (c : Config) (d : Data) : Nat → Nat → Data → Result
  | 0,p,out => ⟨out,p,eofMsg,[]⟩
  | k+1,p,out => Id.run do
    if d.size-p < 6 then return ⟨out,d.size,eofMsg,[]⟩
    let ver := atN d (p+4)
    let code := atN d (p+5)
    let full := 1 <<< (code%32)
    let dict := full-(code/32)*(full/16)
    if ver > 1 then return ⟨out,p+5,optionsMsg,[]⟩
    if dict < 4096 || dict > (1 <<< 29) then return ⟨out,p+6,failure,[]⟩
    let cfg := { c with lc := 3, lp := 0, pb := 2, dictSize := dict }
    if c.memDec != 0 && dict+65536 > c.memDec then return ⟨out,p+6,memMessage c (dict+65536),[]⟩
    match cc.dec1 cfg (d.extract (p+6) d.size) none with
    | .error (e,raw) => return ⟨out ++ raw,d.size,e,[]⟩
    | .ok (block,used) =>
      let acc := out ++ block
      let trailer := p+6+used
      let len := if ver == 1 then 20 else 12
      let stop := trailer+len
      if stop > d.size then return ⟨acc,d.size,eofMsg,[]⟩
      if ((!c.ignoreCheck && cc.check 1 block != d.extract trailer (trailer+4)) ||
        readLE d (trailer+4) 8 != block.size || (ver == 1 && readLE d (trailer+12) 8 != stop-p)) then
        return ⟨acc,stop,failure,[]⟩
      if c.singleStream || d.extract stop (stop+4) != bytes "LZIP" then return ⟨acc,stop,"",[]⟩
      return lzipStreams cc c d k stop acc

def unpack (cc : Codec) (c : Config) (d : Data) : Result := Id.run do
  let fmt := detect c d
  if fmt == "" then
    if c.mode == "decompress" && c.force && c.stdout then return ⟨d,d.size,"",[]⟩
    return ⟨ByteArray.empty,min d.size 13,formatMsg,[]⟩
  if fmt == "xz" then return xzStreams cc c d (d.size/12+1) 0 ByteArray.empty []
  if fmt == "lzip" then return lzipStreams cc c d (d.size/13+1) 0 ByteArray.empty
  let (cfg,start,exp) := if fmt == "lzma" then
    let props := atN d 0
    let n := readLE d 5 8
    ({c with lc := props%9, lp := props/9%5, pb := props/45, dictSize := max 4096 (readLE d 1 4)}, 13, if n == 0xffffffffffffffff then none else some n)
    else (c,0,none)
  if c.memDec != 0 && dictionary cfg + 65536 > c.memDec then
    return ⟨ByteArray.empty,start,memMessage c (dictionary cfg + 65536),[]⟩
  let src := if start == 0 then d else d.extract start d.size
  let fs := if fmt == "lzma" then [] else fsFor c
  let r := if fmt == "lzma" || (fs.getLast?.map Filter.name) == some "lzma1" then cc.dec1 cfg src exp else cc.dec2 cfg src 0
  match r with
  | .error (e,raw) => return ⟨fs.dropLast.reverse.foldl cc.inversePrefix raw,d.size,e,[]⟩
  | .ok (raw,used) =>
    let block := fs.dropLast.reverse.foldl (fun a f => cc.transform false f a) raw
    let err := if start+used < d.size && !c.singleStream then failure else ""
    return ⟨block,start+used,err,[]⟩

end Xz.Unpack
