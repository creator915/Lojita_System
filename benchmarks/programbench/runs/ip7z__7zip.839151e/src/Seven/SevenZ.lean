import LojitaCtx.Posix.Types
import Seven.Types
import Seven.Lz
import Seven.Crypt
import Seven.ZipTime
import Seven.FilterSpec
import Seven.Deflate
import Seven.Inflate
import Seven.Bzip
namespace Seven.SevenZ
open LojitaCtx.Posix Seven.Types

abbrev Decoder := Bytes → Bytes → Nat → Bool → Except String Bytes
abbrev Encoder := Bytes → Bool → Bytes


abbrev Decrypter := String → Bytes → Bytes → Nat → Except String Bytes
abbrev Encrypter := String → Bytes → Bytes → Except String (Bytes × Bytes)

def unDash (s : String) : String := if s.startsWith "-" then (s.drop 1).toString else s

def opt (o : Options) (key : String) : Option String :=
  ((o.switches.map unDash).filter fun s => s.toLower.startsWith key).getLast? |>.map fun s =>
    let v := (s.drop key.length).toString
    if v.startsWith "=" then (v.drop 1).toString else v

def isOff (s : String) : Bool := ["off", "-", "0", "false"].contains s.toLower

-- Password switches are -p{password}: preserve case and every character in
-- the suffix, including a leading '='. A bare -p needs an interactive caller.
def passwordArg (o : Options) : Option String :=
  ((o.switches.map unDash).filter fun s => (s.take 1).toString.toLower == "p").getLast?
    |>.map (fun s => (s.drop 1).toString)

def passwordRequired := "Password is required for encrypted archive"
def badPasswordData := "Data Error in encrypted file. Wrong password?"
def badPasswordCRC := "CRC Failed in encrypted file. Wrong password?"
def badPasswordHeader := "Cannot open encrypted archive. Wrong password?"
def aesID : Nat := 0x06f10701

structure ReadCrypto where
  password : Option String := none
  decrypt : Decrypter := Seven.Crypt.sevenDecrypt

def magic : Bytes := [0x37, 0x7a, 0xbc, 0xaf, 0x27, 0x1c]
def epochTicks : Nat := 116444736000000000
def fromTicks (n : Nat) := (n - epochTicks) * 100
def toTicks (n : Nat) := epochTicks + n / 100

-- The cursor bounds all reads, including reads within a length-delimited property.
structure Cur where
  buf : Array UInt8
  pos : Nat := 0
  stop : Nat
  deriving Inhabited

abbrev ReadM := StateT Cur (Except String)
def onBuf (a : Array UInt8) (p : ReadM α) : Except String α := do
  let (x, _) ← p.run { buf := a, stop := a.size }
  return x

def remain : ReadM Nat := do
  let s ← get
  return s.stop - s.pos

def takeA (n : Nat) : ReadM (Array UInt8) := do
  let s ← get
  if n > s.stop - s.pos then throw "Unexpected end of header"
  set { s with pos := s.pos+n }
  return s.buf.extract s.pos (s.pos+n)

def byte : ReadM Nat := do
  let s ← get
  if s.pos ≥ s.stop then throw "Unexpected end of header"
  set { s with pos := s.pos+1 }
  return (s.buf[s.pos]?.getD 0).toNat

def word (w : Nat) : ReadM Nat := do
  let s ← get
  if w > s.stop - s.pos then throw "Unexpected end of header"
  set { s with pos := s.pos+w }
  return getLE s.buf s.pos w

def eat (tag : Nat) : ReadM Bool := do
  let s ← get
  if s.pos < s.stop && s.buf[s.pos]? == some (UInt8.ofNat tag) then
    set { s with pos := s.pos+1 }
    return true
  return false

def expect (tag : Nat) : ReadM Unit := do
  if (← byte) != tag then throw "Headers Error"

def number : ReadM Nat := do
  let b₀ ← byte
  for i in [:8] do
    let m := 128 >>> i
    if b₀ &&& m == 0 then
      return ((b₀ &&& (m-1)) <<< (8*i)) ||| (← word i)
  word 8

def num (v : Nat) : Bytes := Id.run do
  for i in [:8] do
    if v < 1 <<< (7*(i+1)) then
      let tag := 256 - (256 >>> i)
      return (UInt8.ofNat (tag ||| (v >>> (8*i)))) :: le i v
  return 255 :: le 8 v

def limited (n lim : Nat) : ReadM Nat := do
  if n > lim then throw "7z metadata limit exceeded"
  return n

def count : ReadM Nat := do limited (← number) 1000000

def bits (n : Nat) : ReadM (Array Bool) := do
  let a ← takeA ((n+7)/8)
  let mut r := #[]
  for i in [:n] do
    let b := (a[i/8]?.getD 0).toNat
    r := r.push (b &&& (128 >>> (i%8)) != 0)
  return r

def flags (n : Nat) : ReadM (Array Bool) := do
  if (← byte) == 0 then bits n else return Array.replicate n true

def readValues (f : Array Bool) (w : Nat) : ReadM (Array (Option Nat)) := do
  let mut a := #[]
  for defined in f do
    if defined then a := a.push (some (← word w)) else a := a.push none
  return a

def digests (n : Nat) : ReadM (Array (Option Nat)) := do
  readValues (← flags n) 4

def utf16name (s : String) : Bytes :=
  s.toList.flatMap (fun ch =>
    let n := ch.toNat
    if n < 0x10000 then le 2 n else
      let v := n - 0x10000
      le 2 (0xd800 + (v >>> 10)) ++ le 2 (0xdc00 + (v &&& 1023))) ++ [0, 0]

def readNames (n : Nat) : ReadM (Array String) := do
  let rem ← remain
  if rem % 2 != 0 || rem/2 < n then throw "Headers Error"
  let mut names := #[]
  let mut cs : List Char := []
  let mut hi : Option Nat := none
  for _ in [:rem/2] do
    let u ← word 2
    match hi with
    | some h =>
      if u ≥ 0xdc00 && u < 0xe000 then
        cs := Char.ofNat (0x10000 + (h-0xd800)*1024 + (u-0xdc00)) :: cs
        hi := none
        continue
      cs := Char.ofNat 0xfffd :: cs
      hi := none
    | none => pure ()
    if u == 0 then
      names := names.push (String.ofList cs.reverse)
      cs := []
    else if u ≥ 0xd800 && u < 0xdc00 then hi := some u
    else cs := Char.ofNat (if u ≥ 0xdc00 && u < 0xe000 then 0xfffd else u) :: cs
  if names.size != n || !cs.isEmpty || hi.isSome then throw "Headers Error"
  return names

structure Coder where
  idNum : Nat
  props : Bytes := []
  nIn : Nat := 1
  nOut : Nat := 1
  deriving Inhabited

structure Folder where
  coders : Array Coder
  nPacks : Nat
  nOut : Nat
  rootOut : Nat
  binds : Array (Nat × Nat) := #[]   -- (input index, output index)
  outSizes : Array Nat := #[]        -- indexed by global coder output, not by execution order
  size : Nat := 0
  crc : Option Nat := none
  subSizes : Array Nat := #[]
  subCRCs : Array (Option Nat) := #[]
  deriving Inhabited

structure Streams where
  offset : Nat := 0
  packed : Array Nat := #[]
  packCRCs : Array (Option Nat) := #[]
  folders : Array Folder := #[]
  deriving Inhabited

def readFolder : ReadM Folder := do
  let n ← limited (← number) 64
  if n == 0 then throw "Headers Error"
  let mut cs := #[]
  let mut ni := 0
  let mut no := 0
  for _ in [:n] do
    let f ← byte
    if f ≥ 64 || f % 16 == 0 then throw "Unsupported Method"
    let idNum := (← takeA (f%16)).foldl (fun v b => v*256 + b.toNat) 0
    let i ← if f &&& 16 != 0 then limited (← number) 64 else pure 1
    let o ← if f &&& 16 != 0 then limited (← number) 64 else pure 1
    if i == 0 || o == 0 then throw "Headers Error"
    let props ← if f &&& 32 != 0 then takeA (← number) else pure #[]
    cs := cs.push { idNum, props := props.toList, nIn := i, nOut := o }
    ni := ni+i
    no := no+o
  if no-1 ≥ ni then throw "Headers Error"
  let mut boundIn := Array.replicate ni false
  let mut boundOut := Array.replicate no false
  let mut binds := #[]
  for _ in [:no-1] do
    let i ← number
    let j ← number
    if boundIn[i]?.getD true || boundOut[j]?.getD true then throw "Headers Error"
    binds := binds.push (i,j)
    boundIn := boundIn.set! i true
    boundOut := boundOut.set! j true
  let np := ni-(no-1)
  if np > 1 then
    for _ in [:np] do
      let i ← number
      if boundIn[i]?.getD true then throw "Headers Error"
      boundIn := boundIn.set! i true
  return { coders := cs, binds, nPacks := np, nOut := no, rootOut := boundOut.toList.idxOf false }

-- External property values live in the additional-streams section, not in the property body.
def external (ext : Array (Array UInt8)) (p : ReadM α) : ReadM α := do
  if (← byte) == 0 then p else
    let idx ← number
    let some a := ext[idx]? | throw "Headers Error"
    match onBuf a p with
    | .ok x => return x
    | .error e => throw e

def readFolders (n : Nat) : ReadM (Array Folder) := do
  let mut fs := #[]
  for _ in [:n] do fs := fs.push (← readFolder)
  return fs

def readStreams (ext : Array (Array UInt8) := #[]) : ReadM Streams := do
  let mut r : Streams := {}
  if ← eat 6 then
    let pos ← number
    let n ← count
    expect 9
    let mut packs := #[]
    for _ in [:n] do packs := packs.push (← number)
    let pc ← if ← eat 10 then digests n else pure #[]
    expect 0
    r := { r with offset := pos, packed := packs, packCRCs := pc }
  let mut fs : Array Folder := #[]
  if ← eat 7 then
    expect 11
    let n ← count
    fs ← external ext (readFolders n)
    expect 12
    for i in [:n] do
      let f := fs[i]!
      let mut sizes := #[]
      for _ in [:f.nOut] do sizes := sizes.push (← number)
      fs := fs.set! i { f with outSizes := sizes, size := sizes[f.rootOut]! }
    if ← eat 10 then
      let d ← digests n
      for i in [:n] do fs := fs.modify i fun f => { f with crc := d[i]! }
    expect 0
  let sub ← eat 8
  let mut ns := Array.replicate fs.size 1
  if sub && (← eat 13) then
    for i in [:fs.size] do ns := ns.set! i (← count)
  let _ ← limited (ns.foldl (·+·) 0) 1000000
  let hasSizes ← if sub then eat 9 else pure false
  let mut nc := 0
  for i in [:fs.size] do
    let f := fs[i]!
    let n := ns[i]!
    if !(n == 1 && f.crc.isSome) then nc := nc+n
    if n > 1 && !hasSizes then throw "Headers Error"
    let mut left := f.size
    let mut sizes := #[]
    for _ in [:n-1] do
      let x ← number
      if x > left then throw "Headers Error"
      sizes := sizes.push x
      left := left-x
    if n > 0 then sizes := sizes.push left
    fs := fs.set! i { f with subSizes := sizes }
  let ds ← if sub && (← eat 10) then digests nc else pure #[]
  let mut k := 0
  for i in [:fs.size] do
    let f := fs[i]!
    let n := ns[i]!
    if n == 1 && f.crc.isSome then
      fs := fs.set! i { f with subCRCs := #[f.crc] }
    else
      fs := fs.set! i { f with subCRCs := ds.extract k (k+n) }
      k := k+n
  if sub then expect 0
  expect 0
  if fs.foldl (fun n f => n+f.nPacks) 0 != r.packed.size then throw "Headers Error"
  return { r with folders := fs }

def dict2 (p : Nat) : Nat :=
  if p < 40 then (2 + p%2) <<< (11+p/2) else 0xffffffff

def dictString (n : Nat) : String :=
  if n == 0 then ""
  else if n == (1 <<< n.log2) then toString n.log2
  else if n%1048576 == 0 then toString (n/1048576) ++ "m"
  else if n%1024 == 0 then toString (n/1024) ++ "k"
  else toString n ++ "b"

def dictOf (c : Coder) : Nat :=
  if c.idNum == 33 && c.props.length == 1 then dict2 (c.props.headD 0).toNat
  else if c.idNum == 0x030101 && c.props.length == 5 then getLE c.props.toArray 1 4
  else 0

def coderName (c : Coder) : String :=
  let d := dictOf c
  let ds := if d == 0 then "" else ":" ++ dictString d
  match c.idNum with
  | 0 => "Copy"
  | 3 => "Delta:" ++ toString ((c.props.headD 0).toNat+1)
  | 33 => "LZMA2" ++ ds
  | 0x030101 => "LZMA" ++ ds
  | 0x020302 => "Swap2"
  | 0x020304 => "Swap4"
  | 0x03030103 => "BCJ"
  | 0x0303011b => "BCJ2"
  | 0x03030205 => "PPC"
  | 0x03030401 => "IA64"
  | 0x03030501 => "ARM"
  | 0x03030701 => "ARMT"
  | 0x03030805 => "SPARC"
  | 0x0a => "ARM64"
  | 0x0b => "RISCV"
  | 0x040108 => "Deflate"
  | 0x040109 => "Deflate64"
  | 0x040202 => "BZip2"
  | 0x030401 => if c.props.length < 5 then "PPMD" else "PPMD:o" ++ toString (c.props.headD 0).toNat ++ ":mem" ++ dictString (getLE c.props.toArray 1 4)
  | 0x06f10701 => "7zAES" ++ (if c.props.isEmpty then "" else ":" ++ toString ((c.props.headD 0).toNat%64))
  | n => hexN (2 * max 1 (n.log2/8+1)) n

def archiveMethod (s : Streams) : String := Id.run do
  let mut cs : Array Coder := #[]
  for f in s.folders do
    for c in f.coders do
      let i := cs.findIdx (fun p => p.idNum == c.idNum)
      if i == cs.size then cs := cs.push c
      else if dictOf cs[i]! < dictOf c then cs := cs.set! i c
  return String.intercalate " " ((cs.toList.mergeSort (fun a b => a.idNum ≤ b.idNum)).map (fun c => if c.idNum == aesID then "7zAES" else if c.idNum == 3 then "Delta" else if c.idNum == 0x030401 then "PPMD" else coderName c))

def modeString (m : Nat) : String := Id.run do
  let kind := match m/4096%16 with
    | 1 => "p" | 2 => "c" | 4 => "d" | 6 => "b" | 10 => "l" | 12 => "s" | _ => "-"
  let mut s := kind
  for (r,x,t,T) in [(6,"s","S",11), (3,"s","S",10), (0,"t","T",9)] do
    s := s ++ (if m.testBit (r+2) then "r" else "-") ++ (if m.testBit (r+1) then "w" else "-")
    s := s ++ (if m.testBit T then (if m.testBit r then x else t) else (if m.testBit r then "x" else "-"))
  return s

def attributeString (a : Option Nat) (dir : Bool) : String := Id.run do
  let some w := a | return if dir then "D" else ""
  let mut s := ""
  for (mask,c) in [(1,"R"),(2,"H"),(4,"S"),(16,"D"),(32,"A"),(2048,"C"),(16384,"E")] do
    if w &&& mask != 0 then s := s ++ c
  if w &&& 0x8000 != 0 then
    return s ++ (if s.isEmpty then "" else " ") ++ modeString (w >>> 16)
  return s

-- Uncompressed LZMA2 chunks need no range decoder. Return none at the first
-- compressed chunk so that the full codec sees the stream from its beginning.
def stored2 (sz : Nat) : ReadM (Option Bytes) := do
  let mut chunks : List Bytes := []
  let mut len := 0
  for i in [:(← remain)+1] do
    let t ← byte
    if t == 0 then
      if len != sz then throw "Data Error"
      return some chunks.reverse.flatten
    if t ≥ 128 then return none
    if t != 1 && (t != 2 || i == 0) then throw "Data Error"
    let hi ← byte
    let lo ← byte
    let n := hi*256+lo+1
    if len+n > sz then throw "Data Error"
    chunks := (← takeA n).toList :: chunks
    len := len+n
  throw "Data Error"

-- For a single-input/single-output chain the global port indices coincide
-- with coder indices. Walk actual binds; declaration order need not be causal.
def pipeline (f : Folder) : Except String (Array Nat) := do
  let n := f.coders.size
  if f.nPacks != 1 || !f.coders.all (fun c => c.nIn == 1 && c.nOut == 1) then
    throw "Unsupported Method"
  if n == 0 || f.binds.size+1 != n then throw "Headers Error"
  let start := (List.range n).find? fun i => !f.binds.any (fun p => p.1 == i)
  let some first := start | throw "Headers Error"
  let mut k := first
  let mut order := #[]
  for _ in [:n] do
    if k ≥ n || order.contains k then throw "Headers Error"
    order := order.push k
    match f.binds.find? (fun p => p.2 == k) with
    | some (next,_) => k := next
    | none =>
      if k != f.rootOut || order.size != n then throw "Headers Error"
      return order
  throw "Headers Error"

def folderMethod (f : Folder) : String :=
  let cs := match pipeline f with
    | .ok order => order.toList.map (fun i => f.coders[i]!)
    | .error _ => f.coders.toList
  String.intercalate " " (cs.reverse.map coderName)

def decodeStage (codec : Decoder) (auth : ReadCrypto) (c : Coder) (sz : Nat)
    (data : Bytes) : Except String Bytes := do
  match c.idNum with
  | 0 => return data
  | 33 =>
    match ← onBuf data.toArray (stored2 sz) with
    | some bs => return bs
    | none => codec data c.props sz true
  | 0x030101 => codec data c.props sz false
  | 0x040108 | 0x040109 => return (← Seven.Inflate.runArray data.toArray (some sz) (c.idNum == 0x040109)).1
  | 0x040202 => Seven.Bzip.decodeData data
  | 3 | 0x020302 | 0x020304 | 0x03030103 | 0x03030205 | 0x03030401 | 0x03030501 | 0x03030701 | 0x03030805 | 10 | 11 =>
    (Seven.FilterSpec.convert c.idNum c.props data false).mapError (fun _ => "Unsupported Method")
  | 0x06f10701 =>
    let some pw := auth.password | throw passwordRequired
    if data.length != ((sz+15)/16)*16 then throw "Data Error"
    auth.decrypt pw c.props data sz
  | _ => throw "Unsupported Method"

def encryptedDiagnostic (msg : String) : String :=
  if msg == passwordRequired || msg == "Unsupported Method" || msg == "Headers Error" ||
      msg.toLower.contains "unsupported" || msg.toLower.contains "limit" ||
      msg.toLower.contains "not linked" then msg
  else badPasswordData

def inflateFolder (codec : Decoder) (f : Folder) (a : Array UInt8)
    (auth : ReadCrypto := {}) : Except String Bytes := do
  let order ← pipeline f
  if f.outSizes.size != f.nOut then throw "Headers Error"
  let mut data := a.toList
  let mut decrypted := false
  for i in order do
    let c := f.coders[i]!
    let sz := f.outSizes[i]!
    if sz > 268435456 then throw "Unpacked block limit exceeded"
    decrypted := decrypted || c.idNum == aesID
    match decodeStage codec auth c sz data with
    | .ok bs =>
      if bs.length != sz then throw (if decrypted then badPasswordData else "Data Error")
      data := bs
    | .error msg => throw (if decrypted then encryptedDiagnostic msg else msg)
  return data

structure Part where
  data : Bytes := []
  size : Nat
  crc : Option Nat
  packed : Option Nat
  method : String
  encrypted : Bool
  preserved : Option Preserved := none
  memberIndex : Nat := 0
  block : Nat
  error : String
  deriving Inhabited

def expand (codec : Decoder) (a : Array UInt8) (base stop : Nat)
    (s : Streams) (withData strict : Bool) (auth : ReadCrypto := {}) : Except String (Array Part) := do
  let mut ps := #[]
  let mut pi := 0
  let mut pos := base+s.offset
  for bi in [:s.folders.size] do
    let f := s.folders[bi]!
    let encrypted := f.coders.any (fun c => c.idNum == aesID)
    let crcError := if encrypted then badPasswordCRC else "CRC Failed"
    let start := pos
    let mut err := ""
    for j in [:f.nPacks] do
      let packed := s.packed[pi+j]!
      if pos+packed > stop then throw "Unexpected end of archive"
      if withData then
        if let some (some v) := s.packCRCs[pi+j]? then
          if crc32 (a.extract pos (pos+packed)).toList != v then err := "CRC Failed"
      pos := pos+packed
    let mut data : Bytes := []
    if withData && err.isEmpty then
      match inflateFolder codec f (a.extract start pos) auth with
      | .ok bs =>
        data := bs
        if bs.length != f.size then err := "Data Error"
        else if let some v := f.crc then
          if crc32 bs != v then err := crcError
      | .error e => err := e
    if (strict || (encrypted && f.subSizes.isEmpty)) && !err.isEmpty then throw err
    let method := folderMethod f
    let preserved : Option Preserved := if withData && !strict && err.isEmpty && !encrypted then (pipeline f).toOption.map fun seq =>
      {number:=bi,sizes:=f.subSizes.toList,payload:=(a.extract start pos).toList,
       stages:=seq.toList.map (fun i => (f.coders[i]!.idNum,f.coders[i]!.props,f.outSizes[i]!))} else none
    for j in [:f.subSizes.size] do
      let n := f.subSizes[j]!
      let crc := f.subCRCs[j]?.join
      let (b, rest) := data.splitAt n
      data := rest
      let mut msg := err
      if withData && msg.isEmpty && (f.crc.isNone || f.subSizes.size != 1) then
        if let some v := crc then
          if crc32 b != v then msg := crcError
      if strict && !msg.isEmpty then throw msg
      ps := ps.push { data := if encrypted && !msg.isEmpty then [] else b, size := n, crc, packed := if j == 0 then some (pos-start) else none,
                      method, encrypted, preserved, memberIndex:=j, block := bi, error := msg }
    pi := pi+f.nPacks
  return ps

structure FileTable where
  n : Nat := 0
  names : Array String := #[]
  mtimes : Array (Option Nat) := #[]
  attrs : Array (Option Nat) := #[]
  emptyStream : Array Bool := #[]
  emptyFile : Array Bool := #[]
  anti : Array Bool := #[]
  ct : Array (Option Nat) := #[]
  atime : Array (Option Nat) := #[]
  deriving Inhabited

abbrev Props := Array (Nat × Array UInt8)

def readProps : ReadM Props := do
  let mut ps := #[]
  for _ in [:(← remain)+1] do
    let idNum ← number
    if idNum == 0 then return ps
    let v ← takeA (← number)
    ps := ps.push (idNum,v)
  throw "Unexpected end of header"

def property (ps : Props) (idNum : Nat) (d : α) (p : ReadM α) : ReadM α := do
  let some (_,v) := ps.find? (fun q => q.1 == idNum) | return d
  match onBuf v p with
  | .ok x => return x
  | .error e => throw e

def readFiles (ext : Array (Array UInt8)) : ReadM FileTable := do
  let n ← count
  let ps ← readProps
  let em ← property ps 14 #[] (bits n)
  let ef ← property ps 15 #[] (bits (em.foldl (fun k b => k + (if b then 1 else 0)) 0))
  let anti ← property ps 16 #[] (bits (em.foldl (fun k b => k+(if b then 1 else 0)) 0))
  let ct ← property ps 18 #[] (do let f ← flags n; external ext (readValues f 8))
  let atime ← property ps 19 #[] (do let f ← flags n; external ext (readValues f 8))
  let names ← property ps 17 #[] (external ext (readNames n))
  let mtimes ← property ps 20 #[] (do let f ← flags n; external ext (readValues f 8))
  let attrs ← property ps 21 #[] (do let f ← flags n; external ext (readValues f 4))
  return { n, names, mtimes, attrs, anti, ct, atime, emptyStream := em, emptyFile := ef }

def assemble (defaultName : String) (t : FileTable) (ps : Array Part) : Except String (List Entry) := do
  let mut es := #[]
  let mut ei := 0
  let mut di := 0
  for i in [:t.n] do
    let empty := t.emptyStream[i]?.getD false
    let dir := empty && !(t.emptyFile[ei]?.getD false)
    let a := t.attrs[i]?.join
    let ns := (t.mtimes[i]?.join.map fromTicks).getD 0
    let path := t.names[i]?.getD defaultName
    let mode := if (a.getD 0) &&& 0x8000 != 0 then (a.getD 0) >>> 16 else 0
    let item : Entry := { name := path, isDir := dir, mtimeNs := ns, mode, packed := some 0 }
    let attr := ("Attributes", attributeString a dir)
    let ftime := fun (label : String) (vs : Array (Option Nat)) => if vs.isEmpty then [] else [(label,Seven.ZipTime.renderOpt ((vs[i]?.join).bind Seven.ZipTime.fromFileTime))]
    let extra := ftime "Modified" t.mtimes ++ ftime "Created" t.ct ++ ftime "Accessed" t.atime ++ (if t.anti.isEmpty then [] else [("Anti",if empty && (t.anti[ei]?.getD false) then "+" else "-")]) ++ [("_rawAttr",(a.map toString).getD "")]
    if empty then
      es := es.push { item with props := extra ++ [attr,("Encrypted","-"),("Block","")] }
      ei := ei+1
    else
      let some p := ps[di]? | throw "Headers Error"
      es := es.push { item with
        data := p.data, size := p.size, packed := p.packed, crc := p.crc
        method := p.method, props := extra ++ [attr,("Encrypted",if p.encrypted then "+" else "-"),("Block",toString p.block)]
        preserved := p.preserved, memberIndex := p.memberIndex, error := p.error }
      di := di+1
  if di != ps.size then throw "Headers Error"
  return es.toList

def intoRead (e : Except String α) : ReadM α := do
  match e with
  | .ok x => return x
  | .error msg => throw msg

def readPlain (codec : Decoder) (a : Array UInt8) (base stop : Nat) (auth : ReadCrypto := {}) :
    ReadM (Streams × FileTable) := do
  expect 1
  if ← eat 2 then let _ ← readProps
  let mut ext := #[]
  if ← eat 3 then
    let s ← readStreams
    ext := (← intoRead (expand codec a base stop s true true auth)).map (fun p => p.data.toArray)
  let s ← if ← eat 4 then readStreams ext else pure {}
  let t ← if ← eat 5 then readFiles ext else pure {}
  expect 0
  return (s,t)

def leafName (name : String) : String :=
  let s := (name.splitOn "/").getLastD name
  if s.toLower.endsWith ".7z" && s.length > 3 then (s.dropEnd 3).toString else s

def decodeUsing (codec : Decoder) (decrypt : Decrypter) (name : String) (bs : Bytes) (o : Options) : Except String Archive := do
  let auth : ReadCrypto := { password := passwordArg o, decrypt }
  let a := bs.toArray
  if (a.extract 0 6).toList != magic then throw "Is not archive"
  if a.size < 32 then throw "Unexpected end of archive"
  if a[6]! != 0 then throw "Unsupported archive version"
  if crc32 (a.extract 12 32).toList != getLE a 8 4 then throw "Headers Error"
  let pos := 32+getLE a 12 8
  let len := getLE a 20 8
  let physical := pos+len
  if physical > a.size then throw "Unexpected end of archive"
  let h := a.extract pos physical
  if crc32 h.toList != getLE a 28 4 then throw "Headers Error"
  let mut s : Streams := {}
  let mut t : FileTable := {}
  let mut hidden := false
  if !h.isEmpty then
    let mut plain := h
    if h[0]? == some 23 then
      let desc ← onBuf h (do expect 23; readStreams)
      hidden := desc.folders.any (fun f => f.coders.any (fun c => c.idNum == aesID))
      let parts ← match expand codec a 32 pos desc true true auth with
        | .error msg => throw (if msg == badPasswordCRC || msg == badPasswordData then badPasswordHeader else msg)
        | .ok parts => pure parts
      if parts.size != 1 then throw "Headers Error"
      plain := parts[0]!.data.toArray
      if parts[0]!.encrypted && plain[0]? != some 1 then throw badPasswordHeader
    let (ss,tt) ← onBuf plain (readPlain codec a 32 pos auth)
    s := ss
    t := tt
  let ps ← expand codec a 32 pos s (o.cmd.toLower != "l") false auth
  let entries ← assemble (leafName name) t ps
  let method := archiveMethod s
  let solid := s.folders.any (fun f => f.subSizes.size > 1)
  let props := [("Headers Size", toString (physical - s.packed.foldl (·+·) 0))] ++
    (if method.isEmpty then [] else [("Method", method)]) ++
    [("Solid", if solid then "+" else "-"), ("Blocks", toString s.folders.size)]
  return { format := "7z", size := physical, entries, props := props ++ (if t.attrs.isEmpty then [("_noAttrs","+")] else []) ++ (if hidden then [("_headerEncrypted","+")] else []) }

def decodeWith (codec : Decoder) (name : String) (bs : Bytes) (o : Options) : Except String Archive :=
  decodeUsing codec Seven.Crypt.sevenDecrypt name bs o

def decode (name : String) (bs : Bytes) (o : Options) : Except String Archive :=
  decodeWith Seven.Lz.decode name bs o


inductive DataMethod where
  | copy | lzma | lzma2 | deflate | wide | bzip | filterOnly
  deriving BEq, Inhabited

structure Settings where
  method : DataMethod := .lzma2
  level : Nat := 5
  filters : List Seven.FilterSpec.Spec := []
  dict : Nat := 33554432
  compressHeader : Bool := true
  mtime : Bool := true
  attrs : Bool := true
  sortByType : Bool := false
  stdinName : Option String := none
  solidCount : Nat := 0
  solidBytes : Nat := 0
  deriving Inhabited

def parseSize (v : String) (exponent : Bool := false) : Option Nat := do
  let s := v.toLower
  for (suffix,unit) in [("b",1),("k",1024),("m",1048576),("g",1073741824)] do
    if s.endsWith suffix then
      let n ← (s.dropEnd 1).toString.toNat?
      return n*unit
  let n ← s.toNat?
  if exponent && n ≤ 32 then return 1 <<< n
  return n

def settings (o : Options) : Except String Settings := do
  let level := ((opt o "mx").bind String.toNat?).getD 5
  let mut filters := []
  if let some v := opt o "mf=" then
    if let some f ← Seven.FilterSpec.parse? v then filters := [f]
  let mut group := (List.range 10).filterMap (fun i => opt o ("m" ++ toString i ++ "="))
  if group.isEmpty then group := ((opt o "m0").orElse (fun _ => opt o "mm=")).toList
  let mut methodSpec := ""
  for s in group do
    if methodSpec != "" then throw "Unsupported Method"
    if let some fl ← Seven.FilterSpec.parse? s then filters := filters ++ [fl] else methodSpec := s
  let fields := methodSpec.toLower.splitOn ":"
  let m ← match fields.headD "" with
    | "copy" | "store" => pure DataMethod.copy
    | "deflate" => pure DataMethod.deflate
    | "deflate64" => pure DataMethod.wide
    | "bzip2" => pure DataMethod.bzip
    | "lzma2" => pure DataMethod.lzma2
    | "lzma" | "lzma1" => pure DataMethod.lzma
    | "" => pure (if !group.isEmpty && !filters.isEmpty then DataMethod.filterOnly else if level == 0 then DataMethod.copy else DataMethod.lzma2)
    | _ => throw "Unsupported Method"
  let sd := fields.tail.findSome? fun f =>
    if f.startsWith "d=" then parseSize (f.drop 2).toString true else none
  let defaultDict := match level with
    | 0 | 1 => 65536 | 2 => 262144 | 3 => 1048576 | 4 => 4194304 | 5 => 33554432
    | 6 => 33554432 | 7 => 67108864 | _ => 134217728
  let d := ((opt o "md").bind (fun s => parseSize s true)).getD (sd.getD defaultDict)
  let sol := (opt o "ms").map String.toLower
  let mut maxFiles := if m == .copy then 1 else 0
  let mut maxBytes := 0
  if let some s := sol then
    if isOff s then maxFiles := 1
    else if s == "" || s == "on" || s == "+" then maxFiles := 0
    else if s.endsWith "f" then maxFiles := (s.dropEnd 1).toString.toNat?.getD 0
    else
      maxFiles := 0
      maxBytes := (parseSize s).getD 0
  return {
    method := m, level, filters, dict := max 4096 (min d 0xffffffff), solidCount := maxFiles, solidBytes := maxBytes
    compressHeader := !(isOff ((opt o "mhc").getD "on"))
    mtime := !(isOff ((opt o "mtm").getD "on")), attrs := !(isOff ((opt o "mtr").getD "on"))
    sortByType := !(isOff ((opt o "mqs").getD "off")), stdinName := opt o "si" }

def suffixOf (s : String) : String :=
  let parts := ((s.splitOn "/").getLastD s).splitOn "."
  if parts.length < 2 then "" else (parts.getLastD "").toLower

def orderEntries (es : List Entry) (cfg : Settings) : List Entry × List Entry := Id.run do
  if let some name := cfg.stdinName then
    let e := es.headD {}
    let e := { e with name, isDir := false, mode := if e.mode == 0 then 0o10600 else e.mode }
    return if e.data.isEmpty then ([e],[]) else ([],[e])
  let (directories,files) := es.partition (·.isDir)
  let (empty,live) := files.partition (fun e => e.data.isEmpty)
  let byName := fun (a b : Entry) => decide (a.name ≤ b.name)
  let cmp := fun (a b : Entry) =>
    if cfg.sortByType && suffixOf a.name != suffixOf b.name then decide (suffixOf a.name < suffixOf b.name)
    else byName a b
  return (directories.mergeSort byName ++ empty.mergeSort byName, live.mergeSort cmp)

def groupEntries (live : List Entry) (cfg : Settings) : List (List Entry) := Id.run do
  let mut groups := []
  let mut cur : List Entry := []
  let mut n := 0
  let mut sz := 0
  for e in live do
    let k := e.data.length
    if n > 0 && ((cfg.solidCount > 0 && n ≥ cfg.solidCount) ||
                  (cfg.solidBytes > 0 && sz+k > cfg.solidBytes)) then
      groups := cur.reverse :: groups
      cur := []
      n := 0
      sz := 0
    cur := e :: cur
    n := n+1
    sz := sz+k
  if n > 0 then groups := cur.reverse :: groups
  return groups.reverse

def prop2 (d : Nat) : Nat :=
  ((List.range 40).find? fun i => dict2 i ≥ d).getD 40

def lzProps (d : Nat) : Bytes := 93 :: le 4 d

structure Stage where
  idBytes : Bytes
  props : Bytes
  outSize : Nat

structure PackedFolder where
  stages : List Stage    -- in decoder execution order, from packed input to root
  packed : Bytes

def stageBytes (s : Stage) : Bytes :=
  [UInt8.ofNat (s.idBytes.length + if s.props.isEmpty then 0 else 32)] ++ s.idBytes ++
    (if s.props.isEmpty then [] else num s.props.length ++ s.props)

def folderDesc (stages : List Stage) : Bytes :=
  num stages.length ++ stages.flatMap stageBytes ++
    (List.range (stages.length-1)).flatMap (fun i => num (i+1) ++ num i)

def unpackInfo (folders : List (List Stage)) (crcs : List Nat := []) : Bytes :=
  [7,11] ++ num folders.length ++ [0] ++ folders.flatMap folderDesc ++ [12] ++
    folders.flatMap (fun f => f.flatMap (fun s => num s.outSize)) ++
    (if crcs.isEmpty then [] else [10,1] ++ crcs.flatMap (le 4)) ++ [0]

def rawChunks (data : Bytes) : Bytes := Id.run do
  let mut rest := data
  let mut chunks := []
  for i in [:(data.length+65535)/65536] do
    let (part,r) := rest.splitAt 65536
    rest := r
    let k := part.length-1
    let h : Bytes := [if i == 0 then 1 else 2, UInt8.ofNat (k >>> 8), UInt8.ofNat k]
    chunks := (h ++ part) :: chunks
  return chunks.reverse.flatten ++ [0]

structure Block where
  folder : PackedFolder
  subSizes : List Nat
  subCRCs : List Nat

def reuseBlock (files : List Entry) : Option Block := do
  let first ← files.head?
  let p ← first.preserved
  if files.length != p.sizes.length then none else
    if !(files.zipIdx.all fun (e,i) =>
      e.memberIndex==i && e.size==e.data.length && p.sizes[i]? == some e.size &&
      (e.preserved.map (·.number)) == some p.number && e.error.isEmpty) then none else
      let stages := p.stages.map fun (k,props,n) => (⟨(le (max 1 (k.log2/8+1)) k).reverse,props,n⟩ : Stage)
      some {folder:=⟨stages,p.payload⟩,subSizes:=p.sizes,subCRCs:=files.map (fun e => e.crc.getD (crc32 e.data))}

def makeBlock (codec : Encoder) (cfg : Settings) (files : List Entry) : Except String Block := do
  if let some b := reuseBlock files then return b
  let mut data := files.flatMap (·.data)
  let mut stages := []
  for f in cfg.filters do
    let bytes := (le (max 1 (f.idNum.log2/8+1)) f.idNum).reverse
    stages := (⟨bytes,f.props,data.length⟩ : Stage)::stages
    data ← (Seven.FilterSpec.convert f.idNum f.props data true).mapError (fun _ => "Unsupported Method")
  let sizes := files.map (fun e => e.data.length)
  let sz := data.length
  let need := if cfg.stdinName.isSome then cfg.dict else min sz cfg.dict
  let p := prop2 need
  let (st,payload) : Stage × Bytes ← match cfg.method with
    | .copy | .filterOnly => pure (⟨[0], [], sz⟩, data)
    | .deflate | .wide =>
      let wide := cfg.method == .wide
      pure (⟨[4,1,if wide then 9 else 8], [], sz⟩, Seven.Deflate.compress data cfg.level wide)
    | .bzip => pure (⟨[4,2,2], [], sz⟩, Seven.Bzip.encodeLevel (if cfg.level<3 then 1 else if cfg.level<5 then 5 else 9) data)
    | .lzma =>
      let enc := codec data false
      if enc.isEmpty then throw "LZMA encoder returned no stream"
      pure (⟨[3,1,1], lzProps (dict2 p), sz⟩, enc)
    | .lzma2 =>
      let raw := rawChunks data
      let enc := codec data true
      let useCompressed := !enc.isEmpty && enc.length ≤ raw.length
      pure (⟨[33], [UInt8.ofNat p], sz⟩, if useCompressed then enc else raw)
  return { folder := ⟨if cfg.method == .filterOnly then stages else st::stages,payload⟩, subSizes := sizes, subCRCs := files.map (fun e => crc32 e.data) }

def packInfo (off : Nat) (sizes : List Nat) : Bytes :=
  [6] ++ num off ++ num sizes.length ++ [9] ++ sizes.flatMap num ++ [0]

def mainStreams (blocks : List Block) : Bytes := Id.run do
  if blocks.isEmpty then return []
  let counts := blocks.map (fun b => b.subSizes.length)
  let nums := if counts.any (· != 1) then [13] ++ counts.flatMap num else []
  let sizes := if counts.any (· > 1) then [9] ++ blocks.flatMap (fun b => b.subSizes.dropLast.flatMap num) else []
  let ds := blocks.flatMap (·.subCRCs)
  let crcs := if ds.isEmpty then [] else [10,1] ++ ds.flatMap (le 4)
  return [4] ++ packInfo 0 (blocks.map (fun b => b.folder.packed.length)) ++
    unpackInfo (blocks.map (fun b => b.folder.stages)) ++ [8] ++ nums ++ sizes ++ crcs ++ [0,0]

def maskBytes (bs : List Bool) : Bytes := Id.run do
  let mut bits := 0
  let mut v := 0
  let mut out := []
  for b in bs do
    if b then v := v ||| (128 >>> bits)
    bits := bits+1
    if bits == 8 then
      out := UInt8.ofNat v :: out
      bits := 0
      v := 0
  if bits > 0 then out := UInt8.ofNat v :: out
  return out.reverse

-- Lay out the value array (after the property length and local flags) at its
-- natural header-relative alignment. A dummy is itself a tag plus a length:
-- a one-byte gap must be extended by one whole alignment unit.
def addProp (h : Bytes) (idNum : UInt8) (data : Bytes) (align : Nat := 1) (lead : Nat := 0) : Bytes :=
  let size := num data.length
  let rem := (h.length+1+size.length+lead) % align
  let gap := (align-rem) % align
  let gap := if gap == 1 then gap+align else gap
  let pad := if gap == 0 then [] else [25, UInt8.ofNat (gap-2)] ++ List.replicate (gap-2) 0
  h ++ pad ++ [idNum] ++ size ++ data

def winAttrs (e : Entry) : Nat :=
  let kind := if e.isDir then 0o40000 else 0o100000
  let mode := if e.mode == 0 then kind ||| (if e.isDir then 0o755 else 0o644)
              else if e.mode < 4096 then kind ||| e.mode else e.mode
  (mode <<< 16) ||| 0x8000 ||| (if e.isDir then 16 else 32) ||| (if mode &&& 0o222 == 0 then 1 else 0)

def optionalProp (h : Bytes) (tag : UInt8) (w : Nat) (vs : List (Option Nat)) : Bytes := Id.run do
  if vs.all Option.isNone then return h
  let bs := if vs.all Option.isSome then [1] else 0 :: maskBytes (vs.map Option.isSome)
  return addProp h tag (bs ++ [0] ++ vs.flatMap (fun v => (v.map (le w)).getD [])) w (bs.length+1)

def plainHeader (cfg : Settings) (empty live : List Entry) (blocks : List Block) : Bytes := Id.run do
  let es := empty ++ live
  let mut h := [1] ++ mainStreams blocks ++ [5] ++ num es.length
  if !empty.isEmpty then
    h := addProp h 14 (maskBytes (List.replicate empty.length true ++ List.replicate live.length false))
    if empty.any (!·.isDir) then h := addProp h 15 (maskBytes (empty.map (!·.isDir)))
    let anti := empty.map (fun e => e.props.lookup "Anti" == some "+")
    if anti.contains true then h := addProp h 16 (maskBytes anti)
  if es.any (fun e => !e.name.isEmpty) then
    h := addProp h 17 (0 :: es.flatMap (fun e => utf16name e.name)) 16 1
  let ts := fun (key : String) (e : Entry) => (((e.props.lookup key).bind Seven.ZipTime.parse).map Seven.ZipTime.fileTime)
  h := optionalProp h 18 8 (es.map (ts "Created"))
  h := optionalProp h 19 8 (es.map (ts "Accessed"))
  if cfg.mtime then h := optionalProp h 20 8 (es.map (fun e => if e.props.lookup "Anti" == some "+" || e.props.lookup "Modified" == some "" then none else some (toTicks e.mtimeNs)))
  if cfg.attrs then h := optionalProp h 21 4 (es.map (fun e => if e.props.lookup "Anti" == some "+" then none else match e.props.lookup "_rawAttr" with | some s => s.toNat? | none => some (winAttrs e)))
  return h ++ [0,0]

def wrapArchive (packed next : Bytes) : Bytes :=
  let start := le 8 packed.length ++ le 8 next.length ++ le 4 (crc32 next)
  magic ++ [0,4] ++ le 4 (crc32 start) ++ start ++ packed ++ next

def lzHeaderStage (h : Bytes) : Stage :=
  ⟨[3,1,1], lzProps (dict2 (prop2 (min (1 <<< 20) h.length))), h.length⟩

def encodedInfo (pos pkSize : Nat) (stages : List Stage) (h : Bytes) : Bytes :=
  [23] ++ packInfo pos [pkSize] ++ unpackInfo [stages] [crc32 h] ++ [0]

def encodedDesc (pos encSize : Nat) (h : Bytes) : Bytes :=
  encodedInfo pos encSize [lzHeaderStage h] h

def wantsHeaderEncryption (o : Options) : Bool := !isOff ((opt o "mhe").getD "off")

structure EncodePlan where
  cfg : Settings
  password : Option String
  hideHeader : Bool
  empty : List Entry
  live : List Entry
  groups : List (List Entry)

def planArchive (es : List Entry) (o : Options) : Except String EncodePlan := do
  let password := passwordArg o
  let hideHeader := wantsHeaderEncryption o && password.isSome
  let cfg ← settings o
  for e in es do
    if !e.error.isEmpty then throw e.error
    if !e.isDir && e.size != 0 && e.size != e.data.length then throw "Missing file data"
  let (empty,live) := orderEntries es cfg
  if (empty ++ live).any (fun e => e.name.toList.any (fun c => c.toNat == 0)) then throw "Invalid file name"
  let (old,fresh) := live.partition (·.preserved.isSome)
  let nums := (old.filterMap fun e => e.preserved.map (·.number)).eraseDups.mergeSort (· ≤ ·)
  let reused := nums.map fun n =>
    (old.filter (fun e => (e.preserved.map (·.number)) == some n)).mergeSort (fun a b => a.memberIndex ≤ b.memberIndex)
  let groups := if live.isEmpty && cfg.stdinName.isSome then [[]] else reused ++ groupEntries fresh cfg
  return { cfg, password, hideHeader, empty, live:=groups.flatten, groups }

def EncodePlan.entropyBytes (p : EncodePlan) : Nat :=
  32 * ((if p.password.isSome then p.groups.length else 0) + (if p.hideHeader then 1 else 0))

def requiredEntropy (es : List Entry) (o : Options) : Except String Nat := do
  return (← planArchive es o).entropyBytes

def shortEntropy := "Insufficient random bytes for 7z encryption"

-- The entropy source is an input, not a generator. Each successful seal owns
-- this 32-byte prefix; the next call only receives the unused suffix.
def takeSeed (pool : Bytes) : Except String (Bytes × Bytes) :=
  if (pool.take 32).length = 32 then .ok (pool.take 32, pool.drop 32)
  else .error shortEntropy

theorem takeSeed_spec {pool seed rest : Bytes} (h : takeSeed pool = .ok (seed,rest)) :
    seed.length = 32 ∧ pool = seed ++ rest := by
  unfold takeSeed at h
  split at h
  next hlen =>
    cases h
    exact ⟨hlen, (List.take_append_drop 32 pool).symm⟩
  next => contradiction

theorem successiveSeeds {pool a tail b rest : Bytes} (ha : takeSeed pool = .ok (a,tail))
    (hb : takeSeed tail = .ok (b,rest)) :
    a.length = 32 ∧ b.length = 32 ∧ pool = a ++ (b ++ rest) := by
  obtain ⟨na,hpa⟩ := takeSeed_spec ha
  obtain ⟨nb,htb⟩ := takeSeed_spec hb
  exact ⟨na,nb,hpa.trans (congrArg (a ++ ·) htb)⟩

abbrev Sealing := StateT Bytes (Except String)

def sealFolder (encrypt : Encrypter) (pw : String) (f : PackedFolder) : Sealing PackedFolder :=
  fun pool => do
    let (seed,rest) ← takeSeed pool
    let (props,cipher) ← encrypt pw seed f.packed
    let n := f.packed.length
    if props.isEmpty || cipher.length != 16*((n+15)/16) then throw "Invalid 7zAES encoder output"
    let aes : Stage := ⟨[6,0xf1,7,1], props, n⟩
    return (⟨aes :: f.stages,cipher⟩,rest)

def writePlan (codec : Encoder) (encrypt : Encrypter) (p : EncodePlan) : Sealing Bytes := do
  let noFiles := p.empty.isEmpty && p.live.isEmpty
  if noFiles && !p.hideHeader then return wrapArchive [] []
  let mut bs := #[]
  for g in p.groups do
    let b ← liftM (makeBlock codec p.cfg g)
    let f ← match p.password with
      | some pw => sealFolder encrypt pw b.folder
      | none => pure b.folder
    bs := bs.push { b with folder := f }
  let blocks := bs.toList
  let h := if noFiles then [1,0] else plainHeader p.cfg p.empty p.live blocks
  let data := blocks.flatMap (fun b => b.folder.packed)
  let compress := p.cfg.compressHeader && p.empty.length+p.live.length > 1
  if !compress && !p.hideHeader then return wrapArchive data h
  let mut header : PackedFolder := ⟨[],h⟩
  if compress then
    let hc := codec h false
    if hc.isEmpty then throw "LZMA header encoder returned no stream"
    header := ⟨[lzHeaderStage h],hc⟩
  if p.hideHeader then
    let some pw := p.password | throw passwordRequired
    header ← sealFolder encrypt pw header
  return wrapArchive (data ++ header.packed) (encodedInfo data.length header.packed.length header.stages h)

def encodeSecureWith (codec : Encoder) (encrypt : Encrypter) (es : List Entry) (o : Options)
    (random : Bytes) : Except String Bytes := do
  let p ← planArchive es o
  -- Reject a short supply before running even the first expensive coder.
  let need := p.entropyBytes
  if need > 0 && random.length < need then throw shortEntropy
  let (bs,_) ← (writePlan codec encrypt p).run random
  return bs

def encodeWith (codec : Encoder) (es : List Entry) (o : Options) : Except String Bytes := do
  if (passwordArg o).isSome || wantsHeaderEncryption o then
    throw "Encryption requires encodeSecure with fresh random bytes"
  encodeSecureWith codec Seven.Crypt.sevenEncrypt es o []

def encode (es : List Entry) (o : Options) : Except String Bytes := encodeWith Seven.Lz.encodeSized es o

def encodeSecure (es : List Entry) (o : Options) (random : Bytes) : Except String Bytes :=
  encodeSecureWith Seven.Lz.encodeSized Seven.Crypt.sevenEncrypt es o random

end Seven.SevenZ
