import LojitaCtx.Posix.Types
import Pig.Inflate
import Pig.Zone
import Pig.Types
namespace Pig.Reader

open Pig.Types

structure Decoded where
  data : ByteArray := ByteArray.empty
  storedName : String := ""
  stamp : Nat := 0
  listing : String := ""
  err : String := ""
  code : UInt32 := 0
  accepted : Bool := true
  deriving Inhabited

private inductive StreamKind where
  | gzip | zlib | zip | lzw
  deriving BEq, Inhabited

private structure Header where
  kind : StreamKind
  start : Nat
  method : Nat := 8
  name : Option String := none
  comment : Option String := none
  mtime : Int := 0
  check : Nat := 0
  packed : Nat := 0
  plain : Nat := 0
  descriptor : Bool := false
  wide : Bool := false
  deriving Inhabited

private def byte (a : ByteArray) (i : Nat) : Nat :=
  if h : i < a.size then a[i].toNat else 0

private def ule (a : ByteArray) (i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => ule a i k + (byte a (i+k) <<< (8*k))

private def ube (a : ByteArray) (i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => ube a i k * 256 + byte a (i+k)

private def signedTime (x : Nat) : Int :=
  if x < 2147483648 then (x : Int) else (x : Int) - 4294967296

-- Civil dates in the proleptic Gregorian calendar. Day zero is 1970-01-01.
private def civilDay (year month day : Nat) : Int :=
  let m := if month = 0 then 12 else month
  let y := year - (if month = 0 then 1 else 0) - (if m ≤ 2 then 1 else 0)
  let e := y / 400
  let yoe := y % 400
  let mp := if m > 2 then m-3 else m+9
  (e * 146097 + yoe * 365 + yoe / 4 - yoe / 100 + (153 * mp + 2) / 5 + day : Nat) - (719469 : Int)

private def dosTime (now word : Nat) : Int :=
  if word == 0 then now else
  let m := (word >>> 21) % 16
  let y := 1980 + (word >>> 25) + (if m > 12 then 1 else 0)
  let days := civilDay y (if m > 12 then m-12 else m) ((word >>> 16) % 32)
  days * 86400 + ((word >>> 11) % 32 : Nat) * (3600 : Int) +
    ((word >>> 5) % 64 : Nat) * (60 : Int) + ((word % 32 * 2 : Nat) : Int)

private def monthName (m : Nat) : String :=
  #["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"][m-1]?.getD "???"

private def pad (width : Nat) (s : String) (fill : Char := ' ') : String :=
  String.ofList (List.replicate (width-s.length) fill) ++ s

private def dateParts (t : Int) : Nat × Nat × Nat :=
  let z := (t / 86400 + 719468).toNat
  let doe := z % 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let month := if mp < 10 then mp + 3 else mp - 9
  let year := z / 146097 * 400 + yoe + (if month ≤ 2 then 1 else 0)
  (year, month, doy - (153*mp+2)/5 + 1)

private def showTime (t : Int) (now : Nat) : String :=
  if t = 0 then "------ -----" else
  let (year, month, day) := dateParts t
  let right := if year == (dateParts (now : Int)).1 then
    pad 2 (toString ((t / 3600) % 24)) '0' ++ ":" ++ pad 2 (toString ((t / 60) % 60)) '0'
    else pad 5 (toString year)
  monthName month ++ " " ++ pad 2 (toString day) ++ " " ++ right

private def findNul (a : ByteArray) : Nat → Nat → Option Nat
  | 0, _ => none
  | n+1, i => if byte a i == 0 then some i else findNul a n (i+1)

private def stringAt (a : ByteArray) (first stop : Nat) : String :=
  let bytes := a.extract first stop
  (String.fromUTF8? bytes).getD (String.ofList (bytes.data.toList.map fun x => Char.ofNat x.toNat))

private def cstring (a : ByteArray) (first : Nat) : Except String (String × Nat) := do
  let some last := findNul a (a.size-first) first | throw "unrecognized format"
  return (stringAt a first last, last+1)

private def bitSet (n k : Nat) : Bool := n.testBit k

private def gzipHeader (a : ByteArray) (i : Nat) (crc : ByteArray → Nat) : Except String Header := do
  let flags := byte a (i+3)
  if i + 10 > a.size || flags ≥ 32 then throw "unrecognized format"
  let mut p := i + 10
  if bitSet flags 2 then
    p := p + 2 + ule a p 2
    if p > a.size then throw "unrecognized format"
  let mut name := none
  let mut comment := none
  if bitSet flags 3 then
    let (s, k) ← cstring a p
    name := some s
    p := k
  if bitSet flags 4 then
    let (s, k) ← cstring a p
    comment := some s
    p := k
  if bitSet flags 1 then
    if p+2 > a.size || crc (a.extract i p) % 65536 != ule a p 2 then throw "corrupt: header crc error"
    p := p+2
  return { kind := .gzip, start := p, method := byte a (i+2), name, comment, mtime := signedTime (ule a (i+4) 4) }

private def zipExtra (a : ByteArray) (stop : Nat) : Nat → Nat → Header → Header
  | 0, _, h => h
  | n+1, i, h =>
    if i+4 > stop then h else
    let tag := ule a i 2
    let len := ule a (i+2) 2
    let p := i+4
    if p+len > stop then h else
    let next := if tag == 1 then
      let wideU := h.plain == 4294967295 && len ≥ 8
      let off := if wideU then 8 else 0
      { h with wide := true,
               plain := if wideU then ule a p 8 else h.plain,
               packed := if h.packed == 4294967295 && len ≥ off + 8 then ule a (p+off) 8 else h.packed }
    else if tag == 21589 && len ≥ 5 && bitSet (byte a p) 0 then
      { h with mtime := signedTime (ule a (p+1) 4) }
    else if (tag == 22613 || tag == 13) && len ≥ 8 then
      { h with mtime := signedTime (ule a (p+4) 4) }
    else h
    zipExtra a stop n (p+len) next

private def zipHeader (z : Pig.Zone.Info) (a : ByteArray) (i now : Nat) : Except String Header := do
  if i+30 > a.size || ule a i 4 != 0x04034b50 then throw "unrecognized format"
  let flags := ule a (i+6) 2
  if flags &&& 0xf7f0 != 0 then throw "unrecognized format"
  let n := ule a (i+26) 2
  let xlen := ule a (i+28) 2
  let first := i+30
  let stop := first+n+xlen
  if stop > a.size then throw "unrecognized format"
  let name := stringAt a first ((findNul a n first).getD (first+n))
  let h : Header := {
    kind := .zip
    start := stop
    method := if bitSet flags 0 then 256 else min 256 (ule a (i+8) 2)
    name := some name
    mtime := if ule a (i+10) 4 == 0 then (now : Int) else Pig.Zone.utcStamp z (dosTime now (ule a (i+10) 4)).toNat
    check := ule a (i+14) 4
    packed := ule a (i+18) 4
    plain := ule a (i+22) 4
    descriptor := bitSet flags 3 }
  return zipExtra a stop (xlen/4) (first+n) h

private def tagged (a : ByteArray) (i : Nat) : Bool :=
  let magic := ule a i 2
  magic == 0x8b1f || magic == 0x4b50 || magic == 0x9d1f

private def getHeader (a : ByteArray) (i now : Nat) (crc : ByteArray → Nat) (z : Pig.Zone.Info := {}) : Except String Header := do
  if i ≥ a.size then throw "empty"
  if i+2 > a.size then throw "unrecognized format"
  let magic := ule a i 2
  if magic == 0x8b1f then return ← gzipHeader a i crc
  if magic == 0x4b50 then return ← zipHeader z a i now
  if magic == 0x9d1f then return { kind := .lzw, method := 256, start := i+2 }
  let cmf := byte a i
  let flg := byte a (i+1)
  if cmf % 16 == 8 && cmf < 128 && !(bitSet flg 5) && (cmf*256+flg) % 31 == 0 then
    return { kind := .zlib, start := i+2 }
  throw "unrecognized format"

private def listingPath (s : String) : String :=
  if s.endsWith ".tgz" && s.length > 4 then (s.dropEnd 4).toString ++ ".tar" else
  let endings := [".zip", ".ZIP", ".gz", "-gz", ".zz", "-zz", ".z", "-z", "_z", ".Z"]
  match endings.find? (fun e => s.length > e.length && s.endsWith e) with
  | some e => (s.dropEnd e.length).toString
  | none => s

private def limitName (width : Nat) (s : String) : String :=
  let a := s.toUTF8
  if a.size ≤ width then s else
  let stop := width-3
  let head := (String.fromUTF8? (a.extract 0 stop)).orElse (fun _ =>
    (String.fromUTF8? (a.extract 0 (stop-1))).orElse (fun _ =>
    (String.fromUTF8? (a.extract 0 (stop-2))).orElse (fun _ => String.fromUTF8? (a.extract 0 (stop-3)))))
  head.getD "" ++ "..."

private def hex8 (n : Nat) : String :=
  String.ofList ((List.range 8).reverse.map fun i =>
    let x := (n >>> (4*i)) % 16
    Char.ofNat (if x < 10 then 48+x else 87+x))

private def roundEven (num den : Nat) : Nat :=
  let q := num / den
  let twice := num % den * 2
  if twice > den || (twice == den && q % 2 == 1) then q+1 else q

-- Round to binary64 first and decimal tenths second, as in printf("%6.1f").
private def tenth (num den : Nat) : Nat :=
  if num == 0 then 0 else
  let shift := 52 + den.log2 - num.log2
  let s := if (num <<< shift) < (den <<< 52) then shift+1 else shift
  roundEven (roundEven (num <<< s) den * 10) (1 <<< s)

private def reduction (packed plain : Nat) : String :=
  if plain == 0 then (if packed == 0 then "-nan" else "-inf") else
  let neg := packed > plain
  let t := tenth (100 * (if neg then packed-plain else plain-packed)) plain
  (if neg then "-" else "") ++ toString (t/10) ++ "." ++ toString (t%10)

private def hexOrNone (check : Option Nat) : String := (check.map hex8).getD "--------"

private def label (h : Header) : String :=
  match h.kind with
  | .gzip => "gzip" ++ pad 2 (toString h.method)
  | .zlib => "zlib" ++ pad 2 "8"
  | .zip => "zip" ++ pad 3 (toString h.method)
  | .lzw => "lzw   "

private def title (verbose : Bool) : String :=
  (if verbose then "method    check    timestamp    " else "") ++ "compressed   original reduced  name\n"

private structure Info where
  label : String
  check : Option Nat
  date : String
  packed : Nat
  plain : Nat
  unknown : Bool
  name : String
  comment : Option String := none

private def row (cfg : Opts) (first : Bool) (i : Info) : String :=
  if !cfg.list || cfg.verbosity == 0 then "" else
  let verbose := cfg.verbosity > 1
  let pre := if verbose then i.label ++ "  " ++ hexOrNone i.check ++ "  " ++ i.date ++ "  " else ""
  let ratio := if i.unknown then "?  unk    " else " " ++ pad 6 (reduction i.packed i.plain) ++ "%  "
  (if first then title verbose else "") ++ pre ++ pad 10 (toString i.packed) ++ " " ++ pad 10 (toString i.plain) ++ ratio ++
    limitName (if verbose then 16 else 48) i.name ++ "\n" ++ (if verbose then (i.comment.map (· ++ "\n")).getD "" else "")

private def ambiguous (k : StreamKind) (c u : Nat) : Bool :=
  if k == .lzw then c > 2*u + 3 else c > u + u/1024 + 12

private def entryInfo (h : Header) (fname : String) (now c u : Nat) (check : Option Nat)
    (forcedUncertain : Bool) : Info :=
  { label := label h, check, date := showTime h.mtime now, packed := c, plain := u,
    unknown := forcedUncertain || ambiguous h.kind c u, name := h.name.getD (listingPath fname), comment := h.comment }

private def rawListing (a : ByteArray) (cfg : Opts) (h : Header) (fname : String) (now : Nat) (first : Bool) : Except String String := do
  let info ← match h.kind with
    | .gzip =>
      if a.size < h.start + 10 then throw "not a valid gzip file" else
      pure (entryInfo h fname now (a.size-h.start-8) (ule a (a.size-4) 4) (some (ule a (a.size-8) 4)) false)
    | .zlib =>
      let after := a.size-h.start
      let c := if after ≥ 4 then after-4 else 2^64+after-4
      let check := if fname == "<stdin>" then ube a (max h.start (a.size-4)) (min after 4)
        else if a.size ≥ 4 then ube a (a.size-4) 4 else 0
      pure (entryInfo h fname now c 0 (some check) false)
    | .zip =>
      let unknown := h.descriptor && !cfg.decompress
      pure (entryInfo h fname now h.packed h.plain (if unknown then none else some h.check) unknown)
    | .lzw =>
      let c := if a.size > h.start then a.size-h.start-1 else 2^64-1
      pure (entryInfo h fname now c 0 none false)
  return row cfg first info

private def decodeLzw (a : ByteArray) (pos : Nat) : ByteArray × Option String :=
  let r := Pig.Inflate.unlzw a (pos - 2)
  (r.out, r.error)

private def gfStep (b : Nat) : Nat := (b >>> 1) ^^^ (if bitSet b 0 then 0xedb88320 else 0)

private def gfMulAux (a : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k+1, mask, b, acc =>
    gfMulAux a k (mask >>> 1) (gfStep b) (if a &&& mask != 0 then acc ^^^ b else acc)

private def gfMul (a b : Nat) : Nat := gfMulAux a 32 0x80000000 b 0

private def crcShift : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k+1, n, factor, acc =>
    if n == 0 then acc else
    crcShift k (n/2) (gfMul factor factor) (if bitSet n 0 then gfMul factor acc else acc)

private def combine (kind : StreamKind) (left right len : Nat) : Nat :=
  if kind == .zlib then
    let prime := 65521
    let l1 := (left % 65536 + prime - 1) % prime
    let a := (l1 + right % 65536) % prime
    let b := (left / 65536 + right / 65536 + (len % prime) * l1) % prime
    a + 65536*b
  else (crcShift (len.log2+1) len 0x00800000 left) ^^^ right

private def trailer (a : ByteArray) (h : Header) (next plain check : Nat) : Except String Nat := do
  match h.kind with
  | .zlib =>
    if next+4 > a.size then throw "corrupted -- missing trailer"
    if check != ube a next 4 then throw "corrupted -- adler32 mismatch"
    return next+4
  | .gzip =>
    if next+8 > a.size then throw "corrupted -- missing trailer"
    if check != ule a next 4 then throw "corrupted -- crc32 mismatch"
    if plain % 4294967296 != ule a (next+4) 4 then throw "corrupted -- length mismatch"
    return next+8
  | .zip =>
    let mut p := next
    let mut want := h.check
    let mut u := h.plain
    let mut c := h.packed
    if h.descriptor then
      let width := if h.wide then 8 else 4
      if ule a p 4 == 0x08074b50 then p := p+4
      if p+4+2*width > a.size then throw "corrupted entry -- missing trailer"
      want := ule a p 4
      c := ule a (p+4) width
      u := ule a (p+4+width) width
      p := p+4+2*width
    if want != check then throw "corrupted entry -- crc32 mismatch"
    if u != plain || c != next-h.start then throw "corrupted entry -- length mismatch"
    return p
  | .lzw => return next

private def inflateMessage (detail : String) : String :=
  if detail.startsWith "corrupted -- " then detail
  else if detail.startsWith "incomplete" || detail == "truncated" || detail == "unexpected end of input" then
    "corrupted -- incomplete deflate data"
  else if detail.startsWith "invalid deflate data" then "corrupted -- " ++ detail
  else "corrupted -- invalid deflate data (" ++ detail ++ ")"

private def skip (path s : String) : Decoded :=
  { err := "executable: skipping: " ++ path ++ " " ++ s ++ "\n", code := 1, accepted := false }

private def diag (d : Decoded) (path s : String) (warn : Bool) : Decoded :=
  let pre := if warn then "warning" else "skipping"
  { d with err := "executable: " ++ pre ++ ": " ++ path ++ ": " ++ s ++ "\n", code := 1 }

private def restoreName (h : Header) : String :=
  let n := baseName (h.name.getD "")
  if n == "." || n == ".." then "" else n

private structure ReadEnv where
  cfg : Opts
  a : ByteArray
  path : String
  now : Nat
  firstListing : Bool
  header : Header
  inflate : ByteArray → Nat → ByteArray × Nat × Option String
  crc : ByteArray → Nat
  adler : ByteArray → Nat

private structure Acc where
  decoded : Decoded
  members : Nat := 0
  packed : Nat := 0
  plain : Nat := 0
  check : Nat := 0

private def isOutput (cfg : Opts) : Bool := !(cfg.test || cfg.list)

private def passThrough (cfg : Opts) : Bool := cfg.force && cfg.toStdout && isOutput cfg

private def failStream (env : ReadEnv) (d : Decoded) (extra : ByteArray) (msg : String) : Decoded :=
  let stdout := (env.cfg.toStdout || env.path == "<stdin>") && isOutput env.cfg
  diag { d with data := if stdout then d.data ++ extra else ByteArray.empty } env.path msg false

private def memberOK (env : ReadEnv) (s : Acc) (h : Header) (packed check : Nat) (out : ByteArray) : Acc :=
  let n := out.size
  let info := if s.members == 0 then entryInfo h env.path env.now packed n (some check) false
    else entryInfo { h with name := some "<...>", comment := env.header.comment, mtime := 0 } env.path env.now packed n (some check) false
  let d := s.decoded
  let listing := if env.cfg.list then d.listing ++ row env.cfg (env.firstListing && s.members == 0) info else d.listing
  let check' := if s.members != 0 && env.cfg.list && env.cfg.verbosity > 1 then combine h.kind s.check check n else check
  { decoded := { d with listing, data := if isOutput env.cfg then d.data ++ out else d.data },
    members := s.members+1, packed := s.packed+packed, plain := s.plain+n, check := check' }

private def finish (env : ReadEnv) (s : Acc) (warning : Option String := none) : Decoded :=
  let d := s.decoded
  let total := if s.members < 2 then "" else row env.cfg false {
    label := "      ", check := some s.check, date := "            ",
    packed := s.packed, plain := s.plain, unknown := ambiguous .gzip s.packed s.plain, name := "(total)" }
  let d := { d with listing := d.listing ++ total }
  match warning with
  | some w => diag d env.path w true
  | none => d

private def zipComment (a : ByteArray) (p check : Nat) : Option String :=
  if p + 46 > a.size || ule a p 4 != 0x02014b50 || ule a (p+16) 4 != check || ule a (p+42) 4 != 0 then none else
  let beginAt := p + 46 + ule a (p+28) 2 + ule a (p+30) 2
  let len := ule a (p+32) 2
  if len == 0 || beginAt+len > a.size then none else
  some (stringAt a beginAt ((findNul a len beginAt).getD (beginAt+len)))

private def junk : String := "trailing junk was ignored"

private def members (env : ReadEnv) : Nat → Header → Acc → Decoded
  | 0, _, s => failStream env s.decoded ByteArray.empty "corrupted -- incomplete deflate data"
  | fuel+1, h, s => Id.run do
    let (out, next, err) := env.inflate env.a h.start
    if let some msg := err then
      -- The reference's inflate-back window writes full 32K buffers while
      -- decoding. An unfinished final window is not committed on failure.
      let bytes := out.extract 0 ((out.size-1)/32768*32768)
      return failStream env s.decoded bytes (inflateMessage msg)
    if next ≤ h.start || next > env.a.size then
      return failStream env s.decoded ByteArray.empty "corrupted -- incomplete deflate data"
    let check := if h.kind == .zlib then env.adler out else env.crc out
    match trailer env.a h next out.size check with
    | .error e => return failStream env s.decoded out e
    | .ok p =>
      let entry := if h.kind == .zip && env.cfg.list && env.cfg.verbosity > 1 then { h with comment := zipComment env.a p check } else h
      let acc := memberOK env s entry (next-h.start) check out
      if p ≥ env.a.size then return finish env acc
      if h.kind == .zip then
        return finish env acc (if ule env.a p 4 == 0x04034b50 then some "entries after the first were ignored" else none)
      if h.kind == .zlib then return finish env acc (some junk)
      match getHeader env.a p env.now env.crc with
      | .ok more =>
        if more.kind == .lzw then return finish env acc
        if more.method == 8 then return members env fuel more acc
      | .error _ =>
        if passThrough env.cfg && !tagged env.a p then
          let done := finish env acc
          return { done with data := done.data ++ env.a.extract p env.a.size }
      return finish env acc (if env.cfg.verbosity > 1 then some junk else none)

private def handleLzw (env : ReadEnv) (d : Decoded) : Decoded :=
  let h := env.header
  let (data, error) := decodeLzw env.a h.start
  match error with
  | some e => failStream env d (data.extract 0 (data.size/32768*32768)) e
  | none =>
    let info := entryInfo h env.path env.now (env.a.size-h.start-1) data.size none false
    { d with data := if isOutput env.cfg then data else ByteArray.empty, listing := row env.cfg env.firstListing info }

/-- Decode with an explicit wall-clock time for calendar formatting. No filesystem
    lookup or IO is performed. The inflater takes and returns absolute byte offsets. -/
def readWithZone (z : Pig.Zone.Info) (now : Nat) (cfg : Opts) (input : ByteArray) (path : String) (_fileTime : Nat)
    (firstListing : Bool) (inflate : ByteArray → Nat → ByteArray × Nat × Option String)
    (crc adler : ByteArray → Nat) : Decoded :=
  match getHeader input 0 now crc z with
  | .error msg =>
    if passThrough cfg && !tagged input 0 then { data := input } else skip path msg
  | .ok h =>
    let stamp := h.mtime.toNat
    let h := if h.mtime == 0 then h else { h with mtime := h.mtime + Pig.Zone.offset z h.mtime.toNat }
    let now := Pig.Zone.localStamp z now
    let env : ReadEnv := { cfg, a := input, path, now, firstListing, header := h, inflate, crc, adler }
    let d : Decoded := { storedName := restoreName h, stamp := stamp }
    if cfg.list && !cfg.test then
      match rawListing input cfg h path now firstListing with
      | .ok listing => { d with listing }
      | .error e => skip path e
    else if h.kind == .lzw then handleLzw env d
    else if h.method != 8 then skip path "unknown compression method"
    else members env (input.size+1) h { decoded := d }

/-- The time argument supplies the reference clock for rendering timestamps (it
    is never substituted for an absent gzip header timestamp). -/
def read (cfg : Opts) (input : ByteArray) (path : String) (fileTime : Nat)
    (firstListing : Bool) (inflate : ByteArray → Nat → ByteArray × Nat × Option String)
    (crc adler : ByteArray → Nat) : Decoded :=
  readWithZone {} fileTime cfg input path fileTime firstListing inflate crc adler

end Pig.Reader
