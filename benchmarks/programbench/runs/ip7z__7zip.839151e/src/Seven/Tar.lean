import LojitaCtx.Posix.Types
import Seven.Types
namespace Seven.Tar
open Seven.Types LojitaCtx.Posix

private abbrev Attrs := List (String × String)

private def attr? (as : Attrs) (k : String) : Option String :=
  (as.find? (fun p => p.1 == k)).map Prod.snd

private def divBlk (n : Nat) := (n + 511) / 512
private def padded (n : Nat) := 512 * divBlk n
private def zpad (n : Nat) : Bytes := List.replicate n 0
private def field (n : Nat) (v : Bytes) : Bytes :=
  let s := v.take n
  s ++ zpad (n - s.length)

private inductive Dialect | gnu | pax | ustar
  deriving DecidableEq, Inhabited

private def dialect (o : Options) : Except String Dialect := do
  let choice := (o.val? "-mm=").orElse fun _ => (o.val? "-m0=").orElse fun _ =>
    (o.val? "-ttar:").orElse fun _ => o.val? "-ttar."
  match (choice.getD "gnu").toLower with
  | "gnu" | "tar.gnu" | "copy" | "" => return .gnu
  | "pax" | "posix" | "tar.pax" => return .pax
  | "ustar" | "ustar0" | "tar.ustar" => return .ustar
  | v => throw ("Unknown TAR dialect: " ++ v)

private def octFits (w n : Nat) : Bool := n < 1 <<< (3*(w-1))
private def octal (w n : Nat) : Bytes :=
  ((List.range (w-1)).reverse.map fun i => UInt8.ofNat (48 + (n >>> (3*i)) % 8)) ++ [0]

private def numField (d : Dialect) (w n : Nat) : Except String Bytes := do
  if octFits w n then return octal w n
  if d == .pax then return octal w 0
  if d == .gnu && n < 1 <<< (8*w-2) then
    return (List.range w).map fun i =>
      UInt8.ofNat ((n >>> (8*(w-1-i))) ||| (if i == 0 then 128 else 0))
  throw "Number does not fit TAR header"

private def headSum (h : Bytes) : Nat := h.foldl (fun n c => n+c.toNat) 0

private structure Header where
  path : Bytes := []
  pre : Bytes := []
  mode : Nat := 0
  uid : Nat := 0
  gid : Nat := 0
  size : Nat := 0
  time : Nat := 0
  flag : UInt8 := 48
  link : Bytes := []
  user : Bytes := []
  group : Bytes := []
  major : Nat := 0
  minor : Nat := 0

private def header (d : Dialect) (h : Header) : Except String Bytes := do
  let left := field 100 h.path ++ octal 8 (h.mode % 4096) ++ (← numField d 8 h.uid) ++
    (← numField d 8 h.gid) ++ (← numField d 12 h.size) ++ (← numField d 12 h.time)
  let magic := if d == .gnu then b "ustar  " ++ [0] else b "ustar" ++ [0,48,48]
  let ma ← numField d 8 h.major
  let mi ← numField d 8 h.minor
  let dev := if d == .gnu && !(h.flag == 51 || h.flag == 52) then zpad 16
    else ma ++ mi
  let right := [h.flag] ++ field 100 h.link ++ magic ++ field 32 h.user ++ field 32 h.group ++
    dev ++ field 155 h.pre ++ zpad 12
  let check := octal 7 (headSum left + 8*32 + headSum right) ++ [32]
  return left ++ check ++ right

-- The POSIX prefix and name fields contain bytes, not Unicode scalar counts.
private def splitPath? (xs : Bytes) : Option (Bytes × Bytes) := Id.run do
  let n := xs.length
  if n ≤ 100 then return some ([], xs)
  if n > 256 then return none
  let mut best := none
  let mut i := 0
  for x in xs do
    if x == 47 && i > 0 && i ≤ 155 && i+1 < n && n-(i+1) ≤ 100 then
      best := some i
    i := i+1
  return best.map (fun j => (xs.take j, xs.drop (j+1)))

private def fracTime (ns : Nat) : String :=
  let frac := ns % 1000000000
  let s := toString (ns/1000000000)
  if frac == 0 then s else
    let ds := (toString (1000000000+frac)).toList.drop 1
    s ++ "." ++ String.ofList ((ds.reverse.dropWhile (· == '0')).reverse)

-- One PAX record includes its decimal length, the space, and the final LF.
private def paxRec (k v : String) : Bytes :=
  let tail := [32] ++ b k ++ [61] ++ b v ++ [10]
  let n := tail.length
  let d := (toString n).length
  let n' := n+d
  b (toString (if (toString n').length == d then n' else n'+1)) ++ tail

private def metaBlock (d : Dialect) (name : String) (flag : UInt8) (value : Bytes)
    (stamp : Nat) : Except String Bytes := do
  let n := value.length
  let h ← header d { path := b name, flag := flag, size := n, mode := 0o644, time := stamp }
  return h ++ value ++ zpad (padded n - n)

private def kind (e : Entry) : UInt8 :=
  if e.isDir then 53
  else if ((attr? e.props "Symbolic Link").getD "") != "" then 50
  else if ((attr? e.props "Hard Link").getD "") != "" then 49
  else match (e.mode / 4096) % 16 with
    | 1 => 54
    | 2 => 51
    | 6 => 52
    | 4 => 53
    | 10 => 50
    | _ => if attr? e.props "Typeflag" == some "7" then 55 else 48

private def propNat (e : Entry) (k : String) : Except String Nat := do
  match attr? e.props k with
  | some s =>
    if s.isEmpty then return 0
    match s.toNat? with
    | some n => return n
    | none => throw ("Invalid TAR " ++ k)
  | none => return 0

private def omittedTime (o : Options) : Bool :=
  o.has "-mtm-" || o.has "-mtm=off" || o.has "-mtm=0"

private def supportedPaxExtra (k : String) : Bool :=
  !(["path","linkpath","size","uid","gid","uname","gname","mtime"].contains k) &&
    !(k.startsWith "GNU.sparse.") && k != "SCHILY.realsize"

private def encodeOne (d : Dialect) (o : Options) (e : Entry) : Except String Bytes := do
  let t := kind e
  let nm := if t == 53 && !(e.name.endsWith "/") then e.name ++ "/" else e.name
  let path := b nm
  let lnk := if t == 49 then (attr? e.props "Hard Link").getD ""
    else if t == 50 then (attr? e.props "Symbolic Link").getD (str e.data) else ""
  let lb := b lnk
  let user := (attr? e.props "User").getD ""
  let grp := (attr? e.props "Group").getD ""
  if e.name.isEmpty || path.contains 0 || lb.contains 0 || (b user).contains 0 || (b grp).contains 0 then
    throw "Invalid TAR name"
  let uid ← propNat e "User ID"
  let gid ← propNat e "Group ID"
  let major ← propNat e "Device Major"
  let minor ← propNat e "Device Minor"
  let data := if t == 48 || t == 55 then e.data else []
  let n := data.length
  let ns := if omittedTime o then 0 else e.mtimeNs
  let stamp := ns / 1000000000
  let mode := if e.mode != 0 then e.mode % 4096 else
    if t == 53 then 0o755 else if t == 50 then 0o777 else 0o644
  let split := if d == .gnu then (if path.length ≤ 100 then some ([],path) else none) else splitPath? path
  let (pre, base) := split.getD ([],path.take 100)
  let mut ex : Array Bytes := #[]
  if d == .gnu then
    if lb.length > 100 then ex := ex.push (← metaBlock d "././@LongLink" 75 (lb ++ [0]) 0)
    if split.isNone then ex := ex.push (← metaBlock d "././@LongLink" 76 (path ++ [0]) 0)
  else if d == .pax then
    let mut kv : Array (String × String) := #[]
    if split.isNone || path.any (· ≥ 128) then kv := kv.push ("path",nm)
    if lb.length > 100 || lb.any (· ≥ 128) then kv := kv.push ("linkpath",lnk)
    if ns % 1000000000 != 0 || !(octFits 12 stamp) then kv := kv.push ("mtime",fracTime ns)
    if !(octFits 12 n) then kv := kv.push ("size",toString n)
    if !(octFits 8 uid) then kv := kv.push ("uid",toString uid)
    if !(octFits 8 gid) then kv := kv.push ("gid",toString gid)
    if (b user).length > 32 then kv := kv.push ("uname",user)
    if (b grp).length > 32 then kv := kv.push ("gname",grp)
    if !(octFits 8 major) then kv := kv.push ("SCHILY.devmajor",toString major)
    if !(octFits 8 minor) then kv := kv.push ("SCHILY.devminor",toString minor)
    if let some s := attr? e.props "Comment" then
      if !s.isEmpty then kv := kv.push ("comment",s)
    for (k,v) in e.props do
      if k.startsWith "PAX." then
        let key := (k.drop 4).toString
        if supportedPaxExtra key && !(kv.any (fun p => p.1 == key)) then
          if key.isEmpty || (b key).any (fun x => x == 61 || x == 10 || x == 0) then
            throw "Invalid PAX keyword"
          kv := kv.push (key,v)
    if !kv.isEmpty then
      let val := kv.toList.flatMap (fun (k,v) => paxRec k v)
      ex := ex.push (← metaBlock d "PaxHeaders/entry" 120 val (if octFits 12 stamp then stamp else 0))
  else
    if split.isNone || lb.length > 100 || (b user).length > 32 || (b grp).length > 32 then
      throw "Name does not fit USTAR header"
  let h ← header d {
    path := base, pre := pre, mode := mode, uid := uid, gid := gid, size := n,
    time := stamp, flag := t, link := lb, user := b user, group := b grp, major := major, minor := minor }
  return ex.toList.flatten ++ h ++ data ++ zpad (padded n - n)

/-- Write an uncompressed TAR stream, including both end-of-archive records. -/
def encode (es : List Entry) (o : Options) : Except String Bytes := do
  let d ← dialect o
  let chunks ← es.mapM (encodeOne d o)
  return (chunks ++ [zpad 1024]).flatten


private def ctext (xs : Bytes) : Bytes := xs.takeWhile (· != 0)

private def slice (a : Array UInt8) (pos n : Nat) : Bytes :=
  (a.extract pos (pos+n)).toList

-- Fixed width numeric fields: traditional octal, or GNU's signed base-256.
-- Missing values and the number zero are distinct for the listing properties.
private def getNumber (xs : Bytes) (isTime := false) : Except String (Option Nat) := do
  if let x :: tl := xs then
    if x ≥ 128 then
      if x ≥ 192 then
        if isTime then return some 0
        throw "Negative TAR number"
      return some (tl.foldl (fun n c => 256*n+c.toNat) (x.toNat-128))
  let rest := xs.dropWhile (· == 32)
  let digits := rest.takeWhile (fun x => x ≥ 48 && x ≤ 55)
  if !((rest.drop digits.length).all (fun x => x == 32 || x == 0)) then
    throw "Invalid TAR number"
  if digits.isEmpty then return none
  return some (digits.foldl (fun n c => 8*n+(c.toNat-48)) 0)

private def checkHeader (h : Array UInt8) : Except String Unit := do
  let some want ← getNumber (slice h 148 8) | throw "Invalid TAR checksum"
  let parts := slice h 0 148 ++ slice h 156 356
  let sum := headSum parts + 8*32
  -- Some historical writers summed signed chars instead.
  if want != sum && want + 256*(parts.filter (· ≥ 128)).length != sum then
    throw "TAR header checksum error"

private def decimal? (xs : Bytes) : Option Nat := do
  if xs.isEmpty || !(xs.all (fun c => c ≥ 48 && c ≤ 57)) then none else
    return xs.foldl (fun n c => n*10 + (c.toNat-48)) 0

private def parsePax (val : Bytes) : Except String Attrs :=
  loop val.length val []
where
  loop : Nat → Bytes → Attrs → Except String Attrs
    | _, [], acc => pure acc
    | 0, _ :: _, _ => throw "Invalid PAX record"
    | fuel+1, xs@(_ :: _), acc => do
      let ds := xs.takeWhile (fun c => c ≥ 48 && c ≤ 57)
      if ds.length > 20 then throw "Invalid PAX length"
      let some n := decimal? ds | throw "Invalid PAX length"
      if n < ds.length+4 then throw "Invalid PAX length"
      let recBytes := xs.take n
      if recBytes.length != n || recBytes[ds.length]? != some 32 ||
          recBytes.getLast? != some 10 then throw "Invalid PAX record"
      let body := (recBytes.drop (ds.length+1)).take (n-ds.length-2)
      let key := body.takeWhile (· != 61)
      if key.isEmpty || key.length == body.length || key.contains 0 then
        throw "Invalid PAX keyword"
      loop fuel (xs.drop n) ((str key, str (body.drop (key.length+1))) :: acc)

private def timeNs (s : String) : Except String Nat := do
  let neg := s.startsWith "-"
  let ss := if neg then (s.drop 1).toString else s
  let segs := ss.splitOn "."
  let some whole := decimal? (b (segs.headD "")) | throw "Invalid PAX time"
  let f := b (segs[1]?.getD "")
  if segs.length > 2 || !(f.all (fun c => c ≥ 48 && c ≤ 57)) then throw "Invalid PAX time"
  let frac := (decimal? (f.take 9)).getD 0
  return if neg then 0 else whole*1000000000 + frac*10^(9-f.length)

private def digits2 (n : Nat) : String := (if n < 10 then "0" else "") ++ toString n

private def showUTC (ns : Nat) : String :=
  let s := ns/1000000000
  let z := s / 86400 + 719468
  let day := z % 146097
  let y := (day - day/1460 + day/36524 - day/146096)/365
  let dy := day - (365*y+y/4-y/100)
  let mp := (5*dy+2)/153
  let m := if mp < 10 then mp+3 else mp-9
  let yr := (z/146097)*400+y+(if m ≤ 2 then 1 else 0)
  toString yr ++ "-" ++ digits2 m ++ "-" ++ digits2 (dy-(153*mp+2)/5+1) ++ " " ++
    digits2 ((s/3600)%24) ++ ":" ++ digits2 ((s/60)%60) ++ ":" ++ digits2 (s%60)

private def extend (kvs : Attrs) (key : String) (fallback : String) : String :=
  match attr? kvs key with
  | some s => if s.isEmpty then fallback else s
  | none => fallback

private def numAttr (kvs : Attrs) (key : String) (fallback : Option Nat) : Except String (Option Nat) := do
  match extend kvs key "" with
  | "" => return fallback
  | v =>
    let some n := decimal? (b v) | throw ("Invalid PAX " ++ key)
    return some n

private def dirName (s : String) : String :=
  let v := String.ofList ((s.toList.reverse.dropWhile (· == '/')).reverse)
  if v == "" then s else v

private def modeText (mode : Nat) : String :=
  let ty := match mode / 4096 with
    | 1 => 'p' | 2 => 'c' | 4 => 'd' | 6 => 'b' | 10 => 'l' | _ => '-'
  let bit := fun (i : Nat) => mode.testBit i
  let r := fun i => if bit i then 'r' else '-'
  let w := fun i => if bit i then 'w' else '-'
  let x := fun i s (c u : Char) =>
    if bit s then (if bit i then c else u) else (if bit i then 'x' else '-')
  String.ofList [ty,r 8,w 7,x 6 11 's' 'S',r 5,w 4,x 3 10 's' 'S',r 2,w 1,x 0 9 't' 'T']

private def fmtNum (n : Option Nat) := (n.map toString).getD ""

private structure ReadState where
  entries : List Entry := []
  globalAttrs : Attrs := []
  nextAttrs : Attrs := []
  pendingMeta : Bool := false
  headers : Nat := 0
  tags : List String := []

private def addTags (xs ys : List String) : List String :=
  ys.foldl (fun acc y => if acc.contains y then acc else acc ++ [y]) xs

private def finishTar (pos : Nat) (s : ReadState) : Except String Archive := do
  if s.pendingMeta then throw "Missing TAR member after extended header"
  return { format := "tar", size := pos, entries := s.entries.reverse,
           props := [("Headers Size",toString s.headers),("Code Page","UTF-8"),
             ("Characteristics",String.intercalate " " s.tags)] }

private def zeroEnd (a : Array UInt8) (pos : Nat) : Nat := Id.run do
  let mut p := pos
  for _ in [0:(a.size-pos)/512] do
    if !(a.extract p (p+512)).all (· == 0) then break
    p := p+512
  return p

private def readEntry (h : Array UInt8) (data : Bytes) (packed : Nat) (as : Attrs)
    (gnu posix pax : Bool) : Except String (Entry × List String) := do
  let f : UInt8 := h[156]?.getD 0
  let fieldText := fun p n => str (ctext (slice h p n))
  let shortName := fieldText 0 100
  let pre := if posix then fieldText 345 155 else ""
  let path := extend as "path" (if pre.isEmpty then shortName else pre ++ "/" ++ shortName)
  if path.isEmpty || (b path).contains 0 then throw "Invalid TAR path"
  let dir := f == 53 || ((f == 0 || f == 48) && path.endsWith "/")
  let nm := if dir then dirName path else path
  let link := extend as "linkpath" (fieldText 157 100)
  let user := extend as "uname" (fieldText 265 32)
  let grp := extend as "gname" (fieldText 297 32)
  let uid ← numAttr as "uid" (← getNumber (slice h 108 8))
  let gid ← numAttr as "gid" (← getNumber (slice h 116 8))
  let perm := (← getNumber (slice h 100 8)).getD 0
  let kindBits := if dir then 4 else match f.toNat with
    | 50 => 10 | 51 => 2 | 52 => 6 | 54 => 1 | _ => 8
  let mode := 4096*kindBits+perm%4096
  let mt := extend as "mtime" ""
  let stamp ← if mt.isEmpty then
      pure ((← getNumber (slice h 136 12) true).getD 0 * 1000000000)
    else timeNs mt
  let atime := extend as "atime" ""
  let accessed ← if atime.isEmpty then pure "" else pure (showUTC (← timeNs atime))
  let ctime := extend as "LIBARCHIVE.creationtime" (extend as "SCHILY.birthtime" "")
  let created ← if ctime.isEmpty then pure "" else pure (showUTC (← timeNs ctime))
  let isDevice := f == 51 || f == 52
  let major ← if isDevice then numAttr as "SCHILY.devmajor" (← getNumber (slice h 329 8)) else pure none
  let minor ← if isDevice then numAttr as "SCHILY.devminor" (← getNumber (slice h 337 8)) else pure none
  let asc := ([path, link, user, grp].all fun v => (b v).all (· < 128))
  let tags := [(if gnu then "GNU" else if posix then "USTAR" else "V7")] ++
    (if pax then ["PAX"] else []) ++ [if asc then "ASCII" else "UTF-8"]
  let cs := if f == 0 then tags else String.singleton (Char.ofNat f.toNat) :: tags
  let body := if f == 50 then b link else data
  let entry : Entry := {
    name := nm, size := body.length, data := body, mtimeNs := stamp,
    mode := mode, packed := some packed, isDir := dir,
    props := [("Created",created),("Accessed",accessed),("Mode",modeText mode),
      ("User",user),("Group",grp),("User ID",fmtNum uid),("Group ID",fmtNum gid),
      ("Symbolic Link",if f == 50 then link else ""),("Hard Link",if f == 49 then link else ""),
      ("Characteristics",String.intercalate " " cs),("Comment",extend as "comment" ""),
      ("Device Major",fmtNum major),("Device Minor",fmtNum minor)] }
  return (entry,tags)

private def readTar (a : Array UInt8) : Nat → Nat → ReadState → Except String Archive
  | 0, _, _ => throw "Invalid TAR block count"
  | fuel+1, pos, s => do
    if pos == a.size then return ← finishTar pos s
    if pos+512 > a.size then throw "Unexpected end of TAR header"
    let h := a.extract pos (pos+512)
    if h.all (· == 0) then
      let last := zeroEnd a pos
      return ← finishTar last { s with headers := s.headers + (last-pos) }
    checkHeader h
    let f : UInt8 := h[156]?.getD 0
    let isPax := f == 120 || f == 103 || f == 88
    let isMeta := isPax || f == 76 || f == 75
    let as := s.nextAttrs ++ s.globalAttrs
    if f == 83 || (!isMeta && as.any (fun p => p.1.startsWith "GNU.sparse." || p.1 == "SCHILY.realsize")) then
      throw "Unsupported sparse TAR member"
    let rawSize ← getNumber (slice h 124 12)
    let n ← if isMeta then pure (rawSize.getD 0) else pure ((← numAttr as "size" rawSize).getD 0)
    let stored := padded n
    let startData := pos+512
    let stopPos := startData+stored
    if stopPos > a.size then throw "Unexpected end of TAR data"
    let val := slice a startData n
    if isMeta then
      let kvs ← if isPax then parsePax val else
        pure [(if f == 76 then "path" else "linkpath", str (ctext val))]
      let st := { s with headers := s.headers + 512 + stored }
      if f == 103 then
        return ← readTar a fuel stopPos {st with globalAttrs := kvs ++ s.globalAttrs}
      else
        return ← readTar a fuel stopPos {st with nextAttrs := kvs ++ s.nextAttrs, pendingMeta := true}
    let magic := slice h 257 6
    let gnu := magic == b "ustar "
    let posix := magic == b "ustar" ++ [0]
    let pax := !gnu && !as.isEmpty
    let (entry, tags) ← readEntry h val stored as gnu posix pax
    readTar a fuel stopPos { s with
      entries := entry :: s.entries, headers := s.headers+512,
      nextAttrs := [], pendingMeta := false, tags := addTags s.tags tags }

/-- Decode headers and payloads in wire order. Filesystem policy belongs to the caller. -/
def decode (_name : String) (bs : Bytes) (_o : Options) : Except String Archive := do
  let a := bs.toArray
  if a.size < 512 then throw "Is not archive"
  readTar a (a.size/512+1) 0 {}

end Seven.Tar
