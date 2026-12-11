import Q.Core
import Q.Value
namespace Q.Lib
open Q.Core Q.Value

def fileMethods : List String :=
  "close puts printf flush fileno tell tello seek eof error clearerr read write getline readAsString getByte putByte".splitOn " "

def errorText (i : Int) : String :=
  match i with
  | 0 => "Success"
  | 1 => "Operation not permitted"
  | 2 => "No such file or directory"
  | 5 => "Input/output error"
  | 9 => "Bad file descriptor"
  | 13 => "Permission denied"
  | 16 => "Device or resource busy"
  | 17 => "File exists"
  | 20 => "Not a directory"
  | 21 => "Is a directory"
  | 22 => "Invalid argument"
  | 28 => "No space left on device"
  | 32 => "Broken pipe"
  | 38 => "Function not implemented"
  | 39 => "Directory not empty"
  | _ => "Unknown error " ++ toString i

def numbers (ls : List (String × Nat)) := ls.map fun (k,n) => (k,natV n)

def osNumbers := numbers
  [("O_APPEND",1024), ("O_CREAT",64), ("O_EXCL",128), ("O_RDONLY",0),
      ("O_RDWR",2), ("O_TRUNC",512), ("O_WRONLY",1), ("SIGABRT",6), ("SIGALRM",14),
      ("SIGCHLD",17), ("SIGCONT",18), ("SIGFPE",8), ("SIGILL",4), ("SIGINT",2),
      ("SIGPIPE",13), ("SIGQUIT",3), ("SIGSEGV",11), ("SIGSTOP",19), ("SIGTERM",15),
      ("SIGTSTP",20), ("SIGTTIN",21), ("SIGTTOU",22), ("SIGUSR1",10), ("SIGUSR2",12),
      ("S_IFBLK",24576), ("S_IFCHR",8192), ("S_IFDIR",16384), ("S_IFIFO",4096),
      ("S_IFLNK",40960), ("S_IFMT",61440), ("S_IFREG",32768), ("S_IFSOCK",49152),
      ("S_ISGID",1024), ("S_ISUID",2048), ("WNOHANG",1)]

def errnoNumbers := numbers
  [("EPERM",1), ("ENOENT",2), ("EIO",5), ("EBADF",9), ("EACCES",13), ("EBUSY",16),
      ("EEXIST",17), ("ENOTDIR",20), ("EISDIR",21), ("EINVAL",22), ("ENOSPC",28),
      ("EPIPE",32), ("ENOSYS",38)]

-- File state: descriptor and byte offset, mode, binary contents, EOF and error.
def handle (fd : Nat) (mode : String) (path := "") (bs : List UInt8 := []) : M Val :=
  alloc {kind := "File", scope := [fd, if mode.startsWith "a" then bs.length else 0],
         file := path, data := .str mode, elems := (bs.map fun b => natV b.toNat).toArray,
         extra := [.bool false, .bool false]}

def initLib (name : String) : M Val := do
  let methods := if name == "std" then
    "__printObject evalScript exit fdopen gc getenv getenviron loadFile loadScript open parseExtJSON popen printf puts setenv sprintf strerror tmpfile unsetenv urlGet"
    else "Worker chdir clearTimeout close dup dup2 exec getcwd getpid isatty kill lstat mkdir now open pipe read readdir readlink realpath remove rename seek setReadHandler setTimeout setWriteHandler signal sleep sleepAsync stat symlink ttyGetWinSize ttySetRaw utimes waitpid write"
  let mut ps := (methods.splitOn " ").map fun k => (k, Val.native (name ++ "." ++ k))
  if name == "std" then
    ps := ps ++ [("Error",← objectV errnoNumbers), ("in",← handle 0 "r"),
      ("out",← handle 1 "w"), ("err",← handle 2 "w")] ++
      numbers [("SEEK_SET",0),("SEEK_CUR",1),("SEEK_END",2)]
  else
    ps := ps ++ osNumbers ++ [("platform",.str "linux")]
  ps := ps.mergeSort (fun a b => decide (a.1 ≤ b.1))
  return ← alloc {kind := "Module", props := ps, consts := ps.map Prod.fst}

def pad (c : Char) (n : Nat) := String.ofList (List.replicate n c)

def fixed (x : Float) (p : Nat) : String :=
  let s := toString (truncInt (x.abs * Float.ofNat (10 ^ p) + 0.5))
  let s := pad '0' (p+1-s.length) ++ s
  if p == 0 then s else (s.dropEnd p).toString ++ "." ++ (s.takeEnd p).toString

def scientific (x : Float) (c : Char) (p : Nat) (alt : Bool) : String := Id.run do
  let gen := c == 'g' || c == 'G'
  let mut m := x.abs
  let mut e : Int := 0
  if m != 0 then
    for _ in [:325] do
      if m >= 10 then m := m / 10; e := e+1
      else if m < 1 then m := m * 10; e := e-1
      else break
  let d := if gen then p-1 else p
  let mut s := fixed m d
  if s.startsWith "10" then
    e := e+1
    s := fixed 1 d
  let exp := !gen || e < -4 || e > Int.ofNat d
  if !exp then s := fixed x (Int.ofNat d - e).toNat
  if gen && !alt && s.contains '.' then
    s := (s.dropEndWhile (· == '0')).toString
    if s.endsWith "." then s := (s.dropEnd 1).toString
  if alt && !s.contains '.' then s := s.push '.'
  if exp then
    s := s ++ (if e < 0 then "e-" else "e+") ++ (if e.natAbs < 10 then "0" else "") ++ toString e.natAbs
  return s

def formatArg (v : Val) (c : Char) (fs : List Char) (width : Nat) (prec : Option Nat) (wide : Bool) : M String := do
  let mut pre := ""
  let mut s := ""
  let mut zeros := fs.contains '0'
  if c == 's' then
    s ← str v
    s := (s.take (prec.getD s.length)).toString
    zeros := false
  else if c == 'c' then
    match v with
    | .str t => s := (t.take 1).toString
    | _ => s := String.singleton (Char.ofNat (← nat v))
    zeros := false
  else
    let signed := "difFeEgG".contains c
    if signed then pre := if fs.contains '+' then "+" else if fs.contains ' ' then " " else ""
    if "diuxXo".contains c then
      let m : Int := if wide then 18446744073709551616 else 4294967296
      let n := (← int v) % m
      let n := if signed && n >= m/2 then n-m else n
      if n < 0 then pre := "-"
      let b := if c == 'o' then 8 else if "xX".contains c then 16 else 10
      s := String.ofList (Nat.toDigits b n.natAbs)
      s := if c == 'X' then s.toUpper else s.toLower
      if fs.contains '#' && n != 0 then
        pre := if b == 8 then "0" else if c == 'x' then "0x" else if c == 'X' then "0X" else pre
      if let some p := prec then
        if p == 0 && n == 0 then s := ""
        s := pad '0' (p-s.length) ++ s
        zeros := false
    else if "fFeEgG".contains c then
      let x ← num v
      if x < 0 then pre := "-"
      s := if x.isNaN then "nan" else if x.isInf then "inf"
           else if "fF".contains c then fixed x ((prec.getD 6).min 100)
           else scientific x c ((prec.getD 6).min 100) (fs.contains '#')
      if "FEG".contains c then s := s.toUpper
    else return ← typeErr "invalid conversion specifier"
  let n := width.min 1000000 - s.length - pre.length
  return if fs.contains '-' then pre ++ s ++ pad ' ' n
    else if zeros then pre ++ pad '0' n ++ s else pad ' ' n ++ pre ++ s

def sprintf (vs : List Val) : M String := do
  let mut cs := (← str (arg vs)).toList
  let mut args := vs.drop 1
  let mut s := ""
  for _ in [:cs.length] do
    let c :: tail := cs | break
    cs := tail
    if c != '%' then s := s.push c; continue
    if cs.head? == some '%' then cs := cs.drop 1; s := s.push '%'; continue
    let fs := cs.takeWhile (fun x => "0-+ #".contains x)
    cs := cs.drop fs.length
    let mut w := 0
    let mut p := none
    for i in [:2] do
      if i == 1 then
        if cs.head? != some '.' then break
        cs := cs.drop 1
      let ds := cs.takeWhile Char.isDigit
      let mut n := (String.ofList ds).toNat?.getD 0
      if cs.head? == some '*' then
        n ← nat (arg args)
        args := args.drop 1
        cs := cs.drop 1
      else cs := cs.drop ds.length
      if i == 0 then w := n else p := some n
    let mods := cs.takeWhile (fun x => "lh".contains x)
    let k :: rest := cs.drop mods.length | return ← typeErr "invalid conversion specifier"
    let v :: more := args | return ← typeErr "missing argument for conversion"
    s := s ++ (← formatArg v k fs w p (mods.contains 'l'))
    cs := rest
    args := more
  return s

def resolve (path : String) : M String := do
  if path == "" then return ""
  let cwd := (← get).cwd
  let p := if path.startsWith "/" then path else cwd ++ "/" ++ path
  let parts := (p.splitOn "/").foldl (fun xs x =>
    if x == "" || x == "." then xs else if x == ".." then xs.drop 1 else x :: xs) []
  return "/" ++ String.intercalate "/" parts.reverse

def findFd (fd : Nat) : M Val := do
  let h := (← get).heap
  for i in [:h.size] do
    let o := h[i]?.getD {}
    if o.kind == "File" && o.scope.head? == some fd then return .ref i
  if fd < 3 then return ← handle fd (if fd == 0 then "r" else "w")
  return .null

def nextFd : M Nat := do
  let h := (← get).heap
  let mut used := []
  for o in h do
    if o.kind == "File" then used := o.scope.headD 0 :: used
  for i in [3:h.size+4] do
    if !used.contains i then return i
  return h.size+4

def negErr (e : Nat) := intV (-Int.ofNat e)
def report (v : Val) (e : Nat) : M Unit := do
  if v.isRef then put v "errno" (natV e)

def openPath (raw mode : String) (flags : Nat) (os : Bool) (err : Val) : M Val := do
  let path ← resolve raw
  let create := flags &&& 64 != 0
  let trunc := flags &&& 512 != 0
  let excl := flags &&& 128 != 0
  let mut r ← if trunc && create && !excl then perform (.write path []) else perform (.read path)
  if r.errno == 2 && create || r.errno == 0 && trunc && !create then
    r ← perform (.write path [])
  else if excl && r.errno == 0 then r := {errno := 17}
  report err r.errno
  if r.errno != 0 then return if os then negErr r.errno else .null
  let fd ← nextFd
  let v ← handle fd mode path r.bytes
  return if os then natV fd else v

def bytesOf (xs : List Val) : List UInt8 := xs.map fun
  | .num x => (truncInt x % 256).toNat.toUInt8
  | _ => 0

def asText (bs : List UInt8) :=
  (String.fromUTF8? bs.toByteArray).getD (String.ofList (bs.map fun x => Char.ofNat x.toNat))

def fileCall (name : String) (v : Val) (args : List Val) (os : Bool) : M Val := do
  let o ← obj v
  if o.kind != "File" then
    if os then return negErr 9
    return ← typeErr "not a file"
  let fd :: pos :: _ := o.scope | return ← typeErr "file is closed"
  let mode := match o.data with | .str s => s | _ => ""
  let a := arg args
  let b := arg args 1
  let c := arg args 2
  match name with
  | "close" => changeObj v fun x => {x with scope := []}; return natV 0
  | "flush" => return .undef
  | "tell" => return natV pos
  | "tello" => return .big pos
  | "eof" => return arg o.extra
  | "error" => return arg o.extra 1
  | "clearerr" =>
    changeObj v fun x => {x with extra := [.bool false,.bool false]}
    return .undef
  | "seek" =>
    if fd < 3 then return negErr 29
    let origin ← nat b
    let n := (← int a) + Int.ofNat (if origin == 1 then pos else if origin == 2 then o.elems.size else 0)
    if n < 0 || origin > 2 then return negErr 22
    changeObj v fun x => {x with scope := [fd,n.toNat], extra := [.bool false, arg o.extra 1]}
    if os then return match a with | .big _ => .big n | _ => intV n
    return natV 0
  | "fileno" => return natV fd
  | _ => pure ()
  let raw := name == "read" || name == "write"
  let off ← if raw then nat b else pure 0
  let len ← if raw then nat c else pure 0
  let buf := (← obj a).elems
  if raw && off + len > buf.size then return ← rangeErr "ArrayBuffer overflow"
  if ["puts","printf","write","putByte"].contains name then
    let bs ← match name with
      | "write" => pure (bytesOf (buf.extract off (off+len)).toList)
      | "putByte" => do pure [((← int a) % 256).toNat.toUInt8]
      | "printf" => do pure (← sprintf args).toUTF8.data.toList
      | _ => do pure (String.join (← args.mapM str)).toUTF8.data.toList
    let mut e := 0
    if mode == "r" then e := 9
    else if fd == 1 || fd == 2 then emit (asText bs) (fd == 2)
    else if bs != [] then
      let p := if mode.startsWith "a" then o.elems.size else pos
      if p > o.elems.size + 16777216 then return ← rangeErr "file too large"
      let old := bytesOf o.elems.toList
      let data := old.take p ++ List.replicate (p-old.length) 0 ++ bs ++ old.drop (p+bs.length)
      if o.file != "" then e := (← perform (.write o.file data)).errno
      if e == 0 then
        changeObj v fun x => {x with scope := [fd,p+bs.length], elems := (data.map fun u => natV u.toNat).toArray}
    if e != 0 then
      changeObj v fun x => {x with extra := [arg o.extra,.bool true]}
      if os then return negErr e
    return if raw then natV (if e == 0 then bs.length else 0) else .undef
  if fd == 0 && (← get).stdin.isNone then
    let input := asText (← perform .input).bytes
    modify fun s => {s with stdin := some input}
    changeObj v fun x => {x with elems := input.toUTF8.data.map fun u => natV u.toNat}
  let xs := (← obj v).elems
  let bad := mode == "w" || mode == "a"
  if bad && os then return negErr 9
  let avail := if bad then 0 else xs.size - pos
  let mut count := match name with
    | "read" => len
    | "getByte" => 1
    | _ => avail+1
  if name == "readAsString" && !a.isU then count ← nat a
  if name == "getline" then
    for i in [pos:pos+avail] do
      if let .num n := xs[i]?.getD .undef then
        if n == 10 then count := i-pos+1; break
  let n := min avail count
  let slice := xs.extract pos (pos+n)
  let eof := if n < count && !bad then Val.bool true else arg o.extra
  changeObj v fun x => {x with scope := [fd,pos+n], extra := [eof,if bad then .bool true else arg o.extra 1]}
  match name with
  | "read" =>
    changeObj a fun x => {x with elems := buf.extract 0 off ++ slice ++ buf.extract (off+n) buf.size}
    return natV n
  | "getByte" => return slice[0]?.getD (intV (-1))
  | "getline" =>
    if n == 0 then return .null
    let s := asText (bytesOf slice.toList)
    return .str (if s.endsWith "\n" then (s.dropEnd 1).toString else s)
  | _ => return .str (asText (bytesOf slice.toList))

def stdCall (name : String) (args : List Val) : M Val := do
  let a := arg args
  let b := arg args 1
  let c := arg args 2
  match name with
  | "std.puts" => emit (String.join (← args.mapM str))
  | "std.printf" => emit (← sprintf args)
  | "std.sprintf" => return .str (← sprintf args)
  | "std.__printObject" => emit (← inspect a)
  | "std.exit" => throw (.stop (((← int a) % 256).toNat))
  | "std.getenv" =>
    let k ← str a
    return (((← get).env.lookup k).map Val.str).getD .undef
  | "std.getenviron" => return ← objectV ((← get).env.map fun (k,v) => (k,.str v))
  | "std.setenv" =>
    let k ← str a
    let s ← str b
    modify fun t => {t with env := putPair t.env k s}
  | "std.unsetenv" =>
    let k ← str a
    modify fun t => {t with env := t.env.filter (·.1 != k)}
  | "std.strerror" => return .str (errorText (← int a))
  | "std.loadFile" =>
    let r ← perform (.read (← resolve (← str a)))
    return if r.errno == 0 then .str (asText r.bytes) else .null
  | "std.open" =>
    let m ← str b
    let base := (m.take 1).toString
    if !["r","w","a"].contains base then return ← typeErr "invalid mode"
    let flags := (if base == "r" then 0 else if base == "w" then 576 else 64) +
      (if m.contains 'x' then 128 else 0)
    return ← openPath (← str a) (if m.contains '+' then base ++ "+" else base) flags false c
  | "std.tmpfile" => report a 0; return ← handle (← nextFd) "w+"
  | "std.fdopen" =>
    let f ← findFd (← nat a)
    report c (if f.nil then 9 else 0)
    return f
  | "std.popen" | "std.urlGet" => return .null
  | _ => pure ()
  return .undef

def pairResult (v : Val) (e : Nat) := arrayV [if e == 0 then v else .null, natV e]

def fsCall (name : String) (a b : Val) : M Val := do
  let p ← resolve (← str a)
  match name with
  | "os.open" =>
    let f ← nat b
    let m := if f &&& 1024 != 0 then (if f &&& 2 != 0 then "a+" else "a")
      else if f &&& 2 != 0 then "r+" else if f &&& 1 != 0 then "w" else "r"
    return ← openPath p m f true .undef
  | "os.readdir" =>
    let r ← perform (.listDir p)
    let ns := if r.errno == 0 then [".",".."].filter (fun x => !r.names.contains x) ++ r.names else []
    return ← arrayV [← arrayV (ns.map Val.str),natV r.errno]
  | "os.stat" | "os.lstat" | "os.realpath" | "os.chdir" =>
    let r ← perform (.stat p (name != "os.lstat"))
    if name == "os.chdir" then
      if r.errno == 0 then
        if let some m := r.stat.lookup "mode" then
          if (← nat m) &&& 61440 != 16384 then return negErr 20
        modify fun s => {s with cwd := p}
      return negErr r.errno
    if name == "os.realpath" then return ← arrayV [.str (if r.errno == 0 then p else ""),natV r.errno]
    return ← pairResult (← objectV r.stat) r.errno
  | "os.mkdir" =>
    let mode ← if b.isU then pure 493 else nat b
    return negErr (← perform (.mkdir p mode)).errno
  | "os.remove" =>
    let r ← perform (.remove p false)
    if r.errno == 21 then return negErr (← perform (.remove p true)).errno
    return negErr r.errno
  | "os.rename" => return negErr (← perform (.rename p (← resolve (← str b)))).errno
  | "os.symlink" => return negErr (← perform (.link (← str a) (← resolve (← str b)))).errno
  | "os.readlink" =>
    let r ← perform (.readlink p)
    return ← arrayV [.str (asText r.bytes),natV r.errno]
  | _ => return negErr 38

def libCall (call : Call) (name : String) (recv : Val) (args : List Val) : M Val := do
  if name.startsWith "File." then return ← fileCall (name.drop 5).toString recv args false
  if name.startsWith "std." then return ← stdCall name args
  let a := arg args
  let b := arg args 1
  match name with
  | "os.getcwd" => return ← pairResult (.str (← get).cwd) 0
  | "os.now" => return natV (← get).now
  | "os.isatty" => return .bool ((← perform (.tty (← nat a))).errno == 0)
  | "os.utimes" => return negErr (← perform (.times (← resolve (← str a)) (← nat b) (← nat (arg args 2)))).errno
  | "os.ttyGetWinSize" => return .null
  | "os.getpid" => return natV 1
  | "os.close" | "os.seek" | "os.read" | "os.write" =>
    let fd ← int a
    if fd < 0 then return negErr 9
    return ← fileCall (name.drop 3).toString (← findFd fd.toNat) (args.drop 1) true
  | "os.setTimeout" =>
    if !(← callable a) then return ← typeErr "not a function"
    let d ← nat b
    let h ← alloc {kind := "Timer", data := a, scope := [d]}
    modify fun s => {s with jobs := s.jobs ++ [{fn := a, delay := d}]}
    return h
  | "os.clearTimeout" =>
    let t ← obj a
    if t.kind == "Timer" then
      modify fun s => {s with jobs := s.jobs.eraseP fun j => equal j.fn t.data && t.scope.head? == some j.delay}
      changeObj a fun o => {o with scope := []}
    return .undef
  | "os.sleep" => return natV 0
  | "os.sleepAsync" => return ← call (.native "Promise.resolve") .undef [] false
  | "os.signal" | "os.setReadHandler" | "os.setWriteHandler" | "os.ttySetRaw" => return .undef
  | _ => return ← fsCall name a b

end Q.Lib
