import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LJ.Types
import LJ.Options
import LJ.Numeric
import LJ.Parse
import LJ.Foreign
import LJ.Strings
import LJ.Core
namespace LJ.SystemIO
open LJ.Types LJ.Core LojitaCtx.Posix

def reason : Errno → String
  | .ENOENT => "No such file or directory"
  | .EACCES => "Permission denied"
  | .EBADF => "Bad file descriptor"
  | .EISDIR => "Is a directory"
  | .ENOTDIR => "Not a directory"
  | .ESPIPE => "Illegal seek"
  | .EINVAL => "Invalid argument"
  | .ENOSPC => "No space left on device"
  | .EEXIST => "File exists"
  | .EROFS => "Read-only file system"
  | .EMFILE => "Too many open files"
  | .EAGAIN => "Resource temporarily unavailable"
  | _ => "Input/output error"

def failure (e : Errno) (p := "") : Vs := [.nil,.str (p ++ reason e),.nat e.code]

def send (fd : Nat) (s : String) : M (Option Errno) := do
  let mut b := ByteArray.mk (bytes s).toArray
  for _ in [:b.size + 1024] do
    if b.size == 0 then return none
    match ← syscall (PolyOp.mutate (.stream fd b none)).toSys (.head _) with
    | .ok n =>
      let n : Nat := n
      if n == 0 then return some .EIO
      if n >= b.size then return none
      b := b.extract n b.size
    | .err .EINTR => continue
    | .err e => return some e
    | _ => return some .EAGAIN
  return some .EIO

def writeStr (fd : Nat) (s : String) : M Unit := do
  let _ ← send fd s

def remember (i : Nat) (unread : Bytes) : M Unit :=
  modify fun s => {s with files := s.files.modify i fun h => {h with unread}}

-- Numeric scanner keeps the first non-number byte in the stream.
def moreNum (rev : Bytes) (b : UInt8) : Bool :=
  let c := Char.ofNat b.toNat
  let last := Char.ofNat (rev.headD 0).toNat
  let hex := rev.contains 120 || rev.contains 88
  c.isDigit || (c == '.' && !rev.contains 46) ||
    ((c == '+' || c == '-') && (rev.isEmpty || last.toLower == (if hex then 'p' else 'e'))) ||
    (c.toLower == 'x' && (rev == [48] || rev == [48,43] || rev == [48,45])) ||
    (hex && 'a' <= c.toLower && c.toLower <= 'f') ||
    (c.toLower == (if hex then 'p' else 'e') && !rev.isEmpty &&
      !(rev.contains b || rev.contains (b ^^^ 32)))

def readOne (i : Nat) (fmt : V) : M (Except Errno V) := do
  let h := getAt (← get).files i
  let mode := match fmt with
    | .str f => if f.startsWith "*" then (f.drop 1).toString else f
    | .num _ => "#"
    | _ => ""
  if !["a","l","L","n","#"].contains mode || (mode == "#" && fmt.ty != "number") then
    err "invalid format" "read"
  let mut left := natOf fmt
  let mut buf := h.unread
  let mut rev : Bytes := []
  let mut found := false
  for _ in [:0x7fffffffffffffff] do
    if buf.isEmpty then
      match ← syscall (PolyOp.observe (.stream h.fd 8192 none)).toSys (.head _) with
      | .ok b =>
        if b.size == 0 then break
        buf := b.data.toList
      | .err .EINTR => continue
      | .err e => remember i []; return .error e
      | _ => remember i []; return .error .EAGAIN
    if mode == "a" then
      rev := buf.reverse ++ rev
      buf := []
    else if mode == "#" then
      found := true
      rev := (buf.take left).reverse ++ rev
      let n := buf.length
      buf := buf.drop left
      left := left - n
      if left == 0 then break
    else if mode == "n" then
      if rev.isEmpty then buf := buf.dropWhile (fun b => b == 32 || (9 <= b && b <= 13))
      if let b::bs := buf then
        if !moreNum rev b then break
        rev := b::rev
        buf := bs
    else
      let part := buf.takeWhile (· != 10)
      rev := part.reverse ++ rev
      buf := buf.drop part.length
      if !buf.isEmpty then
        found := true
        if mode == "L" then rev := 10::rev
        buf := buf.drop 1
        break
  remember i buf
  if !found && rev.isEmpty && mode != "a" then return .ok .nil
  let s := strBytes rev.reverse
  return .ok (if mode == "n" then (LJ.Numeric.parseNum s).getD .nil else .str s)

def lineStdin : M (Option String) := do
  let .ok (.str s) ← readOne 0 (.str "*l") | return none
  return some s

def readStdin : M String := do
  let .ok (.str s) ← readOne 0 (.str "*a") | return ""
  return s

def register (fd : Nat) : M Nat :=
  modifyGet fun s => (s.files.size, {s with files := s.files.push {fd}})

def readFile (path : String) : M (Except String String) := do
  if path == "-" then return .ok (← readStdin)
  match ← syscall (PolyOp.acquire (.openFile none (bytes path) {cloexec := true} 0)).toSys (.tail _ (.head _)) with
  | .ok fd =>
    let i ← register fd
    let r ← readOne i (.str "*a")
    let _ ← syscall (PolyOp.release (.fd fd)).toSys (.head _)
    modify fun s => {s with files := s.files.pop}
    match r with
    | .ok (.str s) => return .ok s
    | .error e => return .error ("cannot read " ++ path ++ ": " ++ reason e)
    | _ => return .error ("cannot read " ++ path)
  | .err e => return .error ("cannot open " ++ path ++ ": " ++ reason e)
  | _ => return .error ("cannot open " ++ path ++ ": " ++ reason .EAGAIN)

def acquireFile (path mode : String) (tmp := false) : M (Except Errno Nat) := do
  let w := mode.startsWith "w"
  let a := mode.startsWith "a"
  if !w && !a && !mode.startsWith "r" then return .error .EINVAL
  let fl : OpenFlags := {
    access := if mode.contains '+' then .readWrite else if w || a then .writeOnly else .readOnly
    append := a, create := w || a, trunc := w, excl := tmp, cloexec := true }
  let p := bytes path
  match ← syscall (PolyOp.acquire (.openFile none p fl (if tmp then 384 else 438))).toSys (.tail _ (.head _)) with
  | .ok fd =>
    if tmp then
      let .ok _ ← syscall (PolyOp.mutate (.graph (.unlink none p false))).toSys (.tail _ (.head _)) |
        let _ ← syscall (PolyOp.release (.fd fd)).toSys (.head _)
        return .error .EIO
    return .ok (← register fd)
  | .err e => return .error e
  | _ => return .error .EAGAIN

def closeFile (i : Nat) : M Vs := do
  if i < 3 then return [.nil,.str "cannot close standard file"]
  let fd := (getAt (← get).files i).fd
  modify fun s => {s with files := s.files.modify i fun h => {h with closed := true, unread := []}}
  match ← syscall (PolyOp.release (.fd fd)).toSys (.head _) with
  | .ok _ => return [.bool true]
  | .err e => return failure e
  | _ => return failure .EAGAIN

def seek (i : Nat) (h : Handle) (whence : String) (off : Int) : M Vs := do
  let w : Whence ← match whence with
    | "cur" => pure .cur
    | "set" => pure .set
    | "end" => pure .end
    | _ => err "invalid option" "seek"
  let pos := if w == .cur then off - Int.ofNat h.unread.length else off
  match ← syscall (PolyOp.setAttr (.seek h.fd pos w)).toSys (.head _) with
  | .ok n => remember i []; return [.nat n]
  | .err e => return failure e
  | _ => return failure .EAGAIN

def active (i : Nat) : M Handle := do
  let h := getAt (← get).files i
  if h.closed then err "attempt to use a closed file"
  return h

def asFile (v : V) : M Nat := do
  let some i := fileIdx v | err "file expected"
  let _ ← active i
  return i

def stringArg (v : V) (d : String) : M String := do
  match v with
  | .nil => return d
  | .num _ | .str _ => showV v
  | _ => err ("string expected, got " ++ v.ty)

def readMany (i : Nat) (fs : Vs) (iter auto : Bool) : M Vs := do
  let mut out := []
  for f in (if fs.isEmpty then [V.str "*l"] else fs) do
    match ← readOne i f with
    | .error e =>
      if iter then err (reason e)
      return failure e
    | .ok v =>
      if v == .nil then
        if iter && out.isEmpty && auto then
          let _ ← closeFile i
        return (v::out).reverse
      out := v::out
  return out.reverse

def iterator (i : Nat) (own : Bool) (fs : Vs) : M Vs := do
  let mut it := "file.iter:" ++ toString i ++ (if own then ":1" else ":0")
  for f in fs do
    let fmt ← if f.ty == "number" then pure (toString (natOf f)) else stringArg f ""
    if fmt.contains ':' then err "invalid format" "lines"
    it := it ++ ":" ++ fmt
  return [.builtin it]

def lib (name : String) (args : Vs) : M Vs := do
  let a := arg args 0
  if name.startsWith "file.iter:" then
    let _::idx::own::fs := name.splitOn ":" | err "invalid iterator"
    let some i := idx.toNat? | err "invalid iterator"
    let _ ← active i
    return ← readMany i (fs.map fun f => (f.toNat?.map V.nat).getD (.str f)) true (own == "1")
  if name == "io.type" then
    let some i := fileIdx a | return [.nil]
    return [.str (if (getAt (← get).files i).closed then "closed file" else "file")]
  if name == "io.tmpfile" then
    let .ok b ← syscall (PolyOp.observe (.entropy 16)).toSys (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) |
      return failure .EIO
    let p := "/tmp/lj-" ++ String.intercalate "-" (b.data.toList.map toString)
    match ← acquireFile p "w+" true with
    | .error e => return failure e
    | .ok i => return [fileVal i]
  if name == "io.open" then
    if a == .nil then err "filename expected" "open"
    let path ← stringArg a ""
    match ← acquireFile path (← stringArg (arg args 1) "r") with
    | .error e => return failure e (path ++ ": ")
    | .ok i => return [fileVal i]
  let input := (← get).input
  let output := (← get).output
  let lines := name == "io.lines"
  if lines || name == "io.input" || name == "io.output" then
    let w := name == "io.output"
    let mut i := if w then output else input
    if a != .nil then
      if fileIdx a != none && !lines then i ← asFile a
      else
        let p ← stringArg a ""
        match ← acquireFile p (if w then "w" else "r") with
        | .error e => err (p ++ ": " ++ reason e) name
        | .ok j => i := j
    if !lines then
      modify fun s => if w then {s with output := i} else {s with input := i}
      return [fileVal i]
    let _ ← active i
    return ← iterator i (a != .nil) (args.drop 1)
  let method := name.startsWith "file."
  let i ← if method || (name == "io.close" && a != .nil) then asFile a
          else pure (if name == "io.read" then input else output)
  let h ← active i
  let vs := if method then args.drop 1 else args
  match name with
  | "io.close" | "file.close" => closeFile i
  | "io.read" | "file.read" => readMany i vs false false
  | "file.lines" => iterator i false vs
  | "file.seek" => seek i h (← stringArg (arg vs 0) "cur") (intOf (arg vs 1))
  | "file.flush" | "io.flush" | "file.setvbuf" => return [.bool true]
  | "file.write" | "io.write" =>
    if !h.unread.isEmpty then
      let r ← seek i h "cur" 0
      if arg r 0 == .nil then return r
    for v in vs do
      if v == .nil then err "string expected, got nil" "write"
      if let some e ← send h.fd (← stringArg v "") then return failure e
    return [.bool true]
  | _ => err ("unknown function " ++ name)

end LJ.SystemIO
