import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Eye.Types
import Eye.Compact
import Eye.Compress
import Eye.Zstd
import Eye.Format
import Eye.Pages
import Eye.Cli
import Eye.Screen
import Eye.View
import Eye.Info
import Eye.Groups
import Eye.Arrow
import Eye.Brotli
namespace Eye.Main
open LojitaCtx.Posix Eye.Types Eye.Screen Eye.View

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def str (b : Bytes) := (String.fromUTF8? b.toByteArray).getD ""
def val {α : Type} (r : Ret α) (d : α) := match r with | .ok x => x | _ => d

structure Session where
  path : String
  term : Termios
  pid : Nat
  trace : String
  plain : Bool
  table : Table := default
  file : ByteArray := ByteArray.empty
  cur : Cursor := {}
  prev : Canvas := empty 0 0
  keys : List String := []

inductive Phase where
  | start
  | load (s : Session)
  | reading (s : Session) (fd size : Nat) (bs : ByteArray)
  | draw (s : Session) (sz : Winsize)
  | poll (s : Session)
  | write (fd : Nat) (bs : ByteArray) (after : Phase)
  | finish (rc : UInt32)

def output (fd : Nat) (s : String) (after : Phase) :=
  if s.isEmpty then after else Phase.write fd s.toUTF8 after

def error (msg : String) :=
  let msg := ((((msg.replace "\\" "\\\\").replace "\"" "\\\"").replace "\n" "\\n").replace "\r" "\\r").replace "\t" "\\t"
  output 2 ("Error: Custom { kind: Other, error: \"" ++ msg ++ "\" }\n") (.finish 1)

def osError (e : Errno) :=
  let msg := match e with
    | .ELOOP => "Too many levels of symbolic links"
    | .ENOTDIR => "Not a directory"
    | .EISDIR => "External: Is a directory"
    | .EACCES => "Permission denied"
    | .ENAMETOOLONG => "File name too long"
    | .ENXIO => "No such device or address"
    | .EPERM => "Operation not permitted"
    | _ => "No such file or directory"
  error (msg ++ " (os error " ++ toString e.code ++ ")")

def panicText (pid : Nat) (trace loc detail : String) :=
  "\nthread 'main' (" ++ toString pid ++ ") panicked at " ++ loc ++ ":\n" ++ detail ++ "\n" ++
  (if trace == "0" then "note: run with \x60RUST_BACKTRACE=1\x60 environment variable to display a backtrace\n"
   else "stack backtrace:\nnote: Some details are omitted, run with \x60RUST_BACKTRACE=full\x60 for a verbose backtrace.\n")

def rat := "/usr/local/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/ratatui-0.29.0/src/"

def init : FreeSys CoreCaps Phase := do
  let args ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let vars ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let o ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty
  let e ← FreeSys.call (PolyOp.getAttr (.isatty 2)).toSys hTty
  let env := (val vars []).map fun (k,v) => (str k,str v)
  match Eye.Cli.parse ((val args []).map str) env (val o false) (val e false) with
  | .error (rc,out,err) => return output 1 out (output 2 err (.finish rc))
  | .ok path =>
    let sys ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv
    let pid := (val sys {}).pid
    let trace := (env.lookup "RUST_BACKTRACE").getD "0"
    let plain := !((env.lookup "NO_COLOR").getD "").isEmpty
    let .ok term ← FreeSys.call (PolyOp.getAttr (.ttyAttr 0)).toSys hTty
      | let msg := panicText pid trace (rat ++ "terminal/init.rs:52:16")
          "failed to initialize terminal: Os { code: 6, kind: Uncategorized, message: \"No such device or address\" }"
        return output 1 "\x1b[?1049l" (output 2 msg (.finish 101))
    let _ ← FreeSys.call (PolyOp.setAttr (.ttyAttr 0 .now rawTermios)).toSys hTty
    return output 1 "\x1b[?1049h" (.load {path,term,pid,trace,plain})

def close (fd : Fd) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

def win : FreeSys CoreCaps Winsize := do
  let r ← FreeSys.call (PolyOp.getAttr (.ttyWinsize 1)).toSys hTty
  return val r {}

def load (s : Session) : FreeSys CoreCaps Phase := do
  let r ← FreeSys.call (PolyOp.acquire (.openFile none s.path.toUTF8.data.toList {access := .readOnly,cloexec := true} 0)).toSys hFs
  match r with
  | .ok fd =>
    let .ok st ← FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys hIo
      | close fd
        return osError .EIO
    if st.kind == .directory then
      close fd
      return osError .EISDIR
    if st.size < 8 then
      close fd
      return error (Eye.Compact.small st.size 8)
    return .reading s fd st.size ByteArray.empty
  | .err e => return osError e
  | _ => return osError .EIO

def inflate (codec : Nat) (bs : ByteArray) (expected : Nat) : Except String ByteArray :=
  let ioMsg := "parquet: File out of specification: underlying IO error: "
  match codec with
  | 3 => .error "NYI: The codec type LZO is not supported yet"
  | 4 => Eye.Brotli.decompress bs expected
  | 6 => (Eye.Zstd.decompress bs expected).mapError fun e =>
    ioMsg ++ (if e == "zstd: bad magic" then "Unknown frame descriptor" else "Data corruption detected")
  | _ => (Eye.Compress.decompress codec bs expected).mapError fun e =>
    match codec with
    | 1 => "parquet: File out of specification: underlying snap error: snappy: " ++ e
    | 2 => ioMsg ++ "invalid gzip header"
    | 5 | 7 => ioMsg ++ "Decompression failed. Input invalid or too long?"
    | _ => Eye.Pages.invalid

def decode (bs : ByteArray) : Except Eye.Arrow.Problem Table := do
  let (table,arrow) ← (Eye.Compact.footer bs).mapError Eye.Arrow.Problem.message
  Eye.Arrow.validate arrow
  (Eye.Pages.read inflate Eye.Format.format bs table).mapError Eye.Arrow.Problem.message

def reading (s : Session) (fd size : Nat) (buf : ByteArray) : FreeSys CoreCaps Phase := do
  let r : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream fd (min 131072 (size-buf.size)) none)).toSys hIo
  match r with
  | .ok data =>
    let bs := buf ++ (data : ByteArray)
    if data.size > 0 && bs.size < size then return .reading s fd size bs
    close fd
    match decode bs with
    | .error (.message msg) => return error msg
    | .error (.short loc detail) =>
      let _ ← FreeSys.call (PolyOp.setAttr (.ttyAttr 0 .now s.term)).toSys hTty
      let path := "/usr/local/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/polars-parquet-0.51.0/src/arrow/read/schema/metadata.rs:"
      return output 1 "\x1b[?1049l" (output 2 (panicText s.pid s.trace (path ++ loc) detail) (.finish 101))
    | .ok table => return .draw {s with table,file := bs} (← win)
  | .err .EINTR | .wouldBlock _ => return .reading s fd size buf
  | .err e =>
    close fd
    return osError e

def keys (bs : ByteArray) : List String := Id.run do
  let mut state := 0
  let mut result := []
  for b in bs.data do
    let ch := Char.ofNat b.toNat
    if state == 1 && (ch == '[' || ch == 'O') then state := 2
    else if state == 2 then
      if b ≥ 64 then
        let key := match ch with
          | 'A' => "up" | 'B' => "down" | 'C' => "right" | 'D' => "left"
          | 'Z' => "ZShift" | _ => ""
        result := key :: result
        state := 0
    else if b == 27 then state := 1
    else if b < 128 || b ≥ 192 then
      let action := match b.toNat with
        | 4 => "d" | 17 => "q" | 21 => "u" | _ => String.singleton ch
      result := action :: result
      state := 0
  if state != 0 then result := "" :: result
  return result.reverse

def draw (s : Session) (sz : Winsize) : Phase :=
  let w := min 4096 sz.cols
  let h := min 2048 sz.rows
  let view := match s.cur.tab with
    | 1 => Eye.Info.metadata s.table w h
    | 2 => Eye.Info.schema s.table w h s.cur
    | 3 => Eye.Groups.panel s.file s.table w h s.cur
    | _ => pure ()
  let now := frame s.path s.table w h s.cur view
  output 1 (diff s.prev now s.plain) (.poll {s with prev := now})

def consume (s : Session) (input : List String) : FreeSys CoreCaps Phase := do
  match input with
  | [] => return .poll s
  | key :: rest =>
    if key == "q" || key == "Q" then
      let _ ← FreeSys.call (PolyOp.setAttr (.ttyAttr 0 .now s.term)).toSys hTty
      return output 1 "\x1b[?1049l\x1b[?25h" (.finish 0)
    let sz ← win
    let cur := step s.table sz.cols sz.rows s.cur key
    return .draw { s with cur, keys := rest } sz

def poll (s : Session) : FreeSys CoreCaps Phase := do
  if !s.keys.isEmpty then return ← consume s s.keys
  let r ← FreeSys.call (PolyOp.await (.poll [{fd := 0, events := 1}] (some 80) false)).toSys hIo
  let sz ← win
  if min 4096 sz.cols != s.prev.w || min 2048 sz.rows != s.prev.h then
    return output 1 (diff s.prev s.prev s.plain) (.draw s sz)
  if (val r []).headD 0 == 0 then return .poll s
  let .ok data ← FreeSys.call (PolyOp.observe (.stream 0 1024 none)).toSys hIo
    | return .poll s
  consume s (keys data)

def advance : Phase → FreeSys CoreCaps Phase
  | .start => init
  | .load s => load s
  | .reading s fd n bs => reading s fd n bs
  | .draw s sz => do
    let emptyGroup := s.cur.tab == 3 && s.table.groups.isEmpty
    if emptyGroup || (s.cur.tab == 0 && sz.rows == 5 && s.table.count > 0) then
      let _ ← FreeSys.call (PolyOp.setAttr (.ttyAttr 0 .now s.term)).toSys hTty
      let loc := if emptyGroup then "src/components/row_group/metadata.rs:38:31" else rat ++ "buffer/buffer.rs:253:13"
      let detail := if emptyGroup then "index out of bounds: the len is 0 but the index is 0"
        else "index outside of buffer: the area is Rect { x: 0, y: 0, width: " ++ toString sz.cols ++ ", height: 5 } but index is (0, 5)"
      return output 1 "\x1b[?1049l" (output 2 (panicText s.pid s.trace loc detail)
        (if s.prev.w > 0 then output 1 "\x1b[?25h" (.finish 101) else .finish 101))
    return draw s sz
  | .poll s => poll s
  | .finish c => pure (.finish c)
  | .write fd bs next => do
    let r : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream fd bs none)).toSys hIo
    match r with
    | .ok n => return if n ≥ bs.size then next else .write fd (bs.extract n bs.size) next
    | .err .EINTR | .wouldBlock _ => return .write fd bs next
    | _ => return next

def app : PosixMachine CoreCaps Phase UInt32 where
  init := .start
  step := fun p => do
    match ← advance p with
    | .finish c => return .inr c
    | q => return .inl q

end Eye.Main
