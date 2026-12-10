import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Errno
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Rip.Platform
namespace Rip.Files
open LojitaCtx.Posix LojitaCtx.Io Rip.Platform

/-- The searcher runs on LF-separated, BOM-decoded input. UTF-8 bytes in a
    partial line and split UTF-16 code units survive a short read. -/
inductive Codec where
  | sniff (headBytes : ByteArray)
  | utf8
  | utf16 (bigEndian : Bool) (half : Option UInt8) (high : Option Nat)

private def decode16 (big : Bool) (half : Option UInt8) (high : Option Nat)
    (chunk : ByteArray) (eof : Bool) : Codec × ByteArray := Id.run do
  let mut loByte := half
  let mut surrogate := high
  let mut cs : Array Char := #[]
  for b in chunk.data do
    match loByte with
    | none => loByte := some b
    | some a =>
      loByte := none
      let u := if big then a.toNat * 256 + b.toNat else b.toNat * 256 + a.toNat
      if 0xDC00 ≤ u && u < 0xE000 then
        match surrogate with
        | some h =>
          cs := cs.push (Char.ofNat (0x10000 + (h - 0xD800) * 1024 + (u - 0xDC00)))
        | none => cs := cs.push '�'
        surrogate := none
      else
        if surrogate.isSome then cs := cs.push '�'
        if 0xD800 ≤ u && u < 0xDC00 then surrogate := some u
        else
          surrogate := none
          cs := cs.push (Char.ofNat u)
  if eof then
    if surrogate.isSome || loByte.isSome then cs := cs.push '�'
  return (.utf16 big loByte surrogate, (String.ofList cs.toList).toUTF8)

def decode (mode : Codec) (bs : ByteArray) (eof : Bool) : Codec × ByteArray :=
  match mode with
  | .utf8 => (.utf8, bs)
  | .utf16 big a h => decode16 big a h bs eof
  | .sniff more =>
    let chunk := if more.isEmpty then bs else more ++ bs
    if chunk.size < 3 && !eof then (.sniff chunk, ByteArray.empty)
    else if chunk[0]? == some 255 && chunk[1]? == some 254 then
      decode16 false none none (chunk.extract 2 chunk.size) eof
    else if chunk[0]? == some 254 && chunk[1]? == some 255 then
      decode16 true none none (chunk.extract 2 chunk.size) eof
    else if chunk[0]? == some 239 && chunk[1]? == some 187 && chunk[2]? == some 191 then
      (.utf8, chunk.extract 3 chunk.size)
    else (.utf8,chunk)

abbrev Selector := String → Nat → Bool → List String → List String
abbrev Input := String × List String

structure Lines where
  tailBytes : ByteArray := ByteArray.empty
  nextLine : Nat := 1
  offset : Nat := 0
  found : Bool := false

private def finishLine (sel : Selector) (only : Bool) (file : Input)
    (terminated : Bool) (s : Lines) (out : List String) : Lines × List String := Id.run do
  let next := { s with tailBytes := ByteArray.empty, nextLine := s.nextLine + 1, offset := s.offset + s.tailBytes.size + 1 }
  if s.tailBytes.isEmpty then return (next, out)
  let some line := String.fromUTF8? s.tailBytes | return (next, out)
  let hits := sel line s.offset terminated file.2
  if hits.isEmpty then return (next, out)
  let lead := file.1 ++ ":" ++ toString s.nextLine ++ ":"
  let out := if only then hits.foldl (fun acc val => (lead ++ val ++ "\n") :: acc) out
             else (lead ++ line ++ "\n") :: out
  return ({next with found := true}, out)

def frame (sel : Selector) (only : Bool) (file : Input) (initial : Lines)
    (chunk : ByteArray) (eof : Bool) : Lines × String := Id.run do
  let mut s := initial
  let mut rev : List String := []
  for b in chunk.data do
    if b == 10 then
      let (s', rev') := finishLine sel only file true s rev
      s := s'
      rev := rev'
    else s := {s with tailBytes := s.tailBytes.push b}
  if eof && !s.tailBytes.isEmpty then
    let (s', rev') := finishLine sel only file false s rev
    s := s'
    rev := rev'
  return (s, String.join rev.reverse)

structure Cursor where
  codec : Codec := .sniff ByteArray.empty
  lines : Lines := {}
  eof : Bool := false

inductive Phase where
  | reading (s : Cursor)
  | writing (s : Cursor) (w : BufWriter)

def pump (sel : Selector) (only : Bool) (file : Input) (fd : Fd) :
    PosixMachine CoreCaps Phase (Ret Bool) :=
  {init := .reading {}, step := fun
    | .reading s => do
      if s.eof then return .inr (.ok s.lines.found)
      match ← FreeSys.call (PolyOp.observe (.stream fd 32768 none)).toSys hIo with
      | .err .EINTR => return .inl (.reading s)
      | .err e => return .inr (.err e)
      | .wouldBlock w => return .inr (.wouldBlock w)
      | .ok data =>
        let eof := data.isEmpty
        let (c, chunk) := decode s.codec data eof
        let (lines,out) := frame sel only file s.lines chunk eof
        let next : Cursor := ⟨c,lines,eof⟩
        if out.isEmpty then return .inl (.reading next)
        else return .inl (.writing next { fd := 1, remaining := bytes out })
    | .writing s w => do
      if w.remaining.isEmpty then return .inl (.reading s)
      let r ← FreeSys.call (PolyOp.mutate (.stream w.fd w.remaining.toByteArray none)).toSys hIo
      match w.receive r with
      | .ready w' => return .inl (.writing s w')
      | .stopped (.err e,_) => return .inr (.err e)
      | .stopped (.wouldBlock w',_) => return .inr (.wouldBlock w')
      | .stopped (.ok _,_) => return .inl (.reading s)
  }

def one (sel : Selector) (only : Bool) (file : Input) :=
  FsLib.withFd hIo
    (FreeSys.call (PolyOp.acquire (.openFile none (bytes file.1) {cloexec := true} 0)).toSys hFs)
    (pump sel only file)

inductive ScanPhase where
  | next (todo : List Input)
  | file (f : Input) (todo : List Input) (s : Option (Fd × Phase))
  | warn (todo : List Input) (s : WriteProgress)

def scan (sel : Selector) (only : Bool) (files : List Input) :
    PosixMachine CoreCaps (Bool × ScanPhase) UInt32 :=
  { init := (false, .next files), step := fun (had, state) =>
    match state with
    | .next [] => pure (.inr (if had then 1 else 0))
    | .next (f :: todo) => pure (.inl (had, .file f todo none))
    | .file f todo s => do
      match ← (one sel only f).step s with
      | .inl s' => return .inl (had, .file f todo s')
      | .inr (.ok hit) => return .inl (had || hit, .next todo)
      | .inr (.err e) =>
        let msg := f.1 ++ ": " ++ errorText e ++ "\n"
        return .inl (had, .warn todo (.ready {fd := 2, remaining := bytes msg}))
      | .inr (.wouldBlock _) => return .inl (had, .next todo)
    | .warn todo s =>
      match writeStep hIo s with
      | .done _ => pure (.inl (had, .next todo))
      | .ask op cap k => FreeSys.step op cap (fun r => pure (.inl (had, .warn todo (k r))))
  }

end Rip.Files
