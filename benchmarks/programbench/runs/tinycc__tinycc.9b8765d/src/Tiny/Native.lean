import LojitaCtx.Posix.Types
import Tiny.Types
import Tiny.Archive
namespace Tiny.Native
open LojitaCtx.Posix Tiny.Types Tiny.Archive

structure Table where
  buf : ByteArray
  start : Nat
  step : Nat
  count : Nat
  strings : Nat

def table (bs : Bytes) : Option Table := do
  let buf := bs.toByteArray
  guard (buf.size >= 64 && bs.take 6 == [127,69,76,70,2,1] && word buf 18 2 == 62)
  let start := word buf 40 8
  let step := word buf 58 2
  let count := word buf 60 2
  let i := word buf 62 2
  guard (step >= 64 && start + count*step <= buf.size && i < count)
  let strings := word buf (start+i*step+24) 8
  return ⟨buf,start,step,count,strings⟩

def Table.get (t : Table) (n offset : Nat) (size := 4) :=
  word t.buf (t.start+n*t.step+offset) size

def Table.name (t : Table) (i : Nat) :=
  str (symbolName t.buf (t.strings+t.get i 0) t.buf.size)

def Table.size (t : Table) (n : Nat) := t.get n 32 8

def Table.contents (t : Table) (n : Nat) : Bytes :=
  let p := t.get n 24 8
  if p+t.size n > t.buf.size then [] else (t.buf.extract p (p+t.size n)).data.toList

def Table.sectionId (t : Table) (n : Nat) : Nat :=
  if n >= t.count then n else
  match t.name n with
  | ".text" => 1
  | ".data" => 2
  | ".rodata" | ".data.ro" => 3
  | ".bss" => 4
  | ".eh_frame" => 7
  | _ => 0

def Table.find (t : Table) (name : String) :=
  ((List.range t.count).find? (fun i => t.name i == name)).getD 0

def records (t : Table) (i : Nat) : List Nat :=
  let p := t.get i 24 8
  if p+t.size i > t.buf.size then [] else
    (List.range (t.size i / 24)).map (fun j => p + j*24)

def getName (t : Table) (tab offset : Nat) :=
  let p := t.get tab 24 8
  str (symbolName t.buf (p+offset) (min t.buf.size (p+t.size tab)))

end Tiny.Native
