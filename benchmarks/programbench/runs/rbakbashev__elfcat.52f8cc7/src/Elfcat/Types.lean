import LojitaCtx.Posix.Types
namespace Elfcat.Types

structure Note where
  off : Nat
  size : Nat
  kind : Nat
  name : ByteArray
  desc : ByteArray
  deriving Inhabited

structure Phdr where
  kind : Nat
  flags : Nat
  off : Nat
  vaddr : Nat
  paddr : Nat
  filesz : Nat
  memsz : Nat
  align : Nat
  notes : Array Note := #[]
  deriving Inhabited

structure Shdr where
  name : Nat
  kind : Nat
  flags : Nat
  addr : Nat
  off : Nat
  size : Nat
  link : Nat
  info : Nat
  align : Nat
  entsize : Nat
  deriving Inhabited

structure Elf where
  bytes : ByteArray
  is64 : Bool
  bigEndian : Bool
  kind : Nat
  machine : Nat
  version : Nat
  entry : Nat
  phoff : Nat
  shoff : Nat
  flags : Nat
  ehsize : Nat
  phentsize : Nat
  phnum : Nat
  shentsize : Nat
  shnum : Nat
  shstrndx : Nat
  ph : Array Phdr
  sh : Array Shdr
  deriving Inhabited

def byte (bs : ByteArray) (i : Nat) : Nat := bs[i]!.toNat

def getByte (bs : ByteArray) (i : Nat) : Nat :=
  if h : i < bs.size then bs[i].toNat else 0

def readN (bs : ByteArray) (bigEndian : Bool) (off width : Nat) : Nat := Id.run do
  let mut r := 0
  for j in [:width] do
    let k := if bigEndian then j else width - 1 - j
    r := 256 * r + getByte bs (off+k)
  return r

def digit (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 87 + n)

def hex (n : Nat) : String :=
  if h : n < 16 then String.singleton (digit n)
  else have : n / 16 < n := Nat.div_lt_self (by omega) (by omega)
       (hex (n / 16)).push (digit (n % 16))
termination_by n

def hexByte (n : Nat) : String := String.ofList [digit (n / 16 % 16), digit (n % 16)]

def escapeChar (c : Char) : String :=
  match c with
  | '&' => "&amp;"
  | '<' => "&lt;"
  | '>' => "&gt;"
  | '"' => "&quot;"
  | '\'' => "&apos;"
  | _ => String.singleton c

def escape (s : String) : String := s.foldl (fun a c => a ++ escapeChar c) ""

end Elfcat.Types
