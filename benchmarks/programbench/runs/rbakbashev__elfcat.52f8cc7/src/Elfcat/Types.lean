import LojitaCtx.Posix.Types
namespace Elfcat.Types

/-- All ELF offsets and unsigned fields are decoded to natural numbers. Bounds
    calculations therefore do not wrap at the word width of the input. -/
structure Header where
  cls : Nat
  encoding : Nat
  identVersion : Nat
  osabi : Nat
  abiVersion : Nat
  fileType : Nat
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
  deriving Inhabited, Repr

structure Segment where
  index : Nat
  headerOffset : Nat
  pType : Nat
  flags : Nat
  offset : Nat
  vaddr : Nat
  paddr : Nat
  filesz : Nat
  memsz : Nat
  align : Nat
  deriving Inhabited, Repr

structure Section where
  index : Nat
  headerOffset : Nat
  nameOffset : Nat
  name : String
  shType : Nat
  flags : Nat
  addr : Nat
  offset : Nat
  size : Nat
  link : Nat
  info : Nat
  addralign : Nat
  entsize : Nat
  deriving Inhabited, Repr

structure ElfFile where
  data : ByteArray
  header : Header
  segments : Array Segment
  sections : Array Section
  deriving Inhabited

def byteAt (b : ByteArray) (pos : Nat) : Nat := (b[pos]?.getD 0).toNat

/-- Decode a field whose width and byte order are specified by the ELF class
    and data encoding, not by the machine running elfcat. -/
def uintAt (b : ByteArray) (little : Bool) (pos width : Nat) : Nat := Id.run do
  let mut n := 0
  for i in [:width] do
    n := n * 256 + byteAt b (pos + (if little then width - 1 - i else i))
  return n

def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n % 16 < 10 then 48 + n % 16 else 87 + n % 16)

private def natHexAux (fuel n : Nat) (acc : List Char) : List Char :=
  match fuel with
  | 0 => acc
  | fuel + 1 =>
    let acc' := hexDigit n :: acc
    if n < 16 then acc' else natHexAux fuel (n / 16) acc'

def hex (n : Nat) : String := String.ofList (natHexAux (n.log2 / 4 + 1) n [])

def hexPad (width n : Nat) : String :=
  let s := hex n
  String.ofList (List.replicate (width - s.length) '0') ++ s

def hex0x (n : Nat) : String := "0x" ++ hex n

def escapeHtml (s : String) : String := Id.run do
  let mut out := ""
  for c in s.toList do
    out := match c with
      | '&' => out ++ "&amp;"
      | '<' => out ++ "&lt;"
      | '>' => out ++ "&gt;"
      | '"' => out ++ "&quot;"
      | '\'' => out ++ "&#39;"
      | _ => out.push c
  return out

end Elfcat.Types
