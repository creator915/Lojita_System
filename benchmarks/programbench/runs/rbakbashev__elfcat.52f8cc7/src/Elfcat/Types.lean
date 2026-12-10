import LojitaCtx.Posix.Types
namespace Elfcat.Types

structure Header where
  wide : Bool := true
  big : Bool := false
  identVersion : Nat := 1
  abi : Nat := 0
  abiVersion : Nat := 0
  typ : Nat := 0
  machine : Nat := 0
  version : Nat := 1
  entry : Nat := 0
  phoff : Nat := 0
  shoff : Nat := 0
  flags : Nat := 0
  ehsize : Nat := 64
  phentsize : Nat := 56
  phnum : Nat := 0
  shentsize : Nat := 64
  shnum : Nat := 0
  shstrndx : Nat := 0
  deriving Inhabited

structure Phdr where
  typ : Nat := 0
  flags : Nat := 0
  offset : Nat := 0
  vaddr : Nat := 0
  paddr : Nat := 0
  filesz : Nat := 0
  memsz : Nat := 0
  align : Nat := 0
  deriving Inhabited

structure Shdr where
  name : Nat := 0
  typ : Nat := 0
  flags : Nat := 0
  addr : Nat := 0
  offset : Nat := 0
  size : Nat := 0
  link : Nat := 0
  info : Nat := 0
  addralign : Nat := 0
  entsize : Nat := 0
  deriving Inhabited

structure Note where
  offset : Nat
  size : Nat
  name : ByteArray
  typ : Nat
  desc : ByteArray
  deriving Inhabited

structure Elf where
  bytes : ByteArray
  h : Header
  ph : Array Phdr
  sh : Array Shdr
  notes : Array Note
  deriving Inhabited

def hexDigit (n : Nat) : Char := Char.ofNat (if n < 10 then 48+n else 87+n)

def hex (n : Nat) : String := Id.run do
  let mut chars := [hexDigit (n % 16)]
  let mut x := n / 16
  for _ in [:n.log2 / 4] do
    chars := hexDigit (x % 16) :: chars
    x := x / 16
  return String.ofList chars

def hex0 (n : Nat) : String := "0x" ++ hex n

def hexByte (x : UInt8) : String :=
  String.ofList [hexDigit (x.toNat / 16), hexDigit (x.toNat % 16)]

def byteAt (b : ByteArray) (i : Nat) : Nat :=
  (b[i]?.getD 0).toNat

def uintAt (b : ByteArray) (off len : Nat) (big : Bool) : Nat := Id.run do
  let mut x := 0
  for i in [:len] do
    let k := if big then i else len-1-i
    x := 256*x + byteAt b (off+k)
  return x

def escape (s : String) : String :=
  s.replace "&" "&amp;" |>.replace "<" "&lt;" |>.replace ">" "&gt;" |>.replace "\"" "&quot;" |>.replace "'" "&#39;"

-- Text nodes (never attributes or script literals). Prevent a filename, section
-- string, or printable binary field from introducing an HTML element.
def literalText (s : String) : String := s.replace "<" "&lt;"

private def pickUnit (n scale : Nat) (unit : String) : List String → Nat × String
  | [] => (scale, unit)
  | u :: us =>
    if n < 1024 * scale then (scale, unit)
    else pickUnit n (1024 * scale) u us

def humanSize (n : Nat) : String :=
  let raw := toString n ++ " B"
  if n < 1024 then raw else
    let (scale, unit) := pickUnit n 1024 "KiB" ["MiB", "GiB", "TiB", "PiB", "EiB", "ZiB", "YiB"]
    -- Round to the nearest tenth (ties to even) without floating-point conversion.
    let q := 10 * n / scale
    let r := 10 * n % scale
    let v := if 2 * r > scale ∨ (2 * r = scale ∧ q % 2 = 1) then q + 1 else q
    toString (v / 10) ++ "." ++ toString (v % 10) ++ " " ++ unit

end Elfcat.Types
