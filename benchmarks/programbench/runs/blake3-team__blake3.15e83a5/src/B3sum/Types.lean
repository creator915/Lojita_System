import LojitaCtx.Posix.Types
import LojitaCtx.Utf8
namespace B3sum.Types

open LojitaCtx.Posix

/-- The label is for the UI; the original bytes, not a re-encoding of the
    label, are passed to open. Distinct POSIX names may have the same label. -/
structure Operand where
  raw : Bytes
  text : String
  validText : Bool
  deriving Inhabited, Repr

def Operand.fromText (s : String) : Operand := ⟨s.toUTF8.data.toList, s, true⟩

def Operand.fromRaw (bs : Bytes) : Operand :=
  match String.fromUTF8? bs.toByteArray with
  | some s => ⟨bs, s, true⟩
  | none => ⟨bs, LojitaCtx.Utf8.decodeLossy bs, false⟩

/-- Path component comparison ignores trailing slashes and dot components
    after the dash. A leading dot component denotes an actual file. -/
def Operand.isStdin (o : Operand) : Bool :=
  match o.raw with
  | [45] => true
  | 45 :: 47 :: rest => (rest.splitOn (47 : UInt8)).all (fun c => c.isEmpty || c == [46])
  | _ => false

structure Options where
  keyed : Bool := false
  deriveKey : Option String := none
  length : Nat := 32
  seek : Nat := 0
  numThreads : Nat := 0
  noMmap : Bool := false
  noNames : Bool := false
  raw : Bool := false
  tag : Bool := false
  check : Bool := false
  quiet : Bool := false
  files : List Operand := []
  deriving Inhabited, Repr

inductive CliResult where
  | run (opts : Options)
  | exit (code : UInt32) (out err : String)
  deriving Inhabited, Repr

structure CheckEntry where
  path : String
  display : String
  digest : Bytes
  deriving Inhabited, Repr

def bytes (s : String) : Bytes := s.toUTF8.data.toList

def escaped (s : String) : String :=
  (s.replace "\\" "\\\\").replace "\n" "\\n" |>.replace "\r" "\\r"

def hexDigit (n : Nat) : UInt8 :=
  (if n < 10 then 48 + n else 87 + n).toUInt8

def hex (bs : Bytes) : Bytes :=
  bs.flatMap fun u => [hexDigit (u.toNat / 16), hexDigit (u.toNat % 16)]

end B3sum.Types
