import LojitaCtx.Posix.Types
namespace Br.Types

abbrev Octets := Array UInt8

inductive Mode where
  | compress | decompress | test
  deriving BEq, Inhabited, Repr

structure Opt where
  mode : Mode := .compress
  stdout : Bool := false
  force : Bool := false
  remove : Bool := false
  squash : Bool := false
  copyStat : Bool := true
  verbose : Nat := 0
  quality : Nat := 11
  window : Option Nat := none
  largeWindow : Bool := false
  concat : Bool := false
  comment : Octets := #[]
  dictionary : Option String := none
  output : Option String := none
  suffix : String := ".br"
  files : List String := []
  deriving Inhabited, Repr

inductive Parsed where
  | run (opt : Opt)
  | stop (code : UInt32) (outMsg errMsg : String)
  deriving Inhabited, Repr

structure Decoded where
  data : Octets := #[]
  ok : Bool := true
  warn : Bool := false
  reason : String := ""
  extras : Nat := 0
  deriving Inhabited, Repr

structure Bits where
  src : Octets
  pos : Nat := 0
  deriving Inhabited

/-- Keep failure categories separate from CLI formatting. `truncated` means a
    required input bit/byte was unavailable, not that a completed field was bad. -/
inductive DecodeError where
  | truncated | extra | commentMismatch
  | exuberantNibble | reserved | exuberantMetaNibble
  | simpleAlphabet | simpleSame | clSpace | huffmanSpace | contextRepeat
  | blockLength | transform | dictionary | windowBits | padding1 | padding2
  | distance | compoundDictionary
  | contextCoverage | invalid
  deriving BEq, Inhabited, Repr

/-- Text following the verbose CLI's "reason: " prefix, without a newline. -/
def DecodeError.reason : DecodeError → String
  | .truncated => "truncated input"
  | .extra => "extra input"
  | .commentMismatch => "comment mismatch"
  | .exuberantNibble => "FORMAT_EXUBERANT_NIBBLE (-1)"
  | .reserved => "FORMAT_RESERVED (-2)"
  | .exuberantMetaNibble => "FORMAT_EXUBERANT_META_NIBBLE (-3)"
  | .simpleAlphabet => "FORMAT_SIMPLE_HUFFMAN_ALPHABET (-4)"
  | .simpleSame => "FORMAT_SIMPLE_HUFFMAN_SAME (-5)"
  | .clSpace => "FORMAT_CL_SPACE (-6)"
  | .huffmanSpace => "FORMAT_HUFFMAN_SPACE (-7)"
  | .contextRepeat => "FORMAT_CONTEXT_MAP_REPEAT (-8)"
  | .blockLength => "FORMAT_BLOCK_LENGTH_2 (-10)"
  | .transform => "FORMAT_TRANSFORM (-11)"
  | .dictionary => "FORMAT_DICTIONARY (-12)"
  | .windowBits => "FORMAT_WINDOW_BITS (-13)"
  | .padding1 => "FORMAT_PADDING_1 (-14)"
  | .padding2 => "FORMAT_PADDING_2 (-15)"
  | .distance => "FORMAT_DISTANCE (-16)"
  | .compoundDictionary => "COMPOUND_DICTIONARY (-18)"
  | .contextCoverage => "invalid context map"
  | .invalid => "invalid input"

abbrev BM := StateT Bits (Except DecodeError)

def badWith {α : Type} (e : DecodeError) : BM α := fun _ => .error e

def getBits (width : Nat) : BM Nat := fun s =>
  if width == 0 then .ok (0,s) else if width > 32 then .error .invalid
  else if s.pos + width > s.src.size * 8 then .error .truncated else
  let i := s.pos / 8
  let ofs := s.pos % 8
  let base := s.src[i]!.toNat
  let raw := if ofs + width ≤ 8 then base else
    let x := base ||| ((s.src[i+1]?.getD 0).toNat <<< 8)
    if ofs + width ≤ 16 then x else
      let x := x ||| ((s.src[i+2]?.getD 0).toNat <<< 16)
      if ofs + width ≤ 24 then x else
        let x := x ||| ((s.src[i+3]?.getD 0).toNat <<< 24)
        if ofs + width ≤ 32 then x else x ||| ((s.src[i+4]?.getD 0).toNat <<< 32)
  .ok ((raw >>> ofs) % (1 <<< width), { s with pos := s.pos + width })

def bad {α : Type} : BM α := badWith .invalid

def padByteAs (e : DecodeError) : BM Unit := do
  let s ← get
  if (← getBits ((8 - s.pos % 8) % 8)) != 0 then badWith e else pure ()

/-- Final byte alignment. Metadata and raw block headers use `.padding1` instead. -/
def padByte : BM Unit := padByteAs .padding2

end Br.Types

