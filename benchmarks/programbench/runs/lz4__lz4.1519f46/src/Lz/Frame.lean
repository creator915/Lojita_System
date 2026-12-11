import Lz.Types
import Lz.Block
namespace Lz.Frame

open Lz.Types

-- The descriptor and the chunker must use the same rounded byte limit.
private inductive BlockClass where
  | k64 | k256 | m1 | m4

private def classify (n : Nat) : BlockClass :=
  if n ≤ 65536 then .k64
  else if n ≤ 262144 then .k256
  else if n ≤ 1048576 then .m1
  else .m4

private def BlockClass.bytes : BlockClass → Nat
  | .k64  => 65536
  | .k256 => 262144
  | .m1   => 1048576
  | .m4   => 4194304

private def BlockClass.bd : BlockClass → UInt8
  | .k64 => 0x40
  | .k256 => 0x50
  | .m1 => 0x60
  | .m4 => 0x70

private def header (cfg : Config) (cls : BlockClass) (indep knownSize : Bool) (n : Nat) : Buf :=
  let withSize := cfg.contentSize && knownSize && n != 0
  let flg : UInt8 := 0x40 ||| (if indep then 0x20 else 0)
                          ||| (if cfg.blockCrc then 0x10 else 0)
                          ||| (if withSize then 0x08 else 0)
                          ||| (if cfg.frameCrc then 0x04 else 0)
  -- The external dictionary has no ID on the wire. HC covers just the descriptor.
  let fields : Buf := #[flg, cls.bd]
  let desc := if withSize then fields ++ leBytes n 8 else fields
  (#[0x04, 0x22, 0x4D, 0x18] ++ desc).push ((xxh32 desc >>> 8).toUInt8)

private def appendBlock (out payload : Buf) (raw checksum : Bool) : Buf :=
  let len := payload.size + (if raw then 0x80000000 else 0)
  let out := out ++ leBytes len 4 ++ payload
  if checksum then out ++ leBytes (xxh32 payload).toNat 4 else out

def chunkCount (n width : Nat) : Nat := (n + (width - 1)) / width

-- Both loops visit exactly those indices at which a nonempty block starts.
theorem lt_chunkCount_iff (k n width : Nat) (hw : 0 < width) :
    k < chunkCount n width ↔ k * width < n := by
  change k.succ ≤ (n + (width - 1)) / width ↔ k * width < n
  rw [Nat.le_div_iff_mul_le hw, Nat.succ_mul]
  omega

private def encodeLegacy (compress : Config → Buf → Buf → Buf) (cfg : Config) (src : Buf) : Buf :=
  Id.run do
    let width := 8388608
    let mut out : Buf := #[0x02, 0x21, 0x4C, 0x18]
    for k in [:chunkCount src.size width] do
      let start := k * width
      let block := src.extract start (start + width)
      -- Legacy blocks are independent and always compressed, even on expansion.
      out := appendBlock out (compress {cfg with level := if cfg.level == 2 then 1 else cfg.level, independent := true, favorDec := false} #[] block) false false
    return out

private def encodeFrame (compress : Config → Buf → Buf → Buf) (cfg : Config) (knownSize : Bool)
    (dict src : Buf) : Buf := Id.run do
  let cls := classify (min cfg.blockSize src.size)
  let width := cls.bytes
  let indep := cfg.independent || decide (src.size ≤ width)
  let mut out := header cfg cls indep knownSize src.size
  let preset := if dict.size ≤ 65536 then dict else dict.extract (dict.size - 65536) dict.size
  let mut st := Lz.Block.startLinked preset
  for k in [:chunkCount src.size width] do
    let start := k * width
    let block := src.extract start (start + width)
    -- Each noninitial block follows at least 64 KiB of plaintext, raw or compressed.
    let (coded, next) :=
      if indep then (compress {cfg with independent := true} preset block, st)
      else Lz.Block.compressLinked cfg st block true
    st := next
    if !coded.isEmpty && coded.size < block.size then
      out := appendBlock out coded false cfg.blockCrc
    else
      out := appendBlock out block true cfg.blockCrc
  out := out ++ #[0, 0, 0, 0]
  if cfg.frameCrc then
    out := out ++ leBytes (xxh32 src).toNat 4
  return out

def encode (compress : Config → Buf → Buf → Buf) (cfg : Config) (knownSize : Bool)
    (dict src : Buf) : Buf :=
  if cfg.legacy then encodeLegacy compress cfg src else encodeFrame compress cfg knownSize dict src

-- A work item contains a whole number of blocks except for the final item.
-- Its result is only block records; the parent owns the descriptor and
-- the checksum of all the original bytes.
def piece (cfg : Config) (dict data : Buf) : Buf :=
  let stripped := {cfg with independent := true, contentSize := false, frameCrc := false}
  let frame := encode Lz.Block.compress stripped false dict data
  if cfg.legacy then frame.extract 4 frame.size else frame.extract 7 (frame.size - 4)

def wrapPieces (cfg : Config) (knownSize : Bool) (src records : Buf) : Buf :=
  if cfg.legacy then #[0x02, 0x21, 0x4c, 0x18] ++ records
  else
    let cls := classify (min cfg.blockSize src.size)
    let partialFrame := header cfg cls true knownSize src.size ++ records ++ #[0,0,0,0]
    if cfg.frameCrc then partialFrame ++ leBytes (xxh32 src).toNat 4 else partialFrame

end Lz.Frame
