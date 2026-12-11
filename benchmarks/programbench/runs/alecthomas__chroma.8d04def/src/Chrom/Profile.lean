import LojitaCtx.Posix.Types
namespace Chrom.Profile
open LojitaCtx.Posix

def varint (n : Nat) : Bytes := go 10 n where
  go : Nat → Nat → Bytes
    | 0, _ => []
    | k+1, x => if x < 128 then [UInt8.ofNat x] else UInt8.ofNat (x%128+128) :: go k (x/128)

def field (i n : Nat) : Bytes := varint (i*8) ++ varint n
def chunk (i : Nat) (bs : Bytes) : Bytes := varint (i*8+2) ++ varint bs.length ++ bs
def valType (name unit : Nat) : Bytes := field 1 name ++ field 2 unit

def crcStep (rev : UInt32) (b : UInt8) : UInt32 :=
  (List.range 8).foldl (fun v _ => (v >>> 1) ^^^ (if v &&& 1 == 1 then 0xedb88320 else 0)) (rev ^^^ b.toUInt32)

def le (n count : Nat) : Bytes := (List.range count).map fun i => UInt8.ofNat (n >>> (8*i))

-- One stored DEFLATE block suffices for this small duration record.
def gzip (bs : Bytes) : Bytes :=
  let size := bs.length
  let crc := (bs.foldl crcStep 0xffffffff) ^^^ 0xffffffff
  [31,139,8,0,0,0,0,0,0,255,1] ++ le size 2 ++ le (65535-size) 2 ++ bs ++ le crc.toNat 4 ++ le size 4

def encode (started stopped : Nat) : Bytes :=
  let table := ["","samples","count","cpu","nanoseconds","wall","Chroma: elapsed wall time of file processing"]
  gzip (chunk 1 (valType 1 2) ++ chunk 1 (valType 3 4) ++
    (table.flatMap fun s => chunk 6 s.toUTF8.data.toList) ++
    field 9 started ++ field 10 (stopped-started) ++ chunk 11 (valType 3 4) ++ field 12 10000000 ++ field 13 6)

end Chrom.Profile
