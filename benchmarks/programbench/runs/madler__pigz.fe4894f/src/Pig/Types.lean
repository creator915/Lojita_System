import LojitaCtx.Posix.Types
namespace Pig.Types

inductive Format where
  | gzip | zlib | zip
  deriving Inhabited, BEq, Repr

inductive Strategy where
  | normal | huffman | rle
  deriving Inhabited, BEq, Repr

structure Opts where
  format : Format := .gzip
  level : Nat := 6
  strategy : Strategy := .normal
  blockKiB : Nat := 128
  processes : Nat := 8
  independent : Bool := false
  rsyncable : Bool := false
  iterations : Nat := 15
  maxSplits : Nat := 15
  first : Bool := false
  oneBlock : Bool := false
  decompress : Bool := false
  list : Bool := false
  test : Bool := false
  toStdout : Bool := false
  keep : Bool := false
  force : Bool := false
  recursive : Bool := false
  synchronous : Bool := false
  verbosity : Nat := 1
  storeName : Option Bool := none
  storeTime : Option Bool := none
  suffix : Option String := none
  aliasName : String := "-"
  comment : Option String := none
  deriving Inhabited, Repr

inductive Command where
  | run (cfg : Opts) (files : List (Option String))
  | stop (code : UInt32) (out err : String)
  deriving Inhabited, Repr

inductive Token where
  | lit (val : Nat)
  | copy (len dist : Nat)
  deriving Inhabited, Repr

structure Bits where
  bytes : ByteArray := ByteArray.empty
  hold : Nat := 0
  count : Nat := 0
  deriving Inhabited

def baseName (s : String) : String := (s.splitOn "/").getLast!

end Pig.Types
