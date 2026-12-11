import LojitaCtx.Posix.Types
namespace Lz.Types

abbrev Buf := Array UInt8

structure Config where
  mode : String := "auto"
  level : Int := 1
  blockSize : Nat := 4194304
  independent : Bool := true
  blockCrc : Bool := false
  frameCrc : Bool := true
  contentSize : Bool := false
  legacy : Bool := false
  favorDec : Bool := false
  threads : Nat := 0
  displayLevel : Nat := 2
  force : Bool := false
  toStdout : Bool := false
  passThrough : Bool := false
  removeSrc : Bool := false
  multi : Bool := false
  recursive : Bool := false
  sparse : Option Bool := none
  dict : Option String := none
  inputs : List String := []
  output : Option String := none
  notes : String := ""
  benchEnd : Nat := 1
  benchTime : Nat := 3
  benchEndSet : Bool := false
  benchBlockSize : Nat := 0
  benchSeparate : Bool := false
  deriving Inhabited

inductive ParseResult where
  | done (code : UInt32) (out err : String)
  | run (cfg : Config)
  deriving Inhabited

structure DecodeResult where
  bytes : Buf := #[]
  code : UInt32 := 0
  err : String := ""
  deriving Inhabited

def little (a : Buf) (i n : Nat) : Nat := Id.run do
  let mut x := 0
  for j in [:n] do
    x := x ||| ((a[i+j]?.getD 0).toNat <<< (8*j))
  return x

def leBytes (n len : Nat) : Buf := (Array.range len).map (fun i => UInt8.ofNat (n >>> (8*i)))

def rot (x k : UInt32) := (x <<< k) ||| (x >>> (32-k))
def p1 : UInt32 := 2654435761
def p2 : UInt32 := 2246822519
def p3 : UInt32 := 3266489917
def p4 : UInt32 := 668265263
def p5 : UInt32 := 374761393

def u32 (a : Buf) (i : Nat) : UInt32 :=
  (a[i]?.getD 0).toUInt32 ||| ((a[i+1]?.getD 0).toUInt32 <<< 8) |||
  ((a[i+2]?.getD 0).toUInt32 <<< 16) ||| ((a[i+3]?.getD 0).toUInt32 <<< 24)

def round32 (v x : UInt32) := rot (v + x*p2) 13 * p1

def xxh32 (a : Buf) : UInt32 := Id.run do
  let m := a.size / 16
  let mut h := p5
  if m != 0 then
    let mut v0 := p1 + p2
    let mut v1 := p2
    let mut v2 : UInt32 := 0
    let mut v3 := 0 - p1
    for k in [:m] do
      let i := 16*k
      v0 := round32 v0 (u32 a i)
      v1 := round32 v1 (u32 a (i+4))
      v2 := round32 v2 (u32 a (i+8))
      v3 := round32 v3 (u32 a (i+12))
    h := rot v0 1 + rot v1 7 + rot v2 12 + rot v3 18
  h := h + a.size.toUInt32
  for k in [:a.size % 16 / 4] do
    h := rot (h + u32 a (16*m+4*k)*p3) 17 * p4
  for i in [a.size/4*4:a.size] do
    h := rot (h + (a[i]?.getD 0).toUInt32*p5) 11 * p1
  h := (h ^^^ (h >>> 15))*p2
  h := (h ^^^ (h >>> 13))*p3
  return h ^^^ (h >>> 16)

end Lz.Types
