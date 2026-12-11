import Eth.Types
namespace Eth.Hash

open Eth.Types

-- Lanes are numbered x + 5*y; bit zero is the low bit of the first byte.
private abbrev State := Vector UInt64 25

private def index (x y : Fin 5) : Fin 25 :=
  ⟨x.val + 5 * y.val, by omega⟩

private def col (i : Fin 25) : Fin 5 := ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩
private def row (i : Fin 25) : Fin 5 := ⟨i.val / 5, by omega⟩

private def rotl (a k : UInt64) : UInt64 :=
  if k == 0 then a else (a <<< k) ||| (a >>> (64 - k))

private def rho : State := ⟨#[
   0,  1, 62, 28, 27,
  36, 44,  6, 55, 20,
   3, 10, 43, 25, 39,
  41, 45, 15, 21,  8,
  18,  2, 61, 56, 14], rfl⟩

private def roundConstants : List UInt64 := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

private def round (s : State) (rc : UInt64) : State :=
  let c : Vector UInt64 5 := Vector.ofFn fun x =>
    s.get (index x 0) ^^^ s.get (index x 1) ^^^ s.get (index x 2) ^^^
    s.get (index x 3) ^^^ s.get (index x 4)
  let d : Vector UInt64 5 := Vector.ofFn fun x =>
    c.get (x + 4) ^^^ rotl (c.get (x + 1)) 1
  -- Read pi backwards: destination (u,v) receives source (u+3*v,u) mod 5.
  let b : State := Vector.ofFn fun i =>
    let u := col i
    let x := u + 3 * row i
    let j := index x u
    rotl (s.get j ^^^ d.get x) (rho.get j)
  Vector.ofFn fun i =>
    let x := col i
    let y := row i
    let a := b.get i ^^^ ((~~~ (b.get (index (x + 1) y))) &&& b.get (index (x + 2) y))
    if i == 0 then a ^^^ rc else a

private def permute (s : State) : State := roundConstants.foldl round s

private def shift (j : Nat) : UInt64 := UInt64.ofNat (8 * (j % 8))

private def xorByte (s : State) (j : Fin 136) (b : UInt8) : State :=
  let i : Fin 25 := ⟨j.val / 8, by omega⟩
  s.set i (s.get i ^^^ (b.toUInt64 <<< shift j.val))

-- j is the next unused byte in the current rate block. XOR both padding bits
-- even when they belong to the same byte (j = 135).
private def absorb (s : State) (j : Fin 136) : Bytes → State
  | [] => permute (xorByte (xorByte s j 0x01) 135 0x80)
  | b :: rest =>
    let t := xorByte s j b
    if h : j.val + 1 < 136 then absorb t ⟨j.val + 1, h⟩ rest
    else absorb (permute t) 0 rest

def digest (bs : Bytes) : Bytes :=
  let s := absorb (Vector.replicate 25 0) 0 bs
  List.ofFn fun j : Fin 32 =>
    let i : Fin 25 := ⟨j.val / 8, by omega⟩
    (s.get i >>> shift j.val).toUInt8

def hashString (s : String) : Bytes := digest s.toUTF8.data.toList

theorem digest_length (bs : Bytes) : (digest bs).length = 32 := by simp [digest]

end Eth.Hash
