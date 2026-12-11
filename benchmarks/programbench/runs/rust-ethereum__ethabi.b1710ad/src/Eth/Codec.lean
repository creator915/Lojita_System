import Eth.Types
namespace Eth.Codec

open Eth.Types

private def padRight (bs : Bytes) : Bytes :=
  bs ++ List.replicate ((32 - bs.length % 32) % 32) 0

private def addr20 (bs : Bytes) : Bytes :=
  List.replicate (20 - bs.length) 0 ++ bs.drop (bs.length - 20)

/-- A static body goes in the head; a dynamic body goes behind a one-word pointer. -/
private structure Piece where
  dynamic : Bool
  body : Bytes

private def pack (ps : List Piece) : Bytes :=
  let headSize := ps.foldl (fun n p => n + (if p.dynamic then 32 else p.body.length)) 0
  let (_, heads, tails) := ps.foldl (fun (off, hs, ts) p =>
    if p.dynamic then (off + p.body.length, word off :: hs, p.body :: ts)
    else (off, p.body :: hs, ts)) (headSize, ([] : List Bytes), ([] : List Bytes))
  (heads.reverse ++ tails.reverse).flatten

private def groupPiece (ps : List Piece) : Piece :=
  ⟨ps.any (fun p => p.dynamic), pack ps⟩

private def blob (bs : Bytes) : Piece :=
  ⟨true, word bs.length ++ padRight bs⟩

mutual
  private def prepare : Val → Piece
    | .num n => ⟨false, word n⟩
    | .addr bs => ⟨false, List.replicate 12 0 ++ addr20 bs⟩
    | .flag b => ⟨false, word (if b then 1 else 0)⟩
    | .str s => blob s.toUTF8.data.toList
    | .bytes bs => blob bs
    | .fixedBytes bs => ⟨false, padRight bs⟩
    | .array vs => ⟨true, word vs.length ++ pack (prepareList vs)⟩
    | .fixedArray vs => groupPiece (prepareList vs)
    | .tuple vs => groupPiece (prepareList vs)

  private def prepareList : List Val → List Piece
    | [] => []
    | v :: vs => prepare v :: prepareList vs
end

def encode (vals : List Val) : Bytes := pack (prepareList vals)

/-- Pending UTF-8 scalar and the legal interval for its next continuation byte. -/
private structure UtfState where
  chars : List Char
  need : Nat := 0
  scalar : Nat := 0
  lo : Nat := 128
  hi : Nat := 191

private def utfStart (cs : List Char) (b : Nat) : UtfState :=
  if b < 128 then { chars := Char.ofNat b :: cs }
  else if 194 ≤ b && b ≤ 223 then { chars := cs, need := 1, scalar := b - 192 }
  else if 224 ≤ b && b ≤ 239 then
    { chars := cs, need := 2, scalar := b - 224,
      lo := if b == 224 then 160 else 128, hi := if b == 237 then 159 else 191 }
  else if 240 ≤ b && b ≤ 244 then
    { chars := cs, need := 3, scalar := b - 240,
      lo := if b == 240 then 144 else 128, hi := if b == 244 then 143 else 191 }
  else { chars := '�' :: cs }

private def utfByte (s : UtfState) (byte : UInt8) : UtfState :=
  let b := byte.toNat
  if s.need == 0 then utfStart s.chars b
  else if s.lo ≤ b && b ≤ s.hi then
    let cp := 64 * s.scalar + (b - 128)
    if s.need == 1 then { chars := Char.ofNat cp :: s.chars }
    else { chars := s.chars, need := s.need - 1, scalar := cp }
  else utfStart ('�' :: s.chars) b

private def utfLossy (bs : Bytes) : String :=
  let s := bs.foldl utfByte { chars := [] }
  String.ofList ((if s.need == 0 then s.chars else '�' :: s.chars).reverse)

private abbrev Input := Array UInt8
private abbrev Parse := StateT Nat (Except String)

private def invalid {α : Type} : Parse α := throw "Invalid data"

/-- Shared work budget: charge nodes as well as byte slices, including aliased tails. -/
private def spend (n : Nat) : Parse Unit := do
  let left ← get
  if n > left then invalid else set (left - n)

private def bytesAt (a : Input) (off len : Nat) : Parse Bytes := do
  if off + len > a.size then invalid
  else
    spend len
    return (a.extract off (off + len)).toList

private def wordAt (a : Input) (off : Nat) : Parse Nat := do
  return numOfBytes (← bytesAt a off 32)

private def sizeAt (a : Input) (off : Nat) : Parse Nat := do
  let n ← wordAt a off
  if n > 0xffffffff then invalid else return n

/-- A body's reader starts at its first byte; only the enclosing slot follows offsets. -/
private structure Reader where
  dynamic : Bool
  body : Input → Nat → Parse (Val × Nat)

/-- Account for list entries and value constructors, not just their wire payloads. -/
private def nodeCost : Nat := 16

private def readSlot (r : Reader) (a : Input) (base pos : Nat) : Parse (Val × Nat) := do
  spend nodeCost
  if r.dynamic then
    let off ← sizeAt a pos
    let start := base + off
    if start > a.size then invalid
    else
      let (v, _) ← r.body a start
      return (v, pos + 32)
  else r.body a pos

private def readFields (rs : List Reader) (a : Input) (base : Nat) : Parse (List Val × Nat) :=
  let rec go (rest : List Reader) (pos : Nat) (acc : List Val) : Parse (List Val × Nat) :=
    match rest with
    | [] => pure (acc.reverse, pos)
    | r :: tail => do
      let (v, next) ← readSlot r a base pos
      go tail next (v :: acc)
  go rs base []

private def readElems (r : Reader) (a : Input) (base count : Nat) : Parse (List Val × Nat) := do
  let rec go (left pos : Nat) (acc : List Val) : Parse (List Val × Nat) :=
    match left with
    | 0 => pure (acc.reverse, pos)
    | n+1 => do
      let (v, next) ← readSlot r a base pos
      go n next (v :: acc)
  -- Even zero-width elements cost at least one node apiece.
  if count * nodeCost > (← get) then invalid else go count base []

private def numberReader : Reader :=
  ⟨false, fun a pos => do return (.num (← wordAt a pos), pos + 32)⟩

private def blobReader (mkVal : Bytes → Val) : Reader :=
  ⟨true, fun a pos => do
    let len ← sizeAt a pos
    return (mkVal (← bytesAt a (pos + 32) len), pos + 32 + len)⟩

mutual
  private def reader : Ty → Reader
    | .uint _ => numberReader
    | .sint _ => numberReader
    | .address => ⟨false, fun a pos => do
        return (.addr (← bytesAt a (pos + 12) 20), pos + 32)⟩
    | .bool => ⟨false, fun a pos => do
        let n ← wordAt a pos
        if n ≥ 256 then invalid else return (.flag (n == 1), pos + 32)⟩
    | .fixedBytes n => ⟨false, fun a pos => do
        -- Only the payload must be present; the next fixed-bytes slot is a word away.
        return (.fixedBytes (← bytesAt a pos n), pos + 32)⟩
    | .bytes => blobReader Val.bytes
    | .string => blobReader (fun bs => .str (utfLossy bs))
    | .array elem =>
      let e := reader elem
      ⟨true, fun a pos => do
        let n ← sizeAt a pos
        let (vs, last) ← readElems e a (pos + 32) n
        return (.array vs, last)⟩
    | .fixedArray elem n =>
      let e := reader elem
      ⟨e.dynamic, fun a pos => do
        let (vs, last) ← readElems e a pos n
        return (.fixedArray vs, last)⟩
    | .tuple fields =>
      let rs := readers fields
      ⟨rs.any (fun r => r.dynamic), fun a pos => do
        let (vs, last) ← readFields rs a pos
        return (.tuple vs, last)⟩

  private def readers : List Ty → List Reader
    | [] => []
    | t :: ts => reader t :: readers ts
end

private def acceptsEmpty : Ty → Bool
  | .fixedBytes 0 | .fixedArray _ 0 => true
  | _ => false

private def emptyError : String :=
  "Invalid name: please ensure the contract and method you're calling exist! failed to decode empty bytes. if you're using jsonrpc this is likely due to jsonrpc returning `0x` in case contract or method don't exist"

def decode (types : List Ty) (bs : Bytes) : R (List Val) := do
  if bs.isEmpty && !(types.all acceptsEmpty) then throw emptyError
  let a := bs.toArray
  -- Scale the allowance with actual inputs, never with a length word. The
  -- additive term permits small wire encodings of zero-width element arrays.
  let budget := 4 * a.size + nodeCost * (65536 + types.length)
  let ((vs, _), _) ← (readFields (readers types) a 0).run budget
  return vs

private def showNum (n : Nat) : String :=
  let cs := (hex (word n)).toList.dropWhile (· == '0')
  if cs.isEmpty then "0" else String.ofList cs

mutual
  def showVal : Val → String
    | .num n => showNum n
    | .addr bs => hex (addr20 bs)
    | .flag b => if b then "true" else "false"
    | .str s => s
    | .bytes bs | .fixedBytes bs => hex bs
    | .array vs | .fixedArray vs => "[" ++ String.intercalate "," (showList vs) ++ "]"
    | .tuple vs => "(" ++ String.intercalate "," (showList vs) ++ ")"

  private def showList : List Val → List String
    | [] => []
    | v :: vs => showVal v :: showList vs
end

end Eth.Codec
