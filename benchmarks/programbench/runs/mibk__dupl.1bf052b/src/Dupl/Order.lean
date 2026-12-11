import Dupl.Types
namespace Dupl.Order

/-- Byte alphabet of the normalized preorder stream. Zero is reserved;
ignored syntax (package name, imports, comments) contributes no nodes. -/
def kindCode : String → UInt8
  | "File" => 1
  | "ArrayType" => 2
  | "AssignStmt" => 3
  | "BasicLit" => 4
  | "BinaryExpr" => 5
  | "BlockStmt" => 6
  | "BranchStmt" => 7
  | "CallExpr" => 8
  | "CaseClause" => 9
  | "ChanType" => 10
  | "CommClause" => 11
  | "CompositeLit" => 12
  | "DeclStmt" => 13
  | "DeferStmt" => 14
  | "Ellipsis" => 15
  | "EmptyStmt" => 16
  | "ExprStmt" => 17
  | "Field" => 18
  | "FieldList" => 19
  | "ForStmt" => 20
  | "FuncDecl" => 21
  | "FuncLit" => 22
  | "FuncType" => 23
  | "GenDecl" => 24
  | "GoStmt" => 25
  | "Ident" => 26
  | "IfStmt" => 27
  | "IncDecStmt" => 28
  | "IndexExpr" => 29
  | "InterfaceType" => 30
  | "KeyValueExpr" => 31
  | "LabeledStmt" => 32
  | "MapType" => 33
  | "ParenExpr" => 34
  | "RangeStmt" => 35
  | "ReturnStmt" => 36
  | "SelectStmt" => 37
  | "SelectorExpr" => 38
  | "SendStmt" => 39
  | "SliceExpr" => 40
  | "StarExpr" => 41
  | "StructType" => 42
  | "SwitchStmt" => 43
  | "TypeAssertExpr" => 44
  | "TypeSpec" => 45
  | "TypeSwitchStmt" => 46
  | "UnaryExpr" => 47
  | "ValueSpec" => 48
  | _ => 0

private structure Dig where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32

private def initial : Dig :=
  ⟨0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0⟩

private def rotate (x k : UInt32) : UInt32 :=
  (x <<< k) ||| (x >>> (32 - k))

private def readWord (data : Array UInt8) (i : Nat) : UInt32 :=
  (data[i]!.toUInt32 <<< 24) ||| (data[i+1]!.toUInt32 <<< 16) |||
  (data[i+2]!.toUInt32 <<< 8) ||| data[i+3]!.toUInt32

private def compress (s : Dig) (data : Array UInt8) (off : Nat) : Dig := Id.run do
  let mut w : Array UInt32 := #[]
  for i in [:16] do
    w := w.push (readWord data (off + 4*i))
  for i in [16:80] do
    w := w.push (rotate (w[i-3]! ^^^ w[i-8]! ^^^ w[i-14]! ^^^ w[i-16]!) 1)
  let mut a := s.a
  let mut b := s.b
  let mut c := s.c
  let mut d := s.d
  let mut e := s.e
  for i in [:80] do
    let (f, k) : UInt32 × UInt32 :=
      if i < 20 then ((b &&& c) ||| ((~~~b) &&& d), 0x5a827999)
      else if i < 40 then (b ^^^ c ^^^ d, 0x6ed9eba1)
      else if i < 60 then ((b &&& c) ||| (b &&& d) ||| (c &&& d), 0x8f1bbcdc)
      else (b ^^^ c ^^^ d, 0xca62c1d6)
    let next := rotate a 5 + f + e + k + w[i]!
    e := d
    d := c
    c := rotate b 30
    b := a
    a := next
  return ⟨s.a + a, s.b + b, s.c + c, s.d + d, s.e + e⟩

private def wordBytes (x : UInt32) : List UInt8 :=
  [(x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]

/-- Raw, twenty-byte SHA-1, in digest order (not a platform word order). -/
def sha1 (bs : List UInt8) : List UInt8 := Id.run do
  let bytes := bs.toArray
  let n := bytes.size
  let bitCount := (8*n).toUInt64
  let mut data := bytes.push 0x80
  for _ in [:(119 - n % 64) % 64] do
    data := data.push 0
  for i in [:8] do
    data := data.push (bitCount >>> ((7-i)*8).toUInt64).toUInt8
  let mut s := initial
  for j in [:data.size/64] do
    s := compress s data (j*64)
  return wordBytes s.a ++ wordBytes s.b ++ wordBytes s.c ++ wordBytes s.d ++ wordBytes s.e

/-- Feed the *whole* normalized preorder interval for a clone, including its
last node. The last byte in the interval is not hashed. This is significant:
e.g. distinct singleton kinds have the same group key. -/
def keyOfCodes (codes : List UInt8) : List UInt8 := sha1 codes.dropLast

/-- Group on equal keys and sort the distinct keys in ascending byte order.
`kinds` is the flattened interval, not just the list of subtree roots. -/
def key (kinds : List String) : List UInt8 := keyOfCodes (kinds.map kindCode)

/-- Non-strict lexicographic comparison, suitable for `List.mergeSort`. -/
def keyLE : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then keyLE as bs else a < b

end Dupl.Order
