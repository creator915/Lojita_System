import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor

namespace LojitaSys.Chassis.JsonRpc
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle

/- ## 1. UTF-8, `ByteArray` Cursor Helpers & Backward-Compatible Small-`Bytes` Helpers -/

def utf8Bytes (s : String) : Bytes :=
  s.toUTF8.data.toList

def bytesToString (bs : Bytes) : String :=
  (String.fromUTF8? bs.toByteArray).getD (String.fromUTF8Lossy bs.toByteArray)

def baToString (ba : ByteArray) : String :=
  (String.fromUTF8? ba).getD (String.fromUTF8Lossy ba)

def natToBytes (n : Nat) : Bytes :=
  utf8Bytes (toString n)

def intToBytes (i : Int) : Bytes :=
  utf8Bytes (toString i)

private def isSpaceByte (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 13

private def isWsByte (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 13

private def trimLeftWs : Bytes → Bytes
  | [] => []
  | b :: bs => if isSpaceByte b || b == 10 then trimLeftWs bs else b :: bs

def trimBytes (bs : Bytes) : Bytes :=
  (trimLeftWs (trimLeftWs bs).reverse).reverse

def hasPrefixBytes (pre xs : Bytes) : Bool :=
  xs.take pre.length == pre

def lowerAsciiByte (b : UInt8) : UInt8 :=
  if b >= 65 && b <= 90 then b + 32 else b

def lowerAsciiBytes (bs : Bytes) : Bytes :=
  bs.map lowerAsciiByte

def splitFirstByte (sep : UInt8) : Bytes → Option (Bytes × Bytes)
  | [] => none
  | b :: bs =>
    if b == sep then some ([], bs)
    else (splitFirstByte sep bs).map fun (l, r) => (b :: l, r)

theorem splitFirstByte_snd_lt (sep : UInt8) :
    ∀ (xs l r : Bytes), splitFirstByte sep xs = some (l, r) → r.length < xs.length
  | [], _, _, h => by simp [splitFirstByte] at h
  | c :: cs, l, r, h => by
    simp only [splitFirstByte] at h
    split at h
    · cases h; simp
    · cases h2 : splitFirstByte sep cs with
      | none => rw [h2] at h; cases h
      | some p =>
        rw [h2] at h
        cases h
        have hlt := splitFirstByte_snd_lt sep cs p.1 p.2 h2
        simp only [List.length_cons]
        omega

private def trimLeftIdxBA (ba : ByteArray) (i stop : Nat) : Nat :=
  if h : i < stop ∧ stop ≤ ba.size then
    if isWsByte (ba[i]'(Nat.lt_of_lt_of_le h.1 h.2)) then
      trimLeftIdxBA ba (i + 1) stop
    else i
  else i
termination_by stop - i

private def trimRightIdxBA (ba : ByteArray) (start stop : Nat) : Nat :=
  if h : start < stop ∧ stop ≤ ba.size then
    let last := stop - 1
    if isWsByte (ba[last]'(by omega)) then
      trimRightIdxBA ba start last
    else stop
  else start
termination_by stop - start

def trimBoundsBA (ba : ByteArray) (start stop : Nat) : Nat × Nat :=
  let s1 := min start ba.size
  let e1 := min (max s1 stop) ba.size
  let l := trimLeftIdxBA ba s1 e1
  let r := trimRightIdxBA ba l e1
  (l, r)

def trimSliceBA (ba : ByteArray) (start stop : Nat) : ByteArray :=
  let (l, r) := trimBoundsBA ba start stop
  if l >= r then ByteArray.empty else ba.extract l r

def trimBA (ba : ByteArray) : ByteArray :=
  trimSliceBA ba 0 ba.size

private def parseNatSliceLoopBA (ba : ByteArray) (i stop acc : Nat) : Option Nat :=
  if h : i < stop ∧ stop ≤ ba.size then
    let b := ba[i]'(Nat.lt_of_lt_of_le h.1 h.2)
    if b >= 48 && b <= 57 then
      parseNatSliceLoopBA ba (i + 1) stop (acc * 10 + (b.toNat - 48))
    else none
  else some acc
termination_by stop - i

def parseNatSliceBA (ba : ByteArray) (start stop : Nat) : Option Nat :=
  let (l, r) := trimBoundsBA ba start stop
  if l >= r || r > ba.size then none
  else parseNatSliceLoopBA ba l r 0

def parseIntSliceBA (ba : ByteArray) (start stop : Nat) : Option Int :=
  let (l, r) := trimBoundsBA ba start stop
  if h : l < r ∧ r ≤ ba.size then
    let b0 := ba[l]'(Nat.lt_of_lt_of_le h.1 h.2)
    if b0 == 45 then
      if l + 1 >= r then none
      else (parseNatSliceLoopBA ba (l + 1) r 0).map fun n => - Int.ofNat n
    else if b0 == 43 then
      if l + 1 >= r then none
      else (parseNatSliceLoopBA ba (l + 1) r 0).map Int.ofNat
    else
      (parseNatSliceLoopBA ba l r 0).map Int.ofNat
  else none

def parseNatBA (ba : ByteArray) : Option Nat :=
  parseNatSliceBA ba 0 ba.size

def parseIntBA (ba : ByteArray) : Option Int :=
  parseIntSliceBA ba 0 ba.size

def parseNatStr (s : String) : Option Nat :=
  parseNatBA s.toUTF8

def parseIntStr (s : String) : Option Int :=
  parseIntBA s.toUTF8

def parseNatBytes (bs : Bytes) : Option Nat :=
  parseNatBA bs.toByteArray

def parseIntBytes (bs : Bytes) : Option Int :=
  parseIntBA bs.toByteArray

/- ## 2. Compact `String`-Backed JSON AST, `ByteArray` Serializer & Tail-Recursive Cursor Parser -/

/-- Compact UTF-8 JSON value AST (`String` leaves occupy 1 byte/char in contiguous memory;
    only `deriving Inhabited` so nested `List JVal` never synthesizes `._unsafe_rec`). -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num  (raw : String)
  | str  (s : String)
  | arr  (xs : List JVal)
  | obj  (fs : List (String × JVal))
  deriving Inhabited

private def hexVal (b : UInt8) : Option Nat :=
  if b >= 48 && b <= 57 then some (b.toNat - 48)
  else if b >= 65 && b <= 70 then some (b.toNat - 55)
  else if b >= 97 && b <= 102 then some (b.toNat - 87)
  else none

private def hex4 (a b c d : UInt8) : Option Nat := do
  let x1 ← hexVal a
  let x2 ← hexVal b
  let x3 ← hexVal c
  let x4 ← hexVal d
  return x1 * 4096 + x2 * 256 + x3 * 16 + x4

private def pushUtf8CodepointBA (acc : ByteArray) (cp : Nat) : ByteArray :=
  if cp < 0x80 then
    acc.push (UInt8.ofNat cp)
  else if cp < 0x800 then
    (acc.push (UInt8.ofNat (0xC0 + cp / 64))).push (UInt8.ofNat (0x80 + cp % 64))
  else if cp < 0x10000 then
    let cpSafe := if cp >= 0xD800 && cp <= 0xDFFF then 0xFFFD else cp
    ((acc.push (UInt8.ofNat (0xE0 + cpSafe / 4096))).push
      (UInt8.ofNat (0x80 + (cpSafe / 64) % 64))).push
      (UInt8.ofNat (0x80 + cpSafe % 64))
  else
    (((acc.push (UInt8.ofNat (0xF0 + cp / 262144))).push
      (UInt8.ofNat (0x80 + (cp / 4096) % 64))).push
      (UInt8.ofNat (0x80 + (cp / 64) % 64))).push
      (UInt8.ofNat (0x80 + cp % 64))

private def hexDigitLower (n : Nat) : UInt8 :=
  if n < 10 then UInt8.ofNat (48 + n) else UInt8.ofNat (87 + n)

private def needsJsonEscape (b : UInt8) : Bool :=
  b == 34 || b == 92 || b < 32

private def pushEscapedByteBA (acc : ByteArray) (b : UInt8) : ByteArray :=
  if b == 34 then (acc.push 92).push 34
  else if b == 92 then (acc.push 92).push 92
  else if b == 10 then (acc.push 92).push 110
  else if b == 13 then (acc.push 92).push 114
  else if b == 9  then (acc.push 92).push 116
  else if b == 8  then (acc.push 92).push 98
  else if b == 12 then (acc.push 92).push 102
  else
    let hi := b.toNat / 16
    let lo := b.toNat % 16
    (((((acc.push 92).push 117).push 48).push 48).push (hexDigitLower hi)).push (hexDigitLower lo)

private def jsonEscapeLoopBA (src : ByteArray) (i spanStart : Nat) (acc : ByteArray) : ByteArray :=
  if h : i < src.size then
    let b := src[i]
    if needsJsonEscape b then
      let acc1 := if spanStart < i then acc ++ src.extract spanStart i else acc
      let acc2 := pushEscapedByteBA acc1 b
      jsonEscapeLoopBA src (i + 1) (i + 1) acc2
    else
      jsonEscapeLoopBA src (i + 1) spanStart acc
  else
    if spanStart < src.size then acc ++ src.extract spanStart src.size else acc
termination_by src.size - i

/-- Append JSON-escaped contents of `src` (without surrounding quotes) onto `acc`. -/
def jsonEscapeIntoBA (acc : ByteArray) (src : ByteArray) : ByteArray :=
  jsonEscapeLoopBA src 0 0 acc

/-- Append a quoted JSON string literal `"<escaped>"` onto `acc` in-place. -/
def jsonQuoteIntoBA (acc : ByteArray) (src : ByteArray) : ByteArray :=
  (jsonEscapeIntoBA (acc.push 34) src).push 34

def jsonQuoteStrIntoBA (acc : ByteArray) (s : String) : ByteArray :=
  jsonQuoteIntoBA acc s.toUTF8

def jsonQuoteBA (src : ByteArray) : ByteArray :=
  jsonQuoteIntoBA (ByteArray.emptyWithCapacity (src.size + 16)) src

def jsonQuoteStr (s : String) : ByteArray :=
  jsonQuoteBA s.toUTF8

/-- Legacy small-`Bytes` JSON string helpers (kept for backward compatibility). -/
def jsonEscape (bs : Bytes) : Bytes :=
  let rec go : Bytes → Bytes → Bytes
    | [], acc => acc.reverse
    | b :: rest, acc =>
      if b == 34 then go rest (34 :: 92 :: acc)
      else if b == 92 then go rest (92 :: 92 :: acc)
      else if b == 10 then go rest (110 :: 92 :: acc)
      else if b == 13 then go rest (114 :: 92 :: acc)
      else if b == 9  then go rest (116 :: 92 :: acc)
      else if b == 8  then go rest (98 :: 92 :: acc)
      else if b == 12 then go rest (102 :: 92 :: acc)
      else if b < 32 then
        let hi := b.toNat / 16
        let lo := b.toNat % 16
        go rest (hexDigitLower lo :: hexDigitLower hi :: 48 :: 48 :: 117 :: 92 :: acc)
      else go rest (b :: acc)
  go bs []

def jsonStr (bs : Bytes) : Bytes :=
  [34] ++ jsonEscape bs ++ [34]

def jsonStrOfString (s : String) : Bytes :=
  jsonStr (utf8Bytes s)

private def litNullBA  : ByteArray := "null".toUTF8
private def litTrueBA  : ByteArray := "true".toUTF8
private def litFalseBA : ByteArray := "false".toUTF8

mutual
  def renderJValIntoBA (acc : ByteArray) : JVal → ByteArray
    | .null    => acc ++ litNullBA
    | .bool b  => acc ++ (if b then litTrueBA else litFalseBA)
    | .num raw => acc ++ raw.toUTF8
    | .str s   => jsonQuoteStrIntoBA acc s
    | .arr xs  => (renderJArrIntoBA (acc.push 91) xs).push 93
    | .obj fs  => (renderJObjIntoBA (acc.push 123) fs).push 125
  termination_by structural j => j

  def renderJArrIntoBA (acc : ByteArray) : List JVal → ByteArray
    | []      => acc
    | [x]     => renderJValIntoBA acc x
    | x :: xs => renderJArrIntoBA ((renderJValIntoBA acc x).push 44) xs
  termination_by structural xs => xs

  def renderJObjIntoBA (acc : ByteArray) : List (String × JVal) → ByteArray
    | []           => acc
    | [(k, v)]     => renderJValIntoBA ((jsonQuoteStrIntoBA acc k).push 58) v
    | (k, v) :: fs => renderJObjIntoBA ((renderJValIntoBA ((jsonQuoteStrIntoBA acc k).push 58) v).push 44) fs
  termination_by structural fs => fs
end

/-- Render `JVal` into a single contiguous `ByteArray` in linear time (zero `List UInt8`). -/
def renderJValBA (j : JVal) : ByteArray :=
  renderJValIntoBA (ByteArray.emptyWithCapacity 128) j

def renderJValString (j : JVal) : String :=
  baToString (renderJValBA j)

def renderJVal (j : JVal) : Bytes :=
  utf8Bytes (renderJValString j)

def jIdRawBA : JVal → ByteArray
  | .num raw => raw.toUTF8
  | .str s   => jsonQuoteStr s
  | .bool b  => if b then litTrueBA else litFalseBA
  | _        => litNullBA

def jIdRaw (j : JVal) : Bytes :=
  utf8Bytes (baToString (jIdRawBA j))

private def skipWsBA (ba : ByteArray) (pos : Nat) : Nat :=
  if h : pos < ba.size then
    if isWsByte ba[pos] then skipWsBA ba (pos + 1) else pos
  else pos
termination_by ba.size - pos

private def decodeSimpleEsc (b : UInt8) : UInt8 :=
  if b == 110 then 10
  else if b == 114 then 13
  else if b == 116 then 9
  else if b == 98  then 8
  else if b == 102 then 12
  else b

/-- Tail-recursive `ByteArray` cursor JSON string parser: bulk-slices unescaped runs via
    `ByteArray.extract` (`memcpy`), zero per-byte heap wrappers, zero `.data.toList`. -/
private def parseJStringBA (ba : ByteArray) (pos spanStart : Nat) (acc : ByteArray) :
    Option (String × Nat) :=
  if h : pos < ba.size then
    let b := ba[pos]
    if b == 34 then
      let finalAcc := if spanStart < pos then acc ++ ba.extract spanStart pos else acc
      some (baToString finalAcc, pos + 1)
    else if b == 92 then
      let acc1 := if spanStart < pos then acc ++ ba.extract spanStart pos else acc
      if h1 : pos + 1 < ba.size then
        let esc := ba[pos + 1]
        if esc == 117 then
          if h6 : pos + 6 ≤ ba.size then
            match hex4 (ba[pos + 2]'(by omega)) (ba[pos + 3]'(by omega))
                       (ba[pos + 4]'(by omega)) (ba[pos + 5]'(by omega)) with
            | none => none
            | some cp =>
              if cp >= 0xD800 && cp <= 0xDBFF then
                if h12 : pos + 12 ≤ ba.size then
                  if ba[pos + 6]'(by omega) == 92 && ba[pos + 7]'(by omega) == 117 then
                    match hex4 (ba[pos + 8]'(by omega)) (ba[pos + 9]'(by omega))
                               (ba[pos + 10]'(by omega)) (ba[pos + 11]'(by omega)) with
                    | some cp2 =>
                      if cp2 >= 0xDC00 && cp2 <= 0xDFFF then
                        let full := 0x10000 + (cp - 0xD800) * 1024 + (cp2 - 0xDC00)
                        parseJStringBA ba (pos + 12) (pos + 12) (pushUtf8CodepointBA acc1 full)
                      else
                        parseJStringBA ba (pos + 6) (pos + 6) (pushUtf8CodepointBA acc1 cp)
                    | none =>
                      parseJStringBA ba (pos + 6) (pos + 6) (pushUtf8CodepointBA acc1 cp)
                  else
                    parseJStringBA ba (pos + 6) (pos + 6) (pushUtf8CodepointBA acc1 cp)
                else
                  parseJStringBA ba (pos + 6) (pos + 6) (pushUtf8CodepointBA acc1 cp)
              else
                parseJStringBA ba (pos + 6) (pos + 6) (pushUtf8CodepointBA acc1 cp)
          else none
        else
          parseJStringBA ba (pos + 2) (pos + 2) (acc1.push (decodeSimpleEsc esc))
      else none
    else
      parseJStringBA ba (pos + 1) spanStart acc
  else none
termination_by ba.size - pos
decreasing_by
  all_goals (simp_wf; omega)

private def isPrimChar (b : UInt8) : Bool :=
  (b >= 48 && b <= 57) || (b >= 65 && b <= 90) || (b >= 97 && b <= 122) ||
  b == 45 || b == 43 || b == 46

private def takePrimEndBA (ba : ByteArray) (pos : Nat) : Nat :=
  if h : pos < ba.size then
    if isPrimChar ba[pos] then takePrimEndBA ba (pos + 1) else pos
  else pos
termination_by ba.size - pos

mutual
  private def parseJValBA : Nat → ByteArray → Nat → Option (JVal × Nat)
    | 0, _, _ => none
    | fuel + 1, ba, pos =>
      let s := skipWsBA ba pos
      if hs : s < ba.size then
        let b := ba[s]
        if b == 34 then
          match parseJStringBA ba (s + 1) (s + 1) ByteArray.empty with
          | none => none
          | some (strVal, after) => some (.str strVal, after)
        else if b == 91 then
          parseJArrBA fuel ba (s + 1) []
        else if b == 123 then
          parseJObjBA fuel ba (s + 1) []
        else if isPrimChar b then
          let stop := takePrimEndBA ba (s + 1)
          let stopClamped := min (max (s + 1) stop) ba.size
          let tokStr := baToString (ba.extract s stopClamped)
          let val : JVal :=
            if tokStr == "null" then .null
            else if tokStr == "true" then .bool true
            else if tokStr == "false" then .bool false
            else .num tokStr
          some (val, stopClamped)
        else none
      else none

  private def parseJArrBA : Nat → ByteArray → Nat → List JVal → Option (JVal × Nat)
    | 0, _, _, _ => none
    | fuel + 1, ba, pos, acc =>
      let c := skipWsBA ba pos
      if hc : c < ba.size then
        if ba[c] == 93 then
          some (.arr acc.reverse, c + 1)
        else
          match parseJValBA fuel ba c with
          | none => none
          | some (v, after) =>
            let c2 := skipWsBA ba after
            if hc2 : c2 < ba.size then
              let sep := ba[c2]
              if sep == 93 then
                some (.arr (v :: acc).reverse, c2 + 1)
              else if sep == 44 then
                parseJArrBA fuel ba (c2 + 1) (v :: acc)
              else none
            else none
      else none

  private def parseJObjBA : Nat → ByteArray → Nat → List (String × JVal) → Option (JVal × Nat)
    | 0, _, _, _ => none
    | fuel + 1, ba, pos, acc =>
      let c := skipWsBA ba pos
      if hc : c < ba.size then
        let b := ba[c]
        if b == 125 then
          some (.obj acc.reverse, c + 1)
        else if b == 34 then
          match parseJStringBA ba (c + 1) (c + 1) ByteArray.empty with
          | none => none
          | some (key, afterK) =>
            let cCol := skipWsBA ba afterK
            if hCol : cCol < ba.size then
              if ba[cCol] == 58 then
                match parseJValBA fuel ba (cCol + 1) with
                | none => none
                | some (v, afterV) =>
                  let c2 := skipWsBA ba afterV
                  if hc2 : c2 < ba.size then
                    let sep := ba[c2]
                    if sep == 125 then
                      some (.obj ((key, v) :: acc).reverse, c2 + 1)
                    else if sep == 44 then
                      parseJObjBA fuel ba (c2 + 1) ((key, v) :: acc)
                    else none
                  else none
              else none
            else none
        else none
      else none
end

/-- Parse a complete JSON value from a contiguous `ByteArray` in $O(N)$ time & memory. -/
def parseJsonBA (ba : ByteArray) : Option JVal :=
  match parseJValBA (2 * ba.size + 4) ba 0 with
  | some (v, after) => if skipWsBA ba after >= ba.size then some v else none
  | none => none

def parseJsonString (s : String) : Option JVal :=
  parseJsonBA s.toUTF8

def parseJson (bs : Bytes) : Option JVal :=
  parseJsonBA bs.toByteArray

/- ## 3. Typed JSON Decoders & Field Combinators (1-Line `CodeSynth` Target) -/

def jGet (j : JVal) (k : String) : Option JVal :=
  match j with
  | .obj fs => (fs.find? (fun p => p.1 == k)).map Prod.snd
  | _ => none

def asStr : JVal → Except String String
  | .str s => .ok s
  | _      => .error "expected JSON string"

def asBytes : JVal → Except String Bytes
  | .str s => .ok (utf8Bytes s)
  | _      => .error "expected JSON string"

def asNat : JVal → Except String Nat
  | .num raw =>
    match parseNatStr raw with
    | some n => .ok n
    | none   => .error ("invalid Nat: " ++ raw)
  | .str raw =>
    match parseNatStr raw with
    | some n => .ok n
    | none   => .error ("invalid Nat string: " ++ raw)
  | _ => .error "expected JSON natural number"

def asUInt32 (j : JVal) : Except String UInt32 :=
  (asNat j).map UInt32.ofNat

def asInt : JVal → Except String Int
  | .num raw =>
    match parseIntStr raw with
    | some i => .ok i
    | none   => .error ("invalid Int: " ++ raw)
  | .str raw =>
    match parseIntStr raw with
    | some i => .ok i
    | none   => .error ("invalid Int string: " ++ raw)
  | _ => .error "expected JSON integer"

def asBool : JVal → Except String Bool
  | .bool b => .ok b
  | _       => .error "expected JSON boolean"

def asObj : JVal → Except String JVal
  | j@(.obj _) => .ok j
  | _          => .error "expected JSON object"

def asOpt {α : Type} (dec : JVal → Except String α) : JVal → Except String (Option α)
  | .null => .ok none
  | j     => (dec j).map Option.some

private def decodeListAux {α : Type} (dec : JVal → Except String α) (idx : Nat) :
    List JVal → List α → Except String (List α)
  | [], acc => .ok acc.reverse
  | x :: xs, acc =>
    match dec x with
    | .ok v    => decodeListAux dec (idx + 1) xs (v :: acc)
    | .error e => .error ("item[" ++ toString idx ++ "]: " ++ e)

def asList {α : Type} (dec : JVal → Except String α) : JVal → Except String (List α)
  | .arr xs => decodeListAux dec 0 xs []
  | _       => .error "expected JSON array"

def getField {α : Type} (j : JVal) (key : String) (dec : JVal → Except String α) :
    Except String α :=
  match jGet j key with
  | none   => .error ("missing required field '" ++ key ++ "'")
  | some v =>
    match dec v with
    | .ok a    => .ok a
    | .error e => .error ("field '" ++ key ++ "': " ++ e)

def getFieldD {α : Type} (j : JVal) (key : String) (dec : JVal → Except String α)
    (defaultVal : α) : Except String α :=
  match jGet j key with
  | none       => .ok defaultVal
  | some .null => .ok defaultVal
  | some v     =>
    match dec v with
    | .ok a    => .ok a
    | .error e => .error ("field '" ++ key ++ "': " ++ e)

def getStr (j : JVal) (key : String) : Except String String :=
  getField j key asStr

def getStrD (j : JVal) (key : String) (d : String) : Except String String :=
  getFieldD j key asStr d

def getBytes (j : JVal) (key : String) : Except String Bytes :=
  getField j key asBytes

def getBytesD (j : JVal) (key : String) (d : Bytes) : Except String Bytes :=
  getFieldD j key asBytes d

def getNat (j : JVal) (key : String) : Except String Nat :=
  getField j key asNat

def getNatD (j : JVal) (key : String) (d : Nat) : Except String Nat :=
  getFieldD j key asNat d

def getUInt32 (j : JVal) (key : String) : Except String UInt32 :=
  getField j key asUInt32

def getUInt32D (j : JVal) (key : String) (d : UInt32) : Except String UInt32 :=
  getFieldD j key asUInt32 d

def getInt (j : JVal) (key : String) : Except String Int :=
  getField j key asInt

def getIntD (j : JVal) (key : String) (d : Int) : Except String Int :=
  getFieldD j key asInt d

def getBool (j : JVal) (key : String) : Except String Bool :=
  getField j key asBool

def getBoolD (j : JVal) (key : String) (d : Bool) : Except String Bool :=
  getFieldD j key asBool d

def getOpt {α : Type} (j : JVal) (key : String) (dec : JVal → Except String α) :
    Except String (Option α) :=
  match jGet j key with
  | none       => .ok none
  | some .null => .ok none
  | some v     =>
    match dec v with
    | .ok a    => .ok (some a)
    | .error e => .error ("field '" ++ key ++ "': " ++ e)

def getList {α : Type} (j : JVal) (key : String) (dec : JVal → Except String α) :
    Except String (List α) :=
  getField j key (asList dec)

def getListD {α : Type} (j : JVal) (key : String) (dec : JVal → Except String α)
    (d : List α) : Except String (List α) :=
  getFieldD j key (asList dec) d

def getObj (j : JVal) (key : String) : Except String JVal :=
  getField j key asObj

def getObjD (j : JVal) (key : String) (d : JVal) : Except String JVal :=
  getFieldD j key asObj d

/- ## 4. Compact `ByteArray` JSON-RPC 2.0 & Dual MCP Stdio Framing (Zero `.data.toList`) -/

inductive RpcFraming where
  | lineDelimited
  | contentLength
  deriving Repr, DecidableEq, Inhabited

/-- Contiguous `ByteArray` + read cursor `pos` carry-over buffer (zero `List UInt8` nodes). -/
structure RpcReadBuf where
  buf : ByteArray := ByteArray.empty
  pos : Nat       := 0
  deriving Inhabited

def RpcReadBuf.empty : RpcReadBuf := {}

/-- Compact consumed prefix bytes so `buf` stays uniquely owned for in-place geometric `++`. -/
def RpcReadBuf.compact (rb : RpcReadBuf) : RpcReadBuf :=
  if rb.pos == 0 then rb
  else if rb.pos >= rb.buf.size then { buf := ByteArray.empty, pos := 0 }
  else if rb.pos >= 65536 || rb.pos * 2 >= rb.buf.size then
    { buf := rb.buf.extract rb.pos rb.buf.size, pos := 0 }
  else rb

def mkResultReplyBodyBA (idRaw resultJson : ByteArray) : ByteArray :=
  let cap := 32 + idRaw.size + resultJson.size
  let acc := ByteArray.emptyWithCapacity cap
  (((acc ++ "{\"jsonrpc\":\"2.0\",\"id\":".toUTF8) ++ idRaw) ++ ",\"result\":".toUTF8 ++ resultJson).push 125

def mkErrorReplyBodyBA (idRaw : ByteArray) (code : Int) (msg : ByteArray) : ByteArray :=
  let codeBA := (toString code).toUTF8
  let acc := ByteArray.emptyWithCapacity (64 + idRaw.size + msg.size)
  let p1 := (((acc ++ "{\"jsonrpc\":\"2.0\",\"id\":".toUTF8) ++ idRaw) ++
    ",\"error\":{\"code\":".toUTF8 ++ codeBA) ++ ",\"message\":".toUTF8
  (jsonQuoteIntoBA p1 msg) ++ "}}".toUTF8

def mkToolCallResultJsonBA (isError : Bool) (text : ByteArray) : ByteArray :=
  let acc := ByteArray.emptyWithCapacity (64 + text.size)
  let p1 := jsonQuoteIntoBA (acc ++ "{\"content\":[{\"type\":\"text\",\"text\":".toUTF8) text
  (p1 ++ "}],\"isError\":".toUTF8 ++ (if isError then litTrueBA else litFalseBA)).push 125

def mkToolReplyBodyBA (idRaw : ByteArray) (isError : Bool) (text : ByteArray) : ByteArray :=
  mkResultReplyBodyBA idRaw (mkToolCallResultJsonBA isError text)

def frameRpcMessageBA (mode : RpcFraming) (body : ByteArray) : ByteArray :=
  match mode with
  | .lineDelimited => body.push 10
  | .contentLength =>
    let hdr := ("Content-Length: " ++ toString body.size ++ "\r\n\r\n").toUTF8
    hdr ++ body

/-- Legacy `Bytes` wrappers delegating to `ByteArray` builders. -/
def mkResultReplyBody (idRaw resultJson : Bytes) : Bytes :=
  utf8Bytes (baToString (mkResultReplyBodyBA idRaw.toByteArray resultJson.toByteArray))

def mkErrorReplyBody (idRaw : Bytes) (code : Int) (msg : Bytes) : Bytes :=
  utf8Bytes (baToString (mkErrorReplyBodyBA idRaw.toByteArray code msg.toByteArray))

def mkToolCallResultJson (isError : Bool) (text : Bytes) : Bytes :=
  utf8Bytes (baToString (mkToolCallResultJsonBA isError text.toByteArray))

def mkToolReplyBody (idRaw : Bytes) (isError : Bool) (text : Bytes) : Bytes :=
  mkResultReplyBody idRaw (mkToolCallResultJson isError text)

def frameRpcMessage (mode : RpcFraming) (body : Bytes) : Bytes :=
  utf8Bytes (baToString (frameRpcMessageBA mode body.toByteArray))

private def skipCrLfBA (ba : ByteArray) (pos : Nat) : Nat :=
  if h : pos < ba.size then
    let b := ba[pos]
    if b == 10 || b == 13 then skipCrLfBA ba (pos + 1) else pos
  else pos
termination_by ba.size - pos

private def findByteFromBA (ba : ByteArray) (needle : UInt8) (pos stop : Nat) : Option Nat :=
  if h : pos < stop ∧ stop ≤ ba.size then
    if ba[pos]'(Nat.lt_of_lt_of_le h.1 h.2) == needle then some pos
    else findByteFromBA ba needle (pos + 1) stop
  else none
termination_by stop - pos

private def asciiEqCaseInsensitiveBA (ba : ByteArray) (pos : Nat) (litLower : ByteArray) : Bool :=
  if pos + litLower.size > ba.size then false
  else
    let rec go (k : Nat) : Bool :=
      if h : k < litLower.size then
        if hB : pos + k < ba.size then
          if lowerAsciiByte ba[pos + k] == litLower[k] then go (k + 1)
          else false
        else false
      else true
    termination_by litLower.size - k
    go 0

private def litContentLenColonBA : ByteArray := "content-length:".toUTF8
private def litContentTypeColonBA : ByteArray := "content-type:".toUTF8
private def litContentLenKeyBA : ByteArray := "content-length".toUTF8

private def looksLikeHeaderStartBA (ba : ByteArray) (pos : Nat) : Bool :=
  asciiEqCaseInsensitiveBA ba pos litContentLenColonBA ||
  asciiEqCaseInsensitiveBA ba pos litContentTypeColonBA

private def findHeaderEndBA (ba : ByteArray) (pos : Nat) : Option (Nat × Nat) :=
  if h : pos + 1 < ba.size then
    let b0 := ba[pos]'(by omega)
    let b1 := ba[pos + 1]
    if b0 == 10 && b1 == 10 then
      some (pos, pos + 2)
    else if h4 : pos + 3 < ba.size then
      if b0 == 13 && b1 == 10 && ba[pos + 2]'(by omega) == 13 && ba[pos + 3] == 10 then
        some (pos, pos + 4)
      else
        findHeaderEndBA ba (pos + 1)
    else
      findHeaderEndBA ba (pos + 1)
  else none
termination_by ba.size - pos

private def parseContentLengthHeaderBA (ba : ByteArray) (start stop : Nat) : Option Nat :=
  if h : start < stop ∧ stop ≤ ba.size then
    let lineEnd := (findByteFromBA ba 10 start stop).getD stop
    let colonOpt := findByteFromBA ba 58 start lineEnd
    let hit? : Option Nat :=
      match colonOpt with
      | none => none
      | some colIdx =>
        let (kl, kr) := trimBoundsBA ba start colIdx
        if kr - kl == litContentLenKeyBA.size &&
           asciiEqCaseInsensitiveBA ba kl litContentLenKeyBA then
          parseNatSliceBA ba (colIdx + 1) lineEnd
        else none
    match hit? with
    | some n => some n
    | none =>
      if hAdv : start ≤ lineEnd ∧ lineEnd < stop then
        parseContentLengthHeaderBA ba (lineEnd + 1) stop
      else none
  else none
termination_by stop - start
decreasing_by
  simp_wf; omega

inductive FrameExtractBA where
  | needMore (remaining : RpcReadBuf)
  | invalid  (reason : String) (remaining : RpcReadBuf)
  | ready    (framing : RpcFraming) (payload : ByteArray) (remaining : RpcReadBuf)
  deriving Inhabited

private def extractRpcFrameAuxBA (ba : ByteArray) : Nat → Nat → FrameExtractBA
  | 0, _ => .needMore RpcReadBuf.empty
  | fuel + 1, p0 =>
    let p := skipCrLfBA ba p0
    if p < ba.size then
      if looksLikeHeaderStartBA ba p then
        match findHeaderEndBA ba p with
        | none => .needMore { buf := ba, pos := p }
        | some (hdrEnd, bodyStart) =>
          match parseContentLengthHeaderBA ba p hdrEnd with
          | none => .invalid "INVALID_CONTENT_LENGTH_HEADER" { buf := ba, pos := bodyStart }
          | some len =>
            if bodyStart + len > ba.size then
              .needMore { buf := ba, pos := p }
            else
              let nextPos := bodyStart + len
              let rem : RpcReadBuf :=
                if nextPos >= ba.size then RpcReadBuf.empty
                else { buf := ba, pos := nextPos }
              .ready .contentLength (ba.extract bodyStart nextPos) rem
      else
        match findByteFromBA ba 10 p ba.size with
        | none => .needMore { buf := ba, pos := p }
        | some nlIdx =>
          let (tl, tr) := trimBoundsBA ba p nlIdx
          let nextPos := nlIdx + 1
          if tl >= tr then
            extractRpcFrameAuxBA ba fuel nextPos
          else
            let rem : RpcReadBuf :=
              if nextPos >= ba.size then RpcReadBuf.empty
              else { buf := ba, pos := nextPos }
            .ready .lineDelimited (ba.extract tl tr) rem
    else
      .needMore RpcReadBuf.empty

/-- Extract one JSON-RPC 2.0 frame from `rb : RpcReadBuf` via pure integer cursor slicing
    (auto-detects `Content-Length: N\r\n\r\n<body>` and newline-delimited JSON lines). -/
def extractRpcFrameBA (rb : RpcReadBuf) : FrameExtractBA :=
  extractRpcFrameAuxBA rb.buf (rb.buf.size - rb.pos + 2) rb.pos

private def loopMachine {Δ : List Cap} {S A B : Type}
    (init : A) (body : A → PosixMachine Δ S (A ⊕ B)) :
    PosixMachine Δ (A × S) B where
  init := (init, (body init).init)
  step := fun (a, s) => ((body a).step s).bind fun
    | .inl s'        => .pure (.inl (a, s'))
    | .inr (.inl a') => .pure (.inl (a', (body a').init))
    | .inr (.inr b)  => .pure (.inr b)

/-- Read all bytes from `fd` until EOF into a single contiguous `ByteArray` in $O(N)$ time
    (zero `List UInt8` unpacking, replacing quadratic `BufReader.ingest`). -/
def readAllFdMachineBA {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (fd : Fd) :=
  loopMachine ByteArray.empty fun acc =>
    PosixMachine.doneOr (A := ByteArray ⊕ Option ByteArray) <|
      .inr <|
        let readAct : FreeSys Δ (Ret ByteArray) :=
          FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo
        (PosixMachine.ofFree readAct).map fun rRes =>
          match rRes with
          | .err .EINTR => Sum.inl acc
          | .ok chunk =>
            if chunk.size == 0 then Sum.inr (some acc)
            else Sum.inl (acc ++ chunk)
          | _ => Sum.inr none

/-- Write an entire contiguous `ByteArray` to `fd` via an integer offset cursor (zero `List UInt8`). -/
def writeByteArrayMachine {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (fd : Fd) (payload : ByteArray) :=
  loopMachine (0 : Nat) fun off =>
    PosixMachine.doneOr (A := Nat ⊕ Bool) <|
      if off >= payload.size then .inl (.inr true)
      else
        let slice := if off == 0 then payload else payload.extract off payload.size
        let act : FreeSys Δ (Ret Nat) :=
          FreeSys.call (PolyOp.mutate (.stream fd slice none)).toSys hIo
        .inr <|
          (PosixMachine.ofFree act).map fun r =>
            match r with
            | .ok n         => if n == 0 then Sum.inr false else Sum.inl (off + n)
            | .err .EINTR   => Sum.inl off
            | _             => Sum.inr false

/-- Write a framed JSON-RPC `ByteArray` message to `fd`. -/
def writeRpcFrameMachineBA {Δ : List Cap} (hIo : .fdIoCap ∈ Δ)
    (fd : Fd) (mode : RpcFraming) (body : ByteArray) :=
  writeByteArrayMachine hIo fd (frameRpcMessageBA mode body)

/-- Read a single JSON-RPC frame from `fd` into a contiguous `ByteArray` using `RpcReadBuf`
    (zero `.data.toList`, zero quadratic list cloning). -/
def readRpcFrameMachineBA {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (fd : Fd) (initBuf : RpcReadBuf) :=
  loopMachine initBuf fun cur =>
    PosixMachine.doneOr (A := RpcReadBuf ⊕ (Option (RpcFraming × ByteArray) × RpcReadBuf)) <|
      match extractRpcFrameBA cur with
      | .ready mode payload rest => .inl (.inr (some (mode, payload), rest))
      | .invalid _ rest          => .inl (.inl rest)
      | .needMore keep           =>
        .inr <|
          let readAct : FreeSys Δ (Ret ByteArray) :=
            FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo
          (PosixMachine.ofFree readAct).map fun rRes =>
            match rRes with
            | .err .EINTR => Sum.inl keep
            | .ok chunk =>
              if chunk.size == 0 then
                let (tl, tr) := trimBoundsBA keep.buf keep.pos keep.buf.size
                if tl >= tr || looksLikeHeaderStartBA keep.buf tl then
                  Sum.inr (none, RpcReadBuf.empty)
                else
                  Sum.inr (some (.lineDelimited, keep.buf.extract tl tr), RpcReadBuf.empty)
              else
                let ⟨b0, p0⟩ := keep.compact
                Sum.inl { buf := b0 ++ chunk, pos := p0 }
            | _ => Sum.inr (none, keep)

/-- Backward-compatible `Bytes` wrappers delegating to `writeRpcFrameMachineBA` / `readRpcFrameMachineBA`. -/
def writeRpcFrameMachine {Δ : List Cap} (hIo : .fdIoCap ∈ Δ)
    (fd : Fd) (mode : RpcFraming) (body : Bytes) :=
  writeRpcFrameMachineBA hIo fd mode body.toByteArray

def readRpcFrameMachine {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (fd : Fd) (initBuf : Bytes) :=
  (readRpcFrameMachineBA hIo fd { buf := initBuf.toByteArray, pos := 0 }).map fun (res?, rest) =>
    let restBytes : Bytes :=
      if rest.pos >= rest.buf.size then []
      else utf8Bytes (baToString (rest.buf.extract rest.pos rest.buf.size))
    match res? with
    | none => (none, restBytes)
    | some (m, p) => (some (m, utf8Bytes (baToString p)), restBytes)

end LojitaSys.Chassis.JsonRpc
