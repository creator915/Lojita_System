import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor

namespace LojitaSys.Chassis.JsonRpc
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle

/- ## 1. UTF-8 & ASCII Byte Helpers -/

def utf8Bytes (s : String) : Bytes :=
  s.toUTF8.data.toList

def bytesToString (bs : Bytes) : String :=
  (String.fromUTF8? bs.toByteArray).getD ""

def natToBytes (n : Nat) : Bytes :=
  utf8Bytes (toString n)

def intToBytes (i : Int) : Bytes :=
  utf8Bytes (toString i)

private def isSpaceByte (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 13

private def trimLeftWs : Bytes → Bytes
  | [] => []
  | b :: bs => if isSpaceByte b || b == 10 then trimLeftWs bs else b :: bs

def trimBytes (bs : Bytes) : Bytes :=
  (trimLeftWs (trimLeftWs bs).reverse).reverse

def hasPrefixBytes (pre xs : Bytes) : Bool :=
  xs.take pre.length == pre

def lowerAsciiBytes (bs : Bytes) : Bytes :=
  bs.map fun b => if b >= 65 && b <= 90 then b + 32 else b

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

private def parseNatLoop (acc : Nat) : Bytes → Option Nat
  | [] => some acc
  | b :: bs =>
    if b >= 48 && b <= 57 then
      parseNatLoop (acc * 10 + (b.toNat - 48)) bs
    else none

def parseNatBytes (bs : Bytes) : Option Nat :=
  match trimBytes bs with
  | [] => none
  | xs => parseNatLoop 0 xs

def parseIntBytes (bs : Bytes) : Option Int :=
  match trimBytes bs with
  | [] => none
  | 45 :: rest => (parseNatLoop 0 rest).map fun n => - Int.ofNat n
  | 43 :: rest => (parseNatLoop 0 rest).map fun n => Int.ofNat n
  | xs => (parseNatLoop 0 xs).map fun n => Int.ofNat n

/- ## 2. Total UTF-8 JSON AST, Serializer, and Parser -/

inductive JVal where
  | null
  | bool (b : Bool)
  | num  (raw : Bytes)
  | str  (s : Bytes)
  | arr  (xs : List JVal)
  | obj  (fs : List (Bytes × JVal))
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

private def encodeUtf8Codepoint (cp : Nat) : Bytes :=
  if cp < 0x80 then
    [UInt8.ofNat cp]
  else if cp < 0x800 then
    [UInt8.ofNat (0xC0 + cp / 64), UInt8.ofNat (0x80 + cp % 64)]
  else if cp < 0x10000 then
    [UInt8.ofNat (0xE0 + cp / 4096),
     UInt8.ofNat (0x80 + (cp / 64) % 64),
     UInt8.ofNat (0x80 + cp % 64)]
  else
    [UInt8.ofNat (0xF0 + cp / 262144),
     UInt8.ofNat (0x80 + (cp / 4096) % 64),
     UInt8.ofNat (0x80 + (cp / 64) % 64),
     UInt8.ofNat (0x80 + cp % 64)]

private def hexDigitLower (n : Nat) : UInt8 :=
  if n < 10 then UInt8.ofNat (48 + n) else UInt8.ofNat (87 + n)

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

mutual
  def renderJVal : JVal → Bytes
    | .null     => utf8Bytes "null"
    | .bool b   => utf8Bytes (if b then "true" else "false")
    | .num raw  => raw
    | .str s    => jsonStr s
    | .arr xs   => [91] ++ renderJArr xs ++ [93]
    | .obj fs   => [123] ++ renderJObj fs ++ [125]
  termination_by structural j => j

  def renderJArr : List JVal → Bytes
    | []      => []
    | [x]     => renderJVal x
    | x :: xs => renderJVal x ++ [44] ++ renderJArr xs
  termination_by structural xs => xs

  def renderJObj : List (Bytes × JVal) → Bytes
    | []            => []
    | [(k, v)]      => jsonStr k ++ [58] ++ renderJVal v
    | (k, v) :: fs  => jsonStr k ++ [58] ++ renderJVal v ++ [44] ++ renderJObj fs
  termination_by structural fs => fs
end

def renderJValString (j : JVal) : String :=
  bytesToString (renderJVal j)

def jIdRaw : JVal → Bytes
  | .num raw => raw
  | .str s   => jsonStr s
  | .bool b  => utf8Bytes (if b then "true" else "false")
  | _        => utf8Bytes "null"

private def isJsonWs (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 13

private def skipWs : Bytes → Bytes
  | [] => []
  | b :: bs => if isJsonWs b then skipWs bs else b :: bs

private theorem skipWs_le : ∀ (bs : Bytes), (skipWs bs).length ≤ bs.length
  | [] => Nat.le_refl 0
  | b :: bs => by
    simp only [skipWs]
    split
    · have := skipWs_le bs; simp only [List.length_cons]; omega
    · exact Nat.le_refl _

private def decodeSimpleEsc (b : UInt8) : UInt8 :=
  if b == 110 then 10
  else if b == 114 then 13
  else if b == 116 then 9
  else if b == 98  then 8
  else if b == 102 then 12
  else b

private def takeUnicodeEsc (tail : Bytes) (cp : Nat) :
    Bytes × { r : Bytes // r.length ≤ tail.length } :=
  if cp >= 0xD800 && cp <= 0xDBFF then
    match tail with
    | 92 :: 117 :: a2 :: b2 :: c2 :: d2 :: tail2 =>
      match hex4 a2 b2 c2 d2 with
      | some cp2 =>
        if cp2 >= 0xDC00 && cp2 <= 0xDFFF then
          let full := 0x10000 + (cp - 0xD800) * 1024 + (cp2 - 0xDC00)
          (encodeUtf8Codepoint full, ⟨tail2, by simp; omega⟩)
        else (encodeUtf8Codepoint cp, ⟨_, Nat.le_refl _⟩)
      | none => (encodeUtf8Codepoint cp, ⟨_, Nat.le_refl _⟩)
    | _ => (encodeUtf8Codepoint cp, ⟨_, Nat.le_refl _⟩)
  else (encodeUtf8Codepoint cp, ⟨tail, Nat.le_refl _⟩)

private def parseJStringAux (rem : Bytes) (acc : Bytes) :
    Option (Bytes × { r : Bytes // r.length < rem.length }) :=
  match rem with
  | [] => none
  | 34 :: rest => some (acc.reverse, ⟨rest, by simp⟩)
  | 92 :: esc :: rest =>
    if esc == 117 then
      match rest with
      | a :: b :: c :: d :: tail =>
        match hex4 a b c d with
        | none => none
        | some cp =>
          let (utf, ⟨nextRem, hLe⟩) := takeUnicodeEsc tail cp
          (parseJStringAux nextRem (utf.reverse ++ acc)).map
            fun (s, ⟨r, h⟩) => (s, ⟨r, by simp; omega⟩)
      | _ => none
    else
      (parseJStringAux rest (decodeSimpleEsc esc :: acc)).map
        fun (s, ⟨r, h⟩) => (s, ⟨r, by simp; omega⟩)
  | b :: rest =>
    (parseJStringAux rest (b :: acc)).map fun (s, ⟨r, h⟩) => (s, ⟨r, by simp; omega⟩)
termination_by rem.length
decreasing_by
  all_goals (simp_wf; try omega)

private def isPrimChar (b : UInt8) : Bool :=
  (b >= 48 && b <= 57) || (b >= 65 && b <= 90) || (b >= 97 && b <= 122) ||
  b == 45 || b == 43 || b == 46

private def takePrim : Bytes → Bytes × Bytes
  | [] => ([], [])
  | b :: bs =>
    if isPrimChar b then
      let (p, r) := takePrim bs
      (b :: p, r)
    else ([], b :: bs)

private theorem takePrim_snd_le : ∀ (bs : Bytes), (takePrim bs).2.length ≤ bs.length
  | [] => Nat.le_refl 0
  | b :: bs => by
    simp only [takePrim]
    split
    · have := takePrim_snd_le bs; simp only [List.length_cons]; omega
    · exact Nat.le_refl _

mutual
  private def parseJValLen (bs : Bytes) :
      Option (JVal × { r : Bytes // r.length < bs.length }) :=
    let s := skipWs bs
    have hs : s.length ≤ bs.length := skipWs_le bs
    match s with
    | [] => none
    | 34 :: rest =>
      match parseJStringAux rest [] with
      | none => none
      | some (v, ⟨after, h1⟩) =>
        some (.str v, ⟨after, by simp only [List.length_cons] at hs; omega⟩)
    | 91 :: rest =>
      have hRestLt : rest.length < bs.length := by simp only [List.length_cons] at hs; omega
      (parseJArr rest []).map fun (v, ⟨after, hA⟩) => (v, ⟨after, by omega⟩)
    | 123 :: rest =>
      have hRestLt : rest.length < bs.length := by simp only [List.length_cons] at hs; omega
      (parseJObj rest []).map fun (v, ⟨after, hA⟩) => (v, ⟨after, by omega⟩)
    | b :: rest =>
      if isPrimChar b then
        match hP : takePrim rest with
        | (p, after) =>
          have h1 : after.length ≤ rest.length := by
            have := takePrim_snd_le rest; rw [hP] at this; exact this
          have hlt : after.length < bs.length := by simp only [List.length_cons] at hs; omega
          let tok := b :: p
          let val : JVal :=
            if tok == utf8Bytes "null" then .null
            else if tok == utf8Bytes "true" then .bool true
            else if tok == utf8Bytes "false" then .bool false
            else .num tok
          some (val, ⟨after, hlt⟩)
      else none
  termination_by (bs.length, 0)
  decreasing_by
    all_goals (simp_wf; exact Prod.Lex.left _ _ (by omega))

  private def parseJArr (cur : Bytes) (acc : List JVal) :
      Option (JVal × { r : Bytes // r.length < cur.length }) :=
    let c := skipWs cur
    have hc : c.length ≤ cur.length := skipWs_le cur
    match c with
    | [] => none
    | 93 :: after =>
      some (.arr acc.reverse, ⟨after, by simp only [List.length_cons] at hc; omega⟩)
    | c' =>
      match parseJValLen c' with
      | none => none
      | some (v, ⟨after, hAfter⟩) =>
        let c2 := skipWs after
        have hc2 : c2.length ≤ after.length := skipWs_le after
        match c2 with
        | 93 :: after2 =>
          some (.arr (v :: acc).reverse, ⟨after2, by simp only [List.length_cons] at hc2; omega⟩)
        | 44 :: after2 =>
          have hA2 : after2.length < cur.length := by simp only [List.length_cons] at hc2; omega
          (parseJArr after2 (v :: acc)).map fun (res, ⟨r, hr⟩) => (res, ⟨r, by omega⟩)
        | _ => none
  termination_by (cur.length, 1)
  decreasing_by
    · simp_wf
      rcases Nat.lt_or_eq_of_le hc with hlt | heq
      · exact Prod.Lex.left _ _ hlt
      · rw [heq]; exact Prod.Lex.right _ Nat.zero_lt_one
    · simp_wf; exact Prod.Lex.left _ _ hA2

  private def parseJObj (cur : Bytes) (acc : List (Bytes × JVal)) :
      Option (JVal × { r : Bytes // r.length < cur.length }) :=
    let c := skipWs cur
    have hc : c.length ≤ cur.length := skipWs_le cur
    match c with
    | [] => none
    | 125 :: after =>
      some (.obj acc.reverse, ⟨after, by simp only [List.length_cons] at hc; omega⟩)
    | 34 :: kRest =>
      match parseJStringAux kRest [] with
      | none => none
      | some (key, ⟨afterK, hKlt⟩) =>
        let cCol := skipWs afterK
        have hcCol : cCol.length ≤ afterK.length := skipWs_le afterK
        match cCol with
        | 58 :: valStart =>
          have hVlt : valStart.length < cur.length := by
            simp only [List.length_cons] at hc hcCol; omega
          match parseJValLen valStart with
          | none => none
          | some (v, ⟨afterV, hAfterV⟩) =>
            let c2 := skipWs afterV
            have hc2 : c2.length ≤ afterV.length := skipWs_le afterV
            match c2 with
            | 125 :: after2 =>
              some (.obj ((key, v) :: acc).reverse, ⟨after2, by simp only [List.length_cons] at hc2; omega⟩)
            | 44 :: after2 =>
              have hA2 : after2.length < cur.length := by simp only [List.length_cons] at hc2; omega
              (parseJObj after2 ((key, v) :: acc)).map fun (res, ⟨r, hr⟩) => (res, ⟨r, by omega⟩)
            | _ => none
        | _ => none
    | _ => none
  termination_by (cur.length, 1)
  decreasing_by
    · simp_wf; exact Prod.Lex.left _ _ hVlt
    · simp_wf; exact Prod.Lex.left _ _ hA2
end

def parseJson (bs : Bytes) : Option JVal :=
  match parseJValLen bs with
  | some (v, ⟨rest, _⟩) => if (skipWs rest).isEmpty then some v else none
  | none => none

def parseJsonString (s : String) : Option JVal :=
  parseJson (utf8Bytes s)

/- ## 3. Typed JSON Decoders & Field Combinators (1-Line CodeSynth Target) -/

def jGet (j : JVal) (k : String) : Option JVal :=
  match j with
  | .obj fs =>
    let kb := utf8Bytes k
    (fs.find? (fun p => p.1 == kb)).map Prod.snd
  | _ => none

def asBytes : JVal → Except String Bytes
  | .str s => .ok s
  | _      => .error "expected JSON string"

def asStr : JVal → Except String String
  | .str s => .ok (bytesToString s)
  | _      => .error "expected JSON string"

def asNat : JVal → Except String Nat
  | .num raw =>
    match parseNatBytes raw with
    | some n => .ok n
    | none   => .error ("invalid Nat: " ++ bytesToString raw)
  | .str raw =>
    match parseNatBytes raw with
    | some n => .ok n
    | none   => .error ("invalid Nat string: " ++ bytesToString raw)
  | _ => .error "expected JSON natural number"

def asUInt32 (j : JVal) : Except String UInt32 :=
  (asNat j).map UInt32.ofNat

def asInt : JVal → Except String Int
  | .num raw =>
    match parseIntBytes raw with
    | some i => .ok i
    | none   => .error ("invalid Int: " ++ bytesToString raw)
  | .str raw =>
    match parseIntBytes raw with
    | some i => .ok i
    | none   => .error ("invalid Int string: " ++ bytesToString raw)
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

/- ## 4. JSON-RPC 2.0 & Dual MCP Stdio Framing (Line-Delimited + Content-Length) -/

inductive RpcFraming where
  | lineDelimited
  | contentLength
  deriving Repr, DecidableEq, Inhabited

def mkResultReplyBody (idRaw resultJson : Bytes) : Bytes :=
  utf8Bytes "{\"jsonrpc\":\"2.0\",\"id\":" ++ idRaw ++
  utf8Bytes ",\"result\":" ++ resultJson ++ utf8Bytes "}"

def mkErrorReplyBody (idRaw : Bytes) (code : Int) (msg : Bytes) : Bytes :=
  utf8Bytes "{\"jsonrpc\":\"2.0\",\"id\":" ++ idRaw ++
  utf8Bytes ",\"error\":{\"code\":" ++ intToBytes code ++
  utf8Bytes ",\"message\":" ++ jsonStr msg ++ utf8Bytes "}}"

def mkToolCallResultJson (isError : Bool) (text : Bytes) : Bytes :=
  utf8Bytes "{\"content\":[{\"type\":\"text\",\"text\":" ++ jsonStr text ++
  utf8Bytes "}],\"isError\":" ++ utf8Bytes (if isError then "true" else "false") ++
  utf8Bytes "}"

def mkToolReplyBody (idRaw : Bytes) (isError : Bool) (text : Bytes) : Bytes :=
  mkResultReplyBody idRaw (mkToolCallResultJson isError text)

def frameRpcMessage (mode : RpcFraming) (body : Bytes) : Bytes :=
  match mode with
  | .lineDelimited => body ++ [10]
  | .contentLength =>
    utf8Bytes "Content-Length: " ++ natToBytes body.length ++ [13, 10, 13, 10] ++ body

private def findHeaderEnd (buf : Bytes) : Option (Bytes × Bytes) :=
  let rec go (rem acc : Bytes) : Option (Bytes × Bytes) :=
    match rem with
    | 13 :: 10 :: 13 :: 10 :: rest => some (acc.reverse, rest)
    | 10 :: 10 :: rest             => some (acc.reverse, rest)
    | b :: rest                    => go rest (b :: acc)
    | []                           => none
  go buf []

private def splitLinesBytes (bs : Bytes) : List Bytes :=
  let rec go : Bytes → Bytes → List Bytes → List Bytes
    | [], cur, acc => (cur.reverse :: acc).reverse
    | 10 :: rest, cur, acc => go rest [] (cur.reverse :: acc)
    | b :: rest, cur, acc => go rest (b :: cur) acc
  go bs [] []

private def parseContentLengthHeader (hdrBlock : Bytes) : Option Nat :=
  let keyLower := utf8Bytes "content-length"
  let lines := splitLinesBytes hdrBlock
  let rec findCL : List Bytes → Option Nat
    | [] => none
    | l :: ls =>
      match splitFirstByte 58 l with -- ':'
      | some (k, v) =>
        if lowerAsciiBytes (trimBytes k) == keyLower then
          parseNatBytes v
        else findCL ls
      | none => findCL ls
  findCL lines

private def looksLikeHeaderStart (bs : Bytes) : Bool :=
  let low := lowerAsciiBytes (bs.take 15)
  hasPrefixBytes (utf8Bytes "content-length:") low ||
  hasPrefixBytes (utf8Bytes "content-type:") low

inductive FrameExtract where
  | needMore (remaining : Bytes)
  | invalid  (reason : Bytes) (remaining : Bytes)
  | ready    (framing : RpcFraming) (payload : Bytes) (remaining : Bytes)
  deriving Inhabited

private def dropLeadingNewlines : Bytes → Bytes
  | [] => []
  | b :: rest => if b == 10 || b == 13 then dropLeadingNewlines rest else b :: rest

private theorem dropLeadingNewlines_le : ∀ (bs : Bytes), (dropLeadingNewlines bs).length ≤ bs.length
  | [] => Nat.le_refl 0
  | b :: bs => by
    simp only [dropLeadingNewlines]
    split
    · have := dropLeadingNewlines_le bs; simp only [List.length_cons]; omega
    · exact Nat.le_refl _

/-- Extract one JSON-RPC 2.0 frame from `buf`, auto-detecting either
    `Content-Length: N\r\n\r\n<body>` or newline-delimited JSON lines. -/
def extractRpcFrame (buf : Bytes) : FrameExtract :=
  let clean := dropLeadingNewlines buf
  have hClean : clean.length ≤ buf.length := dropLeadingNewlines_le buf
  if clean.isEmpty then
    .needMore []
  else if looksLikeHeaderStart clean then
    match findHeaderEnd clean with
    | none => .needMore clean
    | some (hdrBlock, bodyBuf) =>
      match parseContentLengthHeader hdrBlock with
      | none => .invalid (utf8Bytes "INVALID_CONTENT_LENGTH_HEADER") bodyBuf
      | some len =>
        if bodyBuf.length < len then
          .needMore clean
        else
          .ready .contentLength (bodyBuf.take len) (bodyBuf.drop len)
  else
    match hSp : splitFirstByte 10 clean with
    | none => .needMore clean
    | some (line, rest) =>
      let t := trimBytes line
      if t.isEmpty then
        extractRpcFrame rest
      else .ready .lineDelimited t rest
termination_by buf.length
decreasing_by
  simp_wf
  have hlt := splitFirstByte_snd_lt 10 clean line rest hSp
  omega

private def loopMachine {Δ : List Cap} {S A B : Type}
    (init : A) (body : A → PosixMachine Δ S (A ⊕ B)) :
    PosixMachine Δ (A × S) B where
  init := (init, (body init).init)
  step := fun (a, s) => ((body a).step s).bind fun
    | .inl s'        => .pure (.inl (a, s'))
    | .inr (.inl a') => .pure (.inl (a', (body a').init))
    | .inr (.inr b)  => .pure (.inr b)

/-- Write a framed JSON-RPC message to `fd`. -/
def writeRpcFrameMachine {Δ : List Cap} (hIo : .fdIoCap ∈ Δ)
    (fd : Fd) (mode : RpcFraming) (body : Bytes) :=
  (writeAll hIo { fd := fd, remaining := frameRpcMessage mode body }).map fun (res, _) =>
    match res with
    | .ok () => true
    | _      => false

/-- Read a single JSON-RPC frame from `fd` given a buffered carry-over `initBuf`,
    returning `(some (framing, payload), restBuf)` or `(none, restBuf)` on EOF/error. -/
def readRpcFrameMachine {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (fd : Fd) (initBuf : Bytes) :=
  loopMachine initBuf fun cur =>
    PosixMachine.doneOr (A := Bytes ⊕ (Option (RpcFraming × Bytes) × Bytes)) <|
      match extractRpcFrame cur with
      | .ready mode payload rest => .inl (.inr (some (mode, payload), rest))
      | .invalid _ rest => .inl (.inl rest)
      | .needMore keep =>
        .inr <|
          let readAct : FreeSys Δ (Ret ByteArray) :=
            FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo
          (PosixMachine.ofFree readAct).map fun rRes =>
            match rRes with
            | .err .EINTR => Sum.inl keep
            | .ok chunk =>
              if chunk.size == 0 then
                -- On EOF, attempt to parse any non-empty line-delimited remainder
                let t := trimBytes keep
                if t.isEmpty || looksLikeHeaderStart t then
                  Sum.inr (none, [])
                else
                  Sum.inr (some (.lineDelimited, t), [])
              else
                Sum.inl (keep ++ chunk.data.toList)
            | _ => Sum.inr (none, keep)

end LojitaSys.Chassis.JsonRpc
