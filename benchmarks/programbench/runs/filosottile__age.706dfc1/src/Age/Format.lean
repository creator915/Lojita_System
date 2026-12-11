import Age.Types
namespace Age.Format

open Age.Types

-- The alphabet is RFC 4648 standard Base64 (not the URL-safe alphabet).
private def symbol (n : Nat) : UInt8 :=
  (if n < 26 then 65 + n else if n < 52 then 97 + (n - 26)
   else if n < 62 then 48 + (n - 52) else if n == 62 then 43 else 47).toUInt8

private def encode64 (padded : Bool) : Data → Data → Data
  | [], acc => acc.reverse
  | [a], acc =>
    let x := a.toNat
    let acc' := symbol (x % 4 * 16) :: symbol (x / 4) :: acc
    (if padded then 61 :: 61 :: acc' else acc').reverse
  | [a,b], acc =>
    let x := a.toNat
    let y := b.toNat
    let acc' := symbol (y % 16 * 4) :: symbol (x % 4 * 16 + y / 16) :: symbol (x / 4) :: acc
    (if padded then 61 :: acc' else acc').reverse
  | a::b::c::more, acc =>
    let x := a.toNat
    let y := b.toNat
    let z := c.toNat
    encode64 padded more (symbol (z % 64) :: symbol (y % 16 * 4 + z / 64) ::
      symbol (x % 4 * 16 + y / 16) :: symbol (x / 4) :: acc)

def b64 (bs : Data) : String :=
  (String.fromUTF8? (encode64 false bs []).toByteArray).getD ""

private def digit (c : UInt8) (i : Nat) : Except Nat Nat :=
  let n := c.toNat
  if 65 ≤ n && n ≤ 90 then .ok (n - 65)
  else if 97 ≤ n && n ≤ 122 then .ok (n - 97 + 26)
  else if 48 ≤ n && n ≤ 57 then .ok (n - 48 + 52)
  else if n == 43 then .ok 62
  else if n == 47 then .ok 63
  else .error i

-- Offsets refer to bytes in this Base64 string. Discarded low bits must
-- be zero, both for raw unpadded fields and for the padded armor body.
private def decode64 (padded : Bool) : Data → Nat → Data → Except Nat Data
  | [], _, acc => .ok acc.reverse
  | [_], i, _ => .error i
  | [a,b], i, acc => do
    let x ← digit a i
    let y ← digit b (i+1)
    if padded || y % 16 != 0 then throw i
    return ((x * 4 + y / 16).toUInt8 :: acc).reverse
  | [a,b,c], i, acc => do
    let x ← digit a i
    let y ← digit b (i+1)
    if padded && c == 61 then throw (i+3)
    let z ← digit c (i+2)
    if padded then throw i
    if z % 4 != 0 then throw (i+2)
    return ((y % 16 * 16 + z / 4).toUInt8 :: (x * 4 + y / 16).toUInt8 :: acc).reverse
  | a::b::c::d::more, i, acc => do
    let x ← digit a i
    let y ← digit b (i+1)
    let acc' := (x * 4 + y / 16).toUInt8 :: acc
    if padded && c == 61 then
      if d != 61 then throw (i+2)
      if y % 16 != 0 then throw (i+2)
      if !more.isEmpty then throw (i+4)
      return acc'.reverse
    let z ← digit c (i+2)
    let acc'' := (y % 16 * 16 + z / 4).toUInt8 :: acc'
    if padded && d == 61 then
      if z % 4 != 0 then throw (i+3)
      if !more.isEmpty then throw (i+4)
      return acc''.reverse
    let w ← digit d (i+3)
    decode64 padded more (i+4) ((z % 4 * 64 + w).toUInt8 :: acc'')

def unb64 (s : String) : Option Data :=
  (decode64 false (bytes s) 0 []).toOption

private def b64Error (i : Nat) : String := "illegal base64 data at input byte " ++ toString i

-- Armor ends on the last nonempty Base64 line. Stanza bodies, in contrast,
-- always end on a *short* line, even when this requires an empty line.
private def wrap64 (stanza : Bool) (suffix : Data) : Data → Nat → Data → Data
  | [], col, acc =>
    (if stanza || col != 0 then 10 :: acc else acc).reverseAux suffix
  | b::more, col, acc =>
    if col == 63 then wrap64 stanza suffix more 0 (10 :: b :: acc)
    else wrap64 stanza suffix more (col+1) (b :: acc)

private def armorBegin := bytes "-----BEGIN AGE ENCRYPTED FILE-----"
private def armorEnd := bytes "-----END AGE ENCRYPTED FILE-----"

private def armorEncode (bs : Data) : Data :=
  armorBegin ++ (10 :: wrap64 false (armorEnd ++ [10]) (encode64 true bs []) 0 [])

private def white (b : UInt8) : Bool := b == 32 || b == 9 || b == 13 || b == 10

private def hexDigit (n : Nat) : Char := Char.ofNat (if n < 10 then 48+n else 87+n)
private def hexByte (n : Nat) : String :=
  String.ofList [hexDigit (n / 16 % 16), hexDigit (n % 16)]

private def quoteChar (acc : String) (c : Char) : String :=
  match c.toNat with
  | 7 => acc ++ "\\a"
  | 8 => acc ++ "\\b"
  | 9 => acc ++ "\\t"
  | 10 => acc ++ "\\n"
  | 11 => acc ++ "\\v"
  | 12 => acc ++ "\\f"
  | 13 => acc ++ "\\r"
  | 34 => acc ++ "\\\""
  | 92 => acc ++ "\\\\"
  | n =>
    if n == 65279 then acc ++ "\\ufeff"
    else if n < 32 || n == 127 then acc ++ "\\x" ++ hexByte n
    else if n ≥ 128 && n ≤ 160 then acc ++ "\\u00" ++ hexByte n
    else acc.push c

private def quoted (d : Data) : String :=
  let s := match String.fromUTF8? d.toByteArray with
    | some s => s.toList.foldl quoteChar "\""
    | none => d.foldl (fun (s : String) (b : UInt8) =>
        if b < 128 then quoteChar s (Char.ofNat b.toNat) else s ++ "\\x" ++ hexByte b.toNat) "\""
  s.push '"'

def quoteBytes (d : Data) : String := quoted d

def armorDecodeLine (d : Data) : Except String Data :=
  (decode64 true d 0 []).mapError (fun n => "invalid armor: " ++ b64Error n)

private def quotedLine (d : Data) : String := quoted (d ++ [10])

-- Keep the location of a terminal armor error. A line obtained before that
-- point still belongs to the current header phase (intro, opening or body).
private structure Frame where
  data : Data
  fault : Option String

private def badArmor (outRev : Data) (msg : String) : Frame :=
  ⟨outRev.reverse, some ("invalid armor: " ++ msg)⟩

-- The textual envelope may use CRLF. Only remove a CR in that position;
-- spaces and tabs inside a Base64 line are not Base64 characters.
private def armorLine (lineRev : Data) : Data :=
  match lineRev with
  | 13 :: more => more.reverse
  | _ => lineRev.reverse

private def finishArmor (outRev extra : Data) : Frame :=
  if extra.all white then (if extra.length >= 1024 then badArmor outRev "too much trailing whitespace" else ⟨outRev.reverse, none⟩)
  else badArmor outRev "trailing data after armored file"

private def readArmor : Data → Data → Data → Bool → Frame
  | [], lineRev, outRev, _ =>
    if armorLine lineRev == armorEnd then finishArmor outRev []
    else badArmor outRev "unexpected EOF"
  | b :: more, lineRev, outRev, short =>
    if b != 10 then readArmor more (b :: lineRev) outRev short
    else
      let line := armorLine lineRev
      if line == armorEnd then finishArmor outRev more
      else if short then badArmor outRev ("invalid closing line: " ++ quoted line)
      else if line.isEmpty then badArmor outRev "empty line in armored data"
      else if line.length > 64 then badArmor outRev "column limit exceeded"
      else match decode64 true line 0 [] with
        | .error i => badArmor outRev (b64Error i)
        | .ok bs => readArmor more [] (bs.reverseAux outRev) (bs.length < 48)

private def unarmor (bs : Data) : Frame :=
  let lead := (bs.take 1025).takeWhile white
  let extra := ((lead.splitOn 10).getLast?).getD []
  let t := bs.drop lead.length
  if lead.length <= 1024 && armorBegin.isPrefixOf t then
    let opening := armorLine ((extra ++ t.takeWhile (· != 10)).reverse)
    if opening != armorBegin then badArmor [] ("invalid first line: " ++ quoted opening)
    else match t.drop armorBegin.length with
    | 10 :: more => readArmor more [] [] false
    | 13 :: 10 :: more => readArmor more [] [] false
    | [] | [13] => badArmor [] "unexpected EOF"
    | _ => badArmor [] "malformed opening line"
  else ⟨bs, none⟩

private def magic := bytes "age-encryption.org/v1"
private def dash := bytes "---"
private def arrow := bytes "->"

private def readErr (e : String) := "failed to read header: " ++ e
private def syntaxErr (e : String) := readErr ("parsing age header: " ++ e)
private def stanzaErr (e : String) := readErr ("failed to parse header: " ++ e)

private def oldFormat := "\nnote: this might be a file encrypted with an old beta version of age or rage; use age v1.0.0-beta6 or rage to decrypt it"

private inductive Phase where
  | start
  | opening
  | body (typ : String) (args : List String) (bodyRev : Data)

private def endOfHeaderInput (phase : Phase) (lineRev : Data) (fault : Option String) : String :=
  let reason := fault.getD "EOF"
  match phase with
  | .start => match fault with
    | some e => syntaxErr ("failed to read intro: " ++ e)
    | none => syntaxErr "file is empty"
  | .opening =>
    if lineRev.length < 3 then syntaxErr ("failed to read header: " ++ reason)
    else if dash.isPrefixOf lineRev.reverse then readErr ("failed to read header: " ++ reason)
    else stanzaErr ("failed to read line: " ++ reason)
  | .body .. => stanzaErr ("failed to read line: " ++ reason)

private def isWord (w : String) : Bool :=
  !w.isEmpty && w.toList.all fun c => 33 ≤ c.toNat && c.toNat ≤ 126

private def closingMAC (line : Data) : Except String Data := do
  let [tag, m] := (str line).splitOn " "
    | throw (syntaxErr ("malformed closing line: " ++ quotedLine line))
  if tag != "---" then throw (syntaxErr ("malformed closing line: " ++ quotedLine line))
  if m.contains '\r' then throw (syntaxErr ("malformed closing line " ++ quotedLine line ++ ": unexpected newline character"))
  let mac ← (decode64 false (bytes m) 0 []).mapError fun i =>
    syntaxErr ("malformed closing line " ++ quotedLine line ++ ": " ++ b64Error i)
  if mac.length != 32 then
    throw (syntaxErr ("malformed closing line " ++ quotedLine line ++ ": <nil>"))
  return mac

private def openStanza (line : Data) : Except String (String × List String) := do
  let head :: fields := (str line).splitOn " "
    | throw (stanzaErr ("malformed stanza opening line: " ++ quotedLine line))
  if head != "->" then throw (stanzaErr ("malformed stanza opening line: " ++ quotedLine line))
  let typ :: args := fields | throw (stanzaErr ("malformed stanza: " ++ quotedLine line))
  if !isWord typ || !args.all isWord then throw (stanzaErr ("malformed stanza: " ++ quotedLine line))
  return (typ, args)

private def bodyLine (line : Data) : Except String Data := do
  if dash.isPrefixOf line || arrow.isPrefixOf line then
    throw (stanzaErr ("malformed body line " ++ quotedLine line ++ ": stanza ended without a short line" ++ oldFormat))
  if line.contains 13 then throw (stanzaErr ("parsing age header: malformed body line " ++ quotedLine line ++ ": unexpected newline character"))
  let bs ← (decode64 false line 0 []).mapError fun i =>
    stanzaErr ("parsing age header: malformed body line " ++ quotedLine line ++ ": " ++ b64Error i)
  if bs.length > 48 then
    throw (stanzaErr ("parsing age header: malformed body line " ++ quotedLine line ++ ": too long"))
  return bs

-- Consume only header lines. The suffix after the MAC's LF is binary and
-- is handed off without any newline, character-set, or stanza processing.
private def readHeader (fault : Option String) : Data → Data → Phase → List Stanza → Data → Except String Parsed
  | [], lineRev, phase, _, _ => .error (endOfHeaderInput phase lineRev fault)
  | b :: more, lineRev, phase, sts, authRev => do
    if b != 10 then readHeader fault more (b :: lineRev) phase sts authRev
    else
      let line := lineRev.reverse
      match phase with
      | .start =>
        if line != magic then throw (syntaxErr ("unexpected intro: " ++ quotedLine line))
        readHeader fault more [] .opening [] (10 :: lineRev)
      | .opening =>
        if dash.isPrefixOf line then
          let mac ← closingMAC line
          if let some e := fault then throw e
          return { stanzas := sts.reverse, authenticated := authRev.reverseAux dash, mac, stream := more }
        else
          let (typ, args) ← openStanza line
          readHeader fault more [] (.body typ args []) sts (10 :: (lineRev ++ authRev))
      | .body typ args bodyRev =>
        let bs ← bodyLine line
        let bodyRev' := bs.reverseAux bodyRev
        let authRev' := 10 :: (lineRev ++ authRev)
        if bs.length == 48 then readHeader fault more [] (.body typ args bodyRev') sts authRev'
        else
          let st : Stanza := ⟨typ, args, bodyRev'.reverse⟩
          readHeader fault more [] .opening (st :: sts) authRev'

def parseHeaderData (bs : Data) (fault : Option String := none) : Except String Parsed :=
  if (magic ++ [13]).isPrefixOf bs || ([255,254] ++ magic.flatMap (fun q => [q,0])).isPrefixOf bs then
    .error "invalid header intro\nage: hint: it looks like this file was corrupted by PowerShell redirection\nage: hint: consider using -o or -a to encrypt files in PowerShell"
  else readHeader fault bs [] .start [] []

def parse (bs : Data) : Except String Parsed :=
  let f := unarmor bs
  parseHeaderData f.data f.fault

private def putStanza (s : Stanza) (rest : Data) : Data :=
  bytes (String.intercalate " " ("->" :: s.typ :: s.args)) ++
    (10 :: wrap64 true rest (encode64 false s.body []) 0 [])

private def authenticatedHeader (sts : List Stanza) : Data :=
  magic ++ (10 :: sts.foldr putStanza dash)

private def headerMAC (c : CryptoOps) (fileKey auth : Data) : Data :=
  c.hmac (c.hkdf fileKey [] (bytes "header")) auth

private def payloadKey (c : CryptoOps) (fileKey payloadNonce : Data) : Data :=
  c.hkdf fileKey payloadNonce (bytes "payload")

private def chunkSize : Nat := 65536
private def tagSize : Nat := 16
private def chunkNonce (i : Nat) (last : Bool) : Data :=
  toBE 11 i ++ [if last then 1 else 0]

private def encChunks (c : CryptoOps) (key : Data) (i : Nat) (pt outRev : Data) : Data :=
  let first := pt.take chunkSize
  let rest := pt.drop chunkSize
  if hr : rest = [] then outRev.reverseAux (c.aeadEnc key (chunkNonce i true) first)
  else
    let enc := c.aeadEnc key (chunkNonce i false) first
    encChunks c key (i+1) rest (enc.reverseAux outRev)
termination_by pt.length
decreasing_by
  have h : ¬ pt.length ≤ chunkSize := fun le => hr (List.drop_eq_nil_iff.mpr le)
  simp [rest, chunkSize] at h ⊢
  omega

-- The stream field of Parsed includes the 16-byte random salt.
def encryptPayload (c : CryptoOps) (fileKey payloadNonce plaintext : Data) : Data :=
  payloadNonce ++ encChunks c (payloadKey c fileKey payloadNonce) 0 plaintext []

-- Randomness is external: fileKey and payloadNonce are fresh 16-byte
-- inputs from the caller. All HMAC/HKDF/AEAD computations are delegated
-- to the supplied cryptographic operations, in their specified order.
def encryptFile (c : CryptoOps) (sts : List Stanza) (fileKey payloadNonce plaintext : Data)
    (armor : Bool) : Data :=
  let auth := authenticatedHeader sts
  let mac := headerMAC c fileKey auth
  let payload := encryptPayload c fileKey payloadNonce plaintext
  let file := auth ++ (32 :: (encode64 false mac [] ++ (10 :: payload)))
  if armor then armorEncode file else file

-- For equal-length MACs, accumulate every byte difference; do not stop
-- comparing a MAC on the first mismatching byte.
private def macEqual : Data → Data → UInt8 → Bool
  | [], [], diff => diff == 0
  | x::xs, y::ys, diff => macEqual xs ys (diff ||| (x ^^^ y))
  | _, _, _ => false

private def damaged := "failed to decrypt and authenticate payload chunk, file may be corrupted or tampered with"

private def decChunks (c : CryptoOps) (key : Data) (i : Nat) (ct outRev : Data) :
    Except String Data :=
  let size := chunkSize + tagSize
  let first := ct.take size
  let rest := ct.drop size
  if hr : rest = [] then
    if first.isEmpty then .error "unexpected EOF"
    else if first.length < tagSize then .error damaged
    else match c.aeadDec key (chunkNonce i true) first with
      | some p =>
        if i != 0 && p.isEmpty then .error "last chunk is empty, try age v1.0.0, and please consider reporting this"
        else .ok (outRev.reverseAux p)
      | none =>
        if i != 0 && first.length == tagSize then .error "last chunk is empty, try age v1.0.0, and please consider reporting this"
        else if first.length == size && (c.aeadDec key (chunkNonce i false) first).isSome then
          .error "unexpected EOF"
        else .error damaged
  else
    match c.aeadDec key (chunkNonce i false) first with
    | some p => decChunks c key (i+1) rest (p.reverseAux outRev)
    | none =>
      if (c.aeadDec key (chunkNonce i true) first).isSome then
        .error "trailing data after end of encrypted file"
      else .error damaged
termination_by ct.length
decreasing_by
  have h : ¬ ct.length ≤ size := fun le => hr (List.drop_eq_nil_iff.mpr le)
  simp [rest, size, chunkSize, tagSize] at h ⊢
  omega

def decryptFile (c : CryptoOps) (parsed : Parsed) (fileKey : Data) : Except String Data := do
  if !macEqual (headerMAC c fileKey parsed.authenticated) parsed.mac 0 then
    throw "bad header MAC"
  let nonce := parsed.stream.take 16
  if nonce.length != 16 then
    throw (if nonce.isEmpty then "failed to read nonce: EOF" else "failed to read nonce: unexpected EOF")
  decChunks c (payloadKey c fileKey nonce) 0 (parsed.stream.drop 16) []

-- Parametric wire check: the inverse and tag-length laws of the AEAD
-- suffice for recovery on every plaintext size, including both sides of
-- every 64 KiB boundary. This uses no model cipher or test-only CryptoOps.
private theorem chunksLaw (c : CryptoOps) (key : Data)
    (hlen : ∀ n p, (c.aeadEnc key n p).length = p.length + tagSize)
    (hdec : ∀ n p, c.aeadDec key n (c.aeadEnc key n p) = some p)
    (i : Nat) (pt : Data) :
    ∃ ct : Data, ct ≠ [] ∧
      (∀ a, encChunks c key i pt a = a.reverse ++ ct) ∧
      (i = 0 ∨ pt ≠ [] → ∀ a, decChunks c key i ct a = .ok (a.reverse ++ pt)) := by
  cases hr : pt.drop chunkSize with
  | nil =>
    have bound := List.drop_eq_nil_iff.mp hr
    have hpt := List.take_of_length_le bound
    let ct := c.aeadEnc key (chunkNonce i true) pt
    have hct : ct.length = pt.length + tagSize := hlen _ _
    have hp : tagSize ≤ ct.length := by omega
    have hle : ct.length ≤ chunkSize + tagSize := by omega
    have hpos : ct ≠ [] := by
      intro h
      simp [h, tagSize] at hp
    refine ⟨ct, hpos, ?_, ?_⟩
    · intro a
      rw [encChunks]
      simp [hr, hpt, ct, List.reverseAux_eq]
    · intro h a
      have hd := List.drop_eq_nil_iff.mpr hle
      have ht := List.take_of_length_le hle
      have hb : ct.isEmpty = false := by
        cases he : ct with
        | nil => exact (hpos he).elim
        | cons _ _ => rfl
      have hbad : (i != 0 && pt.isEmpty) = false := by
        rcases h with hi | hn
        · simp [hi]
        · cases pt <;> simp_all
      rw [decChunks]
      simp only [hd, ht, hb, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, Nat.not_lt_of_ge hp,
        ct, hdec, hbad, List.reverseAux_eq]
  | cons b tl =>
    let part := pt.take chunkSize
    have hdlen := congrArg List.length hr
    simp only [List.length_drop, List.length_cons] at hdlen
    have hplen : part.length = chunkSize := by
      simp [part, Nat.min_eq_left (show chunkSize ≤ pt.length by omega)]
    let frame := c.aeadEnc key (chunkNonce i false) part
    have flen : frame.length = chunkSize + tagSize := (hlen _ _).trans (by rw [hplen])
    obtain ⟨tail, nonempty, sealEq, openEq⟩ := chunksLaw c key hlen hdec (i+1) (b :: tl)
    cases tail with
    | nil => exact False.elim (nonempty rfl)
    | cons x xs =>
      refine ⟨frame ++ x :: xs, by simp, ?_, ?_⟩
      · intro a
        rw [encChunks]
        simp [hr, sealEq, List.reverseAux_eq, List.append_assoc, part, frame]
      · intro _ a
        have first : (frame ++ x :: xs).take (chunkSize + tagSize) = frame := by
          rw [← flen, List.take_left]
        have rest : (frame ++ x :: xs).drop (chunkSize + tagSize) = x :: xs := by
          rw [← flen, List.drop_left]
        have combine : part ++ b :: tl = pt := by
          rw [← hr, List.take_append_drop]
        rw [decChunks]
        simp only [first, rest, frame, hdec]
        rw [openEq (.inr (by simp))]
        simp [List.reverseAux_eq, List.append_assoc, combine]
termination_by pt.length
decreasing_by
  simp only [List.length_cons]
  have h := congrArg List.length hr
  simp [chunkSize] at h
  omega

private theorem macEqual_self (d : Data) : macEqual d d 0 = true := by
  induction d with
  | nil => rfl
  | cons b bs ih => simp [macEqual, ih]

theorem decryptFile_valid_stream (c : CryptoOps) (r : Parsed) (fileKey nonce plaintext : Data)
    (hn : nonce.length = 16)
    (hm : r.mac = c.hmac (c.hkdf fileKey [] (bytes "header")) r.authenticated)
    (hs : r.stream = encryptPayload c fileKey nonce plaintext)
    (hlen : ∀ k n p, (c.aeadEnc k n p).length = p.length + 16)
    (hdec : ∀ k n p, c.aeadDec k n (c.aeadEnc k n p) = some p) :
    decryptFile c r fileKey = .ok plaintext := by
  let k := payloadKey c fileKey nonce
  obtain ⟨ct, _, he, hd⟩ := chunksLaw c k (hlen k) (hdec k) 0 plaintext
  have enc : encChunks c k 0 plaintext [] = ct := by simpa using he []
  have dec : decChunks c k 0 ct [] = .ok plaintext := by simpa using hd (.inl rfl) []
  dsimp [k] at enc dec
  have wire : r.stream = nonce ++ ct := hs.trans (by simp [encryptPayload, enc])
  have takeN : r.stream.take 16 = nonce := by rw [wire, ← hn, List.take_left]
  have dropN : r.stream.drop 16 = ct := by rw [wire, ← hn, List.drop_left]
  simp [decryptFile, headerMAC, hm, macEqual_self, takeN, dropN, hn, dec]

private theorem diff_zero (d x y : UInt8) :
    d ||| (x ^^^ y) = 0 ↔ d = 0 ∧ x = y := by
  simp

private theorem macEqual_iff (a b : Data) (d : UInt8) :
    macEqual a b d = true ↔ a = b ∧ d = 0 := by
  induction a generalizing b d with
  | nil => cases b <;> simp [macEqual]
  | cons x xs ih =>
    cases b <;> simp [macEqual, ih, diff_zero, and_assoc, and_left_comm, and_comm]

theorem decryptFile_rejects_bad_MAC (c : CryptoOps) (r : Parsed) (fileKey : Data)
    (bad : r.mac ≠ c.hmac (c.hkdf fileKey [] (bytes "header")) r.authenticated) :
    decryptFile c r fileKey = .error "bad header MAC" := by
  have hn : headerMAC c fileKey r.authenticated ≠ r.mac := Ne.symm bad
  have h : macEqual (headerMAC c fileKey r.authenticated) r.mac 0 = false := by
    cases hx : macEqual (headerMAC c fileKey r.authenticated) r.mac 0 with
    | false => rfl
    | true => exact (hn ((macEqual_iff ..).mp hx).1).elim
  simp [decryptFile, h]
  rfl

end Age.Format
