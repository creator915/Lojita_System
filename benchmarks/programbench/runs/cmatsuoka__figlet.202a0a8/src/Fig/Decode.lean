import Fig.Control
namespace Fig.Decode
open Fig.Control

/- A UTF-8 prefix carries the bounds on its very next byte. In particular
   E0/ED and F0/F4 cannot introduce overlong, surrogate or oversized codes.
   An invalid prefix never consumes the first byte of the following character. -/
private structure U8 where
  need : Nat := 0
  value : Nat := 0
  lo : Nat := 128
  hi : Nat := 191
  deriving Inhabited


private def byteStep (s : U8) (b : Nat) (out : List Int) : U8 × List Int :=
  if s.need != 0 && s.lo ≤ b && b ≤ s.hi then
    let n := s.value * 64 + (b - 128)
    if s.need == 1 then ({}, Int.ofNat n :: out)
    else ({ need := s.need - 1, value := n }, out)
  else
    let acc := if s.need == 0 then out else 65533 :: out
    if b < 128 then ({}, Int.ofNat b :: acc)
    else if 194 ≤ b && b ≤ 223 then
      ({ need := 1, value := b - 192 }, acc)
    else if 224 ≤ b && b ≤ 239 then
      ({ need := 2, value := b - 224, lo := if b == 224 then 160 else 128,
         hi := if b == 237 then 159 else 191 }, acc)
    else if 240 ≤ b && b ≤ 244 then
      ({ need := 3, value := b - 240, lo := if b == 240 then 144 else 128,
         hi := if b == 244 then 143 else 191 }, acc)
    else ({}, 65533 :: acc)

private def packed (hi lo : Nat) : Nat := hi * 256 + lo
private def isoKey (fin body : Nat) : Nat := fin * 65536 + body

private def whichSet (b : UInt8) : Option (Nat × Bool) :=
  let n := b.toNat
  if 40 ≤ n && n ≤ 43 then some (n - 40, false)
  else if 44 ≤ n && n ≤ 47 then some (n - 44, true)
  else none

private def finalOK (b : UInt8) : Bool := 48 ≤ b.toNat && b.toNat ≤ 126

private def isGraphic (b : Nat) : Bool :=
  (33 ≤ b && b ≤ 126) || (160 ≤ b && b ≤ 255)

private def graphicKey (s : Charset) (body : Nat) : Int :=
  if !s.wide && !s.is96 && s.finalByte == 66 then body   -- ASCII, ESC ( B
  else if !s.wide && s.is96 && s.finalByte == 65 then body + 128 -- ISO Latin-1
  else isoKey s.finalByte body

private inductive EscPhase where
  | plain
  | escape
  | dollar
  | set (index : Nat) (is96 wide : Bool)
  deriving Inhabited

private structure IsoReader where
  regs : Registers
  once : Option Nat := none
  phase : EscPhase := .plain
  half : Option (Charset × Nat × Bool) := none

private def isRight (b : Nat) : Bool := 128 ≤ b

/- Feed an ISO stream one byte at a time. A pending single shift spans
   precisely one graphic character (not one byte of a multibyte character). -/
private def isoStep (s : IsoReader) (c : UInt8) (acc : List Int) : IsoReader × List Int :=
  let n := c.toNat
  let r := s.regs
  let reset := { s with phase := .plain, half := none }
  match s.phase with
  | .escape =>
    if n == 36 then ({ reset with phase := .dollar }, acc)
    else if let some (idx, is96) := whichSet c then
      ({ reset with phase := .set idx is96 false }, acc)
    else match n with
      | 78 => ({ reset with once := some 2 }, acc)
      | 79 => ({ reset with once := some 3 }, acc)
      | 110 => ({ reset with regs.left := 2, once := none }, acc)
      | 111 => ({ reset with regs.left := 3, once := none }, acc)
      | 126 => ({ reset with regs.right := 1 }, acc)
      | 125 => ({ reset with regs.right := 2 }, acc)
      | 124 => ({ reset with regs.right := 3 }, acc)
      | _ => (reset, Int.ofNat (256 + n) :: acc)
  | .dollar =>
    if let some (idx, is96) := whichSet c then
      ({ reset with phase := .set idx is96 true }, acc)
    else if finalOK c then
      ({ reset with regs := designate r 0 ⟨n, true, false⟩ }, acc)
    else (reset, Int.ofNat n :: 36 :: 27 :: acc)
  | .set idx is96 wide =>
    if finalOK c then
      ({ reset with regs := designate r idx ⟨n, wide, is96⟩ }, acc)
    else (reset, Int.ofNat n :: acc)
  | .plain =>
    match n with
    | 27 => ({ s with phase := .escape, half := none }, acc)
    | 14 => ({ reset with regs.left := 1, once := none }, acc)
    | 15 => ({ reset with regs.left := 0, once := none }, acc)
    | 142 => ({ reset with once := some 2 }, acc)
    | 143 => ({ reset with once := some 3 }, acc)
    | _ =>
      if !isGraphic n then (reset, Int.ofNat n :: acc) else
      let right := isRight n
      let lo := n % 128
      let idx := s.once.getD (if right then r.right else r.left)
      let set := r.sets[idx]?.join
      let doneChar := { reset with once := none }
      match s.half with
      | some (prev, lead, side) =>
        if side == right then (doneChar, graphicKey prev (packed lead lo) :: acc)
        else (doneChar, Int.ofNat n :: 65533 :: acc)
      | none =>
        match set with
        | none => (doneChar, Int.ofNat n :: acc)
        | some set =>
          if set.wide then ({ s with half := some (set, lo, right) }, acc)
          else (doneChar, graphicKey set lo :: acc)


inductive Decoder where
  | iso (s : IsoReader)
  | utf (s : U8)
  | asciiHz | tilde
  | pairs (hz : Bool) (lead : Option Nat)

def start (s : State) : Decoder :=
  match s.encoding with
  | .bytes | .iso2022 => .iso ⟨s.registers, none, .plain, none⟩
  | .utf8 => .utf {}
  | .sjis | .big5 => .pairs false none
  | .hz => .asciiHz

private def takeByte (s : Decoder) (c : UInt8) (out : List Int) : Decoder × List Int :=
  match s with
  | .utf u =>
    let (st, acc) := byteStep u c.toNat out
    (.utf st, acc)
  | .iso u =>
    let (st, acc) := isoStep u c out
    (.iso st, acc)
  | .asciiHz =>
    if c == 126 then (.tilde, out) else (.asciiHz, Int.ofNat c.toNat :: out)
  | .tilde =>
    if c == 123 then (.pairs true none, out)
    else if c == 126 then (.asciiHz, 126 :: out)
    else (.asciiHz, out)
  | .pairs hz (some lead) =>
    (.pairs hz none, Int.ofNat (packed lead c.toNat) :: out)
  | .pairs hz none =>
    if hz || (128 ≤ c && c ≤ 159) || (224 ≤ c && c ≤ 239) then
      (.pairs hz (some c.toNat), out)
    else (.pairs hz none, Int.ofNat c.toNat :: out)

def feed (cfg : State) (de : Bool) (d : Decoder) (bs : List UInt8) : Decoder × List Int :=
  let (st,rev) := bs.foldl (fun (p : Decoder × List Int) c => takeByte p.1 c p.2) (d, [])
  (st, rev.reverse.map (rewrite cfg de))

def finish (cfg : State) (de : Bool) (d : Decoder) : List Int :=
  let lastCode : Option Int := match d with
    | .pairs _ (some lead) => some (Int.ofNat (lead * 256) - 1)
    | .utf u => if u.need != 0 then some 65533 else none
    | .iso u =>
      match u.phase with
      | .escape => some 255
      | _ => if u.half.isSome then some 65533 else none
    | _ => none
  lastCode.toList.map (rewrite cfg de)

def translate (s : State) (de : Bool) (bs : List UInt8) : List Int :=
  let (d,cs) := feed s de (start s) bs
  cs ++ finish s de d

end Fig.Decode
