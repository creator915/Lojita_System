import LojitaCtx.Oracle.Spec

namespace LojitaCtx.Oracle
open LojitaCtx.Posix

/-!
# Functor 2: Prefix-Free Monoidal Wire Codec (`LojitaCtx.Oracle.WireFunctor`)

Maps structured `KernelOp` / `KernelReply` messages to/from length-prefixed byte frames over
`AF_UNIX` `SOCK_STREAM` sockets.

Proves (`0` `sorry`):
1. `packFrames_nil` & `packFrames_append`: Monoid homomorphism (1-object functor) laws
   `(List Bytes, [], ++) ⥤ (Bytes, [], ++)`;
2. `readU32be_u32be`, `unpackChunk_packChunk`, `unpackFrames_packFrames`: Exact stream
   de-coalescing (zero sticky-packet boundary ambiguity);
3. Roundtrip faithfulness for `ModRef`, epistemic seals (`ClosedSeal`, `SatSeal`, `ExeSeal`),
   `verifyExeSeal`, and `KernelReply`.
-/

/-- Maximum single IPC frame size (`16 MiB`), bounding allocation on untrusted socket reads. -/
def maxWireFrameBytes : Nat := 256 * 256 * 256

/-- Exact `< 2^32` predicate expressed in base-256 so Lean's C++ kernel never unrolls `2^24`. -/
def U32Small (n : Nat) : Prop :=
  ((n / 256) / 256) / 256 < 256

/-- Encode `< 2^32` as 4 big-endian bytes in base-256 Horner form. -/
def u32be (n : Nat) : Bytes :=
  let q0 := n / 256
  let q1 := q0 / 256
  let q2 := q1 / 256
  [ (q2 % 256).toUInt8
  , (q1 % 256).toUInt8
  , (q0 % 256).toUInt8
  , (n % 256).toUInt8 ]

/-- Decode 4 big-endian bytes from the head of `bs` via base-256 Horner evaluation. -/
def readU32be : Bytes → Option (Nat × Bytes)
  | b3 :: b2 :: b1 :: b0 :: rest =>
    some ((((b3.toNat * 256 + b2.toNat) * 256 + b1.toNat) * 256 + b0.toNat), rest)
  | _ => none

theorem readU32be_u32be (n : Nat) (h : U32Small n) (rest : Bytes) :
    readU32be (u32be n ++ rest) = some (n, rest) := by
  simp only [u32be, List.cons_append, List.nil_append, readU32be]
  have b256 : (0 : Nat) < 256 := by omega
  have hMod (x : Nat) : (x % 256).toUInt8.toNat = x % 256 := by
    rw [UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.mod_lt x b256)
  rw [hMod, hMod, hMod, hMod]
  have hTop : ((n / 256) / 256) / 256 < 256 := h
  rw [Nat.mod_eq_of_lt hTop]
  have d0 := Nat.div_add_mod n 256
  have d1 := Nat.div_add_mod (n / 256) 256
  have d2 := Nat.div_add_mod ((n / 256) / 256) 256
  apply congrArg Option.some
  apply congrArg (·, rest)
  calc ((((n / 256) / 256) / 256 * 256 + ((n / 256) / 256) % 256) * 256 + (n / 256) % 256) * 256 + n % 256
    _ = ((256 * (((n / 256) / 256) / 256) + ((n / 256) / 256) % 256) * 256 + (n / 256) % 256) * 256 + n % 256 := by
          rw [Nat.mul_comm (((n / 256) / 256) / 256) 256]
    _ = (((n / 256) / 256) * 256 + (n / 256) % 256) * 256 + n % 256 := by rw [d2]
    _ = (256 * ((n / 256) / 256) + (n / 256) % 256) * 256 + n % 256 := by
          rw [Nat.mul_comm ((n / 256) / 256) 256]
    _ = (n / 256) * 256 + n % 256 := by rw [d1]
    _ = 256 * (n / 256) + n % 256 := by rw [Nat.mul_comm (n / 256) 256]
    _ = n := d0

/-- Prefix-free chunk encoder: `[len_be32] ++ payload`. -/
def packChunk (payload : Bytes) : Bytes :=
  u32be payload.length ++ payload

/-- Prefix-free chunk decoder: splits exact `len` bytes from stream if `bs.length >= len`. -/
def unpackChunk (stream : Bytes) : Option (Bytes × Bytes) :=
  match readU32be stream with
  | none => none
  | some (len, afterHdr) =>
    if afterHdr.length < len then none
    else some (afterHdr.take len, afterHdr.drop len)

theorem unpackChunk_packChunk (payload : Bytes) (h : U32Small payload.length) (rest : Bytes) :
    unpackChunk (packChunk payload ++ rest) = some (payload, rest) := by
  dsimp only [packChunk, unpackChunk]
  rw [List.append_assoc, readU32be_u32be payload.length h]
  dsimp only
  have hNotLt : ¬ (payload ++ rest).length < payload.length := by simp
  simp only [hNotLt, ↓reduceIte]
  rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length,
      List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]

/-- Monoidal frame stream encoder: maps `(List Bytes, [], ++)` into `(Bytes, [], ++)`. -/
def packFrames : List Bytes → Bytes
  | [] => []
  | f :: fs => packChunk f ++ packFrames fs
termination_by structural fs => fs

theorem packFrames_nil : packFrames [] = [] := rfl

theorem packFrames_append (xs ys : List Bytes) :
    packFrames (xs ++ ys) = packFrames xs ++ packFrames ys := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    dsimp only [List.cons_append, packFrames]
    rw [ih, List.append_assoc]

/-- Decode `k` consecutive frames from a concatenated byte stream. -/
def unpackFrames : Nat → Bytes → Option (List Bytes × Bytes)
  | 0, rest => some ([], rest)
  | k + 1, stream =>
    match unpackChunk stream with
    | none => none
    | some (f, rem) =>
      match unpackFrames k rem with
      | none => none
      | some (fs, tail) => some (f :: fs, tail)
termination_by structural k _ => k

/-- **Prefix-Free Monoidal Faithfulness Theorem**:
    Concatenating any number of framed messages on an `AF_UNIX` `SOCK_STREAM` socket never
    introduces packet-boundary ambiguity. -/
theorem unpackFrames_packFrames (frames : List Bytes)
    (hValid : ∀ f ∈ frames, U32Small f.length) (rest : Bytes) :
    unpackFrames frames.length (packFrames frames ++ rest) = some (frames, rest) := by
  induction frames with
  | nil => rfl
  | cons f fs ih =>
    have hf : U32Small f.length := hValid f (List.mem_cons_self ..)
    have hfs : ∀ g ∈ fs, U32Small g.length := fun g hg => hValid g (List.mem_cons_of_mem f hg)
    dsimp only [List.length_cons, packFrames]
    rw [List.append_assoc]
    dsimp only [unpackFrames]
    rw [unpackChunk_packChunk f hf]
    dsimp only
    rw [ih hfs]

def packList {A : Type} (enc : A → Bytes) (xs : List A) : Bytes :=
  u32be xs.length ++ packFrames (xs.map enc)

def unpackList {A : Type} (dec : Bytes → Option A) (stream : Bytes) : Option (List A × Bytes) :=
  match readU32be stream with
  | none => none
  | some (n, rem) =>
    if rem.length < n * 4 then none
    else
      match unpackFrames n rem with
      | none => none
      | some (raws, tail) =>
        match raws.mapM dec with
        | some items => some (items, tail)
        | none => none

def unpackLastChunk (stream : Bytes) : Option Bytes :=
  match unpackChunk stream with
  | some (x, rest) => if rest.isEmpty then some x else none
  | none => none

theorem unpackLastChunk_packChunk (payload : Bytes) (h : U32Small payload.length) :
    unpackLastChunk (packChunk payload) = some payload := by
  have p := unpackChunk_packChunk payload h []
  rw [List.append_nil] at p
  dsimp only [unpackLastChunk]
  rw [p]
  rfl

def packBool (b : Bool) : Bytes := [if b then 1 else 0]

def unpackBool : Bytes → Option (Bool × Bytes)
  | [] => none
  | tag :: rest =>
    if tag == 0 then some (false, rest)
    else if tag == 1 then some (true, rest)
    else none

theorem unpackBool_packBool (b : Bool) (rest : Bytes) :
    unpackBool (packBool b ++ rest) = some (b, rest) := by
  cases b <;> rfl

/-!
## Typed `KernelOp` & `KernelReply` Codecs (Notice: NO `stop` opcode exists!)
-/

def encodeModRef : ModRef → Bytes
  | .inline src  => 0 :: packChunk src
  | .casBlob sha => 1 :: packChunk sha

def decodeModRef : Bytes → Option ModRef
  | [] => none
  | tag :: rest =>
    if tag == 0 then ModRef.inline <$> unpackLastChunk rest
    else if tag == 1 then ModRef.casBlob <$> unpackLastChunk rest
    else none

def ModRef.Valid : ModRef → Prop
  | .inline src  => U32Small src.length
  | .casBlob sha => U32Small sha.length

theorem decodeModRef_encodeModRef (m : ModRef) (h : m.Valid) :
    decodeModRef (encodeModRef m) = some m := by
  cases m with
  | inline src =>
    change (if (0 : UInt8) == 0 then ModRef.inline <$> unpackLastChunk (packChunk src) else _) = _
    rw [unpackLastChunk_packChunk src h]
    rfl
  | casBlob sha =>
    change (if (1 : UInt8) == 0 then _ else if (1 : UInt8) == 1 then ModRef.casBlob <$> unpackLastChunk (packChunk sha) else _) = _
    rw [unpackLastChunk_packChunk sha h]
    rfl

def encodeClosedSeal (s : ClosedSeal) : Bytes :=
  packChunk s.snapHash ++ packChunk s.modName

def decodeClosedSeal (bs : Bytes) : Option ClosedSeal :=
  match unpackChunk bs with
  | some (snap, r1) => ClosedSeal.mk snap <$> unpackLastChunk r1
  | none => none

theorem decodeClosedSeal_encodeClosedSeal (s : ClosedSeal)
    (h1 : U32Small s.snapHash.length) (h2 : U32Small s.modName.length) :
    decodeClosedSeal (encodeClosedSeal s) = some s := by
  cases s with
  | mk snap modN =>
    dsimp only [encodeClosedSeal, decodeClosedSeal]
    rw [unpackChunk_packChunk snap h1]
    dsimp only
    rw [unpackLastChunk_packChunk modN h2]
    rfl

def encodeOpenSeal (s : OpenSeal) : Bytes :=
  packChunk s.snapHash ++ packList id s.pendingAxioms

def decodeOpenSeal (bs : Bytes) : Option OpenSeal :=
  match unpackChunk bs with
  | some (snap, r1) =>
    match unpackList some r1 with
    | some (axs, r2) => if r2.isEmpty then some ⟨snap, axs⟩ else none
    | none => none
  | none => none

def encodeSatSeal (s : SatSeal) : Bytes :=
  packBool s.subspec ++ packChunk s.specHash ++ packChunk s.implHash

def decodeSatSeal (bs : Bytes) : Option SatSeal :=
  match unpackBool bs with
  | some (sub, r1) =>
    match unpackChunk r1 with
    | some (sh, r2) => (fun ih => SatSeal.mk sh ih sub) <$> unpackLastChunk r2
    | none => none
  | none => none

theorem decodeSatSeal_encodeSatSeal (s : SatSeal)
    (h1 : U32Small s.specHash.length) (h2 : U32Small s.implHash.length) :
    decodeSatSeal (encodeSatSeal s) = some s := by
  cases s with
  | mk sh ih sub =>
    dsimp only [encodeSatSeal, decodeSatSeal]
    rw [List.append_assoc, unpackBool_packBool]
    dsimp only
    rw [unpackChunk_packChunk sh h1]
    dsimp only
    rw [unpackLastChunk_packChunk ih h2]
    rfl

def encodeRefuteSeal (s : RefuteSeal) : Bytes :=
  packChunk s.specHash ++ packList id s.culprits

def decodeRefuteSeal (bs : Bytes) : Option RefuteSeal :=
  match unpackChunk bs with
  | some (sh, r1) =>
    match unpackList some r1 with
    | some (cs, r2) => if r2.isEmpty then some ⟨sh, cs⟩ else none
    | none => none
  | none => none

def encodeExeSeal (s : ExeSeal) : Bytes :=
  packChunk s.binBlobHash ++ packChunk s.entry

def decodeExeSeal (bs : Bytes) : Option ExeSeal :=
  match unpackChunk bs with
  | some (bh, r1) => ExeSeal.mk bh <$> unpackLastChunk r1
  | none => none

theorem decodeExeSeal_encodeExeSeal (s : ExeSeal)
    (h1 : U32Small s.binBlobHash.length) (h2 : U32Small s.entry.length) :
    decodeExeSeal (encodeExeSeal s) = some s := by
  cases s with
  | mk bh ent =>
    dsimp only [encodeExeSeal, decodeExeSeal]
    rw [unpackChunk_packChunk bh h1]
    dsimp only
    rw [unpackLastChunk_packChunk ent h2]
    rfl

/-- Encode a `KernelOp` into an unframed wire payload (tags `0..5` ONLY; zero `stop` tag). -/
def encodeKernelOp : KernelOp → Bytes
  | .checkClosed deps mod =>
    0 :: (packList encodeModRef deps ++ packChunk (encodeModRef mod))
  | .checkGlue deps stubs mod spec =>
    1 :: (packBool spec ++ packList encodeModRef deps ++
          packList encodeModRef stubs ++ packChunk (encodeModRef mod))
  | .satisfies deps stubs spec impl sub =>
    2 :: (packBool sub ++ packList encodeModRef deps ++ packList encodeModRef stubs ++
          packChunk (encodeModRef spec) ++ packChunk (encodeModRef impl))
  | .checkRefute deps spec wit =>
    3 :: (packList encodeModRef deps ++ packChunk (encodeModRef spec) ++ packChunk (encodeModRef wit))
  | .buildExe deps entry =>
    4 :: (packList encodeModRef deps ++ packChunk entry)
  | .verifyExeSeal cand =>
    5 :: encodeExeSeal cand

/-- Decode an unframed wire payload back into `KernelOp`. -/
def decodeKernelOp : Bytes → Option KernelOp
  | [] => none
  | tag :: r0 =>
    if tag == 0 then
      match unpackList decodeModRef r0 with
      | some (deps, r1) =>
        match unpackLastChunk r1 >>= decodeModRef with
        | some mod => some (.checkClosed deps mod)
        | none => none
      | none => none
    else if tag == 1 then
      match unpackBool r0 with
      | some (spec, r1) =>
        match unpackList decodeModRef r1 with
        | some (deps, r2) =>
          match unpackList decodeModRef r2 with
          | some (stubs, r3) =>
            match unpackLastChunk r3 >>= decodeModRef with
            | some mod => some (.checkGlue deps stubs mod spec)
            | none => none
          | none => none
        | none => none
      | none => none
    else if tag == 2 then
      match unpackBool r0 with
      | some (sub, r1) =>
        match unpackList decodeModRef r1 with
        | some (deps, r2) =>
          match unpackList decodeModRef r2 with
          | some (stubs, r3) =>
            match unpackChunk r3 with
            | some (sRaw, r4) =>
              match decodeModRef sRaw, unpackLastChunk r4 >>= decodeModRef with
              | some spec, some impl => some (.satisfies deps stubs spec impl sub)
              | _, _ => none
            | none => none
          | none => none
        | none => none
      | none => none
    else if tag == 3 then
      match unpackList decodeModRef r0 with
      | some (deps, r1) =>
        match unpackChunk r1 with
        | some (sRaw, r2) =>
          match decodeModRef sRaw, unpackLastChunk r2 >>= decodeModRef with
          | some spec, some wit => some (.checkRefute deps spec wit)
          | _, _ => none
        | none => none
      | none => none
    else if tag == 4 then
      match unpackList decodeModRef r0 with
      | some (deps, r1) => KernelOp.buildExe deps <$> unpackLastChunk r1
      | none => none
    else if tag == 5 then
      KernelOp.verifyExeSeal <$> decodeExeSeal r0
    else none

theorem decodeKernelOp_verifyExeSeal (cand : ExeSeal)
    (h1 : U32Small cand.binBlobHash.length) (h2 : U32Small cand.entry.length) :
    decodeKernelOp (encodeKernelOp (.verifyExeSeal cand)) = some (.verifyExeSeal cand) := by
  change (if (5 : UInt8) == 0 then _ else if (5 : UInt8) == 1 then _ else if (5 : UInt8) == 2 then _
          else if (5 : UInt8) == 3 then _ else if (5 : UInt8) == 4 then _
          else if (5 : UInt8) == 5 then KernelOp.verifyExeSeal <$> decodeExeSeal (encodeExeSeal cand)
          else none) = _
  rw [decodeExeSeal_encodeExeSeal cand h1 h2]
  rfl

/-- Encode a typed `KernelReply k` into an unframed wire payload. -/
def encodeKernelReply : (k : KernelRetKind) → KernelReply k → Bytes
  | _,          .error err => 0 :: packChunk err
  | .closed,    .ok v      => 1 :: encodeClosedSeal v
  | .openGlue,  .ok v      => 1 :: encodeOpenSeal v
  | .sat,       .ok v      => 1 :: encodeSatSeal v
  | .refute,    .ok v      => 1 :: encodeRefuteSeal v
  | .exe,       .ok v      => 1 :: encodeExeSeal v
  | .sealValid, .ok b      => 1 :: packBool b

/-- Decode an unframed wire payload back into `KernelReply k`. -/
def decodeKernelReply (k : KernelRetKind) : Bytes → Option (KernelReply k)
  | [] => none
  | tag :: rest =>
    if tag == 0 then
      Except.error <$> unpackLastChunk rest
    else if tag == 1 then
      match k with
      | .closed    => Except.ok <$> decodeClosedSeal rest
      | .openGlue  => Except.ok <$> decodeOpenSeal rest
      | .sat       => Except.ok <$> decodeSatSeal rest
      | .refute    => Except.ok <$> decodeRefuteSeal rest
      | .exe       => Except.ok <$> decodeExeSeal rest
      | .sealValid =>
        match unpackBool rest with
        | some (b, tail) => if tail.isEmpty then some (.ok b) else none
        | none => none
    else none

theorem decodeKernelReply_error (k : KernelRetKind) (err : Bytes) (h : U32Small err.length) :
    decodeKernelReply k (encodeKernelReply k (.error err)) = some (.error err) := by
  change (if (0 : UInt8) == 0 then Except.error <$> unpackLastChunk (packChunk err) else _) = _
  rw [unpackLastChunk_packChunk err h]
  rfl

theorem decodeKernelReply_sealValid (b : Bool) :
    decodeKernelReply .sealValid (encodeKernelReply .sealValid (.ok b)) = some (.ok b) := by
  cases b <;> rfl

end LojitaCtx.Oracle
