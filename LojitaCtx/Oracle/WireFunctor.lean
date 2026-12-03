import LojitaCtx.Oracle.Spec

/-!
# 4 指令线协议保色函子与虚装备编解码交换图（`LojitaCtx.Oracle.WireFunctor`）

## 本文件用到的范畴式编程核心原语（来自 `ColoredPolycategory`、`Base`、`Coalg` 与 `Spec`）
- **核心层（`Core`）**：`Boundary`、`Hyperedge`、`ColorTree.mono`、`PolyArrow`、`PolyProfunctor`、
  `ColoredPolycategory`、`ServiceBase.lift`（经 `coalgCat`）。
- **函子层（`Functor`）**：`ColorMap`、`PolyArrowMap` / `PolyArrowMap.edge_eq`、`PolyProfunctorMap`、
  `ColorFunctor`、`Proarrow`。
- **虚装备层（`Equipment`）**：`companion`、`vcompProf`、`ProChain`、`evalChain`、`VirtualCell`、
  `ProEquiv`、`FunctorSquareCommutes`。

## 结构总览（完整 4 指令 + 4 应答线协议，零孤立玩具，零空壳函子）
1. **通用前缀无关帧流原语与单子/列表往返定理**：
   - `u32be` / `readU32be`、`packChunk` / `unpackChunk`、`packFrames` / `unpackFrames`、`packList` / `unpackList`；
   - 完整证明 `readU32be_u32be`、`unpackChunk_packChunk`、`packFrames_append`、`unpackFrames_packFrames`
     与 **`unpackList_packList`**。
2. **极简 4 指令与 4 类应答编解码（tag 仅 `0..3`，物理上无 `stop` tag）**：
   - 统一合法性谓词 `KernelOp.Valid` 与 `KernelReply.Valid`；
   - 完整证明 **`decodeKernelOp_encodeKernelOp`**（覆盖 `checkModule`/`buildExe`/`verifyExeSeal`/`evalFast`
     全部 4 条指令）与 **`decodeKernelReply_encodeKernelReply`**（覆盖全部 4 类应答 + `.error`）。
3. **字节线世界 `WireSig`、`wireCoalg` 与非空洞保色函子 `wireEncodeFunctor`**：
   - 将字节线层服务器直接建模为 `ServerCoalg WireSig S`，经 `coalgCat (wireCoalg c)` 自动继承 `NoCtrl` 与终结性；
   - 构造真正的跨签名保色函子 `wireEncodeFunctor c : ColorFunctor (wireEncodeColorMap S) (coalgCat (validCoalg c)) (coalgCat (wireCoalg c))`；
   - **反向提取 `wireDispatch_of_colorFunctor`**：任意此类 `ColorFunctor` 自动逼出字节层精确分发方程（绝非空壳）。
4. **虚装备交换图与端到端切消（`FunctorSquareCommutes` + `ProChain` + `VirtualCell`）**：
   - `opCodecSquare`（全 4 指令编解码环回图 1 交换）与 `replyCodecSquare`（全 4 类应答编解码环回图 1 交换）；
   - `wireTransportChain` 与 `wireTransportCell`：证明三步虚箭头链
     `[encodeStepPro, wireStepPro, decodeStepPro]` 经 `Equipment.evalChain` 切消中间 `Bytes` 帧后，
     精确精化抽象服务的单步转移 `abstractStepPro`。
-/

namespace LojitaCtx.Oracle
open LojitaCtx.ColoredPolycategory LojitaCtx.Posix

/-! ## 1. 通用前缀无关二进制帧原语与 `packList`/`unpackList` 往返定理 -/

/-- 单帧最大字节数（`16 MiB`），界定不受信任 socket 读取的内存分配。 -/
def maxWireFrameBytes : Nat := 256 * 256 * 256

/-- `< 2^32` 长度界（base-256 表达，避免内核展开 `2^24`）。 -/
def U32Small (n : Nat) : Prop :=
  ((n / 256) / 256) / 256 < 256

theorem U32Small.mono {m n : Nat} (hLe : m ≤ n) (h : U32Small n) : U32Small m := by
  dsimp only [U32Small] at h ⊢
  have h1 : m / 256 ≤ n / 256 := Nat.div_le_div_right hLe
  have h2 : (m / 256) / 256 ≤ (n / 256) / 256 := Nat.div_le_div_right h1
  have h3 : ((m / 256) / 256) / 256 ≤ ((n / 256) / 256) / 256 := Nat.div_le_div_right h2
  exact Nat.lt_of_le_of_lt h3 h

/-- 将 `< 2^32` 编码为 4 字节大端序。 -/
def u32be (n : Nat) : Bytes :=
  let q0 := n / 256
  let q1 := q0 / 256
  let q2 := q1 / 256
  [ (q2 % 256).toUInt8
  , (q1 % 256).toUInt8
  , (q0 % 256).toUInt8
  , (n % 256).toUInt8 ]

/-- 从字节流头部解码 4 字节大端序长度。 -/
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
  rw [Nat.mod_eq_of_lt h]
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

/-- 前缀无关单帧编码：`[len_be32] ++ payload`。 -/
def packChunk (payload : Bytes) : Bytes :=
  u32be payload.length ++ payload

/-- 前缀无关单帧解码。 -/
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

/-- 幺半群帧流编码：`(List Bytes, [], ++) ⥤ (Bytes, [], ++)`。 -/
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

theorem packFrames_length_ge (fs : List Bytes) :
    fs.length * 4 ≤ (packFrames fs).length := by
  induction fs with
  | nil => exact Nat.le_refl 0
  | cons f fs ih =>
    simp only [packFrames, packChunk, u32be, List.length_append, List.length_cons, List.length_nil]
    omega

/-- 连续解码 `k` 个前缀无关帧。 -/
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

/-- **无粘包幺半群忠实性定理**。 -/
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

private theorem mapM_map_some {A : Type} (enc : A → Bytes) (dec : Bytes → Option A) :
    ∀ (xs : List A), (∀ x ∈ xs, dec (enc x) = some x) →
      (xs.map enc).mapM dec = some xs
  | [], _ => rfl
  | x :: xs, h => by
      have hx : dec (enc x) = some x := h x (List.mem_cons_self ..)
      have hxs : ∀ y ∈ xs, dec (enc y) = some y := fun y hy => h y (List.mem_cons_of_mem x hy)
      simp only [List.map_cons, List.mapM_cons, hx, mapM_map_some enc dec xs hxs]
      rfl

/-- **列表编解码忠实往返定理**（补齐 `packList`/`unpackList`，支撑全部 4 指令往返）。 -/
theorem unpackList_packList {A : Type} (enc : A → Bytes) (dec : Bytes → Option A)
    (xs : List A) (hLen : U32Small xs.length)
    (hElemLen : ∀ x ∈ xs, U32Small (enc x).length)
    (hElemRt : ∀ x ∈ xs, dec (enc x) = some x) (rest : Bytes) :
    unpackList dec (packList enc xs ++ rest) = some (xs, rest) := by
  dsimp only [packList, unpackList]
  rw [List.append_assoc, readU32be_u32be xs.length hLen]
  dsimp only
  have hGe : xs.length * 4 ≤ (packFrames (xs.map enc) ++ rest).length := by
    have h1 := packFrames_length_ge (xs.map enc)
    rw [List.length_map] at h1
    rw [List.length_append]
    exact Nat.le_trans h1 (Nat.le_add_right _ _)
  have hNotLt : ¬ (packFrames (xs.map enc) ++ rest).length < xs.length * 4 :=
    Nat.not_lt.mpr hGe
  simp only [hNotLt, ↓reduceIte]
  have hFrames : ∀ f ∈ xs.map enc, U32Small f.length := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨x, hx, rfl⟩
    exact hElemLen x hx
  have hUnpack := unpackFrames_packFrames (xs.map enc) hFrames rest
  rw [List.length_map] at hUnpack
  rw [hUnpack]
  dsimp only
  rw [mapM_map_some enc dec xs hElemRt]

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

/-! ## 2. 极简 4 指令与 4 类应答编解码（tag 仅 `0..3`，完整往返定理） -/

def encodeModRef : ModRef → Bytes
  | .inline src  => 0 :: packChunk src
  | .casBlob sha => 1 :: packChunk sha

def decodeModRef : Bytes → Option ModRef
  | [] => none
  | tag :: rest =>
    if tag == 0 then ModRef.inline <$> unpackLastChunk rest
    else if tag == 1 then ModRef.casBlob <$> unpackLastChunk rest
    else none

/-- `ModRef` 合法长度界（同时蕴含内层载荷与整帧编码均 `< 2^32`）。 -/
def ModRef.Valid : ModRef → Prop
  | .inline src  => U32Small (src.length + 5)
  | .casBlob sha => U32Small (sha.length + 5)

theorem ModRef.valid_encoded_len {m : ModRef} (h : m.Valid) :
    U32Small (encodeModRef m).length := by
  cases m with
  | inline src =>
      dsimp only [encodeModRef, packChunk, u32be]
      simp only [List.length_cons, List.length_append, List.length_nil]
      exact U32Small.mono (by omega) h
  | casBlob sha =>
      dsimp only [encodeModRef, packChunk, u32be]
      simp only [List.length_cons, List.length_append, List.length_nil]
      exact U32Small.mono (by omega) h

theorem decodeModRef_encodeModRef (m : ModRef) (h : m.Valid) :
    decodeModRef (encodeModRef m) = some m := by
  cases m with
  | inline src =>
      have hSrc : U32Small src.length := U32Small.mono (by omega) h
      change (if (0 : UInt8) == 0 then ModRef.inline <$> unpackLastChunk (packChunk src) else _) = _
      rw [unpackLastChunk_packChunk src hSrc]
      rfl
  | casBlob sha =>
      have hSha : U32Small sha.length := U32Small.mono (by omega) h
      change (if (1 : UInt8) == 0 then _ else if (1 : UInt8) == 1 then ModRef.casBlob <$> unpackLastChunk (packChunk sha) else _) = _
      rw [unpackLastChunk_packChunk sha hSha]
      rfl

def encodeModSeal (s : ModSeal) : Bytes :=
  packChunk s.snapHash ++ packChunk s.modName

def decodeModSeal (bs : Bytes) : Option ModSeal :=
  match unpackChunk bs with
  | some (snap, r1) => ModSeal.mk snap <$> unpackLastChunk r1
  | none => none

def ModSeal.Valid (s : ModSeal) : Prop :=
  U32Small s.snapHash.length ∧ U32Small s.modName.length

theorem decodeModSeal_encodeModSeal (s : ModSeal) (h : s.Valid) :
    decodeModSeal (encodeModSeal s) = some s := by
  cases s with
  | mk snap modN =>
    dsimp only [encodeModSeal, decodeModSeal]
    rw [unpackChunk_packChunk snap h.1]
    dsimp only
    rw [unpackLastChunk_packChunk modN h.2]
    rfl

def encodeExeSeal (s : ExeSeal) : Bytes :=
  packChunk s.binBlobHash ++ packChunk s.entry

def decodeExeSeal (bs : Bytes) : Option ExeSeal :=
  match unpackChunk bs with
  | some (bh, r1) => ExeSeal.mk bh <$> unpackLastChunk r1
  | none => none

def ExeSeal.Valid (s : ExeSeal) : Prop :=
  U32Small s.binBlobHash.length ∧ U32Small s.entry.length

theorem decodeExeSeal_encodeExeSeal (s : ExeSeal) (h : s.Valid) :
    decodeExeSeal (encodeExeSeal s) = some s := by
  cases s with
  | mk bh ent =>
    dsimp only [encodeExeSeal, decodeExeSeal]
    rw [unpackChunk_packChunk bh h.1]
    dsimp only
    rw [unpackLastChunk_packChunk ent h.2]
    rfl

def encodeFastEvalResult (r : FastEvalResult) : Bytes :=
  packChunk r.engine ++ packChunk r.value

def decodeFastEvalResult (bs : Bytes) : Option FastEvalResult :=
  match unpackChunk bs with
  | some (eng, r1) => FastEvalResult.mk eng <$> unpackLastChunk r1
  | none => none

def FastEvalResult.Valid (r : FastEvalResult) : Prop :=
  U32Small r.engine.length ∧ U32Small r.value.length

theorem decodeFastEvalResult_encodeFastEvalResult (r : FastEvalResult) (h : r.Valid) :
    decodeFastEvalResult (encodeFastEvalResult r) = some r := by
  cases r with
  | mk eng v =>
    dsimp only [encodeFastEvalResult, decodeFastEvalResult]
    rw [unpackChunk_packChunk eng h.1]
    dsimp only
    rw [unpackLastChunk_packChunk v h.2]
    rfl

/-- 将全部 4 指令编码为未加外层帧头的线载荷（tag 仅 `0..3`，绝无 `stop`）。 -/
def encodeKernelOp : KernelOp → Bytes
  | .checkModule deps mod =>
      0 :: (packList encodeModRef deps ++ packChunk (encodeModRef mod))
  | .buildExe deps entry =>
      1 :: (packList encodeModRef deps ++ packChunk entry)
  | .verifyExeSeal cand =>
      2 :: encodeExeSeal cand
  | .evalFast deps mod declName =>
      3 :: (packList encodeModRef deps ++ (packChunk (encodeModRef mod) ++ packChunk declName))

/-- 将线载荷解码回 `KernelOp`。 -/
def decodeKernelOp : Bytes → Option KernelOp
  | [] => none
  | tag :: r0 =>
    if tag == 0 then
      match unpackList decodeModRef r0 with
      | some (deps, r1) =>
        match unpackLastChunk r1 >>= decodeModRef with
        | some mod => some (.checkModule deps mod)
        | none => none
      | none => none
    else if tag == 1 then
      match unpackList decodeModRef r0 with
      | some (deps, r1) => KernelOp.buildExe deps <$> unpackLastChunk r1
      | none => none
    else if tag == 2 then
      KernelOp.verifyExeSeal <$> decodeExeSeal r0
    else if tag == 3 then
      match unpackList decodeModRef r0 with
      | some (deps, r1) =>
        match unpackChunk r1 with
        | some (mRaw, r2) =>
          match decodeModRef mRaw, unpackLastChunk r2 with
          | some mod, some decl => some (.evalFast deps mod decl)
          | _, _ => none
        | none => none
      | none => none
    else none

/-- 统一 4 指令长度合法性谓词。 -/
def KernelOp.Valid : KernelOp → Prop
  | .checkModule deps mod =>
      U32Small deps.length ∧ (∀ d ∈ deps, d.Valid) ∧ mod.Valid
  | .buildExe deps entry =>
      U32Small deps.length ∧ (∀ d ∈ deps, d.Valid) ∧ U32Small entry.length
  | .verifyExeSeal cand =>
      cand.Valid
  | .evalFast deps mod declName =>
      U32Small deps.length ∧ (∀ d ∈ deps, d.Valid) ∧ mod.Valid ∧ U32Small declName.length

/-- **完整 4 指令线协议往返定理**（覆盖 `checkModule`、`buildExe`、`verifyExeSeal`、`evalFast` 全部 4 条）。 -/
theorem decodeKernelOp_encodeKernelOp (q : KernelOp) (h : q.Valid) :
    decodeKernelOp (encodeKernelOp q) = some q := by
  cases q with
  | checkModule deps mod =>
      rcases h with ⟨hLen, hDeps, hMod⟩
      change (if (0 : UInt8) == 0 then
        match unpackList decodeModRef (packList encodeModRef deps ++ packChunk (encodeModRef mod)) with
        | some (d, r1) =>
          match unpackLastChunk r1 >>= decodeModRef with
          | some m => some (KernelOp.checkModule d m)
          | none => none
        | none => none else _) = _
      rw [unpackList_packList encodeModRef decodeModRef deps hLen
            (fun d hd => ModRef.valid_encoded_len (hDeps d hd))
            (fun d hd => decodeModRef_encodeModRef d (hDeps d hd))]
      dsimp only
      rw [unpackLastChunk_packChunk (encodeModRef mod) (ModRef.valid_encoded_len hMod)]
      change (match decodeModRef (encodeModRef mod) with
        | some m => some (KernelOp.checkModule deps m)
        | none => none) = _
      rw [decodeModRef_encodeModRef mod hMod]
  | buildExe deps entry =>
      rcases h with ⟨hLen, hDeps, hEntry⟩
      change (if (1 : UInt8) == 0 then _ else if (1 : UInt8) == 1 then
        match unpackList decodeModRef (packList encodeModRef deps ++ packChunk entry) with
        | some (d, r1) => KernelOp.buildExe d <$> unpackLastChunk r1
        | none => none else _) = _
      rw [unpackList_packList encodeModRef decodeModRef deps hLen
            (fun d hd => ModRef.valid_encoded_len (hDeps d hd))
            (fun d hd => decodeModRef_encodeModRef d (hDeps d hd))]
      dsimp only
      rw [unpackLastChunk_packChunk entry hEntry]
      rfl
  | verifyExeSeal cand =>
      change (if (2 : UInt8) == 0 then _ else if (2 : UInt8) == 1 then _
              else if (2 : UInt8) == 2 then KernelOp.verifyExeSeal <$> decodeExeSeal (encodeExeSeal cand)
              else _) = _
      rw [decodeExeSeal_encodeExeSeal cand h]
      rfl
  | evalFast deps mod declName =>
      rcases h with ⟨hLen, hDeps, hMod, hDecl⟩
      change (if (3 : UInt8) == 0 then _ else if (3 : UInt8) == 1 then _
              else if (3 : UInt8) == 2 then _ else if (3 : UInt8) == 3 then
        match unpackList decodeModRef
            (packList encodeModRef deps ++ (packChunk (encodeModRef mod) ++ packChunk declName)) with
        | some (d, r1) =>
          match unpackChunk r1 with
          | some (mRaw, r2) =>
            match decodeModRef mRaw, unpackLastChunk r2 with
            | some m, some decl => some (KernelOp.evalFast d m decl)
            | _, _ => none
          | none => none
        | none => none else _) = _
      rw [unpackList_packList encodeModRef decodeModRef deps hLen
            (fun d hd => ModRef.valid_encoded_len (hDeps d hd))
            (fun d hd => decodeModRef_encodeModRef d (hDeps d hd))]
      dsimp only
      rw [unpackChunk_packChunk (encodeModRef mod) (ModRef.valid_encoded_len hMod)]
      dsimp only
      rw [decodeModRef_encodeModRef mod hMod, unpackLastChunk_packChunk declName hDecl]
      rfl

/-- 编码 `KernelReply k`。 -/
def encodeKernelReply : (k : KernelRetKind) → KernelReply k → Bytes
  | _,          .error err => 0 :: packChunk err
  | .modSeal,   .ok v      => 1 :: encodeModSeal v
  | .exeSeal,   .ok v      => 1 :: encodeExeSeal v
  | .sealValid, .ok b      => 1 :: packBool b
  | .fastEval,  .ok v      => 1 :: encodeFastEvalResult v

/-- 解码 `KernelReply k`。 -/
def decodeKernelReply (k : KernelRetKind) : Bytes → Option (KernelReply k)
  | [] => none
  | tag :: rest =>
    if tag == 0 then
      Except.error <$> unpackLastChunk rest
    else if tag == 1 then
      match k with
      | .modSeal   => Except.ok <$> decodeModSeal rest
      | .exeSeal   => Except.ok <$> decodeExeSeal rest
      | .sealValid =>
        match unpackBool rest with
        | some (b, tail) => if tail.isEmpty then some (.ok b) else none
        | none => none
      | .fastEval  => Except.ok <$> decodeFastEvalResult rest
    else none

/-- 统一 4 类应答 + 错误分支的合法性谓词。 -/
def KernelReply.Valid : (k : KernelRetKind) → KernelReply k → Prop
  | _,          .error err => U32Small err.length
  | .modSeal,   .ok v      => v.Valid
  | .exeSeal,   .ok v      => v.Valid
  | .sealValid, .ok _      => True
  | .fastEval,  .ok v      => v.Valid

/-- **完整 4 类应答 + 错误分支往返定理**。 -/
theorem decodeKernelReply_encodeKernelReply (k : KernelRetKind) (r : KernelReply k)
    (h : KernelReply.Valid k r) :
    decodeKernelReply k (encodeKernelReply k r) = some r := by
  cases r with
  | error err =>
      change (if (0 : UInt8) == 0 then Except.error <$> unpackLastChunk (packChunk err) else _) = _
      rw [unpackLastChunk_packChunk err h]
      rfl
  | ok v =>
      cases k with
      | modSeal =>
          change (if (1 : UInt8) == 0 then _ else if (1 : UInt8) == 1 then
            Except.ok <$> decodeModSeal (encodeModSeal v) else _) = _
          rw [decodeModSeal_encodeModSeal v h]
          rfl
      | exeSeal =>
          change (if (1 : UInt8) == 0 then _ else if (1 : UInt8) == 1 then
            Except.ok <$> decodeExeSeal (encodeExeSeal v) else _) = _
          rw [decodeExeSeal_encodeExeSeal v h]
          rfl
      | sealValid =>
          cases v <;> rfl
      | fastEval =>
          change (if (1 : UInt8) == 0 then _ else if (1 : UInt8) == 1 then
            Except.ok <$> decodeFastEvalResult (encodeFastEvalResult v) else _) = _
          rw [decodeFastEvalResult_encodeFastEvalResult v h]
          rfl

/-! ## 3. 字节线世界 `WireSig`、`wireCoalg` 与非空洞跨签名保色函子 `wireEncodeFunctor` -/

/-- 合法 4 指令集合与对应的受限协议签名 `ValidKernelSig`。 -/
abbrev ValidKernelOp : Type := { q : KernelOp // q.Valid }

def ValidKernelSig : Sig where
  Op  := ValidKernelOp
  Ret := fun q => KernelReply q.1.retKind

/-- 字节线层容器签名：`Bytes → Bytes`（直接复用 `ServiceBase.lift` / `Coalg`）。 -/
def WireSig : Sig where
  Op  := Bytes
  Ret := fun _ => Bytes

/-- 将任意抽象编译器余代数限制到合法长度请求域 `ValidKernelSig`。 -/
def validCoalg {S : Type} (c : ServerCoalg KernelSig S) : ServerCoalg ValidKernelSig S where
  step s q := c.step s q.1

/-- 字节线层格式错误应答载荷（默认用于无法解码的原始请求帧）。 -/
def wireMalformedReqErr : Bytes :=
  encodeKernelReply .modSeal (.error ("KERNEL_IPC_MALFORMED_REQUEST".toUTF8.data.toList))

/-- **字节线层分发余代数 `wireCoalg c`**（`ServerDaemon.dispatchRawKernelReq` 的精确数学模型）。 -/
def wireCoalg {S : Type} (c : ServerCoalg KernelSig S) : ServerCoalg WireSig S where
  step s rawReq :=
    match decodeKernelOp rawReq with
    | some q =>
        let (rep, s') := c.step s q
        (encodeKernelReply q.retKind rep, s')
    | none =>
        (wireMalformedReqErr, s)

/-- 字节线层有色复范畴自动继承 `T0` 不可关停 `NoCtrl` 门禁。 -/
theorem wireCoalgCat_arrow_noCtrl {S : Type} (c : ServerCoalg KernelSig S)
    (a : (coalgCat (wireCoalg c)).ArrowIdx) :
    NoCtrl ((coalgCat (wireCoalg c)).arrowEdge a).1 ∧
    NoCtrl ((coalgCat (wireCoalg c)).arrowEdge a).2 :=
  coalgCat_arrow_noCtrl (wireCoalg c) a

/-- 跨签名保色编码映射：`ServiceLiftedTree ValidKernelSig S → ServiceLiftedTree WireSig S`：
    - `.ctrl` 与 `.srv` 状态纤维原样保色透传；
    - `.req` 纤维按 `encodeKernelOp` 编码为字节；
    - `.resp` 纤维按 `(encodeKernelOp, encodeKernelReply)` 编码为字节。 -/
def wireEncodeColorMap (S : Type) :
    ColorMap.{0, 0} (ServiceLiftedTree ValidKernelSig S) (ServiceLiftedTree WireSig S) :=
  .color _root_.id fun
    | .ctrl => .point ServicePort.ctrl ServicePort.ctrl
    | .srv  => ColorMap.id (ColorTree.mono S _root_.id)
    | .req  => .color (fun q : ValidKernelOp => encodeKernelOp q.1)
                 (fun q => .point q (encodeKernelOp q.1))
    | .resp => .color (fun r : Sigma ValidKernelSig.Ret =>
                 (⟨encodeKernelOp r.1.1, encodeKernelReply r.1.1.retKind r.2⟩ : Sigma WireSig.Ret))
                 (fun r => .point r (⟨encodeKernelOp r.1.1, encodeKernelReply r.1.1.retKind r.2⟩ : Sigma WireSig.Ret))

private theorem wireStepIn_map {S : Type} (s : S) (q : ValidKernelOp) :
    Boundary.map (mapFiberObj (wireEncodeColorMap S).sub (Boundary.pair .srv .req))
      (stepInBoundary ValidKernelSig s q) =
    stepInBoundary WireSig s (encodeKernelOp q.1) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  cases i with | up b => cases b <;> rfl

private theorem wireStepOut_map {S : Type} (q : ValidKernelOp) (r : KernelReply q.1.retKind) (s' : S) :
    Boundary.map (mapFiberObj (wireEncodeColorMap S).sub (Boundary.pair .resp .srv))
      (stepOutBoundary ValidKernelSig ⟨q, r⟩ s') =
    stepOutBoundary WireSig ⟨encodeKernelOp q.1, encodeKernelReply q.1.retKind r⟩ s' := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  cases i with | up b => cases b <;> rfl

/-- **跨签名线协议保色函子 `wireEncodeFunctor`**：
    将抽象编译器服务 `coalgCat (validCoalg c)` 严格保色、保转移地嵌入字节线层 `coalgCat (wireCoalg c)`。 -/
def wireEncodeFunctor {S : Type} (c : ServerCoalg KernelSig S) :
    ColorFunctor (wireEncodeColorMap S) (coalgCat (validCoalg c)) (coalgCat (wireCoalg c)) :=
  .color
    (fun
      | .ctrl => .point ServicePort.ctrl ServicePort.ctrl
      | .srv  => ColorFunctor.id (ColoredPolycategory.ofType S PEmpty PEmpty.elim)
      | .req  => .color (fun q => .point q (encodeKernelOp q.1)) PEmpty.elim (fun a => PEmpty.elim a)
      | .resp => .color (fun r => .point r (⟨encodeKernelOp r.1.1, encodeKernelReply r.1.1.retKind r.2⟩ : Sigma WireSig.Ret))
                   PEmpty.elim (fun a => PEmpty.elim a))
    _root_.id
    (fun
      | ⟨.step, PUnit.unit⟩ =>
          .lifted (wireEncodeColorMap S).sub (wireEncodeColorMap S).sub ServiceOp.step.edge
            (.mk (fun ⟨s, q⟩ => (s, encodeKernelOp q.1)) (fun ⟨s, q⟩ => by
              have hDec := decodeKernelOp_encodeKernelOp q.1 q.2
              have hWireStep :
                  (wireCoalg c).step s (encodeKernelOp q.1) =
                  (encodeKernelReply q.1.retKind (c.step s q.1).1, (c.step s q.1).2) := by
                dsimp only [wireCoalg]
                rw [hDec]
                rfl
              have hOut :
                  Boundary.map (mapFiberObj (wireEncodeColorMap S).sub (Boundary.pair .resp .srv))
                    (stepOutBoundary ValidKernelSig ⟨q, (c.step s q.1).1⟩ (c.step s q.1).2) =
                  stepOutBoundary WireSig
                    ⟨encodeKernelOp q.1, ((wireCoalg c).step s (encodeKernelOp q.1)).1⟩
                    ((wireCoalg c).step s (encodeKernelOp q.1)).2 :=
                (wireStepOut_map q (c.step s q.1).1 (c.step s q.1).2).trans (by rw [hWireStep])
              exact .baseOfEq _ _ (Prod.ext (wireStepIn_map s q) hOut)))
      | ⟨.forkSrv, PUnit.unit⟩ =>
          .lifted (wireEncodeColorMap S).sub (wireEncodeColorMap S).sub ServiceOp.forkSrv.edge
            (.mk _root_.id (fun s =>
              .baseOfEq _ _ (Prod.ext
                (Sigma.ext rfl (heq_of_eq (funext fun _ => rfl)))
                (Sigma.ext rfl (heq_of_eq (funext fun i => by cases i with | up b => cases b <;> rfl))))))
      | ⟨.dropSrv, PUnit.unit⟩ =>
          .lifted (wireEncodeColorMap S).sub (wireEncodeColorMap S).sub ServiceOp.dropSrv.edge
            (.mk _root_.id (fun s =>
              .baseOfEq _ _ (Prod.ext
                (Sigma.ext rfl (heq_of_eq (funext fun _ => rfl)))
                (Sigma.ext rfl (heq_of_eq (funext fun e => PEmpty.elim e)))))))

private theorem wire_step_edge_unique {op : ServiceOp}
    (h : Hyperedge.map _root_.id _root_.id ServiceOp.step.edge = op.edge) :
    op = .step := by
  cases op with
  | step => rfl
  | forkSrv =>
      have hTy : ULift.{0} Bool = PUnit.{1} := congrArg (fun e => e.1.1) h
      have hSub : Subsingleton (ULift.{0} Bool) := hTy ▸ inferInstanceAs (Subsingleton PUnit.{1})
      exact absurd (congrArg ULift.down (hSub.elim ⟨false⟩ ⟨true⟩)) (by decide)
  | dropSrv =>
      have hTy : ULift.{0} Bool = PUnit.{1} := congrArg (fun e => e.1.1) h
      have hSub : Subsingleton (ULift.{0} Bool) := hTy ▸ inferInstanceAs (Subsingleton PUnit.{1})
      exact absurd (congrArg ULift.down (hSub.elim ⟨false⟩ ⟨true⟩)) (by decide)

private theorem extractWireColorArrMap {c₁ c₂ : ColorTree.{0, 0}} {cm : ColorMap c₁ c₂}
    {E₁ : ColoredPolycategory c₁} {E₂ : ColoredPolycategory c₂}
    (F : ColorFunctor cm E₁ E₂)
    {O₁ O₂ : Type} {sub₁ : O₁ → ColorTree.{0, 0}} {sub₂ : O₂ → ColorTree.{0, 0}}
    {mapO : O₁ → O₂} {subMap : (o : O₁) → ColorMap (sub₁ o) (sub₂ (mapO o))}
    {fib₁ : (o : O₁) → ColoredPolycategory (sub₁ o)} {fib₂ : (o : O₂) → ColoredPolycategory (sub₂ o)}
    {A₁ A₂ : Type} {arr₁ : A₁ → PolyArrow sub₁ sub₁} {arr₂ : A₂ → PolyArrow sub₂ sub₂}
    (hc₁ : c₁ = .color O₁ sub₁) (hc₂ : c₂ = .color O₂ sub₂)
    (hcm : HEq cm (ColorMap.color mapO subMap))
    (hE₁ : HEq E₁ (ColoredPolycategory.color fib₁ A₁ arr₁))
    (hE₂ : HEq E₂ (ColoredPolycategory.color fib₂ A₂ arr₂)) :
    ∃ mapA : A₁ → A₂, ∀ a : A₁, Nonempty (PolyArrowMap subMap subMap (arr₁ a) (arr₂ (mapA a))) := by
  cases F with
  | point _ _ => exact Bool.noConfusion (congrArg ColorTree.isColor hc₁)
  | color _ mapA arrM =>
      let ⟨hO₁, hSub₁⟩ := ColorTree.color_inj hc₁
      let ⟨hO₂, hSub₂⟩ := ColorTree.color_inj hc₂
      cases hO₁; cases eq_of_heq hSub₁
      cases hO₂; cases eq_of_heq hSub₂
      cases eq_of_heq hcm; cases eq_of_heq hE₁; cases eq_of_heq hE₂
      exact ⟨mapA, fun a => ⟨arrM a⟩⟩

private theorem extractWireLiftedProfMap
    {S₁ S₂ T₁ T₂ : Type}
    {inC₁ : S₁ → ColorTree.{0, 0}} {inC₂ : S₂ → ColorTree.{0, 0}}
    {outC₁ : T₁ → ColorTree.{0, 0}} {outC₂ : T₂ → ColorTree.{0, 0}}
    {f : S₁ → S₂} {g : T₁ → T₂}
    {cmIn : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f x))}
    {cmOut : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g y))}
    {a₁ : PolyArrow inC₁ outC₁} {a₂ : PolyArrow inC₂ outC₂}
    (am : PolyArrowMap cmIn cmOut a₁ a₂)
    {edge : Hyperedge.{0, 0, 0} S₁ T₁}
    {p₁ : PolyProfunctor (fiberColor inC₁ edge.1) (fiberColor outC₁ edge.2)}
    {p₂ : PolyProfunctor (fiberColor inC₂ (Boundary.map f edge.1)) (fiberColor outC₂ (Boundary.map g edge.2))}
    (h₁ : a₁ = .lifted edge p₁)
    (h₂ : a₂ = .lifted (Hyperedge.map f g edge) p₂) :
    Nonempty (PolyProfunctorMap (fiberColorMap cmIn edge.1) (fiberColorMap cmOut edge.2) p₁ p₂) := by
  cases am with
  | base _ _ _ => exact Bool.noConfusion (congrArg PolyArrow.isLifted h₁)
  | lifted _ _ _ pm =>
      let ⟨hE₁, hP₁⟩ := PolyArrow.lifted_inj h₁
      let ⟨hE₂, hP₂⟩ := PolyArrow.lifted_inj h₂
      cases hE₁; cases eq_of_heq hP₁; cases eq_of_heq hP₂
      exact ⟨pm⟩

/-- **反向提取（证明 `wireEncodeFunctor` 绝非空壳）**：
    给定任意字节线服务 `w : ServerCoalg WireSig S`，只要存在从 `coalgCat (validCoalg c)` 指向
    `coalgCat w` 的保色函子 `ColorFunctor (wireEncodeColorMap S)`，就必然强制 `w` 在全部合法 4 指令的
    编码字节上严格执行 `c` 并返回精确编码的应答。 -/
theorem wireDispatch_of_colorFunctor {S : Type}
    {c : ServerCoalg KernelSig S} {w : ServerCoalg WireSig S}
    (F : ColorFunctor (wireEncodeColorMap S) (coalgCat (validCoalg c)) (coalgCat w)) :
    ∀ (s : S) (q : KernelOp), q.Valid →
      w.step s (encodeKernelOp q) = (encodeKernelReply q.retKind (c.step s q).1, (c.step s q).2) := by
  rcases extractWireColorArrMap F rfl rfl HEq.rfl HEq.rfl HEq.rfl with ⟨mapA, hArrM⟩
  rcases hArrM ⟨.step, PUnit.unit⟩ with ⟨hStepA⟩
  have hOp : (mapA ⟨.step, PUnit.unit⟩).1 = .step :=
    wire_step_edge_unique (PolyArrowMap.edge_eq hStepA)
  rcases hMapEq : mapA ⟨.step, PUnit.unit⟩ with ⟨op, u⟩
  rw [hMapEq] at hOp hStepA
  dsimp only at hOp
  subst hOp
  cases u
  rcases extractWireLiftedProfMap hStepA rfl rfl with ⟨pm⟩
  cases pm with
  | mk mapK hetM =>
      intro s q hValid
      let qv : ValidKernelOp := ⟨q, hValid⟩
      rcases hK : mapK (s, qv) with ⟨s₂, raw₂⟩
      have hEdge := PolyArrowMap.edge_eq (hetM (s, qv))
      rw [hK] at hEdge
      have hIn := congrArg Prod.fst hEdge
      have hOut := congrArg Prod.snd hEdge
      dsimp only [stepInBoundary, stepOutBoundary, Hyperedge.map, Boundary.map,
        mapFiberObj, wireEncodeColorMap, ColorMap.sub, ColorMap.mapObj, ColorMap.id] at hIn hOut
      injection hIn with _ hfIn
      injection hOut with _ hfOut
      have hs₂ : s = s₂ := eq_of_heq (Sigma.mk.inj (congrFun hfIn ⟨false⟩)).2
      have hRaw₂ : encodeKernelOp q = raw₂ := eq_of_heq (Sigma.mk.inj (congrFun hfIn ⟨true⟩)).2
      subst hs₂
      subst hRaw₂
      have hRespPair :
          (⟨encodeKernelOp q, encodeKernelReply q.retKind (c.step s q).1⟩ : Sigma WireSig.Ret) =
          ⟨encodeKernelOp q, (w.step s (encodeKernelOp q)).1⟩ :=
        eq_of_heq (Sigma.mk.inj (congrFun hfOut ⟨false⟩)).2
      have hRep : encodeKernelReply q.retKind (c.step s q).1 = (w.step s (encodeKernelOp q)).1 :=
        eq_of_heq (Sigma.mk.inj hRespPair).2
      have hNext : (c.step s q).2 = (w.step s (encodeKernelOp q)).2 :=
        eq_of_heq (Sigma.mk.inj (congrFun hfOut ⟨true⟩)).2
      exact Prod.ext hRep.symm hNext.symm

/-! ## 4. 虚装备交换图与端到端切消（全 4 指令 / 全 4 应答 + 三步 `ProChain`） -/

/-- 单层离散颜色树上的编解码环回通用交换引理：若 `loop = id`，则 `FunctorSquareCommutes` 严格成立。 -/
private def codecLoopSquare {A : Type} (loop : A → A) (hLoop : ∀ a, loop a = a) :
    let tree : ColorTree.{0, 0} := ColorTree.mono A _root_.id
    let cat  : ColoredPolycategory.{0, 0} tree := ColoredPolycategory.ofType A PEmpty PEmpty.elim
    let fnMap : ColorMap.{0, 0} tree tree := .color loop (fun a => .point a (loop a))
    let fnF : ColorFunctor fnMap cat cat := .color (fun a => .point a (loop a)) PEmpty.elim (fun e => PEmpty.elim e)
    FunctorSquareCommutes fnF (ColorFunctor.id cat) (ColorFunctor.id cat) (ColorFunctor.id cat) where
  toFun := .mk
    (fun ⟨a, _, _⟩ => ⟨a, a, ⟨⟨⟨rfl, rfl⟩⟩⟩⟩)
    (fun ⟨a, _, ⟨⟨⟨_, hMid⟩⟩⟩⟩ => by
      dsimp only [ColorMap.isPoint, ColorMap.id, ColorMap.mapObj, PolyArrow.edge,
        Hyperedge.unary, Boundary.unit] at hMid
      injection hMid with _ hf
      cases congrFun hf PUnit.unit
      exact .baseOfEq _ _ (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (funext fun _ => hLoop a)))))
  invFun := .mk
    (fun ⟨a, _, _⟩ => ⟨a, loop a, ⟨⟨⟨rfl, rfl⟩⟩⟩⟩)
    (fun ⟨a, _, ⟨⟨⟨_, hMid⟩⟩⟩⟩ => by
      dsimp only [ColorMap.isPoint, ColorMap.id, ColorMap.mapObj, PolyArrow.edge,
        Hyperedge.unary, Boundary.unit] at hMid
      injection hMid with _ hf
      cases congrFun hf PUnit.unit
      exact .baseOfEq _ _ (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (funext fun _ => (hLoop a).symm)))))

/-- 全 4 指令 `ValidKernelOp` 环回映射（`encodeKernelOp → decodeKernelOp`）。 -/
noncomputable def opWireLoopback (q : ValidKernelOp) : ValidKernelOp := by
  classical
  exact match decodeKernelOp (encodeKernelOp q.1) with
    | some q' => if h : q'.Valid then ⟨q', h⟩ else q
    | none    => q

theorem opWireLoopback_eq_id (q : ValidKernelOp) : opWireLoopback q = q := by
  classical
  dsimp only [opWireLoopback]
  rw [decodeKernelOp_encodeKernelOp q.1 q.2]
  simp [q.2]

/-- **图 1 虚装备交换图（全 4 指令编解码环回与恒等严格交换）**（取代旧版孤立 `sealCat` 玩具）。 -/
noncomputable def opCodecSquare :
    let tree : ColorTree.{0, 0} := ColorTree.mono ValidKernelOp _root_.id
    let cat  : ColoredPolycategory.{0, 0} tree := ColoredPolycategory.ofType ValidKernelOp PEmpty PEmpty.elim
    let fnMap : ColorMap.{0, 0} tree tree := .color opWireLoopback (fun q => .point q (opWireLoopback q))
    let fnF : ColorFunctor fnMap cat cat := .color (fun q => .point q (opWireLoopback q)) PEmpty.elim (fun e => PEmpty.elim e)
    FunctorSquareCommutes fnF (ColorFunctor.id cat) (ColorFunctor.id cat) (ColorFunctor.id cat) :=
  codecLoopSquare opWireLoopback opWireLoopback_eq_id

/-- 合法应答集合与全 4 类应答环回映射（`encodeKernelReply → decodeKernelReply`）。 -/
abbrev ValidKernelReply (k : KernelRetKind) : Type := { r : KernelReply k // KernelReply.Valid k r }

noncomputable def replyWireLoopback (k : KernelRetKind) (r : ValidKernelReply k) : ValidKernelReply k := by
  classical
  exact match decodeKernelReply k (encodeKernelReply k r.1) with
    | some r' => if h : KernelReply.Valid k r' then ⟨r', h⟩ else r
    | none    => r

theorem replyWireLoopback_eq_id (k : KernelRetKind) (r : ValidKernelReply k) :
    replyWireLoopback k r = r := by
  classical
  dsimp only [replyWireLoopback]
  rw [decodeKernelReply_encodeKernelReply k r.1 r.2]
  simp [r.2]

/-- **图 1 虚装备交换图（全 4 类应答 + 错误分支编解码环回与恒等严格交换）**。 -/
noncomputable def replyCodecSquare (k : KernelRetKind) :
    let tree : ColorTree.{0, 0} := ColorTree.mono (ValidKernelReply k) _root_.id
    let cat  : ColoredPolycategory.{0, 0} tree := ColoredPolycategory.ofType (ValidKernelReply k) PEmpty PEmpty.elim
    let fnMap : ColorMap.{0, 0} tree tree := .color (replyWireLoopback k) (fun r => .point r (replyWireLoopback k r))
    let fnF : ColorFunctor fnMap cat cat := .color (fun r => .point r (replyWireLoopback k r)) PEmpty.elim (fun e => PEmpty.elim e)
    FunctorSquareCommutes fnF (ColorFunctor.id cat) (ColorFunctor.id cat) (ColorFunctor.id cat) :=
  codecLoopSquare (replyWireLoopback k) (replyWireLoopback_eq_id k)

/-! ### 4.1 端到端线协议切消：`ProChain` `[encode, wireStep, decode]` 精化抽象单步转移 -/

/-- 抽象请求状态对、抽象应答状态对、字节请求状态对与字节应答状态对的颜色树。 -/
abbrev AbsInTree   (S : Type) : ColorTree.{0, 0} := ColorTree.mono (S × ValidKernelOp) _root_.id
abbrev WireInTree  (S : Type) : ColorTree.{0, 0} := ColorTree.mono (S × Bytes) _root_.id
abbrev WireOutTree (S : Type) : ColorTree.{0, 0} := ColorTree.mono (KernelRetKind × Bytes × S) _root_.id
abbrev AbsOutTree  (S : Type) : ColorTree.{0, 0} := ColorTree.mono (Sigma ValidKernelSig.Ret × S) _root_.id

/-- 步骤 1（编码虚箭头）：`(s, q) ↦ (s, encodeKernelOp q)`。 -/
def encodeStepPro (S : Type) : Proarrow.{0, 0} (AbsInTree S) (WireInTree S) :=
  .mk (S × ValidKernelOp) fun ⟨s, q⟩ => .base (Hyperedge.unary (s, q) (s, encodeKernelOp q.1))

/-- 步骤 2（字节层分发虚箭头）：`(s, raw) ↦ (retKind, rawReply, s')`（沿用 `wireCoalg c`）。 -/
def wireStepPro {S : Type} (c : ServerCoalg KernelSig S) :
    Proarrow.{0, 0} (WireInTree S) (WireOutTree S) :=
  .mk (S × KernelOp) fun ⟨s, q⟩ =>
    let raw := encodeKernelOp q
    let (repBytes, s') := (wireCoalg c).step s raw
    .base (Hyperedge.unary (s, raw) (q.retKind, repBytes, s'))

/-- 步骤 3（解码虚箭头）：对合法字节应答 `(k, rawReply, s')` 经 `decodeKernelReply k` 还原抽象应答。 -/
def decodeStepPro (S : Type) : Proarrow.{0, 0} (WireOutTree S) (AbsOutTree S) :=
  .mk ((q : ValidKernelOp) × (r : KernelReply q.1.retKind) × S × PLift (KernelReply.Valid q.1.retKind r))
    fun ⟨q, r, s', _⟩ =>
      .base (Hyperedge.unary (q.1.retKind, encodeKernelReply q.1.retKind r, s') (⟨q, r⟩, s'))

/-- 抽象单步服务转移虚箭头：`(s, q) ↦ (⟨q, (c.step s q).1⟩, (c.step s q).2)`。 -/
def abstractStepPro {S : Type} (c : ServerCoalg KernelSig S) :
    Proarrow.{0, 0} (AbsInTree S) (AbsOutTree S) :=
  .mk (S × ValidKernelOp) fun ⟨s, q⟩ =>
    let (r, s') := c.step s q.1
    .base (Hyperedge.unary (s, q) (⟨q, r⟩, s'))

/-- **三步线协议传输链 `wireTransportChain`**：`encode → wireStep → decode`（零中间脚手架，纯 `Equipment.ProChain`）。 -/
def wireTransportChain {S : Type} (c : ServerCoalg KernelSig S) :
    ProChain.{0, 0} (AbsInTree S) (AbsOutTree S) :=
  .cons (encodeStepPro S)
    (.cons (wireStepPro c)
      (.single (decodeStepPro S)))

/-- **端到端线协议切消定理（`Equipment.evalChain` + `VirtualCell`）**：
    当抽象服务的每个应答满足长度合法界时，抽象单步转移 `abstractStepPro c` 严格落入
    三步传输链 `evalChain (wireTransportChain c)` 的切消结果中（去森林化消去全部中间 `Bytes` 帧）。 -/
def abstractRefinesWireChain {S : Type} (c : ServerCoalg KernelSig S)
    (hReplyValid : ∀ (s : S) (q : KernelOp), q.Valid → KernelReply.Valid q.retKind (c.step s q).1) :
    VirtualCell (ColorMap.id (AbsInTree S)) (ColorMap.id (AbsOutTree S))
      (.single (abstractStepPro c)) (evalChain (wireTransportChain c)) :=
  .mk
    (fun ⟨s, q⟩ =>
      have hDec := decodeKernelOp_encodeKernelOp q.1 q.2
      have hStep :
          (wireCoalg c).step s (encodeKernelOp q.1) =
          (encodeKernelReply q.1.retKind (c.step s q.1).1, (c.step s q.1).2) := by
        dsimp only [wireCoalg]
        rw [hDec]
        rfl
      have hMid₂ :
          (PolyArrow.base (inC := (WireInTree S).subColor) (outC := (WireOutTree S).subColor)
            (Hyperedge.unary (s, encodeKernelOp q.1)
              (q.1.retKind, ((wireCoalg c).step s (encodeKernelOp q.1)).1,
               ((wireCoalg c).step s (encodeKernelOp q.1)).2))).edge.2 =
          (PolyArrow.base (inC := (WireOutTree S).subColor) (outC := (AbsOutTree S).subColor)
            (Hyperedge.unary
              (q.1.retKind, encodeKernelReply q.1.retKind (c.step s q.1).1, (c.step s q.1).2)
              (⟨q, (c.step s q.1).1⟩, (c.step s q.1).2))).edge.1 := by
        dsimp only [PolyArrow.edge, Hyperedge.unary]
        rw [hStep]
      ⟨(s, q),
        ⟨(s, q.1),
          ⟨q, (c.step s q.1).1, (c.step s q.1).2, ⟨hReplyValid s q.1 q.2⟩⟩,
          ⟨⟨⟨rfl, hMid₂⟩⟩⟩⟩,
        ⟨⟨⟨rfl, rfl⟩⟩⟩⟩)
    (fun ⟨_, _⟩ => .baseOfEq _ _ rfl)

end LojitaCtx.Oracle
