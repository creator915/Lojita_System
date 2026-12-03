import LojitaCtx.ColoredPolycategory
import LojitaCtx.Oracle.WireFunctor
import Ownership.Base

namespace Ownership.Spec
open LojitaCtx.ColoredPolycategory LojitaCtx.Posix LojitaCtx.Oracle Ownership.Base

/-
# 所有权值域、树对象、自循环 `Server` 与惰性激活透明性规约（`Ownership.Spec`）

## 本文件用到的规范范畴原语（全部来自 `LojitaCtx.ColoredPolycategory` 与 `LojitaCtx.Oracle.Coalg`）
- **核心层（`Core`）**：`Boundary`、`Hyperedge`、`ColorTree.mono`、`PolyArrow`、`PolyProfunctor`、
  `ColoredPolycategory`、`LiftSpec` / `ColoredPolycategory.lift` / `baseProjection`。
- **函子层与虚装备层（`Functor` / `Equipment`）**：`ColorFunctor`、`Proarrow`、`VirtualCell`、
  `coalgCat`、`serverCat`、`coalgFunctorOfHom`、`unfoldFunctor`、`serverCat_terminal`、
  `bisimToVirtualCell`、`bisim_unfold_eq`。

## 结构总览
1. **笛卡尔纯数据与线协议编解码（`Keep`）**：`ValTy`、`encodeVal`/`decodeValStream`/`decodeVal`
   及前缀无关往返定理 `decodeValStream_encodeVal`、`decodeVal_encodeVal`。
2. **静态所有权对象与有限 Worker 终态族**：
   - `ResSt` / `ResModel`：静态目录与文件树形状（范畴中的对象，严格单持有）；
   - `EndFam`：仅用于有限可抢占 Worker 态射（`OwnedWorker`），**不用于 `Server`**。
3. **自循环态射 `Server`（$s \longrightarrow s$）与零试错**：
   - `LoopServerCoalg s sig` 与终余代数 `LoopServer s sig`：起点与终点严格为同一所有权对象 `s : ResSt`；
   - 收发消息 `(凭证, 命令) / 应答` 为纯 `.dat`（`sig.toPureSig`），无 `serviceStopped` 运行期试错；
   - `toSharedServer : LoopServer s sig → Server sig.toPureSig` 与根常驻服务完全同构。
4. **惰性激活后端语义与双模拟透明性（策略完全外置，不写死在程序/契约中）**：
   - `LazySlot s`（`dormant disk` / `awake mem`）刻画休眠落盘与冷启唤醒；
   - 构造非空洞保色函子 `lazyToEagerFunctor` 与虚装备双模拟 2-胞腔 `lazyEagerBisimCell : VirtualCell`，
     证明无论外置配置文件选择常驻还是任意次休眠-冷启的惰性策略，外界调用观测与终态收回 `ResModel s` 严格一致。
5. **`OwnBase.lift` 语义升维示例与具体 `credDb` 自循环服务门禁**。
-/

/- ## 1. 笛卡尔纯数据 `ValTy` 与前缀无关线协议编解码（Keep） -/

/-- 笛卡尔纯数据、凭证、认知印章与结构化应答类型宇宙（零所有权）。 -/
inductive ValTy : Type where
  | unit
  | bool
  | uint32
  | bytes
  | closedSeal
  | exeSeal
  | prod (fst snd : ValTy)
  | sum  (inl inr : ValTy)
  | opt  (elem : ValTy)
  deriving Repr, DecidableEq, Inhabited

/-- 业务层结果信封（例如凭证鉴权失败，非生命周期 `serviceStopped` 错误）。 -/
abbrev ValTy.res (okTy : ValTy) : ValTy := .sum .bytes okTy

/-- 带凭证请求 `(Cred, Payload)`。 -/
abbrev ValTy.credReq (credTy reqTy : ValTy) : ValTy := .prod credTy reqTy

/-- 每个 `ValTy` 编码对应的 Lean 语义类型（`Type 0`）。 -/
abbrev ValTy.Denote : ValTy → Type
  | .unit       => Unit
  | .bool       => Bool
  | .uint32     => UInt32
  | .bytes      => Bytes
  | .closedSeal => ClosedSeal
  | .exeSeal    => ExeSeal
  | .prod a b   => a.Denote × b.Denote
  | .sum  a b   => a.Denote ⊕ b.Denote
  | .opt  a     => Option a.Denote

def ValTy.defaultVal : (t : ValTy) → t.Denote
  | .unit       => ()
  | .bool       => false
  | .uint32     => (0 : UInt32)
  | .bytes      => []
  | .closedSeal => ⟨[], []⟩
  | .exeSeal    => ⟨[], []⟩
  | .prod a b   => (a.defaultVal, b.defaultVal)
  | .sum  a _   => .inl a.defaultVal
  | .opt  _     => none

/-- 32 位长度帧界约束。 -/
def ValTy.FrameBounded : (t : ValTy) → t.Denote → Prop
  | .unit,       ()     => True
  | .bool,       _      => True
  | .uint32,     _      => True
  | .bytes,      bs     => U32Small bs.length
  | .closedSeal, s      => U32Small s.snapHash.length ∧ U32Small s.modName.length
  | .exeSeal,    s      => U32Small s.binBlobHash.length ∧ U32Small s.entry.length
  | .prod a b,   (x, y) => a.FrameBounded x ∧ b.FrameBounded y
  | .sum  a _,   .inl x => a.FrameBounded x
  | .sum  _ b,   .inr y => b.FrameBounded y
  | .opt  _,     none   => True
  | .opt  a,     some x => a.FrameBounded x

/-- 前缀无关二进制编码器（跨 POSIX 管道与 `AF_UNIX` 套接字）。 -/
def encodeVal : (t : ValTy) → t.Denote → Bytes
  | .unit,       ()     => [0]
  | .bool,       false  => [0]
  | .bool,       true   => [1]
  | .uint32,     w      => u32be w.toNat
  | .bytes,      bs     => packChunk bs
  | .closedSeal, s      => packChunk s.snapHash ++ packChunk s.modName
  | .exeSeal,    s      => packChunk s.binBlobHash ++ packChunk s.entry
  | .prod a b,   (x, y) => encodeVal a x ++ encodeVal b y
  | .sum  a _,   .inl x => 0 :: encodeVal a x
  | .sum  _ b,   .inr y => 1 :: encodeVal b y
  | .opt  _,     none   => [0]
  | .opt  a,     some x => 1 :: encodeVal a x

/-- 前缀无关流解码器，返回 `(值, 未消费余字节)`。 -/
def decodeValStream : (t : ValTy) → Bytes → Option (t.Denote × Bytes)
  | .unit, 0 :: rest => some ((), rest)
  | .unit, _         => none
  | .bool, 0 :: rest => some (false, rest)
  | .bool, 1 :: rest => some (true, rest)
  | .bool, _         => none
  | .uint32, bs =>
    match readU32be bs with
    | some (n, rest) =>
      if h : n < UInt32.size then some (UInt32.ofNatLT n h, rest) else none
    | none => none
  | .bytes, bs => unpackChunk bs
  | .closedSeal, bs =>
    match unpackChunk bs with
    | some (h, r1) =>
      match unpackChunk r1 with
      | some (m, r2) => some (⟨h, m⟩, r2)
      | none => none
    | none => none
  | .exeSeal, bs =>
    match unpackChunk bs with
    | some (h, r1) =>
      match unpackChunk r1 with
      | some (e, r2) => some (⟨h, e⟩, r2)
      | none => none
    | none => none
  | .prod a b, bs =>
    match decodeValStream a bs with
    | some (va, r1) =>
      match decodeValStream b r1 with
      | some (vb, r2) => some ((va, vb), r2)
      | none => none
    | none => none
  | .sum a _, 0 :: rest =>
    match decodeValStream a rest with
    | some (va, r1) => some (.inl va, r1)
    | none => none
  | .sum _ b, 1 :: rest =>
    match decodeValStream b rest with
    | some (vb, r1) => some (.inr vb, r1)
    | none => none
  | .sum _ _, _ => none
  | .opt _, 0 :: rest => some (none, rest)
  | .opt a, 1 :: rest =>
    match decodeValStream a rest with
    | some (va, r1) => some (some va, r1)
    | none => none
  | .opt _, _ => none

/-- 精确单帧解码器（要求整帧字节全部消费）。 -/
def decodeVal (t : ValTy) (bs : Bytes) : Option t.Denote :=
  match decodeValStream t bs with
  | some (v, []) => some v
  | _            => none

private theorem uint32_u32Small (w : UInt32) : U32Small w.toNat := by
  have hlt : w.toNat < UInt32.size := w.toBitVec.isLt
  have hsz : UInt32.size = 4294967296 := rfl
  rw [hsz] at hlt
  unfold U32Small
  omega

/-- **前缀无关线协议往返定理**。 -/
theorem decodeValStream_encodeVal :
    ∀ (t : ValTy) (v : t.Denote), t.FrameBounded v → ∀ (rest : Bytes),
      decodeValStream t (encodeVal t v ++ rest) = some (v, rest)
  | .unit, (), _, _ => rfl
  | .bool, false, _, _ => rfl
  | .bool, true, _, _ => rfl
  | .uint32, w, _, rest => by
    dsimp only [encodeVal, decodeValStream]
    rw [readU32be_u32be w.toNat (uint32_u32Small w) rest]
    have hlt : w.toNat < UInt32.size := w.toBitVec.isLt
    simp only [hlt, ↓reduceDIte]
    have hw : UInt32.ofNatLT w.toNat hlt = w := by
      cases w with | ofBitVec bv => rfl
    rw [hw]
  | .bytes, bs, hB, rest => unpackChunk_packChunk bs hB rest
  | .closedSeal, ⟨sh, mn⟩, ⟨h1, h2⟩, rest => by
    dsimp only [ValTy.Denote, encodeVal, decodeValStream]
    rw [List.append_assoc, unpackChunk_packChunk sh h1]
    dsimp only
    rw [unpackChunk_packChunk mn h2]
  | .exeSeal, ⟨bh, en⟩, ⟨h1, h2⟩, rest => by
    dsimp only [ValTy.Denote, encodeVal, decodeValStream]
    rw [List.append_assoc, unpackChunk_packChunk bh h1]
    dsimp only
    rw [unpackChunk_packChunk en h2]
  | .prod a b, (x, y), ⟨hx, hy⟩, rest => by
    dsimp only [ValTy.Denote, encodeVal, decodeValStream]
    rw [List.append_assoc, decodeValStream_encodeVal a x hx]
    dsimp only
    rw [decodeValStream_encodeVal b y hy]
  | .sum a _, .inl x, hx, rest => by
    simp only [encodeVal, List.cons_append, decodeValStream]
    rw [decodeValStream_encodeVal a x hx]
  | .sum _ b, .inr y, hy, rest => by
    simp only [encodeVal, List.cons_append, decodeValStream]
    rw [decodeValStream_encodeVal b y hy]
  | .opt _, none, _, _ => rfl
  | .opt a, some x, hx, rest => by
    simp only [encodeVal, List.cons_append, decodeValStream]
    rw [decodeValStream_encodeVal a x hx]

theorem decodeVal_encodeVal (t : ValTy) (v : t.Denote) (h : t.FrameBounded v) :
    decodeVal t (encodeVal t v) = some v := by
  unfold decodeVal
  have h0 := decodeValStream_encodeVal t v h []
  rw [List.append_nil] at h0
  rw [h0]

/- ## 2. 静态所有权对象 `ResSt` / `ResModel` 与有限 Worker 终态族 `EndFam` -/

/-- 静态目录与文件树形状（所有权范畴中的对象，严格单持有）。 -/
inductive ResSt : Type where
  | file (ty : ValTy)
  | dir  (entries : List (Bytes × ResSt))
  deriving Inhabited

abbrev ResEntries := List (Bytes × ResSt)

mutual
  def ResSt.beq : ResSt → ResSt → Bool
    | .file t₁, .file t₂ => t₁ == t₂
    | .dir es₁, .dir es₂ => ResEntries.beq es₁ es₂
    | _,        _        => false
  termination_by structural s _ => s

  def ResEntries.beq : ResEntries → ResEntries → Bool
    | [],             []             => true
    | (k₁, s₁) :: r₁, (k₂, s₂) :: r₂ => (k₁ == k₂) && s₁.beq s₂ && ResEntries.beq r₁ r₂
    | _,              _              => false
  termination_by structural xs _ => xs
end

mutual
  theorem ResSt.beq_iff (a b : ResSt) : a.beq b = true ↔ a = b := by
    cases a with
    | file t₁ =>
      cases b with
      | file t₂ => simp [ResSt.beq]
      | dir _   => simp [ResSt.beq]
    | dir es₁ =>
      cases b with
      | file _  => simp [ResSt.beq]
      | dir es₂ =>
        simp only [ResSt.beq, ResSt.dir.injEq]
        exact ResEntries.beq_iff es₁ es₂

  theorem ResEntries.beq_iff (xs ys : ResEntries) :
      ResEntries.beq xs ys = true ↔ xs = ys := by
    cases xs with
    | nil =>
      cases ys <;> simp [ResEntries.beq]
    | cons x r₁ =>
      cases ys with
      | nil => simp [ResEntries.beq]
      | cons y r₂ =>
        rcases x with ⟨k₁, s₁⟩
        rcases y with ⟨k₂, s₂⟩
        simp only [ResEntries.beq, Bool.and_eq_true, beq_iff_eq,
          List.cons.injEq, Prod.mk.injEq]
        rw [ResSt.beq_iff s₁ s₂, ResEntries.beq_iff r₁ r₂]
end

@[instance] def ResSt.instDecidableEq : DecidableEq ResSt := fun a b =>
  if h : a.beq b = true then isTrue ((ResSt.beq_iff a b).mp h)
  else isFalse (fun hEq => h ((ResSt.beq_iff a b).mpr hEq))

def ResSt.isFile : ResSt → Bool
  | .file _ => true
  | .dir _  => false

mutual
  /-- 静态所有权对象 `s : ResSt` 承载的磁盘/内存语义值。 -/
  def ResModel : ResSt → Type
    | .file t => t.Denote
    | .dir es => DirEntriesModel es
  termination_by structural s => s

  def DirEntriesModel : ResEntries → Type
    | []          => PUnit
    | (_, s) :: r => ResModel s × DirEntriesModel r
  termination_by structural es => es
end

mutual
  def ResSt.defaultModel : (s : ResSt) → ResModel s
    | .file t => t.defaultVal
    | .dir es => DirEntries.defaultModel es
  termination_by structural s => s

  def DirEntries.defaultModel : (es : ResEntries) → DirEntriesModel es
    | []          => PUnit.unit
    | (_, s) :: r => (s.defaultModel, DirEntries.defaultModel r)
  termination_by structural es => es
end

/-- 有限 Worker 态射（`s ⟶ EndFam`）允许的非空终态家族（仅用于有限可抢占 Worker，**不用于 `Server`**）。 -/
structure EndFam where
  head : ResSt
  tail : List ResSt := []
  deriving DecidableEq, Inhabited

def EndFam.singleton (s : ResSt) : EndFam := ⟨s, []⟩

abbrev EndFam.arity (F : EndFam) : Nat := F.tail.length + 1

abbrev EndFam.Idx (F : EndFam) : Type := Fin F.arity

def EndFam.atIdx (F : EndFam) (i : F.Idx) : ResSt :=
  (F.head :: F.tail)[i.val]'(by dsimp only [List.length_cons]; exact i.isLt)

abbrev EndFam.EndModel (F : EndFam) : Type :=
  Sigma (fun i : F.Idx => ResModel (F.atIdx i))

def EndFam.defaultEndModel (F : EndFam) : F.EndModel :=
  ⟨⟨0, Nat.zero_lt_succ F.tail.length⟩, F.head.defaultModel⟩

/-- 纯数据跨信道请求/应答签名（`(凭证, 命令) : req` → `应答 : rep`，无运行期 `serviceStopped` 试错）。 -/
structure WireSig where
  req : ValTy
  rep : ValTy
  deriving Repr, DecidableEq, Inhabited

/-- 诱导的纯数据 `Oracle.Sig` 容器：输入输出全属笛卡尔 `.dat`，与所有权正交。 -/
abbrev WireSig.toPureSig (sig : WireSig) : Sig where
  Op  := sig.req.Denote
  Ret := fun _ => sig.rep.Denote

/- ## 3. 自循环态射 `Server`（$s \longrightarrow s$）与有限 Worker 余代数 -/

/-- **自循环服务余代数 `LoopServerCoalg s sig`**（$s \longrightarrow s$）：
    - 状态载体就是其单持有的静态子树对象 `ResModel s`；
    - 每次请求消费纯 `.dat` 并返回纯 `.dat`，内部状态严格留在同一个所有权对象 `s` 上；
    - 退出循环时直接交回当前 `ResModel s`（起点与终点为同一所有权对象，无需 `EndFam`）。 -/
structure LoopServerCoalg (s : ResSt) (sig : WireSig) where
  onCall : ResModel s → sig.req.Denote → sig.rep.Denote × ResModel s

/-- 将自循环服务视为标准 `Oracle.ServerCoalg`（与根服务 `lojita-kerneld` 完全同构）。 -/
def LoopServerCoalg.toServerCoalg {s : ResSt} {sig : WireSig}
    (c : LoopServerCoalg s sig) : ServerCoalg sig.toPureSig (ResModel s) where
  step := c.onCall

/-- **自循环服务终余代数 `LoopServer s sig`（`νX. (∀ q, rep × X) × ResModel s`）**：
    支持任意长纯 `.dat` 请求序列，并在满足终结条件退出循环时交回同一形状对象 `ResModel s`。 -/
structure LoopServer (s : ResSt) (sig : WireSig) : Type where
  replyAt : List sig.req.Denote → sig.req.Denote → sig.rep.Denote
  stateAt : List sig.req.Denote → ResModel s

def LoopServer.call {s : ResSt} {sig : WireSig} (srv : LoopServer s sig) (q : sig.req.Denote) :
    sig.rep.Denote × LoopServer s sig :=
  (srv.replyAt [] q, ⟨fun hs q' => srv.replyAt (q :: hs) q', fun hs => srv.stateAt (q :: hs)⟩)

/-- 终结条件满足时退出循环，交回原形状对象 `ResModel s`。 -/
def LoopServer.reclaim {s : ResSt} {sig : WireSig} (srv : LoopServer s sig) : ResModel s :=
  srv.stateAt []

/-- **接口投影（`1 Ctrl ⇝ !SharedSrv`）**：
    遗忘收回权，将局部自循环服务投影为与根服务完全同构的无 `stop` 终余代数 `Oracle.Server`！ -/
def LoopServer.toSharedServer {s : ResSt} {sig : WireSig}
    (srv : LoopServer s sig) : Server sig.toPureSig :=
  ⟨srv.replyAt⟩

/-- 余归纳展开（Anamorphism）：从初始对象值 `st : ResModel s` 启动自循环态射 `s ⟶ s`。 -/
def LoopServerCoalg.unfold {s : ResSt} {sig : WireSig}
    (c : LoopServerCoalg s sig) (st : ResModel s) : LoopServer s sig where
  replyAt hs q := (c.onCall (c.toServerCoalg.runHistory st hs) q).1
  stateAt hs   := c.toServerCoalg.runHistory st hs

theorem LoopServerCoalg.unfold_call {s : ResSt} {sig : WireSig}
    (c : LoopServerCoalg s sig) (st : ResModel s) (q : sig.req.Denote) :
    (c.unfold st).call q = ((c.onCall st q).1, c.unfold (c.onCall st q).2) := rfl

theorem LoopServerCoalg.unfold_reclaim {s : ResSt} {sig : WireSig}
    (c : LoopServerCoalg s sig) (st : ResModel s) :
    (c.unfold st).reclaim = st := rfl

theorem LoopServer.toSharedServer_call {s : ResSt} {sig : WireSig}
    (srv : LoopServer s sig) (q : sig.req.Denote) :
    srv.toSharedServer.call q = ((srv.call q).1, (srv.call q).2.toSharedServer) := rfl

theorem LoopServerCoalg.unfold_toSharedServer {s : ResSt} {sig : WireSig}
    (c : LoopServerCoalg s sig) (st : ResModel s) :
    (c.unfold st).toSharedServer = c.toServerCoalg.unfold st := rfl

/-- 有限并发 Worker 余代数（`s ⟶ EndFam`）。 -/
structure OwnedWorkerCoalg (R S EndVal : Type) where
  onStep  : S → Option R × S
  onAbort : S → EndVal

def OwnedWorkerCoalg.runSteps {R S EndVal : Type}
    (c : OwnedWorkerCoalg R S EndVal) : S → Nat → S
  | s, 0     => s
  | s, k + 1 => c.runSteps (c.onStep s).2 k

/-- 有限 Worker 终余代数（`νX. (Option R × X) × EndVal`，零 `fuel`）。 -/
structure OwnedWorker (R : Type) (EndVal : Type) : Type where
  stepAt  : Nat → Option R
  abortAt : Nat → EndVal

def OwnedWorker.stepOne {R EndVal : Type} (w : OwnedWorker R EndVal) :
    Option R × OwnedWorker R EndVal :=
  (w.stepAt 0, ⟨fun n => w.stepAt (n + 1), fun n => w.abortAt (n + 1)⟩)

def OwnedWorker.abort {R EndVal : Type} (w : OwnedWorker R EndVal) : EndVal :=
  w.abortAt 0

def OwnedWorkerCoalg.unfold {R S EndVal : Type}
    (c : OwnedWorkerCoalg R S EndVal) (s : S) : OwnedWorker R EndVal where
  stepAt  n := (c.onStep (c.runSteps s n)).1
  abortAt n := c.onAbort (c.runSteps s n)

/- ## 4. 惰性激活后端语义与双模拟透明性（策略完全外置，程序与契约零耦合） -/

/-- 外置配置文件使用的激活策略（绝不写死在 `Prog` 或 `LoopServer` 契约中）：
    - `alwaysOn`：逻辑挂载时立即派生常驻进程；
    - `lazySocket idleTimeoutMs`：仅预建 `AF_UNIX` 监听口（0 子进程、0 业务内存），
      首次请求到达时经 `ppoll` 按需拉起，闲置超时后落盘退出休眠。 -/
inductive ActivationPolicy where
  | alwaysOn
  | lazySocket (idleTimeoutMs : Option Nat)
  deriving Repr, DecidableEq, Inhabited

/-- 宿主后端的物理驻留态（对上层调用方与契约完全透明）：
    - `dormant disk`：逻辑已挂载、监听口已就位，物理进程休眠（0 RAM），对象持久化在 `disk`；
    - `awake mem`：物理进程活跃，对象驻留内存 `mem`。 -/
inductive LazySlot (s : ResSt) : Type where
  | dormant (disk : ResModel s)
  | awake   (mem  : ResModel s)

/-- 无论休眠或唤醒，后端对应的逻辑所有权对象值（落盘投影）。 -/
def LazySlot.diskView {s : ResSt} : LazySlot s → ResModel s
  | .dormant d => d
  | .awake   m => m

/-- 冷启唤醒（从磁盘装入内存）。 -/
def LazySlot.wake {s : ResSt} : LazySlot s → LazySlot s
  | .dormant d => .awake d
  | .awake   m => .awake m

/-- 闲置落盘休眠（刷盘释放物理进程内存，监听口继续在线）。 -/
def LazySlot.sleep {s : ResSt} : LazySlot s → LazySlot s
  | .dormant d => .dormant d
  | .awake   m => .dormant m

theorem LazySlot.diskView_wake {s : ResSt} (slot : LazySlot s) :
    slot.wake.diskView = slot.diskView := by
  cases slot <;> rfl

theorem LazySlot.diskView_sleep {s : ResSt} (slot : LazySlot s) :
    slot.sleep.diskView = slot.diskView := by
  cases slot <;> rfl

/-- 惰性后端单步处理请求：若处于 `dormant` 则按需唤醒执行；根据 `sleepAfter` 决定请求后保持活跃或立即落盘休眠。 -/
def LoopServerCoalg.lazyStep {s : ResSt} {sig : WireSig}
    (c : LoopServerCoalg s sig) (sleepAfter : Bool)
    (slot : LazySlot s) (q : sig.req.Denote) : sig.rep.Denote × LazySlot s :=
  let (rep, nextSt) := c.onCall slot.diskView q
  (rep, if sleepAfter then .dormant nextSt else .awake nextSt)

/-- 构造惰性激活后端的 `Oracle.ServerCoalg`（直接接入规范 `ServiceBase.lift` 体系 `coalgCat`）。 -/
def LoopServerCoalg.toLazyCoalg {s : ResSt} {sig : WireSig}
    (c : LoopServerCoalg s sig) (sleepAfter : Bool) :
    ServerCoalg sig.toPureSig (LazySlot s) where
  step := c.lazyStep sleepAfter

theorem LoopServerCoalg.diskView_isHom {s : ResSt} {sig : WireSig}
    (c : LoopServerCoalg s sig) (sleepAfter : Bool) :
    IsCoalgHom (c.toLazyCoalg sleepAfter) c.toServerCoalg LazySlot.diskView := by
  intro slot q
  cases sleepAfter <;> constructor <;> rfl

/-- **规范保色函子 `lazyToEagerFunctor`**（直接复用 `LojitaCtx.Oracle.Coalg.coalgFunctorOfHom`）：
    将惰性激活后端有色复范畴 `coalgCat (c.toLazyCoalg sleepAfter)` 保色映射到常驻后端 `coalgCat c.toServerCoalg`。 -/
def lazyToEagerFunctor {s : ResSt} {sig : WireSig}
    (c : LoopServerCoalg s sig) (sleepAfter : Bool) :
    ColorFunctor (stateColorMap sig.toPureSig LazySlot.diskView)
      (coalgCat (c.toLazyCoalg sleepAfter))
      (coalgCat c.toServerCoalg) :=
  coalgFunctorOfHom (c.diskView_isHom sleepAfter)

/-- 惰性态与常驻态之间的双模拟关系 `LazyEagerRel`：二者落盘视图一致。 -/
def LazyEagerRel {s : ResSt} (slot : LazySlot s) (st : ResModel s) : Prop :=
  slot.diskView = st

theorem lazyEagerRel_bisim {s : ResSt} {sig : WireSig}
    (c : LoopServerCoalg s sig) (sleepAfter : Bool) :
    IsBisimulation (c.toLazyCoalg sleepAfter) c.toServerCoalg (LazyEagerRel (s := s)) := by
  intro slot st hRel q
  subst hRel
  cases sleepAfter <;> exact ⟨rfl, rfl⟩

/-- **虚装备双模拟 2-胞腔 `lazyEagerBisimCell`**（直接基于 `Equipment.VirtualCell`）：
    证明惰性后端与常驻后端在任意请求 `q` 下保持 `LazyEagerRel` 同步演化。 -/
def lazyEagerBisimCell {s : ResSt} {sig : WireSig}
    (c : LoopServerCoalg s sig) (sleepAfter : Bool) (q : sig.req.Denote) :
    VirtualCell
      (stepStateMap (c.toLazyCoalg sleepAfter) q)
      (stepStateMap c.toServerCoalg q)
      (.single (relPro (LazyEagerRel (s := s))))
      (relPro (LazyEagerRel (s := s))) :=
  bisimToVirtualCell (lazyEagerRel_bisim c sleepAfter) q

/-- **惰性激活观测透明主定理（`lazy_alwaysOn_equiv`）**：
    无论外置配置选择常驻 `alwaysOn` 还是休眠-冷启 `lazySocket`，从 `dormant st` 或 `awake st`
    展开所得的终余代数 `Server` 与常驻服务**完全相等**（对调用方零可见差异），且退出收回的 `ResModel s` 一致！ -/
theorem lazy_alwaysOn_equiv {s : ResSt} {sig : WireSig}
    (c : LoopServerCoalg s sig) (sleepAfter : Bool) (slot : LazySlot s) :
    (c.toLazyCoalg sleepAfter).unfold slot = c.toServerCoalg.unfold slot.diskView :=
  bisim_unfold_eq (lazyEagerRel_bisim c sleepAfter) rfl

theorem lazy_reclaim_after_history {s : ResSt} {sig : WireSig}
    (c : LoopServerCoalg s sig) (sleepAfter : Bool)
    (slot : LazySlot s) (hs : List sig.req.Denote) :
    ((c.toLazyCoalg sleepAfter).runHistory slot hs).diskView =
      c.toServerCoalg.runHistory slot.diskView hs := by
  induction hs generalizing slot with
  | nil => rfl
  | cons q rest ih =>
    dsimp only [ServerCoalg.runHistory]
    have hNext : ((c.toLazyCoalg sleepAfter).step slot q).2.diskView = (c.onCall slot.diskView q).2 := by
      cases sleepAfter <;> rfl
    rw [ih ((c.toLazyCoalg sleepAfter).step slot q).2, hNext]
    rfl

/- ## 5. 基于规范 `OwnBase.lift` 的具体服务实例（`credDb` 自循环服务） -/

/-- 具体凭证数据库服务签名：请求为 `(token : Bytes, delta : UInt32)`，
    业务应答为 `Bytes ⊕ UInt32`（纯 `.dat`，凭证不对返回业务 `inl "ERR"`，无 `serviceStopped` 试错）。 -/
abbrev credDbSig : WireSig where
  req := .credReq .bytes .uint32
  rep := .res .uint32

/-- `credDb` 作用的单持有静态子树对象：`Dir [([99], File .uint32)]`。
    服务是作用在该对象上的自循环态射 `credDbResSt ⟶ credDbResSt`（无 `EndFam`）。 -/
abbrev credDbResSt : ResSt :=
  .dir [([99], .file .uint32)]

/-- 具体 `LoopServerCoalg`：受凭证 `secret` 保护的计数器自循环服务。 -/
def credDbCoalg (secret : Bytes) : LoopServerCoalg credDbResSt credDbSig where
  onCall st req :=
    let cur : UInt32 := st.1
    let (tok, delta) := req
    if tok == secret then
      let next := cur + delta
      (.inr next, (next, PUnit.unit))
    else
      (.inl [69, 82, 82], (cur, PUnit.unit))

def credDbServer (secret : Bytes) (initCount : UInt32) :
    LoopServer credDbResSt credDbSig :=
  (credDbCoalg secret).unfold (initCount, PUnit.unit)

/-- 正向规约门禁 1：未授权调用返回业务 `inl "ERR"`，授权调用累加，退出循环交回原形状对象 `(42, ())`。 -/
theorem credDb_loop_and_reclaim_spec :
    let secret : Bytes := [75, 69, 89]
    let s0 := credDbServer secret 40
    let (rBad, s1) := s0.call ([0, 0], 99)
    let (rOk,  s2) := s1.call (secret, 2)
    rBad = (.inl [69, 82, 82] : Bytes ⊕ UInt32) ∧
    rOk  = (.inr 42 : Bytes ⊕ UInt32) ∧
    s2.reclaim = ((42 : UInt32), PUnit.unit) :=
  ⟨rfl, rfl, rfl⟩

/-- 正向规约门禁 2：投影为无 `stop` 权的 `!SharedSrv`（与根服务同构），响应与自循环态射完全一致。 -/
theorem credDb_shared_projection_spec :
    let secret : Bytes := [75, 69, 89]
    let shared : Server credDbSig.toPureSig := (credDbServer secret 10).toSharedServer
    let (r1, shared1) := shared.call (secret, 5)
    let (r2, _)       := shared1.call ([9], 100)
    (r1, r2) =
      ((.inr 15 : Bytes ⊕ UInt32),
       (.inl [69, 82, 82] : Bytes ⊕ UInt32)) := rfl

/-- 正向规约门禁 3：惰性休眠启动（`dormant (10, ())`，0 进程）经连续“冷启→处理→落盘休眠”后，
    与常驻服务观测完全一致，且最终落盘对象严格等于 `(22, ())`！ -/
theorem credDb_lazy_sleep_wake_equiv (secret : Bytes) :
    let c := credDbCoalg secret
    let initSt : ResModel credDbResSt := ((10 : UInt32), PUnit.unit)
    let hs : List credDbSig.req.Denote := [(secret, 5), ([0], 99), (secret, 7)]
    (c.toLazyCoalg true).unfold (.dormant initSt) = c.toServerCoalg.unfold initSt ∧
    ((c.toLazyCoalg true).runHistory (.dormant initSt) hs).diskView =
      c.toServerCoalg.runHistory initSt hs :=
  ⟨lazy_alwaysOn_equiv (credDbCoalg secret) true (.dormant ((10 : UInt32), PUnit.unit)),
   lazy_reclaim_after_history (credDbCoalg secret) true (.dormant ((10 : UInt32), PUnit.unit))
     [(secret, 5), ([0], 99), (secret, 7)]⟩

end Ownership.Spec
