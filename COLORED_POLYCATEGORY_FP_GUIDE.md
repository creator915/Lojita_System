# 以有色复范畴与虚装备统一函数式与代数式编程

> **本文档定位**：严格立足于 [ColoredPolycategory.lean](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory.lean) 及其导入的三层极简核心——[Core.lean](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Core.lean)、[Functor.lean](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Functor.lean)、[Equipment.lean](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Equipment.lean)（以及对应验证集 [Test/ColoredPolycategory.lean](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/Test/ColoredPolycategory.lean)），**不改动任何代码、不引入任何额外基础公理**，系统阐述如何用**有色复范畴（`n → m`）+ 保色提升 `lift` + 保色函子 `ColorFunctor` + 虚装备（Virtual Equipment）**这一套统一底座，收编归纳/余归纳、全部 Recursion Schemes、Conjugate Hylomorphism，并重新理解函数式与代数式编程里散落的经典成果。

---

## 0. 底座速查：三文件十构件与 FP 语义对照表

传统的函数式编程理论建立在 **1-范畴（`1 → 1` 单进单出）** 之上，稍进一步则是 **Operad（`n → 1` 多进单出）**：
- **1-范畴（`1 → 1`）**：多参数必须硬打包成积类型 `×`，多分支必须硬打包成和类型 `+`，关系与函数割裂；
- **Operad（`n → 1`）**：能优雅表达归纳代数（多参数构造子），但一碰到余归纳（多输出析构子）或交互式输入输出系统，仍要退回积类型 `×`；
- **有色复范畴（`n → m`）+ 保色提升 + 虚装备**：天然对称，原生支持任意索引的多进多出边界、任意深度的嵌套提升（“色里又有色”）、函数与关系的统一（`ColorFunctor` vs `Proarrow`），以及伴随拉回与交换图推理。

下表列出当前底座中已实现的 10 个核心构件及其在函数式/代数式编程中的精确对应：

| 层次 | 底座符号与源码位置 | 数学本质 | 在函数式/代数式编程中的语义角色 |
| :--- | :--- | :--- | :--- |
| **核心层** | `Boundary`, `Hyperedge` ([Core.lean#L19-L52](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Core.lean#L19-L52)) | 索引多态依赖和二元组 `(Σ, Σ)` | `n → m`（乃至无穷 `ω → m`）多端口签名，免除硬塞 `×` |
| **核心层** | `ColorTree` ([Core.lean#L57-L84](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Core.lean#L57-L84)) | 嵌套色块骨架（`.point` / `.color`） | 类型/索引/上下文/记忆化壳的多层嵌套结构（“色里又有色”） |
| **核心层** | `PolyArrow`, `PolyProfunctor` ([Core.lean#L97-L135](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Core.lean#L97-L135)) | 单点超边 / 跨块多箭头集体族 | 确定性函数、非确定性关系、代数操作、状态转移的统一载体 |
| **核心层** | `ColoredPolycategory.mono`, `lift`, `baseProjection` ([Core.lean#L156-L214](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Core.lean#L156-L214)) | 底签名 / Displayed 提升 / 遗忘投影 | 语法签名 $B_\Sigma$ / 代数与余代数语义实现 $E$ / 抽象投影 $p : E \to B$ |
| **函子层** | `ColorMap`, `ColorFunctor`, `PolyArrowMap` ([Functor.lean#L14-L167](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Functor.lean#L14-L167), [#L356-L433](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Functor.lean#L356-L433)) | 保色函子与多箭头态射 | `fold`、`unfold`、Deep Effect Handler、确定性精化（`arrMap` 自动逼出同态递归方程） |
| **函子层** | `Proarrow` / `ColorPolyProfunctor` ([Functor.lean#L446-L454](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Functor.lean#L446-L454)) | 两个颜色树之间的跨块虚箭头 | 关系、双模拟（Bisimulation）、非确定性规约、Optic 双向管道 |
| **装备层** | `companion` ($f_*$), `conjoint` ($f^*$) ([Equipment.lean#L25-L58](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Equipment.lean#L25-L58)) | 函子向正/反向虚箭头的嵌入 | 将函数式程序嵌入关系/虚装备世界，打通正向折叠与反向展开 |
| **装备层** | `restrict`, `restrictCartCell` ([Equipment.lean#L97-L162](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Equipment.lean#L97-L162), [#L227-L230](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Equipment.lean#L227-L230)) | 笛卡尔拉回限制 $Q(f, g)$ 及典范 2-胞腔 | 表达伴随 $\mathrm{Hom}(L-, =) \simeq \mathrm{Hom}(-, R=)$ 与 Profunctor Optic 提升 |
| **装备层** | `vcompProf`, `ProChain`, `evalChain` ([Equipment.lean#L184-L216](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Equipment.lean#L184-L216)) | 虚箭头链及其虚拟复合求值 | Hylomorphism 多步链路与**去森林化 / 切消（Cut-Elimination）** |
| **装备层** | `VirtualCell`, `ProEquiv`, `SquareCommutes` ([Equipment.lean#L221-L293](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Equipment.lean#L221-L293)) | Lax 2-胞腔与统一交换图判定 | 融合律（图 1）、双模拟（图 2）、贪心精化/抽象解释可靠性（有向 `VirtualCell`） |

> **极简设计红线**：结构层只表达签名、提升、同态方程、虚箭头与交换图；**初始性 / 终结性 / 停机性 / 接线律（如复制、丢弃）全都不硬塞进基础结构**，而是按需归于具体底多箭头构造子或外置泛性质命题。

---

## 一、对称底座：用 `n → m` 统一归纳、余归纳与交互系统

传统 FP 的 recursion schemes（Meijer–Fokkinga–Paterson 1991）受限于单入单出范畴，必须先把每个数据类型改写成“模式函子（Pattern Functor）”$F X = 1 + A \times X$，随之产生 5 种人为样板税：

1. 多参数构造子必须打包成 `×`；
2. 多分支构造子必须打包成 `+`；
3. 互递归类型（如 `Expr` / `Stmt`）需要 `Fix2` / `HFunctor`；
4. 索引类型与 GADT（如 `Vec A n`）需要 `IxFunctor` / `IxFix`；
5. 无穷分支树（W-type / M-type）塞不进有限代数和积。

在 [Core.lean](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Core.lean) 里，这 5 种情况全被同一个 `ColoredPolycategory.mono` + `lift` 一次性消解：
- **每个分支** = 底空间 `ArrowIdx` 中一条独立的底多箭头（无需 `+`）；
- **每个多输入 / 多输出端口** = 一个 `Boundary`（无需 `×`）；
- **互递归与索引族** = 底对象类型 `O : Type w` 取多元素或任意索引类型；
- **无穷分支** = `Boundary` 的索引类型 `I : Type v` 直接取 `Nat`（`Boundary.omega`）或任意序数；
- **归纳 / 余归纳 / 交互机** = 仅仅是底多箭头端口方向取 `n → 1`、`1 → m` 还是 `n → m`！

下面用 **6 个由浅入深的完整例子** 把基础层打透。

---

### 例 1（`0 → 1` + `2 → 1`）：归纳类型 `List A` 与 `foldr`（Catamorphism）

#### 1. 底空间签名 $B_{\text{List}}$（1 层纯单点 `ColoredPolycategory.mono`）
- **对象** `O := { Elem, List }`；
- **底多箭头** `A := { nil, cons }`（完全不需要 `A × List A`）：
  - `nil  : () → (List)`，即 `(Boundary.empty, Boundary.unit List)`（`0 → 1`）；
  - `cons : (Elem, List) → (List)`，即 `(Boundary.pair Elem List, Boundary.unit List)`（`2 → 1`）。

#### 2. 不同的 `LiftSpec` 给出不同代数
- **初始代数（自由项语义）$E_{\text{List}}$**：
  - `subColor`：`Elem ↦ Nat`，`List ↦ List Nat`（各自为 1 层点集复范畴 `ColoredPolycategory.ofType`）；
  - `nil` 提升为 `PolyProfunctor`：`{ () ↦ [] }`；
  - `cons` 提升为 `PolyProfunctor`：`{ (a, xs) ↦ a :: xs }`。
- **目标代数 1（求和规约器 $E_{\text{Sum}}$）**：
  - `subColor`：`Elem ↦ Nat`，`List ↦ Nat`；
  - `nil` 提升为 `{ () ↦ 0 }`；
  - `cons` 提升为 `{ (a, acc) ↦ a + acc }`。
- **目标代数 2（求长规约器 $E_{\text{Len}}$）**：
  - `subColor`：`Elem ↦ Nat`，`List ↦ Nat`；
  - `nil` 提升为 `{ () ↦ 0 }`；
  - `cons` 提升为 `{ (a, n) ↦ n + 1 }`。

#### 3. `foldr` 就是保色函子 `ColorFunctor cm E_List E_Sum`
构造一个底色恒等的 `ColorMap`（`Elem ↦ Elem`、`List ↦ List`），纤维映射在 `Elem` 上取 `id : Nat → Nat`，在 `List` 上取 `f : List Nat → Nat`。

此时构造 `ColorFunctor`（[Functor.lean#L356-L367](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Functor.lean#L356-L367)）必须交出 `arrMap : PolyArrowMap`，而 [Functor.lean#L185-L191](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Functor.lean#L185-L191) 的 `PolyArrowMap.edge_eq` **直接把两条递归方程逼了出来**：
- 在 `nil` 上：`f [] = 0`；
- 在 `cons` 上：`f (a :: xs) = a + f xs`。

把目标换成 $E_{\text{Len}}$，同一底签名立刻逼出 `len [] = 0` 与 `len (a :: xs) = len xs + 1`。**写一个 `fold`，本质就是构造一条从 $E_\mu$ 出发的 `ColorFunctor`。**

---

### 例 2（`1 → 2`）：余归纳类型 `Stream A` 与无 `fuel` 的 `unfold`（Anamorphism）

这里展现 Polycategory 相比 Operad 的核心对称优势：**多输出析构**。

#### 1. 底空间签名 $B_{\text{Stream}}$
- **对象** `O := { Elem, Stream }`；
- **底多箭头** `A := { obs }`：
  - `obs : (Stream) → (Elem, Stream)`，即 `(Boundary.unit Stream, Boundary.pair Elem Stream)`（`1 → 2`，一次观测同时吐出“头元素”和“剩余流”）。

#### 2. 两次不同的 `lift`
- **具体状态机余代数 $E_{\text{Fib}}$**：
  - `Elem ↦ Nat`，`Stream ↦ Nat × Nat`（保存状态 `(a, b)`）；
  - `obs` 提升为 `PolyProfunctor`：`{ (a, b) ↦ (a, (b, a + b)) }`。
- **终余代数 $E_{\text{Stream}}$**：
  - `Elem ↦ Nat`，`Stream ↦ (Nat → Nat)`（无穷序列）；
  - `obs` 提升为 `PolyProfunctor`：`{ s ↦ (s 0, fun n => s (n + 1)) }`。

#### 3. `unfold` 就是反方向的保色函子 `ColorFunctor cm E_Fib E_Stream`
纤维映射取 `u : Nat × Nat → (Nat → Nat)`，`PolyArrowMap` 在 `obs` 上强制要求：
- 头端口对齐：`u (a, b) 0 = a`；
- 尾端口对齐：`fun n => u (a, b) (n + 1) = u (b, a + b)`。

这就是**零 `fuel` 的共递归 `unfold` 方程**。与例 1 对照，完全对偶：

```mermaid
flowchart LR
  subgraph Ind["归纳（n → 1 代数）"]
    Em["初始代数 E_μ"] -->|"fold = ColorFunctor"| Ealg["任意目标代数 E_alg"]
  end
  subgraph Coind["余归纳（1 → m 余代数）"]
    Ecoalg["任意源余代数 E_coalg"] -->|"unfold = ColorFunctor"| Enu["终余代数 E_ν"]
  end
```

---

### 例 3（`2 → 2`）：交互式状态机、精化与双模拟（函数 vs 关系）

真实交互系统既不是纯 `n → 1`，也不是纯 `1 → m`，而是 **`2 → 2` 输入-输出双代数 / 交互余代数**。

#### 1. 底空间签名 $B_{\text{Mach}}$
- **对象** `O := { State, Req, Resp }`；
- **底多箭头**：`step : (State, Req) → (Resp, State)`（`2 → 2`）。

#### 2. 场景 A：函数式精化（Refinement）= `ColorFunctor`
假设有两个 FIFO 队列实现：
- **抽象规约 $E_{\text{Spec}}$**：状态为单列表 `q : List Nat`，`enq x` 追加到尾部，`deq` 从头部弹出；
- **具体实现 $E_{\text{TwoList}}$**：状态为双栈 `(front, back) : List Nat × List Nat`（入队压 `back`，出队弹 `front`，`front` 空时反转 `back`）。

此时存在一个函数 `abs (front, back) := front ++ back.reverse`，它诱导 `ColorFunctor cm E_TwoList E_Spec`，`PolyArrowMap` 在 `step` 上强制要求：
$$\mathrm{resp}_{\text{impl}}(s, r) = \mathrm{resp}_{\text{spec}}(\mathrm{abs}(s), r) \quad\land\quad \mathrm{abs}(s') = \mathrm{step}_{\text{spec}}(\mathrm{abs}(s), r).2$$
每一步具体执行都在抽象状态上严格保持一致。

#### 3. 场景 B：关系式双模拟（Bisimulation）= `Proarrow` + `ProarrowSquareCommutes`
现在考虑两个带内部隐藏状态的实现 $E_1, E_2$：
- $E_1$ 用双栈 `(front₁, back₁)` 表示队列，且内部还有一个随调用递增的局部缓存版本号 `ver₁ : Nat`；
- $E_2$ 用环形数组 `(buf, head, len)` 表示队列，带一个不同的空闲槽计数。

此时 $S_1$ 和 $S_2$ 之间**既没有从 $S_1$ 到 $S_2$ 的唯一函数，也没有反方向函数**（因为同一个逻辑队列在两边都对应多个不同的内部表示！），所以写不出直接的 `ColorFunctor`。

在 [Equipment.lean](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Equipment.lean) 里，解决办法极其干净：
1. 把双模拟关系 $R \subseteq S_1 \times S_2$（“二者展开后的逻辑队列内容相同”）编码为一条保色虚箭头 `R : Proarrow c₁ c₂`（即 `PolyProfunctor`，[Functor.lean#L446-L447](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Functor.lean#L446-L447)）；
2. “$R$ 在 `step` 下保持双模拟（两边同输入必得同输出，且后继状态仍落在 $R$ 中）”恰好就是一条 **图 2 交换方块 `ProarrowSquareCommutes`**（[Equipment.lean#L281-L287](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Equipment.lean#L281-L287)）或有向 `VirtualCell`！

这正是引入虚装备的威力：**确定性 `fold`/`unfold`/精化用 `ColorFunctor`，关系式双模拟用 `Proarrow` + `SquareCommutes`，二者在同一个装备中无缝统一。**

---

### 例 4（多色与索引底空间）：互递归与 GADT 零额外机械

#### 4A. 互递归 AST（`Expr` 与 `Stmt`）
在 1-范畴 FP 中，互递归必须把两个类型打包到积范畴 $\mathcal{C} \times \mathcal{C}$ 并定义二元模式函子 `HFunctor`。在 `Core.lean` 中，底对象直接取多色集合 `O := { Var, Val, Expr, Stmt }`：
- `eLit  : (Val) → (Expr)`
- `eAdd  : (Expr, Expr) → (Expr)`
- `sAssn : (Var, Expr) → (Stmt)`
- `sSeq  : (Stmt, Stmt) → (Stmt)`
- `eLet  : (Stmt, Expr) → (Expr)`（`Expr` 与 `Stmt` 相互引用！）

一个求值器/类型检查器依然只是**一个普通 `ColorFunctor`**，在 `Expr` 纤维上映射为 `Env → Val`，在 `Stmt` 纤维上映射为 `Env → Env`，无需任何 `Fix2` 或 `HFunctor`。

#### 4B. 索引类型 / GADT（长度索引向量 `Vec A n`）
因为 `O : Type w` 可以是任意无限类型（不必是有限枚举），令底对象为 `O := Option Nat`（`none` 表示元素色 `Elem`，`some n` 表示长度 `n` 的向量色 `Vec n`）：
- `vnil  : () → (Vec 0)`
- `vcons (n : Nat) : (Elem, Vec n) → (Vec (n + 1))`（底箭头族由 `Nat` 索引！）

提升到具体类型族后，长度守恒的 `vfold` / `vmap` 依然是一个标准 `ColorFunctor`——**底色树天然就是 GADT 的类型索引骨架**。

---

### 例 5（无穷索引 `Boundary.omega`）：可数分支树与 W-type

[Core.lean#L32](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Core.lean#L32) 提供了 `Boundary.omega : (Nat → X) → Boundary X`。考虑 Brouwer 序数（或无穷分支博弈树）：
- **底对象** `O := { Ord }`；
- **底多箭头**：
  - `zero : () → (Ord)`（`Boundary.empty`）
  - `succ : (Ord) → (Ord)`（`Boundary.unit`）
  - `lim  : (ω ↦ Ord) → (Ord)`（`Boundary.omega (fun _ => Ord)`，输入端口有可数无穷个！）

`lim` 的提升就是一个以 `Nat → α` 为输入的 `PolyProfunctor`，而超限归纳 `ordFold` 的 `PolyArrowMap` 自动强制 `f (lim g) = h (fun n => f (g n))`。**有限归纳与超限 W-type 共享完全相同的底层代码。**

---

### 例 6：Hylomorphism 与 Fold-Fusion（短切融合律）

#### 6A. Hylomorphism（分治归并排序的“两段视角”）
取二叉树底签名 $B_{\text{Tree}}$：`leaf : (Elem) → (Tree)`、`node : (Tree, Tree) → (Tree)`：
- **拆分阶段（`unfold`）**：把输入列表拆成递归调用树，`U : ColorFunctor _ E_Input E_Tree`；
- **归并阶段（`fold`）**：把调用树归并为有序列表，`F : ColorFunctor _ E_Tree E_Sorted`；
- **完整算法**：就是保色函子复合 **`F.comp U`**（[Functor.lean#L427-L431](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Functor.lean#L427-L431)）。

#### 6B. Fold-Fusion（短切融合优化）= `FunctorSquareCommutes`
经典融合定理说：如果 $h : B \to C$ 满足 $h(z_1) = z_2$ 且 $h(a \oplus_1 b) = a \oplus_2 h(b)$，那么 $h \circ \mathrm{fold}_1 = \mathrm{fold}_2$。

**具体例子**：计算 `sum (map (· * 2) xs)`（先翻倍构造中间列表，再求和）。
- `fold₁ : E_List → E_Map2`（把 `xs` 变成翻倍列表：`nil ↦ []`, `cons (a, ys) ↦ (2*a) :: ys`）；
- `h : E_Map2 → E_Sum2`（正是求和同态 `sum`：`sum [] = 0`, `sum ((2*a) :: ys) = 2*a + sum ys`）；
- `fold₂ : E_List → E_Sum2`（一步融合版：`nil ↦ 0`, `cons (a, acc) ↦ 2*a + acc`）。

在 [Equipment.lean#L271-L278](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Equipment.lean#L271-L278) 里，这条融合律直接就是一张**图 1 交换方块 `FunctorSquareCommutes`**：

```mermaid
flowchart LR
  EL1["E_List"] -->|"id"| EL2["E_List"]
  EL1 -->|"fold₁ (map *2)"| EM["E_Map2"]
  EL2 -->|"fold₂ (融合求和)"| ES["E_Sum2"]
  EM -->|"h (sum 同态)"| ES
```

---

## 二、虚装备中的 Hylomorphism、去森林化与 Conjugate Hylomorphism

例 6A 留下了一个非常敏锐的问题：
> 在归并排序里，拆分是 `1 → 2`（余代数方向），归并是 `2 → 1`（代数方向），**我们能不能根本不物化中间树 $E_{\text{Tree}}$，直接把拆与合连成一条管道？** 更进一步，怎么把 Hinze–Wu–Gibbons（POPL 2015）的 **Conjugate Hylomorphism（共轭变态，一切结构递归之母）** 整体收编进来？

答案就在 [Equipment.lean](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Equipment.lean) 里——**一行核心代码都不用加**。

### 2.1 无中间树的 Hylomorphism 与去森林化 = `ProChain` + `evalChain`

标准 Hylomorphism $h = \llbracket \phi, \psi \rrbracket : A \to B$ 由方程刻画：

$$h = \phi \circ F h \circ \psi$$

其中 $\psi : A \to F A$ 是拆分余代数，$\phi : F B \to B$ 是归并代数。在虚装备中：
- 沿着 [Equipment.lean#L195-L216](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Equipment.lean#L195-L216) 的 `ProChain`，构造 3 步虚箭头链：$[\psi_*,\; (Fh)_*,\; \phi_*]$（在多端口复范畴下，就是直接把 `1 → n` 的拆分 `PolyProfunctor`、各端口并行作用的 $h$、和 `n → 1` 的归并 `PolyProfunctor` 串成 `ProChain`）；
- **Hylomorphism 方程**就是 `ProEquiv (evalChain [ψ_*, (Fh)_*, φ_*]) (companion h)`；
- **去森林化（Deforestation / Cut-Elimination）**就是执行 `evalChain`（底层即 `vcompProf`，[Equipment.lean#L184-L191](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Equipment.lean#L184-L191)），沿着中间纤维端口把 $\psi$ 的输出和 $\phi$ 的输入直接对消，中间树 $E_{\text{Tree}}$ 从未存在过！

#### 例 7：阶乘 `fact n` 的去森林化 Hylomorphism
- 拆（余代数 $\psi$）：`0 ↦ done ()`，`n + 1 ↦ step (n + 1, n)`（原本会展开成列表 `[n, n-1, ..., 1]`）；
- 合（代数 $\phi$）：`done () ↦ 1`，`step (k, acc) ↦ k * acc`；
- 直接对 `ProChain` $[\psi_*,\; (Fh)_*,\; \phi_*]$ 做 `evalChain` 切消，立刻得到不分配任何列表节点的递推方程：
  - `fact 0 = 1`
  - `fact (n + 1) = (n + 1) * fact n`。

---

### 2.2 伴随 $L \dashv R$ 在 `Equipment.lean` 中零改动自然浮现

先分清两个层次，做到数学上 100% 精确：

1. **离散单点层（函数等价 / 双射）**：
   查看 [Equipment.lean#L25-L48](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Equipment.lean#L25-L48)：
   - 对 `L : ColorMap c_C c_D`，`companion L` 的类型是 `Proarrow c_C c_D`（携带边 `o → L o`）；
   - 对 `R : ColorMap c_D c_C`，`conjoint R` 的类型**也是** `Proarrow c_C c_D`（携带边 `R o' → o'`）！
   - 在无内部态射的离散点集上，`ProEquiv (companion L) (conjoint R)` 刻画的是 $L$ 与 $R$ 互为双射。

2. **一般范畴层（真正的非可逆伴随 $L \dashv R$ 与复伴随）**：
   给两个范畴配各自的同态虚箭头 `Hom_C : Proarrow c_C c_C` 与 `Hom_D : Proarrow c_D c_D`（它们本来就是 `PolyProfunctor`！），然后直接调用 [Equipment.lean#L160-L162](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Equipment.lean#L160-L162) 现成的笛卡尔拉回 `restrict`：

   ```lean
   -- 左侧：Hom_D(L -, =)，类型 Proarrow c_C c_D
   restrict L (ColorMap.id c_D) Hom_D

   -- 右侧：Hom_C(-, R =)，类型 Proarrow c_C c_D
   restrict (ColorMap.id c_C) R Hom_C
   ```

   检查 `RestrictIdx`（[Equipment.lean#L63-L68](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Equipment.lean#L63-L68)）可知：
   - 左边的每一条箭头，精确对应 `Hom_D` 里源为 $L x$、目标为 $y$ 的态射，即 $\mathrm{Hom}_{\mathcal{D}}(L x, y)$；
   - 右边的每一条箭头，精确对应 `Hom_C` 里源为 $x$、目标为 $R y$ 的态射，即 $\mathrm{Hom}_{\mathcal{C}}(x, R y)$；
   - **二者已经拥有完全相同的 Lean 类型 `Proarrow c_C c_D`！**
   - 因此，**伴随 $L \dashv R$ 就是一条 `ProEquiv`**：
     $$\texttt{ProEquiv (restrict L (ColorMap.id c\_D) Hom\_D) (restrict (ColorMap.id c\_C) R Hom\_C)}$$
     它的 `toFun` 与 `invFun` 恰好就是伴随转置 $\lfloor - \rfloor$（右转置）与 $\lceil - \rceil$（左转置）！而且由于 `Hom_C` / `Hom_D` 允许任意多端口 `Hyperedge`，它天然升级成了**多入多出复伴随（Poly-Adjunction）**：
     $$\mathrm{Hom}_{\mathcal{D}}(L x_1, \dots, L x_n;\; y_1, \dots, y_m) \;\simeq\; \mathrm{Hom}_{\mathcal{C}}(x_1, \dots, x_n;\; R y_1, \dots, R y_m)$$

---

### 2.3 共轭对（Mate）与 Conjugate Hylomorphism 主定理

给定伴随 $L \dashv R$ 和两个签名/端函子 $(F, G)$，一组**共轭变换（Mate / Distributive Law）** $\sigma : L F \Rightarrow G L \;\longleftrightarrow\; \tau : F R \Rightarrow R G$，在虚装备里就是把一个 2-胞腔 `VirtualCell` 沿着伴随 `ProEquiv` 做一次跨边转置。

于是，Hinze–Wu–Gibbons（2015）的 **Conjugate Hylomorphism 主定理**：

$$\left\lfloor \llbracket \phi,\; \sigma \circ L\psi \rrbracket_G \right\rfloor \;=\; \llbracket R\phi \circ \tau,\; \psi \rrbracket_F$$

写成虚装备交换图就是：

```mermaid
flowchart TB
  subgraph Left["左伴随世界 𝒟（具体/一阶/累加/带状态实现）"]
    LA["L A"] -->|"h = ⟦φ, σ∘Lψ⟧"| B["B"]
    LA -->|"L ψ"| LFA["L (F A)"]
    LFA -->|"σ (VirtualCell)"| GLA["G (L A)"]
    GLA -->|"G h"| GB["G B"]
    GB -->|"φ"| B
  end
  subgraph Right["右伴随世界 𝒞（抽象/高阶/规范递归）"]
    A["A"] -->|"⌊h⌋ = ⟦Rφ∘τ, ψ⟧"| RB["R B"]
    A -->|"ψ"| FA["F A"]
    FA -->|"F ⌊h⌋"| FRB["F (R B)"]
    FRB -->|"τ (Mate VirtualCell)"| RGB["R (G B)"]
    RGB -->|"R φ"| RB
  end
  Left <-->|"伴随转置 ProEquiv: restrict L id Hom_D ≃ restrict id R Hom_C"| Right
```

**为什么这个定理如此重要？** 因为你经常在右边写出极其自然但低效/高阶的规约递归，而工程上需要的是左边的高效尾递归/累加器/一阶状态机——**Conjugate Hylomorphism 证明二者在伴随下严格相等，等价性由一张 `SquareCommutes` 交换图保驾护航！**

---

### 例 8（最经典的 Conjugate Hylomorphism）：柯里化伴随 $(- \times S) \dashv (S \to -)$ 统一 `foldl` 与 `foldr`

考虑求列表和（或反转列表 `reverse`）：
- **伴随**：$L X = X \times S$（携带累加器状态 $S$），$R Y = S \to Y$（返回状态转换函数）。
- **底签名** $F = G$ 都是 `List A` 的签名（`nil`, `cons`）。
- **共轭变换 $\sigma : (1 + A \times X) \times S \to 1 + A \times (X \times S)$**：把累加器 $S$ 分配进每个分支！
  - 空表分支：`(() , s) ↦ s`（直接交出累加器）；
  - 非空分支：`((a, xs), s) ↦ (a, (xs, s))`（把累加器更新后传入尾部）。
- **左伴随侧（一阶尾递归累加 `foldl`）**：
  - 求函数 $h : \mathrm{List}\ \mathbb{N} \times \mathbb{N} \to \mathbb{N}$：
    - `sumAcc ([], acc) = acc`
    - `sumAcc (a :: xs, acc) = sumAcc (xs, acc + a)`（纯尾递归，常数栈空间！）
- **右伴随侧（高阶 `foldr`）**：
  - 转置 $\lfloor h \rfloor : \mathrm{List}\ \mathbb{N} \to (\mathbb{N} \to \mathbb{N})$：
    - `sumHO [] = fun acc => acc`
    - `sumHO (a :: xs) = fun acc => sumHO xs (acc + a)`（这正是经典技巧“`foldl` 用 `foldr` 写”！）

在 `Equipment.lean` 中，二者不再是“聪明的 Haskell 面试题”，而是同一条 `List` 递归跨过柯里化 `restrict` 伴随的两张镜像图。

---

### 例 9（续体 / 差分列表加速）：$O(n^2)$ 树中序遍历变 $O(n)$

考虑二叉树的中序遍历：
- **朴素 `cata`（二次复杂度 $O(n^2)$）**：
  - `inorder (Leaf x) = [x]`
  - `inorder (Node l r) = inorder l ++ inorder r`（左偏树上 `++` 反复扫描左侧列表，耗时 $O(n^2)$！）
- **选伴随（差分列表 / Cayley / Codensity）**：
  - 同样使用 $(- \times \mathrm{List}\ A) \dashv (\mathrm{List}\ A \to -)$（右伴随把目标纤维从 `List A` 提升为自同态 `List A → List A`）；
  - 令 $\lfloor h \rfloor (t) := \lambda k.\; \mathrm{inorder}(t) \mathbin{+\!\!+} k$；
- **共轭转置后的线性 `cata`（$O(n)$）**：
  - `inorderDL (Leaf x) = fun k => x :: k`
  - `inorderDL (Node l r) = fun k => inorderDL l (inorderDL r k)`
  - 列表拼接 `++` 彻底消失，变成 $O(1)$ 的函数复合 `∘`！

---

## 三、Recursion Schemes 完整元素周期表（附逐类实例与资源成本剖析）

把所有递归模式放进 `ColoredPolycategory` 后，**还会多出一个传统 1-范畴 FP 完全看不见的维度——资源与接线律成本**。

因为 [Core.lean](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Core.lean) 刻意**不把“复制 `1 → 2`”和“丢弃 `1 → 0`”硬编码进结构**（接线律归于具体底多箭头构造子），每个递归模式到底偷用了什么结构律，一目了然：

| 递归模式 | 伴随 $L \dashv R$ / 代数构造 | 在 `ColoredPolycategory` + `Equipment` 中的本质 | 隐含端口接线律（资源成本） |
| :--- | :--- | :--- | :--- |
| **`cata` (`fold`)** | $\mathrm{Id} \dashv \mathrm{Id}$，$\psi = \mathrm{out}$ | `ColorFunctor`：$E_\mu \to E_{\text{alg}}$ | **纯线性**（无需复制/丢弃） |
| **`ana` (`unfold`)** | $\mathrm{Id} \dashv \mathrm{Id}$，$\phi = \mathrm{in}$ | `ColorFunctor`：$E_{\text{coalg}} \to E_\nu$（`1 → m` 多出） | **纯线性**（零 `fuel` 共递归） |
| **`hylo`** | $\mathrm{Id} \dashv \mathrm{Id}$，任意 $(\psi, \phi)$ | `ProChain` $[\psi_*, (Fh)_*, \phi_*] \simeq h_*$，`evalChain` 去森林化 | **纯线性**（分治 + 切消） |
| **`meta`** (`ana ∘ cata`) | 先合后拆（Hylo 对偶） | `ColorFunctor` 链 $E_{\text{in}} \to E_{\text{mid}} \to E_{\text{out}}$；流式融合需 `SquareCommutes` | **纯线性**（流式重分块） |
| **`mutu` / `zygo`** | $\Delta \dashv (\times)$（对角 $\dashv$ 积） | 目标纤维提升为双输出/双色耦合载体 `(B, C)` 的普通 `ColorFunctor` | **需要复制 `1 → 2`** |
| **`para`** | $\Delta \dashv (\times)$ 特例（副通道取 $\mathrm{id}_{\mu F}$） | `zygo` 中一路保留原结构子树本身 | **需要复制 `1 → 2`**（原输入消费两次） |
| **`apo`** | $(+) \dashv \Delta$（余积 $\dashv$ 对角） | `para` 对偶：余代数可选继续展开，或直接短路返回成品子树 | **需要余积分支**（多条底多箭头） |
| **`histo`** | $U_W \dashv F_W$（$W = \mathrm{Cofree}\ F$） | 二层 `lift`：纤维提升为带历史备忘录的标注树 `Cofree F B` | **需要复制 + 存储**（历史结果复用） |
| **`futu`** | $F_M \dashv U_M$（$M = \mathrm{Free}\ F$） | `histo` 对偶：一次析构发射多层 `Free F A` 片段 | **纯线性 + 多步展开** |
| **`dyna`** (`histo ∘ ana`) | 仅折叠侧 $W = \mathrm{Cofree}\ F$ | **动态规划（DP）** = `ana` 展开子问题 + `histo` 备忘录折叠的切消 | 复制 + 记忆化表 |
| **`chrono`** (`histo ∘ futu`) | 双侧：$M = \mathrm{Free}\ F$ 且 $W = \mathrm{Cofree}\ F$ | 多步发射 + 历史备忘的最一般结构递归 | 复制 + 多步缓冲 |
| **`elgot` / `coelgot`** | 异常单子 $E + -$ / 环境余单子 $E \times -$ | 短路早停 / 只读全局上下文的 Hylomorphism | 分支 / 只读广播 |
| **`prepro` / `postpro`** | 签名自同态 $\eta : F \Rightarrow F$ | 每一步递归前/后插入基色恒等的 `ColorFunctor` 变换 $\eta$ | 取决于 $\eta$ |
| **累加器 `foldl` / 差分表** | $(- \times S) \dashv (S \to -)$ | 尾递归累加 $A \times S \to B$ $\longleftrightarrow$ 高阶折叠 $A \to (S \to B)$ | **需要闭结构（函数空间）** |
| **CPS / Codensity** | $(- \to R)^{\mathrm{op}} \dashv (- \to R)$ | 将 $O(n^2)$ 拼接转置为 $O(n)$ 续体复合 | **需要闭结构 + 续体** |

下面逐一给出 **7 个具体实例（例 10–16）**，把表中每一类都落到看得见的代码直觉上。

---

### 例 10（`para` 参数递归 + 资源分界反例）：`tails` 与“线性世界为何写不出 `para`”

#### 正面例子：`tails : List A → List (List A)`
`tails [1, 2, 3] = [[1, 2, 3], [2, 3], [3], []]`。
普通 `foldr` 只拿到子递归结果 `tails xs`，拿不到原始尾部 `xs` 本身！
- **在 1-范畴里**：需要发明新组合子 `para : (F (μF × B) → B) → μF → B`；
- **在 `ColoredPolycategory` 里**：无需新组合子，把底对象 `List` 的目标纤维 `lift` 为**成对纤维 `List A × List (List A)`**（或输出端口拆成两条线 `(orig, ans)`）：
  - `nil  ↦ ([], [[]])`
  - `cons (a, (xs, txs)) ↦ (a :: xs, (a :: xs) :: txs)`
  - 然后就是一条标准 `ColorFunctor`！阶乘 `fac (n + 1) = (n + 1) * fac n` 同理（纤维取 `Nat × Nat` 存 `(n, fac n)`）。

#### 资源反例（Dialectica `: False` 视角）
仔细看上面 `cons` 里的 `xs`：它既被用来构造新的原始列表 `a :: xs`，又被保留进了答案 `(a :: xs) :: txs`——**同一个输入被复制成了两份（`1 → 2`）**！
- 在允许复制的笛卡尔底空间（含 `dup : (X) → (X, X)`）中，`para` 合法；
- 在**严格线性底空间**（仅含 `0 → 1`、`2 → 1` 而不含任何 `1 → 2` 复制多箭头，例如独占句柄/一次性令牌类型）中，`cata` 和 `hylo` 可以自由运行，但**不可能构造出需要复制原值的 `para`**——像 [Test/ColoredPolycategory.lean#L155-L184](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/Test/ColoredPolycategory.lean#L155-L184) 的 `inc_dbl_not_commutes : ... → False` 一样，这是可以在底空间直接证伪的！

---

### 例 11（`apo` 余参数递归 / 早停展开）：有序链表插入 `insert x xs`

把元素 `x` 插入已排序列表 `xs`：
- 如果 `xs = []`：直接返回 `[x]`；
- 如果 `xs = y :: ys` 且 `x ≤ y`：答案已经是 `x :: y :: ys`，**后半段 `ys` 根本不需要继续递归拆开再重装！**
- 如果 `x > y`：吐出头部 `y`，继续展开 `(x, ys)`。

在 `ColoredPolycategory` 中，`apo` 的本质是给析构底空间增加一条“**成品直通多箭头**”（余积分支）：
- `obsStep : (State) → (Elem, State)`（继续展开）
- `obsDone : (State) → (Elem, List)`（一次性吐出头元素 + 现成的成品尾部 `ys`，零递归拷贝！）

这就是 `para` 的完美对偶：`para` 在折叠端多带一份原始输入，`apo` 在展开端允许直接交出成品输出。

---

### 例 12（`mutu` 与 `zygo` 互依赖折叠）：一次遍历判断二叉树是否平衡

判断二叉树是否高度平衡（左右子树都平衡，且高度差 $\le 1$）：
- 朴素写法每层递归都重算一遍 `height`，耗时 $O(n^2)$；
- **`zygo`（非对称互递归）**：`height` 是纯 `cata`，`isBalanced` 同时依赖子树的 `isBalanced` 与 `height`；
- **在 `ColoredPolycategory` 中**：把 `Tree` 提升到纤维 `Bool × Nat`（或直接在底签名用双色耦合），`ColorFunctor` 的 `arrMap` 逼出一次 $O(n)$ 遍历方程：
  - `leaf ↦ (true, 0)`
  - `node ((bl, hl), (br, hr)) ↦ (bl && br && |hl - hr| ≤ 1, 1 + max hl hr)`。

如果是两个函数彼此互相依赖（例如判断自然数的 `even` / `odd`，或树的“选根最大权独立集 / 不选根最大权独立集”），那就是完全对称的 **`mutu`（Mutumorphism）**。

---

### 例 13（`histo` 程值递归与 `dyna` 动态规划）：二层嵌套 `lift` 建备忘录

#### 13A. `histo`（Course-of-Values Recursion）：打家劫舍（相邻元素不可同时选的最大和）
在列表 `[a₀, a₁, a₂, ...]` 上求不选相邻元素的最大和，处理 `a₀` 时不仅要看一步之后的子问题解 `dp(tail)`，还要看**两步之后**的子问题解 `dp(tail (tail))`！
- 普通 `cata` 只能看到深度 1 的子结果；
- **`histo`** 利用 **二层嵌套 `lift`（“色里又有色”）**，把目标纤维提升为**余自由余单子 `Cofree F B`**（每个节点都打包存储 `(本层答案 b, 展开后的下层备忘录结构)`）：
  - `nil ↦ (0, emptyMemo)`
  - `cons (a, memo₁)`:
    - 不选 `a`：取 `memo₁.ans`（跳过 0 步）；
    - 选 `a`：打开 `memo₁` 一步，拿到 `memo₂.ans`（跳过 1 步），得 `a + memo₂.ans`；
    - 本层答案 `max memo₁.ans (a + memo₂.ans)`，同时把 `memo₁` 挂在下面继续供父节点查阅！

#### 13B. `dyna`（`histo ∘ ana`）= 真正的动态规划（DP）
给定零钱面额 `[1, 3, 4]` 和目标金额 `n`，求最少硬币数：
1. **展开（`ana`）**：把数字 `n` 按余代数展开为子问题层次 `n → n - 1`；
2. **程值折叠（`histo`）**：在 `n` 处可以同时向备忘录回看深度 1（`n - 1`）、深度 3（`n - 3`）、深度 4（`n - 4`）的已算结果并取最小值加 1；
3. **经 `ProChain` 切消后**：彻底消除中间自然数结构，只留一条滑动窗口备忘录！

---

### 例 14（`futu` 多步共递归与 `chrono` 时间递归）：流的两两交换

考虑把无穷流 `s = [a₀, a₁, a₂, a₃, ...]` 变成相邻两两交换的流 `[a₁, a₀, a₃, a₂, ...]`：
- 普通 `ana` 每一步只允许吐出 **1 个**元素，写相邻交换得额外维护奇偶标志位状态机；
- **`futu`（`Free F` 单子）**：允许一步析构直接吐出 **2 层构造片段** `a₁ :: a₀ :: Later rest`！
  - `swap (a₀ :: a₁ :: rest) ↦ Emit a₁ (Emit a₀ (Continue rest))`
- 如果把 `futu`（一次吐多层）和 `histo`（一次看多层历史）拼成一条 `ProChain`，就是最一般的 **`chrono`（Chronomorphism）**。

---

### 例 15（`meta` 变形 `ana ∘ cata`）：进制转换与流式融合

**Metamorphism（Gibbons 2007）** 与 Hylomorphism 顺序恰好相反：先 `cata` 折叠成中间汇总值，再 `ana` 展开成新结构。
- **例子（进制转换）**：把二进制数字列表 `[1, 0, 1, 1]` 先 `cata` 折叠成自然数 `11`，再 `ana` 展开成十进制列表 `[1, 1]`（或反序）。
- **什么时候 `meta` 可以不吃完全部输入、边读边吐（在线流式化）？**
  当折叠与展开之间存在**流式条件 / 分配律**——在 [Equipment.lean](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Equipment.lean) 中，就是一张连接“先吃一块再吐”与“先吐再吃下一块”的 **`SquareCommutes`** 交换图！一旦该交换图成立，`meta` 就能改写成真正的低延迟流式管道（如分块重编码、滑动压缩）。

---

### 例 16（`elgot` 短路 Hylomorphism 与 `prepro` 前处理折叠）

#### 16A. `elgot`（带早停/异常的 Hylomorphism）
表达式求值中遇到 `Div e₁ e₂` 且 `eval e₂ = 0`：
- 不必构造整棵求值结果再向上传播无效值，通过异常单子伴随 $E + -$，拆分阶段或归并阶段可直接沿着 `Err` 分支短路退出。

#### 16B. `prepro`（每层插入变换的折叠）
计算带层级衰减权重的树评分（深度每加深 1 层，节点值打 8 折）：
- 先定义一个保持底签名不变的保色自函子 `decay : ColorFunctor _ E_Tree E_Tree`（把每个节点值乘以 `0.8`）；
- `prepro decay alg` 在每进入一层子树前先施加一次 `decay`——这在 `ColoredPolycategory` 里只是把 `decay` 复合进 `ColorFunctor` 的纤维递归步里。

---

## 四、用范畴式编程重读 FP / 代数式编程里散落的七大成果

站稳 `ColoredPolycategory` + `lift` + `Equipment` 后，过去在 FP 文献里分散在不同流派的七大成果，会自然还原成同一幅拼图的七块：

---

### 4.1 Bird–de Moor《Algebra of Programming》：关系代数、剪枝与贪心精化

传统函数式编程只能处理**确定性函数**；但优化问题（“找**任意一条**最短路径”“选**任意一组**最大不冲突区间”）的规约天然是**非确定性关系**（最优解往往不唯一）。

在 [Core.lean](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Core.lean) 与 [Equipment.lean](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Equipment.lean) 中：
- `PolyProfunctor`（`.mk K het`）本身就是 `K` 索引的**关系 / 非确定性多箭头族**；
- `VirtualCell` 本身就是**有向 Lax 2-胞腔（精化 $\preceq$ / 关系包含 $\subseteq$）**！

#### 例 17：区间调度贪心算法的“规约 → 实现”精化
1. **规约（关系型 Hylomorphism `Spec : Proarrow`）**：
   - `candidates` 生成所有互不冲突的区间子集（一对多关系）；
   - `bestOf` 挑出基数最大的任意一个子集（仍是一对多关系，因为可能有多个并列最优解）。
2. **贪心实现（确定性 `ColorFunctor` `greedy`）**：
   - 按结束时间排序，每次选最早结束的兼容区间（单值确定性函数），通过 `companion greedy` 嵌入为虚箭头。
3. **贪心正确性定理**：
   - 不需要要求“贪心解等于全部最优解集合”（那不可能成立），只需证明存在一条从 `companion greedy` 指向 `Spec` 的 **`VirtualCell`**（精化包含：贪心产生的解必然落在规约允许的最优解关系中）！

至此，**Bird–de Moor 的关系精化（有向 `VirtualCell`）** 与 **例 3 的并发双模拟（双向 `ProarrowSquareCommutes`）** 彻底合流。

---

### 4.2 融合律（Shortcut Fusion / `foldr`/`build`）与 Church / Mendler 编码

#### 例 18：消除中间列表的 `build`/`foldr` 与 Church 编码
看经典管道：`sum (enumFromTo 1 n)`：
- **朴素执行**：先分配长度为 `n` 的中间链表 `[1, 2, ..., n]`，再做 `sum` 折叠；
- **Church / Boehm–Berarducci 编码**：不直接造 `E_List` 的值，而是把 `[1..n]` 写成对**任意目标提升 `E_alg`** 都多态的构造子 `build g`（给定任意 `c` 与 `z`，直接产出 `c 1 (c 2 (... (c n z)))`）；
- **本质**：Church 编码就是把具体数据 $x \in E_\mu$ 替换成“对所有目标提升 $E_{\text{alg}}$ 都能吐出 `ColorFunctor` 像”的多态族（纤维上的 **Yoneda 嵌入**）！
- 一旦 `foldr` 遇到 `build`，就像把 `E_alg` 直接代入多态参数，中间列表 `E_List` 瞬间蒸发（`foldr k z (build g) = g k z`）。
- 而 **Mendler 风格递归** 不要求模式函子 $F$ 协变（不用写 `fmap`），这正与 `PolyArrowMap` 直接按端口保色映射、不依赖 1-范畴端函子 `fmap` 的设计不谋而合。

---

### 4.3 Profunctor Optics（Lens / Prism / Traversal）与交互机的统一

很多人以为 **Optics（聚焦嵌套数据结构读写）** 与 **状态机（处理请求返回响应）** 风马牛不相及。把它们放到 `n → m` 复范畴里，二者其实是**同一个数学对象**：

#### 例 19：记录字段 Lens 与 `2 → 2` 状态机的同构
考虑一个聚焦用户记录 `User` 中 `age : Nat` 字段的 **Lens**：
- `get : User → Nat`
- `put : (User, Nat) → User`

用残差（residue）视角（Clarke et al. / Pickering–Gibbons–Wu 2017）拆开：
- 第一段（拆出残差）：`User → (Rest, Nat)`（`1 → 2`，`Rest` 记住除 `age` 以外的所有字段）；
- 第二段（写回新值）：`(Rest, Nat') → User'`（`2 → 1`，把新年龄拼回残差）；
- 整体看成一个黑盒，它的接口是 **`(User, Nat') → (Nat, User')`**——`2 → 2`！

对照例 3 的交互状态机 `step : (State, Req) → (Resp, State)`：
- `State` = `User`（当前外部状态），`Req` = `Nat'`（外部写入/请求），`Resp` = `Nat`（读出/响应），`State'` = `User'`（新状态）！
- **Lens 复合**（如 `company.ceo.age`）= 虚装备里的 `ProChain` / `vcompProf`（把两层残差导线串联起来）；
- **Profunctor Optic 的通用签名** `∀ p, Optic p => p a b → p s t` = 给定一个底转换 `p : Proarrow`，沿着 `restrict` 拉回并经由 `VirtualCell`（`PolyProfunctorMap`）提升到外层结构 `(s, t)`！
- **Prism**（如 `Option` / 和类型分支聚焦）则是带分支超边的对偶版本；**Traversal** 则是输出端口换成 `Boundary.ofList`（变长多端口）的自然推广！

---

### 4.4 Tagless Final、Expression Problem 与 Algebraic Effects & Handlers

#### 例 20：Tagless Final 与 Expression Problem（算术 DSL 的多重 `lift`）
固定一个 1 层底空间 $B_{\text{Arith}}$（单对象 `Exp`，3 条底多箭头 `lit : () → (Exp)`、`add : (Exp, Exp) → (Exp)`、`neg : (Exp) → (Exp)`）：
- **Tagless Final 的本质**：写程序时不锁定某一个具体归纳 AST 类型，而是参数化于**任意 `LiftSpec B_Arith`**；
- **新增解释器** = 给同一个 $B_{\text{Arith}}$ 写一份新的 `lift`：
  - $E_{\text{Eval}}$：`Exp ↦ Int`（求值）；
  - $E_{\text{Pretty}}$：`Exp ↦ String`（美化打印）；
  - $E_{\text{Opt}}$：`Exp ↦ Exp`（常量折叠与双重取反消除 `neg (neg e) = e`）；
- **优化正确性** = 证明 `eval ∘ opt = eval` 是一张 **`FunctorSquareCommutes`** 交换方块！
- **新增语言特性**（如加 `mul : (Exp, Exp) → (Exp)`）= 只需向底空间 `ArrowIdx` 扩展一条新多箭头，原有解释器分块组合即可，优雅回应 Expression Problem。

#### 例 21：代数效应与处理器（Plotkin–Pretnar）= 自由提升 + `ColorFunctor`
考虑包含状态与异常的效应签名 $B_{\text{Eff}}$：
- 底多箭头：`pure : (Val) → (Comp)`、`get : () → (State)`、`put : (State) → ()`、`raise : (Err) → ()`；
- **自由单子（效应树）** = $B_{\text{Eff}}$ 的初始提升 $E_{\text{Free}}$；
- **Deep Handler**（递归解释整棵效应树，例如 `runState s₀`）= 从 $E_{\text{Free}}$ 出发的一个 `ColorFunctor`（本质就是 `cata`！）；
- **Shallow Handler**（只拦截最顶层一步效应）= 单层 `PolyArrowMap`；
- **Scoped / Higher-Order Effects**（如 `catch (tryBlock) (handlerBlock)` 或 `local f body`，效应本身包着一段子计算）= **二层嵌套 `lift`（“色里又有色”）**！

---

### 4.5 Defunctionalization（去函数化）与“语义 → 抽象机”自动推导

John Reynolds 发明的 **Defunctionalization**（把高阶函数闭包变成一阶数据构造子 + `apply` 解释器）和 Olivier Danvy 的 **Functional Correspondence**（把大步求值器机械推导出 CEK / SECD 抽象机），长期被当成某种“编译黑魔法”。

#### 例 22：把 CPS 求值器去函数化为显式栈抽象机
拿算术表达式求值器做两步伴随转置：
1. **第一步（经续体伴随转置为 CPS）**：
   - 大步求值 `eval : Expr → Int` 转置为 `evalK : Expr → (Int → Ans) → Ans`：
     - `evalK (Add e₁ e₂) k = evalK e₁ (fun v₁ => evalK e₂ (fun v₂ => k (v₁ + v₂)))`
2. **第二步（沿柯里化伴随反向转置 = Defunctionalization）**：
   - 注意到上面出现的闭包 `k : Int → Ans` 只有 3 种固定形状：
     - `Halt`（最外层 `id`）
     - `EvalRight e₂ k`（算完左边，待算 `e₂`）
     - `AddLeft v₁ k`（算完右边，把 `v₁` 加上去）
   - 把这 3 种闭包收回为一阶底签名 $B_{\text{Cont}}$ 的 3 条构造多箭头，于是高阶 `evalK` 立刻坍缩为一台**一阶 `2 → 2` 抽象机**（状态 = `(控制项/值, 显式栈 Cont)`）！

**本质**：Defunctionalization 不是魔法，它就是例 8 柯里化伴随的**反向转置**——从右伴随（高阶函子）回到左伴随（一阶多输入 `lift` 代数）！

---

### 4.6 抽象解释（Abstract Interpretation）、Galois 连接与反向安全证明

Cousot & Cousot 的抽象解释建立在**序范畴里的伴随（Galois 连接 $\alpha \dashv \gamma$）**与**可靠近似条件**之上：

$$\alpha \circ f_{\text{conc}} \;\sqsubseteq\; f_{\text{abs}} \circ \alpha$$

#### 例 23：整数符号域抽象解释与零除反证
- **抽象底空间 $B_{\text{Sign}}$**：对象为抽象符号 `{ Neg, Zero, Pos, Top }`，多箭头为抽象乘法表（如 `Pos × Pos → Pos`、`Pos × Neg → Neg`、`Zero × Top → Zero`）；
- **具体提升空间 $E_{\text{Int}}$**：具体整数按符号落入对应纤维色块，`baseProjection`（[Core.lean#L186-L189](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/LojitaCtx/ColoredPolycategory/Core.lean#L186-L189)）直接就是抽象函数 $\alpha : \mathbb{Z} \to \mathrm{Sign}$；
- **抽象解释可靠性定理（Soundness）**：具体整数运算与抽象符号运算之间存在一条有向 **`VirtualCell`**（具体后继的符号一定被抽象转移所覆盖）；
- **反向安全证明（`: False` 反驳）**：如果要证明程序 `(x * x + 1)` 绝不会作为除数触发除以零错误，只需在极简底空间 $B_{\text{Sign}}$ 上证明“从输入出发经底超边无法到达 `Zero`（`: False`）”——由 `baseProjection` 与 `VirtualCell` 可靠性，**自动排除了所有具体整数输入上除以零的可能性！**

---

### 4.7 停机性、递归余代数与零 `fuel` 纪律

传统 FP 中 Hylomorphism 有一个著名暗坑：为什么 `hylo φ ψ` 在 Haskell 里可能死循环？
因为在一般范畴中 $\mu F \not\cong \nu F$；Haskell 强行用域论（`CPO` + 底部元素 `⊥`）把二者粘在一起，代价是一切函数都可能发散。

#### 例 24：归并排序 vs 考拉兹猜想 vs 无穷流服务——三类不动点的清晰分界
1. **归并排序（良基全停机 `hylo`）**：
   - 归并排序的拆分余代数 `split` 每次把长度 $\ge 2$ 的列表严格拆成两半，满足 Capretta–Uustalu–Vene 的 **Recursive Coalgebra（递归余代数）** 条件——哪怕 $\mu F \not\cong \nu F$，对任意归并代数 `merge` 都存在**唯一且必然停机**的解，**不需要人造 `fuel` 计数器**！
   - 反之，考拉兹迭代 `n ↦ if even n then n/2 else 3n+1` 目前无法证明是递归余代数，因此不能凭空宣称它是全停机 `hylo`。
2. **有限格上的搜索/定点分析（幂等稳定化）**：
   - 如例 23 抽象解释在有限符号格上的循环不动点求解，不是靠任意硬编码 `fuel`，而是由单调有限链达到**幂等稳定化 $f^{n+1}(x_0) = f^n(x_0)$** 自然终止。
3. **无穷流与交互服务器（终余代数 $E_\nu$）**：
   - 如例 2 的 `Stream` 与例 3 的 `2 → 2` 交互机，本质上就**不该停机**，而是要求每步响应有界可观测（**生产性 Productivity**），归于终余代数 $E_\nu$ 的受保护共递归 `ana` / `futu`，彻底杜绝用人造 `fuel` 强行截断协议流。

---

## 五、极简内核的架构边界与现成验证基元

回顾全文，最值得欣慰的事实是：**所有上述理论大厦，都不需要往现有 3 个核心文件里塞哪怕一行新公理。**

```mermaid
flowchart TB
  subgraph Core["极简结构内核（已冻结于 Core / Functor / Equipment.lean，零改动）"]
    C1["Core.lean: Boundary / Hyperedge / ColorTree / PolyArrow / PolyProfunctor / lift / baseProjection"]
    C2["Functor.lean: ColorMap / PolyArrowMap / PolyProfunctorMap / ColorFunctor / Proarrow"]
    C3["Equipment.lean: companion / conjoint / restrict / ProChain / evalChain / VirtualCell / SquareCommutes"]
    C1 --> C2 --> C3
  end
  subgraph Ext["外置泛性质与伴随层（按需定义，不污染内核）"]
    E1["IsInitial E_μ / IsTerminal E_ν（唯一保色函子）"]
    E2["IsRecursiveCoalg（良基停机 Hylomorphism 证书）"]
    E3["PolyAdjunction: ProEquiv (restrict L id Hom_D) (restrict id R Hom_C)"]
    E4["ConjugatePair（跨伴随转置的 VirtualCell 对 → 派生 para / histo / foldl 等）"]
  end
  Core --> Ext
```

更实在的是，[Test/ColoredPolycategory.lean](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/Test/ColoredPolycategory.lean) 中已经编译通过的 5 项测试，恰好把这套体系所需的全部底层积木逐一验通了：

1. **单点无内部信息**（[point_add_mul_rfl](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/Test/ColoredPolycategory.lean#L20-L23)）：底签名层零交换公理负担；
2. **`lift` 产生语义区分度**（[liftedNSpec](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/Test/ColoredPolycategory.lean#L52-L61) + [sq_ne_cube_lifted](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/Test/ColoredPolycategory.lean#L64-L81)）：同一底签名可提升出可严格区分的不同代数/解释器（Tagless Final 的最小见证）；
3. **两层嵌套提升（“色里又有色”）与函子复合**（[nestedFunctor](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/Test/ColoredPolycategory.lean#L87-L103)）：支撑 `histo` 备忘录纤维、Scoped Effects 与 Hylomorphism 复合；
4. **虚装备四件套全通**（[diag2Cell](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/Test/ColoredPolycategory.lean#L108-L111)、[diag1Commutes](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/Test/ColoredPolycategory.lean#L114-L130)、[diag2Commutes](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/Test/ColoredPolycategory.lean#L133-L135)、[sqRestrictCartesian](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/Test/ColoredPolycategory.lean#L144-L151)）：支撑融合律、双模拟、关系精化与伴随 `restrict` 拉回；
5. **非交换反例证伪（`: False`）**（[inc_dbl_not_commutes](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/Test/ColoredPolycategory.lean#L155-L184)）：证明交换图判定具有真实区分度，并支撑线性资源分界与抽象解释反向安全反驳。

---

## 结语：一张总览心智图

如果只用四句话记住整篇文档的统一视图：
1. **数据与协议的形状** = 1 层纯单点 `ColoredPolycategory.mono`（`n → 1` 归纳、`1 → m` 余归纳、`n → m` 交互机与 Optics）；
2. **语义、解释器、状态与备忘录** = 任意层嵌套的 `ColoredPolycategory.lift`（`PolyProfunctor` 原生兼容确定性函数与非确定性关系）；
3. **`fold`、`unfold`、Handler 与精化** = `ColorFunctor`（`PolyArrowMap` 自动强制同态与递归方程）；
4. **Hylomorphism 去森林化、Conjugate 转置（全部 Recursion Schemes）、融合律、双模拟、贪心精化与抽象解释** = `Equipment.lean` 中的 `restrict`、`ProChain`/`evalChain`、`VirtualCell` 与 `SquareCommutes`。
