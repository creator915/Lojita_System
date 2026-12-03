import LojitaCtx.ColoredPolycategory.Core
import LojitaCtx.ColoredPolycategory.Functor
import LojitaCtx.ColoredPolycategory.Equipment

/-!
# Lojita System 基础底座：有色复范畴、保色函子、保色 Poly-Profunctor、交换图与虚装备

本模块为 `LojitaCtx.ColoredPolycategory` 总入口，统一导出：
- `LojitaCtx.ColoredPolycategory.Core`：多态依赖和边界、颜色树、有色复范畴、`PolyProfunctor`、提升 `lift` 与按 `ColorPath` 精准压平 `flattenOnceAt`/`flattenAllAt`；
- `LojitaCtx.ColoredPolycategory.Functor`：保色映射 `ColorMap`、多箭头与 `PolyProfunctor` 态射、保色函子 `ColorFunctor` 及恒等/复合；
- `LojitaCtx.ColoredPolycategory.Equipment`：伴随/余伴随嵌入、笛卡尔拉回限制、虚箭头链、虚装备多胞腔 `VirtualCell` 与统一交换图判定 `SquareCommutes`。
-/
