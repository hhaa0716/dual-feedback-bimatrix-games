# 前版 $0.198515$ 的三变量数值证书

本页记录 $0.198515$ 版对整个立方体的覆盖与信任范围。新版 $0.19835$ 的慢支路约束、受限区域和两套区间证书见[复现指南](../REPRODUCING.md#interval-certificates)。

`Feedback.Cube.NativeForest.full_cube` 证明，对于 $z,u,v\in[1/4,4]$，函数 `Feedback.Cube.finalObjective z u v` 的值总是至多 $-1/1000000$。闭盒的边界和函数的折点包含在量词内。将这一界与小于 $5.473\times10^{-8}$ 的有限时域误差及预热损失总界相比较，就能排除失败轨迹。[目标函数](Feedback/Cube/Objective.lean) · [全域定理](../optional-native/NativeForest/Full.lean) · [解析归约](Feedback/PhysicalConclusion.lean)

## 每个叶盒如何通过

切分记录给出五棵二分树，覆盖整个立方体。五个根区域分别有 7,806、1,212、3,915、78,956 和 4,347 个叶盒，合计 **96,236**。检查器根据分裂方向从父盒生成两个闭子盒，处理每个叶盒时向外取整。定点整数的单位为 $2^{-40}$。只要重新计算的上端不超过 $-1{,}099{,}512$ 个单位，就得到足够的严格余量。普通区间计算与中心差商估计都界住整个盒内的函数值。[分盒覆盖](Feedback/Cube/Cover.lean) · [叶盒检查的正确性](Feedback/Cube/LeafCheck.lean)

原生证书仅保存分裂形状，叶标记类型为 `Unit`。编译器实际执行与已证明正确的整数检查器等价的计算图，按统一阈值重新验收。131 个子树分装在 17 个模块中，重算覆盖全部叶盒。五个根按切分关系合并后，得到上述实数全域不等式。[计算图与实数界的对应](Feedback/Cube/DAGLeaf.lean) · [子树的检查与合并](../optional-native/NativeForest/Interface.lean)

## 三种复核方式

| 方式 | 可核对的结果及依赖 |
| --- | --- |
| Lean 原生求值 | 17 组、131 个子树全部通过。Lean 4.33.1 的 `native_decide` 为每个子树生成一条具名求值断言，表示该子树的布尔检查通过。全域定理及代入它的两个游戏定理传递使用 `propext`、`Classical.choice`、`Quot.sound` 和这 131 条断言。数值运算依赖 Lean 编译器对闭项的执行。[公理审计源码](../optional-native/NativeAxioms.lean) |
| Lean 纯内核逐叶计算 | `kernel-replay` 从同一切分记录生成 2,903 个计算分片，使用 `decide +kernel`，逐盒按内核规则验收。打包时仅部分分片完成，当前发布的全输入定理采用上行的原生证书。封存进度列出已完成分片、叶数和源码摘要。[冻结进度](../kernel-replay/progress-at-packaging.json) · [重放方法](../kernel-replay/README.md) |
| 独立 C++ 区间复算 | 定点整数实现的全域上端为 $-1099537/2^{40}$。另一份逐运算向外舍入的 binary64 实现自行分为 78,793 个叶盒，得到全域上端 $-1.0001124031155801\times10^{-6}$。两种实现可独立运行。[实测记录](../reviews/interval-replay.txt) · [重跑命令](../REPRODUCING.md) |

对固定的整数树另用从 Lean 公式导出的计算图复算，57,360 个叶盒通过基础估计，2,573 个需用备用收益界，36,303 个需用方差箱。改变区间算术的求值顺序后，2,257 个计算上端比历史记录稍高，最大相差 35 个定点单位。全部叶盒仍满足同一验收阈值，重算最大上端为 $-1{,}099{,}537$ 个单位。历史记录上的整数和盒数可单独核对。[历史树的 Lean 定义](Feedback/Cube/RecordedTrace.lean) [重放从 Lean 导出的 40 个表达式](../verification/lean-cube-crosscheck/README.md)

本版封存时，纯内核路径已逐片完成 585/2,903 个模块，覆盖 19,227/96,236 个叶盒。记录按分片列出源码和编译产物的 SHA-256。整棵树的全覆盖结果来自上面的原生求值证明。[纯内核冻结记录](../kernel-replay/progress-at-packaging.json)
