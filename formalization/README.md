# 前版 0.198515 的 Lean 证明

现稿定理 1 对精确有理 LP 算法给出 $0.19835$ 的全输入保证。[现稿 Lean 定理](../formalization-19835/src/New35/AllGames.lean) · [重放方法](../formalization-19835/REPLAY.md)

本目录与相邻的 `optional-native` 工程证明了前版精度 $s=39703/200000=0.198515$ 的两个全输入结论。对任意正行列数和两张收益在 $[0,1]$ 的有理矩阵，精确规划算法和有理近似规划算法都返回有理混合策略对。对返回的同一策略对，双方单独换策略的最大可能收益增量均至多为 $s$。行数和列数可以不同。

| 要复核的结论 | 入口 |
| --- | --- |
| 精确规划算法在每个输入上达到 $0.198515$ | `Feedback.NativeGame.game_guarantee`。[GameGuarantee.lean](../optional-native/NativeForest/GameGuarantee.lean) |
| 可执行的有理近似规划算法在每个输入上返回达标策略 | `Feedback.NativeGame.approximate_game_guarantee`。[ApproximateGameGuarantee.lean](../optional-native/NativeForest/ApproximateGameGuarantee.lean) |
| 两种算法共用的数值不等式 | `Feedback.Cube.NativeForest.full_cube` 对整个 $[1/4,4]^3$ 证明 $\mathcal H\le -10^{-6}$。[Full.lean](../optional-native/NativeForest/Full.lean) |

两个算法定理的参数只要求行列指标非空、收益为有理数且逐项介于 0 与 1 之间。核心工程分别证明从全立方体界到两个算法返回值的归约。原生证书把实数函数的全域界代入这两个归约。证明从输入开始，涵盖安全值筛查、必要的行列交换、舍入更新、排除整段失败和退出时的策略修正。[精确算法的归约](Feedback/PhysicalConclusion.lean) · [近似算法的归约](Feedback/ApproximateCube.lean) · [逐项定理说明](THEOREMS.zh-CN.md)

**如何理解公理清单。** 核心工程的公理检查允许 `propext`、`Classical.choice`、`Quot.sound`。原生证书另用 131 条 `native_decide` 求值断言，每个子树一条。Lean 编译器在构建时运行整数检查器，逐盒重新计算了分属 17 组的全部 96,236 个叶盒。独立工程 `kernel-replay` 给出用内核逐叶计算同一不等式的源码。打包时已完成 2,903 个分片中的 585 个，全树重放封存为暂停状态。[原生公理审计](../optional-native/NativeAxioms.lean) · [数值证书说明](NUMERICS.zh-CN.md) · [纯内核重放工程](../kernel-replay/README.md)

**位复杂度与反例。** 以上两个总定理断言返回值和遗憾界。论文对精确 LP 算法的确定性多项式位时间分析调用经典有理线性规划的复杂度结果。Lean 中的精确最优解选择器使用经典选择。现稿定理 2 的全时域失败构造由正文第 6 节和附录 D 给出纸面证明。[精确规划与有理选择](Feedback/RationalStage.lean) · [全时域失败构造](../paper/cross-round/barrier-main.tex) · [附录 D](../paper/cross-round/barrier.tex)

## 重建

在安装 Git 和 elan 的环境下，保留 `formalization`、`optional-native`、`kernel-replay` 三个目录的相邻位置。工具链为 Lean 4.33.1，mathlib 固定在提交 `0df444a360eaa60ab8c11dca51a86af692955474`。首次构建需要取得锁定版本及依赖。在本目录执行下列命令。[依赖锁](lake-manifest.json)

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true CheckAxioms.lean
lake env leanchecker -v Feedback
```

核对表中三个定理时，继续从本目录进入原生工程。要重做 131 次数值计算，应从解压的新目录开始，这样 Lake 会重新构建本项目的全部数值分片。

```sh
cd ../optional-native
lake exe cache get
lake build
lake env lean -DwarningAsError=true NativeAxioms.lean
lake env leanchecker -v NativeForest
```

`leanchecker` 重放生成的声明。对原生工程，它接受编译器记录的求值断言。`NativeAxioms.lean` 检查每条断言所属的子树和它所断言的布尔等式，并打印三个定理各自的传递依赖。纯内核路线的另行重放命令和两种 C++ 区间复算见[复现指南](../REPRODUCING.md)。
